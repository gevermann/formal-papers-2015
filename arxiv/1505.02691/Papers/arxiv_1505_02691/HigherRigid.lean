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

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_1505_02691.AntichainCharacterization

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Central

/-!
# Hereditarily l-Rigid Relations for l >= 3: Existence and Asymptotic Bounds (`arXiv:1505.02691`)

Formalizes Section 4 ("The case $\ell \ge 3$", `main.tex` L484–526) of Couceiro, Haddad, Pouzet,
and Schölzel, *Hereditarily rigid relations* (`arXiv:1505.02691`, `arXiv:1505.02691v1`).

## Main declarations
- `permTraceSet`, `not_isHereditarilyLRigid_of_permTraceSet_eq`, `baseSurjTuple`, `permOrbitFinset`,
  `card_permOrbitFinset`, `card_singleton_permOrbitFinset`, `card_sdiff_permOrbitFinset`.
- `higherTraceT1`, `higherTraceT2`, `higherTraceT`, `isHereditarilyLRigid_rhoFromT_higherTraceT`,
  `exists_isHereditarilyLRigid_of_choose_le`, `exists_isHereditarilyLRigid_of_descFactorial_le`.
- `rigidDomainSizes`, `maxRigidDomainSize`, `not_lower_le_maxRigidDomainSize_three_four`,
  `exists_rigid_relation_card_gt_upper_bound`, `maxRigidDomainSize_descFactorial_bounds`,
  `maxRigidDomainSize_descFactorial_sandwich`, `surjCount_even_of_two_le`,
  `tendsto_surjCount_atTop`, `stirlingCentralApprox`, `tendsto_even_centralBinom_div_stirling`,
  `tendsto_lower_div_upper_centralBinom_surjCount`.

## Source correspondence
- `main.tex` L486–495: `permTraceSet`, `not_isHereditarilyLRigid_of_permTraceSet_eq`,
  `baseSurjTuple`, `permOrbitFinset`, `card_singleton_permOrbitFinset`, `card_sdiff_permOrbitFinset`
- `main.tex` L497–511 (Section 4, Corollary 22): `higherTraceT`,
  `isHereditarilyLRigid_rhoFromT_higherTraceT`, `exists_isHereditarilyLRigid_of_choose_le`,
  `exists_isHereditarilyLRigid_of_descFactorial_le`.
- `main.tex` L516–526 (Section 4, Theorem 23): `maxRigidDomainSize`,
  `maxRigidDomainSize_descFactorial_bounds`, `maxRigidDomainSize_descFactorial_sandwich`,
  `tendsto_lower_div_upper_centralBinom_surjCount`.

## Formalization notes
- **Section 4, Theorem 23 (`main.tex` L516–520)**: Writes
  $\binom{s(h,\ell)-\ell!}{(s(h,\ell)-\ell!)/2} \le r(\ell, h) \le \binom{s(h,\ell)}{s(h,\ell)/2}$,
  omitting $(\cdot)^{\underline{\ell}}$ from Corollaries 20 and 22
  (`not_lower_le_maxRigidDomainSize_three_four`, `exists_rigid_relation_card_gt_upper_bound`).
  Restoring $(\cdot)^{\underline{\ell}}$ yields `maxRigidDomainSize_descFactorial_sandwich` and
  `maxRigidDomainSize_descFactorial_bounds`; the ratio $1 / 2^{\ell!}$ holds verbatim. See
  `README.md` (`## Formalization Notes`).
-/

public section
namespace Papers.arxiv_1505_02691
open Filter Finset UniversalAlgebra

section PermActionAndFreeOrbit
/-- Permutation action $\pi(X) := \{\pi \circ \vec{i} \mid \vec{i} \in X\}$ on a set of `h`-tuples
over `Fin l`. -/
def permTraceSet {l h : ℕ} (π : Equiv.Perm (Fin l)) (X : Set (Fin h → Fin l)) :
    Set (Fin h → Fin l) := {j | ∃ i ∈ X, π ∘ i = j}
/-- Membership in `permTraceSet π X` is equivalent to `(π.symm ∘ j) ∈ X`. -/
@[simp] theorem mem_permTraceSet_iff {l h : ℕ} (π : Equiv.Perm (Fin l)) (X : Set (Fin h → Fin l))
    (j : Fin h → Fin l) : j ∈ permTraceSet π X ↔ (π.symm ∘ j) ∈ X := by
  refine ⟨fun ⟨i, hi, hij⟩ => ?_, fun hj => ⟨π.symm ∘ j, hj, funext fun r => by simp⟩⟩
  rwa [show π.symm ∘ j = i by rw [← hij]; exact funext fun r => by simp]
/-- Expresses `traceSet l ρ (x ∘ π)` as `permTraceSet π.symm (traceSet l ρ x)`. -/
theorem traceSet_comp_perm_eq_permTraceSet (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α))
    (π : Equiv.Perm (Fin l)) (x : Fin l → α) :
    traceSet l ρ (x ∘ π) = permTraceSet π.symm (traceSet l ρ x) := by
  ext i; rw [mem_traceSet_comp_perm_iff, mem_permTraceSet_iff, Equiv.symm_symm]
/-- If `omegaLT l α ⊆ Set.unaryPPol ρ` and a permutation `π` stabilizes `traceSet l ρ x` for
`x ∈ betaEq l l α`, then `partialBij x (x ∘ π)` belongs to `Set.unaryPPol ρ`. -/
theorem partialBij_comp_perm_mem_unaryPPol_of_permTraceSet_eq {l h : ℕ} {α : Type*} [Fintype α]
    {ρ : Set (Fin h → α)} (homega : omegaLT l α ⊆ Set.unaryPPol ρ) {x : Fin l → α}
    (hx : x ∈ betaEq l l α) {π : Equiv.Perm (Fin l)}
    (hfix : permTraceSet π (traceSet l ρ x) = traceSet l ρ x) :
    partialBij x (x ∘ π) ∈ Set.unaryPPol ρ := by
  have hx_inj : Function.Injective x := (mem_betaEq_self_iff_injective x).mp hx
  have hxπ : x ∘ π ∈ betaEq l l α := (mem_betaEq_self_iff_injective _).mpr (hx_inj.comp π.injective)
  have hpsi : ∀ m < l, psiClass m α ⊆ Set.unaryPPol ρ := fun m hm f hf => homega
    ((mem_omegaLT_iff l f).mpr (Or.inr
      ((card_ranFinset_le_card_domFinset f).trans_lt (((mem_psiClass_iff m α f).mp hf).1 ▸ hm))))
  refine partialBij_mem_unaryPPol_of_traceSet_subset hx hxπ hpsi fun i hi => ?_
  rw [traceSet_comp_perm_eq_permTraceSet, mem_permTraceSet_iff, Equiv.symm_symm, ← hfix]
  exact ⟨i, hi, rfl⟩
/-- If a non-identity permutation `π ≠ 1` stabilizes `traceSet l ρ x` for some `x ∈ betaEq l l α`,
then `ρ` is not hereditarily `l`-rigid. -/
theorem not_isHereditarilyLRigid_of_permTraceSet_eq {l h : ℕ} {α : Type*} [Fintype α]
    {ρ : Set (Fin h → α)} {x : Fin l → α} (hx : x ∈ betaEq l l α) {π : Equiv.Perm (Fin l)}
    (hπ : π ≠ 1) (hfix : permTraceSet π (traceSet l ρ x) = traceSet l ρ x) :
    ¬ IsHereditarilyLRigid l ρ := by
  intro hrig
  have hx_inj : Function.Injective x := (mem_betaEq_self_iff_injective x).mp hx
  have hxπ : x ∘ π ∈ betaEq l l α := (mem_betaEq_self_iff_injective _).mpr (hx_inj.comp π.injective)
  have hxeq := eq_of_traceSet_subset_of_isHereditarilyLRigid hrig hx hxπ fun i hi => by
    rw [traceSet_comp_perm_eq_permTraceSet, mem_permTraceSet_iff, Equiv.symm_symm, ← hfix]
    exact ⟨i, hi, rfl⟩
  exact hπ (Equiv.ext fun j => hx_inj (congrFun hxeq j).symm)
/-- Canonical surjective base tuple $\vec{y}_0 \in [\ell]^h$. -/
def baseSurjTuple {l h : ℕ} (hl : 1 ≤ l) : Fin h → Fin l :=
  fun r => if hr : r.val < l then ⟨r.val, hr⟩ else ⟨0, hl⟩
/-- Coordinate formula for `baseSurjTuple`. -/
theorem baseSurjTuple_apply {l h : ℕ} (hl : 1 ≤ l) (r : Fin h) :
    baseSurjTuple hl r = if hr : r.val < l then ⟨r.val, hr⟩ else ⟨0, hl⟩ := by rfl
/-- For $1 \le \ell \le h$, `baseSurjTuple hl` is surjective onto `Fin l`. -/
theorem baseSurjTuple_surjective {l h : ℕ} (hl : 1 ≤ l) (hlh : l ≤ h) :
    Function.Surjective (baseSurjTuple (h := h) hl) := by
  intro j; exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hlh⟩, by simp [baseSurjTuple, j.isLt]⟩
/-- For $1 \le \ell \le h$, `baseSurjTuple hl` belongs to $\beta_\ell^h([\ell])$. -/
theorem baseSurjTuple_mem_betaEqFinset {l h : ℕ} (hl : 1 ≤ l) (hlh : l ≤ h) :
    baseSurjTuple (h := h) hl ∈ betaEqFinset l h (Fin l) := by
  rw [mem_betaEqFinset]; have hsurj := baseSurjTuple_surjective hl hlh
  simpa [Fintype.card_fin] using (mem_betaEq_card_iff_surjective _).mpr hsurj

/-- The $\mathfrak{S}_\ell$-orbit $\{\pi \circ y \mid \pi \in \mathrm{Perm}(\mathrm{Fin}\, l)\}$ of
a tuple `y : Fin h → Fin l`. -/
noncomputable def permOrbitFinset {l h : ℕ} (y : Fin h → Fin l) : Finset (Fin h → Fin l) := by
  classical exact Finset.univ.image fun π : Equiv.Perm (Fin l) => π ∘ y
/-- Membership characterization for `permOrbitFinset`. -/
@[simp]
theorem mem_permOrbitFinset_iff {l h : ℕ} (y z : Fin h → Fin l) :
    z ∈ permOrbitFinset y ↔ ∃ π : Equiv.Perm (Fin l), π ∘ y = z := by
  classical simp [permOrbitFinset]
/-- Left-composition $\pi \mapsto \pi \circ \vec{y}$ is injective when $\vec{y}$ is surjective. -/
theorem comp_perm_injective_of_surjective {l h : ℕ} {y : Fin h → Fin l}
    (hy : Function.Surjective y) : Function.Injective (fun π : Equiv.Perm (Fin l) => π ∘ y) := by
  intro π₁ π₂ heq; refine Equiv.ext fun j => ?_; obtain ⟨r, rfl⟩ := hy j; exact congrFun heq r
/-- If $\vec{y} \in \beta_\ell^h([\ell])$, its $\mathfrak{S}_\ell$-orbit lies in
$\beta_\ell^h([\ell])$. -/
theorem permOrbitFinset_subset_betaEqFinset {l h : ℕ} {y : Fin h → Fin l}
    (hy : y ∈ betaEq l h (Fin l)) : permOrbitFinset y ⊆ betaEqFinset l h (Fin l) := by
  intro z hz; obtain ⟨π, rfl⟩ := (mem_permOrbitFinset_iff y z).mp hz
  rw [mem_betaEqFinset, mem_betaEq_iff, tupleCard_comp_eq_of_injective π.injective]
  exact (mem_betaEq_iff y).mp hy
/-- For `y ∈ betaEq l h (Fin l)`, `permOrbitFinset y` has cardinality `l.factorial`. -/
theorem card_permOrbitFinset {l h : ℕ} {y : Fin h → Fin l} (hy : y ∈ betaEq l h (Fin l)) :
    #(permOrbitFinset y) = l.factorial := by
  classical
  have hy_surj : Function.Surjective y := (tupleCard_eq_card_iff_surjective y).mp
    (by rw [Fintype.card_fin]; exact (mem_betaEq_iff y).mp hy)
  unfold permOrbitFinset
  rw [Finset.card_image_of_injective _ (comp_perm_injective_of_surjective hy_surj),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
/-- For `y ∈ betaEq l h (Fin l)`, the family of singleton subsets of `permOrbitFinset y` has
cardinality `l.factorial`. -/
theorem card_singleton_permOrbitFinset {l h : ℕ} {y : Fin h → Fin l}
    (hy : y ∈ betaEq l h (Fin l)) :
    #((permOrbitFinset y).image fun z => ({z} : Finset (Fin h → Fin l))) = l.factorial := by
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, card_permOrbitFinset hy]
/-- For `y ∈ betaEq l h (Fin l)`, removing `permOrbitFinset y` from `betaEqFinset l h (Fin l)`
leaves `surjCount h l - l.factorial` tuples. -/
theorem card_sdiff_permOrbitFinset {l h : ℕ} {y : Fin h → Fin l} (hy : y ∈ betaEq l h (Fin l)) :
    #(betaEqFinset l h (Fin l) \ permOrbitFinset y) = surjCount h l - l.factorial := by
  rw [Finset.card_sdiff_of_subset (permOrbitFinset_subset_betaEqFinset hy),
    card_betaEqFinset_fin, card_permOrbitFinset hy]
/-- `permOrbitFinset y` is $\mathfrak{S}_\ell$-invariant. -/
theorem comp_mem_permOrbitFinset_iff {l h : ℕ} (π : Equiv.Perm (Fin l)) (y z : Fin h → Fin l) :
    π ∘ z ∈ permOrbitFinset y ↔ z ∈ permOrbitFinset y := by
  simp only [mem_permOrbitFinset_iff]
  refine ⟨fun ⟨σ, hσ⟩ => ⟨π.symm * σ, funext fun r => ?_⟩,
    fun ⟨σ, hσ⟩ => ⟨π * σ, by rw [← hσ]; rfl⟩⟩
  simpa [Function.comp_apply, Equiv.Perm.mul_apply] using congrArg π.symm (congrFun hσ r)
/-- For $1 \le \ell \le h$, $\ell! \le s(h, \ell)$. -/
theorem factorial_le_surjCount {l h : ℕ} (hl : 1 ≤ l) (hlh : l ≤ h) :
    l.factorial ≤ surjCount h l := by
  have hy := (mem_betaEqFinset _).mp (baseSurjTuple_mem_betaEqFinset hl hlh)
  rw [← card_permOrbitFinset hy, ← card_betaEqFinset_fin]
  exact Finset.card_le_card (permOrbitFinset_subset_betaEqFinset hy)
/-- For $2 \le \ell < h$, $\ell! < s(h, \ell)$. -/
theorem factorial_lt_surjCount {l h : ℕ} (hl : 2 ≤ l) (hlh : l < h) :
    l.factorial < surjCount h l := by
  classical
  have hl1 : 1 ≤ l := by omega
  let y₀ : Fin h → Fin l := baseSurjTuple hl1
  have hy₀ := (mem_betaEqFinset _).mp (baseSurjTuple_mem_betaEqFinset hl1 hlh.le)
  let y₁ : Fin h → Fin l := fun r => if hr : r.val < l then ⟨r.val, hr⟩ else ⟨1, hl⟩
  have hy₁_mem : y₁ ∈ betaEqFinset l h (Fin l) := by
    rw [mem_betaEqFinset]; simpa [Fintype.card_fin] using (mem_betaEq_card_iff_surjective y₁).mpr
      fun j => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hlh.le⟩, by simp [y₁, j.isLt]⟩
  have hy₁_not : y₁ ∉ permOrbitFinset y₀ := fun horb => by
    obtain ⟨π, hπ⟩ := (mem_permOrbitFinset_iff y₀ y₁).mp horb
    let r₀ : Fin h := ⟨0, by omega⟩; let r₁ : Fin h := ⟨l, hlh⟩; have hl0 : 0 < l := by omega
    have h1 : y₁ r₀ = y₁ r₁ := by
      rw [← hπ]; exact congrArg π (by simp [y₀, baseSurjTuple, r₀, r₁, hl0])
    have h0v : (y₁ r₀).val = 0 := by simp [y₁, r₀, hl0]
    have h1v : (y₁ r₁).val = 1 := by simp [y₁, r₁]
    omega
  have hpos := Finset.card_pos.mpr ⟨y₁, Finset.mem_sdiff.mpr ⟨hy₁_mem, hy₁_not⟩⟩
  rw [card_sdiff_permOrbitFinset hy₀] at hpos; omega

end PermActionAndFreeOrbit

section EquivariantTraceConstruction

private theorem card_tupleImage_of_mem_betaEq {α : Type*} {m n : ℕ} {x : Fin n → α}
    (hx : x ∈ betaEq m n α) : #(tupleImage x) = m := by
  rw [← tupleCard_def]; exact (mem_betaEq_iff x).mp hx
private noncomputable def tuplePerm {k l : ℕ} {x : Fin l → Fin k}
    (hx : x ∈ betaEq l l (Fin k)) : Equiv.Perm (Fin l) :=
  let hS := card_tupleImage_of_mem_betaEq hx
  let f : Fin l → Fin l := fun j =>
    ((tupleImage x).orderIsoOfFin hS).symm ⟨x j, (mem_tupleImage x (x j)).mpr ⟨j, rfl⟩⟩
  have hf_inj : Function.Injective f := fun _ _ heq => ((mem_betaEq_self_iff_injective x).mp hx)
    (congrArg Subtype.val (((tupleImage x).orderIsoOfFin hS).symm.injective heq))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
private theorem orderEmbOfFin_tuplePerm_apply {k l : ℕ} {x : Fin l → Fin k}
    (hx : x ∈ betaEq l l (Fin k)) (j : Fin l) :
    (tupleImage x).orderEmbOfFin (card_tupleImage_of_mem_betaEq hx) (tuplePerm hx j) = x j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  change (((tupleImage x).orderIsoOfFin (card_tupleImage_of_mem_betaEq hx))
    (((tupleImage x).orderIsoOfFin (card_tupleImage_of_mem_betaEq hx)).symm
      ⟨x j, (mem_tupleImage x (x j)).mpr ⟨j, rfl⟩⟩) : Fin k) = x j
  rw [OrderIso.apply_symm_apply]
private theorem tupleImage_comp_perm {α : Type*} {l : ℕ} (x : Fin l → α) (σ : Equiv.Perm (Fin l)) :
    tupleImage (x ∘ σ) = tupleImage x := by
  ext a; simp only [mem_tupleImage, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
private theorem tuplePerm_comp_perm {k l : ℕ} {x : Fin l → Fin k}
    (hx : x ∈ betaEq l l (Fin k)) (σ : Equiv.Perm (Fin l)) :
    tuplePerm ((mem_betaEq_self_iff_injective (x ∘ σ)).mpr
      (((mem_betaEq_self_iff_injective x).mp hx).comp σ.injective)) = tuplePerm hx * σ := by
  let hxσ := (mem_betaEq_self_iff_injective (x ∘ σ)).mpr
    (((mem_betaEq_self_iff_injective x).mp hx).comp σ.injective)
  have hemb : ⇑((tupleImage (x ∘ σ)).orderEmbOfFin (card_tupleImage_of_mem_betaEq hxσ)) =
      ⇑((tupleImage x).orderEmbOfFin (card_tupleImage_of_mem_betaEq hx)) :=
    Finset.orderEmbOfFin_unique (card_tupleImage_of_mem_betaEq hx)
      (fun j => by rw [← tupleImage_comp_perm x σ]; exact Finset.orderEmbOfFin_mem _ _ j)
      ((tupleImage (x ∘ σ)).orderEmbOfFin _).strictMono
  refine Equiv.ext fun j =>
    ((tupleImage x).orderEmbOfFin (card_tupleImage_of_mem_betaEq hx)).injective ?_
  have h1 := orderEmbOfFin_tuplePerm_apply hxσ j; rw [congrFun hemb (tuplePerm hxσ j)] at h1
  rw [h1, Function.comp_apply, ← orderEmbOfFin_tuplePerm_apply hx (σ j), Equiv.Perm.mul_apply]
private theorem eq_of_tupleImage_eq_and_tuplePerm_eq {k l : ℕ} {x₁ x₂ : Fin l → Fin k}
    (hx₁ : x₁ ∈ betaEq l l (Fin k)) (hx₂ : x₂ ∈ betaEq l l (Fin k))
    (himg : tupleImage x₁ = tupleImage x₂) (hπ : tuplePerm hx₁ = tuplePerm hx₂) : x₁ = x₂ := by
  have hemb : ⇑((tupleImage x₁).orderEmbOfFin (card_tupleImage_of_mem_betaEq hx₁)) =
      ⇑((tupleImage x₂).orderEmbOfFin (card_tupleImage_of_mem_betaEq hx₂)) :=
    Finset.orderEmbOfFin_unique (card_tupleImage_of_mem_betaEq hx₂)
      (fun j => by rw [← himg]; exact Finset.orderEmbOfFin_mem _ _ j)
      ((tupleImage x₁).orderEmbOfFin _).strictMono
  refine funext fun j => ?_
  rw [← orderEmbOfFin_tuplePerm_apply hx₁ j, ← orderEmbOfFin_tuplePerm_apply hx₂ j, hπ]
  exact congrFun hemb (tuplePerm hx₂ j)

/-- First equivariant trace component mapping `x ∈ betaEq l l (Fin k)` to
`permTraceSet (tuplePerm hx).symm (F (tupleImage x))` and non-injective tuples to `∅`. -/
noncomputable def higherTraceT1 {k l h : ℕ} (F : Finset (Fin k) → Finset (Fin h → Fin l))
    (x : Fin l → Fin k) : Set (Fin h → Fin l) := by
  classical exact if hx : x ∈ betaEq l l (Fin k) then
    permTraceSet (tuplePerm hx).symm (F (tupleImage x) : Set (Fin h → Fin l)) else ∅
/-- Second equivariant trace component mapping `x ∈ betaEq l l (Fin k)` to the singleton
`{(tuplePerm hx).symm ∘ y₀}` and non-injective tuples to `∅`. -/
noncomputable def higherTraceT2 {k l h : ℕ} (y₀ : Fin h → Fin l) (x : Fin l → Fin k) :
    Set (Fin h → Fin l) := by
  classical exact if hx : x ∈ betaEq l l (Fin k) then {(tuplePerm hx).symm ∘ y₀} else ∅
/-- Combined equivariant trace map `higherTraceT1 F x ∪ higherTraceT2 y₀ x`. -/
noncomputable def higherTraceT {k l h : ℕ} (y₀ : Fin h → Fin l)
    (F : Finset (Fin k) → Finset (Fin h → Fin l)) (x : Fin l → Fin k) : Set (Fin h → Fin l) :=
  higherTraceT1 F x ∪ higherTraceT2 y₀ x
/-- Membership in `higherTraceT` decomposes into `higherTraceT1` or `higherTraceT2`. -/
@[simp] theorem mem_higherTraceT_iff {k l h : ℕ} (y₀ : Fin h → Fin l)
    (F : Finset (Fin k) → Finset (Fin h → Fin l)) (x : Fin l → Fin k) (i : Fin h → Fin l) :
    i ∈ higherTraceT y₀ F x ↔ i ∈ higherTraceT1 F x ∨ i ∈ higherTraceT2 y₀ x := by rfl
/-- Equivariance of `higherTraceT1`: for `x ∈ betaEq l l (Fin k)` and `π : Equiv.Perm (Fin l)`,
`higherTraceT1 F (x ∘ π) = permTraceSet π.symm (higherTraceT1 F x)`. -/
theorem higherTraceT1_comp_perm {k l h : ℕ} (F : Finset (Fin k) → Finset (Fin h → Fin l))
    {x : Fin l → Fin k} (hx : x ∈ betaEq l l (Fin k)) (π : Equiv.Perm (Fin l)) :
    higherTraceT1 F (x ∘ π) = permTraceSet π.symm (higherTraceT1 F x) := by
  classical
  have hxπ := (mem_betaEq_self_iff_injective (x ∘ π)).mpr
    (((mem_betaEq_self_iff_injective x).mp hx).comp π.injective)
  ext i; simp only [higherTraceT1, hx, hxπ, ↓reduceDIte, mem_permTraceSet_iff, Equiv.symm_symm,
    tupleImage_comp_perm, tuplePerm_comp_perm hx π]; rfl
/-- Equivariance of `higherTraceT2`: for `x ∈ betaEq l l (Fin k)` and `π : Equiv.Perm (Fin l)`,
`higherTraceT2 y₀ (x ∘ π) = permTraceSet π.symm (higherTraceT2 y₀ x)`. -/
theorem higherTraceT2_comp_perm {k l h : ℕ} (y₀ : Fin h → Fin l) {x : Fin l → Fin k}
    (hx : x ∈ betaEq l l (Fin k)) (π : Equiv.Perm (Fin l)) :
    higherTraceT2 y₀ (x ∘ π) = permTraceSet π.symm (higherTraceT2 y₀ x) := by
  classical
  have hxπ := (mem_betaEq_self_iff_injective (x ∘ π)).mpr
    (((mem_betaEq_self_iff_injective x).mp hx).comp π.injective)
  ext i; simp only [higherTraceT2, hx, hxπ, ↓reduceDIte, mem_permTraceSet_iff, Equiv.symm_symm,
    Set.mem_singleton_iff, tuplePerm_comp_perm hx π]
  have hmul : ∀ b : Fin l, ((tuplePerm hx * π).symm b) = π.symm ((tuplePerm hx).symm b) :=
    fun b => (tuplePerm hx * π).injective (by simp [Equiv.Perm.mul_apply])
  refine ⟨fun hi => funext fun r => by rw [hi]; simp [Function.comp_apply, hmul],
    fun hi => funext fun r => ?_⟩
  have hr := congrFun hi r; simp only [Function.comp_apply] at hr ⊢; rw [hmul, ← hr]; simp
/-- If `1 ≤ l`, `y₀ ∈ betaEq l h (Fin l)`, and `F` maps `l`-element subsets of `Fin k` into
inclusion-incomparable subsets of `betaEqFinset l h (Fin l) \ permOrbitFinset y₀`, then
`rhoFromT (higherTraceT y₀ F)` is hereditarily `l`-rigid. -/
theorem isHereditarilyLRigid_rhoFromT_higherTraceT {k l h : ℕ} (hl : 1 ≤ l)
    {y₀ : Fin h → Fin l} (hy₀ : y₀ ∈ betaEq l h (Fin l))
    (F : Finset (Fin k) → Finset (Fin h → Fin l))
    (hF_sub : ∀ S ∈ powersetCard l (Finset.univ : Finset (Fin k)),
      F S ⊆ betaEqFinset l h (Fin l) \ permOrbitFinset y₀)
    (hF_anti : ∀ S₁ ∈ powersetCard l (Finset.univ : Finset (Fin k)),
      ∀ S₂ ∈ powersetCard l (Finset.univ : Finset (Fin k)), F S₁ ⊆ F S₂ → S₁ = S₂) :
    IsHereditarilyLRigid l (rhoFromT (higherTraceT y₀ F)) := by
  classical
  have hy₀_surj : Function.Surjective y₀ := (tupleCard_eq_card_iff_surjective y₀).mp
    (by rw [Fintype.card_fin]; exact (mem_betaEq_iff y₀).mp hy₀)
  refine isHereditarilyLRigid_rhoFromT hl (higherTraceT y₀ F) ?_ (fun x hx π i => by
    simp only [mem_higherTraceT_iff, higherTraceT1_comp_perm F hx π,
      higherTraceT2_comp_perm y₀ hx π, mem_permTraceSet_iff, Equiv.symm_symm]) ?_
  · intro x hx i hi
    have hS := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_tupleImage_of_mem_betaEq hx⟩
    simp only [mem_higherTraceT_iff, higherTraceT1, higherTraceT2, hx, ↓reduceDIte,
      mem_permTraceSet_iff, Equiv.symm_symm, Finset.mem_coe, Set.mem_singleton_iff] at hi
    rcases hi with hi1 | rfl
    · have hmem := (Finset.mem_sdiff.mp (hF_sub _ hS hi1)).1
      rw [mem_betaEqFinset, mem_betaEq_iff,
        tupleCard_comp_eq_of_injective (tuplePerm hx).injective] at hmem
      exact (mem_betaEq_iff i).mpr hmem
    · rw [mem_betaEq_iff, tupleCard_comp_eq_of_injective (tuplePerm hx).symm.injective]
      exact (mem_betaEq_iff y₀).mp hy₀
  · intro x₁ hx₁ x₂ hx₂ hsub
    have hS₁ := Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, card_tupleImage_of_mem_betaEq hx₁⟩
    have hS₂ := Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, card_tupleImage_of_mem_betaEq hx₂⟩
    have hz₁_mem : (tuplePerm hx₁).symm ∘ y₀ ∈ higherTraceT y₀ F x₂ :=
      hsub (Or.inr (by simp [higherTraceT2, hx₁]))
    simp only [mem_higherTraceT_iff, higherTraceT1, higherTraceT2, hx₂, ↓reduceDIte,
      mem_permTraceSet_iff, Equiv.symm_symm, Finset.mem_coe, Set.mem_singleton_iff] at hz₁_mem
    have hπ_eq : tuplePerm hx₁ = tuplePerm hx₂ := by
      rcases hz₁_mem with hz_in_F₂ | hz_eq
      · exact False.elim ((Finset.mem_sdiff.mp (hF_sub _ hS₂ hz_in_F₂)).2
          ((mem_permOrbitFinset_iff y₀ _).mpr ⟨tuplePerm hx₂ * (tuplePerm hx₁).symm, rfl⟩))
      · exact Equiv.symm_bijective.injective (comp_perm_injective_of_surjective hy₀_surj hz_eq)
    have hF_le : F (tupleImage x₁) ⊆ F (tupleImage x₂) := fun j hj => by
      have hcomp : tuplePerm hx₁ ∘ ((tuplePerm hx₁).symm ∘ j) = j := funext fun r => by simp
      have hi_in : (tuplePerm hx₁).symm ∘ j ∈ higherTraceT y₀ F x₂ := hsub (Or.inl (by
        simp only [higherTraceT1, hx₁, ↓reduceDIte, mem_permTraceSet_iff, Equiv.symm_symm,
          Finset.mem_coe, hcomp]; exact hj))
      simp only [mem_higherTraceT_iff, higherTraceT1, higherTraceT2, hx₂, ↓reduceDIte,
        mem_permTraceSet_iff, Equiv.symm_symm, Finset.mem_coe, Set.mem_singleton_iff, ← hπ_eq,
        hcomp] at hi_in
      rcases hi_in with hi1 | hi2
      · exact hi1
      · have hj_eq : j = y₀ := by rw [← hcomp, hi2]; exact funext fun r => by simp
        exact False.elim ((Finset.mem_sdiff.mp (hF_sub _ hS₁ hj)).2
          (hj_eq ▸ (mem_permOrbitFinset_iff y₀ y₀).mpr ⟨1, rfl⟩))
    exact eq_of_tupleImage_eq_and_tuplePerm_eq hx₁ hx₂ (hF_anti _ hS₁ _ hS₂ hF_le) hπ_eq
private theorem exists_finset_isHereditarilyLRigid_of_choose_le {k l h : ℕ} (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hlh : l ≤ h) (hbound : k.choose l ≤
      (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2)) :
    ∃ R : Finset (Fin h → Fin k), R.Nonempty ∧ IsHereditarilyLRigid l (R : Set (Fin h → Fin k)) ∧
      k.choose l * ((surjCount h l - l.factorial) / 2) ≤ #R := by
  classical
  have hl1 : 1 ≤ l := by omega
  let y₀ : Fin h → Fin l := baseSurjTuple hl1
  have hy₀ := (mem_betaEqFinset _).mp (baseSurjTuple_mem_betaEqFinset hl1 hlh)
  let m := (surjCount h l - l.factorial) / 2
  let domF := powersetCard l (Finset.univ : Finset (Fin k))
  let codF := powersetCard m (betaEqFinset l h (Fin l) \ permOrbitFinset y₀)
  have hcard_le : #domF ≤ #codF := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_powersetCard,
      card_sdiff_permOrbitFinset hy₀]; exact hbound
  let emb : domF → codF := fun S =>
    (Finset.equivFin codF).symm (Fin.castLE hcard_le (Finset.equivFin domF S))
  have hemb_inj : Function.Injective emb := (Finset.equivFin codF).symm.injective.comp
    ((Fin.castLE_injective hcard_le).comp (Finset.equivFin domF).injective)
  let F : Finset (Fin k) → Finset (Fin h → Fin l) := fun S =>
    if hS : S ∈ domF then (emb ⟨S, hS⟩).1 else ∅
  let ρ : Set (Fin h → Fin k) := rhoFromT (higherTraceT y₀ F)
  let R : Finset (Fin h → Fin k) := Finset.univ.filter fun u => u ∈ ρ
  have hR_coe : (R : Set (Fin h → Fin k)) = ρ := by ext u; simp [R]
  have hrig : IsHereditarilyLRigid l ρ := isHereditarilyLRigid_rhoFromT_higherTraceT hl1 hy₀ F
    (fun S hS => by
      dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true hS)]
      exact (Finset.mem_powersetCard.mp (emb ⟨S, hS⟩).2).1)
    (fun S₁ hS₁ S₂ hS₂ hsub => by
      dsimp only [F] at hsub
      rw [dite_eq_left_of_eq_true (eq_true hS₁), dite_eq_left_of_eq_true (eq_true hS₂)] at hsub
      have hc₁ := (Finset.mem_powersetCard.mp (emb ⟨S₁, hS₁⟩).2).2
      have hc₂ := (Finset.mem_powersetCard.mp (emb ⟨S₂, hS₂⟩).2).2
      exact congrArg Subtype.val (hemb_inj (Subtype.ext
        (Finset.eq_of_subset_of_card_le hsub (by omega)))))
  have hR_ne : R.Nonempty := ⟨fun _ => ⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (mem_rhoFromT_iff _ _).mpr (Or.inl ((mem_betaLT_iff _).mpr (by
      have hsub_c : tupleImage (fun _ : Fin h => (⟨0, hk⟩ : Fin k)) ⊆ {⟨0, hk⟩} := fun a ha => by
        obtain ⟨_, rfl⟩ := (mem_tupleImage _ a).mp ha; exact Finset.mem_singleton_self _
      have hle1 := (Finset.card_le_card hsub_c).trans (by simp : #({(⟨0, hk⟩ : Fin k)}) ≤ 1)
      rw [tupleCard_def]; omega)))⟩⟩
  let xOf : ∀ {S : Finset (Fin k)}, S ∈ domF → (Fin l → Fin k) := fun {S} hS j =>
    S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2 j
  have hxOf : ∀ {S : Finset (Fin k)} (hS : S ∈ domF), xOf hS ∈ betaEq l l (Fin k) := fun {S} hS =>
    (mem_betaEq_self_iff_injective _).mpr
      (S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2).injective
  let x' : ∀ {S : Finset (Fin k)}, S ∈ domF → (Fin l → Fin k) := fun {S} hS =>
    xOf hS ∘ (tuplePerm (hxOf hS)).symm
  have hx'_inj : ∀ {S : Finset (Fin k)} (hS : S ∈ domF), Function.Injective (x' hS) := fun {S} hS =>
    ((mem_betaEq_self_iff_injective (xOf hS)).mp (hxOf hS)).comp
      (tuplePerm (hxOf hS)).symm.injective
  let pairs : Finset (Σ _ : Finset (Fin k), Fin h → Fin l) := domF.sigma F
  have hpairs_card : #pairs = k.choose l * m := by
    have hconst : ∀ S ∈ domF, #(F S) = m := fun S hS => by
      dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true hS)]
      exact (Finset.mem_powersetCard.mp (emb ⟨S, hS⟩).2).2
    rw [Finset.card_sigma, Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let buildTuple : (Σ _ : Finset (Fin k), Fin h → Fin l) → (Fin h → Fin k) := fun p =>
    if hS : p.1 ∈ domF then x' hS ∘ p.2 else fun _ => ⟨0, hk⟩
  have himg_xOf : ∀ {S : Finset (Fin k)} (hS : S ∈ domF), tupleImage (xOf hS) = S := fun {S} hS =>
    Finset.eq_of_subset_of_card_le
      (fun a ha => by obtain ⟨j, rfl⟩ := (mem_tupleImage _ a).mp ha; exact S.orderEmbOfFin_mem _ j)
      (by rw [(Finset.mem_powersetCard.mp hS).2, card_tupleImage_of_mem_betaEq (hxOf hS)])
  have hbuild_mem : ∀ p ∈ pairs, buildTuple p ∈ R := by
    rintro ⟨S, i⟩ hp; obtain ⟨hS, hiF⟩ := Finset.mem_sigma.mp hp; dsimp only at hS hiF
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_rhoFromT_iff _ _).mpr (Or.inr
      ⟨xOf hS, hxOf hS, (mem_hatTrace_iff _ _ _).mpr ⟨(tuplePerm (hxOf hS)).symm ∘ i, Or.inl ?_,
        by dsimp only [buildTuple, x']; rw [dite_eq_left_of_eq_true (eq_true hS)]; rfl⟩⟩)⟩
    have hcomp : tuplePerm (hxOf hS) ∘ ((tuplePerm (hxOf hS)).symm ∘ i) = i :=
      funext fun r => by simp
    simp only [higherTraceT1, hxOf hS, ↓reduceDIte, mem_permTraceSet_iff, Equiv.symm_symm, hcomp,
      himg_xOf hS, Finset.mem_coe]; exact hiF
  have hbuild_inj : Set.InjOn buildTuple (pairs : Set _) := by
    rintro ⟨S₁, i₁⟩ hp₁ ⟨S₂, i₂⟩ hp₂ heq
    obtain ⟨hS₁, hi₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨hS₂, hi₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)
    dsimp only at hS₁ hi₁ hS₂ hi₂; dsimp only [buildTuple] at heq
    rw [dite_eq_left_of_eq_true (eq_true hS₁), dite_eq_left_of_eq_true (eq_true hS₂)] at heq
    have himg_eq : ∀ {S : Finset (Fin k)} (hS : S ∈ domF) {i : Fin h → Fin l}, i ∈ F S →
        tupleImage (x' hS ∘ i) = S := fun {S} hS {i} hi => by
      dsimp only [F] at hi; rw [dite_eq_left_of_eq_true (eq_true hS)] at hi
      have hb : tupleCard i = l := (mem_betaEq_iff i).mp ((mem_betaEqFinset i).mp
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (emb ⟨S, hS⟩).2).1 hi)).1)
      refine Finset.eq_of_subset_of_card_le
        (fun a ha => by
          obtain ⟨r, rfl⟩ := (mem_tupleImage _ a).mp ha
          dsimp only [Function.comp_apply, x', xOf]; exact S.orderEmbOfFin_mem _ _)
        (by rw [← tupleCard_def, tupleCard_comp_eq_of_injective (hx'_inj hS),
          (Finset.mem_powersetCard.mp hS).2, hb])
    have hS_eq : S₁ = S₂ := by rw [← himg_eq hS₁ hi₁, ← himg_eq hS₂ hi₂, heq]
    subst hS_eq; exact Sigma.ext rfl (heq_of_eq (funext fun r => hx'_inj hS₁ (congrFun heq r)))
  refine ⟨R, hR_ne, hR_coe.symm ▸ hrig, ?_⟩
  rw [← hpairs_card, ← Finset.card_image_of_injOn hbuild_inj]
  exact Finset.card_le_card fun u hu => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu; exact hbuild_mem p hp
/-- If `1 ≤ k`, `2 ≤ l ≤ h`, and `k.choose l` is at most the central binomial coefficient of
`surjCount h l - l.factorial`, then there exists a non-empty `h`-ary hereditarily `l`-rigid
relation on `Fin k`. -/
theorem exists_isHereditarilyLRigid_of_choose_le {k l h : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hlh : l ≤ h) (hbound : k.choose l ≤
      (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2)) :
    ∃ ρ : Set (Fin h → Fin k), ρ.Nonempty ∧ IsHereditarilyLRigid l ρ := by
  obtain ⟨R, hR_ne, hrig, _⟩ := exists_finset_isHereditarilyLRigid_of_choose_le hk hl hlh hbound
  exact ⟨(R : Set (Fin h → Fin k)), Finset.coe_nonempty.mpr hR_ne, hrig⟩
private theorem surjCount_one_right {h : ℕ} (hh : 1 ≤ h) : surjCount h 1 = 1 := by
  have hsum := surjCount_eq_alternating_sum hh 1
  rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton] at hsum
  norm_num at hsum; exact_mod_cast hsum
/-- For $2 \le k$ and $1 \le \ell < h$, if
$k^{\underline{\ell}} \le \binom{s(h, \ell) - \ell!}{\lfloor (s(h, \ell) - \ell!)/2 \rfloor}$, then
there exists a non-empty $h$-ary hereditarily $\ell$-rigid relation on `Fin k`. -/
theorem exists_isHereditarilyLRigid_of_descFactorial_le {k l h : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    (hlh : l < h) (hbound : k.descFactorial l ≤
      (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2)) :
    ∃ ρ : Set (Fin h → Fin k), ρ.Nonempty ∧ IsHereditarilyLRigid l ρ := by
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rw [Nat.descFactorial_one, surjCount_one_right (by omega), Nat.factorial_one] at hbound
    norm_num at hbound; omega
  · exact exists_isHereditarilyLRigid_of_choose_le (by omega) hl2 hlh.le
      ((Nat.choose_le_descFactorial k l).trans hbound)
end EquivariantTraceConstruction

section MaxRigidDomainAndAsymptotics
/-- Domain sizes $k \ge \max(2, \ell)$ admitting a non-empty $h$-ary hereditarily $\ell$-rigid
relation on `Fin k`. -/
def rigidDomainSizes (l h : ℕ) : Set ℕ :=
  {k : ℕ | 2 ≤ k ∧ l ≤ k ∧ ∃ ρ : Set (Fin h → Fin k), ρ.Nonempty ∧ IsHereditarilyLRigid l ρ}
/-- Membership characterization for `rigidDomainSizes`. -/
@[simp] theorem mem_rigidDomainSizes_iff (k l h : ℕ) : k ∈ rigidDomainSizes l h ↔
    2 ≤ k ∧ l ≤ k ∧ ∃ ρ : Set (Fin h → Fin k), ρ.Nonempty ∧ IsHereditarilyLRigid l ρ := by rfl
/-- Supremum `sSup (rigidDomainSizes l h)` of domain sizes `k` admitting a non-empty `h`-ary
hereditarily `l`-rigid relation on `Fin k`. -/
noncomputable def maxRigidDomainSize (l h : ℕ) : ℕ := sSup (rigidDomainSizes l h)
/-- Definitional unfolding of `maxRigidDomainSize`. -/
theorem maxRigidDomainSize_def (l h : ℕ) :
    maxRigidDomainSize l h = sSup (rigidDomainSizes l h) := by rfl
/-- For $2 \le \ell \le h$, $k = \ell$ belongs to `rigidDomainSizes l h`. -/
theorem self_mem_rigidDomainSizes {l h : ℕ} (hl : 2 ≤ l) (hlh : l ≤ h) :
    l ∈ rigidDomainSizes l h := by
  refine ⟨hl, le_rfl, exists_isHereditarilyLRigid_of_choose_le (by omega) hl hlh ?_⟩
  rw [Nat.choose_self]; exact Nat.choose_pos (Nat.div_le_self _ 2)
/-- For $2 \le \ell \le h$, `rigidDomainSizes l h` is non-empty. -/
theorem rigidDomainSizes_nonempty {l h : ℕ} (hl : 2 ≤ l) (hlh : l ≤ h) :
    (rigidDomainSizes l h).Nonempty := by exact ⟨l, self_mem_rigidDomainSizes hl hlh⟩
/-- For $1 \le \ell$, `rigidDomainSizes l h` is bounded above. -/
theorem rigidDomainSizes_bddAbove {l : ℕ} (hl : 1 ≤ l) (h : ℕ) :
    BddAbove (rigidDomainSizes l h) := by
  refine ⟨(surjCount h l).choose (surjCount h l / 2) + l, fun k ⟨_, hlk, _, _, hrig⟩ => ?_⟩
  have hdesc := descFactorial_le_centralBinom_surjCount hrig
  have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel hl).symm
  conv_lhs at hdesc => rw [hl_eq, Nat.descFactorial_succ]
  have hpos : 1 ≤ k.descFactorial (l - 1) := Nat.descFactorial_pos.mpr (by omega)
  have hle := Nat.le_mul_of_pos_right (k - (l - 1)) hpos; omega
/-- For $2 \le \ell \le h$, `maxRigidDomainSize l h` lies in `rigidDomainSizes l h`. -/
theorem maxRigidDomainSize_mem {l h : ℕ} (hl : 2 ≤ l) (hlh : l ≤ h) :
    maxRigidDomainSize l h ∈ rigidDomainSizes l h := by
  exact Nat.sSup_mem (rigidDomainSizes_nonempty hl hlh) (rigidDomainSizes_bddAbove (by omega) h)
/-- Every $k \in \mathrm{rigidDomainSizes}\,l\,h$ is at most `maxRigidDomainSize l h`. -/
theorem le_maxRigidDomainSize {k l h : ℕ} (hl : 1 ≤ l) (hk : k ∈ rigidDomainSizes l h) :
    k ≤ maxRigidDomainSize l h := by exact le_csSup (rigidDomainSizes_bddAbove hl h) hk
private theorem surjCount_three_right {h : ℕ} (hh : 1 ≤ h) :
    (surjCount h 3 : ℤ) = 3 ^ h - 3 * 2 ^ h + 3 := by
  have hsum := surjCount_eq_alternating_sum hh 3
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide] at hsum
  norm_num [Nat.choose] at hsum; linarith
/-- At $\ell = 3$ and $h = 4$, $s(4, 3) = 36$ and `maxRigidDomainSize 3 4` is strictly less than
$\binom{s(4, 3) - 3!}{(s(4, 3) - 3!)/2} = 155117520$. -/
theorem not_lower_le_maxRigidDomainSize_three_four :
    surjCount 4 3 = 36 ∧
      (surjCount 4 3 - Nat.factorial 3).choose ((surjCount 4 3 - Nat.factorial 3) / 2) =
        155117520 ∧ maxRigidDomainSize 3 4 <
        (surjCount 4 3 - Nat.factorial 3).choose ((surjCount 4 3 - Nat.factorial 3) / 2) := by
  have hs : surjCount 4 3 = 36 := by have := surjCount_three_right (by omega : 1 ≤ 4); omega
  have hlow : (36 - Nat.factorial 3).choose ((36 - Nat.factorial 3) / 2) = 155117520 := by
    norm_num [Nat.factorial, Nat.choose]
  have hupp : (36 : ℕ).choose (36 / 2) = 9075135300 := by norm_num [Nat.choose]
  refine ⟨hs, by rwa [hs], ?_⟩; rw [hs, hlow]
  obtain ⟨_, _, _, _, hrig⟩ := maxRigidDomainSize_mem (by omega : 2 ≤ 3) (by omega : 3 ≤ 4)
  have hdesc := descFactorial_le_centralBinom_surjCount hrig; rw [hs, hupp] at hdesc
  by_contra hge
  have hprod : 2085 * (2086 * 2087) ≤ (maxRigidDomainSize 3 4).descFactorial 3 := by
    rw [Nat.descFactorial_succ _ 2, Nat.descFactorial_succ _ 1, Nat.descFactorial_one]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  omega
private theorem centralBinom_succ_le_four_mul (m : ℕ) :
    (2 * (m + 1)).choose (m + 1) ≤ 4 * (2 * m).choose m := by
  have hrec := Nat.succ_mul_centralBinom_succ m
  simp only [Nat.centralBinom_eq_two_mul_choose] at hrec
  exact Nat.le_of_mul_le_mul_left (by rw [hrec]; nlinarith : (m + 1) * _ ≤ (m + 1) * _)
    (Nat.succ_pos m)
private theorem six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = (n - 2) * ((n - 1) * n) := by
  have hd := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
  rwa [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ n 2,
    Nat.descFactorial_succ n 1, Nat.descFactorial_one] at hd
/-- At $\ell = 3$ and $h = 6$, there exists a non-empty `6`-ary hereditarily `3`-rigid relation
`R` on `Fin k` (`k ≥ 3`) whose cardinality `#R` strictly exceeds $\binom{540}{270}$. -/
theorem exists_rigid_relation_card_gt_upper_bound :
    ∃ (k : ℕ) (R : Finset (Fin 6 → Fin k)), 3 ≤ k ∧ R.Nonempty ∧
      IsHereditarilyLRigid 3 (R : Set (Fin 6 → Fin k)) ∧
      (surjCount 6 3).choose (surjCount 6 3 / 2) < #R := by
  have hs : surjCount 6 3 = 540 := by have := surjCount_three_right (by omega : 1 ≤ 6); omega
  let L : ℕ := (540 - Nat.factorial 3).choose ((540 - Nat.factorial 3) / 2)
  have hL_eq : L = (2 * 267).choose 267 := by norm_num [L, Nat.factorial]
  have hU_le : (540 : ℕ).choose (540 / 2) ≤ 64 * L := by
    have h1 := centralBinom_succ_le_four_mul 267; have h2 := centralBinom_succ_le_four_mul 268
    have h3 := centralBinom_succ_le_four_mul 269; norm_num only at h1 h2 h3 hL_eq ⊢; omega
  let A : Set ℕ := {k : ℕ | k.choose 3 ≤ L}
  have h6_mem : 6 ∈ A := by
    change (6 : ℕ).choose 3 ≤ L
    have hmid : (534 : ℕ) ≤ (534 : ℕ).choose (534 / 2) := by simpa using Nat.choose_le_middle 1 534
    have hL534 : L = (534 : ℕ).choose (534 / 2) := by norm_num [L, Nat.factorial]
    have h6 : (6 : ℕ).choose 3 = 20 := by decide
    omega
  have hA_bdd : BddAbove A := ⟨L + 3, fun k hk => by
    by_contra hgt; change k.choose 3 ≤ L at hk; have h6k := six_mul_choose_three k
    have := Nat.mul_le_mul (by omega : L + 2 ≤ k - 2)
      (Nat.mul_le_mul (by omega : 3 ≤ k - 1) (by omega : 4 ≤ k)); omega⟩
  let k₀ : ℕ := sSup A
  have hk₀_mem : k₀.choose 3 ≤ L := Nat.sSup_mem ⟨6, h6_mem⟩ hA_bdd
  have hk₀_ge : 6 ≤ k₀ := le_csSup hA_bdd h6_mem
  have hk₀_succ : L < (k₀ + 1).choose 3 := by
    by_contra hle; push Not at hle; have := le_csSup hA_bdd hle; omega
  have hchoose_dbl : (k₀ + 1).choose 3 ≤ 2 * k₀.choose 3 := by
    have h1 := six_mul_choose_three (k₀ + 1); have h2 := six_mul_choose_three k₀
    have hmul : (k₀ + 1 - 2) * ((k₀ + 1 - 1) * (k₀ + 1)) ≤ 2 * ((k₀ - 2) * ((k₀ - 1) * k₀)) := by
      rw [show k₀ + 1 - 2 = k₀ - 1 by omega, show k₀ + 1 - 1 = k₀ by omega]
      calc (k₀ - 1) * (k₀ * (k₀ + 1)) = (k₀ + 1) * ((k₀ - 1) * k₀) := by ring
        _ ≤ (2 * (k₀ - 2)) * ((k₀ - 1) * k₀) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((k₀ - 2) * ((k₀ - 1) * k₀)) := by ring
    omega
  obtain ⟨R, hR_ne, hrig, hcard⟩ := exists_finset_isHereditarilyLRigid_of_choose_le
    (k := k₀) (l := 3) (h := 6) (by omega) (by omega) (by omega) (by rwa [hs])
  refine ⟨k₀, R, by omega, hR_ne, hrig, ?_⟩
  rw [hs, show (540 - Nat.factorial 3) / 2 = 267 by norm_num [Nat.factorial]] at hcard
  rw [hs]; omega
/-- For `2 ≤ l ≤ h`, `(maxRigidDomainSize l h).descFactorial l` is at most the central binomial
coefficient of `surjCount h l`, while `(maxRigidDomainSize l h + 1).choose l` (and hence
`(maxRigidDomainSize l h + 1).descFactorial l`) strictly exceeds the central binomial coefficient
of `surjCount h l - l.factorial`. -/
theorem maxRigidDomainSize_descFactorial_bounds {l h : ℕ} (hl : 2 ≤ l) (hlh : l ≤ h) :
    (maxRigidDomainSize l h).descFactorial l ≤ (surjCount h l).choose (surjCount h l / 2) ∧
      (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2) <
        (maxRigidDomainSize l h + 1).choose l ∧
      (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2) <
        (maxRigidDomainSize l h + 1).descFactorial l := by
  obtain ⟨_, _, _, _, hrig⟩ := maxRigidDomainSize_mem hl hlh
  have hlow : (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2) <
      (maxRigidDomainSize l h + 1).choose l := by
    by_contra hle; push Not at hle
    obtain ⟨ρ', hρ'ne, hrig'⟩ := exists_isHereditarilyLRigid_of_choose_le (by omega) hl hlh hle
    have := le_maxRigidDomainSize (by omega)
      (⟨by omega, by omega, ρ', hρ'ne, hrig'⟩ : maxRigidDomainSize l h + 1 ∈ rigidDomainSizes l h)
    omega
  exact ⟨descFactorial_le_centralBinom_surjCount hrig, hlow,
    hlow.trans_le (Nat.choose_le_descFactorial _ _)⟩
/-- For all $2 \le \ell \le h$, $\binom{s(h, \ell) - \ell!}{(s(h, \ell) - \ell!)/2} <
r(\ell, h)^{\underline{\ell}} \le \binom{s(h, \ell)}{s(h, \ell)/2}$. -/
theorem maxRigidDomainSize_descFactorial_sandwich {l h : ℕ} (hl : 2 ≤ l) (hlh : l ≤ h) :
    (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2) <
        (maxRigidDomainSize l h).descFactorial l ∧
      (maxRigidDomainSize l h).descFactorial l ≤ (surjCount h l).choose (surjCount h l / 2) := by
  obtain ⟨hupp, hlow, _⟩ := maxRigidDomainSize_descFactorial_bounds hl hlh
  refine ⟨?_, hupp⟩
  set r := maxRigidDomainSize l h
  have hrl : l ≤ r := le_maxRigidDomainSize (by omega) (self_mem_rigidDomainSizes hl hlh)
  rcases eq_or_lt_of_le hl with rfl | hl3
  · rcases eq_or_lt_of_le hlh with rfl | hh3
    · have hs2 : surjCount 2 2 = 2 := by
        have hsum := surjCount_eq_alternating_sum (by omega : 1 ≤ 2) 2
        rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide] at hsum
        norm_num [Nat.choose] at hsum; omega
      rw [hs2, show (2 - Nat.factorial 2).choose ((2 - Nat.factorial 2) / 2) = 1 by decide,
        Nat.descFactorial_succ, Nat.descFactorial_one]
      have : 2 ≤ (r - 1) * r := Nat.mul_le_mul (by omega : 1 ≤ r - 1) hrl
      omega
    · have hs6 : 6 ≤ surjCount h 2 := by
        have hsum := surjCount_eq_alternating_sum (by omega : 1 ≤ h) 2
        rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide] at hsum
        norm_num [Nat.choose] at hsum
        have hpow : (8 : ℤ) ≤ (2 : ℤ) ^ h := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hh3
        omega
      have h3_le : (3 : ℕ).choose 2 ≤
          (surjCount h 2 - Nat.factorial 2).choose ((surjCount h 2 - Nat.factorial 2) / 2) :=
        (show (3 : ℕ).choose 2 ≤ (4 : ℕ).choose 2 by decide).trans
          ((Nat.choose_le_choose 2 (by norm_num [Nat.factorial]; omega)).trans
            (Nat.choose_le_middle 2 _))
      obtain ⟨ρ₃, hρ₃ne, hrig₃⟩ := exists_isHereditarilyLRigid_of_choose_le
        (by omega : 1 ≤ 3) le_rfl hlh h3_le
      have hr3 : 3 ≤ r := le_maxRigidDomainSize (by omega) ⟨by omega, by omega, ρ₃, hρ₃ne, hrig₃⟩
      have hmul : 2 * (surjCount h 2 - Nat.factorial 2).choose
          ((surjCount h 2 - Nat.factorial 2) / 2) < (r + 1).descFactorial 2 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 2 = 2 by decide]
        exact Nat.mul_lt_mul_of_pos_left hlow (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel] at hmul
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have hlin : r + 1 ≤ 2 * (r - 1) := by omega
      nlinarith
  · have hfac : l + 1 ≤ l.factorial := by
      have hsub : 2 ≤ (l - 1).factorial := by
        simpa [Nat.factorial] using Nat.factorial_le (by omega : 2 ≤ l - 1)
      have hl_eq : l.factorial = l * (l - 1).factorial := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ,
          Nat.sub_add_cancel (by omega)]
      nlinarith
    have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ l)).symm
    have hmul : l.factorial *
        (surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2) <
        (r + 1).descFactorial l := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_lt_mul_of_pos_left hlow (Nat.factorial_pos l)
    have hstep : (r + 1).descFactorial l ≤ l.factorial * r.descFactorial l := by
      have h1 : (r + 1).descFactorial l = (r + 1) * r.descFactorial (l - 1) := by
        conv_lhs => rw [hl1]
        exact Nat.succ_descFactorial_succ r (l - 1)
      have h2 : r.descFactorial l = (r - (l - 1)) * r.descFactorial (l - 1) := by
        conv_lhs => rw [hl1]
        exact Nat.descFactorial_succ r (l - 1)
      rw [h1, h2, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hd : r - (l - 1) = (r - l) + 1 := by omega
      have hr1 : r + 1 = (r - l) + (l + 1) := by omega
      rw [hd, hr1]; nlinarith
    exact Nat.lt_of_mul_lt_mul_left (hmul.trans_le hstep)
/-- For $\ell \ge 2$ and every $h \in \mathbb{N}$, both $s(h, \ell)$ and $\ell!$ are even. -/
theorem surjCount_even_of_two_le {l : ℕ} (hl : 2 ≤ l) (h : ℕ) :
    Even (surjCount h l) ∧ Even l.factorial := by
  have hdvd : 2 ∣ l.factorial := Nat.dvd_factorial (by omega) hl
  refine ⟨even_iff_two_dvd.mpr ?_, even_iff_two_dvd.mpr hdvd⟩
  rw [surjCount_eq_factorial_mul_stirlingSecond]; exact dvd_mul_of_dvd_left hdvd _
private theorem sub_le_surjCount {l : ℕ} (hl : 2 ≤ l) (h : ℕ) : h - l ≤ surjCount h l := by
  classical
  rcases lt_or_ge h l with hlt | hge
  · simp [Nat.sub_eq_zero_of_le hlt.le]
  · let g : Fin (h - l) → (Fin h → Fin l) := fun t r =>
      if hr : r.val < l then ⟨r.val, hr⟩ else if r.val = l + t.val then ⟨1, hl⟩ else ⟨0, by omega⟩
    have hg_inj : Function.Injective g := fun t₁ t₂ heq => by
      have hr := congrFun heq ⟨l + t₁.val, by omega⟩
      have hnl : ¬ l + t₁.val < l := by omega
      simp only [g, hnl, ↓reduceDIte, reduceIte] at hr
      split_ifs at hr with h_eq
      · exact Fin.ext (by omega)
      · exact absurd (congrArg Fin.val hr) (by simp)
    have hsub : Finset.univ.image g ⊆ betaEqFinset l h (Fin l) := fun x hx => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; rw [mem_betaEqFinset]
      simpa [Fintype.card_fin] using (mem_betaEq_card_iff_surjective (g t)).mpr
        fun j => ⟨⟨j.val, by omega⟩, by simp [g, j.isLt]⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin,
      card_betaEqFinset_fin] at hcard
/-- For every $\ell \ge 2$, $s(h, \ell) \to \infty$ as $h \to \infty$. -/
theorem tendsto_surjCount_atTop {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun h : ℕ => surjCount h l) atTop atTop := by
  exact Filter.tendsto_atTop_atTop.mpr fun b =>
    ⟨b + l, fun h hh => by have := sub_le_surjCount hl h; omega⟩
/-- Stirling central-binomial approximation $\frac{2^n}{\sqrt{(\pi/2) n}}$. -/
noncomputable def stirlingCentralApprox (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n / Real.sqrt ((Real.pi / 2) * (n : ℝ))
/-- Definitional unfolding of `stirlingCentralApprox`. -/
theorem stirlingCentralApprox_def (n : ℕ) :
    stirlingCentralApprox n = (2 : ℝ) ^ n / Real.sqrt ((Real.pi / 2) * (n : ℝ)) := by rfl
private theorem stirlingCentralApprox_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stirlingCentralApprox n := by
  unfold stirlingCentralApprox; have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity
private theorem even_centralBinom_div_stirling_eq_stirlingSeq {N : ℕ} (hN : 1 ≤ N) :
    (((2 * N).choose N : ℕ) : ℝ) / stirlingCentralApprox (2 * N) =
      Real.sqrt Real.pi * Stirling.stirlingSeq (2 * N) / (Stirling.stirlingSeq N) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hc := congrArg (Nat.cast (R := ℝ)) (by
    simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial N N :
    (2 * N).choose N * N.factorial * N.factorial = (2 * N).factorial)
  push_cast at hc
  have hchoose : (((2 * N).choose N : ℕ) : ℝ) * (N.factorial : ℝ) ^ 2 =
      ((2 * N).factorial : ℝ) := by linarith
  have hfact_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  let P : ℝ := ((N : ℝ) / Real.exp 1) ^ N
  have hP_pos : 0 < P := by positivity
  have hst_N : (N.factorial : ℝ) = Stirling.stirlingSeq N * (Real.sqrt (2 * (N : ℝ)) * P) := by
    unfold Stirling.stirlingSeq; exact (div_mul_cancel₀ _ (by positivity)).symm
  have hst_2N : ((2 * N).factorial : ℝ) =
      Stirling.stirlingSeq (2 * N) * (2 * Real.sqrt (N : ℝ) * ((2 : ℝ) ^ (2 * N) * P ^ 2)) := by
    unfold Stirling.stirlingSeq
    have hsqrt4 : Real.sqrt (2 * ((2 * N : ℕ) : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
      rw [show 2 * ((2 * N : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (N : ℝ) by push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hp : P ^ 2 = ((N : ℝ) / Real.exp 1) ^ (2 * N) := by dsimp [P]; rw [← pow_mul, mul_comm]
    have hpow2 : (((2 * N : ℕ) : ℝ) / Real.exp 1) ^ (2 * N) = (2 : ℝ) ^ (2 * N) * P ^ 2 := by
      rw [show (((2 * N : ℕ) : ℝ) / Real.exp 1) = 2 * ((N : ℝ) / Real.exp 1) by push_cast; ring,
        mul_pow, hp]
    rw [← hsqrt4, ← hpow2]; exact (div_mul_cancel₀ _ (by positivity)).symm
  have hsqrt_pi : Real.sqrt ((Real.pi / 2) * ((2 * N : ℕ) : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt (N : ℝ) := by
    rw [show (Real.pi / 2) * ((2 * N : ℕ) : ℝ) = Real.pi * (N : ℝ) by push_cast; ring,
      Real.sqrt_mul Real.pi_pos.le]
  have hstN_ne : Stirling.stirlingSeq N ≠ 0 := by
    have := Stirling.sqrt_pi_le_stirlingSeq (by omega : N ≠ 0)
    have : 0 < Real.sqrt Real.pi := by positivity
    linarith
  have hsq_den : (Stirling.stirlingSeq N * (Real.sqrt (2 * (N : ℝ)) * P)) ^ 2 =
      (Stirling.stirlingSeq N) ^ 2 * (2 * (N : ℝ)) * P ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  unfold stirlingCentralApprox
  rw [hsqrt_pi, eq_div_of_mul_eq (pow_ne_zero 2 hfact_ne) hchoose, hst_2N, hst_N, hsq_den]
  have : (2 : ℝ) ^ (2 * N) ≠ 0 := by positivity
  have : Real.sqrt (N : ℝ) ≠ 0 := by positivity
  have : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp; rw [Real.sq_sqrt hN_pos.le]
/-- As $N \to \infty$, $\binom{2N}{N} / \frac{2^{2N}}{\sqrt{(\pi/2)(2N)}} \to 1$. -/
theorem tendsto_even_centralBinom_div_stirling :
    Tendsto (fun N : ℕ => (((2 * N).choose N : ℕ) : ℝ) / stirlingCentralApprox (2 * N))
      atTop (nhds 1) := by
  refine Tendsto.congr' (Filter.eventually_atTop.mpr
    ⟨1, fun N hN => (even_centralBinom_div_stirling_eq_stirlingSeq hN).symm⟩) ?_
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
  have ht_num := tendsto_const_nhds (x := Real.sqrt Real.pi).mul
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2N)
  have ht_den := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  rw [Real.mul_self_sqrt Real.pi_pos.le] at ht_num; rw [Real.sq_sqrt Real.pi_pos.le] at ht_den
  have ht_div := ht_num.div ht_den Real.pi_ne_zero; rwa [div_self Real.pi_ne_zero] at ht_div
private theorem tendsto_even_seq_centralBinom_div_stirling {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (heven : ∀ᶠ h in atTop, Even (g h)) :
    Tendsto (fun h : ℕ => (((g h).choose (g h / 2) : ℕ) : ℝ) / stirlingCentralApprox (g h))
      atTop (nhds 1) := by
  have ht_half : Tendsto (fun h : ℕ => g h / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨H, hH⟩ := Filter.tendsto_atTop_atTop.mp hg (2 * b + 2)
      exact ⟨H, fun h hh => by have := hH h hh; omega⟩
  refine (tendsto_even_centralBinom_div_stirling.comp ht_half).congr'
    (heven.mono fun h ⟨m, hm⟩ => ?_)
  have heq : 2 * (g h / 2) = g h := by omega
  simp only [Function.comp_apply, heq]
/-- For `2 ≤ l`, the ratio of
`(surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2)` to
`stirlingCentralApprox (surjCount h l - l.factorial)` converges to `1` as `h → ∞`. -/
theorem tendsto_lower_centralBinom_div_stirling {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun h : ℕ =>
      (((surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2) : ℕ) : ℝ) /
        stirlingCentralApprox (surjCount h l - l.factorial)) atTop (nhds 1) := by
  refine tendsto_even_seq_centralBinom_div_stirling (Filter.tendsto_atTop_atTop.mpr fun b => ?_)
    (Filter.eventually_atTop.mpr ⟨l, fun h hh => ?_⟩)
  · obtain ⟨H, hH⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_surjCount_atTop hl) (b + l.factorial)
    exact ⟨H, fun h hh => by have := hH h hh; omega⟩
  · obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := surjCount_even_of_two_le hl h
    have := factorial_le_surjCount (by omega) hh; exact ⟨m₁ - m₂, by omega⟩
private theorem div_div_same {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / (c * b)) / (a / (c * d)) = d / b := by field_simp
/-- For `2 ≤ l`, the ratio of `stirlingCentralApprox (surjCount h l - l.factorial)` to
`(1 / 2 ^ l.factorial) * stirlingCentralApprox (surjCount h l)` converges to `1` as `h → ∞`. -/
theorem tendsto_stirling_shift_ratio {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun h : ℕ =>
      stirlingCentralApprox (surjCount h l - l.factorial) /
        ((1 / (2 : ℝ) ^ l.factorial) * stirlingCentralApprox (surjCount h l))) atTop (nhds 1) := by
  have ht_quot : Tendsto (fun h : ℕ => (l.factorial : ℝ) / (surjCount h l : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_surjCount_atTop hl))
  have ht_inv : Tendsto (fun h : ℕ => ((1 : ℝ) - (l.factorial : ℝ) / (surjCount h l : ℝ))⁻¹)
      atTop (nhds 1) := by
    have ht1 : Tendsto (fun h : ℕ => (1 : ℝ) - (l.factorial : ℝ) / (surjCount h l : ℝ))
        atTop (nhds 1) := by simpa using tendsto_const_nhds.sub ht_quot
    simpa using ht1.inv₀ one_ne_zero
  have ht_sqrt : Tendsto
      (fun h : ℕ => Real.sqrt (((1 : ℝ) - (l.factorial : ℝ) / (surjCount h l : ℝ))⁻¹))
      atTop (nhds 1) := by
    have hcomp := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp ht_inv
    rwa [Real.sqrt_one] at hcomp
  refine ht_sqrt.congr' (Filter.eventually_atTop.mpr ⟨l + 1, fun h hh => ?_⟩)
  dsimp only [Function.comp_apply]; symm
  have hlt : l.factorial < surjCount h l := factorial_lt_surjCount hl hh
  have hs_pos : (0 : ℝ) < (surjCount h l : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hlt)
  have hd_pos : (0 : ℝ) < ((surjCount h l - l.factorial : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < surjCount h l - l.factorial by omega)
  have hcast : ((surjCount h l - l.factorial : ℕ) : ℝ) = (surjCount h l : ℝ) - (l.factorial : ℝ) :=
    Nat.cast_sub hlt.le
  have hpow : (1 / (2 : ℝ) ^ l.factorial) * (2 : ℝ) ^ surjCount h l =
      (2 : ℝ) ^ (surjCount h l - l.factorial) := by
    nth_rw 1 [show surjCount h l = (surjCount h l - l.factorial) + l.factorial by omega]
    rw [pow_add]; field_simp
  unfold stirlingCentralApprox
  rw [mul_div_assoc', hpow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    div_div_same (by positivity) (by positivity) (by positivity) (by positivity),
    ← Real.sqrt_div hs_pos.le, hcast]
  congr 1; have hsub_ne : (surjCount h l : ℝ) - (l.factorial : ℝ) ≠ 0 := hcast ▸ hd_pos.ne'
  rw [inv_eq_one_div]
  have : (1 : ℝ) - (l.factorial : ℝ) / (surjCount h l : ℝ) ≠ 0 := by
    rw [show (1 : ℝ) - (l.factorial : ℝ) / (surjCount h l : ℝ) =
      ((surjCount h l : ℝ) - (l.factorial : ℝ)) / (surjCount h l : ℝ) by field_simp]
    exact div_ne_zero hsub_ne hs_pos.ne'
  field_simp
/-- For `2 ≤ l`, the ratio of `(surjCount h l).choose (surjCount h l / 2)` to
`stirlingCentralApprox (surjCount h l)` converges to `1` as `h → ∞`. -/
theorem tendsto_upper_centralBinom_div_stirling {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun h : ℕ =>
      (((surjCount h l).choose (surjCount h l / 2) : ℕ) : ℝ) /
        stirlingCentralApprox (surjCount h l)) atTop (nhds 1) := by
  exact tendsto_even_seq_centralBinom_div_stirling (tendsto_surjCount_atTop hl)
    (Filter.Eventually.of_forall fun h => (surjCount_even_of_two_le hl h).1)
/-- For every fixed $\ell \ge 2$, the ratio of the lower and upper central-binomial bounds
$\binom{s(h, \ell) - \ell!}{(s(h, \ell) - \ell!)/2}$ and $\binom{s(h, \ell)}{s(h, \ell)/2}$
converges to $1 / 2^{\ell!}$ as $h \to \infty$. -/
theorem tendsto_lower_div_upper_centralBinom_surjCount {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun h : ℕ =>
      (((surjCount h l - l.factorial).choose ((surjCount h l - l.factorial) / 2) : ℕ) : ℝ) /
        (((surjCount h l).choose (surjCount h l / 2) : ℕ) : ℝ))
      atTop (nhds ((1 : ℝ) / (2 : ℝ) ^ l.factorial)) := by
  have ht_prod := (tendsto_const_nhds (x := (1 : ℝ) / (2 : ℝ) ^ l.factorial)).mul
    (((tendsto_lower_centralBinom_div_stirling hl).mul (tendsto_stirling_shift_ratio hl)).mul
      ((tendsto_upper_centralBinom_div_stirling hl).inv₀ one_ne_zero))
  rw [show (1 : ℝ) / (2 : ℝ) ^ l.factorial * (1 * 1 * 1⁻¹) =
    (1 : ℝ) / (2 : ℝ) ^ l.factorial by ring] at ht_prod
  refine ht_prod.congr' (Filter.eventually_atTop.mpr ⟨l + 1, fun h hh => ?_⟩)
  dsimp only; have hlt : l.factorial < surjCount h l := factorial_lt_surjCount hl hh
  have hB_ne : stirlingCentralApprox (surjCount h l - l.factorial) ≠ 0 :=
    (stirlingCentralApprox_pos (by omega)).ne'
  have hC_ne : stirlingCentralApprox (surjCount h l) ≠ 0 :=
    (stirlingCentralApprox_pos (by omega)).ne'
  have hD_ne : (((surjCount h l).choose (surjCount h l / 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.div_le_self _ 2)).ne'
  have h2pow_ne : (2 : ℝ) ^ l.factorial ≠ 0 := by positivity
  rw [inv_div]; field_simp
end MaxRigidDomainAndAsymptotics
end Papers.arxiv_1505_02691
