/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Oded Regev, "The List-Decoding
   Size of Fourier-Sparse Boolean Functions", lipics-ccc-2015-58, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.58. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_58.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Papers.lipics_ccc_2015_58.Prelims
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Section 4.2: Testing Booleanity Lower Bound for Haviv–Regev (CCC 2015)

Formalization of Section 4.2 of Ishay Haviv and Oded Regev, *The List-Decoding Size of
Fourier-Sparse Boolean Functions*, LIPIcs CCC 2015, pp. 58–71
(`doi:10.4230/LIPIcs.CCC.2015.58`), proving the `Ω(k · log k)` query complexity lower bound for
non-adaptive one-sided error Booleanity testing of `k`-Fourier-sparse functions (Theorem 1.4).

## Main definitions

* `Papers.«lipics-ccc-2015-58».intersectingFlatPairs`: the finset of pairs `(V₁, V₂)` of
  `m`-dimensional affine subspaces of `𝔽₂^{2m}` intersecting in a single point.
* `Papers.«lipics-ccc-2015-58».sumAffineIndicators`: the hard non-Boolean function
  `1_{V₁} + 1_{V₂}` for a pair of affine subspaces `(V₁, V₂)`.
* `Papers.«lipics-ccc-2015-58».queryAffineSpan`: the affine span of the query points landing in
  an affine subspace `V`.

## Main results

* `Papers.«lipics-ccc-2015-58».lemma_4_2_event_implies_accept`: Lemma 4.2, if the affine spans
  `W₁, W₂` of the queries in `V₁, V₂` are disjoint, any deterministic one-sided tester accepts
  `1_{V₁} + 1_{V₂}`.
* `Papers.«lipics-ccc-2015-58».lemma_4_3_event_prob_ge`: Lemma 4.3, for `m ≥ 5` and
  `q ≤ (2 * m) * 2 ^ m / 1000`, the event `W₁ ∩ W₂ = ∅` occurs with probability at least `9 / 10`
  over uniform `(V₁, V₂) ∈ intersectingFlatPairs m`.
* `Papers.«lipics-ccc-2015-58».thm_1_4_testing_lower_bound_explicit`,
  `Papers.«lipics-ccc-2015-58».thm_1_4_testing_lower_bound`: Theorem 1.4, every non-adaptive
  one-sided error Booleanity tester for `k`-Fourier-sparse functions requires `Ω(k · log k)`
  queries.
-/

public section

namespace Papers.lipics_ccc_2015_58

open Finset
open Cslib.BitString
open PaperLib.BooleanFunction
open PaperLib.BinaryAffine

/-! ### Hard distribution and test functions -/

/-- The finset of pairs `(V₁, V₂)` of `m`-dimensional affine subspaces of `𝔽₂^{2m}` whose
intersection has cardinality `1` (Section 4.2, distribution `D_no`). -/
noncomputable def intersectingFlatPairs (m : ℕ) :
    Finset (AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2) ×
      AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :=
  by classical
     exact (AffineSubspace.flatFinset (ZMod 2) (Fin (2 * m) → ZMod 2) m ×ˢ
       AffineSubspace.flatFinset (ZMod 2) (Fin (2 * m) → ZMod 2) m).filter fun p ↦
         (affineFinset p.1 ∩ affineFinset p.2).card = 1

/-- The sum `1_{V₁} + 1_{V₂}` of two affine subspace indicator functions (Section 4.2). -/
noncomputable def sumAffineIndicators {n : ℕ}
    (V₁ V₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (x : Fin n → Bool) : ℝ :=
  affineIndicator V₁ x + affineIndicator V₂ x

/-- The affine span `W` of the query points `a i` (viewed in `𝔽₂ⁿ`) that lie in `V`
(Section 4.2). -/
noncomputable def queryAffineSpan {n q : ℕ} (a : Fin q → Fin n → Bool)
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
  affineSpan (ZMod 2) (Set.range (fun i ↦ bitStringZModEquiv (a i)) ∩ (V : Set (Fin n → ZMod 2)))

theorem mem_intersectingFlatPairs {m : ℕ}
    {p : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2) ×
      AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)} :
    p ∈ intersectingFlatPairs m ↔
      p.1.IsFlatOfDim m ∧ p.2.IsFlatOfDim m ∧ (affineFinset p.1 ∩ affineFinset p.2).card = 1 := by
  classical
  simp [intersectingFlatPairs, AffineSubspace.mem_flatFinset, and_assoc]

theorem sumAffineIndicators_apply {n : ℕ}
    (V₁ V₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (x : Fin n → Bool) :
    sumAffineIndicators V₁ V₂ x = affineIndicator V₁ x + affineIndicator V₂ x := by rfl

theorem queryAffineSpan_le {n q : ℕ} (a : Fin q → Fin n → Bool)
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    queryAffineSpan a V ≤ V :=
  affineSpan_le.mpr Set.inter_subset_right

/-- Every hard function `1_{V₁} + 1_{V₂}` with `(V₁, V₂) ∈ intersectingFlatPairs m` is
`(2 * 2 ^ m)`-Fourier-sparse. -/
theorem sumAffineIndicators_isFourierSparse {m : ℕ}
    {V₁ V₂ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hmem : (V₁, V₂) ∈ intersectingFlatPairs m) :
    IsFourierSparse (2 * 2 ^ m) (sumAffineIndicators V₁ V₂) := by
  rw [mem_intersectingFlatPairs] at hmem
  rcases hmem with ⟨hV₁, hV₂, _⟩
  have h1 : 2 * m - Module.finrank (ZMod 2) V₁.direction = m := by
    rw [hV₁.finrank_direction]
    omega
  have h2 : 2 * m - Module.finrank (ZMod 2) V₂.direction = m := by
    rw [hV₂.finrank_direction]
    omega
  have hsp := fourierSparsity_add_affineIndicator_le V₁ V₂ hV₁.nonempty hV₂.nonempty h1 h2
  have heq : 2 ^ m + 2 ^ m = 2 * 2 ^ m := by ring
  rw [heq] at hsp
  exact hsp

/-- Every hard function `1_{V₁} + 1_{V₂}` with `(V₁, V₂) ∈ intersectingFlatPairs m` is
non-Boolean (it takes value `2` at the unique point of `V₁ ∩ V₂`). -/
theorem sumAffineIndicators_not_isBooleanValued {m : ℕ}
    {V₁ V₂ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hmem : (V₁, V₂) ∈ intersectingFlatPairs m) :
    ¬ IsBooleanValued (sumAffineIndicators V₁ V₂) := by
  rw [mem_intersectingFlatPairs] at hmem
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hmem.2.2
  have hp_mem : p ∈ affineFinset V₁ ∩ affineFinset V₂ := by
    rw [hp]
    exact Finset.mem_singleton_self p
  rw [Finset.mem_inter, mem_affineFinset, mem_affineFinset] at hp_mem
  intro hbool
  rw [isBooleanValued_iff] at hbool
  let x : Fin (2 * m) → Bool := bitStringZModEquiv.symm p
  have hx : bitStringZModEquiv x = p := bitStringZModEquiv.apply_symm_apply p
  have hval : sumAffineIndicators V₁ V₂ x = 2 := by
    classical
    rw [sumAffineIndicators_apply, affineIndicator_apply, affineIndicator_apply, hx]
    simp only [hp_mem.1, hp_mem.2, ite_true]
    norm_num
  rcases hbool x with h0 | h1 <;> linarith

/-! ### Structural and counting lemmas for intersecting flat pairs -/

private theorem card_affineFinset_eq_of_nonempty {n : ℕ}
    (W : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hW : (W : Set (Fin n → ZMod 2)).Nonempty) :
    (affineFinset W).card = 2 ^ Module.finrank (ZMod 2) W.direction := by
  classical
  have hflat : W.IsFlatOfDim (Module.finrank (ZMod 2) W.direction) :=
    AffineSubspace.isFlatOfDim_iff.mpr ⟨hW, rfl⟩
  have hcount := AffineSubspace.flatPointCount_univ hflat
  rw [AffineSubspace.flatPointCount_def, ZMod.card 2] at hcount
  have heq : affineFinset W = Finset.univ.filter (· ∈ W) := by
    ext x
    simp [mem_affineFinset]
  rw [heq, hcount]

private theorem affineFinset_inf {n : ℕ}
    (V₁ V₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    affineFinset (V₁ ⊓ V₂) = affineFinset V₁ ∩ affineFinset V₂ := by
  ext x
  simp [mem_affineFinset, AffineSubspace.mem_inf_iff]

private theorem direction_inf_eq_of_nonempty {n : ℕ}
    {V₁ V₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hne : ((V₁ ⊓ V₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
      Set (Fin n → ZMod 2)).Nonempty) :
    (V₁ ⊓ V₂).direction = V₁.direction ⊓ V₂.direction := by
  apply le_antisymm (AffineSubspace.direction_inf V₁ V₂)
  obtain ⟨p, hp⟩ := hne
  have hp₁ : p ∈ V₁ := ((AffineSubspace.mem_inf_iff p V₁ V₂).mp hp).1
  have hp₂ : p ∈ V₂ := ((AffineSubspace.mem_inf_iff p V₁ V₂).mp hp).2
  intro v hv
  have hv₁ : v +ᵥ p ∈ V₁ := AffineSubspace.vadd_mem_of_mem_direction hv.1 hp₁
  have hv₂ : v +ᵥ p ∈ V₂ := AffineSubspace.vadd_mem_of_mem_direction hv.2 hp₂
  have hvp : v +ᵥ p ∈ V₁ ⊓ V₂ := (AffineSubspace.mem_inf_iff _ V₁ V₂).mpr ⟨hv₁, hv₂⟩
  simpa [vadd_vsub] using AffineSubspace.vsub_mem_direction hvp hp

private theorem inter_card_eq_one_iff_disjoint_direction {m : ℕ}
    {V₁ V₂ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hV₁ : V₁.IsFlatOfDim m) (hV₂ : V₂.IsFlatOfDim m) :
    (affineFinset V₁ ∩ affineFinset V₂).card = 1 ↔ V₁.direction ⊓ V₂.direction = ⊥ := by
  constructor
  · intro hcard
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hp_mem : p ∈ affineFinset V₁ ∩ affineFinset V₂ := by
      rw [hp]
      exact Finset.mem_singleton_self p
    have hne : ((V₁ ⊓ V₂ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :
        Set (Fin (2 * m) → ZMod 2)).Nonempty := by
      rw [Finset.mem_inter, mem_affineFinset, mem_affineFinset] at hp_mem
      exact ⟨p, (AffineSubspace.mem_inf_iff p V₁ V₂).mpr hp_mem⟩
    have hdir : (V₁ ⊓ V₂).direction = V₁.direction ⊓ V₂.direction :=
      direction_inf_eq_of_nonempty hne
    have hc := card_affineFinset_eq_of_nonempty (V₁ ⊓ V₂) hne
    rw [affineFinset_inf, hcard, hdir] at hc
    have hfr : Module.finrank (ZMod 2) ↥(V₁.direction ⊓ V₂.direction) = 0 := by
      by_contra hne0
      have h1 : 1 ≤ Module.finrank (ZMod 2) ↥(V₁.direction ⊓ V₂.direction) :=
        Nat.pos_of_ne_zero hne0
      have h2 : 2 ^ 1 ≤ 2 ^ Module.finrank (ZMod 2) ↥(V₁.direction ⊓ V₂.direction) :=
        Nat.pow_le_pow_right (by norm_num) h1
      omega
    exact Submodule.finrank_eq_zero.mp hfr
  · intro hinf
    have hsup_fr : Module.finrank (ZMod 2) ↥(V₁.direction ⊔ V₂.direction) = 2 * m := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V₁.direction V₂.direction
      rw [hinf, finrank_bot, add_zero, hV₁.finrank_direction, hV₂.finrank_direction] at hgrass
      omega
    have htop : V₁.direction ⊔ V₂.direction = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hsup_fr, Module.finrank_fin_fun]
    obtain ⟨v₁, hv₁⟩ := hV₁.nonempty
    obtain ⟨v₂, hv₂⟩ := hV₂.nonempty
    have hdiff : v₂ - v₁ ∈ V₁.direction ⊔ V₂.direction := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hdiff
    let p : Fin (2 * m) → ZMod 2 := v₁ + u₁
    have hp₁ : p ∈ V₁ := by
      have hv : u₁ +ᵥ v₁ ∈ V₁ := AffineSubspace.vadd_mem_of_mem_direction hu₁ hv₁
      simpa [p, add_comm] using hv
    have hp₂ : p ∈ V₂ := by
      have hneg : -u₂ ∈ V₂.direction := Submodule.neg_mem _ hu₂
      have hv : (-u₂) +ᵥ v₂ ∈ V₂ := AffineSubspace.vadd_mem_of_mem_direction hneg hv₂
      have heq : (-u₂) +ᵥ v₂ = p := by
        change -u₂ + v₂ = v₁ + u₁
        have h1 : u₁ + u₂ = v₂ - v₁ := hsum
        calc -u₂ + v₂ = v₁ + (v₂ - v₁) - u₂ := by abel
          _ = v₁ + (u₁ + u₂) - u₂ := by rw [h1]
          _ = v₁ + u₁ := by abel
      rwa [heq] at hv
    have hne : ((V₁ ⊓ V₂ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :
        Set (Fin (2 * m) → ZMod 2)).Nonempty :=
      ⟨p, (AffineSubspace.mem_inf_iff p V₁ V₂).mpr ⟨hp₁, hp₂⟩⟩
    have hdir : (V₁ ⊓ V₂).direction = V₁.direction ⊓ V₂.direction :=
      direction_inf_eq_of_nonempty hne
    rw [← affineFinset_inf, card_affineFinset_eq_of_nonempty (V₁ ⊓ V₂) hne, hdir, hinf,
      finrank_bot, pow_zero]

private noncomputable def partners {m : ℕ}
    (V₁ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    Finset (AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :=
  by classical
     exact (AffineSubspace.flatFinset (ZMod 2) (Fin (2 * m) → ZMod 2) m).filter fun V₂ ↦
       (V₁, V₂) ∈ intersectingFlatPairs m

private noncomputable def partnersThrough {m : ℕ}
    (V₁ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2))
    (p : Fin (2 * m) → ZMod 2) :
    Finset (AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :=
  by classical
     exact (partners V₁).filter fun V₂ ↦ p ∈ V₂

private theorem card_partnersThrough {m : ℕ}
    {V₁ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hV₁ : V₁.IsFlatOfDim m) (p : Fin (2 * m) → ZMod 2) :
    (partnersThrough V₁ p).card = 2 ^ (m * m) := by
  classical
  let Dset : Finset (Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :=
    Finset.univ.filter fun D ↦
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2)
        (Fin (2 * m) → ZMod 2)) + m ∧ D ⊓ V₁.direction = ⊥
  have hbij : (partnersThrough V₁ p).card = Dset.card := by
    refine Finset.card_bij (fun V₂ _ ↦ V₂.direction) ?_ ?_ ?_
    · intro V₂ hV₂
      simp only [partnersThrough, partners, Finset.mem_filter, AffineSubspace.mem_flatFinset,
        mem_intersectingFlatPairs] at hV₂
      rcases hV₂ with ⟨⟨hV₂, _, _, hcard⟩, _⟩
      have hinf := (inter_card_eq_one_iff_disjoint_direction hV₁ hV₂).mp hcard
      simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, finrank_bot, zero_add]
      exact ⟨hV₂.finrank_direction, by rw [inf_comm, hinf]⟩
    · intro V₂ hV₂ V₂' hV₂' hdir
      simp only [partnersThrough, Finset.mem_filter] at hV₂ hV₂'
      have h1 : AffineSubspace.mk' p V₂.direction = V₂ := AffineSubspace.mk'_eq hV₂.2
      have h2 : AffineSubspace.mk' p V₂'.direction = V₂' := AffineSubspace.mk'_eq hV₂'.2
      rw [← h1, ← h2, hdir]
    · intro D hD
      simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, finrank_bot, zero_add] at hD
      refine ⟨AffineSubspace.mk' p D, ?_, AffineSubspace.direction_mk' p D⟩
      have hflat : (AffineSubspace.mk' p D).IsFlatOfDim m :=
        (AffineSubspace.isFlatOfDim_mk' p D m).mpr hD.1
      have hinf : V₁.direction ⊓ (AffineSubspace.mk' p D).direction = ⊥ := by
        rw [AffineSubspace.direction_mk', inf_comm, hD.2]
      have hcard := (inter_card_eq_one_iff_disjoint_direction hV₁ hflat).mpr hinf
      simp only [partnersThrough, partners, Finset.mem_filter, AffineSubspace.mem_flatFinset,
        mem_intersectingFlatPairs]
      exact ⟨⟨hflat, hV₁, hflat, hcard⟩, AffineSubspace.self_mem_mk' p D⟩
  rw [hbij]
  have hcount := Submodule.card_finrank_eq_add_and_inf_eq V₁.direction ⊥ bot_le m
  have hfin : Module.finrank (ZMod 2) (Fin (2 * m) → ZMod 2) = 2 * m :=
    Module.finrank_fin_fun (ZMod 2)
  rw [hcount, hfin, hV₁.finrank_direction, finrank_bot, Nat.sub_zero, ZMod.card 2]
  have hsub : 2 * m - m = m := by omega
  rw [hsub, qBinom_self, one_mul]

private theorem pairwiseDisjoint_partnersThrough {m : ℕ}
    (V₁ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) (S : Finset (Fin (2 * m) → ZMod 2))
    (hS : S ⊆ affineFinset V₁) :
    (S : Set (Fin (2 * m) → ZMod 2)).PairwiseDisjoint (partnersThrough V₁) := by
  intro p₁ hp₁ p₂ hp₂ hne
  change Disjoint (partnersThrough V₁ p₁) (partnersThrough V₁ p₂)
  rw [Finset.disjoint_left]
  intro V₂ h1 h2
  classical
  simp only [partnersThrough, partners, Finset.mem_filter, mem_intersectingFlatPairs] at h1 h2
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1.1.2.2.2
  have hm1 : p₁ ∈ affineFinset V₁ ∩ affineFinset V₂ :=
    Finset.mem_inter.mpr ⟨hS hp₁, mem_affineFinset.mpr h1.2⟩
  have hm2 : p₂ ∈ affineFinset V₁ ∩ affineFinset V₂ :=
    Finset.mem_inter.mpr ⟨hS hp₂, mem_affineFinset.mpr h2.2⟩
  rw [hq, Finset.mem_singleton] at hm1 hm2
  exact hne (hm1.trans hm2.symm)

private theorem card_partners_inter_nonempty {m : ℕ}
    {V₁ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)} (hV₁ : V₁.IsFlatOfDim m)
    (S : Finset (Fin (2 * m) → ZMod 2)) (hS : S ⊆ affineFinset V₁) :
    by classical
       exact ((partners V₁).filter fun V₂ ↦ (S ∩ affineFinset V₂).Nonempty).card =
         S.card * 2 ^ (m * m) := by
  classical
  have heq : (partners V₁).filter (fun V₂ ↦ (S ∩ affineFinset V₂).Nonempty) =
      S.biUnion (partnersThrough V₁) := by
    ext V₂
    simp only [Finset.mem_filter, Finset.mem_biUnion, partnersThrough, Finset.Nonempty,
      Finset.mem_inter, mem_affineFinset]
    constructor
    · rintro ⟨hV₂, ⟨p, hpS, hpV₂⟩⟩
      exact ⟨p, hpS, hV₂, hpV₂⟩
    · rintro ⟨p, hpS, hV₂, hpV₂⟩
      exact ⟨hV₂, ⟨p, hpS, hpV₂⟩⟩
  rw [heq, Finset.card_biUnion (pairwiseDisjoint_partnersThrough V₁ S hS)]
  calc ∑ p ∈ S, (partnersThrough V₁ p).card
      = ∑ _p ∈ S, 2 ^ (m * m) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        exact card_partnersThrough hV₁ p
    _ = S.card * 2 ^ (m * m) := by simp

private theorem card_partners {m : ℕ}
    {V₁ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)} (hV₁ : V₁.IsFlatOfDim m) :
    (partners V₁).card = 2 ^ m * 2 ^ (m * m) := by
  classical
  have hall : (partners V₁).filter (fun V₂ ↦ (affineFinset V₁ ∩ affineFinset V₂).Nonempty) =
      partners V₁ := by
    ext V₂
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hV₂
    simp only [partners, Finset.mem_filter, mem_intersectingFlatPairs] at hV₂
    exact Finset.card_pos.mp (by omega)
  have hc := card_partners_inter_nonempty hV₁ (affineFinset V₁) Subset.rfl
  rw [hall, card_affineFinset_eq_of_nonempty V₁ hV₁.nonempty, hV₁.finrank_direction] at hc
  exact hc

/-- Exact cardinality of `intersectingFlatPairs m`. -/
theorem card_intersectingFlatPairs (m : ℕ) :
    (intersectingFlatPairs m).card =
      (AffineSubspace.flatFinset (ZMod 2) (Fin (2 * m) → ZMod 2) m).card *
        (2 ^ m * 2 ^ (m * m)) := by
  classical
  let flats := AffineSubspace.flatFinset (ZMod 2) (Fin (2 * m) → ZMod 2) m
  have hmaps : ∀ pair ∈ intersectingFlatPairs m, pair.1 ∈ flats := fun pair hp ↦ by
    rw [mem_intersectingFlatPairs] at hp
    exact AffineSubspace.mem_flatFinset.mpr hp.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ V₁ ∈ flats,
      ((intersectingFlatPairs m).filter fun pair ↦ pair.1 = V₁).card = 2 ^ m * 2 ^ (m * m) := by
    intro V₁ hV₁
    have hflat : V₁.IsFlatOfDim m := AffineSubspace.mem_flatFinset.mp hV₁
    rw [← card_partners hflat]
    refine Finset.card_bij (fun pair _ ↦ pair.2) ?_ ?_ ?_
    · intro pair hp
      simp only [Finset.mem_filter] at hp
      rcases hp with ⟨hmem, rfl⟩
      simp only [partners, Finset.mem_filter, AffineSubspace.mem_flatFinset]
      exact ⟨(mem_intersectingFlatPairs.mp hmem).2.1, hmem⟩
    · intro p₁ hp₁ p₂ hp₂ h2
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
    · intro V₂ hV₂
      simp only [partners, Finset.mem_filter] at hV₂
      exact ⟨(V₁, V₂), by simp [hV₂.2], rfl⟩
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- The hard distribution support `intersectingFlatPairs m` is nonempty for all `m`. -/
theorem intersectingFlatPairs_nonempty (m : ℕ) :
    (intersectingFlatPairs m).Nonempty := by
  rw [← Finset.card_pos, card_intersectingFlatPairs]
  have hcard := AffineSubspace.card_flatFinset (F := ZMod 2) (V := Fin (2 * m) → ZMod 2) m
  rw [Module.finrank_fin_fun, ZMod.card 2] at hcard
  rw [hcard]
  have hq : 0 < qBinom 2 (2 * m) m := Nat.qBinom_pos 2 (by omega)
  positivity

/-! ### Lemma 4.2: Event `E` implies deterministic acceptance -/

private theorem exists_hyperplane_separating_point {n m : ℕ} (hm : 1 ≤ m)
    {V W : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hV : V.IsFlatOfDim m) (hWV : W ≤ V) {p : Fin n → ZMod 2} (hpV : p ∈ V) (hpW : p ∉ W) :
    ∃ V' : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      V'.IsFlatOfDim (m - 1) ∧ W ≤ V' ∧ V' ≤ V ∧ p ∉ V' := by
  by_cases hWne : (W : Set (Fin n → ZMod 2)).Nonempty
  · obtain ⟨w, hwW⟩ := hWne
    have hwV : w ∈ V := hWV hwW
    set v : Fin n → ZMod 2 := w - p
    have hvV : v ∈ V.direction := by
      simpa [v, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hwV hpV
    have hvW : v ∉ W.direction := by
      intro hv
      have hneg : (-v) +ᵥ w ∈ W :=
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hv) hwW
      have heq : (-v) +ᵥ w = p := by
        change -(w - p) + w = p
        abel
      exact hpW (heq ▸ hneg)
    have hUW : W.direction ≤ V.direction := AffineSubspace.direction_le hWV
    let v' : V.direction := ⟨v, hvV⟩
    have hv'_ne : v' ≠ 0 := by
      intro h0
      apply hvW
      have hv0 : v = 0 := congrArg Subtype.val h0
      rw [hv0]
      exact Submodule.zero_mem _
    let U' : Submodule (ZMod 2) V.direction := W.direction.comap V.direction.subtype
    let L' : Submodule (ZMod 2) V.direction := U' ⊔ (ZMod 2) ∙ v'
    obtain ⟨K', hK'⟩ := Submodule.exists_isCompl L'
    let H' : Submodule (ZMod 2) V.direction := U' ⊔ K'
    have hv'_not_H' : v' ∉ H' := by
      intro hvH
      obtain ⟨u', hu', k', hk', hsum⟩ := Submodule.mem_sup.mp hvH
      have hkL : k' ∈ L' := by
        have hkeq : k' = v' - u' := by rw [← hsum]; abel
        rw [hkeq]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v'))
          (Submodule.mem_sup_left hu')
      have hk0 : k' = 0 := by
        have hmem : k' ∈ L' ⊓ K' := ⟨hkL, hk'⟩
        rw [hK'.inf_eq_bot] at hmem
        exact (Submodule.mem_bot (ZMod 2)).mp hmem
      rw [hk0, add_zero] at hsum
      rw [hsum] at hu'
      exact hvW hu'
    have hH'_sup : H' ⊔ (ZMod 2) ∙ v' = ⊤ := by
      calc H' ⊔ (ZMod 2) ∙ v'
          = (U' ⊔ K') ⊔ (ZMod 2) ∙ v' := rfl
        _ = (U' ⊔ (ZMod 2) ∙ v') ⊔ K' := by ac_rfl
        _ = L' ⊔ K' := rfl
        _ = ⊤ := hK'.sup_eq_top
    have hH'_inf : H' ⊓ (ZMod 2) ∙ v' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxH, hxv⟩
      change x ∈ H' at hxH
      change x ∈ (ZMod 2) ∙ v' at hxv
      rw [Submodule.mem_span_singleton] at hxv
      obtain ⟨c, rfl⟩ := hxv
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hv_in : v' ∈ H' := by
          have h1 : c⁻¹ • (c • v') ∈ H' := Submodule.smul_mem H' c⁻¹ hxH
          rwa [inv_smul_smul₀ hc] at h1
        exact hv'_not_H' hv_in
    have hfr_H' : Module.finrank (ZMod 2) H' = m - 1 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H' ((ZMod 2) ∙ v')
      rw [hH'_sup, hH'_inf, finrank_top, finrank_bot, add_zero,
        finrank_span_singleton hv'_ne, hV.finrank_direction] at hgrass
      omega
    let H : Submodule (ZMod 2) (Fin n → ZMod 2) := H'.map V.direction.subtype
    have hHV : H ≤ V.direction := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
      exact y.2
    have hfr_H : Module.finrank (ZMod 2) H = m - 1 := by
      rw [← hfr_H']
      exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.direction.subtype
        (Submodule.subtype_injective V.direction) H').symm
    have hWH : W.direction ≤ H := by
      intro x hx
      exact Submodule.mem_map.mpr ⟨⟨x, hUW hx⟩, Submodule.mem_sup_left hx, rfl⟩
    have hvH : v ∉ H := by
      intro hv_in
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hv_in
      have hy_eq : y = v' := Subtype.ext hyx
      exact hv'_not_H' (hy_eq ▸ hy)
    refine ⟨AffineSubspace.mk' w H, (AffineSubspace.isFlatOfDim_mk' w H (m - 1)).mpr hfr_H,
      ?_, ?_, ?_⟩
    · intro x hx
      rw [AffineSubspace.mem_mk']
      exact hWH (AffineSubspace.vsub_mem_direction hx hwW)
    · intro x hx
      rw [AffineSubspace.mem_mk'] at hx
      have hmem := AffineSubspace.vadd_mem_of_mem_direction (hHV hx) hwV
      simpa [vsub_vadd] using hmem
    · intro hp'
      rw [AffineSubspace.mem_mk'] at hp'
      have hneg : -(p -ᵥ w) ∈ H := Submodule.neg_mem H hp'
      have heq : -(p -ᵥ w) = v := by
        change -(p - w) = w - p
        abel
      exact hvH (heq ▸ hneg)
  · have hWbot : W = ⊥ :=
      (AffineSubspace.coe_eq_bot_iff W).mp (Set.not_nonempty_iff_eq_empty.mp hWne)
    obtain ⟨H, hHV, hfrH⟩ := Submodule.exists_le_and_finrank_eq V.direction (h := m - 1) (by
      rw [hV.finrank_direction]
      omega)
    have hHne : H ≠ V.direction := by
      intro heq
      rw [heq, hV.finrank_direction] at hfrH
      omega
    have hex : ∃ u ∈ V.direction, u ∉ H := by
      by_contra hall
      push Not at hall
      exact hHne (le_antisymm hHV hall)
    obtain ⟨u, huV, huH⟩ := hex
    refine ⟨AffineSubspace.mk' (p + u) H, (AffineSubspace.isFlatOfDim_mk' (p + u) H (m - 1)).mpr
      hfrH, by rw [hWbot]; exact bot_le, ?_, ?_⟩
    · intro x hx
      rw [AffineSubspace.mem_mk'] at hx
      have hxu : x - (p + u) ∈ V.direction := hHV hx
      have hxp : x - p ∈ V.direction := by
        have hsum : (x - (p + u)) + u ∈ V.direction := Submodule.add_mem _ hxu huV
        convert hsum using 1
        abel
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hxp hpV
      simpa [vadd_eq_add] using hmem
    · intro hp'
      rw [AffineSubspace.mem_mk'] at hp'
      have hneg : -(p -ᵥ (p + u)) ∈ H := Submodule.neg_mem H hp'
      have heq : -(p -ᵥ (p + u)) = u := by
        change -(p - (p + u)) = u
        abel
      exact huH (heq ▸ hneg)

private theorem exists_consistent_boolean_of_notMem_span {m k q : ℕ} (hm : 1 ≤ m)
    {V U : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hV : V.IsFlatOfDim m) (hU : U.IsFlatOfDim m)
    {p : Fin (2 * m) → ZMod 2} (hinter : affineFinset V ∩ affineFinset U = {p})
    (hk : 3 * 2 ^ m ≤ k) (a : Fin q → Fin (2 * m) → Bool)
    (hpW : p ∉ queryAffineSpan a V) :
    ∃ g : (Fin (2 * m) → Bool) → ℝ,
      IsFourierSparse k g ∧ IsBooleanValued g ∧
      ∀ i : Fin q, g (a i) = sumAffineIndicators V U (a i) := by
  have hp_mem : p ∈ affineFinset V ∩ affineFinset U := by
    rw [hinter]
    exact Finset.mem_singleton_self p
  rw [Finset.mem_inter, mem_affineFinset, mem_affineFinset] at hp_mem
  obtain ⟨V', hV'flat, hWV', hV'V, hpV'⟩ :=
    exists_hyperplane_separating_point hm hV (queryAffineSpan_le a V) hp_mem.1 hpW
  refine ⟨sumAffineIndicators V' U, ?_, ?_, ?_⟩
  · have hc1 : 2 * m - Module.finrank (ZMod 2) V'.direction = m + 1 := by
      rw [hV'flat.finrank_direction]
      omega
    have hc2 : 2 * m - Module.finrank (ZMod 2) U.direction = m := by
      rw [hU.finrank_direction]
      omega
    have hsp := fourierSparsity_add_affineIndicator_le V' U hV'flat.nonempty hU.nonempty hc1 hc2
    have hle : 2 ^ (m + 1) + 2 ^ m ≤ k := by
      have heq : 2 ^ (m + 1) + 2 ^ m = 3 * 2 ^ m := by ring
      omega
    exact hsp.mono hle
  · rw [isBooleanValued_iff]
    intro x
    classical
    rw [sumAffineIndicators_apply, affineIndicator_apply, affineIndicator_apply]
    by_cases hxV' : bitStringZModEquiv x ∈ V'
    · have hxU : bitStringZModEquiv x ∉ U := by
        intro hxU
        have hmem : bitStringZModEquiv x ∈ affineFinset V ∩ affineFinset U := by
          rw [Finset.mem_inter, mem_affineFinset, mem_affineFinset]
          exact ⟨hV'V hxV', hxU⟩
        rw [hinter, Finset.mem_singleton] at hmem
        exact hpV' (hmem ▸ hxV')
      simp [hxV', hxU]
    · by_cases hxU : bitStringZModEquiv x ∈ U <;> simp [hxV', hxU]
  · intro i
    classical
    simp only [sumAffineIndicators_apply, affineIndicator_apply]
    have heq : (if bitStringZModEquiv (a i) ∈ V' then (1 : ℝ) else 0) =
        if bitStringZModEquiv (a i) ∈ V then 1 else 0 := by
      by_cases hmem : bitStringZModEquiv (a i) ∈ V
      · have hmem' : bitStringZModEquiv (a i) ∈ V' :=
          hWV' (subset_affineSpan (ZMod 2) _ ⟨⟨i, rfl⟩, hmem⟩)
        simp [hmem, hmem']
      · have hnot' : bitStringZModEquiv (a i) ∉ V' := fun h ↦ hmem (hV'V h)
        simp [hmem, hnot']
    rw [heq]

/-- **Lemma 4.2**: Let `m ≥ 1`, `3 * 2 ^ m ≤ k`, and `(V₁, V₂) ∈ intersectingFlatPairs m`. If a
deterministic non-adaptive tester `(a, decide)` accepts every `k`-Fourier-sparse Boolean function
and the affine spans `W₁, W₂` of its queries in `V₁, V₂` are disjoint, then it accepts
`1_{V₁} + 1_{V₂}`. -/
theorem lemma_4_2_event_implies_accept {m k q : ℕ} (hm : 1 ≤ m) (hk : 3 * 2 ^ m ≤ k)
    {V₁ V₂ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hmem : (V₁, V₂) ∈ intersectingFlatPairs m)
    (a : Fin q → Fin (2 * m) → Bool) (decide : (Fin q → ℝ) → Bool)
    (hdet : ∀ g : (Fin (2 * m) → Bool) → ℝ,
      IsFourierSparse k g → IsBooleanValued g → decide (fun i ↦ g (a i)) = true)
    (hE : Disjoint (queryAffineSpan a V₁ : Set (Fin (2 * m) → ZMod 2))
      (queryAffineSpan a V₂ : Set (Fin (2 * m) → ZMod 2))) :
    decide (fun i ↦ sumAffineIndicators V₁ V₂ (a i)) = true := by
  rw [mem_intersectingFlatPairs] at hmem
  rcases hmem with ⟨hV₁, hV₂, hcard⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  by_cases hp1 : p ∉ queryAffineSpan a V₁
  · obtain ⟨g, hg_sp, hg_bool, hg_eq⟩ :=
      exists_consistent_boolean_of_notMem_span hm hV₁ hV₂ hp hk a hp1
    have hfun : (fun i ↦ sumAffineIndicators V₁ V₂ (a i)) = fun i ↦ g (a i) :=
      funext fun i ↦ (hg_eq i).symm
    rw [hfun]
    exact hdet g hg_sp hg_bool
  · push Not at hp1
    have hp2 : p ∉ queryAffineSpan a V₂ := fun hp2 ↦
      Set.disjoint_left.mp hE hp1 hp2
    have hp_sym : affineFinset V₂ ∩ affineFinset V₁ = {p} := by
      rw [Finset.inter_comm]
      exact hp
    obtain ⟨g, hg_sp, hg_bool, hg_eq⟩ :=
      exists_consistent_boolean_of_notMem_span hm hV₂ hV₁ hp_sym hk a hp2
    have hfun : (fun i ↦ sumAffineIndicators V₁ V₂ (a i)) = fun i ↦ g (a i) := by
      funext i
      rw [hg_eq i, sumAffineIndicators_apply, sumAffineIndicators_apply, add_comm]
    rw [hfun]
    exact hdet g hg_sp hg_bool

/-! ### Lemma 4.3: Event `E` holds with probability at least `0.9` -/

private theorem card_affineFinset_queryAffineSpan_le {n q : ℕ} (a : Fin q → Fin n → Bool)
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred fun i : Fin q ↦ bitStringZModEquiv (a i) ∈ V]
    {t : ℝ}
    (hcount : (((Finset.univ : Finset (Fin q)).filter fun i ↦
      bitStringZModEquiv (a i) ∈ V).card : ℝ) < t) :
    ((affineFinset (queryAffineSpan a V)).card : ℝ) ≤ (2 : ℝ) ^ t := by
  let idx : Finset (Fin q) := Finset.univ.filter fun i ↦ bitStringZModEquiv (a i) ∈ V
  let Q : Finset (Fin n → ZMod 2) := idx.image (fun i ↦ bitStringZModEquiv (a i))
  have hQ_coe : (Q : Set (Fin n → ZMod 2)) =
      Set.range (fun i ↦ bitStringZModEquiv (a i)) ∩ (V : Set (Fin n → ZMod 2)) := by
    ext x
    simp only [Finset.mem_coe, Q, idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hiV, rfl⟩
      exact ⟨⟨i, rfl⟩, hiV⟩
    · rintro ⟨⟨i, rfl⟩, hiV⟩
      exact ⟨i, hiV, rfl⟩
  by_cases hQne : Q.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hQne
    have hWne : (queryAffineSpan a V : Set (Fin n → ZMod 2)).Nonempty := by
      refine ⟨q₀, subset_affineSpan (ZMod 2) _ ?_⟩
      rw [← hQ_coe]
      exact hq₀
    let diffs : Finset (Fin n → ZMod 2) := (Q.erase q₀).image (fun x ↦ x - q₀)
    have hdir_le : (queryAffineSpan a V).direction ≤ Submodule.span (ZMod 2) (diffs : Set _) := by
      rw [queryAffineSpan, ← hQ_coe, direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hmem_span : ∀ z ∈ Q, z - q₀ ∈ Submodule.span (ZMod 2) (diffs : Set _) := by
        intro z hz
        by_cases hzq : z = q₀
        · rw [hzq, sub_self]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzq, hz⟩, rfl⟩))
      have heq : x -ᵥ y = (x - q₀) - (y - q₀) := by
        change x - y = (x - q₀) - (y - q₀)
        abel
      dsimp only
      rw [heq]
      exact Submodule.sub_mem _ (hmem_span x hx) (hmem_span y hy)
    have hfr_le : Module.finrank (ZMod 2) (queryAffineSpan a V).direction ≤ diffs.card := by
      calc Module.finrank (ZMod 2) (queryAffineSpan a V).direction
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (diffs : Set _)) :=
            Submodule.finrank_mono hdir_le
        _ ≤ diffs.card := by
            simpa using finrank_span_le_card (R := ZMod 2) (s := (diffs : Set (Fin n → ZMod 2)))
    have hdiffs_lt : diffs.card < idx.card := by
      have h1 : diffs.card ≤ (Q.erase q₀).card := Finset.card_image_le
      have h2 : (Q.erase q₀).card < Q.card := Finset.card_erase_lt_of_mem hq₀
      have h3 : Q.card ≤ idx.card := Finset.card_image_le
      omega
    have hfr_lt : (Module.finrank (ZMod 2) (queryAffineSpan a V).direction : ℝ) < t := by
      have hnat : Module.finrank (ZMod 2) (queryAffineSpan a V).direction < idx.card :=
        lt_of_le_of_lt hfr_le hdiffs_lt
      exact lt_trans (Nat.cast_lt.mpr hnat) hcount
    rw [card_affineFinset_eq_of_nonempty (queryAffineSpan a V) hWne]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact le_of_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hfr_lt)
  · have hQempty : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQne
    have hWbot : queryAffineSpan a V = ⊥ :=
      le_antisymm (affineSpan_le.mpr (by rw [← hQ_coe, hQempty]; simp)) bot_le
    have hempty : affineFinset (queryAffineSpan a V) = ∅ := by
      ext x
      simp [mem_affineFinset, hWbot, AffineSubspace.notMem_bot]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Lemma 4.3**: For `m ≥ 5` (`n = 2 * m ≥ 10`), `q ≤ (2 * m) * 2 ^ m / 1000`, and any fixed
query tuple `a : Fin q → Fin (2 * m) → Bool`, the event `W₁ ∩ W₂ = ∅` occurs with probability at
least `9 / 10` over a uniform pair `(V₁, V₂) ∈ intersectingFlatPairs m`. -/
theorem lemma_4_3_event_prob_ge {m q : ℕ} (hm : 5 ≤ m)
    (hq : (q : ℝ) ≤ (2 * m : ℝ) * (2 : ℝ) ^ m / 1000)
    (a : Fin q → Fin (2 * m) → Bool) :
    by classical
       exact (9 / 10 : ℝ) ≤
         (((intersectingFlatPairs m).filter fun p ↦
           Disjoint (queryAffineSpan a p.1 : Set (Fin (2 * m) → ZMod 2))
             (queryAffineSpan a p.2 : Set (Fin (2 * m) → ZMod 2))).card : ℝ) /
         ((intersectingFlatPairs m).card : ℝ) := by
  classical
  set P := intersectingFlatPairs m
  set flats := AffineSubspace.flatFinset (ZMod 2) (Fin (2 * m) → ZMod 2) m
  let X (V₁ : AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) : ℕ :=
    (Finset.univ.filter fun i : Fin q ↦ bitStringZModEquiv (a i) ∈ V₁).card
  let t : ℝ := (2 * m : ℝ) / 10
  have ht_pos : (0 : ℝ) < t := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    dsimp [t]
    positivity
  let badFlats : Finset (AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :=
    flats.filter fun V₁ ↦ t ≤ (X V₁ : ℝ)
  let goodFlats : Finset (AffineSubspace (ZMod 2) (Fin (2 * m) → ZMod 2)) :=
    flats.filter fun V₁ ↦ (X V₁ : ℝ) < t
  set qb : ℕ := qBinom 2 (2 * m) m
  have hflats_card : flats.card = 2 ^ m * qb := by
    have hc := AffineSubspace.card_flatFinset (F := ZMod 2) (V := Fin (2 * m) → ZMod 2) m
    rw [Module.finrank_fin_fun, ZMod.card 2] at hc
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at hc
    exact hc
  have hqb_pos : 0 < qb := Nat.qBinom_pos 2 (by omega)
  have hflats_pos : (0 : ℝ) < (flats.card : ℝ) := by
    rw [hflats_card]
    positivity
  have hP_card : (P.card : ℝ) = (flats.card : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m * m)) := by
    have hc := card_intersectingFlatPairs m
    exact_mod_cast hc
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    rw [hP_card]
    positivity
  -- Step 1: Markov's inequality on `X(V₁)` gives `|badFlats| / |flats| ≤ 1 / 100`.
  have hsum_X : ∑ V₁ ∈ flats, X V₁ = q * qb := by
    calc ∑ V₁ ∈ flats, X V₁
        = ∑ V₁ ∈ flats, ∑ i : Fin q, if bitStringZModEquiv (a i) ∈ V₁ then 1 else 0 := by
          refine Finset.sum_congr rfl fun V₁ _ ↦ ?_
          simp [X]
      _ = ∑ i : Fin q, ∑ V₁ ∈ flats, if bitStringZModEquiv (a i) ∈ V₁ then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin q, (flats.filter fun V₁ ↦ bitStringZModEquiv (a i) ∈ V₁).card := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
      _ = ∑ _i : Fin q, qb := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hc := AffineSubspace.card_filter_mem_flatFinset (F := ZMod 2)
            (V := Fin (2 * m) → ZMod 2) (bitStringZModEquiv (a i)) m
          rw [Module.finrank_fin_fun, ZMod.card 2] at hc
          exact hc
      _ = q * qb := by simp
  have hmarkov : (badFlats.card : ℝ) / (flats.card : ℝ) ≤ 1 / 100 := by
    have h1 : t * (badFlats.card : ℝ) ≤ ∑ V₁ ∈ badFlats, (X V₁ : ℝ) := by
      calc t * (badFlats.card : ℝ)
          = ∑ _V₁ ∈ badFlats, t := by simp [mul_comm]
        _ ≤ ∑ V₁ ∈ badFlats, (X V₁ : ℝ) :=
            Finset.sum_le_sum fun V₁ hV₁ ↦ (Finset.mem_filter.mp hV₁).2
    have h2 : ∑ V₁ ∈ badFlats, (X V₁ : ℝ) ≤ ∑ V₁ ∈ flats, (X V₁ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have h3 : ∑ V₁ ∈ flats, (X V₁ : ℝ) = (q : ℝ) * (qb : ℝ) := by
      rw [← Nat.cast_sum, hsum_X, Nat.cast_mul]
    have h4 : (flats.card : ℝ) = (2 : ℝ) ^ m * (qb : ℝ) := by
      rw [hflats_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hqb_pos_r : (0 : ℝ) < (qb : ℝ) := Nat.cast_pos.mpr hqb_pos
    rw [div_le_iff₀ hflats_pos]
    have hmul : t * (badFlats.card : ℝ) ≤ (q : ℝ) * (qb : ℝ) := by linarith
    have hgoal_mul : t * (badFlats.card : ℝ) ≤ t * (1 / 100 * (flats.card : ℝ)) := by
      have hqt : (q : ℝ) ≤ t * (2 : ℝ) ^ m / 100 := by
        dsimp [t]
        linarith
      calc t * (badFlats.card : ℝ)
          ≤ (q : ℝ) * (qb : ℝ) := hmul
        _ ≤ (t * (2 : ℝ) ^ m / 100) * (qb : ℝ) := by gcongr
        _ = t * (1 / 100 * ((2 : ℝ) ^ m * (qb : ℝ))) := by ring
        _ = t * (1 / 100 * (flats.card : ℝ)) := by rw [h4]
    exact le_of_mul_le_mul_left hgoal_mul ht_pos
  -- Step 2: Count failure pairs `¬ Disjoint W₁ W₂` by fiber over `V₁ ∈ flats`.
  let failPairs := P.filter fun p ↦
    ¬ Disjoint (queryAffineSpan a p.1 : Set (Fin (2 * m) → ZMod 2))
      (queryAffineSpan a p.2 : Set (Fin (2 * m) → ZMod 2))
  let failW1V2 := P.filter fun p ↦
    (affineFinset (queryAffineSpan a p.1) ∩ affineFinset p.2).Nonempty
  have hfail_sub : failPairs ⊆ failW1V2 := by
    intro p hp
    simp only [failPairs, failW1V2, Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rw [Set.not_disjoint_iff] at hp
    obtain ⟨x, hx1, hx2⟩ := hp.2
    exact ⟨x, Finset.mem_inter.mpr ⟨mem_affineFinset.mpr hx1,
      mem_affineFinset.mpr (queryAffineSpan_le a p.2 hx2)⟩⟩
  have hfail_card_le : (failPairs.card : ℝ) ≤ (failW1V2.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hfail_sub)
  have hmaps_fail : ∀ p ∈ failW1V2, p.1 ∈ flats := fun p hp ↦ by
    have hmem : p ∈ P := (Finset.mem_filter.mp hp).1
    exact AffineSubspace.mem_flatFinset.mpr (mem_intersectingFlatPairs.mp hmem).1
  have hfiber_fail : ∀ V₁ ∈ flats,
      ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ) =
        ((affineFinset (queryAffineSpan a V₁)).card : ℝ) * (2 : ℝ) ^ (m * m) := by
    intro V₁ hV₁
    have hflat : V₁.IsFlatOfDim m := AffineSubspace.mem_flatFinset.mp hV₁
    have hsub : affineFinset (queryAffineSpan a V₁) ⊆ affineFinset V₁ := fun x hx ↦
      mem_affineFinset.mpr (queryAffineSpan_le a V₁ (mem_affineFinset.mp hx))
    have hbij : (failW1V2.filter fun p ↦ p.1 = V₁).card =
        ((partners V₁).filter fun V₂ ↦
          (affineFinset (queryAffineSpan a V₁) ∩ affineFinset V₂).Nonempty).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, failW1V2] at hp
        rcases hp with ⟨⟨hmem, hne⟩, rfl⟩
        simp only [Finset.mem_filter, partners, AffineSubspace.mem_flatFinset]
        exact ⟨⟨(mem_intersectingFlatPairs.mp hmem).2.1, hmem⟩, hne⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro V₂ hV₂
        simp only [Finset.mem_filter, partners] at hV₂
        exact ⟨(V₁, V₂), by simp [failW1V2, P, hV₂.1.2, hV₂.2], rfl⟩
    rw [hbij, card_partners_inter_nonempty hflat _ hsub]
    push_cast
    rfl
  have hfailW1V2_bound : (failW1V2.card : ℝ) ≤
      ((badFlats.card : ℝ) * (2 : ℝ) ^ m + (flats.card : ℝ) * (2 : ℝ) ^ t) * (2 : ℝ) ^ (m * m) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_fail, Nat.cast_sum]
    have hsplit : flats = badFlats ∪ goodFlats := by
      ext V₁
      simp only [badFlats, goodFlats, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; rcases le_or_gt t (X V₁ : ℝ) with hle | hlt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint badFlats goodFlats := by
      rw [Finset.disjoint_filter]
      intro V₁ _ h1 h2
      linarith
    have hsum_eq : ∑ V₁ ∈ flats, ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ) =
        ∑ V₁ ∈ badFlats, ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ) +
        ∑ V₁ ∈ goodFlats, ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    rw [hsum_eq]
    have hbad_le : ∑ V₁ ∈ badFlats, ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ) ≤
        (badFlats.card : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (m * m) := by
      calc ∑ V₁ ∈ badFlats, ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ)
          ≤ ∑ _V₁ ∈ badFlats, (2 : ℝ) ^ m * (2 : ℝ) ^ (m * m) := by
            refine Finset.sum_le_sum fun V₁ hV₁ ↦ ?_
            have hV₁_mem : V₁ ∈ flats := (Finset.mem_filter.mp hV₁).1
            have hflat : V₁.IsFlatOfDim m := AffineSubspace.mem_flatFinset.mp hV₁_mem
            rw [hfiber_fail V₁ hV₁_mem]
            have hle : (affineFinset (queryAffineSpan a V₁)).card ≤ (affineFinset V₁).card :=
              Finset.card_le_card fun x hx ↦
                mem_affineFinset.mpr (queryAffineSpan_le a V₁ (mem_affineFinset.mp hx))
            rw [card_affineFinset_eq_of_nonempty V₁ hflat.nonempty, hflat.finrank_direction] at hle
            have hle_real : ((affineFinset (queryAffineSpan a V₁)).card : ℝ) ≤ (2 : ℝ) ^ m := by
              exact_mod_cast hle
            gcongr
        _ = (badFlats.card : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (m * m) := by
            simp [mul_assoc]
    have hgood_le : ∑ V₁ ∈ goodFlats, ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ) ≤
        (flats.card : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (m * m) := by
      calc ∑ V₁ ∈ goodFlats, ((failW1V2.filter fun p ↦ p.1 = V₁).card : ℝ)
          ≤ ∑ _V₁ ∈ goodFlats, (2 : ℝ) ^ t * (2 : ℝ) ^ (m * m) := by
            refine Finset.sum_le_sum fun V₁ hV₁ ↦ ?_
            have hV₁_mem : V₁ ∈ flats := (Finset.mem_filter.mp hV₁).1
            have hlt : (X V₁ : ℝ) < t := (Finset.mem_filter.mp hV₁).2
            rw [hfiber_fail V₁ hV₁_mem]
            have hle_r := card_affineFinset_queryAffineSpan_le a V₁ hlt
            gcongr
        _ = (goodFlats.card : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (m * m) := by
            simp [mul_assoc]
        _ ≤ (flats.card : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (m * m) := by
            have hsub : goodFlats.card ≤ flats.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have hsub_r : (goodFlats.card : ℝ) ≤ (flats.card : ℝ) := Nat.cast_le.mpr hsub
            gcongr
    linarith
  -- Step 3: Divide by `P.card` and bound `2 ^ t / 2 ^ m = 2 ^ (-4 * m / 5) ≤ 2 ^ (-4) = 1 / 16`.
  have hfail_prob : (failPairs.card : ℝ) / (P.card : ℝ) ≤ 1 / 10 := by
    have hstep1 : (failPairs.card : ℝ) / (P.card : ℝ) ≤
        (badFlats.card : ℝ) / (flats.card : ℝ) + (2 : ℝ) ^ t / (2 : ℝ) ^ m := by
      rw [div_le_iff₀ hP_pos]
      have hden_pos : (0 : ℝ) < (flats.card : ℝ) * (2 : ℝ) ^ m := by positivity
      calc (failPairs.card : ℝ)
          ≤ (failW1V2.card : ℝ) := hfail_card_le
        _ ≤ ((badFlats.card : ℝ) * (2 : ℝ) ^ m + (flats.card : ℝ) * (2 : ℝ) ^ t) *
              (2 : ℝ) ^ (m * m) := hfailW1V2_bound
        _ = ((badFlats.card : ℝ) / (flats.card : ℝ) + (2 : ℝ) ^ t / (2 : ℝ) ^ m) *
              ((flats.card : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m * m))) := by
            have hfl0 : (flats.card : ℝ) ≠ 0 := ne_of_gt hflats_pos
            have h2m0 : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp
        _ = ((badFlats.card : ℝ) / (flats.card : ℝ) + (2 : ℝ) ^ t / (2 : ℝ) ^ m) * (P.card : ℝ) :=
            by rw [hP_card]
    have hpow_le : (2 : ℝ) ^ t / (2 : ℝ) ^ m ≤ 1 / 16 := by
      have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hexp : t - (m : ℝ) ≤ -4 := by
        dsimp [t]
        linarith
      have hdiv : (2 : ℝ) ^ t / (2 : ℝ) ^ m = (2 : ℝ) ^ (t - (m : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      rw [hdiv]
      calc (2 : ℝ) ^ (t - (m : ℝ))
          ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 1 / 16 := by
            rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            norm_num
    linarith
  -- Step 4: Pass from `failPairs` to its complement `goodPairs`.
  have hcompl : (P.filter fun p ↦
      Disjoint (queryAffineSpan a p.1 : Set (Fin (2 * m) → ZMod 2))
        (queryAffineSpan a p.2 : Set (Fin (2 * m) → ZMod 2))).card +
      failPairs.card = P.card := by
    exact Finset.card_filter_add_card_filter_not _
  have hcompl_r : ((P.filter fun p ↦
      Disjoint (queryAffineSpan a p.1 : Set (Fin (2 * m) → ZMod 2))
        (queryAffineSpan a p.2 : Set (Fin (2 * m) → ZMod 2))).card : ℝ) +
      (failPairs.card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast hcompl
  rw [le_div_iff₀ hP_pos]
  have hfail_mul : (failPairs.card : ℝ) ≤ (1 / 10 : ℝ) * (P.card : ℝ) :=
    (div_le_iff₀ hP_pos).mp hfail_prob
  linarith

/-! ### Theorem 1.4: Query complexity lower bound `Ω(k · log k)` -/

private theorem query_complexity_gt_of_oneSidedTester {m k q : ℕ} {R : Type*} [Fintype R]
    (hm : 5 ≤ m) (hk : 3 * 2 ^ m ≤ k) {p : ℝ} (hp : 1 / 10 < p)
    (T : NonAdaptiveTester (2 * m) q R) (hT : T.IsOneSidedBooleanityTester k p) :
    (2 * m : ℝ) * (2 : ℝ) ^ m / 1000 < (q : ℝ) := by
  classical
  by_contra hle
  push Not at hle
  set P := intersectingFlatPairs m
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (intersectingFlatPairs_nonempty m)
  -- Lower bound: average rejection probability over `P` is at least `p`.
  have hlower : (P.card : ℝ) * p ≤
      ∑ pair ∈ P, T.rejectProb (sumAffineIndicators pair.1 pair.2) := by
    calc (P.card : ℝ) * p
        = ∑ _pair ∈ P, p := by simp
      _ ≤ ∑ pair ∈ P, T.rejectProb (sumAffineIndicators pair.1 pair.2) := by
          refine Finset.sum_le_sum fun pair hpair ↦ ?_
          have hsp : IsFourierSparse k (sumAffineIndicators pair.1 pair.2) :=
            (sumAffineIndicators_isFourierSparse hpair).mono (by omega)
          have hnb : ¬ IsBooleanValued (sumAffineIndicators pair.1 pair.2) :=
            sumAffineIndicators_not_isBooleanValued hpair
          exact hT.le_rejectProb hsp hnb
  -- Swap sums over `pair ∈ P` and `r : R`.
  have hswap : ∑ pair ∈ P, T.rejectProb (sumAffineIndicators pair.1 pair.2) =
      ∑ r : R, (T.coins r).toReal *
        ((P.filter fun pair ↦
          T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false).card :
          ℝ) := by
    have hexpand : ∀ pair ∈ P,
        T.rejectProb (sumAffineIndicators pair.1 pair.2) =
          ∑ r : R, (T.coins r).toReal *
            if T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false
            then 1 else 0 := by
      intro pair _
      rw [T.rejectProb_eq_sum]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    simp
  -- For each coin outcome `r` with positive probability, the deterministic tester rejects at most
  -- `1 / 10` of pairs in `P`.
  have hupper : ∑ r : R, (T.coins r).toReal *
        ((P.filter fun pair ↦
          T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false).card :
          ℝ) ≤ (P.card : ℝ) * (1 / 10) := by
    have hterm : ∀ r ∈ (Finset.univ : Finset R),
        (T.coins r).toReal *
          ((P.filter fun pair ↦
            T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false).card :
            ℝ) ≤ (T.coins r).toReal * ((P.card : ℝ) * (1 / 10)) := by
      intro r _
      by_cases hr0 : (T.coins r).toReal = 0
      · simp [hr0]
      · have hr_pos : 0 < (T.coins r).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
        have hcr_ne : T.coins r ≠ 0 := fun h0 ↦ hr0 (by simp [h0])
        have hdet : ∀ g : (Fin (2 * m) → Bool) → ℝ,
            IsFourierSparse k g → IsBooleanValued g →
            T.decide r (fun i ↦ g (T.queries r i)) = true := by
          intro g hg_sp hg_bool
          have hacc : T.acceptProb g = 1 := hT.acceptProb_eq_one hg_sp hg_bool
          exact (T.acceptProb_eq_one_iff g).mp hacc r hcr_ne
        have hsub : P.filter (fun pair ↦
              Disjoint (queryAffineSpan (T.queries r) pair.1 : Set (Fin (2 * m) → ZMod 2))
                (queryAffineSpan (T.queries r) pair.2 : Set (Fin (2 * m) → ZMod 2))) ⊆
            P.filter (fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = true) := by
          intro pair hpair
          simp only [Finset.mem_filter] at hpair ⊢
          exact ⟨hpair.1, lemma_4_2_event_implies_accept (by omega) hk hpair.1
            (T.queries r) (T.decide r) hdet hpair.2⟩
        have hprob := lemma_4_3_event_prob_ge hm hle (T.queries r)
        have hacc_ge : (9 / 10 : ℝ) * (P.card : ℝ) ≤
            ((P.filter fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = true).card :
              ℝ) := by
          have h1 : (9 / 10 : ℝ) * (P.card : ℝ) ≤
              ((P.filter fun pair ↦
                Disjoint (queryAffineSpan (T.queries r) pair.1 : Set (Fin (2 * m) → ZMod 2))
                  (queryAffineSpan (T.queries r) pair.2 : Set (Fin (2 * m) → ZMod 2))).card : ℝ) :=
            (le_div_iff₀ hP_pos).mp hprob
          have h2 : ((P.filter fun pair ↦
                Disjoint (queryAffineSpan (T.queries r) pair.1 : Set (Fin (2 * m) → ZMod 2))
                  (queryAffineSpan (T.queries r) pair.2 : Set (Fin (2 * m) → ZMod 2))).card : ℝ) ≤
              ((P.filter fun pair ↦
                T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = true).card
                : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          linarith
        have hpart : (P.filter fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = true).card +
            (P.filter fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false).card
            = P.card := by
          have hneg : (P.filter fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false) =
              P.filter fun pair ↦
                ¬ (T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = true) :=
            by
              ext pair
              simp only [Finset.mem_filter, Bool.not_eq_true]
          rw [hneg]
          exact Finset.card_filter_add_card_filter_not _
        have hpart_r : ((P.filter fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = true).card :
              ℝ) +
            ((P.filter fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false).card :
              ℝ) = (P.card : ℝ) := by
          exact_mod_cast hpart
        have hrej_le : ((P.filter fun pair ↦
              T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false).card :
              ℝ) ≤ (P.card : ℝ) * (1 / 10) := by
          linarith
        exact mul_le_mul_of_nonneg_left hrej_le (le_of_lt hr_pos)
    have hsum_coins : ∑ r : R, (T.coins r).toReal = 1 := by
      have hsum : ∑ r : R, T.coins r = 1 := by
        simpa [tsum_fintype] using T.coins.tsum_coe
      have hne : ∀ r ∈ (Finset.univ : Finset R), T.coins r ≠ ⊤ :=
        fun r _ ↦ T.coins.apply_ne_top r
      rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]
    calc ∑ r : R, (T.coins r).toReal *
          ((P.filter fun pair ↦
            T.decide r (fun i ↦ sumAffineIndicators pair.1 pair.2 (T.queries r i)) = false).card :
            ℝ)
        ≤ ∑ r : R, (T.coins r).toReal * ((P.card : ℝ) * (1 / 10)) :=
          Finset.sum_le_sum hterm
      _ = (∑ r : R, (T.coins r).toReal) * ((P.card : ℝ) * (1 / 10)) := by
          rw [← Finset.sum_mul]
      _ = (P.card : ℝ) * (1 / 10) := by rw [hsum_coins, one_mul]
  have hcontra : (P.card : ℝ) * p ≤ (P.card : ℝ) * (1 / 10) := by linarith
  have hp_le : p ≤ 1 / 10 := le_of_mul_le_mul_left hcontra hP_pos
  linarith

/-- **Theorem 1.4 (explicit constants)**: For every `k ≥ 96`, every success probability
`p > 1 / 10`, and `n = 2 * Nat.log 2 (k / 3)`, any non-adaptive one-sided error Booleanity tester
for `k`-Fourier-sparse functions on `n` variables makes strictly more than
`(1 / 6000) * k * log₂ k` queries. -/
theorem thm_1_4_testing_lower_bound_explicit {k q : ℕ} {R : Type*} [Fintype R]
    (hk : 96 ≤ k) {p : ℝ} (hp : 1 / 10 < p)
    (T : NonAdaptiveTester (2 * Nat.log 2 (k / 3)) q R)
    (hT : T.IsOneSidedBooleanityTester k p) :
    (1 / 6000 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) < (q : ℝ) := by
  let m := Nat.log 2 (k / 3)
  have hm5 : 5 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow_le : 2 ^ m ≤ k / 3 := Nat.pow_log_le_self 2 (by omega)
  have h3pow_le : 3 * 2 ^ m ≤ k := by omega
  have hlt_pow : k / 3 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k / 3)
  have hk_lt : k < 6 * 2 ^ m := by
    have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hq_gt : (2 * m : ℝ) * (2 : ℝ) ^ m / 1000 < (q : ℝ) :=
    query_complexity_gt_of_oneSidedTester (m := m) hm5 h3pow_le hp T hT
  have hk_le_sq : k ≤ 2 ^ (2 * m) := by
    have h6_le : 6 ≤ 2 ^ m := by
      have h32 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm5
      omega
    calc k ≤ 6 * 2 ^ m := le_of_lt hk_lt
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h6_le
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hlog_le : Real.logb 2 (k : ℝ) ≤ (2 * m : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_le_r : (k : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hk_le_sq
    calc Real.logb 2 (k : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 * m)) := Real.logb_le_logb_of_le (by norm_num) hk_pos hk_le_r
      _ = (2 * m : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          push_cast
          rfl
  have hk_le_r : (k : ℝ) ≤ 6 * (2 : ℝ) ^ m := by exact_mod_cast le_of_lt hk_lt
  have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ k))
  have hprod : (k : ℝ) * Real.logb 2 (k : ℝ) ≤ 6 * ((2 * m : ℝ) * (2 : ℝ) ^ m) := by
    calc (k : ℝ) * Real.logb 2 (k : ℝ)
        ≤ (6 * (2 : ℝ) ^ m) * (2 * m : ℝ) := by gcongr
      _ = 6 * ((2 * m : ℝ) * (2 : ℝ) ^ m) := by ring
  linarith

/-- **Theorem 1.4**: Every non-adaptive one-sided error tester for Booleanity of `k`-Fourier-sparse
functions has query complexity `Ω(k · log k)`. -/
theorem thm_1_4_testing_lower_bound.{u} :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ n : ℕ,
      ∀ {q : ℕ} {R : Type u} [Fintype R] (T : NonAdaptiveTester n q R),
        T.IsOneSidedBooleanityTester k (2 / 3) →
        c * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (q : ℝ) := by
  refine ⟨1 / 6000, by norm_num, 96, fun k hk ↦ ⟨2 * Nat.log 2 (k / 3), fun T hT ↦ ?_⟩⟩
  exact le_of_lt (thm_1_4_testing_lower_bound_explicit hk (by norm_num) T hT)

end Papers.lipics_ccc_2015_58
