module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Pouzet, Hamza Si Kaddour,
   "Isomorphy up to complementation", arXiv:1501.05181v1, https://arxiv.org/abs/1501.05181.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_1501_05181.BinaryReconstruction
public import Papers.arxiv_1501_05181.Defs
public import Papers.arxiv_1501_05181.Monomorphic

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic

/-!
# Compactness and Existence of Hypomorphy and Vertex Reconstruction Thresholds

This module formalizes Theorem 1, the canonical threshold functions `s(h)` and `v(h)` of Section 1,
and all of Section 3 of Maurice Pouzet and Hamza Si Kaddour, *Isomorphy up to complementation*
(`arXiv:1501.05181v1`), under standard Lean axioms: threshold pairs (`IsThresholdPair`) and their
universe-polymorphic lifting, infinite `psi h`-reconstruction via Fraïssé's Ramsey reduction,
Tychonoff compactness on the product space `[ℕ^*]^h → Bool` for both fixed-`k` and all-`k`
hypomorphy up to complementation, the polymorphic threshold existence theorem, and the canonical
threshold functions `hypomorphyThreshold` (`s(h)`) and `vertexThreshold` (`v(h)`).

## Main declarations

- `Papers.«arxiv-1501.05181».IsThresholdPair`, `not_isThresholdPair_of_le`,
  `IsThresholdPair.isEqUpToCompl`, `isThresholdPair_iff_forall`: threshold pairs `(k, t)` on `ℕ`,
  lower bound `h + 1 ≤ k ≤ t` for `1 ≤ h`, and universe-polymorphic lifting to arbitrary ground
  types.
- `Papers.«arxiv-1501.05181».isEqUpToCompl_of_infinite_isKHypomorphicUpToCompl_psi`,
  `exists_ici_one_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair`,
  `exists_pnat_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair`,
  `exists_ici_one_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists`,
  `exists_pnat_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists`: infinite
  `psi h`-reconstruction and Tychonoff compactness on `{n : ℕ | 1 ≤ n}` and `ℕ+`.
- `Papers.«arxiv-1501.05181».exists_isThresholdPair_psi`, `exists_isThresholdPair`,
  `exists_threshold_forall_isEqUpToCompl`, `exists_threshold_forall_isEqUpToCompl_of_finite`:
  existence of finite vertex thresholds at `k = psi h` and polymorphic threshold existence.
- `Papers.«arxiv-1501.05181».hypomorphyThreshold`, `vertexThreshold`,
  `exists_isThresholdPair_hypomorphyThreshold`,
  `isThresholdPair_hypomorphyThreshold_vertexThreshold`, `isEqUpToCompl_of_hypomorphyThreshold`,
  `hypomorphyThreshold_le_vertexThreshold`, `hypomorphyThreshold_le_of_isThresholdPair`,
  `not_isThresholdPair_of_lt_hypomorphyThreshold`, `vertexThreshold_le_of_isThresholdPair`,
  `not_isThresholdPair_of_lt_vertexThreshold`, `hypomorphyThreshold_le_psi`,
  `hypomorphyThreshold_zero`, `vertexThreshold_zero`, `succ_le_hypomorphyThreshold`,
  `succ_le_vertexThreshold`: canonical thresholds `s(h)` and `v(h)` with minimality, base-case,
  upper-bound, and polymorphic reconstruction APIs.

## Source correspondence

Corresponds to `main.tex`, Sections 1 and 3
(lines 137–139 and 507–522):
- `\label{thm1}` (Theorem 1, line 137): `exists_isThresholdPair`,
  `exists_threshold_forall_isEqUpToCompl`, `exists_threshold_forall_isEqUpToCompl_of_finite`.
- Line 139 (`s(h)` and `v(h)`): `hypomorphyThreshold`, `vertexThreshold`, and their minimality APIs.
- `\label{claim:compactness}` (Claim 2, lines 509–519) & line 521:
  `exists_ici_one_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists`,
  `exists_pnat_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists`,
  `exists_ici_one_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair`,
  `exists_pnat_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair`,
  `isEqUpToCompl_of_infinite_isKHypomorphicUpToCompl_psi`, `exists_isThresholdPair_psi`.
-/

public section

open scoped Hypergraph

namespace Papers.arxiv_1501_05181

/-! ### 0. Private vertex-set transport helpers -/

section TransportHelpers

private def mapSub {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂) (s : Set α) : Set β :=
  {b : β | ∃ x : ↥W₁, x.1 ∈ s ∧ (e x).1 = b}

private lemma mem_mapSub_iff {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {s : Set α} {b : β} : b ∈ mapSub e s ↔ ∃ x : ↥W₁, x.1 ∈ s ∧ (e x).1 = b := Iff.rfl

private lemma mapSub_subset {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂) (s : Set α) :
    mapSub e s ⊆ W₂ := by rintro _ ⟨x, _, rfl⟩; exact (e x).2

private lemma mapSub_mono {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {s t : Set α} (h : s ⊆ t) : mapSub e s ⊆ mapSub e t := by
  rintro _ ⟨x, hxs, rfl⟩; exact ⟨x, h hxs, rfl⟩

private lemma mapSub_symm_mapSub {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {s : Set α} (hs : s ⊆ W₁) : mapSub e.symm (mapSub e s) = s := by
  ext a; simp only [mem_mapSub_iff]
  refine ⟨?_, fun has ↦ ⟨e ⟨a, hs has⟩, ⟨⟨a, hs has⟩, has, rfl⟩,
    congrArg Subtype.val (e.symm_apply_apply ⟨a, hs has⟩)⟩⟩
  rintro ⟨y, ⟨x, hxs, hxy⟩, hya⟩
  have hx : e.symm y = x := by rw [Subtype.ext hxy.symm, e.symm_apply_apply]
  exact hya ▸ congrArg Subtype.val hx ▸ hxs

private lemma mapSub_subset_iff {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {s t : Set α} (hs : s ⊆ W₁) (ht : t ⊆ W₁) : mapSub e s ⊆ mapSub e t ↔ s ⊆ t :=
  ⟨fun h ↦ by rw [← mapSub_symm_mapSub e hs, ← mapSub_symm_mapSub e ht]; exact mapSub_mono e.symm h,
    mapSub_mono e⟩

private def transportOnSet {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    (G : Hypergraph α) : Hypergraph β where
  vertexSet := W₂
  edgeSet := mapSub e '' E(G)
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨s, _, rfl⟩; exact mapSub_subset e s

@[simp] private lemma transportOnSet_vertexSet {α β : Type*} {W₁ : Set α} {W₂ : Set β}
    (e : ↥W₁ ≃ ↥W₂) (G : Hypergraph α) : V(transportOnSet e G) = W₂ := rfl

private lemma transportOnSet_symm_transportOnSet {α β : Type*} {W₁ : Set α} {W₂ : Set β}
    (e : ↥W₁ ≃ ↥W₂) {G : Hypergraph α} (hG : V(G) = W₁) :
    transportOnSet e.symm (transportOnSet e G) = G := by
  refine Hypergraph.ext hG.symm (Set.ext fun x ↦ ?_)
  simp only [transportOnSet, Set.mem_image]
  refine ⟨?_, fun hx ↦ ⟨mapSub e x, ⟨x, hx, rfl⟩,
    mapSub_symm_mapSub e (hG ▸ G.subset_vertexSet_of_mem_edgeSet hx)⟩⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rwa [mapSub_symm_mapSub e (hG ▸ G.subset_vertexSet_of_mem_edgeSet hs)]

private lemma mapSet_equivOfEq_trans_eq_mapSub {α β : Type*} {W₁ : Set α} {W₂ : Set β}
    (e : ↥W₁ ≃ ↥W₂) {G : Hypergraph α} (hG : V(G) = W₁) (s : Set α) :
    Hypergraph.mapSet ((Set.equivOfEq hG).trans e : V(G) ≃ V(transportOnSet e G)) s =
      mapSub e s := by
  ext b; simp only [Hypergraph.mem_mapSet_iff, mem_mapSub_iff]
  refine ⟨fun ⟨x, hxs, hb⟩ ↦ ⟨Set.equivOfEq hG x, hxs, hb⟩, fun ⟨y, hys, hb⟩ ↦
    ⟨Set.equivOfEq hG.symm y, hys, ?_⟩⟩
  have heq : Set.equivOfEq hG (Set.equivOfEq hG.symm y) = y := Subtype.ext rfl
  exact congrArg (fun z ↦ (e z).1) heq ▸ hb

private def transportOnSetIso {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {G : Hypergraph α} (hG : V(G) = W₁) : G.Iso (transportOnSet e G) where
  toEquiv := (Set.equivOfEq hG).trans e
  map_edgeSet' := by
    rw [show Hypergraph.mapSet ((Set.equivOfEq hG).trans e : V(G) ≃ V(transportOnSet e G)) =
      mapSub e from funext (mapSet_equivOfEq_trans_eq_mapSub e hG)]; rfl

private lemma isUniform_transportOnSet_iff {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {G : Hypergraph α} (hG : V(G) = W₁) {h : ℕ} :
    (transportOnSet e G).IsUniform h ↔ G.IsUniform h :=
  (transportOnSetIso e hG).isUniform_iff.symm

private lemma mapSub_mem_kSubsetsOn_iff {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {k : ℕ} {s : Set α} (hs : s ⊆ W₁) :
    mapSub e s ∈ kSubsetsOn W₂ k ↔ s ∈ kSubsetsOn W₁ k := by
  let eG : V(Hypergraph.trivialOn W₁) ≃ V(transportOnSet e (Hypergraph.trivialOn W₁)) := e
  have hmap : Hypergraph.mapSet eG s = mapSub e s :=
    Set.ext fun _ ↦ (Hypergraph.mem_mapSet_iff eG).trans (mem_mapSub_iff e).symm
  rw [← hmap]; exact mapSet_mem_kSubsetsOn_iff eG hs

private lemma transportOnSet_ucompl {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    (h : ℕ) {G : Hypergraph α} (hG : V(G) = W₁) :
    transportOnSet e (ucompl h G) = ucompl h (transportOnSet e G) := by
  refine Hypergraph.ext rfl (Set.ext fun t ↦ ?_)
  simp only [transportOnSet, mem_ucompl_edgeSet_iff, Set.mem_image, hG]
  refine ⟨?_, fun ⟨htk, htE⟩ ↦ ⟨mapSub e.symm t, ⟨(mapSub_mem_kSubsetsOn_iff e.symm htk.1).mpr htk,
    fun hsE ↦ htE ⟨mapSub e.symm t, hsE, mapSub_symm_mapSub e.symm htk.1⟩⟩,
    mapSub_symm_mapSub e.symm htk.1⟩⟩
  rintro ⟨s, ⟨hsk, hsE⟩, rfl⟩
  refine ⟨(mapSub_mem_kSubsetsOn_iff e hsk.1).mpr hsk, fun ⟨s', hs'E, hEq⟩ ↦ hsE ?_⟩
  have h1 := mapSub_symm_mapSub e (hG ▸ G.subset_vertexSet_of_mem_edgeSet hs'E)
  have h2 := mapSub_symm_mapSub e hsk.1
  exact (by rw [← h1, hEq, h2] : s' = s) ▸ hs'E

private lemma isEqUpToCompl_transportOnSet_iff {α β : Type*} {W₁ : Set α} {W₂ : Set β}
    (e : ↥W₁ ≃ ↥W₂) {h : ℕ} {G G' : Hypergraph α} (hG : V(G) = W₁) (hG' : V(G') = W₁) :
    IsEqUpToCompl h (transportOnSet e G) (transportOnSet e G') ↔ IsEqUpToCompl h G G' := by
  simp only [isEqUpToCompl_iff, transportOnSet_vertexSet, hG, hG', true_and]
  refine or_congr ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩ ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · rw [← transportOnSet_symm_transportOnSet e hG, hEq, transportOnSet_symm_transportOnSet e hG']
  · rw [← transportOnSet_ucompl e h hG'] at hEq
    rw [← transportOnSet_symm_transportOnSet e hG, hEq,
      transportOnSet_symm_transportOnSet e ((ucompl_vertexSet h G').trans hG')]
  · rw [hEq, transportOnSet_ucompl e h hG']

private lemma isKHypomorphicUpToCompl_transportOnSet_iff {α β : Type*} {W₁ : Set α} {W₂ : Set β}
    (e : ↥W₁ ≃ ↥W₂) {h k : ℕ} {G G' : Hypergraph α} (hG : V(G) = W₁) (hG' : V(G') = W₁) :
    IsKHypomorphicUpToCompl h k (transportOnSet e G) (transportOnSet e G') ↔
      IsKHypomorphicUpToCompl h k G G' := by
  let φ := transportOnSetIso e hG; let φ' := transportOnSetIso e hG'
  have hmap_eq := mapSet_equivOfEq_trans_eq_mapSub e hG
  have hmap_eq' := mapSet_equivOfEq_trans_eq_mapSub e hG'
  refine ⟨fun htrans ↦ ⟨hG.trans hG'.symm, fun K hK ↦ ?_⟩, fun hhyp ↦ ⟨rfl, fun L hL ↦ ?_⟩⟩
  · have hKb := (mapSub_mem_kSubsetsOn_iff e (hG ▸ hK.1)).mpr (hG ▸ hK)
    have h1 : IsIso (G.induce K) ((transportOnSet e G).induce (mapSub e K)) :=
      hmap_eq K ▸ ⟨isoInduce φ hK.1⟩
    have h2 : IsIso (G'.induce K) ((transportOnSet e G').induce (mapSub e K)) :=
      hmap_eq' K ▸ ⟨isoInduce φ' (hG'.symm ▸ hG ▸ hK.1)⟩
    rcases htrans.2 (mapSub e K) hKb with hiso | hiso
    · exact Or.inl ((h1.trans hiso).trans h2.symm)
    · exact Or.inr ((h1.trans hiso).trans (h2.ucompl h).symm)
  · let K : Set α := mapSub e.symm L
    have hKW₁ : K ∈ kSubsetsOn W₁ k := (mapSub_mem_kSubsetsOn_iff e.symm hL.1).mpr hL
    have hKL : mapSub e K = L := mapSub_symm_mapSub e.symm hL.1
    have h1 : IsIso (G.induce K) ((transportOnSet e G).induce L) :=
      hKL ▸ hmap_eq K ▸ ⟨isoInduce φ (hG.symm ▸ hKW₁.1)⟩
    have h2 : IsIso (G'.induce K) ((transportOnSet e G').induce L) :=
      hKL ▸ hmap_eq' K ▸ ⟨isoInduce φ' (hG'.symm ▸ hKW₁.1)⟩
    rcases hhyp.2 K (hG.symm ▸ hKW₁) with hiso | hiso
    · exact Or.inl ((h1.symm.trans hiso).trans h2)
    · exact Or.inr ((h1.symm.trans hiso).trans (h2.ucompl h))

private def restrictSubEquiv {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {S : Set α} (hS : S ⊆ W₁) : ↥S ≃ ↥(mapSub e S) where
  toFun x := ⟨(e ⟨x.1, hS x.2⟩).1, ⟨⟨x.1, hS x.2⟩, x.2, rfl⟩⟩
  invFun y := ⟨(e.symm ⟨y.1, mapSub_subset e S y.2⟩).1, by
    rcases y.2 with ⟨u, huS, hyu⟩
    rw [show (⟨y.1, mapSub_subset e S y.2⟩ : ↥W₂) = e u from Subtype.ext hyu.symm,
      e.symm_apply_apply]
    exact huS⟩
  left_inv x := Subtype.ext (by dsimp only; exact congrArg Subtype.val (e.symm_apply_apply _))
  right_inv y := Subtype.ext (by dsimp only; exact congrArg Subtype.val (e.apply_symm_apply _))

private lemma transportOnSet_induce {α β : Type*} {W₁ : Set α} {W₂ : Set β} (e : ↥W₁ ≃ ↥W₂)
    {G : Hypergraph α} (hG : V(G) = W₁) {S : Set α} (hS : S ⊆ W₁) :
    (transportOnSet e G).induce (mapSub e S) =
      transportOnSet (restrictSubEquiv e hS) (G.induce S) := by
  refine Hypergraph.ext (Set.inter_eq_right.mpr (mapSub_subset e S)) (Set.ext fun t ↦ ?_)
  have hmap_restr : ∀ s : Set α, s ⊆ S → mapSub (restrictSubEquiv e hS) s = mapSub e s :=
    fun s hsS ↦ Set.ext fun b ↦ ⟨fun ⟨x, hxs, hb⟩ ↦ ⟨⟨x.1, hS x.2⟩, hxs, hb⟩,
      fun ⟨x, hxs, hb⟩ ↦ ⟨⟨x.1, hsS hxs⟩, hxs, hb⟩⟩
  simp only [Hypergraph.mem_induce_edgeSet_iff, transportOnSet, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, hsE, rfl⟩, hsub⟩
    have hsS := (mapSub_subset_iff e (hG ▸ G.subset_vertexSet_of_mem_edgeSet hsE) hS).mp hsub
    exact ⟨s, ⟨hsE, hsS⟩, hmap_restr s hsS⟩
  · rintro ⟨s, ⟨hsE, hsS⟩, rfl⟩
    rw [hmap_restr s hsS]; exact ⟨⟨s, hsE, rfl⟩, (mapSub_subset_iff e (hsS.trans hS) hS).mpr hsS⟩

private lemma exists_finite_superset_ncard_eq_of_le_encard {α : Type*} {F V : Set α}
    (hFV : F ⊆ V) (hFfin : F.Finite) {t : ℕ} (hFt : F.ncard ≤ t) (htV : (t : ℕ∞) ≤ V.encard) :
    ∃ W, F ⊆ W ∧ W ⊆ V ∧ W.Finite ∧ W.ncard = t := by
  rcases V.finite_or_infinite with hVfin | hVinf
  · rw [← hVfin.cast_ncard_eq, Nat.cast_le] at htV
    have hsdiff_fin : (V \ F).Finite := hVfin.sdiff
    have hsdiff_card : t - F.ncard ≤ hsdiff_fin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hsdiff_fin, Set.ncard_sdiff hFV hFfin]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hsdiff_card
    have hSVF : (S : Set α) ⊆ V \ F := fun x hx ↦ hsdiff_fin.mem_toFinset.mp (hSsub hx)
    have hdisj : Disjoint F (S : Set α) := Set.disjoint_left.mpr fun _ hxF hxS ↦ (hSVF hxS).2 hxF
    refine ⟨F ∪ (S : Set α), Set.subset_union_left,
      Set.union_subset hFV (hSVF.trans Set.sdiff_subset), hFfin.union S.finite_toSet, ?_⟩
    rw [Set.ncard_union_eq hdisj hFfin S.finite_toSet, Set.ncard_coe_finset, hScard]; omega
  · obtain ⟨W, hWfin, hFW, hWV, hWc⟩ := hVinf.exists_superset_ncard_eq hFV hFfin hFt
    exact ⟨W, hFW, hWV, hWfin, hWc⟩

private lemma finite_iio_nat (n : ℕ) : (Set.Iio n : Set ℕ).Finite := Set.finite_lt_nat n

private lemma ncard_iio_nat (n : ℕ) : (Set.Iio n : Set ℕ).ncard = n := by
  rw [show (Set.Iio n : Set ℕ) = ((Finset.range n : Finset ℕ) : Set ℕ) by ext; simp,
    Set.ncard_coe_finset, Finset.card_range]

private noncomputable def equivIioOfFiniteNcardEq {α : Type*} {W : Set α} (hW : W.Finite) {n : ℕ}
    (hc : W.ncard = n) : ↥W ≃ ↥(Set.Iio n : Set ℕ) := by
  have : Fintype ↥W := hW.fintype
  have hcard : Fintype.card ↥W = n := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hc]
  exact (Fintype.equivFinOfCardEq hcard).trans
    ⟨fun i ↦ ⟨i.1, i.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end TransportHelpers

/-! ### 1. Threshold Pairs `IsThresholdPair` and Universe-Polymorphic Lifting -/

section ThresholdPairs

/-- `IsThresholdPair h k t` holds when `k ≤ t` and any two `h`-uniform hypergraphs on the same
subset of `ℕ` of extended cardinality at least `t` that are `k`-hypomorphic up to complementation
are equal up to complementation. -/
def IsThresholdPair (h k t : ℕ) : Prop :=
  k ≤ t ∧ ∀ H H' : Hypergraph ℕ, H.IsUniform h → H'.IsUniform h →
    (t : ℕ∞) ≤ V(H).encard → IsKHypomorphicUpToCompl h k H H' → IsEqUpToCompl h H H'

/-- Definitional unfolding of `IsThresholdPair`. -/
lemma isThresholdPair_def (h k t : ℕ) :
    IsThresholdPair h k t ↔
      k ≤ t ∧ ∀ H H' : Hypergraph ℕ, H.IsUniform h → H'.IsUniform h →
        (t : ℕ∞) ≤ V(H).encard → IsKHypomorphicUpToCompl h k H H' → IsEqUpToCompl h H H' :=
  Iff.rfl

/-- Characterization of `IsThresholdPair`. -/
@[simp, grind =]
theorem isThresholdPair_iff {h k t : ℕ} :
    IsThresholdPair h k t ↔
      k ≤ t ∧ ∀ H H' : Hypergraph ℕ, H.IsUniform h → H'.IsUniform h →
        (t : ℕ∞) ≤ V(H).encard → IsKHypomorphicUpToCompl h k H H' → IsEqUpToCompl h H H' :=
  Iff.rfl

/-- Upward monotonicity of `IsThresholdPair` in the vertex threshold `t`. -/
theorem IsThresholdPair.mono_right {h k t t' : ℕ} (ht : IsThresholdPair h k t) (hle : t ≤ t') :
    IsThresholdPair h k t' :=
  ⟨ht.1.trans hle, fun H H' hH hH' hv hhyp ↦
    ht.2 H H' hH hH' ((Nat.cast_le.mpr hle).trans hv) hhyp⟩

/-- At `h = 0`, every pair `(k, t)` with `k ≤ t` is a threshold pair. -/
theorem isThresholdPair_zero {k t : ℕ} (hkt : k ≤ t) : IsThresholdPair 0 k t :=
  ⟨hkt, fun _ _ hH hH' _ hhyp ↦ isEqUpToCompl_zero hhyp.1 hH hH'⟩

/-- For `1 ≤ h` and `k ≤ h`, no vertex bound `t` makes `(k, t)` a threshold pair at arity `h`:
a single-edge `h`-uniform hypergraph and the edgeless hypergraph on `Set.Iio (max t (h + 1))` are
`k`-hypomorphic up to complementation without being equal up to complementation. -/
theorem not_isThresholdPair_of_le {h k : ℕ} (hh : 1 ≤ h) (hk : k ≤ h) (t : ℕ) :
    ¬ IsThresholdPair h k t := by
  intro ht
  let n : ℕ := max t (h + 1)
  let V : Set ℕ := Set.Iio n
  let A₀ : Set ℕ := Set.Iio h
  have hn_ge : h + 1 ≤ n := le_max_right t (h + 1)
  have hVfin : V.Finite := finite_iio_nat n
  have hVcard : V.ncard = n := ncard_iio_nat n
  have hA₀sub : A₀ ⊆ V := fun x hx ↦ Set.mem_Iio.mpr (lt_of_lt_of_le (Set.mem_Iio.mp hx) (by omega))
  have hA₀fin : A₀.Finite := finite_iio_nat h
  have hA₀card : A₀.ncard = h := ncard_iio_nat h
  let H : Hypergraph ℕ :=
    { vertexSet := V
      edgeSet := {A₀}
      subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ he ▸ hA₀sub }
  let H' : Hypergraph ℕ := Hypergraph.trivialOn V
  have hHu : H.IsUniform h := fun _ he ↦ he ▸ ⟨hA₀fin, hA₀card⟩
  have hH'u : H'.IsUniform h := Hypergraph.trivialOn_isUniform V h
  have hv_enc : (t : ℕ∞) ≤ V(H).encard := by
    rw [show V(H) = V from rfl, ← hVfin.cast_ncard_eq, hVcard, Nat.cast_le]
    exact le_max_left t (h + 1)
  have hhyp : IsKHypomorphicUpToCompl h k H H' := by
    refine ⟨rfl, fun K hK ↦ ?_⟩
    by_cases hKA₀ : A₀ ⊆ K
    · have hEqK : A₀ = K := Set.eq_of_subset_of_ncard_le hKA₀
        (by rw [hK.2.2, hA₀card]; exact hk) hK.2.1
      subst hEqK
      have hCompl : H.induce A₀ = ucompl h (H'.induce A₀) := by
        have hVH'A₀ : V(H'.induce A₀) = A₀ := induce_vertexSet_of_subset (H := H') hA₀sub
        refine Hypergraph.ext (by simp [H, H']) (Set.ext fun e ↦ ?_)
        simp only [Hypergraph.mem_induce_edgeSet_iff, mem_ucompl_edgeSet_iff, hVH'A₀, H, H',
          Set.mem_singleton_iff, Hypergraph.trivialOn_edgeSet, Set.mem_empty_iff_false, false_and,
          not_false_eq_true, and_true]
        refine ⟨?_, fun ⟨heA₀, _, hec⟩ ↦ ⟨Set.eq_of_subset_of_ncard_le heA₀
            (by rw [hA₀card, hec]) hA₀fin, heA₀⟩⟩
        rintro ⟨rfl, -⟩
        exact ⟨Set.Subset.rfl, hA₀fin, hA₀card⟩
      exact Or.inr (hCompl ▸ IsIso.refl _)
    · have hEqInd : H.induce K = H'.induce K := by
        ext e
        · rfl
        · simp only [Hypergraph.mem_induce_edgeSet_iff, H, H', Set.mem_singleton_iff,
            Hypergraph.trivialOn_edgeSet, Set.mem_empty_iff_false, false_and, iff_false, not_and]
          rintro rfl
          exact hKA₀
      rw [hEqInd]
      exact IsIsoUpToCompl.refl h _
  have heq := ht.2 H H' hHu hH'u hv_enc hhyp
  rcases heq.2 with hEq | hCompl
  · have hmem : A₀ ∈ E(H) := rfl
    rw [hEq] at hmem
    exact Set.notMem_empty A₀ hmem
  · have hszH : H.size = 1 := by simp [Hypergraph.size_def, H]
    have hszH' : H'.size = 0 := Hypergraph.trivialOn_size V
    have hsum := size_add_size_ucompl hVfin hH'u
    rw [← hCompl, hszH, hszH', zero_add, show V(H') = V from rfl, hVcard] at hsum
    have hch_ge : h + 1 ≤ n.choose h := by
      calc h + 1 = (h + 1).choose h := (Nat.choose_succ_self_right h).symm
        _ ≤ n.choose h := Nat.choose_le_choose h hn_ge
    omega

/-- Any threshold pair `(k, t)` at arity `1 ≤ h` satisfies `h + 1 ≤ k`. -/
theorem IsThresholdPair.succ_le_left {h k t : ℕ} (hh : 1 ≤ h) (ht : IsThresholdPair h k t) :
    h + 1 ≤ k := by
  by_contra! hlt
  exact not_isThresholdPair_of_le hh (by omega) t ht

/-- Any threshold pair `(k, t)` at arity `1 ≤ h` satisfies `h + 1 ≤ t`. -/
theorem IsThresholdPair.succ_le_right {h k t : ℕ} (hh : 1 ≤ h) (ht : IsThresholdPair h k t) :
    h + 1 ≤ t :=
  (ht.succ_le_left hh).trans ht.1

/-- **Universe-Polymorphic Lifting of `IsThresholdPair`**: if `IsThresholdPair h k t` holds, then
for *every* type `α` and any two `h`-uniform hypergraphs `H, H' : Hypergraph α` with
`(t : ℕ∞) ≤ V(H).encard` that are `k`-hypomorphic up to complementation, `H` and `H'` are equal up
to complementation. -/
theorem IsThresholdPair.isEqUpToCompl {α : Type*} {h k t : ℕ} (ht : IsThresholdPair h k t)
    {H H' : Hypergraph α} (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hv : (t : ℕ∞) ≤ V(H).encard) (hhyp : IsKHypomorphicUpToCompl h k H H') :
    IsEqUpToCompl h H H' := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact isEqUpToCompl_zero hhyp.1 hH hH'
  · by_contra hne
    have hht : h + 1 ≤ t := ht.succ_le_right hh
    obtain ⟨F, hFV, hFfin, hFcard, hneF⟩ :=
      exists_finite_subset_not_isEqUpToCompl_le_succ hhyp.1 hH hH' hne
    obtain ⟨W, hFW, hWV, hWfin, hWcard⟩ :=
      exists_finite_superset_ncard_eq_of_le_encard hFV hFfin (hFcard.trans hht) hv
    have hneW : ¬ IsEqUpToCompl h (H.induce W) (H'.induce W) := fun heqW ↦ by
      have heqF := heqW.induce (by rwa [induce_vertexSet_of_subset hWV] : F ⊆ V(H.induce W))
      rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hFW] at heqF
      exact hneF heqF
    let e := equivIioOfFiniteNcardEq hWfin hWcard
    have hVW : V(H.induce W) = W := induce_vertexSet_of_subset hWV
    have hVW' : V(H'.induce W) = W := induce_vertexSet_of_subset (hhyp.1 ▸ hWV)
    let G := transportOnSet e (H.induce W)
    let G' := transportOnSet e (H'.induce W)
    have hGu : G.IsUniform h := (isUniform_transportOnSet_iff e hVW).mpr (isUniform_induce hH W)
    have hG'u : G'.IsUniform h := (isUniform_transportOnSet_iff e hVW').mpr (isUniform_induce hH' W)
    have hGenc : (t : ℕ∞) ≤ V(G).encard := by
      rw [transportOnSet_vertexSet, ← (finite_iio_nat t).cast_ncard_eq, ncard_iio_nat]
    have hGhyp : IsKHypomorphicUpToCompl h k G G' :=
      (isKHypomorphicUpToCompl_transportOnSet_iff e hVW hVW').mpr (hhyp.induce hWV)
    have hGeq : IsEqUpToCompl h G G' := ht.2 G G' hGu hG'u hGenc hGhyp
    exact hneW ((isEqUpToCompl_transportOnSet_iff e hVW hVW').mp hGeq)

/-- Universe-polymorphic equivalence for `IsThresholdPair`: `IsThresholdPair h k t` holds if and
only if `k ≤ t` and reconstruction up to complementation holds for every type `α : Type u`. -/
theorem isThresholdPair_iff_forall.{u} {h k t : ℕ} :
    IsThresholdPair h k t ↔
      k ≤ t ∧ ∀ {α : Type u} (H H' : Hypergraph α), H.IsUniform h → H'.IsUniform h →
        (t : ℕ∞) ≤ V(H).encard → IsKHypomorphicUpToCompl h k H H' → IsEqUpToCompl h H H' := by
  refine ⟨fun ht ↦ ⟨ht.1, fun H H' hH hH' hv hhyp ↦ ht.isEqUpToCompl hH hH' hv hhyp⟩, ?_⟩
  rintro ⟨hkt, hall⟩
  refine ⟨hkt, fun H H' hH hH' hv hhyp ↦ ?_⟩
  let W₂ : Set (ULift.{u} ℕ) := ULift.up '' V(H)
  let e : ↥V(H) ≃ ↥W₂ :=
    { toFun := fun x ↦ ⟨ULift.up x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨y.1.down, by rcases y.2 with ⟨a, ha, hay⟩; exact hay ▸ ha⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have henc : (t : ℕ∞) ≤ V(transportOnSet e H).encard := by
    rw [transportOnSet_vertexSet, ULift.up_injective.encard_image]
    exact hv
  have heq := hall (transportOnSet e H) (transportOnSet e H')
    ((isUniform_transportOnSet_iff e rfl).mpr hH)
    ((isUniform_transportOnSet_iff e hhyp.1.symm).mpr hH')
    henc ((isKHypomorphicUpToCompl_transportOnSet_iff e rfl hhyp.1.symm).mpr hhyp)
  exact (isEqUpToCompl_transportOnSet_iff e rfl hhyp.1.symm).mp heq

end ThresholdPairs

/-! ### 2. Section 3 — Infinite Reconstruction, Tychonoff Compactness, and Threshold Existence -/

section InfiniteAndCompactness

/-- **Infinite `psi h`-Reconstruction**: any two `h`-uniform hypergraphs `H₁` and `H₂` on the same
infinite vertex set that are `psi h`-hypomorphic up to complementation are equal up to
complementation. -/
theorem isEqUpToCompl_of_infinite_isKHypomorphicUpToCompl_psi {α : Type*} {h : ℕ}
    {H₁ H₂ : Hypergraph α} (hV : V(H₁).Infinite) (hH₁ : H₁.IsUniform h) (hH₂ : H₂.IsUniform h)
    (hhyp : IsKHypomorphicUpToCompl h (psi h) H₁ H₂) : IsEqUpToCompl h H₁ H₂ := by
  by_contra hne
  obtain ⟨F, hFV, hFfin, _, hneF⟩ :=
    exists_finite_subset_not_isEqUpToCompl_le_two_mul hhyp.1 hH₁ hH₂ hne
  obtain ⟨V₁, hV₁sub, hV₁inf, hFV₁, hc₁⟩ :=
    exists_infinite_subset_isSetConstant_superset h hV hFV hFfin
  have hVV₁_2 : V(H₂.induce V₁) = V₁ := induce_vertexSet_of_subset (hhyp.1 ▸ hV₁sub)
  obtain ⟨V', hV'sub₂, hV'inf, hFV', hc₂'⟩ :=
    exists_infinite_subset_isSetConstant_superset h (hVV₁_2.symm ▸ hV₁inf)
      (hVV₁_2.symm ▸ hFV₁) hFfin
  have hV'V₁ : V' ⊆ V₁ := hVV₁_2 ▸ hV'sub₂
  have hV'V : V' ⊆ V(H₁) := hV'V₁.trans hV₁sub
  have hc₁_V' : IsSetConstant h (H₁.induce V') F := by
    have h := hc₁.induce_of_subset hFV'
    rwa [induce_induce, Set.inter_eq_right.mpr hV'V₁] at h
  have hc₂_V' : IsSetConstant h (H₂.induce V') F := by
    rwa [induce_induce, Set.inter_eq_right.mpr hV'V₁] at hc₂'
  have heqV' : IsEqUpToCompl h (H₁.induce V') (H₂.induce V') :=
    isEqUpToCompl_of_isSetConstant_of_infinite
      (by rwa [induce_vertexSet_of_subset hV'V]) (isUniform_induce hH₁ V')
      (isUniform_induce hH₂ V') hFfin hc₁_V' hc₂_V' (hhyp.induce hV'V)
  have heqF := heqV'.induce (by rwa [induce_vertexSet_of_subset hV'V] : F ⊆ V(H₁.induce V'))
  rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hFV'] at heqF
  exact hneF heqF

private abbrev ConfigPair (h : ℕ) : Type :=
  (kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool) × (kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool)

private def hypergraphOfConfig {h : ℕ} (ω : kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool) :
    Hypergraph ℕ where
  vertexSet := Set.Ici 1
  edgeSet := {e | ∃ he : e ∈ kSubsetsOn (Set.Ici 1) h, ω ⟨e, he⟩ = true}
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨he, _⟩ ↦ he.1

private lemma isUniform_hypergraphOfConfig {h : ℕ} (ω : kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool) :
    (hypergraphOfConfig ω).IsUniform h :=
  fun _ ⟨he, _⟩ ↦ he.2

private def restrictConfig {h : ℕ} (S : Set ℕ) (ω : kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool) :
    {e : kSubsetsOn (Set.Ici (1 : ℕ)) h // e.1 ⊆ S} → Bool :=
  fun e ↦ ω e.1

private lemma induce_hypergraphOfConfig_eq_of_restrictConfig_eq {h : ℕ} {S : Set ℕ}
    {ω ω' : kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool}
    (hEq : restrictConfig S ω = restrictConfig S ω') :
    (hypergraphOfConfig ω).induce S = (hypergraphOfConfig ω').induce S := by
  refine Hypergraph.ext rfl (Set.ext fun e ↦ ?_)
  simp only [Hypergraph.mem_induce_edgeSet_iff, hypergraphOfConfig, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨he, hω⟩, heS⟩ ↦ ⟨⟨he, ?_⟩, heS⟩, fun ⟨⟨he, hω'⟩, heS⟩ ↦ ⟨⟨he, ?_⟩, heS⟩⟩
  · exact (congrFun hEq ⟨⟨e, he⟩, heS⟩).symm.trans hω
  · exact (congrFun hEq ⟨⟨e, he⟩, heS⟩).trans hω'

private lemma isClosed_induce_pred {h : ℕ} {S : Set ℕ} (hS : S.Finite)
    (P : Hypergraph ℕ → Hypergraph ℕ → Prop) :
    IsClosed {p : ConfigPair h |
      P ((hypergraphOfConfig p.1).induce S) ((hypergraphOfConfig p.2).induce S)} := by
  let Idx := {e : kSubsetsOn (Set.Ici (1 : ℕ)) h // e.1 ⊆ S}
  have : Finite (kSubsetsOn S h) := (finite_kSubsetsOn hS h).to_subtype
  have : Finite Idx := Finite.of_injective
    (fun x : Idx ↦ (⟨x.1.1, x.2, x.1.2.2⟩ : kSubsetsOn S h))
    fun _ _ hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : kSubsetsOn S h ↦ z.1) hab))
  have : DiscreteTopology Bool := ⟨rfl⟩
  let Φ : ConfigPair h → (Idx → Bool) × (Idx → Bool) :=
    fun p ↦ (restrictConfig S p.1, restrictConfig S p.2)
  have hΦ : Continuous Φ :=
    (continuous_pi fun e ↦ (continuous_apply e.1).comp continuous_fst).prodMk
      (continuous_pi fun e ↦ (continuous_apply e.1).comp continuous_snd)
  let T : Set (ConfigPair h) :=
    {p | P ((hypergraphOfConfig p.1).induce S) ((hypergraphOfConfig p.2).induce S)}
  have hT : T = Φ ⁻¹' (Φ '' T) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image Φ T) fun p ⟨q, hq, hqp⟩ ↦ ?_
    change P ((hypergraphOfConfig p.1).induce S) ((hypergraphOfConfig p.2).induce S)
    rwa [← induce_hypergraphOfConfig_eq_of_restrictConfig_eq (congrArg Prod.fst hqp),
      ← induce_hypergraphOfConfig_eq_of_restrictConfig_eq (congrArg Prod.snd hqp)]
  change IsClosed T
  rw [hT]
  exact (Set.toFinite (Φ '' T)).isClosed.preimage hΦ

private lemma finite_icc_one (n : ℕ) : (Set.Icc 1 n : Set ℕ).Finite := Set.finite_Icc 1 n

private lemma icc_one_subset_ici_one (n : ℕ) : (Set.Icc 1 n : Set ℕ) ⊆ Set.Ici 1 := fun _ hx ↦ hx.1

private lemma ncard_icc_one (n : ℕ) : (Set.Icc 1 n : Set ℕ).ncard = n := by
  have hEq : (Set.Icc 1 n : Set ℕ) = (· + 1) '' (Set.Iio n : Set ℕ) := by
    ext x; simp only [Set.mem_Icc, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, _, hyx⟩ ↦ hyx ▸ ⟨by omega, by omega⟩⟩
  rw [hEq, Set.ncard_image_of_injective _ (add_left_injective 1), ncard_iio_nat]

private lemma ici_one_infinite : (Set.Ici (1 : ℕ)).Infinite := fun hfin ↦ by
  have hle := Set.ncard_le_ncard (icc_one_subset_ici_one ((Set.Ici (1 : ℕ)).ncard + 1)) hfin
  rw [ncard_icc_one] at hle; omega

private lemma exists_upper_bound_of_finite {K : Set ℕ} (hK : K.Finite) : ∃ M : ℕ, ∀ x ∈ K, x ≤ M :=
  ⟨hK.toFinset.sup id, fun _ hx ↦ Finset.le_sup (f := id) (hK.mem_toFinset.mpr hx)⟩

private noncomputable def equivIccExtendingSubset {α : Type*} {F W : Set α} (hFW : F ⊆ W)
    (hWfin : W.Finite) {N : ℕ} (hFN : F.ncard ≤ N) (hWcard : W.ncard = N) :
    ↥W ≃ ↥(Set.Icc 1 N : Set ℕ) := by
  classical
  have hFfin : F.Finite := hWfin.subset hFW
  have hSfin : (W \ F).Finite := hWfin.sdiff
  have : Fintype ↥F := hFfin.fintype
  have : Fintype ↥(W \ F) := hSfin.fintype
  have hcF : Fintype.card ↥F = F.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcS : Fintype.card ↥(W \ F) = N - F.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_sdiff hFW hFfin, hWcard]
  let f₁ : ↥F ≃ Fin F.ncard := Fintype.equivFinOfCardEq hcF
  let f₂ : ↥(W \ F) ≃ Fin (N - F.ncard) := Fintype.equivFinOfCardEq hcS
  refine
    { toFun := fun x ↦
        if hx : x.1 ∈ F then
          ⟨(f₁ ⟨x.1, hx⟩).1 + 1, Set.mem_Icc.mpr ⟨by omega, by have := (f₁ ⟨x.1, hx⟩).2; omega⟩⟩
        else ⟨F.ncard + (f₂ ⟨x.1, ⟨x.2, hx⟩⟩).1 + 1,
          Set.mem_Icc.mpr ⟨by omega, by have := (f₂ ⟨x.1, ⟨x.2, hx⟩⟩).2; omega⟩⟩
      invFun := fun y ↦
        if hy : y.1 ≤ F.ncard then
          let z := f₁.symm ⟨y.1 - 1, by have := (Set.mem_Icc.mp y.2).1; omega⟩; ⟨z.1, hFW z.2⟩
        else
          let z := f₂.symm ⟨y.1 - 1 - F.ncard, by have := (Set.mem_Icc.mp y.2).2; omega⟩
          ⟨z.1, z.2.1⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        by_cases hx : x.1 ∈ F
        · have hle : (f₁ ⟨x.1, hx⟩).1 + 1 ≤ F.ncard := (f₁ ⟨x.1, hx⟩).2
          simp only [hx, ↓reduceDIte, hle, Nat.add_sub_cancel]
          exact congrArg Subtype.val (f₁.symm_apply_apply ⟨x.1, hx⟩)
        · have hgt : ¬ F.ncard + (f₂ ⟨x.1, ⟨x.2, hx⟩⟩).1 + 1 ≤ F.ncard := by omega
          have hsub : F.ncard + (f₂ ⟨x.1, ⟨x.2, hx⟩⟩).1 + 1 - 1 - F.ncard =
              (f₂ ⟨x.1, ⟨x.2, hx⟩⟩).1 := by omega
          simp only [hx, ↓reduceDIte, hgt, hsub]
          exact congrArg Subtype.val (f₂.symm_apply_apply ⟨x.1, ⟨x.2, hx⟩⟩)
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only
        by_cases hy : y.1 ≤ F.ncard
        · let i : Fin F.ncard := ⟨y.1 - 1, by have := (Set.mem_Icc.mp y.2).1; omega⟩
          simp only [hy, ↓reduceDIte]; split_ifs with hx
          · dsimp only; simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
            have := (Set.mem_Icc.mp y.2).1; omega
          · exact False.elim (hx (f₁.symm i).2)
        · let j : Fin (N - F.ncard) := ⟨y.1 - 1 - F.ncard, by have := (Set.mem_Icc.mp y.2).2; omega⟩
          simp only [hy, ↓reduceDIte]; split_ifs with hx
          · exact False.elim ((f₂.symm j).2.2 hx)
          · dsimp only
            rw [show (⟨(f₂.symm j).1, _⟩ : ↥(W \ F)) = f₂.symm j from Subtype.ext rfl,
              f₂.apply_symm_apply]
            dsimp only [j]; have := (Set.mem_Icc.mp y.2).1; omega }

private lemma mapSub_equivIccExtendingSubset_subset {α : Type*} {F W : Set α} (hFW : F ⊆ W)
    (hWfin : W.Finite) {N : ℕ} (hFN : F.ncard ≤ N) (hWcard : W.ncard = N) :
    mapSub (equivIccExtendingSubset hFW hWfin hFN hWcard) F ⊆ Set.Icc 1 F.ncard := by
  rintro b ⟨x, hxF, rfl⟩; classical
  dsimp only [equivIccExtendingSubset]; simp only [Equiv.coe_fn_mk]; split_ifs
  dsimp only; exact Set.mem_Icc.mpr ⟨by omega, Fin.is_lt _⟩

private lemma exists_configPair_of_not_isThresholdPair {h k N : ℕ} (h2h : 2 * h ≤ N)
    (hkn : k ≤ N) (hnot : ¬ IsThresholdPair h k N) :
    ∃ p : ConfigPair h,
      ¬ IsEqUpToCompl h ((hypergraphOfConfig p.1).induce (Set.Icc 1 (2 * h)))
          ((hypergraphOfConfig p.2).induce (Set.Icc 1 (2 * h))) ∧
        IsKHypomorphicUpToCompl h k ((hypergraphOfConfig p.1).induce (Set.Icc 1 N))
          ((hypergraphOfConfig p.2).induce (Set.Icc 1 N)) := by
  classical
  rw [isThresholdPair_iff, not_and, Classical.not_forall] at hnot
  obtain ⟨G₁, hnot⟩ := hnot hkn; push Not at hnot
  obtain ⟨G₂, hG₁u, hG₂u, hv, hhyp, hne⟩ := hnot
  obtain ⟨F, hFV, hFfin, hFcard, hneF⟩ :=
    exists_finite_subset_not_isEqUpToCompl_le_two_mul hhyp.1 hG₁u hG₂u hne
  obtain ⟨W, hFW, hWV, hWfin, hWcard⟩ :=
    exists_finite_superset_ncard_eq_of_le_encard hFV hFfin (hFcard.trans h2h) hv
  let e := equivIccExtendingSubset hFW hWfin (hFcard.trans h2h) hWcard
  have hVW₁ : V(G₁.induce W) = W := induce_vertexSet_of_subset hWV
  have hVW₂ : V(G₂.induce W) = W := induce_vertexSet_of_subset (hhyp.1 ▸ hWV)
  let M₁ := transportOnSet e (G₁.induce W); let M₂ := transportOnSet e (G₂.induce W)
  have hM₁u : M₁.IsUniform h := (isUniform_transportOnSet_iff e hVW₁).mpr (isUniform_induce hG₁u W)
  have hM₂u : M₂.IsUniform h := (isUniform_transportOnSet_iff e hVW₂).mpr (isUniform_induce hG₂u W)
  have hMhyp : IsKHypomorphicUpToCompl h k M₁ M₂ :=
    (isKHypomorphicUpToCompl_transportOnSet_iff e hVW₁ hVW₂).mpr (hhyp.induce hWV)
  have hFsub2h : mapSub e F ⊆ Set.Icc 1 (2 * h) :=
    (mapSub_equivIccExtendingSubset_subset hFW hWfin (hFcard.trans h2h) hWcard).trans
      (Set.Icc_subset_Icc_right hFcard)
  have h2hsubN : (Set.Icc 1 (2 * h) : Set ℕ) ⊆ Set.Icc 1 N := Set.Icc_subset_Icc_right h2h
  have hMne : ¬ IsEqUpToCompl h (M₁.induce (Set.Icc 1 (2 * h)))
      (M₂.induce (Set.Icc 1 (2 * h))) := fun heq2h ↦ by
    have heqMap := heq2h.induce
      (by rwa [induce_vertexSet_of_subset h2hsubN] : mapSub e F ⊆ V(M₁.induce (Set.Icc 1 (2 * h))))
    rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hFsub2h,
      transportOnSet_induce e hVW₁ hFW, transportOnSet_induce e hVW₂ hFW] at heqMap
    have heqWF := (isEqUpToCompl_transportOnSet_iff (restrictSubEquiv e hFW)
      (induce_vertexSet_of_subset (by rwa [hVW₁]))
      (induce_vertexSet_of_subset (by rwa [hVW₂]))).mp heqMap
    rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hFW] at heqWF
    exact hneF heqWF
  let ω₁ : kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool := fun s ↦ decide (s.1 ∈ E(M₁))
  let ω₂ : kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool := fun s ↦ decide (s.1 ∈ E(M₂))
  have hind_eq : ∀ (M : Hypergraph ℕ), V(M) = Set.Icc 1 N → M.IsUniform h →
      (hypergraphOfConfig (fun s : kSubsetsOn (Set.Ici (1 : ℕ)) h ↦ decide (s.1 ∈ E(M)))).induce
        (Set.Icc 1 N) = M := fun M hVM hMu ↦ by
    refine Hypergraph.ext ?_ (Set.ext fun s ↦ ?_)
    · rw [Hypergraph.induce_vertexSet, show V(hypergraphOfConfig _) = Set.Ici 1 from rfl,
        Set.inter_eq_right.mpr (icc_one_subset_ici_one N), hVM]
    · simp only [Hypergraph.mem_induce_edgeSet_iff, hypergraphOfConfig, Set.mem_ofPred_eq,
        decide_eq_true_eq]
      refine ⟨fun ⟨⟨_, hsM⟩, _⟩ ↦ hsM, fun hsM ↦ ?_⟩
      have hsN : s ⊆ Set.Icc 1 N := hVM ▸ M.subset_vertexSet_of_mem_edgeSet hsM
      exact ⟨⟨⟨hsN.trans (icc_one_subset_ici_one N), hMu s hsM⟩, hsM⟩, hsN⟩
  have h1 : (hypergraphOfConfig ω₁).induce (Set.Icc 1 N) = M₁ := hind_eq M₁ rfl hM₁u
  have h2 : (hypergraphOfConfig ω₂).induce (Set.Icc 1 N) = M₂ := hind_eq M₂ rfl hM₂u
  have h1_2h : (hypergraphOfConfig ω₁).induce (Set.Icc 1 (2 * h)) =
      M₁.induce (Set.Icc 1 (2 * h)) := by rw [← h1, induce_induce, Set.inter_eq_right.mpr h2hsubN]
  have h2_2h : (hypergraphOfConfig ω₂).induce (Set.Icc 1 (2 * h)) =
      M₂.induce (Set.Icc 1 (2 * h)) := by rw [← h2, induce_induce, Set.inter_eq_right.mpr h2hsubN]
  exact ⟨(ω₁, ω₂), by rwa [h1_2h, h2_2h], by rwa [h1, h2]⟩

private lemma exists_ici_one_compact_limit {h : ℕ} (kSeq N : ℕ → ℕ)
    (h2h : ∀ m, 2 * h ≤ N m) (hkN : ∀ m, kSeq m ≤ N m)
    (hnot : ∀ m, ¬ IsThresholdPair h (kSeq m) (N m))
    (hstep : ∀ m (p : ConfigPair h),
      IsKHypomorphicUpToCompl h (kSeq (m + 1))
        ((hypergraphOfConfig p.1).induce (Set.Icc 1 (N (m + 1))))
        ((hypergraphOfConfig p.2).induce (Set.Icc 1 (N (m + 1)))) →
      IsKHypomorphicUpToCompl h (kSeq m)
        ((hypergraphOfConfig p.1).induce (Set.Icc 1 (N m)))
        ((hypergraphOfConfig p.2).induce (Set.Icc 1 (N m)))) :
    ∃ p : ConfigPair h,
      ¬ IsEqUpToCompl h ((hypergraphOfConfig p.1).induce (Set.Icc 1 (2 * h)))
          ((hypergraphOfConfig p.2).induce (Set.Icc 1 (2 * h))) ∧
        ∀ m, IsKHypomorphicUpToCompl h (kSeq m)
          ((hypergraphOfConfig p.1).induce (Set.Icc 1 (N m)))
          ((hypergraphOfConfig p.2).induce (Set.Icc 1 (N m))) := by
  let B : ℕ → Set (ConfigPair h) := fun m ↦
    {p | ¬ IsEqUpToCompl h ((hypergraphOfConfig p.1).induce (Set.Icc 1 (2 * h)))
          ((hypergraphOfConfig p.2).induce (Set.Icc 1 (2 * h))) ∧
        IsKHypomorphicUpToCompl h (kSeq m) ((hypergraphOfConfig p.1).induce (Set.Icc 1 (N m)))
          ((hypergraphOfConfig p.2).induce (Set.Icc 1 (N m)))}
  have hclosed : ∀ m, IsClosed (B m) := fun m ↦
    (isClosed_induce_pred (finite_icc_one (2 * h)) fun G₁ G₂ ↦ ¬ IsEqUpToCompl h G₁ G₂).inter
      (isClosed_induce_pred (finite_icc_one (N m)) fun G₁ G₂ ↦
        IsKHypomorphicUpToCompl h (kSeq m) G₁ G₂)
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
    (fun m p ⟨hne, hhyp⟩ ↦ ⟨hne, hstep m p hhyp⟩)
    (fun m ↦ exists_configPair_of_not_isThresholdPair (h2h m) (hkN m) (hnot m))
    (hclosed 0).isCompact hclosed
  exact ⟨p, (Set.mem_iInter.mp hp 0).1, fun m ↦ (Set.mem_iInter.mp hp m).2⟩

private def iciOneEquivUnivPNat : ↥(Set.Ici (1 : ℕ)) ≃ ↥(Set.univ : Set ℕ+) where
  toFun x := ⟨⟨x.1, x.2⟩, trivial⟩
  invFun y := ⟨y.1.1, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Fixed-`k` Tychonoff Compactness on `{n : ℕ | 1 ≤ n}`**: if `(k, t)` fails to be a threshold
pair at arity `h` for every `t : ℕ`, then there exist two `h`-uniform hypergraphs on `Set.Ici 1`
that are `k`-hypomorphic up to complementation yet not equal up to complementation. -/
theorem exists_ici_one_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair
    {h k : ℕ} (hnot : ∀ t : ℕ, ¬ IsThresholdPair h k t) :
    ∃ H₁ H₂ : Hypergraph ℕ,
      V(H₁) = Set.Ici 1 ∧ V(H₂) = Set.Ici 1 ∧ H₁.IsUniform h ∧ H₂.IsUniform h ∧
        ¬ IsEqUpToCompl h H₁ H₂ ∧ IsKHypomorphicUpToCompl h k H₁ H₂ := by
  let N : ℕ → ℕ := fun m ↦ max (2 * h) (k + m)
  obtain ⟨p, hne_2h, hp_mem⟩ := exists_ici_one_compact_limit (fun _ ↦ k) N
    (fun _ ↦ le_max_left _ _) (fun m ↦ by dsimp [N]; omega) (fun m ↦ hnot (N m)) fun m p hhyp ↦ by
      have hsub : (Set.Icc 1 (N m) : Set ℕ) ⊆ Set.Icc 1 (N (m + 1)) :=
        Set.Icc_subset_Icc_right (by dsimp [N]; omega)
      have hind := hhyp.induce (W := Set.Icc 1 (N m))
        (by rw [induce_vertexSet_of_subset (icc_one_subset_ici_one (N (m + 1)))]; exact hsub)
      rwa [induce_induce, induce_induce, Set.inter_eq_right.mpr hsub] at hind
  refine ⟨hypergraphOfConfig p.1, hypergraphOfConfig p.2, rfl, rfl,
    isUniform_hypergraphOfConfig p.1, isUniform_hypergraphOfConfig p.2,
    fun heq ↦ hne_2h (heq.induce (icc_one_subset_ici_one (2 * h))), ⟨rfl, fun K hK ↦ ?_⟩⟩
  obtain ⟨M, hKM⟩ := exists_upper_bound_of_finite hK.2.1
  have hKsub : K ⊆ Set.Icc 1 (N M) := fun x hx ↦
    ⟨hK.1 hx, (hKM x hx).trans (by dsimp [N]; omega)⟩
  have hKN : K ∈ kSubsetsOn V((hypergraphOfConfig p.1).induce (Set.Icc 1 (N M))) k := by
    rw [induce_vertexSet_of_subset (icc_one_subset_ici_one (N M))]; exact ⟨hKsub, hK.2⟩
  have hiso := (hp_mem M).2 K hKN
  rwa [induce_induce, induce_induce, Set.inter_eq_right.mpr hKsub] at hiso

/-- **Fixed-`k` Tychonoff Compactness on `ℕ+`**: `PNat` transport of
`exists_ici_one_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair`. -/
theorem exists_pnat_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair
    {h k : ℕ} (hnot : ∀ t : ℕ, ¬ IsThresholdPair h k t) :
    ∃ H₁ H₂ : Hypergraph ℕ+,
      V(H₁) = Set.univ ∧ V(H₂) = Set.univ ∧ H₁.IsUniform h ∧ H₂.IsUniform h ∧
        ¬ IsEqUpToCompl h H₁ H₂ ∧ IsKHypomorphicUpToCompl h k H₁ H₂ := by
  obtain ⟨G₁, G₂, hVG₁, hVG₂, hG₁u, hG₂u, hne, hhyp⟩ :=
    exists_ici_one_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair hnot
  exact ⟨transportOnSet iciOneEquivUnivPNat G₁, transportOnSet iciOneEquivUnivPNat G₂, rfl, rfl,
    (isUniform_transportOnSet_iff iciOneEquivUnivPNat hVG₁).mpr hG₁u,
    (isUniform_transportOnSet_iff iciOneEquivUnivPNat hVG₂).mpr hG₂u,
    mt (isEqUpToCompl_transportOnSet_iff iciOneEquivUnivPNat hVG₁ hVG₂).mp hne,
    (isKHypomorphicUpToCompl_transportOnSet_iff iciOneEquivUnivPNat hVG₁ hVG₂).mpr hhyp⟩

/-- **All-`k` Tychonoff Compactness on `{n : ℕ | 1 ≤ n}`**: if no threshold pair `(k, t)` exists at
arity `h`, then there exist two `h`-uniform hypergraphs on `Set.Ici 1` that are not equal up to
complementation yet are `k`-hypomorphic up to complementation for every `k : ℕ`. -/
theorem exists_ici_one_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists
    {h : ℕ} (hnot : ¬ ∃ k t : ℕ, IsThresholdPair h k t) :
    ∃ H₁ H₂ : Hypergraph ℕ,
      V(H₁) = Set.Ici 1 ∧ V(H₂) = Set.Ici 1 ∧ H₁.IsUniform h ∧ H₂.IsUniform h ∧
        ¬ IsEqUpToCompl h H₁ H₂ ∧ ∀ k : ℕ, IsKHypomorphicUpToCompl h k H₁ H₂ := by
  let N : ℕ → ℕ := fun m ↦ 2 * m + 2 * h + 1
  have hV_ind : ∀ (ω : kSubsetsOn (Set.Ici (1 : ℕ)) h → Bool) (m : ℕ),
      V((hypergraphOfConfig ω).induce (Set.Icc 1 (N m))) = Set.Icc 1 (N m) :=
    fun ω m ↦ induce_vertexSet_of_subset (icc_one_subset_ici_one (N m))
  obtain ⟨p, hne_2h, hp_mem⟩ := exists_ici_one_compact_limit id N
    (fun m ↦ by dsimp [N]; omega) (fun m ↦ by dsimp [N]; omega)
    (fun m ht ↦ hnot ⟨m, N m, ht⟩) fun m p hhyp ↦ by
      have hVfin : V((hypergraphOfConfig p.1).induce (Set.Icc 1 (N (m + 1)))).Finite := by
        rw [hV_ind]; exact finite_icc_one (N (m + 1))
      have hVcard : V((hypergraphOfConfig p.1).induce (Set.Icc 1 (N (m + 1)))).ncard =
          N (m + 1) := by rw [hV_ind, ncard_icc_one]
      have hhyp_m := hhyp.mono_of_le_min (t := m) hVfin
        (isUniform_induce (isUniform_hypergraphOfConfig p.1) _)
        (isUniform_induce (isUniform_hypergraphOfConfig p.2) _)
        (by rw [hVcard]; dsimp [N]; omega) (by rw [hVcard]; dsimp [N]; omega)
      have hsub : (Set.Icc 1 (N m) : Set ℕ) ⊆ Set.Icc 1 (N (m + 1)) :=
        Set.Icc_subset_Icc_right (by dsimp [N]; omega)
      have hind := hhyp_m.induce (W := Set.Icc 1 (N m)) (by rw [hV_ind]; exact hsub)
      rwa [induce_induce, induce_induce, Set.inter_eq_right.mpr hsub] at hind
  refine ⟨hypergraphOfConfig p.1, hypergraphOfConfig p.2, rfl, rfl,
    isUniform_hypergraphOfConfig p.1, isUniform_hypergraphOfConfig p.2,
    fun heq ↦ hne_2h (heq.induce (icc_one_subset_ici_one (2 * h))), fun k ↦ ⟨rfl, fun K hK ↦ ?_⟩⟩
  obtain ⟨M₀, hKM₀⟩ := exists_upper_bound_of_finite hK.2.1
  let M : ℕ := max k M₀
  have hKsub : K ⊆ Set.Icc 1 (N M) := fun x hx ↦
    ⟨hK.1 hx, (hKM₀ x hx).trans ((le_max_right k M₀).trans (by dsimp [N]; omega))⟩
  have hVfin : V((hypergraphOfConfig p.1).induce (Set.Icc 1 (N M))).Finite := by
    rw [hV_ind]; exact finite_icc_one (N M)
  have hVcard : V((hypergraphOfConfig p.1).induce (Set.Icc 1 (N M))).ncard = N M := by
    rw [hV_ind, ncard_icc_one]
  have hhyp_k := (hp_mem M).mono_of_le_min (t := k) hVfin
    (isUniform_induce (isUniform_hypergraphOfConfig p.1) _)
    (isUniform_induce (isUniform_hypergraphOfConfig p.2) _)
    (by rw [hVcard]; dsimp [N, M]; omega)
    (le_min (le_max_left k M₀) (by rw [hVcard]; dsimp [N, M]; omega))
  have hKN : K ∈ kSubsetsOn V((hypergraphOfConfig p.1).induce (Set.Icc 1 (N M))) k := by
    rw [hV_ind]; exact ⟨hKsub, hK.2⟩
  have hiso := hhyp_k.2 K hKN
  rwa [induce_induce, induce_induce, Set.inter_eq_right.mpr hKsub] at hiso

/-- **All-`k` Tychonoff Compactness on `ℕ+`**: if no threshold pair `(k, t)` exists at arity `h`,
then there exist two `h`-uniform hypergraphs on `ℕ+` (`V = Set.univ`) that are not equal up to
complementation yet are `k`-hypomorphic up to complementation for every `k : ℕ`. -/
theorem exists_pnat_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists
    {h : ℕ} (hnot : ¬ ∃ k t : ℕ, IsThresholdPair h k t) :
    ∃ H₁ H₂ : Hypergraph ℕ+,
      V(H₁) = Set.univ ∧ V(H₂) = Set.univ ∧ H₁.IsUniform h ∧ H₂.IsUniform h ∧
        ¬ IsEqUpToCompl h H₁ H₂ ∧ ∀ k : ℕ, IsKHypomorphicUpToCompl h k H₁ H₂ := by
  obtain ⟨G₁, G₂, hVG₁, hVG₂, hG₁u, hG₂u, hne, hhyp⟩ :=
    exists_ici_one_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists hnot
  exact ⟨transportOnSet iciOneEquivUnivPNat G₁, transportOnSet iciOneEquivUnivPNat G₂, rfl, rfl,
    (isUniform_transportOnSet_iff iciOneEquivUnivPNat hVG₁).mpr hG₁u,
    (isUniform_transportOnSet_iff iciOneEquivUnivPNat hVG₂).mpr hG₂u,
    mt (isEqUpToCompl_transportOnSet_iff iciOneEquivUnivPNat hVG₁ hVG₂).mp hne,
    fun k ↦ (isKHypomorphicUpToCompl_transportOnSet_iff iciOneEquivUnivPNat hVG₁ hVG₂).mpr (hhyp k)⟩

/-- For every non-negative integer `h`, there exists a vertex threshold `t : ℕ` such that
`IsThresholdPair h (psi h) t` holds. -/
theorem exists_isThresholdPair_psi (h : ℕ) : ∃ t : ℕ, IsThresholdPair h (psi h) t := by
  by_contra! hnot
  obtain ⟨H₁, H₂, hVH₁, _, hH₁u, hH₂u, hne, hhyp⟩ :=
    exists_ici_one_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_forall_not_isThresholdPair hnot
  exact hne (isEqUpToCompl_of_infinite_isKHypomorphicUpToCompl_psi
    (hVH₁.symm ▸ ici_one_infinite) hH₁u hH₂u hhyp)

/-- **Existence of Hypomorphy and Vertex Thresholds on `ℕ`**: for every non-negative integer `h`,
there exist `k, t : ℕ` such that `IsThresholdPair h k t` holds, proved by combining all-`k`
Tychonoff compactness on `ℕ^*` with infinite `psi h`-reconstruction. -/
theorem exists_isThresholdPair (h : ℕ) : ∃ k t : ℕ, IsThresholdPair h k t := by
  by_contra hnot
  obtain ⟨H₁, H₂, hVH₁, _, hH₁u, hH₂u, hne, hhyp⟩ :=
    exists_ici_one_forall_isKHypomorphicUpToCompl_not_isEqUpToCompl_of_not_exists hnot
  exact hne (isEqUpToCompl_of_infinite_isKHypomorphicUpToCompl_psi
    (hVH₁.symm ▸ ici_one_infinite) hH₁u hH₂u (hhyp (psi h)))

/-- **Polymorphic Existence of Reconstruction Thresholds**: for every non-negative integer `h`,
there exist `k, t : ℕ` with `k ≤ t` such that for every type `α` and any two `h`-uniform hypergraphs
`H, H' : Hypergraph α` on the same vertex set of extended cardinality at least `t` that are
`k`-hypomorphic up to complementation, `H` and `H'` are equal up to complementation. -/
theorem exists_threshold_forall_isEqUpToCompl.{u} (h : ℕ) :
    ∃ k t : ℕ, k ≤ t ∧ ∀ {α : Type u} (H H' : Hypergraph α),
      H.IsUniform h → H'.IsUniform h → (t : ℕ∞) ≤ V(H).encard →
        IsKHypomorphicUpToCompl h k H H' → IsEqUpToCompl h H H' := by
  obtain ⟨k, t, ht⟩ := exists_isThresholdPair h
  exact ⟨k, t, isThresholdPair_iff_forall.{u}.mp ht⟩

/-- Finite-vertex specialization of `exists_threshold_forall_isEqUpToCompl`. -/
theorem exists_threshold_forall_isEqUpToCompl_of_finite.{u} (h : ℕ) :
    ∃ k t : ℕ, k ≤ t ∧ ∀ {α : Type u} (H H' : Hypergraph α), V(H).Finite →
      H.IsUniform h → H'.IsUniform h → t ≤ V(H).ncard →
        IsKHypomorphicUpToCompl h k H H' → IsEqUpToCompl h H H' := by
  obtain ⟨k, t, hkt, hall⟩ := exists_threshold_forall_isEqUpToCompl.{u} h
  refine ⟨k, t, hkt, fun H H' hV hH hH' hv hhyp ↦ hall H H' hH hH' ?_ hhyp⟩
  rw [← hV.cast_ncard_eq, Nat.cast_le]
  exact hv

end InfiniteAndCompactness

/-! ### 3. Canonical Thresholds `s(h)` (`hypomorphyThreshold`) and `v(h)` (`vertexThreshold`) -/

section CanonicalThresholds

/-- The canonical hypomorphy reconstruction threshold `s(h)`: the least `k : ℕ` such that there
exists `t : ℕ` with `IsThresholdPair h k t`. -/
noncomputable def hypomorphyThreshold (h : ℕ) : ℕ := by
  classical exact Nat.find (exists_isThresholdPair h)

/-- There exists a vertex bound `t : ℕ` forming a threshold pair with `hypomorphyThreshold h`. -/
theorem exists_isThresholdPair_hypomorphyThreshold (h : ℕ) :
    ∃ t : ℕ, IsThresholdPair h (hypomorphyThreshold h) t := by
  classical exact Nat.find_spec (exists_isThresholdPair h)

/-- The canonical vertex reconstruction threshold `v(h)`: the least `t : ℕ` such that
`IsThresholdPair h (hypomorphyThreshold h) t` holds. -/
noncomputable def vertexThreshold (h : ℕ) : ℕ := by
  classical exact Nat.find (exists_isThresholdPair_hypomorphyThreshold h)

/-- `(hypomorphyThreshold h, vertexThreshold h)` is a threshold pair at arity `h`. -/
theorem isThresholdPair_hypomorphyThreshold_vertexThreshold (h : ℕ) :
    IsThresholdPair h (hypomorphyThreshold h) (vertexThreshold h) := by
  classical exact Nat.find_spec (exists_isThresholdPair_hypomorphyThreshold h)

/-- Polymorphic reconstruction at `(hypomorphyThreshold h, vertexThreshold h)`: any two `h`-uniform
hypergraphs `H, H' : Hypergraph α` with `(vertexThreshold h : ℕ∞) ≤ V(H).encard` that are
`hypomorphyThreshold h`-hypomorphic up to complementation are equal up to complementation. -/
theorem isEqUpToCompl_of_hypomorphyThreshold {α : Type*} {h : ℕ} {H H' : Hypergraph α}
    (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hv : (vertexThreshold h : ℕ∞) ≤ V(H).encard)
    (hhyp : IsKHypomorphicUpToCompl h (hypomorphyThreshold h) H H') :
    IsEqUpToCompl h H H' :=
  (isThresholdPair_hypomorphyThreshold_vertexThreshold h).isEqUpToCompl hH hH' hv hhyp

/-- The canonical thresholds satisfy `s(h) ≤ v(h)`. -/
theorem hypomorphyThreshold_le_vertexThreshold (h : ℕ) :
    hypomorphyThreshold h ≤ vertexThreshold h :=
  (isThresholdPair_hypomorphyThreshold_vertexThreshold h).1

/-- Minimality of `s(h)`: if `IsThresholdPair h k t` holds, then `hypomorphyThreshold h ≤ k`. -/
theorem hypomorphyThreshold_le_of_isThresholdPair {h k t : ℕ} (ht : IsThresholdPair h k t) :
    hypomorphyThreshold h ≤ k := by
  classical exact Nat.find_min' (exists_isThresholdPair h) ⟨t, ht⟩

/-- Strict-below characterization of `s(h)`: for `k < hypomorphyThreshold h` and every `t : ℕ`,
`¬ IsThresholdPair h k t`. -/
theorem not_isThresholdPair_of_lt_hypomorphyThreshold {h k : ℕ} (hk : k < hypomorphyThreshold h)
    (t : ℕ) : ¬ IsThresholdPair h k t := by
  classical exact fun ht ↦ Nat.find_min (exists_isThresholdPair h) hk ⟨t, ht⟩

/-- Minimality of `v(h)`: if `IsThresholdPair h (hypomorphyThreshold h) t` holds, then
`vertexThreshold h ≤ t`. -/
theorem vertexThreshold_le_of_isThresholdPair {h t : ℕ}
    (ht : IsThresholdPair h (hypomorphyThreshold h) t) :
    vertexThreshold h ≤ t := by
  classical exact Nat.find_min' (exists_isThresholdPair_hypomorphyThreshold h) ht

/-- Strict-below characterization of `v(h)`: for `t < vertexThreshold h`,
`¬ IsThresholdPair h (hypomorphyThreshold h) t`. -/
theorem not_isThresholdPair_of_lt_vertexThreshold {h t : ℕ} (ht : t < vertexThreshold h) :
    ¬ IsThresholdPair h (hypomorphyThreshold h) t := by
  classical exact Nat.find_min (exists_isThresholdPair_hypomorphyThreshold h) ht

/-- Upper bound `s(h) ≤ ψ(h)` for every `h : ℕ`. -/
theorem hypomorphyThreshold_le_psi (h : ℕ) : hypomorphyThreshold h ≤ psi h := by
  obtain ⟨t, ht⟩ := exists_isThresholdPair_psi h
  exact hypomorphyThreshold_le_of_isThresholdPair ht

/-- Base case `s(0) = 0`. -/
@[simp]
theorem hypomorphyThreshold_zero : hypomorphyThreshold 0 = 0 :=
  Nat.eq_zero_of_le_zero (hypomorphyThreshold_le_of_isThresholdPair (isThresholdPair_zero le_rfl))

/-- Base case `v(0) = 0`. -/
@[simp]
theorem vertexThreshold_zero : vertexThreshold 0 = 0 :=
  Nat.eq_zero_of_le_zero (vertexThreshold_le_of_isThresholdPair
    (hypomorphyThreshold_zero.symm ▸ isThresholdPair_zero le_rfl))

/-- For `1 ≤ h`, `h + 1 ≤ s(h)`. -/
theorem succ_le_hypomorphyThreshold {h : ℕ} (hh : 1 ≤ h) : h + 1 ≤ hypomorphyThreshold h :=
  (isThresholdPair_hypomorphyThreshold_vertexThreshold h).succ_le_left hh

/-- For `1 ≤ h`, `h + 1 ≤ v(h)`. -/
theorem succ_le_vertexThreshold {h : ℕ} (hh : 1 ≤ h) : h + 1 ≤ vertexThreshold h :=
  (isThresholdPair_hypomorphyThreshold_vertexThreshold h).succ_le_right hh

end CanonicalThresholds

end Papers.arxiv_1501_05181
