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

public import Mathlib.Data.Set.PowersetCard
public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.TreeLike

/-!
# Hypergraphs, Complementation, Hypomorphy, and Reconstructibility

This module formalizes the foundational definitions and structural properties of uniform
hypergraphs, complementation, isomorphism up to complementation, equality up to complementation,
`k`-hypomorphy up to complementation, and `k`-reconstructibility up to complementation from
Maurice Pouzet and Hamza Si Kaddour, *Isomorphy up to complementation* (`arXiv:1501.05181v1`),
under standard Lean axioms, together with finite-witness extraction via single-element Johnson
swaps and the bridge to simple graphs (`h = 2`).

## Main declarations

- `Papers.«arxiv-1501.05181».kSubsetsOn`, `kSubsetsOnEquivPowersetCard`, `finite_kSubsetsOn`,
  `ncard_kSubsetsOn`, `mapSet_mem_kSubsetsOn_iff`, `bijOn_mapSet_kSubsetsOn`: the collection
  `[V]^k` of `k`-element subsets of `V : Set α`, its equivalence with `Set.powersetCard ↥V k`,
  cardinality formulas, and transport along vertex-set bijections.
- `Papers.«arxiv-1501.05181».isUniform_iff_edgeSet_subset_kSubsetsOn`, `isUniform_induce`,
  `induce_vertexSet_of_subset`, `induce_induce`, `size_le_choose_of_isUniform`, `edgeInd`,
  `ext_of_isUniform_edgeInd`: uniformity via `[V(H)]^h`, induced subhypergraph laws, and the
  `{0, 1}`-valued hyperedge indicator `ℋ(E)`.
- `Papers.«arxiv-1501.05181».ucompl`, `isUniform_ucompl`, `ucompl_ucompl`, `edgeInd_ucompl`,
  `induce_ucompl`, `size_add_size_ucompl`, `size_ucompl`, `isoUcompl`, `isoInduce`: `h`-uniform
  complementation `\overline{ℋ} := (V, [V]^h \ ℰ)`, involution, restriction commutation, size
  complementarity, and compatibility with hypergraph isomorphisms and vertex restrictions.
- `Papers.«arxiv-1501.05181».IsIso`, `IsIsoUpToCompl`, `IsEqUpToCompl`, `isEqUpToCompl_zero`,
  `exists_finite_subset_not_isEqUpToCompl_le_two_mul`,
  `exists_finite_subset_not_isEqUpToCompl_le_succ`: isomorphism, isomorphism up to complementation,
  equality up to complementation, the `h = 0` base case, and sharp `2h`-vertex and `(h + 1)`-vertex
  finite witnesses for `¬ IsEqUpToCompl h H H'`.
- `Papers.«arxiv-1501.05181».IsKHypomorphicUpToCompl`, `IsKReconstructibleUpToCompl`:
  `k`-hypomorphy and `k`-reconstructibility up to complementation, equivalence-relation properties,
  restriction to subsets, complementation invariance, and transport under `transportToUniv`.
- `Papers.«arxiv-1501.05181».ucompl_two_toHypergraph`, `isIso_toHypergraph_iff`,
  `isIsoUpToCompl_two_toHypergraph_iff`: specialization of `2`-uniform hypergraph complementation
  and isomorphism up to complementation to `SimpleGraph`.

## Source correspondence

- `main.tex`, Section 1 (lines 129–131): graph complementation,
  isomorphy up to complementation, `k`-hypomorphy up to complementation, and `k`-reconstructibility
  up to complementation (`IsIsoUpToCompl`, `IsKHypomorphicUpToCompl`,
  `IsKReconstructibleUpToCompl`, `ucompl_two_toHypergraph`, `isIso_toHypergraph_iff`,
  `isIsoUpToCompl_two_toHypergraph_iff`).
- `main.tex`, Section 1 (line 160) & Section 2.1 (lines 164–176):
  fixed-size subsets `[V]^h` (`kSubsetsOn`), hyperedge `{0, 1}`-indicator `ℋ(E)` (`edgeInd`),
  induced hypergraphs `ℋ_{\restriction K}` (`Hypergraph.induce`), `h`-uniform complement
  `\overline{ℋ}` (`ucompl`), hypergraph isomorphism (`IsIso`), isomorphism up to complementation
  (`IsIsoUpToCompl`), equality up to complementation (`IsEqUpToCompl`), and `k`-hypomorphy up to
  complementation (`IsKHypomorphicUpToCompl`).
-/

@[expose] public section

open scoped Hypergraph

namespace Papers.arxiv_1501_05181

/-! ### Fixed-size subsets `[V]^k` on `Set α` -/

section KSubsetsOn

variable {α β : Type*}

/-- The collection `[V]^k` of finite `k`-element subsets of `V : Set α`. -/
def kSubsetsOn (V : Set α) (k : ℕ) : Set (Set α) :=
  {e : Set α | e ⊆ V ∧ e.Finite ∧ e.ncard = k}

/-- Definitional unfolding of `kSubsetsOn`. -/
lemma kSubsetsOn_def (V : Set α) (k : ℕ) :
    kSubsetsOn V k = {e : Set α | e ⊆ V ∧ e.Finite ∧ e.ncard = k} := rfl

/-- Membership characterization for `kSubsetsOn V k`. -/
@[simp, grind =]
theorem mem_kSubsetsOn {V : Set α} {k : ℕ} {e : Set α} :
    e ∈ kSubsetsOn V k ↔ e ⊆ V ∧ e.Finite ∧ e.ncard = k := Iff.rfl

/-- Every `0`-element subset of `V` is `∅`, so `[V]^0 = {∅}` unconditionally. -/
@[simp]
theorem kSubsetsOn_zero (V : Set α) : kSubsetsOn V 0 = {∅} := by
  ext e
  simp only [mem_kSubsetsOn, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hef, hc⟩ ↦ (Set.ncard_eq_zero hef).mp hc,
    fun h ↦ h ▸ ⟨Set.empty_subset V, Set.finite_empty, Set.ncard_empty α⟩⟩

/-- For `1 ≤ k`, the empty set `∅` has no `k`-element subsets. -/
theorem kSubsetsOn_empty_of_pos {k : ℕ} (hk : 1 ≤ k) : kSubsetsOn (∅ : Set α) k = ∅ := by
  ext e
  simp only [mem_kSubsetsOn, Set.subset_empty_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl _
  rw [Set.ncard_empty]
  omega

/-- Monotonicity of `kSubsetsOn` in the ambient vertex set `V`. -/
theorem kSubsetsOn_mono {V₁ V₂ : Set α} (hV : V₁ ⊆ V₂) (k : ℕ) :
    kSubsetsOn V₁ k ⊆ kSubsetsOn V₂ k :=
  fun _ ⟨heV, hef, hec⟩ ↦ ⟨heV.trans hV, hef, hec⟩

/-- For `e ⊆ K` and `K ⊆ V`, `e` belongs to `[K]^k` if and only if `e` belongs to `[V]^k`. -/
theorem kSubsetsOn_inter_eq {V K e : Set α} {k : ℕ} (heK : e ⊆ K) (hKV : K ⊆ V) :
    e ∈ kSubsetsOn K k ↔ e ∈ kSubsetsOn V k :=
  ⟨fun h ↦ kSubsetsOn_mono hKV k h, fun ⟨_, hef, hec⟩ ↦ ⟨heK, hef, hec⟩⟩

/-- Canonical equivalence between `kSubsetsOn V k` and `Set.powersetCard ↥V k`, sending `e ⊆ V` to
the `Finset ↥V` corresponding to `Subtype.val ⁻¹' e` and inversely pushing `(s : Set ↥V)` forward
along `Subtype.val`. -/
noncomputable def kSubsetsOnEquivPowersetCard (V : Set α) (k : ℕ) :
    kSubsetsOn V k ≃ Set.powersetCard ↥V k where
  toFun e :=
    let hp : (Subtype.val ⁻¹' (e.1 : Set α) : Set ↥V).Finite :=
      e.2.2.1.preimage Subtype.val_injective.injOn
    ⟨hp.toFinset, by
      rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card _ hp,
        ← Set.ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe,
        Set.inter_eq_right.mpr e.2.1]
      exact e.2.2.2⟩
  invFun s :=
    ⟨Subtype.val '' (s : Set ↥V), Subtype.coe_image_subset V (s : Set ↥V),
      (s : Finset ↥V).finite_toSet.image Subtype.val,
      by rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.powersetCard.ncard_eq]⟩
  left_inv e := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, ← Set.powersetCard.mem_coe_iff,
      Set.Finite.mem_toFinset, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, e.2.1 hx⟩, hx, rfl⟩⟩
  right_inv s := by
    apply Subtype.ext
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Coercing `kSubsetsOnEquivPowersetCard V k e` to `Set ↥V` yields `Subtype.val ⁻¹' e`. -/
@[simp]
theorem coe_kSubsetsOnEquivPowersetCard (V : Set α) (k : ℕ) (e : kSubsetsOn V k) :
    ((kSubsetsOnEquivPowersetCard V k e : Set.powersetCard ↥V k) : Set ↥V) =
      Subtype.val ⁻¹' (e : Set α) :=
  Set.Finite.coe_toFinset (e.2.2.1.preimage Subtype.val_injective.injOn)

/-- Coercing `(kSubsetsOnEquivPowersetCard V k).symm s` to `Set α` yields
`Subtype.val '' (s : Set ↥V)`. -/
@[simp]
theorem coe_kSubsetsOnEquivPowersetCard_symm (V : Set α) (k : ℕ) (s : Set.powersetCard ↥V k) :
    (((kSubsetsOnEquivPowersetCard V k).symm s : kSubsetsOn V k) : Set α) =
      Subtype.val '' (s : Set ↥V) := rfl

/-- If `V : Set α` is finite, then `kSubsetsOn V k` is finite for every `k : ℕ`. -/
theorem finite_kSubsetsOn {V : Set α} (hV : V.Finite) (k : ℕ) : (kSubsetsOn V k).Finite :=
  hV.powerset.subset fun _ he ↦ he.1

/-- For a finite set `V : Set α`, the natural cardinality of `[V]^k` equals `V.ncard.choose k`. -/
theorem ncard_kSubsetsOn {V : Set α} (hV : V.Finite) (k : ℕ) :
    (kSubsetsOn V k).ncard = V.ncard.choose k := by
  have : Finite ↥V := hV.to_subtype
  rw [← Nat.card_coe_set_eq, Nat.card_congr (kSubsetsOnEquivPowersetCard V k),
    Set.powersetCard.card, Nat.card_coe_set_eq]

/-- Transporting a subset `s ⊆ V(G)` along a vertex-set equivalence `f : V(G) ≃ V(H)` preserves
membership in `kSubsetsOn · k`. -/
theorem mapSet_mem_kSubsetsOn_iff {G : Hypergraph α} {H : Hypergraph β} (f : V(G) ≃ V(H))
    {k : ℕ} {s : Set α} (hs : s ⊆ V(G)) :
    Hypergraph.mapSet f s ∈ kSubsetsOn V(H) k ↔ s ∈ kSubsetsOn V(G) k := by
  simp only [mem_kSubsetsOn, Hypergraph.mapSet_subset_vertexSet,
    Hypergraph.finite_mapSet_iff f hs, Hypergraph.ncard_mapSet f hs, hs, true_and]

/-- Given a vertex-set equivalence `f : V(G) ≃ V(H)`, `Hypergraph.mapSet f` restricts to a
bijection from `kSubsetsOn V(G) k` onto `kSubsetsOn V(H) k`. -/
theorem bijOn_mapSet_kSubsetsOn {G : Hypergraph α} {H : Hypergraph β} (f : V(G) ≃ V(H))
    (k : ℕ) : Set.BijOn (Hypergraph.mapSet f) (kSubsetsOn V(G) k) (kSubsetsOn V(H) k) :=
  ⟨fun _ hs ↦ (mapSet_mem_kSubsetsOn_iff f hs.1).mpr hs,
    fun _ hs₁ _ hs₂ hEq ↦ by
      rw [← Hypergraph.mapSet_symm_mapSet f hs₁.1, ← Hypergraph.mapSet_symm_mapSet f hs₂.1, hEq],
    fun t ht ↦ ⟨Hypergraph.mapSet f.symm t, (mapSet_mem_kSubsetsOn_iff f.symm ht.1).mpr ht,
      Hypergraph.mapSet_mapSet_symm f ht.1⟩⟩

end KSubsetsOn

/-! ### Uniformity, induced hypergraphs, and the `{0, 1}` hyperedge indicator -/

section UniformityAndIndicator

variable {α : Type*}

/-- A hypergraph `H` is `h`-uniform if and only if every hyperedge of `H` belongs to
`kSubsetsOn V(H) h`. -/
theorem isUniform_iff_edgeSet_subset_kSubsetsOn {H : Hypergraph α} {h : ℕ} :
    H.IsUniform h ↔ E(H) ⊆ kSubsetsOn V(H) h :=
  ⟨fun hu _ he ↦ ⟨H.subset_vertexSet_of_mem_edgeSet he, hu _ he⟩, fun hsub _ he ↦ (hsub he).2⟩

/-- Every vertex-induced subhypergraph of an `h`-uniform hypergraph is `h`-uniform. -/
theorem isUniform_induce {H : Hypergraph α} {h : ℕ} (hH : H.IsUniform h) (K : Set α) :
    (H.induce K).IsUniform h :=
  fun e he ↦ hH e he.1

/-- When `K ⊆ V(H)`, the induced hypergraph `H.induce K` has vertex set `K`. -/
theorem induce_vertexSet_of_subset {H : Hypergraph α} {K : Set α} (hK : K ⊆ V(H)) :
    V(H.induce K) = K := by
  rw [Hypergraph.induce_vertexSet, Set.inter_eq_right.mpr hK]

/-- Iterated vertex induction satisfies `(H.induce K₁).induce K₂ = H.induce (K₁ ∩ K₂)`. -/
@[simp]
theorem induce_induce (H : Hypergraph α) (K₁ K₂ : Set α) :
    (H.induce K₁).induce K₂ = H.induce (K₁ ∩ K₂) := by
  ext x <;> simp [Set.inter_assoc, Set.subset_inter_iff, and_assoc]

/-- An `h`-uniform hypergraph on a finite vertex set `V(H)` has size at most
`V(H).ncard.choose h`. -/
theorem size_le_choose_of_isUniform {H : Hypergraph α} {h : ℕ} (hV : V(H).Finite)
    (hH : H.IsUniform h) : H.size ≤ V(H).ncard.choose h := by
  rw [Hypergraph.size_def, ← ncard_kSubsetsOn hV h]
  exact Set.ncard_le_ncard (isUniform_iff_edgeSet_subset_kSubsetsOn.mp hH) (finite_kSubsetsOn hV h)

/-- The `{0, 1}`-valued hyperedge indicator `ℋ(E)` of `H`: equal to `1` if `E ∈ E(H)` and `0`
otherwise. -/
noncomputable def edgeInd (H : Hypergraph α) (E : Set α) : ℕ :=
  by classical exact if E ∈ E(H) then 1 else 0

/-- Definitional unfolding of `edgeInd`. -/
lemma edgeInd_def (H : Hypergraph α) (E : Set α) :
    edgeInd H E = (by classical exact if E ∈ E(H) then 1 else 0) := rfl

/-- `edgeInd H E = 1` when `E ∈ E(H)`. -/
theorem edgeInd_of_mem {H : Hypergraph α} {E : Set α} (hE : E ∈ E(H)) : edgeInd H E = 1 := by
  classical simp [edgeInd_def, hE]

/-- `edgeInd H E = 0` when `E ∉ E(H)`. -/
theorem edgeInd_of_notMem {H : Hypergraph α} {E : Set α} (hE : E ∉ E(H)) : edgeInd H E = 0 := by
  classical simp [edgeInd_def, hE]

/-- The hyperedge indicator `edgeInd H E` takes values at most `1`. -/
theorem edgeInd_le_one (H : Hypergraph α) (E : Set α) : edgeInd H E ≤ 1 := by
  classical rw [edgeInd_def]; split_ifs <;> omega

/-- `edgeInd H E = 1` if and only if `E ∈ E(H)`. -/
@[simp, grind =]
theorem edgeInd_eq_one_iff {H : Hypergraph α} {E : Set α} : edgeInd H E = 1 ↔ E ∈ E(H) := by
  classical rw [edgeInd_def]; split_ifs with h <;> simp [h]

/-- `edgeInd H E = 0` if and only if `E ∉ E(H)`. -/
@[simp, grind =]
theorem edgeInd_eq_zero_iff {H : Hypergraph α} {E : Set α} : edgeInd H E = 0 ↔ E ∉ E(H) := by
  classical rw [edgeInd_def]; split_ifs with h <;> simp [h]

/-- Two hypergraphs assign the same `{0, 1}`-indicator to `E` iff `E ∈ E(H) ↔ E ∈ E(H')`. -/
theorem edgeInd_eq_edgeInd_iff {H H' : Hypergraph α} {E : Set α} :
    edgeInd H E = edgeInd H' E ↔ (E ∈ E(H) ↔ E ∈ E(H')) := by
  by_cases h1 : E ∈ E(H) <;> by_cases h2 : E ∈ E(H') <;>
    simp [edgeInd_of_mem, edgeInd_of_notMem, h1, h2]

/-- Two `h`-uniform hypergraphs on the same vertex set whose hyperedge indicators agree on
`kSubsetsOn V(H) h` are equal. -/
theorem ext_of_isUniform_edgeInd {H H' : Hypergraph α} {h : ℕ} (hV : V(H) = V(H'))
    (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hEq : ∀ A ∈ kSubsetsOn V(H) h, edgeInd H A = edgeInd H' A) : H = H' := by
  refine Hypergraph.ext hV (Set.ext fun A ↦ ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩)
  · exact (edgeInd_eq_edgeInd_iff.mp
      (hEq A (isUniform_iff_edgeSet_subset_kSubsetsOn.mp hH hA))).mp hA
  · have hAk : A ∈ kSubsetsOn V(H) h := hV ▸ isUniform_iff_edgeSet_subset_kSubsetsOn.mp hH' hA
    exact (edgeInd_eq_edgeInd_iff.mp (hEq A hAk)).mpr hA

end UniformityAndIndicator

/-! ### `h`-uniform complementation (`ucompl`) and isomorphism compatibility -/

section UniformComplement

variable {α β : Type*}

/-- The `h`-uniform complement `\overline{ℋ} := (V(H), [V(H)]^h \ E(H))` of a hypergraph `H`. -/
def ucompl (h : ℕ) (H : Hypergraph α) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := kSubsetsOn V(H) h \ E(H)
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨he, -⟩; exact he.1

/-- Definitional unfolding of `ucompl`. -/
lemma ucompl_def (h : ℕ) (H : Hypergraph α) :
    ucompl h H =
      { vertexSet := V(H)
        edgeSet := kSubsetsOn V(H) h \ E(H)
        subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨he, -⟩; exact he.1 } := rfl

/-- The vertex set of `ucompl h H` equals `V(H)`. -/
@[simp]
theorem ucompl_vertexSet (h : ℕ) (H : Hypergraph α) : V(ucompl h H) = V(H) := rfl

/-- The hyperedge set of `ucompl h H` equals `kSubsetsOn V(H) h \ E(H)`. -/
theorem ucompl_edgeSet (h : ℕ) (H : Hypergraph α) : E(ucompl h H) = kSubsetsOn V(H) h \ E(H) := rfl

/-- Membership characterization for the hyperedge set of `ucompl h H`. -/
@[simp, grind =]
theorem mem_ucompl_edgeSet_iff {h : ℕ} {H : Hypergraph α} {e : Set α} :
    e ∈ E(ucompl h H) ↔ e ∈ kSubsetsOn V(H) h ∧ e ∉ E(H) := Iff.rfl

/-- For every `h : ℕ` and `H : Hypergraph α`, the `h`-uniform complement `ucompl h H` is
`h`-uniform. -/
theorem isUniform_ucompl (h : ℕ) (H : Hypergraph α) : (ucompl h H).IsUniform h := by
  rintro _ ⟨he, -⟩; exact he.2

/-- `h`-uniform complementation is an involution on `h`-uniform hypergraphs. -/
@[simp]
theorem ucompl_ucompl {H : Hypergraph α} {h : ℕ} (hH : H.IsUniform h) :
    ucompl h (ucompl h H) = H := by
  ext x
  · rfl
  · simp only [mem_ucompl_edgeSet_iff, ucompl_vertexSet]
    exact ⟨fun ⟨hx, hnot⟩ ↦ Classical.not_not.mp fun hxE ↦ hnot ⟨hx, hxE⟩,
      fun hxE ↦ ⟨isUniform_iff_edgeSet_subset_kSubsetsOn.mp hH hxE, fun h ↦ h.2 hxE⟩⟩

/-- On `kSubsetsOn V(H) h`, the hyperedge indicator of `ucompl h H` is `1 - edgeInd H A`. -/
theorem edgeInd_ucompl {H : Hypergraph α} {h : ℕ} {A : Set α} (hA : A ∈ kSubsetsOn V(H) h) :
    edgeInd (ucompl h H) A = 1 - edgeInd H A := by
  by_cases hAE : A ∈ E(H)
  · rw [edgeInd_of_mem hAE, edgeInd_of_notMem]; simp [hAE]
  · rw [edgeInd_of_notMem hAE, edgeInd_of_mem]; exact ⟨hA, hAE⟩

/-- Inducing on a vertex subset `K ⊆ V(H)` commutes with `h`-uniform complementation. -/
theorem induce_ucompl (h : ℕ) (H : Hypergraph α) {K : Set α} (hK : K ⊆ V(H)) :
    (ucompl h H).induce K = ucompl h (H.induce K) := by
  ext x
  · simp [Set.inter_eq_right.mpr hK]
  · simp only [Hypergraph.mem_induce_edgeSet_iff, mem_ucompl_edgeSet_iff,
      induce_vertexSet_of_subset hK]
    exact ⟨fun ⟨⟨hxV, hxE⟩, hxK⟩ ↦ ⟨(kSubsetsOn_inter_eq hxK hK).mpr hxV, fun h ↦ hxE h.1⟩,
      fun ⟨hxK, hnot⟩ ↦ ⟨⟨kSubsetsOn_mono hK h hxK, fun hxE ↦ hnot ⟨hxE, hxK.1⟩⟩, hxK.1⟩⟩

/-- For an `h`-uniform hypergraph on a finite vertex set `V(H)`, the sizes of `H` and `ucompl h H`
sum to `V(H).ncard.choose h`. -/
theorem size_add_size_ucompl {H : Hypergraph α} {h : ℕ} (hV : V(H).Finite)
    (hH : H.IsUniform h) : H.size + (ucompl h H).size = V(H).ncard.choose h := by
  have hsub : E(H) ⊆ kSubsetsOn V(H) h := isUniform_iff_edgeSet_subset_kSubsetsOn.mp hH
  have hfin : (kSubsetsOn V(H) h).Finite := finite_kSubsetsOn hV h
  calc H.size + (ucompl h H).size
      = E(H).ncard + (kSubsetsOn V(H) h \ E(H)).ncard := rfl
    _ = (E(H) ∪ (kSubsetsOn V(H) h \ E(H))).ncard :=
      (Set.ncard_union_eq disjoint_sdiff_self_right (hfin.subset hsub)
        (hfin.subset Set.sdiff_subset)).symm
    _ = (kSubsetsOn V(H) h).ncard := by rw [Set.union_sdiff_cancel hsub]
    _ = V(H).ncard.choose h := ncard_kSubsetsOn hV h

/-- Explicit size formula for `ucompl h H` when `V(H)` is finite and `H` is `h`-uniform. -/
theorem size_ucompl {H : Hypergraph α} {h : ℕ} (hV : V(H).Finite) (hH : H.IsUniform h) :
    (ucompl h H).size = V(H).ncard.choose h - H.size := by
  have hsum := size_add_size_ucompl hV hH; omega

/-- A hypergraph isomorphism `φ : G.Iso H` induces an isomorphism between the `h`-uniform
complements `ucompl h G` and `ucompl h H` with the same underlying vertex bijection. -/
def isoUcompl {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H) (h : ℕ) :
    (ucompl h G).Iso (ucompl h H) where
  toEquiv := φ.toEquiv
  map_edgeSet' := Set.ext fun e' ↦ by
    simp only [Set.mem_image, mem_ucompl_edgeSet_iff]
    refine ⟨fun ⟨e, ⟨hek, heE⟩, hEq⟩ ↦ hEq ▸ ⟨(mapSet_mem_kSubsetsOn_iff φ.toEquiv hek.1).mpr hek,
      fun hmem ↦ heE ((φ.mapSet_mem_edgeSet_iff hek.1).mp hmem)⟩, fun ⟨he'k, he'E⟩ ↦ ?_⟩
    refine ⟨Hypergraph.mapSet φ.toEquiv.symm e',
      ⟨(mapSet_mem_kSubsetsOn_iff φ.toEquiv.symm he'k.1).mpr he'k, fun hmem ↦ he'E ?_⟩,
      Hypergraph.mapSet_mapSet_symm φ.toEquiv he'k.1⟩
    have := (φ.mapSet_mem_edgeSet_iff
      (Hypergraph.mapSet_subset_vertexSet φ.toEquiv.symm e')).mpr hmem
    rwa [Hypergraph.mapSet_mapSet_symm φ.toEquiv he'k.1] at this

/-- The underlying vertex bijection of `isoUcompl φ h` is definitionally `φ.toEquiv`. -/
@[simp]
theorem isoUcompl_toEquiv {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H) (h : ℕ) :
    (isoUcompl φ h).toEquiv = φ.toEquiv := rfl

/-- Restricting a vertex-set bijection `f : V(G) ≃ V(H)` to `X : Set α` induces a bijection between
`V(G.induce X)` and `V(H.induce (Hypergraph.mapSet f X))`. -/
def equivInduceMapSet {G : Hypergraph α} {H : Hypergraph β} (f : V(G) ≃ V(H))
    (X : Set α) : V(G.induce X) ≃ V(H.induce (Hypergraph.mapSet f X)) where
  toFun x := ⟨(f ⟨x.1, x.2.1⟩).1, (f ⟨x.1, x.2.1⟩).2,
    (Hypergraph.val_mem_mapSet_iff f ⟨x.1, x.2.1⟩).mpr x.2.2⟩
  invFun y := ⟨(f.symm ⟨y.1, y.2.1⟩).1, (f.symm ⟨y.1, y.2.1⟩).2,
    (Hypergraph.val_mem_mapSet_iff f _).mp (by simpa [f.apply_symm_apply] using y.2.2)⟩
  left_inv x := Subtype.ext (by
    change (f.symm (f ⟨x.1, x.2.1⟩)).1 = x.1
    exact congrArg Subtype.val (f.symm_apply_apply ⟨x.1, x.2.1⟩))
  right_inv y := Subtype.ext (by
    change (f (f.symm ⟨y.1, y.2.1⟩)).1 = y.1
    exact congrArg Subtype.val (f.apply_symm_apply ⟨y.1, y.2.1⟩))

private lemma mapSet_equivInduceMapSet {G : Hypergraph α} {H : Hypergraph β} (f : V(G) ≃ V(H))
    {X s : Set α} (hs : s ⊆ X) :
    Hypergraph.mapSet (equivInduceMapSet f X) s = Hypergraph.mapSet f s := Set.ext fun b ↦ by
  simp only [Hypergraph.mem_mapSet_iff, equivInduceMapSet, Equiv.coe_fn_mk]
  exact ⟨fun ⟨x, hxs, hb⟩ ↦ ⟨⟨x.1, x.2.1⟩, hxs, hb⟩,
    fun ⟨x, hxs, hb⟩ ↦ ⟨⟨x.1, x.2, hs hxs⟩, hxs, hb⟩⟩

/-- Restricting a hypergraph isomorphism `φ : G.Iso H` to a vertex subset `X ⊆ V(G)` induces an
isomorphism between `G.induce X` and `H.induce (Hypergraph.mapSet φ.toEquiv X)`. -/
def isoInduce {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H) {X : Set α} (hX : X ⊆ V(G)) :
    (G.induce X).Iso (H.induce (Hypergraph.mapSet φ.toEquiv X)) where
  toEquiv := equivInduceMapSet φ.toEquiv X
  map_edgeSet' := Set.ext fun t ↦ by
    simp only [Set.mem_image, Hypergraph.mem_induce_edgeSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, ⟨hsE, hsX⟩, rfl⟩
      rw [mapSet_equivInduceMapSet φ.toEquiv hsX]
      refine ⟨(φ.mapSet_mem_edgeSet_iff (hsX.trans hX)).mpr hsE, fun b hb ↦ ?_⟩
      obtain ⟨x, hxs, rfl⟩ := (Hypergraph.mem_mapSet_iff φ.toEquiv).mp hb
      exact (Hypergraph.val_mem_mapSet_iff φ.toEquiv x).mpr (hsX hxs)
    · rintro ⟨htE, htX⟩
      let s := Hypergraph.mapSet φ.toEquiv.symm t
      have hsV : s ⊆ V(G) := Hypergraph.mapSet_subset_vertexSet φ.toEquiv.symm t
      have hst : Hypergraph.mapSet φ.toEquiv s = t :=
        Hypergraph.mapSet_mapSet_symm φ.toEquiv (H.subset_vertexSet_of_mem_edgeSet htE)
      have hsX : s ⊆ X := fun a ha ↦ (Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨a, hsV ha⟩).mp <|
        htX (hst ▸ (Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨a, hsV ha⟩).mpr ha)
      have hsE : s ∈ E(G) := (φ.mapSet_mem_edgeSet_iff hsV).mp (hst.symm ▸ htE)
      exact ⟨s, ⟨hsE, hsX⟩, (mapSet_equivInduceMapSet φ.toEquiv hsX).trans hst⟩

end UniformComplement

/-! ### Isomorphy, equality, `k`-hypomorphy, and `k`-reconstructibility up to complementation -/

section RelationsUpToCompl

variable {α β γ : Type*}

/-- Two hypergraphs `G : Hypergraph α` and `H : Hypergraph β` are *isomorphic* if there exists a
hypergraph isomorphism `G.Iso H`. -/
def IsIso (G : Hypergraph α) (H : Hypergraph β) : Prop :=
  Nonempty (G.Iso H)

/-- Characterization of `IsIso` via `Nonempty (G.Iso H)`. -/
@[simp, grind =]
theorem isIso_iff {G : Hypergraph α} {H : Hypergraph β} :
    IsIso G H ↔ Nonempty (G.Iso H) := Iff.rfl

/-- Hypergraph isomorphism is reflexive. -/
@[refl]
theorem IsIso.refl (G : Hypergraph α) : IsIso G G :=
  ⟨Hypergraph.Iso.refl G⟩

/-- Hypergraph isomorphism is symmetric. -/
@[symm]
theorem IsIso.symm {G : Hypergraph α} {H : Hypergraph β} (h : IsIso G H) : IsIso H G :=
  let ⟨φ⟩ := h; ⟨φ.symm⟩

/-- Hypergraph isomorphism is transitive. -/
theorem IsIso.trans {G : Hypergraph α} {H : Hypergraph β} {K : Hypergraph γ}
    (h₁ : IsIso G H) (h₂ : IsIso H K) : IsIso G K :=
  let ⟨φ⟩ := h₁; let ⟨ψ⟩ := h₂; ⟨φ.trans ψ⟩

/-- Isomorphic hypergraphs have isomorphic `h`-uniform complements. -/
theorem IsIso.ucompl {G : Hypergraph α} {H : Hypergraph β} (hiso : IsIso G H) (h : ℕ) :
    IsIso (Papers.arxiv_1501_05181.ucompl h G) (Papers.arxiv_1501_05181.ucompl h H) :=
  let ⟨φ⟩ := hiso; ⟨isoUcompl φ h⟩

/-- Isomorphic hypergraphs have equal order. -/
theorem IsIso.order_eq {G : Hypergraph α} {H : Hypergraph β} (hiso : IsIso G H) :
    G.order = H.order :=
  let ⟨φ⟩ := hiso; φ.order_eq

/-- Isomorphic hypergraphs have equal size. -/
theorem IsIso.size_eq {G : Hypergraph α} {H : Hypergraph β} (hiso : IsIso G H) :
    G.size = H.size :=
  let ⟨φ⟩ := hiso; φ.size_eq

/-- Hypergraph isomorphism preserves `r`-uniformity in both directions. -/
theorem IsIso.isUniform_iff {G : Hypergraph α} {H : Hypergraph β} (hiso : IsIso G H) {r : ℕ} :
    G.IsUniform r ↔ H.IsUniform r :=
  let ⟨φ⟩ := hiso; φ.isUniform_iff

/-- Two hypergraphs `G` and `H` are *isomorphic up to (`h`-uniform) complementation* if `G` is
isomorphic either to `H` or to `ucompl h H`. -/
def IsIsoUpToCompl (h : ℕ) (G : Hypergraph α) (H : Hypergraph β) : Prop :=
  IsIso G H ∨ IsIso G (ucompl h H)

/-- Definitional unfolding of `IsIsoUpToCompl`. -/
lemma isIsoUpToCompl_def (h : ℕ) (G : Hypergraph α) (H : Hypergraph β) :
    IsIsoUpToCompl h G H ↔ IsIso G H ∨ IsIso G (ucompl h H) := Iff.rfl

/-- Characterization of `IsIsoUpToCompl`. -/
@[simp, grind =]
theorem isIsoUpToCompl_iff {h : ℕ} {G : Hypergraph α} {H : Hypergraph β} :
    IsIsoUpToCompl h G H ↔ IsIso G H ∨ IsIso G (ucompl h H) := Iff.rfl

/-- Isomorphism up to complementation is reflexive. -/
theorem IsIsoUpToCompl.refl (h : ℕ) (G : Hypergraph α) : IsIsoUpToCompl h G G :=
  Or.inl (IsIso.refl G)

/-- Symmetry of `IsIsoUpToCompl h` on `h`-uniform hypergraphs. -/
theorem IsIsoUpToCompl.symm {h : ℕ} {G : Hypergraph α} {H : Hypergraph β}
    (hH : H.IsUniform h) (hiso : IsIsoUpToCompl h G H) : IsIsoUpToCompl h H G := by
  rcases hiso with h1 | h2
  · exact Or.inl h1.symm
  · have hc : IsIso (ucompl h (ucompl h H)) (ucompl h G) := (h2.ucompl h).symm
    exact Or.inr (by rwa [ucompl_ucompl hH] at hc)

/-- Transitivity of `IsIsoUpToCompl h` on `h`-uniform hypergraphs. -/
theorem IsIsoUpToCompl.trans {h : ℕ} {G : Hypergraph α} {H : Hypergraph β} {K : Hypergraph γ}
    (hK : K.IsUniform h) (h₁ : IsIsoUpToCompl h G H) (h₂ : IsIsoUpToCompl h H K) :
    IsIsoUpToCompl h G K := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr (h₁.trans h₂)
  · exact Or.inr (h₁.trans (h₂.ucompl h))
  · have hc : IsIso G (ucompl h (ucompl h K)) := h₁.trans (h₂.ucompl h)
    exact Or.inl (by rwa [ucompl_ucompl hK] at hc)

/-- Complementing the right argument preserves `IsIsoUpToCompl h` when `H` is `h`-uniform. -/
theorem isIsoUpToCompl_ucompl_right_iff {h : ℕ} {G : Hypergraph α} {H : Hypergraph β}
    (hH : H.IsUniform h) :
    IsIsoUpToCompl h G (ucompl h H) ↔ IsIsoUpToCompl h G H := by
  rw [isIsoUpToCompl_iff, isIsoUpToCompl_iff, ucompl_ucompl hH, or_comm]

/-- Complementing the left argument preserves `IsIsoUpToCompl h` when `G` and `H` are
`h`-uniform. -/
theorem isIsoUpToCompl_ucompl_left_iff {h : ℕ} {G : Hypergraph α} {H : Hypergraph β}
    (hG : G.IsUniform h) (hH : H.IsUniform h) :
    IsIsoUpToCompl h (ucompl h G) H ↔ IsIsoUpToCompl h G H :=
  ⟨fun h1 ↦ ((isIsoUpToCompl_ucompl_right_iff hG).mp (h1.symm hH)).symm hG,
    fun h1 ↦ ((isIsoUpToCompl_ucompl_right_iff hG).mpr (h1.symm hH)).symm (isUniform_ucompl h G)⟩

/-- If `G` and `H` are `h`-uniform on finite vertex sets and isomorphic up to complementation,
then either `G.size = H.size` or `G.size + H.size = V(H).ncard.choose h`. -/
theorem IsIsoUpToCompl.size_eq_or_add_eq_choose {h : ℕ} {G : Hypergraph α} {H : Hypergraph β}
    (hVH : V(H).Finite) (hH : H.IsUniform h) (hiso : IsIsoUpToCompl h G H) :
    G.size = H.size ∨ G.size + H.size = V(H).ncard.choose h := by
  rcases hiso with h1 | h2
  · exact Or.inl h1.size_eq
  · exact Or.inr (h2.size_eq ▸ add_comm H.size _ ▸ size_add_size_ucompl hVH hH)

/-- Two hypergraphs `H` and `H'` on the same ground type are *equal up to (`h`-uniform)
complementation* if `V(H) = V(H')` and either `H = H'` or `H = ucompl h H'`. -/
def IsEqUpToCompl (h : ℕ) (H H' : Hypergraph α) : Prop :=
  V(H) = V(H') ∧ (H = H' ∨ H = ucompl h H')

/-- Definitional unfolding of `IsEqUpToCompl`. -/
lemma isEqUpToCompl_def (h : ℕ) (H H' : Hypergraph α) :
    IsEqUpToCompl h H H' ↔ V(H) = V(H') ∧ (H = H' ∨ H = ucompl h H') := Iff.rfl

/-- Characterization of `IsEqUpToCompl`. -/
@[simp, grind =]
theorem isEqUpToCompl_iff {h : ℕ} {H H' : Hypergraph α} :
    IsEqUpToCompl h H H' ↔ V(H) = V(H') ∧ (H = H' ∨ H = ucompl h H') := Iff.rfl

/-- Equality up to complementation is reflexive. -/
theorem IsEqUpToCompl.refl (h : ℕ) (H : Hypergraph α) : IsEqUpToCompl h H H :=
  ⟨rfl, Or.inl rfl⟩

/-- Symmetry of `IsEqUpToCompl h` on `h`-uniform hypergraphs. -/
theorem IsEqUpToCompl.symm {h : ℕ} {H H' : Hypergraph α} (hH' : H'.IsUniform h)
    (heq : IsEqUpToCompl h H H') : IsEqUpToCompl h H' H := by
  rcases heq.2 with rfl | rfl
  · exact ⟨heq.1.symm, Or.inl rfl⟩
  · exact ⟨heq.1.symm, Or.inr (ucompl_ucompl hH').symm⟩

/-- Transitivity of `IsEqUpToCompl h` on `h`-uniform hypergraphs. -/
theorem IsEqUpToCompl.trans {h : ℕ} {H₁ H₂ H₃ : Hypergraph α} (h₃ : H₃.IsUniform h)
    (h₁₂ : IsEqUpToCompl h H₁ H₂) (h₂₃ : IsEqUpToCompl h H₂ H₃) :
    IsEqUpToCompl h H₁ H₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, ?_⟩
  rcases h₁₂.2 with rfl | rfl <;> rcases h₂₃.2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (ucompl_ucompl h₃)

/-- Equality up to complementation implies isomorphism up to complementation. -/
theorem IsEqUpToCompl.isIsoUpToCompl {h : ℕ} {H H' : Hypergraph α}
    (heq : IsEqUpToCompl h H H') : IsIsoUpToCompl h H H' := by
  rcases heq.2 with rfl | rfl
  · exact Or.inl (IsIso.refl _)
  · exact Or.inr (IsIso.refl _)

/-- Equality up to complementation is preserved by inducing on any subset `K ⊆ V(H)`. -/
theorem IsEqUpToCompl.induce {h : ℕ} {H H' : Hypergraph α} (heq : IsEqUpToCompl h H H')
    {K : Set α} (hK : K ⊆ V(H)) : IsEqUpToCompl h (H.induce K) (H'.induce K) := by
  have hK' : K ⊆ V(H') := heq.1 ▸ hK
  refine ⟨by rw [induce_vertexSet_of_subset hK, induce_vertexSet_of_subset hK'], ?_⟩
  rcases heq.2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (induce_ucompl h H' hK')

/-! ### Base case `h = 0` and sharp finite witnesses for `¬ IsEqUpToCompl` -/

/-- Any two `0`-uniform hypergraphs on the same vertex set are equal up to `0`-uniform
complementation (since `[V(H)]^0 = {∅}`). -/
theorem isEqUpToCompl_zero {H H' : Hypergraph α} (hV : V(H) = V(H'))
    (hH : H.IsUniform 0) (hH' : H'.IsUniform 0) : IsEqUpToCompl 0 H H' := by
  refine ⟨hV, ?_⟩
  by_cases h0 : edgeInd H ∅ = edgeInd H' ∅
  · exact Or.inl (ext_of_isUniform_edgeInd hV hH hH' fun A hA ↦ by
      rw [kSubsetsOn_zero, Set.mem_singleton_iff] at hA; exact hA ▸ h0)
  · refine Or.inr (ext_of_isUniform_edgeInd (hV.trans (ucompl_vertexSet 0 H').symm) hH
      (isUniform_ucompl 0 H') fun A hA ↦ ?_)
    obtain rfl : A = ∅ := by simpa [kSubsetsOn_zero] using hA
    rw [edgeInd_ucompl (by simp [kSubsetsOn_zero])]
    have h1 := edgeInd_le_one H ∅; have h2 := edgeInd_le_one H' ∅; omega

private lemma exists_pair_witness_not_isEqUpToCompl {H H' : Hypergraph α} {h : ℕ}
    (hV : V(H) = V(H')) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hne : ¬ IsEqUpToCompl h H H') :
    ∃ A₁ ∈ kSubsetsOn V(H) h, ∃ A₂ ∈ kSubsetsOn V(H) h,
      edgeInd H A₁ ≠ edgeInd H' A₁ ∧ edgeInd H A₂ = edgeInd H' A₂ := by
  rw [isEqUpToCompl_iff, not_and, not_or] at hne
  obtain ⟨hne1, hne2⟩ := hne hV
  obtain ⟨A₁, hA₁, hd₁⟩ : ∃ A₁ ∈ kSubsetsOn V(H) h, edgeInd H A₁ ≠ edgeInd H' A₁ := by
    by_contra! hall; exact hne1 (ext_of_isUniform_edgeInd hV hH hH' hall)
  obtain ⟨A₂, hA₂, hd₂⟩ : ∃ A₂ ∈ kSubsetsOn V(H) h, edgeInd H A₂ = edgeInd H' A₂ := by
    by_contra! hall
    refine hne2 (ext_of_isUniform_edgeInd (hV.trans (ucompl_vertexSet h H').symm) hH
      (isUniform_ucompl h H') fun A hA ↦ ?_)
    rw [edgeInd_ucompl (hV ▸ hA)]
    have hneA := hall A hA; have hle1 := edgeInd_le_one H A; have hle2 := edgeInd_le_one H' A
    omega
  exact ⟨A₁, hA₁, A₂, hA₂, hd₁, hd₂⟩

private lemma not_isEqUpToCompl_induce_of_pair {H H' : Hypergraph α} {h : ℕ}
    (hV : V(H) = V(H')) {A₁ A₂ F : Set α} (hA₂ : A₂ ∈ kSubsetsOn V(H) h)
    (hsub₁ : A₁ ⊆ F) (hsub₂ : A₂ ⊆ F) (hFV : F ⊆ V(H))
    (hd₁ : edgeInd H A₁ ≠ edgeInd H' A₁) (hd₂ : edgeInd H A₂ = edgeInd H' A₂) :
    ¬ IsEqUpToCompl h (H.induce F) (H'.induce F) := by
  have hind : ∀ (G : Hypergraph α) {A : Set α}, A ⊆ F → edgeInd (G.induce F) A = edgeInd G A :=
    fun G {A} hAF ↦ edgeInd_eq_edgeInd_iff.mpr ⟨fun h ↦ h.1, fun h ↦ ⟨h, hAF⟩⟩
  rintro ⟨_, hEq | hCompl⟩
  · exact hd₁ (by rw [← hind H hsub₁, ← hind H' hsub₁, hEq])
  · have hA₂F : A₂ ∈ kSubsetsOn V(H'.induce F) h := by
      rw [induce_vertexSet_of_subset (hV ▸ hFV)]
      exact (kSubsetsOn_inter_eq hsub₂ hFV).mpr hA₂
    have heq2 : edgeInd (H.induce F) A₂ = 1 - edgeInd (H'.induce F) A₂ := by
      rw [hCompl, edgeInd_ucompl hA₂F]
    rw [hind H hsub₂, hind H' hsub₂, hd₂] at heq2; omega

/-- **General `2h`-vertex witness for non-equality up to complementation.** If two `h`-uniform
hypergraphs `H` and `H'` on the same vertex set are not equal up to complementation, there exists a
finite subset `F ⊆ V(H)` with `F.ncard ≤ 2 * h` on which `H.induce F` and `H'.induce F` are not
equal up to complementation. -/
theorem exists_finite_subset_not_isEqUpToCompl_le_two_mul {H H' : Hypergraph α} {h : ℕ}
    (hV : V(H) = V(H')) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hne : ¬ IsEqUpToCompl h H H') :
    ∃ F ⊆ V(H), F.Finite ∧ F.ncard ≤ 2 * h ∧
      ¬ IsEqUpToCompl h (H.induce F) (H'.induce F) := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hd₁, hd₂⟩ := exists_pair_witness_not_isEqUpToCompl hV hH hH' hne
  refine ⟨A₁ ∪ A₂, Set.union_subset hA₁.1 hA₂.1, hA₁.2.1.union hA₂.2.1, ?_,
    not_isEqUpToCompl_induce_of_pair hV hA₂ Set.subset_union_left Set.subset_union_right
      (Set.union_subset hA₁.1 hA₂.1) hd₁ hd₂⟩
  calc (A₁ ∪ A₂).ncard ≤ A₁.ncard + A₂.ncard := Set.ncard_union_le A₁ A₂
    _ = 2 * h := by rw [hA₁.2.2, hA₂.2.2]; omega

private lemma exists_swap_step_not_eq {P : Set α → Prop} {V : Set α} {h : ℕ} :
    ∀ d : ℕ, ∀ {A B : Set α}, A ∈ kSubsetsOn V h → B ∈ kSubsetsOn V h →
      (A \ B).ncard = d → P A → ¬ P B →
      ∃ C ∈ kSubsetsOn V h, ∃ D ∈ kSubsetsOn V h,
        (C ∪ D).ncard ≤ h + 1 ∧ P C ∧ ¬ P D
  | 0, A, B, hA, hB, hd, hPA, hPB => by
    have hsub : A ⊆ B := Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hA.2.1.sdiff).mp hd)
    have hAB : A = B := Set.eq_of_subset_of_ncard_le hsub (by rw [hA.2.2, hB.2.2]) hB.2.1
    exact False.elim (hPB (hAB ▸ hPA))
  | d + 1, A, B, hA, hB, hd, hPA, hPB => by
    obtain ⟨x, hx⟩ := (Set.ncard_pos hA.2.1.sdiff).mp (by omega : 0 < (A \ B).ncard)
    have hBA_eq : (A \ B).ncard = (B \ A).ncard :=
      (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hA.2.1 hB.2.1).mp
        (hA.2.2.trans hB.2.2.symm)
    obtain ⟨y, hy⟩ := (Set.ncard_pos hB.2.1.sdiff).mp (by omega : 0 < (B \ A).ncard)
    let A' : Set α := insert y (A \ {x})
    have hA'k : A' ∈ kSubsetsOn V h :=
      ⟨Set.insert_subset (hB.1 hy.1) (Set.sdiff_subset.trans hA.1), hA.2.1.sdiff.insert y,
        (Set.ncard_exchange hy.2 hx.1).trans hA.2.2⟩
    have hunion : A ∪ A' = insert y A := Set.ext fun z ↦ by
      simp only [A', Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hzx : z = x
      · subst hzx
        exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ h'.elim Or.inl fun h'' ↦ False.elim (h''.2 rfl),
          fun h ↦ h.elim (fun hyx ↦ False.elim (hy.2 (hyx ▸ hx.1))) Or.inl⟩
      · simp [hzx, or_left_comm]
    have hunion_card : (A ∪ A').ncard ≤ h + 1 := by
      rw [hunion, Set.ncard_insert_of_notMem hy.2 hA.2.1, hA.2.2]
    by_cases hPA' : P A'
    · have hdiff : A' \ B = (A \ B) \ {x} := Set.ext fun z ↦
        ⟨fun ⟨h1, hzB⟩ ↦ h1.elim (fun hzy ↦ False.elim (hzB (hzy ▸ hy.1)))
          fun ⟨hzA, hzx⟩ ↦ ⟨⟨hzA, hzB⟩, hzx⟩,
          fun ⟨⟨hzA, hzB⟩, hzx⟩ ↦ ⟨Or.inr ⟨hzA, hzx⟩, hzB⟩⟩
      have hd' : (A' \ B).ncard = d := by
        rw [hdiff, Set.ncard_sdiff_singleton_of_mem hx, hd]; omega
      exact exists_swap_step_not_eq d hA'k hB hd' hPA' hPB
    · exact ⟨A, hA, A', hA'k, hunion_card, hPA, hPA'⟩

/-- **Johnson-swap `(h + 1)`-vertex witness for non-equality up to complementation.** If two
`h`-uniform hypergraphs `H` and `H'` on the same vertex set are not equal up to complementation,
there exists a finite subset `F ⊆ V(H)` of cardinality at most `h + 1` on which `H.induce F` and
`H'.induce F` are not equal up to complementation. -/
theorem exists_finite_subset_not_isEqUpToCompl_le_succ {H H' : Hypergraph α} {h : ℕ}
    (hV : V(H) = V(H')) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hne : ¬ IsEqUpToCompl h H H') :
    ∃ F ⊆ V(H), F.Finite ∧ F.ncard ≤ h + 1 ∧
      ¬ IsEqUpToCompl h (H.induce F) (H'.induce F) := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hd₁, hd₂⟩ := exists_pair_witness_not_isEqUpToCompl hV hH hH' hne
  obtain ⟨C, hC, D, hD, hcard, hPC, hPD⟩ :=
    exists_swap_step_not_eq (P := fun X ↦ edgeInd H X ≠ edgeInd H' X) (A₁ \ A₂).ncard
      hA₁ hA₂ rfl hd₁ (not_not.mpr hd₂)
  rw [not_not] at hPD
  exact ⟨C ∪ D, Set.union_subset hC.1 hD.1, hC.2.1.union hD.2.1, hcard,
    not_isEqUpToCompl_induce_of_pair hV hD Set.subset_union_left Set.subset_union_right
      (Set.union_subset hC.1 hD.1) hPC hPD⟩

/-! ### `k`-hypomorphy and `k`-reconstructibility up to complementation -/

/-- Two hypergraphs `H` and `H'` on the same vertex set `V(H) = V(H')` are *`k`-hypomorphic up to
(`h`-uniform) complementation* if for every `k`-element subset `K ∈ kSubsetsOn V(H) k`, the induced
hypergraphs `H.induce K` and `H'.induce K` are isomorphic up to `h`-uniform complementation. -/
def IsKHypomorphicUpToCompl (h k : ℕ) (H H' : Hypergraph α) : Prop :=
  V(H) = V(H') ∧ ∀ K ∈ kSubsetsOn V(H) k, IsIsoUpToCompl h (H.induce K) (H'.induce K)

/-- Definitional unfolding of `IsKHypomorphicUpToCompl`. -/
lemma isKHypomorphicUpToCompl_def (h k : ℕ) (H H' : Hypergraph α) :
    IsKHypomorphicUpToCompl h k H H' ↔
      V(H) = V(H') ∧ ∀ K ∈ kSubsetsOn V(H) k, IsIsoUpToCompl h (H.induce K) (H'.induce K) :=
  Iff.rfl

/-- Characterization of `IsKHypomorphicUpToCompl`. -/
@[simp, grind =]
theorem isKHypomorphicUpToCompl_iff {h k : ℕ} {H H' : Hypergraph α} :
    IsKHypomorphicUpToCompl h k H H' ↔
      V(H) = V(H') ∧ ∀ K ∈ kSubsetsOn V(H) k, IsIsoUpToCompl h (H.induce K) (H'.induce K) :=
  Iff.rfl

/-- `k`-hypomorphy up to complementation is reflexive. -/
theorem IsKHypomorphicUpToCompl.refl (h k : ℕ) (H : Hypergraph α) :
    IsKHypomorphicUpToCompl h k H H :=
  ⟨rfl, fun K _ ↦ IsIsoUpToCompl.refl h (H.induce K)⟩

/-- Symmetry of `IsKHypomorphicUpToCompl h k` on `h`-uniform hypergraphs. -/
theorem IsKHypomorphicUpToCompl.symm {h k : ℕ} {H H' : Hypergraph α}
    (hH' : H'.IsUniform h) (hhyp : IsKHypomorphicUpToCompl h k H H') :
    IsKHypomorphicUpToCompl h k H' H :=
  ⟨hhyp.1.symm, fun K hK ↦ (hhyp.2 K (hhyp.1 ▸ hK)).symm (isUniform_induce hH' K)⟩

/-- Transitivity of `IsKHypomorphicUpToCompl h k` on `h`-uniform hypergraphs. -/
theorem IsKHypomorphicUpToCompl.trans {h k : ℕ} {H₁ H₂ H₃ : Hypergraph α}
    (h₃ : H₃.IsUniform h)
    (h₁₂ : IsKHypomorphicUpToCompl h k H₁ H₂) (h₂₃ : IsKHypomorphicUpToCompl h k H₂ H₃) :
    IsKHypomorphicUpToCompl h k H₁ H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun K hK ↦
    (h₁₂.2 K hK).trans (isUniform_induce h₃ K) (h₂₃.2 K (h₁₂.1 ▸ hK))⟩

/-- Equality up to complementation implies `k`-hypomorphy up to complementation for every `k`. -/
theorem IsKHypomorphicUpToCompl.of_isEqUpToCompl {h : ℕ} (k : ℕ) {H H' : Hypergraph α}
    (heq : IsEqUpToCompl h H H') : IsKHypomorphicUpToCompl h k H H' :=
  ⟨heq.1, fun _ hK ↦ (heq.induce hK.1).isIsoUpToCompl⟩

/-- `k`-hypomorphy up to complementation restricts to any induced subhypergraph on `W ⊆ V(H)`. -/
theorem IsKHypomorphicUpToCompl.induce {h k : ℕ} {H H' : Hypergraph α}
    (hhyp : IsKHypomorphicUpToCompl h k H H') {W : Set α} (hW : W ⊆ V(H)) :
    IsKHypomorphicUpToCompl h k (H.induce W) (H'.induce W) := by
  have hW' : W ⊆ V(H') := hhyp.1 ▸ hW
  refine ⟨by rw [induce_vertexSet_of_subset hW, induce_vertexSet_of_subset hW'], fun K hK ↦ ?_⟩
  rw [induce_vertexSet_of_subset hW] at hK
  rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hK.1]
  exact hhyp.2 K (kSubsetsOn_mono hW k hK)

/-- Complementing the left hypergraph preserves `IsKHypomorphicUpToCompl h k` when `H` and `H'` are
`h`-uniform. -/
theorem isKHypomorphicUpToCompl_ucompl_left_iff {h k : ℕ} {H H' : Hypergraph α}
    (hH : H.IsUniform h) (hH' : H'.IsUniform h) :
    IsKHypomorphicUpToCompl h k (ucompl h H) H' ↔ IsKHypomorphicUpToCompl h k H H' := by
  simp only [isKHypomorphicUpToCompl_iff, ucompl_vertexSet]
  refine and_congr_right fun _ ↦ forall₂_congr fun K hK ↦ ?_
  rw [induce_ucompl h H hK.1,
    isIsoUpToCompl_ucompl_left_iff (isUniform_induce hH K) (isUniform_induce hH' K)]

/-- Complementing the right hypergraph preserves `IsKHypomorphicUpToCompl h k` when `H'` is
`h`-uniform. -/
theorem isKHypomorphicUpToCompl_ucompl_right_iff {h k : ℕ} {H H' : Hypergraph α}
    (hH' : H'.IsUniform h) :
    IsKHypomorphicUpToCompl h k H (ucompl h H') ↔ IsKHypomorphicUpToCompl h k H H' := by
  simp only [isKHypomorphicUpToCompl_iff, ucompl_vertexSet]
  refine and_congr_right fun hV ↦ forall₂_congr fun K hK ↦ ?_
  rw [induce_ucompl h H' (hV ▸ hK.1),
    isIsoUpToCompl_ucompl_right_iff (isUniform_induce hH' K)]

/-- Transporting two hypergraphs `H, H'` with `V(H) = V(H')` along `e : V(H) ≃ β` via
`Hypergraph.transportToUniv` preserves `IsKHypomorphicUpToCompl h k`. -/
theorem isKHypomorphicUpToCompl_transportToUniv_iff {h k : ℕ} {H H' : Hypergraph α}
    (hV : V(H) = V(H')) (e : V(H) ≃ β) :
    IsKHypomorphicUpToCompl h k
        (H.transportToUniv e)
        (H'.transportToUniv ((Set.equivOfEq hV.symm).trans e)) ↔
      IsKHypomorphicUpToCompl h k H H' := by
  let e' : V(H') ≃ β := (Set.equivOfEq hV.symm).trans e
  let φ : H.Iso (H.transportToUniv e) := H.transportToUnivIso e
  let φ' : H'.Iso (H'.transportToUniv e') := H'.transportToUnivIso e'
  have hφ_apply : ∀ x : V(H), (φ.toEquiv x : β) = e x := fun _ ↦ rfl
  have hφ'_apply : ∀ x : V(H'), (φ'.toEquiv x : β) = e (Set.equivOfEq hV.symm x) := fun _ ↦ rfl
  have hmap_eq : ∀ X : Set α, Hypergraph.mapSet φ.toEquiv X = Hypergraph.mapSet φ'.toEquiv X :=
    fun X ↦ Set.ext fun b ↦ by
      simp only [Hypergraph.mem_mapSet_iff, hφ_apply, hφ'_apply]
      exact ⟨fun ⟨x, hxX, hb⟩ ↦ ⟨Set.equivOfEq hV x, hxX, by simpa using hb⟩,
        fun ⟨x, hxX, hb⟩ ↦ ⟨Set.equivOfEq hV.symm x, hxX, hb⟩⟩
  refine ⟨fun htrans ↦ ⟨hV, fun K hK ↦ ?_⟩, fun hhyp ↦ ⟨rfl, fun L hL ↦ ?_⟩⟩
  · have hKb : Hypergraph.mapSet φ.toEquiv K ∈ kSubsetsOn V(H.transportToUniv e) k :=
      (mapSet_mem_kSubsetsOn_iff φ.toEquiv hK.1).mpr hK
    have h1 : IsIso (H.induce K) ((H.transportToUniv e).induce (Hypergraph.mapSet φ.toEquiv K)) :=
      ⟨isoInduce φ hK.1⟩
    have h2 : IsIso (H'.induce K)
        ((H'.transportToUniv e').induce (Hypergraph.mapSet φ.toEquiv K)) := by
      rw [hmap_eq K]; exact ⟨isoInduce φ' (hV ▸ hK.1)⟩
    rcases htrans.2 (Hypergraph.mapSet φ.toEquiv K) hKb with hiso | hiso
    · exact Or.inl ((h1.trans hiso).trans h2.symm)
    · exact Or.inr ((h1.trans hiso).trans (h2.ucompl h).symm)
  · let K := Hypergraph.mapSet φ.toEquiv.symm L
    have hK : K ∈ kSubsetsOn V(H) k := (mapSet_mem_kSubsetsOn_iff φ.toEquiv.symm hL.1).mpr hL
    have hKL : Hypergraph.mapSet φ.toEquiv K = L := Hypergraph.mapSet_mapSet_symm φ.toEquiv hL.1
    have h1 : IsIso (H.induce K) ((H.transportToUniv e).induce L) := hKL ▸ ⟨isoInduce φ hK.1⟩
    have h2 : IsIso (H'.induce K) ((H'.transportToUniv e').induce L) := by
      rw [← hKL, hmap_eq K]; exact ⟨isoInduce φ' (hV ▸ hK.1)⟩
    rcases hhyp.2 K hK with hiso | hiso
    · exact Or.inl ((h1.symm.trans hiso).trans h2)
    · exact Or.inr ((h1.symm.trans hiso).trans (h2.ucompl h))

/-- An `h`-uniform hypergraph `H` is *`k`-reconstructible up to complementation* if every
`h`-uniform hypergraph `H'` on the same vertex set that is `k`-hypomorphic to `H` up to
complementation is isomorphic to `H` up to complementation. -/
def IsKReconstructibleUpToCompl (h k : ℕ) (H : Hypergraph α) : Prop :=
  ∀ H' : Hypergraph α, H'.IsUniform h → IsKHypomorphicUpToCompl h k H H' →
    IsIsoUpToCompl h H H'

/-- Definitional unfolding of `IsKReconstructibleUpToCompl`. -/
lemma isKReconstructibleUpToCompl_def (h k : ℕ) (H : Hypergraph α) :
    IsKReconstructibleUpToCompl h k H ↔
      ∀ H' : Hypergraph α, H'.IsUniform h → IsKHypomorphicUpToCompl h k H H' →
        IsIsoUpToCompl h H H' := Iff.rfl

/-- Characterization of `IsKReconstructibleUpToCompl`. -/
@[simp, grind =]
theorem isKReconstructibleUpToCompl_iff {h k : ℕ} {H : Hypergraph α} :
    IsKReconstructibleUpToCompl h k H ↔
      ∀ H' : Hypergraph α, H'.IsUniform h → IsKHypomorphicUpToCompl h k H H' →
        IsIsoUpToCompl h H H' := Iff.rfl

/-- If every `h`-uniform `H'` that is `k`-hypomorphic to `H` up to complementation is in fact equal
to `H` up to complementation, then `H` is `k`-reconstructible up to complementation. -/
theorem IsKReconstructibleUpToCompl.of_forall_isEqUpToCompl {h k : ℕ} {H : Hypergraph α}
    (hall : ∀ H' : Hypergraph α, H'.IsUniform h → IsKHypomorphicUpToCompl h k H H' →
      IsEqUpToCompl h H H') :
    IsKReconstructibleUpToCompl h k H :=
  fun H' hH' hhyp ↦ (hall H' hH' hhyp).isIsoUpToCompl

end RelationsUpToCompl

/-! ### Simple-graph (`h = 2`) bridge -/

section SimpleGraphBridge

variable {U V : Type*}

private lemma mapSet_univ_pair {G : Hypergraph U} {H : Hypergraph V}
    (f : V(G) ≃ V(H)) {u v : U} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    Hypergraph.mapSet f ({u, v} : Set U) = {(f ⟨u, hu⟩).1, (f ⟨v, hv⟩).1} := by
  ext w
  simp only [Hypergraph.mem_mapSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> simp,
    by rintro (rfl | rfl)
       · exact ⟨⟨u, hu⟩, Or.inl rfl, rfl⟩
       · exact ⟨⟨v, hv⟩, Or.inr rfl, rfl⟩⟩

/-- For any simple graph `G : SimpleGraph V`, the `2`-uniform complement of `G.toHypergraph`
coincides with `Gᶜ.toHypergraph`. -/
@[simp]
theorem ucompl_two_toHypergraph (G : SimpleGraph V) :
    ucompl 2 G.toHypergraph = Gᶜ.toHypergraph := by
  ext e
  · rfl
  · simp only [mem_ucompl_edgeSet_iff, mem_kSubsetsOn, SimpleGraph.toHypergraph_vertexSet,
      Set.subset_univ, true_and, SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      SimpleGraph.compl_adj]
    refine ⟨fun ⟨⟨_, hec⟩, hnot⟩ ↦ ?_, fun ⟨u, v, ⟨huv, hnadj⟩, he⟩ ↦ he ▸
      ⟨⟨(Set.finite_singleton v).insert u, Set.ncard_pair huv⟩, fun ⟨a, b, hab, hEq⟩ ↦
        hnadj (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mp ⟨a, b, hab, hEq⟩)⟩⟩
    obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hec
    exact ⟨u, v, ⟨huv, fun hadj ↦ hnot ⟨u, v, hadj, rfl⟩⟩, rfl⟩

/-- A graph isomorphism `G ≃g G'` induces a hypergraph isomorphism between `G.toHypergraph` and
`G'.toHypergraph`. -/
def graphIsoToHypergraphIso {G : SimpleGraph U} {G' : SimpleGraph V} (φ : G ≃g G') :
    G.toHypergraph.Iso G'.toHypergraph where
  toEquiv :=
    { toFun := fun u ↦ ⟨φ u.1, by simp⟩
      invFun := fun v ↦ ⟨φ.symm v.1, by simp⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  map_edgeSet' := Set.ext fun e' ↦ by
    simp only [Set.mem_image, SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      exact ⟨φ u, φ v, φ.map_adj_iff.mpr huv,
        mapSet_univ_pair _ (by simp) (by simp)⟩
    · rintro ⟨u', v', hu'v', rfl⟩
      refine ⟨{φ.symm u', φ.symm v'}, ⟨φ.symm u', φ.symm v',
        φ.symm.map_adj_iff.mpr hu'v', rfl⟩, ?_⟩
      rw [mapSet_univ_pair _ (by simp) (by simp)]
      change {φ (φ.symm u'), φ (φ.symm v')} = {u', v'}
      rw [φ.apply_symm_apply, φ.apply_symm_apply]

/-- A hypergraph isomorphism between `G.toHypergraph` and `G'.toHypergraph` induces a graph
isomorphism `G ≃g G'`. -/
def hypergraphIsoToGraphIso {G : SimpleGraph U} {G' : SimpleGraph V}
    (ψ : G.toHypergraph.Iso G'.toHypergraph) : G ≃g G' where
  toFun u := (ψ.toEquiv ⟨u, by simp⟩).1
  invFun v := (ψ.toEquiv.symm ⟨v, by simp⟩).1
  left_inv u := congrArg Subtype.val (ψ.toEquiv.symm_apply_apply ⟨u, by simp⟩)
  right_inv v := congrArg Subtype.val (ψ.toEquiv.apply_symm_apply ⟨v, by simp⟩)
  map_rel_iff' := by
    intro u v
    have hu : u ∈ V(G.toHypergraph) := by simp
    have hv : v ∈ V(G.toHypergraph) := by simp
    change G'.Adj (ψ.toEquiv ⟨u, hu⟩).1 (ψ.toEquiv ⟨v, hv⟩).1 ↔ G.Adj u v
    rw [← SimpleGraph.pair_mem_toHypergraph_edgeSet_iff (G := G'),
      ← SimpleGraph.pair_mem_toHypergraph_edgeSet_iff (G := G),
      ← mapSet_univ_pair ψ.toEquiv hu hv]
    exact ψ.mapSet_mem_edgeSet_iff (by intro _ _; simp)

/-- Two simple graphs are isomorphic if and only if their associated `2`-uniform hypergraphs are
isomorphic. -/
theorem isIso_toHypergraph_iff {G : SimpleGraph U} {G' : SimpleGraph V} :
    IsIso G.toHypergraph G'.toHypergraph ↔ Nonempty (G ≃g G') :=
  ⟨fun ⟨ψ⟩ ↦ ⟨hypergraphIsoToGraphIso ψ⟩, fun ⟨φ⟩ ↦ ⟨graphIsoToHypergraphIso φ⟩⟩

/-- Two simple graphs are isomorphic up to complementation (`Nonempty (G ≃g G')` or
`Nonempty (G ≃g G'ᶜ)`) if and only if their associated `2`-uniform hypergraphs satisfy
`IsIsoUpToCompl 2`. -/
theorem isIsoUpToCompl_two_toHypergraph_iff {G : SimpleGraph U} {G' : SimpleGraph V} :
    IsIsoUpToCompl 2 G.toHypergraph G'.toHypergraph ↔
      Nonempty (G ≃g G') ∨ Nonempty (G ≃g G'ᶜ) := by
  rw [isIsoUpToCompl_iff, ucompl_two_toHypergraph, isIso_toHypergraph_iff, isIso_toHypergraph_iff]

end SimpleGraphBridge

end Papers.arxiv_1501_05181
