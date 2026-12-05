module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan and Hayk H. Tepanyan,
"Interval edge-colorings of composition of graphs",
arXiv:1508.00158v1, https://arxiv.org/abs/1508.00158v1.
Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteBipartite
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Interval Edge Colorings of Finite Trees with Continuous Upper Spectral Edge

Formalization of Theorem 12 of Petrosyan and Tepanyan, *"Interval edge-colorings of composition of
graphs"* (`arXiv:1508.00158v1`). Every nontrivial finite tree `T` admits a normalized (`1`-based)
interval `t`-coloring `α` with `0 < t` whose global upper spectral edge
`α.upperSpectralEdge Finset.univ` is a continuous sequence, established by leaf-peeling induction
along the strengthened invariant `Set.range α.maxIncidentColor = Set.Icc 1 t`.

When a pendant leaf `u` of degree `1` with unique neighbor `w` is removed from `T`, the induced
subtree `T'` on `{u}ᶜ` remains a nontrivial finite tree once `Fintype.card V ≥ 3`. Given a
normalized interval `t'`-coloring `α'` of `T'` satisfying
`Set.range α'.maxIncidentColor = Set.Icc 1 t'`:
- if `2 ≤ α'.minIncidentColor w'`, coloring the pendant edge `{u, w}` with
  `α'.minIncidentColor w' - 1` keeps every maximum incident color on `{u}ᶜ` unchanged and sets
  `α.maxIncidentColor u = α'.minIncidentColor w' - 1 ∈ Set.Icc 1 t'`, preserving span `t'`;
- if `α'.minIncidentColor w' = 1`, shifting `α'` on `T'` by `+ 1` and assigning color `1` to
  `{u, w}` shifts every maximum incident color on `{u}ᶜ` to `Set.Icc 2 (t' + 1)` while setting
  `α.maxIncidentColor u = 1`, realizing `Set.Icc 1 (t' + 1)` at span `t' + 1`.

## Main declarations (in `Papers.arxiv_1508_00158`)

- `IsTree.exists_isNormalizedIntervalEdgeColoring_upperSpectralEdge_Icc`:
  every nontrivial finite tree `T` admits `t > 0` and a normalized interval `t`-coloring `α` with
  `Set.range α.maxIncidentColor = Set.Icc 1 t` and continuous `α.upperSpectralEdge Finset.univ`.
- `IsTree.exists_isNormalizedIntervalEdgeColoring_continuous_use`,
  `IsTree.exists_isIntervalEdgeColoring_continuous_use`: normalized and general interval edge
  colorings of nontrivial finite trees with continuous upper spectral edge.
- `IsTree.isIntervalColorable`: every nontrivial finite tree is interval colorable.
- `isTree_bot_fin_one`, `not_isIntervalColorable_tree_fin_one`: single-vertex tree (`K₁`)
  boundary counterexample showing `[Nontrivial V]` is required.
- `exists_isNormalizedIntervalEdgeColoring_continuous_use_starGraph_fin_four`,
  `minIntervalColors_starGraph_fin_four`: concrete benchmark witnesses on `K_{1,3}`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:1508.00158v1`), Section 4, Theorem 12 (`Article.tex:707–791`).

## Formalization notes

The statement of Theorem 12 omits `|V(T)| ≥ 2`, although the first line of its proof
(`Article.tex:715`) explicitly specifies `|V(T)| = n` with `n ≥ 2`. A single-vertex tree `K₁`
(`⊥ : SimpleGraph (Fin 1)`) has empty edge set and therefore admits no interval `t`-coloring with
`0 < t`; accordingly, the tree-coloring theorems carry `[Nontrivial V]`, and `isTree_bot_fin_one`
together with `not_isIntervalColorable_tree_fin_one` certifies the sharpness of this hypothesis.
-/

public section

namespace Papers.arxiv_1508_00158

open SimpleGraph

/-! ### Spectral continuity and leaf-extension helpers -/

section Helpers

private lemma not_isIsolated_of_connected {W : Type*} [Nontrivial W] {G : SimpleGraph W}
    (hconn : G.Connected) (v : W) : ¬ G.IsIsolated v := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv.symm
  exact fun hiso ↦ hiso p.snd (p.adj_snd hnil)

private lemma minIncidentColor_singleton {W : Type*} {G : SimpleGraph W}
    {C : G.EdgeLabeling ℕ} {v : W} {c : ℕ} (hinc : C.incidentColorSet v = {c}) :
    C.minIncidentColor v = c := by
  rw [EdgeLabeling.minIncidentColor_def, hinc]
  exact le_antisymm (Nat.sInf_le rfl) (le_csInf ⟨c, rfl⟩ fun _ hx ↦ le_of_eq hx.symm)

private lemma maxIncidentColor_singleton {W : Type*} {G : SimpleGraph W}
    {C : G.EdgeLabeling ℕ} {v : W} {c : ℕ} (hinc : C.incidentColorSet v = {c}) :
    C.maxIncidentColor v = c := by
  rw [EdgeLabeling.maxIncidentColor_def, hinc, csSup_singleton]

private lemma maxIncidentColor_eq_of_Icc {W : Type*} {G : SimpleGraph W}
    {C : G.EdgeLabeling ℕ} {v : W} {a b : ℕ} (hle : a ≤ b)
    (hinc : C.incidentColorSet v = Set.Icc a b) : C.maxIncidentColor v = b := by
  rw [EdgeLabeling.maxIncidentColor_def, hinc]
  exact le_antisymm (csSup_le ⟨b, hle, le_rfl⟩ fun _ hx ↦ hx.2)
    (le_csSup (Set.finite_Icc a b).bddAbove ⟨hle, le_rfl⟩)

private lemma isContinuousSeq_upperSpectralEdge_of_range_eq_Icc {W : Type*} [Fintype W]
    [Nontrivial W] {G : SimpleGraph W} {α : G.EdgeLabeling ℕ} {t : ℕ}
    (hrange : Set.range α.maxIncidentColor = Set.Icc 1 t) :
    (α.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  set L := α.upperSpectralEdge Finset.univ
  have hlen : 0 < L.length := by
    rw [EdgeLabeling.length_upperSpectralEdge, Finset.card_univ]
    exact Nat.one_pos.trans Fintype.one_lt_card
  have hne : L ≠ [] := List.ne_nil_of_length_pos hlen
  refine List.isContinuousSeq_iff.mpr ⟨hne, α.pairwise_le_upperSpectralEdge Finset.univ, ?_⟩
  intro x hxmin hxmax
  obtain ⟨v_min, _, hv_min⟩ :=
    EdgeLabeling.mem_upperSpectralEdge_iff.mp (List.seqMin_mem hne)
  obtain ⟨v_max, _, hv_max⟩ :=
    EdgeLabeling.mem_upperSpectralEdge_iff.mp (List.seqMax_mem hne)
  have hmin_mem : L.seqMin ∈ Set.Icc 1 t := hrange ▸ ⟨v_min, hv_min⟩
  have hmax_mem : L.seqMax ∈ Set.Icc 1 t := hrange ▸ ⟨v_max, hv_max⟩
  have hx_mem : x ∈ Set.range α.maxIncidentColor := by
    rw [hrange, Set.mem_Icc]
    exact ⟨hmin_mem.1.trans hxmin, hxmax.trans hmax_mem.2⟩
  obtain ⟨v, hv⟩ := hx_mem
  exact EdgeLabeling.mem_upperSpectralEdge_iff.mpr ⟨v, Finset.mem_univ v, hv⟩

/-- Extend an edge labeling `β` on `G.induce {u}ᶜ` across a leaf `u` by assigning color `c₀` to
every edge incident with `u`. -/
private def extendLeafLabeling {W : Type*} [DecidableEq W] {G : SimpleGraph W} (u : W)
    (β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ) (c₀ : ℕ) : G.EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun a b hab ↦
      if ha : a = u then c₀
      else if hb : b = u then c₀
      else β.get ⟨a, ha⟩ ⟨b, hb⟩ hab)
    (by
      intro a b hab
      by_cases ha : a = u <;> by_cases hb : b = u
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp only [ha, hb, ↓reduceDIte]
        exact EdgeLabeling.get_comm _ _ _)

private lemma extendLeafLabeling_get_left {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (u b : W) (β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ) (c₀ : ℕ) (hab : G.Adj u b) :
    (extendLeafLabeling u β c₀).get u b hab = c₀ := by
  simp [extendLeafLabeling, EdgeLabeling.get_mk]

private lemma extendLeafLabeling_get_right {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (a u : W) (β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ) (c₀ : ℕ) (hab : G.Adj a u) :
    (extendLeafLabeling u β c₀).get a u hab = c₀ := by
  by_cases ha : a = u
  · exact (G.ne_of_adj hab ha).elim
  · simp [extendLeafLabeling, EdgeLabeling.get_mk, ha]

private lemma extendLeafLabeling_get_ne {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {a b u : W} (ha : a ≠ u) (hb : b ≠ u)
    (β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ) (c₀ : ℕ) (hab : G.Adj a b) :
    (extendLeafLabeling u β c₀).get a b hab = β.get ⟨a, ha⟩ ⟨b, hb⟩ hab := by
  simp [extendLeafLabeling, EdgeLabeling.get_mk, ha, hb]

private lemma incidentColorSet_extendLeafLabeling_leaf {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {u w : W} (hadj_uw : G.Adj u w)
    (β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ) (c₀ : ℕ) :
    (extendLeafLabeling u β c₀).incidentColorSet u = {c₀} := by
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hc ↦ ⟨w, hadj_uw, hc ▸ extendLeafLabeling_get_left u w β c₀ hadj_uw⟩⟩
  rintro ⟨y, huy, rfl⟩
  exact (extendLeafLabeling_get_left u y β c₀ huy).symm.symm

private lemma incidentColorSet_extendLeafLabeling_neighbor {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {u w : W} (hadj_uw : G.Adj u w)
    (β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ) (c₀ : ℕ) :
    (extendLeafLabeling u β c₀).incidentColorSet w =
      insert c₀ (β.incidentColorSet ⟨w, hadj_uw.ne.symm⟩) := by
  set w' : ({u}ᶜ : Set W) := ⟨w, hadj_uw.ne.symm⟩
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨y, hwy, rfl⟩
    by_cases hy : y = u
    · subst hy
      exact Or.inl (extendLeafLabeling_get_right w y β c₀ hwy)
    · refine Or.inr ⟨⟨y, hy⟩, hwy, ?_⟩
      exact (extendLeafLabeling_get_ne hadj_uw.ne.symm hy β c₀ hwy).symm
  · rintro (hc | ⟨⟨y, hy⟩, hwy, rfl⟩)
    · exact ⟨u, hadj_uw.symm, (extendLeafLabeling_get_right w u β c₀ hadj_uw.symm).trans hc.symm⟩
    · exact ⟨y, hwy, extendLeafLabeling_get_ne hadj_uw.ne.symm hy β c₀ hwy⟩

private lemma incidentColorSet_extendLeafLabeling_other {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {u w v : W} (huniq : ∀ y : W, G.Adj u y → y = w)
    (hvu : v ≠ u) (hvw : v ≠ w)
    (β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ) (c₀ : ℕ) :
    (extendLeafLabeling u β c₀).incidentColorSet v = β.incidentColorSet ⟨v, hvu⟩ := by
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff]
  constructor
  · rintro ⟨y, hvy, rfl⟩
    have hy : y ≠ u := fun hyu ↦ hvw (huniq v (hyu ▸ hvy).symm)
    exact ⟨⟨y, hy⟩, hvy, (extendLeafLabeling_get_ne hvu hy β c₀ hvy).symm⟩
  · rintro ⟨⟨y, hy⟩, hvy, rfl⟩
    exact ⟨y, hvy, extendLeafLabeling_get_ne hvu hy β c₀ hvy⟩

/-- Key leaf-attachment step: if `u` is a leaf of `G` with unique neighbor `w`, and `β` is an
interval `t'`-coloring of `G' := G.induce {u}ᶜ` (`[Nontrivial {u}ᶜ]`, `G'.Connected`), then
attaching `{u, w}` with color `c₀` satisfying `c₀ + 1 = β.minIncidentColor w'` yields a proper
edge coloring `α` of `G` with order-connected vertex spectra,
`Set.range α = insert c₀ (Set.range β)`, and
`Set.range α.maxIncidentColor = insert c₀ (Set.range β.maxIncidentColor)`. -/
private theorem extendLeafLabeling_properties {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u w : W} (hadj_uw : G.Adj u w) (huniq : ∀ y : W, G.Adj u y → y = w)
    (hconn' : (G.induce ({u}ᶜ : Set W)).Connected) [Nontrivial ({u}ᶜ : Set W)]
    {t' c₀ : ℕ} {β : (G.induce ({u}ᶜ : Set W)).EdgeLabeling ℕ}
    (hβ : (G.induce ({u}ᶜ : Set W)).IsIntervalEdgeColoring t' β)
    (hc₀ : c₀ + 1 = β.minIncidentColor ⟨w, hadj_uw.ne.symm⟩) :
    (G.IsProperEdgeColoring (extendLeafLabeling u β c₀) ∧
      (∀ v : W, Set.OrdConnected ((extendLeafLabeling u β c₀).incidentColorSet v)) ∧
      Set.range (extendLeafLabeling u β c₀) = insert c₀ (Set.range β) ∧
      Set.range (extendLeafLabeling u β c₀).maxIncidentColor =
        insert c₀ (Set.range β.maxIncidentColor)) := by
  let w' : ({u}ᶜ : Set W) := ⟨w, hadj_uw.ne.symm⟩
  have hw'_not_iso : ¬ (G.induce ({u}ᶜ : Set W)).IsIsolated w' :=
    not_isIsolated_of_connected hconn' w'
  have hβ_w_Icc : β.incidentColorSet w' = Set.Icc (c₀ + 1) (β.maxIncidentColor w') := by
    rw [hc₀]
    exact hβ.incidentColorSet_eq_Icc hw'_not_iso
  have hle_w : c₀ + 1 ≤ β.maxIncidentColor w' := by
    rw [hc₀]
    exact β.minIncidentColor_le_maxIncidentColor (hβ.finite_incidentColorSet w')
  have hα_w_Icc :
      (extendLeafLabeling u β c₀).incidentColorSet w = Set.Icc c₀ (β.maxIncidentColor w') := by
    rw [incidentColorSet_extendLeafLabeling_neighbor hadj_uw β c₀, hβ_w_Icc]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_Icc]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v x₁ x₂ h₁ h₂ hcol₀
    have hcol :
        (extendLeafLabeling u β c₀).get v x₁ h₁ = (extendLeafLabeling u β c₀).get v x₂ h₂ :=
      ((extendLeafLabeling u β c₀).get_eq v x₁ h₁).trans
        (hcol₀.trans ((extendLeafLabeling u β c₀).get_eq v x₂ h₂).symm)
    by_cases hv : v = u
    · subst hv
      exact (huniq x₁ h₁).trans (huniq x₂ h₂).symm
    · by_cases hx₁ : x₁ = u <;> by_cases hx₂ : x₂ = u
      · exact hx₁.trans hx₂.symm
      · exfalso
        subst hx₁
        have hvw : v = w := huniq v h₁.symm
        subst hvw
        rw [extendLeafLabeling_get_right v x₁ β c₀ h₁,
          extendLeafLabeling_get_ne hv hx₂ β c₀ h₂] at hcol
        have hadj' : (G.induce ({x₁}ᶜ : Set W)).Adj w' ⟨x₂, hx₂⟩ := h₂
        have hget_eq : β.get ⟨v, hv⟩ ⟨x₂, hx₂⟩ h₂ = β.get w' ⟨x₂, hx₂⟩ hadj' := rfl
        have hmin_le : β.minIncidentColor w' ≤ β.get w' ⟨x₂, hx₂⟩ hadj' :=
          β.minIncidentColor_le_of_adj hadj'
        have hc₀' : c₀ + 1 = β.minIncidentColor w' := hc₀
        rw [hget_eq] at hcol
        omega
      · exfalso
        subst hx₂
        have hvw : v = w := huniq v h₂.symm
        subst hvw
        rw [extendLeafLabeling_get_ne hv hx₁ β c₀ h₁,
          extendLeafLabeling_get_right v x₂ β c₀ h₂] at hcol
        have hadj' : (G.induce ({x₂}ᶜ : Set W)).Adj w' ⟨x₁, hx₁⟩ := h₁
        have hget_eq : β.get ⟨v, hv⟩ ⟨x₁, hx₁⟩ h₁ = β.get w' ⟨x₁, hx₁⟩ hadj' := rfl
        have hmin_le : β.minIncidentColor w' ≤ β.get w' ⟨x₁, hx₁⟩ hadj' :=
          β.minIncidentColor_le_of_adj hadj'
        have hc₀' : c₀ + 1 = β.minIncidentColor w' := hc₀
        rw [hget_eq] at hcol
        omega
      · rw [extendLeafLabeling_get_ne hv hx₁ β c₀ h₁,
          extendLeafLabeling_get_ne hv hx₂ β c₀ h₂] at hcol
        have hcol' : β ⟨s(⟨v, hv⟩, ⟨x₁, hx₁⟩), h₁⟩ = β ⟨s(⟨v, hv⟩, ⟨x₂, hx₂⟩), h₂⟩ :=
          (β.get_eq ⟨v, hv⟩ ⟨x₁, hx₁⟩ h₁).symm.trans
            (hcol.trans (β.get_eq ⟨v, hv⟩ ⟨x₂, hx₂⟩ h₂))
        exact congrArg Subtype.val
          (isProperEdgeColoring_iff_forall_adj.mp hβ.isProperEdgeColoring
            ⟨v, hv⟩ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h₁ h₂ hcol')
  · intro v
    by_cases hvu : v = u
    · subst hvu
      rw [incidentColorSet_extendLeafLabeling_leaf hadj_uw β c₀]
      exact Set.ordConnected_singleton
    · by_cases hvw : v = w
      · subst hvw
        rw [hα_w_Icc]
        exact Set.ordConnected_Icc
      · rw [incidentColorSet_extendLeafLabeling_other huniq hvu hvw β c₀]
        exact hβ.ordConnected_incidentColorSet ⟨v, hvu⟩
  · ext c
    simp only [Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := he
      have hget : extendLeafLabeling u β c₀ ⟨s(a, b), he⟩ =
          (extendLeafLabeling u β c₀).get a b hadj :=
        ((extendLeafLabeling u β c₀).get_eq a b hadj).symm
      rw [hget]
      by_cases ha : a = u
      · subst ha
        exact Or.inl (extendLeafLabeling_get_left a b β c₀ hadj)
      · by_cases hb : b = u
        · subst hb
          exact Or.inl (extendLeafLabeling_get_right a b β c₀ hadj)
        · refine Or.inr ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj⟩, ?_⟩
          exact (β.get_eq ⟨a, ha⟩ ⟨b, hb⟩ hadj).symm.trans
            (extendLeafLabeling_get_ne ha hb β c₀ hadj).symm
    · rintro (hc | ⟨⟨e', he'⟩, rfl⟩)
      · refine ⟨⟨s(u, w), G.mem_edgeSet.mpr hadj_uw⟩, ?_⟩
        exact ((extendLeafLabeling u β c₀).get_eq u w hadj_uw).symm.trans
          ((extendLeafLabeling_get_left u w β c₀ hadj_uw).trans hc.symm)
      · induction e' using Sym2.ind with | _ a' b' =>
        have hadj' : G.Adj a'.1 b'.1 := he'
        refine ⟨⟨s(a'.1, b'.1), G.mem_edgeSet.mpr hadj'⟩, ?_⟩
        exact ((extendLeafLabeling u β c₀).get_eq a'.1 b'.1 hadj').symm.trans
          ((extendLeafLabeling_get_ne a'.2 b'.2 β c₀ hadj').trans
            (β.get_eq a' b' he'))
  · have hmax_u : (extendLeafLabeling u β c₀).maxIncidentColor u = c₀ :=
      maxIncidentColor_singleton (incidentColorSet_extendLeafLabeling_leaf hadj_uw β c₀)
    have hmax_s : ∀ x : ({u}ᶜ : Set W),
        (extendLeafLabeling u β c₀).maxIncidentColor x.1 = β.maxIncidentColor x := by
      rintro ⟨v, hvu⟩
      by_cases hvw : v = w
      · subst hvw
        have hw_eq : (⟨v, hvu⟩ : ({u}ᶜ : Set W)) = w' := Subtype.ext rfl
        rw [hw_eq]
        exact maxIncidentColor_eq_of_Icc (by omega) hα_w_Icc
      · rw [EdgeLabeling.maxIncidentColor_def, EdgeLabeling.maxIncidentColor_def,
          incidentColorSet_extendLeafLabeling_other huniq hvu hvw β c₀]
    ext c
    simp only [Set.mem_insert_iff]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hvu : v = u
      · subst hvu
        exact Or.inl hmax_u
      · exact Or.inr ⟨⟨v, hvu⟩, (hmax_s ⟨v, hvu⟩).symm⟩
    · rintro (hc | ⟨x, rfl⟩)
      · exact ⟨u, hmax_u.trans hc.symm⟩
      · exact ⟨x.1, hmax_s x⟩

/-- Base case on `2` vertices: any connected simple graph on a `2`-element type admits a normalized
`1`-based interval `1`-coloring `α` with `Set.range α.maxIncidentColor = Set.Icc 1 1`. -/
private theorem exists_normalized_one_of_card_eq_two {W : Type*} [Fintype W]
    (hcard : Fintype.card W = 2) {G : SimpleGraph W} (hconn : G.Connected) :
    ∃ α : G.EdgeLabeling ℕ,
      G.IsNormalizedIntervalEdgeColoring 1 α ∧
      Set.range α.maxIncidentColor = Set.Icc 1 1 := by
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let e : W ≃ Fin 2 := Fintype.equivOfCardEq (by simp [hcard])
  let α : G.EdgeLabeling ℕ := EdgeLabeling.mk (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  have hinc : ∀ v : W, α.incidentColorSet v = {1} := by
    intro v
    obtain ⟨u, huv, _⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
      (α.minIncidentColor_mem_of_not_isIsolated (not_isIsolated_of_connected hconn v))
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hc ↦ ⟨u, huv, ?_⟩⟩
    · rintro ⟨y, hvy, rfl⟩
      simp [α, EdgeLabeling.get_mk]
    · simp [α, EdgeLabeling.get_mk, hc]
  refine ⟨α, ⟨?_, ?_, fun v ↦ ?_⟩, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ _
    have hne₁ : e v ≠ e w₁ := fun h ↦ G.ne_of_adj h₁ (e.injective h)
    have hne₂ : e v ≠ e w₂ := fun h ↦ G.ne_of_adj h₂ (e.injective h)
    apply e.injective
    have hv := (e v).isLt
    have hw₁ := (e w₁).isLt
    have hw₂ := (e w₂).isLt
    ext
    omega
  · obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨u₀, hu₀⟩ : ∃ u₀, G.Adj v₀ u₀ := by
      by_contra! h
      exact not_isIsolated_of_connected hconn v₀ h
    ext c
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      induction x using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := hx
      have hget : α ⟨s(a, b), hx⟩ = 1 :=
        (α.get_eq a b hadj).symm.trans (EdgeLabeling.get_mk _ _ a b hadj)
      rw [hget]
      exact ⟨le_rfl, by omega⟩
    · intro hc
      have hc1 : c = 1 := by omega
      refine ⟨⟨s(v₀, u₀), G.mem_edgeSet.mpr hu₀⟩, ?_⟩
      exact (α.get_eq v₀ u₀ hu₀).symm.trans ((EdgeLabeling.get_mk _ _ v₀ u₀ hu₀).trans hc1.symm)
  · rw [hinc v]
    exact Set.ordConnected_singleton
  · obtain ⟨v₀⟩ := hconn.nonempty
    ext c
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨v, rfl⟩
      rw [maxIncidentColor_singleton (hinc v)]
      exact ⟨le_rfl, le_rfl⟩
    · intro hc
      have hc1 : c = 1 := by omega
      exact ⟨v₀, (maxIncidentColor_singleton (hinc v₀)).trans hc1.symm⟩

private theorem tree_upperSpectralEdge_Icc_aux.{u} :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [Nontrivial W] {T : SimpleGraph W},
      Fintype.card W = n → T.IsTree →
        ∃ (t : ℕ) (α : T.EdgeLabeling ℕ),
          0 < t ∧
          T.IsNormalizedIntervalEdgeColoring t α ∧
          Set.range α.maxIncidentColor = Set.Icc 1 t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ T hcard hT
    classical
    have hn_ge_two : 2 ≤ n := by
      have h1 : 1 < Fintype.card W := Fintype.one_lt_card
      omega
    rcases eq_or_lt_of_le hn_ge_two with hn2 | hn_gt_two
    · obtain ⟨α, hα, hrange⟩ := exists_normalized_one_of_card_eq_two (hcard.trans hn2.symm)
        hT.connected
      exact ⟨1, α, Nat.one_pos, hα, hrange⟩
    · obtain ⟨u, hu⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hadj_uw, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
      set s : Set W := {u}ᶜ
      set T' : SimpleGraph s := T.induce s
      have hcard_s : Fintype.card s = n - 1 := by
        have heq : Fintype.card s = (Finset.univ.erase u).card :=
          Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp [s])
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      have hnt_s : Nontrivial s :=
        Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce s⟩
      obtain ⟨t', α', ht', hα', hrange'⟩ := ih (n - 1) (by omega) hcard_s hT'
      set w' : s := ⟨w, hadj_uw.ne.symm⟩
      have hw'_not_iso : ¬ T'.IsIsolated w' := not_isIsolated_of_connected hT'.connected w'
      have hmin_ge_one : 1 ≤ α'.minIncidentColor w' := hα'.one_le_minIncidentColor hw'_not_iso
      have hmin_le_t' : α'.minIncidentColor w' ≤ t' :=
        (α'.minIncidentColor_le_maxIncidentColor
          (hα'.isIntervalEdgeColoring.finite_incidentColorSet w')).trans
          (hα'.maxIncidentColor_le w')
      by_cases hm2 : 2 ≤ α'.minIncidentColor w'
      · let c₀ : ℕ := α'.minIncidentColor w' - 1
        have hc₀_eq : c₀ + 1 = α'.minIncidentColor ⟨w, hadj_uw.ne.symm⟩ := by
          have hw_eq : (⟨w, hadj_uw.ne.symm⟩ : s) = w' := Subtype.ext rfl
          rw [hw_eq]
          omega
        obtain ⟨hprop, hord, hrange_edge, hrange_max⟩ :=
          extendLeafLabeling_properties hadj_uw huniq hT'.connected
            hα'.isIntervalEdgeColoring hc₀_eq
        refine ⟨t', extendLeafLabeling u α' c₀, ht', ⟨hprop, ?_, hord⟩, ?_⟩
        · rw [hrange_edge, hα'.2.1]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_Ico]
          omega
        · rw [hrange_max, hrange']
          ext x
          simp only [Set.mem_insert_iff, Set.mem_Icc]
          omega
      · have hm1 : α'.minIncidentColor w' = 1 := by omega
        let β : T'.EdgeLabeling ℕ := α'.compRight (· + 1)
        have hβ_int : T'.IsIntervalEdgeColoring t' β := hα'.isIntervalEdgeColoring.compRight_add 1
        have hβ_min_w : 1 + 1 = β.minIncidentColor ⟨w, hadj_uw.ne.symm⟩ := by
          have hw_eq : (⟨w, hadj_uw.ne.symm⟩ : s) = w' := Subtype.ext rfl
          rw [hw_eq, α'.minIncidentColor_compRight_add 1 hw'_not_iso, hm1]
        have hβ_range_edge : Set.range β = Set.Ico 2 (2 + t') := by
          ext y
          constructor
          · rintro ⟨e, rfl⟩
            have hget : β e = α' e + 1 := α'.compRight_apply (· + 1) e
            rw [hget]
            have he : α' e ∈ Set.Icc 1 t' := hα'.range_eq_Icc ▸ Set.mem_range_self e
            rw [Set.mem_Icc] at he
            rw [Set.mem_Ico]
            omega
          · intro hy
            rw [Set.mem_Ico] at hy
            have hmem : y - 1 ∈ Set.range α' := by
              rw [hα'.range_eq_Icc, Set.mem_Icc]
              omega
            obtain ⟨e, he⟩ := hmem
            refine ⟨e, ?_⟩
            have hget : β e = α' e + 1 := α'.compRight_apply (· + 1) e
            rw [hget, he]
            omega
        have hβ_range_max : Set.range β.maxIncidentColor = Set.Icc 2 (t' + 1) := by
          ext y
          constructor
          · rintro ⟨x, rfl⟩
            have hx_iso : ¬ T'.IsIsolated x := not_isIsolated_of_connected hT'.connected x
            rw [α'.maxIncidentColor_compRight_add 1 hx_iso
              (hα'.isIntervalEdgeColoring.finite_incidentColorSet x)]
            have hx_mem : α'.maxIncidentColor x ∈ Set.Icc 1 t' := hrange' ▸ ⟨x, rfl⟩
            rw [Set.mem_Icc] at hx_mem ⊢
            omega
          · intro hy
            rw [Set.mem_Icc] at hy
            have hmem : y - 1 ∈ Set.range α'.maxIncidentColor := by
              rw [hrange', Set.mem_Icc]
              omega
            obtain ⟨x, hx⟩ := hmem
            have hx_iso : ¬ T'.IsIsolated x := not_isIsolated_of_connected hT'.connected x
            refine ⟨x, ?_⟩
            rw [α'.maxIncidentColor_compRight_add 1 hx_iso
              (hα'.isIntervalEdgeColoring.finite_incidentColorSet x), hx]
            omega
        obtain ⟨hprop, hord, hrange_edge, hrange_max⟩ :=
          extendLeafLabeling_properties hadj_uw huniq hT'.connected hβ_int hβ_min_w
        refine ⟨t' + 1, extendLeafLabeling u β 1, by omega, ⟨hprop, ?_, hord⟩, ?_⟩
        · rw [hrange_edge, hβ_range_edge]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_Ico]
          omega
        · rw [hrange_max, hβ_range_max]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_Icc]
          omega

end Helpers

/-! ### Continuous upper-spectral-edge interval colorings of nontrivial finite trees -/

section TreeTheorems

/-- **Strengthened tree interval-coloring theorem.** Every nontrivial finite tree `T` admits a
positive integer `t` and a normalized (`1`-based) interval `t`-coloring `α` whose vertex maximum
incident colors cover `Set.Icc 1 t`, so `α.upperSpectralEdge Finset.univ` is a continuous
sequence. -/
theorem IsTree.exists_isNormalizedIntervalEdgeColoring_upperSpectralEdge_Icc
    {V : Type*} [Fintype V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (t : ℕ) (α : T.EdgeLabeling ℕ),
      0 < t ∧
      T.IsNormalizedIntervalEdgeColoring t α ∧
      Set.range α.maxIncidentColor = Set.Icc 1 t ∧
      (α.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  obtain ⟨t, α, ht, hα, hrange⟩ := tree_upperSpectralEdge_Icc_aux (Fintype.card V) rfl hT
  exact ⟨t, α, ht, hα, hrange, isContinuousSeq_upperSpectralEdge_of_range_eq_Icc hrange⟩

/-- Every nontrivial finite tree `T` admits a normalized (`1`-based) interval `t`-coloring
(`0 < t`) whose upper spectral edge `α.upperSpectralEdge Finset.univ` is continuous. -/
theorem IsTree.exists_isNormalizedIntervalEdgeColoring_continuous_use
    {V : Type*} [Fintype V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (t : ℕ) (α : T.EdgeLabeling ℕ),
      0 < t ∧
      T.IsNormalizedIntervalEdgeColoring t α ∧
      (α.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  obtain ⟨t, α, ht, hα, _, hcont⟩ :=
    IsTree.exists_isNormalizedIntervalEdgeColoring_upperSpectralEdge_Icc hT
  exact ⟨t, α, ht, hα, hcont⟩

/-- Every nontrivial finite tree `T` admits an interval `t`-coloring (`0 < t`) whose upper
spectral edge `α.upperSpectralEdge Finset.univ` is continuous. -/
theorem IsTree.exists_isIntervalEdgeColoring_continuous_use
    {V : Type*} [Fintype V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (t : ℕ) (α : T.EdgeLabeling ℕ),
      0 < t ∧
      T.IsIntervalEdgeColoring t α ∧
      (α.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  obtain ⟨t, α, ht, hα, hcont⟩ :=
    IsTree.exists_isNormalizedIntervalEdgeColoring_continuous_use hT
  exact ⟨t, α, ht, hα.isIntervalEdgeColoring, hcont⟩

/-- Every nontrivial finite tree `T` is interval colorable. -/
theorem IsTree.isIntervalColorable
    {V : Type*} [Finite V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.IsIntervalColorable := by
  cases nonempty_fintype V
  obtain ⟨t, α, ht, hα, _⟩ := IsTree.exists_isIntervalEdgeColoring_continuous_use hT
  exact ⟨t, ht, α, hα⟩

end TreeTheorems

/-! ### Boundary counterexample on `Fin 1` and concrete tree witnesses on `Fin 4` -/

section BoundaryAndWitnesses

/-- The edgeless graph on a single vertex `Fin 1` (`K₁`) is a tree. -/
theorem isTree_bot_fin_one : (⊥ : SimpleGraph (Fin 1)).IsTree := by
  have heq : (⊥ : SimpleGraph (Fin 1)) = starGraph 0 := by
    ext a b
    fin_cases a
    fin_cases b
    simp
  rw [heq]
  exact isTree_starGraph 0

/-- The single-vertex tree `⊥ : SimpleGraph (Fin 1)` (`K₁`) is not interval colorable because its
edge set is empty, certifying that `[Nontrivial V]` is required in
`IsTree.exists_isIntervalEdgeColoring_continuous_use` and `IsTree.isIntervalColorable`. -/
theorem not_isIntervalColorable_tree_fin_one : ¬ (⊥ : SimpleGraph (Fin 1)).IsIntervalColorable :=
  not_isIntervalColorable_bot

/-- Concrete nontrivial tree witness: the `4`-vertex star `starGraph (0 : Fin 4)` (`K_{1,3}`)
admits a normalized interval coloring with continuous upper spectral edge. -/
theorem exists_isNormalizedIntervalEdgeColoring_continuous_use_starGraph_fin_four :
    ∃ (t : ℕ) (α : (starGraph (0 : Fin 4)).EdgeLabeling ℕ),
      0 < t ∧
      (starGraph (0 : Fin 4)).IsNormalizedIntervalEdgeColoring t α ∧
      (α.upperSpectralEdge Finset.univ).IsContinuousSeq :=
  IsTree.exists_isNormalizedIntervalEdgeColoring_continuous_use (isTree_starGraph (0 : Fin 4))

/-- On the `4`-vertex star tree `starGraph (0 : Fin 4)`, the minimum interval-coloring span equals
`3`. -/
theorem minIntervalColors_starGraph_fin_four :
    (starGraph (0 : Fin 4)).minIntervalColors = 3 := by
  have hcol : (starGraph (0 : Fin 4)).IsIntervalColorable :=
    IsTree.isIntervalColorable (isTree_starGraph (0 : Fin 4))
  obtain ⟨ht, C, hC⟩ := hcol.minIntervalColors_mem
  have hle_three : (starGraph (0 : Fin 4)).minIntervalColors ≤ 3 := by
    have hsub : (starGraph (0 : Fin 4)).edgeSet ⊆
        ({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, starGraph_adj] at he
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    have hcard : ({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
    exact hC.le_ncard_edgeSet.trans
      ((Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
        ((Set.ncard_coe_finset _).trans hcard))
  have hthree_le : 3 ≤ (starGraph (0 : Fin 4)).minIntervalColors := by
    obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
    have hsub : C.incidentColorSet 0 ⊆
        Set.Ico c₁ (c₁ + (starGraph (0 : Fin 4)).minIntervalColors) := by
      rw [← hc₁]
      rintro c ⟨v, huv, rfl⟩
      exact ⟨⟨s(0, v), huv⟩, rfl⟩
    have hle := Set.ncard_le_ncard hsub (Set.finite_Ico _ _)
    rw [hC.ncard_incidentColorSet_eq_degree 0, degree_starGraph_center, Fintype.card_fin,
      ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico] at hle
    omega
  exact le_antisymm hle_three hthree_le

end BoundaryAndWitnesses

end Papers.arxiv_1508_00158
