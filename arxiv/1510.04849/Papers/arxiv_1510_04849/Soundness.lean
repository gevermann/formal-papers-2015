module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Czarnetzki, Andreas Krebs, "Using
   Duality in Circuit Complexity", arXiv:1510.04849, https://arxiv.org/abs/1510.04849. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Sets.VietorisTopology
public import Papers.arxiv_1510_04849.BlockProductCircuits
public import Papers.arxiv_1510_04849.ProfiniteIdentities

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn

/-!
# Soundness of Block-Product Equations and Constant-Size Circuit Separations

This module formalizes Section 6 (substitution maps, Theorem `thm:main` equations, and the
constant-size `AC⁰`/`CC⁰`/`ACC⁰` separation corollary), Section 7 (Proof of Soundness), and
Theorem `theorem:contPos` of Section 8 of Czarnetzki and Krebs, *Using Duality in Circuit
Complexity* (`arXiv:1510.04849`).

## Main definitions

* `SubstTuple`, `ValidSubstDomain`, `substWord`, `lenPresMap`, `projSub`, `contentPos`,
  `betaContentPos`: the substitution map `f`, length-preserving map `λ`, projection `π₂`, and
  Vietoris-space content map `π_c` / `βπ_c` (`paper_long.tex:676-703`).
* `BlockProductEq`: the family of ultrafilter equations `[βf(γ_u) ↔ βf(γ_v)]` of Theorem
  `thm:main` (`paper_long.tex:707-717`).
* `langAnd` and `langParity`: `1*` and `(0*10*1)*0*` (`paper_long.tex:749`).

## Main results

* `theorem_contPos_counterexample_nil` and `theorem_contPos`: counterexample to the literal
  empty-list case of `theorem:contPos` (`paper_long.tex:892-903`) and the repaired 3-way
  characterization under `{t | t.2.2 ≠ []} ∈ γ`.
* `blockProduct_soundness`: soundness of `BlockProductEq` for every commutative variety
  (`paper_long.tex:783-841`).
* `corollary_constSize_separations`: strict containment of constant-size `CC⁰` and `AC⁰` in
  constant-size `ACC⁰` and incomparability of constant-size `CC⁰` and `AC⁰`
  (`paper_long.tex:744-774`).
-/

public section

namespace Papers.arxiv_1510_04849

open Set Filter Topology FreeMonoid TopologicalSpace

section SubstitutionMaps

/-- Tuple `(w, s, p) ∈ A* × A* × (ℕ²) *` used to define the substitution map `f`
(`paper_long.tex:678`). -/
abbrev SubstTuple (A : Type) := List A × List A × List (ℕ × ℕ)

/-- Set `𝔇` of valid substitution tuples (`paper_long.tex:678-680`): `|s| = |p|`, every
position `(p_i^1, p_i^2)` satisfies `p_i^1 + p_i^2 + 1 = |w|`, and the first coordinates are
strictly increasing and `< |w|`. -/
def ValidSubstDomain (A : Type) : Set (SubstTuple A) :=
  {t | t.2.1.length = t.2.2.length ∧
    (∀ p ∈ t.2.2, p.1 + p.2 + 1 = t.1.length) ∧
    t.2.2.Pairwise (fun p q ↦ p.1 < q.1) ∧
    ∀ p ∈ t.2.2, p.1 < t.1.length}

/-- Membership characterization for `ValidSubstDomain`. -/
theorem mem_validSubstDomain_iff {A : Type} {t : SubstTuple A} :
    t ∈ ValidSubstDomain A ↔
      t.2.1.length = t.2.2.length ∧
      (∀ p ∈ t.2.2, p.1 + p.2 + 1 = t.1.length) ∧
      t.2.2.Pairwise (fun p q ↦ p.1 < q.1) ∧
      ∀ p ∈ t.2.2, p.1 < t.1.length :=
  Iff.rfl

/-- The substitution function `f : A* × A* × (ℕ²)* → A*` (`paper_long.tex:682-689`). -/
noncomputable def substWord {A : Type} (t : SubstTuple A) : List A := by
  classical
  exact if h : t ∈ ValidSubstDomain A then
    List.ofFn fun j : Fin t.1.length ↦
      match (List.finRange t.2.2.length).find? (fun r ↦ decide ((t.2.2[r.1]).1 = j.1)) with
      | some r => t.2.1[r.1]'((mem_validSubstDomain_iff.mp h).1.symm ▸ r.2)
      | none => t.1[j.1]
  else t.1

/-- `substWord` always preserves the length of the first component `w`. -/
@[simp]
theorem length_substWord {A : Type} (t : SubstTuple A) :
    (substWord t).length = t.1.length := by
  classical
  unfold substWord
  split_ifs <;> simp

/-- Outside `ValidSubstDomain A`, `substWord` projects onto the first component `w`. -/
theorem substWord_of_notMem {A : Type} {t : SubstTuple A} (ht : t ∉ ValidSubstDomain A) :
    substWord t = t.1 := by
  classical
  simp [substWord, ht]

/-- At a substituted position `p_r^1` of `t ∈ ValidSubstDomain A`, `substWord t` equals `s_r`. -/
theorem getElem_substWord_of_pos {A : Type} {t : SubstTuple A} (ht : t ∈ ValidSubstDomain A)
    (r : Fin t.2.2.length) :
    (substWord t)[(t.2.2[r.1]).1]'(by
        rw [length_substWord]
        exact (mem_validSubstDomain_iff.mp ht).2.2.2 _ (List.getElem_mem _)) =
      t.2.1[r.1]'((mem_validSubstDomain_iff.mp ht).1.symm ▸ r.2) := by
  classical
  have ht' := mem_validSubstDomain_iff.mp ht
  have huniq : ∀ r' : Fin t.2.2.length, (t.2.2[r'.1]).1 = (t.2.2[r.1]).1 → r' = r := by
    intro r' heq
    by_contra hne
    have hlt : r'.1 < r.1 ∨ r.1 < r'.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt with h | h
    · have := List.pairwise_iff_getElem.mp ht'.2.2.1 r'.1 r.1 r'.2 r.2 h
      omega
    · have := List.pairwise_iff_getElem.mp ht'.2.2.1 r.1 r'.1 r.2 r'.2 h
      omega
  have hfind : (List.finRange t.2.2.length).find?
      (fun r' ↦ decide ((t.2.2[r'.1]).1 = (t.2.2[r.1]).1)) = some r := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp, (List.finRange t.2.2.length).take r.1,
      (List.finRange t.2.2.length).drop (r.1 + 1), ?_, ?_⟩
    · have hlt : r.1 < (List.finRange t.2.2.length).length := by simp
      have h1 := List.take_append_drop r.1 (List.finRange t.2.2.length)
      have h2 : (List.finRange t.2.2.length)[r.1] ::
          (List.finRange t.2.2.length).drop (r.1 + 1) =
          (List.finRange t.2.2.length).drop r.1 :=
        List.cons_getElem_drop_succ
      rw [← h1]
      conv_lhs => rw [← h2]
      simp
    · intro b hb
      rw [List.mem_iff_getElem] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      have hjlt : j < r.1 := by
        have := List.length_take_le r.1 (List.finRange t.2.2.length); omega
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast,
        Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      have hval := congrArg Fin.val (huniq ⟨j, by omega⟩ heq)
      dsimp only at hval
      omega
  simp only [substWord, ht, ↓reduceDIte, List.getElem_ofFn, hfind]

/-- At an untouched position `j` of `t ∈ ValidSubstDomain A`, `substWord t` keeps `w_j`. -/
theorem getElem_substWord_of_not_pos {A : Type} {t : SubstTuple A} (ht : t ∈ ValidSubstDomain A)
    {j : ℕ} (hj : j < t.1.length) (hnot : ∀ p ∈ t.2.2, p.1 ≠ j) :
    (substWord t)[j]'(by rw [length_substWord]; exact hj) = t.1[j] := by
  classical
  have hfind : (List.finRange t.2.2.length).find?
      (fun r ↦ decide ((t.2.2[r.1]).1 = j)) = none := by
    rw [List.find?_eq_none]
    intro r _
    simp [hnot _ (List.getElem_mem _)]
  simp only [substWord, ht, ↓reduceDIte, List.getElem_ofFn, hfind]

/-- The length-preserving projection `λ(w, s, p) = (w, |s|, p)` (`paper_long.tex:692-695`). -/
@[expose]
def lenPresMap {A : Type} (t : SubstTuple A) : List A × ℕ × List (ℕ × ℕ) :=
  (t.1, t.2.1.length, t.2.2)

/-- Explicit triple evaluation of `lenPresMap`. -/
theorem lenPresMap_eq {A : Type} (t : SubstTuple A) :
    lenPresMap t = (t.1, t.2.1.length, t.2.2) :=
  rfl

/-- Projection `π₂(w, s, p) = s` onto the substituted word (`paper_long.tex:696`). -/
@[expose]
def projSub {A : Type} (t : SubstTuple A) : List A :=
  t.2.1

/-- `ValidSubstDomain A` is saturated with respect to `lenPresMap` (`paper_long.tex:802`). -/
theorem preimage_image_lenPresMap_validSubstDomain (A : Type) :
    lenPresMap ⁻¹' (lenPresMap '' ValidSubstDomain A) = ValidSubstDomain A := by
  ext t
  constructor
  · rintro ⟨t', ht', heq⟩
    simp only [lenPresMap, Prod.mk.injEq] at heq
    rcases heq with ⟨hw, hlen, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hlen, ← hp]; exact ht'.1
    · rw [← hw, ← hp]; exact ht'.2.1
    · rw [← hp]; exact ht'.2.2.1
    · rw [← hw, ← hp]; exact ht'.2.2.2
  · intro ht
    exact ⟨t, ht, rfl⟩

/-- Content map `π_c : A* × A* × (ℕ²)* → Compacts (Ultrafilter (ℕ × ℕ))` mapping `(w, s, p)` to
the finite (hence compact) subset `pure '' {x | x ∈ p}` of `β(ℕ²)` (`paper_long.tex:700-702`). -/
def contentPos {A : Type} (t : SubstTuple A) : Compacts (Ultrafilter (ℕ × ℕ)) :=
  ⟨(pure : ℕ × ℕ → Ultrafilter (ℕ × ℕ)) '' {x | x ∈ t.2.2},
    ((List.finite_toSet t.2.2).image pure).isCompact⟩

/-- Stone–Čech extension `βπ_c : β(A* × A* × (ℕ²)*) → Compacts (Ultrafilter (ℕ × ℕ))`
into the compact Hausdorff Vietoris space of `β(ℕ²)` (`paper_long.tex:703`). -/
noncomputable def betaContentPos {A : Type} :
    Ultrafilter (SubstTuple A) → Compacts (Ultrafilter (ℕ × ℕ)) :=
  Ultrafilter.extend contentPos

/-- Embedding of `α ∈ β(ℕ²)` as the singleton compact set `{α}` in the Vietoris space
`Compacts (Ultrafilter (ℕ × ℕ))` (`paper_long.tex:702`). -/
@[expose]
def singletonCompact (α : Ultrafilter (ℕ × ℕ)) : Compacts (Ultrafilter (ℕ × ℕ)) :=
  ⟨{α}, isCompact_singleton⟩

/-- Coercion of `singletonCompact α` to a set is `{α}`. -/
@[simp]
theorem coe_singletonCompact (α : Ultrafilter (ℕ × ℕ)) :
    (singletonCompact α : Set (Ultrafilter (ℕ × ℕ))) = {α} :=
  rfl

/-- `singletonCompact` is injective. -/
theorem singletonCompact_injective : Function.Injective singletonCompact := fun _ _ h ↦
  Set.singleton_injective (congrArg SetLike.coe h)

/-- Key Vietoris characterization: `βπ_c(γ) ⊆ {u | P ∈ u}` iff `A* × A* × P* ∈ γ`. -/
theorem betaContentPos_subset_basic_iff {A : Type} (γ : Ultrafilter (SubstTuple A))
    (P : Set (ℕ × ℕ)) :
    (betaContentPos γ : Set (Ultrafilter (ℕ × ℕ))) ⊆ {u | P ∈ u} ↔
      {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∈ γ := by
  let U : Set (Ultrafilter (ℕ × ℕ)) := {u | P ∈ u}
  have hUopen : IsOpen U := ultrafilter_isOpen_basic P
  have hUclosed : IsClosed U := ultrafilter_isClosed_basic P
  let V : Set (Compacts (Ultrafilter (ℕ × ℕ))) := {K | (K : Set _) ⊆ U}
  have hVopen : IsOpen V := Compacts.isOpen_subsets_of_isOpen hUopen
  have hVclosed : IsClosed V := Compacts.isClosed_subsets_of_isClosed hUclosed
  have hpre : contentPos ⁻¹' V = {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} := by
    ext t
    change ((pure : ℕ × ℕ → Ultrafilter (ℕ × ℕ)) '' {x | x ∈ t.2.2}) ⊆ {u | P ∈ u} ↔
      ∀ x ∈ t.2.2, x ∈ P
    constructor
    · intro h x hx
      exact Ultrafilter.mem_pure.mp (h ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩
      exact Ultrafilter.mem_pure.mpr (h x hx)
  have hlim : (γ.map contentPos : Filter (Compacts (Ultrafilter (ℕ × ℕ)))) ≤
      𝓝 (betaContentPos γ) :=
    (ultrafilter_extend_eq_iff (f := contentPos)).mp rfl
  constructor
  · intro hsub
    have hVmem : V ∈ γ.map contentPos := hlim (hVopen.mem_nhds hsub)
    rw [← hpre]
    exact Ultrafilter.mem_map.mp hVmem
  · intro hmem
    by_contra hnot
    have hVc : Vᶜ ∈ γ.map contentPos := hlim (hVclosed.isOpen_compl.mem_nhds hnot)
    have hpre_c : contentPos ⁻¹' Vᶜ ∈ γ := Ultrafilter.mem_map.mp hVc
    rw [preimage_compl, hpre] at hpre_c
    exact (Ultrafilter.compl_mem_iff_notMem.mp hpre_c) hmem

/-- Counterexample to the literal empty-list case of `theorem:contPos` (`paper_long.tex:892-903`):
for `γ = pure ([], [], [])`, `{A* × A* × P* | P ∈ α} ⊆ γ` holds for every `α ∈ β(ℕ²)` and every
finite partition gives `⋃ i, A* × A* × P_i* ∈ γ`, yet `βπ_c(γ) = ⊥` (the empty compact set),
which is not `{α}` for any `α ∈ β(ℕ²)`. -/
theorem theorem_contPos_counterexample_nil (A : Type) :
    let γ : Ultrafilter (SubstTuple A) := pure ([], [], [])
    (∀ α : Ultrafilter (ℕ × ℕ), ∀ P ∈ α, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∈ γ) ∧
    (∀ D : FinPartition (ℕ × ℕ),
      (⋃ p : Fin D.numParts, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet p}) ∈ γ) ∧
    (∀ α : Ultrafilter (ℕ × ℕ), betaContentPos γ ≠ singletonCompact α) := by
  refine ⟨fun α P _ ↦ ?_, fun D ↦ ?_, fun α hEq ↦ ?_⟩
  · simp
  · rw [Ultrafilter.mem_pure, mem_iUnion]
    exact ⟨D.partOf (0, 0), fun _ hx ↦ (List.not_mem_nil hx).elim⟩
  · have hbot : betaContentPos (pure ([], [], []) : Ultrafilter (SubstTuple A)) =
        contentPos ([], [], []) :=
      ultrafilter_extend_pure contentPos ([], [], [])
    rw [hbot] at hEq
    have hcoe := congrArg SetLike.coe hEq
    rw [coe_singletonCompact] at hcoe
    have hmem : α ∈ ({α} : Set (Ultrafilter (ℕ × ℕ))) := mem_singleton α
    rw [← hcoe] at hmem
    simp [contentPos] at hmem

/-- Repaired `theorem:contPos` (`paper_long.tex:892-903`): under `{t | t.2.2 ≠ []} ∈ γ`,
(1) `βπ_c(γ) = {α}` iff (2) `{A* × A* × P* | P ∈ α} ⊆ γ`; and such an `α` exists iff
(3) every finite partition `D` of `ℕ²` satisfies `⋃ p, A* × A* × (D.classSet p)* ∈ γ`. -/
theorem theorem_contPos {A : Type} (γ : Ultrafilter (SubstTuple A))
    (hne : {t : SubstTuple A | t.2.2 ≠ []} ∈ γ) :
    (∀ α : Ultrafilter (ℕ × ℕ),
      betaContentPos γ = singletonCompact α ↔
        ∀ P ∈ α, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∈ γ) ∧
    ((∃ α : Ultrafilter (ℕ × ℕ), betaContentPos γ = singletonCompact α) ↔
      ∀ D : FinPartition (ℕ × ℕ),
        (⋃ p : Fin D.numParts, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet p}) ∈ γ) := by
  have h12 : ∀ α : Ultrafilter (ℕ × ℕ),
      betaContentPos γ = singletonCompact α ↔
        ∀ P ∈ α, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∈ γ := by
    intro α
    constructor
    · intro hEq P hP
      rw [← betaContentPos_subset_basic_iff, hEq, coe_singletonCompact]
      rintro u rfl
      exact hP
    · intro hall
      apply SetLike.coe_injective
      rw [coe_singletonCompact]
      apply subset_antisymm
      · intro β hβ
        rw [mem_singleton_iff]
        by_contra hne_αβ
        have hex : ∃ P ∈ α, P ∉ β := by
          by_contra h
          push Not at h
          apply hne_αβ
          apply Ultrafilter.ext
          intro P
          exact ⟨fun hP ↦ by
              by_contra hna
              exact h Pᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hna) |>
                fun hc ↦ (Ultrafilter.compl_mem_iff_notMem.mp hc) hP,
            h P⟩
        obtain ⟨P, hPα, hPβ⟩ := hex
        have hsub := (betaContentPos_subset_basic_iff γ P).mpr (hall P hPα)
        exact hPβ (hsub hβ)
      · rw [singleton_subset_iff]
        have hnonempty : (betaContentPos γ : Set (Ultrafilter (ℕ × ℕ))).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hsub : (betaContentPos γ : Set (Ultrafilter (ℕ × ℕ))) ⊆
              {u | (∅ : Set (ℕ × ℕ)) ∈ u} := by
            rw [hemp]; exact empty_subset _
          have hnil : {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ (∅ : Set (ℕ × ℕ))} ∈ γ :=
            (betaContentPos_subset_basic_iff γ ∅).mp hsub
          have hnil' : {t : SubstTuple A | t.2.2 = []} ∈ γ := by
            refine mem_of_superset hnil fun t ht ↦ ?_
            cases hp : t.2.2 with
            | nil => change t.2.2 = []; exact hp
            | cons a _ => exact (ht a (by rw [hp]; exact List.mem_cons_self)).elim
          have hinter := Filter.inter_mem hne hnil'
          have hempty : {t : SubstTuple A | t.2.2 ≠ []} ∩ {t : SubstTuple A | t.2.2 = []} = ∅ := by
            ext t; simp
          rw [hempty] at hinter
          exact γ.empty_notMem hinter
        obtain ⟨β, hβ⟩ := hnonempty
        have hβα : β = α := by
          by_contra hne_αβ
          have hex : ∃ P ∈ α, P ∉ β := by
            by_contra h
            push Not at h
            apply hne_αβ
            apply Ultrafilter.ext
            intro P
            exact ⟨fun hP ↦ by
                by_contra hna
                exact (Ultrafilter.compl_mem_iff_notMem.mp
                  (h Pᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hna))) hP,
              h P⟩
          obtain ⟨P, hPα, hPβ⟩ := hex
          exact hPβ (((betaContentPos_subset_basic_iff γ P).mpr (hall P hPα)) hβ)
        exact hβα ▸ hβ
  refine ⟨h12, ?_⟩
  constructor
  · rintro ⟨α, hα⟩ D
    have hcov : (⋃ p : Fin D.numParts, D.classSet p) = univ := by
      ext x; simp
    have hmem_univ : (⋃ p : Fin D.numParts, D.classSet p) ∈ α := hcov ▸ Filter.univ_mem
    obtain ⟨p, hp⟩ : ∃ p : Fin D.numParts, D.classSet p ∈ α := by
      have hfin := Ultrafilter.finite_biUnion_mem_iff (f := α)
        (is := (univ : Set (Fin D.numParts))) Set.finite_univ (s := D.classSet)
      have h1 : (⋃ p ∈ (univ : Set (Fin D.numParts)), D.classSet p) ∈ α := by
        simpa using hmem_univ
      obtain ⟨p, _, hp⟩ := hfin.mp h1
      exact ⟨p, hp⟩
    have hsub := (h12 α).mp hα (D.classSet p) hp
    exact mem_of_superset hsub
      (subset_iUnion (fun p ↦ {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet p}) p)
  · intro hpart
    let F : Filter (ℕ × ℕ) :=
      { sets := {P | {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∈ γ}
        univ_sets := by
          have h1 : {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ (univ : Set (ℕ × ℕ))} = univ := by
            ext t; simp
          change {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ (univ : Set (ℕ × ℕ))} ∈ γ
          rw [h1]
          exact Filter.univ_mem
        sets_of_superset := fun hP hPQ ↦
          mem_of_superset hP fun t ht x hx ↦ hPQ (ht x hx)
        inter_sets := fun hP hQ ↦ by
          refine mem_of_superset (Filter.inter_mem hP hQ) fun t ⟨htP, htQ⟩ x hx ↦
            ⟨htP x hx, htQ x hx⟩ }
    have hultra : ∀ P : Set (ℕ × ℕ), Pᶜ ∉ F ↔ P ∈ F := by
      intro P
      classical
      let D : FinPartition (ℕ × ℕ) :=
        { numParts := 2
          partOf := fun x ↦ if x ∈ P then ⟨0, by omega⟩ else ⟨1, by omega⟩ }
      have hD := hpart D
      have hU : (⋃ p : Fin D.numParts, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet p}) =
          {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∪ {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ Pᶜ} := by
        ext t
        simp only [mem_iUnion, mem_union, FinPartition.mem_classSet, D]
        constructor
        · rintro ⟨p, hp⟩
          fin_cases p
          · left; intro x hx; specialize hp x hx; by_contra h; simp [h] at hp
          · right; intro x hx; specialize hp x hx; by_contra h
            have h' : x ∈ P := not_not.mp h
            simp [h'] at hp
        · rintro (h | h)
          · exact ⟨⟨0, by omega⟩, fun x hx ↦ by simp [h x hx]⟩
          · exact ⟨⟨1, by omega⟩, fun x hx ↦ by
              have hx' : x ∉ P := h x hx
              simp [hx']⟩
      rw [hU, Ultrafilter.union_mem_iff] at hD
      constructor
      · intro hnc
        exact hD.resolve_right hnc
      · intro hP hPc
        have hinter : {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∩
            {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ Pᶜ} ∩
            {t : SubstTuple A | t.2.2 ≠ []} ∈ γ :=
          Filter.inter_mem (Filter.inter_mem hP hPc) hne
        have hemp : {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ P} ∩
            {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ Pᶜ} ∩
            {t : SubstTuple A | t.2.2 ≠ []} = ∅ := by
          ext t
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, h3⟩
          cases hp : t.2.2 with
          | nil => exact h3 hp
          | cons a _ =>
            have ha : a ∈ t.2.2 := by rw [hp]; exact List.mem_cons_self
            exact h2 a ha (h1 a ha)
        rw [hemp] at hinter
        exact γ.empty_notMem hinter
    let α : Ultrafilter (ℕ × ℕ) := Ultrafilter.ofComplNotMemIff F hultra
    exact ⟨α, (h12 α).mpr fun P hP ↦ hP⟩

/-- The block-product equations `[βf(γ_u) ↔ βf(γ_v)]` of Theorem `thm:main`
(`paper_long.tex:707-717`). -/
def BlockProductEq (𝒱 : LanguageVariety) (A : Type) [Finite A]
    (μ ν : Ultrafilter (List A)) : Prop :=
  ∃ (u v : FreeProfiniteMonoid A) (γu γv : Ultrafilter (SubstTuple A))
    (α : Ultrafilter (ℕ × ℕ)),
    VarietySatisfiesProfiniteId 𝒱 u v ∧
    γu.map lenPresMap = γv.map lenPresMap ∧
    (FreeProfiniteMonoid.toStoneReg u).sets ⊆ (γu.map projSub).sets ∧
    (FreeProfiniteMonoid.toStoneReg v).sets ⊆ (γv.map projSub).sets ∧
    betaContentPos γu = singletonCompact α ∧
    betaContentPos γv = singletonCompact α ∧
    μ = γu.map substWord ∧
    ν = γv.map substWord

/-- Unfolding characterization for `BlockProductEq`. -/
theorem blockProductEq_iff {𝒱 : LanguageVariety} {A : Type} [Finite A]
    {μ ν : Ultrafilter (List A)} :
    BlockProductEq 𝒱 A μ ν ↔
      ∃ (u v : FreeProfiniteMonoid A) (γu γv : Ultrafilter (SubstTuple A))
        (α : Ultrafilter (ℕ × ℕ)),
        VarietySatisfiesProfiniteId 𝒱 u v ∧
        γu.map lenPresMap = γv.map lenPresMap ∧
        (FreeProfiniteMonoid.toStoneReg u).sets ⊆ (γu.map projSub).sets ∧
        (FreeProfiniteMonoid.toStoneReg v).sets ⊆ (γv.map projSub).sets ∧
        betaContentPos γu = singletonCompact α ∧
        betaContentPos γv = singletonCompact α ∧
        μ = γu.map substWord ∧
        ν = γv.map substWord :=
  Iff.rfl

end SubstitutionMaps

section Soundness

/-- Section 7 (Proof of Soundness, `paper_long.tex:783-841`): for every variety of commutative
finite monoids `V`, every equation in `BlockProductEq (monoidsToLanguages V) A` is satisfied by
`blockProduct (monoidsToLanguages V) A`. -/
theorem blockProduct_soundness {V : FiniteMonoidVariety} (hcomm : V.IsCommutative)
    {A : Type} [Finite A] {μ ν : Ultrafilter (List A)}
    (heq : BlockProductEq (monoidsToLanguages V) A μ ν) :
    SatisfiesEq (blockProduct (monoidsToLanguages V) A) μ ν := by
  classical
  obtain ⟨u, v, γu, γv, α, hVid, hlam, hu2, hv2, hcu, hcv, rfl, rfl⟩ := heq
  rw [satisfiesBlockProductEq_iff]
  intro D
  rw [satisfiesEq_iff]
  intro L hL
  obtain ⟨M, _, _, hMV, ψ, S, rfl⟩ :=
    FiniteMonoidVariety.recognizedBy_iff.mp (mem_monoidsToLanguages_langs.mp hL)
  have hMcomm : ∀ x y : M, x * y = y * x := hcomm.mul_comm hMV
  rw [langSatisfiesEq_iff]
  simp only [Ultrafilter.mem_map]
  change (natTransduction D ∘ substWord) ⁻¹' ((ψ ∘ ofList) ⁻¹' S) ∈ γu ↔
    (natTransduction D ∘ substWord) ⁻¹' ((ψ ∘ ofList) ⁻¹' S) ∈ γv
  -- For each `P : Fin D.numParts`, define `h_P : FreeMonoid A →* M` by `a ↦ ψ(a, P)`.
  let hP (P : Fin D.numParts) : FreeMonoid A →* M :=
    FreeMonoid.lift fun a ↦ ψ (of (a, P))
  -- Partition `A*` into finitely many languages `E_m` indexed by `m : Fin D.numParts → M`.
  let E (m : Fin D.numParts → M) : Set (List A) :=
    {s | ∀ P : Fin D.numParts, hP P (ofList s) = m P}
  let Φ : FreeMonoid A →* (Fin D.numParts → M) := MonoidHom.pi hP
  have hMpi : V.mem (Fin D.numParts → M) := V.pi _ fun _ ↦ hMV
  have hEm_eq : ∀ m : Fin D.numParts → M, E m = (Φ ∘ ofList) ⁻¹' {m} := by
    intro m
    ext s
    simp [E, Φ, funext_iff, MonoidHom.pi_apply]
  have hEm_mem : ∀ m : Fin D.numParts → M, E m ∈ (monoidsToLanguages V).langs A := fun m ↦ by
    rw [hEm_eq m]
    exact mem_monoidsToLanguages_langs.mpr
      (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨Fin D.numParts → M, _, _, hMpi, Φ, {m}, rfl⟩)
  have _ : Fintype (Fin D.numParts → M) := Fintype.ofFinite _
  let eIdx := Fintype.equivFin (Fin D.numParts → M)
  have hcovE : (⋃ i : Fin (Fintype.card (Fin D.numParts → M)), E (eIdx.symm i)) = univ := by
    ext s
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨eIdx (fun P ↦ hP P (ofList s)), fun P ↦ by simp⟩
  obtain ⟨i₀, hi₀u⟩ := StoneSpace.exists_mem_of_finite_partition
    (FreeProfiniteMonoid.toStoneReg u)
    (fun i ↦ E (eIdx.symm i))
    (fun i ↦ mem_regularLanguages.mpr ((monoidsToLanguages V).isRegular (hEm_mem (eIdx.symm i))))
    hcovE
  let m₀ : Fin D.numParts → M := eIdx.symm i₀
  have hi₀v : E m₀ ∈ FreeProfiniteMonoid.toStoneReg v :=
    ((varietySatisfiesProfiniteId_iff_forall (monoidsToLanguages V) u v).mp hVid
      (E m₀) (hEm_mem m₀)).mp hi₀u
  have hEu : projSub ⁻¹' E m₀ ∈ γu := Ultrafilter.mem_map.mp (hu2 hi₀u)
  have hEv : projSub ⁻¹' E m₀ ∈ γv := Ultrafilter.mem_map.mp (hv2 hi₀v)
  -- `𝔇` belongs to `γu` iff it belongs to `γv` by Condition (1) (`hlam`).
  have hD_iff : ValidSubstDomain A ∈ γu ↔ ValidSubstDomain A ∈ γv := by
    have hsat := preimage_image_lenPresMap_validSubstDomain A
    rw [← hsat]
    have h1 := congrArg (fun ξ : Ultrafilter (List A × ℕ × List (ℕ × ℕ)) ↦
      lenPresMap '' ValidSubstDomain A ∈ ξ) hlam
    simpa only [Ultrafilter.mem_map, eq_iff_iff] using h1
  let Aset : Set (SubstTuple A) := (natTransduction D ∘ substWord) ⁻¹' ((ψ ∘ ofList) ⁻¹' S)
  by_cases hDu : ValidSubstDomain A ∈ γu
  · -- Case 1: `𝔇 ∈ γu` and `𝔇 ∈ γv`.
    have hDv : ValidSubstDomain A ∈ γv := hD_iff.mp hDu
    -- Pick the unique class `P₀ : Fin D.numParts` with `D.classSet P₀ ∈ α`.
    have hcovD : (⋃ p : Fin D.numParts, D.classSet p) = univ := by
      ext x; simp
    obtain ⟨P₀, hP₀α⟩ : ∃ p : Fin D.numParts, D.classSet p ∈ α := by
      have hfin := Ultrafilter.finite_biUnion_mem_iff (f := α)
        (is := (univ : Set (Fin D.numParts))) Set.finite_univ (s := D.classSet)
      have hmemU : (⋃ p ∈ (univ : Set (Fin D.numParts)), D.classSet p) ∈ α := by
        have hEqU : (⋃ p ∈ (univ : Set (Fin D.numParts)), D.classSet p) = univ := by
          simpa using hcovD
        rw [hEqU]
        exact Filter.univ_mem
      obtain ⟨p, _, hp⟩ := hfin.mp hmemU
      exact ⟨p, hp⟩
    have hPu : {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet P₀} ∈ γu := by
      rw [← betaContentPos_subset_basic_iff, hcu, coe_singletonCompact]
      rintro x rfl
      exact hP₀α
    have hPv : {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet P₀} ∈ γv := by
      rw [← betaContentPos_subset_basic_iff, hcv, coe_singletonCompact]
      rintro x rfl
      exact hP₀α
    let Z : Set (SubstTuple A) :=
      ValidSubstDomain A ∩ {t | ∀ x ∈ t.2.2, x ∈ D.classSet P₀} ∩ projSub ⁻¹' E m₀
    have hZu : Z ∈ γu := Filter.inter_mem (Filter.inter_mem hDu hPu) hEu
    have hZv : Z ∈ γv := Filter.inter_mem (Filter.inter_mem hDv hPv) hEv
    -- Compute the remainder product `remProd w p : M` over untouched positions!
    let remProd (w : List A) (p : List (ℕ × ℕ)) : M :=
      (List.finRange w.length).foldr (fun j acc ↦
        if ∀ x ∈ p, x.1 ≠ j.1 then
          ψ (of (w[j.1], D.partOf (j.1, w.length - 1 - j.1))) * acc
        else acc) 1
    -- On `Z`, `ψ (ofList (natTransduction D (substWord t))) = remProd t.1 t.2.2 * m₀ P₀`.
    have hkey : ∀ t ∈ Z,
        ψ (ofList (natTransduction D (substWord t))) = remProd t.1 t.2.2 * m₀ P₀ := by
      rintro ⟨w, s, p⟩ ⟨⟨htD, htP⟩, htE⟩
      have htD' := mem_validSubstDomain_iff.mp htD
      have hlen : (substWord (w, s, p)).length = w.length := length_substWord _
      -- Split `natTransduction D (substWord (w, s, p))` into untouched and substituted positions.
      have hfold_list : ∀ {m : ℕ} (f : Fin m → A × Fin D.numParts),
          ψ (ofList (List.ofFn f)) =
            (List.finRange m).foldr (fun j acc ↦ ψ (of (f j)) * acc) 1 := by
        intro m
        induction m with
        | zero => intro f; simp
        | succ m ih =>
          intro f
          have ih' := ih (fun i ↦ f i.succ)
          rw [List.ofFn_succ,
            show ofList (f 0 :: List.ofFn fun i ↦ f i.succ) =
              of (f 0) * ofList (List.ofFn fun i ↦ f i.succ) from rfl,
            map_mul, ih', List.finRange_succ, List.foldr_cons, List.foldr_map]
      have hsplit_fold : ∀ (l : List (Fin w.length)) (f : Fin w.length → M)
          (pred : Fin w.length → Bool),
          l.foldr (fun j acc ↦ f j * acc) 1 =
            (l.foldr (fun j acc ↦ if pred j then f j * acc else acc) 1) *
            (l.foldr (fun j acc ↦ if !pred j then f j * acc else acc) 1) := by
        intro l f pred
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldr_cons, ih]
          cases pred a
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            rw [← mul_assoc (f a), hMcomm (f a), mul_assoc]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_assoc]
      let fPos : Fin w.length → M := fun j ↦
        ψ (of ((substWord (w, s, p))[j.1]'(hlen.symm ▸ j.2),
          D.partOf (j.1, w.length - 1 - j.1)))
      let isUntouched : Fin w.length → Bool := fun j ↦ decide (∀ x ∈ p, x.1 ≠ j.1)
      have hLHS : ψ (ofList (natTransduction D (substWord (w, s, p)))) =
          (List.finRange w.length).foldr (fun j acc ↦ fPos j * acc) 1 := by
        have hofFn : natTransduction D (substWord (w, s, p)) =
            List.ofFn (fun i : Fin w.length ↦
            ((substWord (w, s, p))[i.1]'(hlen.symm ▸ i.2),
              D.partOf (i.1, w.length - 1 - i.1))) := by
          apply List.ext_getElem (by simp [hlen])
          intro i hi1 hi2
          rw [getElem_natTransduction, List.getElem_ofFn]
          simp [hlen]
        rw [hofFn, hfold_list]
      rw [hLHS, hsplit_fold (List.finRange w.length) fPos isUntouched]
      -- First factor equals `remProd w p`!
      have hfac1 : (List.finRange w.length).foldr
            (fun j acc ↦ if isUntouched j then fPos j * acc else acc) 1 = remProd w p := by
        dsimp only [remProd]
        congr 1; funext j acc
        simp only [isUntouched, decide_eq_true_eq]
        split_ifs with hu
        · dsimp only [fPos]
          rw [getElem_substWord_of_not_pos htD j.2 hu]
        · rfl
      -- Second factor equals `hP P₀ (ofList s) = m₀ P₀`!
      have hfac2 : (List.finRange w.length).foldr
            (fun j acc ↦ if !isUntouched j then fPos j * acc else acc) 1 = hP P₀ (ofList s) := by
        have hfilt_fold : ∀ (l : List (Fin w.length)) (g : Fin w.length → M)
            (q : Fin w.length → Bool),
            l.foldr (fun j acc ↦ if q j then g j * acc else acc) 1 =
              (l.filter q).foldr (fun j acc ↦ g j * acc) 1 := by
          intro l g q
          induction l with
          | nil => rfl
          | cons a tl ih =>
            simp only [List.foldr_cons, List.filter_cons]
            cases q a <;> simp [ih]
        rw [hfilt_fold]
        let pFin : List (Fin w.length) :=
          List.ofFn fun r : Fin p.length ↦ ⟨(p[r.1]).1, htD'.2.2.2 _ (List.getElem_mem _)⟩
        have hfilt_eq : (List.finRange w.length).filter (fun j ↦ !isUntouched j) = pFin := by
          have hsort1 : ((List.finRange w.length).filter
              (fun j ↦ !isUntouched j)).Pairwise (· < ·) :=
            (List.pairwise_lt_finRange w.length).filter _
          have hsort2 : pFin.Pairwise (· < ·) := by
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hij
            simp only [pFin, List.length_ofFn] at hi hj
            simp only [pFin, List.getElem_ofFn, Fin.mk_lt_mk]
            exact List.pairwise_iff_getElem.mp htD'.2.2.1 i j hi hj hij
          have hperm : ((List.finRange w.length).filter (fun j ↦ !isUntouched j)).Perm pFin := by
            rw [List.perm_ext_iff_of_nodup (hsort1.imp ne_of_lt) (hsort2.imp ne_of_lt)]
            intro j
            simp only [List.mem_filter, List.mem_finRange, true_and, isUntouched,
              Bool.not_eq_true', decide_eq_false_iff_not, not_forall, not_not, pFin,
              List.mem_ofFn]
            constructor
            · rintro ⟨x, hx, hxj⟩
              rw [List.mem_iff_getElem] at hx
              obtain ⟨r, hr, rfl⟩ := hx
              exact ⟨⟨r, hr⟩, Fin.ext hxj⟩
            · rintro ⟨r, rfl⟩
              exact ⟨p[r.1], List.getElem_mem _, rfl⟩
          have hsorted_eq : ∀ {l₁ l₂ : List (Fin w.length)},
              l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
            intro l₁
            induction l₁ with
            | nil => intro l₂ hp _ _; exact hp.nil_eq
            | cons a t₁ ih =>
              intro l₂ hp hs1 hs2
              cases l₂ with
              | nil => exact (List.cons_ne_nil a t₁ hp.symm.nil_eq.symm).elim
              | cons b t₂ =>
                rw [List.pairwise_cons] at hs1 hs2
                have hab : a = b := by
                  have ha_mem : a ∈ b :: t₂ := hp.subset List.mem_cons_self
                  have hb_mem : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
                  rcases List.mem_cons.mp ha_mem with rfl | ha2
                  · rfl
                  · rcases List.mem_cons.mp hb_mem with rfl | hb1
                    · rfl
                    · exact absurd (lt_trans (hs2.1 a ha2) (hs1.1 b hb1)) (lt_irrefl b)
                subst hab
                exact congrArg (a :: ·) (ih hp.cons_inv hs1.2 hs2.2)
          exact hsorted_eq hperm hsort1 hsort2
        rw [hfilt_eq]
        -- Evaluate `pFin.foldr (fun j acc ↦ fPos j * acc) 1`!
        have hstep : ∀ {k : ℕ} (u : Fin k → M),
            (List.ofFn u).foldr (· * ·) 1 =
              (List.finRange k).foldr (fun r acc ↦ u r * acc) 1 := by
          intro k
          induction k with
          | zero => intro u; simp
          | succ k ih =>
            intro u
            have ih' := ih (fun i ↦ u i.succ)
            rw [List.ofFn_succ, List.foldr_cons, ih',
              List.finRange_succ, List.foldr_cons, List.foldr_map]
        have hfold_pFin : pFin.foldr (fun j acc ↦ fPos j * acc) 1 =
            (List.finRange p.length).foldr
              (fun r acc ↦ ψ (of (s[r.1]'(htD'.1.symm ▸ r.2), P₀)) * acc) 1 := by
          have h1 : pFin.foldr (fun j acc ↦ fPos j * acc) 1 =
              (pFin.map fPos).foldr (· * ·) 1 := by
            rw [List.foldr_map]
          rw [h1]
          have hmap : pFin.map fPos = List.ofFn fun r : Fin p.length ↦
              ψ (of (s[r.1]'(htD'.1.symm ▸ r.2), P₀)) := by
            apply List.ext_getElem (by simp [pFin])
            intro r hr1 hr2
            simp only [pFin, List.getElem_map, List.getElem_ofFn, fPos]
            have hget := getElem_substWord_of_pos htD ⟨r, by simpa [pFin] using hr1⟩
            have hsum := htD'.2.1 (p[r]'(by simpa [pFin] using hr1)) (List.getElem_mem _)
            dsimp only at hsum
            have hp2 : w.length - 1 - (p[r]'(by simpa [pFin] using hr1)).1 =
                (p[r]'(by simpa [pFin] using hr1)).2 := by omega
            have hpart : D.partOf ((p[r]'(by simpa [pFin] using hr1)).1,
                w.length - 1 - (p[r]'(by simpa [pFin] using hr1)).1) = P₀ := by
              rw [hp2]
              exact (FinPartition.mem_classSet D P₀ _).mp (htP _ (List.getElem_mem _))
            rw [hget, hpart]
          rw [hmap, hstep]
        rw [hfold_pFin]
        have hs_fold : hP P₀ (ofList s) = (List.finRange s.length).foldr
            (fun r acc ↦ ψ (of (s[r.1], P₀)) * acc) 1 := by
          have hs_ofFn : s = List.ofFn (fun r : Fin s.length ↦ s[r.1]) :=
            (List.ofFn_getElem (xs := s)).symm
          have hfold_hP : ∀ {m : ℕ} (g : Fin m → A),
              hP P₀ (ofList (List.ofFn g)) =
                (List.finRange m).foldr (fun r acc ↦ ψ (of (g r, P₀)) * acc) 1 := by
            intro m
            induction m with
            | zero => intro g; simp
            | succ m ih =>
              intro g
              have ih' := ih (fun i ↦ g i.succ)
              rw [List.ofFn_succ,
                show ofList (g 0 :: List.ofFn fun i ↦ g i.succ) =
                  of (g 0) * ofList (List.ofFn fun i ↦ g i.succ) from rfl,
                map_mul, ih', List.finRange_succ, List.foldr_cons, List.foldr_map]
              simp [hP]
          conv_lhs => rw [hs_ofFn]
          exact hfold_hP _
        rw [hs_fold]
        have hfold_eq : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f₁ : Fin n₁ → M) (f₂ : Fin n₂ → M),
            (∀ i : Fin n₁, f₁ i = f₂ ⟨i.1, hn ▸ i.2⟩) →
            (List.finRange n₁).foldr (fun r acc ↦ f₁ r * acc) 1 =
              (List.finRange n₂).foldr (fun r acc ↦ f₂ r * acc) 1 := by
          rintro n₁ _ rfl f₁ f₂ hf
          congr 1; funext r acc; rw [hf r]
        exact hfold_eq htD'.1.symm _ _ fun _ ↦ rfl
      have htE' : ∀ P : Fin D.numParts, hP P (ofList s) = m₀ P := htE
      rw [hfac1, hfac2, htE' P₀]
    let Q : Set (List A × ℕ × List (ℕ × ℕ)) := {q | remProd q.1 q.2.2 * m₀ P₀ ∈ S}
    have hZeq : Aset ∩ Z = lenPresMap ⁻¹' Q ∩ Z := by
      ext t
      simp only [mem_inter_iff, Aset, mem_preimage, Function.comp_apply, Q, lenPresMap]
      exact and_congr_left fun htZ ↦ by change _ ∈ S ↔ _ ∈ S; rw [hkey t htZ]
    have hQiff : lenPresMap ⁻¹' Q ∈ γu ↔ lenPresMap ⁻¹' Q ∈ γv := by
      have h1 := congrArg (fun ξ : Ultrafilter (List A × ℕ × List (ℕ × ℕ)) ↦ Q ∈ ξ) hlam
      simpa only [Ultrafilter.mem_map, eq_iff_iff] using h1
    constructor
    · intro hAu
      have h1 : Aset ∩ Z ∈ γu := Filter.inter_mem hAu hZu
      rw [hZeq] at h1
      have hQu : lenPresMap ⁻¹' Q ∈ γu := mem_of_superset h1 inter_subset_left
      have hQv : lenPresMap ⁻¹' Q ∈ γv := hQiff.mp hQu
      have h2 : lenPresMap ⁻¹' Q ∩ Z ∈ γv := Filter.inter_mem hQv hZv
      rw [← hZeq] at h2
      exact mem_of_superset h2 inter_subset_left
    · intro hAv
      have h1 : Aset ∩ Z ∈ γv := Filter.inter_mem hAv hZv
      rw [hZeq] at h1
      have hQv : lenPresMap ⁻¹' Q ∈ γv := mem_of_superset h1 inter_subset_left
      have hQu : lenPresMap ⁻¹' Q ∈ γu := hQiff.mpr hQv
      have h2 : lenPresMap ⁻¹' Q ∩ Z ∈ γu := Filter.inter_mem hQu hZu
      rw [← hZeq] at h2
      exact mem_of_superset h2 inter_subset_left
  · -- Case 2: `𝔇ᶜ ∈ γu` and `𝔇ᶜ ∈ γv`; on `𝔇ᶜ`, `substWord` is `Prod.fst` which factors via `λ`.
    have hDcu : (ValidSubstDomain A)ᶜ ∈ γu := Ultrafilter.compl_mem_iff_notMem.mpr hDu
    have hDcv : (ValidSubstDomain A)ᶜ ∈ γv :=
      Ultrafilter.compl_mem_iff_notMem.mpr (mt hD_iff.mpr hDu)
    let Q : Set (List A × ℕ × List (ℕ × ℕ)) :=
      {q | ψ (ofList (natTransduction D q.1)) ∈ S}
    have hEq : Aset ∩ (ValidSubstDomain A)ᶜ = lenPresMap ⁻¹' Q ∩ (ValidSubstDomain A)ᶜ := by
      ext t
      simp only [mem_inter_iff, mem_compl_iff, Aset, mem_preimage, Function.comp_apply,
        Q, lenPresMap]
      exact and_congr_left fun hnt ↦ by change _ ∈ S ↔ _ ∈ S; rw [substWord_of_notMem hnt]
    have hQiff : lenPresMap ⁻¹' Q ∈ γu ↔ lenPresMap ⁻¹' Q ∈ γv := by
      have h1 := congrArg (fun ξ : Ultrafilter (List A × ℕ × List (ℕ × ℕ)) ↦ Q ∈ ξ) hlam
      simpa only [Ultrafilter.mem_map, eq_iff_iff] using h1
    constructor
    · intro hAu
      have h1 : Aset ∩ (ValidSubstDomain A)ᶜ ∈ γu := Filter.inter_mem hAu hDcu
      rw [hEq] at h1
      have hQv : lenPresMap ⁻¹' Q ∈ γv := hQiff.mp (mem_of_superset h1 inter_subset_left)
      have h2 : lenPresMap ⁻¹' Q ∩ (ValidSubstDomain A)ᶜ ∈ γv := Filter.inter_mem hQv hDcv
      rw [← hEq] at h2
      exact mem_of_superset h2 inter_subset_left
    · intro hAv
      have h1 : Aset ∩ (ValidSubstDomain A)ᶜ ∈ γv := Filter.inter_mem hAv hDcv
      rw [hEq] at h1
      have hQu : lenPresMap ⁻¹' Q ∈ γu := hQiff.mpr (mem_of_superset h1 inter_subset_left)
      have h2 : lenPresMap ⁻¹' Q ∩ (ValidSubstDomain A)ᶜ ∈ γu := Filter.inter_mem hQu hDcu
      rw [← hEq] at h2
      exact mem_of_superset h2 inter_subset_left

end Soundness

section SeparationsCorollary

/-- The language `L_AND = 1*` over `Bool` (`paper_long.tex:517, 749`). -/
def langAnd : Set (List Bool) :=
  {w | ∀ b ∈ w, b = true}

/-- Membership characterization for `langAnd`. -/
@[simp]
theorem mem_langAnd_iff {w : List Bool} : w ∈ langAnd ↔ ∀ b ∈ w, b = true :=
  Iff.rfl

/-- The language `L_PARITY = (0*10*1)*0*` over `Bool` (`paper_long.tex:749`). -/
def langParity : Set (List Bool) :=
  {w | w.count true % 2 = 0}

/-- Membership characterization for `langParity`. -/
@[simp]
theorem mem_langParity_iff {w : List Bool} : w ∈ langParity ↔ w.count true % 2 = 0 :=
  Iff.rfl

/-- `L_AND ∈ (J₁ ⊡ P_arb)_Bool` (and hence in constant-size `AC⁰` and `ACC⁰`). -/
theorem langAnd_mem_blockProduct_varJ1 :
    langAnd ∈ blockProduct (monoidsToLanguages varJ1) Bool := by
  let _ : Monoid Bool :=
    { one := true
      mul := and
      mul_assoc := Bool.and_assoc
      one_mul := Bool.true_and
      mul_one := Bool.and_true }
  have hBoolJ1 : varJ1.mem Bool :=
    mem_varJ1_iff.mpr ⟨fun x y ↦ Bool.and_comm x y, fun x ↦ by cases x <;> rfl⟩
  let D : FinPartition (ℕ × ℕ) := ⟨1, fun _ ↦ ⟨0, by omega⟩⟩
  let φ : FreeMonoid (Bool × Fin 1) →* Bool := FreeMonoid.lift fun p ↦ p.1
  have hS : (φ ∘ ofList) ⁻¹' {true} ∈ (monoidsToLanguages varJ1).langs (Bool × Fin 1) :=
    mem_monoidsToLanguages_langs.mpr
      (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨Bool, ‹Monoid Bool›, inferInstance, hBoolJ1, φ,
        {true}, rfl⟩)
  have hEq : (natTransduction D) ⁻¹' ((φ ∘ ofList) ⁻¹' {true}) = langAnd := by
    ext w
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, langAnd]
    have hfold : ∀ l : List Bool, φ (ofList (l.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1)))) = true ↔
        ∀ b ∈ l, b = true := by
      intro l
      induction l with
      | nil =>
        rw [List.map_nil, ofList_nil, map_one]
        change true = true ↔ _
        simp
      | cons a tl ih =>
        rw [List.map_cons,
          show ofList ((a, (⟨0, by omega⟩ : Fin 1)) ::
              tl.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1))) =
            of (a, (⟨0, by omega⟩ : Fin 1)) *
              ofList (tl.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1)))
            from rfl, map_mul]
        change (a && φ (ofList (tl.map _))) = true ↔ _
        rw [Bool.and_eq_true, ih]
        simp
    have htau : natTransduction D w = w.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      rw [getElem_natTransduction, List.getElem_map]
    rw [htau, hfold]
    rfl
  rw [← hEq]
  exact preimage_natTransduction_mem_blockProduct D hS

/-- `L_PARITY ∈ (GCom ⊡ P_arb)_Bool` (and hence in constant-size `CC⁰` and `ACC⁰`). -/
theorem langParity_mem_blockProduct_varGCom :
    langParity ∈ blockProduct (monoidsToLanguages varGCom) Bool := by
  have _ : Finite (Multiplicative (ZMod 2)) :=
    Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hZ2 : varGCom.mem (Multiplicative (ZMod 2)) :=
    mem_varGCom_iff.mpr ⟨fun x y ↦ mul_comm x y, fun x ↦ ⟨x⁻¹, mul_inv_cancel x⟩⟩
  let D : FinPartition (ℕ × ℕ) := ⟨1, fun _ ↦ ⟨0, by omega⟩⟩
  let φ : FreeMonoid (Bool × Fin 1) →* Multiplicative (ZMod 2) :=
    FreeMonoid.lift fun p ↦ if p.1 then Multiplicative.ofAdd (1 : ZMod 2) else 1
  have hS : (φ ∘ ofList) ⁻¹' {1} ∈ (monoidsToLanguages varGCom).langs (Bool × Fin 1) :=
    mem_monoidsToLanguages_langs.mpr
      (FiniteMonoidVariety.recognizedBy_iff.mpr
        ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, hZ2, φ, {1}, rfl⟩)
  have hEq : (natTransduction D) ⁻¹' ((φ ∘ ofList) ⁻¹' {1}) = langParity := by
    ext w
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, langParity]
    have htau : natTransduction D w = w.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      rw [getElem_natTransduction, List.getElem_map]
    rw [htau]
    have hcnt : ∀ l : List Bool,
        φ (ofList (l.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1)))) =
          Multiplicative.ofAdd ((l.count true : ℕ) : ZMod 2) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons,
          show ofList ((a, (⟨0, by omega⟩ : Fin 1)) ::
              tl.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1))) =
            of (a, (⟨0, by omega⟩ : Fin 1)) *
              ofList (tl.map fun b ↦ (b, (⟨0, by omega⟩ : Fin 1)))
            from rfl, map_mul, ih]
        cases a
        · simp [φ]
        · simp only [φ, FreeMonoid.lift_eval_of, ↓reduceIte, List.count_cons_self, Nat.cast_add,
            Nat.cast_one]
          rw [← ofAdd_add, add_comm]
    have hmod2 : ∀ k : ℕ, ((k : ZMod 2) = 0) ↔ k % 2 = 0 := fun k ↦ by
      rw [← Nat.div_add_mod k 2]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add]
      have hmod_id : (2 * (k / 2) + k % 2) % 2 = k % 2 := by omega
      rw [hmod_id]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide
    rw [hcnt, show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (0 : ZMod 2) from rfl,
      Multiplicative.ofAdd.injective.eq_iff, hmod2]
    rfl
  rw [← hEq]
  exact preimage_natTransduction_mem_blockProduct D hS

/-- Pigeonhole helper: for any finite partition `D` of `ℕ × ℕ` and any positive `k ≥ 1`, there
exists a length `m ≥ k`, a class `p : Fin D.numParts`, and a strictly increasing list `pos` of
`k` positions of length `m` all belonging to `D.classSet p`. -/
private theorem exists_monochromatic_positions (D : FinPartition (ℕ × ℕ)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (m : ℕ) (p : Fin D.numParts) (pos : List (ℕ × ℕ)),
      pos.length = k ∧
      (∀ x ∈ pos, x.1 + x.2 + 1 = m) ∧
      pos.Pairwise (fun a b ↦ a.1 < b.1) ∧
      (∀ x ∈ pos, x.1 < m) ∧
      (∀ x ∈ pos, x ∈ D.classSet p) := by
  classical
  have hnum : 1 ≤ D.numParts := by
    have := (D.partOf (0, 0)).2
    omega
  let m : ℕ := D.numParts * k
  have hm : 0 < m := Nat.mul_pos hnum hk
  let f : Fin m → Fin D.numParts := fun i ↦ D.partOf (i.1, m - 1 - i.1)
  have hsum : ∑ p : Fin D.numParts, (Finset.univ.filter (fun i : Fin m ↦ f i = p)).card = m := by
    have hm_sum : ∑ _i : Fin m, (1 : ℕ) = m := by simp
    conv_rhs => rw [← hm_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  have hex : ∃ p : Fin D.numParts, k ≤ (Finset.univ.filter (fun i : Fin m ↦ f i = p)).card := by
    by_contra hlt
    push Not at hlt
    have h1 : ∑ p : Fin D.numParts, (Finset.univ.filter (fun i : Fin m ↦ f i = p)).card <
        ∑ _p : Fin D.numParts, k := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hnum⟩⟩) fun p _ ↦
        hlt p
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  obtain ⟨p, hpcard⟩ := hex
  let idxs : List (Fin m) := ((List.finRange m).filter (fun i ↦ decide (f i = p))).take k
  have hfilt_len : k ≤ ((List.finRange m).filter (fun i ↦ decide (f i = p))).length := by
    have hnd : ((List.finRange m).filter (fun i ↦ decide (f i = p))).Nodup :=
      (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    convert hpcard using 2
    ext i
    simp
  have hlen_idxs : idxs.length = k := by
    simp [idxs, Nat.min_eq_left hfilt_len]
  have hsorted : idxs.Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange m).filter _).take
  let pos : List (ℕ × ℕ) := idxs.map fun i ↦ (i.1, m - 1 - i.1)
  refine ⟨m, p, pos, by simp [pos, hlen_idxs], ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    omega
  · rw [List.pairwise_map]
    exact hsorted
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.2
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hmem := List.mem_of_mem_take hi
    rw [FinPartition.mem_classSet]
    simpa [f] using (List.mem_filter.mp hmem).2

/-- Monotonicity of `blockProduct` in the variety. -/
theorem blockProduct_mono {V₁ V₂ : FiniteMonoidVariety}
    (hle : ∀ (M : Type) [Monoid M] [Finite M], V₁.mem M → V₂.mem M)
    {A : Type} [Finite A] :
    blockProduct (monoidsToLanguages V₁) A ≤ blockProduct (monoidsToLanguages V₂) A := by
  rw [blockProduct_le_iff]
  intro D S hS
  obtain ⟨M, _, _, hM, φ, K, rfl⟩ :=
    FiniteMonoidVariety.recognizedBy_iff.mp (mem_monoidsToLanguages_langs.mp hS)
  exact preimage_natTransduction_mem_blockProduct D
    (mem_monoidsToLanguages_langs.mpr
      (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hle M hM, φ, K, rfl⟩))

/-- `L_AND ∉ (GCom ⊡ P_arb)_Bool` (`paper_long.tex:753-764`, proved via `[0^ω = 1^ω]`,
Pigeonhole, and `blockProduct_soundness`). -/
theorem langAnd_notMem_blockProduct_varGCom :
    langAnd ∉ blockProduct (monoidsToLanguages varGCom) Bool := by
  classical
  -- Build filter base on `List Bool × ℕ × List (ℕ × ℕ)`:
  -- `B_1(N) = { (1^m, n!, p) | n ≥ N, (1^m, 1^{n!}, p) ∈ 𝔇 }`
  -- `B_2(D) = ⋃ c, A* × ℕ × (D.classSet c)*`
  let S1 (N : ℕ) : Set (List Bool × ℕ × List (ℕ × ℕ)) :=
    {q | ∃ n ≥ N, q.2.1 = n.factorial ∧
      (q.1, List.replicate n.factorial true, q.2.2) ∈ ValidSubstDomain Bool ∧
      q.1 = List.replicate q.1.length true}
  let S2 (D : FinPartition (ℕ × ℕ)) : Set (List Bool × ℕ × List (ℕ × ℕ)) :=
    ⋃ c : Fin D.numParts, {q | ∀ x ∈ q.2.2, x ∈ D.classSet c}
  let ℱ : Set (Set (List Bool × ℕ × List (ℕ × ℕ))) :=
    Set.range S1 ∪ Set.range S2
  have hℱ : IsFilterBase ℱ := isFilterBase_iff.mpr fun T hT ↦ by
    -- Bound all `N` in `T ∩ range S1` and refine all partitions `D` in `T ∩ range S2`!
    let T1 : Finset (Set (List Bool × ℕ × List (ℕ × ℕ))) := T.filter (· ∈ Set.range S1)
    let T2 : Finset (Set (List Bool × ℕ × List (ℕ × ℕ))) := T.filter (· ∈ Set.range S2)
    choose getN hgetN using fun s : T1 ↦ (Finset.mem_filter.mp s.2).2
    choose getD hgetD using fun s : T2 ↦ (Finset.mem_filter.mp s.2).2
    let Nmax : ℕ := T1.attach.sup getN
    -- Common refinement of all partitions `getD s` for `s ∈ T2`!
    let RefType := ∀ s : T2, Fin (getD s).numParts
    have _ : Fintype RefType := inferInstance
    let eRef := Fintype.equivFin RefType
    let Dref : FinPartition (ℕ × ℕ) :=
      { numParts := Fintype.card RefType
        partOf := fun x ↦ eRef (fun s ↦ (getD s).partOf x) }
    obtain ⟨m, c, pos, hlen, hsum, hpair, hlt, hcls⟩ :=
      exists_monochromatic_positions Dref (Nat.factorial_pos Nmax)
    let q : List Bool × ℕ × List (ℕ × ℕ) := (List.replicate m true, Nmax.factorial, pos)
    refine ⟨q, fun s hs ↦ ?_⟩
    rcases hT hs with h1 | h2
    · have hs1 : s ∈ T1 := Finset.mem_filter.mpr ⟨hs, h1⟩
      have hsEq : S1 (getN ⟨s, hs1⟩) = s := hgetN ⟨s, hs1⟩
      rw [← hsEq]
      refine ⟨Nmax, Finset.le_sup (f := getN) (Finset.mem_attach _ ⟨s, hs1⟩), rfl, ?_,
        by simp [q]⟩
      exact mem_validSubstDomain_iff.mpr ⟨by simp [q, hlen],
        fun x hx ↦ by simpa [q] using hsum x hx, hpair,
        fun x hx ↦ by simpa [q] using hlt x hx⟩
    · have hs2 : s ∈ T2 := Finset.mem_filter.mpr ⟨hs, h2⟩
      have hsEq : S2 (getD ⟨s, hs2⟩) = s := hgetD ⟨s, hs2⟩
      rw [← hsEq]
      refine mem_iUnion.mpr ⟨(eRef.symm c) ⟨s, hs2⟩, fun x hx ↦ ?_⟩
      rw [FinPartition.mem_classSet]
      have hcx : Dref.partOf x = c := (FinPartition.mem_classSet Dref c x).mp (hcls x hx)
      have h1' : (fun s' ↦ (getD s').partOf x) = eRef.symm c := by
        rw [← hcx]; exact (eRef.symm_apply_apply _).symm
      exact congrFun h1' ⟨s, hs2⟩
  obtain ⟨μ, hμ⟩ := exists_ultrafilter_of_isFilterBase hℱ
  -- Build `γ₁` (for `1^ω`) and `γ₀` (for `0^ω`) via `isFilterBase_pullback_insert`!
  let R1 : Set (SubstTuple Bool) :=
    {t | ∃ n : ℕ, t.2.1 = List.replicate n.factorial true ∧
      t ∈ ValidSubstDomain Bool ∧ t.1 = List.replicate t.1.length true}
  let R0 : Set (SubstTuple Bool) :=
    {t | ∃ n : ℕ, t.2.1 = List.replicate n.factorial false ∧
      t ∈ ValidSubstDomain Bool ∧ t.1 = List.replicate t.1.length true}
  have hS1_mem : S1 0 ∈ μ := hμ (Or.inl ⟨0, rfl⟩)
  have hR1_img : S1 0 ⊆ lenPresMap '' R1 := by
    rintro ⟨w, k, p⟩ ⟨n, _, rfl, hD, hw⟩
    exact ⟨(w, List.replicate n.factorial true, p), ⟨n, rfl, hD, hw⟩, by simp [lenPresMap]⟩
  have hR0_img : S1 0 ⊆ lenPresMap '' R0 := by
    rintro ⟨w, k, p⟩ ⟨n, _, rfl, hD, hw⟩
    have hD' := mem_validSubstDomain_iff.mp hD
    refine ⟨(w, List.replicate n.factorial false, p), ⟨n, rfl, ?_, hw⟩, by simp [lenPresMap]⟩
    exact mem_validSubstDomain_iff.mpr ⟨by simpa using hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2⟩
  obtain ⟨γ1, hγ1⟩ := exists_ultrafilter_of_isFilterBase
    (isFilterBase_pullback_insert lenPresMap μ (mem_of_superset hS1_mem hR1_img))
  obtain ⟨γ0, hγ0⟩ := exists_ultrafilter_of_isFilterBase
    (isFilterBase_pullback_insert lenPresMap μ (mem_of_superset hS1_mem hR0_img))
  have hlam1 : γ1.map lenPresMap = μ :=
    (ultrafilterMap_eq_iff_pullback_subset lenPresMap γ1 μ).mpr ((subset_insert R1 _).trans hγ1)
  have hlam0 : γ0.map lenPresMap = μ :=
    (ultrafilterMap_eq_iff_pullback_subset lenPresMap γ0 μ).mpr ((subset_insert R0 _).trans hγ0)
  have hR1_in : R1 ∈ γ1 := hγ1 (mem_insert _ _)
  have hR0_in : R0 ∈ γ0 := hγ0 (mem_insert _ _)
  -- Verify nonempty position list (`p ≠ []`) for both `γ1` and `γ0`.
  have hne1 : {t : SubstTuple Bool | t.2.2 ≠ []} ∈ γ1 :=
    mem_of_superset hR1_in fun t ⟨n, hs, hD, _⟩ hnil ↦ by
      have := (mem_validSubstDomain_iff.mp hD).1
      rw [hs, hnil, List.length_replicate, List.length_nil] at this
      exact absurd this (Nat.ne_of_gt (Nat.factorial_pos n))
  have hne0 : {t : SubstTuple Bool | t.2.2 ≠ []} ∈ γ0 :=
    mem_of_superset hR0_in fun t ⟨n, hs, hD, _⟩ hnil ↦ by
      have := (mem_validSubstDomain_iff.mp hD).1
      rw [hs, hnil, List.length_replicate, List.length_nil] at this
      exact absurd this (Nat.ne_of_gt (Nat.factorial_pos n))
  -- Condition (3): `∃ α, betaContentPos γ1 = {α} = betaContentPos γ0`.
  have hpart1 : ∀ D : FinPartition (ℕ × ℕ),
      (⋃ c : Fin D.numParts, {t : SubstTuple Bool | ∀ x ∈ t.2.2, x ∈ D.classSet c}) ∈ γ1 := by
    intro D
    have hDμ : S2 D ∈ μ := hμ (Or.inr ⟨D, rfl⟩)
    have hpre : lenPresMap ⁻¹' S2 D ∈ γ1 := by
      rw [← hlam1] at hDμ
      exact Ultrafilter.mem_map.mp hDμ
    exact mem_of_superset hpre fun t ht ↦ by simpa [S2, lenPresMap] using ht
  obtain ⟨α, hα1⟩ := (theorem_contPos γ1 hne1).2.mpr hpart1
  have hα0 : betaContentPos γ0 = singletonCompact α := by
    rw [(theorem_contPos γ0 hne0).1]
    intro P hP
    have h1 := (theorem_contPos γ1 hne1).1 α |>.mp hα1 P hP
    have hμP : {q : List Bool × ℕ × List (ℕ × ℕ) | ∀ x ∈ q.2.2, x ∈ P} ∈ μ := by
      rw [← hlam1]; exact Ultrafilter.mem_map.mpr h1
    rw [← hlam0] at hμP
    exact Ultrafilter.mem_map.mp hμP
  -- Condition (2): `1^ω ⊆ βπ₂(γ1)` and `0^ω ⊆ βπ₂(γ0)`.
  have hcond2_1 : (FreeProfiniteMonoid.toStoneReg (profiniteOmega [true])).sets ⊆
      (γ1.map projSub).sets := by
    intro L hL
    have hreg : Language.IsRegular L := (FreeProfiniteMonoid.mem_toStoneReg.mp hL).1
    obtain ⟨n₀, hn₀⟩ := (mem_toStoneReg_profiniteOmega [true] hreg).mp hL
    have hS1_n0 : lenPresMap ⁻¹' S1 n₀ ∈ γ1 := by
      have : S1 n₀ ∈ μ := hμ (Or.inl ⟨n₀, rfl⟩)
      rw [← hlam1] at this
      exact Ultrafilter.mem_map.mp this
    refine Ultrafilter.mem_map.mpr (mem_of_superset (Filter.inter_mem hR1_in hS1_n0) ?_)
    rintro ⟨w, s, p⟩ ⟨⟨n, rfl, _, _⟩, ⟨n', hn', hfac, _, _⟩⟩
    have hflat : ∀ k : ℕ, (List.replicate k [true]).flatten = List.replicate k true := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
    change List.replicate n.factorial true ∈ L
    have hlen_eq : n.factorial = n'.factorial := by simpa [lenPresMap] using hfac
    rw [hlen_eq, ← hflat]
    exact hn₀ n' hn'
  have hcond2_0 : (FreeProfiniteMonoid.toStoneReg (profiniteOmega [false])).sets ⊆
      (γ0.map projSub).sets := by
    intro L hL
    have hreg : Language.IsRegular L := (FreeProfiniteMonoid.mem_toStoneReg.mp hL).1
    obtain ⟨n₀, hn₀⟩ := (mem_toStoneReg_profiniteOmega [false] hreg).mp hL
    have hS1_n0 : lenPresMap ⁻¹' S1 n₀ ∈ γ0 := by
      have : S1 n₀ ∈ μ := hμ (Or.inl ⟨n₀, rfl⟩)
      rw [← hlam0] at this
      exact Ultrafilter.mem_map.mp this
    refine Ultrafilter.mem_map.mpr (mem_of_superset (Filter.inter_mem hR0_in hS1_n0) ?_)
    rintro ⟨w, s, p⟩ ⟨⟨n, rfl, _, _⟩, ⟨n', hn', hfac, _, _⟩⟩
    have hflat : ∀ k : ℕ, (List.replicate k [false]).flatten = List.replicate k false := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
    change List.replicate n.factorial false ∈ L
    have hlen_eq : n.factorial = n'.factorial := by simpa [lenPresMap] using hfac
    rw [hlen_eq, ← hflat]
    exact hn₀ n' hn'
  -- Apply `blockProduct_soundness`!
  have hEq : BlockProductEq (monoidsToLanguages varGCom) Bool
      (γ0.map substWord) (γ1.map substWord) :=
    ⟨profiniteOmega [false], profiniteOmega [true], γ0, γ1, α,
      varGCom_satisfies_zeroOmega_eq_oneOmega, hlam0.trans hlam1.symm,
      hcond2_0, hcond2_1, hα0, hα1, rfl, rfl⟩
  have hsound := blockProduct_soundness varGCom_isCommutative hEq
  intro hAnd
  have hiff := (satisfiesEq_iff _ _ _).mp hsound langAnd hAnd
  -- Show `langAnd ∈ γ1.map substWord` and `langAnd ∉ γ0.map substWord`!
  have hIn1 : langAnd ∈ γ1.map substWord := by
    refine Ultrafilter.mem_map.mpr (mem_of_superset hR1_in ?_)
    rintro ⟨w, s, p⟩ ⟨n, hs, hD, hw⟩
    change s = List.replicate n.factorial true at hs
    change w = List.replicate w.length true at hw
    have hD' := mem_validSubstDomain_iff.mp hD
    change ∀ b ∈ substWord (w, s, p), b = true
    intro b hb
    rw [List.mem_iff_getElem] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    have hjw : j < w.length := by simpa using hj
    by_cases hpos : ∃ r : Fin p.length, (p[r.1]).1 = j
    · obtain ⟨r, hr⟩ := hpos
      have hget := getElem_substWord_of_pos hD r
      have : (substWord (w, s, p))[j] = s[r.1]'(hD'.1.symm ▸ r.2) := by
        simpa [hr] using hget
      rw [this]
      have hmem : s[r.1]'(hD'.1.symm ▸ r.2) ∈ List.replicate n.factorial true :=
        hs ▸ List.getElem_mem _
      exact List.eq_of_mem_replicate hmem
    · push Not at hpos
      have hnot : ∀ x ∈ p, x.1 ≠ j := fun x hx ↦ by
        rw [List.mem_iff_getElem] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        exact hpos ⟨r, hr⟩
      rw [getElem_substWord_of_not_pos hD hjw hnot]
      have hmem : w[j] ∈ List.replicate w.length true := hw ▸ List.getElem_mem _
      exact List.eq_of_mem_replicate hmem
  have hNotIn0 : langAndᶜ ∈ γ0.map substWord := by
    refine Ultrafilter.mem_map.mpr (mem_of_superset hR0_in ?_)
    rintro ⟨w, s, p⟩ ⟨n, hs, hD, _⟩
    change s = List.replicate n.factorial false at hs
    have hD' := mem_validSubstDomain_iff.mp hD
    change ¬ ∀ b ∈ substWord (w, s, p), b = true
    have hppos : 0 < p.length := by
      have := hD'.1; rw [hs] at this; simp at this
      have := Nat.factorial_pos n; omega
    have hget := getElem_substWord_of_pos hD ⟨0, hppos⟩
    have hfalse : s[0]'(hD'.1.symm ▸ hppos) = false := by
      have hmem : s[0]'(hD'.1.symm ▸ hppos) ∈ List.replicate n.factorial false :=
        hs ▸ List.getElem_mem _
      exact List.eq_of_mem_replicate hmem
    intro hall
    have hmem : (substWord (w, s, p))[(p[0]).1]'(by
        rw [length_substWord]; exact hD'.2.2.2 _ (List.getElem_mem _)) ∈
        substWord (w, s, p) :=
      List.getElem_mem _
    have ht := hall _ hmem
    rw [hget, hfalse] at ht
    exact Bool.noConfusion ht
  exact (Ultrafilter.compl_mem_iff_notMem.mp hNotIn0) ((langSatisfiesEq_iff.mp hiff).mpr hIn1)

/-- `L_PARITY ∉ (J₁ ⊡ P_arb)_Bool` (`paper_long.tex:766-774`, proved via `[110 = 100]`,
Pigeonhole, and `blockProduct_soundness`). -/
theorem langParity_notMem_blockProduct_varJ1 :
    langParity ∉ blockProduct (monoidsToLanguages varJ1) Bool := by
  classical
  let S_len3 : Set (List Bool × ℕ × List (ℕ × ℕ)) :=
    {q | q.2.1 = 3 ∧
      (q.1, [true, true, false], q.2.2) ∈ ValidSubstDomain Bool ∧
      q.1 = List.replicate q.1.length false}
  let S2 (D : FinPartition (ℕ × ℕ)) : Set (List Bool × ℕ × List (ℕ × ℕ)) :=
    ⋃ c : Fin D.numParts, {q | ∀ x ∈ q.2.2, x ∈ D.classSet c}
  let ℱ : Set (Set (List Bool × ℕ × List (ℕ × ℕ))) := insert S_len3 (Set.range S2)
  have hℱ : IsFilterBase ℱ := isFilterBase_iff.mpr fun T hT ↦ by
    let T2 : Finset (Set (List Bool × ℕ × List (ℕ × ℕ))) := T.filter (· ∈ Set.range S2)
    choose getD hgetD using fun s : T2 ↦ (Finset.mem_filter.mp s.2).2
    let RefType := ∀ s : T2, Fin (getD s).numParts
    have _ : Fintype RefType := inferInstance
    let eRef := Fintype.equivFin RefType
    let Dref : FinPartition (ℕ × ℕ) :=
      { numParts := Fintype.card RefType
        partOf := fun x ↦ eRef (fun s ↦ (getD s).partOf x) }
    obtain ⟨m, c, pos, hlen, hsum, hpair, hlt, hcls⟩ :=
      exists_monochromatic_positions Dref (k := 3) (by omega)
    let q : List Bool × ℕ × List (ℕ × ℕ) := (List.replicate m false, 3, pos)
    refine ⟨q, fun s hs ↦ ?_⟩
    rcases hT hs with rfl | h2
    · exact ⟨rfl, mem_validSubstDomain_iff.mpr ⟨by simp [q, hlen],
        fun x hx ↦ by simpa [q] using hsum x hx, hpair,
        fun x hx ↦ by simpa [q] using hlt x hx⟩, by simp [q]⟩
    · have hs2 : s ∈ T2 := Finset.mem_filter.mpr ⟨hs, h2⟩
      have hsEq : S2 (getD ⟨s, hs2⟩) = s := hgetD ⟨s, hs2⟩
      rw [← hsEq]
      refine mem_iUnion.mpr ⟨(eRef.symm c) ⟨s, hs2⟩, fun x hx ↦ ?_⟩
      rw [FinPartition.mem_classSet]
      have hcx : Dref.partOf x = c := (FinPartition.mem_classSet Dref c x).mp (hcls x hx)
      have h1' : (fun s' ↦ (getD s').partOf x) = eRef.symm c := by
        rw [← hcx]; exact (eRef.symm_apply_apply _).symm
      exact congrFun h1' ⟨s, hs2⟩
  obtain ⟨ν, hν⟩ := exists_ultrafilter_of_isFilterBase hℱ
  let S110 : Set (SubstTuple Bool) :=
    {t | t.2.1 = [true, true, false] ∧ t ∈ ValidSubstDomain Bool ∧
      t.1 = List.replicate t.1.length false}
  let S100 : Set (SubstTuple Bool) :=
    {t | t.2.1 = [true, false, false] ∧ t ∈ ValidSubstDomain Bool ∧
      t.1 = List.replicate t.1.length false}
  have h3_mem : S_len3 ∈ ν := hν (mem_insert _ _)
  have h110_img : S_len3 ⊆ lenPresMap '' S110 := by
    rintro ⟨w, _, p⟩ ⟨rfl, hD, hw⟩
    exact ⟨(w, [true, true, false], p), ⟨rfl, hD, hw⟩, rfl⟩
  have h100_img : S_len3 ⊆ lenPresMap '' S100 := by
    rintro ⟨w, _, p⟩ ⟨rfl, hD, hw⟩
    have hD' := mem_validSubstDomain_iff.mp hD
    exact ⟨(w, [true, false, false], p),
      ⟨rfl, mem_validSubstDomain_iff.mpr ⟨by simpa using hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2⟩,
        hw⟩, rfl⟩
  obtain ⟨γ110, hγ110⟩ := exists_ultrafilter_of_isFilterBase
    (isFilterBase_pullback_insert lenPresMap ν (mem_of_superset h3_mem h110_img))
  obtain ⟨γ100, hγ100⟩ := exists_ultrafilter_of_isFilterBase
    (isFilterBase_pullback_insert lenPresMap ν (mem_of_superset h3_mem h100_img))
  have hlam110 : γ110.map lenPresMap = ν :=
    (ultrafilterMap_eq_iff_pullback_subset lenPresMap γ110 ν).mpr
      ((subset_insert S110 _).trans hγ110)
  have hlam100 : γ100.map lenPresMap = ν :=
    (ultrafilterMap_eq_iff_pullback_subset lenPresMap γ100 ν).mpr
      ((subset_insert S100 _).trans hγ100)
  have hS110_in : S110 ∈ γ110 := hγ110 (mem_insert _ _)
  have hS100_in : S100 ∈ γ100 := hγ100 (mem_insert _ _)
  have hne110 : {t : SubstTuple Bool | t.2.2 ≠ []} ∈ γ110 :=
    mem_of_superset hS110_in fun t ⟨hs, hD, _⟩ hnil ↦ by
      have := (mem_validSubstDomain_iff.mp hD).1; rw [hs, hnil] at this; simp at this
  have hne100 : {t : SubstTuple Bool | t.2.2 ≠ []} ∈ γ100 :=
    mem_of_superset hS100_in fun t ⟨hs, hD, _⟩ hnil ↦ by
      have := (mem_validSubstDomain_iff.mp hD).1; rw [hs, hnil] at this; simp at this
  have hpart110 : ∀ D : FinPartition (ℕ × ℕ),
      (⋃ c : Fin D.numParts, {t : SubstTuple Bool | ∀ x ∈ t.2.2, x ∈ D.classSet c}) ∈ γ110 := by
    intro D
    have hDν : S2 D ∈ ν := hν (mem_insert_of_mem _ ⟨D, rfl⟩)
    rw [← hlam110] at hDν
    exact mem_of_superset (Ultrafilter.mem_map.mp hDν) fun t ht ↦ by
      simpa [S2, lenPresMap] using ht
  obtain ⟨α, hα110⟩ := (theorem_contPos γ110 hne110).2.mpr hpart110
  have hα100 : betaContentPos γ100 = singletonCompact α := by
    rw [(theorem_contPos γ100 hne100).1]
    intro P hP
    have h1 := (theorem_contPos γ110 hne110).1 α |>.mp hα110 P hP
    have hνP : {q : List Bool × ℕ × List (ℕ × ℕ) | ∀ x ∈ q.2.2, x ∈ P} ∈ ν := by
      rw [← hlam110]; exact Ultrafilter.mem_map.mpr h1
    rw [← hlam100] at hνP
    exact Ultrafilter.mem_map.mp hνP
  have hcond2_110 : (FreeProfiniteMonoid.toStoneReg
      (FreeProfiniteMonoid.ofWord [true, true, false])).sets ⊆ (γ110.map projSub).sets := by
    intro L hL
    have hL' : L ∈ FreeProfiniteMonoid.toStoneReg
        (FreeProfiniteMonoid.ofWord [true, true, false]) := hL
    rw [FreeProfiniteMonoid.toStoneReg_ofWord, StoneSpace.mem_ofPoint] at hL'
    exact Ultrafilter.mem_map.mpr (mem_of_superset hS110_in fun t ⟨hs, _, _⟩ ↦ by
      change t.2.1 ∈ L; rw [hs]; exact hL'.2)
  have hcond2_100 : (FreeProfiniteMonoid.toStoneReg
      (FreeProfiniteMonoid.ofWord [true, false, false])).sets ⊆ (γ100.map projSub).sets := by
    intro L hL
    have hL' : L ∈ FreeProfiniteMonoid.toStoneReg
        (FreeProfiniteMonoid.ofWord [true, false, false]) := hL
    rw [FreeProfiniteMonoid.toStoneReg_ofWord, StoneSpace.mem_ofPoint] at hL'
    exact Ultrafilter.mem_map.mpr (mem_of_superset hS100_in fun t ⟨hs, _, _⟩ ↦ by
      change t.2.1 ∈ L; rw [hs]; exact hL'.2)
  have hEq : BlockProductEq (monoidsToLanguages varJ1) Bool
      (γ110.map substWord) (γ100.map substWord) :=
    ⟨FreeProfiniteMonoid.ofWord [true, true, false],
      FreeProfiniteMonoid.ofWord [true, false, false], γ110, γ100, α,
      varJ1_satisfies_110_eq_100, hlam110.trans hlam100.symm,
      hcond2_110, hcond2_100, hα110, hα100, rfl, rfl⟩
  have hsound := blockProduct_soundness varJ1_isCommutative hEq
  intro hPar
  have hiff := (satisfiesEq_iff _ _ _).mp hsound langParity hPar
  -- Helper: count of `true` in `substWord (0^m, s, p)` equals `s.count true`!
  have hcount_subst : ∀ {w s : List Bool} {p : List (ℕ × ℕ)},
      (w, s, p) ∈ ValidSubstDomain Bool → w = List.replicate w.length false →
      (substWord (w, s, p)).count true = s.count true := by
    intro w s p hD hw
    have hD' := mem_validSubstDomain_iff.mp hD
    have hlen : (substWord (w, s, p)).length = w.length := length_substWord _
    have hcnt_fn : ∀ l : List Bool, l.count true =
        (Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = true).card := fun l ↦ by
      rw [List.count_eq_length_filter]
      have h1 : l.filter (· == true) =
          ((List.finRange l.length).filter (fun i ↦ l[i.1] == true)).map (fun i ↦ l[i.1]) := by
        conv_lhs => rw [← List.ofFn_getElem (xs := l), List.ofFn_eq_map, List.filter_map]
        rfl
      rw [h1, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    rw [hcnt_fn, hcnt_fn]
    symm
    refine Finset.card_bij
      (fun r _ ↦ ⟨(p[r.1]'(hD'.1 ▸ r.2)).1, by
        rw [hlen]; exact hD'.2.2.2 _ (List.getElem_mem _)⟩) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hget := getElem_substWord_of_pos hD ⟨r.1, hD'.1 ▸ r.2⟩
      simpa [hr] using hget
    · intro r₁ _ r₂ _ heq
      have hv : (p[r₁.1]'(hD'.1 ▸ r₁.2)).1 = (p[r₂.1]'(hD'.1 ▸ r₂.2)).1 := congrArg Fin.val heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · have hlt := List.pairwise_iff_getElem.mp hD'.2.2.1 r₁.1 r₂.1 (hD'.1 ▸ r₁.2) (hD'.1 ▸ r₂.2) h
        dsimp only at hlt hv
        omega
      · have hlt := List.pairwise_iff_getElem.mp hD'.2.2.1 r₂.1 r₁.1 (hD'.1 ▸ r₂.2) (hD'.1 ▸ r₁.2) h
        dsimp only at hlt hv
        omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjw : j.1 < w.length := hlen ▸ j.2
      have hexp : ∃ r : Fin p.length, (p[r.1]).1 = j.1 := by
        by_contra hnot
        push Not at hnot
        have hnot' : ∀ x ∈ p, x.1 ≠ j.1 := fun x hx ↦ by
          rw [List.mem_iff_getElem] at hx
          obtain ⟨r, hr, rfl⟩ := hx
          exact hnot ⟨r, hr⟩
        have hget := getElem_substWord_of_not_pos hD hjw hnot'
        have hmem : w[j.1] ∈ List.replicate w.length false := hw ▸ List.getElem_mem _
        have hf := List.eq_of_mem_replicate hmem
        rw [hget, hf] at hj
        exact Bool.noConfusion hj
      obtain ⟨r, hr⟩ := hexp
      refine ⟨⟨r.1, hD'.1.symm ▸ r.2⟩, ?_, Fin.ext hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hget := getElem_substWord_of_pos hD r
      have hjeq : (substWord (w, s, p))[(p[r.1]).1]'(by
          rw [hlen]; exact hD'.2.2.2 _ (List.getElem_mem _)) = true := by
        simpa [hr] using hj
      rw [hget] at hjeq
      exact hjeq
  have hIn110 : langParity ∈ γ110.map substWord := by
    refine Ultrafilter.mem_map.mpr (mem_of_superset hS110_in ?_)
    rintro ⟨w, s, p⟩ ⟨hs, hD, hw⟩
    change s = [true, true, false] at hs
    change w = List.replicate w.length false at hw
    change (substWord (w, s, p)).count true % 2 = 0
    rw [hcount_subst hD hw, hs]
    decide
  have hNotIn100 : langParityᶜ ∈ γ100.map substWord := by
    refine Ultrafilter.mem_map.mpr (mem_of_superset hS100_in ?_)
    rintro ⟨w, s, p⟩ ⟨hs, hD, hw⟩
    change s = [true, false, false] at hs
    change w = List.replicate w.length false at hw
    change ¬ ((substWord (w, s, p)).count true % 2 = 0)
    rw [hcount_subst hD hw, hs]
    decide
  exact (Ultrafilter.compl_mem_iff_notMem.mp hNotIn100) ((langSatisfiesEq_iff.mp hiff).mp hIn110)

/-- Corollary (`paper_long.tex:744-747`): constant-size `CC⁰` (`varGCom`) and constant-size
`AC⁰` (`varJ1`) are both strictly contained in constant-size `ACC⁰` (for both `varJ1JoinGCom`
and `varCom`), and constant-size `CC⁰` and constant-size `AC⁰` are incomparable. Stated both
for the block-product language classes and for `InConstSizeCircuits`. -/
theorem corollary_constSize_separations :
    let CC0 := InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varGCom))
    let AC0 := InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varJ1))
    let ACC0_gen := InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varJ1JoinGCom))
    let ACC0_com := InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varCom))
    CC0 ⊂ ACC0_gen ∧ AC0 ⊂ ACC0_gen ∧
    CC0 ⊂ ACC0_com ∧ AC0 ⊂ ACC0_com ∧
    ¬ (CC0 ⊆ AC0) ∧ ¬ (AC0 ⊆ CC0) := by
  have hCC : InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varGCom)) =
      (blockProduct (monoidsToLanguages varGCom) Bool : Set (Set (List Bool))) :=
    lem_taucircuit_iff varGCom_isCommutative varGCom_hasNonInvolution
  have hAC : InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varJ1)) =
      (blockProduct (monoidsToLanguages varJ1) Bool : Set (Set (List Bool))) :=
    lem_taucircuit_iff varJ1_isCommutative varJ1_hasNonInvolution
  have hACC_gen : InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varJ1JoinGCom)) =
      (blockProduct (monoidsToLanguages varJ1JoinGCom) Bool : Set (Set (List Bool))) :=
    lem_taucircuit_iff varJ1JoinGCom_isCommutative varJ1JoinGCom_hasNonInvolution
  have hACC_com : InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varCom)) =
      (blockProduct (monoidsToLanguages varCom) Bool : Set (Set (List Bool))) :=
    lem_taucircuit_iff varCom_isCommutative varCom_hasNonInvolution
  have hGCom_sub_gen : blockProduct (monoidsToLanguages varGCom) Bool ≤
      blockProduct (monoidsToLanguages varJ1JoinGCom) Bool :=
    blockProduct_mono fun M _ _ hM ↦ by
      rw [mem_varGCom_iff] at hM
      refine mem_varJ1JoinGCom_iff.mpr ⟨hM.1, fun x ↦ ?_⟩
      have _ : Fintype M := Fintype.ofFinite M
      have hfac := (pow_factorial_const_of_finite x).2
      obtain ⟨y, hy⟩ := hM.2 x
      have hx1 : x ^ (Fintype.card M).factorial = 1 := by
        have hxy : x ^ (Fintype.card M).factorial * y ^ (Fintype.card M).factorial = 1 := by
          clear hfac
          induction (Fintype.card M).factorial with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, pow_succ]
            calc
              x ^ k * x * (y ^ k * y) = (x ^ k * y ^ k) * (x * y) := by
                simp only [mul_assoc]
                congr 1
                rw [← mul_assoc x, hM.1 x (y ^ k), mul_assoc]
              _ = 1 * 1 := by rw [ih, hy]
              _ = 1 := one_mul 1
        calc
          x ^ (Fintype.card M).factorial =
              x ^ (Fintype.card M).factorial * 1 := (mul_one _).symm
          _ = x ^ (Fintype.card M).factorial *
                (x ^ (Fintype.card M).factorial * y ^ (Fintype.card M).factorial) := by
              rw [hxy]
          _ = (x ^ (Fintype.card M).factorial * x ^ (Fintype.card M).factorial) *
                y ^ (Fintype.card M).factorial := (mul_assoc _ _ _).symm
          _ = x ^ (Fintype.card M).factorial * y ^ (Fintype.card M).factorial := by
              rw [hfac]
          _ = 1 := hxy
      exact ⟨(Fintype.card M).factorial, Nat.factorial_pos _,
        by rw [pow_succ, hx1, one_mul]⟩
  have hJ1_sub_gen : blockProduct (monoidsToLanguages varJ1) Bool ≤
      blockProduct (monoidsToLanguages varJ1JoinGCom) Bool :=
    blockProduct_mono fun _ _ _ hM ↦ by
      rw [mem_varJ1_iff] at hM
      exact mem_varJ1JoinGCom_iff.mpr ⟨hM.1, fun x ↦ ⟨1, one_pos, hM.2 x⟩⟩
  have hgen_sub_com : blockProduct (monoidsToLanguages varJ1JoinGCom) Bool ≤
      blockProduct (monoidsToLanguages varCom) Bool :=
    blockProduct_mono fun _ _ _ hM ↦ mem_varCom_iff.mpr (mem_varJ1JoinGCom_iff.mp hM).1
  dsimp only
  rw [hCC, hAC, hACC_gen, hACC_com]
  refine ⟨⟨hGCom_sub_gen, fun hrev ↦ langAnd_notMem_blockProduct_varGCom
      (hrev (hJ1_sub_gen langAnd_mem_blockProduct_varJ1))⟩,
    ⟨hJ1_sub_gen, fun hrev ↦ langParity_notMem_blockProduct_varJ1
      (hrev (hGCom_sub_gen langParity_mem_blockProduct_varGCom))⟩,
    ⟨hGCom_sub_gen.trans hgen_sub_com, fun hrev ↦ langAnd_notMem_blockProduct_varGCom
      (hrev (hgen_sub_com (hJ1_sub_gen langAnd_mem_blockProduct_varJ1)))⟩,
    ⟨hJ1_sub_gen.trans hgen_sub_com, fun hrev ↦ langParity_notMem_blockProduct_varJ1
      (hrev (hgen_sub_com (hGCom_sub_gen langParity_mem_blockProduct_varGCom)))⟩,
    fun hsub ↦ langParity_notMem_blockProduct_varJ1 (hsub langParity_mem_blockProduct_varGCom),
    fun hsub ↦ langAnd_notMem_blockProduct_varGCom (hsub langAnd_mem_blockProduct_varJ1)⟩

end SeparationsCorollary

end Papers.arxiv_1510_04849
