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

public import Papers.arxiv_1505_02691.Defs

import Mathlib.Tactic.FinCases

/-!
# Orbit Extensions and Boundary Class Reduction (`arXiv:1505.02691`)

This module formalizes the first half of Section 2 of Miguel Couceiro, Lucien Haddad, Maurice
Pouzet, and Karsten Schölzel, *Hereditarily rigid relations* (`arXiv:1505.02691`,
`arXiv:1505.02691v1`, `main.tex` L299–363):

1. **Orbit extension and arity lower bound**: defines $Orb_{<\ell}(\rho)$ (`orbLT`) and
   $\hat{\rho} := \rho \cup Orb_{<\ell}(\rho)$ (`hatRel`), proves the unconditional parts of
   Lemma 8, formalizes explicit counterexamples and exact repairs for item (1),
   and deduces Corollary 9 ($h \ge \ell$ for hereditarily $\ell$-rigid relations on
   $\mathbf{k}$ with $2 \le k$ and $1 \le \ell \le k$).
2. **Boundary class $\Psi_\ell(\alpha)$ and $\ell$-domain reduction**: defines $\Psi_\ell(\alpha)$
   (`psiClass`), proves the domain-witness property (Lemma 10,
   `exists_mem_tupleImage_eq_domFinset`), the $\ell$-element domain subfunction reduction
   (Lemma 11, `mem_omegaLT_of_subfunction_card_eq`), and the disjointness characterization
   (Theorem 12, `isHereditarilyLRigid_iff_disjoint_psiClass`).

## Main declarations

- `orbLT`, `hatRel`, `unaryPPol_subset_unaryPPol_hatRel`,
  `not_omegaLT_subset_unaryPPol_hatRel_counterexample`,
  `not_omegaLT_subset_unaryPPol_hatRel_diag_counterexample`,
  `omegaLT_union_unaryPPol_subset_betaLT_union`, `omegaLT_union_unaryPPol_subset_hatRel_iff`,
  `omegaLT_two_union_unaryPPol_subset_hatRel_of_exists_diag`,
  `hatRel_eq_self_of_isHereditarilyLRigid`,
  `unaryPPol_subset_omegaLT_of_hatRel_isHereditarilyLRigid`, `unaryPPol_eq_univ_of_lt`,
  `le_arity_of_isHereditarilyLRigid`: orbit closure, statement-discrepancy counterexamples and
  repairs, and arity lower bound.
- `psiClass`, `mem_psiClass_iff_injOn`, `exists_mem_tupleImage_eq_domFinset`,
  `mem_omegaLT_of_subfunction_card_eq`, `isHereditarilyLRigid_iff_disjoint_psiClass`,
  `isHereditarilyLRigid_iff_inter_psiClass_eq_empty`: $\Psi_\ell(\alpha)$ boundary characterization.

## Source correspondence

From `main.tex` (`arXiv:1505.02691v1`):
- Section 2, Lemma 8 (L299–308): `orbLT`, `hatRel`,
  `unaryPPol_subset_unaryPPol_hatRel`, `hatRel_eq_self_of_isHereditarilyLRigid`,
  `unaryPPol_subset_omegaLT_of_hatRel_isHereditarilyLRigid`, `unaryPPol_eq_univ_of_lt`,
  `omegaLT_union_unaryPPol_subset_betaLT_union`, `omegaLT_union_unaryPPol_subset_hatRel_iff`,
  `omegaLT_two_union_unaryPPol_subset_hatRel_of_exists_diag`.
- Section 2, Corollary 9 (L312–314): `le_arity_of_isHereditarilyLRigid`.
- Section 2, Definition of $\Psi_\ell(\mathbf{k})$ (L317–319): `psiClass`, `mem_psiClass_iff_injOn`.
- Section 2, Lemma 10 (L321–330): `exists_mem_tupleImage_eq_domFinset`.
- Section 2, Lemma 11 (L336–355): `mem_omegaLT_of_subfunction_card_eq`.
- Section 2, Theorem 12 (L358–363): `isHereditarilyLRigid_iff_disjoint_psiClass`,
  `isHereditarilyLRigid_iff_inter_psiClass_eq_empty`.

## Formalization notes

**Lemma 8(1) (`main.tex` L301)**: Claims
$\Omega_{<\ell}(\mathbf{k}) \cup \mathrm{pPol}^{(1)}\rho \subseteq \mathrm{pPol}^{(1)}\hat{\rho}$
for $\hat{\rho} = \rho \cup Orb_{<\ell}(\rho)$. While
$\mathrm{pPol}^{(1)}\rho \subseteq \mathrm{pPol}^{(1)}\hat{\rho}$ holds unconditionally
(`unaryPPol_subset_unaryPPol_hatRel`),
$\Omega_{<\ell}(\mathbf{k}) \subseteq \mathrm{pPol}^{(1)}\hat{\rho}$ can fail both when
$\beta_{<\ell}^h(\mathbf{k}) \cap \rho = \emptyset$
(`not_omegaLT_subset_unaryPPol_hatRel_counterexample`) and when $\rho$ contains the full constant
diagonal (`not_omegaLT_subset_unaryPPol_hatRel_diag_counterexample`). The inclusion holds
unconditionally with $\rho \cup \beta_{<\ell}^h(\mathbf{k})$ in place of $\hat{\rho}$
(`omegaLT_union_unaryPPol_subset_betaLT_union`), and for $\hat{\rho}$ iff every $(<\ell)$-image
unary output of $\rho$ lies in $\hat{\rho}$ (`omegaLT_union_unaryPPol_subset_hatRel_iff`). See
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1505_02691

open Finset UniversalAlgebra

section OrbitExtension

private theorem tupleImage_subset_dom {α : Type*} {h : ℕ} {x y : Fin h → α} {f : α →. α}
    (hy : ∀ r : Fin h, y r ∈ f (x r)) : (tupleImage x : Set α) ⊆ f.Dom := by
  intro a ha
  obtain ⟨r, rfl⟩ := (mem_tupleImage x a).mp (Finset.mem_coe.mp ha)
  exact (PFun.mem_dom f (x r)).mpr ⟨y r, hy r⟩

private theorem mem_restrict_tupleImage {α : Type*} {h : ℕ} {x y : Fin h → α} {f : α →. α}
    (hs : (tupleImage x : Set α) ⊆ f.Dom) (hy : ∀ r : Fin h, y r ∈ f (x r)) (r : Fin h) :
    y r ∈ f.restrict hs (x r) :=
  (PFun.mem_restrict hs (x r) (y r)).mpr
    ⟨Finset.mem_coe.mpr ((mem_tupleImage x (x r)).mpr ⟨r, rfl⟩), hy r⟩

/-- The orbit extension $Orb_{<\ell}(\rho)$ consisting of all unary partial-function images of
tuples in $\beta_{<\ell}^h(\alpha) \cap \rho$. -/
def orbLT (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Set (Fin h → α) :=
  {y | ∃ i ∈ betaLT l h α ∩ ρ, ∃ f : α →. α, ∀ r : Fin h, y r ∈ f (i r)}

/-- Membership characterization for `orbLT`. -/
theorem mem_orbLT_iff (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (y : Fin h → α) :
    y ∈ orbLT l ρ ↔ ∃ i ∈ betaLT l h α ∩ ρ, ∃ f : α →. α, ∀ r : Fin h, y r ∈ f (i r) := by
  rfl

/-- The orbit-closed relation $\hat{\rho} := \rho \cup Orb_{<\ell}(\rho)$. -/
def hatRel (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Set (Fin h → α) :=
  ρ ∪ orbLT l ρ

@[simp]
theorem mem_hatRel_iff (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (y : Fin h → α) :
    y ∈ hatRel l ρ ↔ y ∈ ρ ∨ y ∈ orbLT l ρ := by
  rfl

/-- Any unary partial polymorphism of `ρ` also preserves `hatRel l ρ`. -/
theorem unaryPPol_subset_unaryPPol_hatRel (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    Set.unaryPPol ρ ⊆ Set.unaryPPol (hatRel l ρ) := by
  intro f hf
  rw [Set.mem_unaryPPol_iff] at hf ⊢
  intro x y hx hy
  rcases hx with hxρ | ⟨i, hi, g, hgi⟩
  · exact Or.inl (hf x y hxρ hy)
  · exact Or.inr ⟨i, hi, fun a => (g a).bind f, fun r => Part.mem_bind_iff.mpr ⟨x r, hgi r, hy r⟩⟩

/-- Counterexample showing that `omegaLT 2 (Fin 3) ⊆ Set.unaryPPol (hatRel 2 ρ)` can fail when
`betaLT 2 2 (Fin 3) ∩ ρ = ∅`. -/
theorem not_omegaLT_subset_unaryPPol_hatRel_counterexample :
    ∃ ρ : Set (Fin 2 → Fin 3),
      ρ.Nonempty ∧ ¬ (omegaLT 2 (Fin 3) ⊆ Set.unaryPPol (hatRel 2 ρ)) := by
  let ρ : Set (Fin 2 → Fin 3) := {![0, 1]}
  refine ⟨ρ, ⟨![0, 1], rfl⟩, fun hsub => ?_⟩
  have hconst_mem : (PFun.pure (2 : Fin 3) : Fin 3 →. Fin 3) ∈ omegaLT 2 (Fin 3) := by
    rw [mem_omegaLT_iff]
    have hle := (ranFinset_subsingleton_iff _).mpr (PFun.isConst_pure (2 : Fin 3))
    exact Or.inr (by omega)
  have hout : (![2, 2] : Fin 2 → Fin 3) ∈ hatRel 2 ρ :=
    (Set.mem_unaryPPol_iff (hatRel 2 ρ) (PFun.pure (2 : Fin 3))).mp (hsub hconst_mem)
      ![0, 1] ![2, 2] (Or.inl rfl) fun r => by fin_cases r <;> simp [PFun.pure]
  rcases hout with h1 | ⟨i, ⟨hi_lt, hi_mem⟩, _, _⟩
  · have h0 := congrFun h1 0; simp at h0
  · change i = ![0, 1] at hi_mem; subst hi_mem
    have hcard : tupleCard (![0, 1] : Fin 2 → Fin 3) = 2 :=
      (tupleCard_eq_arity_iff_injective _).mpr fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all
    rw [mem_betaLT_iff, hcard] at hi_lt; omega

/-- Counterexample showing that `omegaLT 3 (Fin 3) ⊆ Set.unaryPPol (hatRel 3 ρ)` can fail even
when `ρ` contains the full constant diagonal. -/
theorem not_omegaLT_subset_unaryPPol_hatRel_diag_counterexample :
    ∃ ρ : Set (Fin 3 → Fin 3),
      (∀ c : Fin 3, (fun _ : Fin 3 => c) ∈ ρ) ∧
        ¬ (omegaLT 3 (Fin 3) ⊆ Set.unaryPPol (hatRel 3 ρ)) := by
  let ρ : Set (Fin 3 → Fin 3) := {x | (∃ c : Fin 3, x = fun _ => c) ∨ x = ![0, 1, 2]}
  refine ⟨ρ, fun c => Or.inl ⟨c, rfl⟩, fun hsub => ?_⟩
  let f : Fin 3 →. Fin 3 := PFun.lift ![0, 0, 1]
  have hf_omega : f ∈ omegaLT 3 (Fin 3) := by
    rw [mem_omegaLT_iff]
    have hsub_ran : ranFinset f ⊆ ({0, 1} : Finset (Fin 3)) := fun b hb => by
      rcases (mem_ranFinset f b).mp hb with ⟨a, ha⟩
      simp only [f, PFun.coe_val, Part.mem_some_iff] at ha
      subst ha; fin_cases a <;> simp
    have hle := (Finset.card_le_card hsub_ran).trans Finset.card_le_two
    exact Or.inr (by omega)
  have hout : (![0, 0, 1] : Fin 3 → Fin 3) ∈ hatRel 3 ρ :=
    (Set.mem_unaryPPol_iff (hatRel 3 ρ) f).mp (hsub hf_omega) ![0, 1, 2] ![0, 0, 1]
      (Or.inl (Or.inr rfl)) fun r => by fin_cases r <;> simp [f, PFun.coe_val]
  rcases hout with (⟨c, hc⟩ | h_id) | ⟨i, ⟨hi_lt, hi_mem⟩, g, hgi⟩
  · have h0 : (0 : Fin 3) = c := congrFun hc 0
    have h2 : (1 : Fin 3) = c := congrFun hc 2
    rw [← h0] at h2; exact absurd h2 (by decide)
  · have h1 : (0 : Fin 3) = 1 := congrFun h_id 1
    exact absurd h1 (by decide)
  · rcases hi_mem with ⟨c, rfl⟩ | rfl
    · have h0 : (0 : Fin 3) ∈ g c := hgi 0
      have h2 : (1 : Fin 3) ∈ g c := hgi 2
      exact absurd (Part.mem_unique h0 h2) (by decide)
    · have hcard : tupleCard (![0, 1, 2] : Fin 3 → Fin 3) = 3 :=
        (tupleCard_eq_arity_iff_injective _).mpr fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp_all
      rw [mem_betaLT_iff, hcard] at hi_lt; omega

/-- Every unary partial polymorphism in `omegaLT l α ∪ Set.unaryPPol ρ` preserves
`ρ ∪ betaLT l h α`. -/
theorem omegaLT_union_unaryPPol_subset_betaLT_union (l : ℕ) {α : Type*} [Fintype α] {h : ℕ}
    (ρ : Set (Fin h → α)) :
    omegaLT l α ∪ Set.unaryPPol ρ ⊆ Set.unaryPPol (ρ ∪ betaLT l h α) := by
  classical
  intro f hf
  rw [Set.mem_unaryPPol_iff]
  intro x y hx hy
  rcases hf with homega | hpol
  · rcases (mem_omegaLT_iff l f).mp homega with hsub | hcard
    · exact (Set.mem_unaryPPol_iff _ f).mp (Set.unaryPPol_sub_id (ρ ∪ betaLT l h α) hsub) x y hx hy
    · refine Or.inr ((mem_betaLT_iff y).mpr ?_)
      have hsub_ran : tupleImage y ⊆ ranFinset f := fun b hb => by
        obtain ⟨r, rfl⟩ := (mem_tupleImage y b).mp hb
        exact (mem_ranFinset f (y r)).mpr ⟨x r, hy r⟩
      rw [tupleCard_def]; exact (Finset.card_le_card hsub_ran).trans_lt hcard
  · rcases hx with hxρ | hxlt
    · exact Or.inl ((Set.mem_unaryPPol_iff ρ f).mp hpol x y hxρ hy)
    · refine Or.inr ((mem_betaLT_iff y).mpr ?_)
      let g : α → α := fun a => if h : a ∈ f.Dom then (f a).get h else a
      have hy_eq : y = g ∘ x := funext fun r => by
        have hdom : x r ∈ f.Dom := (PFun.mem_dom f (x r)).mpr ⟨y r, hy r⟩
        simp only [Function.comp_apply, g, hdom, ↓reduceDIte]
        exact (Part.mem_unique (Part.get_mem hdom) (hy r)).symm
      rw [hy_eq]; exact (tupleCard_comp_le g x).trans_lt ((mem_betaLT_iff x).mp hxlt)

/-- Necessary and sufficient condition for `omegaLT l α ∪ Set.unaryPPol ρ` to preserve
`hatRel l ρ`. -/
theorem omegaLT_union_unaryPPol_subset_hatRel_iff (l : ℕ) {α : Type*} [Fintype α] {h : ℕ}
    (ρ : Set (Fin h → α)) :
    omegaLT l α ∪ Set.unaryPPol ρ ⊆ Set.unaryPPol (hatRel l ρ) ↔
      ∀ (f : α →. α), #(ranFinset f) < l →
        ∀ (x y : Fin h → α), x ∈ ρ → (∀ r : Fin h, y r ∈ f (x r)) → y ∈ hatRel l ρ := by
  refine ⟨fun hsub f hcard x y hx hy => ?_, fun hcond => ?_⟩
  · have hf_pol := hsub (Or.inl ((mem_omegaLT_iff l f).mpr (Or.inr hcard)))
    exact (Set.mem_unaryPPol_iff (hatRel l ρ) f).mp hf_pol x y (Or.inl hx) hy
  · refine Set.union_subset (fun f hf => ?_) (unaryPPol_subset_unaryPPol_hatRel l ρ)
    rcases (mem_omegaLT_iff l f).mp hf with hsub | hcard
    · exact Set.unaryPPol_sub_id (hatRel l ρ) hsub
    · rw [Set.mem_unaryPPol_iff]
      intro x y hx hy
      rcases hx with hxρ | ⟨i, hi, g, hgi⟩
      · exact hcond f hcard x y hxρ hy
      · refine Or.inr ⟨i, hi, fun a => (g a).bind f, fun r => ?_⟩
        exact Part.mem_bind_iff.mpr ⟨x r, hgi r, hy r⟩

/-- For `l = 2` and `1 ≤ h`, existence of at least one constant diagonal tuple in `ρ` suffices
for `omegaLT 2 α ∪ Set.unaryPPol ρ ⊆ Set.unaryPPol (hatRel 2 ρ)`. -/
theorem omegaLT_two_union_unaryPPol_subset_hatRel_of_exists_diag {α : Type*} [Fintype α] {h : ℕ}
    (hh : 1 ≤ h) {ρ : Set (Fin h → α)} (hdiag : ∃ c : α, (fun _ : Fin h => c) ∈ ρ) :
    omegaLT 2 α ∪ Set.unaryPPol ρ ⊆ Set.unaryPPol (hatRel 2 ρ) := by
  rw [omegaLT_union_unaryPPol_subset_hatRel_iff]
  intro f hcard x y _ hy
  obtain ⟨c, hc⟩ := hdiag
  let r₀ : Fin h := ⟨0, by omega⟩
  have hconst : PFun.IsConst f := (ranFinset_subsingleton_iff f).mp (by omega)
  have hy_const : y = fun _ : Fin h => y r₀ := funext fun r =>
    (PFun.isConst_iff f).mp hconst (x r) (y r) (x r₀) (y r₀) (hy r) (hy r₀)
  refine Or.inr ⟨fun _ => c, ⟨(mem_betaLT_iff _).mpr ?_, hc⟩, PFun.pure (y r₀), fun r => ?_⟩
  · have hsub : tupleImage (fun _ : Fin h => c) ⊆ ({c} : Finset α) := fun a ha => by
      obtain ⟨r, rfl⟩ := (mem_tupleImage _ a).mp ha
      exact Finset.mem_singleton_self c
    have hle := (Finset.card_le_card hsub).trans (by simp : #({c} : Finset α) ≤ 1)
    rw [tupleCard_def]; omega
  · rw [hy_const]; exact Part.mem_some_iff.mpr rfl

/-- If `ρ` is hereditarily `l`-rigid, then `hatRel l ρ = ρ`. -/
theorem hatRel_eq_self_of_isHereditarilyLRigid {l : ℕ} {α : Type*} [Fintype α] {h : ℕ}
    {ρ : Set (Fin h → α)} (hrig : IsHereditarilyLRigid l ρ) :
    hatRel l ρ = ρ := by
  refine Set.Subset.antisymm (fun y hy => ?_) Set.subset_union_left
  rcases hy with hyρ | ⟨i, ⟨hilt, hiρ⟩, f, hfi⟩
  · exact hyρ
  · let hs := tupleImage_subset_dom hfi
    let f' : α →. α := f.restrict hs
    have hf'_omega : f' ∈ omegaLT l α := by
      rw [mem_omegaLT_iff]
      refine Or.inr ((card_ranFinset_le_card_domFinset f').trans_lt ?_)
      rw [domFinset_restrict, ← tupleCard_def]; exact (mem_betaLT_iff i).mp hilt
    have hf'_pol : f' ∈ Set.unaryPPol ρ := by
      rw [(isHereditarilyLRigid_def l ρ).mp hrig]; exact hf'_omega
    exact (Set.mem_unaryPPol_iff ρ f').mp hf'_pol i y hiρ (mem_restrict_tupleImage hs hfi)

/-- If `hatRel l ρ` is hereditarily `l`-rigid, then `Set.unaryPPol ρ ⊆ omegaLT l α`. -/
theorem unaryPPol_subset_omegaLT_of_hatRel_isHereditarilyLRigid {l : ℕ} {α : Type*} [Fintype α]
    {h : ℕ} {ρ : Set (Fin h → α)} (hrig : IsHereditarilyLRigid l (hatRel l ρ)) :
    Set.unaryPPol ρ ⊆ omegaLT l α := by
  exact (unaryPPol_subset_unaryPPol_hatRel l ρ).trans
    ((isHereditarilyLRigid_def l (hatRel l ρ)).mp hrig).subset

/-- If `h < l` and `omegaLT l α ⊆ Set.unaryPPol ρ`, then every unary partial function on `α`
preserves `ρ`. -/
theorem unaryPPol_eq_univ_of_lt {l : ℕ} {α : Type*} [Fintype α] {h : ℕ}
    {ρ : Set (Fin h → α)} (hhl : h < l) (hsub : omegaLT l α ⊆ Set.unaryPPol ρ) :
    Set.unaryPPol ρ = Set.univ := by
  refine Set.eq_univ_of_forall fun f => (Set.mem_unaryPPol_iff ρ f).mpr fun x y hx hy => ?_
  let hs := tupleImage_subset_dom hy
  let f' : α →. α := f.restrict hs
  have hf'_omega : f' ∈ omegaLT l α := by
    rw [mem_omegaLT_iff]
    refine Or.inr ((card_ranFinset_le_card_domFinset f').trans_lt ?_)
    rw [domFinset_restrict, ← tupleCard_def]; exact (tupleCard_le_arity x).trans_lt hhl
  exact (Set.mem_unaryPPol_iff ρ f').mp (hsub hf'_omega) x y hx (mem_restrict_tupleImage hs hy)

/-- Any hereditarily `l`-rigid `h`-ary relation on `Fin k` (`k ≥ 2`, `1 ≤ l ≤ k`) has arity
`l ≤ h`. -/
theorem le_arity_of_isHereditarilyLRigid {k l h : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ k)
    {ρ : Set (Fin h → Fin k)} (hrig : IsHereditarilyLRigid l ρ) :
    l ≤ h := by
  classical
  by_contra hlt
  push Not at hlt
  have hrig_eq := (isHereditarilyLRigid_def l ρ).mp hrig
  have huniv : Set.unaryPPol ρ = Set.univ := unaryPPol_eq_univ_of_lt hlt hrig_eq.superset
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := fun h_eq => by
    have := congrArg Fin.val h_eq; simp [a, b] at this
  let s : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.val < l
  have hs_card : #s = l := by
    have himg : s = Finset.univ.image (Fin.castLE hlk) := by
      ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => ?_⟩
      rw [← hj]; exact j.isLt
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hlk), Finset.card_fin]
  let σ : Equiv.Perm (Fin k) := Equiv.swap a b
  let f : Fin k →. Fin k := PFun.res σ s
  have hf_omega : f ∈ omegaLT l (Fin k) := by rw [← hrig_eq, huniv]; trivial
  rcases (mem_omegaLT_iff l f).mp hf_omega with hsub | hran
  · have ha_mem : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [a]; omega⟩
    have hfa : b ∈ f a := (PFun.mem_res σ s a b).mpr
      ⟨Finset.mem_coe.mpr ha_mem, Equiv.swap_apply_left a b⟩
    have hid := (PFun.isSubfunction_def f (PFun.id (Fin k))).mp hsub a b hfa
    simp only [PFun.id_apply, Part.mem_some_iff] at hid
    exact hab hid.symm
  · have hran_eq : ranFinset f = s.image σ := by
      ext y; simp only [mem_ranFinset, PFun.ran, Set.mem_ofPred_eq, f, PFun.mem_res, Finset.mem_coe,
        Finset.mem_image]
    rw [hran_eq, Finset.card_image_of_injective _ σ.injective, hs_card] at hran
    omega

end OrbitExtension

section PsiClassAndKeyLemmas

/-- The class $\Psi_\ell(\alpha)$ of unary partial functions on `α` with domain of size `l` that do
not lie in $\Omega_{<\ell}(\alpha)$. -/
def psiClass (l : ℕ) (α : Type*) [Fintype α] : Set (α →. α) :=
  {f | #(domFinset f) = l ∧ f ∉ omegaLT l α}

@[simp]
theorem mem_psiClass_iff (l : ℕ) (α : Type*) [Fintype α] (f : α →. α) :
    f ∈ psiClass l α ↔ #(domFinset f) = l ∧ f ∉ omegaLT l α := by
  rfl

/-- `f ∈ psiClass l α` iff `f` has domain size `l`, range size `l`, and is not a subfunction of
the identity map. -/
theorem mem_psiClass_iff_injOn {l : ℕ} {α : Type*} [Fintype α] (f : α →. α) :
    f ∈ psiClass l α ↔
      #(domFinset f) = l ∧ ¬ PFun.IsSubfunction f (PFun.id α) ∧ #(ranFinset f) = l := by
  simp only [mem_psiClass_iff, mem_omegaLT_iff, not_or, not_lt]
  exact ⟨fun ⟨hdom, hnsub, hge⟩ => ⟨hdom, hnsub,
      le_antisymm ((card_ranFinset_le_card_domFinset f).trans_eq hdom) hge⟩,
    fun ⟨hdom, hnsub, hran⟩ => ⟨hdom, hnsub, le_of_eq hran.symm⟩⟩

/-- If `ρ` is hereditarily `l`-rigid and `f ∈ psiClass l α`, then some tuple in `ρ` has image
equal to `domFinset f`. -/
theorem exists_mem_tupleImage_eq_domFinset {l : ℕ} {α : Type*} [Fintype α] {h : ℕ}
    {ρ : Set (Fin h → α)} (hrig : IsHereditarilyLRigid l ρ) {f : α →. α}
    (hf : f ∈ psiClass l α) :
    ∃ x ∈ ρ, tupleImage x = domFinset f := by
  have hrig_eq := (isHereditarilyLRigid_def l ρ).mp hrig
  obtain ⟨hdom, hf_not_omega⟩ := (mem_psiClass_iff l α f).mp hf
  have hf_not_pol : f ∉ Set.unaryPPol ρ := hrig_eq ▸ hf_not_omega
  rw [Set.mem_unaryPPol_iff_dom] at hf_not_pol
  push Not at hf_not_pol
  obtain ⟨x, hxρ, hxdom, hy_not_ρ⟩ := hf_not_pol
  have hsub_dom : tupleImage x ⊆ domFinset f := fun a ha => by
    obtain ⟨r, rfl⟩ := (mem_tupleImage x a).mp ha
    exact (mem_domFinset f (x r)).mpr (hxdom r)
  let hs := tupleImage_subset_dom fun r => Part.get_mem (hxdom r)
  let g : α →. α := f.restrict hs
  have hg_not_omega : g ∉ omegaLT l α := by
    rw [← hrig_eq]
    intro hg_pol
    exact hy_not_ρ ((Set.mem_unaryPPol_iff ρ g).mp hg_pol x _ hxρ
      (mem_restrict_tupleImage hs fun r => Part.get_mem (hxdom r)))
  have hge_ran : l ≤ #(ranFinset g) := by
    by_contra hlt
    exact hg_not_omega ((mem_omegaLT_iff l g).mpr (Or.inr (Nat.lt_of_not_ge hlt)))
  have hle_img : l ≤ #(tupleImage x) :=
    hge_ran.trans ((card_ranFinset_le_card_domFinset g).trans_eq
      (congrArg Finset.card (domFinset_restrict f hs)))
  exact ⟨x, hxρ, Finset.eq_of_subset_of_card_le hsub_dom (hdom ▸ hle_img)⟩

private theorem restrict_isSubfunction_id_of_erase_insert {l : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {f : α →. α}
    (hsub : ∀ g : α →. α, PFun.IsSubfunction g f → #(domFinset g) = l → g ∈ omegaLT l α)
    {X : Finset α} (hXdom : (X : Set α) ⊆ f.Dom) (hXcard : #X = l)
    (hXfix : ∀ x ∈ X, x ∈ f x) {y z : α} (hy_dom : y ∈ domFinset f) (hy_not_X : y ∉ X)
    (hz : z ∈ X) {fy : α} (hfy_mem : fy ∈ f y) (hfy_not_erase : fy ∉ X.erase z) :
    fy = y := by
  let Y : Finset α := insert y (X.erase z)
  have hy_not_erase : y ∉ X.erase z := fun h => hy_not_X (Finset.mem_of_mem_erase h)
  have hXpos : 1 ≤ #X := Finset.card_pos.mpr ⟨z, hz⟩
  have hYcard : #Y = l := by
    rw [Finset.card_insert_of_notMem hy_not_erase, Finset.card_erase_of_mem hz, hXcard]; omega
  have hYdom : (Y : Set α) ⊆ f.Dom := fun a ha => by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with ha_eq | ha_er
    · rw [ha_eq]; exact (mem_domFinset f y).mp hy_dom
    · exact hXdom (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ha_er))
  let gY : α →. α := f.restrict hYdom
  have hgY_omega : gY ∈ omegaLT l α := hsub gY (PFun.restrict_isSubfunction f hYdom)
    ((congrArg Finset.card (domFinset_restrict f hYdom)).trans hYcard)
  have hran_sub : insert fy (X.erase z) ⊆ ranFinset gY := fun b hb => by
    rw [mem_ranFinset]
    rcases Finset.mem_insert.mp hb with hb_eq | hb_er
    · rw [hb_eq]; exact ⟨y, (PFun.mem_restrict hYdom y fy).mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_self y _), hfy_mem⟩⟩
    · exact ⟨b, (PFun.mem_restrict hYdom b b).mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb_er),
          hXfix b (Finset.mem_of_mem_erase hb_er)⟩⟩
  have hle_ran : l ≤ #(ranFinset gY) := by
    have hcard_ins : #(insert fy (X.erase z)) = l := by
      rw [Finset.card_insert_of_notMem hfy_not_erase, Finset.card_erase_of_mem hz, hXcard]; omega
    exact hcard_ins ▸ Finset.card_le_card hran_sub
  rcases (mem_omegaLT_iff l gY).mp hgY_omega with hgY_id | hlt
  · have hmem_gY : fy ∈ gY y := (PFun.mem_restrict hYdom y fy).mpr
      ⟨Finset.mem_coe.mpr (Finset.mem_insert_self y _), hfy_mem⟩
    have hid := (PFun.isSubfunction_def gY (PFun.id α)).mp hgY_id y fy hmem_gY
    simp only [PFun.id_apply, Part.mem_some_iff] at hid; exact hid
  · omega

/-- For `l ≥ 1`, if every `l`-element domain subfunction of `f` belongs to `omegaLT l α`, then
`f ∈ omegaLT l α`. -/
theorem mem_omegaLT_of_subfunction_card_eq {l : ℕ} {α : Type*} [Fintype α] (hl : 1 ≤ l)
    {f : α →. α}
    (hsub : ∀ g : α →. α, PFun.IsSubfunction g f → #(domFinset g) = l → g ∈ omegaLT l α) :
    f ∈ omegaLT l α := by
  classical
  rcases lt_trichotomy #(domFinset f) l with hlt | heq | hgt
  · exact (mem_omegaLT_iff l f).mpr (Or.inr ((card_ranFinset_le_card_domFinset f).trans_lt hlt))
  · exact hsub f (PFun.isSubfunction_refl f) heq
  · by_contra hf_not_omega
    obtain ⟨hf_not_id, hge_ran⟩ : ¬ PFun.IsSubfunction f (PFun.id α) ∧ l ≤ #(ranFinset f) := by
      simpa [mem_omegaLT_iff, not_or, not_lt] using hf_not_omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hge_ran
    choose a_of ha_of using fun b : {b // b ∈ R} =>
      ((mem_ranFinset f b.1).mp (hRsub b.2) : ∃ a : α, b.1 ∈ f a)
    let X : Finset α := R.attach.image a_of
    have ha_inj : Function.Injective a_of := fun b₁ b₂ heq_a => by
      have h1 := ha_of b₁; rw [heq_a] at h1; exact Subtype.ext (Part.mem_unique h1 (ha_of b₂))
    have hXcard : #X = l := by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_attach, hRcard]
    have hXdom : (X : Set α) ⊆ f.Dom := fun a ha => by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      exact (PFun.mem_dom f (a_of b)).mpr ⟨b.1, ha_of b⟩
    let gX : α →. α := f.restrict hXdom
    have hgX_omega : gX ∈ omegaLT l α := hsub gX (PFun.restrict_isSubfunction f hXdom)
      ((congrArg Finset.card (domFinset_restrict f hXdom)).trans hXcard)
    have hR_ran : R ⊆ ranFinset gX := fun b hb => by
      rw [mem_ranFinset]
      refine ⟨a_of ⟨b, hb⟩, (PFun.mem_restrict hXdom _ b).mpr ?_⟩
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach R _, rfl⟩),
        ha_of ⟨b, hb⟩⟩
    have hgX_id : PFun.IsSubfunction gX (PFun.id α) := by
      rcases (mem_omegaLT_iff l gX).mp hgX_omega with hid | hlt_ran
      · exact hid
      · have hle := (Finset.card_le_card hR_ran).trans_lt hlt_ran; omega
    have hXfix : ∀ x ∈ X, x ∈ f x := fun x hx => by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      have hmem := (PFun.mem_restrict hXdom (a_of b) b.1).mpr ⟨Finset.mem_coe.mpr hx, ha_of b⟩
      have hid := (PFun.isSubfunction_def gX (PFun.id α)).mp hgX_id (a_of b) b.1 hmem
      simp only [PFun.id_apply, Part.mem_some_iff] at hid; exact hid ▸ ha_of b
    have hex_y : ∃ y ∈ domFinset f, ∃ fy ∈ f y, fy ≠ y := by
      by_contra h_all; push Not at h_all
      refine hf_not_id ((PFun.isSubfunction_def f (PFun.id α)).mpr fun a b hab => ?_)
      have hba : b = a := h_all a ((mem_domFinset f a).mpr ((PFun.mem_dom f a).mpr ⟨b, hab⟩)) b hab
      simp [PFun.id_apply, hba]
    obtain ⟨y, hy_dom, fy, hfy_mem, hfy_ne⟩ := hex_y
    have hy_not_X : y ∉ X := fun hyX => hfy_ne (Part.mem_unique hfy_mem (hXfix y hyX))
    by_cases hfy_in_X : fy ∈ X
    · exact hfy_ne (restrict_isSubfunction_id_of_erase_insert hsub hXdom hXcard hXfix
        hy_dom hy_not_X hfy_in_X hfy_mem (Finset.notMem_erase fy X))
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #X)
      have hfy_not_er : fy ∉ X.erase x₀ := fun h => hfy_in_X (Finset.mem_of_mem_erase h)
      exact hfy_ne (restrict_isSubfunction_id_of_erase_insert hsub hXdom hXcard hXfix
        hy_dom hy_not_X hx₀ hfy_mem hfy_not_er)

/-- For `l ≥ 1`, an `h`-ary relation `ρ` is hereditarily `l`-rigid if and only if
`Set.unaryPPol ρ` is disjoint from `psiClass l α` and contains `omegaLT l α`. -/
theorem isHereditarilyLRigid_iff_disjoint_psiClass {l : ℕ} {α : Type*} [Fintype α] (hl : 1 ≤ l)
    {h : ℕ} (ρ : Set (Fin h → α)) :
    IsHereditarilyLRigid l ρ ↔
      Disjoint (Set.unaryPPol ρ) (psiClass l α) ∧ omegaLT l α ⊆ Set.unaryPPol ρ := by
  rw [isHereditarilyLRigid_def]
  refine ⟨fun hrig => ⟨Set.disjoint_left.mpr fun f hfρ hfψ => ?_, hrig.superset⟩,
    fun ⟨hdisj, homega⟩ => Set.Subset.antisymm (fun f hf => ?_) homega⟩
  · rw [hrig] at hfρ; exact ((mem_psiClass_iff l α f).mp hfψ).2 hfρ
  · refine mem_omegaLT_of_subfunction_card_eq hl fun g hgf hdom => ?_
    have hg_pol : g ∈ Set.unaryPPol ρ := Set.unaryPPol_of_isSubfunction hf hgf
    by_contra hg_not_omega
    exact Set.disjoint_left.mp hdisj hg_pol ((mem_psiClass_iff l α g).mpr ⟨hdom, hg_not_omega⟩)

/-- For `l ≥ 1`, `IsHereditarilyLRigid l ρ` holds if and only if
`Set.unaryPPol ρ ∩ psiClass l α = ∅` and `omegaLT l α ⊆ Set.unaryPPol ρ`. -/
theorem isHereditarilyLRigid_iff_inter_psiClass_eq_empty {l : ℕ} {α : Type*} [Fintype α]
    (hl : 1 ≤ l) {h : ℕ} (ρ : Set (Fin h → α)) :
    IsHereditarilyLRigid l ρ ↔
      Set.unaryPPol ρ ∩ psiClass l α = ∅ ∧ omegaLT l α ⊆ Set.unaryPPol ρ := by
  rw [isHereditarilyLRigid_iff_disjoint_psiClass hl ρ, Set.disjoint_iff_inter_eq_empty]

end PsiClassAndKeyLemmas

end Papers.arxiv_1505_02691
