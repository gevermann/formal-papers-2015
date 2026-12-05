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

public import Papers.arxiv_1505_02691.OrbitAndPsiReduction

/-!
# Trace Antichain Characterization and Sperner Upper Bound (`arXiv:1505.02691`)

This module formalizes the trace operators, antichain equivalence, reconstruction theorem, and
Sperner domain bound from Section 2 of Miguel Couceiro, Lucien Haddad, Maurice Pouzet, and Karsten
Schölzel, *Hereditarily rigid relations* (`arXiv:1505.02691`, `arXiv:1505.02691v1`, `main.tex`
L386–458):

1. **Trace operators and relation synthesis**: defines $T_\rho^\ell$ (`traceSet`, `traceFinset`,
   Definition 13), $\hat{T}$ (`hatTrace`, Definition 14), and $\rho_T$ (`rhoFromT`,
   Definition 15), and proves permutation compatibility (Proposition 16,
   `mem_traceSet_comp_perm_iff`).
2. **Partial bijections and trace inclusion**: defines $F_{\vec{x} \to \vec{y}}$ (`partialBij`,
   Definition 17) on $\beta_\ell^\ell(\alpha)$ and proves the forward and converse trace inclusion
   criteria (Lemma 18, `traceSet_subset_of_partialBij_mem_unaryPPol`,
   `partialBij_mem_unaryPPol_of_traceSet_subset`).
3. **Antichain characterization, reconstruction, and Sperner bound**: establishes the indexed
   antichain characterization (Theorem 19,
   `isHereditarilyLRigid_iff_traceFinset_antichain_injOn`) together with a counterexample to the
   unindexed-set converse (`not_isHereditarilyLRigid_of_unindexed_antichain_counterexample`),
   proves the trace reconstruction theorem (`isHereditarilyLRigid_rhoFromT`), and deduces the
   Sperner domain bound $k^{\underline{\ell}} \le \binom{s(h, \ell)}{\lfloor s(h, \ell)/2 \rfloor}$
   (Corollary 20, `descFactorial_le_centralBinom_surjCount`).

## Main declarations

- `traceSet`, `traceFinset`, `hatTrace`, `rhoFromT`, `mem_traceSet_comp_perm_iff`,
  `mem_traceFinset_comp_perm_iff`: trace maps, relation synthesis, and permutation compatibility.
- `partialBij`, `traceSet_subset_of_partialBij_mem_unaryPPol`,
  `partialBij_mem_unaryPPol_of_traceSet_subset`: partial bijections between injective $\ell$-tuples
  and trace inclusion equivalence.
- `eq_of_traceSet_subset_of_isHereditarilyLRigid`,
  `traceFinset_antichain_and_injOn_of_isHereditarilyLRigid`,
  `not_isHereditarilyLRigid_of_unindexed_antichain_counterexample`,
  `isHereditarilyLRigid_iff_forall_traceSet_subset`,
  `isHereditarilyLRigid_iff_traceFinset_antichain_injOn`: indexed antichain characterization and
  unindexed converse counterexample.
- `traceSet_rhoFromT_eq`, `omegaLT_subset_unaryPPol_rhoFromT`, `isHereditarilyLRigid_rhoFromT`,
  `descFactorial_le_centralBinom_surjCount`: trace reconstruction and Sperner upper bound.

## Source correspondence

From `main.tex` (`arXiv:1505.02691v1`):
- Section 2, Definitions 13–15 (L386–407): `traceSet`, `traceFinset`, `hatTrace`, `rhoFromT`.
- Section 2, Proposition 16 (L408–418):
  `mem_traceSet_comp_perm_iff`, `mem_traceFinset_comp_perm_iff`.
- Section 2, Definition 17 (L421–423): `partialBij`.
- Section 2, Lemma 18 (L425–436): `traceSet_subset_of_partialBij_mem_unaryPPol`,
  `partialBij_mem_unaryPPol_of_traceSet_subset`.
- Section 2, Theorem 19 (L441–444):
  `traceFinset_antichain_and_injOn_of_isHereditarilyLRigid`,
  `not_isHereditarilyLRigid_of_unindexed_antichain_counterexample`,
  `isHereditarilyLRigid_iff_traceFinset_antichain_injOn`,
  `isHereditarilyLRigid_iff_forall_traceSet_subset`.
- Section 2, Corollary 20 (L455–458): `descFactorial_le_centralBinom_surjCount`.

## Formalization notes

**Theorem 19 (`main.tex` L441–444)**: The proof establishes
pairwise incomparability and injectivity of the indexed map $\vec{x} \mapsto T_\rho^\ell(\vec{x})$
on $\beta_\ell^\ell(\mathbf{k})$; when stated for the unindexed image set
$\mathcal{T} = \{T_\rho^\ell(\vec{x}) \mid \vec{x} \in \beta_\ell^\ell(\mathbf{k})\}$, the converse
fails if $T_\rho^\ell$ collapses distinct tuples to a single trace set
(`not_isHereditarilyLRigid_of_unindexed_antichain_counterexample`). Requiring both antichain
structure of the image and injectivity of $\vec{x} \mapsto T_\rho^\ell(\vec{x})$ yields an exact
equivalence (`isHereditarilyLRigid_iff_traceFinset_antichain_injOn`). See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1505_02691

open Finset UniversalAlgebra

section TraceAndAntichain

private theorem tupleImage_subset_dom' {α : Type*} {h : ℕ} {x y : Fin h → α} {f : α →. α}
    (hy : ∀ r : Fin h, y r ∈ f (x r)) : (tupleImage x : Set α) ⊆ f.Dom := by
  intro a ha
  obtain ⟨r, rfl⟩ := (mem_tupleImage x a).mp (Finset.mem_coe.mp ha)
  exact (PFun.mem_dom f (x r)).mpr ⟨y r, hy r⟩

private theorem mem_restrict_tupleImage' {α : Type*} {h : ℕ} {x y : Fin h → α} {f : α →. α}
    (hs : (tupleImage x : Set α) ⊆ f.Dom) (hy : ∀ r : Fin h, y r ∈ f (x r)) (r : Fin h) :
    y r ∈ f.restrict hs (x r) :=
  (PFun.mem_restrict hs (x r) (y r)).mpr
    ⟨Finset.mem_coe.mpr ((mem_tupleImage x (x r)).mpr ⟨r, rfl⟩), hy r⟩

/-- The trace set $T_\rho^\ell(\vec{x}) := \{\vec{i} \in \beta_\ell^h([\ell]) \mid
\vec{x} \circ \vec{i} \in \rho\}$. -/
def traceSet (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (x : Fin l → α) :
    Set (Fin h → Fin l) :=
  {i ∈ betaEq l h (Fin l) | (x ∘ i) ∈ ρ}

@[simp]
theorem mem_traceSet_iff (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (x : Fin l → α)
    (i : Fin h → Fin l) :
    i ∈ traceSet l ρ x ↔ i ∈ betaEq l h (Fin l) ∧ (x ∘ i) ∈ ρ := by
  rfl

/-- Finite set version of $T_\rho^\ell(\vec{x})$. -/
noncomputable def traceFinset (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (x : Fin l → α) :
    Finset (Fin h → Fin l) := by
  classical
  exact (betaEqFinset l h (Fin l)).filter fun i => (x ∘ i) ∈ ρ

@[simp]
theorem mem_traceFinset_iff (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (x : Fin l → α)
    (i : Fin h → Fin l) :
    i ∈ traceFinset l ρ x ↔ i ∈ betaEq l h (Fin l) ∧ (x ∘ i) ∈ ρ := by
  classical
  simp [traceFinset]

@[simp]
theorem coe_traceFinset (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (x : Fin l → α) :
    (traceFinset l ρ x : Set (Fin h → Fin l)) = traceSet l ρ x := by
  ext i; simp

/-- Every element of `traceFinset l ρ x` belongs to `betaEqFinset l h (Fin l)`. -/
theorem traceFinset_subset_betaEqFinset (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α))
    (x : Fin l → α) :
    traceFinset l ρ x ⊆ betaEqFinset l h (Fin l) := by
  exact fun i hi => (mem_betaEqFinset i).mpr ((mem_traceFinset_iff l ρ x i).mp hi).1

/-- The lifted trace family $\hat{T}(\vec{x}) := \{\vec{x} \circ \vec{i} \mid
\vec{i} \in T(\vec{x})\}$. -/
def hatTrace {α : Type*} {l h : ℕ} (T : (Fin l → α) → Set (Fin h → Fin l)) (x : Fin l → α) :
    Set (Fin h → α) :=
  {u | ∃ i ∈ T x, x ∘ i = u}

@[simp]
theorem mem_hatTrace_iff {α : Type*} {l h : ℕ} (T : (Fin l → α) → Set (Fin h → Fin l))
    (x : Fin l → α) (u : Fin h → α) :
    u ∈ hatTrace T x ↔ ∃ i ∈ T x, x ∘ i = u := by
  rfl

/-- The synthesized `h`-ary relation
$\rho_T := \beta_{<\ell}^h(\alpha) \cup \bigcup_{\vec{x} \in \beta_\ell^\ell(\alpha)}
\hat{T}(\vec{x})$. -/
def rhoFromT {α : Type*} {l h : ℕ} (T : (Fin l → α) → Set (Fin h → Fin l)) :
    Set (Fin h → α) :=
  betaLT l h α ∪ ⋃ x ∈ betaEq l l α, hatTrace T x

@[simp]
theorem mem_rhoFromT_iff {α : Type*} {l h : ℕ} (T : (Fin l → α) → Set (Fin h → Fin l))
    (u : Fin h → α) :
    u ∈ rhoFromT T ↔ u ∈ betaLT l h α ∨ ∃ x ∈ betaEq l l α, u ∈ hatTrace T x := by
  simp [rhoFromT]

/-- For any permutation `π` of `Fin l`, `i ∈ traceSet l ρ (x ∘ π)` holds if and only if
`(π ∘ i) ∈ traceSet l ρ x`. -/
theorem mem_traceSet_comp_perm_iff (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α))
    (π : Equiv.Perm (Fin l)) (x : Fin l → α) (i : Fin h → Fin l) :
    i ∈ traceSet l ρ (x ∘ π) ↔ (π ∘ i) ∈ traceSet l ρ x := by
  simp only [mem_traceSet_iff, mem_betaEq_iff, tupleCard_comp_eq_of_injective π.injective,
    Function.comp_assoc]

/-- For any permutation `π` of `Fin l`, `i ∈ traceFinset l ρ (x ∘ π)` holds if and only if
`(π ∘ i) ∈ traceFinset l ρ x`. -/
theorem mem_traceFinset_comp_perm_iff (l : ℕ) {α : Type*} {h : ℕ} (ρ : Set (Fin h → α))
    (π : Equiv.Perm (Fin l)) (x : Fin l → α) (i : Fin h → Fin l) :
    i ∈ traceFinset l ρ (x ∘ π) ↔ (π ∘ i) ∈ traceFinset l ρ x := by
  simp only [mem_traceFinset_iff, mem_betaEq_iff, tupleCard_comp_eq_of_injective π.injective,
    Function.comp_assoc]

/-- The partial bijection $F_{\vec{x} \to \vec{y}} := \vec{y} \circ \vec{x}^{-1}$ sending
`x j` to `y j` on `tupleImage x`. -/
noncomputable def partialBij {α : Type*} {l : ℕ} (x y : Fin l → α) : α →. α := by
  classical
  exact fun a => ⟨∃ j : Fin l, x j = a, fun h => y (Classical.choose h)⟩

/-- Graph characterization of `partialBij x y` when `x ∈ betaEq l l α` (i.e., `x` is injective). -/
theorem mem_partialBij_iff {α : Type*} {l : ℕ} {x y : Fin l → α} (hx : x ∈ betaEq l l α)
    (a b : α) :
    b ∈ partialBij x y a ↔ ∃ j : Fin l, x j = a ∧ y j = b := by
  classical
  have hx_inj : Function.Injective x := (mem_betaEq_self_iff_injective x).mp hx
  refine ⟨fun hb => ?_, fun ⟨j, hxj, hyj⟩ => ?_⟩
  · obtain ⟨hdom, hval⟩ := hb
    exact ⟨Classical.choose hdom, Classical.choose_spec hdom, hval⟩
  · have hdom : ∃ j' : Fin l, x j' = a := ⟨j, hxj⟩
    have hch : Classical.choose hdom = j := hx_inj ((Classical.choose_spec hdom).trans hxj.symm)
    exact Part.mem_mk_iff.mpr ⟨hdom, by rw [hch, hyj]⟩

/-- The domain of `partialBij x y` equals `tupleImage x`. -/
theorem domFinset_partialBij {α : Type*} [Fintype α] {l : ℕ} (x y : Fin l → α) :
    domFinset (partialBij x y) = tupleImage x := by
  classical
  ext a
  rw [mem_domFinset, mem_tupleImage, PFun.mem_dom]
  simp only [partialBij, Part.mem_mk_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨y (Classical.choose h), h, rfl⟩⟩

/-- When `x ∈ betaEq l l α`, the range of `partialBij x y` equals `tupleImage y`. -/
theorem ranFinset_partialBij {α : Type*} [Fintype α] {l : ℕ} {x y : Fin l → α}
    (hx : x ∈ betaEq l l α) :
    ranFinset (partialBij x y) = tupleImage y := by
  ext b
  rw [mem_ranFinset, PFun.ran, Set.mem_ofPred_eq, mem_tupleImage]
  simp_rw [mem_partialBij_iff hx]
  exact ⟨fun ⟨_, j, _, hyj⟩ => ⟨j, hyj⟩, fun ⟨j, hyj⟩ => ⟨x j, j, rfl, hyj⟩⟩

/-- Applying `partialBij x y` coordinatewise to `x ∘ i` yields `y ∘ i`. -/
theorem partialBij_comp_eq {α : Type*} {l h : ℕ} {x y : Fin l → α} (hx : x ∈ betaEq l l α)
    (i : Fin h → Fin l) (r : Fin h) :
    (y ∘ i) r ∈ partialBij x y ((x ∘ i) r) := by
  exact (mem_partialBij_iff hx _ _).mpr ⟨i r, rfl, rfl⟩

/-- When `x ∈ betaEq l l α`, `partialBij x y` is a subfunction of `PFun.id α` iff `x = y`. -/
theorem partialBij_isSubfunction_id_iff {α : Type*} {l : ℕ} {x y : Fin l → α}
    (hx : x ∈ betaEq l l α) :
    PFun.IsSubfunction (partialBij x y) (PFun.id α) ↔ x = y := by
  refine ⟨fun hsub => funext fun j => ?_, fun hxy =>
    (PFun.isSubfunction_def _ _).mpr fun a b hab => ?_⟩
  · have hmem : y j ∈ partialBij x y (x j) := (mem_partialBij_iff hx (x j) (y j)).mpr ⟨j, rfl, rfl⟩
    have hid := (PFun.isSubfunction_def _ _).mp hsub (x j) (y j) hmem
    simp only [PFun.id_apply, Part.mem_some_iff] at hid; exact hid.symm
  · obtain ⟨j, hxj, hyj⟩ := (mem_partialBij_iff hx a b).mp hab
    simp only [PFun.id_apply, Part.mem_some_iff]; rw [← hyj, ← hxy, hxj]

/-- If `x ∈ betaEq l l α` and `partialBij x y` preserves `ρ`, then
`traceSet l ρ x ⊆ traceSet l ρ y`. -/
theorem traceSet_subset_of_partialBij_mem_unaryPPol {l : ℕ} {α : Type*} {h : ℕ}
    {ρ : Set (Fin h → α)} {x y : Fin l → α} (hx : x ∈ betaEq l l α)
    (hf : partialBij x y ∈ Set.unaryPPol ρ) :
    traceSet l ρ x ⊆ traceSet l ρ y := by
  intro i hi
  obtain ⟨hi_beta, hxi_ρ⟩ := (mem_traceSet_iff l ρ x i).mp hi
  exact (mem_traceSet_iff l ρ y i).mpr ⟨hi_beta,
    (Set.mem_unaryPPol_iff ρ (partialBij x y)).mp hf (x ∘ i) (y ∘ i) hxi_ρ
      (partialBij_comp_eq hx i)⟩

/-- If `x, y ∈ betaEq l l α`, `traceSet l ρ x ⊆ traceSet l ρ y`, and
`psiClass m α ⊆ Set.unaryPPol ρ` for all `m < l`, then `partialBij x y ∈ Set.unaryPPol ρ`. -/
theorem partialBij_mem_unaryPPol_of_traceSet_subset {l : ℕ} {α : Type*} [Fintype α] {h : ℕ}
    {ρ : Set (Fin h → α)} {x y : Fin l → α} (hx : x ∈ betaEq l l α) (hy : y ∈ betaEq l l α)
    (hpsi : ∀ m < l, psiClass m α ⊆ Set.unaryPPol ρ)
    (hsub : traceSet l ρ x ⊆ traceSet l ρ y) :
    partialBij x y ∈ Set.unaryPPol ρ := by
  rw [Set.mem_unaryPPol_iff]
  intro u v hu hv
  choose i hxi hyi using fun r : Fin h => (mem_partialBij_iff hx (u r) (v r)).mp (hv r)
  have hu_eq : x ∘ i = u := funext hxi
  have hv_eq : y ∘ i = v := funext hyi
  have hx_inj : Function.Injective x := (mem_betaEq_self_iff_injective x).mp hx
  have hy_inj : Function.Injective y := (mem_betaEq_self_iff_injective y).mp hy
  have hcard_i : tupleCard i = tupleCard u := by
    rw [← hu_eq, tupleCard_comp_eq_of_injective hx_inj]
  have hle_l : tupleCard i ≤ l := by
    have hsub_u : tupleImage u ⊆ tupleImage x := fun a ha => by
      obtain ⟨r, rfl⟩ := (mem_tupleImage u a).mp ha
      rw [← hxi r]; exact (mem_tupleImage x _).mpr ⟨i r, rfl⟩
    rw [hcard_i, tupleCard_def]
    have hx_card : #(tupleImage x) = l := by
      rw [← tupleCard_def]; exact (mem_betaEq_iff x).mp hx
    exact (Finset.card_le_card hsub_u).trans_eq hx_card
  rcases lt_or_eq_of_le hle_l with hlt | heq
  · by_cases hvu : v = u
    · rwa [hvu]
    · let hs := tupleImage_subset_dom' hv
      let g : α →. α := (partialBij x y).restrict hs
      have hg_dom_eq : #(domFinset g) = tupleCard i := by
        rw [congrArg Finset.card (domFinset_restrict _ hs), ← tupleCard_def, hcard_i]
      have hg_psi : g ∈ psiClass (tupleCard i) α := by
        rw [mem_psiClass_iff_injOn]
        refine ⟨hg_dom_eq, fun hid => hvu (funext fun r => ?_), ?_⟩
        · have hid' := (PFun.isSubfunction_def g (PFun.id α)).mp hid (u r) (v r)
            (mem_restrict_tupleImage' hs hv r)
          simp only [PFun.id_apply, Part.mem_some_iff] at hid'; exact hid'
        · have himg_v : tupleImage v ⊆ ranFinset g := fun b hb => by
            obtain ⟨r, rfl⟩ := (mem_tupleImage v b).mp hb
            exact (mem_ranFinset g (v r)).mpr ⟨u r, mem_restrict_tupleImage' hs hv r⟩
          have hcard_v : #(tupleImage v) = tupleCard i := by
            rw [← tupleCard_def, ← hv_eq, tupleCard_comp_eq_of_injective hy_inj]
          exact le_antisymm ((card_ranFinset_le_card_domFinset g).trans_eq hg_dom_eq)
            (hcard_v ▸ Finset.card_le_card himg_v)
      exact (Set.mem_unaryPPol_iff ρ g).mp (hpsi (tupleCard i) hlt hg_psi) u v hu
        (mem_restrict_tupleImage' hs hv)
  · have hi_y := hsub ((mem_traceSet_iff l ρ x i).mpr ⟨(mem_betaEq_iff i).mpr heq, hu_eq.symm ▸ hu⟩)
    rw [← hv_eq]; exact ((mem_traceSet_iff l ρ y i).mp hi_y).2

private theorem psiClass_subset_of_omegaLT_subset {l m : ℕ} {α : Type*} [Fintype α] {h : ℕ}
    {ρ : Set (Fin h → α)} (homega : omegaLT l α ⊆ Set.unaryPPol ρ) (hm : m < l) :
    psiClass m α ⊆ Set.unaryPPol ρ := fun f hf => homega ((mem_omegaLT_iff l f).mpr
  (Or.inr ((card_ranFinset_le_card_domFinset f).trans_lt
    (((mem_psiClass_iff m α f).mp hf).1 ▸ hm))))

/-- If `ρ` is hereditarily `l`-rigid, then `traceSet l ρ x ⊆ traceSet l ρ y` implies `x = y` for
`x, y ∈ betaEq l l α`. -/
theorem eq_of_traceSet_subset_of_isHereditarilyLRigid {l : ℕ} {α : Type*} [Fintype α] {h : ℕ}
    {ρ : Set (Fin h → α)} (hrig : IsHereditarilyLRigid l ρ) {x y : Fin l → α}
    (hx : x ∈ betaEq l l α) (hy : y ∈ betaEq l l α)
    (hsub : traceSet l ρ x ⊆ traceSet l ρ y) :
    x = y := by
  have hrig_eq := (isHereditarilyLRigid_def l ρ).mp hrig
  have hf_pol : partialBij x y ∈ Set.unaryPPol ρ :=
    partialBij_mem_unaryPPol_of_traceSet_subset hx hy
      (fun m hm => psiClass_subset_of_omegaLT_subset hrig_eq.superset hm) hsub
  rcases (mem_omegaLT_iff l (partialBij x y)).mp (hrig_eq.subset hf_pol) with hid | hlt
  · exact (partialBij_isSubfunction_id_iff hx).mp hid
  · rw [ranFinset_partialBij hx, ← tupleCard_def, (mem_betaEq_iff y).mp hy] at hlt; omega

/-- If `ρ` is hereditarily `l`-rigid, then `x ↦ traceFinset l ρ x` is injective on `betaEq l l α`
and its image is an antichain under subset inclusion. -/
theorem traceFinset_antichain_and_injOn_of_isHereditarilyLRigid {l : ℕ} {α : Type*} [Fintype α]
    {h : ℕ} {ρ : Set (Fin h → α)} (hrig : IsHereditarilyLRigid l ρ) :
    IsAntichain (· ⊆ ·)
        (((betaEqFinset l l α).image (traceFinset l ρ) : Finset _) :
          Set (Finset (Fin h → Fin l))) ∧
      Set.InjOn (traceFinset l ρ) (betaEq l l α) := by
  have h_imp : ∀ x ∈ betaEq l l α, ∀ y ∈ betaEq l l α,
      traceFinset l ρ x ⊆ traceFinset l ρ y → x = y := fun x hx y hy hsub =>
    eq_of_traceSet_subset_of_isHereditarilyLRigid hrig hx hy
      (by rw [← coe_traceFinset, ← coe_traceFinset]; exact Finset.coe_subset.mpr hsub)
  refine ⟨?_, fun x hx y hy heq => h_imp x hx y hy heq.subset⟩
  intro S₁ hS₁ S₂ hS₂ hne hsub
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
  exact hne (congrArg (traceFinset l ρ)
    (h_imp x ((mem_betaEqFinset x).mp hx) y ((mem_betaEqFinset y).mp hy) hsub))

/-- Counterexample showing that `{traceFinset 2 ρ x | x ∈ betaEq 2 2 (Fin 2)}` can be an antichain
with `omegaLT 2 (Fin 2) ⊆ Set.unaryPPol ρ` even when `ρ` is not hereditarily `2`-rigid, because
`traceFinset 2 ρ` collapses distinct tuples to a single trace set. -/
theorem not_isHereditarilyLRigid_of_unindexed_antichain_counterexample :
    ∃ ρ : Set (Fin 2 → Fin 2),
      ρ.Nonempty ∧
        omegaLT 2 (Fin 2) ⊆ Set.unaryPPol ρ ∧
        IsAntichain (· ⊆ ·) {traceFinset 2 ρ x | x ∈ betaEq 2 2 (Fin 2)} ∧
        ¬ IsHereditarilyLRigid 2 ρ := by
  let ρ : Set (Fin 2 → Fin 2) := Set.univ
  refine ⟨ρ, ⟨fun _ => 0, trivial⟩,
    fun f _ => (Set.mem_unaryPPol_iff ρ f).mpr fun _ _ _ _ => trivial, ?_, ?_⟩
  · have hsub : ({traceFinset 2 ρ x | x ∈ betaEq 2 2 (Fin 2)} :
        Set (Finset (Fin 2 → Fin 2))).Subsingleton := by
      rintro S₁ ⟨x, _, rfl⟩ S₂ ⟨y, _, rfl⟩; ext i; simp [ρ]
    exact hsub.isAntichain _
  · intro hrig
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let f : Fin 2 →. Fin 2 := PFun.lift σ
    have hf_pol : f ∈ Set.unaryPPol ρ := (Set.mem_unaryPPol_iff ρ f).mpr fun _ _ _ _ => trivial
    have hrig_eq := (isHereditarilyLRigid_def 2 ρ).mp hrig
    rcases (mem_omegaLT_iff 2 f).mp (hrig_eq.subset hf_pol) with hid | hlt
    · have hid' := (PFun.isSubfunction_def f (PFun.id (Fin 2))).mp hid 0 1
        (Part.mem_some_iff.mpr (Equiv.swap_apply_left 0 1))
      simp only [PFun.id_apply, Part.mem_some_iff] at hid'; exact absurd hid' (by decide)
    · have hran_eq : ranFinset f = Finset.univ := by
        ext b; simp only [mem_ranFinset, PFun.ran, Set.mem_ofPred_eq, f, PFun.coe_val,
          Part.mem_some_iff, Finset.mem_univ, iff_true]
        exact ⟨σ.symm b, (Equiv.apply_symm_apply σ b).symm⟩
      rw [hran_eq, Finset.card_univ, Fintype.card_fin] at hlt; omega

/-- Assuming `omegaLT l α ⊆ Set.unaryPPol ρ` and `1 ≤ l`, `ρ` is hereditarily `l`-rigid if and only
if `traceSet l ρ x ⊆ traceSet l ρ y` implies `x = y` for all `x, y ∈ betaEq l l α`. -/
theorem isHereditarilyLRigid_iff_forall_traceSet_subset {l : ℕ} {α : Type*} [Fintype α]
    (hl : 1 ≤ l) {h : ℕ} {ρ : Set (Fin h → α)}
    (homega : omegaLT l α ⊆ Set.unaryPPol ρ) :
    IsHereditarilyLRigid l ρ ↔
      ∀ x ∈ betaEq l l α, ∀ y ∈ betaEq l l α, traceSet l ρ x ⊆ traceSet l ρ y → x = y := by
  classical
  refine ⟨fun hrig _ hx _ hy hsub => eq_of_traceSet_subset_of_isHereditarilyLRigid hrig hx hy hsub,
    fun h_imp => ?_⟩
  rw [isHereditarilyLRigid_iff_disjoint_psiClass hl ρ]
  refine ⟨Set.disjoint_left.mpr fun f hfρ hfψ => ?_, homega⟩
  obtain ⟨hdom, hnsub, hran⟩ := (mem_psiClass_iff_injOn f).mp hfψ
  let e : Fin l ≃ domFinset f := (Finset.equivFinOfCardEq hdom).symm
  let x : Fin l → α := fun j => (e j).1
  have hx : x ∈ betaEq l l α :=
    (mem_betaEq_self_iff_injective x).mpr (Subtype.val_injective.comp e.injective)
  let y : Fin l → α := fun j => f.fn (x j) ((mem_domFinset f (x j)).mp (e j).2)
  have hmem_of : ∀ {a b : α}, b ∈ f a → ∃ j : Fin l, x j = a ∧ y j = b := by
    intro a b hab
    have ha_dom : a ∈ domFinset f := (mem_domFinset f a).mpr ((PFun.mem_dom f a).mpr ⟨b, hab⟩)
    let j : Fin l := e.symm ⟨a, ha_dom⟩
    have hxj : x j = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha_dom⟩)
    have hyj_mem : y j ∈ f a := hxj ▸ Part.get_mem ((mem_domFinset f (x j)).mp (e j).2)
    exact ⟨j, hxj, Part.mem_unique hyj_mem hab⟩
  have hy_eq_ran : tupleImage y = ranFinset f := by
    ext b; rw [mem_tupleImage, mem_ranFinset, PFun.ran, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ => ⟨x j, hj ▸ Part.get_mem _⟩,
      fun ⟨_, ha⟩ => let ⟨j, _, hyj⟩ := hmem_of ha; ⟨j, hyj⟩⟩
  have hy : y ∈ betaEq l l α := by rw [mem_betaEq_iff, tupleCard_def, hy_eq_ran, hran]
  have hf_eq : f = partialBij x y := PFun.ext fun a b => by
    rw [mem_partialBij_iff hx]
    exact ⟨fun hb => hmem_of hb, fun ⟨j, hxj, hyj⟩ => by rw [← hxj, ← hyj]; exact Part.get_mem _⟩
  have hxy : x = y := h_imp x hx y hy (traceSet_subset_of_partialBij_mem_unaryPPol hx (hf_eq ▸ hfρ))
  exact hnsub (hf_eq ▸ (partialBij_isSubfunction_id_iff hx).mpr hxy)

/-- Assuming `omegaLT l α ⊆ Set.unaryPPol ρ` and `1 ≤ l`, `ρ` is hereditarily `l`-rigid if and only
if `(betaEqFinset l l α).image (traceFinset l ρ)` is an antichain and `traceFinset l ρ` is injective
on `betaEq l l α`. -/
theorem isHereditarilyLRigid_iff_traceFinset_antichain_injOn {l : ℕ} {α : Type*} [Fintype α]
    (hl : 1 ≤ l) {h : ℕ} {ρ : Set (Fin h → α)}
    (homega : omegaLT l α ⊆ Set.unaryPPol ρ) :
    IsHereditarilyLRigid l ρ ↔
      IsAntichain (· ⊆ ·)
          (((betaEqFinset l l α).image (traceFinset l ρ) : Finset _) :
            Set (Finset (Fin h → Fin l))) ∧
        Set.InjOn (traceFinset l ρ) (betaEq l l α) := by
  refine ⟨traceFinset_antichain_and_injOn_of_isHereditarilyLRigid, fun ⟨hanti, hinj⟩ => ?_⟩
  rw [isHereditarilyLRigid_iff_forall_traceSet_subset hl homega]
  intro x hx y hy hsub
  have hsub_fin : traceFinset l ρ x ⊆ traceFinset l ρ y := by
    rw [← Finset.coe_subset, coe_traceFinset, coe_traceFinset]; exact hsub
  by_cases heq : traceFinset l ρ x = traceFinset l ρ y
  · exact hinj hx hy heq
  · exact False.elim (hanti
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ((mem_betaEqFinset x).mpr hx)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ((mem_betaEqFinset y).mpr hy)))
      heq hsub_fin)

/-- Trace recovery for `rhoFromT`: if `T` is supported on `betaEq l h (Fin l)` and equivariant under
permutations of `Fin l`, then `traceSet l (rhoFromT T) x = T x` for every `x ∈ betaEq l l α`. -/
theorem traceSet_rhoFromT_eq {l h : ℕ} {α : Type*}
    (T : (Fin l → α) → Set (Fin h → Fin l))
    (hT_sub : ∀ x ∈ betaEq l l α, T x ⊆ betaEq l h (Fin l))
    (hT_perm : ∀ x ∈ betaEq l l α, ∀ π : Equiv.Perm (Fin l), ∀ i : Fin h → Fin l,
      i ∈ T (x ∘ π) ↔ (π ∘ i) ∈ T x) :
    ∀ x ∈ betaEq l l α, traceSet l (rhoFromT T) x = T x := by
  classical
  intro x hx
  have hx_inj : Function.Injective x := (mem_betaEq_self_iff_injective x).mp hx
  ext i
  rw [mem_traceSet_iff, mem_rhoFromT_iff]
  refine ⟨fun ⟨hi_beta, hor⟩ => ?_, fun hi => ⟨hT_sub x hx hi, Or.inr ⟨x, hx, i, hi, rfl⟩⟩⟩
  rcases hor with hlt | ⟨y, hy, j, hj, hyj⟩
  · rw [mem_betaLT_iff, tupleCard_comp_eq_of_injective hx_inj] at hlt
    rw [mem_betaEq_iff] at hi_beta; omega
  · have hy_inj : Function.Injective y := (mem_betaEq_self_iff_injective y).mp hy
    have hj_surj : Function.Surjective j := (tupleCard_eq_card_iff_surjective j).mp
      (by rw [Fintype.card_fin]; exact (mem_betaEq_iff j).mp (hT_sub y hy hj))
    have hex_pre : ∀ q : Fin l, ∃ p : Fin l, x p = y q := fun q => by
      obtain ⟨r, rfl⟩ := hj_surj q; exact ⟨i r, (congrFun hyj r).symm⟩
    let π_fn : Fin l → Fin l := fun q => Classical.choose (hex_pre q)
    have hπ_spec : ∀ q : Fin l, x (π_fn q) = y q := fun q => Classical.choose_spec (hex_pre q)
    have hπ_inj : Function.Injective π_fn := fun q₁ q₂ heq => hy_inj (by
      rw [← hπ_spec q₁, ← hπ_spec q₂, heq])
    let π : Equiv.Perm (Fin l) :=
      Equiv.ofBijective π_fn ((Fintype.bijective_iff_injective_and_card π_fn).mpr ⟨hπ_inj, rfl⟩)
    have hcomp_π : x ∘ π = y := funext hπ_spec
    have hpi_j : π ∘ j = i := funext fun r => hx_inj (by
      have h1 : (x ∘ π) (j r) = (x ∘ i) r := (congrFun hcomp_π (j r)).trans (congrFun hyj r)
      simpa [Function.comp_apply] using h1)
    rw [← hpi_j]; exact (hT_perm x hx π j).mp (hcomp_π ▸ hj)

/-- Every unary partial map in `omegaLT l α` preserves `rhoFromT T`. -/
theorem omegaLT_subset_unaryPPol_rhoFromT {l h : ℕ} {α : Type*} [Fintype α]
    (T : (Fin l → α) → Set (Fin h → Fin l)) :
    omegaLT l α ⊆ Set.unaryPPol (rhoFromT T) := by
  intro f hf
  rcases (mem_omegaLT_iff l f).mp hf with hid | hlt
  · exact Set.unaryPPol_sub_id (rhoFromT T) hid
  · rw [Set.mem_unaryPPol_iff]
    intro u v _ hv
    rw [mem_rhoFromT_iff]
    refine Or.inl ((mem_betaLT_iff v).mpr ?_)
    have hsub_ran : tupleImage v ⊆ ranFinset f := fun b hb => by
      obtain ⟨r, rfl⟩ := (mem_tupleImage v b).mp hb
      exact (mem_ranFinset f (v r)).mpr ⟨u r, hv r⟩
    rw [tupleCard_def]; exact (Finset.card_le_card hsub_ran).trans_lt hlt

/-- Trace reconstruction: for `1 ≤ l`, if `T : (Fin l → α) → Set (Fin h → Fin l)` is supported on
`betaEq l h (Fin l)`, permutation-compatible, and inclusion-incomparable on `betaEq l l α`, then
`rhoFromT T` is hereditarily `l`-rigid with trace family `T`. -/
theorem isHereditarilyLRigid_rhoFromT {l h : ℕ} {α : Type*} [Fintype α] (hl : 1 ≤ l)
    (T : (Fin l → α) → Set (Fin h → Fin l))
    (hT_sub : ∀ x ∈ betaEq l l α, T x ⊆ betaEq l h (Fin l))
    (hT_perm : ∀ x ∈ betaEq l l α, ∀ π : Equiv.Perm (Fin l), ∀ i : Fin h → Fin l,
      i ∈ T (x ∘ π) ↔ (π ∘ i) ∈ T x)
    (hT_anti : ∀ x ∈ betaEq l l α, ∀ y ∈ betaEq l l α, T x ⊆ T y → x = y) :
    IsHereditarilyLRigid l (rhoFromT T) := by
  rw [isHereditarilyLRigid_iff_forall_traceSet_subset hl (omegaLT_subset_unaryPPol_rhoFromT T)]
  intro x hx y hy hsub
  rw [traceSet_rhoFromT_eq T hT_sub hT_perm x hx,
    traceSet_rhoFromT_eq T hT_sub hT_perm y hy] at hsub
  exact hT_anti x hx y hy hsub

/-- Sperner domain bound: for any hereditarily `l`-rigid `h`-ary relation `ρ` on `Fin k`,
$k^{\underline{\ell}} \le \binom{s(h, \ell)}{\lfloor s(h, \ell)/2 \rfloor}$. -/
theorem descFactorial_le_centralBinom_surjCount {k l h : ℕ}
    {ρ : Set (Fin h → Fin k)} (hrig : IsHereditarilyLRigid l ρ) :
    k.descFactorial l ≤ (surjCount h l).choose (surjCount h l / 2) := by
  classical
  let S := {i : Fin h → Fin l // i ∈ betaEqFinset l h (Fin l)}
  let liftTrace : (Fin l → Fin k) → Finset S := fun x =>
    (traceFinset l ρ x).subtype fun i => i ∈ betaEqFinset l h (Fin l)
  have hlift_iff : ∀ x y : Fin l → Fin k,
      liftTrace x ⊆ liftTrace y ↔ traceFinset l ρ x ⊆ traceFinset l ρ y := fun x y =>
    ⟨fun hsub i hi => Finset.mem_subtype.mp (hsub (Finset.mem_subtype.mpr hi :
        (⟨i, traceFinset_subset_betaEqFinset l ρ x hi⟩ : S) ∈ liftTrace x)),
      fun hsub s hs => Finset.mem_subtype.mpr (hsub (Finset.mem_subtype.mp hs))⟩
  obtain ⟨hanti, hinj⟩ := traceFinset_antichain_and_injOn_of_isHereditarilyLRigid hrig
  have hlift_inj : Set.InjOn liftTrace (betaEqFinset l l (Fin k) : Set (Fin l → Fin k)) :=
    fun x hx y hy heq => hinj ((mem_betaEqFinset x).mp (Finset.mem_coe.mp hx))
      ((mem_betaEqFinset y).mp (Finset.mem_coe.mp hy))
      (Finset.Subset.antisymm ((hlift_iff x y).mp heq.subset) ((hlift_iff y x).mp heq.superset))
  let 𝒜 : Finset (Finset S) := (betaEqFinset l l (Fin k)).image liftTrace
  have h𝒜_anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset S)) := by
    intro A hA B hB hne hsub
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have hxy : x = y := by
      by_cases heq_tr : traceFinset l ρ x = traceFinset l ρ y
      · exact hinj ((mem_betaEqFinset x).mp hx) ((mem_betaEqFinset y).mp hy) heq_tr
      · exact False.elim (hanti (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
          heq_tr ((hlift_iff x y).mp hsub))
    exact hne (congrArg liftTrace hxy)
  have hsperner := sperner_antichain_bound h𝒜_anti
  have hcard_𝒜 : #𝒜 = k.descFactorial l := by
    rw [Finset.card_image_of_injOn hlift_inj, card_betaEqFinset_self, Fintype.card_fin]
  have hcard_S : Fintype.card S = surjCount h l := by
    rw [Fintype.card_coe, card_betaEqFinset_fin]
  rwa [hcard_𝒜, hcard_S] at hsperner

end TraceAndAntichain

end Papers.arxiv_1505_02691
