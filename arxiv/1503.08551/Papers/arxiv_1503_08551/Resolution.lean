module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cerna, Alexander Leitsch, "Analysis
   of Clause set Schema Aided by Automated Theorem Proving: A Case Study [Extended Paper]",
   arXiv:1503.08551v1, https://arxiv.org/abs/1503.08551v1. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.RelClasses
public import Papers.arxiv_1503_08551.Language

import Mathlib.Data.Fintype.Fin
import TauCeti.ModelTheory.Term.Substitution

/-!
# Characteristic Clause Set `C(n)`, Resolution Proof Trees, and Ordering on `A_n`

This module formalizes:

1. The extracted characteristic clause set `C(n)` (`main.tex:436-445`).
2. The first-order resolution proof-tree calculus `ResProof` implementing Definition `def:resstep`
   (`main.tex:510-521`) together with substitution, contraction, and the `ε`-inference rule
   (`main.tex:71-222`), semantic soundness `ResProof.sound`, consistency witnesses, and the clause
   occurrence counter `occ` (`Occ(x, r)`, `main.tex:854-857`).
3. Lemma `lem:first` (`main.tex:524-546`) and Corollaries `cor:first` (`main.tex:548-551`),
   `cor:second` (`main.tex:553-556`), and `cor:third` (`main.tex:558-561`), together with proofs
   that none of these derivations use clause `(C5)`.
4. Analysis of the index-pair ordering on `A_n` (Definition `def:importantordering`,
   `main.tex:595-600`, and Lemma at `main.tex:602-608`): disproofs of transitivity and
   trichotomy for the literal printed relation `paperClauseOrdering`, and the repaired strict
   well-ordering `clauseOrdering` (reverse lexicographic order) that justifies Lemma `lem:l13`.

## Main definitions

* `Papers.arxiv_1503_08551.clauseSetC`: the clause set `C(n)` (`C1`, `C2`, `C3`, `C4_i`, `C5`).
* `Papers.arxiv_1503_08551.ResProof`: resolution proof trees over `niaLang`.
* `Papers.arxiv_1503_08551.occ`: clause leaf-usage counter `Occ(x, r)`.
* `Papers.arxiv_1503_08551.IndexPair`, `Papers.arxiv_1503_08551.paperClauseOrdering`,
  `Papers.arxiv_1503_08551.clauseOrdering`: `A_n`, the literal printed relation, and its
  well-ordered repair.

## Main results

* `Papers.arxiv_1503_08551.ResProof.sound`: semantic soundness of resolution proof trees.
* `Papers.arxiv_1503_08551.lem_first`, `Papers.arxiv_1503_08551.cor_first`,
  `Papers.arxiv_1503_08551.cor_second`, `Papers.arxiv_1503_08551.cor_third`.
* `Papers.arxiv_1503_08551.paperClauseOrdering_not_transitive`,
  `Papers.arxiv_1503_08551.paperClauseOrdering_empty_one`,
  `Papers.arxiv_1503_08551.clauseOrdering_isStrictTotalOrder`,
  `Papers.arxiv_1503_08551.clauseOrdering_wellFounded`.
-/

public section

namespace Papers.arxiv_1503_08551

open FirstOrder FirstOrder.Language

/-! ### The Characteristic Clause Set `C(n)` (`main.tex:436-445`) -/

/-- Clause `(C1)`: `⊢ α ≤ α`. -/
def clauseC1 : Clause NiaVar :=
  ⟨0, {leAtom (.var .alpha) (.var .alpha)}⟩

/-- Clause `(C2)`: `max(α, β) ≤ γ ⊢ α ≤ γ`. -/
def clauseC2 : Clause NiaVar :=
  ⟨{leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma)},
    {leAtom (.var .alpha) (.var .gamma)}⟩

/-- Clause `(C3)`: `max(α, β) ≤ γ ⊢ β ≤ γ`. -/
def clauseC3 : Clause NiaVar :=
  ⟨{leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma)},
    {leAtom (.var .beta) (.var .gamma)}⟩

/-- Clause `(C4_i)`: `f(β) = i, f(α) = i, s(β) ≤ α ⊢`. -/
def clauseC4 (i : ℕ) : Clause NiaVar :=
  ⟨{eqAtom (fnTerm (.var .beta)) (numTerm i),
    eqAtom (fnTerm (.var .alpha)) (numTerm i),
    leAtom (succTerm (.var .beta)) (.var .alpha)}, 0⟩

/-- Clause `(C5)` for parameter `n`: `⊢ f(α) = 0, ..., f(α) = n`. -/
def clauseC5 (n : ℕ) : Clause NiaVar :=
  ⟨0, (Finset.univ : Finset (Fin (n + 1))).val.map fun i ↦
    eqAtom (fnTerm (.var .alpha)) (numTerm i.val)⟩

/-- The characteristic clause set `C(n)` extracted from the NiA proof schema (`main.tex:436-445`),
consisting of `(C1)`, `(C2)`, `(C3)`, `(C4_0)` through `(C4_n)`, and `(C5)`. -/
def clauseSetC (n : ℕ) : Set (Clause NiaVar) :=
  {c | c = clauseC1 ∨ c = clauseC2 ∨ c = clauseC3 ∨
    (∃ i ≤ n, c = clauseC4 i) ∨ c = clauseC5 n}

theorem clauseC1_eq : clauseC1 = ⟨0, {leAtom (.var .alpha) (.var .alpha)}⟩ := by rfl

theorem clauseC2_eq :
    clauseC2 = ⟨{leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma)},
      {leAtom (.var .alpha) (.var .gamma)}⟩ := by rfl

theorem clauseC3_eq :
    clauseC3 = ⟨{leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma)},
      {leAtom (.var .beta) (.var .gamma)}⟩ := by rfl

theorem clauseC4_eq (i : ℕ) :
    clauseC4 i = ⟨{eqAtom (fnTerm (.var .beta)) (numTerm i),
      eqAtom (fnTerm (.var .alpha)) (numTerm i),
      leAtom (succTerm (.var .beta)) (.var .alpha)}, 0⟩ := by rfl

theorem clauseC5_eq (n : ℕ) :
    clauseC5 n = ⟨0, (Finset.univ : Finset (Fin (n + 1))).val.map fun i ↦
      eqAtom (fnTerm (.var .alpha)) (numTerm i.val)⟩ := by rfl

theorem mem_clauseSetC_iff (n : ℕ) (c : Clause NiaVar) :
    c ∈ clauseSetC n ↔ c = clauseC1 ∨ c = clauseC2 ∨ c = clauseC3 ∨
      (∃ i ≤ n, c = clauseC4 i) ∨ c = clauseC5 n :=
  Iff.rfl

theorem clauseC1_mem_clauseSetC (n : ℕ) : clauseC1 ∈ clauseSetC n :=
  Or.inl rfl

theorem clauseC2_mem_clauseSetC (n : ℕ) : clauseC2 ∈ clauseSetC n :=
  Or.inr (Or.inl rfl)

theorem clauseC3_mem_clauseSetC (n : ℕ) : clauseC3 ∈ clauseSetC n :=
  Or.inr (Or.inr (Or.inl rfl))

theorem clauseC4_mem_clauseSetC {n i : ℕ} (hi : i ≤ n) : clauseC4 i ∈ clauseSetC n :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))

theorem clauseC5_mem_clauseSetC (n : ℕ) : clauseC5 n ∈ clauseSetC n :=
  Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem clauseC5_ne_clauseC1 (n : ℕ) : clauseC5 n ≠ clauseC1 := by
  intro h
  have hsuc : (clauseC5 n).suc = clauseC1.suc := congrArg Clause.suc h
  have hmem : leAtom (.var NiaVar.alpha) (.var NiaVar.alpha) ∈ (clauseC5 n).suc := by
    rw [hsuc]
    simp [clauseC1]
  simp only [clauseC5, Multiset.mem_map] at hmem
  rcases hmem with ⟨i, _, hi⟩
  exact eqAtom_ne_leAtom _ _ _ _ hi

theorem clauseC5_ne_clauseC2 (n : ℕ) : clauseC5 n ≠ clauseC2 := by
  intro h
  have hant : (clauseC5 n).ant = clauseC2.ant := congrArg Clause.ant h
  simp [clauseC5, clauseC2] at hant

theorem clauseC5_ne_clauseC3 (n : ℕ) : clauseC5 n ≠ clauseC3 := by
  intro h
  have hant : (clauseC5 n).ant = clauseC3.ant := congrArg Clause.ant h
  simp [clauseC5, clauseC3] at hant

theorem clauseC5_ne_clauseC4 (n i : ℕ) : clauseC5 n ≠ clauseC4 i := by
  intro h
  have hant : (clauseC5 n).ant = (clauseC4 i).ant := congrArg Clause.ant h
  simp [clauseC5, clauseC4] at hant

/-! ### Resolution Proof-Tree Calculus (`def:resstep`, `main.tex:510-521`) -/

/-- Resolution proof trees from a clause set `Γ`, implementing Definition `def:resstep`
(`main.tex:510-521`) together with clause instantiation, contraction, and `ε_m`-rewriting. -/
inductive ResProof {V : Type*} (Γ : Set (Clause V)) : Clause V → Type _
  /-- Input clause leaf `c ∈ Γ`. -/
  | axiom_ (c : Clause V) (hc : c ∈ Γ) : ResProof Γ c
  /-- Clause substitution / instantiation. -/
  | subst (σ : V → niaLang.Term V) {c : Clause V} :
      ResProof Γ c → ResProof Γ (c.subst σ)
  /-- Binary resolution step `res(σ, P)` (Definition `def:resstep`, `main.tex:510-521`),
  requiring `P₁σ = P₂σ = P`, `P ∉ Δσ`, and `P ∉ Π'σ`. -/
  | res (σ : V → niaLang.Term V) (P P₁ P₂ : AtomicFormula V)
      {π₁ δ₁ π₂ δ₂ : Multiset (AtomicFormula V)}
      (h₁ : P₁.subst σ = P) (h₂ : P₂.subst σ = P)
      (hnot₁ : P ∉ δ₁.map (·.subst σ)) (hnot₂ : P ∉ π₂.map (·.subst σ)) :
      ResProof Γ ⟨π₁, P₁ ::ₘ δ₁⟩ →
      ResProof Γ ⟨P₂ ::ₘ π₂, δ₂⟩ →
      ResProof Γ ⟨π₁.map (·.subst σ) + π₂.map (·.subst σ),
        δ₁.map (·.subst σ) + δ₂.map (·.subst σ)⟩
  /-- Left contraction `(c:l)`. -/
  | contractL {π δ : Multiset (AtomicFormula V)} (a : AtomicFormula V) :
      ResProof Γ ⟨a ::ₘ a ::ₘ π, δ⟩ → ResProof Γ ⟨a ::ₘ π, δ⟩
  /-- Right contraction `(c:r)`. -/
  | contractR {π δ : Multiset (AtomicFormula V)} (a : AtomicFormula V) :
      ResProof Γ ⟨π, a ::ₘ a ::ₘ δ⟩ → ResProof Γ ⟨π, a ::ₘ δ⟩
  /-- Equational inference rule `(ε)` under `ε_m` (`main.tex:71-222`). -/
  | eps {c₁ c₂ : Clause V} (h : ClauseEpsEq c₁ c₂) :
      ResProof Γ c₁ → ResProof Γ c₂

/-- Transport a resolution proof across a propositional equality of conclusions. -/
def ResProof.cast {V : Type*} {Γ : Set (Clause V)} {c₁ c₂ : Clause V}
    (h : c₁ = c₂) (d : ResProof Γ c₁) : ResProof Γ c₂ :=
  h ▸ d

/-- Definition `Occ(x, r)` (`main.tex:854-857`): the number of times the input clause `x` is used
as a leaf in the resolution proof tree `r`. -/
def occ {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x : Clause V) :
    ∀ {c : Clause V}, ResProof Γ c → ℕ
  | _, .axiom_ c _ => if x = c then 1 else 0
  | _, .subst _ d => occ x d
  | _, .res _ _ _ _ _ _ _ _ d₁ d₂ => occ x d₁ + occ x d₂
  | _, .contractL _ d => occ x d
  | _, .contractR _ d => occ x d
  | _, .eps _ d => occ x d

@[simp]
theorem occ_cast {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x : Clause V)
    {c₁ c₂ : Clause V} (h : c₁ = c₂) (d : ResProof Γ c₁) :
    occ x (d.cast h) = occ x d := by
  subst h
  rfl

@[simp]
theorem occ_axiom {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x c : Clause V) (hc : c ∈ Γ) :
    occ x (ResProof.axiom_ c hc) = if x = c then 1 else 0 := by
  rfl

@[simp]
theorem occ_subst {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x : Clause V)
    (σ : V → niaLang.Term V) {c : Clause V} (d : ResProof Γ c) :
    occ x (ResProof.subst σ d) = occ x d := by
  rfl

@[simp]
theorem occ_res {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x : Clause V)
    (σ : V → niaLang.Term V) (P P₁ P₂ : AtomicFormula V)
    {π₁ δ₁ π₂ δ₂ : Multiset (AtomicFormula V)}
    (h₁ : P₁.subst σ = P) (h₂ : P₂.subst σ = P)
    (hnot₁ : P ∉ δ₁.map (·.subst σ)) (hnot₂ : P ∉ π₂.map (·.subst σ))
    (d₁ : ResProof Γ ⟨π₁, P₁ ::ₘ δ₁⟩) (d₂ : ResProof Γ ⟨P₂ ::ₘ π₂, δ₂⟩) :
    occ x (ResProof.res σ P P₁ P₂ h₁ h₂ hnot₁ hnot₂ d₁ d₂) = occ x d₁ + occ x d₂ := by
  rfl

@[simp]
theorem occ_contractL {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x : Clause V)
    {π δ : Multiset (AtomicFormula V)} (a : AtomicFormula V)
    (d : ResProof Γ ⟨a ::ₘ a ::ₘ π, δ⟩) :
    occ x (ResProof.contractL a d) = occ x d := by
  rfl

@[simp]
theorem occ_eps {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x : Clause V)
    {c₁ c₂ : Clause V} (h : ClauseEpsEq c₁ c₂) (d : ResProof Γ c₁) :
    occ x (ResProof.eps h d) = occ x d := by
  rfl

private theorem list_dup_ant_eq {α : Type*} (a : α) (l : List α) (π : Multiset α) :
    (↑(a :: l) : Multiset α) + ↑(a :: l) + π = a ::ₘ a ::ₘ ((l : Multiset α) + l + π) := by
  rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add,
    Multiset.cons_add]

private theorem list_shift_ant_eq {α : Type*} (a : α) (l : List α) (π : Multiset α) :
    a ::ₘ ((l : Multiset α) + l + π) = (l : Multiset α) + l + (a ::ₘ π) := by
  rw [Multiset.add_cons]

private theorem list_recons_ant_eq {α : Type*} (a : α) (l : List α) (π : Multiset α) :
    (l : Multiset α) + (a ::ₘ π) = (↑(a :: l) : Multiset α) + π := by
  rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]

/-- Iterated left contraction over a list of duplicated antecedent literals. -/
def ResProof.contractLList {V : Type*} {Γ : Set (Clause V)} :
    ∀ (l : List (AtomicFormula V)) {π δ : Multiset (AtomicFormula V)},
      ResProof Γ ⟨(l : Multiset (AtomicFormula V)) + (l : Multiset (AtomicFormula V)) + π, δ⟩ →
      ResProof Γ ⟨(l : Multiset (AtomicFormula V)) + π, δ⟩
  | [], _, _, d => d.cast (by simp)
  | a :: l, π, δ, d =>
      let mal : Multiset (AtomicFormula V) := ↑(a :: l)
      let ml : Multiset (AtomicFormula V) := ↑l
      let h1 : Clause.mk (mal + mal + π) δ =
          Clause.mk (a ::ₘ a ::ₘ (ml + ml + π)) δ :=
        Clause.ext (list_dup_ant_eq a l π) rfl
      let d1 : ResProof Γ ⟨a ::ₘ (ml + ml + π), δ⟩ :=
        ResProof.contractL a (d.cast h1)
      let h2 : Clause.mk (a ::ₘ (ml + ml + π)) δ =
          Clause.mk (ml + ml + (a ::ₘ π)) δ :=
        Clause.ext (list_shift_ant_eq a l π) rfl
      let d2 : ResProof Γ ⟨ml + (a ::ₘ π), δ⟩ :=
        contractLList l (d1.cast h2)
      let h3 : Clause.mk (ml + (a ::ₘ π)) δ =
          Clause.mk (mal + π) δ :=
        Clause.ext (list_recons_ant_eq a l π) rfl
      d2.cast h3

@[simp]
theorem occ_contractLList {V : Type*} [DecidableEq V] {Γ : Set (Clause V)} (x : Clause V)
    (l : List (AtomicFormula V)) {π δ : Multiset (AtomicFormula V)}
    (d : ResProof Γ ⟨(l : Multiset (AtomicFormula V)) + (l : Multiset (AtomicFormula V)) + π, δ⟩) :
    occ x (ResProof.contractLList l d) = occ x d := by
  induction l generalizing π with
  | nil =>
    unfold ResProof.contractLList
    rw [occ_cast]
  | cons a l ih =>
    unfold ResProof.contractLList
    rw [occ_cast, ih, occ_cast, occ_contractL, occ_cast]

/-- Semantic soundness of `ResProof`: every clause derivable from a set `Γ` valid in an
`ε_m`-structure `M` is itself valid in `M`. -/
theorem ResProof.sound {V : Type*} (M : Type*) [niaLang.Structure M] [IsEpsMaxStructure M]
    {Γ : Set (Clause V)} (hΓ : ∀ c ∈ Γ, c.ValidIn M) {c : Clause V} (d : ResProof Γ c) :
    c.ValidIn M := by
  induction d with
  | axiom_ c hc => exact hΓ c hc
  | subst σ _ ih => exact ih.subst σ
  | @res σ P P₁ P₂ π₁ δ₁ π₂ δ₂ h₁ h₂ _ _ _ _ ih₁ ih₂ =>
    rw [Clause.validIn_iff]
    intro v hant
    have hvalid₁ := ih₁.subst σ
    have hvalid₂ := ih₂.subst σ
    rw [Clause.validIn_iff] at hvalid₁ hvalid₂
    have hant₁ : ∀ a ∈ (Clause.subst σ ⟨π₁, P₁ ::ₘ δ₁⟩).ant, a.Realize M v := by
      intro a ha
      rw [Clause.ant_subst] at ha
      exact hant a (Multiset.mem_add.mpr (Or.inl ha))
    obtain ⟨b, hb, hbreal⟩ := hvalid₁ v hant₁
    simp only [Clause.suc_subst, Multiset.map_cons, Multiset.mem_cons] at hb
    rcases hb with rfl | hb'
    · rw [h₁] at hbreal
      have hant₂ : ∀ a ∈ (Clause.subst σ ⟨P₂ ::ₘ π₂, δ₂⟩).ant, a.Realize M v := by
        intro a ha
        simp only [Clause.ant_subst, Multiset.map_cons, Multiset.mem_cons] at ha
        rcases ha with rfl | ha'
        · rwa [h₂]
        · exact hant a (Multiset.mem_add.mpr (Or.inr ha'))
      obtain ⟨b₂, hb₂, hb₂real⟩ := hvalid₂ v hant₂
      rw [Clause.suc_subst] at hb₂
      exact ⟨b₂, Multiset.mem_add.mpr (Or.inr hb₂), hb₂real⟩
    · exact ⟨b, Multiset.mem_add.mpr (Or.inl hb'), hbreal⟩
  | contractL a _ ih =>
    rw [Clause.validIn_iff] at ih ⊢
    intro v hant
    apply ih v
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hant x (Multiset.mem_cons_self _ _)
    · exact hant x (Multiset.mem_cons_self _ _)
    · exact hant x (Multiset.mem_cons_of_mem hx)
  | contractR a _ ih =>
    rw [Clause.validIn_iff] at ih ⊢
    intro v hant
    obtain ⟨b, hb, hbreal⟩ := ih v hant
    simp only [Multiset.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact ⟨b, Multiset.mem_cons_self _ _, hbreal⟩
    · exact ⟨b, Multiset.mem_cons_self _ _, hbreal⟩
    · exact ⟨b, Multiset.mem_cons_of_mem hb, hbreal⟩
  | eps heq _ ih => exact heq.validIn M ih

/-- Consistency corollary: if `Γ` has a nonempty `ε_m`-model, then `Clause.empty` has no
resolution proof from `Γ`. -/
theorem ResProof.not_derivable_empty_of_model {V : Type*} (M : Type*) [Nonempty M]
    [niaLang.Structure M] [IsEpsMaxStructure M]
    {Γ : Set (Clause V)} (hΓ : ∀ c ∈ Γ, c.ValidIn M) :
    IsEmpty (ResProof Γ Clause.empty) :=
  ⟨fun d ↦ Clause.not_validIn_empty (d.sound M hΓ)⟩

private theorem valid_C123 (f : ℕ → ℕ) :
    @Clause.ValidIn NiaVar ℕ (natStructure f) clauseC1 ∧
      @Clause.ValidIn NiaVar ℕ (natStructure f) clauseC2 ∧
      @Clause.ValidIn NiaVar ℕ (natStructure f) clauseC3 := by
  let _ : niaLang.Structure ℕ := natStructure f
  refine ⟨?_, ?_, ?_⟩
  · rw [Clause.validIn_iff]
    intro v _
    exact ⟨leAtom (.var .alpha) (.var .alpha), Multiset.mem_singleton_self _,
      (natStructure_realize_leAtom f v _ _).mpr (le_refl _)⟩
  · rw [Clause.validIn_iff]
    intro v hant
    have hmax := (natStructure_realize_leAtom f v _ _).mp
      (hant _ (Multiset.mem_singleton_self _))
    simp only [natStructure_realize_maxTerm] at hmax
    exact ⟨leAtom (.var .alpha) (.var .gamma), Multiset.mem_singleton_self _,
      (natStructure_realize_leAtom f v _ _).mpr (le_trans (le_max_left _ _) hmax)⟩
  · rw [Clause.validIn_iff]
    intro v hant
    have hmax := (natStructure_realize_leAtom f v _ _).mp
      (hant _ (Multiset.mem_singleton_self _))
    simp only [natStructure_realize_maxTerm] at hmax
    exact ⟨leAtom (.var .beta) (.var .gamma), Multiset.mem_singleton_self _,
      (natStructure_realize_leAtom f v _ _).mpr (le_trans (le_max_right _ _) hmax)⟩

/-- Consistency witness showing `C(n) \ {C5}` is satisfiable on `(ℕ, id)` and hence cannot
derive the empty clause. -/
theorem clauseSetC_without_C5_consistent (n : ℕ) :
    IsEmpty (ResProof (clauseSetC n \ {clauseC5 n}) Clause.empty) := by
  let _ : niaLang.Structure ℕ := natStructure id
  have _ : IsEpsMaxStructure ℕ := isEpsMaxStructure_natStructure id
  have ⟨h1, h2, h3⟩ := valid_C123 id
  refine ResProof.not_derivable_empty_of_model ℕ fun c hc ↦ ?_
  rcases hc with ⟨hc_mem, hc_ne⟩
  rcases hc_mem with rfl | rfl | rfl | ⟨i, _, rfl⟩ | rfl
  · exact h1
  · exact h2
  · exact h3
  · rw [Clause.validIn_iff]
    intro v hant
    have hb := (natStructure_realize_eqAtom id v _ _).mp
      (hant (eqAtom (fnTerm (.var .beta)) (numTerm i)) (by simp [clauseC4]))
    have ha := (natStructure_realize_eqAtom id v _ _).mp
      (hant (eqAtom (fnTerm (.var .alpha)) (numTerm i)) (by simp [clauseC4]))
    have hle := (natStructure_realize_leAtom id v _ _).mp
      (hant (leAtom (succTerm (.var .beta)) (.var .alpha)) (by simp [clauseC4]))
    simp only [natStructure_realize_fnTerm, natStructure_realize_numTerm,
      natStructure_realize_succTerm, Term.realize, id_eq] at hb ha hle
    omega
  · exact False.elim (hc_ne rfl)

/-- Consistency witness showing `{C1, C2, C3, C5}` (omitting `C4_i`) is satisfiable on `(ℕ, 0)`
and hence cannot derive the empty clause. -/
theorem clauseSetC_without_C4_consistent (n : ℕ) :
    IsEmpty (ResProof ({clauseC1, clauseC2, clauseC3, clauseC5 n} : Set (Clause NiaVar))
      Clause.empty) := by
  let _ : niaLang.Structure ℕ := natStructure (fun _ ↦ 0)
  have _ : IsEpsMaxStructure ℕ := isEpsMaxStructure_natStructure (fun _ ↦ 0)
  have ⟨h1, h2, h3⟩ := valid_C123 (fun _ ↦ 0)
  refine ResProof.not_derivable_empty_of_model ℕ fun c hc ↦ ?_
  rcases hc with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · rw [Clause.validIn_iff]
    intro v _
    refine ⟨eqAtom (fnTerm (.var .alpha)) (numTerm 0), ?_, ?_⟩
    · simp only [clauseC5, Multiset.mem_map]
      exact ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    · rw [natStructure_realize_eqAtom]
      simp

/-! ### Lemma `lem:first` and Corollaries `cor:first`, `cor:second`, `cor:third` -/

private def substThree (t₁ t₂ t₃ : niaLang.Term NiaVar) : NiaVar → niaLang.Term NiaVar
  | .alpha => t₁
  | .beta => t₂
  | .gamma => t₃
  | v => .var v

private def substTwo (t₁ t₂ : niaLang.Term NiaVar) : NiaVar → niaLang.Term NiaVar
  | .alpha => t₁
  | .beta => t₂
  | v => .var v

/-- Explicit resolution proof tree for Lemma `lem:first` (`main.tex:524-546`): for all `k, n : ℕ`
and any term `t`, `⊢ t ≤ m(k, x̄, t)` is derivable from `C(n)`. -/
def derivation_lem_first (n : ℕ) :
    ∀ (k : ℕ) (t : niaLang.Term NiaVar),
      ResProof (clauseSetC n) ⟨0, {leAtom t (iterMaxTerm k xVar t)}⟩
  | 0, t =>
      let d0 : ResProof (clauseSetC n) ⟨0, {leAtom t t}⟩ :=
        (ResProof.subst (fun _ ↦ t) (ResProof.axiom_ clauseC1 (clauseC1_mem_clauseSetC n))).cast
          (by simp [clauseC1])
      have heps : ClauseEpsEq ⟨0, {leAtom t t}⟩ ⟨0, {leAtom t (iterMaxTerm 0 xVar t)}⟩ :=
        ClauseEpsEq.mk Multiset.Rel.zero
          (Multiset.Rel.cons (AtomEpsEq.le (.refl t) (termEpsEq_iterMax_zero xVar t).symm)
            Multiset.Rel.zero)
      ResProof.eps heps d0
  | k + 1, t =>
      let t' := maxTerm (succTerm (xVar (k + 1))) t
      let M := iterMaxTerm k xVar t'
      let dIH : ResProof (clauseSetC n) ⟨0, {leAtom t' M}⟩ := derivation_lem_first n k t'
      let σ := substThree (succTerm (xVar (k + 1))) t M
      let dC3 : ResProof (clauseSetC n) ⟨{leAtom t' M}, {leAtom t M}⟩ :=
        (ResProof.subst σ (ResProof.axiom_ clauseC3 (clauseC3_mem_clauseSetC n))).cast
          (by simp [clauseC3, σ, substThree, t', M])
      let P := leAtom t' M
      let dres : ResProof (clauseSetC n) ⟨0, {leAtom t M}⟩ :=
        (ResProof.res Term.var P P P (by simp) (by simp)
          (by simp) (by simp) dIH dC3).cast (by simp)
      have heps : ClauseEpsEq ⟨0, {leAtom t M}⟩ ⟨0, {leAtom t (iterMaxTerm (k + 1) xVar t)}⟩ :=
        ClauseEpsEq.mk Multiset.Rel.zero
          (Multiset.Rel.cons (AtomEpsEq.le (.refl t) (termEpsEq_iterMax_succ k xVar t).symm)
            Multiset.Rel.zero)
      ResProof.eps heps dres

theorem occ_clauseC5_lem_first (n k : ℕ) (t : niaLang.Term NiaVar) :
    occ (clauseC5 n) (derivation_lem_first n k t) = 0 := by
  induction k generalizing t with
  | zero =>
    simp [derivation_lem_first, clauseC5_ne_clauseC1]
  | succ k ih =>
    unfold derivation_lem_first
    rw [occ_eps, occ_cast, occ_res, ih, occ_cast, occ_subst, occ_axiom]
    simp [clauseC5_ne_clauseC3]

/-- Lemma `lem:first` (`main.tex:524-546`): `⊢ t ≤ m(k, x̄, t)` is derivable from `C(n)`. -/
theorem lem_first (n k : ℕ) (t : niaLang.Term NiaVar) :
    Nonempty (ResProof (clauseSetC n) ⟨0, {leAtom t (iterMaxTerm k xVar t)}⟩) :=
  ⟨derivation_lem_first n k t⟩

/-- Explicit resolution proof tree for Corollary `cor:first` (`main.tex:548-551, 665-675`):
`⊢ s(x_{k+1}) ≤ m(k, x̄, max(s(x_{k+1}), t))` is derivable from `C(n)`. -/
def derivation_cor_first (n k : ℕ) (t : niaLang.Term NiaVar) :
    ResProof (clauseSetC n)
      ⟨0, leAtom (succTerm (xVar (k + 1)))
        (iterMaxTerm k xVar (maxTerm (succTerm (xVar (k + 1))) t)) ::ₘ 0⟩ :=
  let t' := maxTerm (succTerm (xVar (k + 1))) t
  let M := iterMaxTerm k xVar t'
  let d1 : ResProof (clauseSetC n) ⟨0, {leAtom t' M}⟩ := derivation_lem_first n k t'
  let σ := substThree (succTerm (xVar (k + 1))) t M
  let dC2 : ResProof (clauseSetC n) ⟨{leAtom t' M}, {leAtom (succTerm (xVar (k + 1))) M}⟩ :=
    (ResProof.subst σ (ResProof.axiom_ clauseC2 (clauseC2_mem_clauseSetC n))).cast
      (by simp [clauseC2, σ, substThree, t', M])
  let P := leAtom t' M
  (ResProof.res Term.var P P P (by simp) (by simp) (by simp) (by simp) d1 dC2).cast
    (by simp [M, t'])

theorem occ_clauseC5_cor_first (n k : ℕ) (t : niaLang.Term NiaVar) :
    occ (clauseC5 n) (derivation_cor_first n k t) = 0 := by
  unfold derivation_cor_first
  rw [occ_cast, occ_res, occ_clauseC5_lem_first, occ_cast, occ_subst, occ_axiom]
  simp [clauseC5_ne_clauseC2]

/-- Corollary `cor:first` (`main.tex:548-551`):
`⊢ s(x_{k+1}) ≤ m(k, x̄, max(s(x_{k+1}), t))` is derivable from `C(n)`. -/
theorem cor_first (n k : ℕ) (t : niaLang.Term NiaVar) :
    Nonempty (ResProof (clauseSetC n)
      ⟨0, leAtom (succTerm (xVar (k + 1)))
        (iterMaxTerm k xVar (maxTerm (succTerm (xVar (k + 1))) t)) ::ₘ 0⟩) :=
  ⟨derivation_cor_first n k t⟩

private theorem subst_clauseC4_eq (i : ℕ) (t₁ t₂ : niaLang.Term NiaVar) :
    (clauseC4 i).subst (substTwo t₁ t₂) =
      ⟨leAtom (succTerm t₂) t₁ ::ₘ
        ({eqAtom (fnTerm t₂) (numTerm i), eqAtom (fnTerm t₁) (numTerm i)} :
          Multiset (AtomicFormula NiaVar)), 0⟩ := by
  simp only [clauseC4, Clause.subst_mk, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.map_zero, eqAtom_subst, leAtom_subst, fnTerm_subst,
    numTerm_subst, succTerm_subst, Term.subst, substTwo]
  congr 1
  change eqAtom (fnTerm t₂) (numTerm i) ::ₘ eqAtom (fnTerm t₁) (numTerm i) ::ₘ
      leAtom (succTerm t₂) t₁ ::ₘ 0 =
    leAtom (succTerm t₂) t₁ ::ₘ eqAtom (fnTerm t₂) (numTerm i) ::ₘ
      eqAtom (fnTerm t₁) (numTerm i) ::ₘ 0
  rw [Multiset.cons_swap (eqAtom (fnTerm t₁) (numTerm i)),
    Multiset.cons_swap (eqAtom (fnTerm t₂) (numTerm i))]

private theorem leAtom_not_mem_eqPair (a₁ a₂ b₁ b₂ c₁ c₂ : niaLang.Term NiaVar) :
    leAtom a₁ a₂ ∉
      (({eqAtom b₁ b₂, eqAtom c₁ c₂} : Multiset (AtomicFormula NiaVar)).map
        (·.subst Term.var)) := by
  simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton, not_or]
  exact ⟨leAtom_ne_eqAtom _ _ _ _, leAtom_ne_eqAtom _ _ _ _⟩

/-- Explicit resolution proof tree for Corollary `cor:second` (`main.tex:553-556, 677-687`):
for `i ≤ n`, `f(x_{k+1}) = i, f(m(k, x̄, max(s(x_{k+1}), t))) = i ⊢` is derivable from `C(n)`. -/
def derivation_cor_second (n k i : ℕ) (hi : i ≤ n) (t : niaLang.Term NiaVar) :
    ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm (xVar (k + 1))) (numTerm i),
        eqAtom (fnTerm (iterMaxTerm k xVar (maxTerm (succTerm (xVar (k + 1))) t)))
          (numTerm i)}, 0⟩ :=
  let M := iterMaxTerm k xVar (maxTerm (succTerm (xVar (k + 1))) t)
  let P := leAtom (succTerm (xVar (k + 1))) M
  let d1 : ResProof (clauseSetC n) ⟨0, {P}⟩ := derivation_cor_first n k t
  let σ := substTwo M (xVar (k + 1))
  let π₂ : Multiset (AtomicFormula NiaVar) :=
    {eqAtom (fnTerm (xVar (k + 1))) (numTerm i), eqAtom (fnTerm M) (numTerm i)}
  let dC4 : ResProof (clauseSetC n) ⟨P ::ₘ π₂, 0⟩ :=
    (ResProof.subst σ (ResProof.axiom_ (clauseC4 i) (clauseC4_mem_clauseSetC hi))).cast
      (subst_clauseC4_eq i M (xVar (k + 1)))
  (ResProof.res Term.var P P P (by simp) (by simp) (by simp)
    (leAtom_not_mem_eqPair _ _ _ _ _ _) d1 dC4).cast (by simp [M])

theorem occ_clauseC5_cor_second (n k i : ℕ) (hi : i ≤ n) (t : niaLang.Term NiaVar) :
    occ (clauseC5 n) (derivation_cor_second n k i hi t) = 0 := by
  unfold derivation_cor_second
  rw [occ_cast, occ_res, occ_clauseC5_cor_first, occ_cast, occ_subst, occ_axiom]
  simp [clauseC5_ne_clauseC4]

/-- Corollary `cor:second` (`main.tex:553-556`): for `i ≤ n`,
`f(x_{k+1}) = i, f(m(k, x̄, max(s(x_{k+1}), t))) = i ⊢` is derivable from `C(n)`. -/
theorem cor_second (n k i : ℕ) (hi : i ≤ n) (t : niaLang.Term NiaVar) :
    Nonempty (ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm (xVar (k + 1))) (numTerm i),
        eqAtom (fnTerm (iterMaxTerm k xVar (maxTerm (succTerm (xVar (k + 1))) t)))
          (numTerm i)}, 0⟩) :=
  ⟨derivation_cor_second n k i hi t⟩

/-- Explicit resolution proof tree for Corollary `cor:third` (`main.tex:558-561, 689-699`):
for `i ≤ n`, `f(x_{k+1}) = i, f(m(k, x̄, s(x_{k+1}))) = i ⊢` is derivable from `C(n)`. -/
def derivation_cor_third (n k i : ℕ) (hi : i ≤ n) :
    ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm (xVar (k + 1))) (numTerm i),
        eqAtom (fnTerm (iterMaxTerm k xVar (succTerm (xVar (k + 1))))) (numTerm i)}, 0⟩ :=
  let M := iterMaxTerm k xVar (succTerm (xVar (k + 1)))
  let P := leAtom (succTerm (xVar (k + 1))) M
  let d1 : ResProof (clauseSetC n) ⟨0, {P}⟩ := derivation_lem_first n k (succTerm (xVar (k + 1)))
  let σ := substTwo M (xVar (k + 1))
  let π₂ : Multiset (AtomicFormula NiaVar) :=
    {eqAtom (fnTerm (xVar (k + 1))) (numTerm i), eqAtom (fnTerm M) (numTerm i)}
  let dC4 : ResProof (clauseSetC n) ⟨P ::ₘ π₂, 0⟩ :=
    (ResProof.subst σ (ResProof.axiom_ (clauseC4 i) (clauseC4_mem_clauseSetC hi))).cast
      (subst_clauseC4_eq i M (xVar (k + 1)))
  (ResProof.res Term.var P P P (by simp) (by simp) (by simp)
    (leAtom_not_mem_eqPair _ _ _ _ _ _) d1 dC4).cast (by simp [M])

theorem occ_clauseC5_cor_third (n k i : ℕ) (hi : i ≤ n) :
    occ (clauseC5 n) (derivation_cor_third n k i hi) = 0 := by
  unfold derivation_cor_third
  rw [occ_cast, occ_res, occ_clauseC5_lem_first, occ_cast, occ_subst, occ_axiom]
  simp [clauseC5_ne_clauseC4]

/-- Corollary `cor:third` (`main.tex:558-561`): for `i ≤ n`,
`f(x_{k+1}) = i, f(m(k, x̄, s(x_{k+1}))) = i ⊢` is derivable from `C(n)`. -/
theorem cor_third (n k i : ℕ) (hi : i ≤ n) :
    Nonempty (ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm (xVar (k + 1))) (numTerm i),
        eqAtom (fnTerm (iterMaxTerm k xVar (succTerm (xVar (k + 1))))) (numTerm i)}, 0⟩) :=
  ⟨derivation_cor_third n k i hi⟩

/-! ### Index-Pair Set `A_n` and Ordering Analysis (`def:importantordering`, `main.tex:595-608`) -/

/-- The index-pair domain `A_n = { (i, j) ∈ ℕ² | i ≤ j ∧ i, j ≤ n }` of Definition
`def:importantordering` (`main.tex:598`). -/
@[ext]
structure IndexPair (n : ℕ) where
  /-- First index `i`. -/
  fst : ℕ
  /-- Second index `j`. -/
  snd : ℕ
  /-- Invariant `i ≤ j`. -/
  fst_le_snd : fst ≤ snd
  /-- Invariant `j ≤ n`. -/
  snd_le : snd ≤ n
  deriving DecidableEq

/-- The literal ordering relation `⋖_n` printed in Definition `def:importantordering`
(`main.tex:599`). -/
def paperClauseOrdering (n : ℕ) (p q : IndexPair n) : Prop :=
  p.fst ≤ n ∧ q.snd ≤ n ∧ q.fst ≤ n ∧ p.snd < n ∧
    q.fst ≤ p.fst ∧ q.snd ≤ p.snd ∧
    (p.fst = q.fst ↔ p.snd ≠ q.snd) ∧
    (p.snd = q.snd ↔ p.fst ≠ q.fst)

/-- Standing non-vacuity witness: `A_n` is inhabited for every `n : ℕ`. -/
theorem indexPair_nonempty (n : ℕ) : Nonempty (IndexPair n) :=
  ⟨⟨0, 0, le_refl 0, Nat.zero_le n⟩⟩

/-- Disproof of transitivity for the literal printed relation `paperClauseOrdering`
(`main.tex:595-608`): at `n = 2`, `(1, 1) ⋖_2 (0, 1)` and `(0, 1) ⋖_2 (0, 0)`, yet
`¬ ((1, 1) ⋖_2 (0, 0))`. -/
theorem paperClauseOrdering_not_transitive : ¬ IsTrans (IndexPair 2) (paperClauseOrdering 2) := by
  intro htrans
  let p : IndexPair 2 := ⟨1, 1, le_refl 1, by omega⟩
  let q : IndexPair 2 := ⟨0, 1, by omega, by omega⟩
  let r : IndexPair 2 := ⟨0, 0, le_refl 0, by omega⟩
  have hpq : paperClauseOrdering 2 p q := by
    simp [paperClauseOrdering, p, q]
  have hqr : paperClauseOrdering 2 q r := by
    simp [paperClauseOrdering, q, r]
  have hpr : paperClauseOrdering 2 p r := htrans.trans p q r hpq hqr
  simp [paperClauseOrdering, p, r] at hpr

/-- For `n = 1`, the literal printed relation `paperClauseOrdering 1` is empty on `A_1`. -/
theorem paperClauseOrdering_empty_one (p q : IndexPair 1) : ¬ paperClauseOrdering 1 p q := by
  intro h
  rcases h with ⟨_, _, _, hp_snd_lt, hq_fst_le, hq_snd_le, hiff, _⟩
  have hp_snd : p.snd = 0 := by omega
  have hp_fst : p.fst = 0 := by have := p.fst_le_snd; omega
  have hq_fst : q.fst = 0 := by omega
  have hq_snd : q.snd = 0 := by omega
  have hne : p.snd ≠ q.snd := hiff.mp (by omega)
  exact hne (by omega)

/-- Disproof of trichotomy (and hence well-ordering) for `paperClauseOrdering 1`
(`main.tex:602-608`). -/
theorem paperClauseOrdering_not_trichotomous :
    ¬ Std.Trichotomous (paperClauseOrdering 1) := by
  intro htri
  let p : IndexPair 1 := ⟨0, 0, le_refl 0, by omega⟩
  let q : IndexPair 1 := ⟨0, 1, by omega, le_refl 1⟩
  have heq : p = q :=
    htri.trichotomous p q (paperClauseOrdering_empty_one p q) (paperClauseOrdering_empty_one q p)
  have : (0 : ℕ) = 1 := congrArg IndexPair.snd heq
  omega

/-- No element `(i, n) ∈ A_n` stands strictly below any element under `paperClauseOrdering n`,
refuting the proof claim at `main.tex:607` that `(i, n)` is a lower bound for chains. -/
theorem paperClauseOrdering_no_max_snd_lt (n i : ℕ) (hi : i ≤ n) (q : IndexPair n) :
    ¬ paperClauseOrdering n ⟨i, n, hi, le_refl n⟩ q := by
  intro h
  exact Nat.lt_irrefl n h.2.2.2.1

/-- The repaired strict ordering on `A_n`: reverse lexicographic order
`(i, j) < (l, k) ↔ l < i ∨ (l = i ∧ k < j)`. This is a complete strict well-ordering on `A_n`
and strictly orders both recursive calls `(k, j + 1)` and `(k + 1, k + 1)` below `(k, j)` in
Lemma `lem:l13` (`main.tex:612-637`). -/
def clauseOrdering (n : ℕ) (p q : IndexPair n) : Prop :=
  q.fst < p.fst ∨ (q.fst = p.fst ∧ q.snd < p.snd)

/-- Linear rank map embedding `(A_n, clauseOrdering n)` strictly into `(ℕ, <)`. -/
def indexPairRank {n : ℕ} (p : IndexPair n) : ℕ :=
  (n - p.fst) * (n + 1) + (n - p.snd)

theorem clauseOrdering_iff_rank_lt {n : ℕ} (p q : IndexPair n) :
    clauseOrdering n p q ↔ indexPairRank p < indexPairRank q := by
  have hp1 : p.fst ≤ n := le_trans p.fst_le_snd p.snd_le
  have hp2 : p.snd ≤ n := p.snd_le
  have hq1 : q.fst ≤ n := le_trans q.fst_le_snd q.snd_le
  have hq2 : q.snd ≤ n := q.snd_le
  constructor
  · rintro (hfst | ⟨hfst, hsnd⟩)
    · have hsub : n - p.fst + 1 ≤ n - q.fst := by omega
      have hmul : (n - p.fst + 1) * (n + 1) ≤ (n - q.fst) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) hsub
      simp only [indexPairRank]
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · simp only [indexPairRank, hfst]
      omega
  · intro hlt
    simp only [indexPairRank] at hlt
    by_cases h1 : q.fst < p.fst
    · exact Or.inl h1
    · by_cases h2 : q.fst = p.fst
      · rw [h2] at hlt
        exact Or.inr ⟨h2, by omega⟩
      · have hgt : p.fst < q.fst := by omega
        have hsub : n - q.fst + 1 ≤ n - p.fst := by omega
        have hmul : (n - q.fst + 1) * (n + 1) ≤ (n - p.fst) * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) hsub
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega

theorem indexPairRank_injective {n : ℕ} : Function.Injective (@indexPairRank n) := by
  intro p q h
  have hlt1 : ¬ clauseOrdering n p q := by
    rw [clauseOrdering_iff_rank_lt]
    omega
  have hlt2 : ¬ clauseOrdering n q p := by
    rw [clauseOrdering_iff_rank_lt]
    omega
  simp only [clauseOrdering, not_or, not_and, not_lt] at hlt1 hlt2
  have hfst : p.fst = q.fst := by omega
  have hsnd : p.snd = q.snd := by
    have h1 := hlt1.2 hfst.symm
    have h2 := hlt2.2 hfst
    omega
  exact IndexPair.ext hfst hsnd

/-- Repaired Lemma (`main.tex:602-608`): `clauseOrdering n` is a strict total order on `A_n`. -/
theorem clauseOrdering_isStrictTotalOrder (n : ℕ) :
    IsStrictTotalOrder (IndexPair n) (clauseOrdering n) where
  irrefl p := by
    rw [clauseOrdering_iff_rank_lt]
    exact Nat.lt_irrefl _
  trans p q r hpq hqr := by
    rw [clauseOrdering_iff_rank_lt] at hpq hqr ⊢
    exact Nat.lt_trans hpq hqr
  trichotomous p q hnpq hnqp := by
    rcases lt_trichotomy (indexPairRank p) (indexPairRank q) with hlt | heq | hgt
    · exact False.elim (hnpq ((clauseOrdering_iff_rank_lt p q).mpr hlt))
    · exact indexPairRank_injective heq
    · exact False.elim (hnqp ((clauseOrdering_iff_rank_lt q p).mpr hgt))

/-- Repaired Lemma (`main.tex:602-608`): `clauseOrdering n` is well-founded on `A_n`
(and hence a strict well-ordering on the finite set `A_n`). -/
theorem clauseOrdering_wellFounded (n : ℕ) : WellFounded (clauseOrdering n) := by
  refine Subrelation.wf (r := InvImage (· < ·) (@indexPairRank n)) ?_
    (InvImage.wf (@indexPairRank n) Nat.lt_wfRel.wf)
  intro p q h
  exact (clauseOrdering_iff_rank_lt p q).mp h

/-- Completeness / greatest-lower-bound property for `clauseOrdering n`: every nonempty subset
`S ⊆ A_n` has a unique least element (hence greatest lower bound). -/
theorem clauseOrdering_exists_least {n : ℕ} {S : Set (IndexPair n)} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, m = x ∨ clauseOrdering n m x := by
  obtain ⟨m, hmS, hmin⟩ := (clauseOrdering_wellFounded n).has_min S hS
  refine ⟨m, hmS, fun x hxS ↦ ?_⟩
  by_cases hlt : clauseOrdering n m x
  · exact Or.inr hlt
  · exact Or.inl ((clauseOrdering_isStrictTotalOrder n).trichotomous m x hlt (hmin x hxS))

/-- First induction step decrease for Lemma `lem:l13`: `(k, j + 1) < (k, j)` under
`clauseOrdering n`. -/
theorem clauseOrdering_step_right {n k j : ℕ} (hkj : k ≤ j) (hjn : j < n) :
    clauseOrdering n ⟨k, j + 1, by omega, by omega⟩ ⟨k, j, hkj, by omega⟩ :=
  Or.inr ⟨rfl, Nat.lt_succ_self j⟩

/-- Second induction step decrease for Lemma `lem:l13`: `(k + 1, k + 1) < (k, j)` under
`clauseOrdering n`. -/
theorem clauseOrdering_step_diag {n k j : ℕ} (hkj : k ≤ j) (hjn : j < n) :
    clauseOrdering n ⟨k + 1, k + 1, le_refl _, by omega⟩ ⟨k, j, hkj, by omega⟩ :=
  Or.inl (Nat.lt_succ_self k)

end Papers.arxiv_1503_08551
