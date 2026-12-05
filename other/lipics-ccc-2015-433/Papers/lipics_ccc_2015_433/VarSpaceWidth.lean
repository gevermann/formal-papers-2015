module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Pavel Pudlák, Neil Thapen,
   "The Space Complexity of Cutting Planes Refutations", lipics-ccc-2015-433, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.433. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_433.Defs

/-!
# Variable Space of Cutting Planes vs. Resolution Width (Lemma 4.3)

Formalization of Section 4, Lemma 4.3 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*, under standard Lean axioms:

* Any Cutting Planes refutation `π` of a CNF formula `F` can be simulated by a propositional
  Resolution refutation of `F` of width at most `π.varSetSpace` (variable space without
  repetitions).
* Consequently, `PropositionalResolution.minRefutationWidth F ≤ minVarSetSpace (cnfToCP F)` and
  `PropositionalResolution.minRefutationWidth F ≤ minVarInstanceSpace (cnfToCP F)`.

## Main results

* `lemma_4_3_deriv_varSetSpace`: `minRefutationWidth F ≤ π.varSetSpace` for every CP refutation
  `π` of `cnfToCP F`.
* `lemma_4_3_varSetSpace`: `minRefutationWidth F ≤ minVarSetSpace (cnfToCP F)`.
* `lemma_4_3`: `minRefutationWidth F ≤ minVarInstanceSpace (cnfToCP F)`.
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 1. Full Clauses and CNF Encoding of Linear Inequalities -/

section IneqCNF

private def fullClauseOn {σ : Type*} [DecidableEq σ] (X : Finset σ) (α : σ → Bool) :
    Clause σ :=
  X.image fun x ↦ ⟨x, !(α x)⟩

private lemma mem_fullClauseOn {σ : Type*} [DecidableEq σ] (X : Finset σ) (α : σ → Bool)
    (l : Literal σ) :
    l ∈ fullClauseOn X α ↔ l.var ∈ X ∧ l.polarity = !(α l.var) := by
  rw [fullClauseOn, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hp⟩
    exact ⟨l.var, hx, Literal.ext rfl hp.symm⟩

private lemma not_isTautology_fullClauseOn {σ : Type*} [DecidableEq σ] (X : Finset σ)
    (α : σ → Bool) : ¬ IsTautology (fullClauseOn X α) := by
  intro hT
  rcases (isTautology_iff _).mp hT with ⟨v, hv₁, hv₂⟩
  rw [mem_fullClauseOn] at hv₁ hv₂
  have h1 : true = !(α v) := hv₁.2
  have h2 : false = !(α v) := hv₂.2
  exact Bool.noConfusion (h1.trans h2.symm)

private lemma clauseVars_fullClauseOn {σ : Type*} [DecidableEq σ] (X : Finset σ)
    (α : σ → Bool) : clauseVars (fullClauseOn X α) = X := by
  ext v
  simp only [mem_clauseVars, mem_fullClauseOn]
  constructor
  · rintro ⟨l, ⟨hlv, _⟩, rfl⟩
    exact hlv
  · intro hv
    exact ⟨⟨v, !(α v)⟩, ⟨hv, rfl⟩, rfl⟩

private lemma evalClause_fullClauseOn_iff {σ : Type*} [DecidableEq σ] (X : Finset σ)
    (α β : σ → Bool) :
    evalClause (fullClauseOn X α) β = true ↔ ∃ x ∈ X, β x ≠ α x := by
  rw [evalClause_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hval⟩
    rw [mem_fullClauseOn] at hl
    rw [Literal.eval_eq_true_iff] at hval
    refine ⟨l.var, hl.1, ?_⟩
    rw [hval, hl.2]
    cases α l.var <;> decide
  · rintro ⟨x, hx, hne⟩
    refine ⟨⟨x, !(α x)⟩, (mem_fullClauseOn X α _).mpr ⟨hx, rfl⟩, ?_⟩
    rw [Literal.eval_eq_true_iff]
    cases hb : β x <;> cases ha : α x <;> simp_all

private lemma evalClause_fullClauseOn_self {σ : Type*} [DecidableEq σ] (X : Finset σ)
    (α : σ → Bool) : evalClause (fullClauseOn X α) α = false := by
  rw [Bool.eq_false_iff, ne_eq, evalClause_fullClauseOn_iff]
  rintro ⟨x, _, hne⟩
  exact hne rfl

private lemma linIneq_eval_congr {σ : Type*} {I : LinIneq σ} {α β : σ → Bool}
    (h : ∀ x ∈ I.coeff.support, α x = β x) : I.eval α ↔ I.eval β := by
  rw [LinIneq.eval_def, LinIneq.eval_def]
  have hsum : (∑ x ∈ I.coeff.support, I.coeff x * (if α x then 1 else 0)) =
      ∑ x ∈ I.coeff.support, I.coeff x * (if β x then 1 else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]
  rw [hsum]

private noncomputable def ineqCNF {σ : Type*} [Fintype σ] [DecidableEq σ] (I : LinIneq σ) :
    CNFFormula σ := by
  classical
  exact (Finset.univ.filter fun α : σ → Bool ↦ ¬ I.eval α).image
    (fullClauseOn I.coeff.support)

private lemma mem_ineqCNF_iff {σ : Type*} [Fintype σ] [DecidableEq σ] (I : LinIneq σ)
    (C : Clause σ) :
    C ∈ ineqCNF I ↔ ∃ α : σ → Bool, ¬ I.eval α ∧ fullClauseOn I.coeff.support α = C := by
  classical
  simp [ineqCNF]

private lemma clauseVars_of_mem_ineqCNF {σ : Type*} [Fintype σ] [DecidableEq σ]
    {I : LinIneq σ} {C : Clause σ} (hC : C ∈ ineqCNF I) :
    clauseVars C = I.coeff.support := by
  rcases (mem_ineqCNF_iff I C).mp hC with ⟨α, _, rfl⟩
  exact clauseVars_fullClauseOn I.coeff.support α

private lemma not_isTautology_of_mem_ineqCNF {σ : Type*} [Fintype σ] [DecidableEq σ]
    {I : LinIneq σ} {C : Clause σ} (hC : C ∈ ineqCNF I) : ¬ IsTautology C := by
  rcases (mem_ineqCNF_iff I C).mp hC with ⟨α, _, rfl⟩
  exact not_isTautology_fullClauseOn I.coeff.support α

private lemma satisfies_ineqCNF_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (I : LinIneq σ) (β : σ → Bool) :
    Satisfies (ineqCNF I) β ↔ I.eval β := by
  rw [satisfies_iff]
  constructor
  · intro hsat
    by_contra hnot
    have hmem : fullClauseOn I.coeff.support β ∈ ineqCNF I :=
      (mem_ineqCNF_iff I _).mpr ⟨β, hnot, rfl⟩
    have hev := hsat _ hmem
    rw [evalClause_fullClauseOn_self] at hev
    exact Bool.false_ne_true hev
  · intro hI C hC
    rcases (mem_ineqCNF_iff I C).mp hC with ⟨α, hnot, rfl⟩
    rw [evalClause_fullClauseOn_iff]
    by_contra hall
    push Not at hall
    exact hnot ((linIneq_eval_congr (I := I) hall).mp hI)

private lemma empty_mem_ineqCNF_zeroLeOne {σ : Type*} [Fintype σ] [DecidableEq σ] :
    (∅ : Clause σ) ∈ ineqCNF (LinIneq.zeroLeOne : LinIneq σ) := by
  refine (mem_ineqCNF_iff _ _).mpr ⟨fun _ ↦ false, LinIneq.not_eval_zeroLeOne _, ?_⟩
  simp [fullClauseOn]

private lemma finset_sum_single_apply {σ : Type*} [DecidableEq σ] (s : Finset σ) (c : ℤ)
    (i : σ) : (∑ x ∈ s, Finsupp.single x c) i = if i ∈ s then c else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi, Ne.symm hi]

private lemma coeff_clauseToCP_apply {σ : Type*} [DecidableEq σ] (C : Clause σ)
    (hT : ¬ IsTautology C) (v : σ) :
    (clauseToCP C).coeff v =
      if (⟨v, true⟩ : Literal σ) ∈ C then 1
      else if (⟨v, false⟩ : Literal σ) ∈ C then -1
      else 0 := by
  rw [clauseToCP_eq, clauseToLinIneq_def]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [finset_sum_single_apply, finset_sum_single_apply]
  have hpos : v ∈ (C.filter fun l ↦ l.polarity = true).image Literal.var ↔
      (⟨v, true⟩ : Literal σ) ∈ C := by
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨x, p⟩, ⟨hxC, hp⟩, hvar⟩
      dsimp at hvar hp
      subst hvar hp
      exact hxC
    · intro hv
      exact ⟨⟨v, true⟩, ⟨hv, rfl⟩, rfl⟩
  have hneg : v ∈ (C.filter fun l ↦ l.polarity = false).image Literal.var ↔
      (⟨v, false⟩ : Literal σ) ∈ C := by
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨x, p⟩, ⟨hxC, hp⟩, hvar⟩
      dsimp at hvar hp
      subst hvar hp
      exact hxC
    · intro hv
      exact ⟨⟨v, false⟩, ⟨hv, rfl⟩, rfl⟩
  by_cases ht : (⟨v, true⟩ : Literal σ) ∈ C <;> by_cases hf : (⟨v, false⟩ : Literal σ) ∈ C
  · exact absurd ((isTautology_iff C).mpr ⟨v, ht, hf⟩) hT
  · simp [hpos.mpr ht, mt hneg.mp hf, ht]
  · simp [mt hpos.mp ht, hneg.mpr hf, ht, hf]
  · simp [mt hpos.mp ht, mt hneg.mp hf, ht, hf]

private lemma support_clauseToCP_eq {σ : Type*} [DecidableEq σ] (C : Clause σ)
    (hT : ¬ IsTautology C) : (clauseToCP C).coeff.support = clauseVars C := by
  ext v
  rw [Finsupp.mem_support_iff, coeff_clauseToCP_apply C hT v, mem_clauseVars]
  constructor
  · intro hne
    by_cases ht : (⟨v, true⟩ : Literal σ) ∈ C
    · exact ⟨⟨v, true⟩, ht, rfl⟩
    · by_cases hf : (⟨v, false⟩ : Literal σ) ∈ C
      · exact ⟨⟨v, false⟩, hf, rfl⟩
      · simp [ht, hf] at hne
  · rintro ⟨⟨x, p⟩, hxC, rfl⟩
    cases p
    · by_cases ht : (⟨x, true⟩ : Literal σ) ∈ C
      · exact absurd ((isTautology_iff C).mpr ⟨x, ht, hxC⟩) hT
      · simp [ht, hxC]
    · simp [hxC]

private lemma subset_of_mem_ineqCNF_clauseToCP {σ : Type*} [Fintype σ] [DecidableEq σ]
    {C D : Clause σ} (hD : D ∈ ineqCNF (clauseToCP C)) :
    ¬ IsTautology C ∧ C ⊆ D := by
  rcases (mem_ineqCNF_iff (clauseToCP C) D).mp hD with ⟨α, hnot, rfl⟩
  have hcf : evalClause C α = false := by
    rw [Bool.eq_false_iff, ne_eq, ← eval_clauseToCP]
    exact hnot
  have hT : ¬ IsTautology C := by
    intro hTaut
    rcases (isTautology_iff C).mp hTaut with ⟨v, hvt, hvf⟩
    have hv : evalClause C α = true := by
      rw [evalClause_eq_true_iff]
      cases hvα : α v
      · exact ⟨⟨v, false⟩, hvf, by simp [hvα]⟩
      · exact ⟨⟨v, true⟩, hvt, by simp [hvα]⟩
    rw [hcf] at hv
    exact Bool.false_ne_true hv
  refine ⟨hT, ?_⟩
  intro l hlC
  rw [mem_fullClauseOn, support_clauseToCP_eq C hT]
  refine ⟨mem_clauseVars.mpr ⟨l, hlC, rfl⟩, ?_⟩
  rw [evalClause_eq_false_iff] at hcf
  have hlf := hcf l hlC
  rw [Literal.eval_eq_false_iff] at hlf
  cases hp : l.polarity <;> cases ha : α l.var <;> simp_all

end IneqCNF

/-! ### 2. Bounded-Variable Resolution Completeness and Derivation Gluing -/

section BoundedResolution

private lemma clauseVars_subset_of_subset {α : Type*} [DecidableEq α] {C D : Clause α}
    (hCD : C ⊆ D) : clauseVars C ⊆ clauseVars D := by
  intro v hv
  rcases mem_clauseVars.mp hv with ⟨l, hl, rfl⟩
  exact mem_clauseVars.mpr ⟨l, hCD hl, rfl⟩

private lemma not_isTautology_of_subset {α : Type*} {C D : Clause α}
    (hCD : C ⊆ D) (hD : ¬ IsTautology D) : ¬ IsTautology C := by
  intro hT
  rcases (isTautology_iff C).mp hT with ⟨v, ht, hf⟩
  exact hD ((isTautology_iff D).mpr ⟨v, hCD ht, hCD hf⟩)

private lemma derivation_width_le_of_clauseVars_subset {α : Type*} [DecidableEq α]
    {F : CNFFormula α} {d : Derivation F} {U : Finset α}
    (hU : ∀ E ∈ d.steps, clauseVars E ⊆ U ∧ ¬ IsTautology E) :
    d.width ≤ U.card := by
  rw [Derivation.width_le_iff]
  intro E hE
  rcases hU E hE with ⟨hEU, hET⟩
  rw [card_eq_card_clauseVars_of_not_isTautology hET]
  exact Finset.card_le_card hEU

private def derivationSnoc {α : Type*} [DecidableEq α] {F : CNFFormula α} (d : Derivation F)
    (C : Clause α)
    (hC : C ∈ F ∨ ∃ (j k : Fin d.steps.length) (v : α),
      IsResolvent d.steps[j] d.steps[k] v C) : Derivation F where
  steps := d.steps ++ [C]
  valid i := by
    by_cases hi : i.1 < d.steps.length
    · rw [show (d.steps ++ [C])[i] = d.steps[i.1]'hi from List.getElem_append_left hi]
      rcases d.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
    · have hlen : i.1 < d.steps.length + 1 := by simpa using i.2
      have hi_eq : i.1 = d.steps.length := by omega
      rw [show (d.steps ++ [C])[i] = C by change (d.steps ++ [C])[i.1]'i.2 = C; simp [hi_eq]]
      rcases hC with h | ⟨j, k, v, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres

private def derivationAppend {α : Type*} [DecidableEq α] {F : CNFFormula α}
    (d₁ d₂ : Derivation F) : Derivation F where
  steps := d₁.steps ++ d₂.steps
  valid i := by
    by_cases hi : i.1 < d₁.steps.length
    · rw [show (d₁.steps ++ d₂.steps)[i] = d₁.steps[i.1]'hi from List.getElem_append_left hi]
      rcases d₁.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
    · have hge : d₁.steps.length ≤ i.1 := by omega
      have hlen : i.1 < d₁.steps.length + d₂.steps.length := by simpa using i.2
      have hi2 : i.1 - d₁.steps.length < d₂.steps.length := by omega
      rw [show (d₁.steps ++ d₂.steps)[i] = d₂.steps[i.1 - d₁.steps.length]'hi2 from
        List.getElem_append_right hge]
      rcases d₂.valid ⟨i.1 - d₁.steps.length, hi2⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · have hj' : j.1 < i.1 - d₁.steps.length := hj
        have hk' : k.1 < i.1 - d₁.steps.length := hk
        refine Or.inr ⟨⟨d₁.steps.length + j.1, by rw [List.length_append]; omega⟩,
          ⟨d₁.steps.length + k.1, by rw [List.length_append]; omega⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_right (Nat.le_add_right d₁.steps.length j.1),
          List.getElem_append_right (Nat.le_add_right d₁.steps.length k.1)] using hres

private def derivationTransSub {α : Type*} [DecidableEq α] {F G : CNFFormula α}
    (ρ : Derivation F) (hG : ∀ E ∈ G, E ∈ ρ.steps) (d : Derivation G) : Derivation F where
  steps := ρ.steps ++ d.steps
  valid i := by
    by_cases hi : i.1 < ρ.steps.length
    · rw [show (ρ.steps ++ d.steps)[i] = ρ.steps[i.1]'hi from List.getElem_append_left hi]
      rcases ρ.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
    · have hge : ρ.steps.length ≤ i.1 := by omega
      have hlen : i.1 < ρ.steps.length + d.steps.length := by simpa using i.2
      have hi2 : i.1 - ρ.steps.length < d.steps.length := by omega
      rw [show (ρ.steps ++ d.steps)[i] = d.steps[i.1 - ρ.steps.length]'hi2 from
        List.getElem_append_right hge]
      rcases d.valid ⟨i.1 - ρ.steps.length, hi2⟩ with hmemG | ⟨j, k, v, hj, hk, hres⟩
      · rcases List.getElem_of_mem (hG _ hmemG) with ⟨m, hm, hm_eq⟩
        have hm_eq' : d.steps[i.1 - ρ.steps.length]'hi2 = ρ.steps[m]'hm := hm_eq.symm
        rw [hm_eq']
        rcases ρ.valid ⟨m, hm⟩ with hF | ⟨j, k, v, hj, hk, hres⟩
        · exact Or.inl hF
        · have _hj' : j.1 < m := hj
          have _hk' : k.1 < m := hk
          refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
            ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v,
            by dsimp only; omega, by dsimp only; omega, ?_⟩
          simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
      · have hj' : j.1 < i.1 - ρ.steps.length := hj
        have hk' : k.1 < i.1 - ρ.steps.length := hk
        refine Or.inr ⟨⟨ρ.steps.length + j.1, by rw [List.length_append]; omega⟩,
          ⟨ρ.steps.length + k.1, by rw [List.length_append]; omega⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_right (Nat.le_add_right ρ.steps.length j.1),
          List.getElem_append_right (Nat.le_add_right ρ.steps.length k.1)] using hres

private lemma clauseVars_insert_literal {α : Type*} [DecidableEq α] (v : α) (b : Bool)
    (C : Clause α) : clauseVars (insert (⟨v, b⟩ : Literal α) C) = insert v (clauseVars C) := by
  ext x
  simp [mem_clauseVars, eq_comm]

private lemma not_isTautology_insert_of_notMem {α : Type*} [DecidableEq α] {v : α} (b : Bool)
    {C : Clause α} (hv : v ∉ clauseVars C) (hT : ¬ IsTautology C) :
    ¬ IsTautology (insert (⟨v, b⟩ : Literal α) C) := by
  intro hTaut
  rcases (isTautology_iff _).mp hTaut with ⟨w, hwt, hwf⟩
  simp only [Finset.mem_insert] at hwt hwf
  rcases hwt with hwt | hwt <;> rcases hwf with hwf | hwf
  · have h1 := congrArg Literal.polarity hwt
    have h2 := congrArg Literal.polarity hwf
    simp only at h1 h2
    exact Bool.noConfusion (h1.trans h2.symm)
  · have hvw : v = w := (congrArg Literal.var hwt).symm
    subst hvw
    exact hv (mem_clauseVars.mpr ⟨⟨v, false⟩, hwf, rfl⟩)
  · have hvw : v = w := (congrArg Literal.var hwf).symm
    subst hvw
    exact hv (mem_clauseVars.mpr ⟨⟨v, true⟩, hwt, rfl⟩)
  · exact hT ((isTautology_iff C).mpr ⟨w, hwt, hwf⟩)

private lemma exists_subclause_derivation_of_entails_on_aux {σ : Type*} [DecidableEq σ]
    (U : Finset σ) (G : CNFFormula σ)
    (hGU : ∀ D ∈ G, clauseVars D ⊆ U) (hGT : ∀ D ∈ G, ¬ IsTautology D) :
    ∀ (k : ℕ) (C : Clause σ), (U \ clauseVars C).card = k →
      clauseVars C ⊆ U → ¬ IsTautology C → EntailsClause G C →
      ∃ (C' : Clause σ) (d : Derivation G),
        C' ⊆ C ∧ C' ∈ d.steps ∧ ∀ E ∈ d.steps, clauseVars E ⊆ U ∧ ¬ IsTautology E := by
  intro k
  induction k with
  | zero =>
    intro C hk hCU hCT hEnt
    have hsdiff : U \ clauseVars C = ∅ := Finset.card_eq_zero.mp hk
    have hUC : U ⊆ clauseVars C := Finset.sdiff_eq_empty_iff_subset.mp hsdiff
    have heqU : clauseVars C = U := Finset.Subset.antisymm hCU hUC
    classical
    let β : σ → Bool := fun x ↦ if (⟨x, true⟩ : Literal σ) ∈ C then false else true
    have hCβ : evalClause C β = false := by
      rw [evalClause_eq_false_iff]
      rintro ⟨x, p⟩ hlC
      rw [Literal.eval_eq_false_iff]
      cases p
      · have hnt : (⟨x, true⟩ : Literal σ) ∉ C :=
          fun ht ↦ hCT ((isTautology_iff C).mpr ⟨x, ht, hlC⟩)
        simp [β, hnt]
      · simp [β, hlC]
    have hnsat : ¬ Satisfies G β := by
      intro hsat
      have hCt := (entailsClause_iff G C).mp hEnt β hsat
      rw [hCβ] at hCt
      exact Bool.false_ne_true hCt
    rw [satisfies_iff] at hnsat
    push Not at hnsat
    rcases hnsat with ⟨D, hDG, hDne⟩
    have hDβ : evalClause D β = false := Bool.eq_false_iff.mpr hDne
    have hDC : D ⊆ C := by
      rintro ⟨x, p⟩ hlD
      have hxC : x ∈ clauseVars C := heqU ▸ hGU D hDG (mem_clauseVars.mpr ⟨⟨x, p⟩, hlD, rfl⟩)
      rcases mem_clauseVars.mp hxC with ⟨⟨x', q⟩, hlC, hxeq⟩
      dsimp at hxeq
      subst x'
      rw [evalClause_eq_false_iff] at hDβ hCβ
      have h1 := (Literal.eval_eq_false_iff _ _).mp (hDβ ⟨x, p⟩ hlD)
      have h2 := (Literal.eval_eq_false_iff _ _).mp (hCβ ⟨x, q⟩ hlC)
      have hpq : p = q := by
        cases hbx : β x <;> cases p <;> cases q <;> simp_all
      subst hpq
      exact hlC
    refine ⟨D, ⟨[D], fun _ ↦ Or.inl (by simp [hDG])⟩, hDC, List.mem_singleton_self D, ?_⟩
    intro E hE
    rw [List.mem_singleton] at hE
    rcases hE with rfl
    exact ⟨hGU E hDG, hGT E hDG⟩
  | succ k ih =>
    intro C hk hCU hCT hEnt
    have hne : (U \ clauseVars C).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨v, hv⟩
    rw [Finset.mem_sdiff] at hv
    rcases hv with ⟨hvU, hvC⟩
    let C₁ : Clause σ := insert ⟨v, true⟩ C
    let C₀ : Clause σ := insert ⟨v, false⟩ C
    have hC₁_vars : clauseVars C₁ = insert v (clauseVars C) := clauseVars_insert_literal v true C
    have hC₀_vars : clauseVars C₀ = insert v (clauseVars C) := clauseVars_insert_literal v false C
    have hC₁_U : clauseVars C₁ ⊆ U := by
      rw [hC₁_vars]; exact Finset.insert_subset_iff.mpr ⟨hvU, hCU⟩
    have hC₀_U : clauseVars C₀ ⊆ U := by
      rw [hC₀_vars]; exact Finset.insert_subset_iff.mpr ⟨hvU, hCU⟩
    have hC₁_T : ¬ IsTautology C₁ := not_isTautology_insert_of_notMem true hvC hCT
    have hC₀_T : ¬ IsTautology C₀ := not_isTautology_insert_of_notMem false hvC hCT
    have hC₁_Ent : EntailsClause G C₁ := (entailsClause_iff G C₁).mpr fun β hβ ↦ by
      rcases (evalClause_eq_true_iff C β).mp ((entailsClause_iff G C).mp hEnt β hβ) with
        ⟨l, hl, hval⟩
      exact (evalClause_eq_true_iff C₁ β).mpr ⟨l, Finset.mem_insert_of_mem hl, hval⟩
    have hC₀_Ent : EntailsClause G C₀ := (entailsClause_iff G C₀).mpr fun β hβ ↦ by
      rcases (evalClause_eq_true_iff C β).mp ((entailsClause_iff G C).mp hEnt β hβ) with
        ⟨l, hl, hval⟩
      exact (evalClause_eq_true_iff C₀ β).mpr ⟨l, Finset.mem_insert_of_mem hl, hval⟩
    have hcard_er : (U \ insert v (clauseVars C)).card = k := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvU, hvC⟩), hk]
      omega
    rcases ih C₁ (by rw [hC₁_vars]; exact hcard_er) hC₁_U hC₁_T hC₁_Ent with
      ⟨C₁', d₁, hC₁'sub, hC₁'mem, hd₁⟩
    rcases ih C₀ (by rw [hC₀_vars]; exact hcard_er) hC₀_U hC₀_T hC₀_Ent with
      ⟨C₀', d₀, hC₀'sub, hC₀'mem, hd₀⟩
    by_cases h1 : (⟨v, true⟩ : Literal σ) ∈ C₁'
    · by_cases h0 : (⟨v, false⟩ : Literal σ) ∈ C₀'
      · let R : Clause σ := resolvent C₁' C₀' v
        have hRC : R ⊆ C := by
          intro l hlR
          dsimp only [R] at hlR
          rw [resolvent_apply, Finset.mem_union, Finset.mem_erase, Finset.mem_erase] at hlR
          rcases hlR with ⟨hlne, hl1⟩ | ⟨hlne, hl0⟩
          · exact (Finset.mem_insert.mp (hC₁'sub hl1)).resolve_left hlne
          · exact (Finset.mem_insert.mp (hC₀'sub hl0)).resolve_left hlne
        have hRU : clauseVars R ⊆ U := (clauseVars_subset_of_subset hRC).trans hCU
        have hRT : ¬ IsTautology R := not_isTautology_of_subset hRC hCT
        let d₁₂ := derivationAppend d₁ d₀
        have hmem₁ : C₁' ∈ d₁₂.steps := List.mem_append_left d₀.steps hC₁'mem
        have hmem₀ : C₀' ∈ d₁₂.steps := List.mem_append_right d₁.steps hC₀'mem
        rcases List.getElem_of_mem hmem₁ with ⟨j, hj, hj_eq⟩
        rcases List.getElem_of_mem hmem₀ with ⟨m, hm, hm_eq⟩
        refine ⟨R, derivationSnoc d₁₂ R
          (Or.inr ⟨⟨j, hj⟩, ⟨m, hm⟩, v, by simpa [hj_eq, hm_eq] using ⟨h1, h0, rfl⟩⟩),
          hRC, ?_, ?_⟩
        · simp [derivationSnoc]
        · intro E hE
          dsimp only [derivationSnoc, d₁₂, derivationAppend] at hE
          simp only [List.mem_append, List.mem_singleton] at hE
          rcases hE with (hE | hE) | rfl
          · exact hd₁ E hE
          · exact hd₀ E hE
          · exact ⟨hRU, hRT⟩
      · refine ⟨C₀', d₀, ?_, hC₀'mem, hd₀⟩
        intro l hl
        exact (Finset.mem_insert.mp (hC₀'sub hl)).resolve_left (fun heq ↦ h0 (heq ▸ hl))
    · refine ⟨C₁', d₁, ?_, hC₁'mem, hd₁⟩
      intro l hl
      exact (Finset.mem_insert.mp (hC₁'sub hl)).resolve_left (fun heq ↦ h1 (heq ▸ hl))

private lemma exists_subclause_derivation_of_entails_on {σ : Type*} [DecidableEq σ]
    {U : Finset σ} {G : CNFFormula σ} {C : Clause σ}
    (hGU : ∀ D ∈ G, clauseVars D ⊆ U) (hGT : ∀ D ∈ G, ¬ IsTautology D)
    (hCU : clauseVars C ⊆ U) (hCT : ¬ IsTautology C) (hEnt : EntailsClause G C) :
    ∃ (C' : Clause σ) (d : Derivation G), C' ⊆ C ∧ C' ∈ d.steps ∧ d.width ≤ U.card := by
  rcases exists_subclause_derivation_of_entails_on_aux U G hGU hGT (U \ clauseVars C).card C
      rfl hCU hCT hEnt with ⟨C', d, hsub, hmem, hU⟩
  exact ⟨C', d, hsub, hmem, derivation_width_le_of_clauseVars_subset hU⟩

private lemma extend_derivation_for_list {σ : Type*} [DecidableEq σ] {F G : CNFFormula σ}
    {s : ℕ} (L : List (Clause σ))
    (hL : ∀ C ∈ L, ∃ (C' : Clause σ) (d : Derivation G),
      C' ⊆ C ∧ C' ∈ d.steps ∧ d.width ≤ s) :
    ∀ (ρ : Derivation F), (∀ E ∈ G, E ∈ ρ.steps) → ρ.width ≤ s →
      ∃ ρ' : Derivation F,
        (∀ E ∈ ρ.steps, E ∈ ρ'.steps) ∧
        (∀ C ∈ L, ∃ C' ∈ ρ'.steps, C' ⊆ C) ∧
        ρ'.width ≤ s := by
  induction L with
  | nil =>
    intro ρ _ hρw
    exact ⟨ρ, fun _ h ↦ h, fun _ h ↦ absurd h List.not_mem_nil, hρw⟩
  | cons C rest ih =>
    intro ρ hG hρw
    rcases hL C List.mem_cons_self with ⟨C', d, hC'sub, hC'd, hdw⟩
    let ρ₁ := derivationTransSub ρ hG d
    have hG₁ : ∀ E ∈ G, E ∈ ρ₁.steps := fun E hE ↦ List.mem_append_left d.steps (hG E hE)
    have hρ₁w : ρ₁.width ≤ s := (Derivation.width_le_iff ρ₁).mpr fun E hE ↦ by
      simp only [ρ₁, derivationTransSub, List.mem_append] at hE
      rcases hE with hE | hE
      · exact (ρ.card_le_width_of_mem hE).trans hρw
      · exact (d.card_le_width_of_mem hE).trans hdw
    rcases ih (fun D hD ↦ hL D (List.mem_cons_of_mem C hD)) ρ₁ hG₁ hρ₁w with
      ⟨ρ', hsub', hcov', hρ'w⟩
    refine ⟨ρ', fun E hE ↦ hsub' E (List.mem_append_left d.steps hE), ?_, hρ'w⟩
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hDrest
    · exact ⟨C', hsub' C' (List.mem_append_right ρ.steps hC'd), hC'sub⟩
    · exact hcov' D hDrest

end BoundedResolution

/-! ### 3. Simulation of Cutting Planes by Bounded-Width Resolution (Lemma 4.3) -/

section Lemma43

private lemma simulation_invariant {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F : CNFFormula σ} (π : CPSpaceDeriv (cnfToCP F)) :
    ∀ (t : ℕ) (ht : t < π.configs.length),
      ∃ ρ : Derivation F,
        ρ.width ≤ π.varSetSpace ∧
        ∀ I ∈ π.configs[t], ∀ C ∈ ineqCNF I, ∃ C' ∈ ρ.steps, C' ⊆ C := by
  intro t
  induction t with
  | zero =>
    intro ht
    have h0 : π.configs[0] = ∅ := by
      simpa [List.head_eq_getElem] using π.start_empty
    refine ⟨⟨[], fun i ↦ Fin.elim0 i⟩, by simp, ?_⟩
    intro I hI
    rw [h0] at hI
    exact absurd hI (Finset.notMem_empty I)
  | succ t ih =>
    intro ht
    rcases ih (Nat.lt_of_succ_lt ht) with ⟨ρ_t, hρw, hcov⟩
    let s := π.varSetSpace
    let M_t := π.configs[t]
    let M_next := π.configs[t + 1]
    have hMnext_s : varSetSpaceConfig M_next ≤ s :=
      (π.varSetSpace_le_iff s).mp le_rfl M_next (List.getElem_mem ht)
    have hstep : IsCPStep (cnfToCP F) M_t M_next := π.step_valid t ht
    rw [isCPStep_iff] at hstep
    rcases hstep with ⟨J, hJF, hins⟩ | ⟨J, hinf, hins⟩ | hsub
    · rcases (mem_cnfToCP_iff F J).mp hJF with ⟨C₀, hC₀F, rfl⟩
      have hins' := (isInsertConfig_iff _ _ _).mp hins
      by_cases hT : IsTautology C₀
      · refine ⟨ρ_t, hρw, fun I hI C hC ↦ ?_⟩
        rcases (hins' I).mp hI with rfl | hIMt
        · exact absurd hT (subset_of_mem_ineqCNF_clauseToCP hC).1
        · exact hcov I hIMt C hC
      · have hC₀card : C₀.card ≤ s := by
          rw [card_eq_card_clauseVars_of_not_isTautology hT, ← support_clauseToCP_eq C₀ hT]
          have hJ_in : clauseToCP C₀ ∈ M_next := (hins' _).mpr (Or.inl rfl)
          calc (clauseToCP C₀).coeff.support.card
              ≤ (M_next.biUnion fun I ↦ I.coeff.support).card :=
                Finset.card_le_card
                  (Finset.subset_biUnion_of_mem (fun I : LinIneq σ ↦ I.coeff.support) hJ_in)
            _ = varSetSpaceConfig M_next := (varSetSpaceConfig_eq M_next).symm
            _ ≤ s := hMnext_s
        let ρ_next := derivationSnoc ρ_t C₀ (Or.inl hC₀F)
        have hρ_next_w : ρ_next.width ≤ s := (Derivation.width_le_iff ρ_next).mpr fun E hE ↦ by
          simp only [ρ_next, derivationSnoc, List.mem_append, List.mem_singleton] at hE
          rcases hE with hE | rfl
          · exact (ρ_t.card_le_width_of_mem hE).trans hρw
          · exact hC₀card
        refine ⟨ρ_next, hρ_next_w, fun I hI C hC ↦ ?_⟩
        rcases (hins' I).mp hI with rfl | hIMt
        · exact ⟨C₀, by simp [ρ_next, derivationSnoc], (subset_of_mem_ineqCNF_clauseToCP hC).2⟩
        · rcases hcov I hIMt C hC with ⟨C', hC'mem, hC'sub⟩
          exact ⟨C', by simp [ρ_next, derivationSnoc, hC'mem], hC'sub⟩
    · let U : Finset σ := M_next.biUnion fun I ↦ I.coeff.support
      have hUcard : U.card ≤ s := by
        simpa [U, varSetSpaceConfig_eq] using hMnext_s
      have hins' := (isInsertConfig_iff _ _ _).mp hins
      have hMt_sub : M_t ⊆ M_next := fun I hI ↦ (hins' I).mpr (Or.inr hI)
      have hJ_mem : J ∈ M_next := (hins' J).mpr (Or.inl rfl)
      let G : CNFFormula σ := by
        classical exact ρ_t.steps.toFinset.filter fun C' ↦ ∃ I ∈ M_t, ∃ D ∈ ineqCNF I, C' ⊆ D
      have hG_steps : ∀ E ∈ G, E ∈ ρ_t.steps := by
        classical
        intro E hE
        exact List.mem_toFinset.mp (Finset.mem_filter.mp hE).1
      have hGU : ∀ E ∈ G, clauseVars E ⊆ U := by
        classical
        intro E hE
        rcases (Finset.mem_filter.mp hE).2 with ⟨I, hIMt, D, hD, hED⟩
        have hDU : clauseVars D ⊆ U := by
          rw [clauseVars_of_mem_ineqCNF hD]
          exact Finset.subset_biUnion_of_mem (fun I ↦ I.coeff.support) (hMt_sub hIMt)
        exact (clauseVars_subset_of_subset hED).trans hDU
      have hGT : ∀ E ∈ G, ¬ IsTautology E := by
        classical
        intro E hE
        rcases (Finset.mem_filter.mp hE).2 with ⟨_, _, D, hD, hED⟩
        exact not_isTautology_of_subset hED (not_isTautology_of_mem_ineqCNF hD)
      have hL : ∀ C ∈ (ineqCNF J).toList, ∃ (C' : Clause σ) (d : Derivation G),
          C' ⊆ C ∧ C' ∈ d.steps ∧ d.width ≤ s := by
        intro C hCL
        have hC : C ∈ ineqCNF J := Finset.mem_toList.mp hCL
        have hCU : clauseVars C ⊆ U := by
          rw [clauseVars_of_mem_ineqCNF hC]
          exact Finset.subset_biUnion_of_mem (fun I ↦ I.coeff.support) hJ_mem
        have hCT : ¬ IsTautology C := not_isTautology_of_mem_ineqCNF hC
        have hEnt : EntailsClause G C := (entailsClause_iff G C).mpr fun β hβ ↦ by
          have hMt_eval : ∀ I ∈ M_t, I.eval β := by
            intro I hIMt
            rw [← satisfies_ineqCNF_iff I β, satisfies_iff]
            intro D hD
            rcases hcov I hIMt D hD with ⟨C', hC'mem, hC'sub⟩
            have hC'G : C' ∈ G := by
              classical
              exact Finset.mem_filter.mpr
                ⟨List.mem_toFinset.mpr hC'mem, I, hIMt, D, hD, hC'sub⟩
            rcases (evalClause_eq_true_iff C' β).mp ((satisfies_iff G β).mp hβ C' hC'G) with
              ⟨l, hl, hval⟩
            exact (evalClause_eq_true_iff D β).mpr ⟨l, hC'sub hl, hval⟩
          exact (satisfies_iff (ineqCNF J) β).mp
            ((satisfies_ineqCNF_iff J β).mpr (hinf.eval hMt_eval)) C hC
        rcases exists_subclause_derivation_of_entails_on hGU hGT hCU hCT hEnt with
          ⟨C', d, hC'sub, hC'mem, hdw⟩
        exact ⟨C', d, hC'sub, hC'mem, hdw.trans hUcard⟩
      rcases extend_derivation_for_list (ineqCNF J).toList hL ρ_t hG_steps hρw with
        ⟨ρ_next, hsub_next, hcov_J, hρ_next_w⟩
      refine ⟨ρ_next, hρ_next_w, fun I hI C hC ↦ ?_⟩
      rcases (hins' I).mp hI with rfl | hIMt
      · exact hcov_J C (Finset.mem_toList.mpr hC)
      · rcases hcov I hIMt C hC with ⟨C', hC'mem, hC'sub⟩
        exact ⟨C', hsub_next C' hC'mem, hC'sub⟩
    · refine ⟨ρ_t, hρw, fun I hI C hC ↦ hcov I (hsub hI) C hC⟩

/-- **Lemma 4.3 (derivation-level, variable space without repetitions)**: every Cutting Planes
refutation `π` of `cnfToCP F` can be simulated by a Resolution refutation of `F` of width at most
`π.varSetSpace`, so `minRefutationWidth F ≤ π.varSetSpace`. -/
theorem lemma_4_3_deriv_varSetSpace {σ : Type*} [Finite σ] [DecidableEq σ] {F : CNFFormula σ}
    (π : CPSpaceDeriv (cnfToCP F)) (href : π.IsRefutation) :
    PropositionalResolution.minRefutationWidth F ≤ π.varSetSpace := by
  have : Fintype σ := Fintype.ofFinite σ
  have hlen : 0 < π.configs.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.configs.length - 1 < π.configs.length := Nat.sub_lt hlen Nat.one_pos
  rcases simulation_invariant π (π.configs.length - 1) hlt with ⟨ρ, hρw, hcov⟩
  have hzero : LinIneq.zeroLeOne ∈ π.configs[π.configs.length - 1] := by
    have hlast : π.configs.getLast π.nonempty = π.configs[π.configs.length - 1] :=
      List.getLast_eq_getElem π.nonempty
    exact hlast ▸ (π.isRefutation_iff).mp href
  rcases hcov LinIneq.zeroLeOne hzero ∅ empty_mem_ineqCNF_zeroLeOne with ⟨C', hC'mem, hC'sub⟩
  have hC'eq : C' = ∅ := Finset.subset_empty.mp hC'sub
  subst hC'eq
  exact (PropositionalResolution.minRefutationWidth_le ⟨ρ, hC'mem⟩).trans hρw

/-- **Lemma 4.3 (variable space without repetitions)**: the minimal Resolution refutation width of
`F` is at most the minimum variable space without repetitions of refuting `cnfToCP F` in Cutting
Planes. -/
theorem lemma_4_3_varSetSpace {σ : Type*} [Finite σ] [DecidableEq σ] {F : CNFFormula σ}
    (hF : ∃ π : CPSpaceDeriv (cnfToCP F), π.IsRefutation) :
    PropositionalResolution.minRefutationWidth F ≤ minVarSetSpace (cnfToCP F) :=
  le_minVarSetSpace hF fun π hπ ↦ lemma_4_3_deriv_varSetSpace π hπ

/-- **Lemma 4.3 (variable instance space)**: the minimal Resolution refutation width of `F` is at
most the minimum variable instance space of refuting `cnfToCP F` in Cutting Planes. -/
theorem lemma_4_3 {σ : Type*} [Finite σ] [DecidableEq σ] {F : CNFFormula σ}
    (hF : ∃ π : CPSpaceDeriv (cnfToCP F), π.IsRefutation) :
    PropositionalResolution.minRefutationWidth F ≤ minVarInstanceSpace (cnfToCP F) :=
  le_minVarInstanceSpace hF fun π hπ ↦
    (lemma_4_3_deriv_varSetSpace π hπ).trans π.varSetSpace_le_varInstanceSpace

end Lemma43

end Papers.lipics_ccc_2015_433
