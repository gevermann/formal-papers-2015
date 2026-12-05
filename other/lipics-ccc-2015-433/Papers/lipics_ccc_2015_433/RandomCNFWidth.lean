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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ben-Sasson–Wigderson Random $k$-CNF Linear Resolution Width Lower Bound

Formalization of the Ben-Sasson–Wigderson (2001) linear Resolution width lower bound for random
$k$-CNF formulas (`k ≥ 3`), used as an input in Corollary 4.4 of Galesi, Pudlák, and Thapen
(CCC 2015), *The Space Complexity of Cutting Planes Refutations*.

## Main declarations

* `KClause`, `RandomKCNF`, `RandomKCNF.toCNF`, `uniformProb`: finite probability space of random
  $k$-CNF formulas with $m$ independent non-tautological $k$-clauses over $n$ variables.
* `card_kClause`, `randomKCNF_unsat_prob_tendsto_zero`: exact counting of $k$-clauses and high
  probability unsatisfiability for clause density $\Delta > 2^k \ln 2$.
* `two_mul_vars_sub_boundary_le`, `satisfiable_of_vars_ge_card`,
  `minRefutationWidth_ge_of_expansion`: Hall's marriage theorem and boundary-expansion width bound.
* `randomKCNF_unsat_and_linear_width`, `randomKCNF_unsat_and_linear_width_std`: for $k \ge 3$ and
  $\Delta > 2^k \ln 2$, with probability tending to $1$ as $n \to \infty$, a random $k$-CNF is
  unsatisfiable and requires Resolution width $\Omega(n)$.
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 1. Random $k$-CNF Probability Space -/

section ProbabilitySpace

/-- A non-tautological $k$-clause over `Fin n`. -/
abbrev KClause (n k : ℕ) : Type :=
  { C : Clause (Fin n) // C.card = k ∧ ¬ IsTautology C }

/-- Scoped `Fintype` instance for non-tautological `k`-clauses over `Fin n`. -/
noncomputable scoped instance instFintypeKClause (n k : ℕ) : Fintype (KClause n k) := by
  classical
  exact Subtype.fintype _

/-- Outcome space of $m$ ordered $k$-clauses over `Fin n`. -/
abbrev RandomKCNF (n k m : ℕ) : Type :=
  Fin m → KClause n k

/-- The CNF formula determined by an outcome `ω : RandomKCNF n k m`. -/
def RandomKCNF.toCNF {n k m : ℕ} (ω : RandomKCNF n k m) : CNFFormula (Fin n) :=
  Finset.univ.image fun j ↦ (ω j).1

theorem RandomKCNF.toCNF_def {n k m : ℕ} :
    (RandomKCNF.toCNF : RandomKCNF n k m → CNFFormula (Fin n)) =
      fun ω ↦ Finset.univ.image fun j ↦ (ω j).1 := by rfl

@[simp] theorem RandomKCNF.mem_toCNF_iff {n k m : ℕ} (ω : RandomKCNF n k m) (C : Clause (Fin n)) :
    C ∈ ω.toCNF ↔ ∃ j : Fin m, (ω j).1 = C := by
  simp [RandomKCNF.toCNF]

/-- Uniform probability of an event `E` on a finite type `α`. -/
noncomputable def uniformProb {α : Type*} [Fintype α] (E : Set α) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun x : α ↦ x ∈ E)).card : ℝ) / (Fintype.card α : ℝ)

theorem uniformProb_nonneg {α : Type*} [Fintype α] (E : Set α) : 0 ≤ uniformProb E := by
  classical
  unfold uniformProb
  positivity

theorem uniformProb_le_one {α : Type*} [Fintype α] (E : Set α) : uniformProb E ≤ 1 := by
  classical
  unfold uniformProb
  by_cases h0 : Fintype.card α = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

theorem uniformProb_mono {α : Type*} [Fintype α] {A B : Set α} (hAB : A ⊆ B) :
    uniformProb A ≤ uniformProb B := by
  classical
  unfold uniformProb
  gcongr with x

theorem uniformProb_compl {α : Type*} [Fintype α] [Nonempty α] (E : Set α) :
    1 - uniformProb Eᶜ = uniformProb E := by
  classical
  unfold uniformProb
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  have hcompl : Fintype.card { x : α // x ∈ Eᶜ } =
    Fintype.card α - Fintype.card { x : α // x ∈ E } := by
    have h1 : Fintype.card { x : α // x ∈ Eᶜ } = Fintype.card { x : α // ¬ x ∈ E } :=
      Fintype.card_congr (Equiv.refl _)
    rw [h1, Fintype.card_subtype_compl]
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcompl, Nat.cast_sub (Fintype.card_subtype_le _), one_sub_div hpos]
  ring

theorem uniformProb_union_le {α : Type*} [Fintype α] (A B : Set α) :
    uniformProb (A ∪ B) ≤ uniformProb A + uniformProb B := by
  classical
  unfold uniformProb
  rw [← add_div]
  gcongr
  have hsub : Finset.univ.filter (fun x : α ↦ x ∈ A ∪ B) ⊆
      Finset.univ.filter (fun x : α ↦ x ∈ A) ∪ Finset.univ.filter (fun x : α ↦ x ∈ B) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      Finset.mem_union] at hx ⊢
    exact hx
  have hle : (Finset.univ.filter (fun x : α ↦ x ∈ A ∪ B)).card ≤
      (Finset.univ.filter (fun x : α ↦ x ∈ A)).card +
        (Finset.univ.filter (fun x : α ↦ x ∈ B)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa using Nat.cast_le (α := ℝ).mpr hle

theorem uniformProb_iUnion_le {α ι : Type*} [Fintype α] (s : Finset ι) (E : ι → Set α) :
    uniformProb (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, uniformProb (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [uniformProb]
  | insert i s his ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    exact (uniformProb_union_le _ _).trans (add_le_add le_rfl ih)

theorem uniformProb_iUnion_fintype_le {α ι : Type*} [Fintype α] [Fintype ι] (E : ι → Set α) :
    uniformProb (⋃ i : ι, E i) ≤ ∑ i : ι, uniformProb (E i) := by
  have hEq : (⋃ i : ι, E i) = ⋃ i ∈ (Finset.univ : Finset ι), E i := by simp
  rw [hEq]
  exact uniformProb_iUnion_le Finset.univ E

end ProbabilitySpace

/-! ### 2. Exact Counting of `KClause n k` and Product Events -/

section Counting

private noncomputable def mkKClause {n k : ℕ}
    (S : (Finset.univ : Finset (Fin n)).powersetCard k) (p : S.1 → Bool) : KClause n k :=
  ⟨S.1.attach.image (fun v ↦ ⟨v.1, p v⟩), by
    have hinj : Function.Injective (fun v : S.1 ↦ (⟨v.1, p v⟩ : Literal (Fin n))) := by
      intro u v huv
      exact Subtype.ext (congrArg Literal.var huv)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    exact (Finset.mem_powersetCard.mp S.2).2, by
    rw [isTautology_iff]
    rintro ⟨x, hx1, hx2⟩
    rcases Finset.mem_image.mp hx1 with ⟨u, _, hu⟩
    rcases Finset.mem_image.mp hx2 with ⟨v, _, hv⟩
    have huv : u = v := Subtype.ext ((congrArg Literal.var hu).trans (congrArg Literal.var hv).symm)
    subst huv
    have hp1 : p u = true := congrArg Literal.polarity hu
    have hp2 : p u = false := congrArg Literal.polarity hv
    simp [hp1] at hp2⟩

private lemma clauseVars_mkKClause {n k : ℕ}
    (S : (Finset.univ : Finset (Fin n)).powersetCard k) (p : S.1 → Bool) :
    clauseVars (mkKClause S p).1 = S.1 := by
  ext x
  simp only [mkKClause, mem_clauseVars, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨l, ⟨v, hv, rfl⟩, rfl⟩
    exact hv
  · intro hx
    exact ⟨⟨x, p ⟨x, hx⟩⟩, ⟨x, hx, rfl⟩, rfl⟩

private lemma heq_fun_of_finset_eq {α β : Type*} {S₁ S₂ : Finset α} (h : S₁ = S₂)
    (f : S₁ → β) (g : S₂ → β) (hfg : ∀ x (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂), f ⟨x, hx₁⟩ = g ⟨x, hx₂⟩) :
    HEq f g := by
  subst h
  exact heq_of_eq (funext fun x ↦ hfg x.1 x.2 x.2)

private noncomputable def kClauseEquiv (n k : ℕ) :
    KClause n k ≃ Σ S : (Finset.univ : Finset (Fin n)).powersetCard k, (S.1 → Bool) where
  toFun C := by
    classical
    refine ⟨⟨clauseVars C.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
      fun v ↦ decide ((⟨v.1, true⟩ : Literal (Fin n)) ∈ C.1)⟩
    exact (card_eq_card_clauseVars_of_not_isTautology C.2.2).symm.trans C.2.1
  invFun x := mkKClause x.1 x.2
  left_inv C := by
    classical
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      simp only [mkKClause, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hl
      rcases hl with ⟨v, hv, rfl⟩
      by_cases hpos : (⟨v, true⟩ : Literal (Fin n)) ∈ C.1
      · simp [hpos]
      · rcases mem_clauseVars.mp hv with ⟨l', hl'C, hl'v⟩
        have hpol : l'.polarity = false := by
          cases hp : l'.polarity
          · rfl
          · exfalso
            apply hpos
            have : (⟨v, true⟩ : Literal (Fin n)) = l' := Literal.ext hl'v.symm hp.symm
            rwa [this]
        have hl'_eq : (⟨v, false⟩ : Literal (Fin n)) = l' := Literal.ext hl'v.symm hpol.symm
        simpa [hpos, hl'_eq] using hl'C
    · rw [(mkKClause _ _).2.1, C.2.1]
  right_inv x := by
    classical
    rcases x with ⟨S, p⟩
    have hvars : clauseVars (mkKClause S p).1 = S.1 := clauseVars_mkKClause S p
    refine Sigma.ext (Subtype.ext hvars) ?_
    refine heq_fun_of_finset_eq hvars _ p fun v hv₁ hv₂ ↦ ?_
    dsimp only
    by_cases hmem : (⟨v, true⟩ : Literal (Fin n)) ∈ (mkKClause S p).1
    · rw [decide_eq_true hmem]
      simp only [mkKClause, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      rcases hmem with ⟨u, hu, hEq⟩
      have huv : u = v := congrArg Literal.var hEq
      subst huv
      exact (congrArg Literal.polarity hEq).symm
    · rw [decide_eq_false hmem]
      by_contra hne
      have hpt : p ⟨v, hv₂⟩ = true := Bool.eq_true_of_not_eq_false (Ne.symm hne)
      apply hmem
      simp only [mkKClause, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨v, hv₂, by simp [hpt]⟩

theorem card_kClause (n k : ℕ) : Fintype.card (KClause n k) = n.choose k * 2 ^ k := by
  rw [Fintype.card_congr (kClauseEquiv n k), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hconst : ∀ S : (Finset.univ : Finset (Fin n)).powersetCard k,
      2 ^ S.1.card = 2 ^ k := fun S ↦ by
    rw [(Finset.mem_powersetCard.mp S.2).2]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma nonempty_kClause_of_le {n k : ℕ} (hkn : k ≤ n) : Nonempty (KClause n k) := by
  rw [← Fintype.card_pos_iff, card_kClause]
  exact Nat.mul_pos (Nat.choose_pos hkn) (pow_pos (by decide) k)

theorem card_kClause_eval_true (n k : ℕ) (σ : Fin n → Bool) :
    (Finset.univ.filter fun C : KClause n k ↦ evalClause C.1 σ = true).card =
      n.choose k * (2 ^ k - 1) := by
  classical
  rw [← Fintype.card_subtype]
  let e1 : { C : KClause n k // evalClause C.1 σ = true } ≃
      { x : Σ S : (Finset.univ : Finset (Fin n)).powersetCard k, (S.1 → Bool) //
        x.2 ≠ fun v ↦ !σ v.1 } :=
    Equiv.subtypeEquiv (kClauseEquiv n k) fun C ↦ by
      have hC : C = (kClauseEquiv n k).symm (kClauseEquiv n k C) :=
        ((kClauseEquiv n k).symm_apply_apply C).symm
      rw [hC, (kClauseEquiv n k).apply_symm_apply]
      set S := (kClauseEquiv n k C).1
      set p := (kClauseEquiv n k C).2
      change evalClause (mkKClause S p).1 σ = true ↔ p ≠ fun v ↦ !σ v.1
      rw [evalClause_eq_true_iff]
      simp only [mkKClause, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Literal.eval_eq_true_iff]
      constructor
      · rintro ⟨l, ⟨v, hv, rfl⟩, hl⟩ hEq
        have h1 : p ⟨v, hv⟩ = σ v := hl.symm
        have h2 : p ⟨v, hv⟩ = !σ v := congrFun hEq ⟨v, hv⟩
        rw [h1] at h2
        cases σ v <;> simp at h2
      · intro hne
        by_contra hno
        push Not at hno
        apply hne
        funext v
        have hv : p v ≠ σ v.1 := fun heq ↦ hno ⟨v.1, p v⟩ ⟨v.1, v.2, rfl⟩ heq.symm
        cases hσ : σ v.1 <;> cases hp : p v <;> simp_all
  let e2 : { x : Σ S : (Finset.univ : Finset (Fin n)).powersetCard k, (S.1 → Bool) //
        x.2 ≠ fun v ↦ !σ v.1 } ≃
      Σ S : (Finset.univ : Finset (Fin n)).powersetCard k,
        { p : S.1 → Bool // p ≠ fun v ↦ !σ v.1 } :=
    { toFun := fun ⟨⟨S, p⟩, hp⟩ ↦ ⟨S, ⟨p, hp⟩⟩
      invFun := fun ⟨S, ⟨p, hp⟩⟩ ↦ ⟨⟨S, p⟩, hp⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
  have hterm : ∀ S : (Finset.univ : Finset (Fin n)).powersetCard k,
      Fintype.card { p : S.1 → Bool // p ≠ fun v ↦ !σ v.1 } = 2 ^ k - 1 := fun S ↦ by
    have h1 : Fintype.card { p : S.1 → Bool // p = fun v ↦ !σ v.1 } = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨fun v ↦ !σ v.1, rfl⟩, fun ⟨_, hp⟩ ↦ Subtype.ext hp⟩
    rw [Fintype.card_subtype_compl (fun p : S.1 → Bool ↦ p = fun v ↦ !σ v.1), h1,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, (Finset.mem_powersetCard.mp S.2).2]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem card_kClause_vars_subset (n k : ℕ) (U : Finset (Fin n)) :
    (Finset.univ.filter fun C : KClause n k ↦ clauseVars C.1 ⊆ U).card =
      U.card.choose k * 2 ^ k := by
  classical
  rw [← Fintype.card_subtype]
  let e1 : { C : KClause n k // clauseVars C.1 ⊆ U } ≃
      { x : Σ S : (Finset.univ : Finset (Fin n)).powersetCard k, (S.1 → Bool) // x.1.1 ⊆ U } :=
    Equiv.subtypeEquiv (kClauseEquiv n k) fun C ↦ by
      have hC : C = (kClauseEquiv n k).symm (kClauseEquiv n k C) :=
        ((kClauseEquiv n k).symm_apply_apply C).symm
      rw [hC, (kClauseEquiv n k).apply_symm_apply]
      change clauseVars (mkKClause _ _).1 ⊆ U ↔ (kClauseEquiv n k C).1.1 ⊆ U
      rw [clauseVars_mkKClause]
  let e2 : { x : Σ S : (Finset.univ : Finset (Fin n)).powersetCard k, (S.1 → Bool) //
        x.1.1 ⊆ U } ≃ Σ S : U.powersetCard k, (S.1 → Bool) :=
    { toFun := fun ⟨⟨⟨S, hS⟩, p⟩, hSU⟩ ↦
        ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hSU, (Finset.mem_powersetCard.mp hS).2⟩⟩, p⟩
      invFun := fun ⟨⟨S, hS⟩, p⟩ ↦
        ⟨⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.mem_powersetCard.mp hS).2⟩⟩,
          p⟩, (Finset.mem_powersetCard.mp hS).1⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hconst : ∀ S : U.powersetCard k, 2 ^ S.1.card = 2 ^ k := fun S ↦ by
    rw [(Finset.mem_powersetCard.mp S.2).2]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, smul_eq_mul]

private lemma uniformProb_forall_mem_pi {α : Type*} [Fintype α] [Nonempty α]
    (m : ℕ) (J : Finset (Fin m)) (P : α → Prop) :
    uniformProb { ω : Fin m → α | ∀ j ∈ J, P (ω j) } = (uniformProb { x : α | P x }) ^ J.card := by
  classical
  unfold uniformProb
  simp only [Set.mem_ofPred_eq]
  rw [← Fintype.card_subtype]
  let e : { ω : Fin m → α // ∀ j ∈ J, P (ω j) } ≃
      (∀ _ : J, { x : α // P x }) × (∀ _ : { j : Fin m // j ∉ J }, α) :=
    { toFun := fun ⟨ω, hω⟩ ↦ (fun j ↦ ⟨ω j.1, hω j.1 j.2⟩, fun j ↦ ω j.1)
      invFun := fun ⟨f, g⟩ ↦ ⟨fun j ↦ if hj : j ∈ J then (f ⟨j, hj⟩).1 else g ⟨j, hj⟩,
        fun j hj ↦ by simpa [hj] using (f ⟨j, hj⟩).2⟩
      left_inv := fun ⟨ω, hω⟩ ↦ by
        ext j
        by_cases hj : j ∈ J <;> simp [hj]
      right_inv := fun ⟨f, g⟩ ↦ by
        ext j
        · simp [j.2]
        · simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_subtype]
  have hcompl : Fintype.card { j : Fin m // j ∉ J } = m - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hcompl]
  have hJle : J.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  have hsplit : m = J.card + (m - J.card) := (Nat.add_sub_of_le hJle).symm
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : (Fintype.card α : ℝ) ^ m =
      (Fintype.card α : ℝ) ^ J.card * (Fintype.card α : ℝ) ^ (m - J.card) := by
    rw [← pow_add, ← hsplit]
  push_cast
  rw [div_pow, hden, mul_div_mul_right _ _ (pow_ne_zero _ hpos)]

theorem uniformProb_randomKCNF_satisfies {n k m : ℕ} (hkn : k ≤ n) (σ : Fin n → Bool) :
    uniformProb { ω : RandomKCNF n k m | Satisfies ω.toCNF σ } =
      (1 - (1 / 2 : ℝ) ^ k) ^ m := by
  have : Nonempty (KClause n k) := nonempty_kClause_of_le hkn
  have hset : { ω : RandomKCNF n k m | Satisfies ω.toCNF σ } =
      { ω : RandomKCNF n k m | ∀ j ∈ (Finset.univ : Finset (Fin m)),
        evalClause (ω j).1 σ = true } := by
    ext ω
    simp [satisfies_iff]
  rw [hset]
  rw [uniformProb_forall_mem_pi m Finset.univ (fun C : KClause n k ↦ evalClause C.1 σ = true)]
  simp only [Finset.card_univ, Fintype.card_fin]
  congr 1
  unfold uniformProb
  simp only [Set.mem_ofPred_eq]
  rw [card_kClause_eval_true, card_kClause]
  have hch : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hpow : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  push_cast
  rw [hpow]
  field_simp [hch]
  rw [mul_sub, mul_one, ← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow]

theorem uniformProb_randomKCNF_vars_subset {n k m : ℕ} (hkn : k ≤ n)
    (J : Finset (Fin m)) (U : Finset (Fin n)) :
    uniformProb { ω : RandomKCNF n k m | ∀ j ∈ J, clauseVars (ω j).1 ⊆ U } =
      ((U.card.choose k : ℝ) / (n.choose k : ℝ)) ^ J.card := by
  have : Nonempty (KClause n k) := nonempty_kClause_of_le hkn
  rw [uniformProb_forall_mem_pi m J (fun C : KClause n k ↦ clauseVars C.1 ⊆ U)]
  congr 1
  unfold uniformProb
  simp only [Set.mem_ofPred_eq]
  rw [card_kClause_vars_subset, card_kClause]
  push_cast
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2]

end Counting

/-! ### 3. Unsatisfiability with High Probability -/

section UnsatWithHighProb

theorem randomKCNF_unsat_prob_tendsto_zero (k Δ : ℕ)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 < (Δ : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ uniformProb
        { ω : RandomKCNF n k (Δ * n) | PropositionalResolution.IsSatisfiable ω.toCNF })
      Filter.atTop (nhds 0) := by
  let r : ℝ := 2 * Real.exp (-(Δ : ℝ) / (2 : ℝ) ^ k)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlog : Real.log 2 < (Δ : ℝ) / (2 : ℝ) ^ k := (lt_div_iff₀ h2pos).mpr (by linarith)
    have hexp : Real.exp (-(Δ : ℝ) / (2 : ℝ) ^ k) < Real.exp (-Real.log 2) := by
      rw [neg_div]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hlog)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at hexp
    dsimp [r]
    linarith
  have hr_tendsto : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_tendsto ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ uniformProb_nonneg _
  · refine Filter.eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩
    have hEq : { ω : RandomKCNF n k (Δ * n) | PropositionalResolution.IsSatisfiable ω.toCNF } =
        ⋃ σ : Fin n → Bool, { ω : RandomKCNF n k (Δ * n) | Satisfies ω.toCNF σ } := by
      ext ω
      simp [PropositionalResolution.isSatisfiable_iff]
    rw [hEq]
    refine (uniformProb_iUnion_fintype_le _).trans ?_
    have hterm : ∀ σ : Fin n → Bool,
        uniformProb { ω : RandomKCNF n k (Δ * n) | Satisfies ω.toCNF σ } =
          (1 - (1 / 2 : ℝ) ^ k) ^ (Δ * n) := fun σ ↦
      uniformProb_randomKCNF_satisfies hkn σ
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hbase : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hexp1 : 1 - (1 / 2 : ℝ) ^ k ≤ Real.exp (-(1 / 2 : ℝ) ^ k) := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ k)
      linarith
    have hpow1 : (1 - (1 / 2 : ℝ) ^ k) ^ (Δ * n) ≤ (Real.exp (-(1 / 2 : ℝ) ^ k)) ^ (Δ * n) :=
      pow_le_pow_left₀ hbase hexp1 (Δ * n)
    have hpow2 : (Real.exp (-(1 / 2 : ℝ) ^ k)) ^ (Δ * n) =
        (Real.exp (-(Δ : ℝ) / (2 : ℝ) ^ k)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
      have hpow_half : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      simp only [mul_assoc, hpow_half, mul_one]
    rw [hpow2] at hpow1
    calc (2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) ^ (Δ * n)
        ≤ (2 : ℝ) ^ n * (Real.exp (-(Δ : ℝ) / (2 : ℝ) ^ k)) ^ n := by gcongr
      _ = r ^ n := by rw [← mul_pow]

end UnsatWithHighProb

/-! ### 4. Combinatorial Expansion, Hall's Marriage Theorem, and Width Lower Bound -/

section CombinatorialExpansion

theorem card_clauseVars_eq_of_kClause {n k : ℕ} (C : KClause n k) :
    (clauseVars C.1).card = k :=
  (card_eq_card_clauseVars_of_not_isTautology C.2.2).symm.trans C.2.1

theorem two_mul_vars_sub_boundary_le {n k : ℕ} {G : CNFFormula (Fin n)}
    (hG : ∀ C ∈ G, (clauseVars C).card = k) :
    2 * (G.biUnion clauseVars).card ≤ (clauseBoundary G).card + k * G.card := by
  let V : Finset (Fin n) := G.biUnion clauseVars
  let B : Finset (Fin n) := clauseBoundary G
  let deg : Fin n → ℕ := fun v ↦ (G.filter fun C ↦ v ∈ clauseVars C).card
  have hBsub : B ⊆ V := fun v hv ↦ (mem_clauseBoundary.mp hv).1
  have hdeg_pos : ∀ v ∈ V, 1 ≤ deg v := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨C, hCG, hvC⟩
    exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hCG, hvC⟩⟩
  have hdeg_B : ∀ v ∈ B, deg v = 1 := fun v hv ↦ (mem_clauseBoundary.mp hv).2
  have hdeg_nonB : ∀ v ∈ V \ B, 2 ≤ deg v := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have h1 := hdeg_pos v hv.1
    have hne : deg v ≠ 1 := fun h ↦ hv.2 (mem_clauseBoundary.mpr ⟨hv.1, h⟩)
    omega
  have hsum_V : ∑ v ∈ V, deg v = k * G.card := by
    have h1 : ∑ v ∈ V, deg v =
        ∑ v ∈ V, ∑ C ∈ G, (if v ∈ clauseVars C then 1 else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change (G.filter fun C ↦ v ∈ clauseVars C).card = _
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ C ∈ G, ∑ v ∈ V, (if v ∈ clauseVars C then 1 else 0) =
        ∑ C ∈ G, (clauseVars C).card := by
      refine Finset.sum_congr rfl fun C hCG ↦ ?_
      have hsub : clauseVars C ⊆ V := Finset.subset_biUnion_of_mem clauseVars hCG
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [h2]
    calc ∑ C ∈ G, (clauseVars C).card
        = ∑ _C ∈ G, k := Finset.sum_congr rfl hG
      _ = G.card * k := by simp
      _ = k * G.card := mul_comm _ _
  have hsplit : ∑ v ∈ V, deg v = (∑ v ∈ B, deg v) + ∑ v ∈ V \ B, deg v := by
    rw [← Finset.sum_sdiff hBsub, add_comm]
  have hBsum : ∑ v ∈ B, deg v = B.card := by
    calc ∑ v ∈ B, deg v = ∑ _v ∈ B, 1 := Finset.sum_congr rfl hdeg_B
      _ = B.card := by simp
  have hnonBsum : 2 * (V \ B).card ≤ ∑ v ∈ V \ B, deg v := by
    calc 2 * (V \ B).card = ∑ _v ∈ V \ B, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ V \ B, deg v := Finset.sum_le_sum hdeg_nonB
  have hcard_sdiff : (V \ B).card = V.card - B.card := Finset.card_sdiff_of_subset hBsub
  have hBV : B.card ≤ V.card := Finset.card_le_card hBsub
  have hineq : 2 * V.card ≤ B.card + ∑ v ∈ V, deg v := by
    omega
  change 2 * V.card ≤ B.card + k * G.card
  rwa [← hsum_V]

theorem satisfiable_of_vars_ge_card {n : ℕ} {G : CNFFormula (Fin n)}
    (hHall : ∀ S ⊆ G, S.card ≤ (S.biUnion clauseVars).card) :
    PropositionalResolution.IsSatisfiable G := by
  have hHall_sub : ∀ s : Finset G, s.card ≤ (s.biUnion (fun C : G ↦ clauseVars C.1)).card := by
    intro s
    have hsub : s.image Subtype.val ⊆ G := Finset.image_subset_iff.mpr fun C _ ↦ C.2
    have hcard : (s.image Subtype.val).card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hbi : (s.image Subtype.val).biUnion clauseVars =
      s.biUnion (fun C : G ↦ clauseVars C.1) := by
      ext v
      simp
    rw [← hcard, ← hbi]
    exact hHall (s.image Subtype.val) hsub
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective
    (t := fun C : G ↦ clauseVars C.1)).mp hHall_sub with ⟨f, hf_inj, hf_mem⟩
  let pickLit : G → Literal (Fin n) := fun C ↦ Classical.choose (mem_clauseVars.mp (hf_mem C))
  have hpick_spec : ∀ C : G, pickLit C ∈ C.1 ∧ (pickLit C).var = f C :=
    fun C ↦ Classical.choose_spec (mem_clauseVars.mp (hf_mem C))
  let σ : Fin n → Bool := fun v ↦ by
    classical
    exact if h : ∃ C : G, f C = v then (pickLit (Classical.choose h)).polarity else false
  rw [PropositionalResolution.isSatisfiable_iff]
  refine ⟨σ, (satisfies_iff G σ).mpr fun C hCG ↦ ?_⟩
  let C' : G := ⟨C, hCG⟩
  have hσv : σ (f C') = (pickLit C').polarity := by
    classical
    dsimp only [σ]
    split_ifs with h
    · rw [hf_inj (Classical.choose_spec h)]
    · exact absurd ⟨C', rfl⟩ h
  rw [evalClause_eq_true_iff]
  exact ⟨pickLit C', (hpick_spec C').1,
    by rw [Literal.eval_eq_true_iff, (hpick_spec C').2, hσv]⟩

theorem minRefutationWidth_ge_of_expansion {n k m m₀ : ℕ} (hk : 3 ≤ k) (hm₀ : 1 ≤ m₀)
    (ω : RandomKCNF n k m) (hUnsat : ¬ PropositionalResolution.IsSatisfiable ω.toCNF)
    (hExp : ∀ S ⊆ ω.toCNF, 1 ≤ S.card → S.card ≤ 2 * m₀ →
      (4 * k - 5) * S.card ≤ 4 * (S.biUnion clauseVars).card) :
    m₀ / 2 ≤ PropositionalResolution.minRefutationWidth ω.toCNF := by
  have hUnsatSub : ∀ G ⊆ ω.toCNF, ¬ PropositionalResolution.IsSatisfiable G → 2 * m₀ ≤ G.card := by
    intro G hGF hGUnsat
    by_contra hlt
    push Not at hlt
    apply hGUnsat
    apply satisfiable_of_vars_ge_card
    intro S hSG
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have h1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
      have h2 : S.card ≤ 2 * m₀ := (Finset.card_le_card hSG).trans (le_of_lt hlt)
      have hexp := hExp S (hSG.trans hGF) h1 h2
      have hk4 : 4 ≤ 4 * k - 5 := by omega
      have h4 : 4 * S.card ≤ 4 * (S.biUnion clauseVars).card :=
        le_trans (Nat.mul_le_mul_right S.card hk4) hexp
      omega
  have hBoundary : ∀ G ⊆ ω.toCNF, m₀ ≤ G.card → G.card < 2 * m₀ →
      m₀ / 2 ≤ (clauseBoundary G).card := by
    intro G hGF hG_lo hG_hi
    have hvars : ∀ C ∈ G, (clauseVars C).card = k := by
      intro C hCG
      rcases (RandomKCNF.mem_toCNF_iff ω C).mp (hGF hCG) with ⟨j, rfl⟩
      exact card_clauseVars_eq_of_kClause (ω j)
    have h2 : 2 * (G.biUnion clauseVars).card ≤ (clauseBoundary G).card + k * G.card :=
      two_mul_vars_sub_boundary_le hvars
    have hexp := hExp G hGF (hm₀.trans hG_lo) (le_of_lt hG_hi)
    have hsplit : 4 * k - 5 = 2 * k + (2 * k - 5) := by omega
    have hge1 : 1 * G.card ≤ (2 * k - 5) * G.card := Nat.mul_le_mul_right G.card (by omega)
    rw [hsplit, add_mul] at hexp
    have hmul : 2 * k * G.card = 2 * (k * G.card) := by ring
    have hlin : (2 * k - 5) * G.card ≤ 2 * (clauseBoundary G).card := by
      rw [hmul] at hexp
      omega
    omega
  have hRef : Nonempty (Refutation ω.toCNF) :=
    nonempty_refutation_iff_not_isSatisfiable.mpr hUnsat
  exact boundary_minRefutationWidth_lower_bound hm₀ hUnsatSub hBoundary hRef

end CombinatorialExpansion

/-! ### 5. Expansion with High Probability and Main Linear Width Theorem -/

section MainTheorem

private lemma choose_div_choose_le_pow {u n : ℕ} :
    ∀ k : ℕ, u ≤ n → k ≤ n →
      (u.choose k : ℝ) / (n.choose k : ℝ) ≤ ((u : ℝ) / (n : ℝ)) ^ k := by
  intro k hun hkn
  induction k with
  | zero =>
    simp
  | succ k ih =>
    by_cases hku : u < k + 1
    · rw [Nat.choose_eq_zero_of_lt hku]
      simp only [Nat.cast_zero, zero_div]
      positivity
    · have hku' : k + 1 ≤ u := Nat.le_of_not_lt hku
      have hk_n : k ≤ n := Nat.le_of_succ_le hkn
      have ihk := ih hk_n
      have hsucc_u : (u.choose (k + 1) : ℝ) * (k + 1 : ℝ) =
          (u.choose k : ℝ) * ((u : ℝ) - k) := by
        have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq u k)
        push_cast [Nat.cast_sub (Nat.le_of_succ_le hku')] at h
        exact h
      have hsucc_n : (n.choose (k + 1) : ℝ) * (k + 1 : ℝ) =
          (n.choose k : ℝ) * ((n : ℝ) - k) := by
        have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n k)
        push_cast [Nat.cast_sub hk_n] at h
        exact h
      have _hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hnchoose : (n.choose k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hk_n).ne'
      have hnchoose1 : (n.choose (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
        have : (k : ℝ) < n := Nat.cast_lt.mpr hkn
        linarith
      have hn_pos : (0 : ℝ) < n := by
        have : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos k) hkn
        exact Nat.cast_pos.mpr this
      have hEq : (u.choose (k + 1) : ℝ) / (n.choose (k + 1) : ℝ) =
          ((u.choose k : ℝ) / (n.choose k : ℝ)) * (((u : ℝ) - k) / ((n : ℝ) - k)) := by
        rw [div_mul_div_comm, div_eq_div_iff hnchoose1 (mul_ne_zero hnchoose hnk_pos.ne')]
        calc (u.choose (k + 1) : ℝ) * ((n.choose k : ℝ) * ((n : ℝ) - k))
            = (u.choose (k + 1) : ℝ) * ((n.choose (k + 1) : ℝ) * (k + 1 : ℝ)) := by
                rw [hsucc_n]
          _ = ((u.choose (k + 1) : ℝ) * (k + 1 : ℝ)) * (n.choose (k + 1) : ℝ) := by ring
          _ = ((u.choose k : ℝ) * ((u : ℝ) - k)) * (n.choose (k + 1) : ℝ) := by rw [hsucc_u]
      have hfrac : ((u : ℝ) - k) / ((n : ℝ) - k) ≤ (u : ℝ) / n := by
        rw [div_le_div_iff₀ hnk_pos hn_pos]
        have hu_n : (u : ℝ) ≤ n := Nat.cast_le.mpr hun
        have _hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hfrac_nn : 0 ≤ ((u : ℝ) - k) / ((n : ℝ) - k) := by
        have : (k : ℝ) ≤ u := Nat.cast_le.mpr (Nat.le_of_succ_le hku')
        exact div_nonneg (by linarith) hnk_pos.le
      rw [hEq, pow_succ]
      exact mul_le_mul ihk hfrac hfrac_nn (by positivity)

private lemma choose_le_exp_pow (m s : ℕ) (hs : 1 ≤ s) :
    (m.choose s : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s := by
  have hdesc : (m.choose s : ℝ) * (s.factorial : ℝ) ≤ (m : ℝ) ^ s := by
    have h1 : s.factorial * m.choose s = m.descFactorial s :=
      Nat.descFactorial_eq_factorial_mul_choose m s |>.symm
    have h2 : m.descFactorial s ≤ m ^ s := Nat.descFactorial_le_pow m s
    have h3 : (m.choose s * s.factorial : ℕ) ≤ m ^ s := by
      rw [mul_comm]
      exact h1.symm ▸ h2
    exact_mod_cast h3
  have hexp : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ)) (s + 1)
    have hsingle : (s : ℝ) ^ s / (s.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (s + 1), (s : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (s : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))
    exact hsingle.trans hsum
  have hexp_pow : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hfac_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
  calc (m.choose s : ℝ)
      ≤ (m : ℝ) ^ s / (s.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
    _ = ((m : ℝ) / s) ^ s * ((s : ℝ) ^ s / (s.factorial : ℝ)) := by
        rw [div_pow]
        field_simp [hs_pos.ne', hfac_pos.ne']
    _ ≤ ((m : ℝ) / s) ^ s * (Real.exp 1) ^ s := by
        rw [← hexp_pow]
        gcongr
    _ = (Real.exp 1 * (m : ℝ) / s) ^ s := by
        rw [← mul_pow]
        congr 1
        ring

private lemma expansion_term_bound {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) {α : ℝ}
    (hα_c : 2 * α * ((k : ℝ) - 5 / 4) ≤ 1)
    {n m₀ s : ℕ} (hkn : k ≤ n) (hm₀ : (m₀ : ℝ) ≤ α * n) (hs2 : 2 ≤ s) (hsm : s ≤ 2 * m₀) :
    let c : ℝ := (k : ℝ) - 5 / 4
    let C : ℝ := Real.exp (1 + c) * (Δ : ℝ) * c ^ (5 / 4 : ℝ)
    let u : ℕ := Nat.floor (c * s)
    ((Δ * n).choose s : ℝ) * (n.choose u : ℝ) *
        (((u.choose k : ℝ) / (n.choose k : ℝ)) ^ s) ≤
      (C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ s := by
  intro c C u
  have hc_ge : (7 / 4 : ℝ) ≤ c := by
    have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk
    dsimp [c]
    linarith
  have hc_pos : 0 < c := by linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hu_le_cs : (u : ℝ) ≤ c * s := Nat.floor_le (by positivity)
  have hu_ge_1 : 1 ≤ u := by
    apply Nat.le_floor
    have hs_ge : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs2
    have h1 : (1 : ℝ) ≤ c * s := by nlinarith
    simpa using h1
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu_ge_1
  have hs_le_2αn : (s : ℝ) ≤ 2 * α * n := by
    have : (s : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hsm
    nlinarith
  have hcs_le_n : c * s ≤ n := by
    calc c * s ≤ c * (2 * α * n) := mul_le_mul_of_nonneg_left hs_le_2αn hc_pos.le
      _ = (2 * α * c) * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right hα_c hn_pos.le
      _ = n := one_mul _
  have hu_le_n : u ≤ n := by
    have : (u : ℝ) ≤ n := hu_le_cs.trans hcs_le_n
    exact_mod_cast this
  have hcs_div_le_1 : c * s / n ≤ 1 := (div_le_one hn_pos).mpr hcs_le_n
  have hu_le_ks : u ≤ k * s := by
    have h1 : (u : ℝ) ≤ c * s := hu_le_cs
    have h2 : c * s ≤ (k : ℝ) * s := by
      apply mul_le_mul_of_nonneg_right _ hs_pos.le
      dsimp [c]
      linarith
    have h3 : (u : ℝ) ≤ ((k * s : ℕ) : ℝ) := by
      push_cast
      exact h1.trans h2
    exact_mod_cast h3
  have hch1 : ((Δ * n).choose s : ℝ) ≤ (Real.exp 1 * ((Δ * n : ℕ) : ℝ) / s) ^ s :=
    choose_le_exp_pow (Δ * n) s (by omega)
  have hch2 : (n.choose u : ℝ) ≤ (Real.exp 1 * n / u) ^ u :=
    choose_le_exp_pow n u hu_ge_1
  have hch3 : ((u.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤ ((u : ℝ) / n) ^ (k * s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (choose_div_choose_le_pow k hu_le_n hkn) s
  have h23 : (Real.exp 1 * n / u) ^ u * ((u : ℝ) / n) ^ (k * s) =
      (Real.exp 1) ^ u * ((u : ℝ) / n) ^ (k * s - u) := by
    have hsplit : k * s = u + (k * s - u) := (Nat.add_sub_of_le hu_le_ks).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [← mul_assoc, ← mul_pow]
    have hsimp : Real.exp 1 * (n : ℝ) / u * ((u : ℝ) / n) = Real.exp 1 := by
      field_simp [hu_pos.ne', hn_pos.ne']
    rw [hsimp]
  have hexpu : (Real.exp 1) ^ u ≤ (Real.exp c) ^ s := by
    have h1 : (Real.exp 1) ^ u = Real.exp (u : ℝ) := by
      rw [← mul_one (u : ℝ), Real.exp_nat_mul]
    have h2 : (Real.exp c) ^ s = Real.exp (c * s) := by
      rw [← Real.exp_nat_mul, mul_comm]
    rw [h1, h2]
    exact Real.exp_le_exp.mpr hu_le_cs
  have hpow_rem : ((u : ℝ) / n) ^ (k * s - u) ≤ (c * s / n) ^ ((5 / 4 : ℝ) * s) := by
    have hbase : ((u : ℝ) / n) ^ (k * s - u) ≤ (c * s / n) ^ (k * s - u) := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right hu_le_cs hn_pos.le
    refine hbase.trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge (by positivity) hcs_div_le_1
    rw [Nat.cast_sub hu_le_ks, Nat.cast_mul]
    have : (k : ℝ) * s - c * s = (5 / 4 : ℝ) * s := by
      dsimp [c]
      ring
    linarith
  have hprod : ((Δ * n).choose s : ℝ) * (n.choose u : ℝ) *
      (((u.choose k : ℝ) / (n.choose k : ℝ)) ^ s) ≤
      (Real.exp 1 * ((Δ : ℝ) * n) / s) ^ s * (Real.exp c) ^ s *
        (c * s / n) ^ ((5 / 4 : ℝ) * s) := by
    have h_a : ((Δ * n).choose s : ℝ) * (n.choose u : ℝ) ≤
        (Real.exp 1 * ((Δ : ℝ) * n) / s) ^ s * (Real.exp 1 * n / u) ^ u := by
      have := mul_le_mul hch1 hch2 (by positivity) (by positivity)
      simpa [Nat.cast_mul] using this
    have h_b := mul_le_mul h_a hch3 (by positivity) (by positivity)
    refine h_b.trans ?_
    rw [mul_assoc, h23]
    have h_c : (Real.exp 1) ^ u * ((u : ℝ) / n) ^ (k * s - u) ≤
        (Real.exp c) ^ s * (c * s / n) ^ ((5 / 4 : ℝ) * s) :=
      mul_le_mul hexpu hpow_rem (by positivity) (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h_c (by positivity)
  refine hprod.trans_eq ?_
  have h1 : (Real.exp 1 * ((Δ : ℝ) * n) / s) ^ s =
      (Real.exp 1 * Δ) ^ (s : ℝ) * ((n : ℝ) / s) ^ (s : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have h2 : (Real.exp c) ^ s = (Real.exp c) ^ (s : ℝ) := (Real.rpow_natCast _ _).symm
  have h3 : (c * s / n) ^ ((5 / 4 : ℝ) * s) =
      (c ^ (5 / 4 : ℝ)) ^ (s : ℝ) * ((s : ℝ) / n) ^ (s : ℝ) *
        (((s : ℝ) / n) ^ (1 / 4 : ℝ)) ^ (s : ℝ) := by
    have hsplit : (5 / 4 : ℝ) * s = (s : ℝ) + (1 / 4 : ℝ) * s := by ring
    rw [show c * s / n = c * ((s : ℝ) / n) by ring, Real.mul_rpow hc_pos.le (by positivity)]
    rw [Real.rpow_mul hc_pos.le, hsplit, Real.rpow_add (by positivity),
      ← Real.rpow_mul (by positivity) (1 / 4 : ℝ) (s : ℝ)]
    ring
  have hcancel : ((n : ℝ) / s) ^ (s : ℝ) * ((s : ℝ) / n) ^ (s : ℝ) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have : (n : ℝ) / s * ((s : ℝ) / n) = 1 := by field_simp [hs_pos.ne', hn_pos.ne']
    rw [this, Real.one_rpow]
  rw [h1, h2, h3]
  calc (Real.exp 1 * Δ) ^ (s : ℝ) * ((n : ℝ) / s) ^ (s : ℝ) * (Real.exp c) ^ (s : ℝ) *
        ((c ^ (5 / 4 : ℝ)) ^ (s : ℝ) * ((s : ℝ) / n) ^ (s : ℝ) *
          (((s : ℝ) / n) ^ (1 / 4 : ℝ)) ^ (s : ℝ))
      = ((Real.exp 1 * Δ) ^ (s : ℝ) * (Real.exp c) ^ (s : ℝ) * (c ^ (5 / 4 : ℝ)) ^ (s : ℝ) *
          (((s : ℝ) / n) ^ (1 / 4 : ℝ)) ^ (s : ℝ)) *
          (((n : ℝ) / s) ^ (s : ℝ) * ((s : ℝ) / n) ^ (s : ℝ)) := by ring
    _ = (Real.exp 1 * Real.exp c * Δ * c ^ (5 / 4 : ℝ) * ((s : ℝ) / n) ^ (1 / 4 : ℝ)) ^ (s : ℝ)
      := by
        rw [hcancel, mul_one]
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        ring
    _ = (C * ((s : ℝ) / n) ^ (1 / 4 : ℝ)) ^ s := by
        rw [Real.rpow_natCast, ← Real.exp_add]

private lemma tendsto_rpow_quarter_zero {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (f n) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  rcases hf (ε ^ 4) (pow_pos hε 4) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : f n < ε ^ 4 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn n)] at this
    exact this
  have h2 : (f n) ^ (1 / 4 : ℝ) < (ε ^ 4) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (hf_nn n) h1 (by norm_num)
  have h3 : (ε ^ 4) ^ (1 / 4 : ℝ) = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  rw [h3] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hf_nn n) _)]
  exact h2

private lemma tendsto_sqrt_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) / n) Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨(Nat.ceil (max b 0)) ^ 2, fun n hn ↦ ?_⟩
    have h1 : Nat.ceil (max b 0) ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    have h2 : max b 0 ≤ Nat.ceil (max b 0) := Nat.le_ceil _
    have h3 : (Nat.ceil (max b 0) : ℝ) ≤ Nat.sqrt n := Nat.cast_le.mpr h1
    linarith [le_max_left b 0]
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (Nat.sqrt n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ by positivity
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hsq_pos : (0 : ℝ) < Nat.sqrt n := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ hn_pos hsq_pos, one_mul, ← sq]
    have hle : (Nat.sqrt n) ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    exact_mod_cast hle

private lemma tendsto_add_one_sq_mul_half_pow :
    Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ t) Filter.atTop (nhds 0) := by
  have hdom : ∀ t : ℕ, 3 ≤ t → ((t : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 72 / (t : ℝ) := by
    intro t ht
    have h2t : (t.choose 3 : ℝ) ≤ (2 : ℝ) ^ t := by
      have hsub : t.choose 3 ≤ 2 ^ t := by
        calc t.choose 3 ≤ ∑ i ∈ Finset.range (t + 1), t.choose i :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ t := Nat.sum_range_choose t
      exact_mod_cast hsub
    have hchoose : ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) / 6 = (t.choose 3 : ℝ) := by
      have h1 : t.choose 3 * 6 = t * (t - 1) * (t - 2) := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose t 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
          Nat.factorial_succ, Nat.factorial_zero] at hdesc
        linarith
      have h1r : (t.choose 3 : ℝ) * 6 = (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
        have h := congrArg (Nat.cast (R := ℝ)) h1
        have ht1 : 1 ≤ t := by omega
        have ht2 : 2 ≤ t := by omega
        push_cast [Nat.cast_sub ht1, Nat.cast_sub ht2] at h
        linarith
      linarith
    have ht_pos : (0 : ℝ) < t := by positivity
    have h3 : (3 : ℝ) ≤ t := Nat.cast_le.mpr ht
    have hlower : (t : ℝ) ^ 3 / 36 ≤ (2 : ℝ) ^ t := by
      have _ht1 : (t : ℝ) / 2 ≤ (t : ℝ) - 1 := by linarith
      have _ht2 : (t : ℝ) / 3 ≤ (t : ℝ) - 2 := by linarith
      have hprod : (t : ℝ) ^ 3 / 6 ≤ (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
        nlinarith
      linarith
    have hnum : ((t : ℝ) + 1) ^ 2 ≤ 2 * (t : ℝ) ^ 2 := by nlinarith
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hpow : ((t : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ t = ((t : ℝ) + 1) ^ 2 / (2 : ℝ) ^ t := by
      rw [div_pow, one_pow, mul_one_div]
    rw [hpow, div_le_div_iff₀ h2t_pos ht_pos]
    calc ((t : ℝ) + 1) ^ 2 * t ≤ 2 * (t : ℝ) ^ 2 * t := by gcongr
      _ = 72 * ((t : ℝ) ^ 3 / 36) := by ring
      _ ≤ 72 * (2 : ℝ) ^ t := by gcongr
  have hlim : Filter.Tendsto (fun t : ℕ ↦ 72 / (t : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Filter.Eventually.of_forall fun t ↦ by positivity
  · exact Filter.eventually_atTop.mpr ⟨3, hdom⟩

private lemma tendsto_sum_expansion_terms {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hα_half : C * (2 * α) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ s ∈ Finset.Icc 2 (2 * Nat.floor (α * n)),
        (C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ s)
      Filter.atTop (nhds 0) := by
  let term : ℕ → ℕ → ℝ := fun n s ↦ (C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ s
  let f1 : ℕ → ℝ := fun n ↦ ∑ s ∈ Finset.Icc 2 4, term n s
  let f2 : ℕ → ℝ := fun n ↦ ∑ s ∈ Finset.Icc 5 (Nat.sqrt n), term n s
  let f3 : ℕ → ℝ := fun n ↦ ∑ s ∈ Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n)), term n s
  have hterm_fixed : ∀ s : ℕ, 1 ≤ s →
    Filter.Tendsto (fun n : ℕ ↦ term n s) Filter.atTop (nhds 0) := by
    intro s hs
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (s : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow := tendsto_rpow_quarter_zero (fun n ↦ by positivity) hdiv
    have hmul := hrpow.const_mul C
    rw [mul_zero] at hmul
    simpa [term, zero_pow (by omega : s ≠ 0)] using hmul.pow s
  have hf1 : Filter.Tendsto f1 Filter.atTop (nhds 0) := by
    have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
    have hf1_eq : f1 = fun n ↦ term n 2 + (term n 3 + term n 4) := by
      ext n
      dsimp [f1]
      rw [hIcc]
      simp
    rw [hf1_eq]
    simpa using (hterm_fixed 2 (by omega)).add
      ((hterm_fixed 3 (by omega)).add (hterm_fixed 4 (by omega)))
  have hf2 : Filter.Tendsto f2 Filter.atTop (nhds 0) := by
    let g2 : ℕ → ℝ := fun n ↦ C ^ 5 * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)
    have hrpow_sqrt : Filter.Tendsto
        (fun n : ℕ ↦ ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_rpow_quarter_zero (fun n ↦ by positivity) tendsto_sqrt_div_atTop
    have hg2 : Filter.Tendsto g2 Filter.atTop (nhds 0) := by
      simpa [g2, mul_zero] using hrpow_sqrt.const_mul (C ^ 5)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg2 ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun s _ ↦ by positivity
    · have hle1 : ∀ᶠ n : ℕ in Filter.atTop,
          C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 := by
        have hlim : Filter.Tendsto
            (fun n : ℕ ↦ C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ))
            Filter.atTop (nhds 0) := by
          simpa [mul_zero] using hrpow_sqrt.const_mul C
        exact hlim.eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hle1, Filter.eventually_ge_atTop 1] with n hCn hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hterm_le : ∀ s ∈ Finset.Icc 5 (Nat.sqrt n),
          term n s ≤ (C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        have hs_le : C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
            C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
          gcongr
          exact Nat.cast_le.mpr hs.2
        have h1 : (C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ s ≤
            (C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 :=
          pow_le_pow_of_le_one (by positivity) (hs_le.trans hCn) hs.1
        have h2 : (C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 ≤
            (C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hs_le 5
        exact h1.trans h2
      have hcard_le : (Finset.Icc 5 (Nat.sqrt n)).card ≤ Nat.sqrt n := by
        rw [Nat.card_Icc]
        generalize Nat.sqrt n = m
        omega
      have hsum_le : f2 n ≤ (Nat.sqrt n : ℝ) *
          (C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 := by
        calc f2 n ≤ ∑ _s ∈ Finset.Icc 5 (Nat.sqrt n),
              (C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 := Finset.sum_le_sum hterm_le
          _ = ((Finset.Icc 5 (Nat.sqrt n)).card : ℝ) *
                (C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.sqrt n : ℝ) *
                (C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 := by
              gcongr
      refine hsum_le.trans ?_
      by_cases hsq0 : Nat.sqrt n = 0
      · simp [hsq0, g2]
      · have _hsq_pos : (0 : ℝ) < Nat.sqrt n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsq0)
        have hpow5 : (((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5 =
            ((Nat.sqrt n : ℝ) / (n : ℝ)) * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h54 : (1 / 4 : ℝ) * (5 : ℕ) = 1 + (1 / 4 : ℝ) := by norm_num
          rw [h54, Real.rpow_add (by positivity), Real.rpow_one]
        have hsq_div : (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ)) ≤ 1 := by
          rw [mul_div_assoc', div_le_one hn_pos, ← sq]
          have hle : (Nat.sqrt n) ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
          exact_mod_cast hle
        calc (Nat.sqrt n : ℝ) * (C * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 5
            = C ^ 5 * ((Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) / (n : ℝ))) *
                ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [mul_pow, hpow5]
              ring
          _ ≤ C ^ 5 * 1 * ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) := by
              gcongr
          _ = g2 n := by simp [g2]
  have hf3 : Filter.Tendsto f3 Filter.atTop (nhds 0) := by
    have hsqrt_atTop : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
    let g3 : ℕ → ℝ := fun n ↦ (2 * α) * (((Nat.sqrt n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n))
    have hg3 : Filter.Tendsto g3 Filter.atTop (nhds 0) := by
      have hcomp := tendsto_add_one_sq_mul_half_pow.comp hsqrt_atTop
      simpa [g3, mul_zero] using hcomp.const_mul (2 * α)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg3 ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun s _ ↦ by positivity
    · refine Filter.eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hterm_le : ∀ s ∈ Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n)),
          term n s ≤ (1 / 2 : ℝ) ^ (Nat.sqrt n) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        have hm₀ : (Nat.floor (α * n) : ℝ) ≤ α * n := Nat.floor_le (by positivity)
        have hs_le : (s : ℝ) / (n : ℝ) ≤ 2 * α := by
          have hs_ub : (s : ℝ) ≤ 2 * α * n := by
            have : (s : ℝ) ≤ 2 * (Nat.floor (α * n) : ℝ) := by exact_mod_cast hs.2
            linarith
          exact (div_le_iff₀ hn_pos).mpr hs_ub
        have hbase_le : C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
          calc C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)
              ≤ C * (2 * α) ^ (1 / 4 : ℝ) := by gcongr
            _ ≤ 1 / 2 := hα_half
        have h1 : term n s ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
        have h2 : (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ (Nat.sqrt n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        exact h1.trans h2
      have hcard_le : ((Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n))).card : ℝ) ≤
          (2 * α) * ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
        have h1 : (Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n))).card ≤
            2 * Nat.floor (α * n) := by
          rw [Nat.card_Icc]
          omega
        have h2 : (Nat.floor (α * n) : ℝ) ≤ α * n := Nat.floor_le (by positivity)
        have h3 : (n : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
          have hnat : n ≤ (Nat.sqrt n + 1) ^ 2 := by
            simpa [sq, Nat.succ_eq_add_one] using (Nat.lt_succ_sqrt n).le
          exact_mod_cast hnat
        calc ((Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n))).card : ℝ)
            ≤ 2 * (Nat.floor (α * n) : ℝ) := by exact_mod_cast h1
          _ ≤ 2 * (α * n) := by gcongr
          _ ≤ 2 * α * ((Nat.sqrt n : ℝ) + 1) ^ 2 := by nlinarith
      calc f3 n ≤ ∑ _s ∈ Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n)),
              (1 / 2 : ℝ) ^ (Nat.sqrt n) := Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n))).card : ℝ) *
              (1 / 2 : ℝ) ^ (Nat.sqrt n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * α) * ((Nat.sqrt n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n) := by gcongr
        _ = g3 n := by simp [g3, mul_assoc]
  have hsum_lim : Filter.Tendsto (fun n : ℕ ↦ f1 n + f2 n + f3 n) Filter.atTop (nhds 0) := by
    simpa using (hf1.add hf2).add hf3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun s _ ↦ by positivity
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hsub : Finset.Icc 2 (2 * Nat.floor (α * n)) ⊆
        Finset.Icc 2 4 ∪ (Finset.Icc 5 (Nat.sqrt n) ∪
          Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n))) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hle1 : ∑ s ∈ Finset.Icc 2 (2 * Nat.floor (α * n)), term n s ≤
        ∑ s ∈ Finset.Icc 2 4 ∪ (Finset.Icc 5 (Nat.sqrt n) ∪
          Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n))), term n s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum_union : ∀ (A B : Finset ℕ), ∑ s ∈ A ∪ B, term n s ≤
        (∑ s ∈ A, term n s) + ∑ s ∈ B, term n s := fun A B ↦ by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term n)
      have hnn : 0 ≤ ∑ s ∈ A ∩ B, term n s := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hle2 := hsum_union (Finset.Icc 2 4)
      (Finset.Icc 5 (Nat.sqrt n) ∪ Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n)))
    have hle3 := hsum_union (Finset.Icc 5 (Nat.sqrt n))
      (Finset.Icc (Nat.sqrt n + 1) (2 * Nat.floor (α * n)))
    dsimp [f1, f2, f3]
    linarith

private lemma randomKCNF_expansion_prob_tendsto_zero (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) :
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto
        (fun n : ℕ ↦ uniformProb
          { ω : RandomKCNF n k (Δ * n) |
            ∃ S ⊆ ω.toCNF, 1 ≤ S.card ∧ S.card ≤ 2 * Nat.floor (α * n) ∧
              4 * (S.biUnion clauseVars).card < (4 * k - 5) * S.card })
        Filter.atTop (nhds 0) := by
  let c : ℝ := (k : ℝ) - 5 / 4
  have hc_ge : (7 / 4 : ℝ) ≤ c := by
    have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk
    dsimp [c]
    linarith
  have hc_pos : 0 < c := by linarith
  let C : ℝ := Real.exp (1 + c) * (Δ : ℝ) * c ^ (5 / 4 : ℝ)
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hC_pos : 0 < C := by positivity
  let α : ℝ := min (1 / (2 * c)) ((1 / (2 * C)) ^ 4 / 2)
  have hα_pos : 0 < α := by positivity
  have hα_c : 2 * α * c ≤ 1 := by
    have h1 : α ≤ 1 / (2 * c) := min_le_left _ _
    have : 2 * α * c ≤ 2 * (1 / (2 * c)) * c := by gcongr
    have hEq : 2 * (1 / (2 * c)) * c = 1 := by field_simp [hc_pos.ne']
    linarith
  have hα_half : C * (2 * α) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    have h1 : α ≤ (1 / (2 * C)) ^ 4 / 2 := min_le_right _ _
    have h2 : 2 * α ≤ (1 / (2 * C)) ^ 4 := by linarith
    have h3 : (2 * α) ^ (1 / 4 : ℝ) ≤ ((1 / (2 * C)) ^ 4) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : ((1 / (2 * C)) ^ 4) ^ (1 / 4 : ℝ) = 1 / (2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h4] at h3
    calc C * (2 * α) ^ (1 / 4 : ℝ) ≤ C * (1 / (2 * C)) := by gcongr
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  refine ⟨α, hα_pos, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sum_expansion_terms hC_pos hα_pos hα_half) ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ uniformProb_nonneg _
  · refine Filter.eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩
    classical
    let m₀ : ℕ := Nat.floor (α * n)
    let u : ℕ → ℕ := fun s ↦ Nat.floor (c * s)
    let E : Set (RandomKCNF n k (Δ * n)) :=
      { ω | ∃ S ⊆ ω.toCNF, 1 ≤ S.card ∧ S.card ≤ 2 * m₀ ∧
          4 * (S.biUnion clauseVars).card < (4 * k - 5) * S.card }
    let F_cov : Set (RandomKCNF n k (Δ * n)) :=
      ⋃ s ∈ Finset.Icc 2 (2 * m₀),
        ⋃ J ∈ (Finset.univ : Finset (Fin (Δ * n))).powersetCard s,
          ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (u s),
            { ω | ∀ j ∈ J, clauseVars (ω j).1 ⊆ U }
    have hsub : E ⊆ F_cov := by
      intro ω ⟨S, hSω, hS1, hS2m, hSexp⟩
      have hS_ne_1 : S.card ≠ 1 := by
        intro hcard1
        rcases Finset.card_eq_one.mp hcard1 with ⟨C₀, rfl⟩
        rcases (RandomKCNF.mem_toCNF_iff ω C₀).mp (hSω (Finset.mem_singleton_self C₀)) with
          ⟨j, rfl⟩
        have hvars : (({(ω j).1} : CNFFormula (Fin n)).biUnion clauseVars).card = k := by
          simpa using card_clauseVars_eq_of_kClause (ω j)
        rw [hvars, Finset.card_singleton] at hSexp
        omega
      have hs_mem : S.card ∈ Finset.Icc 2 (2 * m₀) := by
        rw [Finset.mem_Icc]
        omega
      let pick : S → Fin (Δ * n) :=
        fun C ↦ Classical.choose ((RandomKCNF.mem_toCNF_iff ω C.1).mp (hSω C.2))
      have hpick_eq : ∀ C : S, (ω (pick C)).1 = C.1 :=
        fun C ↦ Classical.choose_spec ((RandomKCNF.mem_toCNF_iff ω C.1).mp (hSω C.2))
      have hpick_inj : Function.Injective pick := by
        intro C₁ C₂ hEq
        exact Subtype.ext (by rw [← hpick_eq C₁, ← hpick_eq C₂, hEq])
      let J : Finset (Fin (Δ * n)) := Finset.univ.image pick
      have hJcard : J.card = S.card := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
      have hJ_mem : J ∈ (Finset.univ : Finset (Fin (Δ * n))).powersetCard S.card :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩
      have hu_ge : (S.biUnion clauseVars).card ≤ u S.card := by
        apply Nat.le_floor
        have hlt : 4 * ((S.biUnion clauseVars).card : ℝ) < ((4 * k - 5 : ℕ) : ℝ) * S.card := by
          exact_mod_cast hSexp
        have h4k5 : ((4 * k - 5 : ℕ) : ℝ) = 4 * c := by
          have hle : 5 ≤ 4 * k := by omega
          rw [Nat.cast_sub hle]
          push_cast [c]
          ring
        rw [h4k5] at hlt
        linarith
      have hu_le_n : u S.card ≤ n := by
        have h1 : (u S.card : ℝ) ≤ c * S.card := Nat.floor_le (by positivity)
        have hm₀_le : (m₀ : ℝ) ≤ α * n := Nat.floor_le (by positivity)
        have hs_le : (S.card : ℝ) ≤ 2 * α * n := by
          have : (S.card : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hS2m
          linarith
        have h2 : c * S.card ≤ n := by
          calc c * S.card ≤ c * (2 * α * n) := mul_le_mul_of_nonneg_left hs_le hc_pos.le
            _ = (2 * α * c) * n := by ring
            _ ≤ 1 * n := mul_le_mul_of_nonneg_right hα_c (Nat.cast_nonneg n)
            _ = n := one_mul _
        exact_mod_cast h1.trans h2
      have hU_ex : ∃ U, S.biUnion clauseVars ⊆ U ∧ U.card = u S.card :=
        Finset.exists_superset_card_eq hu_ge (by simpa [Fintype.card_fin] using hu_le_n)
      rcases hU_ex with ⟨U, hSU, hUcard⟩
      have hU_mem : U ∈ (Finset.univ : Finset (Fin n)).powersetCard (u S.card) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩
      refine Set.mem_iUnion₂.mpr ⟨S.card, hs_mem, Set.mem_iUnion₂.mpr ⟨J, hJ_mem,
        Set.mem_iUnion₂.mpr ⟨U, hU_mem, fun j hj ↦ ?_⟩⟩⟩
      rcases Finset.mem_image.mp hj with ⟨C, _, rfl⟩
      have hmemS : (ω (pick C)).1 ∈ S := by
        rw [hpick_eq C]
        exact C.2
      exact (Finset.subset_biUnion_of_mem clauseVars hmemS).trans hSU
    refine (uniformProb_mono hsub).trans ?_
    refine (uniformProb_iUnion_le _ _).trans ?_
    refine Finset.sum_le_sum fun s hs ↦ ?_
    refine (uniformProb_iUnion_le _ _).trans ?_
    have hJ : ∀ J ∈ (Finset.univ : Finset (Fin (Δ * n))).powersetCard s,
        uniformProb (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (u s),
          { ω : RandomKCNF n k (Δ * n) | ∀ j ∈ J, clauseVars (ω j).1 ⊆ U }) ≤
          (n.choose (u s) : ℝ) * (((u s).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
      intro J hJmem
      have hJcard : J.card = s := (Finset.mem_powersetCard.mp hJmem).2
      refine (uniformProb_iUnion_le _ _).trans ?_
      have hU : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (u s),
          uniformProb { ω : RandomKCNF n k (Δ * n) | ∀ j ∈ J, clauseVars (ω j).1 ⊆ U } =
            (((u s).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
        intro U hUmem
        have hUcard : U.card = u s := (Finset.mem_powersetCard.mp hUmem).2
        rw [uniformProb_randomKCNF_vars_subset hkn J U, hUcard, hJcard]
      exact (calc ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (u s),
              uniformProb { ω : RandomKCNF n k (Δ * n) | ∀ j ∈ J, clauseVars (ω j).1 ⊆ U }
          = ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard (u s),
              (((u s).choose k : ℝ) / (n.choose k : ℝ)) ^ s := Finset.sum_congr rfl hU
        _ = (n.choose (u s) : ℝ) * (((u s).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]).le
    calc ∑ J ∈ (Finset.univ : Finset (Fin (Δ * n))).powersetCard s,
            uniformProb (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (u s),
              { ω : RandomKCNF n k (Δ * n) | ∀ j ∈ J, clauseVars (ω j).1 ⊆ U })
        ≤ ∑ _J ∈ (Finset.univ : Finset (Fin (Δ * n))).powersetCard s,
            (n.choose (u s) : ℝ) * (((u s).choose k : ℝ) / (n.choose k : ℝ)) ^ s :=
          Finset.sum_le_sum hJ
      _ = ((Δ * n).choose s : ℝ) * (n.choose (u s) : ℝ) *
            (((u s).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
      _ ≤ (C * ((s : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)) ^ s := by
          rw [Finset.mem_Icc] at hs
          exact expansion_term_bound hk hΔ hα_c hkn (Nat.floor_le (by positivity))
            hs.1 hs.2

theorem randomKCNF_unsat_and_linear_width
    (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : (2 : ℝ) ^ k * Real.log 2 < (Δ : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ ↦ uniformProb
          { ω : RandomKCNF n k (Δ * n) |
            ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
            c * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) })
        Filter.atTop (nhds 1) := by
  have hΔ_pos : 1 ≤ Δ := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have : (0 : ℝ) < (Δ : ℝ) := lt_trans (mul_pos (by positivity) hlog2) hΔ
    exact Nat.cast_pos.mp this
  rcases randomKCNF_expansion_prob_tendsto_zero k Δ hk hΔ_pos with ⟨α, hα_pos, hexp_lim⟩
  have hunsat_lim := randomKCNF_unsat_prob_tendsto_zero k Δ hΔ
  refine ⟨α / 4, by linarith, ?_⟩
  have hcompl_lim : Filter.Tendsto
      (fun n : ℕ ↦ uniformProb
        { ω : RandomKCNF n k (Δ * n) |
          ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
          (α / 4) * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) }ᶜ)
      Filter.atTop (nhds 0) := by
    have hsum_lim : Filter.Tendsto
        (fun n : ℕ ↦
          uniformProb
            { ω : RandomKCNF n k (Δ * n) | PropositionalResolution.IsSatisfiable ω.toCNF } +
          uniformProb
            { ω : RandomKCNF n k (Δ * n) |
              ∃ S ⊆ ω.toCNF, 1 ≤ S.card ∧ S.card ≤ 2 * Nat.floor (α * n) ∧
                4 * (S.biUnion clauseVars).card < (4 * k - 5) * S.card })
        Filter.atTop (nhds 0) := by
      simpa using hunsat_lim.add hexp_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦ uniformProb_nonneg _
    · let N0 : ℕ := max k (Nat.ceil (4 / α) + 1)
      refine Filter.eventually_atTop.mpr ⟨N0, fun n hn ↦ ?_⟩
      have _hkn : k ≤ n := le_trans (le_max_left _ _) hn
      have hn4 : 4 / α ≤ n := by
        have h1 : Nat.ceil (4 / α) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have h4_le_αn : 4 ≤ α * n := by
        have h := (div_le_iff₀ hα_pos).mp hn4
        linarith
      have hm₀_ge_1 : 1 ≤ Nat.floor (α * n) := by
        apply Nat.le_floor
        norm_num
        linarith
      have hsub : { ω : RandomKCNF n k (Δ * n) |
          ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
          (α / 4) * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) }ᶜ ⊆
          { ω : RandomKCNF n k (Δ * n) | PropositionalResolution.IsSatisfiable ω.toCNF } ∪
          { ω : RandomKCNF n k (Δ * n) |
            ∃ S ⊆ ω.toCNF, 1 ≤ S.card ∧ S.card ≤ 2 * Nat.floor (α * n) ∧
              4 * (S.biUnion clauseVars).card < (4 * k - 5) * S.card } := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
        rcases hnot with ⟨hUnsat, hExp⟩
        apply hω
        refine ⟨hUnsat, ?_⟩
        have hw := minRefutationWidth_ge_of_expansion hk hm₀_ge_1 ω hUnsat hExp
        have hfl : α * n - 1 < (Nat.floor (α * n) : ℝ) := Nat.sub_one_lt_floor (α * n)
        have hdiv2 : ((Nat.floor (α * n) : ℝ) - 1) / 2 ≤ ((Nat.floor (α * n) / 2 : ℕ) : ℝ) := by
          have hnat : Nat.floor (α * n) ≤ 2 * (Nat.floor (α * n) / 2) + 1 := by omega
          have hcast : (Nat.floor (α * n) : ℝ) ≤ 2 * ((Nat.floor (α * n) / 2 : ℕ) : ℝ) + 1 := by
            exact_mod_cast hnat
          linarith
        have _hlin : (α / 4) * n ≤ ((Nat.floor (α * n) / 2 : ℕ) : ℝ) := by
          linarith
        have hle_w : ((Nat.floor (α * n) / 2 : ℕ) : ℝ) ≤
            (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) :=
          Nat.cast_le.mpr hw
        linarith
      exact (uniformProb_mono hsub).trans (uniformProb_union_le _ _)
  have h_eq : ∀ᶠ n : ℕ in Filter.atTop,
      uniformProb
        { ω : RandomKCNF n k (Δ * n) |
          ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
          (α / 4) * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) } =
      1 - uniformProb
        { ω : RandomKCNF n k (Δ * n) |
          ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
          (α / 4) * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) }ᶜ := by
    refine Filter.eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩
    have : Nonempty (KClause n k) := nonempty_kClause_of_le hkn
    have : Nonempty (RandomKCNF n k (Δ * n)) := inferInstance
    exact (uniformProb_compl _).symm
  have h_one : Filter.Tendsto
      (fun n : ℕ ↦ 1 - uniformProb
        { ω : RandomKCNF n k (Δ * n) |
          ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
          (α / 4) * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) }ᶜ)
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hcompl_lim
  rw [sub_zero] at h_one
  exact h_one.congr' (h_eq.mono fun _ h ↦ h.symm)

theorem randomKCNF_unsat_and_linear_width_std (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ ↦ uniformProb
          { ω : RandomKCNF n k (2 ^ k * n) |
            ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
            c * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth ω.toCNF : ℝ) })
        Filter.atTop (nhds 1) := by
  have hlog : Real.log 2 < 1 := by
    have hsum : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 3
    have _hval : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) = 5 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith
    have hlt := Real.log_lt_log (by norm_num) hexp2
    rwa [Real.log_exp] at hlt
  have hΔ : (2 : ℝ) ^ k * Real.log 2 < ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    simpa using mul_lt_mul_of_pos_left hlog h2pos
  exact randomKCNF_unsat_and_linear_width k (2 ^ k) hk hΔ

end MainTheorem

end Papers.lipics_ccc_2015_433
