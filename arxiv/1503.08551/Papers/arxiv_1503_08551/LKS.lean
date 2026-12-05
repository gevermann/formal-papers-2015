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

public import Papers.arxiv_1503_08551.Language
public import Papers.arxiv_1503_08551.Resolution

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# The `LKS`-Calculus, Proof Schemata, and Characteristic Clause Set Extraction

This module formalizes Section 2 (`sec:SCERES`, `main.tex:52-279`), Section 4 (`sec:FormNiA`,
`main.tex:312-411`), and Section 5 (`sec:CCSSE`, `main.tex:414-445`) of Cerna and Leitsch
(`arXiv:1503.08551v1`):

1. Schematic first-order formulas `LKSFormula` over `niaLang` with the defined iterated
   disjunction symbol `iterOr` and equational theory `FormulaEpsEq` (`eq:one`, `main.tex:63-69`).
2. The `LKS` sequent calculus (`main.tex:71-235`) with the `ε`-inference rule, eigenvariable
   conditions on `∀:r` and `∃:l`, and proof links.
3. Proof schema pairs and proof schemata (Definition `def.proofschema`, `main.tex:237-246`).
4. Cut-configurations, characteristic clause terms `charTerm`, and clause-term evaluation
   (Definition `def:charterm`, `main.tex:254-277`).
5. The NiA proof schema `⟨(ω(0), ω(n + 1)), (ψ(0), ψ(n + 1))⟩` (Figures 1–4, `main.tex:315-411`)
   and verification that tautology-free normalized evaluation of its extracted characteristic
   clause set schema `CL_NiA(n)` (`seq:charclaset`, `main.tex:418-432`) recovers `clauseSetC n`
   for every `n ≥ 1` (and `{C1, C4_0, C5} ⊆ clauseSetC 0` at `n = 0`).

## Main definitions

* `Papers.arxiv_1503_08551.LKSFormula`, `Papers.arxiv_1503_08551.FormulaEpsEq`: schematic
  formulas and the iterated-disjunction equational theory `ε_∨`.
* `Papers.arxiv_1503_08551.LKSProof`: `LKS`-derivations with `ε`-rules and proof links.
* `Papers.arxiv_1503_08551.ProofSchemaPair`, `Papers.arxiv_1503_08551.ProofSchema`:
  Definition `def.proofschema` (`main.tex:237-246`).
* `Papers.arxiv_1503_08551.Config`, `Papers.arxiv_1503_08551.ClauseTerm`,
  `Papers.arxiv_1503_08551.charTerm`, `Papers.arxiv_1503_08551.evalClauseTerm`:
  Definition `def:charterm` (`main.tex:254-277`).
* `Papers.arxiv_1503_08551.niaProofSchema`: the NiA proof schema of Section 4.

## Main results

* `Papers.arxiv_1503_08551.niaCharClauseSet_eq_clauseSetC`: for `n ≥ 1`, tautology-free
  evaluation of the characteristic clause set extracted from `niaProofSchema` at `n` equals
  `clauseSetC n`.
* `Papers.arxiv_1503_08551.niaCharClauseSet_zero_eq`: at `n = 0`, it equals
  `{clauseC1, clauseC4 0, clauseC5 0}`.
-/

public section

namespace Papers.arxiv_1503_08551

open FirstOrder FirstOrder.Language

/-! ### Schematic Formulas and Iterated Disjunction (`eq:one`, `main.tex:62-70`) -/

/-- Schematic first-order formulas over `niaLang`, including the defined iterated disjunction
symbol `iterOr n P` representing `⋁_{i=0}^{n} P(i)` (`main.tex:63-69`). -/
inductive LKSFormula (V : Type*) : Type _
  /-- Atomic formula. -/
  | atom (a : AtomicFormula V) : LKSFormula V
  /-- Negation `¬φ`. -/
  | neg (φ : LKSFormula V) : LKSFormula V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : LKSFormula V) : LKSFormula V
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : LKSFormula V) : LKSFormula V
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : LKSFormula V) : LKSFormula V
  /-- Universal quantification `∀ v, φ`. -/
  | all (v : V) (φ : LKSFormula V) : LKSFormula V
  /-- Existential quantification `∃ v, φ`. -/
  | ex (v : V) (φ : LKSFormula V) : LKSFormula V
  /-- Defined iterated disjunction `⋁_{i=0}^{n} P(i)` (`eq:one`, `main.tex:63-69`). -/
  | iterOr (n : ℕ) (P : ℕ → LKSFormula V) : LKSFormula V

/-- Free occurrence of variable `v` in an atomic formula. -/
def AtomFreeIn {V : Type*} (v : V) (a : AtomicFormula V) : Prop :=
  TermFreeIn v a.lhs ∨ TermFreeIn v a.rhs

/-- Free occurrence of variable `v` in a schematic `LKSFormula`. -/
def LKSFormula.FreeIn {V : Type*} (v : V) : LKSFormula V → Prop
  | .atom a => AtomFreeIn v a
  | .neg φ => φ.FreeIn v
  | .and φ ψ => φ.FreeIn v ∨ ψ.FreeIn v
  | .or φ ψ => φ.FreeIn v ∨ ψ.FreeIn v
  | .imp φ ψ => φ.FreeIn v ∨ ψ.FreeIn v
  | .all u φ => u ≠ v ∧ φ.FreeIn v
  | .ex u φ => u ≠ v ∧ φ.FreeIn v
  | .iterOr n P => ∃ i ≤ n, (P i).FreeIn v

/-- Single-variable term substitution replacing free occurrences of `v` with `t`. -/
def singleSubst {V : Type*} [DecidableEq V] (v : V) (t : niaLang.Term V) :
    V → niaLang.Term V :=
  fun u ↦ if u = v then t else .var u

/-- Substitute free occurrences of `v` by term `t` in an `LKSFormula`. -/
def LKSFormula.substVar {V : Type*} [DecidableEq V] (v : V) (t : niaLang.Term V) :
    LKSFormula V → LKSFormula V
  | .atom a => .atom (a.subst (singleSubst v t))
  | .neg φ => .neg (φ.substVar v t)
  | .and φ ψ => .and (φ.substVar v t) (ψ.substVar v t)
  | .or φ ψ => .or (φ.substVar v t) (ψ.substVar v t)
  | .imp φ ψ => .imp (φ.substVar v t) (ψ.substVar v t)
  | .all u φ => if u = v then .all u φ else .all u (φ.substVar v t)
  | .ex u φ => if u = v then .ex u φ else .ex u (φ.substVar v t)
  | .iterOr n P => .iterOr n (fun i ↦ (P i).substVar v t)

/-- The equational theory `ε` on `LKSFormula` extending `TermEpsEq` with the iterated-disjunction
algebra `ε_∨` of Equation `eq:one` (`main.tex:63-69`). -/
inductive FormulaEpsEq {V : Type*} : LKSFormula V → LKSFormula V → Prop
  /-- Reflexivity. -/
  | refl (φ : LKSFormula V) : FormulaEpsEq φ φ
  /-- Symmetry. -/
  | symm {φ ψ : LKSFormula V} : FormulaEpsEq φ ψ → FormulaEpsEq ψ φ
  /-- Transitivity. -/
  | trans {φ ψ χ : LKSFormula V} : FormulaEpsEq φ ψ → FormulaEpsEq ψ χ → FormulaEpsEq φ χ
  /-- Atomic equational rewriting. -/
  | atom {a₁ a₂ : AtomicFormula V} : AtomEpsEq a₁ a₂ → FormulaEpsEq (.atom a₁) (.atom a₂)
  /-- Congruence under negation. -/
  | neg {φ₁ φ₂ : LKSFormula V} : FormulaEpsEq φ₁ φ₂ → FormulaEpsEq (.neg φ₁) (.neg φ₂)
  /-- Congruence under conjunction. -/
  | and {φ₁ φ₂ ψ₁ ψ₂ : LKSFormula V} :
      FormulaEpsEq φ₁ φ₂ → FormulaEpsEq ψ₁ ψ₂ → FormulaEpsEq (.and φ₁ ψ₁) (.and φ₂ ψ₂)
  /-- Congruence under disjunction. -/
  | or {φ₁ φ₂ ψ₁ ψ₂ : LKSFormula V} :
      FormulaEpsEq φ₁ φ₂ → FormulaEpsEq ψ₁ ψ₂ → FormulaEpsEq (.or φ₁ ψ₁) (.or φ₂ ψ₂)
  /-- Congruence under implication. -/
  | imp {φ₁ φ₂ ψ₁ ψ₂ : LKSFormula V} :
      FormulaEpsEq φ₁ φ₂ → FormulaEpsEq ψ₁ ψ₂ → FormulaEpsEq (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)
  /-- Congruence under universal quantification. -/
  | all (v : V) {φ₁ φ₂ : LKSFormula V} :
      FormulaEpsEq φ₁ φ₂ → FormulaEpsEq (.all v φ₁) (.all v φ₂)
  /-- Congruence under existential quantification. -/
  | ex (v : V) {φ₁ φ₂ : LKSFormula V} :
      FormulaEpsEq φ₁ φ₂ → FormulaEpsEq (.ex v φ₁) (.ex v φ₂)
  /-- Base rule of `ε_∨`: `⋁_{i=0}^{0} P(i) = P(0)` (`eq:one`, `main.tex:67`). -/
  | iterOr_zero (P : ℕ → LKSFormula V) : FormulaEpsEq (.iterOr 0 P) (P 0)
  /-- Step rule of `ε_∨`: `⋁_{i=0}^{k+1} P(i) = (⋁_{i=0}^{k} P(i)) ∨ P(k + 1)`
  (`eq:one`, `main.tex:66`). -/
  | iterOr_succ (k : ℕ) (P : ℕ → LKSFormula V) :
      FormulaEpsEq (.iterOr (k + 1) P) (.or (.iterOr k P) (P (k + 1)))

/-! ### Sequents, `LKS`-Derivations, and Proof Schemata (`main.tex:71-246`) -/

/-- A sequent `ant ⊢ suc` of `LKSFormula`s. -/
@[ext]
structure LKSSequent (V : Type*) where
  /-- Antecedent formulas. -/
  ant : List (LKSFormula V)
  /-- Succedent formulas. -/
  suc : List (LKSFormula V)

/-- Derivations in the `LKS`-calculus (`main.tex:71-235`): standard `LK` rules, Gentzen
exchange `(e:l)`/`(e:r)`, the `ε`-inference rule (`main.tex:71-222`), and proof links
(`main.tex:224-235`). -/
inductive LKSProof (Sym : Type*) {V : Type*} [DecidableEq V] : LKSSequent V → Type _
  /-- Initial axiom sequent (logical or theory axiom). -/
  | axiomRule (s : LKSSequent V) : LKSProof Sym s
  /-- Proof link to proof symbol `sym` at parameter `k` (`main.tex:224-235`). -/
  | proofLink (sym : Sym) (k : ℕ) (s : LKSSequent V) : LKSProof Sym s
  /-- Left weakening `(w:l)`. -/
  | weakL (A : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, Δ⟩ → LKSProof Sym ⟨A :: Γ, Δ⟩
  /-- Right weakening `(w:r)`. -/
  | weakR (A : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, Δ⟩ → LKSProof Sym ⟨Γ, A :: Δ⟩
  /-- Left contraction `(c:l)`. -/
  | contrL (A : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨A :: A :: Γ, Δ⟩ → LKSProof Sym ⟨A :: Γ, Δ⟩
  /-- Right contraction `(c:r)`. -/
  | contrR (A : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, A :: A :: Δ⟩ → LKSProof Sym ⟨Γ, A :: Δ⟩
  /-- Left exchange `(e:l)` swapping two adjacent antecedent formulas after prefix `Γ₁`. -/
  | swapLAt (Γ₁ : List (LKSFormula V)) (A B : LKSFormula V) {Γ₂ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ₁ ++ B :: A :: Γ₂, Δ⟩ → LKSProof Sym ⟨Γ₁ ++ A :: B :: Γ₂, Δ⟩
  /-- Right exchange `(e:r)` swapping two adjacent succedent formulas after prefix `Δ₁`. -/
  | swapRAt (Δ₁ : List (LKSFormula V)) (A B : LKSFormula V) {Γ Δ₂ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, Δ₁ ++ B :: A :: Δ₂⟩ → LKSProof Sym ⟨Γ, Δ₁ ++ A :: B :: Δ₂⟩
  /-- Cut rule `(cut)`. -/
  | cut (A : LKSFormula V) {Γ₁ Δ₁ Γ₂ Δ₂ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ₁, A :: Δ₁⟩ → LKSProof Sym ⟨A :: Γ₂, Δ₂⟩ →
      LKSProof Sym ⟨Γ₁ ++ Γ₂, Δ₁ ++ Δ₂⟩
  /-- Left negation `(¬:l)`. -/
  | negL (A : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, A :: Δ⟩ → LKSProof Sym ⟨.neg A :: Γ, Δ⟩
  /-- Right negation `(¬:r)`. -/
  | negR (A : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨A :: Γ, Δ⟩ → LKSProof Sym ⟨Γ, .neg A :: Δ⟩
  /-- Left conjunction `(∧:l)` combining two antecedent occurrences. -/
  | andL (A B : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨A :: B :: Γ, Δ⟩ → LKSProof Sym ⟨.and A B :: Γ, Δ⟩
  /-- Right conjunction `(∧:r)`. -/
  | andR (A B : LKSFormula V) {Γ₁ Δ₁ Γ₂ Δ₂ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ₁, A :: Δ₁⟩ → LKSProof Sym ⟨Γ₂, B :: Δ₂⟩ →
      LKSProof Sym ⟨Γ₁ ++ Γ₂, .and A B :: (Δ₁ ++ Δ₂)⟩
  /-- Left disjunction `(∨:l)`. -/
  | orL (A B : LKSFormula V) {Γ₁ Δ₁ Γ₂ Δ₂ : List (LKSFormula V)} :
      LKSProof Sym ⟨A :: Γ₁, Δ₁⟩ → LKSProof Sym ⟨B :: Γ₂, Δ₂⟩ →
      LKSProof Sym ⟨.or A B :: (Γ₁ ++ Γ₂), Δ₁ ++ Δ₂⟩
  /-- First right disjunction `(∨:r)`. -/
  | orR1 (A B : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, A :: Δ⟩ → LKSProof Sym ⟨Γ, .or A B :: Δ⟩
  /-- Second right disjunction `(∨:r)`. -/
  | orR2 (A B : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, B :: Δ⟩ → LKSProof Sym ⟨Γ, .or A B :: Δ⟩
  /-- Left implication `(→:l)`. -/
  | impL (A B : LKSFormula V) {Γ₁ Δ₁ Γ₂ Δ₂ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ₁, A :: Δ₁⟩ → LKSProof Sym ⟨B :: Γ₂, Δ₂⟩ →
      LKSProof Sym ⟨.imp A B :: (Γ₁ ++ Γ₂), Δ₁ ++ Δ₂⟩
  /-- Right implication `(→:r)`. -/
  | impR (A B : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨A :: Γ, B :: Δ⟩ → LKSProof Sym ⟨Γ, .imp A B :: Δ⟩
  /-- Left universal quantifier `(∀:l)`. -/
  | allL (v : V) (t : niaLang.Term V) (φ : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨φ.substVar v t :: Γ, Δ⟩ → LKSProof Sym ⟨.all v φ :: Γ, Δ⟩
  /-- Right universal quantifier `(∀:r)` with eigenvariable condition `u ∉ FV(Γ, Δ)`. -/
  | allR (v u : V) (φ : LKSFormula V) {Γ Δ : List (LKSFormula V)}
      (heigen : ∀ ψ ∈ Γ ++ Δ, ¬ ψ.FreeIn u) :
      LKSProof Sym ⟨Γ, φ.substVar v (.var u) :: Δ⟩ → LKSProof Sym ⟨Γ, .all v φ :: Δ⟩
  /-- Left existential quantifier `(∃:l)` with eigenvariable condition `u ∉ FV(Γ, Δ)`. -/
  | exL (v u : V) (φ : LKSFormula V) {Γ Δ : List (LKSFormula V)}
      (heigen : ∀ ψ ∈ Γ ++ Δ, ¬ ψ.FreeIn u) :
      LKSProof Sym ⟨φ.substVar v (.var u) :: Γ, Δ⟩ → LKSProof Sym ⟨.ex v φ :: Γ, Δ⟩
  /-- Right existential quantifier `(∃:r)`. -/
  | exR (v : V) (t : niaLang.Term V) (φ : LKSFormula V) {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, φ.substVar v t :: Δ⟩ → LKSProof Sym ⟨Γ, .ex v φ :: Δ⟩
  /-- Left `ε`-inference rule (`main.tex:71-222`). -/
  | epsL {A A' : LKSFormula V} (h : FormulaEpsEq A A') {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨A :: Γ, Δ⟩ → LKSProof Sym ⟨A' :: Γ, Δ⟩
  /-- Right `ε`-inference rule (`main.tex:71-222`). -/
  | epsR {A A' : LKSFormula V} (h : FormulaEpsEq A A') {Γ Δ : List (LKSFormula V)} :
      LKSProof Sym ⟨Γ, A :: Δ⟩ → LKSProof Sym ⟨Γ, A' :: Δ⟩

/-- Transport an `LKSProof` along a provable sequent equality. -/
def LKSProof.cast {Sym V : Type*} [DecidableEq V] {s₁ s₂ : LKSSequent V}
    (h : s₁ = s₂) (d : LKSProof Sym s₁) : LKSProof Sym s₂ :=
  h ▸ d

/-- Predicate asserting that every proof link in an `LKS`-derivation satisfies `P sym k s`. -/
def LKSProof.AllLinks {Sym V : Type*} [DecidableEq V]
    (P : Sym → ℕ → LKSSequent V → Prop) : ∀ {s : LKSSequent V}, LKSProof Sym s → Prop
  | _, .axiomRule _ => True
  | _, .proofLink sym k s => P sym k s
  | _, .weakL _ d => d.AllLinks P
  | _, .weakR _ d => d.AllLinks P
  | _, .contrL _ d => d.AllLinks P
  | _, .contrR _ d => d.AllLinks P
  | _, .swapLAt _ _ _ d => d.AllLinks P
  | _, .swapRAt _ _ _ d => d.AllLinks P
  | _, .cut _ d₁ d₂ => d₁.AllLinks P ∧ d₂.AllLinks P
  | _, .negL _ d => d.AllLinks P
  | _, .negR _ d => d.AllLinks P
  | _, .andL _ _ d => d.AllLinks P
  | _, .andR _ _ d₁ d₂ => d₁.AllLinks P ∧ d₂.AllLinks P
  | _, .orL _ _ d₁ d₂ => d₁.AllLinks P ∧ d₂.AllLinks P
  | _, .orR1 _ _ d => d.AllLinks P
  | _, .orR2 _ _ d => d.AllLinks P
  | _, .impL _ _ d₁ d₂ => d₁.AllLinks P ∧ d₂.AllLinks P
  | _, .impR _ _ d => d.AllLinks P
  | _, .allL _ _ _ d => d.AllLinks P
  | _, .allR _ _ _ _ d => d.AllLinks P
  | _, .exL _ _ _ _ d => d.AllLinks P
  | _, .exR _ _ _ d => d.AllLinks P
  | _, .epsL _ d => d.AllLinks P
  | _, .epsR _ d => d.AllLinks P

@[simp]
theorem LKSProof.allLinks_cast {Sym V : Type*} [DecidableEq V]
    (P : Sym → ℕ → LKSSequent V → Prop) {s₁ s₂ : LKSSequent V} (h : s₁ = s₂)
    (d : LKSProof Sym s₁) : (d.cast h).AllLinks P = d.AllLinks P := by
  subst h
  rfl

/-- A proof schema pair `(π, ν(k))` for proof symbol `sym` (Definition `def.proofschema`,
`main.tex:237-246`). -/
structure ProofSchemaPair (Sym V : Type*) [DecidableEq V] (sym : Sym) where
  /-- Parametrized end-sequent `S(n)`. -/
  endSequent : ℕ → LKSSequent V
  /-- Base derivation `π` for `S(0)`. -/
  base : LKSProof Sym (endSequent 0)
  /-- Step derivation `ν(k)` for `S(k + 1)`. -/
  step : (k : ℕ) → LKSProof Sym (endSequent (k + 1))

/-- A proof schema `Ψ = ⟨ψ_0, ..., ψ_{α-1}⟩` (Definition `def.proofschema`, `main.tex:237-246`),
enforcing that `ψ_β(0)` only links to strictly higher symbols `γ > β` and `ψ_β(k + 1)` only links
to `ψ_β(k)` or strictly higher symbols `γ > β` at matching end-sequents. -/
structure ProofSchema (V : Type*) [DecidableEq V] where
  /-- Number of proof symbols `α`. -/
  numSyms : ℕ
  /-- The tuple of proof schema pairs for `ψ_0, ..., ψ_{α-1}`. -/
  pairs : (β : Fin numSyms) → ProofSchemaPair (Fin numSyms) V β
  /-- Base proof link discipline: only links to `γ > β`. -/
  base_links : ∀ (β : Fin numSyms),
    (pairs β).base.AllLinks fun γ m s ↦ β < γ ∧ s = (pairs γ).endSequent m
  /-- Step proof link discipline: only links to `(β, k)` or `γ > β`. -/
  step_links : ∀ (β : Fin numSyms) (k : ℕ),
    ((pairs β).step k).AllLinks fun γ m s ↦
      ((γ = β ∧ m = k) ∨ β < γ) ∧ s = (pairs γ).endSequent m

/-! ### Characteristic Clause Term Extraction (`def:charterm`, `main.tex:254-277`) -/

/-- A cut-configuration `Ω` selecting antecedent and succedent formula occurrences of a sequent
(`main.tex:251-256`). -/
@[ext]
structure Config where
  /-- Boolean mask over antecedent occurrences. -/
  antMask : List Bool
  /-- Boolean mask over succedent occurrences. -/
  sucMask : List Bool
  deriving DecidableEq

/-- The empty configuration `∅` on a sequent `s`. -/
def Config.empty {V : Type*} (s : LKSSequent V) : Config :=
  ⟨List.replicate s.ant.length false, List.replicate s.suc.length false⟩

private def filterByMask {α : Type*} : List α → List Bool → List α
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => if b then a :: filterByMask as bs else filterByMask as bs

private def headTag : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: bs => (b, bs)

private def dupHead : List Bool → List Bool
  | [] => [false, false]
  | b :: bs => b :: b :: bs

private def swapHead : List Bool → List Bool
  | b₁ :: b₂ :: bs => b₂ :: b₁ :: bs
  | bs => bs

private def swapAt (k : ℕ) (bs : List Bool) : List Bool :=
  bs.take k ++ swapHead (bs.drop k)

/-- Characteristic clause-set term `Θ` of Definition `def:charterm` (`main.tex:254-277`). -/
inductive ClauseTerm (Sym V : Type*) : Type _
  /-- Base list of clause sequents from an axiom leaf. -/
  | base (cs : List (LKSSequent V)) : ClauseTerm Sym V
  /-- Clause-set symbol `cl^{ψ, Ω}(k)` from a proof link. -/
  | link (sym : Sym) (cfg : Config) (k : ℕ) : ClauseTerm Sym V
  /-- Union operator `Θ₁ ⊕ Θ₂`. -/
  | plus (t₁ t₂ : ClauseTerm Sym V) : ClauseTerm Sym V
  /-- Product/merge operator `Θ₁ ⊗ Θ₂`. -/
  | times (t₁ t₂ : ClauseTerm Sym V) : ClauseTerm Sym V

/-- Inductive characteristic clause term extraction `Θ^{π, Ω}` of Definition `def:charterm`
(`main.tex:254-275`). -/
def charTerm {Sym V : Type*} [DecidableEq V] :
    ∀ {s : LKSSequent V}, LKSProof Sym s → Config → ClauseTerm Sym V
  | s, .axiomRule _, cfg =>
      .base [⟨filterByMask s.ant cfg.antMask, filterByMask s.suc cfg.sucMask⟩]
  | _, .proofLink sym k _, cfg => .link sym cfg k
  | _, .weakL _ d, cfg => charTerm d ⟨cfg.antMask.tail, cfg.sucMask⟩
  | _, .weakR _ d, cfg => charTerm d ⟨cfg.antMask, cfg.sucMask.tail⟩
  | _, .contrL _ d, cfg => charTerm d ⟨dupHead cfg.antMask, cfg.sucMask⟩
  | _, .contrR _ d, cfg => charTerm d ⟨cfg.antMask, dupHead cfg.sucMask⟩
  | _, .swapLAt Γ₁ _ _ d, cfg => charTerm d ⟨swapAt Γ₁.length cfg.antMask, cfg.sucMask⟩
  | _, .swapRAt Δ₁ _ _ d, cfg => charTerm d ⟨cfg.antMask, swapAt Δ₁.length cfg.sucMask⟩
  | _, @LKSProof.cut _ _ _ _ Γ₁ Δ₁ _ _ d₁ d₂, cfg =>
      let a₁ := cfg.antMask.take Γ₁.length
      let a₂ := cfg.antMask.drop Γ₁.length
      let s₁ := cfg.sucMask.take Δ₁.length
      let s₂ := cfg.sucMask.drop Δ₁.length
      .plus (charTerm d₁ ⟨a₁, true :: s₁⟩) (charTerm d₂ ⟨true :: a₂, s₂⟩)
  | _, .negL _ d, cfg =>
      let (b, atail) := headTag cfg.antMask
      charTerm d ⟨atail, b :: cfg.sucMask⟩
  | _, .negR _ d, cfg =>
      let (b, stail) := headTag cfg.sucMask
      charTerm d ⟨b :: cfg.antMask, stail⟩
  | _, .andL _ _ d, cfg => charTerm d ⟨dupHead cfg.antMask, cfg.sucMask⟩
  | _, @LKSProof.andR _ _ _ _ _ Γ₁ Δ₁ _ _ d₁ d₂, cfg =>
      let (b, stail) := headTag cfg.sucMask
      let a₁ := cfg.antMask.take Γ₁.length
      let a₂ := cfg.antMask.drop Γ₁.length
      let s₁ := stail.take Δ₁.length
      let s₂ := stail.drop Δ₁.length
      let t₁ := charTerm d₁ ⟨a₁, b :: s₁⟩
      let t₂ := charTerm d₂ ⟨a₂, b :: s₂⟩
      if b then .plus t₁ t₂ else .times t₁ t₂
  | _, @LKSProof.orL _ _ _ _ _ Γ₁ Δ₁ _ _ d₁ d₂, cfg =>
      let (b, atail) := headTag cfg.antMask
      let a₁ := atail.take Γ₁.length
      let a₂ := atail.drop Γ₁.length
      let s₁ := cfg.sucMask.take Δ₁.length
      let s₂ := cfg.sucMask.drop Δ₁.length
      let t₁ := charTerm d₁ ⟨b :: a₁, s₁⟩
      let t₂ := charTerm d₂ ⟨b :: a₂, s₂⟩
      if b then .plus t₁ t₂ else .times t₁ t₂
  | _, .orR1 _ _ d, cfg => charTerm d cfg
  | _, .orR2 _ _ d, cfg => charTerm d cfg
  | _, @LKSProof.impL _ _ _ _ _ Γ₁ Δ₁ _ _ d₁ d₂, cfg =>
      let (b, atail) := headTag cfg.antMask
      let a₁ := atail.take Γ₁.length
      let a₂ := atail.drop Γ₁.length
      let s₁ := cfg.sucMask.take Δ₁.length
      let s₂ := cfg.sucMask.drop Δ₁.length
      let t₁ := charTerm d₁ ⟨a₁, b :: s₁⟩
      let t₂ := charTerm d₂ ⟨b :: a₂, s₂⟩
      if b then .plus t₁ t₂ else .times t₁ t₂
  | _, .impR _ _ d, cfg =>
      let (b, stail) := headTag cfg.sucMask
      charTerm d ⟨b :: cfg.antMask, b :: stail⟩
  | _, .allL _ _ _ d, cfg => charTerm d cfg
  | _, .allR _ _ _ _ d, cfg => charTerm d cfg
  | _, .exL _ _ _ _ d, cfg => charTerm d cfg
  | _, .exR _ _ _ d, cfg => charTerm d cfg
  | _, .epsL _ d, cfg => charTerm d cfg
  | _, .epsR _ d, cfg => charTerm d cfg

@[simp]
theorem charTerm_cast {Sym V : Type*} [DecidableEq V] {s₁ s₂ : LKSSequent V}
    (h : s₁ = s₂) (d : LKSProof Sym s₁) (cfg : Config) :
    charTerm (d.cast h) cfg = charTerm d cfg := by
  subst h
  rfl

/-- The characteristic term `Θ^π = Θ^{π, ∅}` (`main.tex:274`). -/
def charTermRoot {Sym V : Type*} [DecidableEq V] {s : LKSSequent V} (π : LKSProof Sym s) :
    ClauseTerm Sym V :=
  charTerm π (Config.empty s)

/-- Evaluation `|Θ|` of a characteristic clause term under a link environment (`main.tex:277`). -/
def evalClauseTerm {Sym V : Type*} (env : Sym → Config → ℕ → List (LKSSequent V)) :
    ClauseTerm Sym V → List (LKSSequent V)
  | .base cs => cs
  | .link sym cfg k => env sym cfg k
  | .plus t₁ t₂ => evalClauseTerm env t₁ ++ evalClauseTerm env t₂
  | .times t₁ t₂ =>
      (evalClauseTerm env t₁).flatMap fun c₁ ↦
        (evalClauseTerm env t₂).map fun c₂ ↦ ⟨c₁.ant ++ c₂.ant, c₁.suc ++ c₂.suc⟩

/-! ### Formalization of the NiA Proof Schema (Section 4, `main.tex:312-411`) -/

/-- The formula `EQ_f ≡ ∃ p ∃ q (p < q ∧ f(p) = f(q))` (`main.tex:315`), using bound variables
`x 1` and `x 2`. -/
def eqFFormula : LKSFormula NiaVar :=
  .ex (.x 1) (.ex (.x 2) (.and
    (.atom (ltAtom (.var (.x 1)) (.var (.x 2))))
    (.atom (eqAtom (fnTerm (.var (.x 1))) (fnTerm (.var (.x 2)))))))

/-- Iterated disjunction `⋁_{i=0}^{n} f(t) = i` (`main.tex:315`). -/
def disjFormula (t : niaLang.Term NiaVar) (n : ℕ) : LKSFormula NiaVar :=
  .iterOr n fun i ↦ .atom (eqAtom (fnTerm t) (numTerm i))

/-- The invariant formula `I(n) ≡ ∀ x ∃ y (x ≤ y ∧ ⋁_{i=0}^{n} f(y) = i)` (`main.tex:315`),
using bound variables `x 0` and `y`. -/
def invIFormula (n : ℕ) : LKSFormula NiaVar :=
  .all (.x 0) (.ex .y (.and
    (.atom (leAtom (.var (.x 0)) (.var .y)))
    (disjFormula (.var .y) n)))

/-- The singleton-color formula `I_s(n) ≡ ∀ x ∃ y (x ≤ y ∧ f(y) = n)` (`main.tex:315`). -/
def invIsFormula (n : ℕ) : LKSFormula NiaVar :=
  .all (.x 0) (.ex .y (.and
    (.atom (leAtom (.var (.x 0)) (.var .y)))
    (.atom (eqAtom (fnTerm (.var .y)) (numTerm n)))))

/-- The hypothesis formula `∀ x ⋁_{i=0}^{n} f(x) = i` (`main.tex:347`). -/
def rangeHypFormula (n : ℕ) : LKSFormula NiaVar :=
  .all (.x 0) (disjFormula (.var (.x 0)) n)

private theorem not_freeIn_eqFFormula (v : NiaVar) (h1 : v ≠ .x 1) (h2 : v ≠ .x 2) :
    ¬ eqFFormula.FreeIn v := by
  simp only [eqFFormula, LKSFormula.FreeIn, AtomFreeIn, ltAtom_lhs, ltAtom_rhs, eqAtom_lhs,
    eqAtom_rhs, termFreeIn_var, termFreeIn_fnTerm]
  intro h
  rcases h with ⟨_, _, (rfl | rfl) | (rfl | rfl)⟩ <;> simp_all

private theorem not_freeIn_invIFormula (n : ℕ) (v : NiaVar) : ¬ (invIFormula n).FreeIn v := by
  simp only [invIFormula, disjFormula, LKSFormula.FreeIn, AtomFreeIn, leAtom_lhs, leAtom_rhs,
    eqAtom_lhs, eqAtom_rhs, termFreeIn_var, termFreeIn_fnTerm, termFreeIn_numTerm, or_false]
  rintro ⟨hx0, hy, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;> simp_all

private theorem not_freeIn_invIsFormula (n : ℕ) (v : NiaVar) : ¬ (invIsFormula n).FreeIn v := by
  simp only [invIsFormula, LKSFormula.FreeIn, AtomFreeIn, leAtom_lhs, leAtom_rhs, eqAtom_lhs,
    eqAtom_rhs, termFreeIn_var, termFreeIn_fnTerm, termFreeIn_numTerm, or_false]
  rintro ⟨hx0, hy, (rfl | rfl) | rfl⟩ <;> simp_all

private theorem not_freeIn_rangeHypFormula (n : ℕ) (v : NiaVar) :
    ¬ (rangeHypFormula n).FreeIn v := by
  simp only [rangeHypFormula, disjFormula, LKSFormula.FreeIn, AtomFreeIn, eqAtom_lhs, eqAtom_rhs,
    termFreeIn_var, termFreeIn_fnTerm, termFreeIn_numTerm, or_false]
  rintro ⟨hx0, _, _, rfl⟩
  exact hx0 rfl

private theorem not_freeIn_exI (n : ℕ) (u v : NiaVar) (huv : u ≠ v) :
    ¬ (LKSFormula.ex .y (.and (.atom (leAtom (.var u) (.var .y)))
      (disjFormula (.var .y) n))).FreeIn v := by
  simp only [disjFormula, LKSFormula.FreeIn, AtomFreeIn, leAtom_lhs, leAtom_rhs, eqAtom_lhs,
    eqAtom_rhs, termFreeIn_var, termFreeIn_fnTerm, termFreeIn_numTerm, or_false]
  rintro ⟨hy, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;> simp_all

private theorem not_freeIn_exIs (n : ℕ) (u v : NiaVar) (huv : u ≠ v) :
    ¬ (LKSFormula.ex .y (.and (.atom (leAtom (.var u) (.var .y)))
      (.atom (eqAtom (fnTerm (.var .y)) (numTerm n))))).FreeIn v := by
  simp only [LKSFormula.FreeIn, AtomFreeIn, leAtom_lhs, leAtom_rhs, eqAtom_lhs, eqAtom_rhs,
    termFreeIn_var, termFreeIn_fnTerm, termFreeIn_numTerm, or_false]
  rintro ⟨hy, (rfl | rfl) | rfl⟩ <;> simp_all

private theorem subst_disjFormula (v : NiaVar) (t : niaLang.Term NiaVar) (n : ℕ) :
    (disjFormula (.var v) n).substVar v t = disjFormula t n := by
  simp only [disjFormula, LKSFormula.substVar, eqAtom_subst, fnTerm_subst, numTerm_subst,
    Term.subst, singleSubst, ↓reduceIte]

private theorem subst_invI_body (n : ℕ) (t : niaLang.Term NiaVar) :
    (LKSFormula.ex .y (.and (.atom (leAtom (.var (.x 0)) (.var .y)))
      (disjFormula (.var .y) n))).substVar (.x 0) t =
      .ex .y (.and (.atom (leAtom t (.var .y))) (disjFormula (.var .y) n)) := by
  have hne : (NiaVar.y : NiaVar) ≠ .x 0 := by intro h; cases h
  simp only [LKSFormula.substVar, hne, ↓reduceIte, leAtom_subst, Term.subst, singleSubst,
    disjFormula, eqAtom_subst, fnTerm_subst, numTerm_subst]

private theorem subst_invI_inner (n : ℕ) (t₁ t₂ : niaLang.Term NiaVar)
    (ht₁ : t₁.subst (singleSubst .y t₂) = t₁) :
    (LKSFormula.and (.atom (leAtom t₁ (.var .y))) (disjFormula (.var .y) n)).substVar .y t₂ =
      .and (.atom (leAtom t₁ t₂)) (disjFormula t₂ n) := by
  simp only [LKSFormula.substVar, leAtom_subst, ht₁, Term.subst, singleSubst, ↓reduceIte,
    subst_disjFormula]

private theorem subst_invIs_body (n : ℕ) (t : niaLang.Term NiaVar) :
    (LKSFormula.ex .y (.and (.atom (leAtom (.var (.x 0)) (.var .y)))
      (.atom (eqAtom (fnTerm (.var .y)) (numTerm n))))).substVar (.x 0) t =
      .ex .y (.and (.atom (leAtom t (.var .y)))
        (.atom (eqAtom (fnTerm (.var .y)) (numTerm n)))) := by
  have hne : (NiaVar.y : NiaVar) ≠ .x 0 := by intro h; cases h
  simp only [LKSFormula.substVar, hne, ↓reduceIte, leAtom_subst, eqAtom_subst, fnTerm_subst,
    numTerm_subst, Term.subst, singleSubst]

private theorem subst_invIs_inner (n : ℕ) (t₁ t₂ : niaLang.Term NiaVar)
    (ht₁ : t₁.subst (singleSubst .y t₂) = t₁) :
    (LKSFormula.and (.atom (leAtom t₁ (.var .y)))
      (.atom (eqAtom (fnTerm (.var .y)) (numTerm n)))).substVar .y t₂ =
      .and (.atom (leAtom t₁ t₂)) (.atom (eqAtom (fnTerm t₂) (numTerm n))) := by
  simp only [LKSFormula.substVar, leAtom_subst, eqAtom_subst, fnTerm_subst, numTerm_subst, ht₁,
    Term.subst, singleSubst, ↓reduceIte]

private theorem subst_eqF_inner1 :
    (LKSFormula.ex (NiaVar.x 2) (.and (.atom (ltAtom (.var (NiaVar.x 1)) (.var (NiaVar.x 2))))
      (.atom (eqAtom (fnTerm (.var (NiaVar.x 1))) (fnTerm (.var (NiaVar.x 2))))))).substVar
      (NiaVar.x 1) (.var NiaVar.beta) =
      .ex (NiaVar.x 2) (.and (.atom (ltAtom (.var NiaVar.beta) (.var (NiaVar.x 2))))
        (.atom (eqAtom (fnTerm (.var NiaVar.beta)) (fnTerm (.var (NiaVar.x 2)))))) := by
  have hne : (NiaVar.x 2 : NiaVar) ≠ .x 1 := by intro h; cases h
  simp only [LKSFormula.substVar, hne, ↓reduceIte, ltAtom_subst, eqAtom_subst, fnTerm_subst,
    Term.subst, singleSubst]

private theorem subst_eqF_inner2 :
    (LKSFormula.and (.atom (ltAtom (.var NiaVar.beta) (.var (NiaVar.x 2))))
      (.atom (eqAtom (fnTerm (.var NiaVar.beta)) (fnTerm (.var (NiaVar.x 2)))))).substVar
      (NiaVar.x 2) (.var NiaVar.alpha) =
      .and (.atom (ltAtom (.var NiaVar.beta) (.var NiaVar.alpha)))
        (.atom (eqAtom (fnTerm (.var NiaVar.beta)) (fnTerm (.var NiaVar.alpha)))) := by
  have hne : (NiaVar.beta : NiaVar) ≠ .x 2 := by intro h; cases h
  simp only [LKSFormula.substVar, ltAtom_subst, eqAtom_subst, fnTerm_subst, Term.subst,
    singleSubst, hne, ↓reduceIte]

/-- Proof of `∀ x ⋁_{i=0}^{n} f(x) = i ⊢ I(n)` used in Figures 1 and 2 (`main.tex:316-354`). -/
def niaRangeToInv {Sym : Type*} (n : ℕ) :
    LKSProof Sym ⟨[rangeHypFormula n], [invIFormula n]⟩ :=
  let vα : niaLang.Term NiaVar := .var NiaVar.alpha
  let vy : niaLang.Term NiaVar := .var NiaVar.y
  let ax1 : LKSProof Sym ⟨[], [.atom (leAtom vα vα)]⟩ :=
    .axiomRule ⟨[], [.atom (leAtom vα vα)]⟩
  let ax2 : LKSProof Sym ⟨[disjFormula vα n], [disjFormula vα n]⟩ :=
    .axiomRule ⟨[disjFormula vα n], [disjFormula vα n]⟩
  let d1 : LKSProof Sym ⟨[disjFormula vα n],
      [.and (.atom (leAtom vα vα)) (disjFormula vα n)]⟩ :=
    .andR _ _ ax1 ax2
  let d2 : LKSProof Sym ⟨[disjFormula vα n],
      [.ex NiaVar.y (.and (.atom (leAtom vα vy)) (disjFormula vy n))]⟩ :=
    .exR NiaVar.y vα _ (d1.cast (by
      rw [subst_invI_inner n vα vα (by simp [vα, Term.subst, singleSubst])]))
  let d3 :=
    LKSProof.allL (NiaVar.x 0) vα (disjFormula (.var (NiaVar.x 0)) n) (d2.cast (by
      rw [subst_disjFormula]))
  .allR (NiaVar.x 0) NiaVar.alpha _
    (fun ψ hψ ↦ by
      simp only [List.append_nil, List.mem_singleton] at hψ
      subst hψ
      exact not_freeIn_rangeHypFormula n .alpha)
    (d3.cast (by rw [rangeHypFormula, subst_invI_body]))

/-- Proof of `I_s(i) ⊢ EQ_f` used in Figures 1, 3, and 4 (`main.tex:316-411`). -/
def niaIsToEq {Sym : Type*} (i : ℕ) :
    LKSProof Sym ⟨[invIsFormula i], [eqFFormula]⟩ :=
  let vα : niaLang.Term NiaVar := .var NiaVar.alpha
  let vβ : niaLang.Term NiaVar := .var NiaVar.beta
  let vy : niaLang.Term NiaVar := .var NiaVar.y
  let axLe : LKSProof Sym
      ⟨[.atom (leAtom (succTerm vβ) vα)], [.atom (ltAtom vβ vα)]⟩ :=
    .axiomRule _
  let axEq : LKSProof Sym
      ⟨[.atom (eqAtom (fnTerm vβ) (numTerm i)), .atom (eqAtom (fnTerm vα) (numTerm i))],
        [.atom (eqAtom (fnTerm vβ) (fnTerm vα))]⟩ :=
    .axiomRule _
  let axEqSwap : LKSProof Sym
      ⟨[.atom (eqAtom (fnTerm vα) (numTerm i)), .atom (eqAtom (fnTerm vβ) (numTerm i))],
        [.atom (eqAtom (fnTerm vβ) (fnTerm vα))]⟩ :=
    .swapLAt [] _ _ axEq
  let d1 : LKSProof Sym
      ⟨[.atom (leAtom (succTerm vβ) vα),
        .atom (eqAtom (fnTerm vα) (numTerm i)),
        .atom (eqAtom (fnTerm vβ) (numTerm i))],
        [.and (.atom (ltAtom vβ vα)) (.atom (eqAtom (fnTerm vβ) (fnTerm vα)))]⟩ :=
    .andR _ _ axLe axEqSwap
  let d4 : LKSProof Sym
      ⟨[.atom (leAtom (succTerm vβ) vα),
        .atom (eqAtom (fnTerm vα) (numTerm i)),
        .atom (eqAtom (fnTerm vβ) (numTerm i))], [eqFFormula]⟩ :=
    .exR (NiaVar.x 1) vβ _
      ((LKSProof.exR (NiaVar.x 2) vα _ (d1.cast (by rw [subst_eqF_inner2]))).cast
        (by rw [subst_eqF_inner1]))
  let d5 : LKSProof Sym
      ⟨[.and (.atom (leAtom (succTerm vβ) vα)) (.atom (eqAtom (fnTerm vα) (numTerm i))),
        .atom (eqAtom (fnTerm vβ) (numTerm i))], [eqFFormula]⟩ :=
    .andL _ _ d4
  let d6 : LKSProof Sym
      ⟨[.ex NiaVar.y (.and (.atom (leAtom (succTerm vβ) vy))
          (.atom (eqAtom (fnTerm vy) (numTerm i)))),
        .atom (eqAtom (fnTerm vβ) (numTerm i))], [eqFFormula]⟩ :=
    .exL NiaVar.y NiaVar.alpha _
      (fun ψ hψ ↦ by
        simp only [List.mem_append, List.mem_singleton] at hψ
        rcases hψ with rfl | rfl
        · simp [vβ, LKSFormula.FreeIn, AtomFreeIn]
        · exact not_freeIn_eqFFormula .alpha (by intro h; cases h) (by intro h; cases h))
      (d5.cast (by
        rw [subst_invIs_inner i (succTerm vβ) vα (by
          simp [vβ, succTerm_subst, Term.subst, singleSubst])]))
  let d7 : LKSProof Sym
      ⟨[invIsFormula i, .atom (eqAtom (fnTerm vβ) (numTerm i))], [eqFFormula]⟩ :=
    .allL (NiaVar.x 0) (succTerm vβ) _ (d6.cast (by rw [subst_invIs_body]))
  let d8 : LKSProof Sym
      ⟨[.atom (leAtom (numTerm 0) vβ),
        .atom (eqAtom (fnTerm vβ) (numTerm i)),
        invIsFormula i], [eqFFormula]⟩ :=
    .weakL _ (.swapLAt [] _ _ d7)
  let d9 : LKSProof Sym
      ⟨[.ex NiaVar.y (.and (.atom (leAtom (numTerm 0) vy))
          (.atom (eqAtom (fnTerm vy) (numTerm i)))),
        invIsFormula i], [eqFFormula]⟩ :=
    .exL NiaVar.y NiaVar.beta _
      (fun ψ hψ ↦ by
        simp only [List.mem_append, List.mem_singleton] at hψ
        rcases hψ with rfl | rfl
        · exact not_freeIn_invIsFormula i .beta
        · exact not_freeIn_eqFFormula .beta (by intro h; cases h) (by intro h; cases h))
      ((LKSProof.andL _ _ d8).cast (by
        rw [subst_invIs_inner i (numTerm 0) vβ (by simp)]))
  .contrL _ (.allL (NiaVar.x 0) (numTerm 0) _ (d9.cast (by rw [subst_invIs_body])))

/-- Proof of `I(n + 1) ⊢ I(n), I_s(n + 1)` forming the top part of Figure 4 (`main.tex:369-383`). -/
def niaSplitStep {Sym : Type*} (n : ℕ) :
    LKSProof Sym ⟨[invIFormula (n + 1)], [invIFormula n, invIsFormula (n + 1)]⟩ :=
  let vα : niaLang.Term NiaVar := .var NiaVar.alpha
  let vβ : niaLang.Term NiaVar := .var NiaVar.beta
  let vγ : niaLang.Term NiaVar := .var NiaVar.gamma
  let vy : niaLang.Term NiaVar := .var NiaVar.y
  let maxAB := maxTerm vα vβ
  let axA1 : LKSProof Sym
      ⟨[.atom (leAtom maxAB vγ)], [.atom (leAtom vα vγ)]⟩ :=
    .axiomRule _
  let axA2 : LKSProof Sym
      ⟨[disjFormula vγ n], [disjFormula vγ n]⟩ :=
    .axiomRule _
  let dA : LKSProof Sym
      ⟨[disjFormula vγ n, .atom (leAtom maxAB vγ)],
        [.ex NiaVar.y (.and (.atom (leAtom vα vy)) (disjFormula vy n))]⟩ :=
    .swapLAt [] _ _ (.exR NiaVar.y vγ _ ((LKSProof.andR _ _ axA1 axA2).cast (by
      rw [subst_invI_inner n vα vγ (by simp [vα, Term.subst, singleSubst])]
      simp)))
  let axB1 : LKSProof Sym
      ⟨[.atom (leAtom maxAB vγ)], [.atom (leAtom vβ vγ)]⟩ :=
    .axiomRule _
  let axB2 : LKSProof Sym
      ⟨[.atom (eqAtom (fnTerm vγ) (numTerm (n + 1)))],
        [.atom (eqAtom (fnTerm vγ) (numTerm (n + 1)))]⟩ :=
    .axiomRule _
  let dB : LKSProof Sym
      ⟨[.atom (eqAtom (fnTerm vγ) (numTerm (n + 1))), .atom (leAtom maxAB vγ)],
        [.ex NiaVar.y (.and (.atom (leAtom vβ vy))
          (.atom (eqAtom (fnTerm vy) (numTerm (n + 1)))))]⟩ :=
    .swapLAt [] _ _ (.exR NiaVar.y vγ _ ((LKSProof.andR _ _ axB1 axB2).cast (by
      rw [subst_invIs_inner (n + 1) vβ vγ (by simp [vβ, Term.subst, singleSubst])]
      simp)))
  let dOr : LKSProof Sym
      ⟨[.or (disjFormula vγ n) (.atom (eqAtom (fnTerm vγ) (numTerm (n + 1)))),
        .atom (leAtom maxAB vγ), .atom (leAtom maxAB vγ)],
        [.ex NiaVar.y (.and (.atom (leAtom vα vy)) (disjFormula vy n)),
          .ex NiaVar.y (.and (.atom (leAtom vβ vy))
            (.atom (eqAtom (fnTerm vy) (numTerm (n + 1)))))]⟩ :=
    .orL _ _ dA dB
  let dEps : LKSProof Sym
      ⟨[disjFormula vγ (n + 1), .atom (leAtom maxAB vγ), .atom (leAtom maxAB vγ)],
        [.ex NiaVar.y (.and (.atom (leAtom vα vy)) (disjFormula vy n)),
          .ex NiaVar.y (.and (.atom (leAtom vβ vy))
            (.atom (eqAtom (fnTerm vy) (numTerm (n + 1)))))]⟩ :=
    .epsL (FormulaEpsEq.symm (FormulaEpsEq.iterOr_succ n _)) dOr
  let dContr : LKSProof Sym
      ⟨[.atom (leAtom maxAB vγ), disjFormula vγ (n + 1)],
        [.ex NiaVar.y (.and (.atom (leAtom vα vy)) (disjFormula vy n)),
          .ex NiaVar.y (.and (.atom (leAtom vβ vy))
            (.atom (eqAtom (fnTerm vy) (numTerm (n + 1)))))]⟩ :=
    .contrL _ (.swapLAt [.atom (leAtom maxAB vγ)] _ _ (.swapLAt [] _ _ dEps))
  let dEx : LKSProof Sym
      ⟨[.ex NiaVar.y (.and (.atom (leAtom maxAB vy)) (disjFormula vy (n + 1)))],
        [.ex NiaVar.y (.and (.atom (leAtom vα vy)) (disjFormula vy n)),
          .ex NiaVar.y (.and (.atom (leAtom vβ vy))
            (.atom (eqAtom (fnTerm vy) (numTerm (n + 1)))))]⟩ :=
    .exL NiaVar.y NiaVar.gamma _
      (fun ψ hψ ↦ by
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl
        · exact not_freeIn_exI n .alpha .gamma (by intro h; cases h)
        · exact not_freeIn_exIs (n + 1) .beta .gamma (by intro h; cases h))
      ((LKSProof.andL _ _ dContr).cast (by
        rw [subst_invI_inner (n + 1) maxAB vγ (by
          simp [maxAB, vα, vβ, maxTerm_subst, Term.subst, singleSubst])]))
  let dAllL :=
    LKSProof.allL (NiaVar.x 0) maxAB _ (dEx.cast (by rw [subst_invI_body]))
  let dAllAlpha : LKSProof Sym
      ⟨[invIFormula (n + 1)],
        [invIFormula n,
          .ex NiaVar.y (.and (.atom (leAtom vβ vy))
            (.atom (eqAtom (fnTerm vy) (numTerm (n + 1)))))]⟩ :=
    .allR (NiaVar.x 0) NiaVar.alpha _
      (fun ψ hψ ↦ by
        simp only [List.mem_append, List.mem_singleton] at hψ
        rcases hψ with rfl | rfl
        · exact not_freeIn_invIFormula (n + 1) .alpha
        · exact not_freeIn_exIs (n + 1) .beta .alpha (by intro h; cases h))
      (dAllL.cast (by rw [invIFormula, subst_invI_body]))
  let dAllBeta : LKSProof Sym
      ⟨[invIFormula (n + 1)], [invIsFormula (n + 1), invIFormula n]⟩ :=
    .allR (NiaVar.x 0) NiaVar.beta _
      (fun ψ hψ ↦ by
        simp only [List.mem_append, List.mem_singleton] at hψ
        rcases hψ with rfl | rfl
        · exact not_freeIn_invIFormula (n + 1) .beta
        · exact not_freeIn_invIFormula n .beta)
      ((LKSProof.swapRAt [] _ _ dAllAlpha).cast (by rw [subst_invIs_body]; simp [vβ, vy]))
  .swapRAt [] _ _ dAllBeta

/-- Proof symbol index `0` represents `ω` and `1` represents `ψ` in the NiA proof schema. -/
abbrev niaOmegaSym : Fin 2 := ⟨0, by decide⟩

/-- Proof symbol index `1` represents `ψ` in the NiA proof schema. -/
abbrev niaPsiSym : Fin 2 := ⟨1, by decide⟩

/-- Proof of `I(0) ⊢ EQ_f` from `ψ(0)` via `ε_∨` (`main.tex:356-367`). -/
def niaPsiBase : LKSProof (Fin 2) ⟨[invIFormula 0], [eqFFormula]⟩ :=
  .epsL (FormulaEpsEq.symm (.all (NiaVar.x 0) (.ex NiaVar.y (.and (.refl _) (.iterOr_zero _)))))
    (niaIsToEq 0)

/-- Proof symbol `ψ(n + 1)` (Figure 4, `main.tex:369-411`). -/
def niaPsiStep (n : ℕ) : LKSProof (Fin 2) ⟨[invIFormula (n + 1)], [eqFFormula]⟩ :=
  let dSplit := niaSplitStep (Sym := Fin 2) n
  let dLink : LKSProof (Fin 2) ⟨[invIFormula n], [eqFFormula]⟩ :=
    .proofLink niaPsiSym n ⟨[invIFormula n], [eqFFormula]⟩
  let dCut1 : LKSProof (Fin 2) ⟨[invIFormula (n + 1)], [invIsFormula (n + 1), eqFFormula]⟩ :=
    .cut (invIFormula n) dSplit dLink
  let dCut2 : LKSProof (Fin 2) ⟨[invIFormula (n + 1)], [eqFFormula, eqFFormula]⟩ :=
    .cut (invIsFormula (n + 1)) dCut1 (niaIsToEq (n + 1))
  .contrR eqFFormula dCut2

/-- Proof symbol `ω(0)` (Figure 1, `main.tex:316-334`), linking to `ψ(0)` (matching Equation 2a,
`main.tex:421`). -/
def niaOmegaBase : LKSProof (Fin 2) ⟨[rangeHypFormula 0], [eqFFormula]⟩ :=
  .cut (invIFormula 0) (niaRangeToInv 0)
    (.proofLink niaPsiSym 0 ⟨[invIFormula 0], [eqFFormula]⟩)

/-- Proof symbol `ω(n + 1)` (Figure 2, `main.tex:337-354`). -/
def niaOmegaStep (n : ℕ) : LKSProof (Fin 2) ⟨[rangeHypFormula (n + 1)], [eqFFormula]⟩ :=
  .cut (invIFormula (n + 1)) (niaRangeToInv (n + 1))
    (.proofLink niaPsiSym (n + 1) ⟨[invIFormula (n + 1)], [eqFFormula]⟩)

private theorem allLinks_niaRangeToInv {Sym : Type*} (n : ℕ)
    (P : Sym → ℕ → LKSSequent NiaVar → Prop) : (niaRangeToInv (Sym := Sym) n).AllLinks P := by
  simp [niaRangeToInv, LKSProof.AllLinks]

private theorem allLinks_niaIsToEq {Sym : Type*} (i : ℕ)
    (P : Sym → ℕ → LKSSequent NiaVar → Prop) : (niaIsToEq (Sym := Sym) i).AllLinks P := by
  simp [niaIsToEq, LKSProof.AllLinks]

private theorem allLinks_niaSplitStep {Sym : Type*} (n : ℕ)
    (P : Sym → ℕ → LKSSequent NiaVar → Prop) : (niaSplitStep (Sym := Sym) n).AllLinks P := by
  simp [niaSplitStep, LKSProof.AllLinks]

/-- The complete NiA proof schema `⟨(ω(0), ω(n + 1)), (ψ(0), ψ(n + 1))⟩` of Section 4
(`main.tex:315-411`) as an instance of Definition `def.proofschema` (`main.tex:237-246`). -/
def niaProofSchema : ProofSchema NiaVar where
  numSyms := 2
  pairs β :=
    match β with
    | ⟨0, _⟩ =>
        { endSequent := fun n ↦ ⟨[rangeHypFormula n], [eqFFormula]⟩
          base := niaOmegaBase
          step := niaOmegaStep }
    | ⟨1, _⟩ =>
        { endSequent := fun n ↦ ⟨[invIFormula n], [eqFFormula]⟩
          base := niaPsiBase
          step := niaPsiStep }
  base_links β := by
    match β with
    | ⟨0, _⟩ =>
      exact ⟨allLinks_niaRangeToInv 0 _, ⟨by simp [niaPsiSym], rfl⟩⟩
    | ⟨1, _⟩ =>
      exact allLinks_niaIsToEq 0 _
  step_links β k := by
    match β with
    | ⟨0, _⟩ =>
      exact ⟨allLinks_niaRangeToInv (k + 1) _, ⟨Or.inr (by simp [niaPsiSym]), rfl⟩⟩
    | ⟨1, _⟩ =>
      exact ⟨⟨allLinks_niaSplitStep k _, ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩⟩, allLinks_niaIsToEq (k + 1) _⟩

/-! ### Characteristic Clause Set Schema Extraction (`seq:charclaset`, `main.tex:414-445`) -/

/-- The relevant configuration `Ω` on `I(n) ⊢ EQ_f`: antecedent `I(n)` marked `true` and
succedent `EQ_f` marked `false` (`main.tex:416`). -/
def niaPsiConfig : Config :=
  ⟨[true], [false]⟩

/-- Recursive evaluation of the clause-set symbol `cl^{ψ, Ω}(n)` (`main.tex:424, 430-431`). -/
def evalNiaPsi : ℕ → List (LKSSequent NiaVar)
  | 0 =>
      evalClauseTerm (fun _ _ _ ↦ []) (charTerm niaPsiBase niaPsiConfig)
  | n + 1 =>
      evalClauseTerm (fun _ _ m ↦ if m = n then evalNiaPsi n else [])
        (charTerm (niaPsiStep n) niaPsiConfig)

/-- Recursive evaluation of the extracted characteristic clause set `CL_{NiA}(n)`
(`main.tex:421, 427`). -/
def evalNiaCL : ℕ → List (LKSSequent NiaVar)
  | 0 =>
      evalClauseTerm (fun _ _ m ↦ evalNiaPsi m) (charTermRoot niaOmegaBase)
  | n + 1 =>
      evalClauseTerm (fun _ _ m ↦ evalNiaPsi m) (charTermRoot (niaOmegaStep n))

private def sumUpTo {α : Type*} [AddCommMonoid α] : ℕ → (ℕ → α) → α
  | 0, f => f 0
  | k + 1, f => sumUpTo k f + f (k + 1)

/-- Flatten atomic formulas and iterated disjunctions into a multiset of atomic literals
(matching clausal normalization of `⊢ ⋁_{i=0}^{n} f(α) = i` into `(C5)`, `main.tex:434-444`). -/
def flattenFormula : LKSFormula NiaVar → Multiset (AtomicFormula NiaVar)
  | .atom a => {a}
  | .or φ ψ => flattenFormula φ + flattenFormula ψ
  | .iterOr k P => sumUpTo k fun i ↦ flattenFormula (P i)
  | _ => 0

/-- Normalize an extracted `LKSSequent` into a `Clause NiaVar`. -/
def sequentToClause (s : LKSSequent NiaVar) : Clause NiaVar :=
  ⟨(s.ant.map flattenFormula).sum, (s.suc.map flattenFormula).sum⟩

/-- Tautology check on extracted clauses (`∃ a ∈ c.ant, a ∈ c.suc`; `main.tex:434`). -/
def isClauseTautology (c : Clause NiaVar) : Prop :=
  ∃ a, a ∈ c.ant ∧ a ∈ c.suc

/-- The tautology-free normalized characteristic clause set extracted from `niaProofSchema` at
parameter `n` (`main.tex:418-445`). -/
def niaCharClauseSet (n : ℕ) : Set (Clause NiaVar) :=
  {c | (∃ s ∈ evalNiaCL n, sequentToClause s = c) ∧ ¬ isClauseTautology c}

private theorem flatten_disjFormula (t : niaLang.Term NiaVar) (n : ℕ) :
    flattenFormula (disjFormula t n) =
      (Finset.univ : Finset (Fin (n + 1))).val.map fun i ↦ eqAtom (fnTerm t) (numTerm i.val) := by
  induction n with
  | zero =>
    simp [disjFormula, flattenFormula, sumUpTo, Finset.univ_unique]
  | succ k ih =>
    have hsplit :
        (Finset.univ : Finset (Fin (k + 2))).val =
          Fin.last (k + 1) ::ₘ (Finset.univ : Finset (Fin (k + 1))).val.map Fin.castSucc := by
      have hfin : (Finset.univ : Finset (Fin (k + 2))) =
          insert (Fin.last (k + 1))
            ((Finset.univ : Finset (Fin (k + 1))).map
              ⟨Fin.castSucc, Fin.castSucc_injective (k + 1)⟩) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk, true_and, true_iff]
        refine Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) x
      have hnotmem : Fin.last (k + 1) ∉
          (Finset.univ : Finset (Fin (k + 1))).map
            ⟨Fin.castSucc, Fin.castSucc_injective (k + 1)⟩ := by
        simp [Fin.castSucc_ne_last]
      rw [hfin, Finset.insert_val_of_notMem hnotmem]
      rfl
    have hstep : flattenFormula (disjFormula t (k + 1)) =
        flattenFormula (disjFormula t k) + {eqAtom (fnTerm t) (numTerm (k + 1))} := by
      rfl
    rw [hstep, ih, hsplit, Multiset.map_cons, Multiset.map_map]
    simp only [Function.comp_def, Fin.val_last, Fin.val_castSucc]
    rw [add_comm, Multiset.singleton_add]

private theorem evalNiaPsi_zero_eq :
    evalNiaPsi 0 =
      [⟨[.atom (leAtom (succTerm (.var .beta)) (.var .alpha)),
          .atom (eqAtom (fnTerm (.var .beta)) (numTerm 0)),
          .atom (eqAtom (fnTerm (.var .alpha)) (numTerm 0))], []⟩] := by
  simp [evalNiaPsi, niaPsiBase, niaPsiConfig, niaIsToEq, charTerm, evalClauseTerm,
    filterByMask, headTag, dupHead, swapAt, swapHead]

private theorem evalNiaPsi_succ_eq (n : ℕ) :
    evalNiaPsi (n + 1) =
      [⟨[.atom (leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma))],
          [.atom (leAtom (.var .alpha) (.var .gamma))]⟩,
        ⟨[disjFormula (.var .gamma) n], [disjFormula (.var .gamma) n]⟩,
        ⟨[.atom (leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma))],
          [.atom (leAtom (.var .beta) (.var .gamma))]⟩,
        ⟨[.atom (eqAtom (fnTerm (.var .gamma)) (numTerm (n + 1)))],
          [.atom (eqAtom (fnTerm (.var .gamma)) (numTerm (n + 1)))]⟩] ++
      evalNiaPsi n ++
      [⟨[.atom (leAtom (succTerm (.var .beta)) (.var .alpha)),
          .atom (eqAtom (fnTerm (.var .beta)) (numTerm (n + 1))),
          .atom (eqAtom (fnTerm (.var .alpha)) (numTerm (n + 1)))], []⟩] := by
  simp [evalNiaPsi, niaPsiStep, niaPsiConfig, niaSplitStep, niaIsToEq, charTerm, evalClauseTerm,
    filterByMask, headTag, dupHead, swapAt, swapHead]

private theorem evalNiaCL_zero_eq :
    evalNiaCL 0 =
      [⟨[], [.atom (leAtom (.var .alpha) (.var .alpha))]⟩,
        ⟨[], [disjFormula (.var .alpha) 0]⟩] ++ evalNiaPsi 0 := by
  simp [evalNiaCL, niaOmegaBase, niaRangeToInv, charTermRoot, Config.empty, charTerm,
    evalClauseTerm, filterByMask, headTag]

private theorem evalNiaCL_succ_eq (n : ℕ) :
    evalNiaCL (n + 1) =
      [⟨[], [.atom (leAtom (.var .alpha) (.var .alpha))]⟩,
        ⟨[], [disjFormula (.var .alpha) (n + 1)]⟩] ++ evalNiaPsi (n + 1) := by
  simp [evalNiaCL, niaOmegaStep, niaRangeToInv, charTermRoot, Config.empty, charTerm,
    evalClauseTerm, filterByMask, headTag]

private theorem sequentToClause_c4 (i : ℕ) :
    sequentToClause ⟨[.atom (leAtom (succTerm (.var .beta)) (.var .alpha)),
      .atom (eqAtom (fnTerm (.var .beta)) (numTerm i)),
      .atom (eqAtom (fnTerm (.var .alpha)) (numTerm i))], []⟩ = clauseC4 i := by
  rw [clauseC4_eq]
  simp only [sequentToClause, flattenFormula, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  change Clause.mk ((leAtom (succTerm (.var NiaVar.beta)) (.var NiaVar.alpha) ::ₘ 0) +
      ((eqAtom (fnTerm (.var NiaVar.beta)) (numTerm i) ::ₘ 0) +
        (eqAtom (fnTerm (.var NiaVar.alpha)) (numTerm i) ::ₘ 0))) 0 = _
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, zero_add]
  congr 1
  change leAtom (succTerm (.var NiaVar.beta)) (.var NiaVar.alpha) ::ₘ
      eqAtom (fnTerm (.var NiaVar.beta)) (numTerm i) ::ₘ
      eqAtom (fnTerm (.var NiaVar.alpha)) (numTerm i) ::ₘ 0 =
    eqAtom (fnTerm (.var NiaVar.beta)) (numTerm i) ::ₘ
      eqAtom (fnTerm (.var NiaVar.alpha)) (numTerm i) ::ₘ
      leAtom (succTerm (.var NiaVar.beta)) (.var NiaVar.alpha) ::ₘ 0
  rw [Multiset.cons_swap (leAtom _ _), Multiset.cons_swap (leAtom _ _)]

private theorem sequentToClause_c5 (n : ℕ) :
    sequentToClause ⟨[], [disjFormula (.var .alpha) n]⟩ = clauseC5 n := by
  rw [clauseC5_eq]
  simp [sequentToClause, flatten_disjFormula]

private theorem flattenFormula_atom (a : AtomicFormula NiaVar) :
    flattenFormula (.atom a) = {a} := by rfl

private theorem sequentToClause_c1 :
    sequentToClause ⟨[], [.atom (leAtom (.var .alpha) (.var .alpha))]⟩ = clauseC1 := by
  rw [clauseC1_eq]
  simp [sequentToClause, flattenFormula_atom]

private theorem sequentToClause_c2 :
    sequentToClause
      ⟨[.atom (leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma))],
        [.atom (leAtom (.var .alpha) (.var .gamma))]⟩ = clauseC2 := by
  rw [clauseC2_eq]
  simp [sequentToClause, flattenFormula_atom]

private theorem sequentToClause_c3 :
    sequentToClause
      ⟨[.atom (leAtom (maxTerm (.var .alpha) (.var .beta)) (.var .gamma))],
        [.atom (leAtom (.var .beta) (.var .gamma))]⟩ = clauseC3 := by
  rw [clauseC3_eq]
  simp [sequentToClause, flattenFormula_atom]

private theorem not_isClauseTautology_C1 : ¬ isClauseTautology clauseC1 := by
  rw [clauseC1_eq]
  rintro ⟨a, ha, _⟩
  simp at ha

private theorem not_isClauseTautology_C2 : ¬ isClauseTautology clauseC2 := by
  rw [clauseC2_eq]
  rintro ⟨a, ha, hs⟩
  simp only [Multiset.mem_singleton] at ha hs
  subst ha
  have h := congrArg AtomicFormula.lhs hs
  simp only [leAtom_lhs] at h
  exact maxTerm_ne_var (.var NiaVar.alpha) (.var NiaVar.beta) NiaVar.alpha h

private theorem not_isClauseTautology_C3 : ¬ isClauseTautology clauseC3 := by
  rw [clauseC3_eq]
  rintro ⟨a, ha, hs⟩
  simp only [Multiset.mem_singleton] at ha hs
  subst ha
  have h := congrArg AtomicFormula.lhs hs
  simp only [leAtom_lhs] at h
  exact maxTerm_ne_var (.var NiaVar.alpha) (.var NiaVar.beta) NiaVar.beta h

private theorem not_isClauseTautology_C4 (i : ℕ) : ¬ isClauseTautology (clauseC4 i) := by
  rw [clauseC4_eq]
  rintro ⟨a, _, hs⟩
  simp at hs

private theorem not_isClauseTautology_C5 (n : ℕ) : ¬ isClauseTautology (clauseC5 n) := by
  rw [clauseC5_eq]
  rintro ⟨a, ha, _⟩
  simp at ha

private theorem isClauseTautology_disj (n : ℕ) :
    isClauseTautology (sequentToClause ⟨[disjFormula (.var .gamma) n],
      [disjFormula (.var .gamma) n]⟩) := by
  refine ⟨eqAtom (fnTerm (.var .gamma)) (numTerm 0), ?_, ?_⟩ <;>
  · simp only [sequentToClause, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, flatten_disjFormula, Multiset.mem_map]
    exact ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

private theorem isClauseTautology_eqAtom (i : ℕ) :
    isClauseTautology (sequentToClause
      ⟨[.atom (eqAtom (fnTerm (.var .gamma)) (numTerm i))],
        [.atom (eqAtom (fnTerm (.var .gamma)) (numTerm i))]⟩) := by
  exact ⟨eqAtom (fnTerm (.var .gamma)) (numTerm i), by simp [sequentToClause, flattenFormula_atom],
    by simp [sequentToClause, flattenFormula_atom]⟩

private theorem mem_evalNiaPsi_iff (n : ℕ) (c : Clause NiaVar) :
    ((∃ s ∈ evalNiaPsi n, sequentToClause s = c) ∧ ¬ isClauseTautology c) ↔
      (n ≥ 1 ∧ (c = clauseC2 ∨ c = clauseC3)) ∨ ∃ i ≤ n, c = clauseC4 i := by
  induction n with
  | zero =>
    rw [evalNiaPsi_zero_eq]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, _⟩
      simp only [List.mem_singleton] at hs
      subst hs
      rw [sequentToClause_c4]
      exact Or.inr ⟨0, le_refl 0, rfl⟩
    · rintro (⟨hge, _⟩ | ⟨i, hi, rfl⟩)
      · omega
      · have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨⟨_, List.mem_singleton_self _, sequentToClause_c4 0⟩, not_isClauseTautology_C4 0⟩
  | succ k ih =>
    rw [evalNiaPsi_succ_eq]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hnt⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ((rfl | rfl | rfl | rfl) | hrec) | rfl
      · exact Or.inl ⟨by omega, Or.inl sequentToClause_c2⟩
      · exact False.elim (hnt (isClauseTautology_disj k))
      · exact Or.inl ⟨by omega, Or.inr sequentToClause_c3⟩
      · exact False.elim (hnt (isClauseTautology_eqAtom (k + 1)))
      · rcases (ih.mp ⟨⟨s, hrec, rfl⟩, hnt⟩) with ⟨_, h23⟩ | ⟨i, hi, hc⟩
        · exact Or.inl ⟨by omega, h23⟩
        · exact Or.inr ⟨i, by omega, hc⟩
      · exact Or.inr ⟨k + 1, le_refl _, sequentToClause_c4 (k + 1)⟩
    · rintro (⟨_, rfl | rfl⟩ | ⟨i, hi, rfl⟩)
      · refine ⟨⟨_, ?_, sequentToClause_c2⟩, not_isClauseTautology_C2⟩
        simp
      · refine ⟨⟨_, ?_, sequentToClause_c3⟩, not_isClauseTautology_C3⟩
        simp
      · by_cases hik : i ≤ k
        · obtain ⟨⟨s, hs, hsc⟩, hnt⟩ := ih.mpr (Or.inr ⟨i, hik, rfl⟩)
          refine ⟨⟨s, ?_, hsc⟩, hnt⟩
          simp [hs]
        · have heq : i = k + 1 := by omega
          subst heq
          refine ⟨⟨_, ?_, sequentToClause_c4 (k + 1)⟩, not_isClauseTautology_C4 (k + 1)⟩
          simp

/-- Extraction Theorem at `n = 0` (`main.tex:420-425`): evaluating `CL_{NiA}(0)` yields
`{C1, C4_0, C5(0)}`. -/
theorem niaCharClauseSet_zero_eq :
    niaCharClauseSet 0 = {clauseC1, clauseC4 0, clauseC5 0} := by
  ext c
  simp only [niaCharClauseSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [evalNiaCL_zero_eq]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnt⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl) | hpsi
    · exact Or.inl sequentToClause_c1
    · exact Or.inr (Or.inr (sequentToClause_c5 0))
    · rcases (mem_evalNiaPsi_iff 0 _).mp ⟨⟨s, hpsi, rfl⟩, hnt⟩ with ⟨hge, _⟩ | ⟨i, hi, hc⟩
      · omega
      · have hi0 : i = 0 := by omega
        subst hi0
        exact Or.inr (Or.inl hc)
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨_, by simp, sequentToClause_c1⟩, not_isClauseTautology_C1⟩
    · obtain ⟨⟨s, hs, hsc⟩, hnt⟩ := (mem_evalNiaPsi_iff 0 (clauseC4 0)).mpr
        (Or.inr ⟨0, le_refl 0, rfl⟩)
      exact ⟨⟨s, by simp [hs], hsc⟩, hnt⟩
    · exact ⟨⟨_, by simp, sequentToClause_c5 0⟩, not_isClauseTautology_C5 0⟩

/-- Main Extraction Theorem (Section 5, `main.tex:418-445`): for every `n ≥ 1`, tautology-free
evaluation of the characteristic clause set schema `CL_{NiA}(n)` extracted from `niaProofSchema`
equals `clauseSetC n`. -/
theorem niaCharClauseSet_eq_clauseSetC (n : ℕ) (hn : 1 ≤ n) :
    niaCharClauseSet n = clauseSetC n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  ext c
  rw [mem_clauseSetC_iff]
  simp only [niaCharClauseSet, Set.mem_ofPred_eq]
  rw [evalNiaCL_succ_eq]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnt⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl) | hpsi
    · exact Or.inl sequentToClause_c1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (sequentToClause_c5 (m + 1)))))
    · rcases (mem_evalNiaPsi_iff (m + 1) _).mp ⟨⟨s, hpsi, rfl⟩, hnt⟩ with
        ⟨_, h2 | h3⟩ | ⟨i, hi, h4⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, h4⟩)))
  · rintro (rfl | rfl | rfl | ⟨i, hi, rfl⟩ | rfl)
    · exact ⟨⟨_, by simp, sequentToClause_c1⟩, not_isClauseTautology_C1⟩
    · obtain ⟨⟨s, hs, hsc⟩, hnt⟩ :=
        (mem_evalNiaPsi_iff (m + 1) clauseC2).mpr (Or.inl ⟨by omega, Or.inl rfl⟩)
      exact ⟨⟨s, by simp [hs], hsc⟩, hnt⟩
    · obtain ⟨⟨s, hs, hsc⟩, hnt⟩ :=
        (mem_evalNiaPsi_iff (m + 1) clauseC3).mpr (Or.inl ⟨by omega, Or.inr rfl⟩)
      exact ⟨⟨s, by simp [hs], hsc⟩, hnt⟩
    · obtain ⟨⟨s, hs, hsc⟩, hnt⟩ :=
        (mem_evalNiaPsi_iff (m + 1) (clauseC4 i)).mpr (Or.inr ⟨i, hi, rfl⟩)
      exact ⟨⟨s, by simp [hs], hsc⟩, hnt⟩
    · exact ⟨⟨_, by simp, sequentToClause_c5 (m + 1)⟩, not_isClauseTautology_C5 (m + 1)⟩

end Papers.arxiv_1503_08551
