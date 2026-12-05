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

public import Mathlib.Data.Multiset.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import TauCeti.ModelTheory.Term.Substitution

/-!
# First-Order NiA Language, Iterated Max Terms, and Clauses

This module defines the first-order signature `niaLang` on Mathlib's `FirstOrder.Language` used
throughout Cerna and Leitsch (`arXiv:1503.08551v1`), together with the primitive recursive iterated
maximum term `m(k, x̄, t)` (Definition `def:maxterm`, `main.tex:503-508`), its equational theory
`TermEpsEq`, atomic formulas, sequent-style clauses, and first-order semantics.

## Main definitions

* `Papers.arxiv_1503_08551.NiaFunc`, `Papers.arxiv_1503_08551.NiaRel`,
  `Papers.arxiv_1503_08551.niaLang`: the first-order language of the NiA proof schema and
  characteristic clause set.
* `Papers.arxiv_1503_08551.NiaVar`: variable symbols `α, β, γ, δ, y, z, x_k`.
* `Papers.arxiv_1503_08551.iterMaxTerm`: the primitive recursive term `m(k, x̄, t)` of
  Definition `def:maxterm` (`main.tex:503-508`).
* `Papers.arxiv_1503_08551.TermEpsEq`: the equational rewrite theory `ε_m` for `iterMaxTerm`.
* `Papers.arxiv_1503_08551.AtomicFormula`, `Papers.arxiv_1503_08551.Clause`: atomic formulas
  and multiset clauses with substitution and `FirstOrder.Language.Structure` validity.
-/

public section

namespace Papers.arxiv_1503_08551

open FirstOrder FirstOrder.Language

/-- Function symbols of the first-order NiA language: numerals `0, 1, ...`, successor `s`,
unary function `f`, binary `max`, and `(k + 1)`-ary defined iterated-maximum symbols `m(k, ·)`. -/
inductive NiaFunc : ℕ → Type
  /-- Numeral constant symbol `i`. -/
  | numeral : ℕ → NiaFunc 0
  /-- Unary successor symbol `s`. -/
  | succ : NiaFunc 1
  /-- Unary function symbol `f`. -/
  | fn : NiaFunc 1
  /-- Binary maximum symbol `max`. -/
  | maxFn : NiaFunc 2
  /-- Defined `(k + 1)`-ary iterated maximum symbol `m(k, x₁, ..., x_k, t)`. -/
  | iterMax : (k : ℕ) → NiaFunc (k + 1)

instance instDecidableEqNiaFunc {k : ℕ} : DecidableEq (NiaFunc k)
  | .numeral i, .numeral j =>
      decidable_of_iff (i = j) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .succ, .succ => isTrue rfl
  | .succ, .fn => isFalse (fun h ↦ by cases h)
  | .succ, .iterMax 0 => isFalse (fun h ↦ by cases h)
  | .fn, .succ => isFalse (fun h ↦ by cases h)
  | .fn, .fn => isTrue rfl
  | .fn, .iterMax 0 => isFalse (fun h ↦ by cases h)
  | .maxFn, .maxFn => isTrue rfl
  | .maxFn, .iterMax 1 => isFalse (fun h ↦ by cases h)
  | .iterMax 0, .succ => isFalse (fun h ↦ by cases h)
  | .iterMax 0, .fn => isFalse (fun h ↦ by cases h)
  | .iterMax 1, .maxFn => isFalse (fun h ↦ by cases h)
  | .iterMax _, .iterMax _ => isTrue rfl

/-- Binary predicate symbols of the first-order NiA language: `≤`, `<`, and `=`. -/
inductive NiaRel : ℕ → Type
  /-- Order predicate `≤`. -/
  | le : NiaRel 2
  /-- Strict order predicate `<`. -/
  | lt : NiaRel 2
  /-- Equality predicate `=`. -/
  | eq : NiaRel 2

instance instDecidableEqNiaRel {k : ℕ} : DecidableEq (NiaRel k)
  | .le, .le => isTrue rfl
  | .le, .lt => isFalse (fun h ↦ by cases h)
  | .le, .eq => isFalse (fun h ↦ by cases h)
  | .lt, .le => isFalse (fun h ↦ by cases h)
  | .lt, .lt => isTrue rfl
  | .lt, .eq => isFalse (fun h ↦ by cases h)
  | .eq, .le => isFalse (fun h ↦ by cases h)
  | .eq, .lt => isFalse (fun h ↦ by cases h)
  | .eq, .eq => isTrue rfl

/-- The first-order language of the NiA proof schema and characteristic clause set. -/
abbrev niaLang : FirstOrder.Language.{0, 0} where
  Functions := NiaFunc
  Relations := NiaRel

/-- Standard and schematic variable symbols occurring in the NiA calculus and refutation. -/
inductive NiaVar : Type
  /-- Variable `α`. -/
  | alpha
  /-- Variable `β`. -/
  | beta
  /-- Variable `γ`. -/
  | gamma
  /-- Variable `δ`. -/
  | delta
  /-- Variable `y`. -/
  | y
  /-- Variable `z`. -/
  | z
  /-- Schematic individual variable `x_k`. -/
  | x (k : ℕ)
  deriving DecidableEq

/-- Numeral constant term `i`. -/
def numTerm {V : Type*} (i : ℕ) : niaLang.Term V :=
  .func (.numeral i) ![]

/-- Successor term `s(t)`. -/
def succTerm {V : Type*} (t : niaLang.Term V) : niaLang.Term V :=
  .func .succ ![t]

/-- Function application term `f(t)`. -/
def fnTerm {V : Type*} (t : niaLang.Term V) : niaLang.Term V :=
  .func .fn ![t]

/-- Binary maximum term `max(t₁, t₂)`. -/
def maxTerm {V : Type*} (t₁ t₂ : niaLang.Term V) : niaLang.Term V :=
  .func .maxFn ![t₁, t₂]

/-- The schematic iterated-maximum term `m(k, x̄, t)` of Definition `def:maxterm`
(`main.tex:503-508`), applied to schematic entries `xs 1, ..., xs k` and base term `t`. -/
def iterMaxTerm {V : Type*} (k : ℕ) (xs : ℕ → niaLang.Term V) (t : niaLang.Term V) :
    niaLang.Term V :=
  .func (.iterMax k) (Fin.snoc (fun i : Fin k ↦ xs (i.val + 1)) t)

/-- Standard schematic variable family `x̄ : k ↦ x_k`. -/
abbrev xVar (k : ℕ) : niaLang.Term NiaVar :=
  .var (.x k)

@[simp]
theorem xVar_subst {W : Type*} (σ : NiaVar → niaLang.Term W) (k : ℕ) :
    (xVar k).subst σ = σ (.x k) := by
  rfl

theorem iterMaxTerm_ne_xVar (k : ℕ) (xs : ℕ → niaLang.Term NiaVar)
    (t : niaLang.Term NiaVar) (i : ℕ) :
    iterMaxTerm k xs t ≠ xVar i := by
  simp [iterMaxTerm, xVar]

theorem iterMaxTerm_zero_congr {V : Type*} (xs₁ xs₂ : ℕ → niaLang.Term V) (t : niaLang.Term V) :
    iterMaxTerm 0 xs₁ t = iterMaxTerm 0 xs₂ t := by
  simp only [iterMaxTerm]
  congr 1

private def termDepth {V : Type*} : niaLang.Term V → ℕ
  | .var _ => 0
  | .func _ ts => 1 + Finset.univ.sup (fun i ↦ termDepth (ts i))

theorem iterMaxTerm_zero_succ_ne {V : Type*} (xs : ℕ → niaLang.Term V) (t : niaLang.Term V) :
    iterMaxTerm 0 xs (succTerm t) ≠ t := by
  intro h
  have h1 : termDepth t < termDepth (succTerm t) := by
    have hle : termDepth (![t] (0 : Fin 1)) ≤
        Finset.univ.sup (fun i : Fin 1 ↦ termDepth (![t] i)) :=
      Finset.le_sup (f := fun i : Fin 1 ↦ termDepth (![t] i)) (Finset.mem_univ (0 : Fin 1))
    simp only [Matrix.cons_val_zero] at hle
    change termDepth t < 1 + Finset.univ.sup (fun i : Fin 1 ↦ termDepth (![t] i))
    omega
  have h2 : termDepth (succTerm t) < termDepth (iterMaxTerm 0 xs (succTerm t)) := by
    let g : Fin 1 → niaLang.Term V :=
      Fin.snoc (α := fun _ ↦ niaLang.Term V) (fun i : Fin 0 ↦ xs (i.val + 1)) (succTerm t)
    have hle : termDepth (g (Fin.last 0)) ≤
        Finset.univ.sup (fun i : Fin 1 ↦ termDepth (g i)) :=
      Finset.le_sup (f := fun i : Fin 1 ↦ termDepth (g i)) (Finset.mem_univ (Fin.last 0))
    have hlast : g (Fin.last 0) = succTerm t := Fin.snoc_last _ _
    rw [hlast] at hle
    change termDepth (succTerm t) < 1 + Finset.univ.sup (fun i : Fin 1 ↦ termDepth (g i))
    omega
  rw [h] at h2
  omega

@[simp]
theorem numTerm_subst {V W : Type*} (σ : V → niaLang.Term W) (i : ℕ) :
    (numTerm i).subst σ = numTerm i := by
  simp only [numTerm, Term.subst]
  congr 1
  funext j
  exact Fin.elim0 j

@[simp]
theorem succTerm_subst {V W : Type*} (σ : V → niaLang.Term W) (t : niaLang.Term V) :
    (succTerm t).subst σ = succTerm (t.subst σ) := by
  simp only [succTerm, Term.subst]
  congr 1
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ => rfl

@[simp]
theorem fnTerm_subst {V W : Type*} (σ : V → niaLang.Term W) (t : niaLang.Term V) :
    (fnTerm t).subst σ = fnTerm (t.subst σ) := by
  simp only [fnTerm, Term.subst]
  congr 1
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ => rfl

@[simp]
theorem maxTerm_subst {V W : Type*} (σ : V → niaLang.Term W) (t₁ t₂ : niaLang.Term V) :
    (maxTerm t₁ t₂).subst σ = maxTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [maxTerm, Term.subst]
  congr 1
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl

@[simp]
theorem iterMaxTerm_subst {V W : Type*} (σ : V → niaLang.Term W) (k : ℕ)
    (xs : ℕ → niaLang.Term V) (t : niaLang.Term V) :
    (iterMaxTerm k xs t).subst σ = iterMaxTerm k (fun i ↦ (xs i).subst σ) (t.subst σ) := by
  simp only [iterMaxTerm, Term.subst]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

theorem iterMaxTerm_ne_var {V : Type*} (k : ℕ) (xs : ℕ → niaLang.Term V)
    (t : niaLang.Term V) (v : V) :
    iterMaxTerm k xs t ≠ .var v := by
  simp [iterMaxTerm]

theorem succTerm_ne_var {V : Type*} (t : niaLang.Term V) (v : V) :
    succTerm t ≠ .var v := by
  simp [succTerm]

theorem maxTerm_ne_var {V : Type*} (t₁ t₂ : niaLang.Term V) (v : V) :
    maxTerm t₁ t₂ ≠ .var v := by
  simp [maxTerm]

theorem fnTerm_inj {V : Type*} {t₁ t₂ : niaLang.Term V} (h : fnTerm t₁ = fnTerm t₂) :
    t₁ = t₂ := by
  unfold fnTerm at h
  have hts : (![t₁] : Fin 1 → niaLang.Term V) = ![t₂] := by
    injection h with _ _ hfun
  simpa using congr_fun hts 0

theorem numTerm_inj {V : Type*} {i j : ℕ} (h : (numTerm i : niaLang.Term V) = numTerm j) :
    i = j := by
  unfold numTerm at h
  injection h with _ hfn _
  cases hfn
  rfl

/-- Primitive recursive step arguments for rewriting `m(k + 1, x₁, ..., x_{k+1}, t)` into
`m(k, x₁, ..., x_k, max(s(x_{k+1}), t))` (Definition `def:maxterm`, `main.tex:506`). -/
def iterMaxStepArgs {V : Type*} {k : ℕ} (ts : Fin (k + 2) → niaLang.Term V) :
    Fin (k + 1) → niaLang.Term V :=
  Fin.snoc (fun i : Fin k ↦ ts i.castSucc.castSucc)
    (maxTerm (succTerm (ts ⟨k, by omega⟩)) (ts (Fin.last (k + 1))))

/-- The equational theory `ε_m` for the defined iterated-maximum symbol `m(k, x̄, t)`
(Definition `def:maxterm`, `main.tex:503-508`). -/
inductive TermEpsEq {V : Type*} : niaLang.Term V → niaLang.Term V → Prop
  /-- Reflexivity of equational equivalence. -/
  | refl (t : niaLang.Term V) : TermEpsEq t t
  /-- Symmetry of equational equivalence. -/
  | symm {t₁ t₂ : niaLang.Term V} : TermEpsEq t₁ t₂ → TermEpsEq t₂ t₁
  /-- Transitivity of equational equivalence. -/
  | trans {t₁ t₂ t₃ : niaLang.Term V} : TermEpsEq t₁ t₂ → TermEpsEq t₂ t₃ → TermEpsEq t₁ t₃
  /-- Congruence under function application. -/
  | congr_func {l : ℕ} (f : NiaFunc l) {ts₁ ts₂ : Fin l → niaLang.Term V} :
      (∀ i, TermEpsEq (ts₁ i) (ts₂ i)) → TermEpsEq (.func f ts₁) (.func f ts₂)
  /-- Base rule `m(0, t) = t`. -/
  | iterMax_zero (ts : Fin 1 → niaLang.Term V) :
      TermEpsEq (.func (.iterMax 0) ts) (ts 0)
  /-- Recursive rule `m(k + 1, x₁, ..., x_{k+1}, t) = m(k, x₁, ..., x_k, max(s(x_{k+1}), t))`. -/
  | iterMax_succ (k : ℕ) (ts : Fin (k + 2) → niaLang.Term V) :
      TermEpsEq (.func (.iterMax (k + 1)) ts) (.func (.iterMax k) (iterMaxStepArgs ts))

/-- Base equation `m(0, x̄, t) =_{ε} t` for `iterMaxTerm`. -/
theorem termEpsEq_iterMax_zero {V : Type*} (xs : ℕ → niaLang.Term V) (t : niaLang.Term V) :
    TermEpsEq (iterMaxTerm 0 xs t) t := by
  have h := TermEpsEq.iterMax_zero (Fin.snoc (fun i : Fin 0 ↦ xs (i.val + 1)) t)
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, Fin.snoc_last] at h
  exact h

/-- Recursive equation `m(k + 1, x̄, t) =_{ε} m(k, x̄, max(s(x_{k+1}), t))` for `iterMaxTerm`. -/
theorem termEpsEq_iterMax_succ {V : Type*} (k : ℕ) (xs : ℕ → niaLang.Term V)
    (t : niaLang.Term V) :
    TermEpsEq (iterMaxTerm (k + 1) xs t)
      (iterMaxTerm k xs (maxTerm (succTerm (xs (k + 1))) t)) := by
  have h := TermEpsEq.iterMax_succ k (Fin.snoc (fun i : Fin (k + 1) ↦ xs (i.val + 1)) t)
  have harg :
      iterMaxStepArgs (Fin.snoc (fun i : Fin (k + 1) ↦ xs (i.val + 1)) t) =
        Fin.snoc (fun i : Fin k ↦ xs (i.val + 1)) (maxTerm (succTerm (xs (k + 1))) t) := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [iterMaxStepArgs, Fin.snoc_last]
      have hk : (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := rfl
      rw [hk, Fin.snoc_castSucc]
      rfl
    · simp only [iterMaxStepArgs, Fin.snoc_castSucc, Fin.val_castSucc]
  simpa only [iterMaxTerm, harg] using h

/-- Congruence of `TermEpsEq` under `fnTerm`. -/
theorem TermEpsEq.congr_fn {V : Type*} {t₁ t₂ : niaLang.Term V} (h : TermEpsEq t₁ t₂) :
    TermEpsEq (fnTerm t₁) (fnTerm t₂) := by
  refine TermEpsEq.congr_func .fn fun ⟨j, hj⟩ ↦ ?_
  match j, hj with
  | 0, _ => exact h

/-- Substitutions preserve equational equivalence `TermEpsEq`. -/
theorem TermEpsEq.subst {V W : Type*} {t₁ t₂ : niaLang.Term V} (σ : V → niaLang.Term W)
    (h : TermEpsEq t₁ t₂) : TermEpsEq (t₁.subst σ) (t₂.subst σ) := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr_func f _ ih => exact .congr_func f ih
  | iterMax_zero ts => exact .iterMax_zero (fun i ↦ (ts i).subst σ)
  | iterMax_succ k ts =>
    have hstep := TermEpsEq.iterMax_succ k (fun i ↦ (ts i).subst σ)
    have harg :
        iterMaxStepArgs (fun i ↦ (ts i).subst σ) = fun i ↦ (iterMaxStepArgs ts i).subst σ := by
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [iterMaxStepArgs]
      · simp [iterMaxStepArgs]
    simpa only [Term.subst, harg] using hstep

/-- A `niaLang`-structure respects the equational theory `ε_m` if `iterMax` satisfies the
primitive recursive equations of Definition `def:maxterm`. -/
class IsEpsMaxStructure (M : Type*) [niaLang.Structure M] : Prop where
  /-- Base equation for `iterMax 0`. -/
  iterMax_zero (v : Fin 1 → M) :
    Structure.funMap (L := niaLang) (.iterMax 0) v = v 0
  /-- Recursive equation for `iterMax (k + 1)`. -/
  iterMax_succ (k : ℕ) (v : Fin (k + 2) → M) :
    Structure.funMap (L := niaLang) (.iterMax (k + 1)) v =
      Structure.funMap (L := niaLang) (.iterMax k)
        (Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc)
          (Structure.funMap (L := niaLang) .maxFn
            ![Structure.funMap (L := niaLang) .succ ![v ⟨k, by omega⟩], v (Fin.last (k + 1))]))

/-- Equationally equivalent terms have equal denotations in every `ε_m`-structure. -/
theorem TermEpsEq.realize_eq {V : Type*} (M : Type*) [niaLang.Structure M] [IsEpsMaxStructure M]
    (v : V → M) {t₁ t₂ : niaLang.Term V} (h : TermEpsEq t₁ t₂) :
    t₁.realize v = t₂.realize v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr_func f _ ih =>
    simp only [Term.realize]
    congr 1
    funext i
    exact ih i
  | iterMax_zero ts =>
    simp only [Term.realize]
    exact IsEpsMaxStructure.iterMax_zero (fun i ↦ (ts i).realize v)
  | iterMax_succ k ts =>
    simp only [Term.realize]
    rw [IsEpsMaxStructure.iterMax_succ]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [iterMaxStepArgs, Fin.snoc_last, maxTerm, succTerm, Term.realize]
      congr 1
      funext ⟨r, hr⟩
      match r, hr with
      | 0, _ =>
        change Structure.funMap (L := niaLang) .succ ![Term.realize v (ts ⟨k, by omega⟩)] =
          Term.realize v (succTerm (ts ⟨k, by omega⟩))
        simp only [succTerm, Term.realize]
        congr 1
        funext ⟨q, hq⟩
        match q, hq with
        | 0, _ => rfl
      | 1, _ => rfl
    · simp [iterMaxStepArgs, Fin.snoc_castSucc]

/-- An atomic formula `r(lhs, rhs)` in the first-order language `niaLang`. -/
@[ext]
structure AtomicFormula (V : Type*) where
  /-- The binary predicate symbol (`≤`, `<`, or `=`). -/
  rel : NiaRel 2
  /-- The left-hand argument term. -/
  lhs : niaLang.Term V
  /-- The right-hand argument term. -/
  rhs : niaLang.Term V

instance instDecidableEqAtomicFormula {V : Type*} [DecidableEq V] :
    DecidableEq (AtomicFormula V)
  | ⟨r₁, l₁, s₁⟩, ⟨r₂, l₂, s₂⟩ =>
      decidable_of_iff (r₁ = r₂ ∧ l₁ = l₂ ∧ s₁ = s₂)
        ⟨fun ⟨hr, hl, hs⟩ ↦ by subst hr hl hs; rfl,
          fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩⟩

/-- The atomic formula `t₁ ≤ t₂`. -/
def leAtom {V : Type*} (t₁ t₂ : niaLang.Term V) : AtomicFormula V :=
  ⟨.le, t₁, t₂⟩

/-- The atomic formula `t₁ < t₂`. -/
def ltAtom {V : Type*} (t₁ t₂ : niaLang.Term V) : AtomicFormula V :=
  ⟨.lt, t₁, t₂⟩

/-- The atomic formula `t₁ = t₂`. -/
def eqAtom {V : Type*} (t₁ t₂ : niaLang.Term V) : AtomicFormula V :=
  ⟨.eq, t₁, t₂⟩

@[simp]
theorem leAtom_rel {V : Type*} (t₁ t₂ : niaLang.Term V) : (leAtom t₁ t₂).rel = .le := by rfl

@[simp]
theorem leAtom_lhs {V : Type*} (t₁ t₂ : niaLang.Term V) : (leAtom t₁ t₂).lhs = t₁ := by rfl

@[simp]
theorem leAtom_rhs {V : Type*} (t₁ t₂ : niaLang.Term V) : (leAtom t₁ t₂).rhs = t₂ := by rfl

@[simp]
theorem ltAtom_rel {V : Type*} (t₁ t₂ : niaLang.Term V) : (ltAtom t₁ t₂).rel = .lt := by rfl

@[simp]
theorem ltAtom_lhs {V : Type*} (t₁ t₂ : niaLang.Term V) : (ltAtom t₁ t₂).lhs = t₁ := by rfl

@[simp]
theorem ltAtom_rhs {V : Type*} (t₁ t₂ : niaLang.Term V) : (ltAtom t₁ t₂).rhs = t₂ := by rfl

@[simp]
theorem eqAtom_rel {V : Type*} (t₁ t₂ : niaLang.Term V) : (eqAtom t₁ t₂).rel = .eq := by rfl

@[simp]
theorem eqAtom_lhs {V : Type*} (t₁ t₂ : niaLang.Term V) : (eqAtom t₁ t₂).lhs = t₁ := by rfl

@[simp]
theorem eqAtom_rhs {V : Type*} (t₁ t₂ : niaLang.Term V) : (eqAtom t₁ t₂).rhs = t₂ := by rfl

/-- Free occurrence of variable `v` in a `niaLang`-term. -/
def TermFreeIn {V : Type*} (v : V) : niaLang.Term V → Prop
  | .var u => u = v
  | .func _ ts => ∃ i, TermFreeIn v (ts i)

@[simp]
theorem termFreeIn_var {V : Type*} (u v : V) :
    TermFreeIn v (.var u : niaLang.Term V) ↔ u = v := by rfl

@[simp]
theorem termFreeIn_numTerm {V : Type*} (v : V) (i : ℕ) :
    ¬ TermFreeIn v (numTerm i) := by
  rintro ⟨j, _⟩
  exact Fin.elim0 j

@[simp]
theorem termFreeIn_succTerm {V : Type*} (v : V) (t : niaLang.Term V) :
    TermFreeIn v (succTerm t) ↔ TermFreeIn v t := by
  constructor
  · rintro ⟨⟨j, hj⟩, h⟩
    match j, hj with
    | 0, _ => exact h
  · intro h
    exact ⟨0, h⟩

@[simp]
theorem termFreeIn_fnTerm {V : Type*} (v : V) (t : niaLang.Term V) :
    TermFreeIn v (fnTerm t) ↔ TermFreeIn v t := by
  constructor
  · rintro ⟨⟨j, hj⟩, h⟩
    match j, hj with
    | 0, _ => exact h
  · intro h
    exact ⟨0, h⟩

@[simp]
theorem termFreeIn_maxTerm {V : Type*} (v : V) (t₁ t₂ : niaLang.Term V) :
    TermFreeIn v (maxTerm t₁ t₂) ↔ TermFreeIn v t₁ ∨ TermFreeIn v t₂ := by
  constructor
  · rintro ⟨⟨j, hj⟩, h⟩
    match j, hj with
    | 0, _ => exact Or.inl h
    | 1, _ => exact Or.inr h
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem leAtom_ne_eqAtom {V : Type*} (t₁ t₂ s₁ s₂ : niaLang.Term V) :
    leAtom t₁ t₂ ≠ eqAtom s₁ s₂ := by
  intro h
  have hr := congrArg AtomicFormula.rel h
  simp only [leAtom_rel, eqAtom_rel] at hr
  cases hr

theorem eqAtom_ne_leAtom {V : Type*} (t₁ t₂ s₁ s₂ : niaLang.Term V) :
    eqAtom t₁ t₂ ≠ leAtom s₁ s₂ :=
  (leAtom_ne_eqAtom s₁ s₂ t₁ t₂).symm

theorem eqAtom_inj {V : Type*} {t₁ t₂ s₁ s₂ : niaLang.Term V}
    (h : eqAtom t₁ t₂ = eqAtom s₁ s₂) : t₁ = s₁ ∧ t₂ = s₂ := by
  exact ⟨congrArg AtomicFormula.lhs h, congrArg AtomicFormula.rhs h⟩

/-- Convert an `AtomicFormula V` into a Mathlib `niaLang.Formula V`. -/
def AtomicFormula.toFormula {V : Type*} (a : AtomicFormula V) : niaLang.Formula V :=
  .rel a.rel ![a.lhs.relabel Sum.inl, a.rhs.relabel Sum.inl]

/-- Apply a term substitution `σ` to an atomic formula. -/
def AtomicFormula.subst {V W : Type*} (σ : V → niaLang.Term W) (a : AtomicFormula V) :
    AtomicFormula W :=
  ⟨a.rel, a.lhs.subst σ, a.rhs.subst σ⟩

@[simp]
theorem AtomicFormula.subst_var {V : Type*} (a : AtomicFormula V) :
    a.subst Term.var = a := by
  cases a
  simp [AtomicFormula.subst]

@[simp]
theorem AtomicFormula.subst_subst {V W U : Type*} (σ : V → niaLang.Term W)
    (τ : W → niaLang.Term U) (a : AtomicFormula V) :
    (a.subst σ).subst τ = a.subst (fun v ↦ (σ v).subst τ) := by
  cases a
  simp [AtomicFormula.subst]

@[simp]
theorem leAtom_subst {V W : Type*} (σ : V → niaLang.Term W) (t₁ t₂ : niaLang.Term V) :
    (leAtom t₁ t₂).subst σ = leAtom (t₁.subst σ) (t₂.subst σ) := by
  rfl

@[simp]
theorem ltAtom_subst {V W : Type*} (σ : V → niaLang.Term W) (t₁ t₂ : niaLang.Term V) :
    (ltAtom t₁ t₂).subst σ = ltAtom (t₁.subst σ) (t₂.subst σ) := by
  rfl

@[simp]
theorem eqAtom_subst {V W : Type*} (σ : V → niaLang.Term W) (t₁ t₂ : niaLang.Term V) :
    (eqAtom t₁ t₂).subst σ = eqAtom (t₁.subst σ) (t₂.subst σ) := by
  rfl

/-- Realization of an atomic formula in a `niaLang`-structure via Mathlib's `Formula.Realize`. -/
def AtomicFormula.Realize {V : Type*} (M : Type*) [niaLang.Structure M]
    (v : V → M) (a : AtomicFormula V) : Prop :=
  a.toFormula.Realize v

/-- Direct characterization of atomic formula realization via `Structure.RelMap`. -/
theorem AtomicFormula.realize_iff {V M : Type*} [niaLang.Structure M]
    (v : V → M) (a : AtomicFormula V) :
    a.Realize M v ↔
      Structure.RelMap (L := niaLang) a.rel ![a.lhs.realize v, a.rhs.realize v] := by
  simp only [AtomicFormula.Realize, AtomicFormula.toFormula, Formula.Realize,
    BoundedFormula.Realize]
  have harg :
      (fun i : Fin 2 ↦
        (![a.lhs.relabel Sum.inl, a.rhs.relabel Sum.inl] i).realize
          (Sum.elim v (default : Fin 0 → M))) =
        ![a.lhs.realize v, a.rhs.realize v] := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [Term.realize_relabel, Function.comp_def]
    | 1, _ => simp [Term.realize_relabel, Function.comp_def]
  rw [harg]

/-- Substitution lemma for atomic formula realization. -/
theorem AtomicFormula.realize_subst {V W M : Type*} [niaLang.Structure M]
    (σ : V → niaLang.Term W) (v : W → M) (a : AtomicFormula V) :
    (a.subst σ).Realize M v ↔ a.Realize M (fun x ↦ (σ x).realize v) := by
  rw [AtomicFormula.realize_iff, AtomicFormula.realize_iff]
  simp only [AtomicFormula.subst, Term.realize_subst]

/-- Equational equivalence of atomic formulas under `TermEpsEq`. -/
def AtomEpsEq {V : Type*} (a₁ a₂ : AtomicFormula V) : Prop :=
  a₁.rel = a₂.rel ∧ TermEpsEq a₁.lhs a₂.lhs ∧ TermEpsEq a₁.rhs a₂.rhs

theorem AtomEpsEq.mk {V : Type*} {a₁ a₂ : AtomicFormula V}
    (hr : a₁.rel = a₂.rel) (hl : TermEpsEq a₁.lhs a₂.lhs) (hs : TermEpsEq a₁.rhs a₂.rhs) :
    AtomEpsEq a₁ a₂ :=
  ⟨hr, hl, hs⟩

theorem AtomEpsEq.le {V : Type*} {t₁ t₂ s₁ s₂ : niaLang.Term V}
    (h₁ : TermEpsEq t₁ s₁) (h₂ : TermEpsEq t₂ s₂) :
    AtomEpsEq (leAtom t₁ t₂) (leAtom s₁ s₂) :=
  ⟨rfl, h₁, h₂⟩

theorem AtomEpsEq.eq {V : Type*} {t₁ t₂ s₁ s₂ : niaLang.Term V}
    (h₁ : TermEpsEq t₁ s₁) (h₂ : TermEpsEq t₂ s₂) :
    AtomEpsEq (eqAtom t₁ t₂) (eqAtom s₁ s₂) :=
  ⟨rfl, h₁, h₂⟩

theorem AtomEpsEq.refl {V : Type*} (a : AtomicFormula V) : AtomEpsEq a a :=
  ⟨rfl, .refl _, .refl _⟩

theorem AtomEpsEq.symm {V : Type*} {a₁ a₂ : AtomicFormula V} (h : AtomEpsEq a₁ a₂) :
    AtomEpsEq a₂ a₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem AtomEpsEq.trans {V : Type*} {a₁ a₂ a₃ : AtomicFormula V}
    (h₁ : AtomEpsEq a₁ a₂) (h₂ : AtomEpsEq a₂ a₃) : AtomEpsEq a₁ a₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem AtomEpsEq.realize_iff {V : Type*} (M : Type*) [niaLang.Structure M] [IsEpsMaxStructure M]
    (v : V → M) {a₁ a₂ : AtomicFormula V} (h : AtomEpsEq a₁ a₂) :
    a₁.Realize M v ↔ a₂.Realize M v := by
  rw [AtomicFormula.realize_iff, AtomicFormula.realize_iff]
  rcases a₁ with ⟨r₁, l₁, s₁⟩
  rcases a₂ with ⟨r₂, l₂, s₂⟩
  rcases h with ⟨hr, hl, hs⟩
  subst hr
  rw [hl.realize_eq M v, hs.realize_eq M v]

/-- A sequent-style clause `ant ⊢ suc` represented as multisets of atomic formulas. -/
@[ext]
structure Clause (V : Type*) where
  /-- Antecedent (negative) atomic literals. -/
  ant : Multiset (AtomicFormula V)
  /-- Succedent (positive) atomic literals. -/
  suc : Multiset (AtomicFormula V)

instance instDecidableEqClause {V : Type*} [DecidableEq V] : DecidableEq (Clause V)
  | ⟨a₁, s₁⟩, ⟨a₂, s₂⟩ =>
      decidable_of_iff (a₁ = a₂ ∧ s₁ = s₂)
        ⟨fun ⟨ha, hs⟩ ↦ by subst ha hs; rfl, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

/-- The empty clause `⊢`. -/
def Clause.empty {V : Type*} : Clause V :=
  ⟨0, 0⟩

@[simp]
theorem Clause.empty_ant {V : Type*} : (Clause.empty (V := V)).ant = 0 := by
  rfl

@[simp]
theorem Clause.empty_suc {V : Type*} : (Clause.empty (V := V)).suc = 0 := by
  rfl

/-- Merge two clauses `C ∘ D` by multiset union of antecedents and succedents (`main.tex:277`). -/
def Clause.merge {V : Type*} (c₁ c₂ : Clause V) : Clause V :=
  ⟨c₁.ant + c₂.ant, c₁.suc + c₂.suc⟩

/-- Apply a substitution `σ` to every literal in a clause. -/
def Clause.subst {V W : Type*} (σ : V → niaLang.Term W) (c : Clause V) : Clause W :=
  ⟨c.ant.map (·.subst σ), c.suc.map (·.subst σ)⟩

@[simp]
theorem Clause.subst_mk {V W : Type*} (σ : V → niaLang.Term W)
    (ant suc : Multiset (AtomicFormula V)) :
    (Clause.mk ant suc).subst σ = ⟨ant.map (·.subst σ), suc.map (·.subst σ)⟩ := by
  rfl

@[simp]
theorem Clause.ant_subst {V W : Type*} (σ : V → niaLang.Term W) (c : Clause V) :
    (c.subst σ).ant = c.ant.map (·.subst σ) := by
  rfl

@[simp]
theorem Clause.suc_subst {V W : Type*} (σ : V → niaLang.Term W) (c : Clause V) :
    (c.subst σ).suc = c.suc.map (·.subst σ) := by
  rfl

@[simp]
theorem Clause.subst_var {V : Type*} (c : Clause V) : c.subst Term.var = c := by
  cases c
  simp [Clause.subst]

@[simp]
theorem Clause.subst_subst {V W U : Type*} (σ : V → niaLang.Term W)
    (τ : W → niaLang.Term U) (c : Clause V) :
    (c.subst σ).subst τ = c.subst (fun v ↦ (σ v).subst τ) := by
  cases c
  simp [Clause.subst]

/-- Equational equivalence of clauses under `ε_m`. -/
def ClauseEpsEq {V : Type*} (c₁ c₂ : Clause V) : Prop :=
  Multiset.Rel AtomEpsEq c₁.ant c₂.ant ∧ Multiset.Rel AtomEpsEq c₁.suc c₂.suc

theorem ClauseEpsEq.mk {V : Type*} {c₁ c₂ : Clause V}
    (hant : Multiset.Rel AtomEpsEq c₁.ant c₂.ant)
    (hsuc : Multiset.Rel AtomEpsEq c₁.suc c₂.suc) :
    ClauseEpsEq c₁ c₂ :=
  ⟨hant, hsuc⟩

theorem ClauseEpsEq.refl {V : Type*} (c : Clause V) : ClauseEpsEq c c :=
  ⟨Multiset.rel_refl_of_refl_on fun _ _ ↦ .refl _,
    Multiset.rel_refl_of_refl_on fun _ _ ↦ .refl _⟩

theorem ClauseEpsEq.symm {V : Type*} {c₁ c₂ : Clause V} (h : ClauseEpsEq c₁ c₂) :
    ClauseEpsEq c₂ c₁ :=
  ⟨Multiset.rel_flip.mp (h.1.mono fun _ _ _ _ hr ↦ hr.symm),
    Multiset.rel_flip.mp (h.2.mono fun _ _ _ _ hr ↦ hr.symm)⟩

/-- Universal validity of a clause `ant ⊢ suc` in a `niaLang`-structure `M`. -/
def Clause.ValidIn {V : Type*} (M : Type*) [niaLang.Structure M] (c : Clause V) : Prop :=
  ∀ v : V → M, (∀ a ∈ c.ant, a.Realize M v) → ∃ b ∈ c.suc, b.Realize M v

/-- Characterization of clause validity without unfolding `Clause.ValidIn`. -/
theorem Clause.validIn_iff {V M : Type*} [niaLang.Structure M] (c : Clause V) :
    c.ValidIn M ↔ ∀ v : V → M, (∀ a ∈ c.ant, a.Realize M v) → ∃ b ∈ c.suc, b.Realize M v :=
  Iff.rfl

/-- The empty clause is never valid in a nonempty structure. -/
theorem Clause.not_validIn_empty {V M : Type*} [Nonempty M] [niaLang.Structure M] :
    ¬ (Clause.empty : Clause V).ValidIn M := by
  intro h
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨b, hb, _⟩ := h (fun _ ↦ m) (fun _ ha ↦ by simp [Clause.empty] at ha)
  simp [Clause.empty] at hb

/-- Validity of clauses is preserved under arbitrary term substitutions. -/
theorem Clause.ValidIn.subst {V W M : Type*} [niaLang.Structure M]
    (σ : V → niaLang.Term W) {c : Clause V} (hc : c.ValidIn M) :
    (c.subst σ).ValidIn M := by
  intro v hant
  have hant' : ∀ a ∈ c.ant, a.Realize M (fun x ↦ (σ x).realize v) := by
    intro a ha
    have hmem : a.subst σ ∈ (c.subst σ).ant := Multiset.mem_map_of_mem _ ha
    exact (AtomicFormula.realize_subst σ v a).mp (hant _ hmem)
  obtain ⟨b, hb, hbreal⟩ := hc (fun x ↦ (σ x).realize v) hant'
  exact ⟨b.subst σ, Multiset.mem_map_of_mem _ hb,
    (AtomicFormula.realize_subst σ v b).mpr hbreal⟩

/-- Validity of clauses is preserved under `ε_m`-equivalence in any `ε_m`-structure. -/
theorem ClauseEpsEq.validIn {V : Type*} (M : Type*) [niaLang.Structure M] [IsEpsMaxStructure M]
    {c₁ c₂ : Clause V} (heq : ClauseEpsEq c₁ c₂) (hc₁ : c₁.ValidIn M) : c₂.ValidIn M := by
  intro v hant₂
  have hant₁ : ∀ a ∈ c₁.ant, a.Realize M v := by
    intro a ha
    obtain ⟨a', ha', hrel⟩ := Multiset.exists_mem_of_rel_of_mem heq.1 ha
    exact (hrel.realize_iff M v).mpr (hant₂ a' ha')
  obtain ⟨b, hb, hbreal⟩ := hc₁ v hant₁
  obtain ⟨b', hb', hrel⟩ := Multiset.exists_mem_of_rel_of_mem heq.2 hb
  exact ⟨b', hb', (hrel.realize_iff M v).mp hbreal⟩

/-- Unrolled evaluation of `iterMax` on natural numbers. -/
def evalNatIterMax : ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → ℕ
  | 0, v => v 0
  | k + 1, v =>
      evalNatIterMax (Fin.snoc (fun i : Fin k ↦ v i.castSucc.castSucc)
        (max (v ⟨k, by omega⟩ + 1) (v (Fin.last (k + 1)))))

/-- Standard arithmetic `niaLang`-structure on `ℕ` parametrized by an arbitrary function
`f : ℕ → ℕ`. -/
@[instance_reducible]
def natStructure (f : ℕ → ℕ) : niaLang.Structure ℕ where
  funMap {_} fSym v :=
    match fSym with
    | .numeral i => i
    | .succ => v 0 + 1
    | .fn => f (v 0)
    | .maxFn => max (v 0) (v 1)
    | .iterMax _ => evalNatIterMax v
  RelMap {_} r v :=
    match r with
    | .le => v 0 ≤ v 1
    | .lt => v 0 < v 1
    | .eq => v 0 = v 1

/-- Every standard arithmetic structure `natStructure f` satisfies the `ε_m` equations. -/
theorem isEpsMaxStructure_natStructure (f : ℕ → ℕ) :
    @IsEpsMaxStructure ℕ (natStructure f) := by
  let _ : niaLang.Structure ℕ := natStructure f
  exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Realization of `≤` atoms in `natStructure f`. -/
theorem natStructure_realize_leAtom {V : Type*} (f : ℕ → ℕ) (v : V → ℕ)
    (t₁ t₂ : niaLang.Term V) :
    @AtomicFormula.Realize V ℕ (natStructure f) v (leAtom t₁ t₂) ↔
      @Term.realize niaLang ℕ (natStructure f) V v t₁ ≤
        @Term.realize niaLang ℕ (natStructure f) V v t₂ := by
  let _ : niaLang.Structure ℕ := natStructure f
  rw [AtomicFormula.realize_iff]
  rfl

/-- Realization of `=` atoms in `natStructure f`. -/
theorem natStructure_realize_eqAtom {V : Type*} (f : ℕ → ℕ) (v : V → ℕ)
    (t₁ t₂ : niaLang.Term V) :
    @AtomicFormula.Realize V ℕ (natStructure f) v (eqAtom t₁ t₂) ↔
      @Term.realize niaLang ℕ (natStructure f) V v t₁ =
        @Term.realize niaLang ℕ (natStructure f) V v t₂ := by
  let _ : niaLang.Structure ℕ := natStructure f
  rw [AtomicFormula.realize_iff]
  rfl

@[simp]
theorem natStructure_realize_numTerm {V : Type*} (f : ℕ → ℕ) (v : V → ℕ) (i : ℕ) :
    @Term.realize niaLang ℕ (natStructure f) V v (numTerm i) = i := by
  rfl

@[simp]
theorem natStructure_realize_succTerm {V : Type*} (f : ℕ → ℕ) (v : V → ℕ)
    (t : niaLang.Term V) :
    @Term.realize niaLang ℕ (natStructure f) V v (succTerm t) =
      @Term.realize niaLang ℕ (natStructure f) V v t + 1 := by
  rfl

@[simp]
theorem natStructure_realize_fnTerm {V : Type*} (f : ℕ → ℕ) (v : V → ℕ)
    (t : niaLang.Term V) :
    @Term.realize niaLang ℕ (natStructure f) V v (fnTerm t) =
      f (@Term.realize niaLang ℕ (natStructure f) V v t) := by
  rfl

@[simp]
theorem natStructure_realize_maxTerm {V : Type*} (f : ℕ → ℕ) (v : V → ℕ)
    (t₁ t₂ : niaLang.Term V) :
    @Term.realize niaLang ℕ (natStructure f) V v (maxTerm t₁ t₂) =
      max (@Term.realize niaLang ℕ (natStructure f) V v t₁)
        (@Term.realize niaLang ℕ (natStructure f) V v t₂) := by
  rfl

end Papers.arxiv_1503_08551
