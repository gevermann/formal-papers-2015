module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Frey, "Realizability Toposes from
   Specifications", arXiv:1504.06565 (v1), https://arxiv.org/abs/1504.06565. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.Tripos
public import Mathlib.Logic.Equiv.Basic
public import Papers.arxiv_1504_06565.Syntax

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic

/-!
# Classical Krivine Realizability, Admissible Rules, and Realizability Triposes

This module formalizes Sections 5.1 and 5.2 (tripos construction; `arXiv:1504.06565v1`) of Jonas
Frey, *Realizability Toposes from Specifications*:
1. Poles `IsPole`, truth values `TruthVal`, realizability `Realizes`, connectives `tvBot`,
   `tvImp`, `tvTop`, `tvNeg`, `tvAnd`, `tvOr`, `realizes_k_of_mem` (Lemma 14), and
   predicates `predBot`, `predImp`, `predTop`, `predNeg`, `predAnd`, `predOr`, `predForall`,
   `predReindex`, `predExists`.
2. Pure-fragment predicates `IsPureFragment`, proof-like terms `PureKProofLike`, `IOProofLike`,
   and entailment `RealizesEntails`, `Entails` (Section 5.1 explicit entailment condition).
3. Admissible rules (Lemma 17, Table 1: `entails_ax`, `entails_botE`,
   `entails_impI`, `entails_impE`, `entails_perm_equiv`, `entails_perm`, `entails_peirce`,
   `entails_weak`, `entails_contr`, `entails_forallI`, `entails_forallE`) and classical ND rules
   (Lemma 18).
4. Boolean prealgebra `realizabilityPrealgebra` (Lemma 20) and strict Boolean triposes
   `realizabilityTripos`, `pureKTripos`, `ioTripos` (Theorem 22).
5. Pole consistency `IsConsistentPole` (Section 5.1 consistency criterion), degeneracy under
   inconsistency and empty poles, and the nontrivial consistent thread model `threadPole`.

All definitions and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1504_06565

universe u₀ v₀ u v w w'

/-! ## 1. Poles, Truth Values, Realizability, and Connectives -/

/-- A truth value (falsity value) is a set of closed Krivine stacks. -/
abbrev TruthVal (P₀ : Type u) (C : Type v) := Set (ClosedStack P₀ C)

/-- A Krivine machine process pairing a closed term with a closed stack. -/
abbrev KProcess (P₀ : Type u) (C : Type v) := ClosedTerm P₀ C × ClosedStack P₀ C

/-- A pole is a set of processes backward-saturated under one-step Krivine reduction `KRed`. -/
def IsPole {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) : Prop :=
  ∀ ⦃p q : KProcess P₀ C⦄, q ∈ pole → KRed p q → p ∈ pole

theorem isPole_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) :
    IsPole pole = ∀ ⦃p q : KProcess P₀ C⦄, q ∈ pole → KRed p q → p ∈ pole := by rfl

theorem isPole_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) :
    IsPole pole ↔ ∀ ⦃p q : KProcess P₀ C⦄, q ∈ pole → KRed p q → p ∈ pole := Iff.rfl

theorem IsPole.of_kred {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {p q : KProcess P₀ C} (hq : q ∈ pole) (hred : KRed p q) : p ∈ pole :=
  hp hq hred

theorem IsPole.of_kreds {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {p q : KProcess P₀ C} (hq : q ∈ pole)
    (hred : Relation.ReflTransGen KRed p q) : p ∈ pole := by
  induction hred using Relation.ReflTransGen.head_induction_on with
  | refl => exact hq
  | head hstep _ ih => exact hp ih hstep

/-- Realizability `t ⊩ S`: `(t, π) ∈ pole` for every stack `π ∈ S`. -/
def Realizes {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (t : ClosedTerm P₀ C) (S : TruthVal P₀ C) : Prop := ∀ π ∈ S, (t, π) ∈ pole

theorem realizes_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (t : ClosedTerm P₀ C) (S : TruthVal P₀ C) :
    Realizes pole t S = ∀ π ∈ S, (t, π) ∈ pole := by rfl

theorem realizes_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (t : ClosedTerm P₀ C) (S : TruthVal P₀ C) :
    Realizes pole t S ↔ ∀ π ∈ S, (t, π) ∈ pole := Iff.rfl

/-- The set `S⊥` of realizers of a truth value `S`. -/
def realizers {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S : TruthVal P₀ C) : Set (ClosedTerm P₀ C) := { t | Realizes pole t S }

theorem realizers_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S : TruthVal P₀ C) : realizers pole S = { t | Realizes pole t S } := by rfl

@[simp] theorem mem_realizers_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (t : ClosedTerm P₀ C) (S : TruthVal P₀ C) :
    t ∈ realizers pole S ↔ Realizes pole t S := Iff.rfl

/-- Falsity truth value `⊥ = Π`. -/
def tvBot {P₀ : Type u} {C : Type v} : TruthVal P₀ C := Set.univ

theorem tvBot_def {P₀ : Type u} {C : Type v} : (tvBot : TruthVal P₀ C) = Set.univ := by rfl

@[simp] theorem mem_tvBot {P₀ : Type u} {C : Type v} (π : ClosedStack P₀ C) :
    π ∈ (tvBot : TruthVal P₀ C) ↔ True := ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_univ π⟩

/-- Implication truth value `S ⇒ T = { t · π | t ⊩ S, π ∈ T }`. -/
def tvImp {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S T : TruthVal P₀ C) : TruthVal P₀ C :=
  { s | ∃ t ∈ realizers pole S, ∃ π ∈ T, s = .cons t π }

theorem tvImp_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S T : TruthVal P₀ C) :
    tvImp pole S T = { s | ∃ t ∈ realizers pole S, ∃ π ∈ T, s = .cons t π } := by rfl

@[simp] theorem mem_tvImp_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S T : TruthVal P₀ C) (s : ClosedStack P₀ C) :
    s ∈ tvImp pole S T ↔ ∃ t, Realizes pole t S ∧ ∃ π ∈ T, s = .cons t π := Iff.rfl

/-- Encoded truth value `⊤ ≡ ⊥ ⇒ ⊥`. -/
def tvTop {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) : TruthVal P₀ C :=
  tvImp pole tvBot tvBot
/-- Encoded negation `¬S ≡ S ⇒ ⊥`. -/
def tvNeg {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S : TruthVal P₀ C) : TruthVal P₀ C := tvImp pole S tvBot
/-- Encoded conjunction `S ∧ T ≡ ¬(S ⇒ ¬T)`. -/
def tvAnd {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S T : TruthVal P₀ C) : TruthVal P₀ C := tvNeg pole (tvImp pole S (tvNeg pole T))
/-- Encoded disjunction `S ∨ T ≡ ¬S ⇒ T`. -/
def tvOr {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S T : TruthVal P₀ C) : TruthVal P₀ C := tvImp pole (tvNeg pole S) T

theorem tvTop_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) :
    tvTop pole = tvImp pole tvBot tvBot := by rfl
theorem tvNeg_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S : TruthVal P₀ C) : tvNeg pole S = tvImp pole S tvBot := by rfl
theorem tvAnd_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S T : TruthVal P₀ C) : tvAnd pole S T = tvNeg pole (tvImp pole S (tvNeg pole T)) := by rfl
theorem tvOr_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (S T : TruthVal P₀ C) : tvOr pole S T = tvImp pole (tvNeg pole S) T := by rfl

/-- Continuation realizer property: if `π ∈ S`, then `k_π ⊩ S ⇒ ⊥`. -/
theorem realizes_k_of_mem {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {S : TruthVal P₀ C} {π : ClosedStack P₀ C} (hπ : π ∈ S) :
    Realizes pole (.k π) (tvImp pole S tvBot) := by
  intro s hs; obtain ⟨t, ht, ρ, _, rfl⟩ := hs
  exact hp.of_kred (ht π hπ) (.restore π t ρ)

/-- Pointwise falsity predicate on `I`. -/
def predBot {P₀ : Type u} {C : Type v} {I : Type w} : I → TruthVal P₀ C := fun _ ↦ tvBot
/-- Pointwise implication predicate on `I`. -/
def predImp {P₀ : Type u} {C : Type v} {I : Type w} (pole : Set (KProcess P₀ C))
    (φ ψ : I → TruthVal P₀ C) : I → TruthVal P₀ C := fun i ↦ tvImp pole (φ i) (ψ i)
/-- Pointwise truth predicate on `I`. -/
def predTop {P₀ : Type u} {C : Type v} {I : Type w} (pole : Set (KProcess P₀ C)) :
    I → TruthVal P₀ C := fun _ ↦ tvTop pole
/-- Pointwise negation predicate on `I`. -/
def predNeg {P₀ : Type u} {C : Type v} {I : Type w} (pole : Set (KProcess P₀ C))
    (φ : I → TruthVal P₀ C) : I → TruthVal P₀ C := fun i ↦ tvNeg pole (φ i)
/-- Pointwise conjunction predicate on `I`. -/
def predAnd {P₀ : Type u} {C : Type v} {I : Type w} (pole : Set (KProcess P₀ C))
    (φ ψ : I → TruthVal P₀ C) : I → TruthVal P₀ C := fun i ↦ tvAnd pole (φ i) (ψ i)
/-- Pointwise disjunction predicate on `I`. -/
def predOr {P₀ : Type u} {C : Type v} {I : Type w} (pole : Set (KProcess P₀ C))
    (φ ψ : I → TruthVal P₀ C) : I → TruthVal P₀ C := fun i ↦ tvOr pole (φ i) (ψ i)
/-- Universal quantification `∀_f θ` along `f : J → I`. -/
def predForall {P₀ : Type u} {C : Type v} {I : Type w} {J : Type w'}
    (f : J → I) (θ : J → TruthVal P₀ C) : I → TruthVal P₀ C :=
  fun i ↦ { π | ∃ j : J, f j = i ∧ π ∈ θ j }
/-- Reindexing `f^* φ = φ ∘ f` along `f : J → I`. -/
def predReindex {P₀ : Type u} {C : Type v} {I : Type w} {J : Type w'}
    (f : J → I) (φ : I → TruthVal P₀ C) : J → TruthVal P₀ C := φ ∘ f
/-- Encoded existential quantification `∃_f θ ≡ ¬∀_f ¬θ` along `f : J → I`. -/
def predExists {P₀ : Type u} {C : Type v} {I : Type w} {J : Type w'}
    (pole : Set (KProcess P₀ C)) (f : J → I) (θ : J → TruthVal P₀ C) :
    I → TruthVal P₀ C := predNeg pole (predForall f (predNeg pole θ))

@[simp] theorem predBot_apply {P₀ : Type u} {C : Type v} {I : Type w} (i : I) :
    (predBot : I → TruthVal P₀ C) i = tvBot := by rfl
@[simp] theorem predImp_apply {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (φ ψ : I → TruthVal P₀ C) (i : I) :
    predImp pole φ ψ i = tvImp pole (φ i) (ψ i) := by rfl
@[simp] theorem predTop_apply {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (i : I) : (predTop pole : I → TruthVal P₀ C) i = tvTop pole := by
  rfl
@[simp] theorem predNeg_apply {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (φ : I → TruthVal P₀ C) (i : I) :
    predNeg pole φ i = tvNeg pole (φ i) := by rfl
@[simp] theorem predAnd_apply {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (φ ψ : I → TruthVal P₀ C) (i : I) :
    predAnd pole φ ψ i = tvAnd pole (φ i) (ψ i) := by rfl
@[simp] theorem predOr_apply {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (φ ψ : I → TruthVal P₀ C) (i : I) :
    predOr pole φ ψ i = tvOr pole (φ i) (ψ i) := by rfl
@[simp] theorem predForall_apply {P₀ : Type u} {C : Type v} {I : Type w} {J : Type w'}
    (f : J → I) (θ : J → TruthVal P₀ C) (i : I) :
    predForall f θ i = { π | ∃ j : J, f j = i ∧ π ∈ θ j } := by rfl
@[simp] theorem predReindex_apply {P₀ : Type u} {C : Type v} {I : Type w} {J : Type w'}
    (f : J → I) (φ : I → TruthVal P₀ C) (j : J) : predReindex f φ j = φ (f j) := by rfl
theorem predReindex_def {P₀ : Type u} {C : Type v} {I : Type w} {J : Type w'}
    (f : J → I) (φ : I → TruthVal P₀ C) : predReindex f φ = φ ∘ f := by rfl
@[simp] theorem predExists_apply {P₀ : Type u} {C : Type v} {I : Type w} {J : Type w'}
    (pole : Set (KProcess P₀ C)) (f : J → I) (θ : J → TruthVal P₀ C) (i : I) :
    predExists pole f θ i = tvNeg pole { π | ∃ j : J, f j = i ∧ π ∈ tvNeg pole (θ j) } := by rfl

theorem predTop_eq_predImp {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) :
    (predTop pole : I → TruthVal P₀ C) = predImp pole predBot predBot := by rfl
theorem predNeg_eq_predImp {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (φ : I → TruthVal P₀ C) :
    predNeg pole φ = predImp pole φ predBot := by rfl
theorem predAnd_eq_predImp {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (φ ψ : I → TruthVal P₀ C) :
    predAnd pole φ ψ = predNeg pole (predImp pole φ (predNeg pole ψ)) := by rfl
theorem predOr_eq_predImp {P₀ : Type u} {C : Type v} {I : Type w}
    (pole : Set (KProcess P₀ C)) (φ ψ : I → TruthVal P₀ C) :
    predOr pole φ ψ = predImp pole (predNeg pole φ) ψ := by rfl

/-! ## 2. Proof-Like Terms, Multi-Binder Helpers, and Entailment -/

/-- Closure condition for a pure lambda/call-cc fragment of raw terms. -/
def IsPureFragment {P₀ : Type u} {C : Type v} (P : RawTerm P₀ C → Prop) : Prop :=
  (∀ i, P (.var i)) ∧ P .cc ∧ (∀ t, P t → P (.lam t)) ∧ (∀ t u, P t → P u → P (.app t u))

theorem isPureFragment_def {P₀ : Type u} {C : Type v} (P : RawTerm P₀ C → Prop) :
    IsPureFragment P = ((∀ i, P (.var i)) ∧ P .cc ∧
      (∀ t, P t → P (.lam t)) ∧ (∀ t u, P t → P u → P (.app t u))) := by rfl

theorem isPureFragment_iff {P₀ : Type u} {C : Type v} (P : RawTerm P₀ C → Prop) :
    IsPureFragment P ↔ (∀ i, P (.var i)) ∧ P .cc ∧
      (∀ t, P t → P (.lam t)) ∧ (∀ t u, P t → P u → P (.app t u)) := Iff.rfl

/-- Proof-like terms in the pure Krivine syntax (containing no continuation terms `k_π`). -/
def PureKProofLike {P₀ : Type u} (t : ClosedPureKTerm P₀) : Prop := t.1.HasNoK = true

theorem pureKProofLike_def {P₀ : Type u} :
    (PureKProofLike : ClosedPureKTerm P₀ → Prop) = fun t ↦ t.1.HasNoK = true := by rfl
theorem pureKProofLike_iff {P₀ : Type u} (t : ClosedPureKTerm P₀) :
    PureKProofLike t ↔ t.1.HasNoK = true := Iff.rfl
theorem isPureFragment_hasNoK {P₀ : Type u} :
    IsPureFragment (fun t : PureKTerm P₀ ↦ t.HasNoK = true) :=
  ⟨fun _ ↦ by simp, by simp, fun _ h ↦ by simpa using h, fun _ _ ht hu ↦ by simp [ht, hu]⟩

/-- Proof-like terms in the extended I/O syntax (containing no I/O constants). -/
def IOProofLike (t : ClosedIOTerm) : Prop := t.1.HasNoIO = true

theorem ioProofLike_def : IOProofLike = fun t : ClosedIOTerm ↦ t.1.HasNoIO = true := by rfl
theorem ioProofLike_iff (t : ClosedIOTerm) : IOProofLike t ↔ t.1.HasNoIO = true := Iff.rfl
theorem isPureFragment_hasNoIO : IsPureFragment (fun t : IOTerm ↦ t.HasNoIO = true) :=
  ⟨fun _ ↦ by simp, by simp, fun _ h ↦ by simpa using h, fun _ _ ht hu ↦ by simp [ht, hu]⟩

/-- Push a list of closed terms onto a closed stack (`us ++ₛ π`). -/
def consClosed {P₀ : Type u} {C : Type v}
    (us : List (ClosedTerm P₀ C)) (π : ClosedStack P₀ C) : ClosedStack P₀ C :=
  us.foldr ClosedStack.cons π

@[simp] theorem consClosed_nil {P₀ : Type u} {C : Type v} (π : ClosedStack P₀ C) :
    consClosed [] π = π := by rfl
@[simp] theorem consClosed_cons {P₀ : Type u} {C : Type v}
    (u : ClosedTerm P₀ C) (us : List (ClosedTerm P₀ C)) (π : ClosedStack P₀ C) :
    consClosed (u :: us) π = .cons u (consClosed us π) := by rfl
@[simp] theorem consClosed_append {P₀ : Type u} {C : Type v}
    (us vs : List (ClosedTerm P₀ C)) (π : ClosedStack P₀ C) :
    consClosed (us ++ vs) π = consClosed us (consClosed vs π) := by
  simp [consClosed, List.foldr_append]

/-- Left-associated application of a closed term to a list of closed arguments. -/
def appClosedList {P₀ : Type u} {C : Type v}
    (t : ClosedTerm P₀ C) (us : List (ClosedTerm P₀ C)) : ClosedTerm P₀ C :=
  us.foldl ClosedTerm.app t

@[simp] theorem appClosedList_nil {P₀ : Type u} {C : Type v} (t : ClosedTerm P₀ C) :
    appClosedList t [] = t := by rfl
@[simp] theorem appClosedList_cons {P₀ : Type u} {C : Type v}
    (t u : ClosedTerm P₀ C) (us : List (ClosedTerm P₀ C)) :
    appClosedList t (u :: us) = appClosedList (t.app u) us := by rfl

theorem appClosedList_kreds {P₀ : Type u} {C : Type v}
    (t : ClosedTerm P₀ C) (us : List (ClosedTerm P₀ C)) (π : ClosedStack P₀ C) :
    Relation.ReflTransGen KRed (appClosedList t us, π) (t, consClosed us π) := by
  induction us generalizing t with
  | nil => exact .refl
  | cons u us ih =>
    rw [appClosedList_cons, consClosed_cons]; exact (ih (t.app u)).tail (.push t u _)

/-- Left-associated application of a raw term to a list of raw arguments. -/
def appRawList {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (args : List (RawTerm P₀ C)) : RawTerm P₀ C :=
  args.foldl RawTerm.app t

@[simp] theorem appRawList_nil {P₀ : Type u} {C : Type v} (t : RawTerm P₀ C) :
    appRawList t [] = t := by rfl
@[simp] theorem appRawList_cons {P₀ : Type u} {C : Type v}
    (t a : RawTerm P₀ C) (args : List (RawTerm P₀ C)) :
    appRawList t (a :: args) = appRawList (t.app a) args := by rfl

private theorem closedAt_appRawList {P₀ : Type u} {C : Type v} {n : ℕ}
    {t : RawTerm P₀ C} {args : List (RawTerm P₀ C)}
    (ht : t.ClosedAt n = true) (ha : ∀ a ∈ args, a.ClosedAt n = true) :
    (appRawList t args).ClosedAt n = true := by
  induction args generalizing t with
  | nil => exact ht
  | cons a _ ih => exact ih (by simp [ht, ha a (by simp)]) fun b hb ↦ ha b (by simp [hb])

private theorem isPureFragment_appRawList {P₀ : Type u} {C : Type v}
    {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {t : RawTerm P₀ C} {args : List (RawTerm P₀ C)}
    (ht : P t) (ha : ∀ a ∈ args, P a) : P (appRawList t args) := by
  induction args generalizing t with
  | nil => exact ht
  | cons a _ ih => exact ih (hP.2.2.2 _ _ ht (ha a (by simp))) fun b hb ↦ ha b (by simp [hb])

private theorem appRawList_closed_eq {P₀ : Type u} {C : Type v}
    (t : ClosedTerm P₀ C) (us : List (ClosedTerm P₀ C)) :
    appRawList t.1 (us.map Subtype.val) = (appClosedList t us).1 := by
  induction us generalizing t with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons, appRawList_cons, appClosedList_cons, ← ClosedTerm.app_val]
    exact ih (t.app u)

/-- Wrap `n` raw lambda abstractions around a raw term. -/
def rawLamN {P₀ : Type u} {C : Type v} : ℕ → RawTerm P₀ C → RawTerm P₀ C
  | 0, t => t
  | n + 1, t => .lam (rawLamN n t)

@[simp] theorem rawLamN_zero {P₀ : Type u} {C : Type v} (t : RawTerm P₀ C) :
    rawLamN 0 t = t := by rfl
@[simp] theorem rawLamN_succ {P₀ : Type u} {C : Type v} (n : ℕ) (t : RawTerm P₀ C) :
    rawLamN (n + 1) t = .lam (rawLamN n t) := by rfl

private theorem closedAt_rawLamN {P₀ : Type u} {C : Type v} :
    ∀ (n d : ℕ) (t : RawTerm P₀ C), (rawLamN n t).ClosedAt d = t.ClosedAt (d + n)
  | 0, _, _ => by simp
  | n + 1, d, t => by
    simp [rawLamN_succ, closedAt_rawLamN n (d + 1) t, Nat.add_right_comm, Nat.add_assoc]

private theorem rawLamN_subst {P₀ : Type u} {C : Type v} :
    ∀ (n m : ℕ) (t u : RawTerm P₀ C),
      (rawLamN n t).subst m u = rawLamN n (t.subst (m + n) u)
  | 0, _, _, _ => by simp
  | n + 1, m, t, u => by
    simp [rawLamN_succ, rawLamN_subst n (m + 1) t u, Nat.add_right_comm, Nat.add_assoc]

private theorem isPureFragment_rawLamN {P₀ : Type u} {C : Type v}
    {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P) :
    ∀ (n : ℕ) {t : RawTerm P₀ C}, P t → P (rawLamN n t)
  | 0, _, ht => ht
  | n + 1, _, ht => by rw [rawLamN_succ]; exact hP.2.2.1 _ (isPureFragment_rawLamN hP n ht)

/-- Wrap `n` abstractions around a term closed at depth `n`. -/
def lamN {P₀ : Type u} {C : Type v} (n : ℕ)
    (t : { t : RawTerm P₀ C // t.ClosedAt n = true }) : ClosedTerm P₀ C :=
  ⟨rawLamN n t.1, by simpa [closedAt_rawLamN] using t.2⟩

@[simp] theorem lamN_val {P₀ : Type u} {C : Type v} (n : ℕ)
    (t : { t : RawTerm P₀ C // t.ClosedAt n = true }) : (lamN n t).1 = rawLamN n t.1 := by rfl

private theorem lamN_congr {P₀ : Type u} {C : Type v} {n m : ℕ} (h : n = m)
    {t : RawTerm P₀ C} (hn : t.ClosedAt n = true) (hm : t.ClosedAt m = true) :
    lamN n ⟨t, hn⟩ = lamN m ⟨t, hm⟩ := by subst h; rfl

private theorem lamN_succ_kred {P₀ : Type u} {C : Type v} (m : ℕ)
    (t : { t : RawTerm P₀ C // t.ClosedAt (m + 1) = true })
    (u : ClosedTerm P₀ C) (π : ClosedStack P₀ C) :
    KRed (lamN (m + 1) t, .cons u π) (lamN m ⟨t.1.subst m u.1,
        RawTerm.closed_subst m m le_rfl t.2 (by simpa using u.2)⟩, π) := by
  let t' : { s : RawTerm P₀ C // s.ClosedAt 1 = true } :=
    ⟨rawLamN m t.1, by simpa [closedAt_rawLamN, Nat.add_comm] using t.2⟩
  have h1 : lamN (m + 1) t = ClosedTerm.lam t' := Subtype.ext (by simp [t'])
  have h2 : ClosedTerm.betaApp t' u =
      lamN m ⟨t.1.subst m u.1, RawTerm.closed_subst m m le_rfl t.2 (by simpa using u.2)⟩ :=
    Subtype.ext (by simp [t', rawLamN_subst])
  rw [h1, ← h2]; exact .pop t' u π

/-- Iterated substitution of a list of closed terms `us` from outermost binder to innermost. -/
def substList {P₀ : Type u} {C : Type v} (t : RawTerm P₀ C) :
    List (ClosedTerm P₀ C) → RawTerm P₀ C
  | [] => t
  | u :: us => substList (t.subst us.length u.1) us

@[simp] theorem substList_nil {P₀ : Type u} {C : Type v} (t : RawTerm P₀ C) :
    substList t [] = t := by rfl
@[simp] theorem substList_cons {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (u : ClosedTerm P₀ C) (us : List (ClosedTerm P₀ C)) :
    substList t (u :: us) = substList (t.subst us.length u.1) us := by rfl

theorem closedAt_substList {P₀ : Type u} {C : Type v} :
    ∀ (t : RawTerm P₀ C) (us : List (ClosedTerm P₀ C)),
      t.ClosedAt us.length = true → (substList t us).ClosedAt 0 = true
  | _, [], ht => by simpa using ht
  | t, u :: us, ht => closedAt_substList (t.subst us.length u.1) us
      (RawTerm.closed_subst us.length us.length le_rfl ht (by simpa using u.2))

theorem lamN_kreds {P₀ : Type u} {C : Type v}
    (us : List (ClosedTerm P₀ C)) (t : { t : RawTerm P₀ C // t.ClosedAt us.length = true })
    (π : ClosedStack P₀ C) :
    Relation.ReflTransGen KRed (lamN us.length t, consClosed us π)
      (⟨substList t.1 us, closedAt_substList t.1 us t.2⟩, π) := by
  induction us with
  | nil => exact .refl
  | cons u us ih =>
    rw [consClosed_cons]
    exact .head (lamN_succ_kred us.length t u (consClosed us π))
      (ih ⟨t.1.subst us.length u.1,
        RawTerm.closed_subst us.length us.length le_rfl t.2 (by simpa using u.2)⟩)

private theorem substList_app {P₀ : Type u} {C : Type v}
    (t₁ t₂ : RawTerm P₀ C) (us : List (ClosedTerm P₀ C)) :
    substList (.app t₁ t₂) us = .app (substList t₁ us) (substList t₂ us) := by
  induction us generalizing t₁ t₂ with | nil => simp | cons _ _ ih => simp [ih]

private theorem substList_appRawList {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (args : List (RawTerm P₀ C)) (us : List (ClosedTerm P₀ C)) :
    substList (appRawList t args) us = appRawList (substList t us) (args.map (substList · us)) := by
  induction args generalizing t with | nil => simp | cons _ _ ih => simp [ih, substList_app]

private theorem substList_of_closedAt_zero {P₀ : Type u} {C : Type v}
    {t : RawTerm P₀ C} (ht : t.ClosedAt 0 = true) (us : List (ClosedTerm P₀ C)) :
    substList t us = t := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp [RawTerm.subst_closed us.length u.1
      (RawTerm.closedAt_mono 0 us.length (Nat.zero_le _) ht), ih]

private theorem substList_var {P₀ : Type u} {C : Type v} :
    ∀ (us : List (ClosedTerm P₀ C)) (j : Fin us.length),
      substList (.var (us.length - 1 - j.1)) us = us[j].1
  | u :: us, ⟨0, _⟩ => by
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, substList_cons,
      RawTerm.subst_var, lt_self_iff_false, ↓reduceIte]
    rw [RawTerm.shift_closed 0 us.length u.2, substList_of_closedAt_zero u.2 us]; rfl
  | _ :: us, ⟨j + 1, hj⟩ => by
    have hj' : j < us.length := Nat.lt_of_succ_lt_succ hj
    have hlt : us.length - 1 - j < us.length := by omega
    simp only [List.length_cons, Nat.add_sub_cancel, substList_cons, RawTerm.subst_var]
    rw [show us.length - (j + 1) = us.length - 1 - j by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact substList_var us ⟨j, hj'⟩

/-- Implication chain `φ₁ ⇒ ⋯ ⇒ φₙ ⇒ ψ`. -/
def ctxImp {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) {I : Type w}
    (Γ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C) : I → TruthVal P₀ C :=
  Γ.foldr (predImp pole) ψ

@[simp] theorem ctxImp_nil {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) {I : Type w}
    (ψ : I → TruthVal P₀ C) : ctxImp pole [] ψ = ψ := by rfl
@[simp] theorem ctxImp_cons {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) {I : Type w}
    (φ : I → TruthVal P₀ C) (Γ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C) :
    ctxImp pole (φ :: Γ) ψ = predImp pole φ (ctxImp pole Γ ψ) := by rfl
theorem ctxImp_append {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C)) {I : Type w}
    (Γ Δ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C) :
    ctxImp pole (Γ ++ Δ) ψ = ctxImp pole Γ (ctxImp pole Δ ψ) := by simp [ctxImp, List.foldr_append]
theorem ctxImp_map_comp {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    {I : Type w} {J : Type w'} (f : J → I) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) : ctxImp pole (Γ.map (· ∘ f)) (ψ ∘ f) = (ctxImp pole Γ ψ) ∘ f := by
  induction Γ with | nil => simp | cons _ _ ih => funext j; simp [ih]

private theorem mem_ctxImp_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    {I : Type w} (Γ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C)
    (i : I) (s : ClosedStack P₀ C) :
    s ∈ ctxImp pole Γ ψ i ↔
      ∃ (us : List (ClosedTerm P₀ C)) (π : ClosedStack P₀ C),
        π ∈ ψ i ∧ List.Forall₂ (fun u φ ↦ Realizes pole u (φ i)) us Γ ∧ s = consClosed us π := by
  induction Γ generalizing s with
  | nil =>
    simp only [ctxImp_nil, List.forall₂_nil_right_iff]
    exact ⟨fun hs ↦ ⟨[], s, hs, rfl, rfl⟩, fun ⟨_, π, hπ, rfl, hs⟩ ↦ hs ▸ hπ⟩
  | cons φ Γ ih =>
    simp only [ctxImp_cons, predImp_apply, mem_tvImp_iff, List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨u, hu, ρ, hρ, rfl⟩
      obtain ⟨us, π, hπ, hus, rfl⟩ := (ih ρ).mp hρ
      exact ⟨u :: us, π, hπ, ⟨u, us, hu, hus, rfl⟩, rfl⟩
    · rintro ⟨_, π, hπ, ⟨u, us, hu, hus, rfl⟩, rfl⟩
      exact ⟨u, hu, consClosed us π, (ih (consClosed us π)).mpr ⟨us, π, hπ, hus, rfl⟩, rfl⟩

/-- `t` realizes the entailment `Γ ⊢_I ψ` with respect to proof-like predicate `pl`. -/
def RealizesEntails {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) (t : ClosedTerm P₀ C) : Prop :=
  pl t ∧ Realizes pole t
    (predForall (fun _ : I ↦ PUnit.unit.{1}) (ctxImp pole Γ ψ) PUnit.unit.{1})

theorem realizesEntails_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) (t : ClosedTerm P₀ C) :
    RealizesEntails pole pl I Γ ψ t = (pl t ∧ Realizes pole t
      (predForall (fun _ : I ↦ PUnit.unit.{1}) (ctxImp pole Γ ψ) PUnit.unit.{1})) := by rfl

theorem realizesEntails_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) (t : ClosedTerm P₀ C) :
    RealizesEntails pole pl I Γ ψ t ↔ pl t ∧ ∀ i : I, Realizes pole t (ctxImp pole Γ ψ i) := by
  simp only [realizesEntails_def, realizes_iff, predForall_apply, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun i π hπ ↦ hr π ⟨i, trivial, hπ⟩⟩,
    fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun π ⟨i, _, hπ⟩ ↦ hr i π hπ⟩⟩

/-- Entailment `Γ ⊢_I ψ` holds when some proof-like term `t` realizes it. -/
def Entails {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) : Prop := ∃ t, RealizesEntails pole pl I Γ ψ t

theorem entails_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) : Entails pole pl I Γ ψ = ∃ t, RealizesEntails pole pl I Γ ψ t := by
  rfl

theorem entails_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) :
    Entails pole pl I Γ ψ ↔ ∃ t, RealizesEntails pole pl I Γ ψ t := Iff.rfl

private theorem realizesEntails_iff_explicit {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (pl : ClosedTerm P₀ C → Prop) (I : Type w)
    (Γ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C) (t : ClosedTerm P₀ C) :
    RealizesEntails pole pl I Γ ψ t ↔
      pl t ∧ ∀ (i : I) (us : List (ClosedTerm P₀ C)) (π : ClosedStack P₀ C),
        π ∈ ψ i → List.Forall₂ (fun u φ ↦ Realizes pole u (φ i)) us Γ →
        (t, consClosed us π) ∈ pole := by
  rw [realizesEntails_iff]
  refine ⟨fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun i us π hπ hus ↦ hr i (consClosed us π)
    ((mem_ctxImp_iff _ _ _ _ _).mpr ⟨us, π, hπ, hus, rfl⟩)⟩, fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun i s hs ↦ ?_⟩⟩
  obtain ⟨us, π, hπ, hus, rfl⟩ := (mem_ctxImp_iff _ _ _ _ _).mp hs; exact hr i us π hπ hus

/-- Explicit stack-and-realizer characterization of entailment `Γ ⊢_I ψ`. -/
theorem entails_iff_explicit {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (Γ : List (I → TruthVal P₀ C))
    (ψ : I → TruthVal P₀ C) :
    Entails pole pl I Γ ψ ↔
      ∃ t, pl t ∧ ∀ (i : I) (us : List (ClosedTerm P₀ C)) (π : ClosedStack P₀ C),
        π ∈ ψ i → List.Forall₂ (fun u φ ↦ Realizes pole u (φ i)) us Γ →
        (t, consClosed us π) ∈ pole := by
  simp only [entails_def, realizesEntails_iff_explicit]

theorem realizesEntails_cons_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) (I : Type w) (φ : I → TruthVal P₀ C)
    (Γ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C) (t : ClosedTerm P₀ C) :
    RealizesEntails pole pl I (φ :: Γ) ψ t ↔
      pl t ∧ ∀ (i : I) (u : ClosedTerm P₀ C), Realizes pole u (φ i) →
        ∀ π ∈ ctxImp pole Γ ψ i, (t, .cons u π) ∈ pole := by
  rw [realizesEntails_iff]
  refine ⟨fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun i u hu π hπ ↦ hr i (.cons u π) ⟨u, hu, π, hπ, rfl⟩⟩,
    fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun i s hs ↦ ?_⟩⟩
  obtain ⟨u, hu, π, hπ, rfl⟩ := hs; exact hr i u hu π hπ

theorem realizesEntails_append_singleton_iff {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (pl : ClosedTerm P₀ C → Prop) (I : Type w)
    (Γ : List (I → TruthVal P₀ C)) (φ ψ : I → TruthVal P₀ C) (t : ClosedTerm P₀ C) :
    RealizesEntails pole pl I (Γ ++ [φ]) ψ t ↔
      RealizesEntails pole pl I Γ (predImp pole φ ψ) t := by
  simp only [realizesEntails_def, ctxImp_append, ctxImp_cons, ctxImp_nil]

theorem RealizesEntails.reindex {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w} {J : Type w'}
    {Γ : List (I → TruthVal P₀ C)} {ψ : I → TruthVal P₀ C} {t : ClosedTerm P₀ C}
    (f : J → I) (h : RealizesEntails pole pl I Γ ψ t) :
    RealizesEntails pole pl J (Γ.map (· ∘ f)) (ψ ∘ f) t := by
  rw [realizesEntails_iff] at h ⊢
  refine ⟨h.1, fun j π hπ ↦ ?_⟩; rw [ctxImp_map_comp] at hπ; exact h.2 (f j) π hπ

theorem Entails.reindex {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w} {J : Type w'}
    {Γ : List (I → TruthVal P₀ C)} {ψ : I → TruthVal P₀ C}
    (f : J → I) (h : Entails pole pl I Γ ψ) :
    Entails pole pl J (Γ.map (· ∘ f)) (ψ ∘ f) := let ⟨t, ht⟩ := h; ⟨t, ht.reindex f⟩

/-! ## 3. Admissible Rules of Table 1 (Lemma 17) -/

private theorem forall₂_append_right {α β : Type*} {R : α → β → Prop}
    {xs : List α} {l₁ l₂ : List β} (h : List.Forall₂ R xs (l₁ ++ l₂)) :
    ∃ us vs, List.Forall₂ R us l₁ ∧ List.Forall₂ R vs l₂ ∧ xs = us ++ vs := by
  induction l₁ generalizing xs with
  | nil => exact ⟨[], xs, .nil, h, rfl⟩
  | cons _ _ ih =>
    cases xs with
    | nil => simp at h
    | cons a _ =>
      simp only [List.cons_append, List.forall₂_cons] at h
      obtain ⟨us, vs, hus, hvs, rfl⟩ := ih h.2; exact ⟨a :: us, vs, .cons h.1 hus, hvs, rfl⟩

/-- `(Ax)` rule: `φ ⊢_I φ`. -/
theorem entails_ax {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {φ : I → TruthVal P₀ C} : Entails pole (fun t ↦ P t.1) I [φ] φ := by
  refine ⟨.lam ⟨.var 0, by simp⟩, (realizesEntails_cons_iff _ _ _ _ _ _ _).mpr
    ⟨by simp [hP.2.2.1 _ (hP.1 0)], fun i u hu π hπ ↦ ?_⟩⟩
  have hsub : ClosedTerm.betaApp ⟨.var 0, by simp⟩ u = u := Subtype.ext (by simp)
  exact hp.of_kred (by rw [hsub]; exact hu π hπ) (.pop ⟨.var 0, by simp⟩ u π)

/-- `(⊥E)` rule: from `Γ ⊢_I ⊥`, derive `Γ ⊢_I ψ`. -/
theorem entails_botE {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w}
    {Γ : List (I → TruthVal P₀ C)} {ψ : I → TruthVal P₀ C}
    (h : Entails pole pl I Γ predBot) : Entails pole pl I Γ ψ := by
  obtain ⟨t, ht⟩ := h; rw [realizesEntails_iff_explicit] at ht
  exact ⟨t, (realizesEntails_iff_explicit _ _ _ _ _ _).mpr
    ⟨ht.1, fun i us π _ hus ↦ ht.2 i us π (Set.mem_univ π) hus⟩⟩

/-- `(→I)` rule: from `Γ ++ [φ] ⊢_I ψ`, derive `Γ ⊢_I φ ⇒ ψ`. -/
theorem entails_impI {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w}
    {Γ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (h : Entails pole pl I (Γ ++ [φ]) ψ) : Entails pole pl I Γ (predImp pole φ ψ) :=
  let ⟨t, ht⟩ := h; ⟨t, (realizesEntails_append_singleton_iff _ _ _ _ _ _ _).mp ht⟩

/-- Reverse `(→I)` rule: from `Γ ⊢_I φ ⇒ ψ`, derive `Γ ++ [φ] ⊢_I ψ`. -/
theorem entails_impI_rev {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w}
    {Γ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (h : Entails pole pl I Γ (predImp pole φ ψ)) : Entails pole pl I (Γ ++ [φ]) ψ :=
  let ⟨t, ht⟩ := h; ⟨t, (realizesEntails_append_singleton_iff _ _ _ _ _ _ _).mpr ht⟩

/-- `(→E)` rule: from `Γ ⊢_I ψ` and `Δ ⊢_I ψ ⇒ θ`, derive `Γ ++ Δ ⊢_I θ`. -/
theorem entails_impE {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ Δ : List (I → TruthVal P₀ C)} {ψ θ : I → TruthVal P₀ C}
    (hψ : Entails pole (fun t ↦ P t.1) I Γ ψ)
    (himp : Entails pole (fun t ↦ P t.1) I Δ (predImp pole ψ θ)) :
    Entails pole (fun t ↦ P t.1) I (Γ ++ Δ) θ := by
  obtain ⟨u, hu⟩ := hψ; obtain ⟨t, ht⟩ := himp; rw [realizesEntails_iff_explicit] at hu ht
  let n := Γ.length; let m := Δ.length
  let yArgs : List (RawTerm P₀ C) := List.ofFn (fun l : Fin m ↦ .var (m - 1 - l.1))
  let xArgs : List (RawTerm P₀ C) := List.ofFn (fun k : Fin n ↦ .var (n + m - 1 - k.1))
  let body : RawTerm P₀ C := .app (appRawList t.1 yArgs) (appRawList u.1 xArgs)
  have hcl : body.ClosedAt (Γ ++ Δ).length = true := by
    rw [List.length_append]
    have hof : ∀ {k} (f : Fin k → ℕ), (∀ x, f x < n + m) →
        ∀ a ∈ List.ofFn (fun x ↦ (RawTerm.var (f x) : RawTerm P₀ C)),
          a.ClosedAt (n + m) = true := fun f hf _ ha ↦ by
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha; simp [hf x]
    simp only [body, RawTerm.closedAt_app, Bool.and_eq_true]
    exact ⟨closedAt_appRawList (RawTerm.closedAt_mono 0 (n + m) (Nat.zero_le _) t.2)
        (hof _ fun _ ↦ by omega),
      closedAt_appRawList (RawTerm.closedAt_mono 0 (n + m) (Nat.zero_le _) u.2)
        (hof _ fun _ ↦ by omega)⟩
  refine ⟨lamN (Γ ++ Δ).length ⟨body, hcl⟩, (realizesEntails_iff_explicit _ _ _ _ _ _).mpr
    ⟨isPureFragment_rawLamN hP _ (hP.2.2.2 _ _
      (isPureFragment_appRawList hP ht.1 fun _ ha ↦ by
        obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; exact hP.1 _)
      (isPureFragment_appRawList hP hu.1 fun _ ha ↦ by
        obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; exact hP.1 _)), fun i ws π hπ hws ↦ ?_⟩⟩
  obtain ⟨us, vs, hus, hvs, rfl⟩ := forall₂_append_right hws
  have hun : us.length = n := hus.length_eq; have hvm : vs.length = m := hvs.length_eq
  have hlen : (us ++ vs).length = n + m := by simp [hun, hvm]
  have hcl' : body.ClosedAt (us ++ vs).length = true := by simpa [hlen] using hcl
  have hlam := lamN_kreds (us ++ vs) ⟨body, hcl'⟩ π
  have hsub : (⟨substList body (us ++ vs), closedAt_substList body (us ++ vs) hcl'⟩ :
      ClosedTerm P₀ C) = (appClosedList t vs).app (appClosedList u us) := by
    apply Subtype.ext
    have hyMap : yArgs.map (substList · (us ++ vs)) = vs.map Subtype.val := by
      apply List.ext_getElem (by simp [yArgs, hvm]); intro idx hi1 _
      have hidx : idx < m := by simpa [yArgs] using hi1
      have hsv := substList_var (us ++ vs) ⟨us.length + idx, by rw [List.length_append]; omega⟩
      rw [show (us ++ vs).length - 1 - (us.length + idx) = m - 1 - idx by
        rw [hlen, hun]; omega] at hsv
      simpa [yArgs, List.getElem_append_right (Nat.le_add_right us.length idx)] using hsv
    have hxMap : xArgs.map (substList · (us ++ vs)) = us.map Subtype.val := by
      apply List.ext_getElem (by simp [xArgs, hun]); intro idx hi1 _
      have hidx : idx < n := by simpa [xArgs] using hi1
      have hsv := substList_var (us ++ vs) ⟨idx, by rw [List.length_append]; omega⟩
      rw [show (us ++ vs).length - 1 - idx = n + m - 1 - idx by rw [hlen]] at hsv
      simpa [xArgs, List.getElem_append_left (hun ▸ hidx)] using hsv
    simp only [ClosedTerm.app_val, body, substList_app, substList_appRawList,
      substList_of_closedAt_zero t.2, substList_of_closedAt_zero u.2, hyMap, hxMap,
      appRawList_closed_eq]
  rw [hsub] at hlam; rw [lamN_congr (by simp [hun, hvm, n, m]) hcl hcl']
  have harg : Realizes pole (appClosedList u us) (ψ i) := fun ρ hρ ↦
    hp.of_kreds (hu.2 i us ρ hρ hus) (appClosedList_kreds u us ρ)
  have hcon : (appClosedList t vs, .cons (appClosedList u us) π) ∈ pole :=
    hp.of_kreds (ht.2 i vs (.cons (appClosedList u us) π) ⟨_, harg, π, hπ, rfl⟩ hvs)
      (appClosedList_kreds t vs (.cons (appClosedList u us) π))
  exact hp.of_kreds (hp.of_kred hcon (.push _ _ π)) hlam

/-- `(S)` permutation rule for `σ : Equiv.Perm (Fin Γ.length)`. -/
theorem entails_perm_equiv {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {ψ : I → TruthVal P₀ C}
    (σ : Equiv.Perm (Fin Γ.length)) (h : Entails pole (fun t ↦ P t.1) I Γ ψ) :
    Entails pole (fun t ↦ P t.1) I (List.ofFn (fun k ↦ Γ[σ k])) ψ := by
  obtain ⟨t, ht⟩ := h; rw [realizesEntails_iff_explicit] at ht
  let n := Γ.length
  let args : List (RawTerm P₀ C) := List.ofFn (fun k : Fin n ↦ .var (n - 1 - (σ.symm k).1))
  let body : RawTerm P₀ C := appRawList t.1 args
  have hcl : body.ClosedAt n = true := by
    refine closedAt_appRawList (RawTerm.closedAt_mono 0 n (Nat.zero_le _) t.2) ?_
    rintro _ ha; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    simp [show n - 1 - (σ.symm k).1 < n by omega]
  have hcl0 : body.ClosedAt (List.ofFn (fun k ↦ Γ[σ k])).length = true := by simpa [n] using hcl
  refine ⟨lamN (List.ofFn (fun k ↦ Γ[σ k])).length ⟨body, hcl0⟩,
    (realizesEntails_iff_explicit _ _ _ _ _ _).mpr
      ⟨isPureFragment_rawLamN hP _ (isPureFragment_appRawList hP ht.1 fun _ ha ↦ by
        obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; exact hP.1 _), fun i vs π hπ hvs ↦ ?_⟩⟩
  have hvn : vs.length = n := hvs.length_eq.trans List.length_ofFn
  let us : List (ClosedTerm P₀ C) := List.ofFn (fun k : Fin n ↦ vs[Fin.cast hvn.symm (σ.symm k)])
  have hus : List.Forall₂ (fun u φ ↦ Realizes pole u (φ i)) us Γ := by
    rw [List.forall₂_iff_get]; refine ⟨by simp [us, n], fun k _ hk2 ↦ ?_⟩
    have hr := (List.forall₂_iff_get.mp hvs).2 (σ.symm ⟨k, hk2⟩).1
      (by rw [hvn]; exact (σ.symm ⟨k, hk2⟩).isLt) (by simp)
    simp only [us, List.get_eq_getElem, List.getElem_ofFn, Fin.getElem_fin,
      Fin.val_cast] at hr ⊢
    rwa [congrArg (fun j : Fin Γ.length ↦ Γ[j.1]) (σ.apply_symm_apply ⟨k, hk2⟩)] at hr
  have hcl' : body.ClosedAt vs.length = true := by simpa [hvn] using hcl
  have hlam := lamN_kreds vs ⟨body, hcl'⟩ π
  have hsub : (⟨substList body vs, closedAt_substList body vs hcl'⟩ : ClosedTerm P₀ C) =
      appClosedList t us := by
    apply Subtype.ext
    have hmap : args.map (substList · vs) = us.map Subtype.val := by
      apply List.ext_getElem (by simp [args, us]); intro idx hi1 _
      have hidx : idx < n := by simpa [args] using hi1
      have hsv := substList_var vs (Fin.cast hvn.symm (σ.symm ⟨idx, hidx⟩))
      rw [show vs.length - 1 - (Fin.cast hvn.symm (σ.symm ⟨idx, hidx⟩)).1 =
        n - 1 - (σ.symm ⟨idx, hidx⟩).1 by simp [hvn]] at hsv
      simpa [args, us] using hsv
    simp only [body, substList_appRawList, substList_of_closedAt_zero t.2, hmap,
      appRawList_closed_eq]
  rw [hsub] at hlam; rw [lamN_congr (by simp [hvn, n]) hcl0 hcl']
  exact hp.of_kreds (hp.of_kreds (ht.2 i us π hπ hus) (appClosedList_kreds t us π)) hlam

private theorem list_perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Equiv.Perm (Fin l₁.length), l₂ = List.ofFn (fun k ↦ l₁[σ k]) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, rfl⟩ := ih
    refine ⟨⟨Fin.cases 0 (fun j ↦ (σ j).succ), Fin.cases 0 (fun j ↦ (σ.symm j).succ),
      Fin.cases rfl (fun j ↦ by simp), Fin.cases rfl (fun j ↦ by simp)⟩, ?_⟩
    rw [List.ofFn_succ]; simp
  | @swap x y l =>
    refine ⟨Equiv.swap 0 1, ?_⟩
    rw [List.ofFn_succ, List.ofFn_succ]; refine congrArg₂ (· :: ·) rfl (congrArg₂ (· :: ·) rfl ?_)
    apply List.ext_getElem (by simp); intro i _ _
    simp [Equiv.swap_apply_def, Fin.ext_iff]
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, rfl⟩ := ih₁; obtain ⟨σ₂, rfl⟩ := ih₂
    have hlen : (List.ofFn (fun k : Fin l₁.length ↦ l₁[σ₁ k])).length = l₁.length :=
      List.length_ofFn
    let e : Fin (List.ofFn (fun k : Fin l₁.length ↦ l₁[σ₁ k])).length ≃ Fin l₁.length :=
      ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨(e.symm.trans (σ₂.trans e)).trans σ₁, ?_⟩
    apply List.ext_getElem (by simp); intro i _ _
    simp only [Fin.getElem_fin, List.getElem_ofFn, Equiv.trans_apply, e]
    exact congrArg (fun j : Fin l₁.length ↦ l₁[j.1]) (congrArg σ₁ (Fin.ext rfl))

/-- `(S)` permutation rule for `List.Perm`: `Γ.Perm Γ' → Γ ⊢_I ψ → Γ' ⊢_I ψ`. -/
theorem entails_perm {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ Γ' : List (I → TruthVal P₀ C)} {ψ : I → TruthVal P₀ C}
    (hperm : Γ.Perm Γ') (h : Entails pole (fun t ↦ P t.1) I Γ ψ) :
    Entails pole (fun t ↦ P t.1) I Γ' ψ :=
  let ⟨σ, hσ⟩ := list_perm_exists_equiv hperm; hσ ▸ entails_perm_equiv hp hP σ h

/-- `(PeL)` Peirce's law: `Δ ++ Γ ⊢_I ((ψ ⇒ ⊥) ⇒ ψ) ⇒ ψ`. -/
theorem entails_peirce {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    (I : Type w) (Δ Γ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C) :
    Entails pole (fun t ↦ P t.1) I (Δ ++ Γ)
      (predImp pole (predImp pole (predImp pole ψ predBot) ψ) ψ) := by
  refine ⟨lamN (Δ ++ Γ).length ⟨.cc, by simp⟩, (realizesEntails_iff_explicit _ _ _ _ _ _).mpr
    ⟨isPureFragment_rawLamN hP _ hP.2.1, fun i us s hs hus ↦ ?_⟩⟩
  obtain ⟨v, hv, π, hπ, rfl⟩ := hs
  have hlam := lamN_kreds us ⟨.cc, by simp⟩ (.cons v π)
  have hsub : (⟨substList RawTerm.cc us, closedAt_substList RawTerm.cc us (by simp)⟩ :
      ClosedTerm P₀ C) = ClosedTerm.cc :=
    Subtype.ext ((substList_of_closedAt_zero (RawTerm.closedAt_cc 0) us).trans
      ClosedTerm.cc_val.symm)
  rw [hsub] at hlam; rw [lamN_congr hus.length_eq.symm (by simp) (by simp)]
  have hin : (v, .cons (.k π) π) ∈ pole :=
    hv (.cons (.k π) π) ⟨.k π, realizes_k_of_mem hp hπ, π, hπ, rfl⟩
  exact hp.of_kreds (hp.of_kred hin (.save v π)) hlam

/-- `(W)` weakening rule: `Γ ⊢_I ψ → A :: Γ ⊢_I ψ`. -/
theorem entails_weak {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {ψ : I → TruthVal P₀ C}
    (A : I → TruthVal P₀ C) (h : Entails pole (fun t ↦ P t.1) I Γ ψ) :
    Entails pole (fun t ↦ P t.1) I (A :: Γ) ψ := by
  obtain ⟨t, ht⟩ := h; rw [realizesEntails_iff] at ht
  refine ⟨.lam ⟨t.1, RawTerm.closedAt_mono 0 1 (Nat.zero_le 1) t.2⟩,
    (realizesEntails_cons_iff _ _ _ _ _ _ _).mpr ⟨by simp [hP.2.2.1 _ ht.1], fun i a _ π hπ ↦ ?_⟩⟩
  have hsub : ClosedTerm.betaApp ⟨t.1, RawTerm.closedAt_mono 0 1 (Nat.zero_le 1) t.2⟩ a = t :=
    Subtype.ext (by simp [RawTerm.subst_closed 0 a.1 t.2])
  exact hp.of_kred (by rw [hsub]; exact ht.2 i π hπ) (.pop _ a π)

/-- Iterated weakening rule: `Γ ⊢_I ψ → Δ ++ Γ ⊢_I ψ`. -/
theorem entails_weak_list {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} (Δ : List (I → TruthVal P₀ C)) {Γ : List (I → TruthVal P₀ C)}
    {ψ : I → TruthVal P₀ C} (h : Entails pole (fun t ↦ P t.1) I Γ ψ) :
    Entails pole (fun t ↦ P t.1) I (Δ ++ Γ) ψ := by
  induction Δ with | nil => exact h | cons A _ ih => exact entails_weak hp hP A ih

/-- `(C)` contraction rule: `A :: A :: Γ ⊢_I ψ → A :: Γ ⊢_I ψ`. -/
theorem entails_contr {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {A : I → TruthVal P₀ C} {Γ : List (I → TruthVal P₀ C)}
    {ψ : I → TruthVal P₀ C} (h : Entails pole (fun t ↦ P t.1) I (A :: A :: Γ) ψ) :
    Entails pole (fun t ↦ P t.1) I (A :: Γ) ψ := by
  obtain ⟨t, ht⟩ := h; rw [realizesEntails_cons_iff] at ht
  let body : RawTerm P₀ C := .app (.app t.1 (.var 0)) (.var 0)
  have hcl : body.ClosedAt 1 = true := by
    simp [body, RawTerm.closedAt_mono 0 1 (Nat.zero_le 1) t.2]
  have hpl : P (.lam body) := hP.2.2.1 _ (hP.2.2.2 _ _ (hP.2.2.2 _ _ ht.1 (hP.1 0)) (hP.1 0))
  refine ⟨.lam ⟨body, hcl⟩, (realizesEntails_cons_iff _ _ _ _ _ _ _).mpr
    ⟨by simpa using hpl, fun i a ha π hπ ↦ ?_⟩⟩
  have hsub : ClosedTerm.betaApp ⟨body, hcl⟩ a = (t.app a).app a :=
    Subtype.ext (by simp [body, RawTerm.subst_closed 0 a.1 t.2])
  have h0 : (t, .cons a (.cons a π)) ∈ pole := ht.2 i a ha (.cons a π) ⟨a, ha, π, hπ, rfl⟩
  have h2 : ((t.app a).app a, π) ∈ pole :=
    hp.of_kred (hp.of_kred h0 (.push t a (.cons a π))) (.push (t.app a) a π)
  exact hp.of_kred (by rw [hsub]; exact h2) (.pop ⟨body, hcl⟩ a π)

/-- Iterated contraction rule: `Γ ++ Γ ⊢_I ψ → Γ ⊢_I ψ`. -/
theorem entails_contr_append {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {ψ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I (Γ ++ Γ) ψ) :
    Entails pole (fun t ↦ P t.1) I Γ ψ := by
  induction Γ generalizing ψ with
  | nil => exact h
  | cons A Γ ih =>
    have h1 := entails_perm hp hP
      (List.Perm.cons A (List.perm_middle (a := A) (l₁ := Γ) (l₂ := Γ))) h
    have h2 := entails_contr hp hP h1
    have h3 := entails_perm hp hP (List.perm_append_singleton A (Γ ++ Γ)).symm h2
    exact entails_perm hp hP (List.perm_append_singleton A Γ)
      (entails_impI_rev (ih (entails_impI h3)))

/-- Realizer equivalence between `f^* Γ ⊢_J ξ` and `Γ ⊢_I ∀_f ξ`. -/
theorem realizesEntails_forall_iff {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w} {J : Type w'}
    (f : J → I) (Γ : List (I → TruthVal P₀ C)) (ξ : J → TruthVal P₀ C) (t : ClosedTerm P₀ C) :
    RealizesEntails pole pl J (Γ.map (· ∘ f)) ξ t ↔
      RealizesEntails pole pl I Γ (predForall f ξ) t := by
  simp only [realizesEntails_iff_explicit, List.forall₂_map_right_iff, predForall_apply,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun _ us π ⟨j, hj, hπ⟩ hus ↦
      hr j us π hπ (by simpa [hj] using hus)⟩,
    fun ⟨hpl, hr⟩ ↦ ⟨hpl, fun j us π hπ hus ↦ hr (f j) us π ⟨j, rfl, hπ⟩ hus⟩⟩

/-- Equivalence `f^* Γ ⊢_J ξ ↔ Γ ⊢_I ∀_f ξ` (`(∀I)` and `(∀E)`). -/
theorem entails_forall_iff {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w} {J : Type w'}
    (f : J → I) (Γ : List (I → TruthVal P₀ C)) (ξ : J → TruthVal P₀ C) :
    Entails pole pl J (Γ.map (· ∘ f)) ξ ↔ Entails pole pl I Γ (predForall f ξ) := by
  simp only [entails_def, realizesEntails_forall_iff]

/-- `(∀I)` rule: `f^* Γ ⊢_J ξ → Γ ⊢_I ∀_f ξ`. -/
theorem entails_forallI {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w} {J : Type w'}
    {f : J → I} {Γ : List (I → TruthVal P₀ C)} {ξ : J → TruthVal P₀ C}
    (h : Entails pole pl J (Γ.map (· ∘ f)) ξ) : Entails pole pl I Γ (predForall f ξ) :=
  (entails_forall_iff f Γ ξ).mp h

/-- `(∀E)` rule: `Γ ⊢_I ∀_f ξ → f^* Γ ⊢_J ξ`. -/
theorem entails_forallE {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w} {J : Type w'}
    {f : J → I} {Γ : List (I → TruthVal P₀ C)} {ξ : J → TruthVal P₀ C}
    (h : Entails pole pl I Γ (predForall f ξ)) : Entails pole pl J (Γ.map (· ∘ f)) ξ :=
  (entails_forall_iff f Γ ξ).mpr h

/-! ## 4. Classical Natural Deduction (Lemma 18) -/

/-- `(⊤I)` rule: `Γ ⊢_I ⊤`. -/
theorem entails_topI {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} (Γ : List (I → TruthVal P₀ C)) :
    Entails pole (fun t ↦ P t.1) I Γ (predTop pole) := by
  rw [predTop_eq_predImp]
  simpa using entails_weak_list hp hP Γ
    (entails_impI (Γ := []) (entails_ax hp hP (I := I) (φ := predBot)))

/-- `(¬I)` rule: `Γ ++ [φ] ⊢_I ⊥ → Γ ⊢_I ¬φ`. -/
theorem entails_negI {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    {pl : ClosedTerm P₀ C → Prop} {I : Type w}
    {Γ : List (I → TruthVal P₀ C)} {φ : I → TruthVal P₀ C}
    (h : Entails pole pl I (Γ ++ [φ]) predBot) : Entails pole pl I Γ (predNeg pole φ) :=
  entails_impI h

/-- `(¬E)` rule: `Γ ⊢_I φ → Δ ⊢_I ¬φ → Γ ++ Δ ⊢_I ⊥`. -/
theorem entails_negE {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ Δ : List (I → TruthVal P₀ C)} {φ : I → TruthVal P₀ C}
    (hφ : Entails pole (fun t ↦ P t.1) I Γ φ)
    (hneg : Entails pole (fun t ↦ P t.1) I Δ (predNeg pole φ)) :
    Entails pole (fun t ↦ P t.1) I (Γ ++ Δ) predBot := entails_impE hp hP hφ hneg

/-- `(RAA)` reductio ad absurdum: `Γ ++ [¬φ] ⊢_I ⊥ → Γ ⊢_I φ`. -/
theorem entails_raa {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I (Γ ++ [predNeg pole φ]) predBot) :
    Entails pole (fun t ↦ P t.1) I Γ φ := by
  simpa using entails_impE hp hP (entails_impI (entails_botE h)) (entails_peirce hp hP I [] [] φ)

/-- General cut rule: `Γ ⊢_I φ → Δ ++ [φ] ⊢_I ψ → Γ ++ Δ ⊢_I ψ`. -/
theorem entails_cut {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ Δ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (h1 : Entails pole (fun t ↦ P t.1) I Γ φ)
    (h2 : Entails pole (fun t ↦ P t.1) I (Δ ++ [φ]) ψ) :
    Entails pole (fun t ↦ P t.1) I (Γ ++ Δ) ψ := entails_impE hp hP h1 (entails_impI h2)

/-- Single-hypothesis cut (transitivity of `≤`): `[φ] ⊢_I ψ → [ψ] ⊢_I χ → [φ] ⊢_I χ`. -/
theorem entails_cut_one {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {φ ψ χ : I → TruthVal P₀ C}
    (h1 : Entails pole (fun t ↦ P t.1) I [φ] ψ)
    (h2 : Entails pole (fun t ↦ P t.1) I [ψ] χ) :
    Entails pole (fun t ↦ P t.1) I [φ] χ := by simpa using entails_cut hp hP h1 (by simpa using h2)

/-- Double negation elimination: `Γ ⊢_I ¬¬φ → Γ ⊢_I φ`. -/
theorem entails_dne {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I Γ (predNeg pole (predNeg pole φ))) :
    Entails pole (fun t ↦ P t.1) I Γ φ :=
  entails_raa hp hP (entails_perm hp hP (List.perm_append_singleton _ _).symm
    (entails_negE hp hP (entails_ax hp hP) h))

/-- Double negation introduction: `Γ ⊢_I φ → Γ ⊢_I ¬¬φ`. -/
theorem entails_dni {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I Γ φ) :
    Entails pole (fun t ↦ P t.1) I Γ (predNeg pole (predNeg pole φ)) :=
  entails_negI (entails_negE hp hP h (entails_ax hp hP))

/-- `(∧I)` rule: `Γ ⊢_I φ → Δ ⊢_I ψ → Γ ++ Δ ⊢_I φ ∧ ψ`. -/
theorem entails_andI {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ Δ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (hφ : Entails pole (fun t ↦ P t.1) I Γ φ)
    (hψ : Entails pole (fun t ↦ P t.1) I Δ ψ) :
    Entails pole (fun t ↦ P t.1) I (Γ ++ Δ) (predAnd pole φ ψ) := by
  rw [predAnd_eq_predImp]; let χ := predImp pole φ (predNeg pole ψ)
  have h2 := entails_impE hp hP hψ (entails_impE hp hP hφ (entails_ax hp hP (φ := χ)))
  have hperm : (Δ ++ (Γ ++ [χ])).Perm ((Γ ++ Δ) ++ [χ]) := by
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := Δ) (l₂ := Γ)).append_right [χ]
  exact entails_negI (entails_perm hp hP hperm h2)

/-- Same-context conjunction introduction: `Γ ⊢_I φ → Γ ⊢_I ψ → Γ ⊢_I φ ∧ ψ`. -/
theorem entails_andI_same {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (hφ : Entails pole (fun t ↦ P t.1) I Γ φ) (hψ : Entails pole (fun t ↦ P t.1) I Γ ψ) :
    Entails pole (fun t ↦ P t.1) I Γ (predAnd pole φ ψ) :=
  entails_contr_append hp hP (entails_andI hp hP hφ hψ)

/-- `(∧E₁)` rule: `Γ ⊢_I φ ∧ ψ → Γ ⊢_I φ`. -/
theorem entails_andE₁ {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I Γ (predAnd pole φ ψ)) :
    Entails pole (fun t ↦ P t.1) I Γ φ := by
  rw [predAnd_eq_predImp] at h
  have h1 := entails_weak hp hP ψ
    (entails_negE hp hP (entails_ax hp hP (φ := φ)) (entails_ax hp hP))
  have hp1 : [ψ, φ, predNeg pole φ].Perm ([predNeg pole φ] ++ [φ] ++ [ψ]) :=
    (List.Perm.swap _ _ _).trans (.trans (.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
  have h2 := entails_impI (Γ := [predNeg pole φ]) (φ := φ)
    (entails_impI (Γ := [predNeg pole φ, φ]) (φ := ψ) (entails_perm hp hP hp1 h1))
  exact entails_raa hp hP (entails_perm hp hP (List.perm_append_singleton _ _).symm
    (entails_negE hp hP h2 h))

/-- `(∧E₂)` rule: `Γ ⊢_I φ ∧ ψ → Γ ⊢_I ψ`. -/
theorem entails_andE₂ {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I Γ (predAnd pole φ ψ)) :
    Entails pole (fun t ↦ P t.1) I Γ ψ := by
  rw [predAnd_eq_predImp] at h
  have h1 := entails_weak hp hP φ
    (entails_negE hp hP (entails_ax hp hP (φ := ψ)) (entails_ax hp hP))
  have hp2 : [φ, ψ, predNeg pole ψ].Perm ([predNeg pole ψ] ++ [φ] ++ [ψ]) :=
    (.trans (.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
  have h2 := entails_impI (Γ := [predNeg pole ψ]) (φ := φ)
    (entails_impI (Γ := [predNeg pole ψ, φ]) (φ := ψ) (entails_perm hp hP hp2 h1))
  exact entails_raa hp hP (entails_perm hp hP (List.perm_append_singleton _ _).symm
    (entails_negE hp hP h2 h))

/-- `(∨I₁)` rule: `Γ ⊢_I φ → Γ ⊢_I φ ∨ ψ`. -/
theorem entails_orI₁ {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I Γ φ) :
    Entails pole (fun t ↦ P t.1) I Γ (predOr pole φ ψ) := by
  rw [predOr_eq_predImp]
  exact entails_impI (entails_botE (entails_negE hp hP h (entails_ax hp hP)))

/-- `(∨I₂)` rule: `Γ ⊢_I ψ → Γ ⊢_I φ ∨ ψ`. -/
theorem entails_orI₂ {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ : List (I → TruthVal P₀ C)} {φ ψ : I → TruthVal P₀ C}
    (h : Entails pole (fun t ↦ P t.1) I Γ ψ) :
    Entails pole (fun t ↦ P t.1) I Γ (predOr pole φ ψ) := by
  rw [predOr_eq_predImp]
  exact entails_impI (entails_perm hp hP (List.perm_append_singleton _ _).symm
    (entails_weak hp hP _ h))

/-- `(∨E)` rule: `Γ ⊢_I φ ∨ ψ → Δ₁ ++ [φ] ⊢_I χ → Δ₂ ++ [ψ] ⊢_I χ → Γ ++ Δ₁ ++ Δ₂ ⊢_I χ`. -/
theorem entails_orE {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {Γ Δ₁ Δ₂ : List (I → TruthVal P₀ C)} {φ ψ χ : I → TruthVal P₀ C}
    (hor : Entails pole (fun t ↦ P t.1) I Γ (predOr pole φ ψ))
    (h1 : Entails pole (fun t ↦ P t.1) I (Δ₁ ++ [φ]) χ)
    (h2 : Entails pole (fun t ↦ P t.1) I (Δ₂ ++ [ψ]) χ) :
    Entails pole (fun t ↦ P t.1) I (Γ ++ Δ₁ ++ Δ₂) χ := by
  rw [predOr_eq_predImp] at hor
  have hnφ : Entails pole (fun t ↦ P t.1) I (Δ₁ ++ [predNeg pole χ]) (predNeg pole φ) := by
    have hperm : ((Δ₁ ++ [φ]) ++ [predNeg pole χ]).Perm ((Δ₁ ++ [predNeg pole χ]) ++ [φ]) := by
      simpa [List.append_assoc] using List.Perm.append_left Δ₁ (List.Perm.swap _ _ [])
    exact entails_negI (entails_perm hp hP hperm
      (entails_negE hp hP h1 (entails_ax hp hP (φ := predNeg pole χ))))
  have hbot := entails_negE hp hP (entails_cut hp hP (entails_impE hp hP hnφ hor) h2)
    (entails_ax hp hP (φ := predNeg pole χ))
  have hperm1 : (((Δ₁ ++ [predNeg pole χ] ++ Γ) ++ Δ₂) ++ [predNeg pole χ]).Perm
      (predNeg pole χ :: predNeg pole χ :: (Γ ++ Δ₁ ++ Δ₂)) := by
    classical
    rw [List.perm_iff_count]; intro a
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  exact entails_raa hp hP (entails_perm hp hP (List.perm_append_singleton _ _).symm
    (entails_contr hp hP (entails_perm hp hP hperm1 hbot)))

/-- Binary `(∨E)` from singleton assumptions `[φ] ⊢_I χ` and `[ψ] ⊢_I χ`. -/
theorem entails_orE_left {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} {φ ψ χ : I → TruthVal P₀ C}
    (h1 : Entails pole (fun t ↦ P t.1) I [φ] χ) (h2 : Entails pole (fun t ↦ P t.1) I [ψ] χ) :
    Entails pole (fun t ↦ P t.1) I [predOr pole φ ψ] χ := by
  simpa using entails_orE hp hP (entails_ax hp hP (φ := predOr pole φ ψ))
    (Δ₁ := []) (Δ₂ := []) (by simpa using h1) (by simpa using h2)

/-- Left distributivity `φ ∧ (ψ ∨ χ) ⊢_I (φ ∧ ψ) ∨ (φ ∧ χ)`. -/
theorem entails_distrib_and_or_left {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} (φ ψ χ : I → TruthVal P₀ C) :
    Entails pole (fun t ↦ P t.1) I [predAnd pole φ (predOr pole ψ χ)]
      (predOr pole (predAnd pole φ ψ) (predAnd pole φ χ)) := by
  let lhs := predAnd pole φ (predOr pole ψ χ)
  let rhs := predOr pole (predAnd pole φ ψ) (predAnd pole φ χ)
  have h3 : Entails pole (fun t ↦ P t.1) I ([predOr pole ψ χ] ++ [φ] ++ [φ]) rhs :=
    entails_orE hp hP (entails_ax hp hP (φ := predOr pole ψ χ))
      (entails_orI₁ hp hP (entails_andI hp hP (entails_ax hp hP) (entails_ax hp hP)))
      (entails_orI₂ hp hP (entails_andI hp hP (entails_ax hp hP) (entails_ax hp hP)))
  have hperm : ([predOr pole ψ χ] ++ [φ] ++ [φ]).Perm [φ, φ, predOr pole ψ χ] := by
    simpa using (List.perm_append_singleton (predOr pole ψ χ) [φ, φ]).symm
  have h5 := entails_impI (Γ := []) (entails_impI (Γ := [φ])
    (entails_contr hp hP (entails_perm hp hP hperm h3)))
  have h6 : Entails pole (fun t ↦ P t.1) I [lhs] (predImp pole (predOr pole ψ χ) rhs) := by
    simpa using entails_impE hp hP (entails_andE₁ hp hP (entails_ax hp hP (φ := lhs))) h5
  exact entails_contr hp hP
    (entails_impE hp hP (entails_andE₂ hp hP (entails_ax hp hP (φ := lhs))) h6)

/-- Reverse distributivity `(φ ∧ ψ) ∨ (φ ∧ χ) ⊢_I φ ∧ (ψ ∨ χ)`. -/
theorem entails_distrib_and_or_right {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} (φ ψ χ : I → TruthVal P₀ C) :
    Entails pole (fun t ↦ P t.1) I [predOr pole (predAnd pole φ ψ) (predAnd pole φ χ)]
      (predAnd pole φ (predOr pole ψ χ)) :=
  entails_orE_left hp hP
    (entails_andI_same hp hP (entails_andE₁ hp hP (entails_ax hp hP))
      (entails_orI₁ hp hP (entails_andE₂ hp hP (entails_ax hp hP))))
    (entails_andI_same hp hP (entails_andE₁ hp hP (entails_ax hp hP))
      (entails_orI₂ hp hP (entails_andE₂ hp hP (entails_ax hp hP))))

/-- Contradiction rule `φ ∧ ¬φ ⊢_I ⊥`. -/
theorem entails_and_compl {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} (φ : I → TruthVal P₀ C) :
    Entails pole (fun t ↦ P t.1) I [predAnd pole φ (predNeg pole φ)] predBot := by
  let c := predAnd pole φ (predNeg pole φ)
  exact entails_contr hp hP (entails_negE hp hP
    (entails_andE₁ hp hP (entails_ax hp hP (φ := c)))
    (entails_andE₂ hp hP (entails_ax hp hP (φ := c))))

/-- Excluded middle `⊤ ⊢_I φ ∨ ¬φ`. -/
theorem entails_or_compl {P₀ : Type u} {C : Type v} {pole : Set (KProcess P₀ C)}
    (hp : IsPole pole) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} (φ : I → TruthVal P₀ C) :
    Entails pole (fun t ↦ P t.1) I [predTop pole] (predOr pole φ (predNeg pole φ)) := by
  rw [predOr_eq_predImp]
  exact entails_weak hp hP (predTop pole) (entails_impI (Γ := []) (entails_ax hp hP))

/-! ## 5. Boolean Prealgebra and Strict Boolean Tripos (Lemma 20, Theorem 22) -/

/-- Semantic predicates `I → TruthVal P₀ C` form a Boolean prealgebra under the entailment
preorder `φ ≤ ψ ↔ [φ] ⊢_I ψ`. Not registered globally to avoid poisoning `I → Set _`. -/
@[expose, instance_reducible]
noncomputable def realizabilityPrealgebra {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole)
    {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P) (I : Type w) :
    Order.BooleanPrealgebra (I → TruthVal P₀ C) where
  le φ ψ := Entails pole (fun t ↦ P t.1) I [φ] ψ
  lt φ ψ := Entails pole (fun t ↦ P t.1) I [φ] ψ ∧ ¬ Entails pole (fun t ↦ P t.1) I [ψ] φ
  le_refl _ := entails_ax hp hP
  le_trans _ _ _ h1 h2 := entails_cut_one hp hP h1 h2
  lt_iff_le_not_ge _ _ := Iff.rfl
  bot := predBot
  top := predTop pole
  min := predAnd pole
  max := predOr pole
  compl := predNeg pole
  bot_le _ := entails_botE (entails_ax hp hP)
  le_top _ := entails_topI hp hP _
  inf_le_left _ _ := entails_andE₁ hp hP (entails_ax hp hP)
  inf_le_right _ _ := entails_andE₂ hp hP (entails_ax hp hP)
  le_inf _ _ _ h1 h2 := entails_andI_same hp hP h1 h2
  le_sup_left _ _ := entails_orI₁ hp hP (entails_ax hp hP)
  le_sup_right _ _ := entails_orI₂ hp hP (entails_ax hp hP)
  sup_le _ _ _ h1 h2 := entails_orE_left hp hP h1 h2
  inf_sup_le x y z := entails_distrib_and_or_left hp hP x y z
  inf_compl_le_bot x := entails_and_compl hp hP x
  top_le_sup_compl x := entails_or_compl hp hP x

theorem realizabilityPrealgebra_le_iff {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I : Type w} (φ ψ : I → TruthVal P₀ C) :
    @LE.le _ (realizabilityPrealgebra pole hp hP I).toLE φ ψ ↔
      Entails pole (fun t ↦ P t.1) I [φ] ψ := Iff.rfl

@[simp] theorem realizabilityPrealgebra_bot {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) (I : Type w) :
    @Bot.bot _ (realizabilityPrealgebra pole hp hP I).toBot = predBot := rfl

@[simp] theorem realizabilityPrealgebra_top {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) (I : Type w) :
    @Top.top _ (realizabilityPrealgebra pole hp hP I).toTop = predTop pole := rfl

@[simp] theorem realizabilityPrealgebra_inf {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I : Type w} (φ ψ : I → TruthVal P₀ C) :
    @Min.min _ (realizabilityPrealgebra pole hp hP I).toMin φ ψ = predAnd pole φ ψ := rfl

@[simp] theorem realizabilityPrealgebra_sup {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I : Type w} (φ ψ : I → TruthVal P₀ C) :
    @Max.max _ (realizabilityPrealgebra pole hp hP I).toMax φ ψ = predOr pole φ ψ := rfl

@[simp] theorem realizabilityPrealgebra_compl {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I : Type w} (φ : I → TruthVal P₀ C) :
    @Compl.compl _ (realizabilityPrealgebra pole hp hP I).toCompl φ = predNeg pole φ := rfl

theorem realizabilityPrealgebra_reindex_mono {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I : Type w} {J : Type w'} (f : J → I) :
    @Monotone (I → TruthVal P₀ C) (J → TruthVal P₀ C)
      (realizabilityPrealgebra pole hp hP I).toPreorder
      (realizabilityPrealgebra pole hp hP J).toPreorder (predReindex f) := by
  intro x y (h : Entails pole (fun t ↦ P t.1) I [x] y)
  change Entails pole (fun t ↦ P t.1) J [predReindex f x] (predReindex f y)
  simpa only [predReindex_def, List.map_cons, List.map_nil] using Entails.reindex f h

/-- Pullback Beck–Chevalley identity for universal quantification in realizability triposes. -/
theorem realizabilityTripos_beckChevalley_forall {P₀ : Type u₀} {C : Type v₀}
    {L J K I : Type (max u₀ v₀ u)} {p : L ⟶ J} {q : L ⟶ K} {f : J ⟶ I} {g : K ⟶ I}
    (h : CategoryTheory.IsPullback p q f g) (φ : J → TruthVal P₀ C) :
    predReindex g (predForall f φ) = predForall q (predReindex p φ) := by
  funext k; ext π; simp only [predReindex_apply, predForall_apply, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, hfj, hπ⟩ ↦ ?_, fun ⟨l, hql, hπ⟩ ↦
    ⟨p l, (congr_arg (fun u : L ⟶ I ↦ u l) h.w).trans (congr_arg g hql), hπ⟩⟩
  obtain ⟨l, rfl, hql⟩ :=
    ((CategoryTheory.Limits.Types.isPullback_iff _ _ _ _).mp h).2.2 j k hfj
  exact ⟨l, hql, hπ⟩

/-- Every pole `pole` and pure fragment `P` determine a strict Boolean tripos over
`Type (max u₀ v₀ u)`. -/
@[expose] noncomputable def realizabilityTripos {P₀ : Type u₀} {C : Type v₀}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole)
    {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P) :
    CategoryTheory.StrictBooleanTripos.{max u₀ v₀ u, max u₀ v₀ u} where
  fiber I := I → TruthVal P₀ C
  instBooleanPrealgebra I := realizabilityPrealgebra pole hp hP I
  reindex {I J} f :=
    @Order.BooleanPrealgebraHom.mk (J → TruthVal P₀ C) (I → TruthVal P₀ C)
      (realizabilityPrealgebra pole hp hP J) (realizabilityPrealgebra pole hp hP I)
      (@OrderHom.mk (J → TruthVal P₀ C) (I → TruthVal P₀ C)
        (realizabilityPrealgebra pole hp hP J).toPreorder
        (realizabilityPrealgebra pole hp hP I).toPreorder
        (predReindex f) (realizabilityPrealgebra_reindex_mono pole hp hP f))
      (by funext _; simp) (by funext _; simp) (fun _ _ ↦ by funext _; simp)
      (fun _ _ ↦ by funext _; simp) (fun _ ↦ by funext _; simp)
  reindex_id _ _ := by funext _; exact predReindex_apply _ _ _
  reindex_comp _ _ _ := by
    funext _; change predReindex _ _ _ = predReindex _ (predReindex _ _) _
    simp only [predReindex_apply]; rfl
  existsQuant f := predExists pole f
  gc_exists := fun {I J} f θ ψ ↦ by
    let bJ := realizabilityPrealgebra pole hp hP J
    let bI := realizabilityPrealgebra pole hp hP I
    change @LE.le _ bJ.toLE (@Compl.compl _ bJ.toCompl (predForall f (predNeg pole θ))) ψ ↔
      @LE.le _ bI.toLE θ (predReindex f ψ)
    rw [@Order.BooleanPrealgebra.compl_le_iff_compl_le _ bJ]
    change Entails pole (fun t ↦ P t.1) J [predNeg pole ψ] (predForall f (predNeg pole θ)) ↔
      @LE.le _ bI.toLE θ (predReindex f ψ)
    rw [← entails_forall_iff f [predNeg pole ψ] (predNeg pole θ)]
    exact @Order.BooleanPrealgebra.compl_le_compl_iff_le _ bI θ (predReindex f ψ)
  forallQuant f := predForall f
  gc_forall f ψ θ := by
    change Entails pole (fun t ↦ P t.1) _ [predReindex f ψ] θ ↔
      Entails pole (fun t ↦ P t.1) _ [ψ] (predForall f θ)
    rw [predReindex_def]; exact (entails_forall_iff (pole := pole) f [ψ] θ : _)
  beckChevalley_forall h φ := realizabilityTripos_beckChevalley_forall.{u₀, v₀, u} h φ
  propObj := ULift.{u} (TruthVal P₀ C)
  genericPred := ULift.down
  generic_uniq φ := by
    refine ⟨TypeCat.ofHom (fun i ↦ ULift.up.{u, max u₀ v₀} (φ i)), ?_, fun g hg ↦ ?_⟩
    · funext i
      change predReindex (⇑(TypeCat.ofHom (fun i ↦ ULift.up.{u, max u₀ v₀} (φ i))))
        ULift.down i = φ i
      rw [predReindex_apply]; rfl
    · apply CategoryTheory.ConcreteCategory.ext; apply TypeCat.Fun.ext; funext i
      have hi : predReindex (⇑g) ULift.down i = φ i := congr_fun hg i
      rw [predReindex_apply] at hi; exact ULift.ext hi

theorem realizabilityTripos_fiber {P₀ : Type u₀} {C : Type v₀}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) (I : Type (max u₀ v₀ u)) :
    (realizabilityTripos.{u₀, v₀, u} pole hp hP).fiber I = (I → TruthVal P₀ C) := rfl

theorem realizabilityTripos_le_iff {P₀ : Type u₀} {C : Type v₀}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I : Type (max u₀ v₀ u)}
    (φ ψ : (realizabilityTripos.{u₀, v₀, u} pole hp hP).fiber I) :
    φ ≤ ψ ↔ Entails pole (fun t ↦ P t.1) I [φ] ψ := Iff.rfl

@[simp] theorem realizabilityTripos_reindex_apply {P₀ : Type u₀} {C : Type v₀}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I J : Type (max u₀ v₀ u)} (f : I ⟶ J) (φ : J → TruthVal P₀ C) :
    (realizabilityTripos.{u₀, v₀, u} pole hp hP).reindex f φ = predReindex f φ := rfl

@[simp] theorem realizabilityTripos_existsQuant_apply {P₀ : Type u₀} {C : Type v₀}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I J : Type (max u₀ v₀ u)} (f : I ⟶ J) (θ : I → TruthVal P₀ C) :
    (realizabilityTripos.{u₀, v₀, u} pole hp hP).existsQuant f θ = predExists pole f θ := rfl

@[simp] theorem realizabilityTripos_forallQuant_apply {P₀ : Type u₀} {C : Type v₀}
    (pole : Set (KProcess P₀ C)) (hp : IsPole pole) {P : RawTerm P₀ C → Prop}
    (hP : IsPureFragment P) {I J : Type (max u₀ v₀ u)} (f : I ⟶ J) (θ : I → TruthVal P₀ C) :
    (realizabilityTripos.{u₀, v₀, u} pole hp hP).forallQuant f θ = predForall f θ := rfl

/-- Strict Boolean tripos associated with a pole in the pure Krivine calculus (`HasNoK`). -/
@[expose] noncomputable def pureKTripos (P₀ : Type u₀) (pole : Set (KProcess P₀ Empty))
    (hp : IsPole pole) : CategoryTheory.StrictBooleanTripos.{max u₀ u, max u₀ u} :=
  realizabilityTripos.{u₀, 0, u} pole hp isPureFragment_hasNoK

/-- Strict Boolean tripos associated with a pole in the extended I/O machine (`HasNoIO`). -/
@[expose] noncomputable def ioTripos (pole : Set (ClosedIOTerm × ClosedIOStack))
    (hp : IsPole pole) : CategoryTheory.StrictBooleanTripos.{u, u} :=
  realizabilityTripos.{0, 0, u} pole hp isPureFragment_hasNoIO

theorem pureKTripos_le_iff (P₀ : Type u₀) (pole : Set (KProcess P₀ Empty))
    (hp : IsPole pole) {I : Type (max u₀ u)} (φ ψ : (pureKTripos.{u₀, u} P₀ pole hp).fiber I) :
    φ ≤ ψ ↔ Entails pole PureKProofLike I [φ] ψ := Iff.rfl

theorem ioTripos_le_iff (pole : Set (ClosedIOTerm × ClosedIOStack))
    (hp : IsPole pole) {I : Type u} (φ ψ : (ioTripos.{u} pole hp).fiber I) :
    φ ≤ ψ ↔ Entails pole IOProofLike I [φ] ψ := Iff.rfl

/-! ## 6. Consistency, Degeneracy, and the Thread Model -/

/-- Consistency criterion for a pole: no proof-like term realizes `⊥`. -/
def IsConsistentPole {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) : Prop :=
  ∀ t : ClosedTerm P₀ C, pl t → ∃ π : ClosedStack P₀ C, (t, π) ∉ pole

theorem isConsistentPole_def {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) : IsConsistentPole pole pl =
      ∀ t : ClosedTerm P₀ C, pl t → ∃ π : ClosedStack P₀ C, (t, π) ∉ pole := by rfl

theorem isConsistentPole_iff {P₀ : Type u} {C : Type v} (pole : Set (KProcess P₀ C))
    (pl : ClosedTerm P₀ C → Prop) : IsConsistentPole pole pl ↔
      ∀ t : ClosedTerm P₀ C, pl t → ∃ π : ClosedStack P₀ C, (t, π) ∉ pole := Iff.rfl

/-- Negated consistency equals existence of a proof-like realizer of `⊥`. -/
theorem not_isConsistentPole_iff_entails_bot {P₀ : Type u} {C : Type v}
    (pole : Set (KProcess P₀ C)) (pl : ClosedTerm P₀ C → Prop) :
    ¬ IsConsistentPole pole pl ↔ ∃ t, pl t ∧ Realizes pole t tvBot := by
  simp [IsConsistentPole, Realizes, tvBot]

/-- If `pole` is inconsistent, every entailment is realized (the tripos degenerates to `1`). -/
theorem entails_all_of_not_isConsistentPole {P₀ : Type u} {C : Type v}
    {pole : Set (KProcess P₀ C)} {pl : ClosedTerm P₀ C → Prop}
    (hincon : ¬ IsConsistentPole pole pl) (I : Type w)
    (Γ : List (I → TruthVal P₀ C)) (ψ : I → TruthVal P₀ C) :
    Entails pole pl I Γ ψ := by
  obtain ⟨t, hpl, hbot⟩ := (not_isConsistentPole_iff_entails_bot pole pl).mp hincon
  exact ⟨t, (realizesEntails_iff _ _ _ _ _ _).mpr ⟨hpl, fun _ π _ ↦ hbot π (Set.mem_univ π)⟩⟩

/-- In any consistent pole for a pure fragment, `⊤ ≰ ⊥` over any nonempty index set. -/
theorem not_top_le_bot_of_isConsistentPole {P₀ : Type u} {C : Type v}
    {pole : Set (KProcess P₀ C)} (hp : IsPole pole)
    {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    (hcon : IsConsistentPole pole (fun t ↦ P t.1)) {I : Type w} [Nonempty I] :
    ¬ @LE.le _ (realizabilityPrealgebra pole hp hP I).toLE (predTop pole) predBot := by
  intro hle
  obtain ⟨r, hr⟩ := entails_cut hp hP (Δ := []) (ψ := predBot)
    (entails_topI hp hP (I := I) []) hle
  rw [realizesEntails_iff] at hr
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨π, hπ⟩ := hcon r hr.1
  exact hπ (hr.2 i₀ π (Set.mem_univ π))

/-- When `pole = ∅`, the entailment preorder is `{i | φ i = ∅} ⊆ {i | ψ i = ∅}` (equivalently
`∀ i, (ψ i).Nonempty → (φ i).Nonempty`). -/
theorem entails_empty_pole_iff {P₀ : Type u} {C : Type v}
    {pl : ClosedTerm P₀ C → Prop} (hpl : ∃ t, pl t) {I : Type w} (φ ψ : I → TruthVal P₀ C) :
    Entails (∅ : Set (KProcess P₀ C)) pl I [φ] ψ ↔
      ∀ i : I, (ψ i).Nonempty → (φ i).Nonempty := by
  constructor
  · rintro ⟨t, ht⟩ i ⟨π, hπ⟩
    rw [realizesEntails_cons_iff] at ht
    by_contra hφ; rw [Set.not_nonempty_iff_eq_empty] at hφ
    exact Set.notMem_empty (t, ClosedStack.cons t π)
      (ht.2 i t (fun ρ hρ ↦ by simp [hφ] at hρ) π hπ)
  · rintro h; obtain ⟨t₀, ht₀⟩ := hpl
    refine ⟨t₀, (realizesEntails_cons_iff _ _ _ _ _ _ _).mpr ⟨ht₀, fun i u hu π hπ ↦ ?_⟩⟩
    obtain ⟨ρ, hρ⟩ := h i ⟨π, hπ⟩; exact hu ρ hρ

theorem empty_pole_le_iff {P₀ : Type u} {C : Type v}
    (hp : IsPole (∅ : Set (KProcess P₀ C))) {P : RawTerm P₀ C → Prop} (hP : IsPureFragment P)
    {I : Type w} (φ ψ : I → TruthVal P₀ C) :
    @LE.le _ (realizabilityPrealgebra (∅ : Set (KProcess P₀ C)) hp hP I).toLE φ ψ ↔
      ∀ i : I, φ i = ∅ → ψ i = ∅ := by
  rw [realizabilityPrealgebra_le_iff, entails_empty_pole_iff ⟨.cc, by simpa using hP.2.1⟩]
  simp [Set.nonempty_iff_ne_empty, not_imp_not]

/-- Closed pure terms with no continuation terms, used as stack constants in the thread model. -/
abbrev BasePLTerm := { t : RawTerm Empty Empty // t.ClosedAt 0 = true ∧ t.HasNoK = true }

private def rawMapNoK {P₀ P₁ : Type*} : RawTerm P₀ Empty → RawTerm P₁ Empty
  | .var i => .var i
  | .lam t => .lam (rawMapNoK t)
  | .app t u => .app (rawMapNoK t) (rawMapNoK u)
  | .cc | .k _ => .cc
  | .const c => Empty.elim c

private theorem rawMapNoK_closedAt {P₀ P₁ : Type*} :
    ∀ (t : RawTerm P₀ Empty) (n : ℕ),
      t.ClosedAt n = true → (rawMapNoK (P₁ := P₁) t).ClosedAt n = true
  | .var _, _, h => by simpa [rawMapNoK] using h
  | .lam t, n, h => by simpa [rawMapNoK] using rawMapNoK_closedAt t (n + 1) (by simpa using h)
  | .app t u, n, h => by
    simp only [RawTerm.closedAt_app, Bool.and_eq_true] at h
    simp [rawMapNoK, rawMapNoK_closedAt t n h.1, rawMapNoK_closedAt u n h.2]
  | .cc, _, _ | .k _, _, _ => by simp [rawMapNoK]
  | .const c, _, _ => Empty.elim c

private theorem rawMapNoK_hasNoK {P₀ P₁ : Type*} :
    ∀ (t : RawTerm P₀ Empty), (rawMapNoK (P₁ := P₁) t).HasNoK = true
  | .var _ | .cc | .k _ => by simp [rawMapNoK]
  | .lam t => by simpa [rawMapNoK] using rawMapNoK_hasNoK t
  | .app t u => by simp [rawMapNoK, rawMapNoK_hasNoK t, rawMapNoK_hasNoK u]
  | .const c => Empty.elim c

private theorem rawMapNoK_involutive {P₀ P₁ : Type*} :
    ∀ (t : RawTerm P₀ Empty), t.HasNoK = true →
      rawMapNoK (P₁ := P₀) (rawMapNoK (P₁ := P₁) t) = t
  | .var _, _ | .cc, _ => rfl
  | .lam t, h => congrArg RawTerm.lam (rawMapNoK_involutive t (by simpa using h))
  | .app t u, h => by
    simp only [RawTerm.hasNoK_app, Bool.and_eq_true] at h
    exact congrArg₂ RawTerm.app (rawMapNoK_involutive t h.1) (rawMapNoK_involutive u h.2)
  | .k _, h => by simp at h
  | .const c, _ => Empty.elim c

/-- Embed a `BasePLTerm` into `ClosedPureKTerm BasePLTerm`. -/
def liftBasePL (t : BasePLTerm) : ClosedPureKTerm BasePLTerm :=
  ⟨rawMapNoK t.1, rawMapNoK_closedAt t.1 0 t.2.1⟩

/-- Extract the underlying `BasePLTerm` from a continuation-free `ClosedPureKTerm BasePLTerm`. -/
def extractBasePL (t : ClosedPureKTerm BasePLTerm) (_ht : t.1.HasNoK = true) : BasePLTerm :=
  ⟨rawMapNoK t.1, rawMapNoK_closedAt t.1 0 t.2, rawMapNoK_hasNoK t.1⟩

theorem liftBasePL_extractBasePL (t : ClosedPureKTerm BasePLTerm) (ht : t.1.HasNoK = true) :
    liftBasePL (extractBasePL t ht) = t := Subtype.ext (rawMapNoK_involutive t.1 ht)

theorem extractBasePL_liftBasePL (t : BasePLTerm)
    (ht : (liftBasePL t).1.HasNoK = true) : extractBasePL (liftBasePL t) ht = t :=
  Subtype.ext (rawMapNoK_involutive t.1 t.2.2)

/-- The canonical thread-model pole on `KProcess BasePLTerm Empty`. -/
def threadPole : Set (KProcess BasePLTerm Empty) :=
  { p | ¬ ∃ (t : ClosedPureKTerm BasePLTerm) (ht : t.1.HasNoK = true),
      Relation.ReflTransGen KRed (t, .nil (extractBasePL t ht)) p }

/-- The thread-model set `threadPole` is a pole. -/
theorem isPole_threadPole : IsPole threadPole :=
  fun _ _ hq hred ⟨t, ht, hsteps⟩ ↦ hq ⟨t, ht, hsteps.tail hred⟩

/-- The thread model `threadPole` is consistent for proof-like terms. -/
theorem isConsistentPole_threadPole : IsConsistentPole threadPole PureKProofLike :=
  fun t ht ↦ ⟨.nil (extractBasePL t ht), fun h ↦ h ⟨t, ht, .refl⟩⟩

mutual
  private def rawTermAllNilEq {P₀ : Type u} {C : Type v} (b : P₀) : RawTerm P₀ C → Prop
    | .var _ | .cc | .const _ => True
    | .lam t => rawTermAllNilEq b t
    | .app t u => rawTermAllNilEq b t ∧ rawTermAllNilEq b u
    | .k π => rawStackAllNilEq b π

  private def rawStackAllNilEq {P₀ : Type u} {C : Type v} (b : P₀) : RawStack P₀ C → Prop
    | .nil x => x = b
    | .cons t π => rawTermAllNilEq b t ∧ rawStackAllNilEq b π
end

private theorem rawTermAllNilEq_of_hasNoK {P₀ : Type u} {C : Type v} (b : P₀) :
    ∀ (t : RawTerm P₀ C), t.HasNoK = true → rawTermAllNilEq b t
  | .var _, _ | .cc, _ | .const _, _ => trivial
  | .lam t, h => rawTermAllNilEq_of_hasNoK b t (by simpa using h)
  | .app t u, h => by
    simp only [RawTerm.hasNoK_app, Bool.and_eq_true] at h
    exact ⟨rawTermAllNilEq_of_hasNoK b t h.1, rawTermAllNilEq_of_hasNoK b u h.2⟩
  | .k _, h => by simp at h

private theorem rawTermAllNilEq_shift {P₀ : Type u} {C : Type v} (b : P₀) :
    ∀ (t : RawTerm P₀ C) (d c : ℕ), rawTermAllNilEq b t → rawTermAllNilEq b (t.shift d c)
  | .var _, _, _, _ => by simp only [RawTerm.shift_var]; split_ifs <;> trivial
  | .lam t, d, c, h => by simpa [rawTermAllNilEq] using rawTermAllNilEq_shift b t d (c + 1) h
  | .app t u, d, c, h => by simpa [rawTermAllNilEq] using
      ⟨rawTermAllNilEq_shift b t d c h.1, rawTermAllNilEq_shift b u d c h.2⟩
  | .cc, _, _, _ | .const _, _, _, _ => by simp [rawTermAllNilEq]
  | .k _, _, _, h => by simpa [rawTermAllNilEq] using h

private theorem rawTermAllNilEq_subst {P₀ : Type u} {C : Type v} (b : P₀) :
    ∀ (t u : RawTerm P₀ C) (m : ℕ),
      rawTermAllNilEq b t → rawTermAllNilEq b u → rawTermAllNilEq b (t.subst m u)
  | .var _, u, m, _, hu => by
    simp only [RawTerm.subst_var]
    split_ifs <;> first | trivial | exact rawTermAllNilEq_shift b u m 0 hu
  | .lam t, u, m, ht, hu => by
    simpa [rawTermAllNilEq] using rawTermAllNilEq_subst b t u (m + 1) ht hu
  | .app t v, u, m, ht, hu => by simpa [rawTermAllNilEq] using
      ⟨rawTermAllNilEq_subst b t u m ht.1 hu, rawTermAllNilEq_subst b v u m ht.2 hu⟩
  | .cc, _, _, _, _ | .const _, _, _, _, _ => by simp [rawTermAllNilEq]
  | .k _, _, _, ht, _ => by simpa [rawTermAllNilEq] using ht

private theorem allNilEq_of_kred {P₀ : Type u} {C : Type v} (b : P₀)
    {p q : KProcess P₀ C} (hp : rawTermAllNilEq b p.1.1 ∧ rawStackAllNilEq b p.2.1)
    (hred : KRed p q) : rawTermAllNilEq b q.1.1 ∧ rawStackAllNilEq b q.2.1 := by
  obtain ⟨ht, hs⟩ := hp; cases hred with
  | push => simp only [ClosedTerm.app_val, rawTermAllNilEq] at ht
            exact ⟨ht.1, by simp [rawStackAllNilEq, ht.2, hs]⟩
  | pop t u => simp only [ClosedTerm.lam_val, rawTermAllNilEq] at ht
               simp only [ClosedStack.cons_val, rawStackAllNilEq] at hs
               exact ⟨by simpa using rawTermAllNilEq_subst b t.1 u.1 0 ht hs.1, hs.2⟩
  | save => simp only [ClosedStack.cons_val, rawStackAllNilEq] at hs
            exact ⟨hs.1, by simp [rawStackAllNilEq, rawTermAllNilEq, hs.2]⟩
  | restore => simp only [ClosedTerm.k_val, rawTermAllNilEq] at ht
               simp only [ClosedStack.cons_val, rawStackAllNilEq] at hs
               exact ⟨hs.1, ht⟩

private theorem allNilEq_of_kreds {P₀ : Type u} {C : Type v} (b : P₀)
    {p q : KProcess P₀ C} (hp : rawTermAllNilEq b p.1.1 ∧ rawStackAllNilEq b p.2.1)
    (hred : Relation.ReflTransGen KRed p q) :
    rawTermAllNilEq b q.1.1 ∧ rawStackAllNilEq b q.2.1 := by
  induction hred with | refl => exact hp | tail _ hs ih => exact allNilEq_of_kred b ih hs

/-- The thread-model pole `threadPole` is nonempty. -/
theorem threadPole_nonempty : threadPole.Nonempty := by
  let c : BasePLTerm := ⟨.lam (.var 0), by simp, by simp⟩
  refine ⟨(.cc, .nil c), ?_⟩
  rintro ⟨t, ht, hsteps⟩
  have hinv := allNilEq_of_kreds (extractBasePL t ht)
    ⟨rawTermAllNilEq_of_hasNoK _ t.1 ht, by simp [rawStackAllNilEq]⟩ hsteps
  have hc : c = extractBasePL t ht := by simpa [rawStackAllNilEq] using hinv.2
  have hpair : (t, ClosedStack.nil (C := Empty) (extractBasePL t ht)) =
      (liftBasePL c, ClosedStack.nil c) :=
    Prod.ext (by rw [hc, liftBasePL_extractBasePL]) (congrArg ClosedStack.nil hc.symm)
  rw [hpair] at hsteps
  generalize hp0 : (liftBasePL c, ClosedStack.nil (C := Empty) c) = p0 at hsteps
  cases hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hv := congrArg Subtype.val (Prod.mk.inj hp0).1; simp [liftBasePL, rawMapNoK, c] at hv
  | head hstep _ =>
    rw [← hp0] at hstep
    generalize hp : (liftBasePL c, ClosedStack.nil (C := Empty) c) = p at hstep
    cases hstep with
    | push | save | restore =>
      have hv := congrArg Subtype.val (Prod.mk.inj hp).1; simp [liftBasePL, rawMapNoK, c] at hv
    | pop => have hv := congrArg Subtype.val (Prod.mk.inj hp).2; simp at hv

end Papers.arxiv_1504_06565
