module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Assaf, "Conservativity of embeddings in
   the lambda Pi calculus modulo rewriting (long version)", arXiv:1504.05038,
   https://arxiv.org/abs/1504.05038. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Relation

/-!
# The `λΠ` Calculus Modulo Rewriting: Syntax, Rewriting, and Typing Rules

This module defines the `λΠ` calculus modulo rewriting `λΠ/(Σ, R)` (Section 3 of Assaf,
`arXiv:1504.05038`, Figure 2 `fig:typing-rules-lpimod`, `main.tex:409-503`): sorts `{Type, Kind}`,
de Bruijn terms over a signature of constants, parallel renaming and substitution with fusion laws,
free-variable tracking, rewrite rules `[Δ] M ⇝ N`, reduction relations `⟶_β`, `⟶_R`, `⟶_{βR}`,
conversion `≡_{βR}`, signature well-formedness, and the typing rules of `λΠ/(Σ, R)`.

## Main definitions

* `Papers.arxiv_1504_05038.LPiSort`, `Papers.arxiv_1504_05038.LPiTerm`, `LPiCtx`.
* `Papers.arxiv_1504_05038.LPiSig`, `Papers.arxiv_1504_05038.RewriteRule`.
* `Papers.arxiv_1504_05038.LPiBetaStep`, `LPiStepR`, `LPiStepBetaR`, `LPiBetaRStar`,
  `LPiBetaRConv`.
* `Papers.arxiv_1504_05038.LPiModWF`, `Papers.arxiv_1504_05038.LPiModHasType`.
* `Papers.arxiv_1504_05038.LPiSigWF`, `Papers.arxiv_1504_05038.WellTypedRule`.
-/

public section

namespace Papers.arxiv_1504_05038

universe u

/-! ### Sorts, Terms, and Contexts of `λΠ` -/

/-- The two sorts `Type` and `Kind` of the `λΠ` calculus (`main.tex:419-424`). -/
inductive LPiSort where
  | type
  | kind
  deriving DecidableEq

/-- The single sort axiom `(Type : Kind)` of `λΠ`. -/
def lpiAx (s₁ s₂ : LPiSort) : Prop :=
  s₁ = .type ∧ s₂ = .kind

theorem lpiAx_iff (s₁ s₂ : LPiSort) : lpiAx s₁ s₂ ↔ s₁ = .type ∧ s₂ = .kind :=
  Iff.rfl

theorem lpiAx_type_kind : lpiAx .type .kind :=
  ⟨rfl, rfl⟩

/-- The two product rules `(Type, Type, Type)` and `(Type, Kind, Kind)` of `λΠ`. -/
def lpiRule (s₁ s₂ s₃ : LPiSort) : Prop :=
  s₁ = .type ∧ s₂ = s₃

theorem lpiRule_iff (s₁ s₂ s₃ : LPiSort) : lpiRule s₁ s₂ s₃ ↔ s₁ = .type ∧ s₂ = s₃ :=
  Iff.rfl

theorem lpiRule_type (s : LPiSort) : lpiRule .type s s :=
  ⟨rfl, rfl⟩

/-- De Bruijn terms of `λΠ` over a type `Const` of signature constants (`main.tex:451-458`). -/
inductive LPiTerm (Const : Type u) where
  /-- A sort `Type` or `Kind`. -/
  | sort (s : LPiSort)
  /-- A signature constant declared in `Σ`. -/
  | const (c : Const)
  /-- A local de Bruijn variable index. -/
  | var (n : ℕ)
  /-- Application `M N`. -/
  | app (fn arg : LPiTerm Const)
  /-- Lambda abstraction `λ x : A. M`. -/
  | lam (dom body : LPiTerm Const)
  /-- Dependent product `Π x : A. B`. -/
  | pi (dom cod : LPiTerm Const)
  deriving DecidableEq

/-- Local typing context `Γ` of `λΠ/(Σ, R)`, head-first. -/
abbrev LPiCtx (Const : Type u) := List (LPiTerm Const)

namespace LPiTerm

variable {Const : Type u}

/-- Lift a variable renaming under one binder. -/
@[expose] def upRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Parallel variable renaming on `λΠ` terms. -/
@[expose] def ren (ρ : ℕ → ℕ) : LPiTerm Const → LPiTerm Const
  | .sort s => .sort s
  | .const c => .const c
  | .var n => .var (ρ n)
  | .app M N => .app (ren ρ M) (ren ρ N)
  | .lam A M => .lam (ren ρ A) (ren (upRen ρ) M)
  | .pi A B => .pi (ren ρ A) (ren (upRen ρ) B)

/-- Shift all free de Bruijn indices upward by `k`. -/
@[expose] def shift (k : ℕ) (t : LPiTerm Const) : LPiTerm Const :=
  ren (· + k) t

/-- Non-dependent function space `A → B := Π _ : A. ↑¹ B`. -/
@[expose] def arr (A B : LPiTerm Const) : LPiTerm Const :=
  .pi A (shift 1 B)

/-- Prepend a term `u` to a parallel substitution `σ`. -/
@[expose] def consSubst (u : LPiTerm Const) (σ : ℕ → LPiTerm Const) : ℕ → LPiTerm Const
  | 0 => u
  | n + 1 => σ n

/-- Lift a parallel substitution under one binder. -/
@[expose] def upSubst (σ : ℕ → LPiTerm Const) : ℕ → LPiTerm Const
  | 0 => .var 0
  | n + 1 => shift 1 (σ n)

/-- Parallel substitution on `λΠ` terms. -/
@[expose] def subst (σ : ℕ → LPiTerm Const) : LPiTerm Const → LPiTerm Const
  | .sort s => .sort s
  | .const c => .const c
  | .var n => σ n
  | .app M N => .app (subst σ M) (subst σ N)
  | .lam A M => .lam (subst σ A) (subst (upSubst σ) M)
  | .pi A B => .pi (subst σ A) (subst (upSubst σ) B)

/-- Single substitution `t[0 \ u]`. -/
@[expose] def subst0 (u : LPiTerm Const) (t : LPiTerm Const) : LPiTerm Const :=
  subst (consSubst u .var) t

/-- Predicate indicating that de Bruijn index `k` occurs free in a term (`k ∈ FV(t)`). -/
@[expose] def hasFreeVar : ℕ → LPiTerm Const → Prop
  | _, .sort _ => False
  | _, .const _ => False
  | k, .var n => k = n
  | k, .app M N => hasFreeVar k M ∨ hasFreeVar k N
  | k, .lam A M => hasFreeVar k A ∨ hasFreeVar (k + 1) M
  | k, .pi A B => hasFreeVar k A ∨ hasFreeVar (k + 1) B

/-- A term is *closed* (has no free local variables) when `∀ k, ¬ hasFreeVar k t`. -/
def Closed (t : LPiTerm Const) : Prop :=
  ∀ k, ¬ hasFreeVar k t

theorem closed_iff (t : LPiTerm Const) : Closed t ↔ ∀ k, ¬ hasFreeVar k t :=
  Iff.rfl

theorem closed_sort (s : LPiSort) : Closed (.sort s : LPiTerm Const) :=
  fun _ h ↦ h

theorem closed_const (c : Const) : Closed (.const c : LPiTerm Const) :=
  fun _ h ↦ h

/-- Predicate stating that every signature constant appearing in `t` satisfies `P`. -/
@[expose] def usesOnlyConst (P : Const → Prop) : LPiTerm Const → Prop
  | .sort _ => True
  | .const c => P c
  | .var _ => True
  | .app M N => usesOnlyConst P M ∧ usesOnlyConst P N
  | .lam A M => usesOnlyConst P A ∧ usesOnlyConst P M
  | .pi A B => usesOnlyConst P A ∧ usesOnlyConst P B

/-! ### Constructor Equations and Bridge Lemmas -/

@[simp] theorem upRen_zero (ρ : ℕ → ℕ) : upRen ρ 0 = 0 := rfl
@[simp] theorem upRen_succ (ρ : ℕ → ℕ) (n : ℕ) : upRen ρ (n + 1) = ρ n + 1 := rfl

@[simp] theorem ren_sort (ρ : ℕ → ℕ) (s : LPiSort) :
    ren ρ (.sort s : LPiTerm Const) = .sort s := rfl
@[simp] theorem ren_const (ρ : ℕ → ℕ) (c : Const) : ren ρ (.const c) = .const c := rfl
@[simp] theorem ren_var (ρ : ℕ → ℕ) (n : ℕ) :
    ren ρ (.var n : LPiTerm Const) = .var (ρ n) := rfl
@[simp] theorem ren_app (ρ : ℕ → ℕ) (M N : LPiTerm Const) :
    ren ρ (.app M N) = .app (ren ρ M) (ren ρ N) := rfl
@[simp] theorem ren_lam (ρ : ℕ → ℕ) (A M : LPiTerm Const) :
    ren ρ (.lam A M) = .lam (ren ρ A) (ren (upRen ρ) M) := rfl
@[simp] theorem ren_pi (ρ : ℕ → ℕ) (A B : LPiTerm Const) :
    ren ρ (.pi A B) = .pi (ren ρ A) (ren (upRen ρ) B) := rfl

theorem shift_eq_ren (k : ℕ) (t : LPiTerm Const) : shift k t = ren (· + k) t := rfl

@[simp] theorem shift_sort (k : ℕ) (s : LPiSort) :
    shift k (.sort s : LPiTerm Const) = .sort s := rfl
@[simp] theorem shift_const (k : ℕ) (c : Const) : shift k (.const c) = .const c := rfl
@[simp] theorem shift_var (k n : ℕ) : shift k (.var n : LPiTerm Const) = .var (n + k) := rfl
@[simp] theorem shift_app (k : ℕ) (M N : LPiTerm Const) :
    shift k (.app M N) = .app (shift k M) (shift k N) := rfl
@[simp] theorem shift_lam (k : ℕ) (A M : LPiTerm Const) :
    shift k (.lam A M) = .lam (shift k A) (ren (upRen (· + k)) M) := rfl
@[simp] theorem shift_pi (k : ℕ) (A B : LPiTerm Const) :
    shift k (.pi A B) = .pi (shift k A) (ren (upRen (· + k)) B) := rfl

theorem arr_eq_pi (A B : LPiTerm Const) : arr A B = .pi A (shift 1 B) := rfl

@[simp] theorem consSubst_zero (u : LPiTerm Const) (σ : ℕ → LPiTerm Const) :
    consSubst u σ 0 = u := rfl
@[simp] theorem consSubst_succ (u : LPiTerm Const) (σ : ℕ → LPiTerm Const) (n : ℕ) :
    consSubst u σ (n + 1) = σ n := rfl

@[simp] theorem upSubst_zero (σ : ℕ → LPiTerm Const) : upSubst σ 0 = .var 0 := rfl
@[simp] theorem upSubst_succ (σ : ℕ → LPiTerm Const) (n : ℕ) :
    upSubst σ (n + 1) = shift 1 (σ n) := rfl

@[simp] theorem subst_sort (σ : ℕ → LPiTerm Const) (s : LPiSort) :
    subst σ (.sort s) = .sort s := rfl
@[simp] theorem subst_const (σ : ℕ → LPiTerm Const) (c : Const) :
    subst σ (.const c) = .const c := rfl
@[simp] theorem subst_var_idx (σ : ℕ → LPiTerm Const) (n : ℕ) : subst σ (.var n) = σ n := rfl
@[simp] theorem subst_app (σ : ℕ → LPiTerm Const) (M N : LPiTerm Const) :
    subst σ (.app M N) = .app (subst σ M) (subst σ N) := rfl
@[simp] theorem subst_lam (σ : ℕ → LPiTerm Const) (A M : LPiTerm Const) :
    subst σ (.lam A M) = .lam (subst σ A) (subst (upSubst σ) M) := rfl
@[simp] theorem subst_pi (σ : ℕ → LPiTerm Const) (A B : LPiTerm Const) :
    subst σ (.pi A B) = .pi (subst σ A) (subst (upSubst σ) B) := rfl

theorem subst0_eq_subst (u t : LPiTerm Const) : subst0 u t = subst (consSubst u .var) t := rfl

@[simp] theorem subst0_sort (u : LPiTerm Const) (s : LPiSort) : subst0 u (.sort s) = .sort s := rfl
@[simp] theorem subst0_const (u : LPiTerm Const) (c : Const) : subst0 u (.const c) = .const c := rfl
@[simp] theorem subst0_var_zero (u : LPiTerm Const) : subst0 u (.var 0) = u := rfl
@[simp] theorem subst0_var_succ (u : LPiTerm Const) (n : ℕ) :
    subst0 u (.var (n + 1)) = .var n := rfl
@[simp] theorem subst0_app (u M N : LPiTerm Const) :
    subst0 u (.app M N) = .app (subst0 u M) (subst0 u N) := rfl
@[simp] theorem subst0_lam (u A M : LPiTerm Const) :
    subst0 u (.lam A M) = .lam (subst0 u A) (subst (upSubst (consSubst u .var)) M) := rfl
@[simp] theorem subst0_pi (u A B : LPiTerm Const) :
    subst0 u (.pi A B) = .pi (subst0 u A) (subst (upSubst (consSubst u .var)) B) := rfl

@[simp] theorem not_hasFreeVar_sort (k : ℕ) (s : LPiSort) :
    ¬ hasFreeVar k (.sort s : LPiTerm Const) := id
@[simp] theorem not_hasFreeVar_const (k : ℕ) (c : Const) :
    ¬ hasFreeVar k (.const c : LPiTerm Const) := id
@[simp] theorem hasFreeVar_var (k n : ℕ) :
    hasFreeVar k (.var n : LPiTerm Const) ↔ k = n := Iff.rfl
@[simp] theorem hasFreeVar_app (k : ℕ) (M N : LPiTerm Const) :
    hasFreeVar k (.app M N) ↔ hasFreeVar k M ∨ hasFreeVar k N := Iff.rfl
@[simp] theorem hasFreeVar_lam (k : ℕ) (A M : LPiTerm Const) :
    hasFreeVar k (.lam A M) ↔ hasFreeVar k A ∨ hasFreeVar (k + 1) M := Iff.rfl
@[simp] theorem hasFreeVar_pi (k : ℕ) (A B : LPiTerm Const) :
    hasFreeVar k (.pi A B) ↔ hasFreeVar k A ∨ hasFreeVar (k + 1) B := Iff.rfl

/-! ### Renaming and Substitution Fusion Laws -/

@[simp] theorem upRen_id : upRen id = id := by
  funext n; cases n <;> rfl

theorem upRen_comp (ρ₂ ρ₁ : ℕ → ℕ) : upRen (ρ₂ ∘ ρ₁) = upRen ρ₂ ∘ upRen ρ₁ := by
  funext n; cases n <;> rfl

theorem upRen_congr {ρ₁ ρ₂ : ℕ → ℕ} (h : ∀ i, ρ₁ i = ρ₂ i) : ∀ i, upRen ρ₁ i = upRen ρ₂ i
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (h n)

theorem ren_congr {ρ₁ ρ₂ : ℕ → ℕ} (h : ∀ i, ρ₁ i = ρ₂ i) :
    ∀ t : LPiTerm Const, ren ρ₁ t = ren ρ₂ t
  | .sort _ => rfl
  | .const _ => rfl
  | .var n => congrArg LPiTerm.var (h n)
  | .app M N => by simp only [ren, ren_congr h M, ren_congr h N]
  | .lam A M => by simp only [ren, ren_congr h A, ren_congr (upRen_congr h) M]
  | .pi A B => by simp only [ren, ren_congr h A, ren_congr (upRen_congr h) B]

@[simp] theorem ren_id (t : LPiTerm Const) : ren id t = t := by
  induction t with
  | sort _ => rfl
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [ren, ihM, ihN]
  | lam A M ihA ihM => simp only [ren, upRen_id, ihA, ihM]
  | pi A B ihA ihB => simp only [ren, upRen_id, ihA, ihB]

theorem ren_comp (ρ₂ ρ₁ : ℕ → ℕ) (t : LPiTerm Const) :
    ren ρ₂ (ren ρ₁ t) = ren (ρ₂ ∘ ρ₁) t := by
  induction t generalizing ρ₁ ρ₂ with
  | sort _ => rfl
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [ren, ihM, ihN]
  | lam A M ihA ihM => simp only [ren, ihA, ihM, upRen_comp]
  | pi A B ihA ihB => simp only [ren, ihA, ihB, upRen_comp]

@[simp] theorem shift_zero (t : LPiTerm Const) : shift 0 t = t := by
  simp only [shift]
  exact (ren_congr (fun _ ↦ Nat.add_zero _) t).trans (ren_id t)

theorem shift_shift (m n : ℕ) (t : LPiTerm Const) :
    shift m (shift n t) = shift (n + m) t := by
  simp only [shift, ren_comp]
  apply ren_congr
  intro i
  simp [Function.comp, Nat.add_assoc]

@[simp] theorem upSubst_var : upSubst (.var : ℕ → LPiTerm Const) = .var := by
  funext n; cases n <;> rfl

theorem upSubst_congr {σ₁ σ₂ : ℕ → LPiTerm Const} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ i, upSubst σ₁ i = upSubst σ₂ i
  | 0 => rfl
  | n + 1 => congrArg (shift 1) (h n)

theorem subst_congr {σ₁ σ₂ : ℕ → LPiTerm Const} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ t : LPiTerm Const, subst σ₁ t = subst σ₂ t
  | .sort _ => rfl
  | .const _ => rfl
  | .var n => h n
  | .app M N => by simp only [subst, subst_congr h M, subst_congr h N]
  | .lam A M => by simp only [subst, subst_congr h A, subst_congr (upSubst_congr h) M]
  | .pi A B => by simp only [subst, subst_congr h A, subst_congr (upSubst_congr h) B]

@[simp] theorem subst_var (t : LPiTerm Const) : subst .var t = t := by
  induction t with
  | sort _ => rfl
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [subst, ihM, ihN]
  | lam A M ihA ihM => simp only [subst, upSubst_var, ihA, ihM]
  | pi A B ihA ihB => simp only [subst, upSubst_var, ihA, ihB]

theorem ren_eq_subst (ρ : ℕ → ℕ) (t : LPiTerm Const) :
    ren ρ t = subst (fun i ↦ .var (ρ i)) t := by
  induction t generalizing ρ with
  | sort _ => rfl
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [ren, subst, ihM, ihN]
  | lam A M ihA ihM =>
    simp only [ren, subst, ihA, ihM]
    congr 1
    apply subst_congr
    intro i; cases i <;> rfl
  | pi A B ihA ihB =>
    simp only [ren, subst, ihA, ihB]
    congr 1
    apply subst_congr
    intro i; cases i <;> rfl

theorem subst_ren (σ : ℕ → LPiTerm Const) (ρ : ℕ → ℕ) (t : LPiTerm Const) :
    subst σ (ren ρ t) = subst (fun i ↦ σ (ρ i)) t := by
  induction t generalizing σ ρ with
  | sort _ => rfl
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [ren, subst, ihM, ihN]
  | lam A M ihA ihM =>
    simp only [ren, subst, ihA, ihM]
    congr 1
    apply subst_congr
    intro i; cases i <;> rfl
  | pi A B ihA ihB =>
    simp only [ren, subst, ihA, ihB]
    congr 1
    apply subst_congr
    intro i; cases i <;> rfl

theorem ren_subst (ρ : ℕ → ℕ) (σ : ℕ → LPiTerm Const) (t : LPiTerm Const) :
    ren ρ (subst σ t) = subst (fun i ↦ ren ρ (σ i)) t := by
  induction t generalizing ρ σ with
  | sort _ => rfl
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [ren, subst, ihM, ihN]
  | lam A M ihA ihM =>
    simp only [ren, subst, ihA, ihM]
    congr 1
    apply subst_congr
    intro i
    cases i with
    | zero => rfl
    | succ n =>
      simp only [upSubst, shift, ren_comp]
      apply ren_congr
      intro j; rfl
  | pi A B ihA ihB =>
    simp only [ren, subst, ihA, ihB]
    congr 1
    apply subst_congr
    intro i
    cases i with
    | zero => rfl
    | succ n =>
      simp only [upSubst, shift, ren_comp]
      apply ren_congr
      intro j; rfl

theorem subst_subst (τ σ : ℕ → LPiTerm Const) (t : LPiTerm Const) :
    subst τ (subst σ t) = subst (fun i ↦ subst τ (σ i)) t := by
  induction t generalizing τ σ with
  | sort _ => rfl
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [subst, ihM, ihN]
  | lam A M ihA ihM =>
    simp only [subst, ihA, ihM]
    congr 1
    apply subst_congr
    intro i
    cases i with
    | zero => rfl
    | succ n => simp only [upSubst, shift, subst_ren, ren_subst]
  | pi A B ihA ihB =>
    simp only [subst, ihA, ihB]
    congr 1
    apply subst_congr
    intro i
    cases i with
    | zero => rfl
    | succ n => simp only [upSubst, shift, subst_ren, ren_subst]

@[simp] theorem subst0_shift1 (u t : LPiTerm Const) : subst0 u (shift 1 t) = t := by
  simp only [subst0, shift, subst_ren]
  exact (subst_congr (fun _ ↦ rfl) t).trans (subst_var t)

theorem subst_subst0 (σ : ℕ → LPiTerm Const) (u t : LPiTerm Const) :
    subst σ (subst0 u t) = subst0 (subst σ u) (subst (upSubst σ) t) := by
  simp only [subst0, subst_subst]
  apply subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ n =>
    simp only [consSubst, upSubst, shift, subst_ren]
    exact (subst_var (σ n)).symm

theorem ren_subst0 (ρ : ℕ → ℕ) (u t : LPiTerm Const) :
    ren ρ (subst0 u t) = subst0 (ren ρ u) (ren (upRen ρ) t) := by
  simp only [subst0, ren_subst, subst_ren]
  apply subst_congr
  intro i
  cases i <;> rfl

theorem ren_arr (ρ : ℕ → ℕ) (A B : LPiTerm Const) :
    ren ρ (arr A B) = arr (ren ρ A) (ren ρ B) := by
  simp only [arr, ren, shift, ren_comp]
  rfl

theorem ren_upRen_shift1 (ρ : ℕ → ℕ) (t : LPiTerm Const) :
    ren (upRen ρ) (shift 1 t) = shift 1 (ren ρ t) := by
  simp only [shift, ren_comp]
  apply ren_congr
  intro j; rfl

theorem subst_upSubst_shift1 (σ : ℕ → LPiTerm Const) (t : LPiTerm Const) :
    subst (upSubst σ) (shift 1 t) = shift 1 (subst σ t) := by
  simp only [shift, subst_ren, ren_subst]
  rfl

theorem shift_arr (k : ℕ) (A B : LPiTerm Const) :
    shift k (arr A B) = arr (shift k A) (shift k B) := by
  simp only [arr, shift, ren, ren_comp]
  rfl

theorem subst_arr (σ : ℕ → LPiTerm Const) (A B : LPiTerm Const) :
    subst σ (arr A B) = arr (subst σ A) (subst σ B) := by
  simp only [arr, subst, shift, subst_ren, ren_subst]
  rfl

theorem subst0_arr (u A B : LPiTerm Const) :
    subst0 u (arr A B) = arr (subst0 u A) (subst0 u B) :=
  subst_arr (consSubst u .var) A B

/-- Terms agreeing on all free variables produce equal renamings. -/
theorem ren_eq_of_not_hasFreeVar {t : LPiTerm Const} {ρ₁ ρ₂ : ℕ → ℕ}
    (h : ∀ k, hasFreeVar k t → ρ₁ k = ρ₂ k) : ren ρ₁ t = ren ρ₂ t := by
  induction t generalizing ρ₁ ρ₂ with
  | sort _ => rfl
  | const _ => rfl
  | var n => exact congrArg LPiTerm.var (h n rfl)
  | app M N ihM ihN =>
    simp only [ren]
    exact congrArg₂ LPiTerm.app
      (ihM (fun k hk ↦ h k (Or.inl hk)))
      (ihN (fun k hk ↦ h k (Or.inr hk)))
  | lam A M ihA ihM =>
    simp only [ren]
    refine congrArg₂ LPiTerm.lam (ihA (fun k hk ↦ h k (Or.inl hk))) (ihM ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (h n (Or.inr hk))
  | pi A B ihA ihB =>
    simp only [ren]
    refine congrArg₂ LPiTerm.pi (ihA (fun k hk ↦ h k (Or.inl hk))) (ihB ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (h n (Or.inr hk))

/-- Terms agreeing on all free variables produce equal substitutions. -/
theorem subst_eq_of_not_hasFreeVar {t : LPiTerm Const} {σ₁ σ₂ : ℕ → LPiTerm Const}
    (h : ∀ k, hasFreeVar k t → σ₁ k = σ₂ k) : subst σ₁ t = subst σ₂ t := by
  induction t generalizing σ₁ σ₂ with
  | sort _ => rfl
  | const _ => rfl
  | var n => exact h n rfl
  | app M N ihM ihN =>
    simp only [subst]
    exact congrArg₂ LPiTerm.app
      (ihM (fun k hk ↦ h k (Or.inl hk)))
      (ihN (fun k hk ↦ h k (Or.inr hk)))
  | lam A M ihA ihM =>
    simp only [subst]
    refine congrArg₂ LPiTerm.lam (ihA (fun k hk ↦ h k (Or.inl hk))) (ihM ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ n => exact congrArg (shift 1) (h n (Or.inr hk))
  | pi A B ihA ihB =>
    simp only [subst]
    refine congrArg₂ LPiTerm.pi (ihA (fun k hk ↦ h k (Or.inl hk))) (ihB ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ n => exact congrArg (shift 1) (h n (Or.inr hk))

/-- Renaming leaves closed terms unchanged. -/
theorem ren_of_closed {t : LPiTerm Const} (hc : Closed t) (ρ : ℕ → ℕ) : ren ρ t = t :=
  (ren_eq_of_not_hasFreeVar (fun k hk ↦ (hc k hk).elim) (ρ₂ := id)).trans (ren_id t)

/-- Substitution leaves closed terms unchanged. -/
theorem subst_of_closed {t : LPiTerm Const} (hc : Closed t) (σ : ℕ → LPiTerm Const) :
    subst σ t = t :=
  (subst_eq_of_not_hasFreeVar (fun k hk ↦ (hc k hk).elim) (σ₂ := .var)).trans (subst_var t)

end LPiTerm

/-! ### Context Lookup -/

/-- De Bruijn context lookup for `λΠ` local contexts. -/
def lpiCtxLookup {Const : Type u} (Γ : LPiCtx Const) (i : ℕ) (A : LPiTerm Const) : Prop :=
  ∃ B, Γ[i]? = some B ∧ A = LPiTerm.shift (i + 1) B

theorem lpiCtxLookup_iff {Const : Type u} (Γ : LPiCtx Const) (i : ℕ) (A : LPiTerm Const) :
    lpiCtxLookup Γ i A ↔ ∃ B, Γ[i]? = some B ∧ A = LPiTerm.shift (i + 1) B :=
  Iff.rfl

@[simp] theorem lpiCtxLookup_nil_iff {Const : Type u} (i : ℕ) (A : LPiTerm Const) :
    lpiCtxLookup ([] : LPiCtx Const) i A ↔ False := by
  simp [lpiCtxLookup]

theorem lpiCtxLookup_cons_zero_iff {Const : Type u} (B : LPiTerm Const) (Γ : LPiCtx Const)
    (A : LPiTerm Const) :
    lpiCtxLookup (B :: Γ) 0 A ↔ A = LPiTerm.shift 1 B := by
  simp [lpiCtxLookup]

theorem lpiCtxLookup_cons_succ_iff {Const : Type u} (B : LPiTerm Const) (Γ : LPiCtx Const)
    (i : ℕ) (A : LPiTerm Const) :
    lpiCtxLookup (B :: Γ) (i + 1) A ↔ ∃ C, lpiCtxLookup Γ i C ∧ A = LPiTerm.shift 1 C := by
  constructor
  · rintro ⟨C, hget, rfl⟩
    refine ⟨LPiTerm.shift (i + 1) C, ⟨C, hget, rfl⟩, ?_⟩
    rw [LPiTerm.shift_shift]
  · rintro ⟨C, ⟨D, hget, rfl⟩, rfl⟩
    refine ⟨D, hget, ?_⟩
    rw [LPiTerm.shift_shift]

theorem lpiCtxLookup_zero {Const : Type u} (Γ : LPiCtx Const) (A : LPiTerm Const) :
    lpiCtxLookup (A :: Γ) 0 (LPiTerm.shift 1 A) :=
  ⟨A, rfl, rfl⟩

theorem lpiCtxLookup_succ {Const : Type u} {Γ : LPiCtx Const} {i : ℕ} {A B : LPiTerm Const}
    (h : lpiCtxLookup Γ i A) :
    lpiCtxLookup (B :: Γ) (i + 1) (LPiTerm.shift 1 A) := by
  rw [lpiCtxLookup_cons_succ_iff]
  exact ⟨A, h, rfl⟩

theorem lpiCtxLookup_unique {Const : Type u} {Γ : LPiCtx Const} {i : ℕ} {A₁ A₂ : LPiTerm Const}
    (h₁ : lpiCtxLookup Γ i A₁) (h₂ : lpiCtxLookup Γ i A₂) : A₁ = A₂ := by
  rcases h₁ with ⟨B₁, hg₁, rfl⟩
  rcases h₂ with ⟨B₂, hg₂, rfl⟩
  rw [hg₁] at hg₂
  injection hg₂ with hB
  rw [hB]

/-! ### Signatures, Rewrite Rules, and Reduction Relations -/

/-- A `λΠ` signature `Σ` assigning a closed type to each constant, with an acyclicity rank
supporting both finite `λΠ` contexts and arbitrary (possibly infinite) sort signatures `Σ_S`. -/
@[ext]
structure LPiSig (Const : Type u) where
  /-- Type assigned to each signature constant. -/
  ty : Const → LPiTerm Const
  /-- Acyclicity rank witnessing that `ty c` only depends on strictly earlier constants. -/
  rank : Const → ℕ

/-- A rewrite rule `[Δ] M ⇝ N` with `FV(N) ⊆ FV(M)` (Section 3, `main.tex:435-436`). -/
@[ext]
structure RewriteRule (Const : Type u) where
  /-- Pattern variable context `Δ`. -/
  ctx : LPiCtx Const
  /-- Left-hand side `M`. -/
  lhs : LPiTerm Const
  /-- Right-hand side `N`. -/
  rhs : LPiTerm Const
  /-- Free-variable inclusion `FV(N) ⊆ FV(M)`. -/
  fv_subset : ∀ k, LPiTerm.hasFreeVar k rhs → LPiTerm.hasFreeVar k lhs

/-- Single-step full β-reduction on `λΠ` terms (`M ⟶_β N`). -/
inductive LPiBetaStep {Const : Type u} : LPiTerm Const → LPiTerm Const → Prop where
  /-- Head β-contraction `(λ x : A. M) N ⟶_β M[x \ N]`. -/
  | beta (A M N : LPiTerm Const) :
      LPiBetaStep (.app (.lam A M) N) (LPiTerm.subst0 N M)
  /-- Left application congruence. -/
  | appL {M M' N : LPiTerm Const} : LPiBetaStep M M' → LPiBetaStep (.app M N) (.app M' N)
  /-- Right application congruence. -/
  | appR {M N N' : LPiTerm Const} : LPiBetaStep N N' → LPiBetaStep (.app M N) (.app M N')
  /-- Domain congruence under `λ`. -/
  | lamL {A A' M : LPiTerm Const} : LPiBetaStep A A' → LPiBetaStep (.lam A M) (.lam A' M)
  /-- Body congruence under `λ`. -/
  | lamR {A M M' : LPiTerm Const} : LPiBetaStep M M' → LPiBetaStep (.lam A M) (.lam A M')
  /-- Domain congruence under `Π`. -/
  | piL {A A' B : LPiTerm Const} : LPiBetaStep A A' → LPiBetaStep (.pi A B) (.pi A' B)
  /-- Codomain congruence under `Π`. -/
  | piR {A B B' : LPiTerm Const} : LPiBetaStep B B' → LPiBetaStep (.pi A B) (.pi A B')

/-- Reflexive-transitive closure of β-reduction on `λΠ` terms (`M ⟶_β* N`). -/
abbrev LPiBetaStar {Const : Type u} : LPiTerm Const → LPiTerm Const → Prop :=
  Relation.ReflTransGen (@LPiBetaStep Const)

/-- Single-step rewrite reduction `⟶_R` induced by a rule set `R` (`main.tex:437-440`). -/
inductive LPiStepR {Const : Type u} (R : Set (RewriteRule Const)) :
    LPiTerm Const → LPiTerm Const → Prop where
  /-- Root rule instantiation `σ(M) ⟶_R σ(N)` for `[Δ] M ⇝ N ∈ R`. -/
  | rule {r : RewriteRule Const} (hr : r ∈ R) (σ : ℕ → LPiTerm Const) :
      LPiStepR R (LPiTerm.subst σ r.lhs) (LPiTerm.subst σ r.rhs)
  /-- Left application congruence. -/
  | appL {M M' N : LPiTerm Const} : LPiStepR R M M' → LPiStepR R (.app M N) (.app M' N)
  /-- Right application congruence. -/
  | appR {M N N' : LPiTerm Const} : LPiStepR R N N' → LPiStepR R (.app M N) (.app M N')
  /-- Domain congruence under `λ`. -/
  | lamL {A A' M : LPiTerm Const} : LPiStepR R A A' → LPiStepR R (.lam A M) (.lam A' M)
  /-- Body congruence under `λ`. -/
  | lamR {A M M' : LPiTerm Const} : LPiStepR R M M' → LPiStepR R (.lam A M) (.lam A M')
  /-- Domain congruence under `Π`. -/
  | piL {A A' B : LPiTerm Const} : LPiStepR R A A' → LPiStepR R (.pi A B) (.pi A' B)
  /-- Codomain congruence under `Π`. -/
  | piR {A B B' : LPiTerm Const} : LPiStepR R B B' → LPiStepR R (.pi A B) (.pi A B')

/-- Combined single-step reduction `⟶_{βR} = ⟶_β ∪ ⟶_R` (`main.tex:440-441`). -/
def LPiStepBetaR {Const : Type u} (R : Set (RewriteRule Const))
    (M N : LPiTerm Const) : Prop :=
  LPiBetaStep M N ∨ LPiStepR R M N

theorem lpiStepBetaR_iff {Const : Type u} (R : Set (RewriteRule Const))
    (M N : LPiTerm Const) :
    LPiStepBetaR R M N ↔ LPiBetaStep M N ∨ LPiStepR R M N :=
  Iff.rfl

theorem LPiStepBetaR.of_beta {Const : Type u} {R : Set (RewriteRule Const)}
    {M N : LPiTerm Const} (h : LPiBetaStep M N) : LPiStepBetaR R M N :=
  Or.inl h

theorem LPiStepBetaR.of_r {Const : Type u} {R : Set (RewriteRule Const)}
    {M N : LPiTerm Const} (h : LPiStepR R M N) : LPiStepBetaR R M N :=
  Or.inr h

/-- Reflexive-transitive closure `⟶_{βR}*`. -/
abbrev LPiBetaRStar {Const : Type u} (R : Set (RewriteRule Const)) :
    LPiTerm Const → LPiTerm Const → Prop :=
  Relation.ReflTransGen (LPiStepBetaR R)

/-- Equivalence closure `≡_{βR}` (`main.tex:443-444`). -/
abbrev LPiBetaRConv {Const : Type u} (R : Set (RewriteRule Const)) :
    LPiTerm Const → LPiTerm Const → Prop :=
  Relation.EqvGen (LPiStepBetaR R)

/-! ### Typing Rules of `λΠ/(Σ, R)` (Figure 2, `fig:typing-rules-lpimod`, `main.tex:459-503`) -/

mutual
  /-- Local context well-formedness `WF_{λΠ/(Σ, R)}(Γ)` (Figure 2, `main.tex:461-467`). -/
  inductive LPiModWF {Const : Type u} (Sig : LPiSig Const) (R : Set (RewriteRule Const)) :
      LPiCtx Const → Prop where
    | empty : LPiModWF Sig R []
    | decl {Γ : LPiCtx Const} {A : LPiTerm Const} {s : LPiSort} :
        LPiModHasType Sig R Γ A (.sort s) → LPiModWF Sig R (A :: Γ)

  /-- Typing judgment `Γ ⊢_{λΠ/(Σ, R)} M : A` (Figure 2, `main.tex:469-499`). -/
  inductive LPiModHasType {Const : Type u} (Sig : LPiSig Const) (R : Set (RewriteRule Const)) :
      LPiCtx Const → LPiTerm Const → LPiTerm Const → Prop where
    | var {Γ : LPiCtx Const} {i : ℕ} {A : LPiTerm Const} :
        LPiModWF Sig R Γ → lpiCtxLookup Γ i A → LPiModHasType Sig R Γ (.var i) A
    | const {Γ : LPiCtx Const} (c : Const) :
        LPiModWF Sig R Γ → LPiModHasType Sig R Γ (.const c) (Sig.ty c)
    | sort {Γ : LPiCtx Const} {s₁ s₂ : LPiSort} :
        LPiModWF Sig R Γ → lpiAx s₁ s₂ → LPiModHasType Sig R Γ (.sort s₁) (.sort s₂)
    | pi {Γ : LPiCtx Const} {A B : LPiTerm Const} {s₁ s₂ s₃ : LPiSort} :
        LPiModHasType Sig R Γ A (.sort s₁) →
        LPiModHasType Sig R (A :: Γ) B (.sort s₂) →
        lpiRule s₁ s₂ s₃ →
        LPiModHasType Sig R Γ (.pi A B) (.sort s₃)
    | lam {Γ : LPiCtx Const} {A M B : LPiTerm Const} {s : LPiSort} :
        LPiModHasType Sig R (A :: Γ) M B →
        LPiModHasType Sig R Γ (.pi A B) (.sort s) →
        LPiModHasType Sig R Γ (.lam A M) (.pi A B)
    | app {Γ : LPiCtx Const} {M N A B : LPiTerm Const} :
        LPiModHasType Sig R Γ M (.pi A B) →
        LPiModHasType Sig R Γ N A →
        LPiModHasType Sig R Γ (.app M N) (LPiTerm.subst0 N B)
    | conv {Γ : LPiCtx Const} {M A B : LPiTerm Const} {s : LPiSort} :
        LPiModHasType Sig R Γ M A →
        LPiModHasType Sig R Γ B (.sort s) →
        LPiBetaRConv R A B →
        LPiModHasType Sig R Γ M B
end

/-- Induction principle for `LPiModHasType` derivations (ignoring `LPiModWF` subproofs). -/
theorem LPiModHasType.ind {Const : Type u} {Sig : LPiSig Const} {R : Set (RewriteRule Const)}
    {motive : ∀ (Γ : LPiCtx Const) (M A : LPiTerm Const), LPiModHasType Sig R Γ M A → Prop}
    (var : ∀ {Γ i A} (hwf : LPiModWF Sig R Γ) (hl : lpiCtxLookup Γ i A),
      motive Γ (.var i) A (.var hwf hl))
    (const : ∀ {Γ} (c : Const) (hwf : LPiModWF Sig R Γ),
      motive Γ (.const c) (Sig.ty c) (.const c hwf))
    (sort : ∀ {Γ s₁ s₂} (hwf : LPiModWF Sig R Γ) (hax : lpiAx s₁ s₂),
      motive Γ (.sort s₁) (.sort s₂) (.sort hwf hax))
    (pi : ∀ {Γ A B s₁ s₂ s₃} (hA : LPiModHasType Sig R Γ A (.sort s₁))
      (hB : LPiModHasType Sig R (A :: Γ) B (.sort s₂)) (hr : lpiRule s₁ s₂ s₃),
      motive Γ A (.sort s₁) hA → motive (A :: Γ) B (.sort s₂) hB →
      motive Γ (.pi A B) (.sort s₃) (.pi hA hB hr))
    (lam : ∀ {Γ A M B s} (hM : LPiModHasType Sig R (A :: Γ) M B)
      (hPi : LPiModHasType Sig R Γ (.pi A B) (.sort s)),
      motive (A :: Γ) M B hM → motive Γ (.pi A B) (.sort s) hPi →
      motive Γ (.lam A M) (.pi A B) (.lam hM hPi))
    (app : ∀ {Γ M N A B} (hM : LPiModHasType Sig R Γ M (.pi A B))
      (hN : LPiModHasType Sig R Γ N A),
      motive Γ M (.pi A B) hM → motive Γ N A hN →
      motive Γ (.app M N) (LPiTerm.subst0 N B) (.app hM hN))
    (conv : ∀ {Γ M A B s} (hM : LPiModHasType Sig R Γ M A)
      (hB : LPiModHasType Sig R Γ B (.sort s)) (hc : LPiBetaRConv R A B),
      motive Γ M A hM → motive Γ B (.sort s) hB →
      motive Γ M B (.conv hM hB hc))
    {Γ : LPiCtx Const} {M A : LPiTerm Const} (h : LPiModHasType Sig R Γ M A) :
    motive Γ M A h :=
  @LPiModHasType.rec Const Sig R (fun _ _ ↦ True) motive
    trivial (fun _ _ ↦ trivial)
    (fun hwf hl _ ↦ var hwf hl)
    (fun c hwf _ ↦ const c hwf)
    (fun hwf hax _ ↦ sort hwf hax)
    (fun hA hB hr ihA ihB ↦ pi hA hB hr ihA ihB)
    (fun hM hPi ihM ihPi ↦ lam hM hPi ihM ihPi)
    (fun hM hN ihM ihN ↦ app hM hN ihM ihN)
    (fun hM hB hc ihM ihB ↦ conv hM hB hc ihM ihB)
    Γ M A h

/-- Well-formedness of a `λΠ` signature `Σ`: every constant has a closed type built only from
strictly lower-ranked constants and well-sorted in pure `λΠ` (`R = ∅`). -/
def LPiSigWF {Const : Type u} (Sig : LPiSig Const) : Prop :=
  ∀ c : Const,
    LPiTerm.Closed (Sig.ty c) ∧
    LPiTerm.usesOnlyConst (fun c' ↦ Sig.rank c' < Sig.rank c) (Sig.ty c) ∧
    ∃ s : LPiSort, LPiModHasType Sig ∅ [] (Sig.ty c) (.sort s)

theorem lpiSigWF_iff {Const : Type u} (Sig : LPiSig Const) :
    LPiSigWF Sig ↔
      ∀ c : Const,
        LPiTerm.Closed (Sig.ty c) ∧
        LPiTerm.usesOnlyConst (fun c' ↦ Sig.rank c' < Sig.rank c) (Sig.ty c) ∧
        ∃ s : LPiSort, LPiModHasType Sig ∅ [] (Sig.ty c) (.sort s) :=
  Iff.rfl

/-- A rewrite rule `[Δ] M ⇝ N` is *well-typed in `Σ`* when there exists `A` such that
`Σ, Δ ⊢_{λΠ} M : A` and `Σ, Δ ⊢_{λΠ} N : A` (Section 3, `main.tex:445-449`). -/
def WellTypedRule {Const : Type u} (Sig : LPiSig Const) (r : RewriteRule Const) : Prop :=
  ∃ A : LPiTerm Const,
    LPiModHasType Sig ∅ r.ctx r.lhs A ∧ LPiModHasType Sig ∅ r.ctx r.rhs A

theorem wellTypedRule_iff {Const : Type u} (Sig : LPiSig Const) (r : RewriteRule Const) :
    WellTypedRule Sig r ↔
      ∃ A : LPiTerm Const,
        LPiModHasType Sig ∅ r.ctx r.lhs A ∧ LPiModHasType Sig ∅ r.ctx r.rhs A :=
  Iff.rfl

/-! ### Reduction Stability Under Renaming, Substitution, and Contexts -/

section ReductionLemmas

variable {Const : Type u} {R : Set (RewriteRule Const)}

theorem LPiBetaStep.ren (ρ : ℕ → ℕ) {M N : LPiTerm Const} (h : LPiBetaStep M N) :
    LPiBetaStep (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) := by
  induction h generalizing ρ with
  | beta A M N =>
    rw [LPiTerm.ren_subst0]
    exact .beta _ _ _
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)
  | lamL _ ih => exact .lamL (ih ρ)
  | lamR _ ih => exact .lamR (ih (LPiTerm.upRen ρ))
  | piL _ ih => exact .piL (ih ρ)
  | piR _ ih => exact .piR (ih (LPiTerm.upRen ρ))

theorem LPiBetaStar.ren (ρ : ℕ → ℕ) {M N : LPiTerm Const} (h : LPiBetaStar M N) :
    LPiBetaStar (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) :=
  h.lift (LPiTerm.ren ρ) (fun _ _ hs ↦ hs.ren ρ)

theorem LPiBetaStep.subst (σ : ℕ → LPiTerm Const) {M N : LPiTerm Const} (h : LPiBetaStep M N) :
    LPiBetaStep (LPiTerm.subst σ M) (LPiTerm.subst σ N) := by
  induction h generalizing σ with
  | beta A M N =>
    rw [LPiTerm.subst_subst0]
    exact .beta _ _ _
  | appL _ ih => exact .appL (ih σ)
  | appR _ ih => exact .appR (ih σ)
  | lamL _ ih => exact .lamL (ih σ)
  | lamR _ ih => exact .lamR (ih (LPiTerm.upSubst σ))
  | piL _ ih => exact .piL (ih σ)
  | piR _ ih => exact .piR (ih (LPiTerm.upSubst σ))

theorem LPiBetaStar.subst (σ : ℕ → LPiTerm Const) {M N : LPiTerm Const} (h : LPiBetaStar M N) :
    LPiBetaStar (LPiTerm.subst σ M) (LPiTerm.subst σ N) :=
  h.lift (LPiTerm.subst σ) (fun _ _ hs ↦ hs.subst σ)

theorem LPiBetaStar.app {M M' N N' : LPiTerm Const}
    (hM : LPiBetaStar M M') (hN : LPiBetaStar N N') :
    LPiBetaStar (.app M N) (.app M' N') :=
  (hM.lift (fun t ↦ LPiTerm.app t N) (fun _ _ h ↦ LPiBetaStep.appL h)).trans
    (hN.lift (fun t ↦ LPiTerm.app M' t) (fun _ _ h ↦ LPiBetaStep.appR h))

theorem LPiBetaStar.lam {A A' M M' : LPiTerm Const}
    (hA : LPiBetaStar A A') (hM : LPiBetaStar M M') :
    LPiBetaStar (.lam A M) (.lam A' M') :=
  (hA.lift (fun t ↦ LPiTerm.lam t M) (fun _ _ h ↦ LPiBetaStep.lamL h)).trans
    (hM.lift (fun t ↦ LPiTerm.lam A' t) (fun _ _ h ↦ LPiBetaStep.lamR h))

theorem LPiBetaStar.pi {A A' B B' : LPiTerm Const}
    (hA : LPiBetaStar A A') (hB : LPiBetaStar B B') :
    LPiBetaStar (.pi A B) (.pi A' B') :=
  (hA.lift (fun t ↦ LPiTerm.pi t B) (fun _ _ h ↦ LPiBetaStep.piL h)).trans
    (hB.lift (fun t ↦ LPiTerm.pi A' t) (fun _ _ h ↦ LPiBetaStep.piR h))

theorem LPiStepR.ren (ρ : ℕ → ℕ) {M N : LPiTerm Const} (h : LPiStepR R M N) :
    LPiStepR R (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) := by
  induction h generalizing ρ with
  | rule hr σ =>
    rw [LPiTerm.ren_subst, LPiTerm.ren_subst]
    exact .rule hr (fun i ↦ LPiTerm.ren ρ (σ i))
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)
  | lamL _ ih => exact .lamL (ih ρ)
  | lamR _ ih => exact .lamR (ih (LPiTerm.upRen ρ))
  | piL _ ih => exact .piL (ih ρ)
  | piR _ ih => exact .piR (ih (LPiTerm.upRen ρ))

theorem LPiStepR.subst (σ : ℕ → LPiTerm Const) {M N : LPiTerm Const} (h : LPiStepR R M N) :
    LPiStepR R (LPiTerm.subst σ M) (LPiTerm.subst σ N) := by
  induction h generalizing σ with
  | rule hr τ =>
    rw [LPiTerm.subst_subst, LPiTerm.subst_subst]
    exact .rule hr (fun i ↦ LPiTerm.subst σ (τ i))
  | appL _ ih => exact .appL (ih σ)
  | appR _ ih => exact .appR (ih σ)
  | lamL _ ih => exact .lamL (ih σ)
  | lamR _ ih => exact .lamR (ih (LPiTerm.upSubst σ))
  | piL _ ih => exact .piL (ih σ)
  | piR _ ih => exact .piR (ih (LPiTerm.upSubst σ))

theorem LPiStepBetaR.ren (ρ : ℕ → ℕ) {M N : LPiTerm Const} (h : LPiStepBetaR R M N) :
    LPiStepBetaR R (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) :=
  h.elim (fun hb ↦ Or.inl (hb.ren ρ)) (fun hr ↦ Or.inr (hr.ren ρ))

theorem LPiStepBetaR.subst (σ : ℕ → LPiTerm Const) {M N : LPiTerm Const}
    (h : LPiStepBetaR R M N) :
    LPiStepBetaR R (LPiTerm.subst σ M) (LPiTerm.subst σ N) :=
  h.elim (fun hb ↦ Or.inl (hb.subst σ)) (fun hr ↦ Or.inr (hr.subst σ))

theorem LPiStepBetaR.mono {R₁ R₂ : Set (RewriteRule Const)} (hsub : R₁ ⊆ R₂)
    {M N : LPiTerm Const} (h : LPiStepBetaR R₁ M N) : LPiStepBetaR R₂ M N := by
  rcases h with hb | hr
  · exact Or.inl hb
  · right
    induction hr with
    | rule hmem σ => exact .rule (hsub hmem) σ
    | appL _ ih => exact .appL ih
    | appR _ ih => exact .appR ih
    | lamL _ ih => exact .lamL ih
    | lamR _ ih => exact .lamR ih
    | piL _ ih => exact .piL ih
    | piR _ ih => exact .piR ih

theorem LPiStepBetaR.appL {M M' N : LPiTerm Const} (h : LPiStepBetaR R M M') :
    LPiStepBetaR R (.app M N) (.app M' N) :=
  h.elim (fun hb ↦ Or.inl (.appL hb)) (fun hr ↦ Or.inr (.appL hr))

theorem LPiStepBetaR.appR {M N N' : LPiTerm Const} (h : LPiStepBetaR R N N') :
    LPiStepBetaR R (.app M N) (.app M N') :=
  h.elim (fun hb ↦ Or.inl (.appR hb)) (fun hr ↦ Or.inr (.appR hr))

theorem LPiStepBetaR.lamL {A A' M : LPiTerm Const} (h : LPiStepBetaR R A A') :
    LPiStepBetaR R (.lam A M) (.lam A' M) :=
  h.elim (fun hb ↦ Or.inl (.lamL hb)) (fun hr ↦ Or.inr (.lamL hr))

theorem LPiStepBetaR.lamR {A M M' : LPiTerm Const} (h : LPiStepBetaR R M M') :
    LPiStepBetaR R (.lam A M) (.lam A M') :=
  h.elim (fun hb ↦ Or.inl (.lamR hb)) (fun hr ↦ Or.inr (.lamR hr))

theorem LPiStepBetaR.piL {A A' B : LPiTerm Const} (h : LPiStepBetaR R A A') :
    LPiStepBetaR R (.pi A B) (.pi A' B) :=
  h.elim (fun hb ↦ Or.inl (.piL hb)) (fun hr ↦ Or.inr (.piL hr))

theorem LPiStepBetaR.piR {A B B' : LPiTerm Const} (h : LPiStepBetaR R B B') :
    LPiStepBetaR R (.pi A B) (.pi A B') :=
  h.elim (fun hb ↦ Or.inl (.piR hb)) (fun hr ↦ Or.inr (.piR hr))

theorem LPiBetaRStar.of_betaStar {M N : LPiTerm Const} (h : LPiBetaStar M N) :
    LPiBetaRStar R M N := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (Or.inl hs)

theorem LPiBetaRStar.ren (ρ : ℕ → ℕ) {M N : LPiTerm Const} (h : LPiBetaRStar R M N) :
    LPiBetaRStar R (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) :=
  h.lift (LPiTerm.ren ρ) (fun _ _ hs ↦ hs.ren ρ)

theorem LPiBetaRStar.subst (σ : ℕ → LPiTerm Const) {M N : LPiTerm Const}
    (h : LPiBetaRStar R M N) :
    LPiBetaRStar R (LPiTerm.subst σ M) (LPiTerm.subst σ N) :=
  h.lift (LPiTerm.subst σ) (fun _ _ hs ↦ hs.subst σ)

theorem LPiBetaRStar.app {M M' N N' : LPiTerm Const}
    (hM : LPiBetaRStar R M M') (hN : LPiBetaRStar R N N') :
    LPiBetaRStar R (.app M N) (.app M' N') :=
  (hM.lift (fun t ↦ LPiTerm.app t N) (fun _ _ h ↦ LPiStepBetaR.appL h)).trans
    (hN.lift (fun t ↦ LPiTerm.app M' t) (fun _ _ h ↦ LPiStepBetaR.appR h))

theorem LPiBetaRStar.lam {A A' M M' : LPiTerm Const}
    (hA : LPiBetaRStar R A A') (hM : LPiBetaRStar R M M') :
    LPiBetaRStar R (.lam A M) (.lam A' M') :=
  (hA.lift (fun t ↦ LPiTerm.lam t M) (fun _ _ h ↦ LPiStepBetaR.lamL h)).trans
    (hM.lift (fun t ↦ LPiTerm.lam A' t) (fun _ _ h ↦ LPiStepBetaR.lamR h))

theorem LPiBetaRStar.pi {A A' B B' : LPiTerm Const}
    (hA : LPiBetaRStar R A A') (hB : LPiBetaRStar R B B') :
    LPiBetaRStar R (.pi A B) (.pi A' B') :=
  (hA.lift (fun t ↦ LPiTerm.pi t B) (fun _ _ h ↦ LPiStepBetaR.piL h)).trans
    (hB.lift (fun t ↦ LPiTerm.pi A' t) (fun _ _ h ↦ LPiStepBetaR.piR h))

theorem LPiBetaRConv.of_star {M N : LPiTerm Const} (h : LPiBetaRStar R M N) :
    LPiBetaRConv R M N := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

theorem LPiBetaRConv.mono {R₁ R₂ : Set (RewriteRule Const)} (hsub : R₁ ⊆ R₂)
    {M N : LPiTerm Const} (h : LPiBetaRConv R₁ M N) : LPiBetaRConv R₂ M N := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (hr.mono hsub)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem LPiBetaRConv.ren (ρ : ℕ → ℕ) {M N : LPiTerm Const} (h : LPiBetaRConv R M N) :
    LPiBetaRConv R (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (hr.ren ρ)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem LPiBetaRConv.subst (σ : ℕ → LPiTerm Const) {M N : LPiTerm Const}
    (h : LPiBetaRConv R M N) :
    LPiBetaRConv R (LPiTerm.subst σ M) (LPiTerm.subst σ N) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (hr.subst σ)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem LPiBetaRConv.app {M M' N N' : LPiTerm Const}
    (hM : LPiBetaRConv R M M') (hN : LPiBetaRConv R N N') :
    LPiBetaRConv R (.app M N) (.app M' N') := by
  have h1 : LPiBetaRConv R (.app M N) (.app M' N) := by
    induction hM with
    | rel _ _ h => exact .rel _ _ (LPiStepBetaR.appL h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have h2 : LPiBetaRConv R (.app M' N) (.app M' N') := by
    clear h1 hM
    induction hN with
    | rel _ _ h => exact .rel _ _ (LPiStepBetaR.appR h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ h1 h2

theorem LPiBetaRConv.lam {A A' M M' : LPiTerm Const}
    (hA : LPiBetaRConv R A A') (hM : LPiBetaRConv R M M') :
    LPiBetaRConv R (.lam A M) (.lam A' M') := by
  have h1 : LPiBetaRConv R (.lam A M) (.lam A' M) := by
    induction hA with
    | rel _ _ h => exact .rel _ _ (LPiStepBetaR.lamL h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have h2 : LPiBetaRConv R (.lam A' M) (.lam A' M') := by
    clear h1 hA
    induction hM with
    | rel _ _ h => exact .rel _ _ (LPiStepBetaR.lamR h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ h1 h2

theorem LPiBetaRConv.pi {A A' B B' : LPiTerm Const}
    (hA : LPiBetaRConv R A A') (hB : LPiBetaRConv R B B') :
    LPiBetaRConv R (.pi A B) (.pi A' B') := by
  have h1 : LPiBetaRConv R (.pi A B) (.pi A' B) := by
    induction hA with
    | rel _ _ h => exact .rel _ _ (LPiStepBetaR.piL h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have h2 : LPiBetaRConv R (.pi A' B) (.pi A' B') := by
    clear h1 hA
    induction hB with
    | rel _ _ h => exact .rel _ _ (LPiStepBetaR.piR h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ h1 h2

theorem LPiBetaRConv.subst_pointwise {σ₁ σ₂ : ℕ → LPiTerm Const}
    (hσ : ∀ i, LPiBetaRConv R (σ₁ i) (σ₂ i)) (t : LPiTerm Const) :
    LPiBetaRConv R (LPiTerm.subst σ₁ t) (LPiTerm.subst σ₂ t) := by
  induction t generalizing σ₁ σ₂ with
  | sort _ => exact .refl _
  | const _ => exact .refl _
  | var n => exact hσ n
  | app M N ihM ihN => exact (ihM hσ).app (ihN hσ)
  | lam A M ihA ihM =>
    refine (ihA hσ).lam (ihM ?_)
    intro i
    cases i with
    | zero => exact .refl _
    | succ n => exact (hσ n).ren (· + 1)
  | pi A B ihA ihB =>
    refine (ihA hσ).pi (ihB ?_)
    intro i
    cases i with
    | zero => exact .refl _
    | succ n => exact (hσ n).ren (· + 1)

theorem LPiBetaRConv.subst0 {u u' t t' : LPiTerm Const}
    (hu : LPiBetaRConv R u u') (ht : LPiBetaRConv R t t') :
    LPiBetaRConv R (LPiTerm.subst0 u t) (LPiTerm.subst0 u' t') := by
  refine .trans _ _ _ (ht.subst (LPiTerm.consSubst u .var)) ?_
  apply LPiBetaRConv.subst_pointwise
  intro i
  cases i with
  | zero => exact hu
  | succ _ => exact .refl _

end ReductionLemmas

end Papers.arxiv_1504_05038
