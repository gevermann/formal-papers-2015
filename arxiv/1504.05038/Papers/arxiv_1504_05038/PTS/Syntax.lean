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
public import Mathlib.Logic.Relation
import Cslib.Foundations.Relation.Confluence

/-!
# Pure Type Systems: Specifications, Syntax, Substitution, and Confluence

This module defines Pure Type System (PTS) specifications (Section 2 of Assaf, `arXiv:1504.05038`),
de Bruijn term syntax, parallel renaming and substitution with fusion laws, single-step and
multi-step β-reduction, β-conversion, Takahashi's complete-development proof of β-confluence,
and product compatibility.

## Main definitions

* `Papers.arxiv_1504_05038.PTSSpec`: a PTS specification `S = (Sort, axiom, rule)`.
* `Papers.arxiv_1504_05038.PTSSpec.IsFunctional`, `IsFull`, `IsTopSort`, `IsCompletion`.
* `Papers.arxiv_1504_05038.PTSTerm`: de Bruijn terms of a PTS.
* `Papers.arxiv_1504_05038.PTSBetaStep`, `PTSBetaStar`, `PTSBetaConv`: β-reduction and
  β-conversion.

## Main results

* `Papers.arxiv_1504_05038.pts_beta_confluent`: confluence of β-reduction on PTS terms
  (Section 2, Confluence, `main.tex:384-388`).
* `Papers.arxiv_1504_05038.pts_product_compatibility`: product compatibility for β-conversion
  (Section 2, Product compatibility, `main.tex:390-393`).
-/

public section

namespace Papers.arxiv_1504_05038

universe u v

/-! ### PTS Specifications -/

/-- A Pure Type System (PTS) specification `S = (Sort, axiom, rule)` (Section 2,
`main.tex:247-264`). -/
@[ext]
structure PTSSpec (Srt : Type u) where
  /-- Typing axioms `(s₁ : s₂) ∈ A`. -/
  ax : Srt → Srt → Prop
  /-- Product formation rules `(s₁, s₂, s₃) ∈ R`. -/
  rule : Srt → Srt → Srt → Prop

namespace PTSSpec

variable {Srt : Type u}

/-- A PTS specification is *functional* if both `ax` and `rule` are functional relations
(Section 2, `main.tex:258-261`). -/
def IsFunctional (S : PTSSpec Srt) : Prop :=
  (∀ s₁ s₂ s₂', S.ax s₁ s₂ → S.ax s₁ s₂' → s₂ = s₂') ∧
  (∀ s₁ s₂ s₃ s₃', S.rule s₁ s₂ s₃ → S.rule s₁ s₂ s₃' → s₃ = s₃')

theorem isFunctional_iff (S : PTSSpec Srt) :
    S.IsFunctional ↔
      (∀ s₁ s₂ s₂', S.ax s₁ s₂ → S.ax s₁ s₂' → s₂ = s₂') ∧
      (∀ s₁ s₂ s₃ s₃', S.rule s₁ s₂ s₃ → S.rule s₁ s₂ s₃' → s₃ = s₃') :=
  Iff.rfl

theorem IsFunctional.ax_unique {S : PTSSpec Srt} (h : S.IsFunctional)
    {s₁ s₂ s₂' : Srt} (h₁ : S.ax s₁ s₂) (h₂ : S.ax s₁ s₂') : s₂ = s₂' :=
  h.1 s₁ s₂ s₂' h₁ h₂

theorem IsFunctional.rule_unique {S : PTSSpec Srt} (h : S.IsFunctional)
    {s₁ s₂ s₃ s₃' : Srt} (h₁ : S.rule s₁ s₂ s₃) (h₂ : S.rule s₁ s₂ s₃') : s₃ = s₃' :=
  h.2 s₁ s₂ s₃ s₃' h₁ h₂

/-- A PTS specification is *full* if every pair of sorts admits a product rule
(Section 2, `main.tex:261-263`). -/
def IsFull (S : PTSSpec Srt) : Prop :=
  ∀ s₁ s₂ : Srt, ∃ s₃ : Srt, S.rule s₁ s₂ s₃

theorem isFull_iff (S : PTSSpec Srt) :
    S.IsFull ↔ ∀ s₁ s₂ : Srt, ∃ s₃ : Srt, S.rule s₁ s₂ s₃ :=
  Iff.rfl

/-- A sort `s` is a *top-sort* if there is no sort `s'` with `(s : s') ∈ A`
(Section 2, `main.tex:372-375`). -/
def IsTopSort (S : PTSSpec Srt) (s : Srt) : Prop :=
  ∀ s' : Srt, ¬ S.ax s s'

theorem isTopSort_iff (S : PTSSpec Srt) (s : Srt) :
    S.IsTopSort s ↔ ∀ s' : Srt, ¬ S.ax s s' :=
  Iff.rfl

/-- A PTS specification `S'` (over `Srt'` with injection `ι : Srt → Srt'`) is a *completion* of
`S` (Definition `def:completion`, `main.tex:782-793`, after Severi 1995). -/
def IsCompletion {Srt' : Type v} (ι : Srt → Srt')
    (S : PTSSpec Srt) (S' : PTSSpec Srt') : Prop :=
  Function.Injective ι ∧
  (∀ s₁ s₂, S.ax s₁ s₂ → S'.ax (ι s₁) (ι s₂)) ∧
  (∀ s₁ s₂ s₃, S.rule s₁ s₂ s₃ → S'.rule (ι s₁) (ι s₂) (ι s₃)) ∧
  (∀ s₁ : Srt, ∃ s₂ : Srt', S'.ax (ι s₁) s₂) ∧
  S'.IsFull

theorem isCompletion_iff {Srt' : Type v} (ι : Srt → Srt')
    (S : PTSSpec Srt) (S' : PTSSpec Srt') :
    PTSSpec.IsCompletion ι S S' ↔
      Function.Injective ι ∧
      (∀ s₁ s₂, S.ax s₁ s₂ → S'.ax (ι s₁) (ι s₂)) ∧
      (∀ s₁ s₂ s₃, S.rule s₁ s₂ s₃ → S'.rule (ι s₁) (ι s₂) (ι s₃)) ∧
      (∀ s₁ : Srt, ∃ s₂ : Srt', S'.ax (ι s₁) s₂) ∧
      S'.IsFull :=
  Iff.rfl

end PTSSpec

/-! ### De Bruijn PTS Terms and Contexts -/

/-- Abstract syntax of PTS terms using de Bruijn indices (Section 2, `main.tex:266-281`). -/
inductive PTSTerm (Srt : Type u) where
  /-- A sort `s ∈ S`. -/
  | sort (s : Srt)
  /-- A de Bruijn variable index. -/
  | var (n : ℕ)
  /-- Function application `M N`. -/
  | app (fn arg : PTSTerm Srt)
  /-- Lambda abstraction `λ x : A. M`. -/
  | lam (dom body : PTSTerm Srt)
  /-- Dependent product `Π x : A. B`. -/
  | pi (dom cod : PTSTerm Srt)
  deriving DecidableEq

/-- A PTS typing context `Γ`, stored head-first so `Γ[0]` is the type of `var 0`. -/
abbrev PTSCtx (Srt : Type u) := List (PTSTerm Srt)

namespace PTSTerm

variable {Srt : Type u}

/-- Lift a variable renaming under one binder. -/
@[expose] def upRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Parallel variable renaming on PTS terms. -/
@[expose] def ren (ρ : ℕ → ℕ) : PTSTerm Srt → PTSTerm Srt
  | .sort s => .sort s
  | .var n => .var (ρ n)
  | .app M N => .app (ren ρ M) (ren ρ N)
  | .lam A M => .lam (ren ρ A) (ren (upRen ρ) M)
  | .pi A B => .pi (ren ρ A) (ren (upRen ρ) B)

/-- Shift all free de Bruijn indices upward by `k`. -/
@[expose] def shift (k : ℕ) (t : PTSTerm Srt) : PTSTerm Srt :=
  ren (· + k) t

/-- Non-dependent function space `A → B := Π _ : A. ↑¹ B` (Section 2, `main.tex:280-281`). -/
@[expose] def arr (A B : PTSTerm Srt) : PTSTerm Srt :=
  .pi A (shift 1 B)

/-- Prepend a term `u` to a parallel substitution `σ`. -/
@[expose] def consSubst (u : PTSTerm Srt) (σ : ℕ → PTSTerm Srt) : ℕ → PTSTerm Srt
  | 0 => u
  | n + 1 => σ n

/-- Lift a parallel substitution under one binder. -/
@[expose] def upSubst (σ : ℕ → PTSTerm Srt) : ℕ → PTSTerm Srt
  | 0 => .var 0
  | n + 1 => shift 1 (σ n)

/-- Parallel substitution on PTS terms. -/
@[expose] def subst (σ : ℕ → PTSTerm Srt) : PTSTerm Srt → PTSTerm Srt
  | .sort s => .sort s
  | .var n => σ n
  | .app M N => .app (subst σ M) (subst σ N)
  | .lam A M => .lam (subst σ A) (subst (upSubst σ) M)
  | .pi A B => .pi (subst σ A) (subst (upSubst σ) B)

/-- Single substitution `t[0 \ u]`. -/
@[expose] def subst0 (u : PTSTerm Srt) (t : PTSTerm Srt) : PTSTerm Srt :=
  subst (consSubst u .var) t

/-- Map sorts across a PTS term along a function `f : Srt → Srt'`. -/
@[expose] def mapSort {Srt' : Type v} (f : Srt → Srt') : PTSTerm Srt → PTSTerm Srt'
  | .sort s => .sort (f s)
  | .var n => .var n
  | .app M N => .app (mapSort f M) (mapSort f N)
  | .lam A M => .lam (mapSort f A) (mapSort f M)
  | .pi A B => .pi (mapSort f A) (mapSort f B)

/-! ### Constructor Equations and Bridge Lemmas -/

@[simp] theorem upRen_zero (ρ : ℕ → ℕ) : upRen ρ 0 = 0 := rfl
@[simp] theorem upRen_succ (ρ : ℕ → ℕ) (n : ℕ) : upRen ρ (n + 1) = ρ n + 1 := rfl

@[simp] theorem ren_sort (ρ : ℕ → ℕ) (s : Srt) : ren ρ (.sort s) = .sort s := rfl
@[simp] theorem ren_var (ρ : ℕ → ℕ) (n : ℕ) :
    ren ρ (.var n : PTSTerm Srt) = .var (ρ n) := rfl
@[simp] theorem ren_app (ρ : ℕ → ℕ) (M N : PTSTerm Srt) :
    ren ρ (.app M N) = .app (ren ρ M) (ren ρ N) := rfl
@[simp] theorem ren_lam (ρ : ℕ → ℕ) (A M : PTSTerm Srt) :
    ren ρ (.lam A M) = .lam (ren ρ A) (ren (upRen ρ) M) := rfl
@[simp] theorem ren_pi (ρ : ℕ → ℕ) (A B : PTSTerm Srt) :
    ren ρ (.pi A B) = .pi (ren ρ A) (ren (upRen ρ) B) := rfl

theorem shift_eq_ren (k : ℕ) (t : PTSTerm Srt) : shift k t = ren (· + k) t := rfl

@[simp] theorem shift_sort (k : ℕ) (s : Srt) : shift k (.sort s) = .sort s := rfl
@[simp] theorem shift_var (k n : ℕ) : shift k (.var n : PTSTerm Srt) = .var (n + k) := rfl
@[simp] theorem shift_app (k : ℕ) (M N : PTSTerm Srt) :
    shift k (.app M N) = .app (shift k M) (shift k N) := rfl
@[simp] theorem shift_lam (k : ℕ) (A M : PTSTerm Srt) :
    shift k (.lam A M) = .lam (shift k A) (ren (upRen (· + k)) M) := rfl
@[simp] theorem shift_pi (k : ℕ) (A B : PTSTerm Srt) :
    shift k (.pi A B) = .pi (shift k A) (ren (upRen (· + k)) B) := rfl

theorem arr_eq_pi (A B : PTSTerm Srt) : arr A B = .pi A (shift 1 B) := rfl

@[simp] theorem consSubst_zero (u : PTSTerm Srt) (σ : ℕ → PTSTerm Srt) :
    consSubst u σ 0 = u := rfl
@[simp] theorem consSubst_succ (u : PTSTerm Srt) (σ : ℕ → PTSTerm Srt) (n : ℕ) :
    consSubst u σ (n + 1) = σ n := rfl

@[simp] theorem upSubst_zero (σ : ℕ → PTSTerm Srt) : upSubst σ 0 = .var 0 := rfl
@[simp] theorem upSubst_succ (σ : ℕ → PTSTerm Srt) (n : ℕ) :
    upSubst σ (n + 1) = shift 1 (σ n) := rfl

@[simp] theorem subst_sort (σ : ℕ → PTSTerm Srt) (s : Srt) : subst σ (.sort s) = .sort s := rfl
@[simp] theorem subst_var_idx (σ : ℕ → PTSTerm Srt) (n : ℕ) : subst σ (.var n) = σ n := rfl
@[simp] theorem subst_app (σ : ℕ → PTSTerm Srt) (M N : PTSTerm Srt) :
    subst σ (.app M N) = .app (subst σ M) (subst σ N) := rfl
@[simp] theorem subst_lam (σ : ℕ → PTSTerm Srt) (A M : PTSTerm Srt) :
    subst σ (.lam A M) = .lam (subst σ A) (subst (upSubst σ) M) := rfl
@[simp] theorem subst_pi (σ : ℕ → PTSTerm Srt) (A B : PTSTerm Srt) :
    subst σ (.pi A B) = .pi (subst σ A) (subst (upSubst σ) B) := rfl

theorem subst0_eq_subst (u t : PTSTerm Srt) : subst0 u t = subst (consSubst u .var) t := rfl

@[simp] theorem subst0_sort (u : PTSTerm Srt) (s : Srt) : subst0 u (.sort s) = .sort s := rfl
@[simp] theorem subst0_var_zero (u : PTSTerm Srt) : subst0 u (.var 0) = u := rfl
@[simp] theorem subst0_var_succ (u : PTSTerm Srt) (n : ℕ) :
    subst0 u (.var (n + 1)) = .var n := rfl
@[simp] theorem subst0_app (u M N : PTSTerm Srt) :
    subst0 u (.app M N) = .app (subst0 u M) (subst0 u N) := rfl
@[simp] theorem subst0_lam (u A M : PTSTerm Srt) :
    subst0 u (.lam A M) = .lam (subst0 u A) (subst (upSubst (consSubst u .var)) M) := rfl
@[simp] theorem subst0_pi (u A B : PTSTerm Srt) :
    subst0 u (.pi A B) = .pi (subst0 u A) (subst (upSubst (consSubst u .var)) B) := rfl

@[simp] theorem mapSort_sort {Srt' : Type v} (f : Srt → Srt') (s : Srt) :
    mapSort f (.sort s) = .sort (f s) := rfl
@[simp] theorem mapSort_var {Srt' : Type v} (f : Srt → Srt') (n : ℕ) :
    mapSort f (.var n) = .var n := rfl
@[simp] theorem mapSort_app {Srt' : Type v} (f : Srt → Srt') (M N : PTSTerm Srt) :
    mapSort f (.app M N) = .app (mapSort f M) (mapSort f N) := rfl
@[simp] theorem mapSort_lam {Srt' : Type v} (f : Srt → Srt') (A M : PTSTerm Srt) :
    mapSort f (.lam A M) = .lam (mapSort f A) (mapSort f M) := rfl
@[simp] theorem mapSort_pi {Srt' : Type v} (f : Srt → Srt') (A B : PTSTerm Srt) :
    mapSort f (.pi A B) = .pi (mapSort f A) (mapSort f B) := rfl

/-! ### Renaming and Substitution Fusion Laws -/

@[simp] theorem upRen_id : upRen id = id := by
  funext n; cases n <;> rfl

theorem upRen_comp (ρ₂ ρ₁ : ℕ → ℕ) : upRen (ρ₂ ∘ ρ₁) = upRen ρ₂ ∘ upRen ρ₁ := by
  funext n; cases n <;> rfl

theorem upRen_congr {ρ₁ ρ₂ : ℕ → ℕ} (h : ∀ i, ρ₁ i = ρ₂ i) : ∀ i, upRen ρ₁ i = upRen ρ₂ i
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (h n)

theorem ren_congr {ρ₁ ρ₂ : ℕ → ℕ} (h : ∀ i, ρ₁ i = ρ₂ i) :
    ∀ t : PTSTerm Srt, ren ρ₁ t = ren ρ₂ t
  | .sort _ => rfl
  | .var n => congrArg PTSTerm.var (h n)
  | .app M N => by simp only [ren, ren_congr h M, ren_congr h N]
  | .lam A M => by simp only [ren, ren_congr h A, ren_congr (upRen_congr h) M]
  | .pi A B => by simp only [ren, ren_congr h A, ren_congr (upRen_congr h) B]

@[simp] theorem ren_id (t : PTSTerm Srt) : ren id t = t := by
  induction t with
  | sort _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [ren, ihM, ihN]
  | lam A M ihA ihM => simp only [ren, upRen_id, ihA, ihM]
  | pi A B ihA ihB => simp only [ren, upRen_id, ihA, ihB]

theorem ren_comp (ρ₂ ρ₁ : ℕ → ℕ) (t : PTSTerm Srt) :
    ren ρ₂ (ren ρ₁ t) = ren (ρ₂ ∘ ρ₁) t := by
  induction t generalizing ρ₁ ρ₂ with
  | sort _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [ren, ihM, ihN]
  | lam A M ihA ihM => simp only [ren, ihA, ihM, upRen_comp]
  | pi A B ihA ihB => simp only [ren, ihA, ihB, upRen_comp]

@[simp] theorem shift_zero (t : PTSTerm Srt) : shift 0 t = t := by
  simp only [shift]
  exact (ren_congr (fun _ ↦ Nat.add_zero _) t).trans (ren_id t)

theorem shift_shift (m n : ℕ) (t : PTSTerm Srt) :
    shift m (shift n t) = shift (n + m) t := by
  simp only [shift, ren_comp]
  apply ren_congr
  intro i
  simp [Function.comp, Nat.add_assoc]

@[simp] theorem upSubst_var : upSubst (.var : ℕ → PTSTerm Srt) = .var := by
  funext n; cases n <;> rfl

theorem upSubst_congr {σ₁ σ₂ : ℕ → PTSTerm Srt} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ i, upSubst σ₁ i = upSubst σ₂ i
  | 0 => rfl
  | n + 1 => congrArg (shift 1) (h n)

theorem subst_congr {σ₁ σ₂ : ℕ → PTSTerm Srt} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ t : PTSTerm Srt, subst σ₁ t = subst σ₂ t
  | .sort _ => rfl
  | .var n => h n
  | .app M N => by simp only [subst, subst_congr h M, subst_congr h N]
  | .lam A M => by simp only [subst, subst_congr h A, subst_congr (upSubst_congr h) M]
  | .pi A B => by simp only [subst, subst_congr h A, subst_congr (upSubst_congr h) B]

@[simp] theorem subst_var (t : PTSTerm Srt) : subst .var t = t := by
  induction t with
  | sort _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [subst, ihM, ihN]
  | lam A M ihA ihM => simp only [subst, upSubst_var, ihA, ihM]
  | pi A B ihA ihB => simp only [subst, upSubst_var, ihA, ihB]

theorem ren_eq_subst (ρ : ℕ → ℕ) (t : PTSTerm Srt) :
    ren ρ t = subst (fun i ↦ .var (ρ i)) t := by
  induction t generalizing ρ with
  | sort _ => rfl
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

theorem subst_ren (σ : ℕ → PTSTerm Srt) (ρ : ℕ → ℕ) (t : PTSTerm Srt) :
    subst σ (ren ρ t) = subst (fun i ↦ σ (ρ i)) t := by
  induction t generalizing σ ρ with
  | sort _ => rfl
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

theorem ren_subst (ρ : ℕ → ℕ) (σ : ℕ → PTSTerm Srt) (t : PTSTerm Srt) :
    ren ρ (subst σ t) = subst (fun i ↦ ren ρ (σ i)) t := by
  induction t generalizing ρ σ with
  | sort _ => rfl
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

theorem subst_subst (τ σ : ℕ → PTSTerm Srt) (t : PTSTerm Srt) :
    subst τ (subst σ t) = subst (fun i ↦ subst τ (σ i)) t := by
  induction t generalizing τ σ with
  | sort _ => rfl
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

@[simp] theorem subst0_shift1 (u t : PTSTerm Srt) : subst0 u (shift 1 t) = t := by
  simp only [subst0, shift, subst_ren]
  exact (subst_congr (fun _ ↦ rfl) t).trans (subst_var t)

theorem subst_subst0 (σ : ℕ → PTSTerm Srt) (u t : PTSTerm Srt) :
    subst σ (subst0 u t) = subst0 (subst σ u) (subst (upSubst σ) t) := by
  simp only [subst0, subst_subst]
  apply subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ n =>
    simp only [consSubst, upSubst, shift, subst_ren]
    exact (subst_var (σ n)).symm

theorem ren_subst0 (ρ : ℕ → ℕ) (u t : PTSTerm Srt) :
    ren ρ (subst0 u t) = subst0 (ren ρ u) (ren (upRen ρ) t) := by
  simp only [subst0, ren_subst, subst_ren]
  apply subst_congr
  intro i
  cases i <;> rfl

theorem shift_subst0 (k : ℕ) (u t : PTSTerm Srt) :
    shift k (subst0 u t) = subst0 (shift k u) (ren (upRen (· + k)) t) :=
  ren_subst0 (· + k) u t

theorem subst0_subst0 (v u t : PTSTerm Srt) :
    subst0 v (subst0 u t) = subst0 (subst0 v u) (subst (upSubst (consSubst v .var)) t) :=
  subst_subst0 (consSubst v .var) u t

theorem ren_arr (ρ : ℕ → ℕ) (A B : PTSTerm Srt) :
    ren ρ (arr A B) = arr (ren ρ A) (ren ρ B) := by
  simp only [arr, ren, shift, ren_comp]
  rfl

theorem ren_upRen_shift1 (ρ : ℕ → ℕ) (t : PTSTerm Srt) :
    ren (upRen ρ) (shift 1 t) = shift 1 (ren ρ t) := by
  simp only [shift, ren_comp]
  apply ren_congr
  intro j; rfl

theorem subst_upSubst_shift1 (σ : ℕ → PTSTerm Srt) (t : PTSTerm Srt) :
    subst (upSubst σ) (shift 1 t) = shift 1 (subst σ t) := by
  simp only [shift, subst_ren, ren_subst]
  rfl

theorem shift_arr (k : ℕ) (A B : PTSTerm Srt) :
    shift k (arr A B) = arr (shift k A) (shift k B) := by
  simp only [arr, shift, ren, ren_comp]
  rfl

theorem subst_arr (σ : ℕ → PTSTerm Srt) (A B : PTSTerm Srt) :
    subst σ (arr A B) = arr (subst σ A) (subst σ B) := by
  simp only [arr, subst, shift, subst_ren, ren_subst]
  rfl

theorem subst0_arr (u A B : PTSTerm Srt) :
    subst0 u (arr A B) = arr (subst0 u A) (subst0 u B) :=
  subst_arr (consSubst u .var) A B

/-! ### `mapSort` Compatibility -/

theorem mapSort_ren {Srt' : Type v} (f : Srt → Srt') (ρ : ℕ → ℕ) (t : PTSTerm Srt) :
    mapSort f (ren ρ t) = ren ρ (mapSort f t) := by
  induction t generalizing ρ with
  | sort _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [mapSort, ren, ihM, ihN]
  | lam A M ihA ihM => simp only [mapSort, ren, ihA, ihM]
  | pi A B ihA ihB => simp only [mapSort, ren, ihA, ihB]

theorem mapSort_shift {Srt' : Type v} (f : Srt → Srt') (k : ℕ) (t : PTSTerm Srt) :
    mapSort f (shift k t) = shift k (mapSort f t) :=
  mapSort_ren f (· + k) t

theorem mapSort_subst {Srt' : Type v} (f : Srt → Srt') (σ : ℕ → PTSTerm Srt)
    (t : PTSTerm Srt) :
    mapSort f (subst σ t) = subst (fun i ↦ mapSort f (σ i)) (mapSort f t) := by
  induction t generalizing σ with
  | sort _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp only [mapSort, subst, ihM, ihN]
  | lam A M ihA ihM =>
    simp only [mapSort, subst, ihA, ihM]
    congr 1
    apply subst_congr
    intro i
    cases i with
    | zero => rfl
    | succ n => simp only [upSubst, mapSort_shift]
  | pi A B ihA ihB =>
    simp only [mapSort, subst, ihA, ihB]
    congr 1
    apply subst_congr
    intro i
    cases i with
    | zero => rfl
    | succ n => simp only [upSubst, mapSort_shift]

theorem mapSort_subst0 {Srt' : Type v} (f : Srt → Srt') (u t : PTSTerm Srt) :
    mapSort f (subst0 u t) = subst0 (mapSort f u) (mapSort f t) := by
  simp only [subst0, mapSort_subst]
  apply subst_congr
  intro i; cases i <;> rfl

theorem mapSort_injective {Srt' : Type v} {f : Srt → Srt'} (hf : Function.Injective f) :
    Function.Injective (mapSort f) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | sort s₁ => cases t₂ <;> simp only [mapSort, PTSTerm.sort.injEq, reduceCtorEq] at h ⊢; exact hf h
  | var n₁ => cases t₂ <;> simp only [mapSort, PTSTerm.var.injEq, reduceCtorEq] at h ⊢; exact h
  | app M₁ N₁ ihM ihN =>
    cases t₂ <;> simp only [mapSort, PTSTerm.app.injEq, reduceCtorEq] at h ⊢
    exact ⟨ihM h.1, ihN h.2⟩
  | lam A₁ M₁ ihA ihM =>
    cases t₂ <;> simp only [mapSort, PTSTerm.lam.injEq, reduceCtorEq] at h ⊢
    exact ⟨ihA h.1, ihM h.2⟩
  | pi A₁ B₁ ihA ihB =>
    cases t₂ <;> simp only [mapSort, PTSTerm.pi.injEq, reduceCtorEq] at h ⊢
    exact ⟨ihA h.1, ihB h.2⟩

end PTSTerm

/-! ### Context Lookup -/

/-- De Bruijn context lookup: variable `i` has lifted type `A` in `Γ`. -/
def ptsCtxLookup {Srt : Type u} (Γ : PTSCtx Srt) (i : ℕ) (A : PTSTerm Srt) : Prop :=
  ∃ B, Γ[i]? = some B ∧ A = PTSTerm.shift (i + 1) B

theorem ptsCtxLookup_iff {Srt : Type u} (Γ : PTSCtx Srt) (i : ℕ) (A : PTSTerm Srt) :
    ptsCtxLookup Γ i A ↔ ∃ B, Γ[i]? = some B ∧ A = PTSTerm.shift (i + 1) B :=
  Iff.rfl

@[simp] theorem ptsCtxLookup_nil_iff {Srt : Type u} (i : ℕ) (A : PTSTerm Srt) :
    ptsCtxLookup ([] : PTSCtx Srt) i A ↔ False := by
  simp [ptsCtxLookup]

theorem ptsCtxLookup_cons_zero_iff {Srt : Type u} (B : PTSTerm Srt) (Γ : PTSCtx Srt)
    (A : PTSTerm Srt) :
    ptsCtxLookup (B :: Γ) 0 A ↔ A = PTSTerm.shift 1 B := by
  simp [ptsCtxLookup]

theorem ptsCtxLookup_cons_succ_iff {Srt : Type u} (B : PTSTerm Srt) (Γ : PTSCtx Srt)
    (i : ℕ) (A : PTSTerm Srt) :
    ptsCtxLookup (B :: Γ) (i + 1) A ↔ ∃ C, ptsCtxLookup Γ i C ∧ A = PTSTerm.shift 1 C := by
  constructor
  · rintro ⟨C, hget, rfl⟩
    refine ⟨PTSTerm.shift (i + 1) C, ⟨C, hget, rfl⟩, ?_⟩
    rw [PTSTerm.shift_shift]
  · rintro ⟨C, ⟨D, hget, rfl⟩, rfl⟩
    refine ⟨D, hget, ?_⟩
    rw [PTSTerm.shift_shift]

theorem ptsCtxLookup_zero {Srt : Type u} (Γ : PTSCtx Srt) (A : PTSTerm Srt) :
    ptsCtxLookup (A :: Γ) 0 (PTSTerm.shift 1 A) :=
  ⟨A, rfl, rfl⟩

theorem ptsCtxLookup_succ {Srt : Type u} {Γ : PTSCtx Srt} {i : ℕ} {A B : PTSTerm Srt}
    (h : ptsCtxLookup Γ i A) :
    ptsCtxLookup (B :: Γ) (i + 1) (PTSTerm.shift 1 A) := by
  rcases h with ⟨C, hget, rfl⟩
  refine ⟨C, hget, ?_⟩
  rw [PTSTerm.shift_shift]

theorem ptsCtxLookup_unique {Srt : Type u} {Γ : PTSCtx Srt} {i : ℕ} {A₁ A₂ : PTSTerm Srt}
    (h₁ : ptsCtxLookup Γ i A₁) (h₂ : ptsCtxLookup Γ i A₂) : A₁ = A₂ := by
  rcases h₁ with ⟨B₁, hg₁, rfl⟩
  rcases h₂ with ⟨B₂, hg₂, rfl⟩
  rw [hg₁] at hg₂
  injection hg₂ with hB
  rw [hB]

/-! ### β-Reduction, β-Conversion, and Confluence -/

/-- Single-step full β-reduction on PTS terms (`M ⟶_β N`). -/
inductive PTSBetaStep {Srt : Type u} : PTSTerm Srt → PTSTerm Srt → Prop where
  /-- Head β-contraction `(λ x : A. M) N ⟶_β M[x \ N]`. -/
  | beta (A M N : PTSTerm Srt) :
      PTSBetaStep (.app (.lam A M) N) (PTSTerm.subst0 N M)
  /-- Left application congruence. -/
  | appL {M M' N : PTSTerm Srt} : PTSBetaStep M M' → PTSBetaStep (.app M N) (.app M' N)
  /-- Right application congruence. -/
  | appR {M N N' : PTSTerm Srt} : PTSBetaStep N N' → PTSBetaStep (.app M N) (.app M N')
  /-- Domain congruence under `λ`. -/
  | lamL {A A' M : PTSTerm Srt} : PTSBetaStep A A' → PTSBetaStep (.lam A M) (.lam A' M)
  /-- Body congruence under `λ`. -/
  | lamR {A M M' : PTSTerm Srt} : PTSBetaStep M M' → PTSBetaStep (.lam A M) (.lam A M')
  /-- Domain congruence under `Π`. -/
  | piL {A A' B : PTSTerm Srt} : PTSBetaStep A A' → PTSBetaStep (.pi A B) (.pi A' B)
  /-- Codomain congruence under `Π`. -/
  | piR {A B B' : PTSTerm Srt} : PTSBetaStep B B' → PTSBetaStep (.pi A B) (.pi A B')

/-- Reflexive-transitive closure of β-reduction (`M ⟶_β* N`). -/
abbrev PTSBetaStar {Srt : Type u} : PTSTerm Srt → PTSTerm Srt → Prop :=
  Relation.ReflTransGen (@PTSBetaStep Srt)

/-- Equivalence closure of β-reduction (`M ≡_β N`). -/
abbrev PTSBetaConv {Srt : Type u} : PTSTerm Srt → PTSTerm Srt → Prop :=
  Relation.EqvGen (@PTSBetaStep Srt)

section BetaProperties

variable {Srt : Type u}

theorem PTSBetaStep.ren (ρ : ℕ → ℕ) {M N : PTSTerm Srt} (h : PTSBetaStep M N) :
    PTSBetaStep (PTSTerm.ren ρ M) (PTSTerm.ren ρ N) := by
  induction h generalizing ρ with
  | beta A M N =>
    rw [PTSTerm.ren_subst0]
    exact PTSBetaStep.beta _ _ _
  | appL _ ih => exact PTSBetaStep.appL (ih ρ)
  | appR _ ih => exact PTSBetaStep.appR (ih ρ)
  | lamL _ ih => exact PTSBetaStep.lamL (ih ρ)
  | lamR _ ih => exact PTSBetaStep.lamR (ih (PTSTerm.upRen ρ))
  | piL _ ih => exact PTSBetaStep.piL (ih ρ)
  | piR _ ih => exact PTSBetaStep.piR (ih (PTSTerm.upRen ρ))

theorem PTSBetaStar.ren (ρ : ℕ → ℕ) {M N : PTSTerm Srt} (h : PTSBetaStar M N) :
    PTSBetaStar (PTSTerm.ren ρ M) (PTSTerm.ren ρ N) :=
  h.lift (PTSTerm.ren ρ) (fun _ _ hs ↦ hs.ren ρ)

theorem PTSBetaConv.ren (ρ : ℕ → ℕ) {M N : PTSTerm Srt} (h : PTSBetaConv M N) :
    PTSBetaConv (PTSTerm.ren ρ M) (PTSTerm.ren ρ N) := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (hr.ren ρ)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem PTSBetaStep.subst (σ : ℕ → PTSTerm Srt) {M N : PTSTerm Srt} (h : PTSBetaStep M N) :
    PTSBetaStep (PTSTerm.subst σ M) (PTSTerm.subst σ N) := by
  induction h generalizing σ with
  | beta A M N =>
    rw [PTSTerm.subst_subst0]
    exact PTSBetaStep.beta _ _ _
  | appL _ ih => exact PTSBetaStep.appL (ih σ)
  | appR _ ih => exact PTSBetaStep.appR (ih σ)
  | lamL _ ih => exact PTSBetaStep.lamL (ih σ)
  | lamR _ ih => exact PTSBetaStep.lamR (ih (PTSTerm.upSubst σ))
  | piL _ ih => exact PTSBetaStep.piL (ih σ)
  | piR _ ih => exact PTSBetaStep.piR (ih (PTSTerm.upSubst σ))

theorem PTSBetaStar.subst (σ : ℕ → PTSTerm Srt) {M N : PTSTerm Srt} (h : PTSBetaStar M N) :
    PTSBetaStar (PTSTerm.subst σ M) (PTSTerm.subst σ N) :=
  h.lift (PTSTerm.subst σ) (fun _ _ hs ↦ hs.subst σ)

theorem PTSBetaConv.subst (σ : ℕ → PTSTerm Srt) {M N : PTSTerm Srt} (h : PTSBetaConv M N) :
    PTSBetaConv (PTSTerm.subst σ M) (PTSTerm.subst σ N) := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (hr.subst σ)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem PTSBetaStar.app {M M' N N' : PTSTerm Srt}
    (hM : PTSBetaStar M M') (hN : PTSBetaStar N N') :
    PTSBetaStar (.app M N) (.app M' N') :=
  (hM.lift (fun t ↦ PTSTerm.app t N) (fun _ _ h ↦ PTSBetaStep.appL h)).trans
    (hN.lift (fun t ↦ PTSTerm.app M' t) (fun _ _ h ↦ PTSBetaStep.appR h))

theorem PTSBetaStar.lam {A A' M M' : PTSTerm Srt}
    (hA : PTSBetaStar A A') (hM : PTSBetaStar M M') :
    PTSBetaStar (.lam A M) (.lam A' M') :=
  (hA.lift (fun t ↦ PTSTerm.lam t M) (fun _ _ h ↦ PTSBetaStep.lamL h)).trans
    (hM.lift (fun t ↦ PTSTerm.lam A' t) (fun _ _ h ↦ PTSBetaStep.lamR h))

theorem PTSBetaStar.pi {A A' B B' : PTSTerm Srt}
    (hA : PTSBetaStar A A') (hB : PTSBetaStar B B') :
    PTSBetaStar (.pi A B) (.pi A' B') :=
  (hA.lift (fun t ↦ PTSTerm.pi t B) (fun _ _ h ↦ PTSBetaStep.piL h)).trans
    (hB.lift (fun t ↦ PTSTerm.pi A' t) (fun _ _ h ↦ PTSBetaStep.piR h))

theorem PTSBetaStar.subst_pointwise {σ₁ σ₂ : ℕ → PTSTerm Srt}
    (hσ : ∀ i, PTSBetaStar (σ₁ i) (σ₂ i)) (t : PTSTerm Srt) :
    PTSBetaStar (PTSTerm.subst σ₁ t) (PTSTerm.subst σ₂ t) := by
  induction t generalizing σ₁ σ₂ with
  | sort _ => exact .refl
  | var n => exact hσ n
  | app M N ihM ihN => exact (ihM hσ).app (ihN hσ)
  | lam A M ihA ihM =>
    refine (ihA hσ).lam (ihM ?_)
    intro i
    cases i with
    | zero => exact .refl
    | succ n => exact (hσ n).ren (· + 1)
  | pi A B ihA ihB =>
    refine (ihA hσ).pi (ihB ?_)
    intro i
    cases i with
    | zero => exact .refl
    | succ n => exact (hσ n).ren (· + 1)

theorem PTSBetaStar.subst0 {u u' t t' : PTSTerm Srt}
    (hu : PTSBetaStar u u') (ht : PTSBetaStar t t') :
    PTSBetaStar (PTSTerm.subst0 u t) (PTSTerm.subst0 u' t') := by
  refine (ht.subst (PTSTerm.consSubst u .var)).trans ?_
  apply PTSBetaStar.subst_pointwise
  intro i
  cases i with
  | zero => exact hu
  | succ _ => exact .refl

theorem PTSBetaConv.of_star {M N : PTSTerm Srt} (h : PTSBetaStar M N) : PTSBetaConv M N := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

theorem PTSBetaConv.app {M M' N N' : PTSTerm Srt}
    (hM : PTSBetaConv M M') (hN : PTSBetaConv N N') :
    PTSBetaConv (.app M N) (.app M' N') := by
  have h1 : PTSBetaConv (.app M N) (.app M' N) := by
    induction hM with
    | rel _ _ h => exact .rel _ _ (.appL h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have h2 : PTSBetaConv (.app M' N) (.app M' N') := by
    clear h1 hM
    induction hN with
    | rel _ _ h => exact .rel _ _ (.appR h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ h1 h2

theorem PTSBetaConv.lam {A A' M M' : PTSTerm Srt}
    (hA : PTSBetaConv A A') (hM : PTSBetaConv M M') :
    PTSBetaConv (.lam A M) (.lam A' M') := by
  have h1 : PTSBetaConv (.lam A M) (.lam A' M) := by
    induction hA with
    | rel _ _ h => exact .rel _ _ (.lamL h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have h2 : PTSBetaConv (.lam A' M) (.lam A' M') := by
    clear h1 hA
    induction hM with
    | rel _ _ h => exact .rel _ _ (.lamR h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ h1 h2

theorem PTSBetaConv.pi {A A' B B' : PTSTerm Srt}
    (hA : PTSBetaConv A A') (hB : PTSBetaConv B B') :
    PTSBetaConv (.pi A B) (.pi A' B') := by
  have h1 : PTSBetaConv (.pi A B) (.pi A' B) := by
    induction hA with
    | rel _ _ h => exact .rel _ _ (.piL h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have h2 : PTSBetaConv (.pi A' B) (.pi A' B') := by
    clear h1 hA
    induction hB with
    | rel _ _ h => exact .rel _ _ (.piR h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ h1 h2

theorem PTSBetaConv.subst_pointwise {σ₁ σ₂ : ℕ → PTSTerm Srt}
    (hσ : ∀ i, PTSBetaConv (σ₁ i) (σ₂ i)) (t : PTSTerm Srt) :
    PTSBetaConv (PTSTerm.subst σ₁ t) (PTSTerm.subst σ₂ t) := by
  induction t generalizing σ₁ σ₂ with
  | sort _ => exact .refl _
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

theorem PTSBetaConv.subst0 {u u' t t' : PTSTerm Srt}
    (hu : PTSBetaConv u u') (ht : PTSBetaConv t t') :
    PTSBetaConv (PTSTerm.subst0 u t) (PTSTerm.subst0 u' t') := by
  refine .trans _ _ _ (ht.subst (PTSTerm.consSubst u .var)) ?_
  apply PTSBetaConv.subst_pointwise
  intro i
  cases i with
  | zero => exact hu
  | succ _ => exact .refl _

theorem PTSBetaStep.mapSort {Srt' : Type v} (f : Srt → Srt')
    {M N : PTSTerm Srt} (h : PTSBetaStep M N) :
    PTSBetaStep (PTSTerm.mapSort f M) (PTSTerm.mapSort f N) := by
  induction h with
  | beta A M N =>
    rw [PTSTerm.mapSort_subst0]
    exact .beta _ _ _
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | lamL _ ih => exact .lamL ih
  | lamR _ ih => exact .lamR ih
  | piL _ ih => exact .piL ih
  | piR _ ih => exact .piR ih

theorem PTSBetaStar.mapSort {Srt' : Type v} (f : Srt → Srt')
    {M N : PTSTerm Srt} (h : PTSBetaStar M N) :
    PTSBetaStar (PTSTerm.mapSort f M) (PTSTerm.mapSort f N) :=
  h.lift (PTSTerm.mapSort f) (fun _ _ hs ↦ hs.mapSort f)

theorem PTSBetaConv.mapSort {Srt' : Type v} (f : Srt → Srt')
    {M N : PTSTerm Srt} (h : PTSBetaConv M N) :
    PTSBetaConv (PTSTerm.mapSort f M) (PTSTerm.mapSort f N) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (hr.mapSort f)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-! ### Takahashi Parallel Reduction and Confluence -/

/-- Parallel β-reduction on PTS terms (Takahashi method). -/
private inductive PTSParRed : PTSTerm Srt → PTSTerm Srt → Prop where
  | sort (s : Srt) : PTSParRed (.sort s) (.sort s)
  | var (n : ℕ) : PTSParRed (.var n) (.var n)
  | app {M M' N N'} : PTSParRed M M' → PTSParRed N N' → PTSParRed (.app M N) (.app M' N')
  | lam {A A' M M'} : PTSParRed A A' → PTSParRed M M' → PTSParRed (.lam A M) (.lam A' M')
  | pi {A A' B B'} : PTSParRed A A' → PTSParRed B B' → PTSParRed (.pi A B) (.pi A' B')
  | beta {A M M' N N'} :
      PTSParRed M M' → PTSParRed N N' → PTSParRed (.app (.lam A M) N) (PTSTerm.subst0 N' M')

/-- Complete β-development of a PTS term. -/
private def ptsDev : PTSTerm Srt → PTSTerm Srt
  | .sort s => .sort s
  | .var n => .var n
  | .app (.lam _ M) N => PTSTerm.subst0 (ptsDev N) (ptsDev M)
  | .app M N => .app (ptsDev M) (ptsDev N)
  | .lam A M => .lam (ptsDev A) (ptsDev M)
  | .pi A B => .pi (ptsDev A) (ptsDev B)

private theorem PTSParRed.refl : ∀ M : PTSTerm Srt, PTSParRed M M
  | .sort s => .sort s
  | .var n => .var n
  | .app M N => .app (refl M) (refl N)
  | .lam A M => .lam (refl A) (refl M)
  | .pi A B => .pi (refl A) (refl B)

private theorem PTSParRed.of_betaStep {M N : PTSTerm Srt} (h : PTSBetaStep M N) :
    PTSParRed M N := by
  induction h with
  | beta A M N => exact .beta (.refl M) (.refl N)
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih
  | lamL _ ih => exact .lam ih (.refl _)
  | lamR _ ih => exact .lam (.refl _) ih
  | piL _ ih => exact .pi ih (.refl _)
  | piR _ ih => exact .pi (.refl _) ih

private theorem PTSParRed.to_betaStar {M N : PTSTerm Srt} (h : PTSParRed M N) :
    PTSBetaStar M N := by
  induction h with
  | sort _ => exact .refl
  | var _ => exact .refl
  | app _ _ ihM ihN => exact ihM.app ihN
  | lam _ _ ihA ihM => exact ihA.lam ihM
  | pi _ _ ihA ihB => exact ihA.pi ihB
  | beta _ _ ihM ihN =>
    exact ((PTSBetaStar.lam .refl ihM).app ihN).trans
      (Relation.ReflTransGen.single (.beta _ _ _))

private theorem PTSParRed.ren (ρ : ℕ → ℕ) {M N : PTSTerm Srt} (h : PTSParRed M N) :
    PTSParRed (PTSTerm.ren ρ M) (PTSTerm.ren ρ N) := by
  induction h generalizing ρ with
  | sort s => exact .sort s
  | var n => exact .var (ρ n)
  | app _ _ ihM ihN => exact .app (ihM ρ) (ihN ρ)
  | lam _ _ ihA ihM => exact .lam (ihA ρ) (ihM (PTSTerm.upRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (PTSTerm.upRen ρ))
  | beta _ _ ihM ihN =>
    rw [PTSTerm.ren_subst0]
    exact .beta (ihM (PTSTerm.upRen ρ)) (ihN ρ)

private theorem PTSParRed.subst {σ₁ σ₂ : ℕ → PTSTerm Srt}
    (hσ : ∀ i, PTSParRed (σ₁ i) (σ₂ i)) {M N : PTSTerm Srt} (h : PTSParRed M N) :
    PTSParRed (PTSTerm.subst σ₁ M) (PTSTerm.subst σ₂ N) := by
  induction h generalizing σ₁ σ₂ with
  | sort s => exact .sort s
  | var n => exact hσ n
  | app _ _ ihM ihN => exact .app (ihM hσ) (ihN hσ)
  | lam _ _ ihA ihM =>
    refine .lam (ihA hσ) (ihM ?_)
    intro i; cases i with
    | zero => exact .var 0
    | succ n => exact (hσ n).ren (· + 1)
  | pi _ _ ihA ihB =>
    refine .pi (ihA hσ) (ihB ?_)
    intro i; cases i with
    | zero => exact .var 0
    | succ n => exact (hσ n).ren (· + 1)
  | beta _ _ ihM ihN =>
    rw [PTSTerm.subst_subst0]
    refine .beta (ihM ?_) (ihN hσ)
    intro i; cases i with
    | zero => exact .var 0
    | succ n => exact (hσ n).ren (· + 1)

private theorem PTSParRed.subst0 {u u' t t' : PTSTerm Srt}
    (hu : PTSParRed u u') (ht : PTSParRed t t') :
    PTSParRed (PTSTerm.subst0 u t) (PTSTerm.subst0 u' t') := by
  apply ht.subst
  intro i
  cases i with
  | zero => exact hu
  | succ n => exact .var n

private theorem PTSParRed.triangle {M N : PTSTerm Srt} (h : PTSParRed M N) :
    PTSParRed N (ptsDev M) := by
  induction h with
  | sort s => exact .sort s
  | var n => exact .var n
  | @app M M' N N' hM hN ihM ihN =>
    cases hM with
    | lam hA hB =>
      cases ihM with
      | lam _ ihB' => exact .beta ihB' ihN
    | sort _ => exact .app ihM ihN
    | var _ => exact .app ihM ihN
    | app _ _ => exact .app ihM ihN
    | pi _ _ => exact .app ihM ihN
    | beta _ _ => exact .app ihM ihN
  | lam _ _ ihA ihM => exact .lam ihA ihM
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | beta _ _ ihM ihN => exact ihN.subst0 ihM

private theorem ptsParRed_diamond : Relation.Diamond (@PTSParRed Srt) := by
  intro a b c hab hac
  exact ⟨ptsDev a, hab.triangle, hac.triangle⟩

private theorem reflTransGen_ptsParRed_eq :
    Relation.ReflTransGen (@PTSParRed Srt) = Relation.ReflTransGen (@PTSBetaStep Srt) := by
  ext M N
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.trans hs.to_betaStar
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.of_betaStep hs)

/-- **Confluence** of β-reduction on PTS terms (Section 2, `main.tex:384-388`): if
`M₁ ⟶_β* M₂` and `M₁ ⟶_β* M₃`, then there exists `M₄` with `M₂ ⟶_β* M₄` and `M₃ ⟶_β* M₄`. -/
theorem pts_beta_confluent : Relation.Confluent (@PTSBetaStep Srt) := by
  intro a b c hab hac
  have h : Relation.Confluent (@PTSParRed Srt) :=
    Relation.Diamond.to_confluent (@ptsParRed_diamond Srt)
  rw [← reflTransGen_ptsParRed_eq] at hab hac ⊢
  exact h hab hac

/-- Church–Rosser property of β-reduction on PTS terms: `M ≡_β N` implies joinability under
`⟶_β*`. -/
theorem pts_beta_churchRosser : Relation.ChurchRosser (@PTSBetaStep Srt) :=
  (Relation.confluent_iff_churchRosser (r := @PTSBetaStep Srt)).mp pts_beta_confluent

/-! ### Structural Reduction Inversion and Product Compatibility -/

theorem pts_betaStar_sort_inv {s : Srt} {T : PTSTerm Srt}
    (h : PTSBetaStar (.sort s) T) : T = .sort s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    cases hstep

theorem pts_betaConv_sort_inj {s₁ s₂ : Srt}
    (h : PTSBetaConv (.sort s₁) (.sort s₂)) : s₁ = s₂ := by
  rcases pts_beta_churchRosser h with ⟨T, h₁, h₂⟩
  have e₁ := pts_betaStar_sort_inv h₁
  have e₂ := pts_betaStar_sort_inv h₂
  rw [e₁] at e₂
  injection e₂

theorem pts_betaStar_pi_inv {A B T : PTSTerm Srt}
    (h : PTSBetaStar (.pi A B) T) :
    ∃ A' B', T = .pi A' B' ∧ PTSBetaStar A A' ∧ PTSBetaStar B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨A₁, B₁, rfl, hA, hB⟩
    cases hstep with
    | piL hA' => exact ⟨_, B₁, rfl, hA.tail hA', hB⟩
    | piR hB' => exact ⟨A₁, _, rfl, hA, hB.tail hB'⟩

/-- **Product compatibility** for PTS β-conversion (Section 2, `main.tex:390-393`): if
`Π x : A. B ≡_β Π x : A'. B'`, then `A ≡_β A'` and `B ≡_β B'`. -/
theorem pts_product_compatibility {A B A' B' : PTSTerm Srt}
    (h : PTSBetaConv (.pi A B) (.pi A' B')) :
    PTSBetaConv A A' ∧ PTSBetaConv B B' := by
  rcases pts_beta_churchRosser h with ⟨T, h₁, h₂⟩
  rcases pts_betaStar_pi_inv h₁ with ⟨A₁, B₁, rfl, hA₁, hB₁⟩
  rcases pts_betaStar_pi_inv h₂ with ⟨A₂, B₂, hEq, hA₂, hB₂⟩
  injection hEq with hAe hBe
  subst hAe; subst hBe
  exact ⟨.trans _ _ _ (PTSBetaConv.of_star hA₁) (.symm _ _ (PTSBetaConv.of_star hA₂)),
    .trans _ _ _ (PTSBetaConv.of_star hB₁) (.symm _ _ (PTSBetaConv.of_star hB₂))⟩

theorem pts_betaConv_sort_ne_pi {s : Srt} {A B : PTSTerm Srt}
    (h : PTSBetaConv (.sort s) (.pi A B)) : False := by
  rcases pts_beta_churchRosser h with ⟨T, h₁, h₂⟩
  have e₁ := pts_betaStar_sort_inv h₁
  rcases pts_betaStar_pi_inv h₂ with ⟨_, _, e₂, _, _⟩
  rw [e₁] at e₂
  cases e₂

end BetaProperties

end Papers.arxiv_1504_05038
