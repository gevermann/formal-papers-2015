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

public import Papers.arxiv_1504_05038.LPiMod.Syntax
import Cslib.Foundations.Relation.Confluence

/-!
# Metatheory of `λΠ/(Σ, R)` (Section 3)

This module proves the metatheory of the `λΠ` calculus modulo rewriting `λΠ/(Σ, R)` (Section 3
of Assaf, `arXiv:1504.05038`, `main.tex:526-558`):

* Unconditional generation/inversion lemmas, renaming (weakening), parallel substitution, context
  conversion, **Correctness of types** (`main.tex:532-536`), and **Top-sort types**
  (`main.tex:538-541`).
* Sharp repaired versions of **Product compatibility** (`main.tex:544-547`), **Subject
  reduction** (`main.tex:549-552`), and **Uniqueness of types** (`main.tex:554-557`) under
  explicit root-pattern and rule-type-preservation hypotheses (see `LPiMod/Examples.lean` for
  compiling counterexamples showing these conditions are necessary for unrestricted well-typed
  confluent rewrite systems, and `Embedding/System.lean` for unconditional proofs for `λΠ/S`).

## Main results

* `Papers.arxiv_1504_05038.lpimod_correctness_of_types` (`main.tex:532-536`).
* `Papers.arxiv_1504_05038.lpimod_top_sort_types` (`main.tex:538-541`).
* `Papers.arxiv_1504_05038.lpimod_product_compatibility` (`main.tex:544-547`).
* `Papers.arxiv_1504_05038.lpimod_subject_reduction` (`main.tex:549-552`).
* `Papers.arxiv_1504_05038.lpimod_uniqueness_of_types` (`main.tex:554-557`).
-/

public section

namespace Papers.arxiv_1504_05038

universe u

/-- Pointwise `βR`-conversion of `λΠ` contexts. -/
def LPiCtxConv {Const : Type u} (R : Set (RewriteRule Const))
    (Γ Δ : LPiCtx Const) : Prop :=
  List.Forall₂ (LPiBetaRConv R) Γ Δ

/-! ### Unconditional Metatheory of `λΠ/(Σ, R)` -/

section LPiModCore

variable {Const : Type u} {Sig : LPiSig Const} {R : Set (RewriteRule Const)}

/-- Every derivable `λΠ/(Σ, R)` typing judgment has a well-formed local context. -/
theorem lpimod_wf_of_hasType {Γ : LPiCtx Const} {M A : LPiTerm Const}
    (h : LPiModHasType Sig R Γ M A) : LPiModWF Sig R Γ := by
  induction h using LPiModHasType.ind with
  | var hwf _ => exact hwf
  | const _ hwf => exact hwf
  | sort hwf _ => exact hwf
  | pi _ _ _ ihA _ => exact ihA
  | lam _ _ _ ihPi => exact ihPi
  | app _ _ ihM _ => exact ihM
  | conv _ _ _ ihM _ => exact ihM

private theorem lpimod_mono_mutual {R₁ R₂ : Set (RewriteRule Const)} (hsub : R₁ ⊆ R₂) :
    (∀ Γ, LPiModWF Sig R₁ Γ → LPiModWF Sig R₂ Γ) ∧
    (∀ Γ M A, LPiModHasType Sig R₁ Γ M A → LPiModHasType Sig R₂ Γ M A) := by
  refine ⟨?_, ?_⟩
  · intro Γ h
    exact @LPiModWF.rec Const Sig R₁
      (fun Γ _ ↦ LPiModWF Sig R₂ Γ)
      (fun Γ M A _ ↦ LPiModHasType Sig R₂ Γ M A)
      .empty
      (fun _ ihA ↦ .decl ihA)
      (fun _ hl ihwf ↦ .var ihwf hl)
      (fun c _ ihwf ↦ .const c ihwf)
      (fun _ hax ihwf ↦ .sort ihwf hax)
      (fun _ _ hr ihA ihB ↦ .pi ihA ihB hr)
      (fun _ _ ihM ihPi ↦ .lam ihM ihPi)
      (fun _ _ ihM ihN ↦ .app ihM ihN)
      (fun _ _ hc ihM ihB ↦ .conv ihM ihB (hc.mono hsub))
      Γ h
  · intro Γ M A h
    exact @LPiModHasType.rec Const Sig R₁
      (fun Γ _ ↦ LPiModWF Sig R₂ Γ)
      (fun Γ M A _ ↦ LPiModHasType Sig R₂ Γ M A)
      .empty
      (fun _ ihA ↦ .decl ihA)
      (fun _ hl ihwf ↦ .var ihwf hl)
      (fun c _ ihwf ↦ .const c ihwf)
      (fun _ hax ihwf ↦ .sort ihwf hax)
      (fun _ _ hr ihA ihB ↦ .pi ihA ihB hr)
      (fun _ _ ihM ihPi ↦ .lam ihM ihPi)
      (fun _ _ ihM ihN ↦ .app ihM ihN)
      (fun _ _ hc ihM ihB ↦ .conv ihM ihB (hc.mono hsub))
      Γ M A h

/-- Context well-formedness is monotone in the rewrite rule set. -/
theorem lpimod_wf_mono {R₁ R₂ : Set (RewriteRule Const)} (hsub : R₁ ⊆ R₂)
    {Γ : LPiCtx Const} (h : LPiModWF Sig R₁ Γ) : LPiModWF Sig R₂ Γ :=
  (lpimod_mono_mutual (Sig := Sig) hsub).1 Γ h

/-- Typing derivations are monotone in the rewrite rule set. -/
theorem lpimod_typing_mono {R₁ R₂ : Set (RewriteRule Const)} (hsub : R₁ ⊆ R₂)
    {Γ : LPiCtx Const} {M A : LPiTerm Const} (h : LPiModHasType Sig R₁ Γ M A) :
    LPiModHasType Sig R₂ Γ M A :=
  (lpimod_mono_mutual (Sig := Sig) hsub).2 Γ M A h

/-! #### Generation (Inversion) Lemmas -/

/-- Generation lemma for variables in `λΠ/(Σ, R)`. -/
theorem lpimod_inv_var {Γ : LPiCtx Const} {i : ℕ} {T : LPiTerm Const}
    (h : LPiModHasType Sig R Γ (.var i) T) :
    ∃ A, lpiCtxLookup Γ i A ∧ LPiBetaRConv R A T := by
  generalize htm : LPiTerm.var i = t at h
  induction h using LPiModHasType.ind with
  | var _ hlook =>
    cases htm
    exact ⟨_, hlook, .refl _⟩
  | conv _ _ hc ih _ =>
    rcases ih htm with ⟨A, hlook, hA⟩
    exact ⟨A, hlook, .trans _ _ _ hA hc⟩
  | const _ _ => cases htm
  | sort _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | lam _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for signature constants in `λΠ/(Σ, R)`. -/
theorem lpimod_inv_const {Γ : LPiCtx Const} {c : Const} {T : LPiTerm Const}
    (h : LPiModHasType Sig R Γ (.const c) T) :
    LPiBetaRConv R (Sig.ty c) T := by
  generalize htm : LPiTerm.const c = t at h
  induction h using LPiModHasType.ind with
  | const c' _ =>
    cases htm
    exact .refl _
  | conv _ _ hc ih _ =>
    exact .trans _ _ _ (ih htm) hc
  | var _ _ => cases htm
  | sort _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | lam _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for sorts in `λΠ/(Σ, R)`. -/
theorem lpimod_inv_sort {Γ : LPiCtx Const} {s₁ : LPiSort} {T : LPiTerm Const}
    (h : LPiModHasType Sig R Γ (.sort s₁) T) :
    ∃ s₂, lpiAx s₁ s₂ ∧ LPiBetaRConv R (.sort s₂) T := by
  generalize htm : LPiTerm.sort s₁ = t at h
  induction h using LPiModHasType.ind with
  | sort _ hax =>
    cases htm
    exact ⟨_, hax, .refl _⟩
  | conv _ _ hc ih _ =>
    rcases ih htm with ⟨s₂, hax, hA⟩
    exact ⟨s₂, hax, .trans _ _ _ hA hc⟩
  | var _ _ => cases htm
  | const _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | lam _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- `Kind` has no type in `λΠ/(Σ, R)`. -/
theorem lpimod_not_kind_typed {Γ : LPiCtx Const} {T : LPiTerm Const}
    (h : LPiModHasType Sig R Γ (.sort .kind) T) : False := by
  rcases lpimod_inv_sort h with ⟨_, hax, _⟩
  rw [lpiAx_iff] at hax
  cases hax.1

/-- Generation lemma for products in `λΠ/(Σ, R)`. -/
theorem lpimod_inv_pi {Γ : LPiCtx Const} {A B T : LPiTerm Const}
    (h : LPiModHasType Sig R Γ (.pi A B) T) :
    ∃ s₁ s₂ s₃, LPiModHasType Sig R Γ A (.sort s₁) ∧
      LPiModHasType Sig R (A :: Γ) B (.sort s₂) ∧
      lpiRule s₁ s₂ s₃ ∧ LPiBetaRConv R (.sort s₃) T := by
  generalize htm : LPiTerm.pi A B = t at h
  induction h using LPiModHasType.ind with
  | pi hA hB hr _ _ =>
    cases htm
    exact ⟨_, _, _, hA, hB, hr, .refl _⟩
  | conv _ _ hc ih _ =>
    rcases ih htm with ⟨s₁, s₂, s₃, hA, hB, hr, hS⟩
    exact ⟨s₁, s₂, s₃, hA, hB, hr, .trans _ _ _ hS hc⟩
  | var _ _ => cases htm
  | const _ _ => cases htm
  | sort _ _ => cases htm
  | lam _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for abstractions in `λΠ/(Σ, R)`. -/
theorem lpimod_inv_lam {Γ : LPiCtx Const} {A M T : LPiTerm Const}
    (h : LPiModHasType Sig R Γ (.lam A M) T) :
    ∃ B s, LPiModHasType Sig R (A :: Γ) M B ∧
      LPiModHasType Sig R Γ (.pi A B) (.sort s) ∧
      LPiBetaRConv R (.pi A B) T := by
  generalize htm : LPiTerm.lam A M = t at h
  induction h using LPiModHasType.ind with
  | lam hM hPi _ _ =>
    cases htm
    exact ⟨_, _, hM, hPi, .refl _⟩
  | conv _ _ hc ih _ =>
    rcases ih htm with ⟨B, s, hM, hPi, hP⟩
    exact ⟨B, s, hM, hPi, .trans _ _ _ hP hc⟩
  | var _ _ => cases htm
  | const _ _ => cases htm
  | sort _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for applications in `λΠ/(Σ, R)`. -/
theorem lpimod_inv_app {Γ : LPiCtx Const} {M N T : LPiTerm Const}
    (h : LPiModHasType Sig R Γ (.app M N) T) :
    ∃ A B, LPiModHasType Sig R Γ M (.pi A B) ∧ LPiModHasType Sig R Γ N A ∧
      LPiBetaRConv R (LPiTerm.subst0 N B) T := by
  generalize htm : LPiTerm.app M N = t at h
  induction h using LPiModHasType.ind with
  | app hM hN _ _ =>
    cases htm
    exact ⟨_, _, hM, hN, .refl _⟩
  | conv _ _ hc ih _ =>
    rcases ih htm with ⟨A, B, hM, hN, hS⟩
    exact ⟨A, B, hM, hN, .trans _ _ _ hS hc⟩
  | var _ _ => cases htm
  | const _ _ => cases htm
  | sort _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | lam _ _ _ _ => cases htm

/-! #### Renaming (Weakening) and Substitution -/

/-- Well-typed variable renaming between `λΠ` local contexts. -/
def LPiRenTyped (Γ Δ : LPiCtx Const) (ρ : ℕ → ℕ) : Prop :=
  ∀ i A, lpiCtxLookup Γ i A → lpiCtxLookup Δ (ρ i) (LPiTerm.ren ρ A)

/-- Unfolding characterization of `LPiRenTyped`. -/
theorem lpiRenTyped_iff {Γ Δ : LPiCtx Const} {ρ : ℕ → ℕ} :
    LPiRenTyped Γ Δ ρ ↔
      ∀ i A, lpiCtxLookup Γ i A → lpiCtxLookup Δ (ρ i) (LPiTerm.ren ρ A) := Iff.rfl

/-- Shifting by `1` is a well-typed renaming from `Γ` to `B :: Γ`. -/
theorem lpiRenTyped_shift1 (Γ : LPiCtx Const) (B : LPiTerm Const) :
    LPiRenTyped Γ (B :: Γ) (· + 1) :=
  fun _ _ hlook ↦ lpiCtxLookup_succ hlook

theorem lpiRenTyped_up {Γ Δ : LPiCtx Const} {ρ : ℕ → ℕ} {A : LPiTerm Const}
    (h : LPiRenTyped Γ Δ ρ) :
    LPiRenTyped (A :: Γ) (LPiTerm.ren ρ A :: Δ) (LPiTerm.upRen ρ) := by
  intro i T hlook
  cases i with
  | zero =>
    rw [lpiCtxLookup_cons_zero_iff] at hlook
    subst hlook
    simp only [LPiTerm.upRen_zero]
    rw [lpiCtxLookup_cons_zero_iff]
    exact LPiTerm.ren_upRen_shift1 ρ A
  | succ n =>
    rw [lpiCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hprev := h n C hC
    simp only [LPiTerm.upRen_succ]
    rw [lpiCtxLookup_cons_succ_iff]
    exact ⟨LPiTerm.ren ρ C, hprev, LPiTerm.ren_upRen_shift1 ρ C⟩

/-- Renaming (weakening) lemma for `λΠ/(Σ, R)` assuming closed signature types. -/
theorem lpimod_typing_ren (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c))
    {Γ Δ : LPiCtx Const} {M A : LPiTerm Const} {ρ : ℕ → ℕ}
    (h : LPiModHasType Sig R Γ M A) (hwfΔ : LPiModWF Sig R Δ) (hρ : LPiRenTyped Γ Δ ρ) :
    LPiModHasType Sig R Δ (LPiTerm.ren ρ M) (LPiTerm.ren ρ A) := by
  induction h using LPiModHasType.ind generalizing Δ ρ with
  | var _ hlook => exact .var hwfΔ (hρ _ _ hlook)
  | const c _ =>
    rw [LPiTerm.ren_const, LPiTerm.ren_of_closed (hclosed c)]
    exact .const c hwfΔ
  | sort _ hax => exact .sort hwfΔ hax
  | pi _ _ hr ihA ihB =>
    have hA' := ihA hwfΔ hρ
    have hwf' : LPiModWF Sig R (LPiTerm.ren ρ _ :: Δ) := .decl hA'
    exact .pi hA' (ihB hwf' (lpiRenTyped_up hρ)) hr
  | lam _ _ ihM ihPi =>
    have hPi' := ihPi hwfΔ hρ
    rcases lpimod_inv_pi hPi' with ⟨_, _, _, hA', _, _, _⟩
    have hwf' : LPiModWF Sig R (LPiTerm.ren ρ _ :: Δ) := .decl hA'
    exact .lam (ihM hwf' (lpiRenTyped_up hρ)) hPi'
  | app _ _ ihM ihN =>
    rw [LPiTerm.ren_subst0]
    exact .app (ihM hwfΔ hρ) (ihN hwfΔ hρ)
  | conv _ _ hc ihM ihB =>
    exact .conv (ihM hwfΔ hρ) (ihB hwfΔ hρ) (hc.ren ρ)

/-- Single-step context weakening in `λΠ/(Σ, R)`. -/
theorem lpimod_typing_shift1 (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c))
    {Γ : LPiCtx Const} {M A B : LPiTerm Const}
    (h : LPiModHasType Sig R Γ M A) (hwf : LPiModWF Sig R (B :: Γ)) :
    LPiModHasType Sig R (B :: Γ) (LPiTerm.shift 1 M) (LPiTerm.shift 1 A) := by
  apply lpimod_typing_ren hclosed h hwf
  intro i T hlook
  exact lpiCtxLookup_succ hlook

/-- Closed terms typed in the empty context can be weakened into any well-formed context. -/
theorem lpimod_typing_weaken_empty (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c))
    {Γ : LPiCtx Const} {M A : LPiTerm Const}
    (hM : LPiModHasType Sig R [] M A) (hMc : LPiTerm.Closed M) (hAc : LPiTerm.Closed A)
    (hwf : LPiModWF Sig R Γ) :
    LPiModHasType Sig R Γ M A := by
  have h := lpimod_typing_ren hclosed hM hwf (ρ := id) (fun i T hl ↦ by simp at hl)
  rwa [LPiTerm.ren_of_closed hMc, LPiTerm.ren_of_closed hAc] at h

/-- Context lookup yields a well-sorted type in a well-formed context. -/
theorem lpimod_wf_lookup_sort (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c)) :
    ∀ {Γ : LPiCtx Const} {i : ℕ} {A : LPiTerm Const},
      LPiModWF Sig R Γ → lpiCtxLookup Γ i A → ∃ s, LPiModHasType Sig R Γ A (.sort s)
  | [], _, _, _, hlook => by simp at hlook
  | B :: Γ₀, i, A, hwf, hlook => by
    cases hwf with
    | decl hB =>
      cases i with
      | zero =>
        rw [lpiCtxLookup_cons_zero_iff] at hlook
        subst hlook
        exact ⟨_, lpimod_typing_shift1 hclosed hB (.decl hB)⟩
      | succ n =>
        rw [lpiCtxLookup_cons_succ_iff] at hlook
        rcases hlook with ⟨C, hC, rfl⟩
        rcases lpimod_wf_lookup_sort hclosed (lpimod_wf_of_hasType hB) hC with ⟨s', hCs'⟩
        exact ⟨s', lpimod_typing_shift1 hclosed hCs' (.decl hB)⟩

/-- Well-typed parallel substitution between `λΠ/(Σ, R)` contexts. -/
def LPiSubstTyped (Sig : LPiSig Const) (R : Set (RewriteRule Const))
    (Γ Δ : LPiCtx Const) (σ : ℕ → LPiTerm Const) : Prop :=
  ∀ i A, lpiCtxLookup Γ i A → LPiModHasType Sig R Δ (σ i) (LPiTerm.subst σ A)

/-- Unfolding characterization of `LPiSubstTyped`. -/
theorem lpiSubstTyped_iff {Γ Δ : LPiCtx Const} {σ : ℕ → LPiTerm Const} :
    LPiSubstTyped Sig R Γ Δ σ ↔
      ∀ i A, lpiCtxLookup Γ i A → LPiModHasType Sig R Δ (σ i) (LPiTerm.subst σ A) := Iff.rfl

/-- Single substitution `consSubst N .var` is well-typed from `A :: Γ` to `Γ`. -/
theorem lpiSubstTyped_cons0 {Γ : LPiCtx Const} {A N : LPiTerm Const}
    (hN : LPiModHasType Sig R Γ N A) :
    LPiSubstTyped Sig R (A :: Γ) Γ (LPiTerm.consSubst N .var) := by
  have hwfΓ := lpimod_wf_of_hasType hN
  intro i T hlook
  cases i with
  | zero =>
    rw [lpiCtxLookup_cons_zero_iff] at hlook
    subst hlook
    change LPiModHasType Sig R Γ N (LPiTerm.subst0 N (LPiTerm.shift 1 A))
    rw [LPiTerm.subst0_shift1]
    exact hN
  | succ n =>
    rw [lpiCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    change LPiModHasType Sig R Γ (.var n) (LPiTerm.subst0 N (LPiTerm.shift 1 C))
    rw [LPiTerm.subst0_shift1]
    exact .var hwfΓ hC

theorem lpiSubstTyped_up (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c))
    {Γ Δ : LPiCtx Const} {σ : ℕ → LPiTerm Const} {A : LPiTerm Const}
    (hσ : LPiSubstTyped Sig R Γ Δ σ) (hwf : LPiModWF Sig R (LPiTerm.subst σ A :: Δ)) :
    LPiSubstTyped Sig R (A :: Γ) (LPiTerm.subst σ A :: Δ) (LPiTerm.upSubst σ) := by
  intro i T hlook
  cases i with
  | zero =>
    rw [lpiCtxLookup_cons_zero_iff] at hlook
    subst hlook
    rw [LPiTerm.subst_upSubst_shift1]
    exact .var hwf (lpiCtxLookup_zero Δ (LPiTerm.subst σ A))
  | succ n =>
    rw [lpiCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hprev := hσ n C hC
    have hsh := lpimod_typing_shift1 hclosed hprev hwf
    rw [LPiTerm.subst_upSubst_shift1]
    exact hsh

/-- Parallel substitution lemma for `λΠ/(Σ, R)`. -/
theorem lpimod_typing_subst (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c))
    {Γ Δ : LPiCtx Const} {M A : LPiTerm Const} {σ : ℕ → LPiTerm Const}
    (h : LPiModHasType Sig R Γ M A) (hwfΔ : LPiModWF Sig R Δ)
    (hσ : LPiSubstTyped Sig R Γ Δ σ) :
    LPiModHasType Sig R Δ (LPiTerm.subst σ M) (LPiTerm.subst σ A) := by
  induction h using LPiModHasType.ind generalizing Δ σ with
  | var _ hlook => exact hσ _ _ hlook
  | const c _ =>
    rw [LPiTerm.subst_const, LPiTerm.subst_of_closed (hclosed c)]
    exact .const c hwfΔ
  | sort _ hax => exact .sort hwfΔ hax
  | pi _ _ hr ihA ihB =>
    have hA' := ihA hwfΔ hσ
    have hwf' : LPiModWF Sig R (LPiTerm.subst σ _ :: Δ) := .decl hA'
    exact .pi hA' (ihB hwf' (lpiSubstTyped_up hclosed hσ hwf')) hr
  | lam _ _ ihM ihPi =>
    have hPi' := ihPi hwfΔ hσ
    rcases lpimod_inv_pi hPi' with ⟨_, _, _, hA', _, _, _⟩
    have hwf' : LPiModWF Sig R (LPiTerm.subst σ _ :: Δ) := .decl hA'
    exact .lam (ihM hwf' (lpiSubstTyped_up hclosed hσ hwf')) hPi'
  | app _ _ ihM ihN =>
    rw [LPiTerm.subst_subst0]
    exact .app (ihM hwfΔ hσ) (ihN hwfΔ hσ)
  | conv _ _ hc ihM ihB =>
    exact .conv (ihM hwfΔ hσ) (ihB hwfΔ hσ) (hc.subst σ)

/-- Single substitution lemma for `λΠ/(Σ, R)`. -/
theorem lpimod_typing_subst0 (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c))
    {Γ : LPiCtx Const} {A M B N : LPiTerm Const}
    (hM : LPiModHasType Sig R (A :: Γ) M B) (hN : LPiModHasType Sig R Γ N A) :
    LPiModHasType Sig R Γ (LPiTerm.subst0 N M) (LPiTerm.subst0 N B) := by
  have hwfΓ := lpimod_wf_of_hasType hN
  apply lpimod_typing_subst hclosed hM hwfΓ
  intro i T hlook
  cases i with
  | zero =>
    rw [lpiCtxLookup_cons_zero_iff] at hlook
    subst hlook
    change LPiModHasType Sig R Γ N (LPiTerm.subst0 N (LPiTerm.shift 1 A))
    rw [LPiTerm.subst0_shift1]
    exact hN
  | succ n =>
    rw [lpiCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hEq : LPiTerm.subst (LPiTerm.consSubst N .var) (LPiTerm.shift 1 C) = C :=
      LPiTerm.subst0_shift1 N C
    rw [hEq]
    exact .var hwfΓ hC

/-- Every constant in a well-formed signature has a well-sorted type in any well-formed context. -/
theorem lpimod_sig_const_sort (hSig : LPiSigWF Sig) {Γ : LPiCtx Const}
    (hwf : LPiModWF Sig R Γ) (c : Const) :
    ∃ s : LPiSort, LPiModHasType Sig R Γ (Sig.ty c) (.sort s) := by
  rw [lpiSigWF_iff] at hSig
  rcases hSig c with ⟨hc, _, s, hty⟩
  have hclosed : ∀ c', LPiTerm.Closed (Sig.ty c') := fun c' ↦ (hSig c').1
  have hR : LPiModHasType Sig R [] (Sig.ty c) (.sort s) :=
    lpimod_typing_mono (Set.empty_subset R) hty
  exact ⟨s, lpimod_typing_weaken_empty hclosed hR hc (LPiTerm.closed_sort s) hwf⟩

/-! #### Unconditional Theorems: Correctness of Types and Top-Sort Types -/

/-- **Correctness of types** for `λΠ/(Σ, R)` (Section 3, `main.tex:532-536`): if
`Γ ⊢_{λΠ/} M : A`, then `WF(Γ)` and either `Γ ⊢_{λΠ/} A : s` for some `s ∈ {Type, Kind}` or
`A = Kind`. Holds unconditionally for every well-formed signature `Σ` and rule set `R`. -/
theorem lpimod_correctness_of_types (hSig : LPiSigWF Sig)
    {Γ : LPiCtx Const} {M A : LPiTerm Const} (h : LPiModHasType Sig R Γ M A) :
    LPiModWF Sig R Γ ∧ ((∃ s : LPiSort, LPiModHasType Sig R Γ A (.sort s)) ∨ A = .sort .kind) := by
  have hclosed : ∀ c, LPiTerm.Closed (Sig.ty c) := fun c ↦ ((lpiSigWF_iff Sig).mp hSig c).1
  refine ⟨lpimod_wf_of_hasType h, ?_⟩
  induction h using LPiModHasType.ind with
  | var hwf hlook => exact Or.inl (lpimod_wf_lookup_sort hclosed hwf hlook)
  | const c hwf => exact Or.inl (lpimod_sig_const_sort hSig hwf c)
  | sort _ hax =>
    rw [lpiAx_iff] at hax
    exact Or.inr (congrArg LPiTerm.sort hax.2)
  | @pi Γ A B s₁ s₂ s₃ hA _ hr _ _ =>
    cases s₃ with
    | type => exact Or.inl ⟨.kind, .sort (lpimod_wf_of_hasType hA) lpiAx_type_kind⟩
    | kind => exact Or.inr rfl
  | lam _ hPi _ _ => exact Or.inl ⟨_, hPi⟩
  | @app Γ M N A₀ B hM hN ihM _ =>
    rcases ihM with ⟨_, hPi⟩ | hEq
    · rcases lpimod_inv_pi hPi with ⟨_, s₂, _, _, hB, _, _⟩
      exact Or.inl ⟨s₂, lpimod_typing_subst0 hclosed hB hN⟩
    · cases hEq
  | conv _ hB _ _ _ => exact Or.inl ⟨_, hB⟩

/-- **Top-sort types** for `λΠ/(Σ, R)` (Section 3, `main.tex:538-541`): if
`Γ ⊢_{λΠ/} A : Kind`, then either `A = Type` or `A = Π x : B. C` for some `B, C` with
`Γ, x : B ⊢_{λΠ/} C : Kind`. Holds unconditionally for every well-formed signature `Σ` and `R`. -/
theorem lpimod_top_sort_types (hSig : LPiSigWF Sig)
    {Γ : LPiCtx Const} {A : LPiTerm Const} (h : LPiModHasType Sig R Γ A (.sort .kind)) :
    A = .sort .type ∨
      ∃ B C : LPiTerm Const, A = .pi B C ∧ LPiModHasType Sig R (B :: Γ) C (.sort .kind) := by
  have hclosed : ∀ c, LPiTerm.Closed (Sig.ty c) := fun c ↦ ((lpiSigWF_iff Sig).mp hSig c).1
  generalize hty : LPiTerm.sort .kind = T at h
  induction h using LPiModHasType.ind with
  | var hwf hlook =>
    subst hty
    rcases lpimod_wf_lookup_sort hclosed hwf hlook with ⟨_, hs⟩
    exact (lpimod_not_kind_typed hs).elim
  | const c hwf =>
    rcases lpimod_sig_const_sort hSig hwf c with ⟨_, hs⟩
    rw [← hty] at hs
    exact (lpimod_not_kind_typed hs).elim
  | sort _ hax =>
    rw [lpiAx_iff] at hax
    exact Or.inl (congrArg LPiTerm.sort hax.1)
  | @pi Γ B C s₁ s₂ s₃ _ hC hr _ _ =>
    cases hty
    rw [lpiRule_iff] at hr
    rcases hr with ⟨_, rfl⟩
    exact Or.inr ⟨B, C, rfl, hC⟩
  | lam _ _ _ _ => cases hty
  | @app Γ M N A₀ B hM hN _ _ =>
    rcases (lpimod_correctness_of_types hSig hM).2 with ⟨_, hPi⟩ | hEq
    · rcases lpimod_inv_pi hPi with ⟨_, _, _, _, hB, _, _⟩
      have hsub := lpimod_typing_subst0 hclosed hB hN
      rw [← hty] at hsub
      exact (lpimod_not_kind_typed hsub).elim
    · cases hEq
  | conv _ hB _ _ _ =>
    subst hty
    exact (lpimod_not_kind_typed hB).elim

/-! #### Context Conversion -/

private theorem lpimod_ctx_conv_id_subst (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c)) :
    ∀ {Γ Δ : LPiCtx Const}, LPiModWF Sig R Γ → LPiModWF Sig R Δ → LPiCtxConv R Γ Δ →
      LPiSubstTyped Sig R Γ Δ .var
  | [], _, _, _, _ => by
    intro i A hlook; simp at hlook
  | A :: Γ₀, Δ, hwfΓ, hwfΔ, hcc => by
    cases hcc with
    | cons hAB hcc' =>
      rename_i B Δ₀
      cases hwfΓ with
      | @decl _ _ sA hA =>
        cases hwfΔ with
        | decl hB =>
          have hwfΓ₀ := lpimod_wf_of_hasType hA
          have hwfΔ₀ := lpimod_wf_of_hasType hB
          have hsub₀ := lpimod_ctx_conv_id_subst hclosed hwfΓ₀ hwfΔ₀ hcc'
          have hAΔ₀ : LPiModHasType Sig R Δ₀ A (.sort sA) := by
            simpa using lpimod_typing_subst hclosed hA hwfΔ₀ hsub₀
          intro i T hlook
          rw [LPiTerm.subst_var]
          cases i with
          | zero =>
            rw [lpiCtxLookup_cons_zero_iff] at hlook
            subst hlook
            exact .conv (.var (.decl hB) (lpiCtxLookup_zero Δ₀ B))
              (lpimod_typing_shift1 hclosed hAΔ₀ (.decl hB))
              (LPiBetaRConv.ren (· + 1) (Relation.EqvGen.symm _ _ hAB))
          | succ n =>
            rw [lpiCtxLookup_cons_succ_iff] at hlook
            rcases hlook with ⟨C, hC, rfl⟩
            have hprev := hsub₀ n C hC
            rw [LPiTerm.subst_var] at hprev
            exact lpimod_typing_shift1 hclosed hprev (.decl hB)

/-- Context conversion lemma for `λΠ/(Σ, R)`. -/
theorem lpimod_typing_ctx_conv (hclosed : ∀ c, LPiTerm.Closed (Sig.ty c))
    {Γ Δ : LPiCtx Const} {M A : LPiTerm Const}
    (h : LPiModHasType Sig R Γ M A) (hwfΔ : LPiModWF Sig R Δ) (hcc : LPiCtxConv R Γ Δ) :
    LPiModHasType Sig R Δ M A := by
  have hsub := lpimod_ctx_conv_id_subst hclosed (lpimod_wf_of_hasType h) hwfΔ hcc
  simpa using lpimod_typing_subst hclosed h hwfΔ hsub

/-- Reflexivity of `LPiCtxConv`. -/
theorem lpiCtxConv_refl (Γ : LPiCtx Const) : LPiCtxConv R Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

/-- Unfolding characterization of `LPiCtxConv`. -/
theorem lpiCtxConv_iff {Γ Δ : LPiCtx Const} :
    LPiCtxConv R Γ Δ ↔ List.Forall₂ (LPiBetaRConv R) Γ Δ := Iff.rfl

/-- Empty contexts are convertible. -/
theorem LPiCtxConv.nil : LPiCtxConv R ([] : LPiCtx Const) [] := List.Forall₂.nil

/-- Context conversion is compatible with extending by convertible types. -/
theorem LPiCtxConv.cons {A B : LPiTerm Const} {Γ Δ : LPiCtx Const}
    (hAB : LPiBetaRConv R A B) (hΓΔ : LPiCtxConv R Γ Δ) :
    LPiCtxConv R (A :: Γ) (B :: Δ) :=
  List.Forall₂.cons hAB hΓΔ

/-- Symmetry of `LPiCtxConv`. -/
theorem lpiCtxConv_symm {Γ Δ : LPiCtx Const} (h : LPiCtxConv R Γ Δ) : LPiCtxConv R Δ Γ :=
  h.flip.imp (fun _ _ hc ↦ Relation.EqvGen.symm _ _ hc)

/-! ### Sharp Repaired Section 3 Theorems (Product Compatibility, Uniqueness, Subject Reduction) -/

/-- No rule in `R` reduces a dependent product `Π x : A. B` at the root. -/
def NoPiRootRed (R : Set (RewriteRule Const)) : Prop :=
  ∀ A B T : LPiTerm Const, LPiStepR R (.pi A B) T →
    (∃ A', T = .pi A' B ∧ LPiStepR R A A') ∨
    (∃ B', T = .pi A B' ∧ LPiStepR R B B')

theorem noPiRootRed_iff (R : Set (RewriteRule Const)) :
    NoPiRootRed R ↔
      ∀ A B T : LPiTerm Const, LPiStepR R (.pi A B) T →
        (∃ A', T = .pi A' B ∧ LPiStepR R A A') ∨
        (∃ B', T = .pi A B' ∧ LPiStepR R B B') :=
  Iff.rfl

/-- No rule in `R` reduces a sort `s ∈ {Type, Kind}` at the root. -/
def NoSortRootRed (R : Set (RewriteRule Const)) : Prop :=
  ∀ (s : LPiSort) (T : LPiTerm Const), ¬ LPiStepR R (.sort s) T

theorem noSortRootRed_iff (R : Set (RewriteRule Const)) :
    NoSortRootRed R ↔ ∀ (s : LPiSort) (T : LPiTerm Const), ¬ LPiStepR R (.sort s) T :=
  Iff.rfl

/-- Every rule instance in `R` preserves typing in `λΠ/(Σ, R)` (the Blanqui 2005 subject-reduction
condition for rewrite rules). -/
def RulesPreserveTyping (Sig : LPiSig Const) (R : Set (RewriteRule Const)) : Prop :=
  ∀ (Γ : LPiCtx Const) (r : RewriteRule Const) (σ : ℕ → LPiTerm Const) (A : LPiTerm Const),
    r ∈ R →
    LPiModHasType Sig R Γ (LPiTerm.subst σ r.lhs) A →
    LPiModHasType Sig R Γ (LPiTerm.subst σ r.rhs) A

theorem rulesPreserveTyping_iff (Sig : LPiSig Const) (R : Set (RewriteRule Const)) :
    RulesPreserveTyping Sig R ↔
      ∀ (Γ : LPiCtx Const) (r : RewriteRule Const) (σ : ℕ → LPiTerm Const) (A : LPiTerm Const),
        r ∈ R →
        LPiModHasType Sig R Γ (LPiTerm.subst σ r.lhs) A →
        LPiModHasType Sig R Γ (LPiTerm.subst σ r.rhs) A :=
  Iff.rfl

theorem lpi_betaRStar_sort_inv (hNoSort : NoSortRootRed R)
    {s : LPiSort} {T : LPiTerm Const} (h : LPiBetaRStar R (.sort s) T) :
    T = .sort s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    rw [lpiStepBetaR_iff] at hstep
    rcases hstep with hb | hr
    · cases hb
    · exact (hNoSort s _ hr).elim

theorem lpi_betaRConv_sort_inj (hConf : Relation.Confluent (LPiStepBetaR R))
    (hNoSort : NoSortRootRed R) {s₁ s₂ : LPiSort}
    (h : LPiBetaRConv R (.sort s₁) (.sort s₂)) : s₁ = s₂ := by
  have hCR : Relation.ChurchRosser (LPiStepBetaR R) :=
    (Relation.confluent_iff_churchRosser (r := LPiStepBetaR R)).mp hConf
  rcases hCR h with ⟨T, h₁, h₂⟩
  have e₁ := lpi_betaRStar_sort_inv hNoSort h₁
  have e₂ := lpi_betaRStar_sort_inv hNoSort h₂
  rw [e₁] at e₂
  injection e₂

theorem lpi_betaRStar_pi_inv (hNoPi : NoPiRootRed R)
    {A B T : LPiTerm Const} (h : LPiBetaRStar R (.pi A B) T) :
    ∃ A' B', T = .pi A' B' ∧ LPiBetaRStar R A A' ∧ LPiBetaRStar R B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨A₁, B₁, rfl, hA, hB⟩
    rw [lpiStepBetaR_iff] at hstep
    rcases hstep with hb | hr
    · cases hb with
      | piL hA' => exact ⟨_, B₁, rfl, hA.tail (.of_beta hA'), hB⟩
      | piR hB' => exact ⟨A₁, _, rfl, hA, hB.tail (.of_beta hB')⟩
    · rcases hNoPi A₁ B₁ _ hr with ⟨A', rfl, hA'⟩ | ⟨B', rfl, hB'⟩
      · exact ⟨A', B₁, rfl, hA.tail (.of_r hA'), hB⟩
      · exact ⟨A₁, B', rfl, hA, hB.tail (.of_r hB')⟩

theorem lpi_betaRConv_sort_ne_pi (hConf : Relation.Confluent (LPiStepBetaR R))
    (hNoPi : NoPiRootRed R) (hNoSort : NoSortRootRed R)
    {s : LPiSort} {A B : LPiTerm Const}
    (h : LPiBetaRConv R (.sort s) (.pi A B)) : False := by
  have hCR : Relation.ChurchRosser (LPiStepBetaR R) :=
    (Relation.confluent_iff_churchRosser (r := LPiStepBetaR R)).mp hConf
  rcases hCR h with ⟨T, h₁, h₂⟩
  have e₁ := lpi_betaRStar_sort_inv hNoSort h₁
  rcases lpi_betaRStar_pi_inv hNoPi h₂ with ⟨_, _, e₂, _, _⟩
  rw [e₁] at e₂
  cases e₂

/-- **Product compatibility** for `λΠ/(Σ, R)` (Section 3, `main.tex:544-547`, sharp repair with
`NoPiRootRed R`): assuming `⟶_{βR}` is confluent and no rule reduces a `Π`-type at the root,
`Π x : A. B ≡_{βR} Π x : A'. B'` implies `A ≡_{βR} A'` and `B ≡_{βR} B'`. -/
theorem lpimod_product_compatibility (hConf : Relation.Confluent (LPiStepBetaR R))
    (hNoPi : NoPiRootRed R) {A B A' B' : LPiTerm Const}
    (h : LPiBetaRConv R (.pi A B) (.pi A' B')) :
    LPiBetaRConv R A A' ∧ LPiBetaRConv R B B' := by
  have hCR : Relation.ChurchRosser (LPiStepBetaR R) :=
    (Relation.confluent_iff_churchRosser (r := LPiStepBetaR R)).mp hConf
  rcases hCR h with ⟨T, h₁, h₂⟩
  rcases lpi_betaRStar_pi_inv hNoPi h₁ with ⟨A₁, B₁, rfl, hA₁, hB₁⟩
  rcases lpi_betaRStar_pi_inv hNoPi h₂ with ⟨A₂, B₂, hEq, hA₂, hB₂⟩
  injection hEq with hAe hBe
  subst hAe; subst hBe
  exact ⟨.trans _ _ _ (LPiBetaRConv.of_star hA₁) (.symm _ _ (LPiBetaRConv.of_star hA₂)),
    .trans _ _ _ (LPiBetaRConv.of_star hB₁) (.symm _ _ (LPiBetaRConv.of_star hB₂))⟩

/-- **Uniqueness of types** for `λΠ/(Σ, R)` (Section 3, `main.tex:554-557`, sharp repair with
`NoPiRootRed R` and `NoSortRootRed R`). -/
theorem lpimod_uniqueness_of_types (hConf : Relation.Confluent (LPiStepBetaR R))
    (hNoPi : NoPiRootRed R) (hNoSort : NoSortRootRed R)
    {Γ : LPiCtx Const} {M A B : LPiTerm Const}
    (hA : LPiModHasType Sig R Γ M A) (hB : LPiModHasType Sig R Γ M B) :
    LPiBetaRConv R A B := by
  induction hA using LPiModHasType.ind generalizing B with
  | var _ hlook =>
    rcases lpimod_inv_var hB with ⟨A', hlook', hconv⟩
    rw [lpiCtxLookup_unique hlook hlook']
    exact hconv
  | const c _ =>
    exact lpimod_inv_const hB
  | sort _ hax =>
    rcases lpimod_inv_sort hB with ⟨s₂', hax', hconv⟩
    rw [lpiAx_iff] at hax hax'
    rw [hax.2, ← hax'.2]
    exact hconv
  | pi _ _ hr ihA ihB =>
    rcases lpimod_inv_pi hB with ⟨s₁', s₂', s₃', hA', hB', hr', hconv⟩
    have hs₂ := lpi_betaRConv_sort_inj hConf hNoSort (ihB hB')
    subst hs₂
    rw [lpiRule_iff] at hr hr'
    rw [← hr.2, hr'.2]
    exact hconv
  | lam _ _ ihM _ =>
    rcases lpimod_inv_lam hB with ⟨B', _, hM', _, hconv⟩
    exact .trans _ _ _ (LPiBetaRConv.pi (.refl _) (ihM hM')) hconv
  | app _ _ ihM _ =>
    rcases lpimod_inv_app hB with ⟨_, B', hM', _, hconv⟩
    have hBconv := (lpimod_product_compatibility hConf hNoPi (ihM hM')).2
    exact .trans _ _ _ (LPiBetaRConv.subst0 (.refl _) hBconv) hconv
  | conv _ _ hc ihM _ =>
    exact .trans _ _ _ (.symm _ _ hc) (ihM hB)

private theorem lpimod_conv_to_target
    {Γ : LPiCtx Const} {M' T₀ T : LPiTerm Const}
    (hM' : LPiModHasType Sig R Γ M' T₀)
    (hT : (∃ s : LPiSort, LPiModHasType Sig R Γ T (.sort s)) ∨ T = .sort .kind)
    (hconv : LPiBetaRConv R T₀ T)
    (hkind_eq : T = .sort .kind → T₀ = .sort .kind) :
    LPiModHasType Sig R Γ M' T := by
  rcases hT with ⟨s, hTs⟩ | rfl
  · exact .conv hM' hTs hconv
  · rw [hkind_eq rfl] at hM'
    exact hM'

/-- Single-step β-subject reduction for `λΠ/(Σ, R)`. -/
theorem lpimod_subject_reduction_beta (hSig : LPiSigWF Sig)
    (hConf : Relation.Confluent (LPiStepBetaR R))
    (hNoPi : NoPiRootRed R) (hNoSort : NoSortRootRed R)
    {Γ : LPiCtx Const} {M M' A : LPiTerm Const}
    (h : LPiModHasType Sig R Γ M A) (hstep : LPiBetaStep M M') :
    LPiModHasType Sig R Γ M' A := by
  have hclosed : ∀ c, LPiTerm.Closed (Sig.ty c) := fun c ↦ ((lpiSigWF_iff Sig).mp hSig c).1
  have hT := (lpimod_correctness_of_types hSig h).2
  induction hstep generalizing Γ A with
  | beta A₀ M₀ N =>
    rcases lpimod_inv_app h with ⟨A₁, B₁, hLam, hN, hconv⟩
    rcases lpimod_inv_lam hLam with ⟨B₀, s, hM₀, hPi₀, hconvPi⟩
    rcases lpimod_product_compatibility hConf hNoPi hconvPi with ⟨hAconv, hBconv⟩
    rcases lpimod_inv_pi hPi₀ with ⟨_, _, _, hA₀, _, _, _⟩
    have hN' : LPiModHasType Sig R Γ N A₀ := .conv hN hA₀ (.symm _ _ hAconv)
    have hsub := lpimod_typing_subst0 hclosed hM₀ hN'
    refine lpimod_conv_to_target hsub hT
      (.trans _ _ _ (LPiBetaRConv.subst0 (.refl _) hBconv) hconv) ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | appL _ ih =>
    rcases lpimod_inv_app h with ⟨_, _, hM, hN, hconv⟩
    have hM' := ih hM (lpimod_correctness_of_types hSig hM).2
    refine lpimod_conv_to_target (.app hM' hN) hT hconv ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | appR hNstep ih =>
    rcases lpimod_inv_app h with ⟨_, _, hM, hN, hconv⟩
    have hN' := ih hN (lpimod_correctness_of_types hSig hN).2
    have hconv' : LPiBetaRConv R (LPiTerm.subst0 _ _) A :=
      .trans _ _ _ (LPiBetaRConv.subst0 (.symm _ _ (.rel _ _ (.of_beta hNstep))) (.refl _)) hconv
    refine lpimod_conv_to_target (.app hM hN') hT hconv' ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | lamL hAstep ih =>
    rcases lpimod_inv_lam h with ⟨B, _, hM, hPi, hconv⟩
    rcases lpimod_inv_pi hPi with ⟨_, _, s₃, hA, hB, hr, _⟩
    have hA' := ih hA (lpimod_correctness_of_types hSig hA).2
    have hwf' : LPiModWF Sig R (_ :: Γ) := .decl hA'
    have hcc : LPiCtxConv R (_ :: Γ) (_ :: Γ) :=
      .cons (.rel _ _ (.of_beta hAstep)) (lpiCtxConv_refl Γ)
    have hB' := lpimod_typing_ctx_conv hclosed hB hwf' hcc
    have hM' := lpimod_typing_ctx_conv hclosed hM hwf' hcc
    have hPi' : LPiModHasType Sig R Γ (.pi _ B) (.sort s₃) := .pi hA' hB' hr
    have hconv' : LPiBetaRConv R (.pi _ B) A :=
      .trans _ _ _ (.symm _ _ (.rel _ _ (.of_beta (.piL hAstep)))) hconv
    refine lpimod_conv_to_target (.lam hM' hPi') hT hconv' ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | lamR _ ih =>
    rcases lpimod_inv_lam h with ⟨_, _, hM, hPi, hconv⟩
    have hM' := ih hM (lpimod_correctness_of_types hSig hM).2
    refine lpimod_conv_to_target (.lam hM' hPi) hT hconv ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | piL hAstep ih =>
    rcases lpimod_inv_pi h with ⟨_, _, _, hA, hB, hr, hconv⟩
    have hA' := ih hA (lpimod_correctness_of_types hSig hA).2
    have hwf' : LPiModWF Sig R (_ :: Γ) := .decl hA'
    have hcc : LPiCtxConv R (_ :: Γ) (_ :: Γ) :=
      .cons (.rel _ _ (.of_beta hAstep)) (lpiCtxConv_refl Γ)
    have hB' := lpimod_typing_ctx_conv hclosed hB hwf' hcc
    refine lpimod_conv_to_target (.pi hA' hB' hr) hT hconv ?_
    intro hEq; subst hEq
    exact congrArg LPiTerm.sort (lpi_betaRConv_sort_inj hConf hNoSort hconv)
  | piR _ ih =>
    rcases lpimod_inv_pi h with ⟨_, _, _, hA, hB, hr, hconv⟩
    have hB' := ih hB (lpimod_correctness_of_types hSig hB).2
    refine lpimod_conv_to_target (.pi hA hB' hr) hT hconv ?_
    intro hEq; subst hEq
    exact congrArg LPiTerm.sort (lpi_betaRConv_sort_inj hConf hNoSort hconv)

/-- Single-step `R`-subject reduction for `λΠ/(Σ, R)`. -/
theorem lpimod_subject_reduction_r (hSig : LPiSigWF Sig)
    (hConf : Relation.Confluent (LPiStepBetaR R))
    (hNoSort : NoSortRootRed R)
    (hPres : RulesPreserveTyping Sig R)
    {Γ : LPiCtx Const} {M M' A : LPiTerm Const}
    (h : LPiModHasType Sig R Γ M A) (hstep : LPiStepR R M M') :
    LPiModHasType Sig R Γ M' A := by
  have hclosed : ∀ c, LPiTerm.Closed (Sig.ty c) := fun c ↦ ((lpiSigWF_iff Sig).mp hSig c).1
  have hT := (lpimod_correctness_of_types hSig h).2
  induction hstep generalizing Γ A with
  | rule hr σ => exact hPres Γ _ σ A hr h
  | appL _ ih =>
    rcases lpimod_inv_app h with ⟨_, _, hM, hN, hconv⟩
    have hM' := ih hM (lpimod_correctness_of_types hSig hM).2
    refine lpimod_conv_to_target (.app hM' hN) hT hconv ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | appR hNstep ih =>
    rcases lpimod_inv_app h with ⟨_, _, hM, hN, hconv⟩
    have hN' := ih hN (lpimod_correctness_of_types hSig hN).2
    have hconv' : LPiBetaRConv R (LPiTerm.subst0 _ _) A :=
      .trans _ _ _ (LPiBetaRConv.subst0 (.symm _ _ (.rel _ _ (.of_r hNstep))) (.refl _)) hconv
    refine lpimod_conv_to_target (.app hM hN') hT hconv' ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | lamL hAstep ih =>
    rcases lpimod_inv_lam h with ⟨B, _, hM, hPi, hconv⟩
    rcases lpimod_inv_pi hPi with ⟨_, _, s₃, hA, hB, hr, _⟩
    have hA' := ih hA (lpimod_correctness_of_types hSig hA).2
    have hwf' : LPiModWF Sig R (_ :: Γ) := .decl hA'
    have hcc : LPiCtxConv R (_ :: Γ) (_ :: Γ) :=
      .cons (.rel _ _ (.of_r hAstep)) (lpiCtxConv_refl Γ)
    have hB' := lpimod_typing_ctx_conv hclosed hB hwf' hcc
    have hM' := lpimod_typing_ctx_conv hclosed hM hwf' hcc
    have hPi' : LPiModHasType Sig R Γ (.pi _ B) (.sort s₃) := .pi hA' hB' hr
    have hconv' : LPiBetaRConv R (.pi _ B) A :=
      .trans _ _ _ (.symm _ _ (.rel _ _ (.of_r (.piL hAstep)))) hconv
    refine lpimod_conv_to_target (.lam hM' hPi') hT hconv' ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | lamR _ ih =>
    rcases lpimod_inv_lam h with ⟨_, _, hM, hPi, hconv⟩
    have hM' := ih hM (lpimod_correctness_of_types hSig hM).2
    refine lpimod_conv_to_target (.lam hM' hPi) hT hconv ?_
    intro hEq; subst hEq
    rcases lpimod_top_sort_types hSig h with hC | ⟨_, _, hC, _⟩ <;> cases hC
  | piL hAstep ih =>
    rcases lpimod_inv_pi h with ⟨_, _, _, hA, hB, hr, hconv⟩
    have hA' := ih hA (lpimod_correctness_of_types hSig hA).2
    have hwf' : LPiModWF Sig R (_ :: Γ) := .decl hA'
    have hcc : LPiCtxConv R (_ :: Γ) (_ :: Γ) :=
      .cons (.rel _ _ (.of_r hAstep)) (lpiCtxConv_refl Γ)
    have hB' := lpimod_typing_ctx_conv hclosed hB hwf' hcc
    refine lpimod_conv_to_target (.pi hA' hB' hr) hT hconv ?_
    intro hEq; subst hEq
    exact congrArg LPiTerm.sort (lpi_betaRConv_sort_inj hConf hNoSort hconv)
  | piR _ ih =>
    rcases lpimod_inv_pi h with ⟨_, _, _, hA, hB, hr, hconv⟩
    have hB' := ih hB (lpimod_correctness_of_types hSig hB).2
    refine lpimod_conv_to_target (.pi hA hB' hr) hT hconv ?_
    intro hEq; subst hEq
    exact congrArg LPiTerm.sort (lpi_betaRConv_sort_inj hConf hNoSort hconv)

/-- **Subject reduction** for `λΠ/(Σ, R)` (Section 3, `main.tex:549-552`, sharp repair with
`NoPiRootRed R`, `NoSortRootRed R`, and `RulesPreserveTyping Sig R`). -/
theorem lpimod_subject_reduction (hSig : LPiSigWF Sig)
    (hConf : Relation.Confluent (LPiStepBetaR R))
    (hNoPi : NoPiRootRed R) (hNoSort : NoSortRootRed R)
    (hPres : RulesPreserveTyping Sig R)
    {Γ : LPiCtx Const} {M M' A : LPiTerm Const}
    (h : LPiModHasType Sig R Γ M A) (hred : LPiBetaRStar R M M') :
    LPiModHasType Sig R Γ M' A := by
  induction hred with
  | refl => exact h
  | tail _ hstep ih =>
    rw [lpiStepBetaR_iff] at hstep
    rcases hstep with hb | hr
    · exact lpimod_subject_reduction_beta hSig hConf hNoPi hNoSort ih hb
    · exact lpimod_subject_reduction_r hSig hConf hNoSort hPres ih hr

end LPiModCore

end Papers.arxiv_1504_05038
