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

public import Papers.arxiv_1504_05038.PTS.Syntax

/-!
# Pure Type Systems: Typing Rules, Metatheory, and Examples

This module defines the typing rules of Pure Type Systems (Figure 1, `fig:typing-rules-pts`,
`main.tex:266-336`), establishes the complete PTS metatheory recalled in Section 2 of Assaf
(`arXiv:1504.05038`), and formalizes the running examples (`λ→`, `λ2`, `λP`, `λC`, `λHOL`, `λU⁻`,
and the polymorphic identity function).

## Main definitions

* `Papers.arxiv_1504_05038.PTSWF`, `Papers.arxiv_1504_05038.PTSHasType`: well-formed contexts
  and typing derivations of `λS`.
* `Papers.arxiv_1504_05038.PTSIsGammaTerm`, `Papers.arxiv_1504_05038.PTSIsGammaType`:
  `Γ`-terms and `Γ`-types of `λS`.
* `Papers.arxiv_1504_05038.holSpec`, `uMinusSpec`, `stlcSpec`, `sysFSpec`, `lpiSpec`, `cocSpec`.

## Main results

* `Papers.arxiv_1504_05038.pts_correctness_of_types` (Section 2, `main.tex:363-367`).
* `Papers.arxiv_1504_05038.pts_top_sort_types` (`thm:pts-top-sort-types`, `main.tex:378-382`).
* `Papers.arxiv_1504_05038.pts_subject_reduction` (Section 2, `main.tex:395-398`).
* `Papers.arxiv_1504_05038.pts_uniqueness_of_types` (Section 2, `main.tex:401-404`).
-/

public section

namespace Papers.arxiv_1504_05038

universe u v

/-! ### Typing Rules of `λS` (Figure 1, `fig:typing-rules-pts`) -/

mutual
  /-- Context well-formedness `WF_{λS}(Γ)` (Figure 1, `main.tex:291-336`). -/
  inductive PTSWF {Srt : Type u} (S : PTSSpec Srt) : PTSCtx Srt → Prop where
    | empty : PTSWF S []
    | decl {Γ : PTSCtx Srt} {A : PTSTerm Srt} {s : Srt} :
        PTSHasType S Γ A (.sort s) → PTSWF S (A :: Γ)

  /-- Typing judgment `Γ ⊢_{λS} M : A` (Figure 1, `main.tex:291-336`). -/
  inductive PTSHasType {Srt : Type u} (S : PTSSpec Srt) :
      PTSCtx Srt → PTSTerm Srt → PTSTerm Srt → Prop where
    | var {Γ : PTSCtx Srt} {i : ℕ} {A : PTSTerm Srt} :
        PTSWF S Γ → ptsCtxLookup Γ i A → PTSHasType S Γ (.var i) A
    | sort {Γ : PTSCtx Srt} {s₁ s₂ : Srt} :
        PTSWF S Γ → S.ax s₁ s₂ → PTSHasType S Γ (.sort s₁) (.sort s₂)
    | pi {Γ : PTSCtx Srt} {A B : PTSTerm Srt} {s₁ s₂ s₃ : Srt} :
        PTSHasType S Γ A (.sort s₁) →
        PTSHasType S (A :: Γ) B (.sort s₂) →
        S.rule s₁ s₂ s₃ →
        PTSHasType S Γ (.pi A B) (.sort s₃)
    | lam {Γ : PTSCtx Srt} {A M B : PTSTerm Srt} {s : Srt} :
        PTSHasType S (A :: Γ) M B →
        PTSHasType S Γ (.pi A B) (.sort s) →
        PTSHasType S Γ (.lam A M) (.pi A B)
    | app {Γ : PTSCtx Srt} {M N A B : PTSTerm Srt} :
        PTSHasType S Γ M (.pi A B) →
        PTSHasType S Γ N A →
        PTSHasType S Γ (.app M N) (PTSTerm.subst0 N B)
    | conv {Γ : PTSCtx Srt} {M A B : PTSTerm Srt} {s : Srt} :
        PTSHasType S Γ M A →
        PTSHasType S Γ B (.sort s) →
        PTSBetaConv A B →
        PTSHasType S Γ M B
end

/-- Induction principle for `PTSHasType` derivations (ignoring `PTSWF` subproofs). -/
theorem PTSHasType.ind {Srt : Type u} {S : PTSSpec Srt}
    {motive : ∀ (Γ : PTSCtx Srt) (M A : PTSTerm Srt), PTSHasType S Γ M A → Prop}
    (var : ∀ {Γ i A} (hwf : PTSWF S Γ) (hl : ptsCtxLookup Γ i A),
      motive Γ (.var i) A (.var hwf hl))
    (sort : ∀ {Γ s₁ s₂} (hwf : PTSWF S Γ) (hax : S.ax s₁ s₂),
      motive Γ (.sort s₁) (.sort s₂) (.sort hwf hax))
    (pi : ∀ {Γ A B s₁ s₂ s₃} (hA : PTSHasType S Γ A (.sort s₁))
      (hB : PTSHasType S (A :: Γ) B (.sort s₂)) (hr : S.rule s₁ s₂ s₃),
      motive Γ A (.sort s₁) hA → motive (A :: Γ) B (.sort s₂) hB →
      motive Γ (.pi A B) (.sort s₃) (.pi hA hB hr))
    (lam : ∀ {Γ A M B s} (hM : PTSHasType S (A :: Γ) M B)
      (hPi : PTSHasType S Γ (.pi A B) (.sort s)),
      motive (A :: Γ) M B hM → motive Γ (.pi A B) (.sort s) hPi →
      motive Γ (.lam A M) (.pi A B) (.lam hM hPi))
    (app : ∀ {Γ M N A B} (hM : PTSHasType S Γ M (.pi A B)) (hN : PTSHasType S Γ N A),
      motive Γ M (.pi A B) hM → motive Γ N A hN →
      motive Γ (.app M N) (PTSTerm.subst0 N B) (.app hM hN))
    (conv : ∀ {Γ M A B s} (hM : PTSHasType S Γ M A) (hB : PTSHasType S Γ B (.sort s))
      (hc : PTSBetaConv A B),
      motive Γ M A hM → motive Γ B (.sort s) hB →
      motive Γ M B (.conv hM hB hc))
    {Γ : PTSCtx Srt} {M A : PTSTerm Srt} (h : PTSHasType S Γ M A) : motive Γ M A h :=
  @PTSHasType.rec Srt S (fun _ _ ↦ True) motive
    trivial (fun _ _ ↦ trivial)
    (fun hwf hl _ ↦ var hwf hl)
    (fun hwf hax _ ↦ sort hwf hax)
    (fun hA hB hr ihA ihB ↦ pi hA hB hr ihA ihB)
    (fun hM hPi ihM ihPi ↦ lam hM hPi ihM ihPi)
    (fun hM hN ihM ihN ↦ app hM hN ihM ihN)
    (fun hM hB hc ihM ihB ↦ conv hM hB hc ihM ihB)
    Γ M A h

/-- `M` is a `Γ`-term of `λS` when `WF(Γ)` and `Γ ⊢ M : A` for some `A` (`main.tex:285-286`). -/
def PTSIsGammaTerm {Srt : Type u} (S : PTSSpec Srt)
    (Γ : PTSCtx Srt) (M : PTSTerm Srt) : Prop :=
  PTSWF S Γ ∧ ∃ A, PTSHasType S Γ M A

/-- Unfolding characterization of `PTSIsGammaTerm`. -/
theorem ptsIsGammaTerm_iff {Srt : Type u} {S : PTSSpec Srt}
    {Γ : PTSCtx Srt} {M : PTSTerm Srt} :
    PTSIsGammaTerm S Γ M ↔ PTSWF S Γ ∧ ∃ A, PTSHasType S Γ M A := Iff.rfl

/-- `A` is a `Γ`-type of `λS` when `WF(Γ)` and either `Γ ⊢ A : s` or `A = s` for some sort `s`
(`main.tex:287-288`). -/
def PTSIsGammaType {Srt : Type u} (S : PTSSpec Srt)
    (Γ : PTSCtx Srt) (A : PTSTerm Srt) : Prop :=
  PTSWF S Γ ∧ ((∃ s, PTSHasType S Γ A (.sort s)) ∨ ∃ s, A = .sort s)

/-- Unfolding characterization of `PTSIsGammaType`. -/
theorem ptsIsGammaType_iff {Srt : Type u} {S : PTSSpec Srt}
    {Γ : PTSCtx Srt} {A : PTSTerm Srt} :
    PTSIsGammaType S Γ A ↔
      PTSWF S Γ ∧ ((∃ s, PTSHasType S Γ A (.sort s)) ∨ ∃ s, A = .sort s) := Iff.rfl

/-- Well-formedness of the context of a `Γ`-type. -/
theorem PTSIsGammaType.wf {Srt : Type u} {S : PTSSpec Srt} {Γ : PTSCtx Srt} {A : PTSTerm Srt}
    (h : PTSIsGammaType S Γ A) : PTSWF S Γ := h.1

/-- Any sort in a well-formed context is a `Γ`-type. -/
theorem PTSIsGammaType.of_sort {Srt : Type u} {S : PTSSpec Srt} {Γ : PTSCtx Srt}
    (hwf : PTSWF S Γ) (s : Srt) : PTSIsGammaType S Γ (.sort s) :=
  ⟨hwf, Or.inr ⟨s, rfl⟩⟩

/-- Pointwise β-conversion of PTS contexts. -/
def PTSCtxConv {Srt : Type u} (Γ Δ : PTSCtx Srt) : Prop :=
  List.Forall₂ PTSBetaConv Γ Δ

/-- Unfolding characterization of `PTSCtxConv`. -/
theorem ptsCtxConv_iff {Srt : Type u} {Γ Δ : PTSCtx Srt} :
    PTSCtxConv Γ Δ ↔ List.Forall₂ PTSBetaConv Γ Δ := Iff.rfl

/-- Empty contexts are convertible. -/
theorem PTSCtxConv.nil {Srt : Type u} : PTSCtxConv ([] : PTSCtx Srt) [] := List.Forall₂.nil

/-- Context conversion is compatible with extending by β-convertible types. -/
theorem PTSCtxConv.cons {Srt : Type u} {A B : PTSTerm Srt} {Γ Δ : PTSCtx Srt}
    (hAB : PTSBetaConv A B) (hΓΔ : PTSCtxConv Γ Δ) : PTSCtxConv (A :: Γ) (B :: Δ) :=
  List.Forall₂.cons hAB hΓΔ

/-- Transitivity of context conversion. -/
theorem ptsCtxConv_trans {Srt : Type u} :
    ∀ {Γ Δ Θ : PTSCtx Srt}, PTSCtxConv Γ Δ → PTSCtxConv Δ Θ → PTSCtxConv Γ Θ
  | [], [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, _ :: _, List.Forall₂.cons h1 t1, List.Forall₂.cons h2 t2 =>
    List.Forall₂.cons (.trans _ _ _ h1 h2) (ptsCtxConv_trans t1 t2)

section PTSMetatheory

variable {Srt : Type u} {S : PTSSpec Srt}

/-! ### Basic Context Well-Formedness and Generation (Inversion) Lemmas -/

/-- Every derivable typing judgment has a well-formed context. -/
theorem pts_wf_of_hasType {Γ : PTSCtx Srt} {M A : PTSTerm Srt}
    (h : PTSHasType S Γ M A) : PTSWF S Γ := by
  induction h using PTSHasType.ind with
  | var hwf _ => exact hwf
  | sort hwf _ => exact hwf
  | pi _ _ _ ihA _ => exact ihA
  | lam _ _ _ ihPi => exact ihPi
  | app _ _ ihM _ => exact ihM
  | conv _ _ _ ihM _ => exact ihM

/-- Any well-sorted term is a `Γ`-type. -/
theorem PTSIsGammaType.of_hasType {Γ : PTSCtx Srt} {A : PTSTerm Srt} {s : Srt}
    (h : PTSHasType S Γ A (.sort s)) : PTSIsGammaType S Γ A :=
  ⟨pts_wf_of_hasType h, Or.inl ⟨s, h⟩⟩

/-- Generation lemma for variables. -/
theorem pts_inv_var {Γ : PTSCtx Srt} {i : ℕ} {T : PTSTerm Srt}
    (h : PTSHasType S Γ (.var i) T) :
    ∃ A, ptsCtxLookup Γ i A ∧ PTSBetaConv A T := by
  generalize htm : PTSTerm.var i = t at h
  induction h using PTSHasType.ind with
  | var _ hlook =>
    cases htm
    exact ⟨_, hlook, .refl _⟩
  | conv _ _ hconv ih _ =>
    rcases ih htm with ⟨A, hlook, hc⟩
    exact ⟨A, hlook, .trans _ _ _ hc hconv⟩
  | sort _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | lam _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for sorts. -/
theorem pts_inv_sort {Γ : PTSCtx Srt} {s₁ : Srt} {T : PTSTerm Srt}
    (h : PTSHasType S Γ (.sort s₁) T) :
    ∃ s₂, S.ax s₁ s₂ ∧ PTSBetaConv (.sort s₂) T := by
  generalize htm : PTSTerm.sort s₁ = t at h
  induction h using PTSHasType.ind with
  | sort _ hax =>
    cases htm
    exact ⟨_, hax, .refl _⟩
  | conv _ _ hconv ih _ =>
    rcases ih htm with ⟨s₂, hax, hc⟩
    exact ⟨s₂, hax, .trans _ _ _ hc hconv⟩
  | var _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | lam _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for dependent products. -/
theorem pts_inv_pi {Γ : PTSCtx Srt} {A B T : PTSTerm Srt}
    (h : PTSHasType S Γ (.pi A B) T) :
    ∃ s₁ s₂ s₃, PTSHasType S Γ A (.sort s₁) ∧ PTSHasType S (A :: Γ) B (.sort s₂) ∧
      S.rule s₁ s₂ s₃ ∧ PTSBetaConv (.sort s₃) T := by
  generalize htm : PTSTerm.pi A B = t at h
  induction h using PTSHasType.ind with
  | pi hA hB hr _ _ =>
    cases htm
    exact ⟨_, _, _, hA, hB, hr, .refl _⟩
  | conv _ _ hconv ih _ =>
    rcases ih htm with ⟨s₁, s₂, s₃, hA, hB, hr, hc⟩
    exact ⟨s₁, s₂, s₃, hA, hB, hr, .trans _ _ _ hc hconv⟩
  | var _ _ => cases htm
  | sort _ _ => cases htm
  | lam _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for λ-abstractions. -/
theorem pts_inv_lam {Γ : PTSCtx Srt} {A M T : PTSTerm Srt}
    (h : PTSHasType S Γ (.lam A M) T) :
    ∃ B s, PTSHasType S (A :: Γ) M B ∧ PTSHasType S Γ (.pi A B) (.sort s) ∧
      PTSBetaConv (.pi A B) T := by
  generalize htm : PTSTerm.lam A M = t at h
  induction h using PTSHasType.ind with
  | lam hM hPi _ _ =>
    cases htm
    exact ⟨_, _, hM, hPi, .refl _⟩
  | conv _ _ hconv ih _ =>
    rcases ih htm with ⟨B, s, hM, hPi, hc⟩
    exact ⟨B, s, hM, hPi, .trans _ _ _ hc hconv⟩
  | var _ _ => cases htm
  | sort _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | app _ _ _ _ => cases htm

/-- Generation lemma for applications. -/
theorem pts_inv_app {Γ : PTSCtx Srt} {M N T : PTSTerm Srt}
    (h : PTSHasType S Γ (.app M N) T) :
    ∃ A B, PTSHasType S Γ M (.pi A B) ∧ PTSHasType S Γ N A ∧
      PTSBetaConv (PTSTerm.subst0 N B) T := by
  generalize htm : PTSTerm.app M N = t at h
  induction h using PTSHasType.ind with
  | app hM hN _ _ =>
    cases htm
    exact ⟨_, _, hM, hN, .refl _⟩
  | conv _ _ hconv ih _ =>
    rcases ih htm with ⟨A, B, hM, hN, hc⟩
    exact ⟨A, B, hM, hN, .trans _ _ _ hc hconv⟩
  | var _ _ => cases htm
  | sort _ _ => cases htm
  | pi _ _ _ _ _ => cases htm
  | lam _ _ _ _ => cases htm

/-! ### Renaming (Weakening) and Substitution -/

/-- A renaming `ρ` is well-typed from `Γ` to `Δ` if every variable binding in `Γ` maps to the
renamed binding in `Δ`. -/
def PTSRenTyped (Γ Δ : PTSCtx Srt) (ρ : ℕ → ℕ) : Prop :=
  ∀ i A, ptsCtxLookup Γ i A → ptsCtxLookup Δ (ρ i) (PTSTerm.ren ρ A)

/-- Unfolding characterization of `PTSRenTyped`. -/
theorem ptsRenTyped_iff {Γ Δ : PTSCtx Srt} {ρ : ℕ → ℕ} :
    PTSRenTyped Γ Δ ρ ↔
      ∀ i A, ptsCtxLookup Γ i A → ptsCtxLookup Δ (ρ i) (PTSTerm.ren ρ A) := Iff.rfl

/-- Shifting by `1` is a well-typed renaming from `Γ` to `B :: Γ`. -/
theorem ptsRenTyped_shift1 (Γ : PTSCtx Srt) (B : PTSTerm Srt) :
    PTSRenTyped Γ (B :: Γ) (· + 1) :=
  fun _ _ hlook ↦ ptsCtxLookup_succ hlook

theorem ptsRenTyped_up {Γ Δ : PTSCtx Srt} {ρ : ℕ → ℕ} {A : PTSTerm Srt}
    (h : PTSRenTyped Γ Δ ρ) :
    PTSRenTyped (A :: Γ) (PTSTerm.ren ρ A :: Δ) (PTSTerm.upRen ρ) := by
  intro i T hlook
  cases i with
  | zero =>
    rw [ptsCtxLookup_cons_zero_iff] at hlook
    subst hlook
    simp only [PTSTerm.upRen_zero]
    rw [ptsCtxLookup_cons_zero_iff]
    exact PTSTerm.ren_upRen_shift1 ρ A
  | succ n =>
    rw [ptsCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hprev := h n C hC
    simp only [PTSTerm.upRen_succ]
    rw [ptsCtxLookup_cons_succ_iff]
    exact ⟨PTSTerm.ren ρ C, hprev, PTSTerm.ren_upRen_shift1 ρ C⟩

/-- Renaming (weakening) lemma for PTS typing. -/
theorem pts_typing_ren {Γ Δ : PTSCtx Srt} {M A : PTSTerm Srt} {ρ : ℕ → ℕ}
    (h : PTSHasType S Γ M A) (hwfΔ : PTSWF S Δ) (hρ : PTSRenTyped Γ Δ ρ) :
    PTSHasType S Δ (PTSTerm.ren ρ M) (PTSTerm.ren ρ A) := by
  induction h using PTSHasType.ind generalizing Δ ρ with
  | var _ hlook =>
    exact .var hwfΔ (hρ _ _ hlook)
  | sort _ hax =>
    exact .sort hwfΔ hax
  | pi _ _ hr ihA ihB =>
    have hA' := ihA hwfΔ hρ
    have hwf' : PTSWF S (PTSTerm.ren ρ _ :: Δ) := .decl hA'
    exact .pi hA' (ihB hwf' (ptsRenTyped_up hρ)) hr
  | lam _ _ ihM ihPi =>
    have hPi' := ihPi hwfΔ hρ
    rcases pts_inv_pi hPi' with ⟨_, _, _, hA', _, _, _⟩
    have hwf' : PTSWF S (PTSTerm.ren ρ _ :: Δ) := .decl hA'
    exact .lam (ihM hwf' (ptsRenTyped_up hρ)) hPi'
  | app _ _ ihM ihN =>
    rw [PTSTerm.ren_subst0]
    exact .app (ihM hwfΔ hρ) (ihN hwfΔ hρ)
  | conv _ _ hconv ihM ihB =>
    exact .conv (ihM hwfΔ hρ) (ihB hwfΔ hρ) (hconv.ren ρ)

/-- Single-step context weakening. -/
theorem pts_typing_shift1 {Γ : PTSCtx Srt} {M A B : PTSTerm Srt}
    (h : PTSHasType S Γ M A) (hwf : PTSWF S (B :: Γ)) :
    PTSHasType S (B :: Γ) (PTSTerm.shift 1 M) (PTSTerm.shift 1 A) := by
  apply pts_typing_ren h hwf
  intro i T hlook
  exact ptsCtxLookup_succ hlook

/-- Context lookup yields a well-sorted type in a well-formed context. -/
theorem pts_wf_lookup_sort :
    ∀ {Γ : PTSCtx Srt} {i : ℕ} {A : PTSTerm Srt},
      PTSWF S Γ → ptsCtxLookup Γ i A → ∃ s, PTSHasType S Γ A (.sort s)
  | [], _, _, _, hlook => by
    simp at hlook
  | B :: Γ₀, i, A, hwf, hlook => by
    cases hwf with
    | decl hB =>
      cases i with
      | zero =>
        rw [ptsCtxLookup_cons_zero_iff] at hlook
        subst hlook
        exact ⟨_, pts_typing_shift1 hB (.decl hB)⟩
      | succ n =>
        rw [ptsCtxLookup_cons_succ_iff] at hlook
        rcases hlook with ⟨C, hC, rfl⟩
        rcases pts_wf_lookup_sort (pts_wf_of_hasType hB) hC with ⟨s', hCs'⟩
        exact ⟨s', pts_typing_shift1 hCs' (.decl hB)⟩

/-- A parallel substitution `σ` is well-typed from `Γ` to `Δ`. -/
def PTSSubstTyped (S : PTSSpec Srt) (Γ Δ : PTSCtx Srt) (σ : ℕ → PTSTerm Srt) : Prop :=
  ∀ i A, ptsCtxLookup Γ i A → PTSHasType S Δ (σ i) (PTSTerm.subst σ A)

/-- Unfolding characterization of `PTSSubstTyped`. -/
theorem ptsSubstTyped_iff {Γ Δ : PTSCtx Srt} {σ : ℕ → PTSTerm Srt} :
    PTSSubstTyped S Γ Δ σ ↔
      ∀ i A, ptsCtxLookup Γ i A → PTSHasType S Δ (σ i) (PTSTerm.subst σ A) := Iff.rfl

/-- Single-variable substitution `consSubst N .var` is well-typed from `A :: Γ` to `Γ`. -/
theorem ptsSubstTyped_cons0 {Γ : PTSCtx Srt} {A N : PTSTerm Srt}
    (hN : PTSHasType S Γ N A) :
    PTSSubstTyped S (A :: Γ) Γ (PTSTerm.consSubst N .var) := by
  have hwfΓ : PTSWF S Γ := pts_wf_of_hasType hN
  intro i T hlook
  cases i with
  | zero =>
    rw [ptsCtxLookup_cons_zero_iff] at hlook
    subst hlook
    change PTSHasType S Γ N (PTSTerm.subst0 N (PTSTerm.shift 1 A))
    rw [PTSTerm.subst0_shift1]
    exact hN
  | succ n =>
    rw [ptsCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    change PTSHasType S Γ (.var n) (PTSTerm.subst0 N (PTSTerm.shift 1 C))
    rw [PTSTerm.subst0_shift1]
    exact .var hwfΓ hC

theorem ptsSubstTyped_up {Γ Δ : PTSCtx Srt} {σ : ℕ → PTSTerm Srt} {A : PTSTerm Srt}
    (hσ : PTSSubstTyped S Γ Δ σ) (hwf : PTSWF S (PTSTerm.subst σ A :: Δ)) :
    PTSSubstTyped S (A :: Γ) (PTSTerm.subst σ A :: Δ) (PTSTerm.upSubst σ) := by
  intro i T hlook
  cases i with
  | zero =>
    rw [ptsCtxLookup_cons_zero_iff] at hlook
    subst hlook
    rw [PTSTerm.subst_upSubst_shift1]
    exact .var hwf (ptsCtxLookup_zero Δ (PTSTerm.subst σ A))
  | succ n =>
    rw [ptsCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hprev := hσ n C hC
    have hsh := pts_typing_shift1 hprev hwf
    rw [PTSTerm.subst_upSubst_shift1]
    exact hsh

/-- Parallel substitution lemma for PTS typing. -/
theorem pts_typing_subst {Γ Δ : PTSCtx Srt} {M A : PTSTerm Srt} {σ : ℕ → PTSTerm Srt}
    (h : PTSHasType S Γ M A) (hwfΔ : PTSWF S Δ) (hσ : PTSSubstTyped S Γ Δ σ) :
    PTSHasType S Δ (PTSTerm.subst σ M) (PTSTerm.subst σ A) := by
  induction h using PTSHasType.ind generalizing Δ σ with
  | var _ hlook => exact hσ _ _ hlook
  | sort _ hax => exact .sort hwfΔ hax
  | pi _ _ hr ihA ihB =>
    have hA' := ihA hwfΔ hσ
    have hwf' : PTSWF S (PTSTerm.subst σ _ :: Δ) := .decl hA'
    exact .pi hA' (ihB hwf' (ptsSubstTyped_up hσ hwf')) hr
  | lam _ _ ihM ihPi =>
    have hPi' := ihPi hwfΔ hσ
    rcases pts_inv_pi hPi' with ⟨_, _, _, hA', _, _, _⟩
    have hwf' : PTSWF S (PTSTerm.subst σ _ :: Δ) := .decl hA'
    exact .lam (ihM hwf' (ptsSubstTyped_up hσ hwf')) hPi'
  | app _ _ ihM ihN =>
    rw [PTSTerm.subst_subst0]
    exact .app (ihM hwfΔ hσ) (ihN hwfΔ hσ)
  | conv _ _ hconv ihM ihB =>
    exact .conv (ihM hwfΔ hσ) (ihB hwfΔ hσ) (hconv.subst σ)

/-- Single substitution lemma for PTS typing. -/
theorem pts_typing_subst0 {Γ : PTSCtx Srt} {A M B N : PTSTerm Srt}
    (hM : PTSHasType S (A :: Γ) M B) (hN : PTSHasType S Γ N A) :
    PTSHasType S Γ (PTSTerm.subst0 N M) (PTSTerm.subst0 N B) := by
  have hwfΓ : PTSWF S Γ := pts_wf_of_hasType hN
  apply pts_typing_subst hM hwfΓ
  intro i T hlook
  cases i with
  | zero =>
    rw [ptsCtxLookup_cons_zero_iff] at hlook
    subst hlook
    change PTSHasType S Γ N (PTSTerm.subst0 N (PTSTerm.shift 1 A))
    rw [PTSTerm.subst0_shift1]
    exact hN
  | succ n =>
    rw [ptsCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hEq : PTSTerm.subst (PTSTerm.consSubst N .var) (PTSTerm.shift 1 C) = C :=
      PTSTerm.subst0_shift1 N C
    rw [hEq]
    exact .var hwfΓ hC

/-! ### Correctness of Types and Top-Sort Types -/

/-- **Correctness of types** for `λS` (Section 2, `main.tex:363-367`): if `Γ ⊢ M : A`, then
`WF(Γ)` and `A` is a `Γ`-type (either `Γ ⊢ A : s` or `A = s` for some sort `s`). -/
theorem pts_correctness_of_types {Γ : PTSCtx Srt} {M A : PTSTerm Srt}
    (h : PTSHasType S Γ M A) : PTSIsGammaType S Γ A := by
  refine ⟨pts_wf_of_hasType h, ?_⟩
  induction h using PTSHasType.ind with
  | var hwf hlook =>
    exact Or.inl (pts_wf_lookup_sort hwf hlook)
  | sort _ _ =>
    exact Or.inr ⟨_, rfl⟩
  | pi _ _ _ _ _ =>
    exact Or.inr ⟨_, rfl⟩
  | lam _ hPi _ _ =>
    exact Or.inl ⟨_, hPi⟩
  | @app Γ M N A₀ B hM hN ihM _ =>
    rcases ihM with ⟨_, hPi⟩ | ⟨_, hEq⟩
    · rcases pts_inv_pi hPi with ⟨_, s₂, _, _, hB, _, _⟩
      exact Or.inl ⟨s₂, pts_typing_subst0 hB hN⟩
    · cases hEq
  | conv _ hB _ _ _ =>
    exact Or.inl ⟨_, hB⟩

/-- **Top-sort types** (`thm:pts-top-sort-types`, Section 2, `main.tex:378-382`): if `Γ ⊢ A : s`
and `s` is a top-sort, then either `A = s'` for some sort `s'` or `A = Π x : B. C`. -/
theorem pts_top_sort_types {Γ : PTSCtx Srt} {A : PTSTerm Srt} {s : Srt}
    (h : PTSHasType S Γ A (.sort s)) (htop : S.IsTopSort s) :
    (∃ s' : Srt, A = .sort s') ∨ ∃ B C : PTSTerm Srt, A = .pi B C := by
  rw [PTSSpec.isTopSort_iff] at htop
  generalize hty : PTSTerm.sort s = T at h
  induction h using PTSHasType.ind with
  | var hwf hlook =>
    subst hty
    rcases pts_wf_lookup_sort hwf hlook with ⟨s', hs'⟩
    rcases pts_inv_sort hs' with ⟨s'', hax, _⟩
    exact (htop s'' hax).elim
  | sort _ _ =>
    exact Or.inl ⟨_, rfl⟩
  | pi _ _ _ _ _ =>
    exact Or.inr ⟨_, _, rfl⟩
  | lam _ _ _ _ =>
    cases hty
  | @app Γ M N A₀ B hM hN _ _ =>
    rcases (pts_correctness_of_types hM).2 with ⟨_, hPi⟩ | ⟨_, hEq⟩
    · rcases pts_inv_pi hPi with ⟨_, s₂, _, _, hB, _, _⟩
      have hsub := pts_typing_subst0 hB hN
      rw [← hty] at hsub
      rcases pts_inv_sort hsub with ⟨s'', hax, _⟩
      exact (htop s'' hax).elim
    · cases hEq
  | conv _ hB _ _ _ =>
    subst hty
    rcases pts_inv_sort hB with ⟨s'', hax, _⟩
    exact (htop s'' hax).elim

/-! ### Context Conversion, Subject Reduction, and Uniqueness of Types -/

/-- Context conversion preserves the well-typedness of the identity substitution. -/
private theorem pts_ctx_conv_id_subst :
    ∀ {Γ Δ : PTSCtx Srt}, PTSWF S Γ → PTSWF S Δ → PTSCtxConv Γ Δ →
      PTSSubstTyped S Γ Δ .var
  | [], Δ, _, _, _ => by
    intro i A hlook
    simp at hlook
  | A :: Γ₀, Δ, hwfΓ, hwfΔ, hcc => by
    cases hcc with
    | cons hAB hcc' =>
      rename_i B Δ₀
      cases hwfΓ with
      | @decl _ _ sA hA =>
        cases hwfΔ with
        | decl hB =>
          have hwfΓ₀ := pts_wf_of_hasType hA
          have hwfΔ₀ := pts_wf_of_hasType hB
          have hsub₀ := pts_ctx_conv_id_subst hwfΓ₀ hwfΔ₀ hcc'
          have hAΔ₀ : PTSHasType S Δ₀ A (.sort sA) := by
            simpa using pts_typing_subst hA hwfΔ₀ hsub₀
          intro i T hlook
          rw [PTSTerm.subst_var]
          cases i with
          | zero =>
            rw [ptsCtxLookup_cons_zero_iff] at hlook
            subst hlook
            exact .conv (.var (.decl hB) (ptsCtxLookup_zero Δ₀ B))
              (pts_typing_shift1 hAΔ₀ (.decl hB))
              (PTSBetaConv.ren (· + 1) (Relation.EqvGen.symm _ _ hAB))
          | succ n =>
            rw [ptsCtxLookup_cons_succ_iff] at hlook
            rcases hlook with ⟨C, hC, rfl⟩
            have hprev := hsub₀ n C hC
            rw [PTSTerm.subst_var] at hprev
            exact pts_typing_shift1 hprev (.decl hB)

/-- Context conversion lemma: convertible well-formed contexts type the exact same judgments. -/
theorem pts_typing_ctx_conv {Γ Δ : PTSCtx Srt} {M A : PTSTerm Srt}
    (h : PTSHasType S Γ M A) (hwfΔ : PTSWF S Δ) (hcc : PTSCtxConv Γ Δ) :
    PTSHasType S Δ M A := by
  have hsub := pts_ctx_conv_id_subst (pts_wf_of_hasType h) hwfΔ hcc
  simpa using pts_typing_subst h hwfΔ hsub

/-- Reflexivity of context conversion. -/
theorem ptsCtxConv_refl (Γ : PTSCtx Srt) : PTSCtxConv Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

/-- Symmetry of context conversion. -/
theorem ptsCtxConv_symm {Γ Δ : PTSCtx Srt} (h : PTSCtxConv Γ Δ) : PTSCtxConv Δ Γ :=
  h.flip.imp (fun _ _ hc ↦ Relation.EqvGen.symm _ _ hc)

/-- Helper: convert `Γ ⊢ M' : T₀` to `Γ ⊢ M' : T` when `T₀ ≡_β T` and `Γ ⊢ M : T` was valid,
handling both sorted types and top-sorts. -/
private theorem pts_conv_to_target {Γ : PTSCtx Srt} {M' T₀ T : PTSTerm Srt}
    (hM' : PTSHasType S Γ M' T₀) (hT : PTSIsGammaType S Γ T) (hconv : PTSBetaConv T₀ T)
    (htop_eq : ∀ s : Srt, T = .sort s → S.IsTopSort s → T₀ = .sort s) :
    PTSHasType S Γ M' T := by
  rcases hT with ⟨hwf, ⟨s, hTs⟩ | ⟨s, rfl⟩⟩
  · exact .conv hM' hTs hconv
  · classical
    by_cases hax : ∃ s', S.ax s s'
    · rcases hax with ⟨s', hs'⟩
      exact .conv hM' (.sort hwf hs') hconv
    · have htop : S.IsTopSort s := (PTSSpec.isTopSort_iff S s).mpr (fun s' h' ↦ hax ⟨s', h'⟩)
      have hEq := htop_eq s rfl htop
      rwa [hEq] at hM'

/-- Single-step subject reduction for `λS`. -/
theorem pts_subject_reduction_step {Γ : PTSCtx Srt} {M M' A : PTSTerm Srt}
    (h : PTSHasType S Γ M A) (hstep : PTSBetaStep M M') :
    PTSHasType S Γ M' A := by
  have hT := pts_correctness_of_types h
  induction hstep generalizing Γ A with
  | beta A₀ M₀ N =>
    rcases pts_inv_app h with ⟨A₁, B₁, hLam, hN, hconv⟩
    rcases pts_inv_lam hLam with ⟨B₀, s, hM₀, hPi₀, hconvPi⟩
    rcases pts_product_compatibility hconvPi with ⟨hAconv, hBconv⟩
    rcases pts_inv_pi hPi₀ with ⟨s₁, _, _, hA₀, _, _, _⟩
    have hN' : PTSHasType S Γ N A₀ := .conv hN hA₀ (.symm _ _ hAconv)
    have hsub : PTSHasType S Γ (PTSTerm.subst0 N M₀) (PTSTerm.subst0 N B₀) :=
      pts_typing_subst0 hM₀ hN'
    refine pts_conv_to_target hsub hT (.trans _ _ _ (PTSBetaConv.subst0 (.refl _) hBconv) hconv) ?_
    intro sT hEq htop
    subst hEq
    rcases pts_top_sort_types h htop with ⟨_, hC⟩ | ⟨_, _, hC⟩ <;> cases hC
  | appL hMstep ih =>
    rcases pts_inv_app h with ⟨A₀, B₀, hM, hN, hconv⟩
    have hM' := ih hM (pts_correctness_of_types hM)
    refine pts_conv_to_target (.app hM' hN) hT hconv ?_
    intro sT hEq htop
    subst hEq
    rcases pts_top_sort_types h htop with ⟨_, hC⟩ | ⟨_, _, hC⟩ <;> cases hC
  | appR hNstep ih =>
    rcases pts_inv_app h with ⟨A₀, B₀, hM, hN, hconv⟩
    have hN' := ih hN (pts_correctness_of_types hN)
    have hconv' : PTSBetaConv (PTSTerm.subst0 _ B₀) A :=
      .trans _ _ _ (PTSBetaConv.subst0 (.symm _ _ (.rel _ _ hNstep)) (.refl _)) hconv
    refine pts_conv_to_target (.app hM hN') hT hconv' ?_
    intro sT hEq htop
    subst hEq
    rcases pts_top_sort_types h htop with ⟨_, hC⟩ | ⟨_, _, hC⟩ <;> cases hC
  | lamL hAstep ih =>
    rcases pts_inv_lam h with ⟨B, s, hM, hPi, hconv⟩
    rcases pts_inv_pi hPi with ⟨s₁, s₂, s₃, hA, hB, hr, hconvS⟩
    have hA' := ih hA (pts_correctness_of_types hA)
    have hwf' : PTSWF S (_ :: Γ) := .decl hA'
    have hcc : PTSCtxConv (_ :: Γ) (_ :: Γ) :=
      List.Forall₂.cons (.rel _ _ hAstep) (ptsCtxConv_refl Γ)
    have hB' : PTSHasType S (_ :: Γ) B (.sort s₂) := pts_typing_ctx_conv hB hwf' hcc
    have hM' : PTSHasType S (_ :: Γ) _ B := pts_typing_ctx_conv hM hwf' hcc
    have hPi' : PTSHasType S Γ (.pi _ B) (.sort s₃) := .pi hA' hB' hr
    have hLam' : PTSHasType S Γ (.lam _ _) (.pi _ B) := .lam hM' hPi'
    have hconv' : PTSBetaConv (.pi _ B) A :=
      .trans _ _ _ (.symm _ _ (.rel _ _ (.piL hAstep))) hconv
    refine pts_conv_to_target hLam' hT hconv' ?_
    intro sT hEq htop
    subst hEq
    rcases pts_top_sort_types h htop with ⟨_, hC⟩ | ⟨_, _, hC⟩ <;> cases hC
  | lamR hMstep ih =>
    rcases pts_inv_lam h with ⟨B, s, hM, hPi, hconv⟩
    have hM' := ih hM (pts_correctness_of_types hM)
    refine pts_conv_to_target (.lam hM' hPi) hT hconv ?_
    intro sT hEq htop
    subst hEq
    rcases pts_top_sort_types h htop with ⟨_, hC⟩ | ⟨_, _, hC⟩ <;> cases hC
  | piL hAstep ih =>
    rcases pts_inv_pi h with ⟨s₁, s₂, s₃, hA, hB, hr, hconv⟩
    have hA' := ih hA (pts_correctness_of_types hA)
    have hwf' : PTSWF S (_ :: Γ) := .decl hA'
    have hcc : PTSCtxConv (_ :: Γ) (_ :: Γ) :=
      List.Forall₂.cons (.rel _ _ hAstep) (ptsCtxConv_refl Γ)
    have hB' := pts_typing_ctx_conv hB hwf' hcc
    refine pts_conv_to_target (.pi hA' hB' hr) hT hconv ?_
    intro sT hEq _
    subst hEq
    exact congrArg PTSTerm.sort (pts_betaConv_sort_inj hconv)
  | piR hBstep ih =>
    rcases pts_inv_pi h with ⟨s₁, s₂, s₃, hA, hB, hr, hconv⟩
    have hB' := ih hB (pts_correctness_of_types hB)
    refine pts_conv_to_target (.pi hA hB' hr) hT hconv ?_
    intro sT hEq _
    subst hEq
    exact congrArg PTSTerm.sort (pts_betaConv_sort_inj hconv)

/-- **Subject reduction** for `λS` (Section 2, `main.tex:395-398`): if `Γ ⊢ M : A` and
`M ⟶_β* M'`, then `Γ ⊢ M' : A`. -/
theorem pts_subject_reduction {Γ : PTSCtx Srt} {M M' A : PTSTerm Srt}
    (h : PTSHasType S Γ M A) (hred : PTSBetaStar M M') :
    PTSHasType S Γ M' A := by
  induction hred with
  | refl => exact h
  | tail _ hstep ih => exact pts_subject_reduction_step ih hstep

/-- **Uniqueness of types** for functional PTS `λS` (Section 2, `main.tex:401-404`): if `S` is
functional and `Γ ⊢ M : A` and `Γ ⊢ M : B`, then `A ≡_β B`. -/
theorem pts_uniqueness_of_types (hfunc : S.IsFunctional)
    {Γ : PTSCtx Srt} {M A B : PTSTerm Srt}
    (hA : PTSHasType S Γ M A) (hB : PTSHasType S Γ M B) :
    PTSBetaConv A B := by
  induction hA using PTSHasType.ind generalizing B with
  | var _ hlook =>
    rcases pts_inv_var hB with ⟨A', hlook', hconv⟩
    rw [ptsCtxLookup_unique hlook hlook']
    exact hconv
  | sort _ hax =>
    rcases pts_inv_sort hB with ⟨s₂', hax', hconv⟩
    rw [hfunc.ax_unique hax hax']
    exact hconv
  | pi _ _ hr ihA ihB =>
    rcases pts_inv_pi hB with ⟨s₁', s₂', s₃', hA', hB', hr', hconv⟩
    have hs₁ := pts_betaConv_sort_inj (ihA hA')
    have hs₂ := pts_betaConv_sort_inj (ihB hB')
    subst hs₁; subst hs₂
    rw [hfunc.rule_unique hr hr']
    exact hconv
  | lam _ _ ihM _ =>
    rcases pts_inv_lam hB with ⟨B', _, hM', _, hconv⟩
    exact .trans _ _ _ (PTSBetaConv.pi (.refl _) (ihM hM')) hconv
  | app _ _ ihM _ =>
    rcases pts_inv_app hB with ⟨_, B', hM', _, hconv⟩
    have hBconv := (pts_product_compatibility (ihM hM')).2
    exact .trans _ _ _ (PTSBetaConv.subst0 (.refl _) hBconv) hconv
  | conv _ _ hconv ihM _ =>
    exact .trans _ _ _ (.symm _ _ hconv) (ihM hB)

end PTSMetatheory

/-! ### Examples from Sections 1–2 (`ex:pure-type-systems`, `ex:polymorphic-identity`) -/

/-- Two-sort universe `{Type, Kind}` used by `λ→`, `λ2`, `λP`, `λC` (`ex:pure-type-systems`). -/
inductive TwoSort where
  | type
  | kind
  deriving DecidableEq

/-- Three-sort universe `{Prop, Type, Kind}` used by `λHOL` and `λU⁻` (`main.tex:161-174`). -/
inductive ThreeSort where
  | prop
  | type
  | kind
  deriving DecidableEq

/-- Simply-typed λ-calculus `λ→` (`ex:pure-type-systems`, `main.tex:342-343`). -/
@[expose] def stlcSpec : PTSSpec TwoSort where
  ax s₁ s₂ := s₁ = .type ∧ s₂ = .kind
  rule s₁ s₂ s₃ := s₁ = .type ∧ s₂ = .type ∧ s₃ = .type

/-- System F `λ2` (`ex:pure-type-systems`, `main.tex:344-345`). -/
@[expose] def sysFSpec : PTSSpec TwoSort where
  ax s₁ s₂ := s₁ = .type ∧ s₂ = .kind
  rule s₁ s₂ s₃ := (s₁ = .type ∨ s₁ = .kind) ∧ s₂ = .type ∧ s₃ = .type

/-- `λΠ` calculus `λP` (`ex:pure-type-systems`, `main.tex:346-347`). -/
@[expose] def lpiSpec : PTSSpec TwoSort where
  ax s₁ s₂ := s₁ = .type ∧ s₂ = .kind
  rule s₁ s₂ s₃ := s₁ = .type ∧ s₂ = s₃

/-- Calculus of constructions `λC` (`ex:pure-type-systems`, `main.tex:348-349`). -/
@[expose] def cocSpec : PTSSpec TwoSort where
  ax s₁ s₂ := s₁ = .type ∧ s₂ = .kind
  rule _ s₂ s₃ := s₂ = s₃

/-- Higher-order logic PTS `λHOL` (`main.tex:161-169`). -/
@[expose] def holSpec : PTSSpec ThreeSort where
  ax s₁ s₂ := (s₁ = .prop ∧ s₂ = .type) ∨ (s₁ = .type ∧ s₂ = .kind)
  rule s₁ s₂ s₃ :=
    (s₁ = .prop ∧ s₂ = .prop ∧ s₃ = .prop) ∨
    (s₁ = .type ∧ s₂ = .prop ∧ s₃ = .prop) ∨
    (s₁ = .type ∧ s₂ = .type ∧ s₃ = .type)

/-- Polymorphic extension `λU⁻ = HOL + (Kind, Type, Type)` (`main.tex:170-175`). -/
@[expose] def uMinusSpec : PTSSpec ThreeSort where
  ax s₁ s₂ := holSpec.ax s₁ s₂
  rule s₁ s₂ s₃ := holSpec.rule s₁ s₂ s₃ ∨ (s₁ = .kind ∧ s₂ = .type ∧ s₃ = .type)

theorem stlcSpec_isFunctional : stlcSpec.IsFunctional := by
  rw [PTSSpec.isFunctional_iff]
  constructor
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro _ _ _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; rfl

theorem sysFSpec_isFunctional : sysFSpec.IsFunctional := by
  rw [PTSSpec.isFunctional_iff]
  constructor
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro _ _ _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; rfl

theorem lpiSpec_isFunctional : lpiSpec.IsFunctional := by
  rw [PTSSpec.isFunctional_iff]
  constructor
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl

theorem cocSpec_isFunctional : cocSpec.IsFunctional := by
  rw [PTSSpec.isFunctional_iff]
  constructor
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro _ _ _ _ rfl rfl; rfl

theorem holSpec_isFunctional : holSpec.IsFunctional := by
  rw [PTSSpec.isFunctional_iff]
  constructor
  · rintro s₁ s₂ s₂' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp_all
  · rintro s₁ s₂ s₃ s₃'
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      simp_all

theorem uMinusSpec_isFunctional : uMinusSpec.IsFunctional := by
  rw [PTSSpec.isFunctional_iff]
  constructor
  · intro s₁ s₂ s₂' h₁ h₂
    exact holSpec_isFunctional.ax_unique h₁ h₂
  · rintro s₁ s₂ s₃ s₃' (h | ⟨rfl, rfl, rfl⟩) (h' | ⟨h1, h2, h3⟩)
    · exact holSpec_isFunctional.rule_unique h h'
    · rcases h with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ | ⟨h1', _, _⟩ <;> rw [h1] at h1' <;> cases h1'
    · rcases h' with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ | ⟨h1', _, _⟩ <;> cases h1'
    · exact h3.symm

/-- Polymorphic identity term `I = λ α : Type. λ x : α. x` over any sort type containing `type`. -/
@[expose] def polyId {Srt : Type u} (typeSort : Srt) : PTSTerm Srt :=
  .lam (.sort typeSort) (.lam (.var 0) (.var 0))

/-- Polymorphic identity type `Π α : Type. α → α`. -/
@[expose] def polyIdTy {Srt : Type u} (typeSort : Srt) : PTSTerm Srt :=
  .pi (.sort typeSort) (PTSTerm.arr (.var 0) (.var 0))

theorem polyId_eq {Srt : Type u} (typeSort : Srt) :
    polyId typeSort = .lam (.sort typeSort) (.lam (.var 0) (.var 0)) := rfl

theorem polyIdTy_eq {Srt : Type u} (typeSort : Srt) :
    polyIdTy typeSort = .pi (.sort typeSort) (PTSTerm.arr (.var 0) (.var 0)) := rfl

/-- Example (`main.tex:353-361`): `I` is well-typed in `λC` with type `Π α : Type. α → α`. -/
theorem polyId_typed_coc :
    PTSHasType cocSpec [] (polyId TwoSort.type) (polyIdTy TwoSort.type) := by
  have hType : PTSHasType cocSpec [] (.sort .type) (.sort .kind) :=
    .sort .empty ⟨rfl, rfl⟩
  have hwf1 : PTSWF cocSpec [.sort TwoSort.type] := .decl hType
  have hα : PTSHasType cocSpec [.sort TwoSort.type] (.var 0) (.sort .type) :=
    .var hwf1 (ptsCtxLookup_zero [] (.sort TwoSort.type))
  have hwf2 : PTSWF cocSpec [.var 0, .sort TwoSort.type] := .decl hα
  have hα' : PTSHasType cocSpec [.var 0, .sort TwoSort.type]
      (PTSTerm.shift 1 (.var 0)) (.sort .type) :=
    pts_typing_shift1 hα hwf2
  have hArr : PTSHasType cocSpec [.sort TwoSort.type]
      (PTSTerm.arr (.var 0) (.var 0)) (.sort .type) :=
    .pi hα hα' rfl
  have hPi : PTSHasType cocSpec [] (polyIdTy TwoSort.type) (.sort .type) :=
    .pi hType hArr rfl
  have hx : PTSHasType cocSpec [.var 0, .sort TwoSort.type]
      (.var 0) (PTSTerm.shift 1 (.var 0)) :=
    .var hwf2 (ptsCtxLookup_zero [.sort TwoSort.type] (.var 0))
  exact .lam (.lam hx hArr) hPi

/-- Example (`main.tex:353-356`): `I` is NOT well-typed in `λ→`. -/
theorem polyId_untypable_stlc :
    ∀ T, ¬ PTSHasType stlcSpec [] (polyId TwoSort.type) T := by
  intro T h
  rcases pts_inv_lam h with ⟨_, _, _, hPi, _⟩
  rcases pts_inv_pi hPi with ⟨s₁, _, _, hType, _, hr, _⟩
  rcases pts_inv_sort hType with ⟨s₂, ⟨_, rfl⟩, hconv⟩
  have hs₁ : TwoSort.kind = s₁ := pts_betaConv_sort_inj hconv
  subst hs₁
  exact absurd hr.1 (by decide)

/-- Example (`ex:polymorphic-identity`, `main.tex:176-186`): `I` is well-typed in `λU⁻` and its
type has sort `Type`. -/
theorem polyId_typed_uMinus :
    PTSHasType uMinusSpec [] (polyId ThreeSort.type) (polyIdTy ThreeSort.type) ∧
    PTSHasType uMinusSpec [] (polyIdTy ThreeSort.type) (.sort .type) := by
  have hType : PTSHasType uMinusSpec [] (.sort .type) (.sort .kind) :=
    .sort .empty (Or.inr ⟨rfl, rfl⟩)
  have hwf1 : PTSWF uMinusSpec [.sort ThreeSort.type] := .decl hType
  have hα : PTSHasType uMinusSpec [.sort ThreeSort.type] (.var 0) (.sort .type) :=
    .var hwf1 (ptsCtxLookup_zero [] (.sort ThreeSort.type))
  have hwf2 : PTSWF uMinusSpec [.var 0, .sort ThreeSort.type] := .decl hα
  have hα' : PTSHasType uMinusSpec [.var 0, .sort ThreeSort.type]
      (PTSTerm.shift 1 (.var 0)) (.sort .type) :=
    pts_typing_shift1 hα hwf2
  have hArr : PTSHasType uMinusSpec [.sort ThreeSort.type]
      (PTSTerm.arr (.var 0) (.var 0)) (.sort .type) :=
    .pi hα hα' (Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  have hPi : PTSHasType uMinusSpec [] (polyIdTy ThreeSort.type) (.sort .type) :=
    .pi hType hArr (Or.inr ⟨rfl, rfl, rfl⟩)
  have hx : PTSHasType uMinusSpec [.var 0, .sort ThreeSort.type]
      (.var 0) (PTSTerm.shift 1 (.var 0)) :=
    .var hwf2 (ptsCtxLookup_zero [.sort ThreeSort.type] (.var 0))
  exact ⟨.lam (.lam hx hArr) hPi, hPi⟩

/-- Example (`ex:polymorphic-identity`, `main.tex:176-179`): `I` is NOT well-typed in `λHOL`. -/
theorem polyId_untypable_hol :
    ∀ T, ¬ PTSHasType holSpec [] (polyId ThreeSort.type) T := by
  intro T h
  rcases pts_inv_lam h with ⟨_, _, _, hPi, _⟩
  rcases pts_inv_pi hPi with ⟨s₁, _, _, hType, _, hr, _⟩
  rcases pts_inv_sort hType with ⟨s₂, hax, hconv⟩
  rcases hax with ⟨hc, _⟩ | ⟨_, rfl⟩
  · cases hc
  · have hs₁ : ThreeSort.kind = s₁ := pts_betaConv_sort_inj hconv
    subst hs₁
    rcases hr with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ <;> cases hc

end Papers.arxiv_1504_05038
