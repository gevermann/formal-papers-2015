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

public import Papers.arxiv_1504_05038.Conservativity.KindRedex

/-!
# Minimal Completion `λS*` and Inverse Translations `φ`, `ψ` (Section 5.2 & Appendix)

This module formalizes Section 5.2 and the Appendix proof of `lem:inverse-completion` of Assaf
(`arXiv:1504.05038`, `main.tex:768-955`, `1152-1274`).

## Main definitions

* `Papers.arxiv_1504_05038.MinimalSort`: sorts `S ∪ {τ}` of the minimal completion.
* `Papers.arxiv_1504_05038.minimalCompletion`: minimal completion `S*` (`def:minimal-completion`,
  `main.tex:799-808`).
* `Papers.arxiv_1504_05038.invTerm`, `Papers.arxiv_1504_05038.invType`,
  `Papers.arxiv_1504_05038.invCtx`: inverse translations `φ`, `ψ`, and `ψ(Γ)`
  (`def:inverse-translation`, `main.tex:829-850`, `def:abstraction-context`, `main.tex:937-941`).
* `Papers.arxiv_1504_05038.IsLPiMinusObjCtx`: `λΠ⁻/S` object contexts.

## Main results

* `Papers.arxiv_1504_05038.minimalCompletion_isCompletion`,
  `Papers.arxiv_1504_05038.minimalCompletion_isFunctional`,
  `Papers.arxiv_1504_05038.minimalCompletion_tau_topSort`.
* `Papers.arxiv_1504_05038.pts_typing_to_completion`: embedding `λS ↪ λS*`.
* `Papers.arxiv_1504_05038.holStar_polyId_typed`: `λHOL*` example (`main.tex:817-826`).
* `Papers.arxiv_1504_05038.invTerm_transTerm`, `Papers.arxiv_1504_05038.invType_transType`
  (`lem:inverse-translation`, `main.tex:854-861`).
* `Papers.arxiv_1504_05038.invTerm_subst0`, `Papers.arxiv_1504_05038.invType_subst0`
  (`lem:inverse-substitution`, `main.tex:876-882`).
* `Papers.arxiv_1504_05038.invTerm_red`, `Papers.arxiv_1504_05038.invType_red`
  (`lem:inverse-reduction`, `main.tex:897-903`).
* `Papers.arxiv_1504_05038.invTerm_conv`, `Papers.arxiv_1504_05038.invType_conv`
  (`lem:inverse-equivalence`, `main.tex:925-931`).
* `Papers.arxiv_1504_05038.inverse_completion_wf`,
  `Papers.arxiv_1504_05038.inverse_completion_term`,
  `Papers.arxiv_1504_05038.inverse_completion_type` (`lem:inverse-completion`,
  `main.tex:942-951`, Appendix `main.tex:1152-1274`).
-/

public section

namespace Papers.arxiv_1504_05038

universe u

/-! ### Minimal Completion `S*` (`def:minimal-completion`, `main.tex:799-808`) -/

/-- Sorts `S* = S ∪ {τ}` of the minimal completion, adjoining a fresh top-sort `τ`
(`main.tex:803`). -/
inductive MinimalSort (Srt : Type u) : Type u where
  /-- An original sort `s ∈ S`. -/
  | orig (s : Srt)
  /-- The adjoined top-sort `τ ∉ S`. -/
  | tau

/-- The minimal completion `S*` of a PTS specification `S` (`def:minimal-completion`,
`main.tex:799-808`). -/
@[expose] def minimalCompletion {Srt : Type u} (S : PTSSpec Srt) :
    PTSSpec (MinimalSort Srt) where
  ax
    | .orig s₁, .orig s₂ => S.ax s₁ s₂
    | .orig s₁, .tau => ¬ ∃ s₂, S.ax s₁ s₂
    | .tau, _ => False
  rule
    | .orig s₁, .orig s₂, .orig s₃ => S.rule s₁ s₂ s₃
    | .orig s₁, .orig s₂, .tau => ¬ ∃ s₃, S.rule s₁ s₂ s₃
    | .tau, _, .tau => True
    | _, .tau, .tau => True
    | _, _, .orig _ => False

section MinimalCompletionProperties

variable {Srt : Type u} {S : PTSSpec Srt}

/-- `MinimalSort.orig` is injective. -/
theorem minimalSort_orig_inj : Function.Injective (@MinimalSort.orig Srt) :=
  fun _ _ h ↦ MinimalSort.orig.inj h

/-- `S*` is a completion of `S` (`def:completion`, `main.tex:782-811`). -/
theorem minimalCompletion_isCompletion :
    PTSSpec.IsCompletion MinimalSort.orig S (minimalCompletion S) := by
  rw [PTSSpec.isCompletion_iff]
  refine ⟨minimalSort_orig_inj, fun _ _ h ↦ h, fun _ _ _ h ↦ h, ?_, ?_⟩
  · intro s₁
    classical
    by_cases h : ∃ s₂, S.ax s₁ s₂
    · rcases h with ⟨s₂, hs₂⟩; exact ⟨.orig s₂, hs₂⟩
    · exact ⟨.tau, h⟩
  · rw [PTSSpec.isFull_iff]
    intro s₁ s₂
    cases s₁ with
    | orig a =>
      cases s₂ with
      | orig b =>
        classical
        by_cases h : ∃ c, S.rule a b c
        · rcases h with ⟨c, hc⟩; exact ⟨.orig c, hc⟩
        · exact ⟨.tau, h⟩
      | tau => exact ⟨.tau, trivial⟩
    | tau => exact ⟨.tau, trivial⟩

/-- `S*` is full (`main.tex:810`). -/
theorem minimalCompletion_isFull : (minimalCompletion S).IsFull :=
  (PTSSpec.isCompletion_iff MinimalSort.orig S (minimalCompletion S)).mp
    minimalCompletion_isCompletion |>.2.2.2.2

/-- Every original sort `s ∈ S` has a type sort in `S*`. -/
theorem minimalCompletion_exists_ax (s : Srt) :
    ∃ s' : MinimalSort Srt, (minimalCompletion S).ax (.orig s) s' :=
  (PTSSpec.isCompletion_iff MinimalSort.orig S (minimalCompletion S)).mp
    minimalCompletion_isCompletion |>.2.2.2.1 s

/-- `τ` is a top-sort of `S*` (`main.tex:809`). -/
theorem minimalCompletion_tau_topSort : (minimalCompletion S).IsTopSort .tau := by
  rw [PTSSpec.isTopSort_iff]
  intro s' h
  exact h

/-- `S*` preserves functionality of `S`. -/
theorem minimalCompletion_isFunctional (hfunc : S.IsFunctional) :
    (minimalCompletion S).IsFunctional := by
  rw [PTSSpec.isFunctional_iff]
  constructor
  · intro s₁ s₂ s₂' h₁ h₂
    cases s₁ with
    | tau => exact h₁.elim
    | orig a =>
      cases s₂ with
      | orig b =>
        cases s₂' with
        | orig b' => exact congrArg MinimalSort.orig (hfunc.ax_unique h₁ h₂)
        | tau => exact (h₂ ⟨b, h₁⟩).elim
      | tau =>
        cases s₂' with
        | orig b' => exact (h₁ ⟨b', h₂⟩).elim
        | tau => rfl
  · intro s₁ s₂ s₃ s₃' h₁ h₂
    cases s₁ with
    | orig a =>
      cases s₂ with
      | orig b =>
        cases s₃ with
        | orig c =>
          cases s₃' with
          | orig c' => exact congrArg MinimalSort.orig (hfunc.rule_unique h₁ h₂)
          | tau => exact (h₂ ⟨c, h₁⟩).elim
        | tau =>
          cases s₃' with
          | orig c' => exact (h₁ ⟨c', h₂⟩).elim
          | tau => rfl
      | tau =>
        cases s₃ with
        | orig _ => exact h₁.elim
        | tau =>
          cases s₃' with
          | orig _ => exact h₂.elim
          | tau => rfl
    | tau =>
      cases s₃ with
      | orig _ => cases s₂ <;> exact h₁.elim
      | tau =>
        cases s₃' with
        | orig _ => cases s₂ <;> exact h₂.elim
        | tau => rfl

/-- Axioms in `S*` targeting an original sort come strictly from `S`. -/
theorem minimalCompletion_ax_orig_iff {s₁ : MinimalSort Srt} {s₂ : Srt} :
    (minimalCompletion S).ax s₁ (.orig s₂) ↔ ∃ a, s₁ = .orig a ∧ S.ax a s₂ := by
  cases s₁ with
  | orig a => simp [minimalCompletion]
  | tau => simp [minimalCompletion]

/-- Rules in `S*` targeting an original sort come strictly from `S`. -/
theorem minimalCompletion_rule_orig_iff {s₁ s₂ : MinimalSort Srt} {s₃ : Srt} :
    (minimalCompletion S).rule s₁ s₂ (.orig s₃) ↔
      ∃ a b, s₁ = .orig a ∧ s₂ = .orig b ∧ S.rule a b s₃ := by
  cases s₁ with
  | orig a =>
    cases s₂ with
    | orig b => simp [minimalCompletion]
    | tau => simp [minimalCompletion]
  | tau =>
    cases s₂ <;> simp [minimalCompletion]

/-- `mapSort` preserves single-step β-reduction. -/
theorem ptsBetaStep_mapSort {Srt' : Type u} (f : Srt → Srt') {M N : PTSTerm Srt}
    (h : PTSBetaStep M N) : PTSBetaStep (PTSTerm.mapSort f M) (PTSTerm.mapSort f N) := by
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

/-- `mapSort` preserves multi-step β-reduction. -/
theorem ptsBetaStar_mapSort {Srt' : Type u} (f : Srt → Srt') {M N : PTSTerm Srt}
    (h : PTSBetaStar M N) : PTSBetaStar (PTSTerm.mapSort f M) (PTSTerm.mapSort f N) :=
  h.lift (PTSTerm.mapSort f) (fun _ _ hs ↦ ptsBetaStep_mapSort f hs)

/-- `mapSort` preserves β-conversion. -/
theorem ptsBetaConv_mapSort {Srt' : Type u} (f : Srt → Srt') {M N : PTSTerm Srt}
    (h : PTSBetaConv M N) : PTSBetaConv (PTSTerm.mapSort f M) (PTSTerm.mapSort f N) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (ptsBetaStep_mapSort f hs)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- `mapSort` commutes with context lookup. -/
theorem ptsCtxLookup_mapSort {Srt' : Type u} (f : Srt → Srt') :
    ∀ {Γ : PTSCtx Srt} {i : ℕ} {A : PTSTerm Srt},
      ptsCtxLookup Γ i A → ptsCtxLookup (Γ.map (PTSTerm.mapSort f)) i (PTSTerm.mapSort f A)
  | [], _, _, h => by simp at h
  | B :: Γ₀, 0, A, h => by
    rw [ptsCtxLookup_cons_zero_iff] at h
    subst h
    simp only [List.map_cons]
    rw [ptsCtxLookup_cons_zero_iff, PTSTerm.mapSort_shift]
  | B :: Γ₀, i + 1, A, h => by
    rw [ptsCtxLookup_cons_succ_iff] at h
    rcases h with ⟨C, hC, rfl⟩
    simp only [List.map_cons]
    rw [ptsCtxLookup_cons_succ_iff]
    exact ⟨PTSTerm.mapSort f C, ptsCtxLookup_mapSort f hC, PTSTerm.mapSort_shift f 1 C⟩

/-- Well-formed `λS` contexts embed into `λS*` (`main.tex:814-815`). -/
theorem pts_wf_to_completion {Γ : PTSCtx Srt} (h : PTSWF S Γ) :
    PTSWF (minimalCompletion S) (Γ.map (PTSTerm.mapSort MinimalSort.orig)) :=
  @PTSWF.rec Srt S
    (fun Γ _ ↦ PTSWF (minimalCompletion S) (Γ.map (PTSTerm.mapSort MinimalSort.orig)))
    (fun Γ M A _ ↦ PTSHasType (minimalCompletion S)
      (Γ.map (PTSTerm.mapSort MinimalSort.orig))
      (PTSTerm.mapSort MinimalSort.orig M) (PTSTerm.mapSort MinimalSort.orig A))
    .empty
    (fun _ ihA ↦ .decl ihA)
    (fun _ hl ihwf ↦ .var ihwf (ptsCtxLookup_mapSort MinimalSort.orig hl))
    (fun _ hax ihwf ↦ .sort ihwf hax)
    (fun _ _ hr ihA ihB ↦ .pi ihA ihB hr)
    (fun _ _ ihM ihPi ↦ .lam ihM ihPi)
    (fun _ _ ihM ihN ↦ by
      rw [PTSTerm.mapSort_subst0]
      exact .app ihM ihN)
    (fun _ _ hconv ihM ihB ↦ .conv ihM ihB (ptsBetaConv_mapSort MinimalSort.orig hconv))
    Γ h

/-- Any well-typed term of `λS` is well-typed in `λS*` (`main.tex:814-815`). -/
theorem pts_typing_to_completion {Γ : PTSCtx Srt} {M A : PTSTerm Srt} (h : PTSHasType S Γ M A) :
    PTSHasType (minimalCompletion S) (Γ.map (PTSTerm.mapSort MinimalSort.orig))
      (PTSTerm.mapSort MinimalSort.orig M) (PTSTerm.mapSort MinimalSort.orig A) :=
  @PTSHasType.rec Srt S
    (fun Γ _ ↦ PTSWF (minimalCompletion S) (Γ.map (PTSTerm.mapSort MinimalSort.orig)))
    (fun Γ M A _ ↦ PTSHasType (minimalCompletion S)
      (Γ.map (PTSTerm.mapSort MinimalSort.orig))
      (PTSTerm.mapSort MinimalSort.orig M) (PTSTerm.mapSort MinimalSort.orig A))
    .empty
    (fun _ ihA ↦ .decl ihA)
    (fun _ hl ihwf ↦ .var ihwf (ptsCtxLookup_mapSort MinimalSort.orig hl))
    (fun _ hax ihwf ↦ .sort ihwf hax)
    (fun _ _ hr ihA ihB ↦ .pi ihA ihB hr)
    (fun _ _ ihM ihPi ↦ .lam ihM ihPi)
    (fun _ _ ihM ihN ↦ by
      rw [PTSTerm.mapSort_subst0]
      exact .app ihM ihN)
    (fun _ _ hconv ihM ihB ↦ .conv ihM ihB (ptsBetaConv_mapSort MinimalSort.orig hconv))
    Γ M A h

end MinimalCompletionProperties

/-- Example (`main.tex:817-826`): the polymorphic identity function `I` and its type
`Π α : Type. α → α : τ` are well-typed in `λHOL*`. -/
theorem holStar_polyId_typed :
    PTSHasType (minimalCompletion holSpec) []
      (PTSTerm.mapSort MinimalSort.orig (polyId ThreeSort.type))
      (PTSTerm.mapSort MinimalSort.orig (polyIdTy ThreeSort.type)) ∧
    PTSHasType (minimalCompletion holSpec) []
      (PTSTerm.mapSort MinimalSort.orig (polyIdTy ThreeSort.type)) (.sort .tau) := by
  have hType : PTSHasType (minimalCompletion holSpec) []
      (.sort (.orig ThreeSort.type)) (.sort (.orig ThreeSort.kind)) :=
    .sort .empty (Or.inr ⟨rfl, rfl⟩)
  have hwf1 : PTSWF (minimalCompletion holSpec) [.sort (.orig ThreeSort.type)] := .decl hType
  have hα : PTSHasType (minimalCompletion holSpec) [.sort (.orig ThreeSort.type)]
      (.var 0) (.sort (.orig ThreeSort.type)) :=
    .var hwf1 (ptsCtxLookup_zero [] (.sort (MinimalSort.orig ThreeSort.type)))
  have hwf2 : PTSWF (minimalCompletion holSpec) [.var 0, .sort (.orig ThreeSort.type)] := .decl hα
  have hArr : PTSHasType (minimalCompletion holSpec) [.sort (.orig ThreeSort.type)]
      (PTSTerm.arr (.var 0) (.var 0)) (.sort (.orig ThreeSort.type)) :=
    .pi hα (pts_typing_shift1 hα hwf2) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hNoRule : ¬ ∃ s₃, holSpec.rule ThreeSort.kind ThreeSort.type s₃ := by
    rintro ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)⟩ <;> cases h1
  have hPi : PTSHasType (minimalCompletion holSpec) []
      (PTSTerm.mapSort MinimalSort.orig (polyIdTy ThreeSort.type)) (.sort .tau) := by
    change PTSHasType (minimalCompletion holSpec) []
      (.pi (.sort (.orig ThreeSort.type)) (PTSTerm.arr (.var 0) (.var 0))) (.sort .tau)
    exact .pi hType hArr hNoRule
  have hx : PTSHasType (minimalCompletion holSpec) [.var 0, .sort (.orig ThreeSort.type)]
      (.var 0) (PTSTerm.shift 1 (.var 0)) :=
    .var hwf2 (ptsCtxLookup_zero [.sort (MinimalSort.orig ThreeSort.type)] (.var 0))
  have hLam : PTSHasType (minimalCompletion holSpec) []
      (PTSTerm.mapSort MinimalSort.orig (polyId ThreeSort.type))
      (PTSTerm.mapSort MinimalSort.orig (polyIdTy ThreeSort.type)) := by
    change PTSHasType (minimalCompletion holSpec) []
      (.lam (.sort (.orig ThreeSort.type)) (.lam (.var 0) (.var 0)))
      (.pi (.sort (.orig ThreeSort.type)) (PTSTerm.arr (.var 0) (.var 0)))
    exact .lam (.lam hx hArr) hPi
  exact ⟨hLam, hPi⟩

/-! ### Inverse Translations `φ`, `ψ`, and `ψ(Γ)` (`def:inverse-translation`, `main.tex:829-850`) -/

/-- Inverse image `λ α : s₁. λ β : (α → s₂). Π x : α. β x` of `π̇_{s₁, s₂, s₃}`
(`main.tex:836`). -/
@[expose] def pidotInv {Srt : Type u} (s₁ s₂ : Srt) : PTSTerm (MinimalSort Srt) :=
  .lam (.sort (.orig s₁))
    (.lam (.pi (.var 0) (.sort (.orig s₂)))
      (.pi (.var 1) (.app (.var 1) (.var 0))))

mutual
  /-- Inverse term translation `φ(M)` from `λΠ⁻/S` into `λS*` (`def:inverse-translation`,
  `main.tex:834-840`). -/
  def invTerm {Srt : Type u} {S : PTSSpec Srt} :
      LPiTerm (EmbConst S) → PTSTerm (MinimalSort Srt)
    | .const (.sdot s₁ _ _) => .sort (.orig s₁)
    | .const (.pidot s₁ s₂ _ _) => pidotInv s₁ s₂
    | .var i => .var i
    | .app M N => .app (invTerm M) (invTerm N)
    | .lam A M => .lam (invType A) (invTerm M)
    | _ => .sort .tau
  termination_by M => sizeOf M

  /-- Inverse type translation `ψ(A)` from `λΠ⁻/S` into `λS*` (`def:inverse-translation`,
  `main.tex:843-847`). -/
  def invType {Srt : Type u} {S : PTSSpec Srt} :
      LPiTerm (EmbConst S) → PTSTerm (MinimalSort Srt)
    | .const (.u s) => .sort (.orig s)
    | .app (.const (.eps _)) M => invTerm M
    | .pi A B => .pi (invType A) (invType B)
    | _ => .sort .tau
  termination_by A => sizeOf A
end

/-- Inverse context translation `ψ(Γ)` (`def:abstraction-context`, `main.tex:940-941`). -/
@[expose] def invCtx {Srt : Type u} {S : PTSSpec Srt} (Γ : LPiCtx (EmbConst S)) :
    PTSCtx (MinimalSort Srt) :=
  Γ.map invType

section InverseProperties

variable {Srt : Type u} {S : PTSSpec Srt}

@[simp] theorem invTerm_sdot {s₁ s₂ : Srt} (hax : S.ax s₁ s₂) :
    invTerm (.const (.sdot s₁ s₂ hax)) = .sort (.orig s₁) := by
  rw [invTerm]

@[simp] theorem invTerm_pidot {s₁ s₂ s₃ : Srt} (hr : S.rule s₁ s₂ s₃) :
    invTerm (.const (.pidot s₁ s₂ s₃ hr)) = pidotInv s₁ s₂ := by
  rw [invTerm]

@[simp] theorem invTerm_var (i : ℕ) :
    invTerm (S := S) (.var i) = .var i := by
  rw [invTerm]

@[simp] theorem invTerm_app (M N : LPiTerm (EmbConst S)) :
    invTerm (.app M N) = .app (invTerm M) (invTerm N) := by
  rw [invTerm]

@[simp] theorem invTerm_lam (A M : LPiTerm (EmbConst S)) :
    invTerm (.lam A M) = .lam (invType A) (invTerm M) := by
  rw [invTerm]

@[simp] theorem invType_u (s : Srt) :
    invType (S := S) (.const (.u s)) = .sort (.orig s) := by
  rw [invType]

@[simp] theorem invType_eps (s : Srt) (M : LPiTerm (EmbConst S)) :
    invType (S := S) (.app (.const (.eps s)) M) = invTerm M := by
  rw [invType]

@[simp] theorem invType_pi (A B : LPiTerm (EmbConst S)) :
    invType (S := S) (.pi A B) = .pi (invType A) (invType B) := by
  rw [invType]

/-- `pidotInv` is closed under renaming. -/
private theorem pidotInv_ren (ρ : ℕ → ℕ) (s₁ s₂ : Srt) :
    PTSTerm.ren ρ (pidotInv s₁ s₂) = pidotInv s₁ s₂ := by
  rfl

/-- `pidotInv` is closed under substitution. -/
private theorem pidotInv_subst (σ : ℕ → PTSTerm (MinimalSort Srt)) (s₁ s₂ : Srt) :
    PTSTerm.subst σ (pidotInv s₁ s₂) = pidotInv s₁ s₂ := by
  rfl

/-- Two-step β-reduction of `pidotInv s₁ s₂ A B ⟶_β* Π x : A. (↑¹ B) x`. -/
private theorem pidotInv_app_app_red (s₁ s₂ : Srt) (A B : PTSTerm (MinimalSort Srt)) :
    PTSBetaStar (.app (.app (pidotInv s₁ s₂) A) B)
      (.pi A (.app (PTSTerm.shift 1 B) (.var 0))) := by
  have h1 : PTSBetaStep (.app (pidotInv s₁ s₂) A)
      (.lam (.pi A (.sort (.orig s₂))) (.pi (PTSTerm.shift 1 A) (.app (.var 1) (.var 0)))) := by
    simpa [pidotInv] using
      PTSBetaStep.beta (.sort (.orig s₁))
        (.lam (.pi (.var 0) (.sort (.orig s₂))) (.pi (.var 1) (.app (.var 1) (.var 0)))) A
  have h2 : PTSBetaStep
      (.app (.lam (.pi A (.sort (.orig s₂)))
        (.pi (PTSTerm.shift 1 A) (.app (.var 1) (.var 0)))) B)
      (.pi A (.app (PTSTerm.shift 1 B) (.var 0))) := by
    have hb := PTSBetaStep.beta (.pi A (.sort (.orig s₂)))
      (.pi (PTSTerm.shift 1 A) (.app (.var 1) (.var 0))) B
    have heq : PTSTerm.subst0 B (.pi (PTSTerm.shift 1 A) (.app (.var 1) (.var 0))) =
        .pi A (.app (PTSTerm.shift 1 B) (.var 0)) := by
      simp only [PTSTerm.subst0_pi, PTSTerm.subst0_shift1, PTSTerm.subst_app,
        PTSTerm.subst_var_idx, PTSTerm.upSubst_succ, PTSTerm.upSubst_zero,
        PTSTerm.consSubst_zero]
    rwa [heq] at hb
  exact (Relation.ReflTransGen.single (.appL h1)).tail h2

/-- `(↑¹ (λ x : A. B)) 0 ⟶_β B` in `PTSTerm`. -/
private theorem pts_beta_shift1_lam_var0 {Srt' : Type u} (A B : PTSTerm Srt') :
    PTSBetaStep (.app (PTSTerm.shift 1 (.lam A B)) (.var 0)) B := by
  have h : PTSTerm.subst0 (.var 0) (PTSTerm.ren (PTSTerm.upRen (· + 1)) B) = B := by
    rw [PTSTerm.subst0_eq_subst, PTSTerm.subst_ren]
    refine (PTSTerm.subst_congr (σ₂ := .var) ?_ B).trans (PTSTerm.subst_var B)
    intro i; cases i <;> rfl
  simpa [h] using
    PTSBetaStep.beta (PTSTerm.shift 1 A) (PTSTerm.ren (PTSTerm.upRen (· + 1)) B) (.var 0)

/-- `IsInvTerm` and `IsInvType` terms never translate to the fresh top-sort `τ`. -/
theorem invTerm_ne_tau {M : LPiTerm (EmbConst S)} (h : IsInvTerm S M) :
    invTerm M ≠ .sort .tau := by
  cases h with
  | sdot hax => rw [invTerm_sdot]; intro hc; cases hc
  | pidot hr => rw [invTerm_pidot]; intro hc; cases hc
  | var i => rw [invTerm_var]; intro hc; cases hc
  | app _ _ => rw [invTerm_app]; intro hc; cases hc
  | lam _ _ => rw [invTerm_lam]; intro hc; cases hc

/-- `IsInvType` types never translate to the fresh top-sort `τ`. -/
theorem invType_ne_tau {A : LPiTerm (EmbConst S)} (h : IsInvType S A) :
    invType A ≠ .sort .tau := by
  cases h with
  | u s => rw [invType_u]; intro hc; cases hc
  | eps hM => rw [invType_eps]; exact invTerm_ne_tau hM
  | pi _ _ => rw [invType_pi]; intro hc; cases hc

/-! ### Renaming, Substitution (`lem:inverse-substitution`), Reduction (`lem:inverse-reduction`),
and Equivalence (`lem:inverse-equivalence`) -/

/-- Inverse translations commute with renaming on `IsInvTerm` and `IsInvType`. -/
theorem invTerm_ren (ρ : ℕ → ℕ) {M : LPiTerm (EmbConst S)} (h : IsInvTerm S M) :
    invTerm (LPiTerm.ren ρ M) = PTSTerm.ren ρ (invTerm M) :=
  @IsInvTerm.rec Srt S
    (fun M _ ↦ ∀ ρ : ℕ → ℕ, invTerm (LPiTerm.ren ρ M) = PTSTerm.ren ρ (invTerm M))
    (fun A _ ↦ ∀ ρ : ℕ → ℕ, invType (LPiTerm.ren ρ A) = PTSTerm.ren ρ (invType A))
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [pidotInv_ren])
    (fun _ _ ↦ by simp)
    (fun _ _ ihM ihN ρ ↦ by simp only [LPiTerm.ren_app, invTerm_app, PTSTerm.ren_app, ihM, ihN])
    (fun _ _ ihA ihM ρ ↦ by
      have hup : LPiTerm.upRen ρ = PTSTerm.upRen ρ := funext fun i ↦ by cases i <;> rfl
      simp only [LPiTerm.ren_lam, invTerm_lam, PTSTerm.ren_lam, ihA, ihM, hup])
    (fun _ _ ↦ by simp)
    (fun _ ihM ρ ↦ by simp only [LPiTerm.ren_app, LPiTerm.ren_const, invType_eps, ihM])
    (fun _ _ ihA ihB ρ ↦ by
      have hup : LPiTerm.upRen ρ = PTSTerm.upRen ρ := funext fun i ↦ by cases i <;> rfl
      simp only [LPiTerm.ren_pi, invType_pi, PTSTerm.ren_pi, ihA, ihB, hup])
    M h ρ

/-- Inverse type translation commutes with renaming on `IsInvType`. -/
theorem invType_ren (ρ : ℕ → ℕ) {A : LPiTerm (EmbConst S)} (h : IsInvType S A) :
    invType (LPiTerm.ren ρ A) = PTSTerm.ren ρ (invType A) :=
  @IsInvType.rec Srt S
    (fun M _ ↦ ∀ ρ : ℕ → ℕ, invTerm (LPiTerm.ren ρ M) = PTSTerm.ren ρ (invTerm M))
    (fun A _ ↦ ∀ ρ : ℕ → ℕ, invType (LPiTerm.ren ρ A) = PTSTerm.ren ρ (invType A))
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [pidotInv_ren])
    (fun _ _ ↦ by simp)
    (fun _ _ ihM ihN ρ ↦ by simp only [LPiTerm.ren_app, invTerm_app, PTSTerm.ren_app, ihM, ihN])
    (fun _ _ ihA ihM ρ ↦ by
      have hup : LPiTerm.upRen ρ = PTSTerm.upRen ρ := funext fun i ↦ by cases i <;> rfl
      simp only [LPiTerm.ren_lam, invTerm_lam, PTSTerm.ren_lam, ihA, ihM, hup])
    (fun _ _ ↦ by simp)
    (fun _ ihM ρ ↦ by simp only [LPiTerm.ren_app, LPiTerm.ren_const, invType_eps, ihM])
    (fun _ _ ihA ihB ρ ↦ by
      have hup : LPiTerm.upRen ρ = PTSTerm.upRen ρ := funext fun i ↦ by cases i <;> rfl
      simp only [LPiTerm.ren_pi, invType_pi, PTSTerm.ren_pi, ihA, ihB, hup])
    A h ρ

private theorem inv_upSubst {σ : ℕ → LPiTerm (EmbConst S)} (hσ : ∀ i, IsInvTerm S (σ i)) :
    (fun i ↦ invTerm (LPiTerm.upSubst σ i)) = PTSTerm.upSubst (fun i ↦ invTerm (σ i)) := by
  funext i
  cases i with
  | zero => simp
  | succ n =>
    simp only [LPiTerm.upSubst_succ, PTSTerm.upSubst_succ, LPiTerm.shift_eq_ren,
      PTSTerm.shift_eq_ren]
    exact invTerm_ren (· + 1) (hσ n)

/-- Parallel substitution commutes with `invTerm` on `IsInvTerm`
(`lem:inverse-substitution`, `main.tex:876-882`). -/
theorem invTerm_subst {σ : ℕ → LPiTerm (EmbConst S)} (hσ : ∀ i, IsInvTerm S (σ i))
    {M : LPiTerm (EmbConst S)} (h : IsInvTerm S M) :
    invTerm (LPiTerm.subst σ M) = PTSTerm.subst (fun i ↦ invTerm (σ i)) (invTerm M) :=
  @IsInvTerm.rec Srt S
    (fun M _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)), (∀ i, IsInvTerm S (σ i)) →
      invTerm (LPiTerm.subst σ M) = PTSTerm.subst (fun i ↦ invTerm (σ i)) (invTerm M))
    (fun A _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)), (∀ i, IsInvTerm S (σ i)) →
      invType (LPiTerm.subst σ A) = PTSTerm.subst (fun i ↦ invTerm (σ i)) (invType A))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [pidotInv_subst])
    (fun _ _ _ ↦ by simp)
    (fun _ _ ihM ihN σ hσ ↦ by
      simp only [LPiTerm.subst_app, invTerm_app, PTSTerm.subst_app, ihM σ hσ, ihN σ hσ])
    (fun _ _ ihA ihM σ hσ ↦ by
      simp only [LPiTerm.subst_lam, invTerm_lam, PTSTerm.subst_lam, ihA σ hσ]
      rw [ihM (LPiTerm.upSubst σ) (fun i ↦ by
        cases i with
        | zero => exact .var 0
        | succ n => exact isInvTerm_ren (· + 1) (hσ n)), inv_upSubst hσ])
    (fun _ _ _ ↦ by simp)
    (fun _ ihM σ hσ ↦ by simp only [LPiTerm.subst_app, LPiTerm.subst_const, invType_eps, ihM σ hσ])
    (fun _ _ ihA ihB σ hσ ↦ by
      simp only [LPiTerm.subst_pi, invType_pi, PTSTerm.subst_pi, ihA σ hσ]
      rw [ihB (LPiTerm.upSubst σ) (fun i ↦ by
        cases i with
        | zero => exact .var 0
        | succ n => exact isInvTerm_ren (· + 1) (hσ n)), inv_upSubst hσ])
    M h σ hσ

/-- Parallel substitution commutes with `invType` on `IsInvType`
(`lem:inverse-substitution`, `main.tex:876-882`). -/
theorem invType_subst {σ : ℕ → LPiTerm (EmbConst S)} (hσ : ∀ i, IsInvTerm S (σ i))
    {A : LPiTerm (EmbConst S)} (h : IsInvType S A) :
    invType (LPiTerm.subst σ A) = PTSTerm.subst (fun i ↦ invTerm (σ i)) (invType A) :=
  @IsInvType.rec Srt S
    (fun M _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)), (∀ i, IsInvTerm S (σ i)) →
      invTerm (LPiTerm.subst σ M) = PTSTerm.subst (fun i ↦ invTerm (σ i)) (invTerm M))
    (fun A _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)), (∀ i, IsInvTerm S (σ i)) →
      invType (LPiTerm.subst σ A) = PTSTerm.subst (fun i ↦ invTerm (σ i)) (invType A))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [pidotInv_subst])
    (fun _ _ _ ↦ by simp)
    (fun _ _ ihM ihN σ hσ ↦ by
      simp only [LPiTerm.subst_app, invTerm_app, PTSTerm.subst_app, ihM σ hσ, ihN σ hσ])
    (fun _ _ ihA ihM σ hσ ↦ by
      simp only [LPiTerm.subst_lam, invTerm_lam, PTSTerm.subst_lam, ihA σ hσ]
      rw [ihM (LPiTerm.upSubst σ) (fun i ↦ by
        cases i with
        | zero => exact .var 0
        | succ n => exact isInvTerm_ren (· + 1) (hσ n)), inv_upSubst hσ])
    (fun _ _ _ ↦ by simp)
    (fun _ ihM σ hσ ↦ by simp only [LPiTerm.subst_app, LPiTerm.subst_const, invType_eps, ihM σ hσ])
    (fun _ _ ihA ihB σ hσ ↦ by
      simp only [LPiTerm.subst_pi, invType_pi, PTSTerm.subst_pi, ihA σ hσ]
      rw [ihB (LPiTerm.upSubst σ) (fun i ↦ by
        cases i with
        | zero => exact .var 0
        | succ n => exact isInvTerm_ren (· + 1) (hσ n)), inv_upSubst hσ])
    A h σ hσ

/-- Single substitution commutes with `invTerm` (`lem:inverse-substitution`, Part 1,
`main.tex:879`). -/
theorem invTerm_subst0 {M N : LPiTerm (EmbConst S)}
    (hM : IsInvTerm S M) (hN : IsInvTerm S N) :
    invTerm (LPiTerm.subst0 N M) = PTSTerm.subst0 (invTerm N) (invTerm M) := by
  have h := invTerm_subst (σ := LPiTerm.consSubst N .var)
    (fun i ↦ by cases i with | zero => exact hN | succ n => exact .var n) hM
  rw [LPiTerm.subst0_eq_subst, h, PTSTerm.subst0_eq_subst]
  apply PTSTerm.subst_congr
  intro i; cases i <;> simp

/-- Single substitution commutes with `invType` (`lem:inverse-substitution`, Part 2,
`main.tex:880`). -/
theorem invType_subst0 {A N : LPiTerm (EmbConst S)}
    (hA : IsInvType S A) (hN : IsInvTerm S N) :
    invType (LPiTerm.subst0 N A) = PTSTerm.subst0 (invTerm N) (invType A) := by
  have h := invType_subst (σ := LPiTerm.consSubst N .var)
    (fun i ↦ by cases i with | zero => exact hN | succ n => exact .var n) hA
  rw [LPiTerm.subst0_eq_subst, h, PTSTerm.subst0_eq_subst]
  apply PTSTerm.subst_congr
  intro i; cases i <;> simp

/-- Single `β`-step preserves inverse translations up to `⟶_β*`. -/
private theorem inv_betaStep {M N : LPiTerm (EmbConst S)} (hb : LPiBetaStep M N) :
    (IsInvTerm S M → PTSBetaStar (invTerm M) (invTerm N)) ∧
    (IsInvType S M → PTSBetaStar (invType M) (invType N)) := by
  induction hb with
  | beta A M₀ N₀ =>
    refine ⟨fun h ↦ ?_, (fun h ↦ by cases h)⟩
    cases h with
    | app h1 h2 =>
      cases h1 with
      | lam _ hM =>
        rw [invTerm_app, invTerm_lam, invTerm_subst0 hM h2]
        exact Relation.ReflTransGen.single (.beta _ _ _)
  | appL hst ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with
      | app h1 _ => rw [invTerm_app, invTerm_app]; exact (ih.1 h1).app .refl
    · cases h with
      | eps _ => cases hst
  | appR _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with
      | app _ h2 => rw [invTerm_app, invTerm_app]; exact PTSBetaStar.app .refl (ih.1 h2)
    · cases h with
      | eps h2 => rw [invType_eps, invType_eps]; exact ih.1 h2
  | lamL _ ih =>
    refine ⟨fun h ↦ ?_, (fun h ↦ by cases h)⟩
    cases h with
    | lam hA _ => rw [invTerm_lam, invTerm_lam]; exact (ih.2 hA).lam .refl
  | lamR _ ih =>
    refine ⟨fun h ↦ ?_, (fun h ↦ by cases h)⟩
    cases h with
    | lam _ hM => rw [invTerm_lam, invTerm_lam]; exact PTSBetaStar.lam .refl (ih.1 hM)
  | piL _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with
    | pi hA _ => rw [invType_pi, invType_pi]; exact (ih.2 hA).pi .refl
  | piR _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with
    | pi _ hB => rw [invType_pi, invType_pi]; exact PTSBetaStar.pi .refl (ih.2 hB)

/-- Single `R_S`-step preserves inverse translations up to `⟶_β*`. -/
private theorem inv_stepR {M N : LPiTerm (EmbConst S)} (hr : LPiStepR (embRules S) M N) :
    (IsInvTerm S M → PTSBetaStar (invTerm M) (invTerm N)) ∧
    (IsInvType S M → PTSBetaStar (invType M) (invType N)) := by
  induction hr with
  | @rule r hmem σ =>
    rw [mem_embRules_iff] at hmem
    rcases hmem with ⟨s₁, s₂, hax, rfl⟩ | ⟨s₁, s₂, s₃, hr', rfl⟩
    · simp only [embSortRule_lhs, embSortRule_rhs, LPiTerm.subst_app, LPiTerm.subst_const]
      refine ⟨(fun h ↦ by cases h with | app h1 _ => cases h1), fun _ ↦ ?_⟩
      rw [invType_eps, invTerm_sdot, invType_u]
    · simp only [embPiRule_lhs, embPiRule_rhs, LPiTerm.subst_pi, LPiTerm.subst_app,
        LPiTerm.subst_const, LPiTerm.subst_var_idx, LPiTerm.upSubst_succ, LPiTerm.upSubst_zero]
      refine ⟨(fun h ↦ by cases h with | app h1 _ => cases h1), fun h ↦ ?_⟩
      cases h with
      | eps h2 =>
        cases h2 with
        | app hP hB =>
          cases hP with
          | app _ hA =>
            rw [invType_eps, invTerm_app, invTerm_app, invTerm_pidot,
              invType_pi, invType_eps, invType_eps, invTerm_app, invTerm_var,
              LPiTerm.shift_eq_ren, invTerm_ren (· + 1) hB]
            exact pidotInv_app_app_red s₁ s₂ (invTerm (σ 1)) (invTerm (σ 0))
  | appL h1 ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with
      | app hm _ => rw [invTerm_app, invTerm_app]; exact (ih.1 hm).app .refl
    · cases h with
      | eps _ =>
        generalize htm : LPiTerm.const (EmbConst.eps _) = t at h1
        cases h1 with
        | rule hmem σ =>
          rw [mem_embRules_iff] at hmem
          rcases hmem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
            simp at htm
        | appL _ => cases htm
        | appR _ => cases htm
        | lamL _ => cases htm
        | lamR _ => cases htm
        | piL _ => cases htm
        | piR _ => cases htm
  | appR _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with
      | app _ hn => rw [invTerm_app, invTerm_app]; exact PTSBetaStar.app .refl (ih.1 hn)
    · cases h with
      | eps hn => rw [invType_eps, invType_eps]; exact ih.1 hn
  | lamL _ ih =>
    refine ⟨fun h ↦ ?_, (fun h ↦ by cases h)⟩
    cases h with
    | lam hA _ => rw [invTerm_lam, invTerm_lam]; exact (ih.2 hA).lam .refl
  | lamR _ ih =>
    refine ⟨fun h ↦ ?_, (fun h ↦ by cases h)⟩
    cases h with
    | lam _ hM => rw [invTerm_lam, invTerm_lam]; exact PTSBetaStar.lam .refl (ih.1 hM)
  | piL _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with
    | pi hA _ => rw [invType_pi, invType_pi]; exact (ih.2 hA).pi .refl
  | piR _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with
    | pi _ hB => rw [invType_pi, invType_pi]; exact PTSBetaStar.pi .refl (ih.2 hB)

/-- Single `β R_S`-step on an `IsInvTerm` maps to `⟶_β*` under `φ`
(`lem:inverse-reduction`, Part 1, `main.tex:900`). -/
theorem invTerm_red {M N : LPiTerm (EmbConst S)}
    (hM : IsInvTerm S M) (hstep : LPiSStepBetaR S M N) :
    PTSBetaStar (invTerm M) (invTerm N) := by
  rcases (lpiStepBetaR_iff (embRules S) _ _).mp hstep with hb | hr
  · exact (inv_betaStep hb).1 hM
  · exact (inv_stepR hr).1 hM

/-- Single `β R_S`-step on an `IsInvType` maps to `⟶_β*` under `ψ`
(`lem:inverse-reduction`, Part 2, `main.tex:901`). -/
theorem invType_red {A B : LPiTerm (EmbConst S)}
    (hA : IsInvType S A) (hstep : LPiSStepBetaR S A B) :
    PTSBetaStar (invType A) (invType B) := by
  rcases (lpiStepBetaR_iff (embRules S) _ _).mp hstep with hb | hr
  · exact (inv_betaStep hb).2 hA
  · exact (inv_stepR hr).2 hA

/-- Multi-step `β R_S`-reduction on an `IsInvTerm` maps to `⟶_β*` under `φ`. -/
theorem invTerm_redStar {M N : LPiTerm (EmbConst S)}
    (hM : IsInvTerm S M) (hred : LPiSBetaRStar S M N) :
    PTSBetaStar (invTerm M) (invTerm N) := by
  induction hred with
  | refl => exact .refl
  | @tail P Q hMP hPQ ih =>
    exact ih.trans (invTerm_red (isInvTerm_betaRStar hM hMP) hPQ)

/-- Multi-step `β R_S`-reduction on an `IsInvType` maps to `⟶_β*` under `ψ`. -/
theorem invType_redStar {A B : LPiTerm (EmbConst S)}
    (hA : IsInvType S A) (hred : LPiSBetaRStar S A B) :
    PTSBetaStar (invType A) (invType B) := by
  induction hred with
  | refl => exact .refl
  | @tail P Q hAP hPQ ih =>
    exact ih.trans (invType_red (isInvType_betaRStar hA hAP) hPQ)

/-- `β R_S`-conversion between `IsInvTerm` terms maps to `≡_β` under `φ`
(`lem:inverse-equivalence`, Part 1, `main.tex:928`). -/
theorem invTerm_conv {M N : LPiTerm (EmbConst S)}
    (hM : IsInvTerm S M) (hN : IsInvTerm S N) (hconv : LPiSBetaRConv S M N) :
    PTSBetaConv (invTerm M) (invTerm N) := by
  rcases lpis_churchRosser hconv with ⟨P, hMP, hNP⟩
  exact .trans _ _ _ (PTSBetaConv.of_star (invTerm_redStar hM hMP))
    (.symm _ _ (PTSBetaConv.of_star (invTerm_redStar hN hNP)))

/-- `β R_S`-conversion between `IsInvType` types maps to `≡_β` under `ψ`
(`lem:inverse-equivalence`, Part 2, `main.tex:929`). -/
theorem invType_conv {A B : LPiTerm (EmbConst S)}
    (hA : IsInvType S A) (hB : IsInvType S B) (hconv : LPiSBetaRConv S A B) :
    PTSBetaConv (invType A) (invType B) := by
  rcases lpis_churchRosser hconv with ⟨P, hAP, hBP⟩
  exact .trans _ _ _ (PTSBetaConv.of_star (invType_redStar hA hAP))
    (.symm _ _ (PTSBetaConv.of_star (invType_redStar hB hBP)))

/-! ### Left-Inverse Property (`lem:inverse-translation`, `main.tex:854-861`) -/

private theorem inv_trans_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ : PTSCtx Srt},
      (∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        PTSBetaConv (invTerm (transTerm S Γ M)) (PTSTerm.mapSort MinimalSort.orig M)) ∧
      (∀ (A : PTSTerm Srt), sizeOf A ≤ n → PTSIsGammaType S Γ A →
        PTSBetaConv (invType (transType S Γ A)) (PTSTerm.mapSort MinimalSort.orig A))
  | n, Γ => by
    have hterm : ∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        PTSBetaConv (invTerm (transTerm S Γ M)) (PTSTerm.mapSort MinimalSort.orig M) := by
      intro M A hsz hM
      cases M with
      | sort s₁ =>
        rcases pts_inv_sort hM with ⟨s₂, hax, _⟩
        rw [transTerm_sort hfunc Γ hax, invTerm_sdot]
        exact .refl _
      | var i => rw [transTerm_var, invTerm_var]; exact .refl _
      | app M₁ M₂ =>
        rcases pts_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih := (inv_trans_aux hfunc k (Γ := Γ)).1
          have h1 : sizeOf M₁ ≤ k := by simp at hsz; omega
          have h2 : sizeOf M₂ ≤ k := by simp at hsz; omega
          rw [transTerm_app, invTerm_app]
          exact (ih _ _ h1 hM₁).app (ih _ _ h2 hM₂)
      | lam U V =>
        rcases pts_inv_lam hM with ⟨_, _, hV, hPi, _⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, _, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ihU := (inv_trans_aux hfunc k (Γ := Γ)).2
          have ihV := (inv_trans_aux hfunc k (Γ := U :: Γ)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transTerm_lam, invTerm_lam]
          exact (ihU _ h1 (.of_hasType hU)).lam (ihV _ _ h2 hV)
      | pi U V =>
        rcases pts_inv_pi hM with ⟨s₁, s₂, s₃, hU, hV, hr, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih1 := (inv_trans_aux hfunc k (Γ := Γ)).1
          have ihV := (inv_trans_aux hfunc k (Γ := U :: Γ)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transTerm_pi hfunc hU hV hr, invTerm_app, invTerm_app, invTerm_pidot, invTerm_lam]
          have hred1 := pidotInv_app_app_red s₁ s₂ (invTerm (transTerm S Γ U))
            (.lam (invType (transType S Γ U)) (invTerm (transTerm S (U :: Γ) V)))
          have hred2 : PTSBetaStep
              (.pi (invTerm (transTerm S Γ U))
                (.app (PTSTerm.shift 1
                  (.lam (invType (transType S Γ U)) (invTerm (transTerm S (U :: Γ) V)))) (.var 0)))
              (.pi (invTerm (transTerm S Γ U)) (invTerm (transTerm S (U :: Γ) V))) :=
            .piR (pts_beta_shift1_lam_var0 _ _)
          have hred : PTSBetaConv
              (.app (.app (pidotInv s₁ s₂) (invTerm (transTerm S Γ U)))
                (.lam (invType (transType S Γ U)) (invTerm (transTerm S (U :: Γ) V))))
              (.pi (invTerm (transTerm S Γ U)) (invTerm (transTerm S (U :: Γ) V))) :=
            PTSBetaConv.of_star (hred1.tail hred2)
          exact .trans _ _ _ hred ((ih1 _ _ h1 hU).pi (ihV _ _ h2 hV))
    refine ⟨hterm, ?_⟩
    intro A hsz hA
    rw [ptsIsGammaType_iff] at hA
    cases A with
    | sort s => rw [transType_sort, invType_u]; exact .refl _
    | pi U V =>
      rcases hA with ⟨_, ⟨_, hPi⟩ | ⟨_, hC⟩⟩
      · rcases pts_inv_pi hPi with ⟨_, _, _, hU, hV, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ihU := (inv_trans_aux hfunc k (Γ := Γ)).2
          have ihV := (inv_trans_aux hfunc k (Γ := U :: Γ)).2
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transType_pi, invType_pi]
          exact (ihU _ h1 (.of_hasType hU)).pi (ihV _ h2 (.of_hasType hV))
      · cases hC
    | var i =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · rw [transType_var hfunc hs, invType_eps, invTerm_var]; exact .refl _
      · cases hC
    | app M N =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · rw [transType_app hfunc hs, invType_eps]; exact hterm _ _ hsz hs
      · cases hC
    | lam U V =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · rw [transType_lam hfunc hs, invType_eps]; exact hterm _ _ hsz hs
      · cases hC

/-- `φ(|M|_Γ) ≡_β M` (embedded in `λS*`) for every `Γ`-term `M` of `λS`
(`lem:inverse-translation`, Part 1, `main.tex:858`). -/
theorem invTerm_transTerm (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {M A : PTSTerm Srt}
    (hM : PTSHasType S Γ M A) :
    PTSBetaConv (invTerm (transTerm S Γ M)) (PTSTerm.mapSort MinimalSort.orig M) :=
  (inv_trans_aux hfunc (sizeOf M)).1 M A (le_refl _) hM

/-- `ψ(‖A‖_Γ) ≡_β A` (embedded in `λS*`) for every `Γ`-type `A` of `λS`
(`lem:inverse-translation`, Part 2, `main.tex:859`). -/
theorem invType_transType (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A : PTSTerm Srt}
    (hA : PTSIsGammaType S Γ A) :
    PTSBetaConv (invType (transType S Γ A)) (PTSTerm.mapSort MinimalSort.orig A) :=
  (inv_trans_aux hfunc (sizeOf A)).2 A (le_refl _) hA

/-- `ψ(‖Γ‖)` is pointwise β-convertible to `Γ` (embedded in `λS*`). -/
theorem invCtx_transCtx_conv (hfunc : S.IsFunctional) :
    ∀ {Γ : PTSCtx Srt}, PTSWF S Γ →
      PTSCtxConv (invCtx (transCtx S Γ)) (Γ.map (PTSTerm.mapSort MinimalSort.orig))
  | [], _ => by rw [transCtx_nil]; exact PTSCtxConv.nil
  | A :: Γ₀, .decl hA => by
    rw [transCtx_cons]
    exact .cons (invType_transType hfunc (.of_hasType hA))
      (invCtx_transCtx_conv hfunc (pts_wf_of_hasType hA))

/-! ### Typing Preservation into `λS*` (`lem:inverse-completion`, `main.tex:942-951`,
Appendix `main.tex:1152-1274`) -/

/-- A `λΠ⁻/S` object context: every binding has type `Type` and contains no `Kind`-level
`β`-redexes (`main.tex:943`). -/
inductive IsLPiMinusObjCtx (S : PTSSpec Srt) : LPiCtx (EmbConst S) → Prop where
  | nil : IsLPiMinusObjCtx S []
  | cons {Γ : LPiCtx (EmbConst S)} {A : LPiTerm (EmbConst S)} :
      IsLPiMinusObjCtx S Γ →
      LPiSHasType S Γ A (.sort .type) →
      NoKindRedex S Γ A →
      IsLPiMinusObjCtx S (A :: Γ)

/-- Every `λΠ⁻/S` object context is well-formed in `λΠ/S`. -/
theorem IsLPiMinusObjCtx.wf {Γ : LPiCtx (EmbConst S)} (h : IsLPiMinusObjCtx S Γ) :
    LPiSWF S Γ := by
  cases h with
  | nil => exact .empty
  | cons _ hA _ => exact .decl hA

/-- Every `λΠ⁻/S` object context is an object context (`IsObjectCtx`). -/
theorem IsLPiMinusObjCtx.isObjectCtx {Γ : LPiCtx (EmbConst S)} (h : IsLPiMinusObjCtx S Γ) :
    IsObjectCtx S Γ := by
  induction h with
  | nil => exact isObjectCtx_nil
  | cons _ hA _ ih => exact isObjectCtx_cons ih hA

/-- Every entry looked up in a `λΠ⁻/S` object context satisfies `IsInvType`. -/
theorem IsLPiMinusObjCtx.lookup_isInvType :
    ∀ {Γ : LPiCtx (EmbConst S)} {i : ℕ} {A : LPiTerm (EmbConst S)},
      IsLPiMinusObjCtx S Γ → lpiCtxLookup Γ i A → IsInvType S A
  | [], _, _, _, hlook => by simp at hlook
  | B :: Γ₀, 0, A, .cons hΓ₀ hB hnkB, hlook => by
    rw [lpiCtxLookup_cons_zero_iff] at hlook
    subst hlook
    exact isInvType_ren (· + 1) (isInvType_of_lpiMinus hΓ₀.isObjectCtx hnkB hB)
  | B :: Γ₀, i + 1, A, .cons hΓ₀ _ _, hlook => by
    rw [lpiCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    exact isInvType_ren (· + 1) (IsLPiMinusObjCtx.lookup_isInvType hΓ₀ hC)

/-- Lookup in a `λΠ⁻/S` object context commutes with `invCtx` / `invType`. -/
theorem invCtx_lookup :
    ∀ {Γ : LPiCtx (EmbConst S)} {i : ℕ} {A : LPiTerm (EmbConst S)},
      IsLPiMinusObjCtx S Γ → lpiCtxLookup Γ i A → ptsCtxLookup (invCtx Γ) i (invType A)
  | [], _, _, _, hlook => by simp at hlook
  | B :: Γ₀, 0, A, .cons hΓ₀ hB hnkB, hlook => by
    rw [lpiCtxLookup_cons_zero_iff] at hlook
    subst hlook
    have hInvB : IsInvType S B := isInvType_of_lpiMinus hΓ₀.isObjectCtx hnkB hB
    simp only [invCtx, List.map_cons]
    rw [ptsCtxLookup_cons_zero_iff]
    exact invType_ren (· + 1) hInvB
  | B :: Γ₀, i + 1, A, .cons hΓ₀ _ _, hlook => by
    rw [lpiCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hInvC : IsInvType S C := IsLPiMinusObjCtx.lookup_isInvType hΓ₀ hC
    simp only [invCtx, List.map_cons]
    rw [ptsCtxLookup_cons_succ_iff]
    exact ⟨invType C, invCtx_lookup hΓ₀ hC, invType_ren (· + 1) hInvC⟩

/-- Forward translation of any well-formed `λS` context is a `λΠ⁻/S` object context. -/
theorem isLPiMinusObjCtx_transCtx (hfunc : S.IsFunctional) :
    ∀ {Γ : PTSCtx Srt}, PTSWF S Γ → IsLPiMinusObjCtx S (transCtx S Γ)
  | [], _ => by rw [transCtx_nil]; exact .nil
  | A :: Γ₀, .decl hA => by
    rw [transCtx_cons]
    exact .cons (isLPiMinusObjCtx_transCtx hfunc (pts_wf_of_hasType hA))
      (transType_hasType hfunc (.of_hasType hA))
      (transType_noKindRedex hfunc (.of_hasType hA))

/-- Every type `invType T` (for `IsInvType S T`) that appears as a type in `λS*` is well-sorted
in `λS*` (because `invType T ≠ τ`). -/
private theorem invType_has_sort_in_completion {Δ : PTSCtx (MinimalSort Srt)}
    {M : PTSTerm (MinimalSort Srt)} {T : LPiTerm (EmbConst S)}
    (hInv : IsInvType S T) (hM : PTSHasType (minimalCompletion S) Δ M (invType T)) :
    ∃ s : MinimalSort Srt, PTSHasType (minimalCompletion S) Δ (invType T) (.sort s) := by
  rcases ptsIsGammaType_iff.mp (pts_correctness_of_types hM) with ⟨hwf, ⟨s, hs⟩ | ⟨s, hEq⟩⟩
  · exact ⟨s, hs⟩
  · cases s with
    | orig s₀ =>
      rcases minimalCompletion_exists_ax s₀ with ⟨s', hax⟩
      rw [hEq]
      exact ⟨s', .sort hwf hax⟩
    | tau => exact (invType_ne_tau hInv hEq).elim

/-- Typing of `pidotInv s₁ s₂` in `λS*` (Appendix Case 2(1b), `main.tex:1193-1195`). -/
private theorem pidotInv_typed {Δ : PTSCtx (MinimalSort Srt)}
    (hwf : PTSWF (minimalCompletion S) Δ) {s₁ s₂ s₃ : Srt} (hr : S.rule s₁ s₂ s₃) :
    PTSHasType (minimalCompletion S) Δ (pidotInv s₁ s₂)
      (invType ((embSig S).ty (.pidot s₁ s₂ s₃ hr))) := by
  have hTyEq : invType ((embSig S).ty (.pidot s₁ s₂ s₃ hr)) =
      .pi (.sort (.orig s₁))
        (.pi (.pi (.var 0) (.sort (.orig s₂))) (.sort (.orig s₃))) := by
    simp only [embSig_ty_pidot, LPiTerm.arr_eq_pi, LPiTerm.shift_const,
      invType_pi, invType_u, invType_eps, invTerm_var]
  rw [hTyEq]
  rcases minimalCompletion_exists_ax s₁ with ⟨t₁, hax₁⟩
  rcases minimalCompletion_exists_ax s₂ with ⟨t₂, hax₂⟩
  rcases minimalCompletion_exists_ax s₃ with ⟨t₃, hax₃⟩
  have hs₁ : PTSHasType (minimalCompletion S) Δ (.sort (.orig s₁)) (.sort t₁) := .sort hwf hax₁
  have hwf₁ : PTSWF (minimalCompletion S) (.sort (.orig s₁) :: Δ) := .decl hs₁
  have hα : PTSHasType (minimalCompletion S) (.sort (.orig s₁) :: Δ)
      (.var 0) (.sort (.orig s₁)) := by
    simpa using
      PTSHasType.var hwf₁ (ptsCtxLookup_zero Δ (.sort (.orig s₁)))
  have hwf₁' : PTSWF (minimalCompletion S) (.var 0 :: .sort (.orig s₁) :: Δ) := .decl hα
  have hs₂' : PTSHasType (minimalCompletion S) (.var 0 :: .sort (.orig s₁) :: Δ)
      (.sort (.orig s₂)) (.sort t₂) := .sort hwf₁' hax₂
  rcases (PTSSpec.isFull_iff _).mp minimalCompletion_isFull (.orig s₁) t₂ with ⟨t₄, hr₄⟩
  have hDom₂ : PTSHasType (minimalCompletion S) (.sort (.orig s₁) :: Δ)
      (.pi (.var 0) (.sort (.orig s₂))) (.sort t₄) := .pi hα hs₂' hr₄
  have hwf₂ : PTSWF (minimalCompletion S)
      (.pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ) := .decl hDom₂
  have hα₂ : PTSHasType (minimalCompletion S)
      (.pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ)
      (.var 1) (.sort (.orig s₁)) := by
    simpa using
      pts_typing_shift1 hα hwf₂
  have hwf₃ : PTSWF (minimalCompletion S)
      (.var 1 :: .pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ) := .decl hα₂
  have hx : PTSHasType (minimalCompletion S)
      (.var 1 :: .pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ)
      (.var 0) (.var 2) := by
    simpa using
      PTSHasType.var hwf₃ (ptsCtxLookup_zero _ (.var 1))
  have hβ : PTSHasType (minimalCompletion S)
      (.var 1 :: .pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ)
      (.var 1) (.pi (.var 2) (.sort (.orig s₂))) := by
    have h0 : PTSHasType (minimalCompletion S)
        (.pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ)
        (.var 0) (PTSTerm.shift 1 (.pi (.var 0) (.sort (.orig s₂)))) :=
      .var hwf₂ (ptsCtxLookup_zero _ (.pi (.var 0) (.sort (MinimalSort.orig s₂))))
    simpa using pts_typing_shift1 h0 hwf₃
  have hβx : PTSHasType (minimalCompletion S)
      (.var 1 :: .pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ)
      (.app (.var 1) (.var 0)) (.sort (.orig s₂)) := by
    simpa using PTSHasType.app hβ hx
  have hBody : PTSHasType (minimalCompletion S)
      (.pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ)
      (.pi (.var 1) (.app (.var 1) (.var 0))) (.sort (.orig s₃)) :=
    .pi hα₂ hβx hr
  have hs₃₂ : PTSHasType (minimalCompletion S)
      (.pi (.var 0) (.sort (.orig s₂)) :: .sort (.orig s₁) :: Δ)
      (.sort (.orig s₃)) (.sort t₃) := .sort hwf₂ hax₃
  rcases (PTSSpec.isFull_iff _).mp minimalCompletion_isFull t₄ t₃ with ⟨t₅, hr₅⟩
  have hPi₁ : PTSHasType (minimalCompletion S) (.sort (.orig s₁) :: Δ)
      (.pi (.pi (.var 0) (.sort (.orig s₂))) (.sort (.orig s₃))) (.sort t₅) :=
    .pi hDom₂ hs₃₂ hr₅
  have hLam₁ : PTSHasType (minimalCompletion S) (.sort (.orig s₁) :: Δ)
      (.lam (.pi (.var 0) (.sort (.orig s₂))) (.pi (.var 1) (.app (.var 1) (.var 0))))
      (.pi (.pi (.var 0) (.sort (.orig s₂))) (.sort (.orig s₃))) :=
    .lam hBody hPi₁
  rcases (PTSSpec.isFull_iff _).mp minimalCompletion_isFull t₁ t₅ with ⟨t₆, hr₆⟩
  have hPi₀ : PTSHasType (minimalCompletion S) Δ
      (.pi (.sort (.orig s₁)) (.pi (.pi (.var 0) (.sort (.orig s₂))) (.sort (.orig s₃))))
      (.sort t₆) := .pi hs₁ hPi₁ hr₆
  exact .lam hLam₁ hPi₀

/-- Simultaneous strong induction on term/type size proving Parts (2) (up to a convertible
`IsInvType` principal type `T`) and (3) of `lem:inverse-completion`. -/
private theorem inverse_completion_aux :
    ∀ (n : ℕ) {Γ : LPiCtx (EmbConst S)},
      IsLPiMinusObjCtx S Γ → PTSWF (minimalCompletion S) (invCtx Γ) →
      (∀ (M A : LPiTerm (EmbConst S)), sizeOf M ≤ n →
        NoKindRedex S Γ M → LPiSHasType S Γ M A → LPiSHasType S Γ A (.sort .type) →
        ∃ T, IsInvType S T ∧ LPiSBetaRConv S T A ∧
          PTSHasType (minimalCompletion S) (invCtx Γ) (invTerm M) (invType T)) ∧
      (∀ (A : LPiTerm (EmbConst S)), sizeOf A ≤ n →
        NoKindRedex S Γ A → LPiSHasType S Γ A (.sort .type) →
        ∃ s : MinimalSort Srt,
          PTSHasType (minimalCompletion S) (invCtx Γ) (invType A) (.sort s))
  | n, Γ, hObj, hwfInv => by
    have hPart2 : ∀ (M A : LPiTerm (EmbConst S)), sizeOf M ≤ n →
        NoKindRedex S Γ M → LPiSHasType S Γ M A → LPiSHasType S Γ A (.sort .type) →
        ∃ T, IsInvType S T ∧ LPiSBetaRConv S T A ∧
          PTSHasType (minimalCompletion S) (invCtx Γ) (invTerm M) (invType T) := by
      intro M A hsz hnkM hM hA
      have hInvM : IsInvTerm S M := isInvTerm_of_lpiMinus hObj.isObjectCtx hnkM hM hA
      cases hInvM with
      | @sdot s₁ s₂ hax =>
        refine ⟨.const (.u s₂), .u s₂, lpimod_inv_const hM, ?_⟩
        rw [invTerm_sdot, invType_u]
        exact .sort hwfInv hax
      | @pidot s₁ s₂ s₃ hr =>
        have hInvTy : IsInvType S ((embSig S).ty (.pidot s₁ s₂ s₃ hr)) :=
          .pi (.u s₁) (.pi (.pi (.eps (.var 0)) (.u s₂)) (.u s₃))
        refine ⟨(embSig S).ty (.pidot s₁ s₂ s₃ hr), hInvTy, lpimod_inv_const hM, ?_⟩
        rw [invTerm_pidot]
        exact pidotInv_typed hwfInv hr
      | var i =>
        rcases lpimod_inv_var hM with ⟨U, hlook, hconv⟩
        refine ⟨U, hObj.lookup_isInvType hlook, hconv, ?_⟩
        rw [invTerm_var]
        exact .var hwfInv (invCtx_lookup hObj hlook)
      | @lam U V hInvU hInvV =>
        cases hnkM with
        | lam hnkU hnkV =>
          rcases lpimod_inv_lam hM with ⟨W, s, hV, hPi, hconv⟩
          rcases lpimod_inv_pi hPi with ⟨s₁, s₂, s₃, hU, hW, hr, hconvS⟩
          rw [lpiRule_iff] at hr
          have hs₁ : s₁ = .type := hr.1
          subst hs₁
          have hs : s = .type := lpis_hasType_sort_of_conv hPi hA hconv
          subst hs
          have hs₃ : s₃ = .type :=
            lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
          have hs₂ : s₂ = .type := by rw [hr.2, hs₃]
          subst hs₂
          cases n with
          | zero => simp at hsz
          | succ k =>
            have hszU : sizeOf U ≤ k := by simp at hsz; omega
            have hszV : sizeOf V ≤ k := by simp at hsz; omega
            rcases (inverse_completion_aux k hObj hwfInv).2 U hszU hnkU hU with ⟨sU, hUsU⟩
            have hObj' : IsLPiMinusObjCtx S (U :: Γ) := .cons hObj hU hnkU
            have hwf' : PTSWF (minimalCompletion S) (invCtx (U :: Γ)) := .decl hUsU
            rcases (inverse_completion_aux k hObj' hwf').1 V W hszV hnkV hV hW with
              ⟨TW, hInvTW, hTWconv, hVty⟩
            rcases invType_has_sort_in_completion hInvTW hVty with ⟨sW, hTWsW⟩
            rcases (PTSSpec.isFull_iff _).mp minimalCompletion_isFull sU sW with ⟨sPi, hrPi⟩
            have hPiTy : PTSHasType (minimalCompletion S) (invCtx Γ)
                (.pi (invType U) (invType TW)) (.sort sPi) := .pi hUsU hTWsW hrPi
            refine ⟨.pi U TW, .pi hInvU hInvTW,
              .trans _ _ _ (LPiBetaRConv.pi (.refl _) hTWconv) hconv, ?_⟩
            rw [invTerm_lam, invType_pi]
            exact .lam hVty hPiTy
      | @app M₁ M₂ hInv1 hInv2 =>
        cases hnkM with
        | app hnk1 hnk2 _ =>
          rcases lpimod_inv_app hM with ⟨U, V, hM₁, hM₂, hconv⟩
          rcases (lpimod_correctness_of_types embSig_wf hM₁).2 with ⟨s, hPi⟩ | hEq
          · rcases lpimod_inv_pi hPi with ⟨s₁, s₂, s₃, hU, hV, hr, hconvS⟩
            rw [lpiRule_iff] at hr
            have hs₁ : s₁ = .type := hr.1
            subst hs₁
            have hsub : LPiSHasType S Γ (LPiTerm.subst0 M₂ V) (.sort s₂) :=
              lpimod_typing_subst0 embSig_closed hV hM₂
            have hs₂ : s₂ = .type := lpis_hasType_sort_of_conv hsub hA hconv
            have hs₃ : s₃ = s :=
              lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
            have hst : s = .type := by rw [← hs₃, ← hr.2, hs₂]
            subst hst
            cases n with
            | zero => simp at hsz
            | succ k =>
              have hsz1 : sizeOf M₁ ≤ k := by simp at hsz; omega
              have hsz2 : sizeOf M₂ ≤ k := by simp at hsz; omega
              rcases (inverse_completion_aux k hObj hwfInv).1 M₁ (.pi U V) hsz1 hnk1 hM₁ hPi with
                ⟨T₁, hInvT₁, hT₁conv, hM₁ty⟩
              rcases (inverse_completion_aux k hObj hwfInv).1 M₂ U hsz2 hnk2 hM₂ hU with
                ⟨T₂, hInvT₂, hT₂conv, hM₂ty⟩
              rcases lpis_churchRosser hT₁conv with ⟨D, hT₁D, hPiD⟩
              rcases lpi_betaRStar_pi_inv embRules_noPiRootRed hPiD with
                ⟨U', V', rfl, hUU', hVV'⟩
              have hInvD : IsInvType S (.pi U' V') := isInvType_betaRStar hInvT₁ hT₁D
              cases hInvD with
              | pi hInvU' hInvV' =>
                have hRed1 : PTSBetaStar (invType T₁) (.pi (invType U') (invType V')) := by
                  simpa [invType_pi] using invType_redStar hInvT₁ hT₁D
                rcases invType_has_sort_in_completion hInvT₁ hM₁ty with ⟨sT₁, hT₁s⟩
                have hPi's : PTSHasType (minimalCompletion S) (invCtx Γ)
                    (.pi (invType U') (invType V')) (.sort sT₁) :=
                  pts_subject_reduction hT₁s hRed1
                have hM₁pi : PTSHasType (minimalCompletion S) (invCtx Γ)
                    (invTerm M₁) (.pi (invType U') (invType V')) :=
                  .conv hM₁ty hPi's (PTSBetaConv.of_star hRed1)
                rcases pts_inv_pi hPi's with ⟨sU', _, _, hU's, _, _, _⟩
                have hT₂U' : LPiSBetaRConv S T₂ U' :=
                  .trans _ _ _ hT₂conv (LPiBetaRConv.of_star hUU')
                have hM₂u' : PTSHasType (minimalCompletion S) (invCtx Γ)
                    (invTerm M₂) (invType U') :=
                  .conv hM₂ty hU's (invType_conv hInvT₂ hInvU' hT₂U')
                have hAppTy : PTSHasType (minimalCompletion S) (invCtx Γ)
                    (.app (invTerm M₁) (invTerm M₂))
                    (PTSTerm.subst0 (invTerm M₂) (invType V')) :=
                  .app hM₁pi hM₂u'
                rw [← invType_subst0 hInvV' hInv2] at hAppTy
                have hSubConv : LPiSBetaRConv S (LPiTerm.subst0 M₂ V') A :=
                  .trans _ _ _
                    (LPiBetaRConv.subst0 (.refl M₂) (.symm _ _ (LPiBetaRConv.of_star hVV')))
                    hconv
                refine ⟨LPiTerm.subst0 M₂ V', isInvType_subst0 hInvV' hInv2, hSubConv, ?_⟩
                rw [invTerm_app]
                exact hAppTy
          · cases hEq
    refine ⟨hPart2, ?_⟩
    intro A hsz hnkA hA
    have hInvA : IsInvType S A := isInvType_of_lpiMinus hObj.isObjectCtx hnkA hA
    cases hInvA with
    | u s₁ =>
      rcases minimalCompletion_exists_ax s₁ with ⟨s₂, hax⟩
      rw [invType_u]
      exact ⟨s₂, .sort hwfInv hax⟩
    | @eps s₁ M hInvM =>
      rcases lpiMinus_app_type_inv hObj.isObjectCtx hnkA hA with ⟨s', hEpsEq, hMu⟩
      injection hEpsEq with hCeq
      injection hCeq with hsEq
      subst hsEq
      cases hnkA with
      | app _ hnkM _ =>
        have hszM : sizeOf M ≤ n := by simp at hsz; omega
        have hu : LPiSHasType S Γ (.const (.u s₁)) (.sort .type) :=
          .const (EmbConst.u s₁) hObj.wf
        rcases hPart2 M (.const (.u s₁)) hszM hnkM hMu hu with
          ⟨T, hInvT, hTu, hMty⟩
        rcases minimalCompletion_exists_ax s₁ with ⟨t₁, hax₁⟩
        have hConv : PTSBetaConv (invType T) (.sort (.orig s₁)) := by
          simpa [invType_u] using invType_conv hInvT (.u s₁) hTu
        rw [invType_eps]
        exact ⟨.orig s₁, .conv hMty (.sort hwfInv hax₁) hConv⟩
    | @pi U V hInvU hInvV =>
      cases hnkA with
      | pi hnkU hnkV =>
        rcases lpimod_inv_pi hA with ⟨s₁, s₂, s₃, hU, hV, hr, hconvS⟩
        rw [lpiRule_iff] at hr
        have hs₁ : s₁ = .type := hr.1
        subst hs₁
        have hs₃ : s₃ = .type :=
          lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
        have hs₂ : s₂ = .type := by rw [hr.2, hs₃]
        subst hs₂
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hszU : sizeOf U ≤ k := by simp at hsz; omega
          have hszV : sizeOf V ≤ k := by simp at hsz; omega
          rcases (inverse_completion_aux k hObj hwfInv).2 U hszU hnkU hU with ⟨sU, hUsU⟩
          have hObj' : IsLPiMinusObjCtx S (U :: Γ) := .cons hObj hU hnkU
          have hwf' : PTSWF (minimalCompletion S) (invCtx (U :: Γ)) := .decl hUsU
          rcases (inverse_completion_aux k hObj' hwf').2 V hszV hnkV hV with ⟨sV, hVsV⟩
          rcases (PTSSpec.isFull_iff _).mp minimalCompletion_isFull sU sV with ⟨sPi, hrPi⟩
          rw [invType_pi]
          exact ⟨sPi, .pi hUsU hVsV hrPi⟩

/-- **Inverse completion, Part 1** (`lem:inverse-completion`, `main.tex:946`, Appendix
`main.tex:1164-1180`): for every `λΠ⁻/S` object context `Γ`, `WF_{λS*}(ψ(Γ))`. -/
theorem inverse_completion_wf :
    ∀ {Γ : LPiCtx (EmbConst S)}, IsLPiMinusObjCtx S Γ →
      PTSWF (minimalCompletion S) (invCtx Γ)
  | [], _ => .empty
  | A :: Γ₀, .cons hΓ₀ hA hnkA => by
    have hwf₀ := inverse_completion_wf hΓ₀
    rcases (inverse_completion_aux (sizeOf A) hΓ₀ hwf₀).2 A (le_refl _) hnkA hA with ⟨_, hAs⟩
    exact .decl hAs

/-- **Inverse completion, Part 3** (`lem:inverse-completion`, `main.tex:948-949`, Appendix
`main.tex:1231-1272`): for every `λΠ⁻/S` object context `Γ` and `λΠ⁻/S` type `A` with
`Γ ⊢_{λΠ/S} A : Type`, there exists a sort `s ∈ S*` such that `ψ(Γ) ⊢_{λS*} ψ(A) : s`. -/
theorem inverse_completion_type {Γ : LPiCtx (EmbConst S)} {A : LPiTerm (EmbConst S)}
    (hObj : IsLPiMinusObjCtx S Γ) (hnkA : NoKindRedex S Γ A)
    (hA : LPiSHasType S Γ A (.sort .type)) :
    ∃ s : MinimalSort Srt,
      PTSHasType (minimalCompletion S) (invCtx Γ) (invType A) (.sort s) :=
  (inverse_completion_aux (sizeOf A) hObj (inverse_completion_wf hObj)).2 A (le_refl _) hnkA hA

/-- **Inverse completion, Part 2** (`lem:inverse-completion`, `main.tex:947`, Appendix
`main.tex:1181-1230`): for every `λΠ⁻/S` object context `Γ` and `λΠ⁻/S` terms `M, A` with
`Γ ⊢_{λΠ/S} M : A : Type`, we have `ψ(Γ) ⊢_{λS*} φ(M) : ψ(A)`. -/
theorem inverse_completion_term {Γ : LPiCtx (EmbConst S)} {M A : LPiTerm (EmbConst S)}
    (hObj : IsLPiMinusObjCtx S Γ) (hnkM : NoKindRedex S Γ M) (hnkA : NoKindRedex S Γ A)
    (hM : LPiSHasType S Γ M A) (hA : LPiSHasType S Γ A (.sort .type)) :
    PTSHasType (minimalCompletion S) (invCtx Γ) (invTerm M) (invType A) := by
  have hwfInv := inverse_completion_wf hObj
  rcases (inverse_completion_aux (sizeOf M) hObj hwfInv).1 M A (le_refl _) hnkM hM hA with
    ⟨T, hInvT, hTA, hMT⟩
  rcases inverse_completion_type hObj hnkA hA with ⟨_, hAs⟩
  have hInvA : IsInvType S A := isInvType_of_lpiMinus hObj.isObjectCtx hnkA hA
  exact .conv hMT hAs (invType_conv hInvT hInvA hTA)

/-- Corollary combining `lem:inverse-completion` and `lem:inverse-translation`
(`main.tex:1082-1083`): if `A` is a `Γ`-type of `λS` and `N` is a `λΠ⁻/S` term of type `‖A‖_Γ`
in `‖Γ‖`, then `Γ ⊢_{λS*} φ(N) : A` (embedded in `λS*`). -/
theorem inverse_completion_from_trans (hfunc : S.IsFunctional)
    {Γ : PTSCtx Srt} {A : PTSTerm Srt} {N : LPiTerm (EmbConst S)}
    (hA : PTSIsGammaType S Γ A) (hnk : NoKindRedex S (transCtx S Γ) N)
    (hN : LPiSHasType S (transCtx S Γ) N (transType S Γ A)) :
    PTSHasType (minimalCompletion S)
      (Γ.map (PTSTerm.mapSort MinimalSort.orig)) (invTerm N)
      (PTSTerm.mapSort MinimalSort.orig A) := by
  have hwfΓ : PTSWF S Γ := hA.wf
  have hObj : IsLPiMinusObjCtx S (transCtx S Γ) := isLPiMinusObjCtx_transCtx hfunc hwfΓ
  have hInvN : PTSHasType (minimalCompletion S) (invCtx (transCtx S Γ))
      (invTerm N) (invType (transType S Γ A)) :=
    inverse_completion_term hObj hnk (transType_noKindRedex hfunc hA) hN
      (transType_hasType hfunc hA)
  have hwfStar : PTSWF (minimalCompletion S) (Γ.map (PTSTerm.mapSort MinimalSort.orig)) :=
    pts_wf_to_completion hwfΓ
  have hNctx : PTSHasType (minimalCompletion S) (Γ.map (PTSTerm.mapSort MinimalSort.orig))
      (invTerm N) (invType (transType S Γ A)) :=
    pts_typing_ctx_conv hInvN hwfStar (invCtx_transCtx_conv hfunc hwfΓ)
  have hconv : PTSBetaConv (invType (transType S Γ A)) (PTSTerm.mapSort MinimalSort.orig A) :=
    invType_transType hfunc hA
  rcases ptsIsGammaType_iff.mp hA with ⟨_, ⟨s, hs⟩ | ⟨s, rfl⟩⟩
  · exact .conv hNctx (pts_typing_to_completion hs) hconv
  · rcases minimalCompletion_exists_ax s with ⟨s', hax⟩
    exact .conv hNctx (.sort hwfStar hax) hconv

end InverseProperties

end Papers.arxiv_1504_05038
