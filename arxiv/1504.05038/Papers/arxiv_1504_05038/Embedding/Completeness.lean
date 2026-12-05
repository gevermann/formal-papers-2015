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

public import Papers.arxiv_1504_05038.PTS.Typing
public import Papers.arxiv_1504_05038.Embedding.System

/-!
# Forward Translation and Completeness of the Embedding (Section 4)

This module defines Cousineau and Dowek's forward translations `|M|_Γ` (`transTerm`), `‖A‖_Γ`
(`transType`), and `‖Γ‖` (`transCtx`) from a functional PTS `λS` into `λΠ/S` (Section 4 of Assaf,
`arXiv:1504.05038`, `main.tex:603-669`), proves their compatibility with renaming, context
conversion, substitution, and β-conversion, proves **Completeness** (`thm:completeness`,
`main.tex:666-669`), and verifies the paper's `λΠ/HOL` and `λΠ/C` examples (`main.tex:187-194`,
`main.tex:643-663`, `main.tex:690-702`).

## Main definitions

* `Papers.arxiv_1504_05038.transTerm`: forward term translation `|M|_Γ`.
* `Papers.arxiv_1504_05038.transType`: forward type translation `‖A‖_Γ`.
* `Papers.arxiv_1504_05038.transCtx`: forward context translation `‖Γ‖`.

## Main results

* `Papers.arxiv_1504_05038.eps_transTerm_red_transType`: `ε_s |A|_Γ ⟶_{β R_S}* ‖A‖_Γ`
  (`main.tex:629-634`).
* `Papers.arxiv_1504_05038.embedding_completeness` (`thm:completeness`, `main.tex:666-669`):
  if `Γ ⊢_{λS} M : A`, then `‖Γ‖ ⊢_{λΠ/S} |M|_Γ : ‖A‖_Γ`.
* `Papers.arxiv_1504_05038.transCtx_wf`, `Papers.arxiv_1504_05038.transType_hasType`.
-/

public section

namespace Papers.arxiv_1504_05038

universe u

/-! ### Forward Translations `|M|_Γ`, `‖A‖_Γ`, `‖Γ‖` (`main.tex:603-642`) -/

private noncomputable def pickPiSorts {Srt : Type u} (S : PTSSpec Srt)
    (Γ : PTSCtx Srt) (A B : PTSTerm Srt)
    (h : ∃ s₁ s₂ s₃, PTSHasType S Γ A (.sort s₁) ∧
      PTSHasType S (A :: Γ) B (.sort s₂) ∧ S.rule s₁ s₂ s₃) :
    { p : Srt × Srt × Srt // PTSHasType S Γ A (.sort p.1) ∧
        PTSHasType S (A :: Γ) B (.sort p.2.1) ∧ S.rule p.1 p.2.1 p.2.2 } :=
  Classical.choice (by rcases h with ⟨s₁, s₂, s₃, hp⟩; exact ⟨⟨(s₁, s₂, s₃), hp⟩⟩)

mutual
  /-- Forward translation `|M|_Γ` of a `λS` term `M` in context `Γ` into `λΠ/S`
  (`main.tex:604-617`). -/
  noncomputable def transTerm {Srt : Type u} (S : PTSSpec Srt) (Γ : PTSCtx Srt) :
      (M : PTSTerm Srt) → LPiTerm (EmbConst S)
    | .sort s =>
        @dite _ (∃ s₂, S.ax s s₂) (Classical.propDecidable _)
          (fun h ↦ .const (.sdot s (Classical.choose h) (Classical.choose_spec h)))
          (fun _ ↦ .sort .type)
    | .var i => .var i
    | .app M N => .app (transTerm S Γ M) (transTerm S Γ N)
    | .lam A M => .lam (transType S Γ A) (transTerm S (A :: Γ) M)
    | .pi A B =>
        @dite _ (∃ s₁ s₂ s₃, PTSHasType S Γ A (.sort s₁) ∧
            PTSHasType S (A :: Γ) B (.sort s₂) ∧ S.rule s₁ s₂ s₃)
          (Classical.propDecidable _)
          (fun h ↦
            let p := pickPiSorts S Γ A B h
            .app (.app (.const (.pidot p.1.1 p.1.2.1 p.1.2.2 p.2.2.2)) (transTerm S Γ A))
              (.lam (transType S Γ A) (transTerm S (A :: Γ) B)))
          (fun _ ↦ .sort .type)
  termination_by M => (sizeOf M, 0)

  /-- Forward translation `‖A‖_Γ` of a `λS` type `A` in context `Γ` into `λΠ/S`
  (`main.tex:618-624`). -/
  noncomputable def transType {Srt : Type u} (S : PTSSpec Srt) (Γ : PTSCtx Srt) :
      (A : PTSTerm Srt) → LPiTerm (EmbConst S)
    | .sort s => .const (.u s)
    | .pi A B => .pi (transType S Γ A) (transType S (A :: Γ) B)
    | .var i =>
        @dite _ (∃ s, PTSHasType S Γ (.var i) (.sort s)) (Classical.propDecidable _)
          (fun h ↦ .app (.const (.eps (Classical.choose h))) (.var i))
          (fun _ ↦ .sort .type)
    | .app M N =>
        @dite _ (∃ s, PTSHasType S Γ (.app M N) (.sort s)) (Classical.propDecidable _)
          (fun h ↦ .app (.const (.eps (Classical.choose h))) (transTerm S Γ (.app M N)))
          (fun _ ↦ .sort .type)
    | .lam A M =>
        @dite _ (∃ s, PTSHasType S Γ (.lam A M) (.sort s)) (Classical.propDecidable _)
          (fun h ↦ .app (.const (.eps (Classical.choose h))) (transTerm S Γ (.lam A M)))
          (fun _ ↦ .sort .type)
  termination_by A => (sizeOf A, 1)
end

/-- Forward translation `‖Γ‖` of a `λS` context into `λΠ/S` (`main.tex:635-641`). -/
noncomputable def transCtx {Srt : Type u} (S : PTSSpec Srt) :
    PTSCtx Srt → LPiCtx (EmbConst S)
  | [] => []
  | A :: Γ => transType S Γ A :: transCtx S Γ

section ForwardEquations

variable {Srt : Type u} {S : PTSSpec Srt}

theorem transTerm_sort (hfunc : S.IsFunctional) (Γ : PTSCtx Srt)
    {s₁ s₂ : Srt} (hax : S.ax s₁ s₂) :
    transTerm S Γ (.sort s₁) = .const (.sdot s₁ s₂ hax) := by
  have hex : ∃ s₂', S.ax s₁ s₂' := ⟨s₂, hax⟩
  rw [transTerm, dite_eq_left hex]
  have heq : Classical.choose hex = s₂ := hfunc.ax_unique (Classical.choose_spec hex) hax
  cases heq
  rfl

@[simp] theorem transTerm_var (Γ : PTSCtx Srt) (i : ℕ) :
    transTerm S Γ (.var i) = .var i := by
  rw [transTerm]

@[simp] theorem transTerm_app (Γ : PTSCtx Srt) (M N : PTSTerm Srt) :
    transTerm S Γ (.app M N) = .app (transTerm S Γ M) (transTerm S Γ N) := by
  rw [transTerm]

@[simp] theorem transTerm_lam (Γ : PTSCtx Srt) (A M : PTSTerm Srt) :
    transTerm S Γ (.lam A M) = .lam (transType S Γ A) (transTerm S (A :: Γ) M) := by
  rw [transTerm]

private theorem pidot_eq {Srt : Type u} {S : PTSSpec Srt} {a₁ a₂ a₃ b₁ b₂ b₃ : Srt}
    {h₁ : S.rule a₁ a₂ a₃} {h₂ : S.rule b₁ b₂ b₃}
    (e₁ : a₁ = b₁) (e₂ : a₂ = b₂) (e₃ : a₃ = b₃) :
    (EmbConst.pidot a₁ a₂ a₃ h₁ : EmbConst S) = .pidot b₁ b₂ b₃ h₂ := by
  subst e₁; subst e₂; subst e₃; rfl

theorem transTerm_pi (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A B : PTSTerm Srt}
    {s₁ s₂ s₃ : Srt} (hA : PTSHasType S Γ A (.sort s₁))
    (hB : PTSHasType S (A :: Γ) B (.sort s₂)) (hr : S.rule s₁ s₂ s₃) :
    transTerm S Γ (.pi A B) =
      .app (.app (.const (.pidot s₁ s₂ s₃ hr)) (transTerm S Γ A))
        (.lam (transType S Γ A) (transTerm S (A :: Γ) B)) := by
  have hex : ∃ s₁' s₂' s₃', PTSHasType S Γ A (.sort s₁') ∧
      PTSHasType S (A :: Γ) B (.sort s₂') ∧ S.rule s₁' s₂' s₃' :=
    ⟨s₁, s₂, s₃, hA, hB, hr⟩
  rw [transTerm, dite_eq_left hex]
  dsimp only
  have hp := (pickPiSorts S Γ A B hex).2
  have hs₁ : (pickPiSorts S Γ A B hex).1.1 = s₁ :=
    pts_betaConv_sort_inj (pts_uniqueness_of_types hfunc hp.1 hA)
  have hs₂ : (pickPiSorts S Γ A B hex).1.2.1 = s₂ :=
    pts_betaConv_sort_inj (pts_uniqueness_of_types hfunc hp.2.1 hB)
  have hs₃ : (pickPiSorts S Γ A B hex).1.2.2 = s₃ := by
    have hr' := hp.2.2
    rw [hs₁, hs₂] at hr'
    exact hfunc.rule_unique hr' hr
  rw [pidot_eq hs₁ hs₂ hs₃]

@[simp] theorem transType_sort (Γ : PTSCtx Srt) (s : Srt) :
    transType S Γ (.sort s) = .const (.u s) := by
  rw [transType]

@[simp] theorem transType_pi (Γ : PTSCtx Srt) (A B : PTSTerm Srt) :
    transType S Γ (.pi A B) = .pi (transType S Γ A) (transType S (A :: Γ) B) := by
  rw [transType]

theorem transType_var (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {i : ℕ} {s : Srt}
    (h : PTSHasType S Γ (.var i) (.sort s)) :
    transType S Γ (.var i) = .app (.const (.eps s)) (.var i) := by
  have hex : ∃ s', PTSHasType S Γ (.var i) (.sort s') := ⟨s, h⟩
  rw [transType, dite_eq_left hex]
  have hs : Classical.choose hex = s :=
    pts_betaConv_sort_inj (pts_uniqueness_of_types hfunc (Classical.choose_spec hex) h)
  rw [hs]

theorem transType_app (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {M N : PTSTerm Srt} {s : Srt}
    (h : PTSHasType S Γ (.app M N) (.sort s)) :
    transType S Γ (.app M N) = .app (.const (.eps s)) (transTerm S Γ (.app M N)) := by
  have hex : ∃ s', PTSHasType S Γ (.app M N) (.sort s') := ⟨s, h⟩
  rw [transType, dite_eq_left hex]
  have hs : Classical.choose hex = s :=
    pts_betaConv_sort_inj (pts_uniqueness_of_types hfunc (Classical.choose_spec hex) h)
  rw [hs]

theorem transType_lam (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A M : PTSTerm Srt} {s : Srt}
    (h : PTSHasType S Γ (.lam A M) (.sort s)) :
    transType S Γ (.lam A M) = .app (.const (.eps s)) (transTerm S Γ (.lam A M)) := by
  have hex : ∃ s', PTSHasType S Γ (.lam A M) (.sort s') := ⟨s, h⟩
  rw [transType, dite_eq_left hex]
  have hs : Classical.choose hex = s :=
    pts_betaConv_sort_inj (pts_uniqueness_of_types hfunc (Classical.choose_spec hex) h)
  rw [hs]

@[simp] theorem transCtx_nil : transCtx S [] = [] := by
  rw [transCtx]

@[simp] theorem transCtx_cons (A : PTSTerm Srt) (Γ : PTSCtx Srt) :
    transCtx S (A :: Γ) = transType S Γ A :: transCtx S Γ := by
  rw [transCtx]

private theorem beta_shift1_lam_var0 {Const : Type u} (A M : LPiTerm Const) :
    LPiBetaStep (.app (LPiTerm.shift 1 (.lam A M)) (.var 0)) M := by
  have h : LPiTerm.subst0 (.var 0) (LPiTerm.ren (LPiTerm.upRen (· + 1)) M) = M := by
    rw [LPiTerm.subst0_eq_subst, LPiTerm.subst_ren]
    refine (LPiTerm.subst_congr (σ₂ := .var) ?_ M).trans (LPiTerm.subst_var M)
    intro i; cases i <;> rfl
  simpa [h] using
    LPiBetaStep.beta (LPiTerm.shift 1 A) (LPiTerm.ren (LPiTerm.upRen (· + 1)) M) (.var 0)

/-- Redundancy compatibility (`main.tex:629-634`): whenever `Γ ⊢_{λS} A : s`, we have
`ε_s |A|_Γ ⟶_{β R_S}* ‖A‖_Γ`. -/
theorem eps_transTerm_red_transType (hfunc : S.IsFunctional) :
    ∀ {Γ : PTSCtx Srt} {A : PTSTerm Srt} {s : Srt},
      PTSHasType S Γ A (.sort s) →
      LPiSBetaRStar S (.app (.const (.eps s)) (transTerm S Γ A)) (transType S Γ A)
  | Γ, .sort s₁, s, h => by
    rcases pts_inv_sort h with ⟨s₂, hax, hconv⟩
    have hs : s₂ = s := pts_betaConv_sort_inj hconv
    subst hs
    rw [transTerm_sort hfunc Γ hax, transType_sort]
    have hmem : embSortRule S s₁ s₂ hax ∈ embRules S :=
      (mem_embRules_iff S _).mpr (Or.inl ⟨s₁, s₂, hax, rfl⟩)
    have hr : LPiStepR (embRules S)
        (.app (.const (.eps s₂)) (.const (.sdot s₁ s₂ hax))) (.const (.u s₁)) := by
      simpa using LPiStepR.rule hmem .var
    exact Relation.ReflTransGen.single (.of_r hr)
  | Γ, .pi B C, s, h => by
    rcases pts_inv_pi h with ⟨s₁, s₂, s₃, hB, hC, hr, hconv⟩
    have hs : s₃ = s := pts_betaConv_sort_inj hconv
    subst hs
    rw [transTerm_pi hfunc hB hC hr, transType_pi]
    have hmem : embPiRule S s₁ s₂ s₃ hr ∈ embRules S :=
      (mem_embRules_iff S _).mpr (Or.inr ⟨s₁, s₂, s₃, hr, rfl⟩)
    let σ : ℕ → LPiTerm (EmbConst S) := fun i ↦
      if i = 0 then .lam (transType S Γ B) (transTerm S (B :: Γ) C) else transTerm S Γ B
    have hstepR : LPiStepR (embRules S)
        (.app (.const (.eps s₃))
          (.app (.app (.const (.pidot s₁ s₂ s₃ hr)) (transTerm S Γ B))
            (.lam (transType S Γ B) (transTerm S (B :: Γ) C))))
        (.pi (.app (.const (.eps s₁)) (transTerm S Γ B))
          (.app (.const (.eps s₂))
            (.app (LPiTerm.shift 1 (.lam (transType S Γ B) (transTerm S (B :: Γ) C)))
              (.var 0)))) := by
      simpa [σ] using LPiStepR.rule hmem σ
    have hstepB : LPiBetaStep
        (.pi (.app (.const (.eps s₁)) (transTerm S Γ B))
          (.app (.const (.eps s₂))
            (.app (LPiTerm.shift 1 (.lam (transType S Γ B) (transTerm S (B :: Γ) C)))
              (.var 0))))
        (.pi (.app (.const (.eps s₁)) (transTerm S Γ B))
          (.app (.const (.eps s₂)) (transTerm S (B :: Γ) C))) :=
      .piR (.appR (beta_shift1_lam_var0 (transType S Γ B) (transTerm S (B :: Γ) C)))
    have ihB := eps_transTerm_red_transType hfunc hB
    have ihC := eps_transTerm_red_transType hfunc hC
    exact ((Relation.ReflTransGen.single (.of_r hstepR)).tail (.of_beta hstepB)).trans
      (LPiBetaRStar.pi ihB ihC)
  | Γ, .var i, s, h => by
    rw [transType_var hfunc h, transTerm_var]
  | Γ, .app M N, s, h => by
    rw [transType_app hfunc h]
  | Γ, .lam A M, s, h => by
    rw [transType_lam hfunc h]

/-! ### Stability Under Renaming, Context Conversion, Substitution, and β-Conversion -/

private theorem exists_sort_of_isGammaType_ne_sort {Γ : PTSCtx Srt} {A : PTSTerm Srt}
    (hA : PTSIsGammaType S Γ A) (hne : ∀ s, A ≠ .sort s) :
    ∃ s, PTSHasType S Γ A (.sort s) := by
  rcases ptsIsGammaType_iff.mp hA with ⟨_, h | ⟨s, rfl⟩⟩
  · exact h
  · exact absurd rfl (hne s)

private theorem transType_nonSort_nonPi (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {A : PTSTerm Srt} {s : Srt} (hA : PTSHasType S Γ A (.sort s))
    (hns : ∀ s', A ≠ .sort s') (hnp : ∀ U V, A ≠ .pi U V) :
    transType S Γ A = .app (.const (.eps s)) (transTerm S Γ A) := by
  cases A with
  | sort s' => exact absurd rfl (hns s')
  | pi U V => exact absurd rfl (hnp U V)
  | var i => rw [transType_var hfunc hA, transTerm_var]
  | app M N => rw [transType_app hfunc hA]
  | lam U V => rw [transType_lam hfunc hA]

private theorem trans_ren_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ Δ : PTSCtx Srt} {ρ : ℕ → ℕ},
      PTSWF S Δ → PTSRenTyped Γ Δ ρ →
      (∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        transTerm S Δ (PTSTerm.ren ρ M) = LPiTerm.ren ρ (transTerm S Γ M)) ∧
      (∀ (A : PTSTerm Srt), sizeOf A ≤ n → PTSIsGammaType S Γ A →
        transType S Δ (PTSTerm.ren ρ A) = LPiTerm.ren ρ (transType S Γ A))
  | n, Γ, Δ, ρ, hwfΔ, hρ => by
    have hupRen : PTSTerm.upRen ρ = LPiTerm.upRen ρ :=
      funext fun i ↦ by cases i <;> rfl
    have hterm : ∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        transTerm S Δ (PTSTerm.ren ρ M) = LPiTerm.ren ρ (transTerm S Γ M) := by
      intro M A hsz hM
      cases M with
      | sort s₁ =>
        rcases pts_inv_sort hM with ⟨s₂, hax, _⟩
        rw [PTSTerm.ren_sort, transTerm_sort hfunc Δ hax, transTerm_sort hfunc Γ hax,
          LPiTerm.ren_const]
      | var i => simp
      | app M₁ M₂ =>
        rcases pts_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih := (trans_ren_aux hfunc k hwfΔ hρ).1
          rw [PTSTerm.ren_app, transTerm_app, transTerm_app, LPiTerm.ren_app]
          have h1 : sizeOf M₁ ≤ k := by simp at hsz; omega
          have h2 : sizeOf M₂ ≤ k := by simp at hsz; omega
          rw [ih _ _ h1 hM₁, ih _ _ h2 hM₂]
      | lam U V =>
        rcases pts_inv_lam hM with ⟨_, _, hV, hPi, _⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, _, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_typing_ren hU hwfΔ hρ
          have hwf' : PTSWF S (PTSTerm.ren ρ U :: Δ) := .decl hU'
          have ihU := (trans_ren_aux hfunc k hwfΔ hρ).2
          have ihV := (trans_ren_aux hfunc k hwf' (ptsRenTyped_up hρ)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [PTSTerm.ren_lam, transTerm_lam, transTerm_lam, LPiTerm.ren_lam]
          rw [ihU _ h1 (.of_hasType hU), ihV _ _ h2 hV, hupRen]
      | pi U V =>
        rcases pts_inv_pi hM with ⟨s₁, s₂, s₃, hU, hV, hr, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_typing_ren hU hwfΔ hρ
          have hwf' : PTSWF S (PTSTerm.ren ρ U :: Δ) := .decl hU'
          have hV' := pts_typing_ren hV hwf' (ptsRenTyped_up hρ)
          have ih1 := (trans_ren_aux hfunc k hwfΔ hρ).1
          have ih2 := (trans_ren_aux hfunc k hwfΔ hρ).2
          have ihV := (trans_ren_aux hfunc k hwf' (ptsRenTyped_up hρ)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [PTSTerm.ren_pi, transTerm_pi hfunc hU' hV' hr, transTerm_pi hfunc hU hV hr]
          simp only [LPiTerm.ren_app, LPiTerm.ren_const, LPiTerm.ren_lam]
          rw [ih1 _ _ h1 hU, ih2 _ h1 (.of_hasType hU), ihV _ _ h2 hV, hupRen]
    constructor
    · exact hterm
    · intro A hsz hA
      cases A with
      | sort _ => simp
      | pi U V =>
        rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨_, hPi⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, hV, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_typing_ren hU hwfΔ hρ
          have hwf' : PTSWF S (PTSTerm.ren ρ U :: Δ) := .decl hU'
          have ihU := (trans_ren_aux hfunc k hwfΔ hρ).2
          have ihV := (trans_ren_aux hfunc k hwf' (ptsRenTyped_up hρ)).2
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [PTSTerm.ren_pi, transType_pi, transType_pi, LPiTerm.ren_pi]
          rw [ihU _ h1 (.of_hasType hU), ihV _ h2 (.of_hasType hV), hupRen]
      | var i =>
        rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨s, hs⟩
        have hs' := pts_typing_ren hs hwfΔ hρ
        rw [PTSTerm.ren_var, PTSTerm.ren_sort] at hs'
        rw [PTSTerm.ren_var, transType_var hfunc hs', transType_var hfunc hs]; rfl
      | app M N =>
        rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨s, hs⟩
        have hs' := pts_typing_ren hs hwfΔ hρ
        rw [PTSTerm.ren_sort] at hs'
        rw [transType_nonSort_nonPi hfunc hs' (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h),
          transType_app hfunc hs, LPiTerm.ren_app, LPiTerm.ren_const, hterm _ _ hsz hs]
      | lam U V =>
        rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨s, hs⟩
        have hs' := pts_typing_ren hs hwfΔ hρ
        rw [PTSTerm.ren_sort] at hs'
        rw [transType_nonSort_nonPi hfunc hs' (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h),
          transType_lam hfunc hs, LPiTerm.ren_app, LPiTerm.ren_const, hterm _ _ hsz hs]

theorem transTerm_ren (hfunc : S.IsFunctional) {Γ Δ : PTSCtx Srt} {M A : PTSTerm Srt}
    {ρ : ℕ → ℕ} (hM : PTSHasType S Γ M A) (hwfΔ : PTSWF S Δ) (hρ : PTSRenTyped Γ Δ ρ) :
    transTerm S Δ (PTSTerm.ren ρ M) = LPiTerm.ren ρ (transTerm S Γ M) :=
  (trans_ren_aux hfunc (sizeOf M) hwfΔ hρ).1 M A (le_refl _) hM

theorem transType_ren (hfunc : S.IsFunctional) {Γ Δ : PTSCtx Srt} {A : PTSTerm Srt}
    {ρ : ℕ → ℕ} (hA : PTSIsGammaType S Γ A) (hwfΔ : PTSWF S Δ) (hρ : PTSRenTyped Γ Δ ρ) :
    transType S Δ (PTSTerm.ren ρ A) = LPiTerm.ren ρ (transType S Γ A) :=
  (trans_ren_aux hfunc (sizeOf A) hwfΔ hρ).2 A (le_refl _) hA

theorem transTerm_shift1 (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {M A B : PTSTerm Srt}
    (hM : PTSHasType S Γ M A) (hwf : PTSWF S (B :: Γ)) :
    transTerm S (B :: Γ) (PTSTerm.shift 1 M) = LPiTerm.shift 1 (transTerm S Γ M) :=
  transTerm_ren hfunc hM hwf (ptsRenTyped_shift1 Γ B)

theorem transType_shift1 (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A B : PTSTerm Srt}
    (hA : PTSIsGammaType S Γ A) (hwf : PTSWF S (B :: Γ)) :
    transType S (B :: Γ) (PTSTerm.shift 1 A) = LPiTerm.shift 1 (transType S Γ A) :=
  transType_ren hfunc hA hwf (ptsRenTyped_shift1 Γ B)

private theorem trans_ctx_conv_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ Δ : PTSCtx Srt}, PTSWF S Δ → PTSCtxConv Γ Δ →
      (∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        transTerm S Δ M = transTerm S Γ M) ∧
      (∀ (A : PTSTerm Srt), sizeOf A ≤ n → PTSIsGammaType S Γ A →
        transType S Δ A = transType S Γ A)
  | n, Γ, Δ, hwfΔ, hcc => by
    have hterm : ∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        transTerm S Δ M = transTerm S Γ M := by
      intro M A hsz hM
      cases M with
      | sort s₁ =>
        rcases pts_inv_sort hM with ⟨s₂, hax, _⟩
        rw [transTerm_sort hfunc Δ hax, transTerm_sort hfunc Γ hax]
      | var _ => simp
      | app M₁ M₂ =>
        rcases pts_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih := (trans_ctx_conv_aux hfunc k hwfΔ hcc).1
          simp only [transTerm_app]
          have h1 : sizeOf M₁ ≤ k := by simp at hsz; omega
          have h2 : sizeOf M₂ ≤ k := by simp at hsz; omega
          rw [ih _ _ h1 hM₁, ih _ _ h2 hM₂]
      | lam U V =>
        rcases pts_inv_lam hM with ⟨_, _, hV, hPi, _⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, _, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_typing_ctx_conv hU hwfΔ hcc
          have hwf' : PTSWF S (U :: Δ) := .decl hU'
          have ihU := (trans_ctx_conv_aux hfunc k hwfΔ hcc).2
          have ihV := (trans_ctx_conv_aux hfunc k hwf' (.cons (.refl _) hcc)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          simp only [transTerm_lam]
          rw [ihU _ h1 (.of_hasType hU), ihV _ _ h2 hV]
      | pi U V =>
        rcases pts_inv_pi hM with ⟨s₁, s₂, s₃, hU, hV, hr, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_typing_ctx_conv hU hwfΔ hcc
          have hwf' : PTSWF S (U :: Δ) := .decl hU'
          have hV' := pts_typing_ctx_conv hV hwf' (.cons (.refl _) hcc)
          have ih1 := (trans_ctx_conv_aux hfunc k hwfΔ hcc).1
          have ih2 := (trans_ctx_conv_aux hfunc k hwfΔ hcc).2
          have ihV := (trans_ctx_conv_aux hfunc k hwf' (.cons (.refl _) hcc)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transTerm_pi hfunc hU' hV' hr, transTerm_pi hfunc hU hV hr]
          rw [ih1 _ _ h1 hU, ih2 _ h1 (.of_hasType hU), ihV _ _ h2 hV]
    refine ⟨hterm, fun A hsz hA ↦ ?_⟩
    cases A with
    | sort _ => simp
    | pi U V =>
      rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨_, hPi⟩
      rcases pts_inv_pi hPi with ⟨_, _, _, hU, hV, _, _⟩
      cases n with
      | zero => simp at hsz
      | succ k =>
        have hU' := pts_typing_ctx_conv hU hwfΔ hcc
        have hwf' : PTSWF S (U :: Δ) := .decl hU'
        have ihU := (trans_ctx_conv_aux hfunc k hwfΔ hcc).2
        have ihV := (trans_ctx_conv_aux hfunc k hwf' (.cons (.refl _) hcc)).2
        have h1 : sizeOf U ≤ k := by simp at hsz; omega
        have h2 : sizeOf V ≤ k := by simp at hsz; omega
        simp only [transType_pi]
        rw [ihU _ h1 (.of_hasType hU), ihV _ h2 (.of_hasType hV)]
    | var _ | app _ _ | lam _ _ =>
      rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨s, hs⟩
      have hs' := pts_typing_ctx_conv hs hwfΔ hcc
      rw [transType_nonSort_nonPi hfunc hs' (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h),
        transType_nonSort_nonPi hfunc hs (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h),
        hterm _ _ hsz hs]

theorem transTerm_ctx_conv (hfunc : S.IsFunctional) {Γ Δ : PTSCtx Srt} {M A : PTSTerm Srt}
    (hM : PTSHasType S Γ M A) (hwfΔ : PTSWF S Δ) (hcc : PTSCtxConv Γ Δ) :
    transTerm S Δ M = transTerm S Γ M :=
  (trans_ctx_conv_aux hfunc (sizeOf M) hwfΔ hcc).1 M A (le_refl _) hM

theorem transType_ctx_conv (hfunc : S.IsFunctional) {Γ Δ : PTSCtx Srt} {A : PTSTerm Srt}
    (hA : PTSIsGammaType S Γ A) (hwfΔ : PTSWF S Δ) (hcc : PTSCtxConv Γ Δ) :
    transType S Δ A = transType S Γ A :=
  (trans_ctx_conv_aux hfunc (sizeOf A) hwfΔ hcc).2 A (le_refl _) hA

/-- One-way substitution reduction: `σ(|M|_Γ) ⟶_{β R_S}* |σ(M)|_Δ` and
`σ(‖A‖_Γ) ⟶_{β R_S}* ‖σ(A)‖_Δ`. -/
private theorem trans_subst_red_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ Δ : PTSCtx Srt} {σ : ℕ → PTSTerm Srt} {τ : ℕ → LPiTerm (EmbConst S)},
      PTSWF S Δ → PTSSubstTyped S Γ Δ σ →
      (∀ i T, ptsCtxLookup Γ i T → τ i = transTerm S Δ (σ i)) →
      (∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        LPiSBetaRStar S (LPiTerm.subst τ (transTerm S Γ M))
          (transTerm S Δ (PTSTerm.subst σ M))) ∧
      (∀ (A : PTSTerm Srt), sizeOf A ≤ n → PTSIsGammaType S Γ A →
        LPiSBetaRStar S (LPiTerm.subst τ (transType S Γ A))
          (transType S Δ (PTSTerm.subst σ A)))
  | n, Γ, Δ, σ, τ, hwfΔ, hσ, hτ => by
    have hup : ∀ {U : PTSTerm Srt} (hwf' : PTSWF S (PTSTerm.subst σ U :: Δ)),
        ∀ i T, ptsCtxLookup (U :: Γ) i T →
          LPiTerm.upSubst τ i = transTerm S (PTSTerm.subst σ U :: Δ) (PTSTerm.upSubst σ i) := by
      intro U hwf' i T hlook
      cases i with
      | zero => simp
      | succ j =>
        rw [ptsCtxLookup_cons_succ_iff] at hlook
        rcases hlook with ⟨C, hC, _⟩
        have hσj := ptsSubstTyped_iff.mp hσ j C hC
        simp only [LPiTerm.upSubst_succ, PTSTerm.upSubst_succ]
        rw [hτ j C hC, transTerm_shift1 hfunc hσj hwf']
    have hterm : ∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        LPiSBetaRStar S (LPiTerm.subst τ (transTerm S Γ M))
          (transTerm S Δ (PTSTerm.subst σ M)) := by
      intro M A hsz hM
      cases M with
      | sort s₁ =>
        rcases pts_inv_sort hM with ⟨s₂, hax, _⟩
        rw [PTSTerm.subst_sort, transTerm_sort hfunc Δ hax, transTerm_sort hfunc Γ hax,
          LPiTerm.subst_const]
      | var i =>
        rcases pts_inv_var hM with ⟨T, hlook, _⟩
        rw [PTSTerm.subst_var_idx, transTerm_var, LPiTerm.subst_var_idx, hτ i T hlook]
      | app M₁ M₂ =>
        rcases pts_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih := (trans_subst_red_aux hfunc k hwfΔ hσ hτ).1
          rw [PTSTerm.subst_app, transTerm_app, transTerm_app, LPiTerm.subst_app]
          have h1 : sizeOf M₁ ≤ k := by simp at hsz; omega
          have h2 : sizeOf M₂ ≤ k := by simp at hsz; omega
          exact (ih _ _ h1 hM₁).app (ih _ _ h2 hM₂)
      | lam U V =>
        rcases pts_inv_lam hM with ⟨_, _, hV, hPi, _⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, _, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_typing_subst hU hwfΔ hσ
          have hwf' : PTSWF S (PTSTerm.subst σ U :: Δ) := .decl hU'
          have ihU := (trans_subst_red_aux hfunc k hwfΔ hσ hτ).2
          have ihV := (trans_subst_red_aux hfunc k hwf' (ptsSubstTyped_up hσ hwf') (hup hwf')).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [PTSTerm.subst_lam, transTerm_lam, transTerm_lam, LPiTerm.subst_lam]
          exact (ihU _ h1 (.of_hasType hU)).lam (ihV _ _ h2 hV)
      | pi U V =>
        rcases pts_inv_pi hM with ⟨s₁, s₂, s₃, hU, hV, hr, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_typing_subst hU hwfΔ hσ
          have hwf' : PTSWF S (PTSTerm.subst σ U :: Δ) := .decl hU'
          have hV' := pts_typing_subst hV hwf' (ptsSubstTyped_up hσ hwf')
          have ih1 := (trans_subst_red_aux hfunc k hwfΔ hσ hτ).1
          have ih2 := (trans_subst_red_aux hfunc k hwfΔ hσ hτ).2
          have ihV := (trans_subst_red_aux hfunc k hwf' (ptsSubstTyped_up hσ hwf') (hup hwf')).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [PTSTerm.subst_pi, transTerm_pi hfunc hU' hV' hr, transTerm_pi hfunc hU hV hr]
          simp only [LPiTerm.subst_app, LPiTerm.subst_const, LPiTerm.subst_lam]
          exact (LPiBetaRStar.app .refl (ih1 _ _ h1 hU)).app
            ((ih2 _ h1 (.of_hasType hU)).lam (ihV _ _ h2 hV))
    refine ⟨hterm, fun A hsz hA ↦ ?_⟩
    cases A with
    | sort _ =>
      rw [PTSTerm.subst_sort, transType_sort, transType_sort, LPiTerm.subst_const]
    | pi U V =>
      rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨_, hPi⟩
      rcases pts_inv_pi hPi with ⟨_, _, _, hU, hV, _, _⟩
      cases n with
      | zero => simp at hsz
      | succ k =>
        have hU' := pts_typing_subst hU hwfΔ hσ
        have hwf' : PTSWF S (PTSTerm.subst σ U :: Δ) := .decl hU'
        have ihU := (trans_subst_red_aux hfunc k hwfΔ hσ hτ).2
        have ihV := (trans_subst_red_aux hfunc k hwf' (ptsSubstTyped_up hσ hwf') (hup hwf')).2
        have h1 : sizeOf U ≤ k := by simp at hsz; omega
        have h2 : sizeOf V ≤ k := by simp at hsz; omega
        rw [PTSTerm.subst_pi, transType_pi, transType_pi, LPiTerm.subst_pi]
        exact (ihU _ h1 (.of_hasType hU)).pi (ihV _ h2 (.of_hasType hV))
    | var _ | app _ _ | lam _ _ =>
      rcases exists_sort_of_isGammaType_ne_sort hA (fun _ h ↦ by cases h) with ⟨s, hs⟩
      have hs' := pts_typing_subst hs hwfΔ hσ
      rw [transType_nonSort_nonPi hfunc hs (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h),
        LPiTerm.subst_app, LPiTerm.subst_const]
      exact (LPiBetaRStar.app .refl (hterm _ _ hsz hs)).trans
        (eps_transTerm_red_transType hfunc hs')

theorem transTerm_subst0_red (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {A M B N : PTSTerm Srt} (hM : PTSHasType S (A :: Γ) M B) (hN : PTSHasType S Γ N A) :
    LPiSBetaRStar S (LPiTerm.subst0 (transTerm S Γ N) (transTerm S (A :: Γ) M))
      (transTerm S Γ (PTSTerm.subst0 N M)) := by
  have hwfΓ := pts_wf_of_hasType hN
  refine (trans_subst_red_aux hfunc (sizeOf M) hwfΓ (ptsSubstTyped_cons0 hN) ?_).1
    M B (le_refl _) hM
  intro i _ _
  cases i <;> simp

theorem transType_subst0_red (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {A B N : PTSTerm Srt} (hB : PTSIsGammaType S (A :: Γ) B) (hN : PTSHasType S Γ N A) :
    LPiSBetaRStar S (LPiTerm.subst0 (transTerm S Γ N) (transType S (A :: Γ) B))
      (transType S Γ (PTSTerm.subst0 N B)) := by
  have hwfΓ := pts_wf_of_hasType hN
  refine (trans_subst_red_aux hfunc (sizeOf B) hwfΓ (ptsSubstTyped_cons0 hN) ?_).2
    B (le_refl _) hB
  intro i _ _
  cases i <;> simp

private theorem trans_betaStep_conv_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ : PTSCtx Srt},
      (∀ (M M' A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A → PTSBetaStep M M' →
        LPiSBetaRConv S (transTerm S Γ M) (transTerm S Γ M')) ∧
      (∀ (A A' : PTSTerm Srt), sizeOf A ≤ n → PTSIsGammaType S Γ A → PTSBetaStep A A' →
        LPiSBetaRConv S (transType S Γ A) (transType S Γ A'))
  | n, Γ => by
    have hterm : ∀ (M M' A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        PTSBetaStep M M' → LPiSBetaRConv S (transTerm S Γ M) (transTerm S Γ M') := by
      intro M M' A hsz hM hstep
      cases hstep with
      | beta U V W =>
        rcases pts_inv_app hM with ⟨_, _, hLam, hW, _⟩
        rcases pts_inv_lam hLam with ⟨_, _, hV, hPi, hconvPi⟩
        rcases pts_product_compatibility hconvPi with ⟨hUconv, _⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, _, _, _⟩
        have hW' : PTSHasType S Γ W U := .conv hW hU (.symm _ _ hUconv)
        simp only [transTerm_app, transTerm_lam]
        have hbeta : LPiSBetaRConv S
            (.app (.lam (transType S Γ U) (transTerm S (U :: Γ) V)) (transTerm S Γ W))
            (LPiTerm.subst0 (transTerm S Γ W) (transTerm S (U :: Γ) V)) :=
          .rel _ _ (.of_beta (.beta _ _ _))
        exact .trans _ _ _ hbeta (LPiBetaRConv.of_star (transTerm_subst0_red hfunc hV hW'))
      | @appL M₁ M₁' N hst =>
        rcases pts_inv_app hM with ⟨_, _, hM₁, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih := (trans_betaStep_conv_aux hfunc k (Γ := Γ)).1
          have h1 : sizeOf M₁ ≤ k := by simp at hsz; omega
          simp only [transTerm_app]
          exact (ih _ _ _ h1 hM₁ hst).app (.refl _)
      | @appR M₁ N N' hst =>
        rcases pts_inv_app hM with ⟨_, _, _, hN, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih := (trans_betaStep_conv_aux hfunc k (Γ := Γ)).1
          have h2 : sizeOf N ≤ k := by simp at hsz; omega
          simp only [transTerm_app]
          exact LPiBetaRConv.app (.refl _) (ih _ _ _ h2 hN hst)
      | @lamL U U' V hst =>
        rcases pts_inv_lam hM with ⟨_, _, hV, hPi, _⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, _, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_subject_reduction_step hU hst
          have hwf' : PTSWF S (U' :: Γ) := .decl hU'
          have hcc : PTSCtxConv (U :: Γ) (U' :: Γ) := .cons (.rel _ _ hst) (ptsCtxConv_refl Γ)
          have ihU := (trans_betaStep_conv_aux hfunc k (Γ := Γ)).2
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          simp only [transTerm_lam]
          rw [transTerm_ctx_conv hfunc hV hwf' hcc]
          exact (ihU _ _ h1 (.of_hasType hU) hst).lam (.refl _)
      | @lamR U V V' hst =>
        rcases pts_inv_lam hM with ⟨_, _, hV, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ihV := (trans_betaStep_conv_aux hfunc k (Γ := U :: Γ)).1
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          simp only [transTerm_lam]
          exact LPiBetaRConv.lam (.refl _) (ihV _ _ _ h2 hV hst)
      | @piL U U' V hst =>
        rcases pts_inv_pi hM with ⟨s₁, s₂, s₃, hU, hV, hr, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hU' := pts_subject_reduction_step hU hst
          have hwf' : PTSWF S (U' :: Γ) := .decl hU'
          have hcc : PTSCtxConv (U :: Γ) (U' :: Γ) := .cons (.rel _ _ hst) (ptsCtxConv_refl Γ)
          have hV' := pts_typing_ctx_conv hV hwf' hcc
          have ih1 := (trans_betaStep_conv_aux hfunc k (Γ := Γ)).1
          have ih2 := (trans_betaStep_conv_aux hfunc k (Γ := Γ)).2
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          rw [transTerm_pi hfunc hU hV hr, transTerm_pi hfunc hU' hV' hr]
          rw [transTerm_ctx_conv hfunc hV hwf' hcc]
          exact LPiBetaRConv.app (LPiBetaRConv.app (.refl _) (ih1 _ _ _ h1 hU hst))
            ((ih2 _ _ h1 (.of_hasType hU) hst).lam (.refl _))
      | @piR U V V' hst =>
        rcases pts_inv_pi hM with ⟨s₁, s₂, s₃, hU, hV, hr, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have hV' := pts_subject_reduction_step hV hst
          have ihV := (trans_betaStep_conv_aux hfunc k (Γ := U :: Γ)).1
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transTerm_pi hfunc hU hV hr, transTerm_pi hfunc hU hV' hr]
          exact LPiBetaRConv.app (.refl _) (LPiBetaRConv.lam (.refl _) (ihV _ _ _ h2 hV hst))
    refine ⟨hterm, ?_⟩
    intro A A' hsz hA hstep
    rw [ptsIsGammaType_iff] at hA
    cases A with
    | sort _ => cases hstep
    | pi U V =>
      rcases hA with ⟨_, ⟨_, hPi⟩ | ⟨_, hC⟩⟩
      · rcases pts_inv_pi hPi with ⟨_, _, _, hU, hV, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          cases hstep with
          | @piL _ U' _ hst =>
            have hU' := pts_subject_reduction_step hU hst
            have hwf' : PTSWF S (U' :: Γ) := .decl hU'
            have hcc : PTSCtxConv (U :: Γ) (U' :: Γ) := .cons (.rel _ _ hst) (ptsCtxConv_refl Γ)
            have ihU := (trans_betaStep_conv_aux hfunc k (Γ := Γ)).2
            have h1 : sizeOf U ≤ k := by simp at hsz; omega
            simp only [transType_pi]
            rw [transType_ctx_conv hfunc (.of_hasType hV) hwf' hcc]
            exact (ihU _ _ h1 (.of_hasType hU) hst).pi (.refl _)
          | @piR _ _ V' hst =>
            have ihV := (trans_betaStep_conv_aux hfunc k (Γ := U :: Γ)).2
            have h2 : sizeOf V ≤ k := by simp at hsz; omega
            simp only [transType_pi]
            exact LPiBetaRConv.pi (.refl _) (ihV _ _ h2 (.of_hasType hV) hst)
      · cases hC
    | var _ => cases hstep
    | app M N =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · have hs' := pts_subject_reduction_step hs hstep
        rw [transType_app hfunc hs]
        have hstep1 := LPiBetaRConv.of_star (eps_transTerm_red_transType hfunc hs')
        exact .trans _ _ _ (LPiBetaRConv.app (.refl _) (hterm _ _ _ hsz hs hstep)) hstep1
      · cases hC
    | lam U V =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · have hs' := pts_subject_reduction_step hs hstep
        rw [transType_lam hfunc hs]
        have hstep1 := LPiBetaRConv.of_star (eps_transTerm_red_transType hfunc hs')
        exact .trans _ _ _ (LPiBetaRConv.app (.refl _) (hterm _ _ _ hsz hs hstep)) hstep1
      · cases hC

theorem transType_betaStar_conv (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {A B : PTSTerm Srt} (hA : PTSIsGammaType S Γ A) (hred : PTSBetaStar A B) :
    LPiSBetaRConv S (transType S Γ A) (transType S Γ B) := by
  induction hred with
  | refl => exact .refl _
  | @tail C D hAC hCD ih =>
    have hC : PTSIsGammaType S Γ C := by
      rcases ptsIsGammaType_iff.mp hA with ⟨hwf, ⟨s, hs⟩ | ⟨s, rfl⟩⟩
      · exact .of_hasType (pts_subject_reduction hs hAC)
      · rw [pts_betaStar_sort_inv hAC]
        exact .of_sort hwf s
    exact .trans _ _ _ ih
      ((trans_betaStep_conv_aux hfunc (sizeOf C) (Γ := Γ)).2 C D (le_refl _) hC hCD)

theorem transType_betaConv_conv (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {A B : PTSTerm Srt} (hA : PTSIsGammaType S Γ A) (hB : PTSIsGammaType S Γ B)
    (hconv : PTSBetaConv A B) :
    LPiSBetaRConv S (transType S Γ A) (transType S Γ B) := by
  rcases pts_beta_churchRosser hconv with ⟨C, hAC, hBC⟩
  exact .trans _ _ _ (transType_betaStar_conv hfunc hA hAC)
    (.symm _ _ (transType_betaStar_conv hfunc hB hBC))

/-! ### Completeness Theorem (`thm:completeness`, `main.tex:666-669`) -/

private theorem transCtx_lookup (hfunc : S.IsFunctional) :
    ∀ {Γ : PTSCtx Srt} {i : ℕ} {A : PTSTerm Srt},
      PTSWF S Γ → ptsCtxLookup Γ i A →
      lpiCtxLookup (transCtx S Γ) i (transType S Γ A)
  | [], _, _, _, hlook => by simp at hlook
  | B :: Γ₀, i, A, hwf, hlook => by
    cases hwf with
    | @decl _ _ s hB =>
      cases i with
      | zero =>
        rw [ptsCtxLookup_cons_zero_iff] at hlook
        subst hlook
        rw [transCtx_cons, lpiCtxLookup_cons_zero_iff]
        exact transType_shift1 hfunc (.of_hasType hB) (.decl hB)
      | succ n =>
        rw [ptsCtxLookup_cons_succ_iff] at hlook
        rcases hlook with ⟨C, hC, rfl⟩
        have hwf₀ := pts_wf_of_hasType hB
        have hih := transCtx_lookup hfunc hwf₀ hC
        rcases pts_wf_lookup_sort hwf₀ hC with ⟨sC, hCsC⟩
        rw [transCtx_cons, lpiCtxLookup_cons_succ_iff]
        refine ⟨transType S Γ₀ C, hih, ?_⟩
        exact transType_shift1 hfunc (.of_hasType hCsC) (.decl hB)

private theorem completeness_decl (hfunc : S.IsFunctional)
    {Γ : PTSCtx Srt} {A : PTSTerm Srt} {s : Srt}
    (hA : PTSHasType S Γ A (.sort s))
    (ihA : LPiSHasType S (transCtx S Γ) (transTerm S Γ A) (transType S Γ (.sort s))) :
    LPiSWF S (transCtx S (A :: Γ)) := by
  rw [transType_sort] at ihA
  exact .decl (lpis_subject_reduction (lpis_app_eps ihA) (eps_transTerm_red_transType hfunc hA))

private theorem completeness_pi_step (hfunc : S.IsFunctional)
    {Γ : PTSCtx Srt} {A B : PTSTerm Srt} {s₁ s₂ s₃ : Srt}
    (hA : PTSHasType S Γ A (.sort s₁)) (hB : PTSHasType S (A :: Γ) B (.sort s₂))
    (hr : S.rule s₁ s₂ s₃)
    (ihA : LPiSHasType S (transCtx S Γ) (transTerm S Γ A) (transType S Γ (.sort s₁)))
    (ihB : LPiSHasType S (transCtx S (A :: Γ)) (transTerm S (A :: Γ) B)
      (transType S (A :: Γ) (.sort s₂))) :
    LPiSHasType S (transCtx S Γ) (transTerm S Γ (.pi A B)) (transType S Γ (.sort s₃)) := by
  rw [transTerm_pi hfunc hA hB hr, transType_sort]
  rw [transType_sort] at ihA ihB
  have hwfΓ := lpimod_wf_of_hasType ihA
  have hepsA : LPiSHasType S (transCtx S Γ) (.app (.const (.eps s₁)) (transTerm S Γ A))
      (.sort .type) := lpis_app_eps ihA
  have hAty : LPiSHasType S (transCtx S Γ) (transType S Γ A) (.sort .type) :=
    lpis_subject_reduction hepsA (eps_transTerm_red_transType hfunc hA)
  have hwfA : LPiSWF S (transType S Γ A :: transCtx S Γ) := .decl hAty
  have hwfE : LPiSWF S (.app (.const (.eps s₁)) (transTerm S Γ A) :: transCtx S Γ) :=
    .decl hepsA
  have hu₂A : LPiSHasType S (transType S Γ A :: transCtx S Γ)
      (LPiTerm.shift 1 (.const (.u s₂))) (.sort .type) := .const (EmbConst.u s₂) hwfA
  have hPiA : LPiSHasType S (transCtx S Γ)
      (LPiTerm.arr (transType S Γ A) (.const (.u s₂))) (.sort .type) :=
    .pi hAty hu₂A (lpiRule_type .type)
  have hu₂E : LPiSHasType S (.app (.const (.eps s₁)) (transTerm S Γ A) :: transCtx S Γ)
      (LPiTerm.shift 1 (.const (.u s₂))) (.sort .type) := .const (EmbConst.u s₂) hwfE
  have hPiE : LPiSHasType S (transCtx S Γ)
      (LPiTerm.arr (.app (.const (.eps s₁)) (transTerm S Γ A)) (.const (.u s₂)))
      (.sort .type) :=
    .pi hepsA hu₂E (lpiRule_type .type)
  have ihB' : LPiSHasType S (transType S Γ A :: transCtx S Γ)
      (transTerm S (A :: Γ) B) (LPiTerm.shift 1 (.const (.u s₂))) := ihB
  have hLam : LPiSHasType S (transCtx S Γ)
      (.lam (transType S Γ A) (transTerm S (A :: Γ) B))
      (LPiTerm.arr (transType S Γ A) (.const (.u s₂))) := .lam ihB' hPiA
  have hconv : LPiSBetaRConv S
      (LPiTerm.arr (transType S Γ A) (.const (.u s₂)))
      (LPiTerm.arr (.app (.const (.eps s₁)) (transTerm S Γ A)) (.const (.u s₂))) :=
    LPiBetaRConv.pi (.symm _ _ (LPiBetaRConv.of_star (eps_transTerm_red_transType hfunc hA)))
      (.refl _)
  have hLamE := LPiModHasType.conv hLam hPiE hconv
  have hpidot : LPiSHasType S (transCtx S Γ) (.const (.pidot s₁ s₂ s₃ hr))
      (.pi (.const (.u s₁))
        (LPiTerm.arr (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)))
          (.const (.u s₃)))) := .const (.pidot s₁ s₂ s₃ hr) hwfΓ
  have hpidotA : LPiSHasType S (transCtx S Γ)
      (.app (.const (.pidot s₁ s₂ s₃ hr)) (transTerm S Γ A))
      (LPiTerm.arr
        (LPiTerm.arr (.app (.const (.eps s₁)) (transTerm S Γ A)) (.const (.u s₂)))
        (.const (.u s₃))) := by
    have h := LPiModHasType.app hpidot ihA
    simpa [LPiTerm.arr_eq_pi] using h
  have happ := LPiModHasType.app hpidotA hLamE
  simpa [LPiTerm.arr_eq_pi] using happ

private theorem completeness_app_step (hfunc : S.IsFunctional)
    {Γ : PTSCtx Srt} {M N A B : PTSTerm Srt}
    (hM : PTSHasType S Γ M (.pi A B)) (hN : PTSHasType S Γ N A)
    (ihM : LPiSHasType S (transCtx S Γ) (transTerm S Γ M) (transType S Γ (.pi A B)))
    (ihN : LPiSHasType S (transCtx S Γ) (transTerm S Γ N) (transType S Γ A)) :
    LPiSHasType S (transCtx S Γ) (transTerm S Γ (.app M N))
      (transType S Γ (PTSTerm.subst0 N B)) := by
  rw [transTerm_app]
  rw [transType_pi] at ihM
  have happ := LPiModHasType.app ihM ihN
  rcases (ptsIsGammaType_iff.mp (pts_correctness_of_types hM)).2 with ⟨_, hPi⟩ | ⟨_, hC⟩
  · rcases pts_inv_pi hPi with ⟨_, _, _, _, hB, _, _⟩
    have hgtB : PTSIsGammaType S (A :: Γ) B := .of_hasType hB
    have hred := transType_subst0_red hfunc hgtB hN
    rcases (lpimod_correctness_of_types embSig_wf ihM).2 with ⟨_, hPiTy⟩ | hEq
    · rcases lpimod_inv_pi hPiTy with ⟨_, s₂', _, _, hBty, _, _⟩
      have hBsub0 : LPiSHasType S (transCtx S Γ)
          (LPiTerm.subst0 (transTerm S Γ N) (transType S (A :: Γ) B)) (.sort s₂') :=
        lpimod_typing_subst0 embSig_closed hBty ihN
      have hBsub_ty : LPiSHasType S (transCtx S Γ)
          (transType S Γ (PTSTerm.subst0 N B)) (.sort s₂') :=
        lpis_subject_reduction hBsub0 hred
      exact .conv happ hBsub_ty (LPiBetaRConv.of_star hred)
    · cases hEq
  · cases hC

/-- Forward context translation preserves well-formedness (`WF_{λS}(Γ) → WF_{λΠ/S}(‖Γ‖)`). -/
theorem transCtx_wf (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} (h : PTSWF S Γ) :
    LPiSWF S (transCtx S Γ) :=
  @PTSWF.rec Srt S
    (fun Γ _ ↦ LPiSWF S (transCtx S Γ))
    (fun Γ M A _ ↦ LPiSHasType S (transCtx S Γ) (transTerm S Γ M) (transType S Γ A))
    .empty
    (fun hA ihA ↦ completeness_decl hfunc hA ihA)
    (fun hwf hl ihwf ↦ by
      rw [transTerm_var]; exact .var ihwf (transCtx_lookup hfunc hwf hl))
    (fun _ hax ihwf ↦ by
      rw [transTerm_sort hfunc _ hax, transType_sort]; exact .const (.sdot _ _ hax) ihwf)
    (fun hA hB hr ihA ihB ↦ completeness_pi_step hfunc hA hB hr ihA ihB)
    (fun _ hPi ihM ihPi ↦ by
      rw [transTerm_lam, transType_pi]
      rw [transType_sort] at ihPi
      have hPity : LPiSHasType S (transCtx S _) (transType S _ (.pi _ _)) (.sort .type) :=
        lpis_subject_reduction (lpis_app_eps ihPi) (eps_transTerm_red_transType hfunc hPi)
      rw [transType_pi] at hPity
      exact .lam ihM hPity)
    (fun hM hN ihM ihN ↦ completeness_app_step hfunc hM hN ihM ihN)
    (fun hM hB hconv ihM ihB ↦ by
      rw [transType_sort] at ihB
      have hBty : LPiSHasType S (transCtx S _) (transType S _ _) (.sort .type) :=
        lpis_subject_reduction (lpis_app_eps ihB) (eps_transTerm_red_transType hfunc hB)
      exact .conv ihM hBty
        (transType_betaConv_conv hfunc (pts_correctness_of_types hM) (.of_hasType hB) hconv))
    Γ h

/-- **Completeness of the embedding** (`thm:completeness`, Section 4, `main.tex:666-669`): for any
functional PTS specification `S`, context `Γ`, and terms `M, A`, if `Γ ⊢_{λS} M : A`, then
`‖Γ‖ ⊢_{λΠ/S} |M|_Γ : ‖A‖_Γ`. -/
theorem embedding_completeness (hfunc : S.IsFunctional)
    {Γ : PTSCtx Srt} {M A : PTSTerm Srt} (h : PTSHasType S Γ M A) :
    LPiSHasType S (transCtx S Γ) (transTerm S Γ M) (transType S Γ A) :=
  @PTSHasType.rec Srt S
    (fun Γ _ ↦ LPiSWF S (transCtx S Γ))
    (fun Γ M A _ ↦ LPiSHasType S (transCtx S Γ) (transTerm S Γ M) (transType S Γ A))
    .empty
    (fun hA ihA ↦ completeness_decl hfunc hA ihA)
    (fun hwf hl ihwf ↦ by
      rw [transTerm_var]; exact .var ihwf (transCtx_lookup hfunc hwf hl))
    (fun _ hax ihwf ↦ by
      rw [transTerm_sort hfunc _ hax, transType_sort]; exact .const (.sdot _ _ hax) ihwf)
    (fun hA hB hr ihA ihB ↦ completeness_pi_step hfunc hA hB hr ihA ihB)
    (fun _ hPi ihM ihPi ↦ by
      rw [transTerm_lam, transType_pi]
      rw [transType_sort] at ihPi
      have hPity : LPiSHasType S (transCtx S _) (transType S _ (.pi _ _)) (.sort .type) :=
        lpis_subject_reduction (lpis_app_eps ihPi) (eps_transTerm_red_transType hfunc hPi)
      rw [transType_pi] at hPity
      exact .lam ihM hPity)
    (fun hM hN ihM ihN ↦ completeness_app_step hfunc hM hN ihM ihN)
    (fun hM hB hconv ihM ihB ↦ by
      rw [transType_sort] at ihB
      have hBty : LPiSHasType S (transCtx S _) (transType S _ _) (.sort .type) :=
        lpis_subject_reduction (lpis_app_eps ihB) (eps_transTerm_red_transType hfunc hB)
      exact .conv ihM hBty
        (transType_betaConv_conv hfunc (pts_correctness_of_types hM) (.of_hasType hB) hconv))
    Γ M A h

/-- Forward translation of any `Γ`-type of `λS` has type `Type` in `λΠ/S`. -/
theorem transType_hasType (hfunc : S.IsFunctional)
    {Γ : PTSCtx Srt} {A : PTSTerm Srt} (hA : PTSIsGammaType S Γ A) :
    LPiSHasType S (transCtx S Γ) (transType S Γ A) (.sort .type) := by
  rcases ptsIsGammaType_iff.mp hA with ⟨hwf, ⟨s, hs⟩ | ⟨s, rfl⟩⟩
  · have htr := embedding_completeness hfunc hs
    rw [transType_sort] at htr
    exact lpis_subject_reduction (lpis_app_eps htr) (eps_transTerm_red_transType hfunc hs)
  · rw [transType_sort]
    exact .const (EmbConst.u s) (transCtx_wf hfunc hwf)

end ForwardEquations

/-! ### Examples in `λΠ/HOL` and `λΠ/C` (`main.tex:187-199`, `643-663`, `690-702`) -/

/-- The translated polymorphic identity function
`|I| = λ α : u_Type. λ x : ε_Type α. x` in `λΠ/HOL` (`main.tex:187-194`). -/
@[expose] def holPolyIdEmb : LPiTerm (EmbConst holSpec) :=
  .lam (.const (.u .type)) (.lam (.app (.const (.eps .type)) (.var 0)) (.var 0))

/-- The type `Π α : u_Type. ε_Type α → ε_Type α` in `λΠ/HOL` (`main.tex:190-194`). -/
@[expose] def holPolyIdEmbTy : LPiTerm (EmbConst holSpec) :=
  .pi (.const (.u .type))
    (LPiTerm.arr (.app (.const (.eps .type)) (.var 0)) (.app (.const (.eps .type)) (.var 0)))

/-- Example (`ex:polymorphic-identity`, `main.tex:187-194`): even though `I` is untypable in
`λHOL`, `|I|` and its type are well-typed in `λΠ/HOL`. -/
theorem holPolyIdEmb_typed :
    LPiSHasType holSpec [] holPolyIdEmb holPolyIdEmbTy ∧
    LPiSHasType holSpec [] holPolyIdEmbTy (.sort .type) := by
  have hu : LPiSHasType holSpec [] (.const (EmbConst.u ThreeSort.type)) (.sort .type) :=
    .const (EmbConst.u ThreeSort.type) .empty
  have hwf1 : LPiSWF holSpec [.const (EmbConst.u ThreeSort.type)] := .decl hu
  have hα : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.var 0) (.const (EmbConst.u ThreeSort.type)) := by
    simpa using
      LPiModHasType.var hwf1 (lpiCtxLookup_zero [] (.const (EmbConst.u ThreeSort.type)))
  have hepsα : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.app (.const (.eps .type)) (.var 0)) (.sort .type) := lpis_app_eps hα
  have hwf2 : LPiSWF holSpec
      [.app (.const (EmbConst.eps ThreeSort.type)) (.var 0),
        .const (EmbConst.u ThreeSort.type)] := .decl hepsα
  have hepsα' : LPiSHasType holSpec
      [.app (.const (EmbConst.eps ThreeSort.type)) (.var 0),
        .const (EmbConst.u ThreeSort.type)]
      (LPiTerm.shift 1 (.app (.const (.eps .type)) (.var 0))) (.sort .type) :=
    lpimod_typing_shift1 embSig_closed hepsα hwf2
  have hArr : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (LPiTerm.arr (.app (.const (.eps .type)) (.var 0)) (.app (.const (.eps .type)) (.var 0)))
      (.sort .type) := .pi hepsα hepsα' (lpiRule_type .type)
  have hPi : LPiSHasType holSpec [] holPolyIdEmbTy (.sort .type) :=
    .pi hu hArr (lpiRule_type .type)
  have hx : LPiSHasType holSpec
      [.app (.const (EmbConst.eps ThreeSort.type)) (.var 0),
        .const (EmbConst.u ThreeSort.type)]
      (.var 0) (LPiTerm.shift 1 (.app (.const (.eps .type)) (.var 0))) :=
    .var hwf2 (lpiCtxLookup_zero [.const (EmbConst.u ThreeSort.type)]
      (.app (.const (EmbConst.eps ThreeSort.type)) (.var 0)))
  exact ⟨.lam (.lam hx hArr) hPi, hPi⟩

/-- Example (`main.tex:690-702`): in `nat : u_Type`, `|I| nat` witnesses `ε_Type nat → ε_Type nat`
in `λΠ/HOL` and β-reduces to `λ x : ε_Type nat. x`. -/
theorem holPolyIdEmb_app_nat :
    LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.app holPolyIdEmb (.var 0))
      (LPiTerm.arr (.app (.const (.eps .type)) (.var 0)) (.app (.const (.eps .type)) (.var 0))) ∧
    LPiBetaStep (.app holPolyIdEmb (.var 0))
      (.lam (.app (.const (.eps .type)) (.var 0)) (.var 0)) := by
  have hu : LPiSHasType holSpec [] (.const (EmbConst.u ThreeSort.type)) (.sort .type) :=
    .const (EmbConst.u ThreeSort.type) .empty
  have hwf1 : LPiSWF holSpec [.const (EmbConst.u ThreeSort.type)] := .decl hu
  have hI : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      holPolyIdEmb holPolyIdEmbTy := by
    have h := lpimod_typing_shift1 embSig_closed holPolyIdEmb_typed.1 hwf1
    simpa [holPolyIdEmb, holPolyIdEmbTy, LPiTerm.arr_eq_pi] using h
  have hnat : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.var 0) (.const (EmbConst.u ThreeSort.type)) := by
    simpa using
      LPiModHasType.var hwf1 (lpiCtxLookup_zero [] (.const (EmbConst.u ThreeSort.type)))
  have happ := LPiModHasType.app hI hnat
  constructor
  · simpa [holPolyIdEmbTy, LPiTerm.arr_eq_pi] using happ
  · simpa [holPolyIdEmb] using
      LPiBetaStep.beta (.const (EmbConst.u ThreeSort.type))
        (.lam (.app (.const (EmbConst.eps ThreeSort.type)) (.var 0)) (.var 0)) (.var 0)

/-- Example (`main.tex:643-663`): in `λC`, `I A I` is well-typed of type `A = Π α : Type. α → α`,
and Completeness yields `⊢_{λΠ/C} |I A I| : ‖A‖`. -/
theorem coc_polyId_selfApp_emb :
    PTSHasType cocSpec []
      (.app (.app (polyId TwoSort.type) (polyIdTy TwoSort.type)) (polyId TwoSort.type))
      (polyIdTy TwoSort.type) ∧
    LPiSHasType cocSpec []
      (transTerm cocSpec []
        (.app (.app (polyId TwoSort.type) (polyIdTy TwoSort.type)) (polyId TwoSort.type)))
      (transType cocSpec [] (polyIdTy TwoSort.type)) := by
  have hI := polyId_typed_coc
  have hType : PTSHasType cocSpec [] (.sort TwoSort.type) (.sort TwoSort.kind) :=
    .sort .empty ⟨rfl, rfl⟩
  have hwf1 : PTSWF cocSpec [.sort TwoSort.type] := .decl hType
  have hα : PTSHasType cocSpec [.sort TwoSort.type] (.var 0) (.sort TwoSort.type) :=
    .var hwf1 (ptsCtxLookup_zero [] (.sort TwoSort.type))
  have hwf2 : PTSWF cocSpec [.var 0, .sort TwoSort.type] := .decl hα
  have hArr : PTSHasType cocSpec [.sort TwoSort.type]
      (PTSTerm.arr (.var 0) (.var 0)) (.sort TwoSort.type) :=
    .pi hα (pts_typing_shift1 hα hwf2) rfl
  have hATy : PTSHasType cocSpec [] (polyIdTy TwoSort.type) (.sort TwoSort.type) :=
    .pi hType hArr rfl
  have hIA : PTSHasType cocSpec []
      (.app (polyId TwoSort.type) (polyIdTy TwoSort.type))
      (PTSTerm.arr (polyIdTy TwoSort.type) (polyIdTy TwoSort.type)) := by
    have h := PTSHasType.app hI hATy
    simpa [polyIdTy_eq, PTSTerm.arr_eq_pi] using h
  have hIAI : PTSHasType cocSpec []
      (.app (.app (polyId TwoSort.type) (polyIdTy TwoSort.type)) (polyId TwoSort.type))
      (polyIdTy TwoSort.type) := by
    have h := PTSHasType.app hIA hI
    rwa [PTSTerm.subst0_shift1] at h
  exact ⟨hIAI, embedding_completeness cocSpec_isFunctional hIAI⟩

end Papers.arxiv_1504_05038
