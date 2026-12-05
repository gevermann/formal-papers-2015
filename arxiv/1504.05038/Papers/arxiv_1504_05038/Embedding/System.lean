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
public import Papers.arxiv_1504_05038.LPiMod.MetaTheory
import Cslib.Foundations.Relation.Confluence

/-!
# The Embedded System `λΠ/S` and Confluence (Section 4)

This module constructs Cousineau and Dowek's embedding target `λΠ/S = λΠ/(Σ_S, R_S)` for any
PTS specification `S` (Section 4 of Assaf, `arXiv:1504.05038`, `main.tex:574-599`), proves
signature well-formedness, rule well-typedness, **Confluence** of `⟶_{β R_S}` via Takahashi's
complete-development method (`main.tex:597-599`), and derives unconditional Product compatibility,
Uniqueness of types, and Subject reduction for `λΠ/S`.

## Main definitions

* `Papers.arxiv_1504_05038.EmbConst`: signature constants `u_s`, `ε_s`, `ṡ₁`, `π̇_{s₁ s₂ s₃}`.
* `Papers.arxiv_1504_05038.embSig`, `Papers.arxiv_1504_05038.embRules`: `(Σ_S, R_S)`.
* `Papers.arxiv_1504_05038.LPiSWF`, `Papers.arxiv_1504_05038.LPiSHasType`: typing in `λΠ/S`.

## Main results

* `Papers.arxiv_1504_05038.embSig_wf`: `Σ_S` is a well-formed `λΠ` signature.
* `Papers.arxiv_1504_05038.embRules_wellTyped`: every rule in `R_S` is well-typed in `Σ_S`.
* `Papers.arxiv_1504_05038.lpis_confluent`: confluence of `⟶_{β R_S}` (Section 4,
  `main.tex:597-599`).
* `Papers.arxiv_1504_05038.lpis_product_compatibility`, `lpis_uniqueness_of_types`,
  `lpis_subject_reduction`: unconditional metatheory for `λΠ/S`.
-/

public section

namespace Papers.arxiv_1504_05038

universe u

/-! ### Signature `Σ_S` and Rewrite System `R_S` (`main.tex:574-596`) -/

/-- Signature constants of `Σ_S`: `u_s`, `ε_s`, `ṡ₁` (for `(s₁ : s₂) ∈ A`), and `π̇_{s₁ s₂ s₃}`
(for `(s₁, s₂, s₃) ∈ R`) (`main.tex:578-585`). -/
inductive EmbConst {Srt : Type u} (S : PTSSpec Srt) where
  /-- Tarski universe code type `u_s : Type`. -/
  | u (s : Srt)
  /-- Tarski decoding operator `ε_s : u_s → Type`. -/
  | eps (s : Srt)
  /-- Sort code `ṡ₁ : u_{s₂}` for `(s₁ : s₂) ∈ A`. -/
  | sdot (s₁ s₂ : Srt) (h : S.ax s₁ s₂)
  /-- Dependent product code `π̇_{s₁ s₂ s₃}` for `(s₁, s₂, s₃) ∈ R`. -/
  | pidot (s₁ s₂ s₃ : Srt) (h : S.rule s₁ s₂ s₃)

/-- The signature `Σ_S` of `λΠ/S` (`main.tex:576-585`). -/
@[expose] def embSig {Srt : Type u} (S : PTSSpec Srt) : LPiSig (EmbConst S) where
  ty
    | .u _ => .sort .type
    | .eps s => LPiTerm.arr (.const (.u s)) (.sort .type)
    | .sdot _ s₂ _ => .const (.u s₂)
    | .pidot s₁ s₂ s₃ _ =>
        .pi (.const (.u s₁))
          (LPiTerm.arr
            (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)))
            (.const (.u s₃)))
  rank
    | .u _ => 0
    | .eps _ => 1
    | .sdot _ _ _ => 1
    | .pidot _ _ _ _ => 2

/-- First rewrite rule schema `[·] ε_{s₂} ṡ₁ ⇝ u_{s₁}` for `(s₁ : s₂) ∈ A` (`main.tex:588-589`). -/
@[expose] def embSortRule {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ : Srt) (h : S.ax s₁ s₂) : RewriteRule (EmbConst S) where
  ctx := []
  lhs := .app (.const (.eps s₂)) (.const (.sdot s₁ s₂ h))
  rhs := .const (.u s₁)
  fv_subset _ hk := hk.elim

/-- Second rewrite rule schema
`[A : u_{s₁}, B : ε_{s₁} A → u_{s₂}] ε_{s₃} (π̇_{s₁ s₂ s₃} A B) ⇝ Π x : ε_{s₁} A. ε_{s₂} (B x)`
for `(s₁, s₂, s₃) ∈ R` (`main.tex:592-594`). -/
@[expose] def embPiRule {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ s₃ : Srt) (h : S.rule s₁ s₂ s₃) : RewriteRule (EmbConst S) where
  ctx := [LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)), .const (.u s₁)]
  lhs := .app (.const (.eps s₃)) (.app (.app (.const (.pidot s₁ s₂ s₃ h)) (.var 1)) (.var 0))
  rhs := .pi (.app (.const (.eps s₁)) (.var 1))
    (.app (.const (.eps s₂)) (.app (.var 1) (.var 0)))
  fv_subset k hk := by
    simp at hk ⊢
    omega

/-- The rewrite system `R_S` of `λΠ/S` (`main.tex:586-596`). -/
def embRules {Srt : Type u} (S : PTSSpec Srt) : Set (RewriteRule (EmbConst S)) :=
  { r | (∃ s₁ s₂ h, r = embSortRule S s₁ s₂ h) ∨
        (∃ s₁ s₂ s₃ h, r = embPiRule S s₁ s₂ s₃ h) }

@[simp] theorem embSig_ty_u {Srt : Type u} (S : PTSSpec Srt) (s : Srt) :
    (embSig S).ty (.u s) = .sort .type := rfl

@[simp] theorem embSig_ty_eps {Srt : Type u} (S : PTSSpec Srt) (s : Srt) :
    (embSig S).ty (.eps s) = LPiTerm.arr (.const (.u s)) (.sort .type) := rfl

@[simp] theorem embSig_ty_sdot {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ : Srt) (h : S.ax s₁ s₂) :
    (embSig S).ty (.sdot s₁ s₂ h) = .const (.u s₂) := rfl

@[simp] theorem embSig_ty_pidot {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ s₃ : Srt) (h : S.rule s₁ s₂ s₃) :
    (embSig S).ty (.pidot s₁ s₂ s₃ h) =
      .pi (.const (.u s₁))
        (LPiTerm.arr
          (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)))
          (.const (.u s₃))) := rfl

@[simp] theorem embSortRule_ctx {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ : Srt) (h : S.ax s₁ s₂) :
    (embSortRule S s₁ s₂ h).ctx = [] := rfl

@[simp] theorem embSortRule_lhs {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ : Srt) (h : S.ax s₁ s₂) :
    (embSortRule S s₁ s₂ h).lhs = .app (.const (.eps s₂)) (.const (.sdot s₁ s₂ h)) := rfl

@[simp] theorem embSortRule_rhs {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ : Srt) (h : S.ax s₁ s₂) :
    (embSortRule S s₁ s₂ h).rhs = .const (.u s₁) := rfl

@[simp] theorem embPiRule_ctx {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ s₃ : Srt) (h : S.rule s₁ s₂ s₃) :
    (embPiRule S s₁ s₂ s₃ h).ctx =
      [LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)), .const (.u s₁)] := rfl

@[simp] theorem embPiRule_lhs {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ s₃ : Srt) (h : S.rule s₁ s₂ s₃) :
    (embPiRule S s₁ s₂ s₃ h).lhs =
      .app (.const (.eps s₃))
        (.app (.app (.const (.pidot s₁ s₂ s₃ h)) (.var 1)) (.var 0)) := rfl

@[simp] theorem embPiRule_rhs {Srt : Type u} (S : PTSSpec Srt)
    (s₁ s₂ s₃ : Srt) (h : S.rule s₁ s₂ s₃) :
    (embPiRule S s₁ s₂ s₃ h).rhs =
      .pi (.app (.const (.eps s₁)) (.var 1))
        (.app (.const (.eps s₂)) (.app (.var 1) (.var 0))) := rfl

theorem mem_embRules_iff {Srt : Type u} (S : PTSSpec Srt) (r : RewriteRule (EmbConst S)) :
    r ∈ embRules S ↔
      (∃ s₁ s₂ h, r = embSortRule S s₁ s₂ h) ∨
      (∃ s₁ s₂ s₃ h, r = embPiRule S s₁ s₂ s₃ h) :=
  Iff.rfl

/-- Local context well-formedness in `λΠ/S`. -/
abbrev LPiSWF {Srt : Type u} (S : PTSSpec Srt) : LPiCtx (EmbConst S) → Prop :=
  LPiModWF (embSig S) (embRules S)

/-- Typing judgment `Γ ⊢_{λΠ/S} M : A` in `λΠ/S`. -/
abbrev LPiSHasType {Srt : Type u} (S : PTSSpec Srt) :
    LPiCtx (EmbConst S) → LPiTerm (EmbConst S) → LPiTerm (EmbConst S) → Prop :=
  LPiModHasType (embSig S) (embRules S)

/-- Single-step `β R_S`-reduction in `λΠ/S`. -/
abbrev LPiSStepBetaR {Srt : Type u} (S : PTSSpec Srt) :
    LPiTerm (EmbConst S) → LPiTerm (EmbConst S) → Prop :=
  LPiStepBetaR (embRules S)

/-- Multi-step `β R_S`-reduction in `λΠ/S`. -/
abbrev LPiSBetaRStar {Srt : Type u} (S : PTSSpec Srt) :
    LPiTerm (EmbConst S) → LPiTerm (EmbConst S) → Prop :=
  LPiBetaRStar (embRules S)

/-- `β R_S`-conversion in `λΠ/S`. -/
abbrev LPiSBetaRConv {Srt : Type u} (S : PTSSpec Srt) :
    LPiTerm (EmbConst S) → LPiTerm (EmbConst S) → Prop :=
  LPiBetaRConv (embRules S)

/-! ### Signature Well-Formedness and Rule Well-Typedness -/

section SystemWellFormedness

variable {Srt : Type u} {S : PTSSpec Srt}

/-- Every constant type in `Σ_S` is closed. -/
theorem embSig_closed (c : EmbConst S) : LPiTerm.Closed ((embSig S).ty c) := by
  rw [LPiTerm.closed_iff]
  intro k hk
  cases c with
  | u _ => exact hk
  | eps _ =>
    simp [embSig, LPiTerm.arr_eq_pi] at hk
  | sdot _ _ _ => exact hk
  | pidot _ _ _ _ =>
    simp [embSig, LPiTerm.arr_eq_pi] at hk

/-- `Σ_S` is a well-formed `λΠ` signature (`main.tex:576-585`). -/
theorem embSig_wf : LPiSigWF (embSig S) := by
  rw [lpiSigWF_iff]
  intro c
  refine ⟨embSig_closed c, ?_, ?_⟩
  · cases c with
    | u _ => trivial
    | eps _ => exact ⟨Nat.zero_lt_one, trivial⟩
    | sdot _ _ _ => exact Nat.zero_lt_one
    | pidot _ _ _ _ =>
      exact ⟨Nat.zero_lt_two, ⟨⟨⟨Nat.lt_succ_self 1, trivial⟩, Nat.zero_lt_two⟩, Nat.zero_lt_two⟩⟩
  · cases c with
    | u _ =>
      exact ⟨.kind, .sort .empty lpiAx_type_kind⟩
    | eps s =>
      have hu : LPiModHasType (embSig S) ∅ [] (.const (EmbConst.u s)) (.sort .type) :=
        .const (EmbConst.u s) .empty
      exact ⟨.kind, .pi hu (.sort (.decl hu) lpiAx_type_kind) (lpiRule_type .kind)⟩
    | sdot _ s₂ _ =>
      exact ⟨.type, .const (EmbConst.u s₂) .empty⟩
    | pidot s₁ s₂ s₃ _ =>
      have hu₁ : LPiModHasType (embSig S) ∅ [] (.const (EmbConst.u s₁)) (.sort .type) :=
        .const (EmbConst.u s₁) .empty
      have hwf₁ : LPiModWF (embSig S) ∅ [.const (EmbConst.u s₁)] := .decl hu₁
      have heps₁ : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)] (.const (.eps s₁))
          (LPiTerm.arr (.const (.u s₁)) (.sort .type)) := .const (.eps s₁) hwf₁
      have hα : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)] (.var 0) (.const (.u s₁)) := by
        simpa using
          LPiModHasType.var hwf₁ (lpiCtxLookup_zero [] (.const (EmbConst.u s₁)))
      have hepsα : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)]
          (.app (.const (.eps s₁)) (.var 0)) (.sort .type) := by
        simpa [LPiTerm.arr_eq_pi] using
          LPiModHasType.app heps₁ hα
      have hwf₂ : LPiModWF (embSig S) ∅
          [.app (.const (EmbConst.eps s₁)) (.var 0), .const (EmbConst.u s₁)] :=
        .decl hepsα
      have hdom : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)]
          (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂))) (.sort .type) := by
        have hu₂ : LPiModHasType (embSig S) ∅
            [.app (.const (EmbConst.eps s₁)) (.var 0), .const (EmbConst.u s₁)]
            (LPiTerm.shift 1 (.const (.u s₂))) (.sort .type) :=
          .const (EmbConst.u s₂) hwf₂
        exact .pi hepsα hu₂ (lpiRule_type .type)
      have hwf₃ : LPiModWF (embSig S) ∅
          [LPiTerm.arr (.app (.const (EmbConst.eps s₁)) (.var 0)) (.const (EmbConst.u s₂)),
            .const (EmbConst.u s₁)] :=
        .decl hdom
      have hcod : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)]
          (LPiTerm.arr
            (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)))
            (.const (.u s₃))) (.sort .type) := by
        have hu₃ : LPiModHasType (embSig S) ∅
            [LPiTerm.arr (.app (.const (EmbConst.eps s₁)) (.var 0)) (.const (EmbConst.u s₂)),
              .const (EmbConst.u s₁)]
            (LPiTerm.shift 1 (.const (.u s₃))) (.sort .type) :=
          .const (EmbConst.u s₃) hwf₃
        exact .pi hdom hu₃ (lpiRule_type .type)
      exact ⟨.type, .pi hu₁ hcod (lpiRule_type .type)⟩

/-- Every rewrite rule in `R_S` is well-typed in `Σ_S` (`main.tex:586-596`). -/
theorem embRules_wellTyped : ∀ r ∈ embRules S, WellTypedRule (embSig S) r := by
  intro r hr
  rw [mem_embRules_iff] at hr
  rw [wellTypedRule_iff]
  rcases hr with ⟨s₁, s₂, hax, rfl⟩ | ⟨s₁, s₂, s₃, hru, rfl⟩
  · refine ⟨.sort .type, ?_, .const (EmbConst.u s₁) .empty⟩
    have heps : LPiModHasType (embSig S) ∅ [] (.const (EmbConst.eps s₂))
        (LPiTerm.arr (.const (.u s₂)) (.sort .type)) := .const (EmbConst.eps s₂) .empty
    have hsdot : LPiModHasType (embSig S) ∅ []
        (.const (EmbConst.sdot s₁ s₂ hax)) (.const (.u s₂)) :=
      .const (EmbConst.sdot s₁ s₂ hax) .empty
    simpa [LPiTerm.arr_eq_pi] using LPiModHasType.app heps hsdot
  · have hu₁ : LPiModHasType (embSig S) ∅ [] (.const (EmbConst.u s₁)) (.sort .type) :=
      .const (EmbConst.u s₁) .empty
    have hwf₁ : LPiModWF (embSig S) ∅ [.const (EmbConst.u s₁)] := .decl hu₁
    have hα : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)] (.var 0) (.const (.u s₁)) := by
      simpa using
        LPiModHasType.var hwf₁ (lpiCtxLookup_zero [] (.const (EmbConst.u s₁)))
    have hepsα : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)]
        (.app (.const (.eps s₁)) (.var 0)) (.sort .type) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.app (.const (.eps s₁) hwf₁) hα
    have hdom : LPiModHasType (embSig S) ∅ [.const (EmbConst.u s₁)]
        (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂))) (.sort .type) := by
      have hu₂ : LPiModHasType (embSig S) ∅
          [.app (.const (EmbConst.eps s₁)) (.var 0), .const (EmbConst.u s₁)]
          (LPiTerm.shift 1 (.const (.u s₂))) (.sort .type) :=
        .const (EmbConst.u s₂) (.decl hepsα)
      exact .pi hepsα hu₂ (lpiRule_type .type)
    have hwfΔ : LPiModWF (embSig S) ∅ (embPiRule S s₁ s₂ s₃ hru).ctx := .decl hdom
    have hA : LPiModHasType (embSig S) ∅ (embPiRule S s₁ s₂ s₃ hru).ctx
        (.var 1) (.const (.u s₁)) :=
      .var hwfΔ ((lpiCtxLookup_iff _ _ _).mpr ⟨.const (.u s₁), rfl, rfl⟩)
    have hB : LPiModHasType (embSig S) ∅ (embPiRule S s₁ s₂ s₃ hru).ctx
        (.var 0) (LPiTerm.arr (.app (.const (.eps s₁)) (.var 1)) (.const (.u s₂))) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.var hwfΔ (lpiCtxLookup_zero [.const (EmbConst.u s₁)]
          (LPiTerm.arr (.app (.const (EmbConst.eps s₁)) (.var 0)) (.const (EmbConst.u s₂))))
    have hpiA : LPiModHasType (embSig S) ∅ (embPiRule S s₁ s₂ s₃ hru).ctx
        (.app (.const (.pidot s₁ s₂ s₃ hru)) (.var 1))
        (LPiTerm.arr (LPiTerm.arr (.app (.const (.eps s₁)) (.var 1)) (.const (.u s₂)))
          (.const (.u s₃))) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.app (.const (.pidot s₁ s₂ s₃ hru) hwfΔ) hA
    have hpiAB : LPiModHasType (embSig S) ∅ (embPiRule S s₁ s₂ s₃ hru).ctx
        (.app (.app (.const (.pidot s₁ s₂ s₃ hru)) (.var 1)) (.var 0)) (.const (.u s₃)) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.app hpiA hB
    have hlhs : LPiModHasType (embSig S) ∅ (embPiRule S s₁ s₂ s₃ hru).ctx
        (embPiRule S s₁ s₂ s₃ hru).lhs (.sort .type) := by
      simpa [LPiTerm.arr_eq_pi] using LPiModHasType.app (.const (.eps s₃) hwfΔ) hpiAB
    have hepsA : LPiModHasType (embSig S) ∅ (embPiRule S s₁ s₂ s₃ hru).ctx
        (.app (.const (.eps s₁)) (.var 1)) (.sort .type) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.app (.const (.eps s₁) hwfΔ) hA
    have hwfΔ' : LPiModWF (embSig S) ∅
        (.app (.const (.eps s₁)) (.var 1) :: (embPiRule S s₁ s₂ s₃ hru).ctx) := .decl hepsA
    have hx : LPiModHasType (embSig S) ∅
        (.app (.const (.eps s₁)) (.var 1) :: (embPiRule S s₁ s₂ s₃ hru).ctx)
        (.var 0) (.app (.const (.eps s₁)) (.var 2)) := by
      simpa using
        LPiModHasType.var hwfΔ' (lpiCtxLookup_zero (embPiRule S s₁ s₂ s₃ hru).ctx
          (.app (.const (EmbConst.eps s₁)) (.var 1)))
    have hB' : LPiModHasType (embSig S) ∅
        (.app (.const (.eps s₁)) (.var 1) :: (embPiRule S s₁ s₂ s₃ hru).ctx)
        (.var 1) (LPiTerm.arr (.app (.const (.eps s₁)) (.var 2)) (.const (.u s₂))) := by
      simpa [LPiTerm.arr_eq_pi] using
        lpimod_typing_shift1 embSig_closed hB hwfΔ'
    have hBx : LPiModHasType (embSig S) ∅
        (.app (.const (.eps s₁)) (.var 1) :: (embPiRule S s₁ s₂ s₃ hru).ctx)
        (.app (.var 1) (.var 0)) (.const (.u s₂)) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.app hB' hx
    have hepsBx : LPiModHasType (embSig S) ∅
        (.app (.const (.eps s₁)) (.var 1) :: (embPiRule S s₁ s₂ s₃ hru).ctx)
        (.app (.const (.eps s₂)) (.app (.var 1) (.var 0))) (.sort .type) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.app (.const (.eps s₂) hwfΔ') hBx
    exact ⟨.sort .type, hlhs, .pi hepsA hepsBx (lpiRule_type .type)⟩

/-! ### Confluence of `⟶_{β R_S}` (Section 4, `main.tex:597-599`) -/

/-- Parallel `β R_S`-reduction on `λΠ/S` terms (Takahashi method). -/
private inductive LPiSParRed (S : PTSSpec Srt) :
    LPiTerm (EmbConst S) → LPiTerm (EmbConst S) → Prop where
  | sort (s : LPiSort) : LPiSParRed S (.sort s) (.sort s)
  | const (c : EmbConst S) : LPiSParRed S (.const c) (.const c)
  | var (n : ℕ) : LPiSParRed S (.var n) (.var n)
  | app {M M' N N'} :
      LPiSParRed S M M' → LPiSParRed S N N' → LPiSParRed S (.app M N) (.app M' N')
  | lam {A A' M M'} :
      LPiSParRed S A A' → LPiSParRed S M M' → LPiSParRed S (.lam A M) (.lam A' M')
  | pi {A A' B B'} :
      LPiSParRed S A A' → LPiSParRed S B B' → LPiSParRed S (.pi A B) (.pi A' B')
  | beta {A M M' N N'} :
      LPiSParRed S M M' → LPiSParRed S N N' →
      LPiSParRed S (.app (.lam A M) N) (LPiTerm.subst0 N' M')
  | rSort (s₁ s₂ : Srt) (h : S.ax s₁ s₂) :
      LPiSParRed S (.app (.const (.eps s₂)) (.const (.sdot s₁ s₂ h))) (.const (.u s₁))
  | rPi (s₁ s₂ s₃ : Srt) (h : S.rule s₁ s₂ s₃) {A A' B B'} :
      LPiSParRed S A A' → LPiSParRed S B B' →
      LPiSParRed S
        (.app (.const (.eps s₃)) (.app (.app (.const (.pidot s₁ s₂ s₃ h)) A) B))
        (.pi (.app (.const (.eps s₁)) A')
          (.app (.const (.eps s₂)) (.app (LPiTerm.shift 1 B') (.var 0))))

/-- Complete `β R_S`-development on `λΠ/S` terms. -/
private noncomputable def lpisDev (S : PTSSpec Srt) :
    LPiTerm (EmbConst S) → LPiTerm (EmbConst S)
  | .sort s => .sort s
  | .const c => .const c
  | .var n => .var n
  | .app (.lam _ M) N => LPiTerm.subst0 (lpisDev S N) (lpisDev S M)
  | .app (.const (.eps s₂)) (.const (.sdot s₁ s₂' h)) =>
      @ite _ (s₂ = s₂') (Classical.propDecidable _)
        (.const (.u s₁))
        (.app (.const (.eps s₂)) (.const (.sdot s₁ s₂' h)))
  | .app (.const (.eps s₃)) (.app (.app (.const (.pidot s₁ s₂ s₃' h)) A) B) =>
      @ite _ (s₃ = s₃') (Classical.propDecidable _)
        (.pi (.app (.const (.eps s₁)) (lpisDev S A))
          (.app (.const (.eps s₂)) (.app (LPiTerm.shift 1 (lpisDev S B)) (.var 0))))
        (.app (.const (.eps s₃))
          (.app (.app (.const (.pidot s₁ s₂ s₃' h)) (lpisDev S A)) (lpisDev S B)))
  | .app M N => .app (lpisDev S M) (lpisDev S N)
  | .lam A M => .lam (lpisDev S A) (lpisDev S M)
  | .pi A B => .pi (lpisDev S A) (lpisDev S B)

private theorem LPiSParRed.refl : ∀ M : LPiTerm (EmbConst S), LPiSParRed S M M
  | .sort s => .sort s
  | .const c => .const c
  | .var n => .var n
  | .app M N => .app (refl M) (refl N)
  | .lam A M => .lam (refl A) (refl M)
  | .pi A B => .pi (refl A) (refl B)

private theorem LPiSParRed.of_step {M N : LPiTerm (EmbConst S)}
    (h : LPiSStepBetaR S M N) : LPiSParRed S M N := by
  change LPiStepBetaR (embRules S) M N at h
  rw [lpiStepBetaR_iff] at h
  rcases h with hb | hr
  · induction hb with
    | beta A M N => exact .beta (.refl M) (.refl N)
    | appL _ ih => exact .app ih (.refl _)
    | appR _ ih => exact .app (.refl _) ih
    | lamL _ ih => exact .lam ih (.refl _)
    | lamR _ ih => exact .lam (.refl _) ih
    | piL _ ih => exact .pi ih (.refl _)
    | piR _ ih => exact .pi (.refl _) ih
  · induction hr with
    | rule hmem σ =>
      rw [mem_embRules_iff] at hmem
      rcases hmem with ⟨s₁, s₂, hax, rfl⟩ | ⟨s₁, s₂, s₃, hru, rfl⟩
      · simpa using LPiSParRed.rSort s₁ s₂ hax
      · simpa using
          LPiSParRed.rPi s₁ s₂ s₃ hru (.refl (σ 1)) (.refl (σ 0))
    | appL _ ih => exact .app ih (.refl _)
    | appR _ ih => exact .app (.refl _) ih
    | lamL _ ih => exact .lam ih (.refl _)
    | lamR _ ih => exact .lam (.refl _) ih
    | piL _ ih => exact .pi ih (.refl _)
    | piR _ ih => exact .pi (.refl _) ih

private theorem LPiSParRed.to_star {M N : LPiTerm (EmbConst S)}
    (h : LPiSParRed S M N) : LPiSBetaRStar S M N := by
  induction h with
  | sort _ => exact .refl
  | const _ => exact .refl
  | var _ => exact .refl
  | app _ _ ihM ihN => exact ihM.app ihN
  | lam _ _ ihA ihM => exact ihA.lam ihM
  | pi _ _ ihA ihB => exact ihA.pi ihB
  | beta _ _ ihM ihN =>
    exact ((LPiBetaRStar.lam .refl ihM).app ihN).trans
      (Relation.ReflTransGen.single (.of_beta (.beta _ _ _)))
  | rSort s₁ s₂ hax =>
    have hmem : embSortRule S s₁ s₂ hax ∈ embRules S :=
      (mem_embRules_iff S _).mpr (Or.inl ⟨s₁, s₂, hax, rfl⟩)
    have hr : LPiStepR (embRules S)
        (.app (.const (.eps s₂)) (.const (.sdot s₁ s₂ hax))) (.const (.u s₁)) := by
      simpa using LPiStepR.rule hmem .var
    exact Relation.ReflTransGen.single (.of_r hr)
  | @rPi s₁ s₂ s₃ hru A A' B B' _ _ ihA ihB =>
    have hmem : embPiRule S s₁ s₂ s₃ hru ∈ embRules S :=
      (mem_embRules_iff S _).mpr (Or.inr ⟨s₁, s₂, s₃, hru, rfl⟩)
    let σ : ℕ → LPiTerm (EmbConst S) := fun i ↦ if i = 0 then B' else A'
    have hr : LPiStepR (embRules S)
        (.app (.const (.eps s₃)) (.app (.app (.const (.pidot s₁ s₂ s₃ hru)) A') B'))
        (.pi (.app (.const (.eps s₁)) A')
          (.app (.const (.eps s₂)) (.app (LPiTerm.shift 1 B') (.var 0)))) := by
      simpa [σ] using LPiStepR.rule hmem σ
    have hpre : LPiSBetaRStar S
        (.app (.const (.eps s₃)) (.app (.app (.const (.pidot s₁ s₂ s₃ hru)) A) B))
        (.app (.const (.eps s₃)) (.app (.app (.const (.pidot s₁ s₂ s₃ hru)) A') B')) :=
      LPiBetaRStar.app .refl ((LPiBetaRStar.app .refl ihA).app ihB)
    exact hpre.trans (Relation.ReflTransGen.single (.of_r hr))

private theorem LPiSParRed.ren (ρ : ℕ → ℕ) {M N : LPiTerm (EmbConst S)}
    (h : LPiSParRed S M N) :
    LPiSParRed S (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) := by
  induction h generalizing ρ with
  | sort s => exact .sort s
  | const c => exact .const c
  | var n => exact .var (ρ n)
  | app _ _ ihM ihN => exact .app (ihM ρ) (ihN ρ)
  | lam _ _ ihA ihM => exact .lam (ihA ρ) (ihM (LPiTerm.upRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (LPiTerm.upRen ρ))
  | beta _ _ ihM ihN =>
    rw [LPiTerm.ren_subst0]
    exact .beta (ihM (LPiTerm.upRen ρ)) (ihN ρ)
  | rSort s₁ s₂ hax => exact .rSort s₁ s₂ hax
  | @rPi s₁ s₂ s₃ hru A A' B B' _ _ ihA ihB =>
    simp only [LPiTerm.ren_app, LPiTerm.ren_const, LPiTerm.ren_pi, LPiTerm.ren_var,
      LPiTerm.upRen_zero, LPiTerm.ren_upRen_shift1]
    exact .rPi s₁ s₂ s₃ hru (ihA ρ) (ihB ρ)

private theorem LPiSParRed.subst {σ₁ σ₂ : ℕ → LPiTerm (EmbConst S)}
    (hσ : ∀ i, LPiSParRed S (σ₁ i) (σ₂ i)) {M N : LPiTerm (EmbConst S)}
    (h : LPiSParRed S M N) :
    LPiSParRed S (LPiTerm.subst σ₁ M) (LPiTerm.subst σ₂ N) := by
  induction h generalizing σ₁ σ₂ with
  | sort s => exact .sort s
  | const c => exact .const c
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
    rw [LPiTerm.subst_subst0]
    refine .beta (ihM ?_) (ihN hσ)
    intro i; cases i with
    | zero => exact .var 0
    | succ n => exact (hσ n).ren (· + 1)
  | rSort s₁ s₂ hax => exact .rSort s₁ s₂ hax
  | @rPi s₁ s₂ s₃ hru A A' B B' _ _ ihA ihB =>
    simp only [LPiTerm.subst_app, LPiTerm.subst_const, LPiTerm.subst_pi, LPiTerm.subst_var_idx,
      LPiTerm.upSubst_zero, LPiTerm.subst_upSubst_shift1]
    exact .rPi s₁ s₂ s₃ hru (ihA hσ) (ihB hσ)

private theorem LPiSParRed.subst0 {u u' t t' : LPiTerm (EmbConst S)}
    (hu : LPiSParRed S u u') (ht : LPiSParRed S t t') :
    LPiSParRed S (LPiTerm.subst0 u t) (LPiTerm.subst0 u' t') := by
  apply ht.subst
  intro i
  cases i with
  | zero => exact hu
  | succ n => exact .var n

private theorem LPiSParRed.triangle {M N : LPiTerm (EmbConst S)}
    (h : LPiSParRed S M N) : LPiSParRed S N (lpisDev S M) := by
  induction h with
  | sort s => exact .sort s
  | const c => exact .const c
  | var n => exact .var n
  | @app M M' N N' hM hN ihM ihN =>
    cases hM with
    | lam _ _ =>
      cases ihM with
      | lam _ ihB' => exact .beta ihB' ihN
    | const c =>
      cases c with
      | eps s₂ =>
        cases hN with
        | const c' =>
          cases c' with
          | sdot s₁ s₂' hax =>
            simp only [lpisDev]
            split
            · rename_i heq; subst heq; exact .rSort s₁ s₂ hax
            · exact .app (.const _) (.const _)
          | u _ => exact .app (.const _) (.const _)
          | eps _ => exact .app (.const _) (.const _)
          | pidot _ _ _ _ => exact .app (.const _) (.const _)
        | @app P P' B B' hP hB =>
          cases hP with
          | @app Q Q' A A' hQ hA =>
            cases hQ with
            | const c'' =>
              cases c'' with
              | pidot s₁ s₂' s₃' hru =>
                cases ihN with
                | app ihP' ihB' =>
                  cases ihP' with
                  | app _ ihA' =>
                    simp only [lpisDev]
                    split
                    · rename_i heq; subst heq
                      exact .rPi s₁ s₂' s₂ hru ihA' ihB'
                    · exact .app (.const _) (.app (.app (.const _) ihA') ihB')
              | u _ => exact .app ihM ihN
              | eps _ => exact .app ihM ihN
              | sdot _ _ _ => exact .app ihM ihN
            | sort _ => exact .app ihM ihN
            | var _ => exact .app ihM ihN
            | app _ _ => exact .app ihM ihN
            | lam _ _ => exact .app ihM ihN
            | pi _ _ => exact .app ihM ihN
            | beta _ _ => exact .app ihM ihN
            | rSort _ _ _ => exact .app ihM ihN
            | rPi _ _ _ _ _ _ => exact .app ihM ihN
          | sort _ => exact .app ihM ihN
          | const _ => exact .app ihM ihN
          | var _ => exact .app ihM ihN
          | lam _ _ => exact .app ihM ihN
          | pi _ _ => exact .app ihM ihN
          | beta _ _ => exact .app ihM ihN
          | rSort _ _ _ => exact .app ihM ihN
          | rPi _ _ _ _ _ _ => exact .app ihM ihN
        | sort _ => exact .app ihM ihN
        | var _ => exact .app ihM ihN
        | lam _ _ => exact .app ihM ihN
        | pi _ _ => exact .app ihM ihN
        | beta _ _ => exact .app ihM ihN
        | rSort _ _ _ => exact .app ihM ihN
        | rPi _ _ _ _ _ _ => exact .app ihM ihN
      | u _ => exact .app ihM ihN
      | sdot _ _ _ => exact .app ihM ihN
      | pidot _ _ _ _ => exact .app ihM ihN
    | sort _ => exact .app ihM ihN
    | var _ => exact .app ihM ihN
    | app _ _ => exact .app ihM ihN
    | pi _ _ => exact .app ihM ihN
    | beta _ _ => exact .app ihM ihN
    | rSort _ _ _ => exact .app ihM ihN
    | rPi _ _ _ _ _ _ => exact .app ihM ihN
  | lam _ _ ihA ihM => exact .lam ihA ihM
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | beta _ _ ihM ihN => exact ihN.subst0 ihM
  | rSort s₁ s₂ hax =>
    simp only [lpisDev, ↓reduceIte]
    exact .const (.u s₁)
  | rPi s₁ s₂ s₃ hru _ _ ihA ihB =>
    simp only [lpisDev, ↓reduceIte]
    exact .pi (.app (.const _) ihA) (.app (.const _) (.app (ihB.ren (· + 1)) (.var 0)))

/-- **Confluence** of `⟶_{β R_S}` in `λΠ/S` (Section 4, `main.tex:597-599`). -/
theorem lpis_confluent : Relation.Confluent (LPiSStepBetaR S) := by
  have hdiam : Relation.Diamond (LPiSParRed S) := fun hab hac ↦
    ⟨lpisDev S _, hab.triangle, hac.triangle⟩
  have hconf : Relation.Confluent (LPiSParRed S) := Relation.Diamond.to_confluent hdiam
  have heq : Relation.ReflTransGen (LPiSParRed S) =
      Relation.ReflTransGen (LPiSStepBetaR S) := by
    ext M N
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.trans hs.to_star
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail (.of_step hs)
  intro a b c hab hac
  rw [← heq] at hab hac ⊢
  exact hconf hab hac

/-- Church–Rosser property for `λΠ/S`. -/
theorem lpis_churchRosser : Relation.ChurchRosser (LPiSStepBetaR S) :=
  (Relation.confluent_iff_churchRosser (r := LPiSStepBetaR S)).mp lpis_confluent

/-! ### Unconditional Metatheory of `λΠ/S` -/

theorem embRules_noPiRootRed : NoPiRootRed (embRules S) := by
  rw [noPiRootRed_iff]
  intro A B T hr
  generalize htm : LPiTerm.pi A B = t at hr
  cases hr with
  | rule hmem σ =>
    rw [mem_embRules_iff] at hmem
    rcases hmem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      simp at htm
  | appL _ => cases htm
  | appR _ => cases htm
  | lamL _ => cases htm
  | lamR _ => cases htm
  | piL hA => cases htm; exact Or.inl ⟨_, rfl, hA⟩
  | piR hB => cases htm; exact Or.inr ⟨_, rfl, hB⟩

theorem embRules_noSortRootRed : NoSortRootRed (embRules S) := by
  rw [noSortRootRed_iff]
  intro s T hr
  generalize htm : LPiTerm.sort s = t at hr
  cases hr with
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

/-- **Product compatibility** holds unconditionally in `λΠ/S`. -/
theorem lpis_product_compatibility {A B A' B' : LPiTerm (EmbConst S)}
    (h : LPiSBetaRConv S (.pi A B) (.pi A' B')) :
    LPiSBetaRConv S A A' ∧ LPiSBetaRConv S B B' :=
  lpimod_product_compatibility lpis_confluent embRules_noPiRootRed h

/-- **Uniqueness of types** holds unconditionally in `λΠ/S`. -/
theorem lpis_uniqueness_of_types {Γ : LPiCtx (EmbConst S)} {M A B : LPiTerm (EmbConst S)}
    (hA : LPiSHasType S Γ M A) (hB : LPiSHasType S Γ M B) :
    LPiSBetaRConv S A B :=
  lpimod_uniqueness_of_types lpis_confluent embRules_noPiRootRed embRules_noSortRootRed hA hB

/-- Helper: in `λΠ/S`, a term whose type is convertible to `Type` cannot have type `Kind`. -/
private theorem lpis_conv_from_type {Γ : LPiCtx (EmbConst S)} {M T : LPiTerm (EmbConst S)}
    (hM : LPiSHasType S Γ M (.sort .type))
    (hT : (∃ s : LPiSort, LPiSHasType S Γ T (.sort s)) ∨ T = .sort .kind)
    (hconv : LPiSBetaRConv S (.sort .type) T) :
    LPiSHasType S Γ M T := by
  rcases hT with ⟨_, hTs⟩ | rfl
  · exact .conv hM hTs hconv
  · exact absurd (lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconv) (by decide)

/-- Helper: if `Γ ⊢_{λΠ/S} M : u_s` then `Γ ⊢_{λΠ/S} ε_s M : Type`. -/
theorem lpis_app_eps {Γ : LPiCtx (EmbConst S)} {M : LPiTerm (EmbConst S)} {s : Srt}
    (hM : LPiSHasType S Γ M (.const (.u s))) :
    LPiSHasType S Γ (.app (.const (.eps s)) M) (.sort .type) := by
  have heps : LPiSHasType S Γ (.const (.eps s)) (LPiTerm.arr (.const (.u s)) (.sort .type)) :=
    .const (.eps s) (lpimod_wf_of_hasType hM)
  have h := LPiModHasType.app heps hM
  simpa [LPiTerm.arr_eq_pi] using h

/-- Every rule instance in `R_S` preserves typing in `λΠ/S`. -/
theorem embRules_preserveTyping : RulesPreserveTyping (embSig S) (embRules S) := by
  rw [rulesPreserveTyping_iff]
  intro Γ r σ T hmem h
  have hwf := lpimod_wf_of_hasType h
  have hT := (lpimod_correctness_of_types embSig_wf h).2
  rw [mem_embRules_iff] at hmem
  rcases hmem with ⟨s₁, s₂, hax, rfl⟩ | ⟨s₁, s₂, s₃, hru, rfl⟩
  · simp only [embSortRule_lhs, embSortRule_rhs, LPiTerm.subst_app, LPiTerm.subst_const] at h ⊢
    have hlhs : LPiSHasType S Γ
        (.app (.const (.eps s₂)) (.const (.sdot s₁ s₂ hax))) (.sort .type) :=
      lpis_app_eps (.const (.sdot s₁ s₂ hax) hwf)
    have hconv := lpis_uniqueness_of_types hlhs h
    exact lpis_conv_from_type (.const (.u s₁) hwf) hT hconv
  · simp only [embPiRule_lhs, embPiRule_rhs, LPiTerm.subst_pi, LPiTerm.subst_app,
      LPiTerm.subst_const, LPiTerm.subst_var_idx, LPiTerm.upSubst_succ, LPiTerm.upSubst_zero] at h ⊢
    rcases lpimod_inv_app h with ⟨U₀, V₀, heps, hpiAB, hconv₀⟩
    have hconvEps := lpimod_inv_const heps
    rcases lpis_product_compatibility hconvEps with ⟨_, hV₀⟩
    have hTconv : LPiSBetaRConv S (.sort .type) T := by
      have hsub : LPiSBetaRConv S (.sort .type)
          (LPiTerm.subst0 (.app (.app (.const (.pidot s₁ s₂ s₃ hru)) (σ 1)) (σ 0)) V₀) := by
        simpa using
          LPiBetaRConv.subst0
            (.refl (.app (.app (.const (.pidot s₁ s₂ s₃ hru)) (σ 1)) (σ 0))) hV₀
      exact .trans _ _ _ hsub hconv₀
    rcases lpimod_inv_app hpiAB with ⟨U₁, V₁, hpiA, hB₀, _⟩
    rcases lpimod_inv_app hpiA with ⟨U₂, V₂, hpidot, hA₀, hconvA⟩
    have hconvPi := lpimod_inv_const hpidot
    rcases lpis_product_compatibility hconvPi with ⟨hU₂, hV₂⟩
    have hA : LPiSHasType S Γ (σ 1) (.const (.u s₁)) :=
      .conv hA₀ (.const (.u s₁) hwf) (.symm _ _ hU₂)
    have hV₂sub : LPiSBetaRConv S
        (LPiTerm.arr (LPiTerm.arr (.app (.const (.eps s₁)) (σ 1)) (.const (.u s₂)))
          (.const (.u s₃)))
        (.pi U₁ V₁) := by
      have h1 : LPiSBetaRConv S
          (LPiTerm.arr (LPiTerm.arr (.app (.const (.eps s₁)) (σ 1)) (.const (.u s₂)))
            (.const (.u s₃)))
          (LPiTerm.subst0 (σ 1) V₂) := by
        simpa [LPiTerm.arr_eq_pi] using LPiBetaRConv.subst0 (.refl _) hV₂
      exact .trans _ _ _ h1 hconvA
    rcases lpis_product_compatibility hV₂sub with ⟨hU₁, _⟩
    have hepsA : LPiSHasType S Γ (.app (.const (.eps s₁)) (σ 1)) (.sort .type) :=
      lpis_app_eps hA
    have hwf' : LPiSWF S (.app (.const (.eps s₁)) (σ 1) :: Γ) := .decl hepsA
    have hu₂' : LPiSHasType S (.app (.const (.eps s₁)) (σ 1) :: Γ)
        (LPiTerm.shift 1 (.const (.u s₂))) (.sort .type) :=
      .const (EmbConst.u s₂) hwf'
    have hBty : LPiSHasType S Γ
        (LPiTerm.arr (.app (.const (.eps s₁)) (σ 1)) (.const (.u s₂))) (.sort .type) :=
      .pi hepsA hu₂' (lpiRule_type .type)
    have hB : LPiSHasType S Γ (σ 0)
        (LPiTerm.arr (.app (.const (.eps s₁)) (σ 1)) (.const (.u s₂))) :=
      .conv hB₀ hBty (.symm _ _ hU₁)
    have hB' : LPiSHasType S (.app (.const (.eps s₁)) (σ 1) :: Γ)
        (LPiTerm.shift 1 (σ 0))
        (LPiTerm.arr (.app (.const (.eps s₁)) (LPiTerm.shift 1 (σ 1))) (.const (.u s₂))) := by
      have hsh := lpimod_typing_shift1 embSig_closed hB hwf'
      rwa [LPiTerm.shift_arr] at hsh
    have hx : LPiSHasType S (.app (.const (.eps s₁)) (σ 1) :: Γ)
        (.var 0) (.app (.const (.eps s₁)) (LPiTerm.shift 1 (σ 1))) := by
      simpa using
        LPiModHasType.var hwf' (lpiCtxLookup_zero Γ (.app (.const (.eps s₁)) (σ 1)))
    have hBx : LPiSHasType S (.app (.const (.eps s₁)) (σ 1) :: Γ)
        (.app (LPiTerm.shift 1 (σ 0)) (.var 0)) (.const (.u s₂)) := by
      simpa [LPiTerm.arr_eq_pi] using
        LPiModHasType.app hB' hx
    have hepsBx : LPiSHasType S (.app (.const (.eps s₁)) (σ 1) :: Γ)
        (.app (.const (.eps s₂)) (.app (LPiTerm.shift 1 (σ 0)) (.var 0))) (.sort .type) :=
      lpis_app_eps hBx
    exact lpis_conv_from_type (.pi hepsA hepsBx (lpiRule_type .type)) hT hTconv

/-- **Subject reduction** holds unconditionally in `λΠ/S`. -/
theorem lpis_subject_reduction {Γ : LPiCtx (EmbConst S)} {M M' A : LPiTerm (EmbConst S)}
    (h : LPiSHasType S Γ M A) (hred : LPiSBetaRStar S M M') :
    LPiSHasType S Γ M' A :=
  lpimod_subject_reduction embSig_wf lpis_confluent embRules_noPiRootRed
    embRules_noSortRootRed embRules_preserveTyping h hred

end SystemWellFormedness

end Papers.arxiv_1504_05038
