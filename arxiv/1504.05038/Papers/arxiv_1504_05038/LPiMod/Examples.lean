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

public import Papers.arxiv_1504_05038.LPiMod.MetaTheory
import Cslib.Foundations.Relation.Confluence

/-!
# Section 3 Counterexamples for Unrestricted Rules and Self-Application Example

This module supplies:

1. Compiling counterexamples showing that for unrestricted well-typed rewrite systems with
   confluent `⟶_{βR}` (specifically `Σ = ·` and `[X : Type, Y : Type] (Π _ : X. Y) ⇝ X`),
   Section 3's unrestricted statements of Product compatibility (`main.tex:544-547`), Subject
   reduction (`main.tex:549-552`), and Uniqueness of types (`main.tex:554-557`) all fail,
   justifying the sharp syntactic repairs proved in `LPiMod/MetaTheory.lean`.
2. Formalization of the Section 3 self-application example `δ = λ x : f c. x c x`
   (`main.tex:505-525`).
-/

public section

namespace Papers.arxiv_1504_05038

universe u

/-! ### Section 3 Counterexample for Unrestricted Well-Typed Confluent Rules (`main.tex:542-557`) -/

section UnrestrictedCounterexample

/-- Empty signature `Σ = ·` over `PEmpty`. -/
@[expose] def emptySig : LPiSig PEmpty where
  ty c := PEmpty.elim c
  rank c := PEmpty.elim c

/-- The empty signature is well-formed. -/
theorem emptySig_wf : LPiSigWF emptySig := by
  rw [lpiSigWF_iff]
  intro c
  exact PEmpty.elim c

/-- The well-typed rewrite rule `[X : Type, Y : Type] (Π _ : X. Y) ⇝ X`.
In de Bruijn notation with `Δ = [Type, Type]` (`var 0 = Y`, `var 1 = X`),
`X → Y` is `Π (var 1) (var 1)` and the RHS is `var 1`. -/
@[expose] def piEraseRule : RewriteRule PEmpty where
  ctx := [.sort .type, .sort .type]
  lhs := .pi (.var 1) (.var 1)
  rhs := .var 1
  fv_subset _ hk := Or.inl hk

/-- Singleton rule set containing `piEraseRule`. -/
abbrev piEraseRules : Set (RewriteRule PEmpty) := {piEraseRule}

/-- `piEraseRule` is well-typed in the empty signature `Σ = ·` (`main.tex:445-449`). -/
theorem piEraseRule_wellTyped : WellTypedRule emptySig piEraseRule := by
  rw [wellTypedRule_iff]
  have hT0 : LPiModHasType emptySig ∅ [] (.sort .type) (.sort .kind) :=
    .sort .empty lpiAx_type_kind
  have hwf1 : LPiModWF emptySig ∅ [.sort .type] := .decl hT0
  have hT1 : LPiModHasType emptySig ∅ [.sort .type] (.sort .type) (.sort .kind) :=
    .sort hwf1 lpiAx_type_kind
  have hwf2 : LPiModWF emptySig ∅ [.sort .type, .sort .type] := .decl hT1
  have hX : LPiModHasType emptySig ∅ [.sort .type, .sort .type] (.var 1) (.sort .type) :=
    .var hwf2 ((lpiCtxLookup_iff _ _ _).mpr ⟨.sort .type, rfl, rfl⟩)
  have hwf3 : LPiModWF emptySig ∅ [.var 1, .sort .type, .sort .type] := .decl hX
  have hY : LPiModHasType emptySig ∅ [.var 1, .sort .type, .sort .type]
      (.var 1) (.sort .type) :=
    .var hwf3 ((lpiCtxLookup_iff _ _ _).mpr ⟨.sort .type, rfl, rfl⟩)
  exact ⟨.sort .type, .pi hX hY (lpiRule_type .type), hX⟩

/-! #### Confluence of `⟶_{β ∪ {piEraseRule}}` -/

private theorem hasFreeVar_ren {Const : Type u} {t : LPiTerm Const} {ρ : ℕ → ℕ} {k : ℕ} :
    LPiTerm.hasFreeVar k (LPiTerm.ren ρ t) ↔ ∃ j, LPiTerm.hasFreeVar j t ∧ ρ j = k := by
  induction t generalizing ρ k with
  | sort _ => simp
  | const _ => simp
  | var n =>
    simp only [LPiTerm.ren_var, LPiTerm.hasFreeVar_var]
    constructor
    · intro h; exact ⟨n, rfl, h.symm⟩
    · rintro ⟨j, rfl, h⟩; exact h.symm
  | app M N ihM ihN =>
    simp only [LPiTerm.ren_app, LPiTerm.hasFreeVar_app, ihM, ihN]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, Or.inl hj, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
  | lam A M ihA ihM =>
    simp only [LPiTerm.ren_lam, LPiTerm.hasFreeVar_lam, ihA, ihM]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hEq⟩)
      · exact ⟨j, Or.inl hj, rfl⟩
      · cases j with
        | zero => simp at hEq
        | succ n =>
          simp only [LPiTerm.upRen_succ, Nat.add_right_cancel_iff] at hEq
          exact ⟨n, Or.inr hj, hEq⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j + 1, hj, rfl⟩
  | pi A B ihA ihB =>
    simp only [LPiTerm.ren_pi, LPiTerm.hasFreeVar_pi, ihA, ihB]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hEq⟩)
      · exact ⟨j, Or.inl hj, rfl⟩
      · cases j with
        | zero => simp at hEq
        | succ n =>
          simp only [LPiTerm.upRen_succ, Nat.add_right_cancel_iff] at hEq
          exact ⟨n, Or.inr hj, hEq⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j + 1, hj, rfl⟩

private theorem hasFreeVar_subst {Const : Type u} {t : LPiTerm Const} {σ : ℕ → LPiTerm Const}
    {k : ℕ} :
    LPiTerm.hasFreeVar k (LPiTerm.subst σ t) ↔
      ∃ j, LPiTerm.hasFreeVar j t ∧ LPiTerm.hasFreeVar k (σ j) := by
  induction t generalizing σ k with
  | sort _ => simp
  | const _ => simp
  | var n =>
    simp only [LPiTerm.subst_var_idx, LPiTerm.hasFreeVar_var]
    constructor
    · intro h; exact ⟨n, rfl, h⟩
    · rintro ⟨j, rfl, h⟩; exact h
  | app M N ihM ihN =>
    simp only [LPiTerm.subst_app, LPiTerm.hasFreeVar_app, ihM, ihN]
    constructor
    · rintro (⟨j, hj, hk⟩ | ⟨j, hj, hk⟩)
      · exact ⟨j, Or.inl hj, hk⟩
      · exact ⟨j, Or.inr hj, hk⟩
    · rintro ⟨j, hj | hj, hk⟩
      · exact Or.inl ⟨j, hj, hk⟩
      · exact Or.inr ⟨j, hj, hk⟩
  | lam A M ihA ihM =>
    simp only [LPiTerm.subst_lam, LPiTerm.hasFreeVar_lam, ihA, ihM]
    constructor
    · rintro (⟨j, hj, hk⟩ | ⟨j, hj, hk⟩)
      · exact ⟨j, Or.inl hj, hk⟩
      · cases j with
        | zero => simp at hk
        | succ n =>
          simp only [LPiTerm.upSubst_succ, LPiTerm.shift_eq_ren, hasFreeVar_ren] at hk
          rcases hk with ⟨m, hm, hEq⟩
          have hm' : m = k := Nat.succ.inj hEq
          subst hm'
          exact ⟨n, Or.inr hj, hm⟩
    · rintro ⟨j, hj | hj, hk⟩
      · exact Or.inl ⟨j, hj, hk⟩
      · refine Or.inr ⟨j + 1, hj, ?_⟩
        simp only [LPiTerm.upSubst_succ, LPiTerm.shift_eq_ren, hasFreeVar_ren]
        exact ⟨k, hk, rfl⟩
  | pi A B ihA ihB =>
    simp only [LPiTerm.subst_pi, LPiTerm.hasFreeVar_pi, ihA, ihB]
    constructor
    · rintro (⟨j, hj, hk⟩ | ⟨j, hj, hk⟩)
      · exact ⟨j, Or.inl hj, hk⟩
      · cases j with
        | zero => simp at hk
        | succ n =>
          simp only [LPiTerm.upSubst_succ, LPiTerm.shift_eq_ren, hasFreeVar_ren] at hk
          rcases hk with ⟨m, hm, hEq⟩
          have hm' : m = k := Nat.succ.inj hEq
          subst hm'
          exact ⟨n, Or.inr hj, hm⟩
    · rintro ⟨j, hj | hj, hk⟩
      · exact Or.inl ⟨j, hj, hk⟩
      · refine Or.inr ⟨j + 1, hj, ?_⟩
        simp only [LPiTerm.upSubst_succ, LPiTerm.shift_eq_ren, hasFreeVar_ren]
        exact ⟨k, hk, rfl⟩

private def hasFreeVarBool {Const : Type u} : ℕ → LPiTerm Const → Bool
  | _, .sort _ => false
  | _, .const _ => false
  | k, .var n => k == n
  | k, .app M N => hasFreeVarBool k M || hasFreeVarBool k N
  | k, .lam A M => hasFreeVarBool k A || hasFreeVarBool (k + 1) M
  | k, .pi A B => hasFreeVarBool k A || hasFreeVarBool (k + 1) B

private theorem hasFreeVarBool_eq_true {Const : Type u} (k : ℕ) (t : LPiTerm Const) :
    hasFreeVarBool k t = true ↔ LPiTerm.hasFreeVar k t := by
  induction t generalizing k with
  | sort _ => simp [hasFreeVarBool]
  | const _ => simp [hasFreeVarBool]
  | var n => simp [hasFreeVarBool]
  | app M N ihM ihN => simp [hasFreeVarBool, ihM, ihN]
  | lam A M ihA ihM => simp [hasFreeVarBool, ihA, ihM]
  | pi A B ihA ihB => simp [hasFreeVarBool, ihA, ihB]

private def liftAbove (k : ℕ) (n : ℕ) : ℕ :=
  if n < k then n else n + 1

private def lowerAbove (k : ℕ) (n : ℕ) : ℕ :=
  if n ≤ k then n else n - 1

private theorem ren_liftAbove_lowerAbove {Const : Type u} {k : ℕ} {t : LPiTerm Const}
    (h : ¬ LPiTerm.hasFreeVar k t) :
    LPiTerm.ren (liftAbove k) (LPiTerm.ren (lowerAbove k) t) = t := by
  rw [LPiTerm.ren_comp]
  refine (LPiTerm.ren_eq_of_not_hasFreeVar (ρ₂ := id) ?_).trans (LPiTerm.ren_id t)
  intro j hj
  have hne : j ≠ k := fun heq ↦ h (heq ▸ hj)
  simp only [Function.comp, liftAbove, lowerAbove, id]
  by_cases hlt : j < k
  · have hle : j ≤ k := Nat.le_of_lt hlt
    simp [hle, hlt]
  · have hle : ¬ j ≤ k := by omega
    have hlt2 : ¬ j - 1 < k := by omega
    simp [hle, hlt2]
    omega

private theorem exists_shift1_of_not_hasFreeVar_zero {Const : Type u} {t : LPiTerm Const}
    (h : ¬ LPiTerm.hasFreeVar 0 t) :
    ∃ u : LPiTerm Const, t = LPiTerm.shift 1 u := by
  refine ⟨LPiTerm.ren (lowerAbove 0) t, ?_⟩
  have hEq : LPiTerm.shift 1 (LPiTerm.ren (lowerAbove 0) t) =
      LPiTerm.ren (liftAbove 0) (LPiTerm.ren (lowerAbove 0) t) := by
    apply LPiTerm.ren_congr
    intro i; simp [liftAbove]
  rw [hEq, ren_liftAbove_lowerAbove h]

private theorem not_hasFreeVar_zero_shift1 {Const : Type u} (u : LPiTerm Const) :
    ¬ LPiTerm.hasFreeVar 0 (LPiTerm.shift 1 u) := by
  simp [LPiTerm.shift_eq_ren, hasFreeVar_ren]

/-- Parallel reduction for `β ∪ {piEraseRule}`. -/
private inductive EraseParRed : LPiTerm PEmpty → LPiTerm PEmpty → Prop where
  | sort (s : LPiSort) : EraseParRed (.sort s) (.sort s)
  | const (c : PEmpty) : EraseParRed (.const c) (.const c)
  | var (n : ℕ) : EraseParRed (.var n) (.var n)
  | app {M M' N N'} :
      EraseParRed M M' → EraseParRed N N' → EraseParRed (.app M N) (.app M' N')
  | lam {A A' M M'} :
      EraseParRed A A' → EraseParRed M M' → EraseParRed (.lam A M) (.lam A' M')
  | pi {A A' B B'} :
      EraseParRed A A' → EraseParRed B B' → EraseParRed (.pi A B) (.pi A' B')
  | beta {A M M' N N'} :
      EraseParRed M M' → EraseParRed N N' →
      EraseParRed (.app (.lam A M) N) (LPiTerm.subst0 N' M')
  | erase {A A' B} :
      EraseParRed A A' → ¬ LPiTerm.hasFreeVar 0 B → EraseParRed (.pi A B) A'

/-- Complete development for `β ∪ {piEraseRule}`. -/
private def eraseDev : LPiTerm PEmpty → LPiTerm PEmpty
  | .sort s => .sort s
  | .const c => .const c
  | .var n => .var n
  | .app (.lam _ M) N => LPiTerm.subst0 (eraseDev N) (eraseDev M)
  | .app M N => .app (eraseDev M) (eraseDev N)
  | .lam A M => .lam (eraseDev A) (eraseDev M)
  | .pi A B => if hasFreeVarBool 0 B then .pi (eraseDev A) (eraseDev B) else eraseDev A

private theorem EraseParRed.refl : ∀ M : LPiTerm PEmpty, EraseParRed M M
  | .sort s => .sort s
  | .const c => .const c
  | .var n => .var n
  | .app M N => .app (refl M) (refl N)
  | .lam A M => .lam (refl A) (refl M)
  | .pi A B => .pi (refl A) (refl B)

private theorem EraseParRed.hasFreeVar_mono {M N : LPiTerm PEmpty}
    (h : EraseParRed M N) : ∀ k, LPiTerm.hasFreeVar k N → LPiTerm.hasFreeVar k M := by
  induction h with
  | sort _ => intro _ hk; exact hk
  | const c => exact PEmpty.elim c
  | var _ => intro _ hk; exact hk
  | app _ _ ihM ihN =>
    intro k hk
    exact hk.elim (fun h ↦ Or.inl (ihM k h)) (fun h ↦ Or.inr (ihN k h))
  | lam _ _ ihA ihM =>
    intro k hk
    exact hk.elim (fun h ↦ Or.inl (ihA k h)) (fun h ↦ Or.inr (ihM (k + 1) h))
  | pi _ _ ihA ihB =>
    intro k hk
    exact hk.elim (fun h ↦ Or.inl (ihA k h)) (fun h ↦ Or.inr (ihB (k + 1) h))
  | beta _ _ ihM ihN =>
    intro k hk
    rw [LPiTerm.subst0_eq_subst, hasFreeVar_subst] at hk
    rcases hk with ⟨j, hj, hkj⟩
    cases j with
    | zero => exact Or.inr (ihN k hkj)
    | succ n =>
      simp only [LPiTerm.consSubst_succ, LPiTerm.hasFreeVar_var] at hkj
      subst hkj
      exact Or.inl (Or.inr (ihM (k + 1) hj))
  | erase _ _ ihA =>
    intro k hk
    exact Or.inl (ihA k hk)

private theorem EraseParRed.of_step {M N : LPiTerm PEmpty}
    (h : LPiStepBetaR piEraseRules M N) : EraseParRed M N := by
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
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact .erase (.refl _) (not_hasFreeVar_zero_shift1 (σ 0))
    | appL _ ih => exact .app ih (.refl _)
    | appR _ ih => exact .app (.refl _) ih
    | lamL _ ih => exact .lam ih (.refl _)
    | lamR _ ih => exact .lam (.refl _) ih
    | piL _ ih => exact .pi ih (.refl _)
    | piR _ ih => exact .pi (.refl _) ih

private theorem EraseParRed.to_star {M N : LPiTerm PEmpty} (h : EraseParRed M N) :
    LPiBetaRStar piEraseRules M N := by
  induction h with
  | sort _ => exact .refl
  | const c => exact PEmpty.elim c
  | var _ => exact .refl
  | app _ _ ihM ihN => exact ihM.app ihN
  | lam _ _ ihA ihM => exact ihA.lam ihM
  | pi _ _ ihA ihB => exact ihA.pi ihB
  | beta _ _ ihM ihN =>
    exact ((LPiBetaRStar.lam .refl ihM).app ihN).trans
      (Relation.ReflTransGen.single (.of_beta (.beta _ _ _)))
  | @erase A A' B _ hnf ihA =>
    rcases exists_shift1_of_not_hasFreeVar_zero hnf with ⟨u, rfl⟩
    let σ : ℕ → LPiTerm PEmpty := fun i ↦ if i = 0 then u else A
    have hroot : LPiStepR piEraseRules (.pi A (LPiTerm.shift 1 u)) A := by
      simpa [σ, piEraseRule] using
        LPiStepR.rule (R := piEraseRules) (r := piEraseRule) rfl σ
    exact (Relation.ReflTransGen.single (.of_r hroot)).trans ihA

private theorem EraseParRed.ren (ρ : ℕ → ℕ) {M N : LPiTerm PEmpty} (h : EraseParRed M N) :
    EraseParRed (LPiTerm.ren ρ M) (LPiTerm.ren ρ N) := by
  induction h generalizing ρ with
  | sort s => exact .sort s
  | const c => exact PEmpty.elim c
  | var n => exact .var (ρ n)
  | app _ _ ihM ihN => exact .app (ihM ρ) (ihN ρ)
  | lam _ _ ihA ihM => exact .lam (ihA ρ) (ihM (LPiTerm.upRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (LPiTerm.upRen ρ))
  | beta _ _ ihM ihN =>
    rw [LPiTerm.ren_subst0]
    exact .beta (ihM (LPiTerm.upRen ρ)) (ihN ρ)
  | erase _ hnf ihA =>
    refine .erase (ihA ρ) ?_
    rw [hasFreeVar_ren]
    rintro ⟨j, hj, hEq⟩
    cases j with
    | zero => exact hnf hj
    | succ n => simp at hEq

private theorem EraseParRed.subst {σ₁ σ₂ : ℕ → LPiTerm PEmpty}
    (hσ : ∀ i, EraseParRed (σ₁ i) (σ₂ i)) {M N : LPiTerm PEmpty} (h : EraseParRed M N) :
    EraseParRed (LPiTerm.subst σ₁ M) (LPiTerm.subst σ₂ N) := by
  induction h generalizing σ₁ σ₂ with
  | sort s => exact .sort s
  | const c => exact PEmpty.elim c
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
  | erase _ hnf ihA =>
    refine .erase (ihA hσ) ?_
    rw [hasFreeVar_subst]
    rintro ⟨j, hj, hk⟩
    cases j with
    | zero => exact hnf hj
    | succ n => exact not_hasFreeVar_zero_shift1 (σ₁ n) hk

private theorem EraseParRed.subst0 {u u' t t' : LPiTerm PEmpty}
    (hu : EraseParRed u u') (ht : EraseParRed t t') :
    EraseParRed (LPiTerm.subst0 u t) (LPiTerm.subst0 u' t') := by
  apply ht.subst
  intro i
  cases i with
  | zero => exact hu
  | succ n => exact .var n

private theorem EraseParRed.triangle {M N : LPiTerm PEmpty} (h : EraseParRed M N) :
    EraseParRed N (eraseDev M) := by
  induction h with
  | sort s => exact .sort s
  | const c => exact PEmpty.elim c
  | var n => exact .var n
  | @app M M' N N' hM hN ihM ihN =>
    cases hM with
    | lam _ _ =>
      cases ihM with
      | lam _ ihB' => exact .beta ihB' ihN
    | sort _ => exact .app ihM ihN
    | const c => exact PEmpty.elim c
    | var _ => exact .app ihM ihN
    | app _ _ => exact .app ihM ihN
    | pi _ _ => exact .app ihM ihN
    | beta _ _ => exact .app ihM ihN
    | erase _ _ => exact .app ihM ihN
  | lam _ _ ihA ihM => exact .lam ihA ihM
  | @pi A A' B B' _ hB ihA ihB =>
    simp only [eraseDev]
    split
    · exact .pi ihA ihB
    · rename_i hfb
      have hnf : ¬ LPiTerm.hasFreeVar 0 B := fun hc ↦
        hfb ((hasFreeVarBool_eq_true 0 B).mpr hc)
      exact .erase ihA (fun hc ↦ hnf (hB.hasFreeVar_mono 0 hc))
  | beta _ _ ihM ihN => exact ihN.subst0 ihM
  | @erase A A' B _ hnf ihA =>
    have hfb : hasFreeVarBool 0 B = false := by
      cases hb : hasFreeVarBool 0 B
      · rfl
      · exact (hnf ((hasFreeVarBool_eq_true 0 B).mp hb)).elim
    simpa [eraseDev, hfb] using ihA

/-- The rewrite system `β ∪ {piEraseRule}` is confluent. -/
theorem piEraseRules_confluent : Relation.Confluent (LPiStepBetaR piEraseRules) := by
  have hdiam : Relation.Diamond EraseParRed := fun hab hac ↦
    ⟨eraseDev _, hab.triangle, hac.triangle⟩
  have hconf : Relation.Confluent EraseParRed := Relation.Diamond.to_confluent hdiam
  have heq : Relation.ReflTransGen EraseParRed =
      Relation.ReflTransGen (LPiStepBetaR piEraseRules) := by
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

private theorem piEraseRules_var_normal {n : ℕ} {T : LPiTerm PEmpty}
    (h : LPiBetaRStar piEraseRules (.var n) T) : T = .var n := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    rw [lpiStepBetaR_iff] at hstep
    rcases hstep with hb | hr
    · cases hb
    · generalize htm : LPiTerm.var n = t at hr
      cases hr with
      | rule hmem σ =>
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        simp [piEraseRule] at htm
      | appL _ => cases htm
      | appR _ => cases htm
      | lamL _ => cases htm
      | lamR _ => cases htm
      | piL _ => cases htm
      | piR _ => cases htm

private theorem piEraseRules_var_conv_inj {m n : ℕ}
    (h : LPiBetaRConv piEraseRules (.var m) (.var n)) : m = n := by
  have hCR : Relation.ChurchRosser (LPiStepBetaR piEraseRules) :=
    (Relation.confluent_iff_churchRosser (r := LPiStepBetaR piEraseRules)).mp
      piEraseRules_confluent
  rcases hCR h with ⟨T, h₁, h₂⟩
  have e₁ := piEraseRules_var_normal h₁
  have e₂ := piEraseRules_var_normal h₂
  rw [e₁] at e₂
  injection e₂

/-- **Counterexample to unrestricted Section 3 Product compatibility** (`main.tex:544-547`):
under `emptySig` and the well-typed confluent rule set `piEraseRules`,
`Π _ : var 0. var 2 ≡_{βR} Π _ : var 0. var 3`, yet `¬ (var 2 ≡_{βR} var 3)`. -/
theorem lpimod_product_compatibility_counterexample :
    LPiSigWF emptySig.{u} ∧
    (∀ r ∈ piEraseRules.{u}, WellTypedRule emptySig.{u} r) ∧
    Relation.Confluent (LPiStepBetaR piEraseRules.{u}) ∧
    LPiBetaRConv piEraseRules.{u} (.pi (.var 0) (.var 2)) (.pi (.var 0) (.var 3)) ∧
    ¬ LPiBetaRConv piEraseRules.{u} (.var 2) (.var 3) := by
  refine ⟨emptySig_wf, ?_, piEraseRules_confluent, ?_, ?_⟩
  · intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact piEraseRule_wellTyped
  · let σ₁ : ℕ → LPiTerm PEmpty.{u + 1} := fun i ↦ if i = 0 then .var 1 else .var 0
    let σ₂ : ℕ → LPiTerm PEmpty.{u + 1} := fun i ↦ if i = 0 then .var 2 else .var 0
    have h₁ : LPiStepR piEraseRules.{u} (.pi (.var 0) (.var 2)) (.var 0) := by
      simpa [σ₁, piEraseRule] using
        LPiStepR.rule (R := piEraseRules.{u}) (r := piEraseRule.{u}) rfl σ₁
    have h₂ : LPiStepR piEraseRules.{u} (.pi (.var 0) (.var 3)) (.var 0) := by
      simpa [σ₂, piEraseRule] using
        LPiStepR.rule (R := piEraseRules.{u}) (r := piEraseRule.{u}) rfl σ₂
    exact .trans _ _ _ (.rel _ _ (.of_r h₁)) (.symm _ _ (.rel _ _ (.of_r h₂)))
  · intro h
    exact absurd (piEraseRules_var_conv_inj h) (by decide)

/-- **Counterexample to unrestricted Section 3 Subject reduction** (`main.tex:549-552`):
under `emptySig` and the well-typed confluent rule set `piEraseRules`,
`[Type] ⊢ (Π _ : var 0. Type) : Kind` and `(Π _ : var 0. Type) ⟶_{βR}* var 0`, yet
`¬ ([Type] ⊢ var 0 : Kind)`. -/
theorem lpimod_subject_reduction_counterexample :
    LPiSigWF emptySig.{u} ∧
    (∀ r ∈ piEraseRules.{u}, WellTypedRule emptySig.{u} r) ∧
    Relation.Confluent (LPiStepBetaR piEraseRules.{u}) ∧
    LPiModHasType emptySig.{u} piEraseRules.{u} [.sort .type]
      (.pi (.var 0) (.sort .type)) (.sort .kind) ∧
    LPiBetaRStar piEraseRules.{u} (.pi (.var 0) (.sort .type)) (.var 0) ∧
    ¬ LPiModHasType emptySig.{u} piEraseRules.{u} [.sort .type] (.var 0) (.sort .kind) := by
  refine ⟨emptySig_wf, ?_, piEraseRules_confluent, ?_, ?_, ?_⟩
  · intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact piEraseRule_wellTyped
  · have hwf1 : LPiModWF emptySig.{u} piEraseRules.{u} [.sort .type] :=
      .decl (.sort .empty lpiAx_type_kind)
    have hvar0 : LPiModHasType emptySig.{u} piEraseRules.{u} [.sort .type] (.var 0) (.sort .type) :=
      .var hwf1 (lpiCtxLookup_zero [] (.sort .type))
    have hwf2 : LPiModWF emptySig.{u} piEraseRules.{u} [.var 0, .sort .type] := .decl hvar0
    exact .pi hvar0 (.sort hwf2 lpiAx_type_kind) (lpiRule_type .kind)
  · let σ : ℕ → LPiTerm PEmpty.{u + 1} := fun i ↦ if i = 0 then .sort .type else .var 0
    have hstep : LPiStepR piEraseRules.{u} (.pi (.var 0) (.sort .type)) (.var 0) := by
      simpa [σ, piEraseRule] using
        LPiStepR.rule (R := piEraseRules.{u}) (r := piEraseRule.{u}) rfl σ
    exact Relation.ReflTransGen.single (.of_r hstep)
  · intro h
    rcases lpimod_top_sort_types emptySig_wf h with hC | ⟨_, _, hC, _⟩ <;> cases hC

/-- **Counterexample to unrestricted Section 3 Uniqueness of types** (`main.tex:554-557`):
under `emptySig` and the well-typed confluent rule set `piEraseRules`, in the well-formed context
`a : Type, b : Type, c : Type, g : a → b, x : a`, the application `g x` has both type `b` and
type `c`, yet `¬ (b ≡_{βR} c)`. -/
theorem lpimod_uniqueness_of_types_counterexample :
    LPiSigWF emptySig.{u} ∧
    (∀ r ∈ piEraseRules.{u}, WellTypedRule emptySig.{u} r) ∧
    Relation.Confluent (LPiStepBetaR piEraseRules.{u}) ∧
    ∃ Γ M A B,
      LPiModHasType emptySig.{u} piEraseRules.{u} Γ M A ∧
      LPiModHasType emptySig.{u} piEraseRules.{u} Γ M B ∧
      ¬ LPiBetaRConv piEraseRules.{u} A B := by
  refine ⟨emptySig_wf, ?_, piEraseRules_confluent, ?_⟩
  · intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact piEraseRule_wellTyped
  · let Γ₀ : LPiCtx PEmpty.{u + 1} := [.sort .type, .sort .type, .sort .type]
    let Γ₁ : LPiCtx PEmpty.{u + 1} := LPiTerm.arr (.var 2) (.var 1) :: Γ₀
    let Γ : LPiCtx PEmpty.{u + 1} := .var 3 :: Γ₁
    have hwf0 : LPiModWF emptySig.{u} piEraseRules.{u} Γ₀ :=
      .decl (.sort (.decl (.sort (.decl (.sort .empty lpiAx_type_kind))
        lpiAx_type_kind)) lpiAx_type_kind)
    have ha0 : LPiModHasType emptySig.{u} piEraseRules.{u} Γ₀ (.var 2) (.sort .type) :=
      .var hwf0 ((lpiCtxLookup_iff _ _ _).mpr ⟨.sort .type, rfl, rfl⟩)
    have hb0 : LPiModHasType emptySig.{u} piEraseRules.{u} Γ₀ (.var 1) (.sort .type) :=
      .var hwf0 ((lpiCtxLookup_iff _ _ _).mpr ⟨.sort .type, rfl, rfl⟩)
    have hwf_a0 : LPiModWF emptySig.{u} piEraseRules.{u} (.var 2 :: Γ₀) := .decl ha0
    have hAB0 : LPiModHasType emptySig.{u} piEraseRules.{u} Γ₀
        (LPiTerm.arr (.var 2) (.var 1)) (.sort .type) :=
      .pi ha0 (lpimod_typing_shift1 (fun c ↦ PEmpty.elim c) hb0 hwf_a0) (lpiRule_type .type)
    have hwf1 : LPiModWF emptySig.{u} piEraseRules.{u} Γ₁ := .decl hAB0
    have ha1 : LPiModHasType emptySig.{u} piEraseRules.{u} Γ₁ (.var 3) (.sort .type) :=
      .var hwf1 ((lpiCtxLookup_iff _ _ _).mpr ⟨.sort .type, rfl, rfl⟩)
    have hwf : LPiModWF emptySig.{u} piEraseRules.{u} Γ := .decl ha1
    have ha : LPiModHasType emptySig.{u} piEraseRules.{u} Γ (.var 4) (.sort .type) :=
      .var hwf ((lpiCtxLookup_iff _ _ _).mpr ⟨.sort .type, rfl, rfl⟩)
    have hc : LPiModHasType emptySig.{u} piEraseRules.{u} Γ (.var 2) (.sort .type) :=
      .var hwf ((lpiCtxLookup_iff _ _ _).mpr ⟨.sort .type, rfl, rfl⟩)
    have hwf_a : LPiModWF emptySig.{u} piEraseRules.{u} (.var 4 :: Γ) := .decl ha
    have hAC : LPiModHasType emptySig.{u} piEraseRules.{u} Γ
        (LPiTerm.arr (.var 4) (.var 2)) (.sort .type) :=
      .pi ha (lpimod_typing_shift1 (fun c ↦ PEmpty.elim c) hc hwf_a) (lpiRule_type .type)
    have hg_ab : LPiModHasType emptySig.{u} piEraseRules.{u} Γ
        (.var 1) (LPiTerm.arr (.var 4) (.var 3)) :=
      .var hwf ((lpiCtxLookup_iff _ _ _).mpr ⟨LPiTerm.arr (.var 2) (.var 1), rfl, rfl⟩)
    have hx : LPiModHasType emptySig.{u} piEraseRules.{u} Γ (.var 0) (.var 4) :=
      .var hwf (lpiCtxLookup_zero Γ₁ (.var 3))
    have hconv_ab_ac : LPiBetaRConv piEraseRules.{u}
        (LPiTerm.arr (.var 4) (.var 3)) (LPiTerm.arr (.var 4) (.var 2)) := by
      let σ₁ : ℕ → LPiTerm PEmpty.{u + 1} := fun i ↦ if i = 0 then .var 3 else .var 4
      let σ₂ : ℕ → LPiTerm PEmpty.{u + 1} := fun i ↦ if i = 0 then .var 2 else .var 4
      have s₁ : LPiStepR piEraseRules.{u} (LPiTerm.arr (.var 4) (.var 3)) (.var 4) := by
        simpa [σ₁, piEraseRule, LPiTerm.arr_eq_pi] using
          LPiStepR.rule (R := piEraseRules.{u}) (r := piEraseRule.{u}) rfl σ₁
      have s₂ : LPiStepR piEraseRules.{u} (LPiTerm.arr (.var 4) (.var 2)) (.var 4) := by
        simpa [σ₂, piEraseRule, LPiTerm.arr_eq_pi] using
          LPiStepR.rule (R := piEraseRules.{u}) (r := piEraseRule.{u}) rfl σ₂
      exact .trans _ _ _ (.rel _ _ (.of_r s₁)) (.symm _ _ (.rel _ _ (.of_r s₂)))
    have hg_ac : LPiModHasType emptySig.{u} piEraseRules.{u} Γ
        (.var 1) (LPiTerm.arr (.var 4) (.var 2)) :=
      .conv hg_ab hAC hconv_ab_ac
    have happ_b : LPiModHasType emptySig.{u} piEraseRules.{u} Γ
        (.app (.var 1) (.var 0)) (.var 3) := by
      have h := LPiModHasType.app hg_ab hx
      rwa [LPiTerm.subst0_shift1] at h
    have happ_c : LPiModHasType emptySig.{u} piEraseRules.{u} Γ
        (.app (.var 1) (.var 0)) (.var 2) := by
      have h := LPiModHasType.app hg_ac hx
      rwa [LPiTerm.subst0_shift1] at h
    refine ⟨Γ, .app (.var 1) (.var 0), .var 3, .var 2, happ_b, happ_c, ?_⟩
    intro hconv
    exact absurd (piEraseRules_var_conv_inj hconv) (by decide)

end UnrestrictedCounterexample

/-! ### Section 3 Example: Self-Application `δ = λ x : f c. x c x` (`main.tex:505-525`) -/

section SelfAppExample

/-- Constants of the Section 3 self-application example: `α : Type`, `c : α`, `f : α → Type`. -/
inductive SelfAppConst where
  | alpha
  | c
  | f
  deriving DecidableEq

/-- Signature `Σ = (α : Type, c : α, f : α → Type)` (`main.tex:506-509`). -/
@[expose] def selfAppSig : LPiSig SelfAppConst where
  ty
    | .alpha => .sort .type
    | .c => .const .alpha
    | .f => LPiTerm.arr (.const .alpha) (.sort .type)
  rank
    | .alpha => 0
    | .c => 1
    | .f => 1

/-- Rewrite rule `[·] f c ⇝ Π y : α. (f y → f y)` (`main.tex:510-513`). -/
@[expose] def selfAppRule : RewriteRule SelfAppConst where
  ctx := []
  lhs := .app (.const .f) (.const .c)
  rhs := .pi (.const .alpha)
    (LPiTerm.arr (.app (.const .f) (.var 0)) (.app (.const .f) (.var 0)))
  fv_subset k hk := by
    simp [LPiTerm.arr_eq_pi] at hk

/-- Singleton rule set for the Section 3 self-application example. -/
abbrev selfAppRules : Set (RewriteRule SelfAppConst) := {selfAppRule}

/-- The term `δ = λ x : f c. x c x` (`main.tex:516`). -/
@[expose] def selfAppDelta : LPiTerm SelfAppConst :=
  .lam (.app (.const .f) (.const .c)) (.app (.app (.var 0) (.const .c)) (.var 0))

/-- Example (`main.tex:505-525`): `selfAppSig` is well-formed, `selfAppRule` is well-typed in
`selfAppSig`, and `⊢_{λΠ/(Σ, R)} δ : f c → f c`. -/
theorem selfAppExample_typed :
    LPiSigWF selfAppSig ∧
    WellTypedRule selfAppSig selfAppRule ∧
    LPiModHasType selfAppSig selfAppRules [] selfAppDelta
      (LPiTerm.arr (.app (.const .f) (.const .c)) (.app (.const .f) (.const .c))) := by
  have hcl : ∀ c', LPiTerm.Closed (selfAppSig.ty c') := by
    intro c'
    rw [LPiTerm.closed_iff]
    intro k hk
    cases c' <;> simp [selfAppSig, LPiTerm.arr_eq_pi] at hk
  have hwf0 : LPiModWF selfAppSig ∅ [] := .empty
  have hα0 : LPiModHasType selfAppSig ∅ [] (.const .alpha) (.sort .type) := .const .alpha hwf0
  have hc0 : LPiModHasType selfAppSig ∅ [] (.const .c) (.const .alpha) := .const .c hwf0
  have hf0 : LPiModHasType selfAppSig ∅ [] (.const .f)
      (LPiTerm.arr (.const .alpha) (.sort .type)) := .const .f hwf0
  have hfc0 : LPiModHasType selfAppSig ∅ [] (.app (.const .f) (.const .c)) (.sort .type) := by
    simpa [LPiTerm.arr_eq_pi] using
      LPiModHasType.app hf0 hc0
  have hwfα0 : LPiModWF selfAppSig ∅ [.const .alpha] := .decl hα0
  have hfy0 : LPiModHasType selfAppSig ∅ [.const .alpha]
      (.app (.const .f) (.var 0)) (.sort .type) := by
    have hf1 : LPiModHasType selfAppSig ∅ [.const .alpha] (.const .f)
        (LPiTerm.arr (.const .alpha) (.sort .type)) := .const .f hwfα0
    have hy0 : LPiModHasType selfAppSig ∅ [.const .alpha] (.var 0) (.const .alpha) := by
      simpa using
        LPiModHasType.var hwfα0 (lpiCtxLookup_zero [] (.const SelfAppConst.alpha))
    simpa [LPiTerm.arr_eq_pi] using
      LPiModHasType.app hf1 hy0
  have hwffy0 : LPiModWF selfAppSig ∅ [.app (.const .f) (.var 0), .const .alpha] := .decl hfy0
  have hfy_arr0 : LPiModHasType selfAppSig ∅ [.const .alpha]
      (LPiTerm.arr (.app (.const .f) (.var 0)) (.app (.const .f) (.var 0))) (.sort .type) :=
    .pi hfy0 (lpimod_typing_shift1 hcl hfy0 hwffy0) (lpiRule_type .type)
  have hrhs0 : LPiModHasType selfAppSig ∅ [] selfAppRule.rhs (.sort .type) :=
    .pi hα0 hfy_arr0 (lpiRule_type .type)
  refine ⟨?_, (wellTypedRule_iff _ _).mpr ⟨.sort .type, hfc0, hrhs0⟩, ?_⟩
  · rw [lpiSigWF_iff]
    intro c'
    cases c' with
    | alpha =>
      exact ⟨hcl .alpha, trivial, .kind, .sort .empty lpiAx_type_kind⟩
    | c =>
      exact ⟨hcl .c, Nat.zero_lt_one, .type, hα0⟩
    | f =>
      exact ⟨hcl .f, ⟨Nat.zero_lt_one, trivial⟩, .kind,
        .pi hα0 (.sort hwfα0 lpiAx_type_kind) (lpiRule_type .kind)⟩
  · have hfcR : LPiModHasType selfAppSig selfAppRules []
        (.app (.const .f) (.const .c)) (.sort .type) :=
      lpimod_typing_mono (Set.empty_subset _) hfc0
    have hrhsR : LPiModHasType selfAppSig selfAppRules [] selfAppRule.rhs (.sort .type) :=
      lpimod_typing_mono (Set.empty_subset _) hrhs0
    have hwf1 : LPiModWF selfAppSig selfAppRules [.app (.const .f) (.const .c)] := .decl hfcR
    have hx : LPiModHasType selfAppSig selfAppRules [.app (.const .f) (.const .c)]
        (.var 0) (.app (.const .f) (.const .c)) := by
      simpa using
        LPiModHasType.var hwf1
          (lpiCtxLookup_zero [] (.app (.const SelfAppConst.f) (.const SelfAppConst.c)))
    have hrhsR1 : LPiModHasType selfAppSig selfAppRules [.app (.const .f) (.const .c)]
        selfAppRule.rhs (.sort .type) := by
      have h := lpimod_typing_shift1 hcl hrhsR hwf1
      simpa [selfAppRule, LPiTerm.arr_eq_pi] using h
    have hconv_fc : LPiBetaRConv selfAppRules
        (.app (.const .f) (.const .c)) selfAppRule.rhs := by
      have hs : LPiStepR selfAppRules (.app (.const .f) (.const .c)) selfAppRule.rhs := by
        simpa [selfAppRule, LPiTerm.arr_eq_pi] using
          LPiStepR.rule (R := selfAppRules) (r := selfAppRule) rfl .var
      exact .rel _ _ (.of_r hs)
    have hx_pi : LPiModHasType selfAppSig selfAppRules [.app (.const .f) (.const .c)]
        (.var 0) selfAppRule.rhs :=
      .conv hx hrhsR1 hconv_fc
    have hxc : LPiModHasType selfAppSig selfAppRules [.app (.const .f) (.const .c)]
        (.app (.var 0) (.const .c))
        (LPiTerm.arr (.app (.const .f) (.const .c)) (.app (.const .f) (.const .c))) := by
      have h := LPiModHasType.app hx_pi (.const .c hwf1)
      simpa [selfAppRule, LPiTerm.arr_eq_pi] using h
    have hxcx : LPiModHasType selfAppSig selfAppRules [.app (.const .f) (.const .c)]
        (.app (.app (.var 0) (.const .c)) (.var 0)) (.app (.const .f) (.const .c)) := by
      have h := LPiModHasType.app hxc hx
      simpa [LPiTerm.arr_eq_pi] using h
    have hPi : LPiModHasType selfAppSig selfAppRules []
        (LPiTerm.arr (.app (.const .f) (.const .c)) (.app (.const .f) (.const .c))) (.sort .type) :=
      .pi hfcR (lpimod_typing_shift1 hcl hfcR hwf1) (lpiRule_type .type)
    have hxcx' : LPiModHasType selfAppSig selfAppRules [.app (.const .f) (.const .c)]
        (.app (.app (.var 0) (.const .c)) (.var 0))
        (LPiTerm.shift 1 (.app (.const .f) (.const .c))) := by
      simpa using hxcx
    exact .lam hxcx' hPi

end SelfAppExample

end Papers.arxiv_1504_05038
