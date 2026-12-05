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

public import Papers.arxiv_1504_05038.Conservativity.MinimalCompletion

/-!
# Tait Reducibility in `λS*`, Completion Conservativity, and Main Theorem (Section 5.3 & Appendix)

This module formalizes Section 5.3 and the Appendix proof of `lem:completion-reducible` of Assaf
(`arXiv:1504.05038`, `main.tex:957-1086`, `1275-1369`), culminating in the main **Conservativity
Theorem** (`thm:conservativity`, `main.tex:1074-1077`).

## Main definitions

* `Papers.arxiv_1504_05038.tauHeight`: `τ`-height measure `H_τ(A)` (`def:height`,
  `main.tex:984-994`).
* `Papers.arxiv_1504_05038.Reducible`: Tait reducibility predicate `Red_Γ(M, A)`
  (`def:reducibility`, `main.tex:969-980`).
* `Papers.arxiv_1504_05038.ReducibleSubst`: reducible substitutions `Red_{Γ'}(σ, Γ)`
  (`main.tex:1049-1053`).

## Main results

* `Papers.arxiv_1504_05038.tauHeight_subst0`: invariance of `H_τ` under substitution
  (`main.tex:995-997`).
* `Papers.arxiv_1504_05038.reducible_base_iff`,
  `Papers.arxiv_1504_05038.reducible_pi_tau_iff`: well-founded characterization of `Reducible`
  (Corollary, `main.tex:1000-1001`).
* `Papers.arxiv_1504_05038.reducible_term_equiv` (`lem:reducibility-term-equiv`,
  `main.tex:1006-1009`).
* `Papers.arxiv_1504_05038.reducible_type_equiv` (`lem:reducibility-type-equiv`,
  `main.tex:1025-1028`).
* `Papers.arxiv_1504_05038.completion_reducible` (`lem:completion-reducible`,
  `main.tex:1054-1058`, Appendix `main.tex:1275-1369`).
* `Papers.arxiv_1504_05038.completion_conservativity` (`cor:completion-conservativity`,
  `main.tex:1062-1066`).
* `Papers.arxiv_1504_05038.conservativity` (**Main Theorem**, `thm:conservativity`,
  `main.tex:1074-1077`): for any functional PTS `λS` and `Γ`-type `A`, if
  `‖Γ‖ ⊢_{λΠ/S} N : ‖A‖_Γ`, then there exists `M` with `Γ ⊢_{λS} M : A`.
-/

public section

namespace Papers.arxiv_1504_05038

universe u

section Helpers

variable {Srt : Type u} {S : PTSSpec Srt}

/-- Shorthand for embedding a `λS` context into `λS*`. -/
@[expose] def embedCtx (Γ : PTSCtx Srt) : PTSCtx (MinimalSort Srt) :=
  Γ.map (PTSTerm.mapSort MinimalSort.orig)

/-- Identity renaming is well-typed. -/
private theorem ptsRenTyped_id (Γ : PTSCtx Srt) : PTSRenTyped Γ Γ id := by
  rw [ptsRenTyped_iff]
  intro i A hlook
  simpa [PTSTerm.ren_id] using hlook

/-- Composition of well-typed renamings is well-typed. -/
private theorem ptsRenTyped_comp {Γ Δ Θ : PTSCtx Srt} {ρ₁ ρ₂ : ℕ → ℕ}
    (h₁ : PTSRenTyped Γ Δ ρ₁) (h₂ : PTSRenTyped Δ Θ ρ₂) :
    PTSRenTyped Γ Θ (ρ₂ ∘ ρ₁) := by
  rw [ptsRenTyped_iff] at h₁ h₂ ⊢
  intro i A hlook
  have h := h₂ (ρ₁ i) (PTSTerm.ren ρ₁ A) (h₁ i A hlook)
  rwa [PTSTerm.ren_comp] at h

/-- Embedding preserves well-typed renamings. -/
private theorem ptsRenTyped_embedCtx {Γ Δ : PTSCtx Srt} {ρ : ℕ → ℕ}
    (h : PTSRenTyped Γ Δ ρ) : PTSRenTyped (embedCtx Γ) (embedCtx Δ) ρ := by
  rw [ptsRenTyped_iff] at h ⊢
  intro i T hlook
  rw [ptsCtxLookup_iff] at hlook
  rcases hlook with ⟨B, hget, rfl⟩
  simp only [embedCtx, List.getElem?_map] at hget
  cases hB₀ : Γ[i]? with
  | none => rw [hB₀] at hget; cases hget
  | some B₀ =>
    rw [hB₀] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    subst hget
    have h1 : ptsCtxLookup Γ i (PTSTerm.shift (i + 1) B₀) :=
      (ptsCtxLookup_iff Γ i _).mpr ⟨B₀, hB₀, rfl⟩
    have h2 := ptsCtxLookup_mapSort MinimalSort.orig (h i _ h1)
    rwa [PTSTerm.mapSort_ren, PTSTerm.mapSort_shift] at h2

/-- Single β-step from an embedded `λS` term stays in the image of `mapSort MinimalSort.orig`. -/
theorem ptsBetaStep_mapSort_inv {M : PTSTerm Srt} {N : PTSTerm (MinimalSort Srt)}
    (h : PTSBetaStep (PTSTerm.mapSort MinimalSort.orig M) N) :
    ∃ M' : PTSTerm Srt, N = PTSTerm.mapSort MinimalSort.orig M' ∧ PTSBetaStep M M' := by
  generalize hEq : PTSTerm.mapSort MinimalSort.orig M = T at h
  induction h generalizing M with
  | beta A B C =>
    cases M with
    | app M₁ M₂ =>
      rw [PTSTerm.mapSort_app] at hEq
      injection hEq with h1 h2
      cases M₁ with
      | lam A₀ B₀ =>
        rw [PTSTerm.mapSort_lam] at h1
        injection h1 with hA hB
        subst hA; subst hB; subst h2
        exact ⟨PTSTerm.subst0 M₂ B₀, (PTSTerm.mapSort_subst0 MinimalSort.orig M₂ B₀).symm,
          .beta A₀ B₀ M₂⟩
      | sort _ => cases h1
      | var _ => cases h1
      | app _ _ => cases h1
      | pi _ _ => cases h1
    | sort _ => cases hEq
    | var _ => cases hEq
    | lam _ _ => cases hEq
    | pi _ _ => cases hEq
  | appL _ ih =>
    cases M with
    | app M₁ M₂ =>
      rw [PTSTerm.mapSort_app] at hEq
      injection hEq with h1 h2
      subst h2
      rcases ih h1 with ⟨M₁', rfl, hs⟩
      exact ⟨.app M₁' M₂, rfl, .appL hs⟩
    | sort _ => cases hEq
    | var _ => cases hEq
    | lam _ _ => cases hEq
    | pi _ _ => cases hEq
  | appR _ ih =>
    cases M with
    | app M₁ M₂ =>
      rw [PTSTerm.mapSort_app] at hEq
      injection hEq with h1 h2
      subst h1
      rcases ih h2 with ⟨M₂', rfl, hs⟩
      exact ⟨.app M₁ M₂', rfl, .appR hs⟩
    | sort _ => cases hEq
    | var _ => cases hEq
    | lam _ _ => cases hEq
    | pi _ _ => cases hEq
  | lamL _ ih =>
    cases M with
    | lam A M₀ =>
      rw [PTSTerm.mapSort_lam] at hEq
      injection hEq with h1 h2
      subst h2
      rcases ih h1 with ⟨A', rfl, hs⟩
      exact ⟨.lam A' M₀, rfl, .lamL hs⟩
    | sort _ => cases hEq
    | var _ => cases hEq
    | app _ _ => cases hEq
    | pi _ _ => cases hEq
  | lamR _ ih =>
    cases M with
    | lam A M₀ =>
      rw [PTSTerm.mapSort_lam] at hEq
      injection hEq with h1 h2
      subst h1
      rcases ih h2 with ⟨M₀', rfl, hs⟩
      exact ⟨.lam A M₀', rfl, .lamR hs⟩
    | sort _ => cases hEq
    | var _ => cases hEq
    | app _ _ => cases hEq
    | pi _ _ => cases hEq
  | piL _ ih =>
    cases M with
    | pi A B =>
      rw [PTSTerm.mapSort_pi] at hEq
      injection hEq with h1 h2
      subst h2
      rcases ih h1 with ⟨A', rfl, hs⟩
      exact ⟨.pi A' B, rfl, .piL hs⟩
    | sort _ => cases hEq
    | var _ => cases hEq
    | app _ _ => cases hEq
    | lam _ _ => cases hEq
  | piR _ ih =>
    cases M with
    | pi A B =>
      rw [PTSTerm.mapSort_pi] at hEq
      injection hEq with h1 h2
      subst h1
      rcases ih h2 with ⟨B', rfl, hs⟩
      exact ⟨.pi A B', rfl, .piR hs⟩
    | sort _ => cases hEq
    | var _ => cases hEq
    | app _ _ => cases hEq
    | lam _ _ => cases hEq

/-- Multi-step β-reduction from an embedded `λS` term reflects back into `λS`. -/
theorem ptsBetaStar_mapSort_inv {M : PTSTerm Srt} {N : PTSTerm (MinimalSort Srt)}
    (h : PTSBetaStar (PTSTerm.mapSort MinimalSort.orig M) N) :
    ∃ M' : PTSTerm Srt, N = PTSTerm.mapSort MinimalSort.orig M' ∧ PTSBetaStar M M' := by
  induction h with
  | refl => exact ⟨M, rfl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨M₁, rfl, h1⟩
    rcases ptsBetaStep_mapSort_inv hstep with ⟨M₂, rfl, h2⟩
    exact ⟨M₂, rfl, h1.tail h2⟩

/-- Reflection of `PTSBetaStar` between two embedded `λS` terms. -/
theorem ptsBetaStar_mapSort_reflect {M N : PTSTerm Srt}
    (h : PTSBetaStar (PTSTerm.mapSort MinimalSort.orig M) (PTSTerm.mapSort MinimalSort.orig N)) :
    PTSBetaStar M N := by
  rcases ptsBetaStar_mapSort_inv h with ⟨N', hEq, hred⟩
  have hNN' := PTSTerm.mapSort_injective minimalSort_orig_inj hEq
  rwa [hNN']

/-- No axiom in `S*` has `τ` on the left-hand side. -/
private theorem minimalCompletion_not_ax_tau (s' : MinimalSort Srt) :
    ¬ (minimalCompletion S).ax .tau s' :=
  (PTSSpec.isTopSort_iff _ _).mp minimalCompletion_tau_topSort s'

/-- In `λS*`, no typed term can be β-convertible to the fresh top-sort `τ`. -/
private theorem not_betaConv_tau_of_typed {Γ : PTSCtx (MinimalSort Srt)}
    {A T : PTSTerm (MinimalSort Srt)}
    (hA : PTSHasType (minimalCompletion S) Γ A T) (hconv : PTSBetaConv A (.sort .tau)) :
    False := by
  rcases pts_beta_churchRosser hconv with ⟨D, hAD, hTD⟩
  have hD : D = .sort .tau := pts_betaStar_sort_inv hTD
  subst hD
  have htau := pts_subject_reduction hA hAD
  rcases pts_inv_sort htau with ⟨s', hax, _⟩
  exact minimalCompletion_not_ax_tau s' hax

/-- In a functional `λS*`, convertible well-sorted types inhabit the same sort. -/
private theorem completion_sort_eq_of_conv (hfunc : S.IsFunctional)
    {Γ : PTSCtx (MinimalSort Srt)} {A B : PTSTerm (MinimalSort Srt)} {s₁ s₂ : MinimalSort Srt}
    (hA : PTSHasType (minimalCompletion S) Γ A (.sort s₁))
    (hB : PTSHasType (minimalCompletion S) Γ B (.sort s₂))
    (hconv : PTSBetaConv A B) : s₁ = s₂ := by
  rcases pts_beta_churchRosser hconv with ⟨D, hAD, hBD⟩
  have hD₁ := pts_subject_reduction hA hAD
  have hD₂ := pts_subject_reduction hB hBD
  exact pts_betaConv_sort_inj
    (pts_uniqueness_of_types (minimalCompletion_isFunctional hfunc) hD₁ hD₂)

/-! ### `τ`-Height Measure `H_τ(A)` (`def:height`, `main.tex:984-997`) -/

/-- The `τ`-height `H_τ(A)` of a type `A` in context `Γ` of `λS*` (`def:height`,
`main.tex:984-994`): `0` unless `A = Π x : B. C` with `Γ ⊢_{λS*} Π x : B. C : τ`, in which case
`1 + max (H_τ(B), H_τ(C))`. -/
noncomputable def tauHeight (S : PTSSpec Srt) (Γ : PTSCtx (MinimalSort Srt)) :
    PTSTerm (MinimalSort Srt) → ℕ
  | .pi B C =>
      @ite _ (PTSHasType (minimalCompletion S) Γ (.pi B C) (.sort .tau))
        (Classical.propDecidable _)
        (1 + max (tauHeight S Γ B) (tauHeight S (B :: Γ) C))
        0
  | _ => 0

/-- Any type inhabiting a sort `s ≠ τ` has `τ`-height `0` (`main.tex:989`). -/
theorem tauHeight_of_ne_tau (hfunc : S.IsFunctional) {Γ : PTSCtx (MinimalSort Srt)}
    {A : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
    (hA : PTSHasType (minimalCompletion S) Γ A (.sort s)) (hne : s ≠ .tau) :
    tauHeight S Γ A = 0 := by
  cases A with
  | pi B C =>
    simp only [tauHeight]
    split_ifs with htau
    · have hs := pts_betaConv_sort_inj
        (pts_uniqueness_of_types (minimalCompletion_isFunctional hfunc) hA htau)
      exact (hne hs).elim
    · rfl
  | sort _ => rfl
  | var _ => rfl
  | app _ _ => rfl
  | lam _ _ => rfl

/-- Any sort has `τ`-height `0` (`main.tex:990`). -/
@[simp] theorem tauHeight_sort (Γ : PTSCtx (MinimalSort Srt)) (s : MinimalSort Srt) :
    tauHeight S Γ (.sort s) = 0 := by
  simp [tauHeight]

/-- Product equation for `τ`-height when `Γ ⊢_{λS*} Π x : B. C : τ` (`main.tex:991`). -/
theorem tauHeight_pi_of_tau {Γ : PTSCtx (MinimalSort Srt)} {B C : PTSTerm (MinimalSort Srt)}
    (h : PTSHasType (minimalCompletion S) Γ (.pi B C) (.sort .tau)) :
    tauHeight S Γ (.pi B C) = 1 + max (tauHeight S Γ B) (tauHeight S (B :: Γ) C) := by
  simp only [tauHeight, h, ↓reduceIte]

/-- If `tauHeight S Γ A = 0`, then `A` is not a `τ`-sorted product. -/
theorem not_pi_tau_of_tauHeight_eq_zero {Γ : PTSCtx (MinimalSort Srt)}
    {B C : PTSTerm (MinimalSort Srt)} (h0 : tauHeight S Γ (.pi B C) = 0) :
    ¬ PTSHasType (minimalCompletion S) Γ (.pi B C) (.sort .tau) := by
  intro htau
  rw [tauHeight_pi_of_tau htau] at h0
  omega

/-- `tauHeight` is invariant under well-typed renaming. -/
theorem tauHeight_ren (hfunc : S.IsFunctional) :
    ∀ {Γ Δ : PTSCtx (MinimalSort Srt)} {A : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
      {ρ : ℕ → ℕ},
      PTSHasType (minimalCompletion S) Γ A (.sort s) →
      PTSWF (minimalCompletion S) Δ → PTSRenTyped Γ Δ ρ →
      tauHeight S Δ (PTSTerm.ren ρ A) = tauHeight S Γ A
  | Γ, Δ, A, s, ρ, hA, hwfΔ, hρ => by
    cases s with
    | orig s₀ =>
      have hA' : PTSHasType (minimalCompletion S) Δ (PTSTerm.ren ρ A) (.sort (.orig s₀)) :=
        pts_typing_ren hA hwfΔ hρ
      rw [tauHeight_of_ne_tau hfunc hA (by intro h; cases h),
        tauHeight_of_ne_tau hfunc hA' (by intro h; cases h)]
    | tau =>
      rcases pts_top_sort_types hA minimalCompletion_tau_topSort with ⟨s', rfl⟩ | ⟨B, C, rfl⟩
      · rfl
      · rcases pts_inv_pi hA with ⟨s₁, s₂, _, hB, hC, _, _⟩
        have hA' : PTSHasType (minimalCompletion S) Δ
            (.pi (PTSTerm.ren ρ B) (PTSTerm.ren (PTSTerm.upRen ρ) C)) (.sort .tau) :=
          pts_typing_ren hA hwfΔ hρ
        have hB' : PTSHasType (minimalCompletion S) Δ (PTSTerm.ren ρ B) (.sort s₁) :=
          pts_typing_ren hB hwfΔ hρ
        rw [PTSTerm.ren_pi, tauHeight_pi_of_tau hA', tauHeight_pi_of_tau hA,
          tauHeight_ren hfunc hB hwfΔ hρ,
          tauHeight_ren hfunc hC (.decl hB') (ptsRenTyped_up hρ)]

/-- `tauHeight` is invariant under context conversion. -/
theorem tauHeight_ctx_conv (hfunc : S.IsFunctional) :
    ∀ {Γ Δ : PTSCtx (MinimalSort Srt)} {A : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt},
      PTSHasType (minimalCompletion S) Γ A (.sort s) →
      PTSWF (minimalCompletion S) Δ → PTSCtxConv Γ Δ →
      tauHeight S Δ A = tauHeight S Γ A
  | Γ, Δ, A, s, hA, hwfΔ, hcc => by
    cases s with
    | orig s₀ =>
      have hA' := pts_typing_ctx_conv hA hwfΔ hcc
      rw [tauHeight_of_ne_tau hfunc hA (by intro h; cases h),
        tauHeight_of_ne_tau hfunc hA' (by intro h; cases h)]
    | tau =>
      rcases pts_top_sort_types hA minimalCompletion_tau_topSort with ⟨s', rfl⟩ | ⟨B, C, rfl⟩
      · rfl
      · rcases pts_inv_pi hA with ⟨s₁, s₂, _, hB, hC, _, _⟩
        have hA' := pts_typing_ctx_conv hA hwfΔ hcc
        have hB' := pts_typing_ctx_conv hB hwfΔ hcc
        rw [tauHeight_pi_of_tau hA', tauHeight_pi_of_tau hA,
          tauHeight_ctx_conv hfunc hB hwfΔ hcc,
          tauHeight_ctx_conv hfunc hC (.decl hB') (.cons (.refl _) hcc)]

/-- `tauHeight` is invariant under well-typed parallel substitution. -/
theorem tauHeight_subst (hfunc : S.IsFunctional) :
    ∀ {Γ Δ : PTSCtx (MinimalSort Srt)} {A : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
      {σ : ℕ → PTSTerm (MinimalSort Srt)},
      PTSHasType (minimalCompletion S) Γ A (.sort s) →
      PTSWF (minimalCompletion S) Δ → PTSSubstTyped (minimalCompletion S) Γ Δ σ →
      tauHeight S Δ (PTSTerm.subst σ A) = tauHeight S Γ A
  | Γ, Δ, A, s, σ, hA, hwfΔ, hσ => by
    cases s with
    | orig s₀ =>
      have hA' : PTSHasType (minimalCompletion S) Δ (PTSTerm.subst σ A) (.sort (.orig s₀)) :=
        pts_typing_subst hA hwfΔ hσ
      rw [tauHeight_of_ne_tau hfunc hA (by intro h; cases h),
        tauHeight_of_ne_tau hfunc hA' (by intro h; cases h)]
    | tau =>
      rcases pts_top_sort_types hA minimalCompletion_tau_topSort with ⟨s', rfl⟩ | ⟨B, C, rfl⟩
      · rfl
      · rcases pts_inv_pi hA with ⟨s₁, s₂, _, hB, hC, _, _⟩
        have hA' : PTSHasType (minimalCompletion S) Δ
            (.pi (PTSTerm.subst σ B) (PTSTerm.subst (PTSTerm.upSubst σ) C)) (.sort .tau) :=
          pts_typing_subst hA hwfΔ hσ
        have hB' : PTSHasType (minimalCompletion S) Δ (PTSTerm.subst σ B) (.sort s₁) :=
          pts_typing_subst hB hwfΔ hσ
        rw [PTSTerm.subst_pi, tauHeight_pi_of_tau hA', tauHeight_pi_of_tau hA,
          tauHeight_subst hfunc hB hwfΔ hσ,
          tauHeight_subst hfunc hC (.decl hB') (ptsSubstTyped_up hσ (.decl hB'))]

/-- **Substitution invariance of `τ`-height** (Lemma, Section 5.3, `main.tex:995-997`):
if `Γ, x : B ⊢_{λS*} C : s` and `Γ ⊢_{λS*} N : B`, then `H_τ(C[x \ N]) = H_τ(C)`. -/
theorem tauHeight_subst0 (hfunc : S.IsFunctional) {Γ : PTSCtx (MinimalSort Srt)}
    {B C N : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
    (hC : PTSHasType (minimalCompletion S) (B :: Γ) C (.sort s))
    (hN : PTSHasType (minimalCompletion S) Γ N B) :
    tauHeight S Γ (PTSTerm.subst0 N C) = tauHeight S (B :: Γ) C :=
  tauHeight_subst hfunc hC (pts_wf_of_hasType hN) (ptsSubstTyped_cons0 hN)

/-- `tauHeight` is invariant under single-step β-reduction. -/
theorem tauHeight_betaStep (hfunc : S.IsFunctional) :
    ∀ {Γ : PTSCtx (MinimalSort Srt)} {A A' : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt},
      PTSHasType (minimalCompletion S) Γ A (.sort s) → PTSBetaStep A A' →
      tauHeight S Γ A' = tauHeight S Γ A
  | Γ, A, A', s, hA, hstep => by
    cases s with
    | orig s₀ =>
      have hA' := pts_subject_reduction_step hA hstep
      rw [tauHeight_of_ne_tau hfunc hA (by intro h; cases h),
        tauHeight_of_ne_tau hfunc hA' (by intro h; cases h)]
    | tau =>
      rcases pts_top_sort_types hA minimalCompletion_tau_topSort with ⟨s', rfl⟩ | ⟨B, C, rfl⟩
      · cases hstep
      · rcases pts_inv_pi hA with ⟨s₁, s₂, _, hB, hC, _, _⟩
        have hA' := pts_subject_reduction_step hA hstep
        cases hstep with
        | @piL _ B' _ hst =>
          have hB' := pts_subject_reduction_step hB hst
          have hcc : PTSCtxConv (B :: Γ) (B' :: Γ) := .cons (.rel _ _ hst) (ptsCtxConv_refl Γ)
          rw [tauHeight_pi_of_tau hA', tauHeight_pi_of_tau hA,
            tauHeight_betaStep hfunc hB hst,
            tauHeight_ctx_conv hfunc hC (.decl hB') hcc]
        | @piR _ _ C' hst =>
          rw [tauHeight_pi_of_tau hA', tauHeight_pi_of_tau hA,
            tauHeight_betaStep hfunc hC hst]

/-- `tauHeight` is invariant under multi-step β-reduction. -/
theorem tauHeight_betaStar (hfunc : S.IsFunctional) {Γ : PTSCtx (MinimalSort Srt)}
    {A A' : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
    (hA : PTSHasType (minimalCompletion S) Γ A (.sort s)) (hred : PTSBetaStar A A') :
    tauHeight S Γ A' = tauHeight S Γ A := by
  induction hred with
  | refl => rfl
  | @tail P Q hAP hPQ ih =>
    rw [tauHeight_betaStep hfunc (pts_subject_reduction hA hAP) hPQ, ih]

/-- `tauHeight` is invariant under β-conversion between well-sorted types. -/
theorem tauHeight_betaConv (hfunc : S.IsFunctional) {Γ : PTSCtx (MinimalSort Srt)}
    {A B : PTSTerm (MinimalSort Srt)} {s₁ s₂ : MinimalSort Srt}
    (hA : PTSHasType (minimalCompletion S) Γ A (.sort s₁))
    (hB : PTSHasType (minimalCompletion S) Γ B (.sort s₂))
    (hconv : PTSBetaConv A B) :
    tauHeight S Γ A = tauHeight S Γ B := by
  rcases pts_beta_churchRosser hconv with ⟨D, hAD, hBD⟩
  rw [← tauHeight_betaStar hfunc hA hAD, ← tauHeight_betaStar hfunc hB hBD]

/-! ### Tait Reducibility `Reducible` (`def:reducibility`, `main.tex:969-1045`) -/

/-- Base clause of Tait reducibility (`main.tex:974-976`): `M` and `A` β-reduce to embedded
`λS` terms `M', A'` with `Γ ⊢_{λS} M' : A'`. -/
def ReducibleBase (S : PTSSpec Srt) (Γ : PTSCtx Srt)
    (M A : PTSTerm (MinimalSort Srt)) : Prop :=
  ∃ M' A' : PTSTerm Srt,
    PTSBetaStar M (PTSTerm.mapSort MinimalSort.orig M') ∧
    PTSBetaStar A (PTSTerm.mapSort MinimalSort.orig A') ∧
    PTSHasType S Γ M' A'

/-- Unfolding characterization of `ReducibleBase`. -/
theorem reducibleBase_iff {Γ : PTSCtx Srt} {M A : PTSTerm (MinimalSort Srt)} :
    ReducibleBase S Γ M A ↔
      ∃ M' A' : PTSTerm Srt,
        PTSBetaStar M (PTSTerm.mapSort MinimalSort.orig M') ∧
        PTSBetaStar A (PTSTerm.mapSort MinimalSort.orig A') ∧
        PTSHasType S Γ M' A' := Iff.rfl

/-- Fuel-indexed Tait reducibility predicate on `λS*` (Kripke-quantified over well-typed context
renamings in the `Π`-at-`τ` clause so weakening holds directly on explicit de Bruijn contexts). -/
noncomputable def ReducibleAt (S : PTSSpec Srt) :
    ℕ → PTSCtx Srt → PTSTerm (MinimalSort Srt) → PTSTerm (MinimalSort Srt) → Prop
  | 0, Γ, M, A =>
      PTSWF S Γ ∧
      (∃ s : MinimalSort Srt,
        PTSHasType (minimalCompletion S) (embedCtx Γ) M A ∧
        PTSHasType (minimalCompletion S) (embedCtx Γ) A (.sort s)) ∧
      ReducibleBase S Γ M A
  | k + 1, Γ, M, A =>
      PTSWF S Γ ∧
      (∃ s : MinimalSort Srt,
        PTSHasType (minimalCompletion S) (embedCtx Γ) M A ∧
        PTSHasType (minimalCompletion S) (embedCtx Γ) A (.sort s)) ∧
      match A with
      | .pi B C =>
          @ite _ (PTSHasType (minimalCompletion S) (embedCtx Γ) (.pi B C) (.sort .tau))
            (Classical.propDecidable _)
            (∀ (Δ : PTSCtx Srt) (ρ : ℕ → ℕ), PTSWF S Δ → PTSRenTyped Γ Δ ρ →
              ∀ N, ReducibleAt S k Δ N (PTSTerm.ren ρ B) →
                ReducibleAt S k Δ (.app (PTSTerm.ren ρ M) N)
                  (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C)))
            (ReducibleBase S Γ M (.pi B C))
      | _ => ReducibleBase S Γ M A

/-- The Tait reducibility predicate `Red_Γ(M, A)` (`def:reducibility`, `main.tex:969-980`). -/
noncomputable def Reducible (S : PTSSpec Srt) (Γ : PTSCtx Srt)
    (M A : PTSTerm (MinimalSort Srt)) : Prop :=
  ReducibleAt S (tauHeight S (embedCtx Γ) A) Γ M A

private theorem tauHeight_subst0_ren_upRen (hfunc : S.IsFunctional) {Γ Δ : PTSCtx Srt}
    {ρ : ℕ → ℕ} {B C N : PTSTerm (MinimalSort Srt)} {s₁ s₂ : MinimalSort Srt}
    (hB : PTSHasType (minimalCompletion S) (embedCtx Γ) B (.sort s₁))
    (hC : PTSHasType (minimalCompletion S) (B :: embedCtx Γ) C (.sort s₂))
    (hwfΔ : PTSWF S Δ) (hρ : PTSRenTyped Γ Δ ρ)
    (hNty : PTSHasType (minimalCompletion S) (embedCtx Δ) N (PTSTerm.ren ρ B)) :
    tauHeight S (embedCtx Δ) (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C)) =
      tauHeight S (B :: embedCtx Γ) C := by
  have hwfΔ' : PTSWF (minimalCompletion S) (embedCtx Δ) := pts_wf_to_completion hwfΔ
  have hρ' := ptsRenTyped_embedCtx hρ
  have hB' : PTSHasType (minimalCompletion S) (embedCtx Δ) (PTSTerm.ren ρ B) (.sort s₁) :=
    pts_typing_ren hB hwfΔ' hρ'
  have hC' : PTSHasType (minimalCompletion S) (PTSTerm.ren ρ B :: embedCtx Δ)
      (PTSTerm.ren (PTSTerm.upRen ρ) C) (.sort s₂) :=
    pts_typing_ren hC (.decl hB') (ptsRenTyped_up hρ')
  rw [tauHeight_subst0 hfunc hC' hNty, tauHeight_ren hfunc hC (.decl hB') (ptsRenTyped_up hρ')]

/-- `ReducibleAt` is independent of the fuel `k` whenever `tauHeight S (embedCtx Γ) A ≤ k`
(establishing well-foundedness of `def:reducibility`, Corollary `main.tex:1000-1001`). -/
private theorem reducibleAt_iff_of_le (hfunc : S.IsFunctional) :
    ∀ (m : ℕ) {k₁ k₂ : ℕ} {Γ : PTSCtx Srt} {M A : PTSTerm (MinimalSort Srt)},
      k₁ + k₂ ≤ m →
      tauHeight S (embedCtx Γ) A ≤ k₁ → tauHeight S (embedCtx Γ) A ≤ k₂ →
      (ReducibleAt S k₁ Γ M A ↔ ReducibleAt S k₂ Γ M A)
  | m, k₁, k₂, Γ, M, A, hm, hk₁, hk₂ => by
    cases A with
    | pi B C =>
      classical
      by_cases htau : PTSHasType (minimalCompletion S) (embedCtx Γ) (.pi B C) (.sort .tau)
      · have hh := tauHeight_pi_of_tau htau
        rw [hh] at hk₁ hk₂
        cases k₁ with
        | zero => omega
        | succ j₁ =>
          cases k₂ with
          | zero => omega
          | succ j₂ =>
            cases m with
            | zero => omega
            | succ m' =>
              rcases pts_inv_pi htau with ⟨s₁, s₂, _, hB, hC, _, _⟩
              simp only [ReducibleAt, htau, ↓reduceIte]
              refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
              refine forall_congr' fun Δ ↦ forall_congr' fun ρ ↦
                forall_congr' fun hwfΔ ↦ forall_congr' fun hρ ↦ forall_congr' fun N ↦ ?_
              have hhB : tauHeight S (embedCtx Δ) (PTSTerm.ren ρ B) = tauHeight S (embedCtx Γ) B :=
                tauHeight_ren hfunc hB (pts_wf_to_completion hwfΔ) (ptsRenTyped_embedCtx hρ)
              have hEqN : ReducibleAt S j₁ Δ N (PTSTerm.ren ρ B) ↔
                  ReducibleAt S j₂ Δ N (PTSTerm.ren ρ B) :=
                reducibleAt_iff_of_le hfunc m' (by omega) (by omega) (by omega)
              constructor
              · intro hf hN₂
                have hN₁ : ReducibleAt S j₁ Δ N (PTSTerm.ren ρ B) := hEqN.mpr hN₂
                have hNty : PTSHasType (minimalCompletion S) (embedCtx Δ) N (PTSTerm.ren ρ B) := by
                  cases j₁ with
                  | zero => exact hN₁.2.1.choose_spec.1
                  | succ _ => exact hN₁.2.1.choose_spec.1
                have hhSub := tauHeight_subst0_ren_upRen hfunc hB hC hwfΔ hρ hNty
                exact (reducibleAt_iff_of_le hfunc m' (by omega) (by omega) (by omega)).mp
                  (hf hN₁)
              · intro hf hN₁
                have hN₂ : ReducibleAt S j₂ Δ N (PTSTerm.ren ρ B) := hEqN.mp hN₁
                have hNty : PTSHasType (minimalCompletion S) (embedCtx Δ) N (PTSTerm.ren ρ B) := by
                  cases j₂ with
                  | zero => exact hN₂.2.1.choose_spec.1
                  | succ _ => exact hN₂.2.1.choose_spec.1
                have hhSub := tauHeight_subst0_ren_upRen hfunc hB hC hwfΔ hρ hNty
                exact (reducibleAt_iff_of_le hfunc m' (by omega) (by omega) (by omega)).mpr
                  (hf hN₂)
      · cases k₁ <;> cases k₂ <;> simp [ReducibleAt, htau]
    | sort _ => cases k₁ <;> cases k₂ <;> simp [ReducibleAt]
    | var _ => cases k₁ <;> cases k₂ <;> simp [ReducibleAt]
    | app _ _ => cases k₁ <;> cases k₂ <;> simp [ReducibleAt]
    | lam _ _ => cases k₁ <;> cases k₂ <;> simp [ReducibleAt]

/-- Extracting `PTSWF S Γ` from `Reducible S Γ M A`. -/
theorem Reducible.wf {Γ : PTSCtx Srt} {M A : PTSTerm (MinimalSort Srt)}
    (h : Reducible S Γ M A) : PTSWF S Γ := by
  unfold Reducible at h
  generalize hk : tauHeight S (embedCtx Γ) A = k at h
  cases k with
  | zero => exact h.1
  | succ _ => exact h.1

/-- Extracting typing `Γ ⊢_{λS*} M : A : s` from `Reducible S Γ M A`. -/
theorem Reducible.typing {Γ : PTSCtx Srt} {M A : PTSTerm (MinimalSort Srt)}
    (h : Reducible S Γ M A) :
    ∃ s : MinimalSort Srt,
      PTSHasType (minimalCompletion S) (embedCtx Γ) M A ∧
      PTSHasType (minimalCompletion S) (embedCtx Γ) A (.sort s) := by
  unfold Reducible at h
  generalize hk : tauHeight S (embedCtx Γ) A = k at h
  cases k with
  | zero => exact h.2.1
  | succ _ => exact h.2.1

/-- Base-case characterization of `Reducible` (`def:reducibility`, clause 1,
`main.tex:974-976`): whenever `A : s` with `s ≠ τ` or `A = s'`, `Reducible S Γ M A` holds iff
`ReducibleBase S Γ M A`. -/
theorem reducible_base_iff (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {M A : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
    (hwf : PTSWF S Γ)
    (hM : PTSHasType (minimalCompletion S) (embedCtx Γ) M A)
    (hA : PTSHasType (minimalCompletion S) (embedCtx Γ) A (.sort s))
    (hbase : s ≠ .tau ∨ ∃ s' : Srt, A = .sort (.orig s')) :
    Reducible S Γ M A ↔ ReducibleBase S Γ M A := by
  have hh0 : tauHeight S (embedCtx Γ) A = 0 := by
    rcases hbase with hne | ⟨s', rfl⟩
    · exact tauHeight_of_ne_tau hfunc hA hne
    · rw [tauHeight_sort]
  unfold Reducible
  rw [hh0]
  simp only [ReducibleAt]
  exact ⟨fun h ↦ h.2.2, fun hb ↦ ⟨hwf, ⟨s, hM, hA⟩, hb⟩⟩

/-- Product-at-`τ` characterization of `Reducible` (`def:reducibility`, clause 2 & Corollary,
`main.tex:977-978`, `1000-1001`). -/
theorem reducible_pi_tau_iff (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {M B C : PTSTerm (MinimalSort Srt)}
    (hwf : PTSWF S Γ)
    (hM : PTSHasType (minimalCompletion S) (embedCtx Γ) M (.pi B C))
    (hPi : PTSHasType (minimalCompletion S) (embedCtx Γ) (.pi B C) (.sort .tau)) :
    Reducible S Γ M (.pi B C) ↔
      ∀ (Δ : PTSCtx Srt) (ρ : ℕ → ℕ), PTSWF S Δ → PTSRenTyped Γ Δ ρ →
        ∀ N, Reducible S Δ N (PTSTerm.ren ρ B) →
          Reducible S Δ (.app (PTSTerm.ren ρ M) N)
            (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C)) := by
  let k := max (tauHeight S (embedCtx Γ) B) (tauHeight S (B :: embedCtx Γ) C)
  have hh : tauHeight S (embedCtx Γ) (.pi B C) = k + 1 := by
    rw [tauHeight_pi_of_tau hPi]; omega
  have hUnfold : Reducible S Γ M (.pi B C) = ReducibleAt S (k + 1) Γ M (.pi B C) := by
    unfold Reducible; rw [hh]
  rw [hUnfold]
  simp only [ReducibleAt, hPi, ↓reduceIte]
  rcases pts_inv_pi hPi with ⟨s₁, s₂, _, hB, hC, _, _⟩
  constructor
  · intro h Δ ρ hwfΔ hρ N hN
    have hhB : tauHeight S (embedCtx Δ) (PTSTerm.ren ρ B) = tauHeight S (embedCtx Γ) B :=
      tauHeight_ren hfunc hB (pts_wf_to_completion hwfΔ) (ptsRenTyped_embedCtx hρ)
    have hNk : ReducibleAt S k Δ N (PTSTerm.ren ρ B) :=
      (reducibleAt_iff_of_le hfunc (tauHeight S (embedCtx Δ) (PTSTerm.ren ρ B) + k)
        (le_refl _) (le_refl _) (by omega)).mp hN
    have hAppk := h.2.2 Δ ρ hwfΔ hρ N hNk
    have hhSub := tauHeight_subst0_ren_upRen hfunc hB hC hwfΔ hρ hN.typing.choose_spec.1
    exact (reducibleAt_iff_of_le hfunc
      (k + tauHeight S (embedCtx Δ) (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C)))
      (le_refl _) (by omega) (le_refl _)).mp hAppk
  · intro hf
    refine ⟨hwf, ⟨.tau, hM, hPi⟩, ?_⟩
    intro Δ ρ hwfΔ hρ N hNk
    have hhB : tauHeight S (embedCtx Δ) (PTSTerm.ren ρ B) = tauHeight S (embedCtx Γ) B :=
      tauHeight_ren hfunc hB (pts_wf_to_completion hwfΔ) (ptsRenTyped_embedCtx hρ)
    have hN : Reducible S Δ N (PTSTerm.ren ρ B) :=
      (reducibleAt_iff_of_le hfunc (k + tauHeight S (embedCtx Δ) (PTSTerm.ren ρ B))
        (le_refl _) (by omega) (le_refl _)).mp hNk
    have hApp := hf Δ ρ hwfΔ hρ N hN
    have hhSub := tauHeight_subst0_ren_upRen hfunc hB hC hwfΔ hρ hN.typing.choose_spec.1
    exact (reducibleAt_iff_of_le hfunc
      (tauHeight S (embedCtx Δ) (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C)) + k)
      (le_refl _) (le_refl _) (by omega)).mp hApp

/-- Direct application elimination for `Reducible` at a `τ`-sorted product (`main.tex:978`). -/
theorem reducible_pi_tau_app (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {M N B C : PTSTerm (MinimalSort Srt)}
    (hPi : PTSHasType (minimalCompletion S) (embedCtx Γ) (.pi B C) (.sort .tau))
    (hM : Reducible S Γ M (.pi B C)) (hN : Reducible S Γ N B) :
    Reducible S Γ (.app M N) (PTSTerm.subst0 N C) := by
  have h := (reducible_pi_tau_iff hfunc hM.wf hM.typing.choose_spec.1 hPi).mp hM
    Γ id hM.wf (ptsRenTyped_id Γ) N (by simpa [PTSTerm.ren_id] using hN)
  simpa [PTSTerm.ren_id, PTSTerm.upRen_id] using h

/-- Renaming (weakening) preserves `Reducible`. -/
theorem reducible_ren (hfunc : S.IsFunctional) {Γ Δ : PTSCtx Srt} {ρ : ℕ → ℕ}
    {M A : PTSTerm (MinimalSort Srt)} (hM : Reducible S Γ M A)
    (hwfΔ : PTSWF S Δ) (hρ : PTSRenTyped Γ Δ ρ) :
    Reducible S Δ (PTSTerm.ren ρ M) (PTSTerm.ren ρ A) := by
  rcases hM.typing with ⟨s, hMt, hAs⟩
  have hwfΔ' := pts_wf_to_completion hwfΔ
  have hρ' := ptsRenTyped_embedCtx hρ
  have hMt' := pts_typing_ren hMt hwfΔ' hρ'
  have hAs' := pts_typing_ren hAs hwfΔ' hρ'
  cases s with
  | orig s₀ =>
    rw [reducible_base_iff hfunc hwfΔ hMt' hAs' (Or.inl (by intro h; cases h))]
    rw [reducible_base_iff hfunc hM.wf hMt hAs (Or.inl (by intro h; cases h))] at hM
    rcases hM with ⟨M', A', hMr, hAr, hTy⟩
    refine ⟨PTSTerm.ren ρ M', PTSTerm.ren ρ A', ?_, ?_, pts_typing_ren hTy hwfΔ hρ⟩
    · rw [PTSTerm.mapSort_ren]; exact hMr.ren ρ
    · rw [PTSTerm.mapSort_ren]; exact hAr.ren ρ
  | tau =>
    rcases pts_top_sort_types hAs minimalCompletion_tau_topSort with ⟨s', rfl⟩ | ⟨B, C, rfl⟩
    · cases s' with
      | orig s₀ =>
        rw [reducible_base_iff hfunc hwfΔ hMt' hAs' (Or.inr ⟨s₀, rfl⟩)]
        rw [reducible_base_iff hfunc hM.wf hMt hAs (Or.inr ⟨s₀, rfl⟩)] at hM
        rcases hM with ⟨M', A', hMr, hAr, hTy⟩
        refine ⟨PTSTerm.ren ρ M', PTSTerm.ren ρ A', ?_, ?_, pts_typing_ren hTy hwfΔ hρ⟩
        · rw [PTSTerm.mapSort_ren]; exact hMr.ren ρ
        · rw [PTSTerm.mapSort_ren]; exact hAr.ren ρ
      | tau =>
        rcases pts_inv_sort hAs with ⟨_, hax, _⟩
        exact (minimalCompletion_not_ax_tau _ hax).elim
    · rw [PTSTerm.ren_pi] at hMt' hAs' ⊢
      rw [PTSTerm.ren_sort] at hAs'
      rw [reducible_pi_tau_iff hfunc hwfΔ hMt' hAs']
      have hMf := (reducible_pi_tau_iff hfunc hM.wf hMt hAs).mp hM
      intro Θ ρ' hwfΘ hρ' N hN
      have hN' : Reducible S Θ N (PTSTerm.ren (ρ' ∘ ρ) B) := by
        rwa [← PTSTerm.ren_comp]
      have hApp := hMf Θ (ρ' ∘ ρ) hwfΘ (ptsRenTyped_comp hρ hρ') N hN'
      simpa [PTSTerm.ren_comp, PTSTerm.upRen_comp] using hApp

/-! ### Compatibility with Term and Type β-Equivalence
(`lem:reducibility-term-equiv`, `lem:reducibility-type-equiv`, `main.tex:1006-1045`) -/

private theorem reducible_term_equiv_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ : PTSCtx Srt} {M M' A : PTSTerm (MinimalSort Srt)},
      tauHeight S (embedCtx Γ) A ≤ n →
      Reducible S Γ M A →
      PTSHasType (minimalCompletion S) (embedCtx Γ) M' A →
      PTSBetaConv M M' →
      Reducible S Γ M' A
  | n, Γ, M, M', A, hn, hM, hM', hconv => by
    rcases hM.typing with ⟨s, hMt, hAs⟩
    cases s with
    | orig s₀ =>
      rw [reducible_base_iff hfunc hM.wf hM' hAs (Or.inl (by intro h; cases h))]
      rw [reducible_base_iff hfunc hM.wf hMt hAs (Or.inl (by intro h; cases h))] at hM
      rcases hM with ⟨M₁, A₁, hMr, hAr, hTy⟩
      have hconv1 : PTSBetaConv M' (PTSTerm.mapSort MinimalSort.orig M₁) :=
        .trans _ _ _ (.symm _ _ hconv) (PTSBetaConv.of_star hMr)
      rcases pts_beta_churchRosser hconv1 with ⟨D, hM'D, hM₁D⟩
      rcases ptsBetaStar_mapSort_inv hM₁D with ⟨M₂, rfl, hM₁₂⟩
      exact ⟨M₂, A₁, hM'D, hAr, pts_subject_reduction hTy hM₁₂⟩
    | tau =>
      rcases pts_top_sort_types hAs minimalCompletion_tau_topSort with ⟨s', rfl⟩ | ⟨B, C, rfl⟩
      · cases s' with
        | orig s₀ =>
          rw [reducible_base_iff hfunc hM.wf hM' hAs (Or.inr ⟨s₀, rfl⟩)]
          rw [reducible_base_iff hfunc hM.wf hMt hAs (Or.inr ⟨s₀, rfl⟩)] at hM
          rcases hM with ⟨M₁, A₁, hMr, hAr, hTy⟩
          have hconv1 : PTSBetaConv M' (PTSTerm.mapSort MinimalSort.orig M₁) :=
            .trans _ _ _ (.symm _ _ hconv) (PTSBetaConv.of_star hMr)
          rcases pts_beta_churchRosser hconv1 with ⟨D, hM'D, hM₁D⟩
          rcases ptsBetaStar_mapSort_inv hM₁D with ⟨M₂, rfl, hM₁₂⟩
          exact ⟨M₂, A₁, hM'D, hAr, pts_subject_reduction hTy hM₁₂⟩
        | tau =>
          rcases pts_inv_sort hAs with ⟨_, hax, _⟩
          exact (minimalCompletion_not_ax_tau _ hax).elim
      · cases n with
        | zero =>
          exact (not_pi_tau_of_tauHeight_eq_zero (Nat.le_zero.mp hn) hAs).elim
        | succ k =>
          rw [tauHeight_pi_of_tau hAs] at hn
          rcases pts_inv_pi hAs with ⟨s₁, s₂, _, hB, hC, _, _⟩
          rw [reducible_pi_tau_iff hfunc hM.wf hM' hAs]
          have hMf := (reducible_pi_tau_iff hfunc hM.wf hMt hAs).mp hM
          intro Δ ρ hwfΔ hρ N hN
          have hwfΔ' : PTSWF (minimalCompletion S) (embedCtx Δ) := pts_wf_to_completion hwfΔ
          have hρ' := ptsRenTyped_embedCtx hρ
          have hNty := hN.typing.choose_spec.1
          have hApp := hMf Δ ρ hwfΔ hρ N hN
          have hM'r : PTSHasType (minimalCompletion S) (embedCtx Δ) (PTSTerm.ren ρ M')
              (.pi (PTSTerm.ren ρ B) (PTSTerm.ren (PTSTerm.upRen ρ) C)) :=
            pts_typing_ren hM' hwfΔ' hρ'
          have hApp' : PTSHasType (minimalCompletion S) (embedCtx Δ)
              (.app (PTSTerm.ren ρ M') N)
              (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C)) := .app hM'r hNty
          have hhSub := tauHeight_subst0_ren_upRen hfunc hB hC hwfΔ hρ hNty
          exact reducible_term_equiv_aux hfunc k (by omega) hApp hApp'
            ((hconv.ren ρ).app (.refl _))

/-- **Term-equivalence invariance of reducibility** (`lem:reducibility-term-equiv`,
Section 5.3, `main.tex:1006-1009`): if `Red_Γ(M, A)`, `Γ ⊢_{λS*} M' : A`, and `M ≡_β M'`,
then `Red_Γ(M', A)`. -/
theorem reducible_term_equiv (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {M M' A : PTSTerm (MinimalSort Srt)} (hM : Reducible S Γ M A)
    (hM' : PTSHasType (minimalCompletion S) (embedCtx Γ) M' A) (hconv : PTSBetaConv M M') :
    Reducible S Γ M' A :=
  reducible_term_equiv_aux hfunc (tauHeight S (embedCtx Γ) A) (le_refl _) hM hM' hconv

private theorem reducible_type_equiv_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ : PTSCtx Srt} {M A A' : PTSTerm (MinimalSort Srt)} {s' : MinimalSort Srt},
      tauHeight S (embedCtx Γ) A ≤ n →
      Reducible S Γ M A →
      PTSHasType (minimalCompletion S) (embedCtx Γ) A' (.sort s') →
      PTSBetaConv A A' →
      Reducible S Γ M A'
  | n, Γ, M, A, A', s', hn, hM, hA', hconv => by
    rcases hM.typing with ⟨s, hMt, hAs⟩
    have hs : s = s' := completion_sort_eq_of_conv hfunc hAs hA' hconv
    subst hs
    have hMt' : PTSHasType (minimalCompletion S) (embedCtx Γ) M A' := .conv hMt hA' hconv
    cases s with
    | orig s₀ =>
      rw [reducible_base_iff hfunc hM.wf hMt' hA' (Or.inl (by intro h; cases h))]
      rw [reducible_base_iff hfunc hM.wf hMt hAs (Or.inl (by intro h; cases h))] at hM
      rcases hM with ⟨M₁, A₁, hMr, hAr, hTy⟩
      have hconv1 : PTSBetaConv A' (PTSTerm.mapSort MinimalSort.orig A₁) :=
        .trans _ _ _ (.symm _ _ hconv) (PTSBetaConv.of_star hAr)
      rcases pts_beta_churchRosser hconv1 with ⟨D, hA'D, hA₁D⟩
      rcases ptsBetaStar_mapSort_inv hA₁D with ⟨A₂, rfl, hA₁₂⟩
      refine ⟨M₁, A₂, hMr, hA'D, ?_⟩
      rcases ptsIsGammaType_iff.mp (pts_correctness_of_types hTy) with ⟨_, ⟨t, hA₁t⟩ | ⟨t, rfl⟩⟩
      · exact .conv hTy (pts_subject_reduction hA₁t hA₁₂) (PTSBetaConv.of_star hA₁₂)
      · rw [pts_betaStar_sort_inv hA₁₂]; exact hTy
    | tau =>
      rcases pts_top_sort_types hAs minimalCompletion_tau_topSort with ⟨s₁, rfl⟩ | ⟨B, C, rfl⟩
      · cases s₁ with
        | orig s₀ =>
          rcases pts_top_sort_types hA' minimalCompletion_tau_topSort with
            ⟨s₂, rfl⟩ | ⟨B', C', rfl⟩
          · have hEq := pts_betaConv_sort_inj hconv
            subst hEq
            exact hM
          · exact (pts_betaConv_sort_ne_pi hconv).elim
        | tau =>
          rcases pts_inv_sort hAs with ⟨_, hax, _⟩
          exact (minimalCompletion_not_ax_tau _ hax).elim
      · rcases pts_top_sort_types hA' minimalCompletion_tau_topSort with
          ⟨s₂, rfl⟩ | ⟨B', C', rfl⟩
        · exact (pts_betaConv_sort_ne_pi (.symm _ _ hconv)).elim
        · cases n with
          | zero =>
            exact (not_pi_tau_of_tauHeight_eq_zero (Nat.le_zero.mp hn) hAs).elim
          | succ k =>
            rw [tauHeight_pi_of_tau hAs] at hn
            rcases pts_product_compatibility hconv with ⟨hBB', hCC'⟩
            rcases pts_inv_pi hAs with ⟨s₁, s₂, _, hB, hC, _, _⟩
            rcases pts_inv_pi hA' with ⟨s₁', s₂', _, hB', hC', _, _⟩
            rw [reducible_pi_tau_iff hfunc hM.wf hMt' hA']
            have hMf := (reducible_pi_tau_iff hfunc hM.wf hMt hAs).mp hM
            intro Δ ρ hwfΔ hρ N hN'
            have hwfΔ' : PTSWF (minimalCompletion S) (embedCtx Δ) := pts_wf_to_completion hwfΔ
            have hρ' := ptsRenTyped_embedCtx hρ
            have hBr : PTSHasType (minimalCompletion S) (embedCtx Δ) (PTSTerm.ren ρ B) (.sort s₁) :=
              pts_typing_ren hB hwfΔ' hρ'
            have hB'r : PTSHasType (minimalCompletion S) (embedCtx Δ) (PTSTerm.ren ρ B')
                (.sort s₁') :=
              pts_typing_ren hB' hwfΔ' hρ'
            have hCr : PTSHasType (minimalCompletion S) (PTSTerm.ren ρ B :: embedCtx Δ)
                (PTSTerm.ren (PTSTerm.upRen ρ) C) (.sort s₂) :=
              pts_typing_ren hC (.decl hBr) (ptsRenTyped_up hρ')
            have hC'r : PTSHasType (minimalCompletion S) (PTSTerm.ren ρ B' :: embedCtx Δ)
                (PTSTerm.ren (PTSTerm.upRen ρ) C') (.sort s₂') :=
              pts_typing_ren hC' (.decl hB'r) (ptsRenTyped_up hρ')
            have hhB' : tauHeight S (embedCtx Δ) (PTSTerm.ren ρ B') =
                tauHeight S (embedCtx Γ) B := by
              rw [tauHeight_betaConv hfunc hB'r hBr (.symm _ _ (hBB'.ren ρ)),
                tauHeight_ren hfunc hB hwfΔ' hρ']
            have hN : Reducible S Δ N (PTSTerm.ren ρ B) :=
              reducible_type_equiv_aux hfunc k (by omega) hN' hBr (.symm _ _ (hBB'.ren ρ))
            have hNty : PTSHasType (minimalCompletion S) (embedCtx Δ) N (PTSTerm.ren ρ B) :=
              hN.typing.choose_spec.1
            have hN'ty : PTSHasType (minimalCompletion S) (embedCtx Δ) N (PTSTerm.ren ρ B') :=
              hN'.typing.choose_spec.1
            have hApp := hMf Δ ρ hwfΔ hρ N hN
            have hSubC' : PTSHasType (minimalCompletion S) (embedCtx Δ)
                (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C')) (.sort s₂') :=
              pts_typing_subst0 hC'r hN'ty
            have hhSub : tauHeight S (embedCtx Δ)
                (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) C)) =
                tauHeight S (B :: embedCtx Γ) C := by
              rw [tauHeight_subst0 hfunc hCr hNty,
                tauHeight_ren hfunc hC (.decl hBr) (ptsRenTyped_up hρ')]
            exact reducible_type_equiv_aux hfunc k (by omega) hApp hSubC'
              (PTSBetaConv.subst0 (.refl N) (hCC'.ren (PTSTerm.upRen ρ)))

/-- **Type-equivalence invariance of reducibility** (`lem:reducibility-type-equiv`,
Section 5.3, `main.tex:1025-1028`): if `Red_Γ(M, A)`, `Γ ⊢_{λS*} A' : s`, and `A ≡_β A'`,
then `Red_Γ(M, A')`. -/
theorem reducible_type_equiv (hfunc : S.IsFunctional) {Γ : PTSCtx Srt}
    {M A A' : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
    (hM : Reducible S Γ M A)
    (hA' : PTSHasType (minimalCompletion S) (embedCtx Γ) A' (.sort s))
    (hconv : PTSBetaConv A A') :
    Reducible S Γ M A' :=
  reducible_type_equiv_aux hfunc (tauHeight S (embedCtx Γ) A) (le_refl _) hM hA' hconv

/-! ### Reducible Substitutions and Main Reducibility Lemma
(`lem:completion-reducible`, `main.tex:1049-1058`, Appendix `main.tex:1275-1369`) -/

/-- A substitution `σ` is reducible from `Γ` (in `λS*`) to `Γ'` (in `λS`) when every declaration
`(x : A) ∈ Γ` satisfies `Red_{Γ'}(σ(x), σ(A))` (`main.tex:1049-1053`). -/
def ReducibleSubst (S : PTSSpec Srt) (Γ' : PTSCtx Srt)
    (σ : ℕ → PTSTerm (MinimalSort Srt)) (Γ : PTSCtx (MinimalSort Srt)) : Prop :=
  PTSWF S Γ' ∧ ∀ i A, ptsCtxLookup Γ i A → Reducible S Γ' (σ i) (PTSTerm.subst σ A)

/-- Unfolding characterization of `ReducibleSubst`. -/
theorem reducibleSubst_iff {Γ' : PTSCtx Srt} {σ : ℕ → PTSTerm (MinimalSort Srt)}
    {Γ : PTSCtx (MinimalSort Srt)} :
    ReducibleSubst S Γ' σ Γ ↔
      PTSWF S Γ' ∧ ∀ i A, ptsCtxLookup Γ i A → Reducible S Γ' (σ i) (PTSTerm.subst σ A) :=
  Iff.rfl

/-- Every reducible substitution is a well-typed substitution in `λS*`. -/
private theorem reducibleSubst_typed {Γ' : PTSCtx Srt} {σ : ℕ → PTSTerm (MinimalSort Srt)}
    {Γ : PTSCtx (MinimalSort Srt)} (hσ : ReducibleSubst S Γ' σ Γ) :
    PTSSubstTyped (minimalCompletion S) Γ (embedCtx Γ') σ := by
  rw [ptsSubstTyped_iff]
  intro i A hlook
  exact (hσ.2 i A hlook).typing.choose_spec.1

/-- Extending a reducible substitution by a fresh `λS`-variable `x : A'` when
`σ(A) ⟶_β* A'` and `Γ' ⊢_{λS} A' : a` (Appendix `main.tex:1330-1331`, `1354-1355`). -/
private theorem reducibleSubst_up_orig (hfunc : S.IsFunctional) {Γ' : PTSCtx Srt}
    {σ : ℕ → PTSTerm (MinimalSort Srt)} {Γ : PTSCtx (MinimalSort Srt)}
    {A : PTSTerm (MinimalSort Srt)} {A' : PTSTerm Srt} {a : Srt}
    (hσ : ReducibleSubst S Γ' σ Γ)
    (hA : PTSHasType (minimalCompletion S) Γ A (.sort (.orig a)))
    (hA' : PTSHasType S Γ' A' (.sort a))
    (hAred : PTSBetaStar (PTSTerm.subst σ A) (PTSTerm.mapSort MinimalSort.orig A')) :
    ReducibleSubst S (A' :: Γ') (PTSTerm.upSubst σ) (A :: Γ) := by
  have hwf' : PTSWF S (A' :: Γ') := .decl hA'
  refine ⟨hwf', ?_⟩
  intro i T hlook
  cases i with
  | zero =>
    rw [ptsCtxLookup_cons_zero_iff] at hlook
    subst hlook
    rw [PTSTerm.subst_upSubst_shift1, PTSTerm.upSubst_zero]
    have hwfStar' : PTSWF (minimalCompletion S) (embedCtx (A' :: Γ')) :=
      pts_wf_to_completion hwf'
    have hσA : PTSHasType (minimalCompletion S) (embedCtx Γ')
        (PTSTerm.subst σ A) (.sort (.orig a)) :=
      pts_typing_subst hA (pts_wf_to_completion hσ.1) (reducibleSubst_typed hσ)
    have hσA' : PTSHasType (minimalCompletion S) (embedCtx (A' :: Γ'))
        (PTSTerm.shift 1 (PTSTerm.subst σ A)) (.sort (.orig a)) :=
      pts_typing_shift1 hσA hwfStar'
    have hVar0_S : PTSHasType S (A' :: Γ') (.var 0) (PTSTerm.shift 1 A') :=
      .var hwf' (ptsCtxLookup_zero Γ' A')
    have hVar0_star : PTSHasType (minimalCompletion S) (embedCtx (A' :: Γ'))
        (.var 0) (PTSTerm.shift 1 (PTSTerm.subst σ A)) := by
      have h0 := pts_typing_to_completion hVar0_S
      rw [PTSTerm.mapSort_shift] at h0
      exact .conv h0 hσA' (.symm _ _ (PTSBetaConv.of_star (hAred.ren (· + 1))))
    rw [reducible_base_iff hfunc hwf' hVar0_star hσA' (Or.inl (by intro h; cases h))]
    refine ⟨.var 0, PTSTerm.shift 1 A', .refl, ?_, hVar0_S⟩
    rw [PTSTerm.mapSort_shift]
    exact hAred.ren (· + 1)
  | succ n =>
    rw [ptsCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    rw [PTSTerm.subst_upSubst_shift1]
    exact reducible_ren hfunc (hσ.2 n C hC) hwf' (ptsRenTyped_shift1 Γ' A')

/-- Extending a renamed reducible substitution by a reducible argument `N` (Appendix
`main.tex:1336-1340`). -/
private theorem reducibleSubst_cons_ren (hfunc : S.IsFunctional) {Γ' Δ : PTSCtx Srt} {ρ : ℕ → ℕ}
    {σ : ℕ → PTSTerm (MinimalSort Srt)} {Γ : PTSCtx (MinimalSort Srt)}
    {A N : PTSTerm (MinimalSort Srt)}
    (hσ : ReducibleSubst S Γ' σ Γ) (hwfΔ : PTSWF S Δ) (hρ : PTSRenTyped Γ' Δ ρ)
    (hN : Reducible S Δ N (PTSTerm.ren ρ (PTSTerm.subst σ A))) :
    ReducibleSubst S Δ (PTSTerm.consSubst N (fun i ↦ PTSTerm.ren ρ (σ i))) (A :: Γ) := by
  refine ⟨hwfΔ, ?_⟩
  intro i T hlook
  cases i with
  | zero =>
    rw [ptsCtxLookup_cons_zero_iff] at hlook
    subst hlook
    have hEq : PTSTerm.subst (PTSTerm.consSubst N (fun i ↦ PTSTerm.ren ρ (σ i)))
        (PTSTerm.shift 1 A) = PTSTerm.ren ρ (PTSTerm.subst σ A) := by
      rw [PTSTerm.shift_eq_ren, PTSTerm.subst_ren, PTSTerm.ren_subst]; rfl
    rw [hEq]
    exact hN
  | succ n =>
    rw [ptsCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    have hEq : PTSTerm.subst (PTSTerm.consSubst N (fun i ↦ PTSTerm.ren ρ (σ i)))
        (PTSTerm.shift 1 C) = PTSTerm.ren ρ (PTSTerm.subst σ C) := by
      rw [PTSTerm.shift_eq_ren, PTSTerm.subst_ren, PTSTerm.ren_subst]; rfl
    rw [hEq]
    exact reducible_ren hfunc (hσ.2 n C hC) hwfΔ hρ

/-- Auxiliary identity:
`subst (consSubst N (ren ρ ∘ σ)) t = subst0 N (ren (upRen ρ) (subst (upSubst σ) t))`. -/
private theorem subst_cons_ren_eq (N : PTSTerm (MinimalSort Srt)) (ρ : ℕ → ℕ)
    (σ : ℕ → PTSTerm (MinimalSort Srt)) (t : PTSTerm (MinimalSort Srt)) :
    PTSTerm.subst (PTSTerm.consSubst N (fun i ↦ PTSTerm.ren ρ (σ i))) t =
      PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) (PTSTerm.subst (PTSTerm.upSubst σ) t)) := by
  rw [PTSTerm.subst0_eq_subst, PTSTerm.ren_subst, PTSTerm.subst_subst]
  apply PTSTerm.subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ n =>
    rw [PTSTerm.consSubst_succ, PTSTerm.upSubst_succ, PTSTerm.shift_eq_ren, PTSTerm.ren_comp,
      PTSTerm.subst_ren]
    rw [PTSTerm.ren_eq_subst]
    apply PTSTerm.subst_congr
    intro j; rfl

/-- **Main Reducibility Lemma** (`lem:completion-reducible`, Section 5.3, `main.tex:1054-1058`,
Appendix `main.tex:1275-1369`): if `Γ ⊢_{λS*} M : A : s` and `σ` is a reducible substitution
from `Γ` to `Γ'`, then `Red_{Γ'}(σ(M), σ(A))`. -/
theorem completion_reducible (hfunc : S.IsFunctional)
    {Γ : PTSCtx (MinimalSort Srt)} {M A : PTSTerm (MinimalSort Srt)} {s : MinimalSort Srt}
    (hM : PTSHasType (minimalCompletion S) Γ M A)
    (hA : PTSHasType (minimalCompletion S) Γ A (.sort s)) :
    ∀ {Γ' : PTSCtx Srt} {σ : ℕ → PTSTerm (MinimalSort Srt)},
      ReducibleSubst S Γ' σ Γ →
      Reducible S Γ' (PTSTerm.subst σ M) (PTSTerm.subst σ A) := by
  induction hM using PTSHasType.ind generalizing s with
  | var _ hlook =>
    intro Γ' σ hσ
    exact hσ.2 _ _ hlook
  | @sort Γ s₁ s₂ _ hax =>
    intro Γ' σ hσ
    cases s₂ with
    | tau =>
      rcases pts_inv_sort hA with ⟨s', hax', _⟩
      exact (minimalCompletion_not_ax_tau s' hax').elim
    | orig b =>
      rcases minimalCompletion_ax_orig_iff.mp hax with ⟨a, rfl, haxS⟩
      have hM' : PTSHasType (minimalCompletion S) (embedCtx Γ')
          (.sort (.orig a)) (.sort (.orig b)) := .sort (pts_wf_to_completion hσ.1) haxS
      have hA' : PTSHasType (minimalCompletion S) (embedCtx Γ')
          (.sort (.orig b)) (.sort s) :=
        pts_typing_subst hA (pts_wf_to_completion hσ.1) (reducibleSubst_typed hσ)
      rw [PTSTerm.subst_sort, PTSTerm.subst_sort,
        reducible_base_iff hfunc hσ.1 hM' hA' (Or.inr ⟨b, rfl⟩)]
      exact ⟨.sort a, .sort b, .refl, .refl, .sort hσ.1 haxS⟩
  | @pi Γ U V s₁ s₂ s₃ hU hV hr ihU ihV =>
    intro Γ' σ hσ
    cases s₃ with
    | tau =>
      rcases pts_inv_sort hA with ⟨s', hax', _⟩
      exact (minimalCompletion_not_ax_tau s' hax').elim
    | orig c =>
      rcases minimalCompletion_rule_orig_iff.mp hr with ⟨a, b, rfl, rfl, hrS⟩
      rcases minimalCompletion_exists_ax a with ⟨ta, haxa⟩
      rcases minimalCompletion_exists_ax b with ⟨tb, haxb⟩
      have hRU := ihU (.sort (pts_wf_of_hasType hU) haxa) hσ
      have hUty : PTSHasType (minimalCompletion S) (embedCtx Γ')
          (PTSTerm.subst σ U) (.sort (.orig a)) :=
        pts_typing_subst hU (pts_wf_to_completion hσ.1) (reducibleSubst_typed hσ)
      have hSorta : PTSHasType (minimalCompletion S) (embedCtx Γ')
          (.sort (.orig a)) (.sort ta) := .sort (pts_wf_to_completion hσ.1) haxa
      rw [PTSTerm.subst_sort,
        reducible_base_iff hfunc hσ.1 hUty hSorta (Or.inr ⟨a, rfl⟩)] at hRU
      rcases hRU with ⟨U', S₁', hUred, hS₁red, hU'ty⟩
      have hS₁eq : S₁' = .sort a :=
        PTSTerm.mapSort_injective minimalSort_orig_inj (pts_betaStar_sort_inv hS₁red)
      subst hS₁eq
      have hσ' := reducibleSubst_up_orig hfunc hσ hU hU'ty hUred
      have hRV := ihV (.sort (pts_wf_of_hasType hV) haxb) hσ'
      have hVty : PTSHasType (minimalCompletion S) (embedCtx (U' :: Γ'))
          (PTSTerm.subst (PTSTerm.upSubst σ) V) (.sort (.orig b)) :=
        pts_typing_subst hV (pts_wf_to_completion hσ'.1) (reducibleSubst_typed hσ')
      have hSortb : PTSHasType (minimalCompletion S) (embedCtx (U' :: Γ'))
          (.sort (.orig b)) (.sort tb) := .sort (pts_wf_to_completion hσ'.1) haxb
      rw [PTSTerm.subst_sort,
        reducible_base_iff hfunc hσ'.1 hVty hSortb (Or.inr ⟨b, rfl⟩)] at hRV
      rcases hRV with ⟨V', S₂', hVred, hS₂red, hV'ty⟩
      have hS₂eq : S₂' = .sort b :=
        PTSTerm.mapSort_injective minimalSort_orig_inj (pts_betaStar_sort_inv hS₂red)
      subst hS₂eq
      have hPiS : PTSHasType S Γ' (.pi U' V') (.sort c) := .pi hU'ty hV'ty hrS
      have hPiStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
          (PTSTerm.subst σ (.pi U V)) (.sort (.orig c)) :=
        pts_typing_subst (.pi hU hV hr) (pts_wf_to_completion hσ.1) (reducibleSubst_typed hσ)
      have hSortc : PTSHasType (minimalCompletion S) (embedCtx Γ')
          (.sort (.orig c)) (.sort s) :=
        pts_typing_subst hA (pts_wf_to_completion hσ.1) (reducibleSubst_typed hσ)
      rw [PTSTerm.subst_sort, reducible_base_iff hfunc hσ.1 hPiStar hSortc (Or.inr ⟨c, rfl⟩)]
      exact ⟨.pi U' V', .sort c, hUred.pi hVred, .refl, hPiS⟩
  | @lam Γ U M₀ V s₀ hM₀ hPi ihM₀ ihPi =>
    intro Γ' σ hσ
    have hs : s₀ = s := pts_betaConv_sort_inj
      (pts_uniqueness_of_types (minimalCompletion_isFunctional hfunc) hPi hA)
    subst hs
    rcases pts_inv_pi hPi with ⟨s₁, s₂, s₃, hU, hV, hr, hconvS⟩
    have hs₃ : s₃ = s₀ := pts_betaConv_sort_inj hconvS
    subst hs₃
    have hwfStar : PTSWF (minimalCompletion S) (embedCtx Γ') := pts_wf_to_completion hσ.1
    have hσt := reducibleSubst_typed hσ
    have hLamStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
        (PTSTerm.subst σ (.lam U M₀)) (PTSTerm.subst σ (.pi U V)) :=
      pts_typing_subst (.lam hM₀ hPi) hwfStar hσt
    have hPiStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
        (PTSTerm.subst σ (.pi U V)) (.sort s₃) :=
      pts_typing_subst hPi hwfStar hσt
    cases s₃ with
    | tau =>
      rw [PTSTerm.subst_lam, PTSTerm.subst_pi] at hLamStar ⊢
      rw [PTSTerm.subst_pi] at hPiStar
      rw [reducible_pi_tau_iff hfunc hσ.1 hLamStar hPiStar]
      intro Δ ρ hwfΔ hρ N hN
      have hσ' := reducibleSubst_cons_ren hfunc hσ hwfΔ hρ hN
      have hRed := ihM₀ hV hσ'
      rw [subst_cons_ren_eq N ρ σ M₀, subst_cons_ren_eq N ρ σ V] at hRed
      have hLamR : PTSHasType (minimalCompletion S) (embedCtx Δ)
          (.lam (PTSTerm.ren ρ (PTSTerm.subst σ U))
            (PTSTerm.ren (PTSTerm.upRen ρ) (PTSTerm.subst (PTSTerm.upSubst σ) M₀)))
          (.pi (PTSTerm.ren ρ (PTSTerm.subst σ U))
            (PTSTerm.ren (PTSTerm.upRen ρ) (PTSTerm.subst (PTSTerm.upSubst σ) V))) :=
        pts_typing_ren hLamStar (pts_wf_to_completion hwfΔ) (ptsRenTyped_embedCtx hρ)
      have hAppTy : PTSHasType (minimalCompletion S) (embedCtx Δ)
          (.app (.lam (PTSTerm.ren ρ (PTSTerm.subst σ U))
            (PTSTerm.ren (PTSTerm.upRen ρ) (PTSTerm.subst (PTSTerm.upSubst σ) M₀))) N)
          (PTSTerm.subst0 N
            (PTSTerm.ren (PTSTerm.upRen ρ) (PTSTerm.subst (PTSTerm.upSubst σ) V))) :=
        .app hLamR hN.typing.choose_spec.1
      have hBeta : PTSBetaConv
          (PTSTerm.subst0 N (PTSTerm.ren (PTSTerm.upRen ρ) (PTSTerm.subst (PTSTerm.upSubst σ) M₀)))
          (.app (.lam (PTSTerm.ren ρ (PTSTerm.subst σ U))
            (PTSTerm.ren (PTSTerm.upRen ρ) (PTSTerm.subst (PTSTerm.upSubst σ) M₀))) N) :=
        .symm _ _ (.rel _ _ (.beta _ _ _))
      exact reducible_term_equiv hfunc hRed hAppTy hBeta
    | orig c =>
      rcases minimalCompletion_rule_orig_iff.mp hr with ⟨a, b, rfl, rfl, hrS⟩
      rcases minimalCompletion_exists_ax c with ⟨tc, haxc⟩
      have hRPi := ihPi (.sort (pts_wf_of_hasType hPi) haxc) hσ
      have hSortc : PTSHasType (minimalCompletion S) (embedCtx Γ')
          (.sort (.orig c)) (.sort tc) := .sort hwfStar haxc
      rw [PTSTerm.subst_sort,
        reducible_base_iff hfunc hσ.1 hPiStar hSortc (Or.inr ⟨c, rfl⟩)] at hRPi
      rcases hRPi with ⟨P', Sc', hPred, hScred, hP'ty⟩
      have hSceq : Sc' = .sort c :=
        PTSTerm.mapSort_injective minimalSort_orig_inj (pts_betaStar_sort_inv hScred)
      subst hSceq
      rw [PTSTerm.subst_pi] at hPred
      rcases pts_betaStar_pi_inv hPred with ⟨U₁, V₁, hPeq, hUred, hVred⟩
      cases P' with
      | pi U' V' =>
        rw [PTSTerm.mapSort_pi] at hPeq
        injection hPeq with hUeq hVeq
        subst hUeq; subst hVeq
        rcases pts_inv_pi hP'ty with ⟨a', b', c', hU'ty, hV'ty, hr', hconvC⟩
        have hc' : c' = c := pts_betaConv_sort_inj hconvC
        subst hc'
        have ha' : a' = a := by
          have h1 : PTSHasType (minimalCompletion S) (embedCtx Γ')
              (PTSTerm.mapSort MinimalSort.orig U') (.sort (.orig a')) :=
            pts_typing_to_completion hU'ty
          have h2 : PTSHasType (minimalCompletion S) (embedCtx Γ')
              (PTSTerm.mapSort MinimalSort.orig U') (.sort (.orig a)) :=
            pts_subject_reduction (pts_typing_subst hU hwfStar hσt) hUred
          exact minimalSort_orig_inj
            (pts_betaConv_sort_inj
              (pts_uniqueness_of_types (minimalCompletion_isFunctional hfunc) h1 h2))
        subst ha'
        have hσ' := reducibleSubst_up_orig hfunc hσ hU hU'ty hUred
        have hRM₀ := ihM₀ hV hσ'
        have hM₀Star : PTSHasType (minimalCompletion S) (embedCtx (U' :: Γ'))
            (PTSTerm.subst (PTSTerm.upSubst σ) M₀) (PTSTerm.subst (PTSTerm.upSubst σ) V) :=
          pts_typing_subst hM₀ (pts_wf_to_completion hσ'.1) (reducibleSubst_typed hσ')
        have hVStar : PTSHasType (minimalCompletion S) (embedCtx (U' :: Γ'))
            (PTSTerm.subst (PTSTerm.upSubst σ) V) (.sort (.orig b)) :=
          pts_typing_subst hV (pts_wf_to_completion hσ'.1) (reducibleSubst_typed hσ')
        rw [reducible_base_iff hfunc hσ'.1 hM₀Star hVStar (Or.inl (by intro h; cases h))] at hRM₀
        rcases hRM₀ with ⟨M₀', V'', hM₀red, hVred₂, hM₀'ty⟩
        have hVconv : PTSBetaConv (PTSTerm.mapSort MinimalSort.orig V')
            (PTSTerm.mapSort MinimalSort.orig V'') :=
          .trans _ _ _ (.symm _ _ (PTSBetaConv.of_star hVred)) (PTSBetaConv.of_star hVred₂)
        rcases pts_beta_churchRosser hVconv with ⟨D, hV'D, hV''D⟩
        rcases ptsBetaStar_mapSort_inv hV'D with ⟨V''', rfl, hV'₃⟩
        have hV''₃ : PTSBetaStar V'' V''' := ptsBetaStar_mapSort_reflect hV''D
        have hV'''ty : PTSHasType S (U' :: Γ') V''' (.sort b') :=
          pts_subject_reduction hV'ty hV'₃
        have hM₀''' : PTSHasType S (U' :: Γ') M₀' V''' :=
          .conv hM₀'ty hV'''ty (PTSBetaConv.of_star hV''₃)
        have hPi''' : PTSHasType S Γ' (.pi U' V''') (.sort c') := .pi hU'ty hV'''ty hr'
        have hLamS : PTSHasType S Γ' (.lam U' M₀') (.pi U' V''') := .lam hM₀''' hPi'''
        rw [reducible_base_iff hfunc hσ.1 hLamStar hPiStar (Or.inl (by intro h; cases h))]
        refine ⟨.lam U' M₀', .pi U' V''', ?_, ?_, hLamS⟩
        · exact hUred.lam hM₀red
        · exact hUred.pi (hVred.trans (ptsBetaStar_mapSort MinimalSort.orig hV'₃))
      | sort _ => simp at hPeq
      | var _ => simp at hPeq
      | app _ _ => simp at hPeq
      | lam _ _ => simp at hPeq
  | @app Γ M₁ M₂ U V hM₁ hM₂ ihM₁ ihM₂ =>
    intro Γ' σ hσ
    rcases ptsIsGammaType_iff.mp (pts_correctness_of_types hM₁) with ⟨_, ⟨s₃, hPi⟩ | ⟨_, hC⟩⟩
    · rcases pts_inv_pi hPi with ⟨s₁, s₂, s₃', hU, hV, hr, hconvS⟩
      have hs₃ : s₃' = s₃ := pts_betaConv_sort_inj hconvS
      subst hs₃
      have hRM₁ := ihM₁ hPi hσ
      have hRM₂ := ihM₂ hU hσ
      have hwfStar : PTSWF (minimalCompletion S) (embedCtx Γ') := pts_wf_to_completion hσ.1
      have hσt := reducibleSubst_typed hσ
      cases s₃' with
      | tau =>
        have hPiStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
            (.pi (PTSTerm.subst σ U) (PTSTerm.subst (PTSTerm.upSubst σ) V)) (.sort .tau) :=
          pts_typing_subst hPi hwfStar hσt
        rw [PTSTerm.subst_pi] at hRM₁
        rw [PTSTerm.subst_app, PTSTerm.subst_subst0]
        exact reducible_pi_tau_app hfunc hPiStar hRM₁ hRM₂
      | orig c =>
        rcases minimalCompletion_rule_orig_iff.mp hr with ⟨a, b, rfl, rfl, hrS⟩
        have hM₁Star : PTSHasType (minimalCompletion S) (embedCtx Γ')
            (PTSTerm.subst σ M₁) (PTSTerm.subst σ (.pi U V)) :=
          pts_typing_subst hM₁ hwfStar hσt
        have hPiStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
            (PTSTerm.subst σ (.pi U V)) (.sort (.orig c)) :=
          pts_typing_subst hPi hwfStar hσt
        have hM₂Star : PTSHasType (minimalCompletion S) (embedCtx Γ')
            (PTSTerm.subst σ M₂) (PTSTerm.subst σ U) :=
          pts_typing_subst hM₂ hwfStar hσt
        have hUStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
            (PTSTerm.subst σ U) (.sort (.orig a)) :=
          pts_typing_subst hU hwfStar hσt
        rw [reducible_base_iff hfunc hσ.1 hM₁Star hPiStar (Or.inl (by intro h; cases h))] at hRM₁
        rw [reducible_base_iff hfunc hσ.1 hM₂Star hUStar (Or.inl (by intro h; cases h))] at hRM₂
        rcases hRM₁ with ⟨M₁', P', hM₁red, hPred, hM₁'ty⟩
        rcases hRM₂ with ⟨M₂', U'', hM₂red, hUred₂, hM₂'ty⟩
        rw [PTSTerm.subst_pi] at hPred
        rcases pts_betaStar_pi_inv hPred with ⟨U₁, V₁, hPeq, hUred₁, hVred₁⟩
        cases P' with
        | pi U' V' =>
          rw [PTSTerm.mapSort_pi] at hPeq
          injection hPeq with hUeq hVeq
          subst hUeq; subst hVeq
          have hUconv : PTSBetaConv (PTSTerm.mapSort MinimalSort.orig U')
              (PTSTerm.mapSort MinimalSort.orig U'') :=
            .trans _ _ _ (.symm _ _ (PTSBetaConv.of_star hUred₁)) (PTSBetaConv.of_star hUred₂)
          rcases pts_beta_churchRosser hUconv with ⟨D, hU'D, hU''D⟩
          rcases ptsBetaStar_mapSort_inv hU'D with ⟨U''', rfl, hU'₃⟩
          have hU''₃ : PTSBetaStar U'' U''' := ptsBetaStar_mapSort_reflect hU''D
          rcases ptsIsGammaType_iff.mp (pts_correctness_of_types hM₁'ty) with
            ⟨_, ⟨t₃, hP't⟩ | ⟨_, hC'⟩⟩
          · rcases pts_inv_pi hP't with ⟨t₁, t₂, t₃', hU't, hV't, hrt, _⟩
            have hU'''t : PTSHasType S Γ' U''' (.sort t₁) := pts_subject_reduction hU't hU'₃
            have hcc : PTSCtxConv (U' :: Γ') (U''' :: Γ') :=
              .cons (PTSBetaConv.of_star hU'₃) (ptsCtxConv_refl Γ')
            have hV't₃ : PTSHasType S (U''' :: Γ') V' (.sort t₂) :=
              pts_typing_ctx_conv hV't (.decl hU'''t) hcc
            have hPi'''t : PTSHasType S Γ' (.pi U''' V') (.sort t₃') := .pi hU'''t hV't₃ hrt
            have hM₁''' : PTSHasType S Γ' M₁' (.pi U''' V') :=
              .conv hM₁'ty hPi'''t ((PTSBetaConv.of_star hU'₃).pi (.refl _))
            have hM₂''' : PTSHasType S Γ' M₂' U''' :=
              .conv hM₂'ty hU'''t (PTSBetaConv.of_star hU''₃)
            have hAppS : PTSHasType S Γ' (.app M₁' M₂') (PTSTerm.subst0 M₂' V') :=
              .app hM₁''' hM₂'''
            have hAppStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
                (PTSTerm.subst σ (.app M₁ M₂)) (PTSTerm.subst σ (PTSTerm.subst0 M₂ V)) :=
              pts_typing_subst (.app hM₁ hM₂) hwfStar hσt
            have hSubStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
                (PTSTerm.subst σ (PTSTerm.subst0 M₂ V)) (.sort (.orig b)) :=
              pts_typing_subst (pts_typing_subst0 hV hM₂) hwfStar hσt
            rw [reducible_base_iff hfunc hσ.1 hAppStar hSubStar (Or.inl (by intro h; cases h))]
            refine ⟨.app M₁' M₂', PTSTerm.subst0 M₂' V', hM₁red.app hM₂red, ?_, hAppS⟩
            rw [PTSTerm.subst_subst0, PTSTerm.mapSort_subst0]
            exact PTSBetaStar.subst0 hM₂red hVred₁
          · cases hC'
        | sort _ => simp at hPeq
        | var _ => simp at hPeq
        | app _ _ => simp at hPeq
        | lam _ _ => simp at hPeq
    · cases hC
  | @conv Γ M₀ U V s' hM₀ hV hconv ihM₀ _ =>
    intro Γ' σ hσ
    have hUs : ∃ sU, PTSHasType (minimalCompletion S) Γ U (.sort sU) := by
      rcases ptsIsGammaType_iff.mp (pts_correctness_of_types hM₀) with ⟨hwf, ⟨sU, hsU⟩ | ⟨sU, rfl⟩⟩
      · exact ⟨sU, hsU⟩
      · cases sU with
        | orig a =>
          rcases minimalCompletion_exists_ax a with ⟨sU', hax⟩
          exact ⟨sU', .sort hwf hax⟩
        | tau =>
          exact (not_betaConv_tau_of_typed hV (.symm _ _ hconv)).elim
    rcases hUs with ⟨sU, hUsU⟩
    have hRM := ihM₀ hUsU hσ
    have hVStar : PTSHasType (minimalCompletion S) (embedCtx Γ')
        (PTSTerm.subst σ V) (.sort s) :=
      pts_typing_subst hA (pts_wf_to_completion hσ.1) (reducibleSubst_typed hσ)
    exact reducible_type_equiv hfunc hRM hVStar (hconv.subst σ)

/-- The identity substitution is reducible from `embedCtx Γ` to `Γ` whenever `WF_{λS}(Γ)`. -/
private theorem reducibleSubst_id (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} (hwf : PTSWF S Γ) :
    ReducibleSubst S Γ .var (embedCtx Γ) := by
  refine ⟨hwf, ?_⟩
  intro i T hlook
  rw [PTSTerm.subst_var]
  rw [ptsCtxLookup_iff] at hlook
  rcases hlook with ⟨B, hget, rfl⟩
  simp only [embedCtx, List.getElem?_map] at hget
  cases hB₀ : Γ[i]? with
  | none => rw [hB₀] at hget; cases hget
  | some B₀ =>
    rw [hB₀] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    subst hget
    have hlookS : ptsCtxLookup Γ i (PTSTerm.shift (i + 1) B₀) :=
      (ptsCtxLookup_iff Γ i _).mpr ⟨B₀, hB₀, rfl⟩
    rcases pts_wf_lookup_sort hwf hlookS with ⟨s₀, hs₀⟩
    have hVarS : PTSHasType S Γ (.var i) (PTSTerm.shift (i + 1) B₀) := .var hwf hlookS
    have hVarStar : PTSHasType (minimalCompletion S) (embedCtx Γ)
        (.var i) (PTSTerm.shift (i + 1) (PTSTerm.mapSort MinimalSort.orig B₀)) := by
      have h := pts_typing_to_completion hVarS
      rwa [PTSTerm.mapSort_shift] at h
    have hSortStar : PTSHasType (minimalCompletion S) (embedCtx Γ)
        (PTSTerm.shift (i + 1) (PTSTerm.mapSort MinimalSort.orig B₀)) (.sort (.orig s₀)) := by
      have h := pts_typing_to_completion hs₀
      rwa [PTSTerm.mapSort_shift] at h
    rw [reducible_base_iff hfunc hwf hVarStar hSortStar (Or.inl (by intro h; cases h))]
    refine ⟨.var i, PTSTerm.shift (i + 1) B₀, .refl, ?_, hVarS⟩
    rw [PTSTerm.mapSort_shift]

/-! ### Completion Conservativity (`cor:completion-conservativity`) and
Main Conservativity Theorem (`thm:conservativity`) -/

/-- **Conservativity of the minimal completion** (`cor:completion-conservativity`, Section 5.3,
`main.tex:1062-1066`): if `A` is a `Γ`-type of a functional PTS `λS` and `Γ ⊢_{λS*} M : A`, then
`M` β-reduces to a `λS` term `M'` with `Γ ⊢_{λS} M' : A`. -/
theorem completion_conservativity (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A : PTSTerm Srt}
    {M : PTSTerm (MinimalSort Srt)} (hA : PTSIsGammaType S Γ A)
    (hM : PTSHasType (minimalCompletion S) (embedCtx Γ) M (PTSTerm.mapSort MinimalSort.orig A)) :
    ∃ M' : PTSTerm Srt,
      PTSBetaStar M (PTSTerm.mapSort MinimalSort.orig M') ∧ PTSHasType S Γ M' A := by
  have hwfΓ : PTSWF S Γ := hA.wf
  have hRed : ReducibleBase S Γ M (PTSTerm.mapSort MinimalSort.orig A) := by
    rcases ptsIsGammaType_iff.mp hA with ⟨_, ⟨s, hs⟩ | ⟨s, rfl⟩⟩
    · have hsStar : PTSHasType (minimalCompletion S) (embedCtx Γ)
          (PTSTerm.mapSort MinimalSort.orig A) (.sort (.orig s)) :=
        pts_typing_to_completion hs
      have hR := completion_reducible hfunc hM hsStar (reducibleSubst_id hfunc hwfΓ)
      rw [PTSTerm.subst_var, PTSTerm.subst_var] at hR
      exact (reducible_base_iff hfunc hwfΓ hM hsStar (Or.inl (by intro h; cases h))).mp hR
    · rcases minimalCompletion_exists_ax s with ⟨s', hax⟩
      have hsStar : PTSHasType (minimalCompletion S) (embedCtx Γ)
          (.sort (.orig s)) (.sort s') := .sort (pts_wf_to_completion hwfΓ) hax
      have hR := completion_reducible hfunc hM hsStar (reducibleSubst_id hfunc hwfΓ)
      rw [PTSTerm.subst_var, PTSTerm.subst_var] at hR
      exact (reducible_base_iff hfunc hwfΓ hM hsStar (Or.inr ⟨s, rfl⟩)).mp hR
  rcases hRed with ⟨M', A', hMred, hAred, hTy⟩
  have hAA' : PTSBetaStar A A' := ptsBetaStar_mapSort_reflect hAred
  refine ⟨M', hMred, ?_⟩
  rcases ptsIsGammaType_iff.mp hA with ⟨_, ⟨s, hs⟩ | ⟨s, rfl⟩⟩
  · exact .conv hTy hs (.symm _ _ (PTSBetaConv.of_star hAA'))
  · rw [pts_betaStar_sort_inv hAA'] at hTy
    exact hTy

/-- **Main Theorem: Conservativity of the embedding `λS ↪ λΠ/S`** (`thm:conservativity`,
Section 5.3, `main.tex:1074-1077`): for any functional PTS specification `S`, context `Γ`, and
`Γ`-type `A` of `λS`, if there is a term `N` such that `‖Γ‖ ⊢_{λΠ/S} N : ‖A‖_Γ`, then there is a
term `M` such that `Γ ⊢_{λS} M : A`. -/
theorem conservativity (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A : PTSTerm Srt}
    {N : LPiTerm (EmbConst S)} (hA : PTSIsGammaType S Γ A)
    (hN : LPiSHasType S (transCtx S Γ) N (transType S Γ A)) :
    ∃ M : PTSTerm Srt, PTSHasType S Γ M A := by
  rcases kind_redex_elimination hN with ⟨N', hNred, hmin⟩
  rcases isLPiMinus_iff.mp hmin with ⟨_, hnk⟩
  have hN' : LPiSHasType S (transCtx S Γ) N' (transType S Γ A) :=
    lpis_subject_reduction hN (lpiBetaStar_to_lpisBetaRStar hNred)
  have hStar : PTSHasType (minimalCompletion S) (embedCtx Γ)
      (invTerm N') (PTSTerm.mapSort MinimalSort.orig A) :=
    inverse_completion_from_trans hfunc hA hnk hN'
  rcases completion_conservativity hfunc hA hStar with ⟨M, _, hM⟩
  exact ⟨M, hM⟩

end Helpers

/-! ### Joint Non-Vacuity Witnesses for the Main Theorem (`thm:conservativity`) -/

/-- Non-degenerate witness instantiating `conservativity` on the paper's motivating `λΠ/HOL`
example (`main.tex:690-702`): even though `|I|` itself is untypable in `λHOL`, applying
`conservativity` to `[nat : u_Type] ⊢_{λΠ/HOL} |I| nat : ε_Type nat → ε_Type nat` yields an
inhabitant `M` of `[nat : Type] ⊢_{λHOL} M : nat → nat`. -/
theorem conservativity_witness_hol_nat :
    ∃ M : PTSTerm ThreeSort,
      PTSHasType holSpec [.sort ThreeSort.type] M (PTSTerm.arr (.var 0) (.var 0)) := by
  have hType : PTSHasType holSpec [] (.sort ThreeSort.type) (.sort ThreeSort.kind) :=
    .sort .empty (Or.inr ⟨rfl, rfl⟩)
  have hwf1 : PTSWF holSpec [.sort ThreeSort.type] := .decl hType
  have hnat : PTSHasType holSpec [.sort ThreeSort.type] (.var 0) (.sort ThreeSort.type) :=
    .var hwf1 (ptsCtxLookup_zero [] (.sort ThreeSort.type))
  have hwf2 : PTSWF holSpec [.var 0, .sort ThreeSort.type] := .decl hnat
  have hnat1 : PTSHasType holSpec [.var 0, .sort ThreeSort.type] (.var 1) (.sort ThreeSort.type) :=
    pts_typing_shift1 hnat hwf2
  have hArr : PTSHasType holSpec [.sort ThreeSort.type]
      (PTSTerm.arr (.var 0) (.var 0)) (.sort ThreeSort.type) :=
    .pi hnat hnat1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hCtxEq : transCtx holSpec [.sort ThreeSort.type] = [.const (EmbConst.u ThreeSort.type)] := by
    rw [transCtx_cons, transCtx_nil, transType_sort]
  have hTyEq : transType holSpec [.sort ThreeSort.type] (PTSTerm.arr (.var 0) (.var 0)) =
      LPiTerm.arr (.app (.const (EmbConst.eps ThreeSort.type)) (.var 0))
        (.app (.const (EmbConst.eps ThreeSort.type)) (.var 0)) := by
    simp only [PTSTerm.arr_eq_pi, PTSTerm.shift_var, transType_pi, LPiTerm.arr_eq_pi,
      LPiTerm.shift_app, LPiTerm.shift_const, LPiTerm.shift_var]
    rw [transType_var holSpec_isFunctional hnat, transType_var holSpec_isFunctional hnat1]
  have hN : LPiSHasType holSpec (transCtx holSpec [.sort ThreeSort.type])
      (.app holPolyIdEmb (.var 0))
      (transType holSpec [.sort ThreeSort.type] (PTSTerm.arr (.var 0) (.var 0))) := by
    rw [hCtxEq, hTyEq]
    exact holPolyIdEmb_app_nat.1
  exact conservativity holSpec_isFunctional (.of_hasType hArr) hN

/-- Non-degenerate witness instantiating `conservativity` on the Calculus of Constructions `λC`
self-application example (`main.tex:643-663`). -/
theorem conservativity_witness_coc :
    ∃ M : PTSTerm TwoSort, PTSHasType cocSpec [] M (polyIdTy TwoSort.type) := by
  have hN : LPiSHasType cocSpec (transCtx cocSpec [])
      (transTerm cocSpec []
        (.app (.app (polyId TwoSort.type) (polyIdTy TwoSort.type)) (polyId TwoSort.type)))
      (transType cocSpec [] (polyIdTy TwoSort.type)) := by
    rw [transCtx_nil]
    exact coc_polyId_selfApp_emb.2
  exact conservativity cocSpec_isFunctional
    (pts_correctness_of_types coc_polyId_selfApp_emb.1) hN

end Papers.arxiv_1504_05038
