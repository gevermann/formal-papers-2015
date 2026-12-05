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

public import Papers.arxiv_1504_05038.Embedding.Completeness

/-!
# Eliminating `Kind`-Level `β`-Redexes and `λΠ⁻/S` Classification (Section 5.1)

This module formalizes Section 5.1 of Assaf (`arXiv:1504.05038`, `main.tex:727-766`) together with
the object-context syntactic classification of `λΠ⁻/S` terms needed for the inverse translation into
the minimal completion `λS*`.

## Main definitions

* `Papers.arxiv_1504_05038.AtKindLevel`, `Papers.arxiv_1504_05038.AtTypeLevel`: `Kind`-level
  and `Type`-level `Γ`-terms in `λΠ/S` (`main.tex:733-736`).
* `Papers.arxiv_1504_05038.NoKindRedex`, `Papers.arxiv_1504_05038.IsLPiMinus`: `λΠ⁻/S` terms
  containing no `Kind`-level `β`-redexes (`main.tex:736-737`).
* `Papers.arxiv_1504_05038.IsObjectCtx`: object contexts `Γ` where every declaration has type
  `Type` (`def:abstraction-context`, `main.tex:937-939`).
* `Papers.arxiv_1504_05038.IsInvTerm`, `Papers.arxiv_1504_05038.IsInvType`: syntactic domain
  of the inverse translations `φ` and `ψ`.

## Main results

* `Papers.arxiv_1504_05038.kind_redex_elimination` (`lem:kind-redex-elimination`,
  `main.tex:738-741`): every `Γ`-term `M` of `λΠ/S` `β`-reduces to a `λΠ⁻/S` term `M⁻`.
* `Papers.arxiv_1504_05038.isInvTerm_of_lpiMinus`,
  `Papers.arxiv_1504_05038.isInvType_of_lpiMinus`: every well-typed `λΠ⁻/S` object-level term or
  type in an object context lies in the syntactic domain of `φ` and `ψ`.
* `Papers.arxiv_1504_05038.holI1_in_lpiMinus`, `Papers.arxiv_1504_05038.holI2_not_in_lpiMinus`:
  Section 5.1 example (`main.tex:752-766`).
-/

public section

namespace Papers.arxiv_1504_05038

universe u

section KindLevel

variable {Srt : Type u} {S : PTSSpec Srt}

/-! ### `Kind`-Level vs. `Type`-Level Terms in `λΠ/S` (`main.tex:733-737`) -/

/-- A `Γ`-term `M` of `λΠ/S` is at the level of `Kind` if `Γ ⊢ M : C` and `Γ ⊢ C : Kind` for
some type `C` (`main.tex:734-735`). -/
def AtKindLevel (S : PTSSpec Srt) (Γ : LPiCtx (EmbConst S))
    (M : LPiTerm (EmbConst S)) : Prop :=
  ∃ C, LPiSHasType S Γ M C ∧ LPiSHasType S Γ C (.sort .kind)

/-- Unfolding characterization of `AtKindLevel`. -/
theorem atKindLevel_iff {Γ : LPiCtx (EmbConst S)} {M : LPiTerm (EmbConst S)} :
    AtKindLevel S Γ M ↔ ∃ C, LPiSHasType S Γ M C ∧ LPiSHasType S Γ C (.sort .kind) := Iff.rfl

/-- A `Γ`-term `M` of `λΠ/S` is at the level of `Type` if `Γ ⊢ M : C` and `Γ ⊢ C : Type` for
some type `C` (`main.tex:734-735`). -/
def AtTypeLevel (S : PTSSpec Srt) (Γ : LPiCtx (EmbConst S))
    (M : LPiTerm (EmbConst S)) : Prop :=
  ∃ C, LPiSHasType S Γ M C ∧ LPiSHasType S Γ C (.sort .type)

/-- Unfolding characterization of `AtTypeLevel`. -/
theorem atTypeLevel_iff {Γ : LPiCtx (EmbConst S)} {M : LPiTerm (EmbConst S)} :
    AtTypeLevel S Γ M ↔ ∃ C, LPiSHasType S Γ M C ∧ LPiSHasType S Γ C (.sort .type) := Iff.rfl

/-- Any typed term in `λΠ/S` cannot be convertible to `Kind`. -/
theorem lpis_not_conv_kind_of_typed {Γ : LPiCtx (EmbConst S)} {A T : LPiTerm (EmbConst S)}
    (hA : LPiSHasType S Γ A T) (hconv : LPiSBetaRConv S A (.sort .kind)) : False := by
  rcases lpis_churchRosser hconv with ⟨D, hAD, hKD⟩
  have hD : D = .sort .kind := lpi_betaRStar_sort_inv embRules_noSortRootRed hKD
  subst hD
  exact lpimod_not_kind_typed (lpis_subject_reduction hA hAD)

/-- Convertible types in `λΠ/S` inhabit the same sort. -/
theorem lpis_hasType_sort_of_conv {Γ : LPiCtx (EmbConst S)} {A B : LPiTerm (EmbConst S)}
    {s₁ s₂ : LPiSort} (hA : LPiSHasType S Γ A (.sort s₁))
    (hB : LPiSHasType S Γ B (.sort s₂)) (hconv : LPiSBetaRConv S A B) : s₁ = s₂ := by
  rcases lpis_churchRosser hconv with ⟨D, hAD, hBD⟩
  have hD₁ := lpis_subject_reduction hA hAD
  have hD₂ := lpis_subject_reduction hB hBD
  exact lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed
    (lpis_uniqueness_of_types hD₁ hD₂)

/-- Given a type `C` of `M`, `M` is at level `Kind` iff `C : Kind`. -/
theorem atKindLevel_of_hasType_iff {Γ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)}
    (hM : LPiSHasType S Γ M C) :
    AtKindLevel S Γ M ↔ LPiSHasType S Γ C (.sort .kind) := by
  constructor
  · rintro ⟨C', hM', hC'⟩
    have hconv : LPiSBetaRConv S C C' := lpis_uniqueness_of_types hM hM'
    rcases (lpimod_correctness_of_types embSig_wf hM).2 with ⟨s, hCs⟩ | rfl
    · have hs : s = .kind := lpis_hasType_sort_of_conv hCs hC' hconv
      rwa [hs] at hCs
    · exact (lpis_not_conv_kind_of_typed hC' (.symm _ _ hconv)).elim
  · intro hC
    exact ⟨C, hM, hC⟩

/-- Given a type `C` of `M`, `M` is at level `Type` iff `C : Type`. -/
theorem atTypeLevel_of_hasType_iff {Γ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)}
    (hM : LPiSHasType S Γ M C) :
    AtTypeLevel S Γ M ↔ LPiSHasType S Γ C (.sort .type) := by
  constructor
  · rintro ⟨C', hM', hC'⟩
    have hconv : LPiSBetaRConv S C C' := lpis_uniqueness_of_types hM hM'
    rcases (lpimod_correctness_of_types embSig_wf hM).2 with ⟨s, hCs⟩ | rfl
    · have hs : s = .type := lpis_hasType_sort_of_conv hCs hC' hconv
      rwa [hs] at hCs
    · exact (lpis_not_conv_kind_of_typed hC' (.symm _ _ hconv)).elim
  · intro hC
    exact ⟨C, hM, hC⟩

/-- No term can simultaneously be at level `Kind` and at level `Type`. -/
theorem atKindLevel_not_atTypeLevel {Γ : LPiCtx (EmbConst S)} {M : LPiTerm (EmbConst S)}
    (hK : AtKindLevel S Γ M) (hT : AtTypeLevel S Γ M) : False := by
  rcases hK with ⟨C₁, hM₁, hC₁⟩
  rcases hT with ⟨C₂, hM₂, hC₂⟩
  have heq := lpis_hasType_sort_of_conv hC₁ hC₂ (lpis_uniqueness_of_types hM₁ hM₂)
  cases heq

/-- Well-typed renaming preserves and reflects `AtKindLevel`. -/
theorem atKindLevel_ren_iff {Γ Δ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)}
    {ρ : ℕ → ℕ} (hM : LPiSHasType S Γ M C) (hwfΔ : LPiSWF S Δ) (hρ : LPiRenTyped Γ Δ ρ) :
    AtKindLevel S Δ (LPiTerm.ren ρ M) ↔ AtKindLevel S Γ M := by
  have hM' := lpimod_typing_ren embSig_closed hM hwfΔ hρ
  rw [atKindLevel_of_hasType_iff hM', atKindLevel_of_hasType_iff hM]
  constructor
  · intro hC'
    rcases (lpimod_correctness_of_types embSig_wf hM).2 with ⟨s, hCs⟩ | rfl
    · cases s with
      | kind => exact hCs
      | type =>
        have hCs' : LPiSHasType S Δ (LPiTerm.ren ρ C) (.sort .type) :=
          lpimod_typing_ren embSig_closed hCs hwfΔ hρ
        have heq := lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed
          (lpis_uniqueness_of_types hCs' hC')
        cases heq
    · exact (lpimod_not_kind_typed hC').elim
  · intro hC
    exact lpimod_typing_ren embSig_closed hC hwfΔ hρ

/-- Well-typed substitution preserves and reflects `AtKindLevel`. -/
theorem atKindLevel_subst_iff {Γ Δ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)}
    {σ : ℕ → LPiTerm (EmbConst S)} (hM : LPiSHasType S Γ M C) (hwfΔ : LPiSWF S Δ)
    (hσ : LPiSubstTyped (embSig S) (embRules S) Γ Δ σ) :
    AtKindLevel S Δ (LPiTerm.subst σ M) ↔ AtKindLevel S Γ M := by
  have hM' := lpimod_typing_subst embSig_closed hM hwfΔ hσ
  rw [atKindLevel_of_hasType_iff hM', atKindLevel_of_hasType_iff hM]
  constructor
  · intro hC'
    rcases (lpimod_correctness_of_types embSig_wf hM).2 with ⟨s, hCs⟩ | rfl
    · cases s with
      | kind => exact hCs
      | type =>
        have hCs' : LPiSHasType S Δ (LPiTerm.subst σ C) (.sort .type) :=
          lpimod_typing_subst embSig_closed hCs hwfΔ hσ
        have heq := lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed
          (lpis_uniqueness_of_types hCs' hC')
        cases heq
    · exact (lpimod_not_kind_typed hC').elim
  · intro hC
    exact lpimod_typing_subst embSig_closed hC hwfΔ hσ

/-- Context conversion preserves and reflects `AtKindLevel`. -/
theorem atKindLevel_ctx_conv_iff {Γ Δ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)}
    (hM : LPiSHasType S Γ M C) (hwfΔ : LPiSWF S Δ) (hcc : LPiCtxConv (embRules S) Γ Δ) :
    AtKindLevel S Δ M ↔ AtKindLevel S Γ M := by
  have hwfΓ := lpimod_wf_of_hasType hM
  have hM' := lpimod_typing_ctx_conv embSig_closed hM hwfΔ hcc
  rw [atKindLevel_of_hasType_iff hM', atKindLevel_of_hasType_iff hM]
  constructor
  · intro hC'
    exact lpimod_typing_ctx_conv embSig_closed hC' hwfΓ (lpiCtxConv_symm hcc)
  · intro hC
    exact lpimod_typing_ctx_conv embSig_closed hC hwfΔ hcc

/-! ### `NoKindRedex`, `λΠ⁻/S`, and `Kind`-Level Redex Elimination (`lem:kind-redex-elimination`) -/

/-- `NoKindRedex S Γ M` holds when `M` contains no `Kind`-level `β`-redex anywhere under its
binders in context `Γ` (`main.tex:736-737`). -/
inductive NoKindRedex (S : PTSSpec Srt) :
    LPiCtx (EmbConst S) → LPiTerm (EmbConst S) → Prop where
  | sort {Γ s} : NoKindRedex S Γ (.sort s)
  | var {Γ i} : NoKindRedex S Γ (.var i)
  | const {Γ c} : NoKindRedex S Γ (.const c)
  | pi {Γ A B} :
      NoKindRedex S Γ A → NoKindRedex S (A :: Γ) B → NoKindRedex S Γ (.pi A B)
  | lam {Γ A M} :
      NoKindRedex S Γ A → NoKindRedex S (A :: Γ) M → NoKindRedex S Γ (.lam A M)
  | app {Γ M N} :
      NoKindRedex S Γ M → NoKindRedex S Γ N →
      (∀ A B, M = .lam A B → ¬ AtKindLevel S Γ (.app (.lam A B) N)) →
      NoKindRedex S Γ (.app M N)

/-- A term `M` belongs to `λΠ⁻/S` in context `Γ` if it is a well-typed `Γ`-term of `λΠ/S`
containing no `Kind`-level `β`-redexes (`main.tex:736-737`). -/
def IsLPiMinus (S : PTSSpec Srt) (Γ : LPiCtx (EmbConst S))
    (M : LPiTerm (EmbConst S)) : Prop :=
  (∃ C, LPiSHasType S Γ M C) ∧ NoKindRedex S Γ M

/-- Unfolding characterization of `IsLPiMinus`. -/
theorem isLPiMinus_iff {Γ : LPiCtx (EmbConst S)} {M : LPiTerm (EmbConst S)} :
    IsLPiMinus S Γ M ↔ (∃ C, LPiSHasType S Γ M C) ∧ NoKindRedex S Γ M := Iff.rfl

/-- Helper: `LPiBetaStar` lifts to `LPiSBetaRStar`. -/
theorem lpiBetaStar_to_lpisBetaRStar {M N : LPiTerm (EmbConst S)} (h : LPiBetaStar M N) :
    LPiSBetaRStar S M N := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.of_beta hstep)

/-- Congruence of `LPiBetaStar` on applications. -/
theorem lpiBetaStar_app {M M' N N' : LPiTerm (EmbConst S)}
    (hM : LPiBetaStar M M') (hN : LPiBetaStar N N') :
    LPiBetaStar (.app M N) (.app M' N') := by
  have h1 : LPiBetaStar (.app M N) (.app M' N) := by
    induction hM with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.appL hs)
  have h2 : LPiBetaStar (.app M' N) (.app M' N') := by
    induction hN with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.appR hs)
  exact h1.trans h2

/-- Congruence of `LPiBetaStar` on abstractions. -/
theorem lpiBetaStar_lam {A A' M M' : LPiTerm (EmbConst S)}
    (hA : LPiBetaStar A A') (hM : LPiBetaStar M M') :
    LPiBetaStar (.lam A M) (.lam A' M') := by
  have h1 : LPiBetaStar (.lam A M) (.lam A' M) := by
    induction hA with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.lamL hs)
  have h2 : LPiBetaStar (.lam A' M) (.lam A' M') := by
    induction hM with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.lamR hs)
  exact h1.trans h2

/-- Congruence of `LPiBetaStar` on products. -/
theorem lpiBetaStar_pi {A A' B B' : LPiTerm (EmbConst S)}
    (hA : LPiBetaStar A A') (hB : LPiBetaStar B B') :
    LPiBetaStar (.pi A B) (.pi A' B') := by
  have h1 : LPiBetaStar (.pi A B) (.pi A' B) := by
    induction hA with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.piL hs)
  have h2 : LPiBetaStar (.pi A' B) (.pi A' B') := by
    induction hB with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.piR hs)
  exact h1.trans h2

/-- Well-typed renaming preserves `NoKindRedex`. -/
theorem noKindRedex_ren :
    ∀ {Γ Δ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)} {ρ : ℕ → ℕ},
      LPiSHasType S Γ M C → NoKindRedex S Γ M →
      LPiSWF S Δ → LPiRenTyped Γ Δ ρ →
      NoKindRedex S Δ (LPiTerm.ren ρ M)
  | _, _, .sort _, _, _, _, _, _, _ => .sort
  | _, _, .var _, _, _, _, _, _, _ => .var
  | _, _, .const _, _, _, _, _, _, _ => .const
  | Γ, Δ, .pi A B, _, ρ, hM, hnk, hwfΔ, hρ => by
    cases hnk with
    | pi hnkA hnkB =>
      rcases lpimod_inv_pi hM with ⟨_, _, _, hA, hB, _, _⟩
      have hA' := lpimod_typing_ren embSig_closed hA hwfΔ hρ
      exact .pi (noKindRedex_ren hA hnkA hwfΔ hρ)
        (noKindRedex_ren hB hnkB (.decl hA') (lpiRenTyped_up hρ))
  | Γ, Δ, .lam A M₀, _, ρ, hM, hnk, hwfΔ, hρ => by
    cases hnk with
    | lam hnkA hnkM =>
      rcases lpimod_inv_lam hM with ⟨_, _, hM₀, hPi, _⟩
      rcases lpimod_inv_pi hPi with ⟨_, _, _, hA, _, _, _⟩
      have hA' := lpimod_typing_ren embSig_closed hA hwfΔ hρ
      exact .lam (noKindRedex_ren hA hnkA hwfΔ hρ)
        (noKindRedex_ren hM₀ hnkM (.decl hA') (lpiRenTyped_up hρ))
  | Γ, Δ, .app M₁ M₂, _, ρ, hM, hnk, hwfΔ, hρ => by
    cases hnk with
    | app hnk₁ hnk₂ hred =>
      rcases lpimod_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
      refine .app (noKindRedex_ren hM₁ hnk₁ hwfΔ hρ) (noKindRedex_ren hM₂ hnk₂ hwfΔ hρ) ?_
      intro A' B' hEq hK
      cases M₁ with
      | lam A₀ B₀ =>
        rw [LPiTerm.ren_lam] at hEq
        injection hEq with hAe hBe
        subst hAe; subst hBe
        have hK' : AtKindLevel S Δ (LPiTerm.ren ρ (.app (.lam A₀ B₀) M₂)) := hK
        exact hred A₀ B₀ rfl ((atKindLevel_ren_iff hM hwfΔ hρ).mp hK')
      | sort _ => simp at hEq
      | const _ => simp at hEq
      | var _ => simp at hEq
      | app _ _ => simp at hEq
      | pi _ _ => simp at hEq

/-- Context conversion preserves `NoKindRedex`. -/
theorem noKindRedex_ctx_conv :
    ∀ {Γ Δ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)},
      LPiSHasType S Γ M C → NoKindRedex S Γ M →
      LPiSWF S Δ → LPiCtxConv (embRules S) Γ Δ →
      NoKindRedex S Δ M
  | _, _, .sort _, _, _, _, _, _ => .sort
  | _, _, .var _, _, _, _, _, _ => .var
  | _, _, .const _, _, _, _, _, _ => .const
  | Γ, Δ, .pi A B, _, hM, hnk, hwfΔ, hcc => by
    cases hnk with
    | pi hnkA hnkB =>
      rcases lpimod_inv_pi hM with ⟨_, _, _, hA, hB, _, _⟩
      have hA' := lpimod_typing_ctx_conv embSig_closed hA hwfΔ hcc
      exact .pi (noKindRedex_ctx_conv hA hnkA hwfΔ hcc)
        (noKindRedex_ctx_conv hB hnkB (.decl hA') (.cons (.refl _) hcc))
  | Γ, Δ, .lam A M₀, _, hM, hnk, hwfΔ, hcc => by
    cases hnk with
    | lam hnkA hnkM =>
      rcases lpimod_inv_lam hM with ⟨_, _, hM₀, hPi, _⟩
      rcases lpimod_inv_pi hPi with ⟨_, _, _, hA, _, _, _⟩
      have hA' := lpimod_typing_ctx_conv embSig_closed hA hwfΔ hcc
      exact .lam (noKindRedex_ctx_conv hA hnkA hwfΔ hcc)
        (noKindRedex_ctx_conv hM₀ hnkM (.decl hA') (.cons (.refl _) hcc))
  | Γ, Δ, .app M₁ M₂, _, hM, hnk, hwfΔ, hcc => by
    cases hnk with
    | app hnk₁ hnk₂ hred =>
      rcases lpimod_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
      refine .app (noKindRedex_ctx_conv hM₁ hnk₁ hwfΔ hcc)
        (noKindRedex_ctx_conv hM₂ hnk₂ hwfΔ hcc) ?_
      intro A B hEq hK
      subst hEq
      exact hred A B rfl ((atKindLevel_ctx_conv_iff hM hwfΔ hcc).mp hK)

/-- Applying a `Type`-level `λ`-abstraction cannot produce a `Kind`-level term. -/
private theorem not_atKindLevel_app_of_atTypeLevel {Γ : LPiCtx (EmbConst S)}
    {M₁ M₂ T : LPiTerm (EmbConst S)}
    (hApp : LPiSHasType S Γ (.app M₁ M₂) T) (hT1 : AtTypeLevel S Γ M₁) :
    ¬ AtKindLevel S Γ (.app M₁ M₂) := by
  rcases lpimod_inv_app hApp with ⟨A, B, hM₁, hM₂, _⟩
  have hPiTy : LPiSHasType S Γ (.pi A B) (.sort .type) :=
    (atTypeLevel_of_hasType_iff hM₁).mp hT1
  rcases lpimod_inv_pi hPiTy with ⟨_, s₂, s₃, _, hB, hr, hconv⟩
  have hs₃ : s₃ = .type := lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconv
  rw [lpiRule_iff] at hr
  have hs₂ : s₂ = .type := by rw [hr.2, hs₃]
  subst hs₂
  have hsub : LPiSHasType S Γ (LPiTerm.subst0 M₂ B) (.sort .type) :=
    lpimod_typing_subst0 embSig_closed hB hM₂
  have hAtT : AtTypeLevel S Γ (.app M₁ M₂) :=
    (atTypeLevel_of_hasType_iff (LPiModHasType.app hM₁ hM₂)).mpr hsub
  exact fun hK ↦ atKindLevel_not_atTypeLevel hK hAtT

/-- Well-typed parallel substitution preserves `NoKindRedex` whenever every substituted `λ`-term
is at level `Type` and free of `Kind`-level redexes. -/
theorem noKindRedex_subst :
    ∀ {Γ Δ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)} {σ : ℕ → LPiTerm (EmbConst S)},
      LPiSHasType S Γ M C → NoKindRedex S Γ M →
      LPiSWF S Δ → LPiSubstTyped (embSig S) (embRules S) Γ Δ σ →
      (∀ i T, lpiCtxLookup Γ i T → NoKindRedex S Δ (σ i)) →
      (∀ i T A B, lpiCtxLookup Γ i T → σ i = .lam A B → AtTypeLevel S Δ (σ i)) →
      NoKindRedex S Δ (LPiTerm.subst σ M)
  | _, _, .sort _, _, _, _, _, _, _, _, _ => .sort
  | _, _, .var i, _, _, hM, _, _, _, hnkσ, _ => by
    rcases lpimod_inv_var hM with ⟨T, hlook, _⟩
    exact hnkσ i T hlook
  | _, _, .const _, _, _, _, _, _, _, _, _ => .const
  | Γ, Δ, .pi A B, _, σ, hM, hnk, hwfΔ, hσ, hnkσ, htyσ => by
    cases hnk with
    | pi hnkA hnkB =>
      rcases lpimod_inv_pi hM with ⟨_, _, _, hA, hB, _, _⟩
      have hA' := lpimod_typing_subst embSig_closed hA hwfΔ hσ
      have hwf' : LPiSWF S (LPiTerm.subst σ A :: Δ) := .decl hA'
      refine .pi (noKindRedex_subst hA hnkA hwfΔ hσ hnkσ htyσ)
        (noKindRedex_subst hB hnkB hwf' (lpiSubstTyped_up embSig_closed hσ hwf') ?_ ?_)
      · intro i T hlook
        cases i with
        | zero => exact .var
        | succ n =>
          rw [lpiCtxLookup_cons_succ_iff] at hlook
          rcases hlook with ⟨D, hD, _⟩
          have hσn := lpiSubstTyped_iff.mp hσ n D hD
          exact noKindRedex_ren hσn (hnkσ n D hD) hwf' (lpiRenTyped_shift1 Δ (LPiTerm.subst σ A))
      · intro i T U V hlook hEq
        cases i with
        | zero => simp at hEq
        | succ n =>
          rw [lpiCtxLookup_cons_succ_iff] at hlook
          rcases hlook with ⟨D, hD, _⟩
          simp only [LPiTerm.upSubst_succ] at hEq ⊢
          cases hσv : σ n with
          | lam U₀ V₀ =>
            rcases htyσ n D U₀ V₀ hD hσv with ⟨W, hW₁, hW₂⟩
            rw [hσv] at hW₁
            exact ⟨LPiTerm.shift 1 W,
              lpimod_typing_shift1 embSig_closed hW₁ hwf',
              lpimod_typing_shift1 embSig_closed hW₂ hwf'⟩
          | sort _ => rw [hσv] at hEq; simp at hEq
          | const _ => rw [hσv] at hEq; simp at hEq
          | var _ => rw [hσv] at hEq; simp at hEq
          | app _ _ => rw [hσv] at hEq; simp at hEq
          | pi _ _ => rw [hσv] at hEq; simp at hEq
  | Γ, Δ, .lam A M₀, _, σ, hM, hnk, hwfΔ, hσ, hnkσ, htyσ => by
    cases hnk with
    | lam hnkA hnkM =>
      rcases lpimod_inv_lam hM with ⟨_, _, hM₀, hPi, _⟩
      rcases lpimod_inv_pi hPi with ⟨_, _, _, hA, _, _, _⟩
      have hA' := lpimod_typing_subst embSig_closed hA hwfΔ hσ
      have hwf' : LPiSWF S (LPiTerm.subst σ A :: Δ) := .decl hA'
      refine .lam (noKindRedex_subst hA hnkA hwfΔ hσ hnkσ htyσ)
        (noKindRedex_subst hM₀ hnkM hwf' (lpiSubstTyped_up embSig_closed hσ hwf') ?_ ?_)
      · intro i T hlook
        cases i with
        | zero => exact .var
        | succ n =>
          rw [lpiCtxLookup_cons_succ_iff] at hlook
          rcases hlook with ⟨D, hD, _⟩
          have hσn := lpiSubstTyped_iff.mp hσ n D hD
          exact noKindRedex_ren hσn (hnkσ n D hD) hwf' (lpiRenTyped_shift1 Δ (LPiTerm.subst σ A))
      · intro i T U V hlook hEq
        cases i with
        | zero => simp at hEq
        | succ n =>
          rw [lpiCtxLookup_cons_succ_iff] at hlook
          rcases hlook with ⟨D, hD, _⟩
          simp only [LPiTerm.upSubst_succ] at hEq ⊢
          cases hσv : σ n with
          | lam U₀ V₀ =>
            rcases htyσ n D U₀ V₀ hD hσv with ⟨W, hW₁, hW₂⟩
            rw [hσv] at hW₁
            exact ⟨LPiTerm.shift 1 W,
              lpimod_typing_shift1 embSig_closed hW₁ hwf',
              lpimod_typing_shift1 embSig_closed hW₂ hwf'⟩
          | sort _ => rw [hσv] at hEq; simp at hEq
          | const _ => rw [hσv] at hEq; simp at hEq
          | var _ => rw [hσv] at hEq; simp at hEq
          | app _ _ => rw [hσv] at hEq; simp at hEq
          | pi _ _ => rw [hσv] at hEq; simp at hEq
  | Γ, Δ, .app M₁ M₂, _, σ, hM, hnk, hwfΔ, hσ, hnkσ, htyσ => by
    cases hnk with
    | app hnk₁ hnk₂ hred =>
      rcases lpimod_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
      refine .app (noKindRedex_subst hM₁ hnk₁ hwfΔ hσ hnkσ htyσ)
        (noKindRedex_subst hM₂ hnk₂ hwfΔ hσ hnkσ htyσ) ?_
      intro U V hEq hK
      have hM' := lpimod_typing_subst embSig_closed hM hwfΔ hσ
      cases M₁ with
      | lam A₀ B₀ =>
        rw [LPiTerm.subst_lam] at hEq
        injection hEq with hAe hBe
        subst hAe; subst hBe
        exact hred A₀ B₀ rfl ((atKindLevel_subst_iff hM hwfΔ hσ).mp hK)
      | var i =>
        rcases lpimod_inv_var hM₁ with ⟨T, hlook, _⟩
        rw [LPiTerm.subst_var_idx] at hEq
        rw [LPiTerm.subst_app, LPiTerm.subst_var_idx] at hM'
        have hAtT : AtTypeLevel S Δ (σ i) := htyσ i T U V hlook hEq
        rw [hEq] at hAtT hM'
        exact not_atKindLevel_app_of_atTypeLevel hM' hAtT hK
      | sort _ => simp at hEq
      | const _ => simp at hEq
      | app _ _ => simp at hEq
      | pi _ _ => simp at hEq

/-- Single substitution of a `Type`-level `λΠ⁻/S` term preserves `NoKindRedex`. -/
theorem noKindRedex_subst0 {Γ : LPiCtx (EmbConst S)} {A M B N : LPiTerm (EmbConst S)}
    (hM : LPiSHasType S (A :: Γ) M B) (hnkM : NoKindRedex S (A :: Γ) M)
    (hN : LPiSHasType S Γ N A) (hnkN : NoKindRedex S Γ N)
    (hA : LPiSHasType S Γ A (.sort .type)) :
    NoKindRedex S Γ (LPiTerm.subst0 N M) := by
  refine noKindRedex_subst hM hnkM (lpimod_wf_of_hasType hN) (lpiSubstTyped_cons0 hN) ?_ ?_
  · intro i _ _
    cases i with
    | zero => exact hnkN
    | succ _ => exact .var
  · intro i _ _ _ _ hEq
    cases i with
    | zero => exact ⟨A, hN, hA⟩
    | succ _ => simp at hEq

/-- Bottom-up elimination of all `Kind`-level `β`-redexes in any well-typed `λΠ/S` term
(`lem:kind-redex-elimination`, Section 5.1, `main.tex:738-741`). -/
theorem kind_redex_elimination :
    ∀ {Γ : LPiCtx (EmbConst S)} {M C : LPiTerm (EmbConst S)},
      LPiSHasType S Γ M C →
      ∃ M' : LPiTerm (EmbConst S), LPiBetaStar M M' ∧ IsLPiMinus S Γ M'
  | _, .sort s, C, h => ⟨.sort s, .refl, ⟨C, h⟩, .sort⟩
  | _, .var i, C, h => ⟨.var i, .refl, ⟨C, h⟩, .var⟩
  | _, .const c, C, h => ⟨.const c, .refl, ⟨C, h⟩, .const⟩
  | Γ, .pi A B, C, h => by
    rcases lpimod_inv_pi h with ⟨s₁, s₂, _, hA, hB, _, _⟩
    rcases kind_redex_elimination hA with ⟨A', hAred, _, hnkA⟩
    have hA' : LPiSHasType S Γ A' (.sort s₁) :=
      lpis_subject_reduction hA (lpiBetaStar_to_lpisBetaRStar hAred)
    have hwf' : LPiSWF S (A' :: Γ) := .decl hA'
    have hcc : LPiCtxConv (embRules S) (A :: Γ) (A' :: Γ) :=
      .cons (LPiBetaRConv.of_star (lpiBetaStar_to_lpisBetaRStar hAred)) (lpiCtxConv_refl Γ)
    have hB' : LPiSHasType S (A' :: Γ) B (.sort s₂) :=
      lpimod_typing_ctx_conv embSig_closed hB hwf' hcc
    rcases kind_redex_elimination hB' with ⟨B', hBred, _, hnkB⟩
    have hred : LPiBetaStar (.pi A B) (.pi A' B') := lpiBetaStar_pi hAred hBred
    have hty : LPiSHasType S Γ (.pi A' B') C :=
      lpis_subject_reduction h (lpiBetaStar_to_lpisBetaRStar hred)
    exact ⟨.pi A' B', hred, ⟨C, hty⟩, .pi hnkA hnkB⟩
  | Γ, .lam A M₀, C, h => by
    rcases lpimod_inv_lam h with ⟨B, _, hM₀, hPi, _⟩
    rcases lpimod_inv_pi hPi with ⟨s₁, _, _, hA, _, _, _⟩
    rcases kind_redex_elimination hA with ⟨A', hAred, _, hnkA⟩
    have hA' : LPiSHasType S Γ A' (.sort s₁) :=
      lpis_subject_reduction hA (lpiBetaStar_to_lpisBetaRStar hAred)
    have hwf' : LPiSWF S (A' :: Γ) := .decl hA'
    have hcc : LPiCtxConv (embRules S) (A :: Γ) (A' :: Γ) :=
      .cons (LPiBetaRConv.of_star (lpiBetaStar_to_lpisBetaRStar hAred)) (lpiCtxConv_refl Γ)
    have hM₀' : LPiSHasType S (A' :: Γ) M₀ B :=
      lpimod_typing_ctx_conv embSig_closed hM₀ hwf' hcc
    rcases kind_redex_elimination hM₀' with ⟨M₀', hMred, _, hnkM⟩
    have hred : LPiBetaStar (.lam A M₀) (.lam A' M₀') := lpiBetaStar_lam hAred hMred
    have hty : LPiSHasType S Γ (.lam A' M₀') C :=
      lpis_subject_reduction h (lpiBetaStar_to_lpisBetaRStar hred)
    exact ⟨.lam A' M₀', hred, ⟨C, hty⟩, .lam hnkA hnkM⟩
  | Γ, .app M₁ M₂, C, h => by
    rcases lpimod_inv_app h with ⟨_, _, hM₁, hM₂, _⟩
    rcases kind_redex_elimination hM₁ with ⟨M₁', h1red, _, hnk1⟩
    rcases kind_redex_elimination hM₂ with ⟨M₂', h2red, _, hnk2⟩
    have hred12 : LPiBetaStar (.app M₁ M₂) (.app M₁' M₂') := lpiBetaStar_app h1red h2red
    have happ : LPiSHasType S Γ (.app M₁' M₂') C :=
      lpis_subject_reduction h (lpiBetaStar_to_lpisBetaRStar hred12)
    classical
    cases M₁' with
    | lam A B =>
      by_cases hK : AtKindLevel S Γ (.app (.lam A B) M₂')
      · cases hnk1 with
        | lam _ hnkB =>
          rcases lpimod_inv_app happ with ⟨U, _, hLam, hM₂', _⟩
          rcases lpimod_inv_lam hLam with ⟨_, _, hB, hPi, hconvPi⟩
          rcases lpimod_inv_pi hPi with ⟨s₁, _, _, hA, _, hr, _⟩
          rw [lpiRule_iff] at hr
          have hs₁ : s₁ = .type := hr.1
          subst hs₁
          have hAU : LPiSBetaRConv S A U := (lpis_product_compatibility hconvPi).1
          have hM₂A : LPiSHasType S Γ M₂' A := .conv hM₂' hA (.symm _ _ hAU)
          have hnkSub : NoKindRedex S Γ (LPiTerm.subst0 M₂' B) :=
            noKindRedex_subst0 hB hnkB hM₂A hnk2 hA
          have hred : LPiBetaStar (.app M₁ M₂) (LPiTerm.subst0 M₂' B) :=
            hred12.tail (.beta A B M₂')
          have hty : LPiSHasType S Γ (LPiTerm.subst0 M₂' B) C :=
            lpis_subject_reduction h (lpiBetaStar_to_lpisBetaRStar hred)
          exact ⟨LPiTerm.subst0 M₂' B, hred, ⟨C, hty⟩, hnkSub⟩
      · refine ⟨.app (.lam A B) M₂', hred12, ⟨C, happ⟩, .app hnk1 hnk2 ?_⟩
        intro A' B' hEq
        injection hEq with hAe hBe
        subst hAe; subst hBe
        exact hK
    | sort _ =>
      exact ⟨_, hred12, ⟨C, happ⟩, .app hnk1 hnk2 (fun _ _ hEq ↦ by cases hEq)⟩
    | var _ =>
      exact ⟨_, hred12, ⟨C, happ⟩, .app hnk1 hnk2 (fun _ _ hEq ↦ by cases hEq)⟩
    | const _ =>
      exact ⟨_, hred12, ⟨C, happ⟩, .app hnk1 hnk2 (fun _ _ hEq ↦ by cases hEq)⟩
    | app _ _ =>
      exact ⟨_, hred12, ⟨C, happ⟩, .app hnk1 hnk2 (fun _ _ hEq ↦ by cases hEq)⟩
    | pi _ _ =>
      exact ⟨_, hred12, ⟨C, happ⟩, .app hnk1 hnk2 (fun _ _ hEq ↦ by cases hEq)⟩

/-! ### Object Contexts and Syntactic Classification of `λΠ⁻/S` -/

/-- A context `Γ` of `λΠ/S` is an *object context* when every variable declaration `x : A ∈ Γ`
satisfies `Γ ⊢ A : Type` (`def:abstraction-context`, `main.tex:937-939`). -/
def IsObjectCtx (S : PTSSpec Srt) (Γ : LPiCtx (EmbConst S)) : Prop :=
  ∀ i A, lpiCtxLookup Γ i A → LPiSHasType S Γ A (.sort .type)

/-- Unfolding characterization of `IsObjectCtx`. -/
theorem isObjectCtx_iff {Γ : LPiCtx (EmbConst S)} :
    IsObjectCtx S Γ ↔ ∀ i A, lpiCtxLookup Γ i A → LPiSHasType S Γ A (.sort .type) := Iff.rfl

/-- The empty context is an object context. -/
theorem isObjectCtx_nil : IsObjectCtx S [] := by
  intro i A hlook; simp at hlook

/-- Extending an object context by a `Type`-sorted type yields an object context. -/
theorem isObjectCtx_cons {Γ : LPiCtx (EmbConst S)} {A : LPiTerm (EmbConst S)}
    (hObj : IsObjectCtx S Γ) (hA : LPiSHasType S Γ A (.sort .type)) :
    IsObjectCtx S (A :: Γ) := by
  intro i T hlook
  cases i with
  | zero =>
    rw [lpiCtxLookup_cons_zero_iff] at hlook
    subst hlook
    exact lpimod_typing_shift1 embSig_closed hA (.decl hA)
  | succ n =>
    rw [lpiCtxLookup_cons_succ_iff] at hlook
    rcases hlook with ⟨C, hC, rfl⟩
    exact lpimod_typing_shift1 embSig_closed (hObj n C hC) (.decl hA)

/-- Every forward-translated well-formed `λS` context `‖Γ‖` is an object context. -/
theorem isObjectCtx_transCtx (hfunc : S.IsFunctional) :
    ∀ {Γ : PTSCtx Srt}, PTSWF S Γ → IsObjectCtx S (transCtx S Γ)
  | [], _ => by rw [transCtx_nil]; exact isObjectCtx_nil
  | A :: Γ₀, .decl hA => by
    rw [transCtx_cons]
    exact isObjectCtx_cons (isObjectCtx_transCtx hfunc (pts_wf_of_hasType hA))
      (transType_hasType hfunc (.of_hasType hA))

mutual
  /-- Syntactic domain of the inverse term translation `φ` (`def:inverse-translation`,
  `main.tex:834-840`). -/
  inductive IsInvTerm (S : PTSSpec Srt) : LPiTerm (EmbConst S) → Prop where
    | sdot {s₁ s₂ : Srt} (hax : S.ax s₁ s₂) :
        IsInvTerm S (.const (.sdot s₁ s₂ hax))
    | pidot {s₁ s₂ s₃ : Srt} (hr : S.rule s₁ s₂ s₃) :
        IsInvTerm S (.const (.pidot s₁ s₂ s₃ hr))
    | var (i : ℕ) : IsInvTerm S (.var i)
    | app {M N : LPiTerm (EmbConst S)} :
        IsInvTerm S M → IsInvTerm S N → IsInvTerm S (.app M N)
    | lam {A M : LPiTerm (EmbConst S)} :
        IsInvType S A → IsInvTerm S M → IsInvTerm S (.lam A M)

  /-- Syntactic domain of the inverse type translation `ψ` (`def:inverse-translation`,
  `main.tex:843-847`). -/
  inductive IsInvType (S : PTSSpec Srt) : LPiTerm (EmbConst S) → Prop where
    | u (s : Srt) : IsInvType S (.const (.u s))
    | eps {s : Srt} {M : LPiTerm (EmbConst S)} :
        IsInvTerm S M → IsInvType S (.app (.const (.eps s)) M)
    | pi {A B : LPiTerm (EmbConst S)} :
        IsInvType S A → IsInvType S B → IsInvType S (.pi A B)
end

/-- Renaming preserves `IsInvTerm`. -/
theorem isInvTerm_ren (ρ : ℕ → ℕ) {M : LPiTerm (EmbConst S)} (h : IsInvTerm S M) :
    IsInvTerm S (LPiTerm.ren ρ M) :=
  @IsInvTerm.rec Srt S
    (fun M _ ↦ ∀ ρ, IsInvTerm S (LPiTerm.ren ρ M))
    (fun A _ ↦ ∀ ρ, IsInvType S (LPiTerm.ren ρ A))
    (fun hax _ ↦ .sdot hax)
    (fun hr _ ↦ .pidot hr)
    (fun i ρ ↦ .var (ρ i))
    (fun _ _ ihM ihN ρ ↦ .app (ihM ρ) (ihN ρ))
    (fun _ _ ihA ihM ρ ↦ .lam (ihA ρ) (ihM (LPiTerm.upRen ρ)))
    (fun s _ ↦ .u s)
    (fun _ ihM ρ ↦ .eps (ihM ρ))
    (fun _ _ ihA ihB ρ ↦ .pi (ihA ρ) (ihB (LPiTerm.upRen ρ)))
    M h ρ

/-- Renaming preserves `IsInvType`. -/
theorem isInvType_ren (ρ : ℕ → ℕ) {A : LPiTerm (EmbConst S)} (h : IsInvType S A) :
    IsInvType S (LPiTerm.ren ρ A) :=
  @IsInvType.rec Srt S
    (fun M _ ↦ ∀ ρ, IsInvTerm S (LPiTerm.ren ρ M))
    (fun A _ ↦ ∀ ρ, IsInvType S (LPiTerm.ren ρ A))
    (fun hax _ ↦ .sdot hax)
    (fun hr _ ↦ .pidot hr)
    (fun i ρ ↦ .var (ρ i))
    (fun _ _ ihM ihN ρ ↦ .app (ihM ρ) (ihN ρ))
    (fun _ _ ihA ihM ρ ↦ .lam (ihA ρ) (ihM (LPiTerm.upRen ρ)))
    (fun s _ ↦ .u s)
    (fun _ ihM ρ ↦ .eps (ihM ρ))
    (fun _ _ ihA ihB ρ ↦ .pi (ihA ρ) (ihB (LPiTerm.upRen ρ)))
    A h ρ

private theorem upSubst_isInvTerm {σ : ℕ → LPiTerm (EmbConst S)}
    (hσ : ∀ i, IsInvTerm S (σ i)) : ∀ i, IsInvTerm S (LPiTerm.upSubst σ i)
  | 0 => .var 0
  | n + 1 => isInvTerm_ren (· + 1) (hσ n)

/-- Substitution by `IsInvTerm` terms preserves `IsInvTerm`. -/
theorem isInvTerm_subst {σ : ℕ → LPiTerm (EmbConst S)} (hσ : ∀ i, IsInvTerm S (σ i))
    {M : LPiTerm (EmbConst S)} (h : IsInvTerm S M) :
    IsInvTerm S (LPiTerm.subst σ M) :=
  @IsInvTerm.rec Srt S
    (fun M _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)),
      (∀ i, IsInvTerm S (σ i)) → IsInvTerm S (LPiTerm.subst σ M))
    (fun A _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)),
      (∀ i, IsInvTerm S (σ i)) → IsInvType S (LPiTerm.subst σ A))
    (fun hax _ _ ↦ .sdot hax)
    (fun hr _ _ ↦ .pidot hr)
    (fun i _ hσ ↦ hσ i)
    (fun _ _ ihM ihN σ hσ ↦ .app (ihM σ hσ) (ihN σ hσ))
    (fun _ _ ihA ihM σ hσ ↦ .lam (ihA σ hσ) (ihM _ (upSubst_isInvTerm hσ)))
    (fun s _ _ ↦ .u s)
    (fun _ ihM σ hσ ↦ .eps (ihM σ hσ))
    (fun _ _ ihA ihB σ hσ ↦ .pi (ihA σ hσ) (ihB _ (upSubst_isInvTerm hσ)))
    M h σ hσ

/-- Substitution by `IsInvTerm` terms preserves `IsInvType`. -/
theorem isInvType_subst {σ : ℕ → LPiTerm (EmbConst S)} (hσ : ∀ i, IsInvTerm S (σ i))
    {A : LPiTerm (EmbConst S)} (h : IsInvType S A) :
    IsInvType S (LPiTerm.subst σ A) :=
  @IsInvType.rec Srt S
    (fun M _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)),
      (∀ i, IsInvTerm S (σ i)) → IsInvTerm S (LPiTerm.subst σ M))
    (fun A _ ↦ ∀ (σ : ℕ → LPiTerm (EmbConst S)),
      (∀ i, IsInvTerm S (σ i)) → IsInvType S (LPiTerm.subst σ A))
    (fun hax _ _ ↦ .sdot hax)
    (fun hr _ _ ↦ .pidot hr)
    (fun i _ hσ ↦ hσ i)
    (fun _ _ ihM ihN σ hσ ↦ .app (ihM σ hσ) (ihN σ hσ))
    (fun _ _ ihA ihM σ hσ ↦ .lam (ihA σ hσ) (ihM _ (upSubst_isInvTerm hσ)))
    (fun s _ _ ↦ .u s)
    (fun _ ihM σ hσ ↦ .eps (ihM σ hσ))
    (fun _ _ ihA ihB σ hσ ↦ .pi (ihA σ hσ) (ihB _ (upSubst_isInvTerm hσ)))
    A h σ hσ

/-- Single substitution preserves `IsInvTerm`. -/
theorem isInvTerm_subst0 {M N : LPiTerm (EmbConst S)}
    (hM : IsInvTerm S M) (hN : IsInvTerm S N) :
    IsInvTerm S (LPiTerm.subst0 N M) :=
  isInvTerm_subst (fun i ↦ by cases i with | zero => exact hN | succ n => exact .var n) hM

/-- Single substitution preserves `IsInvType`. -/
theorem isInvType_subst0 {A N : LPiTerm (EmbConst S)}
    (hA : IsInvType S A) (hN : IsInvTerm S N) :
    IsInvType S (LPiTerm.subst0 N A) :=
  isInvType_subst (fun i ↦ by cases i with | zero => exact hN | succ n => exact .var n) hA

/-- No rule in `embRules S` has a non-`app` left-hand side. -/
private theorem embRules_lhs_is_eps_app {r : RewriteRule (EmbConst S)}
    (hmem : r ∈ embRules S) (σ : ℕ → LPiTerm (EmbConst S)) :
    ∃ s t, LPiTerm.subst σ r.lhs = .app (.const (.eps s)) t := by
  rw [mem_embRules_iff] at hmem
  rcases hmem with ⟨s₁, s₂, hax, rfl⟩ | ⟨s₁, s₂, s₃, hr, rfl⟩
  · exact ⟨s₂, _, rfl⟩
  · exact ⟨s₃, _, rfl⟩

/-- Single `β`-step preserves `IsInvTerm` and `IsInvType`. -/
private theorem isInv_betaStep {M N : LPiTerm (EmbConst S)} (hb : LPiBetaStep M N) :
    (IsInvTerm S M → IsInvTerm S N) ∧ (IsInvType S M → IsInvType S N) := by
  induction hb with
  | beta A M₀ N₀ =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    cases h with
    | app h1 h2 =>
      cases h1 with
      | lam _ hM => exact isInvTerm_subst0 hM h2
  | appL _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | app h1 h2 => exact .app (ih.1 h1) h2
    · cases h with | eps _ => cases ‹LPiBetaStep _ _›
  | appR _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | app h1 h2 => exact .app h1 (ih.1 h2)
    · cases h with | eps h2 => exact .eps (ih.1 h2)
  | lamL _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    cases h with | lam hA hM => exact .lam (ih.2 hA) hM
  | lamR _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    cases h with | lam hA hM => exact .lam hA (ih.1 hM)
  | piL _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with | pi hA hB => exact .pi (ih.2 hA) hB
  | piR _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with | pi hA hB => exact .pi hA (ih.2 hB)

/-- Single `R_S`-step preserves `IsInvTerm` and `IsInvType`. -/
private theorem isInv_stepR {M N : LPiTerm (EmbConst S)} (hr : LPiStepR (embRules S) M N) :
    (IsInvTerm S M → IsInvTerm S N) ∧ (IsInvType S M → IsInvType S N) := by
  induction hr with
  | @rule r hmem σ =>
    rw [mem_embRules_iff] at hmem
    rcases hmem with ⟨s₁, s₂, hax, rfl⟩ | ⟨s₁, s₂, s₃, hr', rfl⟩
    · simp only [embSortRule_lhs, embSortRule_rhs, LPiTerm.subst_app, LPiTerm.subst_const]
      refine ⟨(fun h ↦ by cases h with | app h1 _ => cases h1), fun _ ↦ .u s₁⟩
    · simp only [embPiRule_lhs, embPiRule_rhs, LPiTerm.subst_pi, LPiTerm.subst_app,
        LPiTerm.subst_const, LPiTerm.subst_var_idx, LPiTerm.upSubst_succ, LPiTerm.upSubst_zero]
      refine ⟨(fun h ↦ by cases h with | app h1 _ => cases h1), fun h ↦ ?_⟩
      cases h with
      | eps h2 =>
        cases h2 with
        | app hP hB =>
          cases hP with
          | app _ hA =>
            exact .pi (.eps hA) (.eps (.app (isInvTerm_ren (· + 1) hB) (.var 0)))
  | appL h1 ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | app hm hn => exact .app (ih.1 hm) hn
    · cases h with
      | eps _ =>
        generalize htm : LPiTerm.const (EmbConst.eps _) = t at h1
        cases h1 with
        | rule hmem σ =>
          rcases embRules_lhs_is_eps_app hmem σ with ⟨_, _, hEq⟩
          rw [hEq] at htm; cases htm
        | appL _ => cases htm
        | appR _ => cases htm
        | lamL _ => cases htm
        | lamR _ => cases htm
        | piL _ => cases htm
        | piR _ => cases htm
  | appR _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with | app hm hn => exact .app hm (ih.1 hn)
    · cases h with | eps hn => exact .eps (ih.1 hn)
  | lamL _ ih =>
    refine ⟨fun h ↦ ?_, (fun h ↦ by cases h)⟩
    cases h with | lam hA hM => exact .lam (ih.2 hA) hM
  | lamR _ ih =>
    refine ⟨fun h ↦ ?_, (fun h ↦ by cases h)⟩
    cases h with | lam hA hM => exact .lam hA (ih.1 hM)
  | piL _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with | pi hA hB => exact .pi (ih.2 hA) hB
  | piR _ ih =>
    refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    cases h with | pi hA hB => exact .pi hA (ih.2 hB)

/-- `IsInvTerm` is closed under `LPiSBetaRStar`. -/
theorem isInvTerm_betaRStar {M N : LPiTerm (EmbConst S)}
    (h : IsInvTerm S M) (hred : LPiSBetaRStar S M N) : IsInvTerm S N := by
  induction hred with
  | refl => exact h
  | tail _ hs ih =>
    rcases (lpiStepBetaR_iff (embRules S) _ _).mp hs with hb | hr
    · exact (isInv_betaStep hb).1 ih
    · exact (isInv_stepR hr).1 ih

/-- `IsInvType` is closed under `LPiSBetaRStar`. -/
theorem isInvType_betaRStar {A B : LPiTerm (EmbConst S)}
    (h : IsInvType S A) (hred : LPiSBetaRStar S A B) : IsInvType S B := by
  induction hred with
  | refl => exact h
  | tail _ hs ih =>
    rcases (lpiStepBetaR_iff (embRules S) _ _).mp hs with hb | hr
    · exact (isInv_betaStep hb).2 ih
    · exact (isInv_stepR hr).2 ih

private theorem embSig_sdot_ty_type {Γ : LPiCtx (EmbConst S)} (hwf : LPiSWF S Γ)
    {s₁ s₂ : Srt} (hax : S.ax s₁ s₂) :
    LPiSHasType S Γ ((embSig S).ty (.sdot s₁ s₂ hax)) (.sort .type) :=
  .const (EmbConst.u s₂) hwf

private theorem embSig_pidot_ty_type {Γ : LPiCtx (EmbConst S)} (hwf : LPiSWF S Γ)
    {s₁ s₂ s₃ : Srt} (hr : S.rule s₁ s₂ s₃) :
    LPiSHasType S Γ ((embSig S).ty (.pidot s₁ s₂ s₃ hr)) (.sort .type) := by
  have hu₁ : LPiSHasType S Γ (.const (.u s₁)) (.sort .type) := .const (EmbConst.u s₁) hwf
  have hwf1 : LPiSWF S (.const (.u s₁) :: Γ) := .decl hu₁
  have hα : LPiSHasType S (.const (.u s₁) :: Γ) (.var 0) (.const (.u s₁)) := by
    simpa using
      LPiModHasType.var hwf1 (lpiCtxLookup_zero Γ (.const (.u s₁)))
  have hepsα : LPiSHasType S (.const (.u s₁) :: Γ)
      (.app (.const (.eps s₁)) (.var 0)) (.sort .type) := lpis_app_eps hα
  have hwf2 : LPiSWF S (.app (.const (.eps s₁)) (.var 0) :: .const (.u s₁) :: Γ) := .decl hepsα
  have hu₂ : LPiSHasType S (.app (.const (.eps s₁)) (.var 0) :: .const (.u s₁) :: Γ)
      (LPiTerm.shift 1 (.const (.u s₂))) (.sort .type) := .const (EmbConst.u s₂) hwf2
  have hArr1 : LPiSHasType S (.const (.u s₁) :: Γ)
      (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂))) (.sort .type) :=
    .pi hepsα hu₂ (lpiRule_type .type)
  have hwf3 : LPiSWF S
      (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)) ::
        .const (.u s₁) :: Γ) := .decl hArr1
  have hu₃ : LPiSHasType S
      (LPiTerm.arr (.app (.const (.eps s₁)) (.var 0)) (.const (.u s₂)) ::
        .const (.u s₁) :: Γ)
      (LPiTerm.shift 1 (.const (.u s₃))) (.sort .type) := .const (EmbConst.u s₃) hwf3
  exact .pi hu₁ (.pi hArr1 hu₃ (lpiRule_type .type)) (lpiRule_type .type)

private theorem embSig_eps_ty_kind {Γ : LPiCtx (EmbConst S)} (hwf : LPiSWF S Γ) (s : Srt) :
    LPiSHasType S Γ ((embSig S).ty (.eps s)) (.sort .kind) := by
  have hu : LPiSHasType S Γ (.const (.u s)) (.sort .type) := .const (.u s) hwf
  have hT : LPiSHasType S (.const (.u s) :: Γ) (LPiTerm.shift 1 (.sort .type)) (.sort .kind) :=
    .sort (.decl hu) lpiAx_type_kind
  exact .pi hu hT (lpiRule_type .kind)

/-- Core structural classification of well-typed `λΠ⁻/S` terms in an object context:
1. Every `Type`-level term satisfies `IsInvTerm`.
2. Every term of type convertible to `Type` satisfies `IsInvType`.
3. Every `Kind`-level term whose type is not convertible to `Type` is either `ε_s` or a
   `λ`-abstraction. -/
private theorem lpiMinus_classify :
    ∀ {M : LPiTerm (EmbConst S)} {Γ : LPiCtx (EmbConst S)} {T : LPiTerm (EmbConst S)},
      IsObjectCtx S Γ → NoKindRedex S Γ M → LPiSHasType S Γ M T →
      (LPiSHasType S Γ T (.sort .type) → IsInvTerm S M) ∧
      (LPiSBetaRConv S T (.sort .type) → IsInvType S M) ∧
      (LPiSHasType S Γ T (.sort .kind) → ¬ LPiSBetaRConv S T (.sort .type) →
        (∃ s, M = .const (.eps s)) ∨ ∃ A B, M = .lam A B)
  | .sort s, Γ, T, _, _, hM => by
    rcases lpimod_inv_sort hM with ⟨s₂, hax, hconv⟩
    rw [lpiAx_iff] at hax
    have hs₂ : s₂ = .kind := hax.2
    subst hs₂
    refine ⟨fun hT ↦ (lpis_not_conv_kind_of_typed hT (.symm _ _ hconv)).elim,
      fun hT ↦ ?_,
      fun hT _ ↦ (lpis_not_conv_kind_of_typed hT (.symm _ _ hconv)).elim⟩
    have heq := lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed
      (.trans _ _ _ hconv hT)
    cases heq
  | .var i, Γ, T, hObj, _, hM => by
    rcases lpimod_inv_var hM with ⟨A, hlook, hconv⟩
    have hA : LPiSHasType S Γ A (.sort .type) := hObj i A hlook
    refine ⟨fun _ ↦ .var i, fun hT ↦ ?_, fun hT _ ↦ ?_⟩
    · have hTyK : LPiSHasType S Γ (.sort .type) (.sort .kind) :=
        .sort (lpimod_wf_of_hasType hM) lpiAx_type_kind
      have heq := lpis_hasType_sort_of_conv hA hTyK (.trans _ _ _ hconv hT)
      cases heq
    · have heq := lpis_hasType_sort_of_conv hA hT hconv
      cases heq
  | .const c, Γ, T, _, _, hM => by
    have hwf := lpimod_wf_of_hasType hM
    have hconv : LPiSBetaRConv S ((embSig S).ty c) T := lpimod_inv_const hM
    cases c with
    | u s =>
      have hTyK : LPiSHasType S Γ (.sort .type) (.sort .kind) := .sort hwf lpiAx_type_kind
      refine ⟨fun hT ↦ ?_, fun _ ↦ .u s, fun _ hne ↦ (hne (.symm _ _ hconv)).elim⟩
      have heq := lpis_hasType_sort_of_conv hTyK hT hconv
      cases heq
    | eps s =>
      have hEK := embSig_eps_ty_kind hwf s
      refine ⟨fun hT ↦ ?_, fun hT ↦ ?_, fun _ _ ↦ Or.inl ⟨s, rfl⟩⟩
      · have heq := lpis_hasType_sort_of_conv hEK hT hconv
        cases heq
      · exact (lpi_betaRConv_sort_ne_pi lpis_confluent embRules_noPiRootRed
          embRules_noSortRootRed (.symm _ _ (.trans _ _ _ hconv hT))).elim
    | sdot s₁ s₂ hax =>
      have hST := embSig_sdot_ty_type hwf hax
      have hTyK : LPiSHasType S Γ (.sort .type) (.sort .kind) := .sort hwf lpiAx_type_kind
      refine ⟨fun _ ↦ .sdot hax, fun hT ↦ ?_, fun hT _ ↦ ?_⟩
      · have heq := lpis_hasType_sort_of_conv hST hTyK (.trans _ _ _ hconv hT)
        cases heq
      · have heq := lpis_hasType_sort_of_conv hST hT hconv
        cases heq
    | pidot s₁ s₂ s₃ hr =>
      have hPT := embSig_pidot_ty_type hwf hr
      have hTyK : LPiSHasType S Γ (.sort .type) (.sort .kind) := .sort hwf lpiAx_type_kind
      refine ⟨fun _ ↦ .pidot hr, fun hT ↦ ?_, fun hT _ ↦ ?_⟩
      · have heq := lpis_hasType_sort_of_conv hPT hTyK (.trans _ _ _ hconv hT)
        cases heq
      · have heq := lpis_hasType_sort_of_conv hPT hT hconv
        cases heq
  | .pi A B, Γ, T, hObj, hnk, hM => by
    cases hnk with
    | pi hnkA hnkB =>
      rcases lpimod_inv_pi hM with ⟨s₁, s₂, s₃, hA, hB, hr, hconv⟩
      rw [lpiRule_iff] at hr
      have hs₁ : s₁ = .type := hr.1
      subst hs₁
      have hwf := lpimod_wf_of_hasType hM
      have hTyK : LPiSHasType S Γ (.sort .type) (.sort .kind) := .sort hwf lpiAx_type_kind
      refine ⟨fun hT ↦ ?_, fun hT ↦ ?_, fun hT hne ↦ ?_⟩
      · cases s₃ with
        | type =>
          have heq := lpis_hasType_sort_of_conv hTyK hT hconv
          cases heq
        | kind =>
          exact (lpis_not_conv_kind_of_typed hT (.symm _ _ hconv)).elim
      · have hs₃ : s₃ = .type :=
          lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed (.trans _ _ _ hconv hT)
        have hs₂ : s₂ = .type := by rw [hr.2, hs₃]
        subst hs₂
        have ihA := (lpiMinus_classify hObj hnkA hA).2.1 (.refl _)
        have ihB := (lpiMinus_classify (isObjectCtx_cons hObj hA) hnkB hB).2.1 (.refl _)
        exact .pi ihA ihB
      · cases s₃ with
        | type => exact (hne (.symm _ _ hconv)).elim
        | kind => exact (lpis_not_conv_kind_of_typed hT (.symm _ _ hconv)).elim
  | .lam A B, Γ, T, hObj, hnk, hM => by
    cases hnk with
    | lam hnkA hnkB =>
      rcases lpimod_inv_lam hM with ⟨W, s, hB, hPi, hconv⟩
      rcases lpimod_inv_pi hPi with ⟨s₁, s₂, s₃, hA, hW, hr, hconvS⟩
      rw [lpiRule_iff] at hr
      have hs₁ : s₁ = .type := hr.1
      subst hs₁
      refine ⟨fun hT ↦ ?_, fun hT ↦ ?_, fun _ _ ↦ Or.inr ⟨A, B, rfl⟩⟩
      · have hs : s = .type := lpis_hasType_sort_of_conv hPi hT hconv
        subst hs
        have hs₃ : s₃ = .type :=
          lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
        have hs₂ : s₂ = .type := by rw [hr.2, hs₃]
        subst hs₂
        have ihA := (lpiMinus_classify hObj hnkA hA).2.1 (.refl _)
        have ihB := (lpiMinus_classify (isObjectCtx_cons hObj hA) hnkB hB).1 hW
        exact .lam ihA ihB
      · exact (lpi_betaRConv_sort_ne_pi lpis_confluent embRules_noPiRootRed
          embRules_noSortRootRed (.symm _ _ (.trans _ _ _ hconv hT))).elim
  | .app M₁ M₂, Γ, T, hObj, hnk, hM => by
    cases hnk with
    | app hnk1 hnk2 hred =>
      rcases lpimod_inv_app hM with ⟨A, B, hM₁, hM₂, hconv⟩
      rcases (lpimod_correctness_of_types embSig_wf hM₁).2 with ⟨s, hPi⟩ | hEq
      · rcases lpimod_inv_pi hPi with ⟨s₁, s₂, s₃, hA, hB, hr, hconvS⟩
        rw [lpiRule_iff] at hr
        have hs₁ : s₁ = .type := hr.1
        subst hs₁
        have hsub : LPiSHasType S Γ (LPiTerm.subst0 M₂ B) (.sort s₂) :=
          lpimod_typing_subst0 embSig_closed hB hM₂
        have hwf := lpimod_wf_of_hasType hM
        have hTyK : LPiSHasType S Γ (.sort .type) (.sort .kind) := .sort hwf lpiAx_type_kind
        have hs₃ : s₃ = s :=
          lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
        have hss₂ : s = s₂ := by rw [← hs₃, ← hr.2]
        refine ⟨fun hT ↦ ?_, fun hT ↦ ?_, fun hT hne ↦ ?_⟩
        · have hs₂t : s₂ = .type := lpis_hasType_sort_of_conv hsub hT hconv
          have hst : s = .type := by rw [hss₂, hs₂t]
          subst hst
          exact .app ((lpiMinus_classify hObj hnk1 hM₁).1 hPi)
            ((lpiMinus_classify hObj hnk2 hM₂).1 hA)
        · have hs₂k : s₂ = .kind :=
            lpis_hasType_sort_of_conv hsub hTyK (.trans _ _ _ hconv hT)
          have hsk : s = .kind := by rw [hss₂, hs₂k]
          subst hsk
          have hnePi : ¬ LPiSBetaRConv S (.pi A B) (.sort .type) := fun hc ↦
            lpi_betaRConv_sort_ne_pi lpis_confluent embRules_noPiRootRed
              embRules_noSortRootRed (.symm _ _ hc)
          rcases (lpiMinus_classify hObj hnk1 hM₁).2.2 hPi hnePi with ⟨s₀, rfl⟩ | ⟨U, V, rfl⟩
          · exact .eps ((lpiMinus_classify hObj hnk2 hM₂).1 hA)
          · exact (hred U V rfl ⟨.sort .type, .conv hM hTyK hT, hTyK⟩).elim
        · have hs₂k : s₂ = .kind := lpis_hasType_sort_of_conv hsub hT hconv
          have hsk : s = .kind := by rw [hss₂, hs₂k]
          subst hsk
          have hnePi : ¬ LPiSBetaRConv S (.pi A B) (.sort .type) := fun hc ↦
            lpi_betaRConv_sort_ne_pi lpis_confluent embRules_noPiRootRed
              embRules_noSortRootRed (.symm _ _ hc)
          rcases (lpiMinus_classify hObj hnk1 hM₁).2.2 hPi hnePi with ⟨s₀, rfl⟩ | ⟨U, V, rfl⟩
          · have hconvEps : LPiSBetaRConv S (LPiTerm.arr (.const (.u s₀)) (.sort .type))
                (.pi A B) := lpimod_inv_const hM₁
            have hBconv : LPiSBetaRConv S (.sort .type) B :=
              (lpis_product_compatibility hconvEps).2
            have hsubConv : LPiSBetaRConv S (.sort .type) (LPiTerm.subst0 M₂ B) := by
              simpa using
                LPiBetaRConv.subst0 (.refl M₂) hBconv
            exact (hne (.symm _ _ (.trans _ _ _ hsubConv hconv))).elim
          · exact (hred U V rfl ⟨T, hM, hT⟩).elim
      · cases hEq

/-- Every `Type`-level `λΠ⁻/S` term in an object context lies in `IsInvTerm`. -/
theorem isInvTerm_of_lpiMinus {Γ : LPiCtx (EmbConst S)} {M A : LPiTerm (EmbConst S)}
    (hObj : IsObjectCtx S Γ) (hnk : NoKindRedex S Γ M)
    (hM : LPiSHasType S Γ M A) (hA : LPiSHasType S Γ A (.sort .type)) :
    IsInvTerm S M :=
  (lpiMinus_classify hObj hnk hM).1 hA

/-- Every `Type`-sorted `λΠ⁻/S` type in an object context lies in `IsInvType`. -/
theorem isInvType_of_lpiMinus {Γ : LPiCtx (EmbConst S)} {A : LPiTerm (EmbConst S)}
    (hObj : IsObjectCtx S Γ) (hnk : NoKindRedex S Γ A)
    (hA : LPiSHasType S Γ A (.sort .type)) :
    IsInvType S A :=
  (lpiMinus_classify hObj hnk hA).2.1 (.refl _)

/-- In an object context, a `λΠ⁻/S` application `M₁ M₂ : Type` must have the form `ε_s M₂` with
`M₂ : u_s`. -/
theorem lpiMinus_app_type_inv {Γ : LPiCtx (EmbConst S)} {M₁ M₂ : LPiTerm (EmbConst S)}
    (hObj : IsObjectCtx S Γ) (hnk : NoKindRedex S Γ (.app M₁ M₂))
    (hApp : LPiSHasType S Γ (.app M₁ M₂) (.sort .type)) :
    ∃ s : Srt, M₁ = .const (.eps s) ∧ LPiSHasType S Γ M₂ (.const (.u s)) := by
  have hInv : IsInvType S (.app M₁ M₂) := isInvType_of_lpiMinus hObj hnk hApp
  cases hInv with
  | @eps s _ _ =>
    rcases lpimod_inv_app hApp with ⟨A, _, hEps, hM₂, _⟩
    have hconvEps : LPiSBetaRConv S (LPiTerm.arr (.const (.u s)) (.sort .type)) (.pi A _) :=
      lpimod_inv_const hEps
    have hAconv : LPiSBetaRConv S (.const (.u s)) A := (lpis_product_compatibility hconvEps).1
    have hu : LPiSHasType S Γ (.const (.u s)) (.sort .type) :=
      .const (.u s) (lpimod_wf_of_hasType hApp)
    exact ⟨s, rfl, .conv hM₂ hu (.symm _ _ hAconv)⟩

/-- In an object context, a constant of type `Type` must be `u_s` for some sort `s`. -/
theorem lpiMinus_const_type_inv {Γ : LPiCtx (EmbConst S)} {c : EmbConst S}
    (hObj : IsObjectCtx S Γ) (hC : LPiSHasType S Γ (.const c) (.sort .type)) :
    ∃ s : Srt, c = .u s := by
  have hInv : IsInvType S (.const c) := isInvType_of_lpiMinus hObj .const hC
  cases hInv with
  | u s => exact ⟨s, rfl⟩

/-- In an object context, no variable can have type `Type`. -/
theorem lpiMinus_var_not_type {Γ : LPiCtx (EmbConst S)} {i : ℕ}
    (hObj : IsObjectCtx S Γ) (hV : LPiSHasType S Γ (.var i) (.sort .type)) : False := by
  have hInv : IsInvType S (.var i) := isInvType_of_lpiMinus hObj .var hV
  cases hInv

/-! ### Forward Translations Lie in `λΠ⁻/S` and `IsInvTerm` / `IsInvType` -/

private theorem trans_isInv_aux (hfunc : S.IsFunctional) :
    ∀ (n : ℕ) {Γ : PTSCtx Srt},
      (∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        IsInvTerm S (transTerm S Γ M)) ∧
      (∀ (A : PTSTerm Srt), sizeOf A ≤ n → PTSIsGammaType S Γ A →
        IsInvType S (transType S Γ A))
  | n, Γ => by
    have hterm : ∀ (M A : PTSTerm Srt), sizeOf M ≤ n → PTSHasType S Γ M A →
        IsInvTerm S (transTerm S Γ M) := by
      intro M A hsz hM
      cases M with
      | sort s₁ =>
        rcases pts_inv_sort hM with ⟨s₂, hax, _⟩
        rw [transTerm_sort hfunc Γ hax]
        exact .sdot hax
      | var i => rw [transTerm_var]; exact .var i
      | app M₁ M₂ =>
        rcases pts_inv_app hM with ⟨_, _, hM₁, hM₂, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih := (trans_isInv_aux hfunc k (Γ := Γ)).1
          have h1 : sizeOf M₁ ≤ k := by simp at hsz; omega
          have h2 : sizeOf M₂ ≤ k := by simp at hsz; omega
          rw [transTerm_app]
          exact .app (ih _ _ h1 hM₁) (ih _ _ h2 hM₂)
      | lam U V =>
        rcases pts_inv_lam hM with ⟨_, _, hV, hPi, _⟩
        rcases pts_inv_pi hPi with ⟨_, _, _, hU, _, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ihU := (trans_isInv_aux hfunc k (Γ := Γ)).2
          have ihV := (trans_isInv_aux hfunc k (Γ := U :: Γ)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transTerm_lam]
          exact .lam (ihU _ h1 (.of_hasType hU)) (ihV _ _ h2 hV)
      | pi U V =>
        rcases pts_inv_pi hM with ⟨s₁, s₂, s₃, hU, hV, hr, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ih1 := (trans_isInv_aux hfunc k (Γ := Γ)).1
          have ih2 := (trans_isInv_aux hfunc k (Γ := Γ)).2
          have ihV := (trans_isInv_aux hfunc k (Γ := U :: Γ)).1
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transTerm_pi hfunc hU hV hr]
          exact .app (.app (.pidot hr) (ih1 _ _ h1 hU))
            (.lam (ih2 _ h1 (.of_hasType hU)) (ihV _ _ h2 hV))
    refine ⟨hterm, ?_⟩
    intro A hsz hA
    rw [ptsIsGammaType_iff] at hA
    cases A with
    | sort s => rw [transType_sort]; exact .u s
    | pi U V =>
      rcases hA with ⟨_, ⟨_, hPi⟩ | ⟨_, hC⟩⟩
      · rcases pts_inv_pi hPi with ⟨_, _, _, hU, hV, _, _⟩
        cases n with
        | zero => simp at hsz
        | succ k =>
          have ihU := (trans_isInv_aux hfunc k (Γ := Γ)).2
          have ihV := (trans_isInv_aux hfunc k (Γ := U :: Γ)).2
          have h1 : sizeOf U ≤ k := by simp at hsz; omega
          have h2 : sizeOf V ≤ k := by simp at hsz; omega
          rw [transType_pi]
          exact .pi (ihU _ h1 (.of_hasType hU)) (ihV _ h2 (.of_hasType hV))
      · cases hC
    | var i =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · rw [transType_var hfunc hs]; exact .eps (.var i)
      · cases hC
    | app M N =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · rw [transType_app hfunc hs]; exact .eps (hterm _ _ hsz hs)
      · cases hC
    | lam U V =>
      rcases hA with ⟨_, ⟨_, hs⟩ | ⟨_, hC⟩⟩
      · rw [transType_lam hfunc hs]; exact .eps (hterm _ _ hsz hs)
      · cases hC

/-- Forward term translations satisfy `IsInvTerm`. -/
theorem transTerm_isInvTerm (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {M A : PTSTerm Srt}
    (hM : PTSHasType S Γ M A) : IsInvTerm S (transTerm S Γ M) :=
  (trans_isInv_aux hfunc (sizeOf M)).1 M A (le_refl _) hM

/-- Forward type translations satisfy `IsInvType`. -/
theorem transType_isInvType (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A : PTSTerm Srt}
    (hA : PTSIsGammaType S Γ A) : IsInvType S (transType S Γ A) :=
  (trans_isInv_aux hfunc (sizeOf A)).2 A (le_refl _) hA

/-- Any well-typed `IsInvTerm` or `IsInvType` automatically has `NoKindRedex`. -/
private theorem isInv_noKindRedex_aux :
    ∀ {M : LPiTerm (EmbConst S)} {Γ : LPiCtx (EmbConst S)},
      (IsInvTerm S M → ∀ T, LPiSHasType S Γ M T → LPiSHasType S Γ T (.sort .type) →
        NoKindRedex S Γ M) ∧
      (IsInvType S M → LPiSHasType S Γ M (.sort .type) → NoKindRedex S Γ M)
  | .sort _, _ => ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | .var _, _ => ⟨(fun _ _ _ _ ↦ .var), (fun h ↦ by cases h)⟩
  | .const _, _ => ⟨(fun _ _ _ _ ↦ .const), (fun _ _ ↦ .const)⟩
  | .app M₁ M₂, Γ => by
    have ih1 := isInv_noKindRedex_aux (M := M₁) (Γ := Γ)
    have ih2 := isInv_noKindRedex_aux (M := M₂) (Γ := Γ)
    constructor
    · intro h T hM hT
      cases h with
      | app h1 h2 =>
        rcases lpimod_inv_app hM with ⟨A, B, hM₁, hM₂, hconv⟩
        rcases (lpimod_correctness_of_types embSig_wf hM₁).2 with ⟨s, hPi⟩ | hEq
        · rcases lpimod_inv_pi hPi with ⟨s₁, s₂, s₃, hA, hB, hr, hconvS⟩
          rw [lpiRule_iff] at hr
          have hs₁ : s₁ = .type := hr.1
          subst hs₁
          have hsub : LPiSHasType S Γ (LPiTerm.subst0 M₂ B) (.sort s₂) :=
            lpimod_typing_subst0 embSig_closed hB hM₂
          have hs₂ : s₂ = .type := lpis_hasType_sort_of_conv hsub hT hconv
          have hs₃ : s₃ = s :=
            lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
          have hst : s = .type := by rw [← hs₃, ← hr.2, hs₂]
          subst hst
          refine .app (ih1.1 h1 _ hM₁ hPi) (ih2.1 h2 _ hM₂ hA) ?_
          intro _ _ hLam hK
          subst hLam
          exact atKindLevel_not_atTypeLevel hK ⟨T, hM, hT⟩
        · cases hEq
    · intro h hM
      cases h with
      | @eps s _ h2 =>
        rcases lpimod_inv_app hM with ⟨A, _, hEps, hM₂, _⟩
        have hconvEps : LPiSBetaRConv S (LPiTerm.arr (.const (.u s)) (.sort .type)) (.pi A _) :=
          lpimod_inv_const hEps
        have hAconv : LPiSBetaRConv S (.const (.u s)) A := (lpis_product_compatibility hconvEps).1
        have hu : LPiSHasType S Γ (.const (.u s)) (.sort .type) :=
          .const (.u s) (lpimod_wf_of_hasType hM)
        have hM₂u : LPiSHasType S Γ M₂ (.const (.u s)) := .conv hM₂ hu (.symm _ _ hAconv)
        exact .app .const (ih2.1 h2 _ hM₂u hu) (fun _ _ hEq ↦ by cases hEq)
  | .lam A M₀, Γ => by
    have ihA := isInv_noKindRedex_aux (M := A) (Γ := Γ)
    have ihM := isInv_noKindRedex_aux (M := M₀) (Γ := A :: Γ)
    constructor
    · intro h T hM hT
      cases h with
      | lam hA hM₀ =>
        rcases lpimod_inv_lam hM with ⟨W, s, hB, hPi, hconv⟩
        rcases lpimod_inv_pi hPi with ⟨s₁, s₂, s₃, hAt, hW, hr, hconvS⟩
        rw [lpiRule_iff] at hr
        have hs₁ : s₁ = .type := hr.1
        subst hs₁
        have hs : s = .type := lpis_hasType_sort_of_conv hPi hT hconv
        subst hs
        have hs₃ : s₃ = .type :=
          lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
        have hs₂ : s₂ = .type := by rw [hr.2, hs₃]
        subst hs₂
        exact .lam (ihA.2 hA hAt) (ihM.1 hM₀ _ hB hW)
    · intro h; cases h
  | .pi A B, Γ => by
    have ihA := isInv_noKindRedex_aux (M := A) (Γ := Γ)
    have ihB := isInv_noKindRedex_aux (M := B) (Γ := A :: Γ)
    constructor
    · intro h; cases h
    · intro h hM
      cases h with
      | pi hA hB =>
        rcases lpimod_inv_pi hM with ⟨s₁, s₂, s₃, hAt, hBt, hr, hconvS⟩
        rw [lpiRule_iff] at hr
        have hs₁ : s₁ = .type := hr.1
        subst hs₁
        have hs₃ : s₃ = .type :=
          lpi_betaRConv_sort_inj lpis_confluent embRules_noSortRootRed hconvS
        have hs₂ : s₂ = .type := by rw [hr.2, hs₃]
        subst hs₂
        exact .pi (ihA.2 hA hAt) (ihB.2 hB hBt)

/-- Forward type translations have no `Kind`-level `β`-redexes. -/
theorem transType_noKindRedex (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {A : PTSTerm Srt}
    (hA : PTSIsGammaType S Γ A) : NoKindRedex S (transCtx S Γ) (transType S Γ A) :=
  isInv_noKindRedex_aux.2 (transType_isInvType hfunc hA) (transType_hasType hfunc hA)

/-- Forward term translations have no `Kind`-level `β`-redexes. -/
theorem transTerm_noKindRedex (hfunc : S.IsFunctional) {Γ : PTSCtx Srt} {M A : PTSTerm Srt}
    (hM : PTSHasType S Γ M A) : NoKindRedex S (transCtx S Γ) (transTerm S Γ M) :=
  isInv_noKindRedex_aux.1 (transTerm_isInvTerm hfunc hM) (transType S Γ A)
    (embedding_completeness hfunc hM)
    (transType_hasType hfunc (pts_correctness_of_types hM))

end KindLevel

/-! ### Section 5.1 Example (`main.tex:752-766`) -/

/-- `I₁ = λ α : u_Type. λ x : ε_Type ((λ β : u_Type. β) α). x` (`main.tex:754-756`). -/
@[expose] def holI1 : LPiTerm (EmbConst holSpec) :=
  .lam (.const (.u .type))
    (.lam (.app (.const (.eps .type))
      (.app (.lam (.const (.u .type)) (.var 0)) (.var 0))) (.var 0))

/-- `I₂ = λ α : u_Type. λ x : ((λ β : u_Type. ε_Type β) α). x` (`main.tex:758-760`). -/
@[expose] def holI2 : LPiTerm (EmbConst holSpec) :=
  .lam (.const (.u .type))
    (.lam (.app (.lam (.const (.u .type)) (.app (.const (.eps .type)) (.var 0))) (.var 0))
      (.var 0))

/-- Example (`main.tex:752-756`): `I₁` belongs to `λΠ⁻/HOL` (its inner `β`-redex is at level
`Type`, not `Kind`). -/
theorem holI1_in_lpiMinus : IsLPiMinus holSpec [] holI1 := by
  have hu : LPiSHasType holSpec [] (.const (EmbConst.u ThreeSort.type)) (.sort .type) :=
    .const (EmbConst.u ThreeSort.type) .empty
  have hwf1 : LPiSWF holSpec [.const (EmbConst.u ThreeSort.type)] := .decl hu
  have hα : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.var 0) (.const (EmbConst.u ThreeSort.type)) := by
    simpa using
      LPiModHasType.var hwf1 (lpiCtxLookup_zero [] (.const (EmbConst.u ThreeSort.type)))
  have hu1 : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.const (EmbConst.u ThreeSort.type)) (.sort .type) := .const (EmbConst.u ThreeSort.type) hwf1
  have hwf2 : LPiSWF holSpec
      [.const (EmbConst.u ThreeSort.type), .const (EmbConst.u ThreeSort.type)] := .decl hu1
  have hβ : LPiSHasType holSpec
      [.const (EmbConst.u ThreeSort.type), .const (EmbConst.u ThreeSort.type)]
      (.var 0) (LPiTerm.shift 1 (.const (EmbConst.u ThreeSort.type))) :=
    .var hwf2 (lpiCtxLookup_zero [.const (EmbConst.u ThreeSort.type)]
      (.const (EmbConst.u ThreeSort.type)))
  have hu2 : LPiSHasType holSpec
      [.const (EmbConst.u ThreeSort.type), .const (EmbConst.u ThreeSort.type)]
      (LPiTerm.shift 1 (.const (EmbConst.u ThreeSort.type))) (.sort .type) :=
    .const (EmbConst.u ThreeSort.type) hwf2
  have hIdTy : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (LPiTerm.arr (.const (EmbConst.u ThreeSort.type)) (.const (EmbConst.u ThreeSort.type)))
      (.sort .type) := .pi hu1 hu2 (lpiRule_type .type)
  have hId : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0))
      (LPiTerm.arr (.const (EmbConst.u ThreeSort.type)) (.const (EmbConst.u ThreeSort.type))) :=
    .lam hβ hIdTy
  have hRedex : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0))
      (.const (EmbConst.u ThreeSort.type)) := by
    simpa [LPiTerm.arr_eq_pi] using
      LPiModHasType.app hId hα
  have hEpsRedex : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.app (.const (.eps .type))
        (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0)))
      (.sort .type) := lpis_app_eps hRedex
  have hwf3 : LPiSWF holSpec
      [.app (.const (EmbConst.eps ThreeSort.type))
        (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0)),
        .const (EmbConst.u ThreeSort.type)] := .decl hEpsRedex
  have hx : LPiSHasType holSpec
      [.app (.const (EmbConst.eps ThreeSort.type))
        (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0)),
        .const (EmbConst.u ThreeSort.type)]
      (.var 0)
      (LPiTerm.shift 1 (.app (.const (.eps .type))
        (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0)))) :=
    .var hwf3 (lpiCtxLookup_zero _ _)
  have hArr : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (LPiTerm.arr
        (.app (.const (.eps .type))
          (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0)))
        (.app (.const (.eps .type))
          (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0))))
      (.sort .type) :=
    .pi hEpsRedex (lpimod_typing_shift1 embSig_closed hEpsRedex hwf3) (lpiRule_type .type)
  have hPi : LPiSHasType holSpec []
      (.pi (.const (.u .type))
        (LPiTerm.arr
          (.app (.const (.eps .type))
            (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0)))
          (.app (.const (.eps .type))
            (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.var 0)) (.var 0)))))
      (.sort .type) := .pi hu hArr (lpiRule_type .type)
  have hI1 : LPiSHasType holSpec [] holI1 _ := .lam (.lam hx hArr) hPi
  refine ⟨⟨_, hI1⟩, .lam .const (.lam (.app .const (.app (.lam .const .var) .var ?_) ?_) .var)⟩
  · intro _ _ hEq hK
    injection hEq with h1 h2
    subst h1; subst h2
    exact atKindLevel_not_atTypeLevel hK ⟨.const (.u .type), hRedex, hu1⟩
  · intro _ _ hEq; cases hEq

/-- Example (`main.tex:757-765`): `I₂` is well-typed in `λΠ/HOL`, is *not* in `λΠ⁻/HOL` (it
contains a `Kind`-level `β`-redex), and `β`-reduces in one step to `|I| ∈ λΠ⁻/HOL`. -/
theorem holI2_not_in_lpiMinus :
    (∃ C, LPiSHasType holSpec [] holI2 C) ∧
    ¬ IsLPiMinus holSpec [] holI2 ∧
    LPiBetaStep holI2 holPolyIdEmb ∧
    IsLPiMinus holSpec [] holPolyIdEmb := by
  have hu : LPiSHasType holSpec [] (.const (EmbConst.u ThreeSort.type)) (.sort .type) :=
    .const (EmbConst.u ThreeSort.type) .empty
  have hwf1 : LPiSWF holSpec [.const (EmbConst.u ThreeSort.type)] := .decl hu
  have hα : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.var 0) (.const (EmbConst.u ThreeSort.type)) := by
    simpa using
      LPiModHasType.var hwf1 (lpiCtxLookup_zero [] (.const (EmbConst.u ThreeSort.type)))
  have hu1 : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.const (EmbConst.u ThreeSort.type)) (.sort .type) := .const (EmbConst.u ThreeSort.type) hwf1
  have hwf2 : LPiSWF holSpec
      [.const (EmbConst.u ThreeSort.type), .const (EmbConst.u ThreeSort.type)] := .decl hu1
  have hβ : LPiSHasType holSpec
      [.const (EmbConst.u ThreeSort.type), .const (EmbConst.u ThreeSort.type)]
      (.var 0) (.const (EmbConst.u ThreeSort.type)) := by
    simpa using
      LPiModHasType.var hwf2 (lpiCtxLookup_zero [.const (EmbConst.u ThreeSort.type)]
        (.const (EmbConst.u ThreeSort.type)))
  have hEpsβ : LPiSHasType holSpec
      [.const (EmbConst.u ThreeSort.type), .const (EmbConst.u ThreeSort.type)]
      (.app (.const (.eps .type)) (.var 0)) (LPiTerm.shift 1 (.sort .type)) := lpis_app_eps hβ
  have hFunK : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (LPiTerm.arr (.const (EmbConst.u ThreeSort.type)) (.sort .type)) (.sort .kind) :=
    .pi hu1 (.sort hwf2 lpiAx_type_kind) (lpiRule_type .kind)
  have hLam : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.lam (.const (EmbConst.u ThreeSort.type)) (.app (.const (.eps .type)) (.var 0)))
      (LPiTerm.arr (.const (EmbConst.u ThreeSort.type)) (.sort .type)) := .lam hEpsβ hFunK
  have hRedex : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (.app (.lam (.const (EmbConst.u ThreeSort.type)) (.app (.const (.eps .type)) (.var 0)))
        (.var 0))
      (.sort .type) := by
    simpa [LPiTerm.arr_eq_pi] using
      LPiModHasType.app hLam hα
  have hwf3 : LPiSWF holSpec
      [.app (.lam (.const (EmbConst.u ThreeSort.type))
        (.app (.const (EmbConst.eps ThreeSort.type)) (.var 0))) (.var 0),
        .const (EmbConst.u ThreeSort.type)] := .decl hRedex
  have hx : LPiSHasType holSpec
      [.app (.lam (.const (EmbConst.u ThreeSort.type))
        (.app (.const (EmbConst.eps ThreeSort.type)) (.var 0))) (.var 0),
        .const (EmbConst.u ThreeSort.type)]
      (.var 0)
      (LPiTerm.shift 1 (.app (.lam (.const (EmbConst.u ThreeSort.type))
        (.app (.const (.eps .type)) (.var 0))) (.var 0))) :=
    .var hwf3 (lpiCtxLookup_zero _ _)
  have hArr : LPiSHasType holSpec [.const (EmbConst.u ThreeSort.type)]
      (LPiTerm.arr
        (.app (.lam (.const (EmbConst.u ThreeSort.type))
          (.app (.const (.eps .type)) (.var 0))) (.var 0))
        (.app (.lam (.const (EmbConst.u ThreeSort.type))
          (.app (.const (.eps .type)) (.var 0))) (.var 0)))
      (.sort .type) :=
    .pi hRedex (lpimod_typing_shift1 embSig_closed hRedex hwf3) (lpiRule_type .type)
  have hPi : LPiSHasType holSpec []
      (.pi (.const (.u .type))
        (LPiTerm.arr
          (.app (.lam (.const (EmbConst.u ThreeSort.type))
            (.app (.const (.eps .type)) (.var 0))) (.var 0))
          (.app (.lam (.const (EmbConst.u ThreeSort.type))
            (.app (.const (.eps .type)) (.var 0))) (.var 0))))
      (.sort .type) := .pi hu hArr (lpiRule_type .type)
  have hI2 : LPiSHasType holSpec [] holI2 _ := .lam (.lam hx hArr) hPi
  refine ⟨⟨_, hI2⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, hnk⟩
    cases hnk with
    | lam _ hnk1 =>
      cases hnk1 with
      | lam hnkR _ =>
        cases hnkR with
        | app _ _ hno =>
          exact hno _ _ rfl ⟨.sort .type, hRedex, .sort hwf1 lpiAx_type_kind⟩
  · have hb : LPiBetaStep (Const := EmbConst holSpec)
        (.app (.lam (.const (EmbConst.u ThreeSort.type))
          (.app (.const (.eps .type)) (.var 0))) (.var 0))
        (.app (.const (.eps .type)) (.var 0)) := by
      simpa using
        LPiBetaStep.beta (Const := EmbConst holSpec) (.const (EmbConst.u ThreeSort.type))
          (.app (.const (EmbConst.eps ThreeSort.type)) (.var 0)) (.var 0)
    exact .lamR (.lamL hb)
  · exact ⟨⟨holPolyIdEmbTy, holPolyIdEmb_typed.1⟩,
      .lam .const (.lam (.app .const .var (fun _ _ hEq ↦ by cases hEq)) .var)⟩

end Papers.arxiv_1504_05038
