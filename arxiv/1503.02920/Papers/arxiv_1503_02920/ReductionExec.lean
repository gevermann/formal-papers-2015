module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.ReductionR1to6
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Soundness and Termination of Executable Reduction Rules 1–7

This module defines `reduceStep`, `reduceLoop`, and `reduceAll`, and proves soundness,
strict termination, `IsIrreducible` characterization, and total preprocessing guarantees.

## Main definitions

* `Papers.arxiv_1503_02920.reduceStep`, `reduceLoop`, `reduceAll`: executable R-Rules 1–7 step
  and bounded-fuel preprocessing loop.

## Main results

* `Papers.arxiv_1503_02920.reduceStep_sound`, `reduceStep_none_spec`: soundness, strict decrease
  of `k + (formulaVars F).length`, and `IsIrreducible` characterization of `reduceStep`.
* `Papers.arxiv_1503_02920.reduceAll_spec`: total preprocessing guarantees.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL

/-- One step of R-Rules 1–7 plus kernelization's large-clause rule. -/
@[expose] def reduceStep (F : CNF ℕ) (k : ℕ) : Option (CNF ℕ × ℕ) :=
  match reduceR1to6Step F k with
  | some p => some p
  | none =>
    if 0 < k then
      match findLit F (fun z =>
          decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
          F.all (fun c => !decide (z ∈ c ∨ z.negate ∈ c) || hasOneNegLit F z c)) with
      | some z =>
        match extractClause (fun c => decide (z ∈ c)) F with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, rest2) =>
            match extractClause (fun c => decide (z.negate ∈ c)) rest2 with
            | some (c₃, rest3) =>
              match extractClause (fun c => decide (z.negate ∈ c)) rest3 with
              | some (c₄, rest4) =>
                let c₁' := c₁.filter (· ≠ z)
                let c₂' := c₂.filter (· ≠ z)
                let c₃' := c₃.filter (· ≠ z.negate)
                let c₄' := c₄.filter (· ≠ z.negate)
                let res := [resolvent c₁' c₃', resolvent c₂' c₃',
                  resolvent c₁' c₄', resolvent c₂' c₄']
                some (cleanCNF (res ++ rest4), k)
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none
    else none

/-- Repeatedly apply `reduceStep` up to `fuel` steps, stopping early once `k = 0`, `2 * k ≤ m`,
`m < k`, or no rule applies. -/
@[expose] def reduceLoop : ℕ → CNF ℕ → ℕ → CNF ℕ × ℕ
  | 0, F, k => (F, k)
  | fuel + 1, F, k =>
    if k = 0 ∨ 2 * k ≤ F.length ∨ F.length < k then (F, k)
    else match reduceStep F k with
      | none => (F, k)
      | some (F', k') => reduceLoop fuel F' k'

theorem reduceLoop_succ (fuel : ℕ) (F : CNF ℕ) (k : ℕ) :
    reduceLoop (fuel + 1) F k =
      if k = 0 ∨ 2 * k ≤ F.length ∨ F.length < k then (F, k)
      else match reduceStep F k with
        | none => (F, k)
        | some (F', k') => reduceLoop fuel F' k' := rfl

/-- Total reduction phase: normalize `F`, check trivial Yes/No, and iterate `reduceStep` enough
times to guarantee reaching either a trivially decided instance or an irreducible kernelized
instance. -/
@[expose] def reduceAll (F : CNF ℕ) (k : ℕ) : CNF ℕ × ℕ :=
  let F₀ := cleanCNF F
  if k = 0 ∨ 2 * k ≤ F₀.length ∨ F₀.length < k then (F₀, k)
  else reduceLoop (F₀.length + F₀.vars.length + 1) F₀ k


/-! ### Soundness and characterization of `reduceStep` -/

/-- If `reduceStep F k = some (F', k')` on a well-formed formula `F`, then `F'` is well-formed,
`(F, k)` is equivalent to `(F', k')`, `k' ≤ k`, `F'.length ≤ F.length`, all variables of `F'`
appear in `F`, and the termination measure `k + (formulaVars F).length` strictly decreases. -/
theorem reduceStep_sound {F F' : CNF ℕ} {k k' : ℕ} (hwf : WellFormedCNF F)
    (h : reduceStep F k = some (F', k')) :
    WellFormedCNF F' ∧ (YesInstance F k ↔ YesInstance F' k') ∧
      k' ≤ k ∧ F'.length ≤ F.length ∧ (∀ v ∈ F'.vars, v ∈ F.vars) ∧
      k' + (formulaVars F').length < k + (formulaVars F).length := by
  unfold reduceStep at h
  cases hr16 : reduceR1to6Step F k with
  | some p =>
    simp only [hr16, Option.some.injEq] at h
    subst h
    obtain ⟨hwf', hiff, hlt, hlen, hsub⟩ := reduceR1to6Step_sound hwf hr16
    have hvle := length_formulaVars_le_of_subset hsub
    exact ⟨hwf', hiff, hlt.le, hlen, hsub, by omega⟩
  | none =>
    simp only [hr16] at h
    split_ifs at h with hk
    obtain ⟨hirred, _⟩ := reduceR1to6Step_none_spec hwf hk hr16
    cases hr7 : findLit F (fun z =>
        decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
        F.all (fun c => !decide (z ∈ c ∨ z.negate ∈ c) || hasOneNegLit F z c)) with
    | none => rw [hr7] at h; cases h
    | some z =>
      rw [hr7] at h; dsimp only at h
      obtain ⟨_, hpz⟩ := findLit_eq_some hr7
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hpz
      cases he1 : extractClause (fun c => decide (z ∈ c)) F with
      | none => rw [he1] at h; cases h
      | some p1 =>
        rcases p1 with ⟨c₁, rest1⟩
        rw [he1] at h; dsimp only at h
        cases he2 : extractClause (fun c => decide (z ∈ c)) rest1 with
        | none => rw [he2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨c₂, rest2⟩
          rw [he2] at h; dsimp only at h
          cases he3 : extractClause (fun c => decide (z.negate ∈ c)) rest2 with
          | none => rw [he3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨c₃, rest3⟩
            rw [he3] at h; dsimp only at h
            cases he4 : extractClause (fun c => decide (z.negate ∈ c)) rest3 with
            | none => rw [he4] at h; cases h
            | some p4 =>
              rcases p4 with ⟨c₄, rest4⟩
              rw [he4] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff he1
              obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff he2
              obtain ⟨hz3, hp3⟩ := extractClause_eq_some_iff he3
              obtain ⟨hz4, hp4⟩ := extractClause_eq_some_iff he4
              simp only [decide_eq_true_eq] at hz1 hz2 hz3 hz4
              have hperm : F.Perm (c₁ :: c₂ :: c₃ :: c₄ :: rest4) :=
                hp1.trans ((hp2.trans ((hp3.trans (hp4.cons c₃)).cons c₂)).cons c₁)
              have hc₁_mem : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
              have hc₂_mem : c₂ ∈ F :=
                hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
              have hc₃_mem : c₃ ∈ F := hperm.symm.subset
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hc₄_mem : c₄ ∈ F := hperm.symm.subset
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
              have hc₁_nneg : z.negate ∉ c₁ := hirred.no_taut_pair hc₁_mem hz1
              have hc₂_nneg : z.negate ∉ c₂ := hirred.no_taut_pair hc₂_mem hz2
              have hc₃_npos : z ∉ c₃ := by
                have := hirred.no_taut_pair hc₃_mem hz3; rwa [negate_negate] at this
              have hc₄_npos : z ∉ c₄ := by
                have := hirred.no_taut_pair hc₄_mem hz4; rwa [negate_negate] at this
              have hrest_z : litOcc rest4 z = 0 := by
                have hlt := litOcc_perm hperm z
                rw [litOcc_cons, litOcc_cons, litOcc_cons, litOcc_cons] at hlt
                simp only [hz1, hz2, hc₃_npos, hc₄_npos, ↓reduceIte] at hlt; omega
              have hrest_zn : litOcc rest4 z.negate = 0 := by
                have hlt := litOcc_perm hperm z.negate
                rw [litOcc_cons, litOcc_cons, litOcc_cons, litOcc_cons] at hlt
                simp only [hc₁_nneg, hc₂_nneg, hz3, hz4, ↓reduceIte] at hlt; omega
              have extract_y {c : Clause ℕ} (hcF : c ∈ F) (hzc : z ∈ c ∨ z.negate ∈ c) :
                  ∃ y ∈ c, y ≠ z ∧ y ≠ z.negate ∧ litOcc F y.negate = 1 := by
                have hhas := (hpz.2 c hcF).resolve_left (not_not.mpr hzc)
                simp only [hasOneNegLit_eq_any, List.any_eq_true, decide_eq_true_eq] at hhas
                exact hhas
              obtain ⟨y₁, hy1c, hy1z, hy1zn, hy1o⟩ := extract_y hc₁_mem (Or.inl hz1)
              obtain ⟨y₂, hy2c, hy2z, hy2zn, hy2o⟩ := extract_y hc₂_mem (Or.inl hz2)
              obtain ⟨y₃, hy3c, hy3z, hy3zn, hy3o⟩ := extract_y hc₃_mem (Or.inr hz3)
              obtain ⟨y₄, hy4c, hy4z, hy4zn, hy4o⟩ := extract_y hc₄_mem (Or.inr hz4)
              have ne_neg_of_one {u v : Literal ℕ} (hu : litOcc F u.negate = 1)
                  (hv : litOcc F v.negate = 1) : v ≠ u.negate := by
                intro e
                have hu1 : litOcc F u = 1 := by
                  rw [← negate_negate u, ← e]; exact hv
                exact hirred.noR3 u ⟨hu1, hu⟩
              have hy12 : y₂ ≠ y₁.negate := ne_neg_of_one hy1o hy2o
              have hy34 : y₄ ≠ y₃.negate := ne_neg_of_one hy3o hy4o
              set c₁' := c₁.filter (· ≠ z)
              set c₂' := c₂.filter (· ≠ z)
              set c₃' := c₃.filter (· ≠ z.negate)
              set c₄' := c₄.filter (· ≠ z.negate)
              set C₁ := c₁'.filter (· ≠ y₁)
              set C₂ := c₂'.filter (· ≠ y₂)
              set C₃ := c₃'.filter (· ≠ y₃)
              set C₄ := c₄'.filter (· ≠ y₄)
              have hpc₁' : c₁'.Perm (y₁ :: C₁) := clause_perm_cons_filter
                ((hwf c₁ hc₁_mem).1.filter _) (List.mem_filter.mpr ⟨hy1c, by simp [hy1z]⟩)
              have hpc₂' : c₂'.Perm (y₂ :: C₂) := clause_perm_cons_filter
                ((hwf c₂ hc₂_mem).1.filter _) (List.mem_filter.mpr ⟨hy2c, by simp [hy2z]⟩)
              have hpc₃' : c₃'.Perm (y₃ :: C₃) := clause_perm_cons_filter
                ((hwf c₃ hc₃_mem).1.filter _) (List.mem_filter.mpr ⟨hy3c, by simp [hy3zn]⟩)
              have hpc₄' : c₄'.Perm (y₄ :: C₄) := clause_perm_cons_filter
                ((hwf c₄ hc₄_mem).1.filter _) (List.mem_filter.mpr ⟨hy4c, by simp [hy4zn]⟩)
              have hpc₁ : c₁.Perm (z :: y₁ :: C₁) :=
                (clause_perm_cons_filter (hwf c₁ hc₁_mem).1 hz1).trans (hpc₁'.cons _)
              have hpc₂ : c₂.Perm (z :: y₂ :: C₂) :=
                (clause_perm_cons_filter (hwf c₂ hc₂_mem).1 hz2).trans (hpc₂'.cons _)
              have hpc₃ : c₃.Perm (z.negate :: y₃ :: C₃) :=
                (clause_perm_cons_filter (hwf c₃ hc₃_mem).1 hz3).trans (hpc₃'.cons _)
              have hpc₄ : c₄.Perm (z.negate :: y₄ :: C₄) :=
                (clause_perm_cons_filter (hwf c₄ hc₄_mem).1 hz4).trans (hpc₄'.cons _)
              have hcf1 : List.Forall₂ List.Perm (c₁ :: c₂ :: c₃ :: c₄ :: rest4)
                  ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
                    (z.negate :: y₄ :: C₄) :: rest4) :=
                .cons hpc₁ (.cons hpc₂ (.cons hpc₃ (.cons hpc₄ (forall₂_perm_refl rest4))))
              have hcf2 : List.Forall₂ List.Perm
                  ([resolvent c₁' c₃', resolvent c₂' c₃', resolvent c₁' c₄',
                    resolvent c₂' c₄'] ++ rest4)
                  (resolvent (y₁ :: C₁) (y₃ :: C₃) :: resolvent (y₂ :: C₂) (y₃ :: C₃) ::
                    resolvent (y₁ :: C₁) (y₄ :: C₄) :: resolvent (y₂ :: C₂) (y₄ :: C₄) :: rest4) :=
                .cons (res_perm hpc₁' hpc₃') (.cons (res_perm hpc₂' hpc₃')
                  (.cons (res_perm hpc₁' hpc₄') (.cons (res_perm hpc₂' hpc₄')
                    (forall₂_perm_refl rest4))))
              have hC1 : z ∉ y₁ :: C₁ ∧ z.negate ∉ y₁ :: C₁ :=
                ⟨fun hm => by have := hpc₁'.symm.subset hm; simp [c₁'] at this,
                 fun hm => hc₁_nneg (List.mem_of_mem_filter (hpc₁'.symm.subset hm))⟩
              have hC2 : z ∉ y₂ :: C₂ ∧ z.negate ∉ y₂ :: C₂ :=
                ⟨fun hm => by have := hpc₂'.symm.subset hm; simp [c₂'] at this,
                 fun hm => hc₂_nneg (List.mem_of_mem_filter (hpc₂'.symm.subset hm))⟩
              have hC3 : z ∉ y₃ :: C₃ ∧ z.negate ∉ y₃ :: C₃ :=
                ⟨fun hm => hc₃_npos (List.mem_of_mem_filter (hpc₃'.symm.subset hm)),
                 fun hm => by have := hpc₃'.symm.subset hm; simp [c₃'] at this⟩
              have hC4 : z ∉ y₄ :: C₄ ∧ z.negate ∉ y₄ :: C₄ :=
                ⟨fun hm => hc₄_npos (List.mem_of_mem_filter (hpc₄'.symm.subset hm)),
                 fun hm => by have := hpc₄'.symm.subset hm; simp [c₄'] at this⟩
              have hocc {y : Literal ℕ} (hyo : litOcc F y.negate = 1) :
                  litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
                    (z.negate :: y₄ :: C₄) :: rest4) y.negate ≤ 1 := by
                rw [← litOcc_congr_clauses hcf1, ← litOcc_perm hperm]; omega
              set out := cleanCNF ([resolvent c₁' c₃', resolvent c₂' c₃',
                resolvent c₁' c₄', resolvent c₂' c₄'] ++ rest4)
              have hsub : ∀ v ∈ out.vars, v ∈ F.vars := by
                intro v hv
                have hv' := mem_vars_cleanCNF hv
                simp only [CNF.mem_vars, hperm.mem_iff]
                obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv'
                simp only [List.cons_append, List.nil_append, List.mem_cons] at hd
                rcases hd with rfl | rfl | rfl | rfl | hd
                · rw [mem_resolvent_iff] at hlb
                  rcases hlb with hlb | hlb
                  · exact ⟨c₁, List.mem_cons_self, b, List.mem_of_mem_filter hlb⟩
                  · exact ⟨c₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                      b, List.mem_of_mem_filter hlb⟩
                · rw [mem_resolvent_iff] at hlb
                  rcases hlb with hlb | hlb
                  · exact ⟨c₂, List.mem_cons_of_mem _ List.mem_cons_self, b,
                      List.mem_of_mem_filter hlb⟩
                  · exact ⟨c₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                      b, List.mem_of_mem_filter hlb⟩
                · rw [mem_resolvent_iff] at hlb
                  rcases hlb with hlb | hlb
                  · exact ⟨c₁, List.mem_cons_self, b, List.mem_of_mem_filter hlb⟩
                  · exact ⟨c₄, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self)), b, List.mem_of_mem_filter hlb⟩
                · rw [mem_resolvent_iff] at hlb
                  rcases hlb with hlb | hlb
                  · exact ⟨c₂, List.mem_cons_of_mem _ List.mem_cons_self, b,
                      List.mem_of_mem_filter hlb⟩
                  · exact ⟨c₄, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self)), b, List.mem_of_mem_filter hlb⟩
                · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))), b, hlb⟩
              have hz_not_out : z.1 ∉ out.vars := by
                intro hz_in
                have hv' := mem_vars_cleanCNF hz_in
                obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv'
                have hlit : (z.1, b) = z ∨ (z.1, b) = z.negate := by
                  rcases z with ⟨v, bz⟩
                  cases b <;> cases bz <;> simp [Std.Sat.Literal.negate]
                have hnot_c {c : Clause ℕ} (h1 : z ∉ c) (h2 : z.negate ∉ c) : (z.1, b) ∉ c := by
                  rcases hlit with he | he <;> rw [he]
                  · exact h1
                  · exact h2
                have hn1 : (z.1, b) ∉ c₁' :=
                  hnot_c (by simp [c₁']) (fun hm => hc₁_nneg (List.mem_of_mem_filter hm))
                have hn2 : (z.1, b) ∉ c₂' :=
                  hnot_c (by simp [c₂']) (fun hm => hc₂_nneg (List.mem_of_mem_filter hm))
                have hn3 : (z.1, b) ∉ c₃' :=
                  hnot_c (fun hm => hc₃_npos (List.mem_of_mem_filter hm)) (by simp [c₃'])
                have hn4 : (z.1, b) ∉ c₄' :=
                  hnot_c (fun hm => hc₄_npos (List.mem_of_mem_filter hm)) (by simp [c₄'])
                simp only [List.cons_append, List.nil_append, List.mem_cons] at hd
                rcases hd with rfl | rfl | rfl | rfl | hd
                · rw [mem_resolvent_iff] at hlb; exact hlb.elim hn1 hn3
                · rw [mem_resolvent_iff] at hlb; exact hlb.elim hn2 hn3
                · rw [mem_resolvent_iff] at hlb; exact hlb.elim hn1 hn4
                · rw [mem_resolvent_iff] at hlb; exact hlb.elim hn2 hn4
                · exact hnot_c ((litOcc_eq_zero_iff rest4 z).mp hrest_z d hd)
                    ((litOcc_eq_zero_iff rest4 z.negate).mp hrest_zn d hd) hlb
              have hz_in_F : z.1 ∈ F.vars :=
                (varDeg_pos_iff F z.1).mp (by rw [varDeg_eq_litOcc_add_negate]; omega)
              have hv_lt : (formulaVars out).length < (formulaVars F).length :=
                length_formulaVars_lt_of_ssubset hsub hz_not_out hz_in_F
              refine ⟨wellFormedCNF_cleanCNF _, ?_, le_rfl, ?_, hsub, by omega⟩
              · rw [yesInstance_perm hperm, yesInstance_congr_clauses hcf1,
                  yesInstance_cleanCNF_iff, yesInstance_congr_clauses hcf2]
                exact lemma_lemchen2 hrest_z hrest_zn hC1 hC2 hC3 hC4 hy12 hy34
                  (hocc hy1o) (hocc hy2o) (hocc hy3o) (hocc hy4o) k
              · have hlen := hperm.length_eq
                have hc : out.length ≤ ([resolvent c₁' c₃', resolvent c₂' c₃',
                  resolvent c₁' c₄', resolvent c₂' c₄'] ++ rest4).length := length_cleanCNF_le _
                simp only [List.length_cons, List.length_append, List.length_nil] at hlen hc
                omega

/-- If `reduceStep F k = none` on a well-formed formula `F` with `0 < k`, then `F` is
`IsIrreducible` and every clause of `F` has length `< k`. -/
theorem reduceStep_none_spec {F : CNF ℕ} {k : ℕ} (hwf : WellFormedCNF F) (hk : 0 < k)
    (h : reduceStep F k = none) :
    IsIrreducible F ∧ ∀ c ∈ F, c.length < k := by
  unfold reduceStep at h
  cases hr16 : reduceR1to6Step F k with
  | some p => simp [hr16] at h
  | none =>
    simp only [hr16, hk, ↓reduceIte] at h
    obtain ⟨hirred16, hsmall⟩ := reduceR1to6Step_none_spec hwf hk hr16
    have hnoR7 : ∀ z : Literal ℕ, IsIJLiteral F z 2 2 →
        ∃ c ∈ F, (z ∈ c ∨ z.negate ∈ c) ∧
          ∀ y ∈ c, y ≠ z → y ≠ z.negate → 2 ≤ litOcc F y.negate := by
      cases hr7 : findLit F (fun z =>
          decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
          F.all (fun c => !decide (z ∈ c ∨ z.negate ∈ c) || hasOneNegLit F z c)) with
      | some z =>
        obtain ⟨_, hpz⟩ := findLit_eq_some hr7
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
        have hex1 : ∃ c ∈ F, decide (z ∈ c) = true := by
          obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff F z).mp (by omega)
          exact ⟨c, hc, decide_eq_true hzc⟩
        cases he1 : extractClause (fun c => decide (z ∈ c)) F with
        | none => exact absurd he1 (extractClause_ne_none_of_exists hex1)
        | some p1 =>
          rcases p1 with ⟨c₁, rest1⟩
          obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff he1
          simp only [decide_eq_true_eq] at hz1
          have hc₁_nneg : z.negate ∉ c₁ :=
            hirred16.no_taut_pair (hp1.symm.subset List.mem_cons_self) hz1
          have hr1_z : litOcc rest1 z = 1 := by
            have := litOcc_rest_of_perm (z := z) hp1; simp [hz1] at this; omega
          have hr1_zn : litOcc rest1 z.negate = 2 := by
            have := litOcc_rest_of_perm (z := z.negate) hp1; simp [hc₁_nneg] at this; omega
          have hex2 : ∃ c ∈ rest1, decide (z ∈ c) = true := by
            obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff rest1 z).mp (by omega)
            exact ⟨c, hc, decide_eq_true hzc⟩
          cases he2 : extractClause (fun c => decide (z ∈ c)) rest1 with
          | none => exact absurd he2 (extractClause_ne_none_of_exists hex2)
          | some p2 =>
            rcases p2 with ⟨c₂, rest2⟩
            obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff he2
            simp only [decide_eq_true_eq] at hz2
            have hc₂_nneg : z.negate ∉ c₂ := hirred16.no_taut_pair
              (hp1.symm.subset (List.mem_cons_of_mem _ (hp2.symm.subset List.mem_cons_self))) hz2
            have hr2_zn : litOcc rest2 z.negate = 2 := by
              have := litOcc_rest_of_perm (z := z.negate) hp2; simp [hc₂_nneg] at this; omega
            have hex3 : ∃ c ∈ rest2, decide (z.negate ∈ c) = true := by
              obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff rest2 z.negate).mp (by omega)
              exact ⟨c, hc, decide_eq_true hzc⟩
            cases he3 : extractClause (fun c => decide (z.negate ∈ c)) rest2 with
            | none => exact absurd he3 (extractClause_ne_none_of_exists hex3)
            | some p3 =>
              rcases p3 with ⟨c₃, rest3⟩
              obtain ⟨hz3, hp3⟩ := extractClause_eq_some_iff he3
              simp only [decide_eq_true_eq] at hz3
              have hr3_zn : litOcc rest3 z.negate = 1 := by
                have := litOcc_rest_of_perm (z := z.negate) hp3; simp [hz3] at this; omega
              have hex4 : ∃ c ∈ rest3, decide (z.negate ∈ c) = true := by
                obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff rest3 z.negate).mp (by omega)
                exact ⟨c, hc, decide_eq_true hzc⟩
              cases he4 : extractClause (fun c => decide (z.negate ∈ c)) rest3 with
              | none => exact absurd he4 (extractClause_ne_none_of_exists hex4)
              | some p4 =>
                rcases p4 with ⟨c₄, rest4⟩
                rw [hr7] at h; dsimp only at h
                rw [he1] at h; dsimp only at h
                rw [he2] at h; dsimp only at h
                rw [he3] at h; dsimp only at h
                rw [he4] at h; cases h
      | none =>
        intro z ⟨h1, h2⟩
        have hf := findLit_eq_none hr7 z (by omega)
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, List.all_eq_false] at hf
        obtain ⟨c, hcF, hcond⟩ := hf.resolve_left (fun h => h ⟨h1, h2⟩)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hcond
        refine ⟨c, hcF, by_contra fun hn => hcond.1 (not_or.mp hn), fun y hyc hyz hyzn => ?_⟩
        have hy_pos : 0 < litOcc F y.negate :=
          hirred16.no_pure ((litOcc_pos_iff F y).mpr ⟨c, hcF, hyc⟩)
        have hne1 : litOcc F y.negate ≠ 1 := by
          intro he1
          apply hcond.2
          simp only [hasOneNegLit_eq_any, List.any_eq_true, decide_eq_true_eq]
          exact ⟨y, hyc, hyz, hyzn, he1⟩
        omega
    exact ⟨⟨hirred16, hnoR7⟩, hsmall⟩

/-! ### Convergence of `reduceLoop`, `reduceAll`, `reduceR1to6Loop`, and `reduceR1to6All` -/

theorem reduceLoop_spec :
    ∀ (fuel : ℕ) (F : CNF ℕ) (k : ℕ),
      WellFormedCNF F →
      k + (formulaVars F).length < fuel →
      let res := reduceLoop fuel F k
      WellFormedCNF res.1 ∧
      (YesInstance F k ↔ YesInstance res.1 res.2) ∧
      res.2 ≤ k ∧
      res.1.length ≤ F.length ∧
      (∀ v ∈ res.1.vars, v ∈ F.vars) ∧
      ((res.2 = 0 ∨ 2 * res.2 ≤ res.1.length ∨ res.1.length < res.2) ∨
        (IsIrreducible res.1 ∧ 0 < res.2 ∧ res.1.length < 2 * res.2 ∧
          res.2 ≤ res.1.length ∧ ∀ c ∈ res.1, c.length < res.2))
  | 0, _, _, _, hfuel => by omega
  | fuel + 1, F, k, hwf, hfuel => by
    simp only [reduceLoop]
    split_ifs with hstop
    · exact ⟨hwf, Iff.rfl, le_rfl, le_rfl, fun _ h => h, Or.inl hstop⟩
    · have hk_pos : 0 < k := by omega
      cases hstep : reduceStep F k with
      | none =>
        obtain ⟨hirred, hsmall⟩ := reduceStep_none_spec hwf hk_pos hstep
        dsimp only
        exact ⟨hwf, Iff.rfl, le_rfl, le_rfl, fun _ h => h,
          Or.inr ⟨hirred, hk_pos, by omega, by omega, hsmall⟩⟩
      | some p =>
        rcases p with ⟨F', k'⟩
        obtain ⟨hwf', hiff, hkle, hlen, hsub, hmeas⟩ := reduceStep_sound hwf hstep
        have hih := reduceLoop_spec fuel F' k' hwf' (by omega)
        dsimp only
        exact ⟨hih.1, hiff.trans hih.2.1, hih.2.2.1.trans hkle, hih.2.2.2.1.trans hlen,
          fun v hv => hsub v (hih.2.2.2.2.1 v hv), hih.2.2.2.2.2⟩

/-- Total specification of `reduceAll`: preserves `YesInstance`, produces a well-formed formula
with `k' ≤ k`, `F'.length ≤ (cleanCNF F).length`, `F'.vars ⊆ (cleanCNF F).vars`, and terminates
either in a trivially decided case (`k' = 0`, `2 * k' ≤ m'`, or `m' < k'`) or in an irreducible
kernelized instance (`IsIrreducible F'`, `0 < k' ≤ m' < 2 * k'`, and every clause has `< k'`
literals). -/
theorem reduceAll_spec (F : CNF ℕ) (k : ℕ) :
    let res := reduceAll F k
    WellFormedCNF res.1 ∧
    (YesInstance F k ↔ YesInstance res.1 res.2) ∧
    res.2 ≤ k ∧
    res.1.length ≤ (cleanCNF F).length ∧
    (∀ v ∈ res.1.vars, v ∈ (cleanCNF F).vars) ∧
    ((res.2 = 0 ∨ 2 * res.2 ≤ res.1.length ∨ res.1.length < res.2) ∨
      (IsIrreducible res.1 ∧ 0 < res.2 ∧ res.1.length < 2 * res.2 ∧
        res.2 ≤ res.1.length ∧ ∀ c ∈ res.1, c.length < res.2)) := by
  unfold reduceAll
  dsimp only
  set F₀ := cleanCNF F
  have hwf0 : WellFormedCNF F₀ := wellFormedCNF_cleanCNF F
  have hiff0 : YesInstance F k ↔ YesInstance F₀ k := (yesInstance_cleanCNF_iff F k).symm
  split_ifs with hstop
  · exact ⟨hwf0, hiff0, le_rfl, le_rfl, fun _ h => h, Or.inl hstop⟩
  · have hk_le : k ≤ F₀.length := by omega
    have hv_le : (formulaVars F₀).length ≤ F₀.vars.length := length_formulaVars_le_vars F₀
    have hloop := reduceLoop_spec (F₀.length + F₀.vars.length + 1) F₀ k hwf0 (by omega)
    exact ⟨hloop.1, hiff0.trans hloop.2.1, hloop.2.2.1, hloop.2.2.2.1, hloop.2.2.2.2.1,
      hloop.2.2.2.2.2⟩

/-- Trivially No when `F.length < k`. -/
theorem not_yesInstance_of_length_lt {F : CNF ℕ} {k : ℕ} (h : F.length < k) :
    ¬ YesInstance F k := by
  rintro ⟨σ, hσ⟩
  have hle := satCount_le_length σ F
  omega

end Papers.arxiv_1503_02920
