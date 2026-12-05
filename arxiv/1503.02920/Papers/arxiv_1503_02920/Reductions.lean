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

public import Papers.arxiv_1503_02920.Defs
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Kernelization and Reduction Rules (R-Rules 1–7) for Parameterized MaxSAT

This module formalizes the `O(k²)` kernelization procedure of Section 2 and all seven reduction
rules R-Rules 1–7 of Section 3 of Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution:
An Improved MaxSAT Algorithm* (`arXiv:1503.02920`), including Lemma `lemchen1` (safety of R-Rule 6)
and Lemma `lemchen2` (safety of R-Rule 7).

## Main definitions

* `Papers.arxiv_1503_02920.IsR1to6Irreducible`, `IsIrreducible`: irreducibility under R-Rules
  1–6 and under all R-Rules 1–7.
* `Papers.arxiv_1503_02920.reduceR1to6Step`, `reduceStep`, `reduceAll`: executable reduction
  steps and bounded-loop preprocessing integrating kernelization with R-Rules 1–7 in order.

## Main results

* `Papers.arxiv_1503_02920.yesInstance_of_two_mul_le_length`,
  `Papers.arxiv_1503_02920.kernel_large_clause_safe`: Section 2 `O(k²)` kernelization rules.
* `Papers.arxiv_1503_02920.rRule1_taut_safe`, `rRule1_unit_safe`, `rRule2_safe`, `rRule3_safe`,
  `rRule4_safe`, `rRule5_safe`: safety of R-Rules 1–5.
* `Papers.arxiv_1503_02920.lemma_lemchen1` (R-Rule 6) and
  `Papers.arxiv_1503_02920.lemma_lemchen2` (R-Rule 7): safety of the two new resolution rules.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL

/-! ### Permutation invariance and clause extraction helpers -/

theorem satCount_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) (σ : ℕ → Bool) :
    satCount σ F₁ = satCount σ F₂ :=
  h.countP_eq _

theorem maxSatOpt_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) : maxSatOpt F₁ = maxSatOpt F₂ := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment F₁
    rw [← hσ, satCount_perm h]
    exact satCount_le_maxSatOpt σ F₂
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment F₂
    rw [← hσ, ← satCount_perm h]
    exact satCount_le_maxSatOpt σ F₁

theorem yesInstance_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) (k : ℕ) :
    YesInstance F₁ k ↔ YesInstance F₂ k := by
  simp only [yesInstance_iff, satCount_perm h]

theorem litOcc_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) (z : Literal ℕ) :
    litOcc F₁ z = litOcc F₂ z :=
  h.countP_eq _

theorem unitOcc_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) (z : Literal ℕ) :
    unitOcc F₁ z = unitOcc F₂ z :=
  h.countP_eq _

theorem varDeg_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) (x : ℕ) :
    varDeg F₁ x = varDeg F₂ x := by
  simp only [varDeg_eq_add, litOcc_perm h]

theorem wellFormedCNF_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) :
    WellFormedCNF F₁ ↔ WellFormedCNF F₂ := by
  simp only [wellFormedCNF_iff, h.mem_iff]

/-- Extract the first clause satisfying `p` from `F`, returning the clause and the remaining list.
-/
@[expose] def extractClause (p : Clause ℕ → Bool) : CNF ℕ → Option (Clause ℕ × CNF ℕ)
  | [] => none
  | c :: rest =>
    if p c then some (c, rest)
    else match extractClause p rest with
      | none => none
      | some (c₀, rest') => some (c₀, c :: rest')

theorem extractClause_cons (p : Clause ℕ → Bool) (c : Clause ℕ) (rest : CNF ℕ) :
    extractClause p (c :: rest) =
      if p c then some (c, rest)
      else match extractClause p rest with
        | none => none
        | some (c₀, rest') => some (c₀, c :: rest') := rfl

theorem extractClause_eq_some_iff {p : Clause ℕ → Bool} {F : CNF ℕ} {c : Clause ℕ} {F' : CNF ℕ}
    (h : extractClause p F = some (c, F')) :
    p c = true ∧ F.Perm (c :: F') := by
  induction F generalizing F' with
  | nil => simp [extractClause] at h
  | cons a rest ih =>
    simp only [extractClause] at h
    split_ifs at h with hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, List.Perm.refl _⟩
    · cases hrec : extractClause p rest with
      | none => simp [hrec] at h
      | some q =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hpc, hperm⟩ := ih hrec
        exact ⟨hpc, (hperm.cons a).trans (List.Perm.swap q.1 a q.2)⟩

theorem extractClause_eq_none_iff {p : Clause ℕ → Bool} {F : CNF ℕ} :
    extractClause p F = none ↔ ∀ c ∈ F, p c = false := by
  induction F with
  | nil => simp [extractClause]
  | cons a rest ih =>
    simp only [extractClause, List.mem_cons, forall_eq_or_imp]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      cases hrec : extractClause p rest with
      | none => exact ⟨fun _ => ih.mp hrec, fun _ => rfl⟩
      | some q =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hnone := ih.mpr hall
        rw [hnone] at hrec
        cases hrec
    · simp

theorem perm_partition_clauses (p : Clause ℕ → Bool) (F : CNF ℕ) :
    F.Perm (F.filter p ++ F.filter (fun c => !p c)) := by
  induction F with
  | nil => simp
  | cons c F ih =>
    simp only [List.filter_cons]
    cases hp : p c
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons c).trans List.perm_middle.symm
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons c

theorem length_filter_eq_litOcc (F : CNF ℕ) (z : Literal ℕ) :
    (F.filter (fun c => decide (z ∈ c))).length = litOcc F z := by
  rw [litOcc_eq_countP, List.countP_eq_length_filter]

/-- All literals appearing in `F` (with duplicates removed). -/
@[expose] def formulaLits (F : CNF ℕ) : List (Literal ℕ) :=
  F.flatten.eraseDups

theorem mem_formulaLits_iff {F : CNF ℕ} {l : Literal ℕ} :
    l ∈ formulaLits F ↔ ∃ c ∈ F, l ∈ c := by
  simp [formulaLits, List.mem_eraseDups, List.mem_flatten]

/-- All distinct variables appearing in `F`. -/
@[expose] def formulaVars (F : CNF ℕ) : List ℕ :=
  F.vars.eraseDups

theorem mem_formulaVars_iff {F : CNF ℕ} {x : ℕ} :
    x ∈ formulaVars F ↔ x ∈ F.vars := by
  simp [formulaVars, List.mem_eraseDups]

/-! ### Section 2: `O(k²)` Kernelization -/

/-- Complementary assignments `allTrue` and `allFalse` satisfy together at least `F.length` clauses
in any well-formed CNF formula `F`. -/
theorem satCount_allTrue_add_allFalse {F : CNF ℕ} (hF : WellFormedCNF F) :
    F.length ≤ satCount (fun _ => true) F + satCount (fun _ => false) F := by
  induction F with
  | nil => simp [satCount_nil]
  | cons c F ih =>
    have hc : c ≠ [] := (hF c List.mem_cons_self).2
    have hF' : WellFormedCNF F := fun d hd => hF d (List.mem_cons_of_mem _ hd)
    have hih := ih hF'
    rw [List.length_cons, satCount_cons, satCount_cons]
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hc
    have hone : c.eval (fun _ => true) = true ∨ c.eval (fun _ => false) = true := by
      cases hb : l.2
      · exact Or.inr ((Clause.eval_eq_true_iff _ c).mpr ⟨l, hl, hb.symm⟩)
      · exact Or.inl ((Clause.eval_eq_true_iff _ c).mpr ⟨l, hl, hb.symm⟩)
    rcases hone with h | h <;> simp only [h, ↓reduceIte] <;> split_ifs <;> omega

/-- Kernelization Rule (1) (Section 2, Chen–Kanj): if `m ≥ 2k` in a well-formed formula `F`, then
`(F, k)` is a Yes-instance, witnessed explicitly by either the all-true or all-false assignment. -/
theorem yesInstance_of_two_mul_le_length {F : CNF ℕ} (hF : WellFormedCNF F) {k : ℕ}
    (hk : 2 * k ≤ F.length) :
    YesInstance F k := by
  have hsum := satCount_allTrue_add_allFalse hF
  by_cases h : k ≤ satCount (fun _ => true) F
  · exact ⟨fun _ => true, h⟩
  · exact ⟨fun _ => false, by omega⟩

private theorem exists_unused_lit_of_length_ge {c : Clause ℕ} (hnd : c.Nodup)
    (htaut : CNF.isTautClause c = false) {S : Finset ℕ} (hcard : S.card < c.length) :
    ∃ l ∈ c, l.1 ∉ S := by
  have hmap_nd : (c.map Prod.fst).Nodup := by
    have h := CNF.nodup_map_fst_dedup_of_not_isTautClause htaut
    rwa [List.Nodup.dedup hnd] at h
  have hcard_lt : S.card < (c.map Prod.fst).toFinset.card := by
    rwa [List.toFinset_card_of_nodup hmap_nd, List.length_map]
  obtain ⟨v, hv_mem, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [List.mem_toFinset, List.mem_map] at hv_mem
  obtain ⟨l, hl, rfl⟩ := hv_mem
  exact ⟨l, hl, hv_not⟩

/-- Kernelization Rule (2) (Section 2, Chen–Kanj): if a duplicate-free clause `c` has size at least
`k`, then `(c :: F, k)` is a Yes-instance iff `(F, k - 1)` is a Yes-instance. -/
theorem kernel_large_clause_safe {F : CNF ℕ} {c : Clause ℕ} (hnd : c.Nodup)
    {k : ℕ} (hc : k ≤ c.length) :
    YesInstance (c :: F) k ↔ YesInstance F (k - 1) := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [satCount_cons] at hσ
    exact ⟨σ, by split_ifs at hσ <;> omega⟩
  · rintro ⟨σ, hσ⟩
    by_cases hk : k = 0
    · exact ⟨σ, by omega⟩
    by_cases hsat : c.eval σ = true
    · refine ⟨σ, ?_⟩
      rw [satCount_cons]
      simp only [hsat, ↓reduceIte]
      omega
    by_cases htaut : CNF.isTautClause c = true
    · exact absurd (CNF.eval_eq_true_of_isTautClause htaut σ) hsat
    have htaut_f : CNF.isTautClause c = false := Bool.eq_false_iff.mpr htaut
    have hexists_set : ∀ (G : CNF ℕ) (m : ℕ), m ≤ satCount σ G →
        ∃ S : Finset ℕ, S.card ≤ m ∧
          ∀ τ : ℕ → Bool, (∀ v ∈ S, τ v = σ v) → m ≤ satCount τ G := by
      intro G
      induction G with
      | nil =>
        intro m hm
        simp only [satCount_nil, Nat.le_zero] at hm
        subst hm
        exact ⟨∅, by simp, fun _ _ => Nat.zero_le _⟩
      | cons d G ih =>
        intro m hm
        rw [satCount_cons] at hm
        by_cases hd : d.eval σ = true
        · cases m with
          | zero => exact ⟨∅, by simp, fun _ _ => Nat.zero_le _⟩
          | succ m' =>
            simp only [hd, ↓reduceIte] at hm
            obtain ⟨S, hScard, hS⟩ := ih m' (by omega)
            obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ d).mp hd
            refine ⟨insert l.1 S, (Finset.card_insert_le _ _).trans (by omega), fun τ hτ => ?_⟩
            rw [satCount_cons]
            have hd' : d.eval τ = true :=
              (Clause.eval_eq_true_iff τ d).mpr
                ⟨l, hl, by rw [hτ l.1 (Finset.mem_insert_self _ _), hσl]⟩
            have hG' := hS τ fun v hv => hτ v (Finset.mem_insert_of_mem hv)
            simp only [hd', ↓reduceIte]
            omega
        · have hm' : m ≤ satCount σ G := by
            simp only [hd, Bool.false_eq_true, ↓reduceIte, zero_add] at hm
            exact hm
          obtain ⟨S, hScard, hS⟩ := ih m hm'
          refine ⟨S, hScard, fun τ hτ => ?_⟩
          rw [satCount_cons]
          have hG' := hS τ hτ
          split_ifs <;> omega
    obtain ⟨S, hScard, hS⟩ := hexists_set F (k - 1) hσ
    have hlt : S.card < c.length := by omega
    obtain ⟨l, hl, hlS⟩ := exists_unused_lit_of_length_ge hnd htaut_f hlt
    refine ⟨setLit σ l, ?_⟩
    rw [satCount_cons]
    have hcsat : c.eval (setLit σ l) = true :=
      (Clause.eval_eq_true_iff _ c).mpr ⟨l, hl, by simp [setLit_eq_update]⟩
    have hFsat : k - 1 ≤ satCount (setLit σ l) F :=
      hS (setLit σ l) fun v hv => setLit_eq_of_ne σ (fun heq => hlS (heq ▸ hv))
    simp only [hcsat, ↓reduceIte]
    omega

/-! ### Section 3: Reduction Rules R-Rules 1–5 -/

/-- **R-Rule 1 (tautology clause)**: removing a tautological clause drops `maxSatOpt` by `1`. -/
theorem rRule1_taut_maxSatOpt {F : CNF ℕ} {c : Clause ℕ} (ht : CNF.isTautClause c = true) :
    maxSatOpt (c :: F) = maxSatOpt F + 1 := by
  have heq : ∀ σ, satCount σ (c :: F) = satCount σ F + 1 := fun σ => by
    rw [satCount_cons, CNF.eval_eq_true_of_isTautClause ht σ]
    simp [Nat.add_comm]
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment (c :: F)
    rw [← hσ, heq]
    exact Nat.add_le_add_right (satCount_le_maxSatOpt σ F) 1
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment F
    rw [← hσ, ← heq]
    exact satCount_le_maxSatOpt σ (c :: F)

theorem rRule1_taut_safe {F : CNF ℕ} {c : Clause ℕ} (ht : CNF.isTautClause c = true) (k : ℕ) :
    YesInstance (c :: F) k ↔ YesInstance F (k - 1) :=
  yesInstance_iff_of_maxSatOpt_eq_add (rRule1_taut_maxSatOpt ht) k

/-- **R-Rule 1 (complementary unit clauses)**: removing `[z]` and `[z.negate]` drops `maxSatOpt`
by `1`. -/
theorem rRule1_unit_maxSatOpt (F : CNF ℕ) (z : Literal ℕ) :
    maxSatOpt ([z] :: [z.negate] :: F) = maxSatOpt F + 1 := by
  have heq : ∀ σ, satCount σ ([z] :: [z.negate] :: F) = satCount σ F + 1 := fun σ => by
    rw [satCount_cons, satCount_cons]
    have h1 : Clause.eval σ [z] = Literal.eval σ z := by simp [Clause.eval]
    have h2 : Clause.eval σ [z.negate] = !Literal.eval σ z := by
      simp [Clause.eval, Literal.eval_negate]
    rw [h1, h2]
    cases Literal.eval σ z <;> simp <;> omega
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment ([z] :: [z.negate] :: F)
    rw [← hσ, heq]
    exact Nat.add_le_add_right (satCount_le_maxSatOpt σ F) 1
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment F
    rw [← hσ, ← heq]
    exact satCount_le_maxSatOpt σ ([z] :: [z.negate] :: F)

theorem rRule1_unit_safe (F : CNF ℕ) (z : Literal ℕ) (k : ℕ) :
    YesInstance ([z] :: [z.negate] :: F) k ↔ YesInstance F (k - 1) :=
  yesInstance_iff_of_maxSatOpt_eq_add (rRule1_unit_maxSatOpt F z) k

/-- **R-Rule 2**: if literal `z` has at least `litOcc F z.negate` unit clauses `[z]` (in particular
if `z` is a pure literal), then setting `z = 1` is safe and drops `maxSatOpt` by `litOcc F z`. -/
theorem rRule2_maxSatOpt {F : CNF ℕ} {z : Literal ℕ}
    (hunit : litOcc F z.negate ≤ unitOcc F z) :
    maxSatOpt F = maxSatOpt (assignLit F z) + litOcc F z := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment F
    by_cases hz : Literal.eval σ z = true
    · rw [← hσ, ← setLit_self_eq σ hz, ← satCount_assignLit σ F z]
      exact Nat.add_le_add_right (satCount_le_maxSatOpt σ (assignLit F z)) _
    · have hz_f : Literal.eval σ z = false := Bool.eq_false_iff.mpr hz
      have hgain : satCount σ F + unitOcc F z ≤ satCount (setLit σ z) F + litOcc F z.negate := by
        clear hσ hunit
        induction F with
        | nil => simp [satCount_nil, unitOcc_nil, litOcc_nil]
        | cons c F ih =>
          rw [satCount_cons, satCount_cons, litOcc_cons]
          simp only [unitOcc_eq_countP, List.countP_cons, decide_eq_true_eq] at ih ⊢
          by_cases hcu : c = [z]
          · subst hcu
            have hne : z.negate ∉ [z] := by
              simp only [List.mem_singleton]
              rcases z with ⟨x, b⟩
              cases b <;> simp [Std.Sat.Literal.negate]
            have hf : Clause.eval σ [z] = false := by simp [Clause.eval, hz_f]
            have ht : Clause.eval (setLit σ z) [z] = true := by
              simp [Clause.eval, eval_setLit_self]
            simp only [hne, ↓reduceIte, hf, Bool.false_eq_true, ht]
            omega
          · simp only [hcu, ↓reduceIte, Nat.add_zero]
            by_cases hneg : z.negate ∈ c
            · simp only [hneg, ↓reduceIte]
              split_ifs <;> omega
            · simp only [hneg, ↓reduceIte, Nat.zero_add]
              have hmono : (if c.eval σ = true then 1 else 0) ≤
                  if c.eval (setLit σ z) = true then 1 else 0 := by
                by_cases hsat : c.eval σ = true
                · have hsat' : c.eval (setLit σ z) = true := by
                    rw [Clause.eval_eq_true_iff] at hsat ⊢
                    obtain ⟨l, hl, hσl⟩ := hsat
                    refine ⟨l, hl, ?_⟩
                    by_cases hv : l.1 = z.1
                    · by_cases hb : l.2 = z.2
                      · rw [hv, hb, setLit_eq_update, Function.update_self]
                      · have hlneg : l = z.negate := by
                          rcases l with ⟨v₁, b₁⟩
                          rcases z with ⟨v₂, b₂⟩
                          simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hv hb ⊢
                          exact ⟨hv, by cases b₁ <;> cases b₂ <;> simp_all⟩
                        exact absurd (hlneg ▸ hl) hneg
                    · rw [setLit_eq_of_ne σ hv, hσl]
                  simp [hsat, hsat']
                · simp [hsat]
              omega
      have hle : satCount σ F ≤ satCount (setLit σ z) F := by omega
      rw [← hσ]
      calc satCount σ F ≤ satCount (setLit σ z) F := hle
        _ = satCount σ (assignLit F z) + litOcc F z := (satCount_assignLit σ F z).symm
        _ ≤ maxSatOpt (assignLit F z) + litOcc F z :=
          Nat.add_le_add_right (satCount_le_maxSatOpt σ (assignLit F z)) _
  · exact maxSatOpt_assignLit_add_le F z

theorem rRule2_safe {F : CNF ℕ} {z : Literal ℕ}
    (hunit : litOcc F z.negate ≤ unitOcc F z) (k : ℕ) :
    YesInstance F k ↔ YesInstance (assignLit F z) (k - litOcc F z) :=
  yesInstance_iff_of_maxSatOpt_eq_add (rRule2_maxSatOpt hunit) k

private theorem clause_eval_setLit_of_notMem (σ : ℕ → Bool) {c : Clause ℕ} {z : Literal ℕ}
    (hz1 : z ∉ c) (hz2 : z.negate ∉ c) :
    Clause.eval (setLit σ z) c = Clause.eval σ c := by
  refine Clause.eval_congr fun l hl => ?_
  by_cases hv : l.1 = z.1
  · exfalso
    rcases l with ⟨v₁, b₁⟩
    rcases z with ⟨v₂, b₂⟩
    simp only at hv
    cases b₁ <;> cases b₂ <;> subst hv
    · exact hz1 hl
    · exact hz2 hl
    · exact hz2 hl
    · exact hz1 hl
  · exact setLit_eq_of_ne σ hv

private theorem satCount_setLit_of_notMem (σ : ℕ → Bool) {F : CNF ℕ} {z : Literal ℕ}
    (hz1 : litOcc F z = 0) (hz2 : litOcc F z.negate = 0) :
    satCount (setLit σ z) F = satCount σ F := by
  refine satCount_congr fun v hv => ?_
  by_cases heq : v = z.1
  · exfalso
    obtain ⟨c, hc, b, hmem⟩ := CNF.mem_vars.mp hv
    subst heq
    rcases z with ⟨x, bz⟩
    cases b <;> cases bz
    · exact (litOcc_eq_zero_iff F (x, false)).mp hz1 c hc hmem
    · exact (litOcc_eq_zero_iff F (Std.Sat.Literal.negate (x, true))).mp hz2 c hc hmem
    · exact (litOcc_eq_zero_iff F (Std.Sat.Literal.negate (x, false))).mp hz2 c hc hmem
    · exact (litOcc_eq_zero_iff F (x, true)).mp hz1 c hc hmem
  · exact setLit_eq_of_ne σ heq

/-- **R-Rule 3**: resolution on a `(1, 1)`-literal `z` drops `maxSatOpt` by `1`. -/
theorem rRule3_maxSatOpt {F : CNF ℕ} {z : Literal ℕ} {c₁ c₂ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hc₁1 : z ∉ c₁) (hc₁2 : z.negate ∉ c₁) (hc₂1 : z ∉ c₂) (hc₂2 : z.negate ∉ c₂) :
    maxSatOpt ((z :: c₁) :: (z.negate :: c₂) :: F) = maxSatOpt (resolvent c₁ c₂ :: F) + 1 := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment ((z :: c₁) :: (z.negate :: c₂) :: F)
    rw [← hσ, satCount_cons, satCount_cons]
    have hres : satCount σ (resolvent c₁ c₂ :: F) + 1 ≥
        (if Clause.eval σ (z :: c₁) = true then 1 else 0) +
        ((if Clause.eval σ (z.negate :: c₂) = true then 1 else 0) + satCount σ F) := by
      rw [satCount_cons, eval_resolvent, Clause.eval_cons, Clause.eval_cons, Literal.eval_negate]
      cases Literal.eval σ z <;> cases c₁.eval σ <;> cases c₂.eval σ <;> simp <;> omega
    exact hres.trans (Nat.add_le_add_right (satCount_le_maxSatOpt σ _) 1)
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment (resolvent c₁ c₂ :: F)
    rw [← hσ, satCount_cons, eval_resolvent]
    set τ := if c₁.eval σ then setLit σ z.negate else setLit σ z
    have hτF : satCount τ F = satCount σ F := by
      unfold τ; split_ifs
      · exact satCount_setLit_of_notMem σ (by simpa [Std.Sat.Literal.negate] using hF2)
          (by simpa [negate_negate] using hF1)
      · exact satCount_setLit_of_notMem σ hF1 hF2
    have hτ1 : Clause.eval τ c₁ = Clause.eval σ c₁ := by
      unfold τ; split_ifs
      · exact clause_eval_setLit_of_notMem σ hc₁2 (by simpa [negate_negate] using hc₁1)
      · exact clause_eval_setLit_of_notMem σ hc₁1 hc₁2
    have hτ2 : Clause.eval τ c₂ = Clause.eval σ c₂ := by
      unfold τ; split_ifs
      · exact clause_eval_setLit_of_notMem σ hc₂2 (by simpa [negate_negate] using hc₂1)
      · exact clause_eval_setLit_of_notMem σ hc₂1 hc₂2
    have hle : (if (c₁.eval σ || c₂.eval σ) = true then 1 else 0) + satCount σ F + 1 ≤
        satCount τ ((z :: c₁) :: (z.negate :: c₂) :: F) := by
      rw [satCount_cons, satCount_cons, Clause.eval_cons, Clause.eval_cons, hτF, hτ1, hτ2]
      cases h1 : Clause.eval σ c₁
      · have hτz : Literal.eval τ z = true := by
          simp only [τ, h1, Bool.false_eq_true, ↓reduceIte, eval_setLit_self]
        have hτzn : Literal.eval τ z.negate = false := by
          rw [Literal.eval_negate, hτz]; rfl
        rw [hτz, hτzn]
        cases Clause.eval σ c₂ <;> simp
      · have hτzn : Literal.eval τ z.negate = true := by
          simp only [τ, h1, ↓reduceIte, eval_setLit_self]
        have hτz : Literal.eval τ z = false := by
          have := Literal.eval_negate τ z
          rw [hτzn] at this
          cases h : Literal.eval τ z <;> simp [h] at this ⊢
        rw [hτz, hτzn]
        cases Clause.eval σ c₂ <;> simp
    exact hle.trans (satCount_le_maxSatOpt τ _)

theorem rRule3_safe {F : CNF ℕ} {z : Literal ℕ} {c₁ c₂ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hc₁1 : z ∉ c₁) (hc₁2 : z.negate ∉ c₁) (hc₂1 : z ∉ c₂) (hc₂2 : z.negate ∉ c₂) (k : ℕ) :
    YesInstance ((z :: c₁) :: (z.negate :: c₂) :: F) k ↔
      YesInstance (resolvent c₁ c₂ :: F) (k - 1) :=
  yesInstance_iff_of_maxSatOpt_eq_add (rRule3_maxSatOpt hF1 hF2 hc₁1 hc₁2 hc₂1 hc₂2) k

/-- **R-Rule 4** (Bliznets–Golovnev Simplification Rule 5): for a `(2, 1)`-literal `z` in a
2-clause `[z, y]`, replacing `[z, y], z :: c₂, z.negate :: c₃` by `resolvent [y] c₃` and
`resolvent [y.negate] (c₂ ++ c₃)` drops `maxSatOpt` by `1`. -/
theorem rRule4_maxSatOpt {F : CNF ℕ} {z y : Literal ℕ} {c₂ c₃ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hy1 : y ≠ z) (hy2 : y ≠ z.negate)
    (hc₂1 : z ∉ c₂) (hc₂2 : z.negate ∉ c₂) (hc₃1 : z ∉ c₃) (hc₃2 : z.negate ∉ c₃) :
    maxSatOpt ([z, y] :: (z :: c₂) :: (z.negate :: c₃) :: F) =
      maxSatOpt (resolvent [y] c₃ :: resolvent [y.negate] (c₂ ++ c₃) :: F) + 1 := by
  have hy_ne : y.1 ≠ z.1 := by
    intro heq
    rcases y with ⟨v₁, b₁⟩
    rcases z with ⟨v₂, b₂⟩
    simp only at heq
    cases b₁ <;> cases b₂ <;> subst heq
    · exact hy1 rfl
    · exact hy2 rfl
    · exact hy2 rfl
    · exact hy1 rfl
  have heval_app (σ : ℕ → Bool) :
      Clause.eval σ (c₂ ++ c₃) = (Clause.eval σ c₂ || Clause.eval σ c₃) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff,
      Clause.eval_eq_true_iff]
    simp only [List.mem_append]
    constructor
    · rintro ⟨l, hl | hl, h⟩
      · exact Or.inl ⟨l, hl, h⟩
      · exact Or.inr ⟨l, hl, h⟩
    · rintro (⟨l, hl, h⟩ | ⟨l, hl, h⟩)
      · exact ⟨l, Or.inl hl, h⟩
      · exact ⟨l, Or.inr hl, h⟩
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment ([z, y] :: (z :: c₂) :: (z.negate :: c₃) :: F)
    rw [← hσ, satCount_cons, satCount_cons, satCount_cons]
    have hstep : (if Clause.eval σ [z, y] = true then 1 else 0) +
        ((if Clause.eval σ (z :: c₂) = true then 1 else 0) +
          ((if Clause.eval σ (z.negate :: c₃) = true then 1 else 0) + satCount σ F)) ≤
        satCount σ (resolvent [y] c₃ :: resolvent [y.negate] (c₂ ++ c₃) :: F) + 1 := by
      rw [satCount_cons, satCount_cons, eval_resolvent, eval_resolvent, heval_app]
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate]
      by_cases hz : Literal.eval σ z = true <;> by_cases hy : Literal.eval σ y = true <;>
        by_cases h2 : Clause.eval σ c₂ = true <;> by_cases h3 : Clause.eval σ c₃ = true <;>
        simp [hz, hy, h2, h3] <;> omega
    exact hstep.trans (Nat.add_le_add_right (satCount_le_maxSatOpt σ _) 1)
  · obtain ⟨σ, hσ⟩ :=
      exists_optimal_assignment (resolvent [y] c₃ :: resolvent [y.negate] (c₂ ++ c₃) :: F)
    rw [← hσ, satCount_cons, satCount_cons, eval_resolvent, eval_resolvent, heval_app]
    set τ := if (Literal.eval σ y && Clause.eval σ c₂) then setLit σ z.negate else setLit σ z
    have hτF : satCount τ F = satCount σ F := by
      unfold τ; split_ifs
      · exact satCount_setLit_of_notMem σ (by simpa [Std.Sat.Literal.negate] using hF2)
          (by simpa [negate_negate] using hF1)
      · exact satCount_setLit_of_notMem σ hF1 hF2
    have hτy : Literal.eval τ y = Literal.eval σ y := by
      unfold τ; split_ifs
      · simp [Literal.eval, setLit_eq_of_ne σ (show y.1 ≠ z.negate.1 from hy_ne)]
      · simp [Literal.eval, setLit_eq_of_ne σ hy_ne]
    have hτ2 : Clause.eval τ c₂ = Clause.eval σ c₂ := by
      unfold τ; split_ifs
      · exact clause_eval_setLit_of_notMem σ hc₂2 (by simpa [negate_negate] using hc₂1)
      · exact clause_eval_setLit_of_notMem σ hc₂1 hc₂2
    have hτ3 : Clause.eval τ c₃ = Clause.eval σ c₃ := by
      unfold τ; split_ifs
      · exact clause_eval_setLit_of_notMem σ hc₃2 (by simpa [negate_negate] using hc₃1)
      · exact clause_eval_setLit_of_notMem σ hc₃1 hc₃2
    have hstep : (if (Clause.eval σ [y] || Clause.eval σ c₃) = true then 1 else 0) +
        ((if (Clause.eval σ [y.negate] || (Clause.eval σ c₂ || Clause.eval σ c₃)) = true
            then 1 else 0) + satCount σ F) + 1 ≤
        satCount τ ([z, y] :: (z :: c₂) :: (z.negate :: c₃) :: F) := by
      rw [satCount_cons, satCount_cons, satCount_cons, hτF]
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate,
        hτy, hτ2, hτ3]
      have hτz_true (hcond : (Literal.eval σ y && Clause.eval σ c₂) = false) :
          Literal.eval τ z = true := by
        simp only [τ, hcond, Bool.false_eq_true, ↓reduceIte, eval_setLit_self]
      have hτz_false (hcond : (Literal.eval σ y && Clause.eval σ c₂) = true) :
          Literal.eval τ z = false := by
        have h1 : Literal.eval τ z.negate = true := by
          simp only [τ, hcond, ↓reduceIte, eval_setLit_self]
        rw [Literal.eval_negate] at h1
        cases h : Literal.eval τ z <;> simp [h] at h1 ⊢
      cases hy : Literal.eval σ y <;> cases h2 : Clause.eval σ c₂ <;>
        cases h3 : Clause.eval σ c₃
      · rw [hτz_true (by simp [hy])]; simp
      · rw [hτz_true (by simp [hy])]; simp
      · rw [hτz_true (by simp [hy])]; simp
      · rw [hτz_true (by simp [hy])]; simp
      · rw [hτz_true (by simp [h2])]; simp
      · rw [hτz_true (by simp [h2])]; simp
      · rw [hτz_false (by simp [hy, h2])]; simp
      · rw [hτz_false (by simp [hy, h2])]; simp
    exact hstep.trans (satCount_le_maxSatOpt τ _)

theorem rRule4_safe {F : CNF ℕ} {z y : Literal ℕ} {c₂ c₃ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hy1 : y ≠ z) (hy2 : y ≠ z.negate)
    (hc₂1 : z ∉ c₂) (hc₂2 : z.negate ∉ c₂) (hc₃1 : z ∉ c₃) (hc₃2 : z.negate ∉ c₃) (k : ℕ) :
    YesInstance ([z, y] :: (z :: c₂) :: (z.negate :: c₃) :: F) k ↔
      YesInstance (resolvent [y] c₃ :: resolvent [y.negate] (c₂ ++ c₃) :: F) (k - 1) :=
  yesInstance_iff_of_maxSatOpt_eq_add (rRule4_maxSatOpt hF1 hF2 hy1 hy2 hc₂1 hc₂2 hc₃1 hc₃2) k

/-- Fundamental 8-row resolution inequality for a `(2, 1)`-literal `z`: in all cases, choosing `z`
optimally gives at least `1` more satisfied clause in `(z :: c₁) ∧ (z :: c₂) ∧ (z.negate :: c₃)`
than in `resolvent c₁ c₃ ∧ resolvent c₂ c₃`. -/
theorem twoOne_resolution_ge {F : CNF ℕ} {z : Literal ℕ} {c₁ c₂ c₃ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hc₁1 : z ∉ c₁) (hc₁2 : z.negate ∉ c₁)
    (hc₂1 : z ∉ c₂) (hc₂2 : z.negate ∉ c₂)
    (hc₃1 : z ∉ c₃) (hc₃2 : z.negate ∉ c₃) (σ : ℕ → Bool) :
    ∃ τ : ℕ → Bool,
      satCount σ (resolvent c₁ c₃ :: resolvent c₂ c₃ :: F) + 1 ≤
        satCount τ ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: F) := by
  set τ := if (Clause.eval σ c₁ && Clause.eval σ c₂) then setLit σ z.negate else setLit σ z
  refine ⟨τ, ?_⟩
  have hτF : satCount τ F = satCount σ F := by
    unfold τ; split_ifs
    · exact satCount_setLit_of_notMem σ (by simpa [Std.Sat.Literal.negate] using hF2)
        (by simpa [negate_negate] using hF1)
    · exact satCount_setLit_of_notMem σ hF1 hF2
  have hτ1 : Clause.eval τ c₁ = Clause.eval σ c₁ := by
    unfold τ; split_ifs
    · exact clause_eval_setLit_of_notMem σ hc₁2 (by simpa [negate_negate] using hc₁1)
    · exact clause_eval_setLit_of_notMem σ hc₁1 hc₁2
  have hτ2 : Clause.eval τ c₂ = Clause.eval σ c₂ := by
    unfold τ; split_ifs
    · exact clause_eval_setLit_of_notMem σ hc₂2 (by simpa [negate_negate] using hc₂1)
    · exact clause_eval_setLit_of_notMem σ hc₂1 hc₂2
  have hτ3 : Clause.eval τ c₃ = Clause.eval σ c₃ := by
    unfold τ; split_ifs
    · exact clause_eval_setLit_of_notMem σ hc₃2 (by simpa [negate_negate] using hc₃1)
    · exact clause_eval_setLit_of_notMem σ hc₃1 hc₃2
  rw [satCount_cons, satCount_cons, satCount_cons, satCount_cons, satCount_cons,
    eval_resolvent, eval_resolvent, Clause.eval_cons, Clause.eval_cons, Clause.eval_cons,
    Literal.eval_negate, hτF, hτ1, hτ2, hτ3]
  have hτz_true (hcond : (Clause.eval σ c₁ && Clause.eval σ c₂) = false) :
      Literal.eval τ z = true := by
    simp only [τ, hcond, Bool.false_eq_true, ↓reduceIte, eval_setLit_self]
  have hτz_false (hcond : (Clause.eval σ c₁ && Clause.eval σ c₂) = true) :
      Literal.eval τ z = false := by
    have h1 : Literal.eval τ z.negate = true := by
      simp only [τ, hcond, ↓reduceIte, eval_setLit_self]
    rw [Literal.eval_negate] at h1
    cases h : Literal.eval τ z <;> simp [h] at h1 ⊢
  cases h1 : Clause.eval σ c₁ <;> cases h2 : Clause.eval σ c₂ <;> cases h3 : Clause.eval σ c₃
  · rw [hτz_true (by simp [h1])]; simp; omega
  · rw [hτz_true (by simp [h1])]; simp
  · rw [hτz_true (by simp [h1])]; simp
  · rw [hτz_true (by simp [h1])]; simp
  · rw [hτz_true (by simp [h2])]; simp
  · rw [hτz_true (by simp [h2])]; simp
  · rw [hτz_false (by simp [h1, h2])]; simp
  · rw [hτz_false (by simp [h1, h2])]; simp

/-- **R-Rule 5** (Bliznets–Golovnev Corollary 1): if `c₁ ++ c₂ ++ c₃` contains both `y` and
`y.negate`, then resolving the `(2, 1)`-literal `z` drops `maxSatOpt` by `1`. -/
theorem rRule5_maxSatOpt {F : CNF ℕ} {z : Literal ℕ} {c₁ c₂ c₃ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hc₁1 : z ∉ c₁) (hc₁2 : z.negate ∉ c₁)
    (hc₂1 : z ∉ c₂) (hc₂2 : z.negate ∉ c₂)
    (hc₃1 : z ∉ c₃) (hc₃2 : z.negate ∉ c₃)
    (htaut : CNF.isTautClause (c₁ ++ c₂ ++ c₃) = true) :
    maxSatOpt ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: F) =
      maxSatOpt (resolvent c₁ c₃ :: resolvent c₂ c₃ :: F) + 1 := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ :=
      exists_optimal_assignment ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: F)
    have hnotall : Clause.eval σ c₁ = true ∨ Clause.eval σ c₂ = true ∨ Clause.eval σ c₃ = true := by
      have ht := CNF.eval_eq_true_of_isTautClause htaut σ
      rw [Clause.eval_eq_true_iff] at ht
      obtain ⟨l, hl, hσl⟩ := ht
      simp only [List.mem_append] at hl
      rcases hl with (hl | hl) | hl
      · exact Or.inl ((Clause.eval_eq_true_iff σ c₁).mpr ⟨l, hl, hσl⟩)
      · exact Or.inr (Or.inl ((Clause.eval_eq_true_iff σ c₂).mpr ⟨l, hl, hσl⟩))
      · exact Or.inr (Or.inr ((Clause.eval_eq_true_iff σ c₃).mpr ⟨l, hl, hσl⟩))
    rw [← hσ, satCount_cons, satCount_cons, satCount_cons]
    have hstep : (if Clause.eval σ (z :: c₁) = true then 1 else 0) +
        ((if Clause.eval σ (z :: c₂) = true then 1 else 0) +
          ((if Clause.eval σ (z.negate :: c₃) = true then 1 else 0) + satCount σ F)) ≤
        satCount σ (resolvent c₁ c₃ :: resolvent c₂ c₃ :: F) + 1 := by
      rw [satCount_cons, satCount_cons, eval_resolvent, eval_resolvent,
        Clause.eval_cons, Clause.eval_cons, Clause.eval_cons, Literal.eval_negate]
      rcases hnotall with h1 | h2 | h3
      · cases Literal.eval σ z <;> cases Clause.eval σ c₂ <;> cases Clause.eval σ c₃ <;>
          simp [h1] <;> omega
      · cases Literal.eval σ z <;> cases Clause.eval σ c₁ <;> cases Clause.eval σ c₃ <;>
          simp [h2] <;> omega
      · cases Literal.eval σ z <;> cases Clause.eval σ c₁ <;> cases Clause.eval σ c₂ <;>
          simp [h3] <;> omega
    exact hstep.trans (Nat.add_le_add_right (satCount_le_maxSatOpt σ _) 1)
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment (resolvent c₁ c₃ :: resolvent c₂ c₃ :: F)
    obtain ⟨τ, hτ⟩ := twoOne_resolution_ge hF1 hF2 hc₁1 hc₁2 hc₂1 hc₂2 hc₃1 hc₃2 σ
    rw [← hσ]
    exact hτ.trans (satCount_le_maxSatOpt τ _)

theorem rRule5_safe {F : CNF ℕ} {z : Literal ℕ} {c₁ c₂ c₃ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hc₁1 : z ∉ c₁) (hc₁2 : z.negate ∉ c₁)
    (hc₂1 : z ∉ c₂) (hc₂2 : z.negate ∉ c₂)
    (hc₃1 : z ∉ c₃) (hc₃2 : z.negate ∉ c₃)
    (htaut : CNF.isTautClause (c₁ ++ c₂ ++ c₃) = true) (k : ℕ) :
    YesInstance ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: F) k ↔
      YesInstance (resolvent c₁ c₃ :: resolvent c₂ c₃ :: F) (k - 1) :=
  yesInstance_iff_of_maxSatOpt_eq_add
    (rRule5_maxSatOpt hF1 hF2 hc₁1 hc₁2 hc₂1 hc₂2 hc₃1 hc₃2 htaut) k

/-! ### Section 3: Lemma `lemchen1` (R-Rule 6) and Lemma `lemchen2` (R-Rule 7) -/

/-- **Lemma `lemchen1` (R-Rule 6)**: For an `(i, 1)`-literal `z` in
`F₁ = (z :: C₁) ∧ … ∧ (z :: Cᵢ) ∧ (z.negate :: y :: C) ∧ F`, where `y` is a `(j, 1)`-literal
(`y ≠ z, z.negate`), resolving `z` gives
`F₂ = (resolvent (y :: C) C₁) ∧ … ∧ (resolvent (y :: C) Cᵢ) ∧ F` with
`maxSatOpt F₁ = maxSatOpt F₂ + 1`. -/
theorem rRule6_maxSatOpt {F : CNF ℕ} {z y : Literal ℕ} {cs : List (Clause ℕ)} {C : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hcs : ∀ c ∈ cs, z ∉ c ∧ z.negate ∉ c)
    (hC1 : z ∉ C) (hC2 : z.negate ∉ C)
    (hy1 : y ≠ z) (hy2 : y ≠ z.negate)
    (hy_neg : litOcc (cs.map (z :: ·) ++ (z.negate :: y :: C) :: F) y.negate ≤ 1) :
    maxSatOpt (cs.map (z :: ·) ++ (z.negate :: y :: C) :: F) =
      maxSatOpt (cs.map (fun c => resolvent (y :: C) c) ++ F) + 1 := by
  set F₁ : CNF ℕ := cs.map (z :: ·) ++ (z.negate :: y :: C) :: F
  set F₂ : CNF ℕ := cs.map (fun c => resolvent (y :: C) c) ++ F
  have hy_ne_var : y.1 ≠ z.1 := by
    intro heq
    rcases y with ⟨v₁, b₁⟩
    rcases z with ⟨v₂, b₂⟩
    simp only at heq
    cases b₁ <;> cases b₂ <;> subst heq
    · exact hy1 rfl
    · exact hy2 rfl
    · exact hy2 rfl
    · exact hy1 rfl
  have hF₁_zneg : litOcc F₁ z.negate = 1 := by
    have hmap : litOcc (cs.map (z :: ·)) z.negate = 0 := by
      rw [litOcc_eq_zero_iff]
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      simp only [List.mem_cons, not_or]
      refine ⟨?_, (hcs c hc).2⟩
      rcases z with ⟨x, b⟩; cases b <;> simp [Std.Sat.Literal.negate]
    simp only [F₁, litOcc_append, litOcc_cons, hmap, hF2, List.mem_cons, true_or, ↓reduceIte]
  apply le_antisymm
  · obtain ⟨σ₁, hσ₁⟩ := exists_optimal_assignment F₁
    have hstep1 : ∃ σ₁' : ℕ → Bool, satCount σ₁ F₁ ≤ satCount σ₁' F₁ ∧
        ∀ c ∈ cs, Clause.eval σ₁' (z :: c) = true := by
      by_cases hall : ∀ c ∈ cs, Clause.eval σ₁ (z :: c) = true
      · exact ⟨σ₁, le_rfl, hall⟩
      · push Not at hall
        obtain ⟨c₀, hc₀, hunsat⟩ := hall
        have hmem : (z :: c₀) ∈ F₁ :=
          List.mem_append_left _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
        have hle := satCount_le_satCount_setLit_of_unsat hmem List.mem_cons_self
          (Bool.eq_false_iff.mpr hunsat) hF₁_zneg.le
        refine ⟨setLit σ₁ z, hle, fun c _ => ?_⟩
        rw [Clause.eval_cons, eval_setLit_self]; rfl
    obtain ⟨σ₁', hle1, hall1⟩ := hstep1
    have hstep2 : ∃ σ₁'' : ℕ → Bool, satCount σ₁ F₁ ≤ satCount σ₁'' F₁ ∧
        (∀ c ∈ cs, Clause.eval σ₁'' (z :: c) = true) ∧
        Clause.eval σ₁'' (z.negate :: y :: C) = true := by
      by_cases hneg_sat : Clause.eval σ₁' (z.negate :: y :: C) = true
      · exact ⟨σ₁', hle1, hall1, hneg_sat⟩
      · have hz_true : Literal.eval σ₁' z = true := by
          have hzf : Literal.eval σ₁' z.negate = false := by
            rw [Clause.eval_cons, Bool.or_eq_true, not_or] at hneg_sat
            exact Bool.eq_false_iff.mpr hneg_sat.1
          rw [Literal.eval_negate, Bool.not_eq_false'] at hzf
          exact hzf
        have hmem : (z.negate :: y :: C) ∈ F₁ :=
          List.mem_append_right _ List.mem_cons_self
        have hy_mem : y ∈ (z.negate :: y :: C) := List.mem_cons_of_mem _ List.mem_cons_self
        have hle2 := satCount_le_satCount_setLit_of_unsat hmem hy_mem
          (Bool.eq_false_iff.mpr hneg_sat) hy_neg
        refine ⟨setLit σ₁' y, hle1.trans hle2, fun c _ => ?_, ?_⟩
        · rw [Clause.eval_cons]
          have hz' : Literal.eval (setLit σ₁' y) z = true := by
            rw [Literal.eval_eq_true_iff, setLit_eq_of_ne σ₁' hy_ne_var.symm,
              ← Literal.eval_eq_true_iff]
            exact hz_true
          rw [hz']; rfl
        · rw [Clause.eval_cons, Clause.eval_cons, eval_setLit_self]
          simp
    obtain ⟨σ₁'', hle2, hall_cs, hsat_neg⟩ := hstep2
    have hall_res : ∀ c ∈ cs, Clause.eval σ₁'' (resolvent (y :: C) c) = true := by
      intro c hc
      rw [eval_resolvent, Bool.or_eq_true]
      have h1 := hall_cs c hc
      rw [Clause.eval_cons, Bool.or_eq_true] at h1
      rw [Clause.eval_cons, Literal.eval_negate, Bool.or_eq_true] at hsat_neg
      cases hz : Literal.eval σ₁'' z
      · simp only [hz, Bool.false_eq_true, false_or] at h1
        exact Or.inr h1
      · simp only [hz, Bool.not_true, Bool.false_eq_true, false_or] at hsat_neg
        exact Or.inl hsat_neg
    have hcnt1 : satCount σ₁'' F₁ = cs.length + 1 + satCount σ₁'' F := by
      simp only [F₁, satCount_append, satCount_cons, hsat_neg, ↓reduceIte]
      have hmap : satCount σ₁'' (cs.map (z :: ·)) = cs.length := by
        rw [satCount_eq_countP, List.countP_eq_length.mpr]
        · exact List.length_map _
        · intro d hd
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
          exact hall_cs c hc
      omega
    have hcnt2 : satCount σ₁'' F₂ = cs.length + satCount σ₁'' F := by
      simp only [F₂, satCount_append]
      have hmap : satCount σ₁'' (cs.map (fun c => resolvent (y :: C) c)) = cs.length := by
        rw [satCount_eq_countP, List.countP_eq_length.mpr]
        · exact List.length_map _
        · intro d hd
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
          exact hall_res c hc
      omega
    rw [← hσ₁]
    calc satCount σ₁ F₁ ≤ satCount σ₁'' F₁ := hle2
      _ = satCount σ₁'' F₂ + 1 := by omega
      _ ≤ maxSatOpt F₂ + 1 := Nat.add_le_add_right (satCount_le_maxSatOpt σ₁'' F₂) 1
  · obtain ⟨σ₂, hσ₂⟩ := exists_optimal_assignment F₂
    have hF_yneg : litOcc F y.negate ≤ 1 := by
      simp only [F₁, litOcc_append, litOcc_cons] at hy_neg
      omega
    have hstep : ∃ σ₂' : ℕ → Bool, satCount σ₂ F₂ ≤ satCount σ₂' F₂ ∧
        ∀ c ∈ cs, Clause.eval σ₂' (resolvent (y :: C) c) = true := by
      by_cases hall : ∀ c ∈ cs, Clause.eval σ₂ (resolvent (y :: C) c) = true
      · exact ⟨σ₂, le_rfl, hall⟩
      · push Not at hall
        obtain ⟨c₀, hc₀, hunsat⟩ := hall
        refine ⟨setLit σ₂ y, ?_, fun c _ => ?_⟩
        · have hF_le : satCount σ₂ F ≤ satCount (setLit σ₂ y) F + 1 :=
            (satCount_setLit_add_litOcc_negate σ₂ F y).trans (Nat.add_le_add_left hF_yneg _)
          have hmap_old : satCount σ₂ (cs.map (fun c => resolvent (y :: C) c)) + 1 ≤ cs.length := by
            obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc₀
            simp only [List.map_append, List.map_cons, satCount_append, satCount_cons,
              List.length_append, List.length_cons]
            have h1 := satCount_le_length σ₂ (l₁.map (fun c => resolvent (y :: C) c))
            have h2 := satCount_le_length σ₂ (l₂.map (fun c => resolvent (y :: C) c))
            simp only [List.length_map] at h1 h2
            simp only [Bool.eq_false_iff.mpr hunsat, Bool.false_eq_true, ↓reduceIte]
            omega
          have hmap_new :
              satCount (setLit σ₂ y) (cs.map (fun c => resolvent (y :: C) c)) = cs.length := by
            rw [satCount_eq_countP, List.countP_eq_length.mpr]
            · exact List.length_map _
            · intro d hd
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
              rw [eval_resolvent, Clause.eval_cons, eval_setLit_self]; simp
          simp only [F₂, satCount_append]
          omega
        · rw [eval_resolvent, Clause.eval_cons, eval_setLit_self]; simp
    obtain ⟨σ₂', hle, hall_res⟩ := hstep
    set τ := if Clause.eval σ₂' (y :: C) then setLit σ₂' z else setLit σ₂' z.negate
    have hτF : satCount τ F = satCount σ₂' F := by
      unfold τ; split_ifs
      · exact satCount_setLit_of_notMem σ₂' hF1 hF2
      · exact satCount_setLit_of_notMem σ₂' (by simpa [Std.Sat.Literal.negate] using hF2)
          (by simpa [negate_negate] using hF1)
    have hτ_yC : Clause.eval τ (y :: C) = Clause.eval σ₂' (y :: C) := by
      have hyC1 : z ∉ y :: C := by simp [hy1.symm, hC1]
      have hyC2 : z.negate ∉ y :: C := by simp [hy2.symm, hC2]
      unfold τ; split_ifs
      · exact clause_eval_setLit_of_notMem σ₂' hyC1 hyC2
      · exact clause_eval_setLit_of_notMem σ₂' hyC2 (by simpa [negate_negate] using hyC1)
    have hτ_cs : ∀ c ∈ cs, Clause.eval τ (z :: c) = true := by
      intro c hc
      have hτc : Clause.eval τ c = Clause.eval σ₂' c := by
        unfold τ; split_ifs
        · exact clause_eval_setLit_of_notMem σ₂' (hcs c hc).1 (hcs c hc).2
        · exact clause_eval_setLit_of_notMem σ₂' (hcs c hc).2
            (by simpa [negate_negate] using (hcs c hc).1)
      rw [Clause.eval_cons, hτc]
      by_cases hyC : Clause.eval σ₂' (y :: C) = true
      · simp [τ, hyC, eval_setLit_self]
      · have hres := hall_res c hc
        rw [eval_resolvent, Bool.or_eq_true] at hres
        have hc_true : Clause.eval σ₂' c = true := hres.resolve_left hyC
        simp [hc_true]
    have hτ_neg : Clause.eval τ (z.negate :: y :: C) = true := by
      rw [Clause.eval_cons, hτ_yC]
      by_cases hyC : Clause.eval σ₂' (y :: C) = true
      · simp [hyC]
      · have hzn : Literal.eval τ z.negate = true := by
          simp only [τ, Bool.eq_false_iff.mpr hyC, Bool.false_eq_true, ↓reduceIte, eval_setLit_self]
        simp [hzn]
    have hcnt2 : satCount σ₂' F₂ = cs.length + satCount σ₂' F := by
      simp only [F₂, satCount_append]
      have hmap : satCount σ₂' (cs.map (fun c => resolvent (y :: C) c)) = cs.length := by
        rw [satCount_eq_countP, List.countP_eq_length.mpr]
        · exact List.length_map _
        · intro d hd
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
          exact hall_res c hc
      omega
    have hcnt1 : satCount τ F₁ = cs.length + 1 + satCount σ₂' F := by
      simp only [F₁, satCount_append, satCount_cons, hτ_neg, ↓reduceIte, hτF]
      have hmap : satCount τ (cs.map (z :: ·)) = cs.length := by
        rw [satCount_eq_countP, List.countP_eq_length.mpr]
        · exact List.length_map _
        · intro d hd
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
          exact hτ_cs c hc
      omega
    rw [← hσ₂]
    calc satCount σ₂ F₂ + 1 ≤ satCount σ₂' F₂ + 1 := Nat.add_le_add_right hle 1
      _ = satCount τ F₁ := by omega
      _ ≤ maxSatOpt F₁ := satCount_le_maxSatOpt τ F₁

/-- **Lemma `lemchen1` (Section 3)**: R-Rule 6 is safe. -/
theorem lemma_lemchen1 {F : CNF ℕ} {z y : Literal ℕ} {cs : List (Clause ℕ)} {C : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hcs : ∀ c ∈ cs, z ∉ c ∧ z.negate ∉ c)
    (hC1 : z ∉ C) (hC2 : z.negate ∉ C)
    (hy1 : y ≠ z) (hy2 : y ≠ z.negate)
    (hy_neg : litOcc (cs.map (z :: ·) ++ (z.negate :: y :: C) :: F) y.negate ≤ 1) (k : ℕ) :
    YesInstance (cs.map (z :: ·) ++ (z.negate :: y :: C) :: F) k ↔
      YesInstance (cs.map (fun c => resolvent (y :: C) c) ++ F) (k - 1) :=
  yesInstance_iff_of_maxSatOpt_eq_add
    (rRule6_maxSatOpt hF1 hF2 hcs hC1 hC2 hy1 hy2 hy_neg) k

/-- Helper for Lemma `lemchen2`: if `σ` satisfies `z = false`, flipping `y₁` and `y₂` (when each
negation appears at most once in `F₁` and `y₂ ≠ y₁.negate`) yields an assignment of at least equal
score that still has `z = false` and satisfies both `(z :: y₁ :: C₁)` and `(z :: y₂ :: C₂)`. -/
private theorem rRule7_fix_side {F₁ : CNF ℕ} {z y₁ y₂ : Literal ℕ} {C₁ C₂ : Clause ℕ}
    (hm1 : (z :: y₁ :: C₁) ∈ F₁) (hm2 : (z :: y₂ :: C₂) ∈ F₁)
    (hy1_z : y₁.1 ≠ z.1) (hy2_z : y₂.1 ≠ z.1) (hy12 : y₂ ≠ y₁.negate)
    (hocc1 : litOcc F₁ y₁.negate ≤ 1) (hocc2 : litOcc F₁ y₂.negate ≤ 1)
    {σ : ℕ → Bool} (hz : Literal.eval σ z = false) :
    ∃ σ' : ℕ → Bool, satCount σ F₁ ≤ satCount σ' F₁ ∧
      Literal.eval σ' z = false ∧
      Clause.eval σ' (z :: y₁ :: C₁) = true ∧ Clause.eval σ' (z :: y₂ :: C₂) = true := by
  have hy1_mem : y₁ ∈ z :: y₁ :: C₁ := List.mem_cons_of_mem _ List.mem_cons_self
  have hy2_mem : y₂ ∈ z :: y₂ :: C₂ := List.mem_cons_of_mem _ List.mem_cons_self
  have eval_z_after (τ : ℕ → Bool) (y : Literal ℕ) (hyz : y.1 ≠ z.1)
      (hτz : Literal.eval τ z = false) :
      Literal.eval (setLit τ y) z = false := by
    rw [← Bool.not_eq_true', ← Literal.eval_negate, Literal.eval_eq_true_iff] at hτz ⊢
    rw [setLit_eq_of_ne τ (show z.negate.1 ≠ y.1 from hyz.symm)]
    exact hτz
  have h1 : ∃ σ₁ : ℕ → Bool, satCount σ F₁ ≤ satCount σ₁ F₁ ∧
      Literal.eval σ₁ z = false ∧ Clause.eval σ₁ (z :: y₁ :: C₁) = true := by
    by_cases hs1 : Clause.eval σ (z :: y₁ :: C₁) = true
    · exact ⟨σ, le_rfl, hz, hs1⟩
    · refine ⟨setLit σ y₁,
        satCount_le_satCount_setLit_of_unsat hm1 hy1_mem (Bool.eq_false_iff.mpr hs1) hocc1,
        eval_z_after σ y₁ hy1_z hz, ?_⟩
      rw [Clause.eval_cons, Clause.eval_cons, eval_setLit_self]; simp
  obtain ⟨σ₁, hle1, hz1, hs1⟩ := h1
  by_cases hs2 : Clause.eval σ₁ (z :: y₂ :: C₂) = true
  · exact ⟨σ₁, hle1, hz1, hs1, hs2⟩
  · set σ₂ := setLit σ₁ y₂
    have hle2 : satCount σ₁ F₁ ≤ satCount σ₂ F₁ :=
      satCount_le_satCount_setLit_of_unsat hm2 hy2_mem (Bool.eq_false_iff.mpr hs2) hocc2
    have hz2 : Literal.eval σ₂ z = false := eval_z_after σ₁ y₂ hy2_z hz1
    have hs2' : Clause.eval σ₂ (z :: y₂ :: C₂) = true := by
      rw [Clause.eval_cons, Clause.eval_cons, eval_setLit_self]; simp
    by_cases hs1' : Clause.eval σ₂ (z :: y₁ :: C₁) = true
    · exact ⟨σ₂, hle1.trans hle2, hz2, hs1', hs2'⟩
    · set σ₃ := setLit σ₂ y₁
      have hle3 : satCount σ₂ F₁ ≤ satCount σ₃ F₁ :=
        satCount_le_satCount_setLit_of_unsat hm1 hy1_mem (Bool.eq_false_iff.mpr hs1') hocc1
      have hz3 : Literal.eval σ₃ z = false := eval_z_after σ₂ y₁ hy1_z hz2
      have hs1'' : Clause.eval σ₃ (z :: y₁ :: C₁) = true := by
        rw [Clause.eval_cons, Clause.eval_cons, eval_setLit_self]; simp
      have hs2'' : Clause.eval σ₃ (z :: y₂ :: C₂) = true := by
        have hy2_true : Literal.eval σ₃ y₂ = true := by
          by_cases hv : y₂.1 = y₁.1
          · have hb : y₂.2 = y₁.2 := by
              by_contra hne
              apply hy12
              rcases y₁ with ⟨v₁, b₁⟩
              rcases y₂ with ⟨v₂, b₂⟩
              simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hv hne ⊢
              exact ⟨hv, by cases b₁ <;> cases b₂ <;> simp_all⟩
            have heq : y₂ = y₁ := Prod.ext hv hb
            subst heq
            exact eval_setLit_self _ _
          · dsimp only [σ₃]
            rw [Literal.eval_eq_true_iff, setLit_eq_of_ne σ₂ hv, ← Literal.eval_eq_true_iff]
            exact eval_setLit_self σ₁ y₂
        rw [Clause.eval_cons, Clause.eval_cons, hy2_true]; simp
      exact ⟨σ₃, (hle1.trans hle2).trans hle3, hz3, hs1'', hs2''⟩

/-- **Lemma `lemchen2` (R-Rule 7)**: For a `(2, 2)`-literal `z` in
`F₁ = (z :: y₁ :: C₁) ∧ (z :: y₂ :: C₂) ∧ (z.negate :: y₃ :: C₃) ∧ (z.negate :: y₄ :: C₄) ∧ F`,
where each `yₕ` is an `(iₕ, 1)`-literal (`yₕ.1 ≠ z.1`, `y₂ ≠ y₁.negate`, `y₄ ≠ y₃.negate`),
resolving on `z` gives `F₂` with `maxSatOpt F₁ = maxSatOpt F₂`. -/
theorem rRule7_maxSatOpt {F : CNF ℕ} {z y₁ y₂ y₃ y₄ : Literal ℕ} {C₁ C₂ C₃ C₄ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hC1 : z ∉ y₁ :: C₁ ∧ z.negate ∉ y₁ :: C₁)
    (hC2 : z ∉ y₂ :: C₂ ∧ z.negate ∉ y₂ :: C₂)
    (hC3 : z ∉ y₃ :: C₃ ∧ z.negate ∉ y₃ :: C₃)
    (hC4 : z ∉ y₄ :: C₄ ∧ z.negate ∉ y₄ :: C₄)
    (hy12 : y₂ ≠ y₁.negate) (hy34 : y₄ ≠ y₃.negate)
    (hocc1 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₁.negate ≤ 1)
    (hocc2 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₂.negate ≤ 1)
    (hocc3 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₃.negate ≤ 1)
    (hocc4 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₄.negate ≤ 1) :
    maxSatOpt ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) =
    maxSatOpt (resolvent (y₁ :: C₁) (y₃ :: C₃) :: resolvent (y₂ :: C₂) (y₃ :: C₃) ::
      resolvent (y₁ :: C₁) (y₄ :: C₄) :: resolvent (y₂ :: C₂) (y₄ :: C₄) :: F) := by
  set A₁ : Clause ℕ := y₁ :: C₁
  set A₂ : Clause ℕ := y₂ :: C₂
  set B₁ : Clause ℕ := y₃ :: C₃
  set B₂ : Clause ℕ := y₄ :: C₄
  set F₁ : CNF ℕ := (z :: A₁) :: (z :: A₂) :: (z.negate :: B₁) :: (z.negate :: B₂) :: F
  set F₂ : CNF ℕ :=
    resolvent A₁ B₁ :: resolvent A₂ B₁ :: resolvent A₁ B₂ :: resolvent A₂ B₂ :: F
  have ne_var_of_notMem {y : Literal ℕ} {C : Clause ℕ}
      (h : z ∉ y :: C ∧ z.negate ∉ y :: C) : y.1 ≠ z.1 := by
    intro heq
    have h1 : y ≠ z := fun e => h.1 (e ▸ List.mem_cons_self)
    have h2 : y ≠ z.negate := fun e => h.2 (e ▸ List.mem_cons_self)
    rcases y with ⟨v₁, b₁⟩
    rcases z with ⟨v₂, b₂⟩
    simp only at heq
    cases b₁ <;> cases b₂ <;> subst heq
    · exact h1 rfl
    · exact h2 rfl
    · exact h2 rfl
    · exact h1 rfl
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment F₁
    have hall : ∃ σ' : ℕ → Bool, satCount σ F₁ ≤ satCount σ' F₁ ∧
        ((Clause.eval σ' A₁ = true ∧ Clause.eval σ' A₂ = true) ∨
         (Clause.eval σ' B₁ = true ∧ Clause.eval σ' B₂ = true)) := by
      cases hz : Literal.eval σ z
      · obtain ⟨σ', hle, hz', hs1, hs2⟩ := rRule7_fix_side (F₁ := F₁) (z := z)
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
          (ne_var_of_notMem hC1) (ne_var_of_notMem hC2) hy12 hocc1 hocc2 hz
        rw [Clause.eval_cons, hz', Bool.false_or] at hs1 hs2
        exact ⟨σ', hle, Or.inl ⟨hs1, hs2⟩⟩
      · have hz_neg : Literal.eval σ z.negate = false := by
          rw [Literal.eval_negate, hz]; rfl
        have hy3_z : y₃.1 ≠ z.negate.1 := ne_var_of_notMem hC3
        have hy4_z : y₄.1 ≠ z.negate.1 := ne_var_of_notMem hC4
        obtain ⟨σ', hle, hz', hs3, hs4⟩ := rRule7_fix_side (F₁ := F₁) (z := z.negate)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)))
          hy3_z hy4_z hy34 hocc3 hocc4 hz_neg
        rw [Clause.eval_cons, hz', Bool.false_or] at hs3 hs4
        exact ⟨σ', hle, Or.inr ⟨hs3, hs4⟩⟩
    obtain ⟨σ', hle, hAB⟩ := hall
    have hsat2 : satCount σ' F₁ ≤ satCount σ' F₂ := by
      simp only [F₁, F₂, satCount_cons, eval_resolvent]
      rcases hAB with ⟨h1, h2⟩ | ⟨h3, h4⟩
      · rw [h1, h2]
        simp only [Bool.true_or, ↓reduceIte]
        split_ifs <;> omega
      · rw [h3, h4]
        simp only [Bool.or_true, ↓reduceIte]
        split_ifs <;> omega
    rw [← hσ]
    exact (hle.trans hsat2).trans (satCount_le_maxSatOpt σ' F₂)
  · obtain ⟨σ, hσ⟩ := exists_optimal_assignment F₂
    set cond := (Clause.eval σ A₁ && Clause.eval σ A₂) ||
      (!(Clause.eval σ B₁) && !(Clause.eval σ B₂))
    set τ := if cond then setLit σ z.negate else setLit σ z
    have hτF : satCount τ F = satCount σ F := by
      unfold τ; split_ifs
      · exact satCount_setLit_of_notMem σ (by simpa [Std.Sat.Literal.negate] using hF2)
          (by simpa [negate_negate] using hF1)
      · exact satCount_setLit_of_notMem σ hF1 hF2
    have hτ_eq (C : Clause ℕ) (hC : z ∉ C ∧ z.negate ∉ C) :
        Clause.eval τ C = Clause.eval σ C := by
      unfold τ; split_ifs
      · exact clause_eval_setLit_of_notMem σ hC.2 (by simpa [negate_negate] using hC.1)
      · exact clause_eval_setLit_of_notMem σ hC.1 hC.2
    have hτA1 := hτ_eq A₁ hC1
    have hτA2 := hτ_eq A₂ hC2
    have hτB1 := hτ_eq B₁ hC3
    have hτB2 := hτ_eq B₂ hC4
    have hτz_true (hc : cond = false) : Literal.eval τ z = true := by
      simp only [τ, hc, Bool.false_eq_true, ↓reduceIte, eval_setLit_self]
    have hτz_false (hc : cond = true) : Literal.eval τ z = false := by
      have h1 : Literal.eval τ z.negate = true := by
        simp only [τ, hc, ↓reduceIte, eval_setLit_self]
      rw [Literal.eval_negate] at h1
      cases h : Literal.eval τ z <;> simp [h] at h1 ⊢
    have hle : satCount σ F₂ ≤ satCount τ F₁ := by
      simp only [F₁, F₂, satCount_cons, eval_resolvent, Clause.eval_cons, Literal.eval_negate,
        hτF, hτA1, hτA2, hτB1, hτB2]
      cases ha1 : Clause.eval σ A₁ <;> cases ha2 : Clause.eval σ A₂ <;>
        cases hb1 : Clause.eval σ B₁ <;> cases hb2 : Clause.eval σ B₂
      · rw [hτz_false (by simp [cond, hb1, hb2])]; simp; omega
      · rw [hτz_true (by simp [cond, ha1, hb2])]; simp
      · rw [hτz_true (by simp [cond, ha1, hb1])]; simp
      · rw [hτz_true (by simp [cond, ha1, hb1])]; simp
      · rw [hτz_false (by simp [cond, hb1, hb2])]; simp
      · rw [hτz_true (by simp [cond, ha1, hb2])]; simp
      · rw [hτz_true (by simp [cond, ha1, hb1])]; simp
      · rw [hτz_true (by simp [cond, ha1, hb1])]; simp
      · rw [hτz_false (by simp [cond, hb1, hb2])]; simp
      · rw [hτz_true (by simp [cond, ha2, hb2])]; simp
      · rw [hτz_true (by simp [cond, ha2, hb1])]; simp
      · rw [hτz_true (by simp [cond, ha2, hb1])]; simp
      · rw [hτz_false (by simp [cond, ha1, ha2])]; simp
      · rw [hτz_false (by simp [cond, ha1, ha2])]; simp
      · rw [hτz_false (by simp [cond, ha1, ha2])]; simp
      · rw [hτz_false (by simp [cond, ha1, ha2])]; simp
    rw [← hσ]
    exact hle.trans (satCount_le_maxSatOpt τ F₁)

/-- **Lemma `lemchen2` (Section 3)**: R-Rule 7 is safe. -/
theorem lemma_lemchen2 {F : CNF ℕ} {z y₁ y₂ y₃ y₄ : Literal ℕ} {C₁ C₂ C₃ C₄ : Clause ℕ}
    (hF1 : litOcc F z = 0) (hF2 : litOcc F z.negate = 0)
    (hC1 : z ∉ y₁ :: C₁ ∧ z.negate ∉ y₁ :: C₁)
    (hC2 : z ∉ y₂ :: C₂ ∧ z.negate ∉ y₂ :: C₂)
    (hC3 : z ∉ y₃ :: C₃ ∧ z.negate ∉ y₃ :: C₃)
    (hC4 : z ∉ y₄ :: C₄ ∧ z.negate ∉ y₄ :: C₄)
    (hy12 : y₂ ≠ y₁.negate) (hy34 : y₄ ≠ y₃.negate)
    (hocc1 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₁.negate ≤ 1)
    (hocc2 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₂.negate ≤ 1)
    (hocc3 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₃.negate ≤ 1)
    (hocc4 : litOcc ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) y₄.negate ≤ 1) (k : ℕ) :
    YesInstance ((z :: y₁ :: C₁) :: (z :: y₂ :: C₂) :: (z.negate :: y₃ :: C₃) ::
      (z.negate :: y₄ :: C₄) :: F) k ↔
    YesInstance (resolvent (y₁ :: C₁) (y₃ :: C₃) :: resolvent (y₂ :: C₂) (y₃ :: C₃) ::
      resolvent (y₁ :: C₁) (y₄ :: C₄) :: resolvent (y₂ :: C₂) (y₄ :: C₄) :: F) k := by
  simpa using yesInstance_iff_of_maxSatOpt_eq_add
    (d := 0) (rRule7_maxSatOpt hF1 hF2 hC1 hC2 hC3 hC4 hy12 hy34 hocc1 hocc2 hocc3 hocc4) k

/-! ### Irreducibility predicates -/

/-- A CNF formula is `R1–R6 irreducible` if it is well-formed and none of R-Rules 1–6 apply. -/
structure IsR1to6Irreducible (F : CNF ℕ) : Prop where
  /-- Well-formedness: every clause is duplicate-free and nonempty. -/
  wf : WellFormedCNF F
  /-- R-Rule 1a: no tautological clause. -/
  noTaut : ∀ c ∈ F, CNF.isTautClause c = false
  /-- R-Rule 1b: no complementary pair of unit clauses. -/
  noCompUnit : ∀ z : Literal ℕ, [z] ∈ F → [z.negate] ∉ F
  /-- R-Rule 2: every occurring literal has strictly fewer unit clauses than negated occurrences. -/
  noR2 : ∀ z : Literal ℕ, 0 < litOcc F z → unitOcc F z < litOcc F z.negate
  /-- R-Rule 3: no 2-variable (i.e., no `(1, 1)`-literal). -/
  noR3 : ∀ z : Literal ℕ, ¬ IsIJLiteral F z 1 1
  /-- R-Rule 4: no `(2, 1)`-literal appears in a 2-clause. -/
  noR4 : ∀ z : Literal ℕ, IsIJLiteral F z 2 1 → ∀ c ∈ F, z ∈ c → 3 ≤ c.length
  /-- R-Rule 5: for any `(2, 1)`-literal `z`, the stripped clauses containing `z` or `z.negate`
  contain no complementary pair of literals. -/
  noR5 : ∀ z : Literal ℕ, IsIJLiteral F z 2 1 →
    ∀ c₁ ∈ F, ∀ c₂ ∈ F, (z ∈ c₁ ∨ z.negate ∈ c₁) → (z ∈ c₂ ∨ z.negate ∈ c₂) →
      ∀ y ∈ c₁, y ≠ z → y ≠ z.negate → y.negate ∉ c₂
  /-- R-Rule 6: for any `(i, 1)`-literal `z`, no other literal `y` in the unique clause containing
  `z.negate` is a `(j, 1)`-literal. -/
  noR6 : ∀ z : Literal ℕ, 0 < litOcc F z → litOcc F z.negate = 1 →
    ∀ c ∈ F, z.negate ∈ c → ∀ y ∈ c, y ≠ z.negate → 2 ≤ litOcc F y.negate

/-- A CNF formula is `irreducible` (Section 4) if none of R-Rules 1–7 apply. -/
structure IsIrreducible (F : CNF ℕ) : Prop extends IsR1to6Irreducible F where
  /-- R-Rule 7: for any `(2, 2)`-literal `z`, not all four clauses containing `z` or `z.negate`
  can each contain an `(iₕ, 1)`-literal other than `z, z.negate`. -/
  noR7 : ∀ z : Literal ℕ, IsIJLiteral F z 2 2 →
    ∃ c ∈ F, (z ∈ c ∨ z.negate ∈ c) ∧
      ∀ y ∈ c, y ≠ z → y ≠ z.negate → 2 ≤ litOcc F y.negate

/-! ### Consequence lemmas of irreducibility -/

theorem IsR1to6Irreducible.no_pure {F : CNF ℕ} (hF : IsR1to6Irreducible F) {z : Literal ℕ}
    (hz : 0 < litOcc F z) : 0 < litOcc F z.negate :=
  lt_of_le_of_lt (Nat.zero_le _) (hF.noR2 z hz)

theorem IsR1to6Irreducible.deg_ge_three {F : CNF ℕ} (hF : IsR1to6Irreducible F) {x : ℕ}
    (hx : 0 < varDeg F x) : 3 ≤ varDeg F x := by
  have hpos : 0 < litOcc F (x, true) ∨ 0 < litOcc F (x, false) := by
    rw [varDeg_eq_add] at hx; omega
  have h1 : 0 < litOcc F (x, true) := by
    rcases hpos with h | h
    · exact h
    · exact hF.no_pure h
  have h2 : 0 < litOcc F (x, false) := hF.no_pure h1
  by_contra hlt
  have heq : varDeg F x = 2 := by rw [varDeg_eq_add] at *; omega
  have hneg1 : litOcc F (Std.Sat.Literal.negate (x, true)) = 1 := by
    change litOcc F (x, false) = 1
    rw [varDeg_eq_add] at heq; omega
  have hij : IsIJLiteral F (x, true) 1 1 :=
    ⟨by rw [varDeg_eq_add] at heq; omega, hneg1⟩
  exact hF.noR3 (x, true) hij

theorem IsR1to6Irreducible.no_taut_pair {F : CNF ℕ} (hF : IsR1to6Irreducible F)
    {c : Clause ℕ} (hc : c ∈ F) {l : Literal ℕ} (hl : l ∈ c) : l.negate ∉ c := by
  intro hneg
  have ht : CNF.isTautClause c = true := by
    simp only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq]
    exact ⟨l, hl, hneg⟩
  have hf := hF.noTaut c hc
  rw [hf] at ht
  cases ht

theorem IsR1to6Irreducible.no_unit_of_neg_eq_one {F : CNF ℕ} (hF : IsR1to6Irreducible F)
    {z : Literal ℕ} (hz : 0 < litOcc F z) (hneg : litOcc F z.negate = 1) :
    [z] ∉ F := by
  intro hmem
  have hu : 0 < unitOcc F z := by
    simp only [unitOcc_eq_countP, List.countP_pos_iff, decide_eq_true_eq]
    exact ⟨[z], hmem, rfl⟩
  have hlt := hF.noR2 z hz
  omega

theorem IsR1to6Irreducible.twoOne_clause_ge_three {F : CNF ℕ} (hF : IsR1to6Irreducible F)
    {z : Literal ℕ} (hz : IsIJLiteral F z 2 1) {c : Clause ℕ} (hc : c ∈ F) (hzc : z ∈ c) :
    3 ≤ c.length :=
  hF.noR4 z hz c hc hzc

end Papers.arxiv_1503_02920
