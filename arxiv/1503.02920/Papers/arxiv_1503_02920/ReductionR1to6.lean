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

public import Papers.arxiv_1503_02920.Reductions
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Executable R-Rules 1–6 Step and Soundness

This module defines `findLit`, `hasOneNegLit`, `reduceR1to6Step`, `reduceR1to6Loop`, and
`reduceR1to6All`, and proves soundness and `IsR1to6Irreducible` characterization of
`reduceR1to6Step`.

## Main definitions

* `Papers.arxiv_1503_02920.findLit`, `hasOneNegLit`: literal search and R-Rule 6/7 check.
* `Papers.arxiv_1503_02920.reduceR1to6Step`, `reduceR1to6Loop`, `reduceR1to6All`: executable
  R-Rules 1–6 step and bounded loop.

## Main results

* `Papers.arxiv_1503_02920.reduceR1to6Step_sound`, `reduceR1to6Step_none_spec`: soundness and
  `IsR1to6Irreducible` characterization of `reduceR1to6Step`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL

/-! ### Executable reduction step and bounded reduction loop -/

/-- Find the first literal in `F` satisfying a Boolean predicate. -/
@[expose] def findLit (F : CNF ℕ) (p : Literal ℕ → Bool) : Option (Literal ℕ) :=
  (formulaLits F).find? p

/-- Check if a clause `c` contains a literal `y ≠ z, z.negate` with `litOcc F y.negate = 1`. -/
@[expose] def hasOneNegLit (F : CNF ℕ) (z : Literal ℕ) (c : Clause ℕ) : Bool :=
  c.any fun y => decide (y ≠ z ∧ y ≠ z.negate ∧ litOcc F y.negate = 1)

/-- One step of R-Rules 1–6 (without R-Rule 7) plus kernelization's large-clause rule. Returns
`none` iff `F` is `R1–R6 irreducible` and every clause has length `< k`. -/
@[expose] def reduceR1to6Step (F : CNF ℕ) (k : ℕ) : Option (CNF ℕ × ℕ) :=
  if 0 < k then
    match extractClause CNF.isTautClause F with
    | some (_, rest) => some (rest, k - 1)
    | none =>
      match extractClause (fun c => decide (k ≤ c.length)) F with
      | some (_, rest) => some (rest, k - 1)
      | none =>
        match findLit F (fun z => decide ([z] ∈ F ∧ [z.negate] ∈ F)) with
        | some z =>
          match extractClause (fun c => decide (c = [z])) F with
          | some (_, rest1) =>
            match extractClause (fun c => decide (c = [z.negate])) rest1 with
            | some (_, rest2) => some (rest2, k - 1)
            | none => none
          | none => none
        | none =>
          match findLit F (fun z => decide (0 < litOcc F z ∧ litOcc F z.negate ≤ unitOcc F z)) with
          | some z => some (cleanCNF (assignLit F z), k - litOcc F z)
          | none =>
            match findLit F (fun z => decide (litOcc F z = 1 ∧ litOcc F z.negate = 1)) with
            | some z =>
              match extractClause (fun c => decide (z ∈ c)) F with
              | some (c₁, rest1) =>
                match extractClause (fun c => decide (z.negate ∈ c)) rest1 with
                | some (c₂, rest2) =>
                  let r := resolvent (c₁.filter (· ≠ z)) (c₂.filter (· ≠ z.negate))
                  some (cleanCNF (r :: rest2), k - 1)
                | none => none
              | none => none
            | none =>
              match findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 1 ∧
                  F.any (fun c => decide (z ∈ c ∧ c.length = 2)))) with
              | some z =>
                match extractClause (fun c => decide (z ∈ c ∧ c.length = 2)) F with
                | some (c₁, rest1) =>
                  match extractClause (fun c => decide (z ∈ c)) rest1 with
                  | some (c₂, rest2) =>
                    match extractClause (fun c => decide (z.negate ∈ c)) rest2 with
                    | some (c₃, rest3) =>
                      let y := (c₁.filter (· ≠ z)).headD z
                      let c₂' := c₂.filter (· ≠ z)
                      let c₃' := c₃.filter (· ≠ z.negate)
                      let r₁ := resolvent [y] c₃'
                      let r₂ := resolvent [y.negate] (c₂' ++ c₃')
                      some (cleanCNF (r₁ :: r₂ :: rest3), k - 1)
                    | none => none
                  | none => none
                | none => none
              | none =>
                match findLit F (fun z =>
                    decide (litOcc F z = 2 ∧ litOcc F z.negate = 1) &&
                    let cs := F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))
                    let flat := (cs.map (fun c =>
                      c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten
                    CNF.isTautClause flat) with
                | some z =>
                  match extractClause (fun c => decide (z ∈ c)) F with
                  | some (c₁, rest1) =>
                    match extractClause (fun c => decide (z ∈ c)) rest1 with
                    | some (c₂, rest2) =>
                      match extractClause (fun c => decide (z.negate ∈ c)) rest2 with
                      | some (c₃, rest3) =>
                        let c₁' := c₁.filter (· ≠ z)
                        let c₂' := c₂.filter (· ≠ z)
                        let c₃' := c₃.filter (· ≠ z.negate)
                        some (cleanCNF (resolvent c₁' c₃' :: resolvent c₂' c₃' :: rest3), k - 1)
                      | none => none
                    | none => none
                  | none => none
                | none =>
                  match findLit F (fun z =>
                      decide (0 < litOcc F z ∧ litOcc F z.negate = 1) &&
                      F.any (fun c => decide (z.negate ∈ c) && hasOneNegLit F z c)) with
                  | some z =>
                    match extractClause (fun c => decide (z.negate ∈ c)) F with
                    | some (cz, rest1) =>
                      let cz' := cz.filter (· ≠ z.negate)
                      let zClauses := rest1.filter (fun c => decide (z ∈ c))
                      let other := rest1.filter (fun c => !decide (z ∈ c))
                      let resClauses := zClauses.map (fun c => resolvent cz' (c.filter (· ≠ z)))
                      some (cleanCNF (resClauses ++ other), k - 1)
                    | none => none
                  | none => none
  else none

/-- Repeatedly apply `reduceR1to6Step` (without R-Rule 7) up to `fuel` steps, stopping early once
`k = 0`, `2 * k ≤ F.length`, `F.length < k`, or no rule among R-Rules 1–6 applies. -/
@[expose] def reduceR1to6Loop : ℕ → CNF ℕ → ℕ → CNF ℕ × ℕ
  | 0, F, k => (F, k)
  | fuel + 1, F, k =>
    if k = 0 ∨ 2 * k ≤ F.length ∨ F.length < k then (F, k)
    else match reduceR1to6Step F k with
      | none => (F, k)
      | some (F', k') => reduceR1to6Loop fuel F' k'

/-- Total R1–R6 reduction phase (stopping once trivially decided or R1–R6 irreducible). -/
@[expose] def reduceR1to6All (F : CNF ℕ) (k : ℕ) : CNF ℕ × ℕ :=
  let F₀ := cleanCNF F
  if k = 0 ∨ 2 * k ≤ F₀.length ∨ F₀.length < k then (F₀, k)
  else reduceR1to6Loop (F₀.length + 1) F₀ k


/-! ### Helper lemmas for clausewise permutations, `cleanCNF`, `findLit`, and `formulaVars` -/

theorem length_cleanCNF_le (F : CNF ℕ) : (cleanCNF F).length ≤ F.length := by
  rw [cleanCNF_eq_filter_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem mem_vars_cleanCNF {F : CNF ℕ} {v : ℕ} (hv : v ∈ (cleanCNF F).vars) : v ∈ F.vars := by
  rw [CNF.mem_vars] at hv ⊢
  obtain ⟨c, hc, b, hlb⟩ := hv
  simp only [cleanCNF_eq_filter_map, List.mem_filter, List.mem_map] at hc
  obtain ⟨⟨c₀, hc₀, rfl⟩, _⟩ := hc
  rw [cleanClause_eq_eraseDups, List.mem_eraseDups] at hlb
  exact ⟨c₀, hc₀, b, hlb⟩

theorem litOcc_cleanCNF_le (F : CNF ℕ) (z : Literal ℕ) : litOcc (cleanCNF F) z ≤ litOcc F z := by
  induction F with
  | nil => simp [cleanCNF_eq_filter_map, litOcc_nil]
  | cons c F ih =>
    have hcons : cleanCNF (c :: F) =
        if (cleanClause c).isEmpty then cleanCNF F else cleanClause c :: cleanCNF F := by
      simp only [cleanCNF_eq_filter_map, List.map_cons, List.filter_cons]
      cases (cleanClause c).isEmpty <;> rfl
    rw [hcons, litOcc_cons]
    cases he : (cleanClause c).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, litOcc_cons]
      have hmem : z ∈ cleanClause c ↔ z ∈ c := by
        simp [cleanClause_eq_eraseDups, List.mem_eraseDups]
      simp only [hmem]
      omega
    · simp only [↓reduceIte]
      omega

theorem satCount_congr_clauses {F₁ F₂ : CNF ℕ} (h : List.Forall₂ List.Perm F₁ F₂)
    (σ : ℕ → Bool) : satCount σ F₁ = satCount σ F₂ := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hp _ ih =>
    rw [satCount_cons, satCount_cons, ih]
    have hev : Clause.eval σ a = Clause.eval σ b := by
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
      exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hp.subset hl, h⟩, fun ⟨l, hl, h⟩ => ⟨l, hp.symm.subset hl, h⟩⟩
    rw [hev]

theorem yesInstance_congr_clauses {F₁ F₂ : CNF ℕ} (h : List.Forall₂ List.Perm F₁ F₂) (k : ℕ) :
    YesInstance F₁ k ↔ YesInstance F₂ k := by
  simp only [yesInstance_iff, satCount_congr_clauses h]

theorem litOcc_congr_clauses {F₁ F₂ : CNF ℕ} (h : List.Forall₂ List.Perm F₁ F₂) (z : Literal ℕ) :
    litOcc F₁ z = litOcc F₂ z := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    simp only [litOcc_cons, hp.mem_iff, ih]

theorem clause_perm_cons_filter {c : Clause ℕ} {z : Literal ℕ} (hnd : c.Nodup) (hz : z ∈ c) :
    c.Perm (z :: c.filter (· ≠ z)) := by
  induction c with
  | nil => simp at hz
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hmem
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hf : rest.filter (· ≠ z) = rest :=
        List.filter_eq_self.mpr fun x hx => by
          simp only [ne_eq, decide_eq_true_eq]
          rintro rfl
          exact hnd.1 hx
      rw [hf]
    · have hne : a ≠ z := fun e => hnd.1 (e ▸ hmem)
      simp only [List.filter_cons, ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
      exact ((ih hnd.2 hmem).cons a).trans (List.Perm.swap z a _)

theorem findLit_eq_some {F : CNF ℕ} {p : Literal ℕ → Bool} {z : Literal ℕ}
    (h : findLit F p = some z) : (∃ c ∈ F, z ∈ c) ∧ p z = true := by
  unfold findLit at h
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨mem_formulaLits_iff.mp hmem, hp⟩

theorem findLit_eq_none {F : CNF ℕ} {p : Literal ℕ → Bool}
    (h : findLit F p = none) : ∀ z : Literal ℕ, 0 < litOcc F z → p z = false := by
  intro z hz
  have hmem : z ∈ formulaLits F := mem_formulaLits_iff.mpr ((litOcc_pos_iff F z).mp hz)
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h z hmem)

theorem nodup_formulaVars (F : CNF ℕ) : (formulaVars F).Nodup :=
  List.nodup_eraseDups _

theorem length_formulaVars_le_vars (F : CNF ℕ) : (formulaVars F).length ≤ F.vars.length :=
  List.Sublist.length_le (List.eraseDups_sublist _)

theorem length_formulaVars_le_of_subset {F₁ F₂ : CNF ℕ}
    (h : ∀ v ∈ F₁.vars, v ∈ F₂.vars) : (formulaVars F₁).length ≤ (formulaVars F₂).length := by
  have hsub : (formulaVars F₁).toFinset ⊆ (formulaVars F₂).toFinset := fun v hv =>
    List.mem_toFinset.mpr (mem_formulaVars_iff.mpr (h v
      (mem_formulaVars_iff.mp (List.mem_toFinset.mp hv))))
  simpa [List.toFinset_card_of_nodup (nodup_formulaVars F₁),
    List.toFinset_card_of_nodup (nodup_formulaVars F₂)] using Finset.card_le_card hsub

theorem length_formulaVars_lt_of_ssubset {F₁ F₂ : CNF ℕ} {x : ℕ}
    (h : ∀ v ∈ F₁.vars, v ∈ F₂.vars) (hx1 : x ∉ F₁.vars) (hx2 : x ∈ F₂.vars) :
    (formulaVars F₁).length < (formulaVars F₂).length := by
  have hsub : (formulaVars F₁).toFinset ⊂ (formulaVars F₂).toFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun v hv => List.mem_toFinset.mpr (mem_formulaVars_iff.mpr (h v
      (mem_formulaVars_iff.mp (List.mem_toFinset.mp hv)))), ?_⟩
    intro heq
    have : x ∈ (formulaVars F₁).toFinset := by
      rw [heq, List.mem_toFinset, mem_formulaVars_iff]
      exact hx2
    rw [List.mem_toFinset, mem_formulaVars_iff] at this
    exact hx1 this
  simpa [List.toFinset_card_of_nodup (nodup_formulaVars F₁),
    List.toFinset_card_of_nodup (nodup_formulaVars F₂)] using Finset.card_lt_card hsub

private theorem vars_perm {F₁ F₂ : CNF ℕ} (h : F₁.Perm F₂) {v : ℕ} :
    v ∈ F₁.vars ↔ v ∈ F₂.vars := by
  simp only [CNF.mem_vars, h.mem_iff]

theorem forall₂_perm_refl (F : CNF ℕ) : List.Forall₂ List.Perm F F :=
  List.forall₂_same.mpr fun _ _ => .rfl

private theorem forall₂_append_perm {A₁ A₂ B₁ B₂ : CNF ℕ}
    (hA : List.Forall₂ List.Perm A₁ A₂) (hB : List.Forall₂ List.Perm B₁ B₂) :
    List.Forall₂ List.Perm (A₁ ++ B₁) (A₂ ++ B₂) := by
  induction hA with
  | nil => exact hB
  | cons h _ ih => exact .cons h ih

private theorem mem_vars_assignLit {F : CNF ℕ} {z : Literal ℕ} {v : ℕ}
    (hv : v ∈ (assignLit F z).vars) : v ∈ F.vars := by
  rw [CNF.mem_vars] at hv ⊢
  obtain ⟨c, hc, b, hlb⟩ := hv
  obtain ⟨_, c₀, hc₀, _, hc_eq⟩ := mem_assignLit_iff.mp hc
  rw [hc_eq] at hlb
  exact ⟨c₀, hc₀, b, List.mem_of_mem_filter hlb⟩

private theorem not_mem_filter_ne (c : Clause ℕ) (z : Literal ℕ) : z ∉ c.filter (· ≠ z) :=
  fun h => by have := (List.mem_filter.mp h).2; simp at this

theorem res_perm {a₁ a₂ b₁ b₂ : Clause ℕ} (ha : a₁.Perm a₂) (hb : b₁.Perm b₂) :
    (resolvent a₁ b₁).Perm (resolvent a₂ b₂) :=
  (List.perm_ext_iff_of_nodup (List.nodup_eraseDups _) (List.nodup_eraseDups _)).mpr
    fun _ => by simp only [List.mem_eraseDups, List.mem_append, ha.mem_iff, hb.mem_iff]

theorem mem_resolvent_iff {c₁ c₂ : Clause ℕ} {l : Literal ℕ} :
    l ∈ resolvent c₁ c₂ ↔ l ∈ c₁ ∨ l ∈ c₂ := by
  simp [resolvent_eq_eraseDups, List.mem_eraseDups, List.mem_append]

theorem extractClause_ne_none_of_exists {p : Clause ℕ → Bool} {F : CNF ℕ}
    (h : ∃ c ∈ F, p c = true) : extractClause p F ≠ none := by
  intro hnone
  obtain ⟨c, hc, hpc⟩ := h
  have := (extractClause_eq_none_iff.mp hnone) c hc
  rw [hpc] at this
  cases this

private theorem ne_negate_self (z : Literal ℕ) : z ≠ z.negate := by
  rcases z with ⟨v, b⟩
  cases b <;> simp [Std.Sat.Literal.negate]

theorem litOcc_rest_of_perm {F rest : CNF ℕ} {c : Clause ℕ} {z : Literal ℕ}
    (hperm : F.Perm (c :: rest)) :
    litOcc F z = (if z ∈ c then 1 else 0) + litOcc rest z := by
  rw [litOcc_perm hperm, litOcc_cons]

private theorem not_mem_negate_of_noTaut {F : CNF ℕ} (hnt : ∀ c ∈ F, CNF.isTautClause c = false)
    {c : Clause ℕ} (hc : c ∈ F) {z : Literal ℕ} (hz : z ∈ c) : z.negate ∉ c := by
  intro hneg
  have ht : CNF.isTautClause c = true := by
    simp only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq]
    exact ⟨z, hz, hneg⟩
  rw [hnt c hc] at ht
  cases ht

private theorem extract_two_clauses {F : CNF ℕ} {z : Literal ℕ}
    (hnt : ∀ c ∈ F, CNF.isTautClause c = false)
    (hpos : litOcc F z = 1) (hneg : litOcc F z.negate = 1) :
    ∃ c₁ rest1 c₂ rest2,
      extractClause (fun c => decide (z ∈ c)) F = some (c₁, rest1) ∧
      extractClause (fun c => decide (z.negate ∈ c)) rest1 = some (c₂, rest2) := by
  have hex1 : ∃ c ∈ F, decide (z ∈ c) = true := by
    obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff F z).mp (by omega)
    exact ⟨c, hc, decide_eq_true hzc⟩
  cases h1 : extractClause (fun c => decide (z ∈ c)) F with
  | none => exact absurd h1 (extractClause_ne_none_of_exists hex1)
  | some p1 =>
    rcases p1 with ⟨c₁, rest1⟩
    obtain ⟨hc₁z, hperm1⟩ := extractClause_eq_some_iff h1
    simp only [decide_eq_true_eq] at hc₁z
    have hc₁_mem : c₁ ∈ F := hperm1.symm.subset List.mem_cons_self
    have hc₁_nneg : z.negate ∉ c₁ := not_mem_negate_of_noTaut hnt hc₁_mem hc₁z
    have hrest1_neg : litOcc rest1 z.negate = 1 := by
      have := litOcc_rest_of_perm (z := z.negate) hperm1
      simp only [hc₁_nneg, ↓reduceIte, zero_add] at this
      omega
    have hex2 : ∃ c ∈ rest1, decide (z.negate ∈ c) = true := by
      obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff rest1 z.negate).mp (by omega)
      exact ⟨c, hc, decide_eq_true hzc⟩
    cases h2 : extractClause (fun c => decide (z.negate ∈ c)) rest1 with
    | none => exact absurd h2 (extractClause_ne_none_of_exists hex2)
    | some p2 =>
      rcases p2 with ⟨c₂, rest2⟩
      exact ⟨c₁, rest1, c₂, rest2, rfl, h2⟩

private theorem extract_three_clauses {F : CNF ℕ} {z : Literal ℕ}
    (hnt : ∀ c ∈ F, CNF.isTautClause c = false)
    (hpos : litOcc F z = 2) (hneg : litOcc F z.negate = 1)
    {p₁ : Clause ℕ → Bool} (hp₁ : ∀ c, p₁ c = true → z ∈ c)
    (hex₁ : ∃ c ∈ F, p₁ c = true) :
    ∃ c₁ rest1 c₂ rest2 c₃ rest3,
      extractClause p₁ F = some (c₁, rest1) ∧
      extractClause (fun c => decide (z ∈ c)) rest1 = some (c₂, rest2) ∧
      extractClause (fun c => decide (z.negate ∈ c)) rest2 = some (c₃, rest3) := by
  cases h1 : extractClause p₁ F with
  | none => exact absurd h1 (extractClause_ne_none_of_exists hex₁)
  | some q1 =>
    rcases q1 with ⟨c₁, rest1⟩
    obtain ⟨hpc₁, hperm1⟩ := extractClause_eq_some_iff h1
    have hc₁z : z ∈ c₁ := hp₁ c₁ hpc₁
    have hc₁_mem : c₁ ∈ F := hperm1.symm.subset List.mem_cons_self
    have hc₁_nneg : z.negate ∉ c₁ := not_mem_negate_of_noTaut hnt hc₁_mem hc₁z
    have hrest1_pos : litOcc rest1 z = 1 := by
      have := litOcc_rest_of_perm (z := z) hperm1
      simp only [hc₁z, ↓reduceIte] at this; omega
    have hrest1_neg : litOcc rest1 z.negate = 1 := by
      have := litOcc_rest_of_perm (z := z.negate) hperm1
      simp only [hc₁_nneg, ↓reduceIte, zero_add] at this; omega
    have hnt1 : ∀ c ∈ rest1, CNF.isTautClause c = false := fun c hc =>
      hnt c (hperm1.symm.subset (List.mem_cons_of_mem _ hc))
    obtain ⟨c₂, rest2, c₃, rest3, h2, h3⟩ := extract_two_clauses hnt1 hrest1_pos hrest1_neg
    exact ⟨c₁, rest1, c₂, rest2, c₃, rest3, rfl, h2, h3⟩

/-! ### Soundness and characterization of `reduceR1to6Step` -/

/-- If `reduceR1to6Step F k = some (F', k')` on a well-formed formula `F`, then `F'` is
well-formed, `(F, k)` is equivalent to `(F', k')`, `k' < k`, `F'.length ≤ F.length`, and all
variables of `F'` already appear in `F`. -/
theorem reduceR1to6Step_sound {F F' : CNF ℕ} {k k' : ℕ} (hwf : WellFormedCNF F)
    (h : reduceR1to6Step F k = some (F', k')) :
    WellFormedCNF F' ∧ (YesInstance F k ↔ YesInstance F' k') ∧
      k' < k ∧ F'.length ≤ F.length ∧ (∀ v ∈ F'.vars, v ∈ F.vars) := by
  unfold reduceR1to6Step at h
  split_ifs at h with hk
  -- Branch 1: tautology (R-Rule 1a)
  cases htaut : extractClause CNF.isTautClause F with
  | some p =>
    rcases p with ⟨c, rest⟩
    simp only [htaut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨htc, hperm⟩ := extractClause_eq_some_iff htaut
    have hwf' : WellFormedCNF rest := fun d hd =>
      hwf d (hperm.symm.subset (List.mem_cons_of_mem _ hd))
    refine ⟨hwf', ?_, by omega, ?_, ?_⟩
    · rw [yesInstance_perm hperm]
      exact rRule1_taut_safe htc k
    · have := hperm.length_eq; simp at this; omega
    · intro v hv
      rw [vars_perm hperm, CNF.mem_vars]
      obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv
      exact ⟨d, List.mem_cons_of_mem _ hd, b, hlb⟩
  | none =>
    simp only [htaut] at h
    have hnoTaut : ∀ c ∈ F, CNF.isTautClause c = false := extractClause_eq_none_iff.mp htaut
    -- Branch 2: large clause (kernelization)
    cases hbig : extractClause (fun c => decide (k ≤ c.length)) F with
    | some p =>
      rcases p with ⟨c, rest⟩
      simp only [hbig, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hbc, hperm⟩ := extractClause_eq_some_iff hbig
      simp only [decide_eq_true_eq] at hbc
      have hc_mem : c ∈ F := hperm.symm.subset List.mem_cons_self
      have hwf' : WellFormedCNF rest := fun d hd =>
        hwf d (hperm.symm.subset (List.mem_cons_of_mem _ hd))
      refine ⟨hwf', ?_, by omega, ?_, ?_⟩
      · rw [yesInstance_perm hperm]
        exact kernel_large_clause_safe (hwf c hc_mem).1 hbc
      · have := hperm.length_eq; simp at this; omega
      · intro v hv
        rw [vars_perm hperm, CNF.mem_vars]
        obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv
        exact ⟨d, List.mem_cons_of_mem _ hd, b, hlb⟩
    | none =>
      simp only [hbig] at h
      -- Branch 3: complementary unit clauses (R-Rule 1b)
      cases hcu : findLit F (fun z => decide ([z] ∈ F ∧ [z.negate] ∈ F)) with
      | some z =>
        simp only [hcu] at h
        cases he1 : extractClause (fun c => decide (c = [z])) F with
        | none => simp [he1] at h
        | some p1 =>
          rcases p1 with ⟨c₁, rest1⟩
          simp only [he1] at h
          cases he2 : extractClause (fun c => decide (c = [z.negate])) rest1 with
          | none => simp [he2] at h
          | some p2 =>
            rcases p2 with ⟨c₂, rest2⟩
            simp only [he2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hc₁, hp1⟩ := extractClause_eq_some_iff he1
            obtain ⟨hc₂, hp2⟩ := extractClause_eq_some_iff he2
            simp only [decide_eq_true_eq] at hc₁ hc₂
            subst hc₁ hc₂
            have hperm : F.Perm ([z] :: [z.negate] :: rest2) := hp1.trans (hp2.cons [z])
            have hwf' : WellFormedCNF rest2 := fun d hd =>
              hwf d (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
            refine ⟨hwf', ?_, by omega, ?_, ?_⟩
            · rw [yesInstance_perm hperm]
              exact rRule1_unit_safe rest2 z k
            · have := hperm.length_eq; simp at this; omega
            · intro v hv
              rw [vars_perm hperm, CNF.mem_vars]
              obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv
              exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd), b, hlb⟩
      | none =>
        simp only [hcu] at h
        -- Branch 4: R-Rule 2
        cases hr2 : findLit F (fun z => decide (0 < litOcc F z ∧ litOcc F z.negate ≤ unitOcc F z))
        with
        | some z =>
          simp only [hr2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨_, hpz⟩ := findLit_eq_some hr2
          simp only [decide_eq_true_eq] at hpz
          refine ⟨wellFormedCNF_cleanCNF _, ?_, by omega, ?_, ?_⟩
          · rw [yesInstance_cleanCNF_iff]
            exact rRule2_safe hpz.2 k
          · exact (length_cleanCNF_le _).trans
              (Nat.le_of_add_right_le (length_assignLit_le F z))
          · intro v hv
            exact mem_vars_assignLit (mem_vars_cleanCNF hv)
        | none =>
          simp only [hr2] at h
          -- Branch 5: R-Rule 3
          cases hr3 : findLit F (fun z => decide (litOcc F z = 1 ∧ litOcc F z.negate = 1)) with
          | some z =>
            simp only [hr3] at h
            obtain ⟨_, hpz⟩ := findLit_eq_some hr3
            simp only [decide_eq_true_eq] at hpz
            cases he1 : extractClause (fun c => decide (z ∈ c)) F with
            | none => simp [he1] at h
            | some p1 =>
              rcases p1 with ⟨c₁, rest1⟩
              simp only [he1] at h
              cases he2 : extractClause (fun c => decide (z.negate ∈ c)) rest1 with
              | none => simp [he2] at h
              | some p2 =>
                rcases p2 with ⟨c₂, rest2⟩
                simp only [he2, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff he1
                obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff he2
                simp only [decide_eq_true_eq] at hz1 hz2
                have hperm : F.Perm (c₁ :: c₂ :: rest2) := hp1.trans (hp2.cons c₁)
                have hc₁_mem : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
                have hc₂_mem : c₂ ∈ F :=
                  hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
                have hc₁_nneg : z.negate ∉ c₁ := not_mem_negate_of_noTaut hnoTaut hc₁_mem hz1
                have hc₂_npos : z ∉ c₂ := by
                  have := not_mem_negate_of_noTaut hnoTaut hc₂_mem hz2
                  rwa [negate_negate] at this
                have hrest_z : litOcc rest2 z = 0 := by
                  have hlt := litOcc_perm hperm z
                  rw [litOcc_cons, litOcc_cons] at hlt
                  simp only [hz1, hc₂_npos, ↓reduceIte] at hlt; omega
                have hrest_zn : litOcc rest2 z.negate = 0 := by
                  have hlt := litOcc_perm hperm z.negate
                  rw [litOcc_cons, litOcc_cons] at hlt
                  simp only [hc₁_nneg, hz2, ↓reduceIte] at hlt; omega
                set c₁' := c₁.filter (· ≠ z)
                set c₂' := c₂.filter (· ≠ z.negate)
                have hpc₁ : c₁.Perm (z :: c₁') := clause_perm_cons_filter (hwf c₁ hc₁_mem).1 hz1
                have hpc₂ : c₂.Perm (z.negate :: c₂') :=
                  clause_perm_cons_filter (hwf c₂ hc₂_mem).1 hz2
                have hcf : List.Forall₂ List.Perm (c₁ :: c₂ :: rest2)
                    ((z :: c₁') :: (z.negate :: c₂') :: rest2) :=
                  List.Forall₂.cons hpc₁ (List.Forall₂.cons hpc₂ (forall₂_perm_refl rest2))
                refine ⟨wellFormedCNF_cleanCNF _, ?_, by omega, ?_, ?_⟩
                · rw [yesInstance_perm hperm, yesInstance_congr_clauses hcf,
                    yesInstance_cleanCNF_iff]
                  exact rRule3_safe hrest_z hrest_zn (not_mem_filter_ne c₁ z)
                    (fun hm => hc₁_nneg (List.mem_of_mem_filter hm))
                    (fun hm => hc₂_npos (List.mem_of_mem_filter hm))
                    (not_mem_filter_ne c₂ z.negate) k
                · have hlen := hperm.length_eq
                  have hc := length_cleanCNF_le (resolvent c₁' c₂' :: rest2)
                  simp only [List.length_cons] at hlen hc; omega
                · intro v hv
                  have hv' := mem_vars_cleanCNF hv
                  rw [vars_perm hperm, CNF.mem_vars]
                  obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv'
                  simp only [List.mem_cons] at hd
                  rcases hd with rfl | hd
                  · rw [mem_resolvent_iff] at hlb
                    rcases hlb with hlb | hlb
                    · exact ⟨c₁, List.mem_cons_self, b, List.mem_of_mem_filter hlb⟩
                    · exact ⟨c₂, List.mem_cons_of_mem _ List.mem_cons_self, b,
                        List.mem_of_mem_filter hlb⟩
                  · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd), b, hlb⟩
          | none =>
            simp only [hr3] at h
            -- Branch 6: R-Rule 4
            cases hr4 : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 1 ∧
                F.any (fun c => decide (z ∈ c ∧ c.length = 2)))) with
            | some z =>
              rw [hr4] at h; dsimp only at h
              obtain ⟨_, hpz⟩ := findLit_eq_some hr4
              simp only [decide_eq_true_eq] at hpz
              cases he1 : extractClause (fun c => decide (z ∈ c ∧ c.length = 2)) F with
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
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff he1
                    obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff he2
                    obtain ⟨hz3, hp3⟩ := extractClause_eq_some_iff he3
                    simp only [decide_eq_true_eq] at hz1 hz2 hz3
                    have hperm : F.Perm (c₁ :: c₂ :: c₃ :: rest3) :=
                      hp1.trans ((hp2.trans (hp3.cons c₂)).cons c₁)
                    have hc₁_mem : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
                    have hc₂_mem : c₂ ∈ F :=
                      hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
                    have hc₃_mem : c₃ ∈ F := hperm.symm.subset
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    have hc₁_nneg : z.negate ∉ c₁ := not_mem_negate_of_noTaut hnoTaut hc₁_mem hz1.1
                    have hc₂_nneg : z.negate ∉ c₂ := not_mem_negate_of_noTaut hnoTaut hc₂_mem hz2
                    have hc₃_npos : z ∉ c₃ := by
                      have := not_mem_negate_of_noTaut hnoTaut hc₃_mem hz3
                      rwa [negate_negate] at this
                    have hrest_z : litOcc rest3 z = 0 := by
                      have hlt := litOcc_perm hperm z
                      rw [litOcc_cons, litOcc_cons, litOcc_cons] at hlt
                      simp only [hz1.1, hz2, hc₃_npos, ↓reduceIte] at hlt; omega
                    have hrest_zn : litOcc rest3 z.negate = 0 := by
                      have hlt := litOcc_perm hperm z.negate
                      rw [litOcc_cons, litOcc_cons, litOcc_cons] at hlt
                      simp only [hc₁_nneg, hc₂_nneg, hz3, ↓reduceIte] at hlt; omega
                    have hpc₁ : c₁.Perm (z :: c₁.filter (· ≠ z)) :=
                      clause_perm_cons_filter (hwf c₁ hc₁_mem).1 hz1.1
                    have hf1_len : (c₁.filter (· ≠ z)).length = 1 := by
                      have := hpc₁.length_eq; simp only [List.length_cons] at this; omega
                    obtain ⟨y, hy_eq⟩ : ∃ y, c₁.filter (· ≠ z) = [y] := by
                      cases hf : c₁.filter (· ≠ z) with
                      | nil => rw [hf] at hf1_len; simp at hf1_len
                      | cons a t =>
                        cases t with
                        | nil => exact ⟨a, rfl⟩
                        | cons _ _ => rw [hf] at hf1_len; simp at hf1_len
                    have hy_head : (c₁.filter (· ≠ z)).headD z = y := by rw [hy_eq]; rfl
                    have hy_mem : y ∈ c₁ := List.mem_of_mem_filter (by rw [hy_eq]; simp)
                    have hy1 : y ≠ z := by
                      have := (List.mem_filter.mp (by rw [hy_eq]; exact List.mem_cons_self)).2
                      simpa using this
                    have hy2 : y ≠ z.negate := fun e => hc₁_nneg (e ▸ hy_mem)
                    set c₂' := c₂.filter (· ≠ z)
                    set c₃' := c₃.filter (· ≠ z.negate)
                    have hpc₂ : c₂.Perm (z :: c₂') :=
                      clause_perm_cons_filter (hwf c₂ hc₂_mem).1 hz2
                    have hpc₃ : c₃.Perm (z.negate :: c₃') :=
                      clause_perm_cons_filter (hwf c₃ hc₃_mem).1 hz3
                    have hpc₁' : c₁.Perm [z, y] := by rw [hy_eq] at hpc₁; exact hpc₁
                    have hcf : List.Forall₂ List.Perm (c₁ :: c₂ :: c₃ :: rest3)
                        ([z, y] :: (z :: c₂') :: (z.negate :: c₃') :: rest3) :=
                      .cons hpc₁' (.cons hpc₂ (.cons hpc₃ (forall₂_perm_refl rest3)))
                    refine ⟨wellFormedCNF_cleanCNF _, ?_, by omega, ?_, ?_⟩
                    · rw [yesInstance_perm hperm, yesInstance_congr_clauses hcf,
                        yesInstance_cleanCNF_iff, hy_head]
                      exact rRule4_safe hrest_z hrest_zn hy1 hy2 (not_mem_filter_ne c₂ z)
                        (fun hm => hc₂_nneg (List.mem_of_mem_filter hm))
                        (fun hm => hc₃_npos (List.mem_of_mem_filter hm))
                        (not_mem_filter_ne c₃ z.negate) k
                    · have hlen := hperm.length_eq
                      have hc := length_cleanCNF_le
                        (resolvent [(c₁.filter (· ≠ z)).headD z] c₃' ::
                         resolvent [((c₁.filter (· ≠ z)).headD z).negate] (c₂' ++ c₃') :: rest3)
                      simp only [List.length_cons] at hlen hc; omega
                    · intro v hv
                      have hv' := mem_vars_cleanCNF hv
                      rw [hy_head] at hv'
                      rw [vars_perm hperm, CNF.mem_vars]
                      obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv'
                      simp only [List.mem_cons] at hd
                      rcases hd with rfl | rfl | hd
                      · rw [mem_resolvent_iff] at hlb
                        rcases hlb with hlb | hlb
                        · simp only [List.mem_singleton] at hlb
                          exact ⟨c₁, List.mem_cons_self, b, hlb ▸ hy_mem⟩
                        · exact ⟨c₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            List.mem_cons_self), b, List.mem_of_mem_filter hlb⟩
                      · rw [mem_resolvent_iff, List.mem_append] at hlb
                        rcases hlb with hlb | hlb | hlb
                        · simp only [List.mem_singleton] at hlb
                          have hyeq : y.1 = v := by
                            have := congrArg Prod.fst hlb
                            simpa [Std.Sat.Literal.negate] using this.symm
                          exact ⟨c₁, List.mem_cons_self, y.2, hyeq ▸ hy_mem⟩
                        · exact ⟨c₂, List.mem_cons_of_mem _ List.mem_cons_self, b,
                            List.mem_of_mem_filter hlb⟩
                        · exact ⟨c₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            List.mem_cons_self), b, List.mem_of_mem_filter hlb⟩
                      · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ hd)), b, hlb⟩
            | none =>
              simp only [hr4] at h
              -- Branch 7: R-Rule 5
              cases hr5 : findLit F (fun z =>
                  decide (litOcc F z = 2 ∧ litOcc F z.negate = 1) &&
                  let cs := F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))
                  let flat := (cs.map (fun c =>
                    c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten
                  CNF.isTautClause flat) with
              | some z =>
                simp only [hr5] at h
                obtain ⟨_, hpz⟩ := findLit_eq_some hr5
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
                cases he1 : extractClause (fun c => decide (z ∈ c)) F with
                | none => simp [he1] at h
                | some p1 =>
                  rcases p1 with ⟨c₁, rest1⟩
                  simp only [he1] at h
                  cases he2 : extractClause (fun c => decide (z ∈ c)) rest1 with
                  | none => simp [he2] at h
                  | some p2 =>
                    rcases p2 with ⟨c₂, rest2⟩
                    simp only [he2] at h
                    cases he3 : extractClause (fun c => decide (z.negate ∈ c)) rest2 with
                    | none => simp [he3] at h
                    | some p3 =>
                      rcases p3 with ⟨c₃, rest3⟩
                      simp only [he3, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff he1
                      obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff he2
                      obtain ⟨hz3, hp3⟩ := extractClause_eq_some_iff he3
                      simp only [decide_eq_true_eq] at hz1 hz2 hz3
                      have hperm : F.Perm (c₁ :: c₂ :: c₃ :: rest3) :=
                        hp1.trans ((hp2.trans (hp3.cons c₂)).cons c₁)
                      have hc₁_mem : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
                      have hc₂_mem : c₂ ∈ F :=
                        hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
                      have hc₃_mem : c₃ ∈ F := hperm.symm.subset
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      have hc₁_nneg : z.negate ∉ c₁ := not_mem_negate_of_noTaut hnoTaut hc₁_mem hz1
                      have hc₂_nneg : z.negate ∉ c₂ := not_mem_negate_of_noTaut hnoTaut hc₂_mem hz2
                      have hc₃_npos : z ∉ c₃ := by
                        have := not_mem_negate_of_noTaut hnoTaut hc₃_mem hz3
                        rwa [negate_negate] at this
                      have hrest_z : litOcc rest3 z = 0 := by
                        have hlt := litOcc_perm hperm z
                        rw [litOcc_cons, litOcc_cons, litOcc_cons] at hlt
                        simp only [hz1, hz2, hc₃_npos, ↓reduceIte] at hlt; omega
                      have hrest_zn : litOcc rest3 z.negate = 0 := by
                        have hlt := litOcc_perm hperm z.negate
                        rw [litOcc_cons, litOcc_cons, litOcc_cons] at hlt
                        simp only [hc₁_nneg, hc₂_nneg, hz3, ↓reduceIte] at hlt; omega
                      set c₁' := c₁.filter (· ≠ z)
                      set c₂' := c₂.filter (· ≠ z)
                      set c₃' := c₃.filter (· ≠ z.negate)
                      have hflat_sub : ∀ l,
                          l ∈ ((F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))).map
                          (fun c => c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten →
                          l ∈ c₁' ++ c₂' ++ c₃' := by
                        intro l hl
                        simp only [List.mem_flatten, List.mem_map, List.mem_filter,
                          decide_eq_true_eq] at hl
                        obtain ⟨a, ⟨c, ⟨hcF, hcz⟩, ha_eq⟩, hlc⟩ := hl
                        rw [← ha_eq, List.mem_filter] at hlc
                        simp only [decide_eq_true_eq] at hlc
                        obtain ⟨hlc, hne⟩ := hlc
                        have hcm : c ∈ c₁ :: c₂ :: c₃ :: rest3 := hperm.subset hcF
                        simp only [List.mem_cons] at hcm
                        rcases hcm with rfl | rfl | rfl | hr
                        · exact List.mem_append_left _ (List.mem_append_left _
                            (List.mem_filter.mpr ⟨hlc, by simp [hne.1]⟩))
                        · exact List.mem_append_left _ (List.mem_append_right _
                            (List.mem_filter.mpr ⟨hlc, by simp [hne.1]⟩))
                        · exact List.mem_append_right _
                            (List.mem_filter.mpr ⟨hlc, by simp [hne.2]⟩)
                        · rcases hcz with h1 | h2
                          · exact absurd h1 ((litOcc_eq_zero_iff rest3 z).mp hrest_z c hr)
                          · exact absurd h2 ((litOcc_eq_zero_iff rest3 z.negate).mp hrest_zn c hr)
                      have hcomp : CNF.isTautClause (c₁' ++ c₂' ++ c₃') = true := by
                        have ht := hpz.2
                        simp only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq] at ht ⊢
                        obtain ⟨y, hy1, hy2⟩ := ht
                        exact ⟨y, hflat_sub y hy1, hflat_sub y.negate hy2⟩
                      have hpc₁ : c₁.Perm (z :: c₁') :=
                        clause_perm_cons_filter (hwf c₁ hc₁_mem).1 hz1
                      have hpc₂ : c₂.Perm (z :: c₂') :=
                        clause_perm_cons_filter (hwf c₂ hc₂_mem).1 hz2
                      have hpc₃ : c₃.Perm (z.negate :: c₃') :=
                        clause_perm_cons_filter (hwf c₃ hc₃_mem).1 hz3
                      have hcf : List.Forall₂ List.Perm (c₁ :: c₂ :: c₃ :: rest3)
                          ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest3) :=
                        .cons hpc₁ (.cons hpc₂ (.cons hpc₃ (forall₂_perm_refl rest3)))
                      refine ⟨wellFormedCNF_cleanCNF _, ?_, by omega, ?_, ?_⟩
                      · rw [yesInstance_perm hperm, yesInstance_congr_clauses hcf,
                          yesInstance_cleanCNF_iff]
                        exact rRule5_safe hrest_z hrest_zn (not_mem_filter_ne c₁ z)
                          (fun hm => hc₁_nneg (List.mem_of_mem_filter hm)) (not_mem_filter_ne c₂ z)
                          (fun hm => hc₂_nneg (List.mem_of_mem_filter hm))
                          (fun hm => hc₃_npos (List.mem_of_mem_filter hm))
                          (not_mem_filter_ne c₃ z.negate) hcomp k
                      · have hlen := hperm.length_eq
                        have hc := length_cleanCNF_le
                          (resolvent c₁' c₃' :: resolvent c₂' c₃' :: rest3)
                        simp only [List.length_cons] at hlen hc; omega
                      · intro v hv
                        have hv' := mem_vars_cleanCNF hv
                        rw [vars_perm hperm, CNF.mem_vars]
                        obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv'
                        simp only [List.mem_cons] at hd
                        rcases hd with rfl | rfl | hd
                        · rw [mem_resolvent_iff] at hlb
                          rcases hlb with hlb | hlb
                          · exact ⟨c₁, List.mem_cons_self, b, List.mem_of_mem_filter hlb⟩
                          · exact ⟨c₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              List.mem_cons_self), b, List.mem_of_mem_filter hlb⟩
                        · rw [mem_resolvent_iff] at hlb
                          rcases hlb with hlb | hlb
                          · exact ⟨c₂, List.mem_cons_of_mem _ List.mem_cons_self, b,
                              List.mem_of_mem_filter hlb⟩
                          · exact ⟨c₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              List.mem_cons_self), b, List.mem_of_mem_filter hlb⟩
                        · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ hd)), b, hlb⟩
              | none =>
                simp only [hr5] at h
                -- Branch 8: R-Rule 6
                cases hr6 : findLit F (fun z =>
                    decide (0 < litOcc F z ∧ litOcc F z.negate = 1) &&
                    F.any (fun c => decide (z.negate ∈ c) && hasOneNegLit F z c)) with
                | none => rw [hr6] at h; cases h
                | some z =>
                  rw [hr6] at h; dsimp only at h
                  obtain ⟨_, hpz⟩ := findLit_eq_some hr6
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hpz
                  cases he1 : extractClause (fun c => decide (z.negate ∈ c)) F with
                  | none => rw [he1] at h; cases h
                  | some p1 =>
                    rcases p1 with ⟨cz, rest1⟩
                    rw [he1] at h; dsimp only at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    obtain ⟨hcz_neg, hp1⟩ := extractClause_eq_some_iff he1
                    simp only [decide_eq_true_eq] at hcz_neg
                    have hrest1_zn : litOcc rest1 z.negate = 0 := by
                      have := litOcc_rest_of_perm (z := z.negate) hp1
                      simp only [hcz_neg, ↓reduceIte] at this; omega
                    have hcz_mem : cz ∈ F := hp1.symm.subset List.mem_cons_self
                    have hcz_has : hasOneNegLit F z cz = true := by
                      obtain ⟨c₀, hc₀F, hc₀zn, hc₀has⟩ := hpz.2
                      have hc₀m : c₀ ∈ cz :: rest1 := hp1.subset hc₀F
                      simp only [List.mem_cons] at hc₀m
                      rcases hc₀m with rfl | hr
                      · exact hc₀has
                      · exact absurd hc₀zn ((litOcc_eq_zero_iff rest1 z.negate).mp hrest1_zn c₀ hr)
                    simp only [hasOneNegLit, List.any_eq_true, decide_eq_true_eq] at hcz_has
                    obtain ⟨y, hy_cz, hy_nez, hy_nezn, hy_occ⟩ := hcz_has
                    set cz' := cz.filter (· ≠ z.negate)
                    set zClauses := rest1.filter (fun c => decide (z ∈ c))
                    set other := rest1.filter (fun c => !decide (z ∈ c))
                    set resClauses := zClauses.map (fun c => resolvent cz' (c.filter (· ≠ z)))
                    have hperm : F.Perm (zClauses ++ cz :: other) :=
                      hp1.trans (((perm_partition_clauses (fun c => decide (z ∈ c)) rest1).cons
                        cz).trans List.perm_middle.symm)
                    have hcz_npos : z ∉ cz := by
                      have := not_mem_negate_of_noTaut hnoTaut hcz_mem hcz_neg
                      rwa [negate_negate] at this
                    have hy_cz' : y ∈ cz' := List.mem_filter.mpr ⟨hy_cz, by simp [hy_nezn]⟩
                    have hcz'_nd : cz'.Nodup := (hwf cz hcz_mem).1.filter _
                    set C := cz'.filter (· ≠ y)
                    have hpcz' : cz'.Perm (y :: C) := clause_perm_cons_filter hcz'_nd hy_cz'
                    have hpcz : cz.Perm (z.negate :: y :: C) :=
                      (clause_perm_cons_filter (hwf cz hcz_mem).1 hcz_neg).trans (hpcz'.cons _)
                    set cs := zClauses.map (·.filter (· ≠ z))
                    have hcf1 : List.Forall₂ List.Perm (zClauses ++ cz :: other)
                        (cs.map (z :: ·) ++ (z.negate :: y :: C) :: other) := by
                      apply forall₂_append_perm
                      · rw [List.map_map]
                        refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun c hc => ?_)
                        have hcF : c ∈ F := hp1.symm.subset (List.mem_cons_of_mem _
                          (List.mem_of_mem_filter hc))
                        have hzc : z ∈ c := by simpa using (List.mem_filter.mp hc).2
                        exact clause_perm_cons_filter (hwf c hcF).1 hzc
                      · exact .cons hpcz (forall₂_perm_refl other)
                    have hcf2 : List.Forall₂ List.Perm (resClauses ++ other)
                        (cs.map (fun c => resolvent (y :: C) c) ++ other) := by
                      apply forall₂_append_perm
                      · simp only [resClauses, cs, List.map_map]
                        refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
                          (List.forall₂_same.mpr fun c _ => ?_))
                        have hsub : ∀ l, l ∈ resolvent cz' (c.filter (· ≠ z)) ↔
                            l ∈ resolvent (y :: C) (c.filter (· ≠ z)) := fun l => by
                          rw [mem_resolvent_iff, mem_resolvent_iff, hpcz'.mem_iff]
                        exact (List.perm_ext_iff_of_nodup (List.nodup_eraseDups _)
                          (List.nodup_eraseDups _)).mpr hsub
                      · exact forall₂_perm_refl other
                    have hother_z : litOcc other z = 0 := by
                      rw [litOcc_eq_zero_iff]
                      intro c hc
                      have := (List.mem_filter.mp hc).2
                      simpa using this
                    have hother_zn : litOcc other z.negate = 0 := by
                      rw [litOcc_eq_zero_iff]
                      intro c hc
                      exact (litOcc_eq_zero_iff rest1 z.negate).mp hrest1_zn c
                        (List.mem_of_mem_filter hc)
                    have hcs_z : ∀ c ∈ cs, z ∉ c ∧ z.negate ∉ c := by
                      intro c hc
                      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
                      refine ⟨by simp, fun hzn => ?_⟩
                      exact (litOcc_eq_zero_iff rest1 z.negate).mp hrest1_zn c₀
                        (List.mem_of_mem_filter hc₀) (List.mem_of_mem_filter hzn)
                    have hC1 : z ∉ C := fun hm =>
                      hcz_npos (List.mem_of_mem_filter (List.mem_of_mem_filter hm))
                    have hC2 : z.negate ∉ C := fun hm => by
                      have := (List.mem_filter.mp (List.mem_of_mem_filter hm)).2
                      simp at this
                    have hy_neg1 : litOcc (cs.map (z :: ·) ++ (z.negate :: y :: C) :: other)
                        y.negate ≤ 1 := by
                      rw [← litOcc_congr_clauses hcf1, ← litOcc_perm hperm]
                      omega
                    refine ⟨wellFormedCNF_cleanCNF _, ?_, by omega, ?_, ?_⟩
                    · rw [yesInstance_perm hperm, yesInstance_congr_clauses hcf1,
                        yesInstance_cleanCNF_iff, yesInstance_congr_clauses hcf2]
                      exact lemma_lemchen1 hother_z hother_zn hcs_z hC1 hC2 hy_nez hy_nezn
                        hy_neg1 k
                    · have hlen1 := hp1.length_eq
                      have hlen2 := (perm_partition_clauses (fun c => decide (z ∈ c))
                        rest1).length_eq
                      have hc : (cleanCNF (resClauses ++ other)).length ≤
                          (resClauses ++ other).length := length_cleanCNF_le _
                      simp only [List.length_cons, List.length_append, resClauses,
                        List.length_map, zClauses, other] at hlen1 hlen2 hc
                      exact hc.trans (by omega)
                    · intro v hv
                      have hv' := mem_vars_cleanCNF hv
                      rw [vars_perm hperm, CNF.mem_vars]
                      obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.mp hv'
                      simp only [List.mem_append, resClauses, List.mem_map] at hd
                      rcases hd with ⟨c₀, hc₀, rfl⟩ | hd
                      · rw [mem_resolvent_iff] at hlb
                        rcases hlb with hlb | hlb
                        · exact ⟨cz, List.mem_append_right _ List.mem_cons_self, b,
                            List.mem_of_mem_filter hlb⟩
                        · exact ⟨c₀, List.mem_append_left _ hc₀, b, List.mem_of_mem_filter hlb⟩
                      · exact ⟨d, List.mem_append_right _ (List.mem_cons_of_mem _ hd), b, hlb⟩

/-- If `reduceR1to6Step F k = none` on a well-formed formula `F` with `0 < k`, then `F` is
`IsR1to6Irreducible` and every clause of `F` has length `< k`. -/
theorem reduceR1to6Step_none_spec {F : CNF ℕ} {k : ℕ} (hwf : WellFormedCNF F) (hk : 0 < k)
    (h : reduceR1to6Step F k = none) :
    IsR1to6Irreducible F ∧ ∀ c ∈ F, c.length < k := by
  unfold reduceR1to6Step at h
  simp only [hk, ↓reduceIte] at h
  have hnoTaut : ∀ c ∈ F, CNF.isTautClause c = false := by
    cases ht : extractClause CNF.isTautClause F with
    | some p => simp [ht] at h
    | none => exact extractClause_eq_none_iff.mp ht
  have ht_none : extractClause CNF.isTautClause F = none := extractClause_eq_none_iff.mpr hnoTaut
  simp only [ht_none] at h
  have hsmall : ∀ c ∈ F, c.length < k := by
    cases hb : extractClause (fun c => decide (k ≤ c.length)) F with
    | some p => simp [hb] at h
    | none =>
      intro c hc
      have := (extractClause_eq_none_iff.mp hb) c hc
      simpa using this
  have hb_none : extractClause (fun c => decide (k ≤ c.length)) F = none :=
    extractClause_eq_none_iff.mpr fun c hc => by simp [Nat.not_le.mpr (hsmall c hc)]
  simp only [hb_none] at h
  have hnoComp : ∀ z : Literal ℕ, [z] ∈ F → [z.negate] ∉ F := by
    cases hcu : findLit F (fun z => decide ([z] ∈ F ∧ [z.negate] ∈ F)) with
    | some z =>
      obtain ⟨_, hpz⟩ := findLit_eq_some hcu
      simp only [decide_eq_true_eq] at hpz
      cases he1 : extractClause (fun c => decide (c = [z])) F with
      | none => exact absurd he1 (extractClause_ne_none_of_exists ⟨[z], hpz.1, by simp⟩)
      | some p1 =>
        rcases p1 with ⟨c₁, rest1⟩
        obtain ⟨hc₁, hp1⟩ := extractClause_eq_some_iff he1
        simp only [decide_eq_true_eq] at hc₁
        have hzn_mem : [z.negate] ∈ rest1 := by
          have hm : [z.negate] ∈ c₁ :: rest1 := hp1.subset hpz.2
          simp only [List.mem_cons, hc₁, List.cons.injEq, and_true] at hm
          exact hm.resolve_left (ne_negate_self z).symm
        cases he2 : extractClause (fun c => decide (c = [z.negate])) rest1 with
        | none => exact absurd he2 (extractClause_ne_none_of_exists ⟨[z.negate], hzn_mem, by simp⟩)
        | some p2 =>
          rcases p2 with ⟨c₂, rest2⟩
          rw [hcu] at h; dsimp only at h
          rw [he1] at h; dsimp only at h
          rw [he2] at h; cases h
    | none =>
      intro z hz hzn
      have hz_occ : 0 < litOcc F z := (litOcc_pos_iff F z).mpr ⟨[z], hz, List.mem_cons_self⟩
      have hf := findLit_eq_none hcu z hz_occ
      simp [hz, hzn] at hf
  have hcu_none : findLit F (fun z => decide ([z] ∈ F ∧ [z.negate] ∈ F)) = none := by
    unfold findLit
    rw [List.find?_eq_none]
    intro z _
    simp only [decide_eq_true_eq, not_and]
    exact hnoComp z
  simp only [hcu_none] at h
  have hnoR2 : ∀ z : Literal ℕ, 0 < litOcc F z → unitOcc F z < litOcc F z.negate := by
    cases hr2 : findLit F (fun z => decide (0 < litOcc F z ∧ litOcc F z.negate ≤ unitOcc F z)) with
    | some z =>
      rw [hr2] at h
      cases h
    | none =>
      intro z hz
      have hf := findLit_eq_none hr2 z hz
      simp only [decide_eq_false_iff_not, not_and, not_le] at hf
      exact hf hz
  have hr2_none : findLit F (fun z => decide (0 < litOcc F z ∧ litOcc F z.negate ≤ unitOcc F z)) =
      none := by
    unfold findLit
    rw [List.find?_eq_none]
    intro z _
    simp only [decide_eq_true_eq, not_and, not_le]
    exact hnoR2 z
  simp only [hr2_none] at h
  have hnoR3 : ∀ z : Literal ℕ, ¬ IsIJLiteral F z 1 1 := by
    cases hr3 : findLit F (fun z => decide (litOcc F z = 1 ∧ litOcc F z.negate = 1)) with
    | some z =>
      obtain ⟨_, hpz⟩ := findLit_eq_some hr3
      simp only [decide_eq_true_eq] at hpz
      obtain ⟨c₁, rest1, c₂, rest2, he1, he2⟩ := extract_two_clauses hnoTaut hpz.1 hpz.2
      rw [hr3] at h; dsimp only at h
      rw [he1] at h; dsimp only at h
      rw [he2] at h; cases h
    | none =>
      intro z ⟨h1, h2⟩
      have hf := findLit_eq_none hr3 z (by omega)
      simp [h1, h2] at hf
  have hr3_none : findLit F (fun z => decide (litOcc F z = 1 ∧ litOcc F z.negate = 1)) = none := by
    unfold findLit
    rw [List.find?_eq_none]
    intro z _
    simp only [decide_eq_true_eq]
    exact hnoR3 z
  simp only [hr3_none] at h
  have hnoR4 : ∀ z : Literal ℕ, IsIJLiteral F z 2 1 → ∀ c ∈ F, z ∈ c → 3 ≤ c.length := by
    cases hr4 : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 1 ∧
        F.any (fun c => decide (z ∈ c ∧ c.length = 2)))) with
    | some z =>
      obtain ⟨_, hpz⟩ := findLit_eq_some hr4
      simp only [decide_eq_true_eq, List.any_eq_true] at hpz
      obtain ⟨c₁, rest1, c₂, rest2, c₃, rest3, he1, he2, he3⟩ := extract_three_clauses
        (p₁ := fun c => decide (z ∈ c ∧ c.length = 2)) hnoTaut hpz.1 hpz.2.1
        (fun c hc => (decide_eq_true_eq.mp hc).1)
        (by obtain ⟨c, hcF, hc⟩ := hpz.2.2; exact ⟨c, hcF, decide_eq_true hc⟩)
      rw [hr4] at h; dsimp only at h
      rw [he1] at h; dsimp only at h
      rw [he2] at h; dsimp only at h
      rw [he3] at h; cases h
    | none =>
      intro z ⟨h1, h2⟩ c hcF hzc
      have hne0 : c.length ≠ 0 :=
        fun he => (hwf c hcF).2 (List.eq_nil_of_length_eq_zero he)
      have hne1 : c.length ≠ 1 := by
        intro he
        have hc_eq : c = [z] := by
          cases c with
          | nil => simp at he
          | cons a t =>
            cases t with
            | nil =>
              simp only [List.mem_singleton] at hzc
              rw [hzc]
            | cons _ _ => simp at he
        have hu : 1 ≤ unitOcc F z := by
          have : 0 < unitOcc F z := by
            simp only [unitOcc_eq_countP, List.countP_pos_iff, decide_eq_true_eq]
            exact ⟨c, hcF, hc_eq⟩
          omega
        have := hnoR2 z (by omega)
        omega
      have hne2 : c.length ≠ 2 := by
        intro he
        have hf := findLit_eq_none hr4 z (by omega)
        simp only [decide_eq_false_iff_not, not_and] at hf
        apply hf h1 h2
        rw [List.any_eq_true]
        exact ⟨c, hcF, decide_eq_true ⟨hzc, he⟩⟩
      omega
  have hr4_none : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 1 ∧
      F.any (fun c => decide (z ∈ c ∧ c.length = 2)))) = none := by
    unfold findLit
    rw [List.find?_eq_none]
    intro z _
    simp only [decide_eq_true_eq, not_and, List.any_eq_true, not_exists]
    intro h1 h2 c hcF hzc hlen
    have := hnoR4 z ⟨h1, h2⟩ c hcF hzc
    omega
  rw [hr4_none] at h; dsimp only at h
  have hnoR5 : ∀ z : Literal ℕ, IsIJLiteral F z 2 1 →
      ∀ c₁ ∈ F, ∀ c₂ ∈ F, (z ∈ c₁ ∨ z.negate ∈ c₁) → (z ∈ c₂ ∨ z.negate ∈ c₂) →
        ∀ y ∈ c₁, y ≠ z → y ≠ z.negate → y.negate ∉ c₂ := by
    cases hr5 : findLit F (fun z =>
        decide (litOcc F z = 2 ∧ litOcc F z.negate = 1) &&
        let cs := F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))
        let flat := (cs.map (fun c =>
          c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten
        CNF.isTautClause flat) with
    | some z =>
      obtain ⟨_, hpz⟩ := findLit_eq_some hr5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
      obtain ⟨c₁, rest1, c₂, rest2, c₃, rest3, he1, he2, he3⟩ := extract_three_clauses hnoTaut
        hpz.1.1 hpz.1.2 (fun _ hc => decide_eq_true_eq.mp hc)
        (by obtain ⟨c, hcF, hzc⟩ := (litOcc_pos_iff F z).mp (by omega)
            exact ⟨c, hcF, decide_eq_true hzc⟩)
      rw [hr5] at h; dsimp only at h
      rw [he1] at h; dsimp only at h
      rw [he2] at h; dsimp only at h
      rw [he3] at h; cases h
    | none =>
      intro z ⟨h1, h2⟩ c₁ hc₁ c₂ hc₂ hz₁ hz₂ y hy₁ hyz hyzn hy₂
      have hf := findLit_eq_none hr5 z (by omega)
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
      have hnt_flat : CNF.isTautClause
          (((F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))).map
            (fun c => c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten) = false :=
        hf.resolve_left (fun h => h ⟨h1, h2⟩)
      have hy_flat : y ∈ ((F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))).map
          (fun c => c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten := by
        rw [List.mem_flatten]
        refine ⟨c₁.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)), ?_,
          List.mem_filter.mpr ⟨hy₁, decide_eq_true ⟨hyz, hyzn⟩⟩⟩
        exact List.mem_map.mpr ⟨c₁, List.mem_filter.mpr ⟨hc₁, decide_eq_true hz₁⟩, rfl⟩
      have hyn_flat : y.negate ∈ ((F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))).map
          (fun c => c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten := by
        rw [List.mem_flatten]
        refine ⟨c₂.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)), ?_,
          List.mem_filter.mpr ⟨hy₂, decide_eq_true ⟨?_, ?_⟩⟩⟩
        · exact List.mem_map.mpr ⟨c₂, List.mem_filter.mpr ⟨hc₂, decide_eq_true hz₂⟩, rfl⟩
        · intro e; apply hyzn; rw [← negate_negate y, e]
        · intro e; apply hyz; rw [← negate_negate y, e, negate_negate]
      have ht : CNF.isTautClause (((F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))).map
          (fun c => c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten) = true := by
        simp only [CNF.isTautClause, List.any_eq_true, decide_eq_true_eq]
        exact ⟨y, hy_flat, hyn_flat⟩
      rw [hnt_flat] at ht
      cases ht
  have hr5_none : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 1) &&
      let cs := F.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))
      let flat := (cs.map (fun c =>
        c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten
      CNF.isTautClause flat) = none := by
    unfold findLit
    rw [List.find?_eq_none]
    intro z _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hij
    rw [CNF.isTautClause, Bool.not_eq_true, List.any_eq_false]
    intro y hy
    simp only [decide_eq_true_eq]
    intro hyn
    simp only [List.mem_flatten, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy hyn
    obtain ⟨a₁, ⟨c₁, ⟨hc₁, hz₁⟩, ha₁⟩, hy₁⟩ := hy
    obtain ⟨a₂, ⟨c₂, ⟨hc₂, hz₂⟩, ha₂⟩, hy₂⟩ := hyn
    rw [← ha₁, List.mem_filter] at hy₁
    rw [← ha₂, List.mem_filter] at hy₂
    simp only [decide_eq_true_eq] at hy₁ hy₂
    exact hnoR5 z hij c₁ hc₁ c₂ hc₂ hz₁ hz₂ y hy₁.1 hy₁.2.1 hy₁.2.2 hy₂.1
  simp only [hr5_none] at h
  have hnoR6 : ∀ z : Literal ℕ, 0 < litOcc F z → litOcc F z.negate = 1 →
      ∀ c ∈ F, z.negate ∈ c → ∀ y ∈ c, y ≠ z.negate → 2 ≤ litOcc F y.negate := by
    cases hr6 : findLit F (fun z =>
        decide (0 < litOcc F z ∧ litOcc F z.negate = 1) &&
        F.any (fun c => decide (z.negate ∈ c) && hasOneNegLit F z c)) with
    | some z =>
      obtain ⟨_, hpz⟩ := findLit_eq_some hr6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
      have hex : ∃ c ∈ F, decide (z.negate ∈ c) = true := by
        obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff F z.negate).mp (by omega)
        exact ⟨c, hc, decide_eq_true hzc⟩
      cases he1 : extractClause (fun c => decide (z.negate ∈ c)) F with
      | none => exact absurd he1 (extractClause_ne_none_of_exists hex)
      | some p1 =>
        rcases p1 with ⟨cz, rest1⟩
        rw [hr6] at h; dsimp only at h
        rw [he1] at h; cases h
    | none =>
      intro z hz hzn c hcF hzc y hyc hy_nezn
      have hy_nez : y ≠ z := fun e => by
        have := not_mem_negate_of_noTaut hnoTaut hcF hzc
        rw [negate_negate] at this
        exact this (e ▸ hyc)
      have hy_pos : 0 < litOcc F y.negate := by
        have hy_occ : 0 < litOcc F y := (litOcc_pos_iff F y).mpr ⟨c, hcF, hyc⟩
        exact lt_of_le_of_lt (Nat.zero_le _) (hnoR2 y hy_occ)
      have hne1 : litOcc F y.negate ≠ 1 := by
        intro he1
        have hf := findLit_eq_none hr6 z hz
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hf
        have hfalse := hf.resolve_left (fun h => h ⟨hz, hzn⟩) c hcF
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hfalse
        have hhas : hasOneNegLit F z c = true := by
          simp only [hasOneNegLit, List.any_eq_true, decide_eq_true_eq]
          exact ⟨y, hyc, hy_nez, hy_nezn, he1⟩
        exact hfalse hzc hhas
      omega
  exact ⟨⟨hwf, hnoTaut, hnoComp, hnoR2, hnoR3, hnoR4, hnoR5, hnoR6⟩, hsmall⟩


theorem hasOneNegLit_eq_any (F : CNF ℕ) (z : Literal ℕ) (c : Clause ℕ) :
    hasOneNegLit F z c = c.any fun y => decide (y ≠ z ∧ y ≠ z.negate ∧ litOcc F y.negate = 1) :=
  rfl

theorem findLit_eq_find (F : CNF ℕ) (p : Literal ℕ → Bool) :
    findLit F p = (formulaLits F).find? p := rfl

end Papers.arxiv_1503_02920
