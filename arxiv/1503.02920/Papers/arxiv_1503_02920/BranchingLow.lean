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

public import Papers.arxiv_1503_02920.ReductionExec
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Branching Combinators, B-Rule 1, and B-Rule 2 (3-Variables)

This module provides shared branching combinators (single-step post-reduction, literal branching,
child-size/variable bounds) and formalizes Section 4's first two branching rules of Jianer Chen
and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
(`arXiv:1503.02920`):

* **B-Rule 1** (Lemma `br1`): branching on a `6⁺`-variable or a `(3, 2)`-literal is not inferior
  to the `(3, 2)`-branching.
* **B-Rule 2** (Lemma `br2`, Bliznets–Golovnev 2012): a complete, self-contained proof (under
  standard Lean axioms) that any `R1–R6` irreducible formula without B-Rule 1 containing a
  3-variable admits a sound executable branching not inferior to the `(6, 1)`-branching (and
  satisfying `charSum v (ρ(3, 2)) ≤ charSum [6, 1] (ρ(3, 2))`, as needed in B-Rule 13).

## Main definitions

* `Papers.arxiv_1503_02920.reduceOnce`, `branchOnLit`, `ChildrenBounded`: core branching helpers.
* `Papers.arxiv_1503_02920.NoBRule1`, `bRule1Step`: predicate and executable step for B-Rule 1.
* `Papers.arxiv_1503_02920.NoBRule2`, `branch_iOne_nonUnit_sound`, `twoOne_res_branch_sound`,
  `bRule2_singleton_elim_safe`, `bRule2_three_twoTwo_branch`: soundness lemmas for B-Rule 2.

## Main results

* `Papers.arxiv_1503_02920.lemma_br1_deg6`, `lemma_br1_three_two`, `bRule1Step_sound`,
  `bRule1Step_none_spec`: B-Rule 1 (Lemma `br1`).
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.BranchingVector

private theorem ne_negate_lit (l : Literal ℕ) : l ≠ l.negate := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]

private theorem negate_ne_lit (l : Literal ℕ) : l.negate ≠ l :=
  (ne_negate_lit l).symm

/-! ### Shared branching combinators and size/variable bounds -/

/-- Uniform size and variable invariant preserved by all branching steps. -/
@[expose] def ChildrenBounded (F : CNF ℕ) (bs : List (CNF ℕ × ℕ)) : Prop :=
  ∀ b ∈ bs, WellFormedCNF b.1 ∧ b.1.length ≤ F.length ∧ ∀ v ∈ b.1.vars, v ∈ F.vars

/-- Apply one step of `reduceR1to6Step` if applicable, else leave `(F, k)` unchanged. -/
@[expose] def reduceOnce (F : CNF ℕ) (k : ℕ) : CNF ℕ × ℕ :=
  match reduceR1to6Step F k with
  | some p => p
  | none => (F, k)

theorem reduceOnce_sound {F : CNF ℕ} {k : ℕ} (hwf : WellFormedCNF F) :
    WellFormedCNF (reduceOnce F k).1 ∧
    (YesInstance F k ↔ YesInstance (reduceOnce F k).1 (reduceOnce F k).2) ∧
    (reduceOnce F k).2 ≤ k ∧
    (reduceOnce F k).1.length ≤ F.length ∧
    (∀ v ∈ (reduceOnce F k).1.vars, v ∈ F.vars) := by
  unfold reduceOnce
  cases h : reduceR1to6Step F k with
  | none => exact ⟨hwf, Iff.rfl, le_rfl, le_rfl, fun _ hv => hv⟩
  | some p =>
    rcases p with ⟨F', k'⟩
    obtain ⟨hwf', hiff, hlt, hlen, hsub⟩ := reduceR1to6Step_sound hwf h
    exact ⟨hwf', hiff, hlt.le, hlen, hsub⟩

/-- Whenever `F` is well-formed and not `IsR1to6Irreducible`, `reduceOnce F k` drops `k` by at
least `1` (in truncated subtraction, `(reduceOnce F k).2 ≤ k - 1`). -/
theorem reduceOnce_drop_of_not_irred {F : CNF ℕ} {k : ℕ} (hwf : WellFormedCNF F)
    (hn : ¬ IsR1to6Irreducible F) : (reduceOnce F k).2 ≤ k - 1 := by
  by_cases hk : 0 < k
  · unfold reduceOnce
    cases h : reduceR1to6Step F k with
    | none => exact absurd (reduceR1to6Step_none_spec hwf hk h).1 hn
    | some p =>
      rcases p with ⟨F', k'⟩
      have hlt := (reduceR1to6Step_sound hwf h).2.2.1
      dsimp only
      omega
  · have hk0 : k = 0 := by omega
    subst hk0
    have hle := (reduceOnce_sound (k := 0) hwf).2.2.1
    omega

/-- Branch on a single literal `z` (`z = 1` vs `z = 0`). -/
@[expose] def branchOnLit (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : List (CNF ℕ × ℕ) :=
  [(assignLit F z, k - litOcc F z), (assignLit F z.negate, k - litOcc F z.negate)]

theorem mem_vars_assignLit_subset {F : CNF ℕ} {z : Literal ℕ} {v : ℕ}
    (hv : v ∈ (assignLit F z).vars) : v ∈ F.vars := by
  rw [CNF.mem_vars] at hv ⊢
  obtain ⟨c, hc, b, hlb⟩ := hv
  obtain ⟨_, c₀, hc₀, _, rfl⟩ := mem_assignLit_iff.mp hc
  exact ⟨c₀, hc₀, b, List.mem_of_mem_filter hlb⟩

theorem mem_vars_assignLits_subset {F : CNF ℕ} {ls : List (Literal ℕ)} {v : ℕ}
    (hv : v ∈ (assignLits F ls).vars) : v ∈ F.vars := by
  induction ls generalizing F with
  | nil => exact hv
  | cons z ls ih => exact mem_vars_assignLit_subset (ih hv)

theorem length_assignLits_le (F : CNF ℕ) (ls : List (Literal ℕ)) :
    (assignLits F ls).length ≤ F.length := by
  induction ls generalizing F with
  | nil => exact le_rfl
  | cons z ls ih =>
    exact (ih (assignLit F z)).trans (Nat.le_of_add_right_le (length_assignLit_le F z))

theorem yesInstance_branchOnLit_iff (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) :
    YesInstance F k ↔
      ∃ b ∈ branchOnLit F k z, YesInstance b.1 b.2 := by
  simp only [branchOnLit, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, yesInstance_assignLit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    cases hz : Literal.eval σ z
    · right
      exact ⟨σ, by rw [Literal.eval_negate, hz]; rfl, hσ⟩
    · left
      exact ⟨σ, hz, hσ⟩
  · rintro (⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩) <;> exact ⟨σ, hσ⟩

theorem childrenBounded_branchOnLit {F : CNF ℕ} (hwf : WellFormedCNF F) (k : ℕ) (z : Literal ℕ) :
    ChildrenBounded F (branchOnLit F k z) := by
  intro b hb
  simp only [branchOnLit, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨wellFormedCNF_assignLit hwf z,
      Nat.le_of_add_right_le (length_assignLit_le F z), fun _ hv => mem_vars_assignLit_subset hv⟩
  · exact ⟨wellFormedCNF_assignLit hwf z.negate,
      Nat.le_of_add_right_le (length_assignLit_le F z.negate),
      fun _ hv => mem_vars_assignLit_subset hv⟩

theorem validBranching_branchOnLit {F : CNF ℕ} {z : Literal ℕ}
    (h1 : 0 < litOcc F z) (h2 : 0 < litOcc F z.negate) (k : ℕ) :
    ValidBranching F k (branchOnLit F k z) [litOcc F z, litOcc F z.negate] := by
  refine ⟨⟨by simp, fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption⟩,
    yesInstance_branchOnLit_iff F k z, ?_⟩
  exact .cons le_rfl (.cons le_rfl .nil)

theorem branchingRoot_perm_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    branchingRoot [a, b] = branchingRoot [b, a] := by
  have h1 : ValidBranchVec [a, b] :=
    ⟨by simp, fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption⟩
  have h2 : ValidBranchVec [b, a] :=
    ⟨by simp, fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption⟩
  have hcs : ∀ r : ℝ, 0 < r → charSum [a, b] r = charSum [b, a] r := fun r hr => by
    rw [charSum_eq_sum_inv_pow [a, b] hr.le, charSum_eq_sum_inv_pow [b, a] hr.le]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have hpos1 : 0 < branchingRoot [a, b] := lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [a, b])
  have hpos2 : 0 < branchingRoot [b, a] := lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [b, a])
  apply le_antisymm
  · rw [branchingRoot_le_iff h1 hpos2, hcs _ hpos2, charSum_branchingRoot h2]
  · rw [branchingRoot_le_iff h2 hpos1, ← hcs _ hpos1, charSum_branchingRoot h1]

/-! ### B-Rule 1 (Lemma `br1`): `6⁺`-variables and `(3, 2)`-literals -/

/-- No B-Rule 1 applies to `F`: every variable has degree `≤ 5` and no literal is `(3, 2)`. -/
@[expose] def NoBRule1 (F : CNF ℕ) : Prop :=
  (∀ x : ℕ, varDeg F x ≤ 5) ∧ (∀ z : Literal ℕ, ¬ IsIJLiteral F z 3 2)

/-- **Lemma `br1` (B-Rule 1)**: if an `R1–R6` irreducible formula `F` contains a `6⁺`-variable `x`
or a `(3, 2)`-literal `z`, then branching on it is not inferior to the `(3, 2)`-branching. -/
theorem lemma_br1_deg6 {F : CNF ℕ} (hF : IsR1to6Irreducible F) {x : ℕ}
    (hx : IsDegGeVar F x 6) (k : ℕ) :
    let z : Literal ℕ := (x, true)
    ValidBranching F k (branchOnLit F k z) [litOcc F z, litOcc F z.negate] ∧
      NotInferior [litOcc F z, litOcc F z.negate] [3, 2] := by
  set z : Literal ℕ := (x, true)
  have hdeg : litOcc F z + litOcc F z.negate ≥ 6 := by
    rw [← varDeg_eq_litOcc_add_negate]; exact hx
  have hpos1 : 0 < litOcc F z := by
    by_contra h0
    have hz0 : litOcc F z = 0 := by omega
    have hneg_pos : 0 < litOcc F z.negate := by omega
    have := hF.no_pure hneg_pos
    rw [negate_negate] at this
    omega
  have hpos2 : 0 < litOcc F z.negate := hF.no_pure hpos1
  refine ⟨validBranching_branchOnLit hpos1 hpos2 k, ?_⟩
  rw [notInferior_iff]
  have h51 : branchingRoot [5, 1] = branchingRoot [3, 2] := branchingRoot_five_one
  set d₁ := litOcc F z
  set d₂ := litOcc F z.negate
  have hv_sum : ValidBranchVec [d₁ + d₂ - 1, 1] :=
    ⟨by simp, fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega⟩
  have h5 : branchingRoot [d₁ + d₂ - 1, 1] ≤ branchingRoot [5, 1] :=
    branchingRoot_le_of_forall₂ validBranchVec_five_one hv_sum
      (.cons (by omega) (.cons le_rfl .nil))
  have hle_sum : branchingRoot [d₁, d₂] ≤ branchingRoot [d₁ + d₂ - 1, 1] := by
    by_cases hmax : max d₁ d₂ < max (d₁ + d₂ - 1) 1
    · exact (branchingRoot_lt_of_unbalanced (by omega) (by omega) hpos1 hpos2
        (by omega) hmax).le
    · have hor : (d₁ = d₁ + d₂ - 1 ∧ d₂ = 1) ∨ (d₂ = d₁ + d₂ - 1 ∧ d₁ = 1) := by omega
      rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
      · have heq : [d₁, d₂] = [d₁ + d₂ - 1, 1] := by simp [h2]
        rw [heq]
      · rw [branchingRoot_perm_two d₁ d₂ hpos1 hpos2]
        have heq : [d₂, d₁] = [d₁ + d₂ - 1, 1] := by simp [h2]
        rw [heq]
  linarith

/-- **Lemma `br1` (B-Rule 1, `(3, 2)`-literal case)**: branching on a `(3, 2)`-literal gives the
`(3, 2)`-branching. -/
theorem lemma_br1_three_two {F : CNF ℕ} {z : Literal ℕ} (hz : IsIJLiteral F z 3 2) (k : ℕ) :
    ValidBranching F k (branchOnLit F k z) [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  have hv := validBranching_branchOnLit (F := F) (z := z) (by rw [hz.1]; omega)
    (by rw [hz.2]; omega) k
  rw [hz.1, hz.2] at hv
  exact ⟨hv, le_rfl⟩

/-- Executable B-Rule 1 step. -/
@[expose] def bRule1Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z => decide (6 ≤ varDeg F z.1 ∨ (litOcc F z = 3 ∧ litOcc F z.negate = 2)))
  with
  | some z => some (branchOnLit F k z)
  | none => none

theorem bRule1Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)} (hF : IsR1to6Irreducible F)
    (h : bRule1Step F k = some bs) :
    ChildrenBounded F bs ∧
    ∃ vec, ValidBranching F k bs vec ∧ NotInferior vec [3, 2] := by
  unfold bRule1Step at h
  cases hf : findLit F (fun z => decide (6 ≤ varDeg F z.1 ∨
      (litOcc F z = 3 ∧ litOcc F z.negate = 2))) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    refine ⟨childrenBounded_branchOnLit hF.wf k z, ?_⟩
    rcases hpz with h6 | h32
    · have hpos1 : 0 < litOcc F z := by
        by_contra h0
        have hz0 : litOcc F z = 0 := by omega
        have hdeg : litOcc F z + litOcc F z.negate ≥ 6 := by
          rw [← varDeg_eq_litOcc_add_negate]; exact h6
        have := hF.no_pure (z := z.negate) (by omega)
        rw [negate_negate] at this; omega
      have hpos2 : 0 < litOcc F z.negate := hF.no_pure hpos1
      have hlem := lemma_br1_deg6 hF h6 k
      rcases z with ⟨x, b⟩
      cases b
      · refine ⟨[litOcc F (x, false), litOcc F (x, true)],
          validBranching_branchOnLit hpos1 hpos2 k, ?_⟩
        rw [notInferior_iff]
        have hpos2' : 0 < litOcc F (x, true) := hpos2
        rw [branchingRoot_perm_two (litOcc F (x, false)) (litOcc F (x, true)) hpos1 hpos2']
        exact hlem.2
      · exact ⟨[litOcc F (x, true), litOcc F (x, false)], hlem.1, hlem.2⟩
    · exact ⟨[3, 2], (lemma_br1_three_two h32 k).1, le_rfl⟩

theorem bRule1Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule1Step F k = none) : NoBRule1 F := by
  unfold bRule1Step at h
  cases hf : findLit F (fun z => decide (6 ≤ varDeg F z.1 ∨
      (litOcc F z = 3 ∧ litOcc F z.negate = 2))) with
  | some z => rw [hf] at h; cases h
  | none =>
    constructor
    · intro x
      by_contra hlt
      have h6 : 6 ≤ varDeg F x := by omega
      have hpos : 0 < litOcc F (x, true) ∨ 0 < litOcc F (x, false) := by
        rw [varDeg_eq_add] at h6; omega
      rcases hpos with h1 | h2
      · have hbad := findLit_eq_none hf (x, true) h1
        simp [h6] at hbad
      · have hbad := findLit_eq_none hf (x, false) h2
        simp [h6] at hbad
    · intro z ⟨h3, h2⟩
      have hbad := findLit_eq_none hf z (by omega)
      simp [h3, h2] at hbad

/-- After R-Rules 1–6 and B-Rule 1, every occurring literal has occurrence counts in
`{(2,1), (1,2), (3,1), (1,3), (4,1), (1,4), (2,2)}`. -/
theorem lit_cases_of_noBRule1 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F)
    {z : Literal ℕ} (hz : 0 < litOcc F z) :
    IsIJLiteral F z 2 1 ∨ IsIJLiteral F z 1 2 ∨ IsIJLiteral F z 3 1 ∨ IsIJLiteral F z 1 3 ∨
      IsIJLiteral F z 4 1 ∨ IsIJLiteral F z 1 4 ∨ IsIJLiteral F z 2 2 := by
  have hneg : 0 < litOcc F z.negate := hF.no_pure hz
  have hdeg_ge : 3 ≤ litOcc F z + litOcc F z.negate := by
    rw [← varDeg_eq_litOcc_add_negate]
    exact hF.deg_ge_three (by rw [varDeg_eq_litOcc_add_negate]; omega)
  have hdeg_le : litOcc F z + litOcc F z.negate ≤ 5 := by
    rw [← varDeg_eq_litOcc_add_negate]
    exact hb1.1 z.1
  have hne32 : ¬ (litOcc F z = 3 ∧ litOcc F z.negate = 2) := hb1.2 z
  have hne23 : ¬ (litOcc F z = 2 ∧ litOcc F z.negate = 3) := fun ⟨h1, h2⟩ =>
    hb1.2 z.negate ⟨h2, by rw [negate_negate]; exact h1⟩
  simp only [isIJLiteral_iff]
  omega

/-! ### B-Rule 2 (Lemma `br2`, Bliznets–Golovnev 2012): self-contained 3-variable branching -/

/-- No B-Rule 2 applies to `F`: there is no 3-variable. -/
@[expose] def NoBRule2 (F : CNF ℕ) : Prop :=
  ∀ x : ℕ, varDeg F x ≠ 3

private theorem exists_twoOne_of_deg3 {F : CNF ℕ} (hF : IsR1to6Irreducible F) {x : ℕ}
    (hx : varDeg F x = 3) : ∃ z : Literal ℕ, z.1 = x ∧ IsIJLiteral F z 2 1 := by
  have hpos : 0 < litOcc F (x, true) ∨ 0 < litOcc F (x, false) := by rw [varDeg_eq_add] at hx; omega
  have h1 : 0 < litOcc F (x, true) := hpos.elim id fun h => hF.no_pure h
  have h2 : 0 < litOcc F (x, false) := hF.no_pure h1
  rw [varDeg_eq_add] at hx
  by_cases h : litOcc F (x, true) = 2
  · exact ⟨(x, true), rfl, h, by change litOcc F (x, false) = 1; omega⟩
  · exact ⟨(x, false), rfl, by omega, by change litOcc F (x, true) = 1; omega⟩

/-- Helper: B-Rule 3 branching on an `(i, 1)`-literal `y` whose unique negated clause `cNeg` is not
a unit clause. Used both inside B-Rule 2 (where `z` is reduced in branch 1) and in B-Rule 3. -/
theorem branch_iOne_nonUnit_sound {F : CNF ℕ} (hF : IsR1to6Irreducible F) {y : Literal ℕ}
    {cNeg : Clause ℕ} (hy_neg : litOcc F y.negate = 1) (hcNeg : cNeg ∈ F)
    (hy_in : y.negate ∈ cNeg) (k : ℕ) :
    let lits := y.negate :: (cNeg.filter (· ≠ y.negate)).map Std.Sat.Literal.negate
    ConsistentLits lits ∧
    (YesInstance F k ↔
      YesInstance (assignLit F y) (k - litOcc F y) ∨
      YesInstance (assignLits F lits) (k - satByLits F lits)) := by
  set others := cNeg.filter (· ≠ y.negate)
  set lits := y.negate :: others.map Std.Sat.Literal.negate
  have hcons : ConsistentLits lits := by
    intro l hl hln
    simp only [lits, List.mem_cons, List.mem_map] at hl hln
    rcases hl with rfl | ⟨w₁, hw₁, rfl⟩
    · rcases hln with h | ⟨w₂, hw₂, hw₂eq⟩
      · exact negate_ne_lit y.negate h
      · have hw₂_eq : w₂ = y.negate := by
          have := congrArg Std.Sat.Literal.negate hw₂eq
          simpa [negate_negate] using this
        have hw₂_ne : w₂ ≠ y.negate := by simpa using (List.mem_filter.mp hw₂).2
        exact hw₂_ne hw₂_eq
    · rcases hln with h | ⟨w₂, hw₂, hw₂eq⟩
      · rw [negate_negate] at h
        have hw₁_ne : w₁ ≠ y.negate := by simpa using (List.mem_filter.mp hw₁).2
        exact hw₁_ne h
      · rw [negate_negate] at hw₂eq
        exact hF.no_taut_pair hcNeg (List.mem_of_mem_filter hw₂)
          (hw₂eq ▸ List.mem_of_mem_filter hw₁)
  refine ⟨hcons, ?_⟩
  rw [yesInstance_assignLit_iff, yesInstance_assignLits_iff F hcons]
  constructor
  · rintro ⟨σ, hσ⟩
    by_cases hy : Literal.eval σ y = true
    · exact Or.inl ⟨σ, hy, hσ⟩
    · by_cases hall : ∀ w ∈ others, Literal.eval σ w = false
      · right
        refine ⟨σ, fun l hl => ?_, hσ⟩
        simp only [lits, List.mem_cons, List.mem_map] at hl
        rcases hl with rfl | ⟨w, hw, rfl⟩
        · rw [Literal.eval_negate, Bool.eq_false_iff.mpr hy]; rfl
        · rw [Literal.eval_negate, hall w hw]; rfl
      · push Not at hall
        obtain ⟨w, hw, hw_true⟩ := hall
        have hw_t : Literal.eval σ w = true := by cases h : Literal.eval σ w <;> simp_all
        left
        refine ⟨setLit σ y, eval_setLit_self σ y, hσ.trans ?_⟩
        -- Flipping y from 0 to 1 cannot decrease satCount because cNeg (the only clause with ȳ)
        -- stays satisfied via w!
        have hw_ne_var : w.1 ≠ y.1 := by
          intro hv
          have hw_c : w ∈ cNeg := List.mem_of_mem_filter hw
          have hw_ne_yn : w ≠ y.negate := by simpa using (List.mem_filter.mp hw).2
          have hw_ne_y : w ≠ y := fun e => by
            have := hF.no_taut_pair hcNeg hy_in
            rw [negate_negate] at this
            exact this (e ▸ hw_c)
          rcases w with ⟨v₁, b₁⟩; rcases y with ⟨v₂, b₂⟩
          simp only at hv; subst hv
          cases b₁ <;> cases b₂
          · exact hw_ne_y rfl
          · exact hw_ne_yn rfl
          · exact hw_ne_yn rfl
          · exact hw_ne_y rfl
        obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hcNeg
        rw [hsplit] at hy_neg ⊢
        have hl1_zn : litOcc l₁ y.negate = 0 := by
          rw [litOcc_append, litOcc_cons] at hy_neg
          simp only [hy_in, ↓reduceIte] at hy_neg; omega
        have hl2_zn : litOcc l₂ y.negate = 0 := by
          rw [litOcc_append, litOcc_cons] at hy_neg
          simp only [hy_in, ↓reduceIte] at hy_neg; omega
        have h1 : satCount σ l₁ ≤ satCount (setLit σ y) l₁ := by
          have := satCount_setLit_add_litOcc_negate σ l₁ y; omega
        have h2 : satCount σ l₂ ≤ satCount (setLit σ y) l₂ := by
          have := satCount_setLit_add_litOcc_negate σ l₂ y; omega
        have hcNeg_sat : Clause.eval (setLit σ y) cNeg = true := by
          rw [Clause.eval_eq_true_iff]
          refine ⟨w, List.mem_of_mem_filter hw, ?_⟩
          rw [setLit_eq_of_ne σ hw_ne_var]
          exact (Literal.eval_eq_true_iff σ w).mp hw_t
        rw [satCount_append, satCount_cons, satCount_append, satCount_cons, hcNeg_sat]
        simp only [↓reduceIte]
        split_ifs <;> omega
  · rintro (⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩) <;> exact ⟨σ, hσ⟩

/-- Soundness of resolution branching on a `(2, 1)`-literal `z` (B-Rule 2 Case 1). -/
theorem twoOne_res_branch_sound {F rest : CNF ℕ} {z : Literal ℕ} {c₁ c₂ c₃ : Clause ℕ}
    (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁ : z ∉ c₁ ∧ z.negate ∉ c₁) (hc₂ : z ∉ c₂ ∧ z.negate ∉ c₂)
    (hc₃ : z ∉ c₃ ∧ z.negate ∉ c₃)
    (hnoComp : ∀ y ∈ c₁ ++ c₂ ++ c₃, y.negate ∉ c₁ ++ c₂ ++ c₃) (k : ℕ) :
    let L := (c₁ ++ c₂ ++ c₃).eraseDups
    let lits := z :: L.map Std.Sat.Literal.negate
    let S := rest.filter (fun c => L.any (fun y => decide (y.negate ∈ c)))
    ConsistentLits lits ∧
    satByLits F lits = 2 + S.length ∧
    (YesInstance F k ↔
      YesInstance (cleanCNF (resolvent c₁ c₃ :: resolvent c₂ c₃ :: rest)) (k - 1) ∨
      YesInstance (assignLits F lits) (k - (2 + S.length))) := by
  set L := (c₁ ++ c₂ ++ c₃).eraseDups
  set lits := z :: L.map Std.Sat.Literal.negate
  set S := rest.filter (fun c => L.any (fun y => decide (y.negate ∈ c)))
  have hmemL : ∀ l, l ∈ L ↔ l ∈ c₁ ++ c₂ ++ c₃ := fun _ => List.mem_eraseDups
  have hcons : ConsistentLits lits := by
    intro l hl hln
    simp only [lits, List.mem_cons, List.mem_map] at hl hln
    rcases hl with rfl | ⟨w₁, hw₁, rfl⟩
    · rcases hln with h | ⟨w₂, hw₂, hw₂eq⟩
      · exact ne_negate_lit l h.symm
      · have hw₂_eq : w₂ = l := by
          have := congrArg Std.Sat.Literal.negate hw₂eq; simpa [negate_negate] using this
        have hmem := (hmemL l).mp (hw₂_eq ▸ hw₂)
        simp only [List.mem_append] at hmem
        rcases hmem with (h | h) | h
        · exact hc₁.1 h
        · exact hc₂.1 h
        · exact hc₃.1 h
    · rcases hln with h | ⟨w₂, hw₂, hw₂eq⟩
      · rw [negate_negate] at h
        have hmem := (hmemL z).mp (h ▸ hw₁)
        simp only [List.mem_append] at hmem
        rcases hmem with (h' | h') | h'
        · exact hc₁.1 h'
        · exact hc₂.1 h'
        · exact hc₃.1 h'
      · rw [negate_negate] at hw₂eq
        exact hnoComp w₂ ((hmemL w₂).mp hw₂) (hw₂eq ▸ (hmemL w₁).mp hw₁)
  have hsat : satByLits F lits = 2 + S.length := by
    have hperm_sat : satByLits F lits =
        satByLits ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) lits :=
      hperm.countP_eq _
    rw [hperm_sat]
    have hsat_z1 : lits.any (fun l => decide (l ∈ z :: c₁)) = true :=
      List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true List.mem_cons_self⟩
    have hsat_z2 : lits.any (fun l => decide (l ∈ z :: c₂)) = true :=
      List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true List.mem_cons_self⟩
    have hsat_z3 : lits.any (fun l => decide (l ∈ z.negate :: c₃)) = false := by
      rw [List.any_eq_false]
      intro l hl
      simp only [decide_eq_true_eq, List.mem_cons]
      simp only [lits, List.mem_cons, List.mem_map] at hl
      rcases hl with rfl | ⟨w, hw, rfl⟩
      · rintro (h | h)
        · exact ne_negate_lit l h
        · exact hc₃.1 h
      · rintro (h | h)
        · have hwz : w = z := by
            have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this
          have hmem := (hmemL z).mp (hwz ▸ hw)
          simp only [List.mem_append] at hmem
          rcases hmem with (hm | hm) | hm
          · exact hc₁.1 hm
          · exact hc₂.1 hm
          · exact hc₃.1 hm
        · exact hnoComp w ((hmemL w).mp hw) (List.mem_append_right _ h)
    have hrest_sat : satByLits rest lits = S.length := by
      dsimp only [S]
      rw [satByLits_eq_countP, ← List.countP_eq_length_filter]
      refine List.countP_congr fun c hc => ?_
      have hzc : z ∉ c := (litOcc_eq_zero_iff rest z).mp hrest_z c hc
      simp only [lits, List.any_cons, hzc, decide_false, Bool.false_or,
        List.any_map, Function.comp_def]
    simp only [satByLits_eq_countP, List.countP_cons, hsat_z1, hsat_z2, hsat_z3, Bool.false_eq_true,
      ↓reduceIte] at hrest_sat ⊢
    omega
  refine ⟨hcons, hsat, ?_⟩
  rw [← hsat, yesInstance_cleanCNF_iff, yesInstance_assignLits_iff F hcons]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [satCount_perm hperm] at hσ
    by_cases hall : Literal.eval σ z = true ∧ Clause.eval σ c₁ = false ∧
        Clause.eval σ c₂ = false ∧ Clause.eval σ c₃ = false
    · right
      refine ⟨σ, fun l hl => ?_, by rw [satCount_perm hperm]; exact hσ⟩
      simp only [lits, List.mem_cons, List.mem_map] at hl
      rcases hl with rfl | ⟨w, hw, rfl⟩
      · exact hall.1
      · have hw_false : Literal.eval σ w = false := by
          have hmem := (hmemL w).mp hw
          simp only [List.mem_append] at hmem
          have hclause : ∀ c : Clause ℕ, Clause.eval σ c = false → w ∈ c →
              Literal.eval σ w = false := fun c hc hwc => by
            by_contra hne
            have ht : Literal.eval σ w = true := by cases h : Literal.eval σ w <;> simp_all
            have hct : Clause.eval σ c = true :=
              (Clause.eval_eq_true_iff σ c).mpr ⟨w, hwc, (Literal.eval_eq_true_iff σ w).mp ht⟩
            rw [hc] at hct; cases hct
          rcases hmem with (hm | hm) | hm
          · exact hclause c₁ hall.2.1 hm
          · exact hclause c₂ hall.2.2.1 hm
          · exact hclause c₃ hall.2.2.2 hm
        rw [Literal.eval_negate, hw_false]; rfl
    · left
      refine ⟨σ, ?_⟩
      have hdiff : satCount σ ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) ≤
          satCount σ (resolvent c₁ c₃ :: resolvent c₂ c₃ :: rest) + 1 := by
        simp only [satCount_cons, Clause.eval_cons, eval_resolvent, Literal.eval_negate]
        by_cases hz : Literal.eval σ z = true <;> by_cases h1 : Clause.eval σ c₁ = true <;>
          by_cases h2 : Clause.eval σ c₂ = true <;> by_cases h3 : Clause.eval σ c₃ = true <;>
          simp [hz, h1, h2, h3] at hall ⊢ <;> omega
      omega
  · rintro (⟨σ, hσ⟩ | ⟨σ, _, hσ⟩)
    · obtain ⟨τ, hτ⟩ := twoOne_resolution_ge hrest_z hrest_zn hc₁.1 hc₁.2 hc₂.1 hc₂.2 hc₃.1 hc₃.2 σ
      exact ⟨τ, by rw [satCount_perm hperm]; omega⟩
    · exact ⟨σ, hσ⟩

/-- Soundness of the 1-branch reduction in B-Rule 2 Subcase 3b(i): if `z` is a `(2, 1)`-literal
with `z`-clauses `z :: c₁, z :: c₂`, and `y ∈ c₁ ∩ c₂` is a singleton (`[y.negate] ∈ rest`,
`litOcc F y.negate = 1`) that does not appear anywhere in `rest`, then setting `y = 0` is safe
(drops `k` by `1`). -/
theorem bRule2_singleton_elim_safe {F rest : CNF ℕ} {z y : Literal ℕ} {c₁ c₂ c₃ : Clause ℕ}
    (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hrest_y : litOcc rest y = 0) (hy_ne_z : y.1 ≠ z.1)
    (hy_unit : [y.negate] ∈ rest) (hy_occ : litOcc F y.negate = 1) (k : ℕ) :
    YesInstance F k ↔ YesInstance (assignLit F y.negate) (k - 1) := by
  have hy_occ' : litOcc F y.negate = 1 := hy_occ
  rw [← hy_occ', yesInstance_assignLit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    by_cases hyn : Literal.eval σ y.negate = true
    · exact ⟨σ, hyn, hσ⟩
    · have hy_false : Literal.eval σ y.negate = false := Bool.eq_false_iff.mpr hyn
      set τ := setLit (setLit σ z) y.negate
      have hτ_yn : Literal.eval τ y.negate = true := eval_setLit_self _ _
      have hτ_z : Literal.eval τ z = true := by
        dsimp only [τ]
        rw [Literal.eval_eq_true_iff, setLit_eq_of_ne _ (show z.1 ≠ y.negate.1 from hy_ne_z.symm),
          ← Literal.eval_eq_true_iff]
        exact eval_setLit_self σ z
      refine ⟨τ, hτ_yn, hσ.trans ?_⟩
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hy_unit
      have hperm' :
          F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: [y.negate] :: (l₁ ++ l₂)) :=
        hperm.trans ((((List.perm_middle (l₁ := l₁) (l₂ := l₂) (a := [y.negate])).symm.trans
          (by rw [hsplit])).symm.cons _).cons _ |>.cons _)
      rw [satCount_perm hperm' σ, satCount_perm hperm' τ]
      have hrest_yn : litOcc rest y.negate ≤ 1 := by
        have := litOcc_perm hperm y.negate
        rw [litOcc_cons, litOcc_cons, litOcc_cons] at this; omega
      have hother_yn : litOcc (l₁ ++ l₂) y.negate = 0 := by
        rw [hsplit, litOcc_append, litOcc_cons] at hrest_yn
        simp only [List.mem_singleton, ↓reduceIte] at hrest_yn
        rw [litOcc_append]; omega
      have hother_y : litOcc (l₁ ++ l₂) y = 0 := by
        rw [hsplit, litOcc_append, litOcc_cons] at hrest_y
        rw [litOcc_append]; omega
      have hother_z : litOcc (l₁ ++ l₂) z = 0 := by
        rw [hsplit, litOcc_append, litOcc_cons] at hrest_z
        rw [litOcc_append]; omega
      have hother_zn : litOcc (l₁ ++ l₂) z.negate = 0 := by
        rw [hsplit, litOcc_append, litOcc_cons] at hrest_zn
        rw [litOcc_append]; omega
      have hsame : satCount τ (l₁ ++ l₂) = satCount σ (l₁ ++ l₂) := by
        refine satCount_congr fun v hv => ?_
        have hv_ne_z : v ≠ z.1 := fun e => by
          subst e
          have := (varDeg_pos_iff (l₁ ++ l₂) z.1).mpr hv
          rw [varDeg_eq_litOcc_add_negate] at this; omega
        have hv_ne_y : v ≠ y.1 := fun e => by
          subst e
          have := (varDeg_pos_iff (l₁ ++ l₂) y.1).mpr hv
          rw [varDeg_eq_litOcc_add_negate] at this; omega
        dsimp only [τ]
        rw [setLit_eq_of_ne _ (show v ≠ y.negate.1 from hv_ne_y), setLit_eq_of_ne _ hv_ne_z]
      rw [satCount_cons, satCount_cons, satCount_cons, satCount_cons,
        satCount_cons, satCount_cons, satCount_cons, satCount_cons, hsame]
      have hle1 : (if Clause.eval σ (z :: c₁) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hle2 : (if Clause.eval σ (z :: c₂) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hle3 : (if Clause.eval σ (z.negate :: c₃) = true then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have hy0 : Clause.eval σ [y.negate] = false := by
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, hy_false]
      have hτ1 : Clause.eval τ (z :: c₁) = true := by
        simp only [Clause.eval_cons, hτ_z, Bool.true_or]
      have hτ2 : Clause.eval τ (z :: c₂) = true := by
        simp only [Clause.eval_cons, hτ_z, Bool.true_or]
      have hτy : Clause.eval τ [y.negate] = true := by
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, hτ_yn]
      simp only [hy0, hτ1, hτ2, hτy, Bool.false_eq_true, ↓reduceIte]
      omega
  · rintro ⟨σ, _, hσ⟩; exact ⟨σ, hσ⟩

/-- After assigning `y = 1` where `y ∈ c₁ ∪ c₂` has `litOcc F y = 2`, the `(2, 1)`-literal `z`
drops to variable degree `1` or `2`, so `assignLit F y` is not `R1–R6` irreducible. -/
theorem not_irred_assignLit_of_two_occ {F rest : CNF ℕ} {z y : Literal ℕ}
    {c₁ c₂ c₃ : Clause ℕ} (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁ : z ∉ c₁ ∧ z.negate ∉ c₁) (hc₂ : z ∉ c₂ ∧ z.negate ∉ c₂)
    (hc₃ : z ∉ c₃ ∧ z.negate ∉ c₃)
    (hy_in : y ∈ c₁ ∨ y ∈ c₂) (hy_occ : litOcc F y = 2) :
    ¬ IsR1to6Irreducible (assignLit F y) := by
  intro hirred
  have hy_ne_z : y ≠ z ∧ y ≠ z.negate := by
    rcases hy_in with h | h
    · exact ⟨fun e => hc₁.1 (e ▸ h), fun e => hc₁.2 (e ▸ h)⟩
    · exact ⟨fun e => hc₂.1 (e ▸ h), fun e => hc₂.2 (e ▸ h)⟩
  have hyn_ne_z : y.negate ≠ z ∧ y.negate ≠ z.negate := by
    refine ⟨fun e => hy_ne_z.2 ?_, fun e => hy_ne_z.1 ?_⟩
    · rw [← negate_negate y, e]
    · rw [← negate_negate y, e, negate_negate]
  -- At least one of the 3 z-clauses does not contain y, so z still occurs in assignLit F y
  have hnot_all : ¬ (y ∈ c₁ ∧ y ∈ c₂ ∧ y ∈ c₃) := by
    rintro ⟨h1, h2, h3⟩
    have hocc := litOcc_perm hperm y
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hocc
    simp only [List.mem_cons, h1, h2, h3, or_true, ↓reduceIte] at hocc
    omega
  have hdeg_pos : 0 < varDeg (assignLit F y) z.1 := by
    rw [varDeg_eq_litOcc_add_negate]
    have hmem_surv {c : Clause ℕ} {l : Literal ℕ} (hcF : c ∈ F) (hlc : l ∈ c) (hyc : y ∉ c)
        (hlne : l ≠ y.negate) : 0 < litOcc (assignLit F y) l := by
      rw [litOcc_pos_iff]
      have hlin : l ∈ c.filter (· ≠ y.negate) := List.mem_filter.mpr ⟨hlc, by simp [hlne]⟩
      have hne : c.filter (· ≠ y.negate) ≠ [] := List.ne_nil_of_mem hlin
      exact ⟨c.filter (· ≠ y.negate), mem_assignLit_iff.mpr ⟨hne, c, hcF, hyc, rfl⟩, hlin⟩
    have hc1F : z :: c₁ ∈ F := hperm.symm.subset List.mem_cons_self
    have hc2F : z :: c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc3F : z.negate :: c₃ ∈ F :=
      hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    by_cases h1 : y ∈ c₁
    · by_cases h2 : y ∈ c₂
      · have h3 : y ∉ c₃ := fun h3 => hnot_all ⟨h1, h2, h3⟩
        have hy_not3 : y ∉ z.negate :: c₃ := by simp [hy_ne_z.2, h3]
        have := hmem_surv hc3F List.mem_cons_self hy_not3 hyn_ne_z.2.symm
        omega
      · have hy_not2 : y ∉ z :: c₂ := by simp [hy_ne_z.1, h2]
        have := hmem_surv hc2F List.mem_cons_self hy_not2 hyn_ne_z.1.symm
        omega
    · have hy_not1 : y ∉ z :: c₁ := by simp [hy_ne_z.1, h1]
      have := hmem_surv hc1F List.mem_cons_self hy_not1 hyn_ne_z.1.symm
      omega
  -- And at least one z-clause contains y and is removed, so varDeg ≤ 2
  have hdeg_le : varDeg (assignLit F y) z.1 ≤ 2 := by
    have hperm_asgn : (assignLit F y).Perm
        (assignLit ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) y) := by
      rw [assignLit_eq_filter_map]
      exact ((hperm.filter _).map _).filter _
    rw [varDeg_perm hperm_asgn, varDeg_eq_litOcc_add_negate]
    have hrz : litOcc (assignLit rest y) z = 0 :=
      Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest y z).trans hrest_z.le)
    have hrzn : litOcc (assignLit rest y) z.negate = 0 :=
      Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest y z.negate).trans hrest_zn.le)
    have hdrop :
        litOcc (assignLit ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) y) z ≤ 1 := by
      have hF3 : litOcc (assignLit ((z.negate :: c₃) :: rest) y) z = 0 := by
        have h1 := litOcc_assignLit_le ((z.negate :: c₃) :: rest) y z
        rw [litOcc_cons, hrest_z] at h1
        have hnz : z ∉ z.negate :: c₃ := by simp [ne_negate_lit z, hc₃.1]
        simp only [hnz, ↓reduceIte] at h1
        omega
      have hcons_le : ∀ (c : Clause ℕ) (G : CNF ℕ),
          litOcc (assignLit (c :: G) y) z ≤ 1 + litOcc (assignLit G y) z := by
        intro c G
        rw [assignLit_cons]
        by_cases hyc : y ∈ c
        · simp only [hyc, ↓reduceIte]; omega
        · simp only [hyc, ↓reduceIte]
          cases (c.filter (· ≠ y.negate)).isEmpty
          · simp only [Bool.false_eq_true, ↓reduceIte, litOcc_cons]; split_ifs <;> omega
          · simp only [↓reduceIte]; omega
      rcases hy_in with hy1 | hy2
      · rw [assignLit_cons]
        have hy1' : y ∈ z :: c₁ := List.mem_cons_of_mem _ hy1
        simp only [hy1', ↓reduceIte]
        exact (hcons_le (z :: c₂) _).trans (by omega)
      · have h1 := hcons_le (z :: c₁) ((z :: c₂) :: (z.negate :: c₃) :: rest)
        have h2 : litOcc (assignLit ((z :: c₂) :: (z.negate :: c₃) :: rest) y) z = 0 := by
          rw [assignLit_cons]
          have hy2' : y ∈ z :: c₂ := List.mem_cons_of_mem _ hy2
          simp only [hy2', ↓reduceIte]
          exact hF3
        omega
    have hzn_le : litOcc (assignLit ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) y)
        z.negate ≤ 1 := by
      have h1 := litOcc_assignLit_le ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) y z.negate
      rw [litOcc_cons, litOcc_cons, litOcc_cons, hrest_zn] at h1
      have hnz1 : z.negate ∉ z :: c₁ := by
        simp [hc₁.2]; rcases z with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]
      have hnz2 : z.negate ∉ z :: c₂ := by
        simp [hc₂.2]; rcases z with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]
      simp only [hnz1, hnz2, List.mem_cons_self, ↓reduceIte] at h1
      omega
    omega
  have hge3 := hirred.deg_ge_three hdeg_pos
  omega

/-- After assigning `u = 0` where `u ∈ c₁`, `c₁.length = 2`, and `u.negate` is absent from all
three `z`-clauses, `z` remains `(2, 1)` and lies in a 2-clause, contradicting R-Rule 4. -/
theorem not_irred_assignLit_r4 {F rest : CNF ℕ} {z u : Literal ℕ}
    {c₁ c₂ c₃ : Clause ℕ} (hnd₁ : (z :: c₁).Nodup)
    (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁ : z ∉ c₁ ∧ z.negate ∉ c₁) (hc₂ : z ∉ c₂ ∧ z.negate ∉ c₂)
    (hc₃ : z ∉ c₃ ∧ z.negate ∉ c₃)
    (hu_in : u ∈ c₁) (hlen₁ : c₁.length = 2)
    (hun1 : u.negate ∉ c₁) (hun2 : u.negate ∉ c₂) (hun3 : u.negate ∉ c₃) :
    ¬ IsR1to6Irreducible (assignLit F u.negate) := by
  intro hirred
  have hu_ne_z : u ≠ z ∧ u ≠ z.negate :=
    ⟨fun e => hc₁.1 (e ▸ hu_in), fun e => hc₁.2 (e ▸ hu_in)⟩
  have hun_ne_z : u.negate ≠ z ∧ u.negate ≠ z.negate :=
    ⟨fun e => hu_ne_z.2 (by rw [← negate_negate u, e]),
     fun e => hu_ne_z.1 (by rw [← negate_negate u, e, negate_negate])⟩
  have hperm_asgn : (assignLit F u.negate).Perm
      (assignLit ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) u.negate) := by
    rw [assignLit_eq_filter_map]
    exact ((hperm.filter _).map _).filter _
  have h1 : u.negate ∉ z :: c₁ := by simp [hun_ne_z.1, hun1]
  have h2 : u.negate ∉ z :: c₂ := by simp [hun_ne_z.1, hun2]
  have h3 : u.negate ∉ z.negate :: c₃ := by simp [hun_ne_z.2, hun3]
  have hf1_z : z ∈ (z :: c₁).filter (· ≠ u.negate.negate) :=
    List.mem_filter.mpr ⟨List.mem_cons_self, by rw [negate_negate]; simp [hu_ne_z.1.symm]⟩
  have hf2_z : z ∈ (z :: c₂).filter (· ≠ u.negate.negate) :=
    List.mem_filter.mpr ⟨List.mem_cons_self, by rw [negate_negate]; simp [hu_ne_z.1.symm]⟩
  have hf3_zn : z.negate ∈ (z.negate :: c₃).filter (· ≠ u.negate.negate) :=
    List.mem_filter.mpr ⟨List.mem_cons_self, by rw [negate_negate]; simp [hu_ne_z.2.symm]⟩
  have hne1 : ((z :: c₁).filter (· ≠ u.negate.negate)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hf1_z)
  have hne2 : ((z :: c₂).filter (· ≠ u.negate.negate)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hf2_z)
  have hne3 : ((z.negate :: c₃).filter (· ≠ u.negate.negate)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hf3_zn)
  have hasgn_eq : assignLit ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) u.negate =
      ((z :: c₁).filter (· ≠ u.negate.negate)) ::
      ((z :: c₂).filter (· ≠ u.negate.negate)) ::
      ((z.negate :: c₃).filter (· ≠ u.negate.negate)) :: assignLit rest u.negate := by
    rw [assignLit_cons, assignLit_cons, assignLit_cons]
    simp only [h1, h2, h3, hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte]
  have hrz : litOcc (assignLit rest u.negate) z = 0 :=
    Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest u.negate z).trans hrest_z.le)
  have hrzn : litOcc (assignLit rest u.negate) z.negate = 0 :=
    Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest u.negate z.negate).trans hrest_zn.le)
  have hnz3 : z ∉ (z.negate :: c₃).filter (· ≠ u.negate.negate) := fun hm => by
    have := List.mem_of_mem_filter hm
    simp only [List.mem_cons] at this
    rcases this with h | h
    · exact absurd h (by rcases z with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate])
    · exact hc₃.1 h
  have hnzn1 : z.negate ∉ (z :: c₁).filter (· ≠ u.negate.negate) := fun hm => by
    have := List.mem_of_mem_filter hm
    simp only [List.mem_cons] at this
    rcases this with h | h
    · exact absurd h.symm (by rcases z with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate])
    · exact hc₁.2 h
  have hnzn2 : z.negate ∉ (z :: c₂).filter (· ≠ u.negate.negate) := fun hm => by
    have := List.mem_of_mem_filter hm
    simp only [List.mem_cons] at this
    rcases this with h | h
    · exact absurd h.symm (by rcases z with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate])
    · exact hc₂.2 h
  have hij : IsIJLiteral (assignLit F u.negate) z 2 1 := by
    constructor
    · rw [litOcc_perm hperm_asgn, hasgn_eq, litOcc_cons, litOcc_cons, litOcc_cons, hrz]
      simp only [hf1_z, hf2_z, hnz3, ↓reduceIte]
    · rw [litOcc_perm hperm_asgn, hasgn_eq, litOcc_cons, litOcc_cons, litOcc_cons, hrzn]
      simp only [hnzn1, hnzn2, hf3_zn, ↓reduceIte]
  have hmem_f1 : (z :: c₁).filter (· ≠ u.negate.negate) ∈ assignLit F u.negate :=
    hperm_asgn.symm.subset (by rw [hasgn_eq]; exact List.mem_cons_self)
  have hge3 := hirred.noR4 z hij _ hmem_f1 hf1_z
  have hlen_f1 : ((z :: c₁).filter (· ≠ u.negate.negate)).length = 2 := by
    have hfilt : (z :: c₁).filter (· ≠ u.negate.negate) = (z :: c₁).filter (· ≠ u) := by
      congr 1; funext x; rw [negate_negate]
    rw [hfilt]
    have hp := clause_perm_cons_filter hnd₁ (List.mem_cons_of_mem z hu_in)
    have hl := hp.length_eq
    simp only [List.length_cons] at hl
    omega
  omega

/-- Helper for B-Rule 2 Subcase 3a(i): if `y₁, y₂ ∈ c₁ ∪ c₂`, `y₁ ≠ y₂`, `y₂.negate` is absent
from all three `z`-clauses, and every clause of `rest` containing `y₂.negate` also contains
`y₁.negate`, then `y₂` becomes pure in `assignLit F y₁.negate`. -/
theorem not_irred_assignLit_pure_partner {F rest : CNF ℕ} {z y₁ y₂ : Literal ℕ}
    {c₁ c₂ c₃ : Clause ℕ} (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hy1_ne : y₁ ≠ y₂) (hy2_in : y₂ ∈ c₁ ∨ y₂ ∈ c₂)
    (hy1n1 : y₁.negate ∉ z :: c₁) (hy1n2 : y₁.negate ∉ z :: c₂)
    (hy2n1 : y₂.negate ∉ z :: c₁) (hy2n2 : y₂.negate ∉ z :: c₂)
    (hy2n3 : y₂.negate ∉ z.negate :: c₃)
    (hsub : ∀ c ∈ rest, y₂.negate ∈ c → y₁.negate ∈ c) :
    ¬ IsR1to6Irreducible (assignLit F y₁.negate) := by
  intro hirred
  have hy2_pos : 0 < litOcc (assignLit F y₁.negate) y₂ := by
    rw [litOcc_pos_iff]
    rcases hy2_in with h | h
    · have hcF : z :: c₁ ∈ F := hperm.symm.subset List.mem_cons_self
      have hmem : y₂ ∈ (z :: c₁).filter (· ≠ y₁.negate.negate) :=
        List.mem_filter.mpr ⟨List.mem_cons_of_mem _ h, by rw [negate_negate]; simp [hy1_ne.symm]⟩
      exact ⟨_, mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hmem, _, hcF, hy1n1, rfl⟩, hmem⟩
    · have hcF : z :: c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      have hmem : y₂ ∈ (z :: c₂).filter (· ≠ y₁.negate.negate) :=
        List.mem_filter.mpr ⟨List.mem_cons_of_mem _ h, by rw [negate_negate]; simp [hy1_ne.symm]⟩
      exact ⟨_, mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hmem, _, hcF, hy1n2, rfl⟩, hmem⟩
  have hy2_neg0 : litOcc (assignLit F y₁.negate) y₂.negate = 0 := by
    rw [litOcc_eq_zero_iff]
    intro c hc hmem
    obtain ⟨_, c₀, hc₀F, hy1n, rfl⟩ := mem_assignLit_iff.mp hc
    have hy2n_c0 : y₂.negate ∈ c₀ := List.mem_of_mem_filter hmem
    have hcm := hperm.subset hc₀F
    simp only [List.mem_cons] at hcm
    rcases hcm with rfl | rfl | rfl | hr
    · exact hy2n1 hy2n_c0
    · exact hy2n2 hy2n_c0
    · exact hy2n3 hy2n_c0
    · exact hy1n (hsub c₀ hr hy2n_c0)
  have := hirred.no_pure hy2_pos
  omega

/-- Helper: sequentially applying R-Rule 2 for a pure literal `w` (`litOcc F w.negate = 0`). -/
theorem yesInstance_assignLit_pure {F : CNF ℕ} {w : Literal ℕ} (hpure : litOcc F w.negate = 0)
    (k : ℕ) : YesInstance F k ↔ YesInstance (assignLit F w) (k - litOcc F w) :=
  rRule2_safe (by omega) k

/-- Helper for B-Rule 2 Subcase 3a(ii)-B: when `c₁, c₂` are both permutations of three `(2, 2)`
literals `[w₁, w₂, w₃]` whose negations cover 3 clauses `S = [A, B, C]` in `rest`, branching on
`w₁` with pure propagations `[w₁, z.negate, w₂.negate, w₃.negate]` gives a `[6, 2]` branching. -/
theorem bRule2_three_twoTwo_branch {F rest : CNF ℕ} {z w₁ w₂ w₃ : Literal ℕ}
    {c₁ c₂ c₃ : Clause ℕ} (hF : IsR1to6Irreducible F)
    (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁ : z ∉ c₁ ∧ z.negate ∉ c₁) (hc₂ : z ∉ c₂ ∧ z.negate ∉ c₂)
    (hc₃ : z ∉ c₃ ∧ z.negate ∉ c₃)
    (hnd_w : [w₁, w₂, w₃].Nodup)
    (hw1_c1 : w₁ ∈ c₁) (hw1_c2 : w₁ ∈ c₂) (hw2_c1 : w₂ ∈ c₁) (hw2_c2 : w₂ ∈ c₂)
    (hw3_c1 : w₃ ∈ c₁) (hw3_c2 : w₃ ∈ c₂)
    (hw1_ij : IsIJLiteral F w₁ 2 2) (hw2_ij : IsIJLiteral F w₂ 2 2)
    (hw3_ij : IsIJLiteral F w₃ 2 2)
    (hS3 : 3 ≤ (rest.filter (fun c => decide (w₂.negate ∈ c ∨ w₃.negate ∈ c))).length) (k : ℕ) :
    6 ≤ satByLits F [w₁, z.negate, w₂.negate, w₃.negate] ∧
    (YesInstance F k ↔
      YesInstance (assignLits F [w₁, z.negate, w₂.negate, w₃.negate])
        (k - satByLits F [w₁, z.negate, w₂.negate, w₃.negate]) ∨
      YesInstance (assignLit F w₁.negate) (k - 2)) := by
  have hw1_not3 : w₁ ∉ z.negate :: c₃ ∧ litOcc rest w₁ = 0 := by
    have hocc := litOcc_perm hperm w₁
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hocc
    simp only [List.mem_cons_of_mem z hw1_c1, List.mem_cons_of_mem z hw1_c2, ↓reduceIte] at hocc
    have := hw1_ij.1
    by_cases h3 : w₁ ∈ z.negate :: c₃
    · simp only [h3, ↓reduceIte] at hocc; omega
    · simp only [h3, ↓reduceIte] at hocc; exact ⟨h3, by omega⟩
  have hw2_not3 : w₂ ∉ z.negate :: c₃ ∧ litOcc rest w₂ = 0 := by
    have hocc := litOcc_perm hperm w₂
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hocc
    simp only [List.mem_cons_of_mem z hw2_c1, List.mem_cons_of_mem z hw2_c2, ↓reduceIte] at hocc
    have := hw2_ij.1
    by_cases h3 : w₂ ∈ z.negate :: c₃
    · simp only [h3, ↓reduceIte] at hocc; omega
    · simp only [h3, ↓reduceIte] at hocc; exact ⟨h3, by omega⟩
  have hw3_not3 : w₃ ∉ z.negate :: c₃ ∧ litOcc rest w₃ = 0 := by
    have hocc := litOcc_perm hperm w₃
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hocc
    simp only [List.mem_cons_of_mem z hw3_c1, List.mem_cons_of_mem z hw3_c2, ↓reduceIte] at hocc
    have := hw3_ij.1
    by_cases h3 : w₃ ∈ z.negate :: c₃
    · simp only [h3, ↓reduceIte] at hocc; omega
    · simp only [h3, ↓reduceIte] at hocc; exact ⟨h3, by omega⟩
  have hcons : ConsistentLits [w₁, z.negate, w₂.negate, w₃.negate] := by
    have h12 : w₁ ≠ w₂ := by simp only [List.nodup_cons, List.mem_cons] at hnd_w; tauto
    have h13 : w₁ ≠ w₃ := by simp only [List.nodup_cons, List.mem_cons] at hnd_w; tauto
    have h23 : w₂ ≠ w₃ := by simp only [List.nodup_cons, List.mem_cons] at hnd_w; tauto
    have hcomp_c1 : ∀ a ∈ c₁, ∀ b ∈ c₁, a ≠ b.negate := fun a ha b hb e =>
      hF.no_taut_pair (hperm.symm.subset List.mem_cons_self) (List.mem_cons_of_mem z hb)
        (List.mem_cons_of_mem z (e ▸ ha))
    intro l hl hln
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hln with h | h | h | h
    · exact negate_ne_lit _ h
    · exact hc₁.1 (by
        have h' := congrArg Std.Sat.Literal.negate h
        rw [negate_negate, negate_negate] at h'
        exact h' ▸ hw1_c1)
    · exact h12 (by have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this)
    · exact h13 (by have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this)
    · rw [negate_negate] at h; exact hc₁.1 (h.symm ▸ hw1_c1)
    · exact negate_ne_lit _ h
    · rw [negate_negate] at h
      have heq : z.negate = w₂ := by
        have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this
      exact hc₁.2 (heq ▸ hw2_c1)
    · rw [negate_negate] at h
      have heq : z.negate = w₃ := by
        have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this
      exact hc₁.2 (heq ▸ hw3_c1)
    · rw [negate_negate] at h; exact h12 h.symm
    · rw [negate_negate] at h; exact hc₁.2 (h.symm ▸ hw2_c1)
    · exact negate_ne_lit _ h
    · rw [negate_negate] at h; exact hcomp_c1 w₂ hw2_c1 w₃ hw3_c1 h
    · rw [negate_negate] at h; exact h13 h.symm
    · rw [negate_negate] at h; exact hc₁.2 (h.symm ▸ hw3_c1)
    · rw [negate_negate] at h; exact hcomp_c1 w₃ hw3_c1 w₂ hw2_c1 h
    · exact negate_ne_lit _ h
  -- Compute satByLits F [w₁, z.negate, w₂.negate, w₃.negate] ≥ 6
  have hsat_ge6 : 6 ≤ satByLits F [w₁, z.negate, w₂.negate, w₃.negate] := by
    rw [satByLits_eq_countP]
    rw [hperm.countP_eq]
    simp only [List.countP_cons]
    have hb1 : ([w₁, z.negate, w₂.negate, w₃.negate]).any (fun l => decide (l ∈ z :: c₁)) = true :=
      List.any_eq_true.mpr ⟨w₁, List.mem_cons_self, decide_eq_true (List.mem_cons_of_mem z hw1_c1)⟩
    have hb2 : ([w₁, z.negate, w₂.negate, w₃.negate]).any (fun l => decide (l ∈ z :: c₂)) = true :=
      List.any_eq_true.mpr ⟨w₁, List.mem_cons_self, decide_eq_true (List.mem_cons_of_mem z hw1_c2)⟩
    have hb3 : ([w₁, z.negate, w₂.negate, w₃.negate]).any (fun l => decide (l ∈ z.negate :: c₃)) =
        true := List.any_eq_true.mpr ⟨z.negate, List.mem_cons_of_mem _ List.mem_cons_self,
          decide_eq_true List.mem_cons_self⟩
    have hrest_ge3 : 3 ≤ rest.countP (fun c =>
        ([w₁, z.negate, w₂.negate, w₃.negate]).any (fun l => decide (l ∈ c))) := by
      have hle : rest.countP (fun c => decide (w₂.negate ∈ c ∨ w₃.negate ∈ c)) ≤
          rest.countP (fun c =>
            ([w₁, z.negate, w₂.negate, w₃.negate]).any (fun l => decide (l ∈ c))) := by
        apply List.countP_mono_left
        intro c _ h
        simp only [decide_eq_true_eq] at h
        rw [List.any_eq_true]
        rcases h with h2 | h3
        · exact ⟨w₂.negate, by simp, decide_eq_true h2⟩
        · exact ⟨w₃.negate, by simp, decide_eq_true h3⟩
      rw [List.countP_eq_length_filter] at hle
      omega
    simp only [hb1, hb2, hb3, ↓reduceIte]
    omega
  -- Check exact pure-literal chain after w₁ = 1: z, w₂, w₃ all have litOcc = 0 in assignLit F w₁!
  have hpure_in_F1 : ∀ l : Literal ℕ, l ∈ [z, w₂, w₃] → litOcc (assignLit F w₁) l = 0 := by
    intro l hl
    rw [litOcc_eq_zero_iff]
    intro c hc hlc
    obtain ⟨_, c₀, hc₀F, hw1n, rfl⟩ := mem_assignLit_iff.mp hc
    have hlc0 : l ∈ c₀ := List.mem_of_mem_filter hlc
    have hcm := hperm.subset hc₀F
    simp only [List.mem_cons] at hcm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hcm with rfl | rfl | rfl | hr
    · exact hw1n (List.mem_cons_of_mem z hw1_c1)
    · exact hw1n (List.mem_cons_of_mem z hw1_c2)
    · rcases hl with rfl | rfl | rfl
      · simp only [List.mem_cons] at hlc0
        rcases hlc0 with h | h
        · exact ne_negate_lit l h
        · exact hc₃.1 h
      · exact hw2_not3.1 hlc0
      · exact hw3_not3.1 hlc0
    · rcases hl with rfl | rfl | rfl
      · exact (litOcc_eq_zero_iff rest l).mp hrest_z c₀ hr hlc0
      · exact (litOcc_eq_zero_iff rest l).mp hw2_not3.2 c₀ hr hlc0
      · exact (litOcc_eq_zero_iff rest l).mp hw3_not3.2 c₀ hr hlc0
  have h1 := yesInstance_branchOnLit_iff F k w₁
  simp only [branchOnLit, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, hw1_ij.1, hw1_ij.2] at h1
  rw [h1]
  -- Pure-literal chain after setting `w₁ = 1`
  have hchain : YesInstance (assignLit F w₁) (k - 2) ↔
      YesInstance (assignLits F [w₁, z.negate, w₂.negate, w₃.negate])
        (k - satByLits F [w₁, z.negate, w₂.negate, w₃.negate]) := by
    have hstep1 : litOcc (assignLit F w₁) z.negate.negate = 0 := by
      rw [negate_negate]; exact hpure_in_F1 z (by simp)
    have hstep2 : litOcc (assignLit (assignLit F w₁) z.negate) w₂.negate.negate = 0 := by
      rw [negate_negate]
      exact Nat.eq_zero_of_le_zero
        ((litOcc_assignLit_le _ _ _).trans (hpure_in_F1 w₂ (by simp)).le)
    have hstep3 : litOcc (assignLit (assignLit (assignLit F w₁) z.negate) w₂.negate)
        w₃.negate.negate = 0 := by
      rw [negate_negate]
      exact Nat.eq_zero_of_le_zero ((litOcc_assignLit_le _ _ _).trans
        ((litOcc_assignLit_le _ _ _).trans (hpure_in_F1 w₃ (by simp)).le))
    have hs1 := yesInstance_assignLit_pure hstep1 (k - 2)
    have hs2 := yesInstance_assignLit_pure hstep2 (k - 2 - litOcc (assignLit F w₁) z.negate)
    have hs3 := yesInstance_assignLit_pure hstep3
      (k - 2 - litOcc (assignLit F w₁) z.negate -
        litOcc (assignLit (assignLit F w₁) z.negate) w₂.negate)
    have hsat_eq : satByLits F [w₁, z.negate, w₂.negate, w₃.negate] =
        2 + litOcc (assignLit F w₁) z.negate +
        litOcc (assignLit (assignLit F w₁) z.negate) w₂.negate +
        litOcc (assignLit (assignLit (assignLit F w₁) z.negate) w₂.negate) w₃.negate := by
      have hn1 : w₁.negate ∉ [z.negate, w₂.negate, w₃.negate] := fun hm =>
        hcons w₁ List.mem_cons_self (List.mem_cons_of_mem _ hm)
      have hn2 : z.negate.negate ∉ [w₂.negate, w₃.negate] := fun hm =>
        hcons z.negate (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have hn3 : w₂.negate.negate ∉ [w₃.negate] := fun hm =>
        hcons w₂.negate (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
      rw [satByLits_cons_of_notMem hn1, satByLits_cons_of_notMem hn2,
        satByLits_cons_of_notMem hn3, satByLits_cons_of_notMem (by simp), satByLits_nil,
        hw1_ij.1]
      omega
    have hsub_eq : k - 2 - litOcc (assignLit F w₁) z.negate -
        litOcc (assignLit (assignLit F w₁) z.negate) w₂.negate -
        litOcc (assignLit (assignLit (assignLit F w₁) z.negate) w₂.negate) w₃.negate =
        k - satByLits F [w₁, z.negate, w₂.negate, w₃.negate] := by
      rw [hsat_eq]; omega
    rw [hs1, hs2, hs3, hsub_eq]
    rfl
  exact ⟨hsat_ge6, by rw [hchain]⟩


theorem branchOnLit_eq (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) :
    branchOnLit F k z =
      [(assignLit F z, k - litOcc F z), (assignLit F z.negate, k - litOcc F z.negate)] := rfl

theorem bRule1Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule1Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule1Step at h
  repeat' split at h
  all_goals cases h
  simp only [branchOnLit, List.length_cons, List.length_nil]; omega

end Papers.arxiv_1503_02920

