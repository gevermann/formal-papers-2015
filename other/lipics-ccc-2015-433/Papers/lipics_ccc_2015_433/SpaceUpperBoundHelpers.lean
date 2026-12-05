module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Pavel Pudlák, Neil Thapen,
   "The Space Complexity of Cutting Planes Refutations", lipics-ccc-2015-433, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.433. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_433.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Bounded Trace Helpers and Lemma 3.1

Helper infrastructure and Lemma 3.1 for Section 3 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*:

* `CoeffRhsBounded`: combined bound on variable coefficients and constant term of a linear
  inequality, carried through all traces for downstream corollaries.
* Reusable space-3 trace combinators (`addPosBoolAxioms`, `addNegBoolAxioms`, `cutSingleton`)
  and `Finsupp`/list-fold evaluation helpers (`finset_sum_single_apply`,
  `isInsertConfig_empty_singleton`).
* **Lemma 3.1** (`lemma_3_1_trace`, `lemma_3_1`): reducing any nonnegative-coefficient clause-like
  inequality $\sum_{i \in S} \lambda_i x_i + \sum_{i \in T} \lambda_i (1 - x_i) \ge b$ ($b \ge 1$)
  to $\sum_{i \in S} x_i + \sum_{i \in T} (1 - x_i) \ge 1$ in place using 2 free registers.
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 1. Combined Coefficient and RHS Bound & Trace Utilities -/

section BoundsAndHelpers

variable {σ : Type*}

/-- Combined bound: every variable coefficient has absolute value at most `B`, and the right-hand
side has absolute value at most `R`. -/
def CoeffRhsBounded (B R : ℕ) (I : LinIneq σ) : Prop :=
  CoeffBounded B I ∧ I.rhs.natAbs ≤ R

theorem coeffRhsBounded_iff (B R : ℕ) (I : LinIneq σ) :
    CoeffRhsBounded B R I ↔ CoeffBounded B I ∧ I.rhs.natAbs ≤ R := Iff.rfl

theorem CoeffRhsBounded.mk {B R : ℕ} {I : LinIneq σ}
    (hB : CoeffBounded B I) (hR : I.rhs.natAbs ≤ R) : CoeffRhsBounded B R I :=
  ⟨hB, hR⟩

theorem CoeffRhsBounded.coeffBounded {B R : ℕ} {I : LinIneq σ}
    (h : CoeffRhsBounded B R I) : CoeffBounded B I :=
  h.1

theorem CoeffRhsBounded.rhs_le {B R : ℕ} {I : LinIneq σ}
    (h : CoeffRhsBounded B R I) : I.rhs.natAbs ≤ R :=
  h.2

theorem coeffRhsBounded_mono {B₁ B₂ R₁ R₂ : ℕ} {I : LinIneq σ}
    (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) (h : CoeffRhsBounded B₁ R₁ I) :
    CoeffRhsBounded B₂ R₂ I :=
  ⟨h.1.mono hB, h.2.trans hR⟩

theorem coeffRhsBounded_boolAxiomPos {B R : ℕ} (hB : 1 ≤ B) (x : σ) :
    CoeffRhsBounded B R (boolAxiomPos x) :=
  ⟨CoeffBounded.boolAxiomPos hB x, by simp⟩

theorem coeffRhsBounded_boolAxiomNeg {B R : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) (x : σ) :
    CoeffRhsBounded B R (boolAxiomNeg x) :=
  ⟨CoeffBounded.boolAxiomNeg hB x, by simp [hR]⟩

theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

theorem finset_sum_single_apply {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℤ) (i : α) :
    (∑ x ∈ s, Finsupp.single x (f x)) i = if i ∈ s then f i else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi, Ne.symm hi]

private lemma foldl_add_smul_coeff (I : LinIneq σ) (terms : List (ℕ × LinIneq σ)) (x : σ) :
    (terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I).coeff x =
      I.coeff x + (terms.map fun p ↦ (p.1 : ℤ) * p.2.coeff x).sum := by
  induction terms generalizing I with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, LinIneq.coeff_add,
      LinIneq.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring

private lemma foldl_add_smul_rhs (I : LinIneq σ) (terms : List (ℕ × LinIneq σ)) :
    (terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I).rhs =
      I.rhs + (terms.map fun p ↦ (p.1 : ℤ) * p.2.rhs).sum := by
  induction terms generalizing I with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, LinIneq.rhs_add,
      LinIneq.rhs_smul]
    ring

theorem isInsertConfig_empty_singleton (J : LinIneq σ) :
    IsInsertConfig (∅ : Finset (LinIneq σ)) {J} J :=
  (isInsertConfig_iff ∅ {J} J).mpr fun I ↦ by simp

/-- Adding `f i • boolAxiomPos i` for all `i ∈ S` (skipping `f i = 0`) to a single register
holding `I` in space `≤ 3`, updating `I` to `⟨I.coeff + ∑ i ∈ S, single i (f i), I.rhs⟩`. -/
noncomputable def addPosBoolAxioms {F : Finset (LinIneq σ)}
    {B R : ℕ} (hB : 1 ≤ B) (I : LinIneq σ) (S : Finset σ) (f : σ → ℕ)
    (hI : CoeffRhsBounded B R I)
    (hEnd : ∀ i ∈ S, (I.coeff i + (f i : ℤ)).natAbs ≤ B) :
    CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y)
      {I} {⟨I.coeff + ∑ i ∈ S, Finsupp.single i (f i : ℤ), I.rhs⟩} := by
  classical
  let l : List σ := S.toList.filter fun i ↦ 0 < f i
  let terms : List (ℕ × LinIneq σ) := l.map fun i ↦ (f i, boolAxiomPos i)
  have hl_nodup : l.Nodup := (Finset.nodup_toList S).filter _
  have hmem_l : ∀ i, i ∈ l ↔ i ∈ S ∧ 0 < f i := by
    intro i; simp [l]
  have hht : ∀ p ∈ terms, 0 < p.1 ∧ (p.2 ∈ F ∨ IsBoolAxiom p.2) ∧ CoeffRhsBounded B R p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    exact ⟨((hmem_l i).mp hi).2, Or.inr (isBoolAxiom_boolAxiomPos i),
      coeffRhsBounded_boolAxiomPos hB i⟩
  have hfold_eval : ∀ (m : List σ), m.Nodup → ∀ (x : σ),
      ((m.map fun i ↦ (f i, boolAxiomPos i)).map fun p ↦ (p.1 : ℤ) * p.2.coeff x).sum =
        if x ∈ m then (f x : ℤ) else 0 := by
    intro m hm x
    induction m with
    | nil => simp
    | cons a rest ih =>
      rcases List.nodup_cons.mp hm with ⟨ha, hrest⟩
      simp only [List.map_cons, List.sum_cons, coeff_boolAxiomPos, Finsupp.single_apply,
        ih hrest, List.mem_cons]
      by_cases hx : x = a
      · subst hx; simp [ha]
      · simp [hx, Ne.symm hx]
  have hfold_rhs : ∀ (m : List σ),
      ((m.map fun i ↦ (f i, boolAxiomPos i)).map fun p ↦ (p.1 : ℤ) * p.2.rhs).sum = 0 := by
    intro m; induction m with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, rhs_boolAxiomPos, mul_zero, zero_add, ih]
  have hpartial : ∀ k ≤ terms.length,
      CoeffRhsBounded B R ((terms.take k).foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I) := by
    intro k _
    have htake : terms.take k = (l.take k).map fun i ↦ (f i, boolAxiomPos i) := by
      simp [terms, List.map_take]
    rw [htake]
    refine ⟨(coeffBounded_iff B _).mpr fun x ↦ ?_, ?_⟩
    · rw [foldl_add_smul_coeff, hfold_eval (l.take k) (hl_nodup.sublist (List.take_sublist k l)) x]
      split_ifs with hx
      · have hxS : x ∈ S := ((hmem_l x).mp (List.mem_of_mem_take hx)).1
        exact hEnd x hxS
      · simpa using (coeffBounded_iff B I).mp hI.1 x
    · rw [foldl_add_smul_rhs, hfold_rhs]; simpa using hI.2
  have hfinal : terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I =
      ⟨I.coeff + ∑ i ∈ S, Finsupp.single i (f i : ℤ), I.rhs⟩ := by
    ext x
    · rw [foldl_add_smul_coeff, hfold_eval l hl_nodup x, Finsupp.add_apply,
        finset_sum_single_apply]
      by_cases hx : x ∈ S
      · by_cases hpos : 0 < f x
        · simp [hmem_l, hx, hpos]
        · have hf0 : f x = 0 := by omega
          simp [hmem_l, hx, hf0]
      · simp [hmem_l, hx]
    · rw [foldl_add_smul_rhs, hfold_rhs]; ring
  rw [← hfinal]
  exact lemma_2_1_add_axioms (F := F) (Q := CoeffRhsBounded B R) I terms hI hht hpartial

/-- Adding `f i • boolAxiomNeg i` for all `i ∈ T` (skipping `f i = 0`) to a single register
holding `I` in space `≤ 3`, updating `I` to
`⟨I.coeff + ∑ i ∈ T, single i (-(f i)), I.rhs - ∑ i ∈ T, f i⟩`. -/
noncomputable def addNegBoolAxioms {F : Finset (LinIneq σ)}
    {B R : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) (I : LinIneq σ) (T : Finset σ) (f : σ → ℕ)
    (hI : CoeffRhsBounded B R I)
    (hEnd : ∀ i ∈ T, (I.coeff i - (f i : ℤ)).natAbs ≤ B)
    (hRhs : ∀ U ⊆ T, (I.rhs - ∑ i ∈ U, (f i : ℤ)).natAbs ≤ R) :
    CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y)
      {I} {⟨I.coeff + ∑ i ∈ T, Finsupp.single i (-(f i : ℤ)), I.rhs - ∑ i ∈ T, (f i : ℤ)⟩} := by
  classical
  let l : List σ := T.toList.filter fun i ↦ 0 < f i
  let terms : List (ℕ × LinIneq σ) := l.map fun i ↦ (f i, boolAxiomNeg i)
  have hl_nodup : l.Nodup := (Finset.nodup_toList T).filter _
  have hmem_l : ∀ i, i ∈ l ↔ i ∈ T ∧ 0 < f i := by
    intro i; simp [l]
  have hht : ∀ p ∈ terms, 0 < p.1 ∧ (p.2 ∈ F ∨ IsBoolAxiom p.2) ∧ CoeffRhsBounded B R p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    exact ⟨((hmem_l i).mp hi).2, Or.inr (isBoolAxiom_boolAxiomNeg i),
      coeffRhsBounded_boolAxiomNeg hB hR i⟩
  have hfold_eval : ∀ (m : List σ), m.Nodup → ∀ (x : σ),
      ((m.map fun i ↦ (f i, boolAxiomNeg i)).map fun p ↦ (p.1 : ℤ) * p.2.coeff x).sum =
        if x ∈ m then -(f x : ℤ) else 0 := by
    intro m hm x
    induction m with
    | nil => simp
    | cons a rest ih =>
      rcases List.nodup_cons.mp hm with ⟨ha, hrest⟩
      simp only [List.map_cons, List.sum_cons, coeff_boolAxiomNeg, Finsupp.single_apply,
        ih hrest, List.mem_cons]
      by_cases hx : x = a
      · subst hx; simp [ha]
      · simp [hx, Ne.symm hx]
  have hfold_rhs : ∀ (m : List σ), m.Nodup →
      ((m.map fun i ↦ (f i, boolAxiomNeg i)).map fun p ↦ (p.1 : ℤ) * p.2.rhs).sum =
        -∑ i ∈ m.toFinset, (f i : ℤ) := by
    intro m hm
    induction m with
    | nil => simp
    | cons a rest ih =>
      rcases List.nodup_cons.mp hm with ⟨ha, hrest⟩
      simp only [List.map_cons, List.sum_cons, rhs_boolAxiomNeg, ih hrest, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using ha)]
      ring
  have hpartial : ∀ k ≤ terms.length,
      CoeffRhsBounded B R ((terms.take k).foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I) := by
    intro k _
    have htake : terms.take k = (l.take k).map fun i ↦ (f i, boolAxiomNeg i) := by
      simp [terms, List.map_take]
    rw [htake]
    have hnd : (l.take k).Nodup := hl_nodup.sublist (List.take_sublist k l)
    refine ⟨(coeffBounded_iff B _).mpr fun x ↦ ?_, ?_⟩
    · rw [foldl_add_smul_coeff, hfold_eval (l.take k) hnd x]
      split_ifs with hx
      · have hxT : x ∈ T := ((hmem_l x).mp (List.mem_of_mem_take hx)).1
        simpa [sub_eq_add_neg] using hEnd x hxT
      · simpa using (coeffBounded_iff B I).mp hI.1 x
    · rw [foldl_add_smul_rhs, hfold_rhs (l.take k) hnd, ← sub_eq_add_neg]
      apply hRhs
      intro x hx
      rw [List.mem_toFinset] at hx
      exact ((hmem_l x).mp (List.mem_of_mem_take hx)).1
  have hl_sum : ∑ i ∈ l.toFinset, (f i : ℤ) = ∑ i ∈ T, (f i : ℤ) := by
    have hsub : l.toFinset ⊆ T := by
      intro x hx; rw [List.mem_toFinset] at hx; exact ((hmem_l x).mp hx).1
    apply Finset.sum_subset hsub
    intro x hxT hxn
    rw [List.mem_toFinset, hmem_l] at hxn
    have hnpos : ¬ 0 < f x := fun h ↦ hxn ⟨hxT, h⟩
    have hf0 : f x = 0 := by omega
    simp [hf0]
  have hfinal : terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I =
      ⟨I.coeff + ∑ i ∈ T, Finsupp.single i (-(f i : ℤ)), I.rhs - ∑ i ∈ T, (f i : ℤ)⟩ := by
    ext x
    · rw [foldl_add_smul_coeff, hfold_eval l hl_nodup x, Finsupp.add_apply,
        finset_sum_single_apply]
      by_cases hx : x ∈ T
      · by_cases hpos : 0 < f x
        · simp [hmem_l, hx, hpos]
        · have hf0 : f x = 0 := by omega
          simp [hmem_l, hx, hf0]
      · simp [hmem_l, hx]
    · rw [foldl_add_smul_rhs, hfold_rhs l hl_nodup, hl_sum]; ring
  rw [← hfinal]
  exact lemma_2_1_add_axioms (F := F) (Q := CoeffRhsBounded B R) I terms hI hht hpartial

/-- Helper: applying an in-place cut rule to a singleton configuration `{I}` in space `≤ 3`. -/
noncomputable def cutSingleton {F : Finset (LinIneq σ)} {Q : LinIneq σ → Prop}
    {I J : LinIneq σ} (hQI : Q I) (hQJ : Q J)
    (s : ℤ) (hs : 0 < s) (hdiv : ∀ x : σ, s ∣ I.coeff x) (hJ : J = I.divCeil s) :
    CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y) {I} {J} := by
  classical
  have hcut : IsCPInference ({I} : Finset (LinIneq σ)) J :=
    IsCPInference.of_cutRule (hJ ▸ IsCutRule.of_divCeil (Finset.mem_singleton_self I) hs hdiv)
  have hM : ∀ X ∈ ({I} : Finset (LinIneq σ)), Q X := by
    intro X hX; simp only [Finset.mem_singleton] at hX; subst hX; exact hQI
  have ht := lemma_2_1_inPlace (F := F) (Q := Q) (M := {I}) (I := I) (J := J) hM hQJ hcut
  have hfin : (by classical exact insert J (({I} : Finset (LinIneq σ)).erase I)) = {J} := by
    ext x; simp
  rw [hfin] at ht
  exact ht.mono Finset.Subset.rfl fun X ⟨hcard, hQ⟩ ↦ ⟨hcard.trans (by simp), hQ⟩

end BoundsAndHelpers

/-! ### 2. Lemma 3.1: Coefficient Reduction to a Clause Inequality -/

section Lemma31

variable {σ : Type*}

/-- **Lemma 3.1 (trace form with explicit coefficient and RHS bounds)**:
Given disjoint sets `S T : Finset σ`, coefficients `lam : σ → ℕ`, and `b : ℕ` with `1 ≤ b`,
let $I$ be $\sum_{i \in S} \lambda_i x_i + \sum_{i \in T} \lambda_i (1 - x_i) \ge b$.
For any `c : ℕ` with `b ≤ c` and `∀ i ∈ S ∪ T, lam i ≤ c`, we replace `{I}` by
`{clauseToLinIneq S T}` in space `≤ 3`, maintaining coefficient bound `c` and RHS bound
`b + T.card * c + 1`. -/
noncomputable def lemma_3_1_trace [DecidableEq σ] {F : Finset (LinIneq σ)}
    {S T : Finset σ} (hdisj : Disjoint S T) (lam : σ → ℕ) {b c : ℕ}
    (hb : 1 ≤ b) (hbc : b ≤ c) (hlam : ∀ i ∈ S ∪ T, lam i ≤ c) :
    CPTrace F
      (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffBounded c Y ∧ Y.rhs.natAbs ≤ b + T.card * c + 1)
      {⟨(∑ i ∈ S, Finsupp.single i (lam i : ℤ)) + (∑ i ∈ T, Finsupp.single i (-(lam i : ℤ))),
        (b : ℤ) - ∑ i ∈ T, (lam i : ℤ)⟩}
      {clauseToLinIneq S T} := by
  classical
  set R : ℕ := b + T.card * c + 1
  have hc1 : 1 ≤ c := hb.trans hbc
  have hR1 : 1 ≤ R := Nat.le_add_left 1 _
  let I₀ : LinIneq σ :=
    ⟨(∑ i ∈ S, Finsupp.single i (lam i : ℤ)) + (∑ i ∈ T, Finsupp.single i (-(lam i : ℤ))),
      (b : ℤ) - ∑ i ∈ T, (lam i : ℤ)⟩
  have hsumT_le : ∑ i ∈ T, (lam i : ℤ) ≤ (T.card : ℤ) * (c : ℤ) := by
    calc ∑ i ∈ T, (lam i : ℤ)
        ≤ ∑ _i ∈ T, (c : ℤ) :=
          Finset.sum_le_sum fun i hi ↦ by
            exact_mod_cast hlam i (Finset.mem_union_right S hi)
      _ = (T.card : ℤ) * (c : ℤ) := by simp
  have hI₀_coeff : ∀ x : σ, I₀.coeff x =
      if x ∈ S then (lam x : ℤ) else if x ∈ T then -(lam x : ℤ) else 0 := by
    intro x
    simp only [I₀, Finsupp.add_apply, finset_sum_single_apply]
    by_cases hxS : x ∈ S
    · have hxT : x ∉ T := Finset.disjoint_left.mp hdisj hxS
      simp [hxS, hxT]
    · simp [hxS]
  have hQI₀ : CoeffRhsBounded c R I₀ := by
    refine ⟨(coeffBounded_iff c I₀).mpr fun x ↦ ?_, ?_⟩
    · rw [hI₀_coeff x]
      split_ifs with hxS hxT
      · simpa using hlam x (Finset.mem_union_left T hxS)
      · simpa using hlam x (Finset.mem_union_right S hxT)
      · simp
    · have hsum_nn : 0 ≤ ∑ i ∈ T, (lam i : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
      have hr : I₀.rhs = (b : ℤ) - ∑ i ∈ T, (lam i : ℤ) := rfl
      rw [hr]; dsimp [R]; omega
  -- Step 1: add `(c - lam i) • boolAxiomPos i` for `i ∈ S`.
  have hEnd1 : ∀ i ∈ S, (I₀.coeff i + ((c - lam i : ℕ) : ℤ)).natAbs ≤ c := by
    intro i hi
    have hli : lam i ≤ c := hlam i (Finset.mem_union_left T hi)
    rw [hI₀_coeff i, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hsum : (lam i : ℤ) + ((c - lam i : ℕ) : ℤ) = (c : ℤ) := by omega
    rw [hsum]; simp
  let t1 := addPosBoolAxioms (F := F) hc1 I₀ S (fun i ↦ c - lam i) hQI₀ hEnd1
  set I₁ : LinIneq σ :=
    ⟨I₀.coeff + ∑ i ∈ S, Finsupp.single i ((c - lam i : ℕ) : ℤ), I₀.rhs⟩
  have hI₁_coeff : ∀ x : σ, I₁.coeff x =
      if x ∈ S then (c : ℤ) else if x ∈ T then -(lam x : ℤ) else 0 := by
    intro x
    simp only [I₁, Finsupp.add_apply, hI₀_coeff x, finset_sum_single_apply]
    split_ifs with hxS hxT
    · have hli : lam x ≤ c := hlam x (Finset.mem_union_left T hxS)
      omega
    · omega
    · simp
  have hQI₁ : CoeffRhsBounded c R I₁ := by
    refine ⟨(coeffBounded_iff c I₁).mpr fun x ↦ ?_, hQI₀.2⟩
    rw [hI₁_coeff x]
    split_ifs with hxS hxT
    · simp
    · simpa using hlam x (Finset.mem_union_right S hxT)
    · simp
  -- Step 2: add `(c - lam i) • boolAxiomNeg i` for `i ∈ T`.
  have hEnd2 : ∀ i ∈ T, (I₁.coeff i - ((c - lam i : ℕ) : ℤ)).natAbs ≤ c := by
    intro i hi
    have hiS : i ∉ S := Finset.disjoint_right.mp hdisj hi
    have hli : lam i ≤ c := hlam i (Finset.mem_union_right S hi)
    rw [hI₁_coeff i, ite_eq_right_iff.mpr fun h ↦ absurd h hiS,
      ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hsub : -(lam i : ℤ) - ((c - lam i : ℕ) : ℤ) = -(c : ℤ) := by omega
    rw [hsub]; simp
  have hRhs2 : ∀ U ⊆ T, (I₁.rhs - ∑ i ∈ U, ((c - lam i : ℕ) : ℤ)).natAbs ≤ R := by
    intro U hUT
    have hU_nn : 0 ≤ ∑ i ∈ U, ((c - lam i : ℕ) : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hsum_comb :
        (∑ i ∈ T, (lam i : ℤ)) + ∑ i ∈ U, ((c - lam i : ℕ) : ℤ) ≤ (T.card : ℤ) * (c : ℤ) := by
      have hsplit : ∑ i ∈ T, (lam i : ℤ) =
          (∑ i ∈ U, (lam i : ℤ)) + ∑ i ∈ T \ U, (lam i : ℤ) :=
        (Finset.sum_sdiff hUT).symm.trans (add_comm _ _)
      rw [hsplit, add_assoc, add_comm (∑ i ∈ T \ U, _), ← add_assoc, ← Finset.sum_add_distrib]
      have h1 : ∑ i ∈ U, ((lam i : ℤ) + ((c - lam i : ℕ) : ℤ)) = ∑ _i ∈ U, (c : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hli : lam i ≤ c := hlam i (Finset.mem_union_right S (hUT hi))
        omega
      have h2 : ∑ i ∈ T \ U, (lam i : ℤ) ≤ ∑ _i ∈ T \ U, (c : ℤ) :=
        Finset.sum_le_sum fun i hi ↦ by
          exact_mod_cast hlam i (Finset.mem_union_right S (Finset.mem_sdiff.mp hi).1)
      have h3 : (∑ _i ∈ U, (c : ℤ)) + ∑ _i ∈ T \ U, (c : ℤ) = (T.card : ℤ) * (c : ℤ) := by
        rw [add_comm, Finset.sum_sdiff hUT, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hsumT_nn : 0 ≤ ∑ i ∈ T, (lam i : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hr : I₁.rhs = (b : ℤ) - ∑ i ∈ T, (lam i : ℤ) := rfl
    rw [hr]; dsimp [R]; omega
  let t2 := addNegBoolAxioms (F := F) hc1 hR1 I₁ T (fun i ↦ c - lam i) hQI₁ hEnd2 hRhs2
  set I₂ : LinIneq σ :=
    ⟨I₁.coeff + ∑ i ∈ T, Finsupp.single i (-((c - lam i : ℕ) : ℤ)),
      I₁.rhs - ∑ i ∈ T, ((c - lam i : ℕ) : ℤ)⟩
  have hI₂_coeff : ∀ x : σ, I₂.coeff x =
      if x ∈ S then (c : ℤ) else if x ∈ T then -(c : ℤ) else 0 := by
    intro x
    simp only [I₂, Finsupp.add_apply, hI₁_coeff x, finset_sum_single_apply]
    by_cases hxS : x ∈ S
    · have hxT : x ∉ T := Finset.disjoint_left.mp hdisj hxS
      simp [hxS, hxT]
    · by_cases hxT : x ∈ T
      · have hli : lam x ≤ c := hlam x (Finset.mem_union_right S hxT)
        simp only [hxS, hxT, ↓reduceIte]
        omega
      · simp [hxS, hxT]
  have hI₂_rhs : I₂.rhs = (b : ℤ) - (T.card : ℤ) * (c : ℤ) := by
    have hsum : (∑ i ∈ T, (lam i : ℤ)) + ∑ i ∈ T, ((c - lam i : ℕ) : ℤ) =
        (T.card : ℤ) * (c : ℤ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i ∈ T, ((lam i : ℤ) + ((c - lam i : ℕ) : ℤ))
          = ∑ _i ∈ T, (c : ℤ) := Finset.sum_congr rfl fun i hi ↦ by
              have hli : lam i ≤ c := hlam i (Finset.mem_union_right S hi)
              omega
        _ = (T.card : ℤ) * (c : ℤ) := by simp
    change (b : ℤ) - (∑ i ∈ T, (lam i : ℤ)) - ∑ i ∈ T, ((c - lam i : ℕ) : ℤ) = _
    linarith
  have hQI₂ : CoeffRhsBounded c R I₂ := by
    refine ⟨(coeffBounded_iff c I₂).mpr fun x ↦ ?_, ?_⟩
    · rw [hI₂_coeff x]; split_ifs <;> simp
    · rw [hI₂_rhs]; dsimp [R]; omega
  -- Step 3: apply the cut rule dividing by `c`.
  have hdiv : ∀ x : σ, (c : ℤ) ∣ I₂.coeff x := by
    intro x; rw [hI₂_coeff x]
    split_ifs
    · exact dvd_refl _
    · exact Int.dvd_neg.mpr (dvd_refl _)
    · exact dvd_zero _
  have hcut_eq : clauseToLinIneq S T = I₂.divCeil (c : ℤ) := by
    have hcpos : (0 : ℤ) < (c : ℤ) := by omega
    have hcne : (c : ℤ) ≠ 0 := ne_of_gt hcpos
    ext x
    · rw [clauseToLinIneq_def, LinIneq.coeff_divCeil, hI₂_coeff x]
      simp only [Finsupp.add_apply, finset_sum_single_apply]
      by_cases hxS : x ∈ S
      · have hxT : x ∉ T := Finset.disjoint_left.mp hdisj hxS
        simp [hxS, hxT, Int.ediv_self hcne]
      · by_cases hxT : x ∈ T
        · simp only [hxS, hxT, ↓reduceIte, zero_add]
          rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self hcne]
        · simp [hxS, hxT]
    · rw [clauseToLinIneq_def, LinIneq.rhs_divCeil, hI₂_rhs]
      have hnum : (b : ℤ) - (T.card : ℤ) * (c : ℤ) + (c : ℤ) - 1 =
          ((1 - (T.card : ℤ)) * (c : ℤ)) + ((b : ℤ) - 1) := by ring
      rw [hnum, Int.mul_add_ediv_right _ _ hcne,
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  have hQcl : CoeffRhsBounded c R (clauseToLinIneq S T) := by
    refine ⟨(coeffBounded_iff c _).mpr fun x ↦ ?_, ?_⟩
    · rw [clauseToLinIneq_def]
      simp only [Finsupp.add_apply, finset_sum_single_apply]
      by_cases hxS : x ∈ S
      · have hxT : x ∉ T := Finset.disjoint_left.mp hdisj hxS
        simp [hxS, hxT, hc1]
      · by_cases hxT : x ∈ T
        · simp [hxS, hxT, hc1]
        · simp [hxS, hxT]
    · rw [clauseToLinIneq_def]
      have hTc : T.card ≤ T.card * c := Nat.le_mul_of_pos_right _ hc1
      change (1 - (T.card : ℤ)).natAbs ≤ R
      dsimp [R]; omega
  let t3 := cutSingleton (F := F) (Q := CoeffRhsBounded c R) hQI₂ hQcl (c : ℤ)
    (by omega) hdiv hcut_eq
  exact ((t1.trans t2).trans t3).mono Finset.Subset.rfl fun _ ⟨hc, hY⟩ ↦
    ⟨hc, fun Y hYX ↦ (coeffRhsBounded_iff c R Y).mp (hY Y hYX)⟩

/-- **Lemma 3.1**: From an inequality
$\sum_{i \in S} \lambda_i x_i + \sum_{i \in T} \lambda_i (1 - x_i) \ge b$ with $b \ge 1$
and disjoint $S, T$, we can derive $\sum_{i \in S} x_i + \sum_{i \in T} (1 - x_i) \ge 1$
in inequality space at most `3`. -/
theorem lemma_3_1 {S T : Finset σ} (hdisj : Disjoint S T)
    (lam : σ → ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∃ π : CPSpaceDeriv
      {⟨(∑ i ∈ S, Finsupp.single i (lam i : ℤ)) + (∑ i ∈ T, Finsupp.single i (-(lam i : ℤ))),
        (b : ℤ) - ∑ i ∈ T, (lam i : ℤ)⟩},
      π.Proves (clauseToLinIneq S T) ∧ π.ineqSpace ≤ 3 := by
  classical
  set c : ℕ := max b ((S ∪ T).sup lam)
  have hbc : b ≤ c := le_max_left _ _
  have hlam : ∀ i ∈ S ∪ T, lam i ≤ c := fun i hi ↦
    (Finset.le_sup (f := lam) hi).trans (le_max_right _ _)
  let I₀ : LinIneq σ :=
    ⟨(∑ i ∈ S, Finsupp.single i (lam i : ℤ)) + (∑ i ∈ T, Finsupp.single i (-(lam i : ℤ))),
      (b : ℤ) - ∑ i ∈ T, (lam i : ℤ)⟩
  let t0 : CPTrace ({I₀} : Finset (LinIneq σ)) (fun X ↦ X.card ≤ 3) ∅ {I₀} :=
    CPTrace.single
      (IsCPStep.of_axiom (Finset.mem_singleton_self I₀) (isInsertConfig_empty_singleton I₀))
      (by simp) (by simp)
  let t1 := (lemma_3_1_trace (F := {I₀}) hdisj lam hb hbc hlam).mono Finset.Subset.rfl
    fun _ h ↦ h.1
  let t := t0.trans t1
  exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_proves (Finset.mem_singleton_self _),
    t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h⟩

end Lemma31

end Papers.lipics_ccc_2015_433
