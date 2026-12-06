module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.DFA
public import Papers.arxiv_1512_08168.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# State Complexity of Pangram and Perfect Pangram Languages

Formalization of the two state-complexity propositions in Section 2 of Kazuhiro Inaba,
*Quick Brown Fox in Formal Languages* (`arXiv:1512.08168`, `main.tex:98-115`), using the
Myhill–Nerode framework in `Cslib.Computability.Languages.MyhillNerode` and Mathlib's `DFA`.

## Main definitions

* `pangramDA`: minimal `2 ^ |Σ|`-state DFA (`Cslib.Automata.DA.FinAcc (Finset Σ) Σ`) recognizing
  `P_Σ`.
* `perfectPangramDA`: `(2 ^ |Σ| + 1)`-state DFA (`Cslib.Automata.DA.FinAcc (Option (Finset Σ)) Σ`)
  recognizing `E_Σ`.

## Main results

* `isRegular_pangramLanguage`, `card_nerodeQuotient_pangramLanguage`,
  `pangramDA_isMinimal`, `pangramLanguage_min_dfa_states` (Proposition 2.3, `main.tex:99-102`).
* `isRegular_perfectPangramLanguage`, `card_nerodeQuotient_perfectPangramLanguage`,
  `perfectPangramDA_isMinimal`, `perfectPangramLanguage_min_dfa_states`
  (Proposition 2.4, `main.tex:104-111`, over any nonempty finite alphabet `Σ`), plus empty-alphabet
  counterexample `perfectPangramLanguage_min_dfa_states_empty_counterexample`.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib Cslib.Automata Cslib.Automata.Acceptor

/-! ### Helper: Converting Mathlib `DFA` to Cslib `DA.FinAcc` -/

/-- Convert a Mathlib `DFA α State` into a Cslib `DA.FinAcc State α` preserving the language. -/
def dfaToFinAcc {α State : Type*} (M : DFA α State) : DA.FinAcc State α where
  tr := M.step
  start := M.start
  accept := M.accept

/-- `dfaToFinAcc` recognizes the exact same language as the original Mathlib `DFA`. -/
theorem language_dfaToFinAcc {α State : Type*} (M : DFA α State) :
    language (dfaToFinAcc M) = M.accepts := by
  ext w
  rfl

/-! ### Proposition 2.3: State Complexity of `P_Σ` -/

/-- The subset-tracking DFA recognizing `pangramLanguage α` with state set `Finset α` of size
`2 ^ |α|` (Proposition 2.3, `main.tex:99-102`). -/
def pangramDA (α : Type*) [Fintype α] [DecidableEq α] : DA.FinAcc (Finset α) α where
  tr S a := insert a S
  start := ∅
  accept := {Finset.univ}

/-- Multi-step transition of `pangramDA`: reading `w` from state `S` yields `S ∪ w.toFinset`. -/
theorem pangramDA_mtr {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (w : List α) :
    (pangramDA α).mtr S w = S ∪ w.toFinset := by
  induction w generalizing S with
  | nil => simp [FLTS.mtr]
  | cons a w ih =>
    simp only [FLTS.mtr, List.foldl_cons]
    change (pangramDA α).mtr (insert a S) w = S ∪ (a :: w).toFinset
    rw [ih]
    ext x
    simp

/-- `pangramDA α` recognizes `pangramLanguage α`. -/
theorem pangramDA_language (α : Type*) [Fintype α] [DecidableEq α] :
    language (pangramDA α) = (pangramLanguage α : Language α) := by
  ext w
  change (pangramDA α).mtr ∅ w ∈ ({Finset.univ} : Set (Finset α)) ↔ w ∈ pangramLanguage α
  rw [pangramDA_mtr, Finset.empty_union, Set.mem_singleton_iff, Finset.ext_iff,
    mem_pangramLanguage_iff]
  simp

/-- `P_Σ` is a regular language (Proposition 2.3, `main.tex:100`). -/
theorem isRegular_pangramLanguage (α : Type) [Finite α] :
    Language.IsRegular (pangramLanguage α) := by
  have := Fintype.ofFinite α
  classical
  refine Language.IsRegular.iff_dfa.mpr ⟨Finset α, inferInstance, pangramDA α, ?_⟩
  exact pangramDA_language α

/-- Two words are Nerode-equivalent with respect to `P_Σ` iff they contain the same set of
letters. -/
theorem nerodeCongruence_pangramLanguage_iff {α : Type} [Finite α] [DecidableEq α]
    (x y : List α) :
    (Language.NerodeCongruence (pangramLanguage α)).r x y ↔ x.toFinset = y.toFinset := by
  have := Fintype.ofFinite α
  rw [← pangramDA_language α, Language.da_nerodeCongruence_iff]
  constructor
  · intro h
    ext a
    constructor
    · intro hax
      by_contra hay
      have hz := (h (Finset.univ.erase a).toList).mp
      have h1 : (pangramDA α).mtr ((pangramDA α).mtr (pangramDA α).start x)
          (Finset.univ.erase a).toList ∈ (pangramDA α).accept := by
        change (pangramDA α).mtr ((pangramDA α).mtr ∅ x) (Finset.univ.erase a).toList =
          Finset.univ
        rw [pangramDA_mtr, pangramDA_mtr, Finset.empty_union]
        ext b
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_erase,
          Finset.mem_univ, and_true, iff_true]
        by_cases hba : b = a
        · subst hba; exact Or.inl (List.mem_toFinset.mp hax)
        · exact Or.inr hba
      have h2 := hz h1
      change (pangramDA α).mtr ((pangramDA α).mtr ∅ y) (Finset.univ.erase a).toList =
        Finset.univ at h2
      rw [pangramDA_mtr, pangramDA_mtr, Finset.empty_union] at h2
      have hmem : a ∈ y.toFinset ∪ (Finset.univ.erase a).toList.toFinset := by
        rw [h2]; exact Finset.mem_univ a
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_erase,
        ne_eq, not_true_eq_false, false_and, or_false] at hmem
      exact hay (List.mem_toFinset.mpr hmem)
    · intro hay
      by_contra hax
      have hz := (h (Finset.univ.erase a).toList).mpr
      have h1 : (pangramDA α).mtr ((pangramDA α).mtr (pangramDA α).start y)
          (Finset.univ.erase a).toList ∈ (pangramDA α).accept := by
        change (pangramDA α).mtr ((pangramDA α).mtr ∅ y) (Finset.univ.erase a).toList =
          Finset.univ
        rw [pangramDA_mtr, pangramDA_mtr, Finset.empty_union]
        ext b
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_erase,
          Finset.mem_univ, and_true, iff_true]
        by_cases hba : b = a
        · subst hba; exact Or.inl (List.mem_toFinset.mp hay)
        · exact Or.inr hba
      have h2 := hz h1
      change (pangramDA α).mtr ((pangramDA α).mtr ∅ x) (Finset.univ.erase a).toList =
        Finset.univ at h2
      rw [pangramDA_mtr, pangramDA_mtr, Finset.empty_union] at h2
      have hmem : a ∈ x.toFinset ∪ (Finset.univ.erase a).toList.toFinset := by
        rw [h2]; exact Finset.mem_univ a
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_erase,
        ne_eq, not_true_eq_false, false_and, or_false] at hmem
      exact hax (List.mem_toFinset.mpr hmem)
  · intro hxy z
    change (pangramDA α).mtr ((pangramDA α).mtr ∅ x) z = Finset.univ ↔
      (pangramDA α).mtr ((pangramDA α).mtr ∅ y) z = Finset.univ
    rw [pangramDA_mtr, pangramDA_mtr, pangramDA_mtr, pangramDA_mtr,
      Finset.empty_union, Finset.empty_union, hxy]

/-- The Myhill–Nerode quotient of `P_Σ` has exact cardinality `2 ^ |Σ|`
(Proposition 2.3, `main.tex:101`). -/
theorem card_nerodeQuotient_pangramLanguage (α : Type) [Fintype α] :
    Nat.card (Language.NerodeQuotient (pangramLanguage α)) = 2 ^ Fintype.card α := by
  classical
  let e : Language.NerodeQuotient (pangramLanguage α) ≃ Finset α :=
    { toFun := Quotient.lift List.toFinset (fun _ _ h =>
        (nerodeCongruence_pangramLanguage_iff _ _).mp h)
      invFun := fun S => ⟦S.toList⟧
      left_inv := fun q => Quotient.inductionOn q fun x => by
        apply Quotient.sound
        exact (nerodeCongruence_pangramLanguage_iff _ _).mpr (by ext a; simp)
      right_inv := fun S => by
        ext a
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset]

/-- `pangramDA α` is a minimal DFA for `P_Σ` (Proposition 2.3, `main.tex:101`). -/
theorem pangramDA_isMinimal (α : Type) [Fintype α] [DecidableEq α] :
    (pangramDA α).IsMinimalAutomaton (pangramLanguage α) := by
  refine ⟨pangramDA_language α, ?_⟩
  rw [card_nerodeQuotient_pangramLanguage, Nat.card_eq_fintype_card, Fintype.card_finset]

/-- Every finite DFA recognizing `P_Σ` has at least `2 ^ |Σ|` states, and every minimal DFA
recognizing `P_Σ` has exactly `2 ^ |Σ|` states (Proposition 2.3, `main.tex:99-102`). -/
theorem pangramLanguage_min_dfa_states (α : Type) [Fintype α] :
    (∀ (State : Type) [Finite State] (M : DA.FinAcc State α),
      language M = (pangramLanguage α : Language α) → 2 ^ Fintype.card α ≤ Nat.card State) ∧
    (∀ (State : Type) [Finite State] (M : DA.FinAcc State α),
      M.IsMinimalAutomaton (pangramLanguage α) → Nat.card State = 2 ^ Fintype.card α) := by
  refine ⟨fun State _ M hM => ?_, fun State _ M hM => ?_⟩
  · have hmin := Language.dfa_num_state_min (M := M)
    rw [hM, card_nerodeQuotient_pangramLanguage] at hmin
    exact hmin
  · rw [hM.2, card_nerodeQuotient_pangramLanguage]

/-- Mathlib `DFA` state-complexity lower bound for `P_Σ` (Proposition 2.3, `main.tex:101`). -/
theorem pangramLanguage_mathlib_dfa_states {α State : Type} [Fintype α] [Finite State]
    (M : DFA α State) (hM : M.accepts = (pangramLanguage α : Language α)) :
    2 ^ Fintype.card α ≤ Nat.card State :=
  (pangramLanguage_min_dfa_states α).1 State (dfaToFinAcc M)
    ((language_dfaToFinAcc M).trans hM)

/-! ### Proposition 2.4: State Complexity of `E_Σ` -/

/-- The `(2 ^ |Σ| + 1)`-state DFA recognizing `perfectPangramLanguage α`, with `some S` tracking
the duplicate-free letter set `S ⊆ α` seen so far and `none` as the dead sink state entered on
any repeated letter (Proposition 2.4, `main.tex:104-111`). -/
def perfectPangramDA (α : Type*) [Fintype α] [DecidableEq α] :
    DA.FinAcc (Option (Finset α)) α where
  tr
    | some S, a => if a ∈ S then none else some (insert a S)
    | none, _ => none
  start := some ∅
  accept := {some Finset.univ}

/-- Reading any word from the dead state `none` stays in `none`. -/
theorem perfectPangramDA_mtr_none {α : Type*} [Fintype α] [DecidableEq α] (w : List α) :
    (perfectPangramDA α).mtr none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- Multi-step transition of `perfectPangramDA` from `some S`. -/
theorem perfectPangramDA_mtr_some {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (w : List α) :
    (perfectPangramDA α).mtr (some S) w =
      if w.Nodup ∧ Disjoint S w.toFinset then some (S ∪ w.toFinset) else none := by
  induction w generalizing S with
  | nil => simp [FLTS.mtr]
  | cons a w ih =>
    simp only [FLTS.mtr, List.foldl_cons]
    by_cases ha : a ∈ S
    · have htr : (perfectPangramDA α).tr (some S) a = none := by
        simp [perfectPangramDA, ha]
      change (perfectPangramDA α).mtr ((perfectPangramDA α).tr (some S) a) w = _
      rw [htr, perfectPangramDA_mtr_none]
      simp [ha]
    · have htr : (perfectPangramDA α).tr (some S) a = some (insert a S) := by
        simp [perfectPangramDA, ha]
      change (perfectPangramDA α).mtr ((perfectPangramDA α).tr (some S) a) w = _
      rw [htr, ih]
      have hiff : (w.Nodup ∧ Disjoint (insert a S) w.toFinset) ↔
          ((a :: w).Nodup ∧ Disjoint S (a :: w).toFinset) := by
        rw [List.nodup_cons, List.toFinset_cons, Finset.disjoint_insert_left,
          Finset.disjoint_insert_right, List.mem_toFinset]
        tauto
      by_cases h : w.Nodup ∧ Disjoint (insert a S) w.toFinset
      · simp only [h, hiff.mp h]
        congr 1
        ext x
        simp
      · simp only [h, mt hiff.mpr h, ↓reduceIte]

/-- `perfectPangramDA α` recognizes `perfectPangramLanguage α`. -/
theorem perfectPangramDA_language (α : Type*) [Fintype α] [DecidableEq α] :
    language (perfectPangramDA α) = (perfectPangramLanguage α : Language α) := by
  ext w
  change (perfectPangramDA α).mtr (some ∅) w ∈ ({some Finset.univ} : Set (Option (Finset α))) ↔
    w ∈ perfectPangramLanguage α
  rw [perfectPangramDA_mtr_some, mem_perfectPangramLanguage_iff]
  simp only [Finset.disjoint_empty_left, and_true, Finset.empty_union, Set.mem_singleton_iff]
  split_ifs with hnd
  · simp only [Option.some.injEq, Finset.ext_iff, List.mem_toFinset, Finset.mem_univ, iff_true]
    exact ⟨fun hall => ⟨hnd, hall⟩, fun hw => hw.2⟩
  · simp only [false_iff]
    exact fun hw => hnd hw.1

/-- `E_Σ` is a regular language (Proposition 2.4, `main.tex:105`). -/
theorem isRegular_perfectPangramLanguage (α : Type) [Finite α] :
    Language.IsRegular (perfectPangramLanguage α) := by
  have := Fintype.ofFinite α
  classical
  refine Language.IsRegular.iff_dfa.mpr ⟨Option (Finset α), inferInstance, perfectPangramDA α, ?_⟩
  exact perfectPangramDA_language α

/-- Canonical state reached by a word in `perfectPangramDA`. -/
def perfectState {α : Type*} [DecidableEq α] (w : List α) : Option (Finset α) :=
  if w.Nodup then some w.toFinset else none

/-- Two words are Nerode-equivalent with respect to `E_Σ` iff they reach the same state in
`perfectPangramDA α` (valid letter set `some S` if duplicate-free, `none` if repeated). -/
theorem nerodeCongruence_perfectPangramLanguage_iff {α : Type} [Finite α] [DecidableEq α]
    (x y : List α) :
    (Language.NerodeCongruence (perfectPangramLanguage α)).r x y ↔
      perfectState x = perfectState y := by
  have := Fintype.ofFinite α
  rw [← perfectPangramDA_language α, Language.da_nerodeCongruence_iff]
  have hst : ∀ u : List α, (perfectPangramDA α).mtr (perfectPangramDA α).start u =
      perfectState u := fun u => by
    change (perfectPangramDA α).mtr (some ∅) u = perfectState u
    rw [perfectPangramDA_mtr_some]
    simp [perfectState]
  simp only [hst]
  constructor
  · intro h
    cases hx : perfectState x with
    | none =>
      cases hy : perfectState y with
      | none => rfl
      | some Sy =>
        have hcomp : (perfectPangramDA α).mtr (some Sy) (Finset.univ \ Sy).toList ∈
            (perfectPangramDA α).accept := by
          change (perfectPangramDA α).mtr (some Sy) (Finset.univ \ Sy).toList = some Finset.univ
          rw [perfectPangramDA_mtr_some]
          have hnd : (Finset.univ \ Sy).toList.Nodup := Finset.nodup_toList _
          have hdisj : Disjoint Sy (Finset.univ \ Sy).toList.toFinset := by
            rw [Finset.toList_toFinset]
            exact Finset.disjoint_sdiff
          simp only [hnd, hdisj, and_self, ↓reduceIte]
          congr 1
          rw [Finset.toList_toFinset]
          ext a
          simp
        have hnone := (h (Finset.univ \ Sy).toList).mpr (by rw [hy]; exact hcomp)
        rw [hx, perfectPangramDA_mtr_none] at hnone
        exact absurd hnone (by simp [perfectPangramDA])
    | some Sx =>
      cases hy : perfectState y with
      | none =>
        have hcomp : (perfectPangramDA α).mtr (some Sx) (Finset.univ \ Sx).toList ∈
            (perfectPangramDA α).accept := by
          change (perfectPangramDA α).mtr (some Sx) (Finset.univ \ Sx).toList = some Finset.univ
          rw [perfectPangramDA_mtr_some]
          have hnd : (Finset.univ \ Sx).toList.Nodup := Finset.nodup_toList _
          have hdisj : Disjoint Sx (Finset.univ \ Sx).toList.toFinset := by
            rw [Finset.toList_toFinset]
            exact Finset.disjoint_sdiff
          simp only [hnd, hdisj, and_self, ↓reduceIte]
          congr 1
          rw [Finset.toList_toFinset]
          ext a
          simp
        have hnone := (h (Finset.univ \ Sx).toList).mp (by rw [hx]; exact hcomp)
        rw [hy, perfectPangramDA_mtr_none] at hnone
        exact absurd hnone (by simp [perfectPangramDA])
      | some Sy =>
        congr 1
        have hcomp : (perfectPangramDA α).mtr (some Sx) (Finset.univ \ Sx).toList ∈
            (perfectPangramDA α).accept := by
          change (perfectPangramDA α).mtr (some Sx) (Finset.univ \ Sx).toList = some Finset.univ
          rw [perfectPangramDA_mtr_some]
          have hnd : (Finset.univ \ Sx).toList.Nodup := Finset.nodup_toList _
          have hdisj : Disjoint Sx (Finset.univ \ Sx).toList.toFinset := by
            rw [Finset.toList_toFinset]
            exact Finset.disjoint_sdiff
          simp only [hnd, hdisj, and_self, ↓reduceIte]
          congr 1
          rw [Finset.toList_toFinset]
          ext a
          simp
        have hyacc := (h (Finset.univ \ Sx).toList).mp (by rw [hx]; exact hcomp)
        rw [hy] at hyacc
        change (perfectPangramDA α).mtr (some Sy) (Finset.univ \ Sx).toList = some Finset.univ
          at hyacc
        rw [perfectPangramDA_mtr_some] at hyacc
        split_ifs at hyacc with hcond
        obtain ⟨_, hdisj⟩ := hcond
        rw [Finset.toList_toFinset] at hdisj hyacc
        have hunion : Sy ∪ (Finset.univ \ Sx) = Finset.univ := Option.some.inj hyacc
        ext a
        constructor
        · intro hax
          have ha_mem : a ∈ Sy ∪ (Finset.univ \ Sx) := by rw [hunion]; exact Finset.mem_univ a
          rw [Finset.mem_union, Finset.mem_sdiff] at ha_mem
          exact ha_mem.resolve_right fun hnot => hnot.2 hax
        · intro hay
          by_contra hax
          exact Finset.disjoint_left.mp hdisj hay (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hax⟩)
  · intro hxy z
    rw [hxy]

/-- Over a nonempty finite alphabet `α`, the Myhill–Nerode quotient of `E_Σ` has exact cardinality
`2 ^ |Σ| + 1` (Proposition 2.4, `main.tex:106`). -/
theorem card_nerodeQuotient_perfectPangramLanguage (α : Type) [Fintype α] [Nonempty α] :
    Nat.card (Language.NerodeQuotient (perfectPangramLanguage α)) = 2 ^ Fintype.card α + 1 := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hdup : perfectState [a₀, a₀] = none := by simp [perfectState]
  let e : Language.NerodeQuotient (perfectPangramLanguage α) ≃ Option (Finset α) :=
    { toFun := Quotient.lift perfectState (fun _ _ h =>
        (nerodeCongruence_perfectPangramLanguage_iff _ _).mp h)
      invFun := fun
        | some S => ⟦S.toList⟧
        | none => ⟦[a₀, a₀]⟧
      left_inv := fun q => Quotient.inductionOn q fun x => by
        dsimp only [Quotient.lift_mk]
        cases hx : perfectState x with
        | none =>
          exact Quotient.sound
            ((nerodeCongruence_perfectPangramLanguage_iff _ _).mpr (by rw [hx, hdup]))
        | some S =>
          exact Quotient.sound ((nerodeCongruence_perfectPangramLanguage_iff _ _).mpr (by
            rw [hx]; simp [perfectState, Finset.nodup_toList]))
      right_inv := fun o => by
        cases o with
        | none => exact hdup
        | some S =>
          simp only [Quotient.lift_mk, perfectState, Finset.nodup_toList, ↓reduceIte,
            Finset.toList_toFinset] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_finset]

/-- Over an empty alphabet, `E_∅ = {[]}` has only `1` Myhill–Nerode equivalence class. -/
theorem card_nerodeQuotient_perfectPangramLanguage_of_isEmpty (α : Type) [IsEmpty α] :
    Nat.card (Language.NerodeQuotient (perfectPangramLanguage α)) = 1 := by
  have hsub : Subsingleton (Language.NerodeQuotient (perfectPangramLanguage α)) := by
    refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y => ?_⟩
    have hx : x = [] := List.eq_nil_iff_forall_not_mem.mpr fun a => isEmptyElim a
    have hy : y = [] := List.eq_nil_iff_forall_not_mem.mpr fun a => isEmptyElim a
    subst hx; subst hy; rfl
  have hne : Nonempty (Language.NerodeQuotient (perfectPangramLanguage α)) := ⟨⟦[]⟧⟩
  exact Nat.card_unique

/-- Counterexample at `Σ = Empty` to the unguarded `2 ^ |Σ| + 1` state count in Proposition 2.4
(`main.tex:104-111`): the `1`-state DFA over `Unit` recognizes `E_∅ = {[]}` and is minimal, yet
`1 ≠ 2 ^ 0 + 1 = 2`. -/
theorem perfectPangramLanguage_min_dfa_states_empty_counterexample :
    ∃ (State : Type) (_ : Finite State) (M : DA.FinAcc State Empty),
      M.IsMinimalAutomaton (perfectPangramLanguage Empty) ∧
        Nat.card State ≠ 2 ^ Fintype.card Empty + 1 := by
  let M : DA.FinAcc Unit Empty :=
    { tr := fun _ a => isEmptyElim a
      start := ()
      accept := {()} }
  refine ⟨Unit, inferInstance, M, ⟨?_, ?_⟩, by simp⟩
  · ext w
    have hw : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun a => isEmptyElim a
    subst hw
    change M.mtr () [] ∈ M.accept ↔ [] ∈ perfectPangramLanguage Empty
    rw [mem_perfectPangramLanguage_iff]
    simp [M, FLTS.mtr]
  · rw [card_nerodeQuotient_perfectPangramLanguage_of_isEmpty, Nat.card_eq_fintype_card,
      Fintype.card_unit]

/-- Over a nonempty finite alphabet `α`, `perfectPangramDA α` is a minimal DFA for `E_Σ`
(Proposition 2.4, `main.tex:106`). -/
theorem perfectPangramDA_isMinimal (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    (perfectPangramDA α).IsMinimalAutomaton (perfectPangramLanguage α) := by
  refine ⟨perfectPangramDA_language α, ?_⟩
  rw [card_nerodeQuotient_perfectPangramLanguage, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_finset]

/-- Over a nonempty finite alphabet `α`, every finite DFA recognizing `E_Σ` has at least
`2 ^ |Σ| + 1` states, and every minimal DFA has exact size `2 ^ |Σ| + 1`
(Proposition 2.4, `main.tex:104-111`). -/
theorem perfectPangramLanguage_min_dfa_states (α : Type) [Fintype α] [Nonempty α] :
    (∀ (State : Type) [Finite State] (M : DA.FinAcc State α),
      language M = (perfectPangramLanguage α : Language α) →
        2 ^ Fintype.card α + 1 ≤ Nat.card State) ∧
    (∀ (State : Type) [Finite State] (M : DA.FinAcc State α),
      M.IsMinimalAutomaton (perfectPangramLanguage α) →
        Nat.card State = 2 ^ Fintype.card α + 1) := by
  refine ⟨fun State _ M hM => ?_, fun State _ M hM => ?_⟩
  · have hmin := Language.dfa_num_state_min (M := M)
    rw [hM, card_nerodeQuotient_perfectPangramLanguage] at hmin
    exact hmin
  · rw [hM.2, card_nerodeQuotient_perfectPangramLanguage]

/-- Mathlib `DFA` state-complexity lower bound for `E_Σ` over a nonempty finite alphabet
(Proposition 2.4, `main.tex:106`). -/
theorem perfectPangramLanguage_mathlib_dfa_states {α State : Type} [Fintype α] [Nonempty α]
    [Finite State] (M : DFA α State) (hM : M.accepts = (perfectPangramLanguage α : Language α)) :
    2 ^ Fintype.card α + 1 ≤ Nat.card State :=
  (perfectPangramLanguage_min_dfa_states α).1 State (dfaToFinAcc M)
    ((language_dfaToFinAcc M).trans hM)

end Papers.arxiv_1512_08168
