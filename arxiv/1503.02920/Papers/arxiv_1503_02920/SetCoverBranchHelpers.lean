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

public import Papers.arxiv_1503_02920.SetCoverReduce
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Operations and Base Measure Drops for Set Cover Branching

This module defines the auxiliary branching operations (`pickMaxSet`, `partnerSets`, `twoPartners`,
`bigPartners`, `outElem`, `scTakeMany`, `cleanUnitElem`, `pickCleanElem`, `scBranchStep`) and
establishes their optimality, normalization, frequency-partition, and base Measure-and-Conquer
drop bounds (`scTakeMany_opt`, `scTakeMany_measure`, `cleanUnitElem_spec`, `sc_partition_S0`,
`scBranch_base_drops`) for `SetCoverBranch`.

## Main definitions

* `Papers.arxiv_1503_02920.pickMaxSet`, `partnerSets`, `twoPartners`, `bigPartners`, `outElem`,
  `scTakeMany`, `cleanUnitElem`, `pickCleanElem`, `scBranchStep`.

## Main results

* `Papers.arxiv_1503_02920.scTakeMany_opt`, `scTakeMany_measure`, `cleanUnitElem_spec`.
* `Papers.arxiv_1503_02920.sc_partition_S0`: exact bijection between partner sets and
  frequency-2 elements of `S₀`.
* `Papers.arxiv_1503_02920.scBranch_base_drops`: base Branch 1 and Branch 2 measure-drop bounds.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity

/-! ### Auxiliary branching operations -/

/-- Pick a maximum-size set of cardinality 4 (if any), else cardinality 3 (if any). -/
@[expose] def pickMaxSet (S : SetSystem) : Option (List ℕ) :=
  match S.sets.find? (fun A => decide (A.length = 4)) with
  | some A => some A
  | none => S.sets.find? (fun A => decide (A.length = 3))

theorem pickMaxSet_none_iff {S : SetSystem} (hS : NormalizedSC S) :
    pickMaxSet S = none ↔ ∀ A ∈ S.sets, A.length ≤ 2 := by
  unfold pickMaxSet
  cases h4 : S.sets.find? (fun A => decide (A.length = 4)) with
  | some A =>
    simp only [reduceCtorEq, false_iff, not_forall]
    have hA := List.mem_of_find?_eq_some h4
    have hlen : A.length = 4 := by simpa using List.find?_some h4
    exact ⟨A, hA, by omega⟩
  | none =>
    cases h3 : S.sets.find? (fun A => decide (A.length = 3)) with
    | some A =>
      simp only [reduceCtorEq, false_iff, not_forall]
      have hA := List.mem_of_find?_eq_some h3
      have hlen : A.length = 3 := by simpa using List.find?_some h3
      exact ⟨A, hA, by omega⟩
    | none =>
      simp only [true_iff]
      intro A hA
      have hle4 := (hS.2 A hA).2.1
      have hne4 := List.find?_eq_none.mp h4 A hA
      have hne3 := List.find?_eq_none.mp h3 A hA
      simp only [decide_eq_true_eq] at hne4 hne3
      omega

theorem pickMaxSet_some_spec {S : SetSystem} (hS : NormalizedSC S) {S₀ : List ℕ}
    (h : pickMaxSet S = some S₀) :
    S₀ ∈ S.sets ∧ (S₀.length = 3 ∨ S₀.length = 4) ∧ ∀ B ∈ S.sets, B.length ≤ S₀.length := by
  unfold pickMaxSet at h
  cases h4 : S.sets.find? (fun A => decide (A.length = 4)) with
  | some A =>
    simp only [h4, Option.some.injEq] at h; subst h
    have hA := List.mem_of_find?_eq_some h4
    have hlen : A.length = 4 := by simpa using List.find?_some h4
    exact ⟨hA, Or.inr hlen, fun B hB => hlen ▸ (hS.2 B hB).2.1⟩
  | none =>
    simp only [h4] at h
    have hA := List.mem_of_find?_eq_some h
    have hlen : S₀.length = 3 := by simpa using List.find?_some h
    refine ⟨hA, Or.inl hlen, fun B hB => ?_⟩
    have hle4 := (hS.2 B hB).2.1
    have hne4 := List.find?_eq_none.mp h4 B hB
    simp only [decide_eq_true_eq] at hne4
    omega

/-- All sets in `S.sets.erase S₀` that share a frequency-2 element with `S₀`. -/
@[expose] def partnerSets (S : SetSystem) (S₀ : List ℕ) : List (List ℕ) :=
  (S.sets.erase S₀).filter (fun A =>
    S₀.any (fun e => decide (elemFreq S e = 2) && decide (e ∈ A)))

/-- Partner sets of size 2. -/
@[expose] def twoPartners (S : SetSystem) (S₀ : List ℕ) : List (List ℕ) :=
  (partnerSets S S₀).filter (fun A => decide (A.length = 2))

/-- Partner sets of size `≥ 3`. -/
@[expose] def bigPartners (S : SetSystem) (S₀ : List ℕ) : List (List ℕ) :=
  (partnerSets S S₀).filter (fun A => decide (3 ≤ A.length))

/-- The element of a size-2 partner set `A` lying outside `S₀`. -/
@[expose] def outElem (S₀ A : List ℕ) : ℕ :=
  (A.filter (fun x => decide (x ∉ S₀))).headD 0

/-- Single-pass simultaneous selection of all sets in `L` from `S`. -/
@[expose] def scTakeMany (S : SetSystem) (L : List (List ℕ)) : SetSystem :=
  let covered (e : ℕ) : Bool := L.any (fun A => decide (e ∈ A))
  ⟨S.ground.filter (fun e => !covered e),
   (S.sets.filter (fun B => decide (B ∉ L))).map (fun B => B.filter (fun e => !covered e))⟩

/-- Clean up a unit set `[u]` in `T = scTakeSet S S₀`. -/
@[expose] def cleanUnitElem (T : SetSystem) (u : ℕ) : SetSystem × ℕ :=
  if T.sets.any (fun B => decide (u ∈ B) && decide (2 ≤ B.length)) then
    let T1 : SetSystem := ⟨T.ground, T.sets.filter (· ≠ [u])⟩
    if elemFreq T1 u = 1 then
      match T1.sets.find? (fun B => decide (u ∈ B)) with
      | some B => (scTakeSet T1 B, 1)
      | none => (T1, 0)
    else (T1, 0)
  else
    (scTakeSet T [u], 1)

/-- Pick the best outside element `u*` of `twoPartners S S₀` to clean in Branch 1. -/
@[expose] def pickCleanElem (S : SetSystem) (S₀ : List ℕ) : Option ℕ :=
  let twos := twoPartners S S₀
  let bigs := bigPartners S S₀
  let us := twos.map (outElem S₀)
  match us.find? (fun u => decide (3 ≤ elemFreq S u)) with
  | some u => some u
  | none =>
    match us.find? (fun u =>
        (S.sets.filter (fun B => decide (u ∈ B) && decide (B ∉ twos))).all
          (fun B => decide (B ∉ bigs))) with
    | some u => some u
    | none => us.head?

/-- Exact 2-way Measure-and-Conquer branching step on a chosen max-size set `S₀`:
Branch 1 takes `S₀` (and cleans one outside element `u*` if any size-2 partner exists);
Branch 2 discards `S₀` and forces all partner sets of frequency-2 elements of `S₀`. -/
@[expose] def scBranchStep (S : SetSystem) (S₀ : List ℕ) :
    (SetSystem × ℕ) × (SetSystem × ℕ) :=
  let T1a := scTakeSet S S₀
  let b1 : SetSystem × ℕ :=
    match pickCleanElem S S₀ with
    | none => (T1a, 1)
    | some u =>
      let res := cleanUnitElem T1a u
      (res.1, 1 + res.2)
  let ps := partnerSets S S₀
  let T2 := scTakeMany (scDropSet S S₀) ps
  (b1, (T2, ps.length))

/-! ### Helper lemmas for lists, `scTakeMany`, and `cleanUnitElem` -/

theorem sc_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] <;> omega

theorem sc_list_sum_map_sub_add {α : Type*} (l : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ l, g x ≤ f x) :
    (l.map g).sum + (l.map (fun x => f x - g x)).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a List.mem_cons_self
    have h2 := ih fun x hx => hle x (List.mem_cons_of_mem _ hx)
    omega

theorem sc_list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a List.mem_cons_self
    have h2 := ih fun x hx => hle x (List.mem_cons_of_mem _ hx)
    omega

theorem sc_list_sum_filter_split {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons] <;> omega

theorem scMaxElem_filter_le_general (S : SetSystem) (p : ℕ → Bool) :
    scMaxElem ⟨S.ground.filter p, []⟩ ≤ scMaxElem S := by
  rw [scMaxElem_eq_foldl]
  dsimp only
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ scMaxElem S →
      (∀ e ∈ l, e ≤ scMaxElem S) → l.foldl max acc ≤ scMaxElem S := fun l => by
    induction l with
    | nil => intro acc h _; exact h
    | cons x r ih =>
      intro acc h hall
      simp only [List.foldl_cons]
      exact ih (max acc x) (Nat.max_le.mpr ⟨h, hall x List.mem_cons_self⟩)
        fun e he => hall e (List.mem_cons_of_mem _ he)
  exact haux (S.ground.filter p) 0 (Nat.zero_le _) fun e he =>
    le_scMaxElem (List.mem_of_mem_filter he)

theorem scTakeMany_normalized {S : SetSystem} (hS : NormalizedSC S) (L : List (List ℕ)) :
    NormalizedSC (scTakeMany S L) := by
  refine ⟨hS.1.filter _, fun B hB => ?_⟩
  obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
  obtain ⟨hnd, hlen, hsub⟩ := hS.2 B₀ (List.mem_of_mem_filter hB₀)
  refine ⟨hnd.filter _, (List.length_filter_le _ _).trans hlen, fun e he => ?_⟩
  have hf := List.mem_filter.mp he
  exact List.mem_filter.mpr ⟨hsub e hf.1, hf.2⟩

theorem scTakeMany_opt {S : SetSystem} {L : List (List ℕ)}
    (hLnd : L.Nodup) (hLsub : ∀ A ∈ L, A ∈ S.sets)
    (hforced : ∀ A ∈ L, ∃ e ∈ S.ground, e ∈ A ∧ ∀ B ∈ S.sets, e ∈ B → B = A) :
    scOpt S = (scOpt (scTakeMany S L)).map (· + L.length) := by
  let covered (e : ℕ) : Bool := L.any (fun A => decide (e ∈ A))
  apply scOpt_eq_map_add
  · intro sub ⟨hsub, hcov⟩
    have hL_in : ∀ A ∈ L, A ∈ sub := fun A hAL => by
      obtain ⟨e, heG, _, huniq⟩ := hforced A hAL
      obtain ⟨B, hBsub, heB⟩ := hcov e heG
      exact (huniq B (hsub B hBsub) heB) ▸ hBsub
    let rest := sub.filter (fun B => decide (B ∉ L))
    have hlen : rest.length + L.length ≤ sub.length := by
      have hsplit := sc_length_filter_add_not sub (fun B => decide (B ∈ L))
      have hnot : sub.filter (fun B => !decide (B ∈ L)) = rest := by
        apply List.filter_congr; intro B _; by_cases h : B ∈ L <;> simp [h]
      rw [hnot] at hsplit
      have hge : L.length ≤ (sub.filter (fun B => decide (B ∈ L))).length := by
        have hsubF : L.toFinset ⊆ (sub.filter (fun B => decide (B ∈ L))).toFinset := fun A hA => by
          have hAL := List.mem_toFinset.mp hA
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hL_in A hAL, decide_eq_true hAL⟩)
        have hcard := Finset.card_le_card hsubF
        rw [List.toFinset_card_of_nodup hLnd] at hcard
        exact hcard.trans (List.toFinset_card_le _)
      omega
    refine ⟨rest.map (fun B => B.filter (fun e => !covered e)),
      ⟨fun X hX => ?_, fun u hu => ?_⟩, by simp only [List.length_map]; omega⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
      have hf := List.mem_filter.mp hB
      exact List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hsub B hf.1, hf.2⟩, rfl⟩
    · have hf := List.mem_filter.mp hu
      have huncov : covered u = false := by
        have h2 : !covered u = true := hf.2
        cases hc : covered u
        · rfl
        · rw [hc] at h2; simp at h2
      obtain ⟨B, hBsub, huB⟩ := hcov u hf.1
      have hBnot : B ∉ L := fun hBL => by
        have ht : covered u = true := List.any_eq_true.mpr ⟨B, hBL, decide_eq_true huB⟩
        rw [ht] at huncov; contradiction
      exact ⟨B.filter (fun e => !covered e),
        List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true hBnot⟩, rfl⟩,
        List.mem_filter.mpr ⟨huB, hf.2⟩⟩
  · intro sub' ⟨hsub', hcov'⟩
    classical
    let lift : List ℕ → List ℕ := fun X =>
      if h : ∃ B ∈ S.sets.filter (fun B => decide (B ∉ L)),
          B.filter (fun e => !covered e) = X then h.choose else []
    have hspec : ∀ X ∈ sub', lift X ∈ S.sets.filter (fun B => decide (B ∉ L)) ∧
        (lift X).filter (fun e => !covered e) = X := fun X hX => by
      have hex : ∃ B ∈ S.sets.filter (fun B => decide (B ∉ L)),
          B.filter (fun e => !covered e) = X := List.mem_map.mp (hsub' X hX)
      simp only [lift, hex, ↓reduceDIte]
      exact hex.choose_spec
    refine ⟨L ++ sub'.map lift, ⟨fun B hB => ?_, fun u hu => ?_⟩,
      by simp only [List.length_append, List.length_map]; omega⟩
    · rcases List.mem_append.mp hB with hBL | hBr
      · exact hLsub B hBL
      · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hBr
        exact List.mem_of_mem_filter (hspec X hX).1
    · by_cases hcu : covered u = true
      · obtain ⟨A, hAL, huA⟩ := List.any_eq_true.mp hcu
        exact ⟨A, List.mem_append_left _ hAL, decide_eq_true_eq.mp huA⟩
      · have hcu' : !covered u = true := by cases h : covered u <;> simp_all
        obtain ⟨X, hX, huX⟩ := hcov' u (List.mem_filter.mpr ⟨hu, hcu'⟩)
        rw [← (hspec X hX).2] at huX
        exact ⟨lift X, List.mem_append_right _ (List.mem_map.mpr ⟨X, hX, rfl⟩),
          List.mem_of_mem_filter huX⟩

theorem scTakeMany_measure {S : SetSystem} (L : List (List ℕ)) :
    let covered (e : ℕ) : Bool := L.any (fun A => decide (e ∈ A))
    scMeasure (scTakeMany S L) +
      ((S.ground.filter covered).map (fun e => elemWeight (elemFreq S e))).sum +
      ((S.sets.filter (fun B => decide (B ∈ L))).map (fun B => setWeight B.length)).sum +
      ((S.sets.filter (fun B => decide (B ∉ L))).map (fun B =>
        setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)).sum ≤
      scMeasure S := by
  intro covered
  have hfreq_le : ∀ x ∈ S.ground.filter (fun e => !covered e),
      elemFreq (scTakeMany S L) x ≤ elemFreq S x := fun x hx => by
    have hxn : !covered x = true := (List.mem_filter.mp hx).2
    rw [elemFreq_eq_countP]; unfold scTakeMany
    dsimp only
    rw [List.countP_map]
    have hmap : (S.sets.filter (fun B => decide (B ∉ L))).countP
        ((fun A => decide (x ∈ A)) ∘ fun B => B.filter (fun e => !covered e)) =
        (S.sets.filter (fun B => decide (B ∉ L))).countP (fun B => decide (x ∈ B)) := by
      congr 1; funext B
      exact decide_eq_decide.mpr ⟨fun h => (List.mem_filter.mp h).1,
        fun h => List.mem_filter.mpr ⟨h, hxn⟩⟩
    rw [hmap]
    exact List.Sublist.countP_le List.filter_sublist
  have hU_split := sc_list_sum_filter_split S.ground covered (fun e => elemWeight (elemFreq S e))
  have hU_rem : ((S.ground.filter (fun e => !covered e)).map
      (fun e => elemWeight (elemFreq (scTakeMany S L) e))).sum ≤
      ((S.ground.filter (fun e => !covered e)).map (fun e => elemWeight (elemFreq S e))).sum :=
    sc_list_sum_map_le _ _ _ fun x hx => elemWeight_mono (hfreq_le x hx)
  have hC_split := sc_list_sum_filter_split S.sets (fun B => decide (B ∈ L))
    (fun B => setWeight B.length)
  have hC_not : S.sets.filter (fun B => !decide (B ∈ L)) =
      S.sets.filter (fun B => decide (B ∉ L)) := by
    apply List.filter_congr; intro B _; by_cases h : B ∈ L <;> simp [h]
  rw [hC_not] at hC_split
  have hC_sub := sc_list_sum_map_sub_add (S.sets.filter (fun B => decide (B ∉ L)))
    (fun B => setWeight B.length)
    (fun B => setWeight (B.filter (fun e => !covered e)).length)
    fun B _ => setWeight_mono (List.length_filter_le _ B)
  have hC_map : (((S.sets.filter (fun B => decide (B ∉ L))).map
      (fun B => B.filter (fun e => !covered e))).map (fun B => setWeight B.length)).sum =
      ((S.sets.filter (fun B => decide (B ∉ L))).map
        (fun B => setWeight (B.filter (fun e => !covered e)).length)).sum := by
    rw [List.map_map]; rfl
  have hsc : scMeasure (scTakeMany S L) =
      ((S.ground.filter (fun e => !covered e)).map
        (fun e => elemWeight (elemFreq (scTakeMany S L) e))).sum +
      (((S.sets.filter (fun B => decide (B ∉ L))).map
        (fun B => B.filter (fun e => !covered e))).map (fun B => setWeight B.length)).sum := rfl
  rw [hsc, hC_map, scMeasure_eq_sum]
  omega

/-- Correctness and exact measure-drop bound for `cleanUnitElem T u`. -/
theorem cleanUnitElem_spec {T : SetSystem} (hT : NormalizedSC T) {u : ℕ}
    (hu : u ∈ T.ground) (hunit : [u] ∈ T.sets) :
    let res := cleanUnitElem T u
    NormalizedSC res.1 ∧
    scOpt T = (scOpt res.1).map (· + res.2) ∧
    res.1.ground.length ≤ T.ground.length ∧
    res.1.sets.length ≤ T.sets.length ∧
    scMaxElem res.1 ≤ scMaxElem T ∧
    (let T1 : SetSystem := ⟨T.ground, T.sets.filter (· ≠ [u])⟩
     scMeasure res.1 + (elemWeight (elemFreq T u) - elemWeight (elemFreq T1 u)) ≤ scMeasure T ∧
     (∀ B ∈ T.sets, u ∈ B → 2 ≤ B.length → elemFreq T1 u = 1 →
       scMeasure res.1 + elemWeight (elemFreq T u) + setWeight B.length ≤ scMeasure T)) := by
  set T1 : SetSystem := ⟨T.ground, T.sets.filter (· ≠ [u])⟩
  have hT1_norm : NormalizedSC T1 := ⟨hT.1, fun B hB => hT.2 B (List.mem_of_mem_filter hB)⟩
  have hT1_freq_other : ∀ x ∈ T.ground, x ≠ u → elemFreq T1 x = elemFreq T x := fun x _ hne => by
    rw [elemFreq_eq_countP]; dsimp only [T1]
    have haux : ∀ l : List (List ℕ),
        (l.filter (· ≠ [u])).countP (fun A => decide (x ∈ A)) =
        l.countP (fun A => decide (x ∈ A)) := fun l => by
      induction l with
      | nil => simp
      | cons A r ih =>
        rw [List.filter_cons, List.countP_cons]
        by_cases hAu : A = [u]
        · subst hAu
          have h1 : decide ([u] ≠ [u]) = false := by simp
          have h2 : decide (x ∈ [u]) = false := decide_eq_false (by simp [hne])
          rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
        · have h1 : decide (A ≠ [u]) = true := decide_eq_true hAu
          rw [h1]; simp only [↓reduceIte, List.countP_cons, ih]
    exact haux T.sets
  have hT1_freq_u_le : elemFreq T1 u ≤ elemFreq T u :=
    List.Sublist.countP_le List.filter_sublist
  have hT1_meas : scMeasure T1 + (elemWeight (elemFreq T u) - elemWeight (elemFreq T1 u)) =
      scMeasure T := by
    have hC_eq : (T1.sets.map (fun A => setWeight A.length)).sum =
        (T.sets.map (fun A => setWeight A.length)).sum := by
      have haux : ∀ l : List (List ℕ),
          ((l.filter (· ≠ [u])).map (fun A => setWeight A.length)).sum =
          (l.map (fun A => setWeight A.length)).sum := fun l => by
        induction l with
        | nil => simp
        | cons A r ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hAu : A = [u]
          · subst hAu
            have h1 : decide ([u] ≠ [u]) = false := by simp
            rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton]
            change _ = 0 + _; omega
          · have h1 : decide (A ≠ [u]) = true := decide_eq_true hAu
            rw [h1]; simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
      exact haux T.sets
    have hp := List.perm_cons_erase hu
    have hU_T : (T.ground.map (fun x => elemWeight (elemFreq T x))).sum =
        elemWeight (elemFreq T u) +
        ((T.ground.erase u).map (fun x => elemWeight (elemFreq T x))).sum := by
      rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons]
    have hU_T1 : (T1.ground.map (fun x => elemWeight (elemFreq T1 x))).sum =
        elemWeight (elemFreq T1 u) +
        ((T.ground.erase u).map (fun x => elemWeight (elemFreq T1 x))).sum := by
      change (T.ground.map _).sum = _
      rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons]
    have hU_rest : ((T.ground.erase u).map (fun x => elemWeight (elemFreq T1 x))).sum =
        ((T.ground.erase u).map (fun x => elemWeight (elemFreq T x))).sum := by
      congr 1; apply List.map_congr_left; intro x hx
      have hne : x ≠ u := fun h => by
        have hnd := hp.nodup_iff.mp hT.1
        rw [List.nodup_cons] at hnd
        exact hnd.1 (h ▸ hx)
      rw [hT1_freq_other x (List.mem_of_mem_erase hx) hne]
    have hmono := elemWeight_mono hT1_freq_u_le
    rw [scMeasure_eq_sum, scMeasure_eq_sum]; omega
  dsimp only
  unfold cleanUnitElem
  by_cases hbig : T.sets.any (fun B => decide (u ∈ B) && decide (2 ≤ B.length)) = true
  · simp only [hbig, ↓reduceIte]
    obtain ⟨B₀, hB₀, hB₀p⟩ := List.any_eq_true.mp hbig
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hB₀p
    have hB₀_ne : B₀ ≠ [u] := fun h => by rw [h] at hB₀p; simp at hB₀p
    have hB₀_T1 : B₀ ∈ T1.sets := List.mem_filter.mpr ⟨hB₀, decide_eq_true hB₀_ne⟩
    have hT1_opt : scOpt T = scOpt T1 := by
      have h0 : scOpt T = (scOpt T1).map (· + 0) := by
        apply scOpt_eq_map_add
        · intro sub ⟨hsub, hcov⟩
          refine ⟨sub.map (fun X => if X = [u] then B₀ else X),
            ⟨fun X hX => ?_, fun e he => ?_⟩, by simp⟩
          · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            split_ifs with hYu
            · exact hB₀_T1
            · exact List.mem_filter.mpr ⟨hsub Y hY, decide_eq_true hYu⟩
          · obtain ⟨Y, hY, heY⟩ := hcov e he
            refine ⟨if Y = [u] then B₀ else Y, List.mem_map.mpr ⟨Y, hY, rfl⟩, ?_⟩
            split_ifs with hYu
            · rw [hYu, List.mem_singleton] at heY; exact heY ▸ hB₀p.1
            · exact heY
        · intro sub' ⟨hsub', hcov'⟩
          exact ⟨sub', ⟨fun X hX => List.mem_of_mem_filter (hsub' X hX), hcov'⟩, by omega⟩
      simpa using h0
    by_cases hf1 : elemFreq T1 u = 1
    · simp only [show elemFreq ⟨T.ground, T.sets.filter (· ≠ [u])⟩ u = 1 from hf1, ↓reduceIte]
      have hf1_ew : elemWeight (elemFreq T1 u) = 0 := by rw [hf1]; rfl
      cases hfB : T1.sets.find? (fun B => decide (u ∈ B)) with
      | none =>
        exfalso
        exact List.find?_eq_none.mp hfB B₀ hB₀_T1 (decide_eq_true hB₀p.1)
      | some B =>
        have hB_T1 := List.mem_of_find?_eq_some hfB
        have huB : u ∈ B := by simpa using List.find?_some hfB
        have huniq : ∀ X ∈ T1.sets.erase B, u ∉ X := fun X hX huX => by
          have hp := List.perm_cons_erase hB_T1
          have hc : elemFreq T1 u = 1 + (T1.sets.erase B).countP (fun Y => decide (u ∈ Y)) := by
            rw [elemFreq_eq_countP, hp.countP_eq, List.countP_cons, decide_eq_true huB]
            simp [Nat.add_comm]
          have hpos : 0 < (T1.sets.erase B).countP (fun Y => decide (u ∈ Y)) :=
            List.countP_pos_iff.mpr ⟨X, hX, decide_eq_true huX⟩
          omega
        have hopt : scOpt T = (scOpt (scTakeSet T1 B)).map (· + 1) := by
          rw [hT1_opt]; exact scTakeSet_opt_of_unique hu hB_T1 huB huniq
        have htake_m := scTakeSet_measure hB_T1
        have hglen : (scTakeSet T1 B).ground.length ≤ T.ground.length :=
          List.length_filter_le _ _
        have hslen : (scTakeSet T1 B).sets.length ≤ T.sets.length := by
          have h1 : (scTakeSet T1 B).sets.length ≤ T1.sets.length := by
            simp only [scTakeSet_sets, List.length_map]; exact List.length_erase_le
          exact h1.trans (List.length_filter_le _ _)
        have hmeq : scMeasure (scTakeSet ⟨T.ground, T.sets.filter (· ≠ [u])⟩ B) =
            scMeasure (scTakeSet T1 B) := rfl
        have hm1 : scMeasure (scTakeSet ⟨T.ground, T.sets.filter (· ≠ [u])⟩ B) +
            (elemWeight (elemFreq T u) - elemWeight (elemFreq T1 u)) ≤ scMeasure T := by
          rw [hmeq]; omega
        refine ⟨scTakeSet_normalized hT1_norm B, hopt, hglen, hslen,
          scMaxElem_takeSet_le T1 B, hm1, fun B' hB' huB' hlenB' _ => ?_⟩
        have hB'_ne : B' ≠ [u] := fun h => by rw [h] at hlenB'; simp at hlenB'
        have hB'_T1 : B' ∈ T1.sets := List.mem_filter.mpr ⟨hB', decide_eq_true hB'_ne⟩
        have hBeq : B' = B := by
          by_contra hne
          exact huniq B' ((List.mem_erase_of_ne hne).mpr hB'_T1) huB'
        subst hBeq; rw [hmeq]; omega
    · simp only [show elemFreq ⟨T.ground, T.sets.filter (· ≠ [u])⟩ u ≠ 1 from hf1, ↓reduceIte]
      have hopt : scOpt T = (scOpt T1).map (· + 0) := by simpa using hT1_opt
      have hmeq : scMeasure ⟨T.ground, T.sets.filter (· ≠ [u])⟩ = scMeasure T1 := rfl
      exact ⟨hT1_norm, hopt, le_rfl, List.length_filter_le _ _, le_rfl,
        by rw [hmeq]; omega, fun _ _ _ _ h1 => absurd h1 hf1⟩
  · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
    have hall_unit : ∀ B ∈ T.sets, u ∈ B → B = [u] := fun B hB huB => by
      have hlen1 : B.length ≤ 1 := by
        by_contra hgt
        have ht : T.sets.any (fun X => decide (u ∈ X) && decide (2 ≤ X.length)) = true :=
          List.any_eq_true.mpr ⟨B, hB, Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true huB, decide_eq_true (by omega)⟩⟩
        rw [ht] at hbig; contradiction
      cases hBl : B with
      | nil => simp [hBl] at huB
      | cons x xr =>
        cases xr with
        | cons _ _ => simp [hBl] at hlen1
        | nil =>
          rw [hBl, List.mem_singleton] at huB; subst huB; rfl
    have hopt : scOpt T = (scOpt (scTakeSet T [u])).map (· + 1) := by
      apply scOpt_eq_map_add
      · intro sub ⟨hsub, hcov⟩
        have hu_in : [u] ∈ sub := by
          obtain ⟨B, hBsub, huB⟩ := hcov u hu
          exact (hall_unit B (hsub B hBsub) huB) ▸ hBsub
        let rest := sub.filter (· ≠ [u])
        have hlen : rest.length + 1 ≤ sub.length := by
          have hp := List.perm_cons_erase hu_in
          have hfl := (hp.filter (· ≠ [u])).length_eq
          rw [List.filter_cons] at hfl
          have hf : decide ([u] ≠ [u]) = false := by simp
          rw [hf] at hfl; simp only [Bool.false_eq_true, ↓reduceIte] at hfl
          have hle := List.length_filter_le (· ≠ [u]) (sub.erase [u])
          have hpl := hp.length_eq; simp only [List.length_cons] at hpl
          change rest.length = _ at hfl; omega
        refine ⟨rest.map (fun B => B.filter (fun e => decide (e ∉ [u]))),
          ⟨fun X hX => ?_, fun e he => ?_⟩, by simp only [List.length_map]; omega⟩
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
          have hf := List.mem_filter.mp hB
          exact List.mem_map.mpr
            ⟨B, (List.mem_erase_of_ne (by simpa using hf.2)).mpr (hsub B hf.1), rfl⟩
        · have hf := List.mem_filter.mp he
          have hene : e ≠ u := by simpa using hf.2
          obtain ⟨B, hBsub, heB⟩ := hcov e hf.1
          have hBne : B ≠ [u] := fun h => hene (by simpa [h] using heB)
          exact ⟨B.filter (fun x => decide (x ∉ [u])),
            List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true hBne⟩, rfl⟩,
            List.mem_filter.mpr ⟨heB, hf.2⟩⟩
      · intro sub' ⟨hsub', hcov'⟩
        classical
        let lift : List ℕ → List ℕ := fun X =>
          if h : ∃ B ∈ T.sets.erase [u], B.filter (fun e => decide (e ∉ [u])) = X
          then h.choose else []
        have hspec : ∀ X ∈ sub', lift X ∈ T.sets.erase [u] ∧
            (lift X).filter (fun e => decide (e ∉ [u])) = X := fun X hX => by
          have hex : ∃ B ∈ T.sets.erase [u], B.filter (fun e => decide (e ∉ [u])) = X :=
            List.mem_map.mp (hsub' X hX)
          simp only [lift, hex, ↓reduceDIte]; exact hex.choose_spec
        refine ⟨[u] :: sub'.map lift, ⟨fun B hB => ?_, fun e he => ?_⟩,
          by simp only [List.length_cons, List.length_map]; omega⟩
        · rcases List.mem_cons.mp hB with rfl | hr
          · exact hunit
          · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hr
            exact List.mem_of_mem_erase (hspec X hX).1
        · by_cases heu : e = u
          · exact ⟨[u], List.mem_cons_self, by simp [heu]⟩
          · obtain ⟨X, hX, heX⟩ := hcov' e (List.mem_filter.mpr ⟨he, by simp [heu]⟩)
            rw [← (hspec X hX).2] at heX
            exact ⟨lift X, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨X, hX, rfl⟩),
              List.mem_of_mem_filter heX⟩
    have htake_m := scTakeSet_measure hunit
    have hu_in_filt : u ∈ T.ground.filter (fun e => decide (e ∈ [u])) :=
      List.mem_filter.mpr ⟨hu, by simp⟩
    have hu_ew_le : elemWeight (elemFreq T u) ≤
        ((T.ground.filter (fun e => decide (e ∈ [u]))).map
          (fun e => elemWeight (elemFreq T e))).sum := by
      have hp := List.perm_cons_erase hu_in_filt
      rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons]; omega
    refine ⟨scTakeSet_normalized hT [u], hopt, List.length_filter_le _ _,
      by simp only [scTakeSet_sets, List.length_map]; exact List.length_erase_le,
      scMaxElem_takeSet_le T [u], by omega, fun B hB huB hlenB _ => ?_⟩
    exfalso
    have hBeq := hall_unit B hB huB
    rw [hBeq] at hlenB; simp at hlenB

/-! ### Structural lemmas for reduced branching -/

theorem setWeight_sub_ge_mul_dwm {s t k : ℕ} (hs : s = 3 ∨ s = 4)
    (ht2 : 2 ≤ t) (hts : t ≤ s) (hkt : k < t) :
    let dwm := if s = 3 then 37 else 16
    k * dwm ≤ setWeight t - setWeight (t - k) := by
  rcases hs with rfl | rfl
  · interval_cases t <;> interval_cases k <;> decide
  · interval_cases t <;> interval_cases k <;> decide

theorem setWeight_drop_one_ge_dwm {s t t' : ℕ} (hs : s = 3 ∨ s = 4)
    (ht2 : 2 ≤ t) (hts : t ≤ s) (hlt : t' < t) :
    let dwm := if s = 3 then 37 else 16
    dwm ≤ setWeight t - setWeight t' := by
  rcases hs with rfl | rfl
  · interval_cases t <;> interval_cases t' <;> decide
  · interval_cases t <;> interval_cases t' <;> decide

/-- Double-counting incidence sum: `∑_{B ∈ C} |B ∩ S₀| = ∑_{e ∈ S₀} countP (e ∈ ·) C`. -/
theorem sum_inter_length_eq_sum_countP (C : List (List ℕ)) (S₀ : List ℕ)
    (hS0nd : S₀.Nodup) (hCnd : ∀ B ∈ C, B.Nodup) :
    (C.map (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)).sum =
      (S₀.map (fun e => C.countP (fun B => decide (e ∈ B)))).sum := by
  induction C with
  | nil => simp
  | cons B r ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun X hX => hCnd X (List.mem_cons_of_mem _ hX))]
    have hBnd : B.Nodup := hCnd B List.mem_cons_self
    have hstep : (S₀.map (fun e => (B :: r).countP (fun X => decide (e ∈ X)))).sum =
        (S₀.filter (fun e => decide (e ∈ B))).length +
        (S₀.map (fun e => r.countP (fun X => decide (e ∈ X)))).sum := by
      clear ih hCnd hBnd hS0nd
      induction S₀ with
      | nil => simp
      | cons e er ihe =>
        rw [List.map_cons, List.sum_cons, List.countP_cons, List.filter_cons,
          List.map_cons, List.sum_cons]
        by_cases heB : e ∈ B
        · rw [decide_eq_true heB]; simp only [↓reduceIte, List.length_cons]; omega
        · rw [decide_eq_false heB]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    rw [hstep]
    have heq : (B.filter (fun e => decide (e ∈ S₀))).length =
        (S₀.filter (fun e => decide (e ∈ B))).length := by
      have hF : (B.filter (fun e => decide (e ∈ S₀))).toFinset =
          (S₀.filter (fun e => decide (e ∈ B))).toFinset := by
        ext e; simp [and_comm]
      rw [← List.toFinset_card_of_nodup (hBnd.filter _), hF,
        List.toFinset_card_of_nodup (hS0nd.filter _)]
    omega

/-- Frequency-bucket partition of `S₀` and exact bijection with `partnerSets S S₀`. -/
theorem sc_partition_S0 {S : SetSystem} (hR : IsSCReduced S)
    {S₀ : List ℕ} (hS₀ : S₀ ∈ S.sets) :
    let ps := partnerSets S S₀
    let twos := twoPartners S S₀
    let bigs := bigPartners S S₀
    let r2_two := twos.length
    let r2_big := bigs.length
    let r3 := S₀.countP (fun e => decide (elemFreq S e = 3))
    let r4 := S₀.countP (fun e => decide (elemFreq S e = 4))
    let r5 := S₀.countP (fun e => decide (elemFreq S e = 5))
    let r6 := S₀.countP (fun e => decide (6 ≤ elemFreq S e))
    ps.Nodup ∧
    (∀ A ∈ ps, ∃ e ∈ S₀, elemFreq S e = 2 ∧ e ∈ A ∧
      ∀ B ∈ S.sets.erase S₀, e ∈ B → B = A) ∧
    (∀ A ∈ ps, ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀, elemFreq S e₁ = 2 → elemFreq S e₂ = 2 →
      e₁ ∈ A → e₂ ∈ A → e₁ = e₂) ∧
    r2_two + r2_big = ps.length ∧
    ps.length = S₀.countP (fun e => decide (elemFreq S e = 2)) ∧
    r2_two + r2_big + r3 + r4 + r5 + r6 = S₀.length ∧
    (∀ A ∈ twos, A.length = 2 ∧ (A.filter (fun e => decide (e ∈ S₀))).length = 1 ∧
      outElem S₀ A ∉ S₀ ∧ outElem S₀ A ∈ A ∧ outElem S₀ A ∈ S.ground) := by
  intro ps twos bigs r2_two r2_big r3 r4 r5 r6
  have hndS : S.sets.Nodup := isSCReduced_nodup_sets hR
  have hS0nd : S₀.Nodup := (hR.1.2 S₀ hS₀).1
  have hS0sub : ∀ e ∈ S₀, e ∈ S.ground := (hR.1.2 S₀ hS₀).2.2
  have hps_nd : ps.Nodup := (hndS.erase S₀).filter _
  have hfreq2_uniq : ∀ e ∈ S₀, elemFreq S e = 2 →
      ∃ A ∈ S.sets.erase S₀, e ∈ A ∧ ∀ B ∈ S.sets.erase S₀, e ∈ B → B = A := fun e he hf2 => by
    have hp := List.perm_cons_erase hS₀
    have hc : (S.sets.erase S₀).countP (fun B => decide (e ∈ B)) = 1 := by
      have : elemFreq S e = 1 + (S.sets.erase S₀).countP (fun B => decide (e ∈ B)) := by
        rw [elemFreq_eq_countP, hp.countP_eq, List.countP_cons, decide_eq_true he]
        simp [Nat.add_comm]
      omega
    have hpos0 : 0 < (S.sets.erase S₀).countP (fun B => decide (e ∈ B)) := by omega
    obtain ⟨A, hA, heA⟩ := List.countP_pos_iff.mp hpos0
    refine ⟨A, hA, decide_eq_true_eq.mp heA, fun B hB heB => ?_⟩
    by_contra hne
    have hpA := List.perm_cons_erase hA
    have hBe : B ∈ (S.sets.erase S₀).erase A := (List.mem_erase_of_ne hne).mpr hB
    have hc2 : (S.sets.erase S₀).countP (fun X => decide (e ∈ X)) =
        1 + ((S.sets.erase S₀).erase A).countP (fun X => decide (e ∈ X)) := by
      rw [hpA.countP_eq, List.countP_cons, heA]; simp [Nat.add_comm]
    have hpos : 0 < ((S.sets.erase S₀).erase A).countP (fun X => decide (e ∈ X)) :=
      List.countP_pos_iff.mpr ⟨B, hBe, decide_eq_true heB⟩
    omega
  have huniq_e : ∀ A ∈ ps, ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀, elemFreq S e₁ = 2 → elemFreq S e₂ = 2 →
      e₁ ∈ A → e₂ ∈ A → e₁ = e₂ := fun A hA e₁ he₁ e₂ he₂ hf₁ _ h1A h2A => by
    by_contra hne
    obtain ⟨B, hBS, h1B, h2notB⟩ := hR.2.2.2.2.1 e₁ (hS0sub e₁ he₁) e₂ (hS0sub e₂ he₂) hne
    by_cases hBS0 : B = S₀
    · exact h2notB (hBS0 ▸ he₂)
    · obtain ⟨_, _, _, huniq⟩ := hfreq2_uniq e₁ he₁ hf₁
      have hBe : B ∈ S.sets.erase S₀ := (List.mem_erase_of_ne hBS0).mpr hBS
      have hAe : A ∈ S.sets.erase S₀ := List.mem_of_mem_filter hA
      have hEq : B = A := (huniq B hBe h1B).trans (huniq A hAe h1A).symm
      exact h2notB (hEq ▸ h2A)
  have hforced : ∀ A ∈ ps, ∃ e ∈ S₀, elemFreq S e = 2 ∧ e ∈ A ∧
      ∀ B ∈ S.sets.erase S₀, e ∈ B → B = A := fun A hA => by
    have hf := List.mem_filter.mp hA
    obtain ⟨e, heS0, hcond⟩ := List.any_eq_true.mp hf.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨_, _, _, huniq⟩ := hfreq2_uniq e heS0 hcond.1
    exact ⟨e, heS0, hcond.1, hcond.2, fun B hB heB =>
      (huniq B hB heB).trans (huniq A hf.1 hcond.2).symm⟩
  have hps_len : ps.length = S₀.countP (fun e => decide (elemFreq S e = 2)) := by
    rw [List.countP_eq_length_filter]
    classical
    let E2 := S₀.filter (fun e => decide (elemFreq S e = 2))
    let f : ℕ → List ℕ := fun e =>
      if h : e ∈ S₀ ∧ elemFreq S e = 2 then (hfreq2_uniq e h.1 h.2).choose else []
    have hE2_nd : E2.Nodup := hS0nd.filter _
    have hf_inj : Set.InjOn f E2.toFinset := fun e₁ h1 e₂ h2 heq => by
      have hf1 := List.mem_filter.mp (List.mem_toFinset.mp h1)
      have hf2 := List.mem_filter.mp (List.mem_toFinset.mp h2)
      have hc1 : e₁ ∈ S₀ ∧ elemFreq S e₁ = 2 := ⟨hf1.1, decide_eq_true_eq.mp hf1.2⟩
      have hc2 : e₂ ∈ S₀ ∧ elemFreq S e₂ = 2 := ⟨hf2.1, decide_eq_true_eq.mp hf2.2⟩
      simp only [f] at heq
      rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at heq
      have hsp1 := (hfreq2_uniq e₁ hc1.1 hc1.2).choose_spec
      have hsp2 := (hfreq2_uniq e₂ hc2.1 hc2.2).choose_spec
      have hAps : (hfreq2_uniq e₁ hc1.1 hc1.2).choose ∈ ps :=
        List.mem_filter.mpr ⟨hsp1.1, List.any_eq_true.mpr
          ⟨e₁, hc1.1, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hc1.2, decide_eq_true hsp1.2.1⟩⟩⟩
      exact huniq_e _ hAps e₁ hc1.1 e₂ hc2.1 hc1.2 hc2.2 hsp1.2.1 (heq ▸ hsp2.2.1)
    have himg : E2.toFinset.image f = ps.toFinset := by
      ext A
      simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨e, heE2, rfl⟩
        have hfe := List.mem_filter.mp heE2
        have hc : e ∈ S₀ ∧ elemFreq S e = 2 := ⟨hfe.1, decide_eq_true_eq.mp hfe.2⟩
        simp only [f]; rw [dite_eq_left_of_eq_true (eq_true hc)]
        have hsp := (hfreq2_uniq e hc.1 hc.2).choose_spec
        exact List.mem_filter.mpr ⟨hsp.1, List.any_eq_true.mpr
          ⟨e, hc.1, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hc.2, decide_eq_true hsp.2.1⟩⟩⟩
      · intro hAps
        obtain ⟨e, heS0, hf2, heA, huniq⟩ := hforced A hAps
        have heE2 : e ∈ E2 := List.mem_filter.mpr ⟨heS0, decide_eq_true hf2⟩
        refine ⟨e, heE2, ?_⟩
        have hc : e ∈ S₀ ∧ elemFreq S e = 2 := ⟨heS0, hf2⟩
        simp only [f]; rw [dite_eq_left_of_eq_true (eq_true hc)]
        have hsp := (hfreq2_uniq e hc.1 hc.2).choose_spec
        exact huniq _ hsp.1 hsp.2.1
    rw [← List.toFinset_card_of_nodup hps_nd, ← himg,
      Finset.card_image_of_injOn hf_inj, List.toFinset_card_of_nodup hE2_nd]
  have htwobig : r2_two + r2_big = ps.length := by
    have hsplit := sc_length_filter_add_not ps (fun A => decide (A.length = 2))
    have hbig_eq : ps.filter (fun A => !decide (A.length = 2)) = bigs := by
      apply List.filter_congr
      intro A hA
      have hge2 := isSCReduced_set_length_ge_two hR
        (List.mem_of_mem_erase (List.mem_of_mem_filter hA))
      by_cases h2 : A.length = 2
      · simp [h2]
      · have hge3 : 3 ≤ A.length := by omega
        simp [h2, hge3]
    rw [hbig_eq] at hsplit; exact hsplit
  have hsum_buckets : S₀.countP (fun e => decide (elemFreq S e = 2)) + r3 + r4 + r5 + r6 =
      S₀.length := by
    have haux : ∀ l : List ℕ, (∀ e ∈ l, 2 ≤ elemFreq S e) →
        l.countP (fun e => decide (elemFreq S e = 2)) +
        l.countP (fun e => decide (elemFreq S e = 3)) +
        l.countP (fun e => decide (elemFreq S e = 4)) +
        l.countP (fun e => decide (elemFreq S e = 5)) +
        l.countP (fun e => decide (6 ≤ elemFreq S e)) = l.length := fun l => by
      induction l with
      | nil => intro _; simp
      | cons x xr ih =>
        intro h
        have hx := h x List.mem_cons_self
        have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        simp only [List.countP_cons, List.length_cons]
        by_cases h2 : elemFreq S x = 2
        · simp [h2]; omega
        · by_cases h3 : elemFreq S x = 3
          · simp [h3]; omega
          · by_cases h4 : elemFreq S x = 4
            · simp [h4]; omega
            · by_cases h5 : elemFreq S x = 5
              · simp [h5]; omega
              · have h6 : 6 ≤ elemFreq S x := by omega
                simp [h2, h3, h4, h5, h6]; omega
    exact haux S₀ fun e he => hR.2.2.2.1 e (hS0sub e he)
  have htwos_prop : ∀ A ∈ twos, A.length = 2 ∧
      (A.filter (fun e => decide (e ∈ S₀))).length = 1 ∧
      outElem S₀ A ∉ S₀ ∧ outElem S₀ A ∈ A ∧ outElem S₀ A ∈ S.ground := fun A hA => by
    have hAf := List.mem_filter.mp hA
    have hlen2 : A.length = 2 := decide_eq_true_eq.mp hAf.2
    obtain ⟨e, heS0, _, heA, _⟩ := hforced A hAf.1
    have hAS : A ∈ S.sets := List.mem_of_mem_erase (List.mem_of_mem_filter hAf.1)
    have hAe : A ∈ S.sets.erase S₀ := List.mem_of_mem_filter hAf.1
    have hAnd : A.Nodup := (hR.1.2 A hAS).1
    cases hAl : A with
    | nil => simp [hAl] at hlen2
    | cons x r =>
      cases r with
      | nil => simp [hAl] at hlen2
      | cons y r' =>
        cases r' with
        | cons _ _ => simp [hAl] at hlen2
        | nil =>
          rw [hAl] at hAnd heA hAS hAe
          have hS0not : S₀ ∉ S.sets.erase S₀ := by
            have hc := List.nodup_iff_count_le_one.mp hndS S₀
            rw [← List.count_eq_zero, List.count_erase_self]; omega
          have hnot_sub : ¬ (∀ z ∈ [x, y], z ∈ S₀) := fun hsub =>
            hR.2.2.1 [x, y] hAS S₀ ((List.mem_erase_of_ne (fun h => by
              rw [h] at hS0not hAe; exact hS0not hAe)).mpr hS₀) hsub
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heA
          rcases heA with rfl | rfl
          · have hy_not : y ∉ S₀ := fun hy => hnot_sub fun z hz => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> assumption
            have hfilt_in : [e, y].filter (fun z => decide (z ∈ S₀)) = [e] := by
              simp [heS0, hy_not]
            have hfilt_out : [e, y].filter (fun z => decide (z ∉ S₀)) = [y] := by
              simp [heS0, hy_not]
            refine ⟨rfl, by rw [hfilt_in]; rfl, ?_, ?_, ?_⟩
            · simp only [outElem, hfilt_out, List.headD_cons]; exact hy_not
            · simp only [outElem, hfilt_out, List.headD_cons]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            · simp only [outElem, hfilt_out, List.headD_cons]
              exact (hR.1.2 [e, y] hAS).2.2 y (List.mem_cons_of_mem _ List.mem_cons_self)
          · have hx_not : x ∉ S₀ := fun hx => hnot_sub fun z hz => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> assumption
            have hfilt_in : [x, e].filter (fun z => decide (z ∈ S₀)) = [e] := by
              simp [heS0, hx_not]
            have hfilt_out : [x, e].filter (fun z => decide (z ∉ S₀)) = [x] := by
              simp [heS0, hx_not]
            refine ⟨rfl, by rw [hfilt_in]; rfl, ?_, ?_, ?_⟩
            · simp only [outElem, hfilt_out, List.headD_cons]; exact hx_not
            · simp only [outElem, hfilt_out, List.headD_cons]; exact List.mem_cons_self
            · simp only [outElem, hfilt_out, List.headD_cons]
              exact (hR.1.2 [x, e] hAS).2.2 x List.mem_cons_self
  exact ⟨hps_nd, hforced, huniq_e, htwobig, hps_len, by omega, htwos_prop⟩

/-! ### Base Measure-and-Conquer Drop Bounds for Branch 1 and Branch 2 -/

/-- Base measure-drop bounds for `scTakeSet S S₀` and `scTakeMany (scDropSet S S₀) ps`. -/
theorem scBranch_base_drops {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hpick : pickMaxSet S = some S₀) :
    let s := S₀.length
    let ps := partnerSets S S₀
    let twos := twoPartners S S₀
    let bigs := bigPartners S S₀
    let r2_two := twos.length
    let r2_big := bigs.length
    let r3 := S₀.countP (fun e => decide (elemFreq S e = 3))
    let r4 := S₀.countP (fun e => decide (elemFreq S e = 4))
    let r5 := S₀.countP (fun e => decide (elemFreq S e = 5))
    let r6 := S₀.countP (fun e => decide (6 ≤ elemFreq S e))
    let covered (e : ℕ) : Bool := ps.any (fun A => decide (e ∈ A))
    ((S.ground.filter (fun e => decide (e ∈ S₀))).map
        (fun e => elemWeight (elemFreq S e))).sum =
      (r2_two + r2_big) * 17 + r3 * 46 + r4 * 57 + (r5 + r6) * 60 ∧
    scMeasure (scTakeSet S S₀) + scBaseD1 s r2_two r2_big r3 r4 r5 r6 ≤ scMeasure S ∧
    scMeasure (scTakeMany (scDropSet S S₀) ps) + scBaseD2 s r2_two r2_big r3 r4 r5 +
      ((S.ground.filter (fun e => decide (e ∉ S₀) && covered e)).map
        (fun e => elemWeight (elemFreq S e))).sum +
      (((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).map (fun B =>
        setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)).sum ≤
      scMeasure S := by
  obtain ⟨hS₀, hs34, hS₀_max⟩ := pickMaxSet_some_spec hR.1 hpick
  have hS := hR.1
  have hndS : S.sets.Nodup := isSCReduced_nodup_sets hR
  have hS0nd : S₀.Nodup := (hS.2 S₀ hS₀).1
  have hS0sub : ∀ e ∈ S₀, e ∈ S.ground := (hS.2 S₀ hS₀).2.2
  intro s ps twos bigs r2_two r2_big r3 r4 r5 r6 covered
  set dwm := if s = 3 then 37 else 16
  obtain ⟨hps_nd, _, _, htwobig, hps_len, _, htwos_prop⟩ := sc_partition_S0 hR hS₀
  change r2_two + r2_big = ps.length at htwobig
  change ps.length = S₀.countP (fun e => decide (elemFreq S e = 2)) at hps_len
  have hT1a_m := scTakeSet_measure hS₀
  have hS0_U_sum : ((S.ground.filter (fun e => decide (e ∈ S₀))).map
      (fun e => elemWeight (elemFreq S e))).sum =
      (r2_two + r2_big) * 17 + r3 * 46 + r4 * 57 + (r5 + r6) * 60 := by
    have hperm : (S.ground.filter (fun e => decide (e ∈ S₀))).Perm S₀ := by
      rw [List.perm_ext_iff_of_nodup (hS.1.filter _) hS0nd]
      intro e; simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      exact hS0sub e
    rw [(hperm.map _).sum_eq]
    have haux : ∀ l : List ℕ, (∀ e ∈ l, 2 ≤ elemFreq S e) →
        (l.map (fun e => elemWeight (elemFreq S e))).sum =
          l.countP (fun e => decide (elemFreq S e = 2)) * 17 +
          l.countP (fun e => decide (elemFreq S e = 3)) * 46 +
          l.countP (fun e => decide (elemFreq S e = 4)) * 57 +
          (l.countP (fun e => decide (elemFreq S e = 5)) +
           l.countP (fun e => decide (6 ≤ elemFreq S e))) * 60 := fun l => by
      induction l with
      | nil => intro _; simp
      | cons x xr ih =>
        intro h
        have hx := h x List.mem_cons_self
        have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        by_cases h2 : elemFreq S x = 2
        · have hw : elemWeight (elemFreq S x) = 17 := by rw [h2]; rfl
          rw [hw]; simp [h2]; omega
        · by_cases h3 : elemFreq S x = 3
          · have hw : elemWeight (elemFreq S x) = 46 := by rw [h3]; rfl
            rw [hw]; simp [h3]; omega
          · by_cases h4 : elemFreq S x = 4
            · have hw : elemWeight (elemFreq S x) = 57 := by rw [h4]; rfl
              rw [hw]; simp [h4]; omega
            · by_cases h5 : elemFreq S x = 5
              · have hw : elemWeight (elemFreq S x) = 60 := by rw [h5]; rfl
                rw [hw]; simp [h5]; omega
              · have h6 : 6 ≤ elemFreq S x := by omega
                have hw6 : elemWeight (elemFreq S x) = 60 := by
                  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h6
                  rw [hm, elemWeight_of_ge_five (by omega)]
                rw [hw6]; simp [h2, h3, h4, h5, h6]; omega
    have hsum' := haux S₀ fun e he => hR.2.2.2.1 e (hS0sub e he)
    rw [hsum']; change _ = _; omega
  have hT1a_C_drop : (2 * r3 + 3 * r4 + 4 * r5 + 5 * r6) * dwm + r2_big * dwm + r2_two * 37 ≤
      ((S.sets.erase S₀).map (fun B =>
        setWeight B.length - setWeight (B.filter (fun e => decide (e ∉ S₀))).length)).sum := by
    let fdrop (B : List ℕ) : ℕ :=
      setWeight B.length - setWeight (B.filter (fun e => decide (e ∉ S₀))).length
    have hsplit := sc_list_sum_filter_split (S.sets.erase S₀) (fun B => decide (B ∈ twos)) fdrop
    have htwos_nd : twos.Nodup := hps_nd.filter _
    have htwos_perm : ((S.sets.erase S₀).filter (fun B => decide (B ∈ twos))).Perm twos := by
      rw [List.perm_ext_iff_of_nodup ((hndS.erase S₀).filter _) htwos_nd]
      intro B; simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      exact fun hB => List.mem_of_mem_filter (List.mem_of_mem_filter hB)
    have htwos_sum : (((S.sets.erase S₀).filter (fun B => decide (B ∈ twos))).map fdrop).sum =
        r2_two * 37 := by
      rw [(htwos_perm.map _).sum_eq]
      have hconst : ∀ B ∈ twos, fdrop B = 37 := fun B hB => by
        obtain ⟨hlen2, hin1, _, _, _⟩ := htwos_prop B hB
        have hlen_split := sc_length_filter_add_not B (fun e => decide (e ∈ S₀))
        have hnot : B.filter (fun e => !decide (e ∈ S₀)) = B.filter (fun e => decide (e ∉ S₀)) := by
          apply List.filter_congr; intro e _; by_cases h : e ∈ S₀ <;> simp [h]
        rw [hnot] at hlen_split
        have hout1 : (B.filter (fun e => decide (e ∉ S₀))).length = 1 := by omega
        simp only [fdrop, hlen2, hout1]; decide
      have haux : ∀ l : List (List ℕ), (∀ B ∈ l, fdrop B = 37) →
          (l.map fdrop).sum = l.length * 37 := fun l => by
        induction l with
        | nil => intro _; simp
        | cons B r ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := h B List.mem_cons_self
          have h2 := ih fun X hX => h X (List.mem_cons_of_mem _ hX)
          omega
      exact haux twos hconst
    let nonTwos := (S.sets.erase S₀).filter (fun B => !decide (B ∈ twos))
    have hnon_each : ∀ B ∈ nonTwos,
        (B.filter (fun e => decide (e ∈ S₀))).length * dwm ≤ fdrop B := fun B hB => by
      have hBe : B ∈ S.sets.erase S₀ := List.mem_of_mem_filter hB
      have hBS : B ∈ S.sets := List.mem_of_mem_erase hBe
      have hge2 := isSCReduced_set_length_ge_two hR hBS
      have hles := hS₀_max B hBS
      have hlen_split := sc_length_filter_add_not B (fun e => decide (e ∈ S₀))
      have hnot : B.filter (fun e => !decide (e ∈ S₀)) = B.filter (fun e => decide (e ∉ S₀)) := by
        apply List.filter_congr; intro e _; by_cases h : e ∈ S₀ <;> simp [h]
      rw [hnot] at hlen_split
      have hkt : (B.filter (fun e => decide (e ∈ S₀))).length < B.length := by
        by_contra hge
        have hall : ∀ e ∈ B, e ∈ S₀ := fun e he => by
          by_contra hnotS0
          have hlt : (B.filter (fun x => decide (x ∈ S₀))).length < B.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨e, he, by simp [hnotS0]⟩
          omega
        have hS0not : S₀ ∉ S.sets.erase S₀ := by
          have hc := List.nodup_iff_count_le_one.mp hndS S₀
          rw [← List.count_eq_zero, List.count_erase_self]; omega
        have hS0e : S₀ ∈ S.sets.erase B :=
          (List.mem_erase_of_ne (fun h => by rw [h] at hS0not hBe; exact hS0not hBe)).mpr hS₀
        exact hR.2.2.1 B hBS S₀ hS0e hall
      have hsub_eq : (B.filter (fun e => decide (e ∉ S₀))).length =
          B.length - (B.filter (fun e => decide (e ∈ S₀))).length := by omega
      simp only [fdrop, hsub_eq]
      exact setWeight_sub_ge_mul_dwm hs34 hge2 hles hkt
    have hnon_sum :
        (nonTwos.map (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)).sum * dwm ≤
        (nonTwos.map fdrop).sum := by
      have hmul :
          (nonTwos.map (fun B => (B.filter (fun e => decide (e ∈ S₀))).length * dwm)).sum =
          (nonTwos.map (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)).sum * dwm := by
        clear hnon_each
        induction nonTwos with
        | nil => simp
        | cons B r ih =>
          simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
      rw [← hmul]
      exact sc_list_sum_map_le nonTwos _ _ hnon_each
    have htot_inc :
        ((S.sets.erase S₀).map (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)).sum =
        (S₀.map (fun e => (S.sets.erase S₀).countP (fun B => decide (e ∈ B)))).sum :=
      sum_inter_length_eq_sum_countP _ _ hS0nd fun B hB => (hS.2 B (List.mem_of_mem_erase hB)).1
    have hinc_split := sc_list_sum_filter_split (S.sets.erase S₀) (fun B => decide (B ∈ twos))
      (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)
    have htwos_inc : (((S.sets.erase S₀).filter (fun B => decide (B ∈ twos))).map
        (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)).sum = r2_two := by
      rw [(htwos_perm.map _).sum_eq]
      have haux : ∀ l : List (List ℕ),
          (∀ B ∈ l, (B.filter (fun e => decide (e ∈ S₀))).length = 1) →
          (l.map (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)).sum = l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons B r ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [h B List.mem_cons_self, ih fun X hX => h X (List.mem_cons_of_mem _ hX)]; omega
      exact haux twos fun B hB => (htwos_prop B hB).2.1
    have hinc_lb : r2_two + r2_big + 2 * r3 + 3 * r4 + 4 * r5 + 5 * r6 ≤
        (S₀.map (fun e => (S.sets.erase S₀).countP (fun B => decide (e ∈ B)))).sum := by
      have hp := List.perm_cons_erase hS₀
      have hcnt_e : ∀ e ∈ S₀, (S.sets.erase S₀).countP (fun B => decide (e ∈ B)) =
          elemFreq S e - 1 := fun e he => by
        rw [elemFreq_eq_countP]
        rw [hp.countP_eq, List.countP_cons, decide_eq_true he]
        simp [Nat.add_comm]
      have hmap_eq : (S₀.map (fun e => (S.sets.erase S₀).countP (fun B => decide (e ∈ B)))).sum =
          (S₀.map (fun e => elemFreq S e - 1)).sum := by
        congr 1; exact List.map_congr_left hcnt_e
      rw [hmap_eq]
      have haux : ∀ l : List ℕ, (∀ e ∈ l, 2 ≤ elemFreq S e) →
          l.countP (fun e => decide (elemFreq S e = 2)) +
          2 * l.countP (fun e => decide (elemFreq S e = 3)) +
          3 * l.countP (fun e => decide (elemFreq S e = 4)) +
          4 * l.countP (fun e => decide (elemFreq S e = 5)) +
          5 * l.countP (fun e => decide (6 ≤ elemFreq S e)) ≤
          (l.map (fun e => elemFreq S e - 1)).sum := fun l => by
        induction l with
        | nil => intro _; simp
        | cons x xr ih =>
          intro h
          have hx := h x List.mem_cons_self
          have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          by_cases h2 : elemFreq S x = 2
          · simp [h2]; omega
          · by_cases h3 : elemFreq S x = 3
            · simp [h3]; omega
            · by_cases h4 : elemFreq S x = 4
              · simp [h4]; omega
              · by_cases h5 : elemFreq S x = 5
                · simp [h5]; omega
                · have h6 : 6 ≤ elemFreq S x := by omega
                  simp [h2, h3, h4, h5, h6]; omega
      have haux_S0 := haux S₀ fun e he => hR.2.2.2.1 e (hS0sub e he)
      change S₀.countP (fun e => decide (elemFreq S e = 2)) + 2 * r3 + 3 * r4 + 4 * r5 + 5 * r6 ≤
        _ at haux_S0
      omega
    have hnon_inc_lb : 2 * r3 + 3 * r4 + 4 * r5 + 5 * r6 + r2_big ≤
        (nonTwos.map (fun B => (B.filter (fun e => decide (e ∈ S₀))).length)).sum := by
      have hnt_eq : (S.sets.erase S₀).filter (fun B => !decide (B ∈ twos)) = nonTwos := rfl
      rw [hnt_eq] at hinc_split; omega
    have hmul_le := Nat.mul_le_mul_right dwm hnon_inc_lb
    have hmul_eq : (2 * r3 + 3 * r4 + 4 * r5 + 5 * r6 + r2_big) * dwm =
        (2 * r3 + 3 * r4 + 4 * r5 + 5 * r6) * dwm + r2_big * dwm := Nat.add_mul _ _ _
    have hnt_eq2 : (S.sets.erase S₀).filter (fun B => !decide (B ∈ twos)) = nonTwos := rfl
    rw [hnt_eq2] at hsplit
    change _ ≤ ((S.sets.erase S₀).map fdrop).sum
    omega
  have hT1a_baseD1 : scMeasure (scTakeSet S S₀) + scBaseD1 s r2_two r2_big r3 r4 r5 r6 ≤
      scMeasure S := by
    have hs_eq : setWeight s = setWeight S₀.length := rfl
    have hdw_eq : (if s = 3 then 37 else 16) = dwm := rfl
    rw [scBaseD1_eq]; dsimp only; rw [hs_eq, hdw_eq]; omega
  -- Branch 2 full drop bound
  set Sdrop := scDropSet S S₀
  have hT2_drop_full :
      scMeasure (scTakeMany Sdrop ps) + scBaseD2 s r2_two r2_big r3 r4 r5 +
        ((S.ground.filter (fun e => decide (e ∉ S₀) && covered e)).map
          (fun e => elemWeight (elemFreq S e))).sum +
        (((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).map (fun B =>
          setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)).sum ≤
      scMeasure S := by
    have hm_drop := scDropSet_measure hS₀
    have hm_many := scTakeMany_measure (S := Sdrop) ps
    have hS0_drop_U :
        (S.ground.map (fun e => elemWeight (elemFreq S e) - elemWeight (elemFreq Sdrop e))).sum +
        ((S.ground.filter covered).map (fun e => elemWeight (elemFreq Sdrop e))).sum ≥
        (r2_two + r2_big) * 17 + r3 * 29 + r4 * 11 + r5 * 3 +
        ((S.ground.filter (fun e => decide (e ∉ S₀) && covered e)).map
          (fun e => elemWeight (elemFreq S e))).sum := by
      have h1_split := sc_list_sum_filter_split S.ground (fun e => decide (e ∈ S₀))
        (fun e => elemWeight (elemFreq S e) - elemWeight (elemFreq Sdrop e))
      have h2_split := sc_list_sum_filter_split (S.ground.filter covered)
        (fun e => decide (e ∈ S₀)) (fun e => elemWeight (elemFreq Sdrop e))
      have hout_eq : (((S.ground.filter covered).filter (fun e => !decide (e ∈ S₀))).map
          (fun e => elemWeight (elemFreq Sdrop e))).sum =
          ((S.ground.filter (fun e => decide (e ∉ S₀) && covered e)).map
            (fun e => elemWeight (elemFreq S e))).sum := by
        have hflt : (S.ground.filter covered).filter (fun e => !decide (e ∈ S₀)) =
            S.ground.filter (fun e => decide (e ∉ S₀) && covered e) := by
          rw [List.filter_filter]; apply List.filter_congr; intro e _
          by_cases h1 : e ∈ S₀ <;> by_cases h2 : covered e = true <;> simp [h1, h2]
        rw [hflt]; congr 1; apply List.map_congr_left; intro e he
        have hnotS0 : e ∉ S₀ := by
          have hf := (List.mem_filter.mp he).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1
        have hp := List.perm_cons_erase hS₀
        have heq : elemFreq Sdrop e = elemFreq S e := by
          simp only [elemFreq_eq_countP, Sdrop, scDropSet_sets]
          rw [hp.countP_eq, List.countP_cons, decide_eq_false hnotS0]; simp
        rw [heq]
      have hin_lb : (r2_two + r2_big) * 17 + r3 * 29 + r4 * 11 + r5 * 3 ≤
          ((S.ground.filter (fun e => decide (e ∈ S₀))).map
            (fun e => elemWeight (elemFreq S e) - elemWeight (elemFreq Sdrop e))).sum := by
        have hperm : (S.ground.filter (fun e => decide (e ∈ S₀))).Perm S₀ := by
          rw [List.perm_ext_iff_of_nodup (hS.1.filter _) hS0nd]
          intro e; simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
          exact hS0sub e
        rw [(hperm.map _).sum_eq]
        have hp := List.perm_cons_erase hS₀
        have hfreq_sub : ∀ e ∈ S₀, elemFreq Sdrop e = elemFreq S e - 1 := fun e he => by
          simp only [elemFreq_eq_countP, Sdrop, scDropSet_sets]
          rw [hp.countP_eq, List.countP_cons, decide_eq_true he]; simp [Nat.add_comm]
        have hmap_eq :
            (S₀.map (fun e => elemWeight (elemFreq S e) - elemWeight (elemFreq Sdrop e))).sum =
            (S₀.map (fun e => elemWeight (elemFreq S e) - elemWeight (elemFreq S e - 1))).sum := by
          congr 1; exact List.map_congr_left fun e he => by rw [hfreq_sub e he]
        rw [hmap_eq]
        have haux : ∀ l : List ℕ, (∀ e ∈ l, 2 ≤ elemFreq S e) →
            l.countP (fun e => decide (elemFreq S e = 2)) * 17 +
            l.countP (fun e => decide (elemFreq S e = 3)) * 29 +
            l.countP (fun e => decide (elemFreq S e = 4)) * 11 +
            l.countP (fun e => decide (elemFreq S e = 5)) * 3 ≤
            (l.map (fun e =>
              elemWeight (elemFreq S e) - elemWeight (elemFreq S e - 1))).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x xr ih =>
            intro h
            have hx := h x List.mem_cons_self
            have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
            simp only [List.map_cons, List.sum_cons, List.countP_cons]
            by_cases h2 : elemFreq S x = 2
            · have hw : elemWeight (elemFreq S x) - elemWeight (elemFreq S x - 1) = 17 := by
                rw [h2]; rfl
              rw [hw]; simp [h2]; omega
            · by_cases h3 : elemFreq S x = 3
              · have hw : elemWeight (elemFreq S x) - elemWeight (elemFreq S x - 1) = 29 := by
                  rw [h3]; rfl
                rw [hw]; simp [h3]; omega
              · by_cases h4 : elemFreq S x = 4
                · have hw : elemWeight (elemFreq S x) - elemWeight (elemFreq S x - 1) = 11 := by
                    rw [h4]; rfl
                  rw [hw]; simp [h4]; omega
                · by_cases h5 : elemFreq S x = 5
                  · have hw : elemWeight (elemFreq S x) - elemWeight (elemFreq S x - 1) = 3 := by
                      rw [h5]; rfl
                    rw [hw]; simp [h5]; omega
                  · simp [h2, h3, h4, h5]; omega
        have haux_S0 := haux S₀ fun e he => hR.2.2.2.1 e (hS0sub e he)
        change S₀.countP (fun e => decide (elemFreq S e = 2)) * 17 + r3 * 29 + r4 * 11 + r5 * 3 ≤
          _ at haux_S0
        omega
      omega
    have hps_C_lb : r2_big * 74 + r2_two * 37 ≤
        (((S.sets.erase S₀).filter (fun B => decide (B ∈ ps))).map
          (fun B => setWeight B.length)).sum := by
      have hps_nd' : ps.Nodup := hps_nd
      have hperm : ((S.sets.erase S₀).filter (fun B => decide (B ∈ ps))).Perm ps := by
        rw [List.perm_ext_iff_of_nodup ((hndS.erase S₀).filter _) hps_nd']
        intro B; simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨List.mem_of_mem_filter h, h⟩⟩
      rw [(hperm.map _).sum_eq]
      have hsplit := sc_list_sum_filter_split ps (fun A => decide (A.length = 2))
        (fun A => setWeight A.length)
      have hbig_eq : ps.filter (fun A => !decide (A.length = 2)) = bigs := by
        apply List.filter_congr; intro A hA
        have hge2 := isSCReduced_set_length_ge_two hR
          (List.mem_of_mem_erase (List.mem_of_mem_filter hA))
        by_cases h2 : A.length = 2
        · simp [h2]
        · have hge3 : 3 ≤ A.length := by omega
          simp [h2, hge3]
      rw [hbig_eq] at hsplit
      have h1 : r2_two * 37 ≤ (twos.map (fun A => setWeight A.length)).sum := by
        have haux : ∀ l : List (List ℕ), (∀ A ∈ l, 37 ≤ setWeight A.length) →
            l.length * 37 ≤ (l.map (fun A => setWeight A.length)).sum := fun l => by
          induction l with
          | nil => intro _; simp
          | cons A r ih =>
            intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := h A List.mem_cons_self
            have := ih fun X hX => h X (List.mem_cons_of_mem _ hX); omega
        exact haux twos fun A hA => by rw [(htwos_prop A hA).1]; decide
      have h2 : r2_big * 74 ≤ (bigs.map (fun A => setWeight A.length)).sum := by
        have haux : ∀ l : List (List ℕ), (∀ A ∈ l, 74 ≤ setWeight A.length) →
            l.length * 74 ≤ (l.map (fun A => setWeight A.length)).sum := fun l => by
          induction l with
          | nil => intro _; simp
          | cons A r ih =>
            intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := h A List.mem_cons_self
            have := ih fun X hX => h X (List.mem_cons_of_mem _ hX); omega
        exact haux bigs fun A hA => by
          have hge3 : 3 ≤ A.length := decide_eq_true_eq.mp (List.mem_filter.mp hA).2
          exact setWeight_mono hge3
      change (twos.map _).sum + (bigs.map _).sum = (ps.map _).sum at hsplit
      omega
    have hm_drop' : scMeasure Sdrop + setWeight s +
        (S.ground.map (fun e => elemWeight (elemFreq S e) - elemWeight (elemFreq Sdrop e))).sum =
        scMeasure S := hm_drop
    have hm_many' : scMeasure (scTakeMany Sdrop ps) +
        ((S.ground.filter covered).map (fun e => elemWeight (elemFreq Sdrop e))).sum +
        (((S.sets.erase S₀).filter (fun B => decide (B ∈ ps))).map
          (fun B => setWeight B.length)).sum +
        (((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).map (fun B =>
          setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)).sum ≤
        scMeasure Sdrop := hm_many
    rw [scBaseD2_eq]; dsimp only; omega
  exact ⟨hS0_U_sum, hT1a_baseD1, hT2_drop_full⟩


theorem pickCleanElem_none_iff {S : SetSystem} {S₀ : List ℕ}
    (h : pickCleanElem S S₀ = none) : (twoPartners S S₀).length = 0 := by
  unfold pickCleanElem at h
  dsimp only at h
  cases h1 : ((twoPartners S S₀).map (outElem S₀)).find? (fun u => decide (3 ≤ elemFreq S u)) with
  | some _ => rw [h1] at h; cases h
  | none =>
    rw [h1] at h
    cases h2 : ((twoPartners S S₀).map (outElem S₀)).find? (fun u =>
        (S.sets.filter (fun B => decide (u ∈ B) && decide (B ∉ twoPartners S S₀))).all
          (fun B => decide (B ∉ bigPartners S S₀))) with
    | some _ => rw [h2] at h; cases h
    | none =>
      rw [h2] at h
      have hnil : twoPartners S S₀ = [] := by
        simpa [List.head?_eq_none_iff, List.map_eq_nil_iff] using h
      simp [hnil]

theorem pickCleanElem_some_mem {S : SetSystem} {S₀ : List ℕ} {u : ℕ}
    (h : pickCleanElem S S₀ = some u) : u ∈ (twoPartners S S₀).map (outElem S₀) := by
  unfold pickCleanElem at h
  dsimp only at h
  cases h1 : ((twoPartners S S₀).map (outElem S₀)).find? (fun v => decide (3 ≤ elemFreq S v)) with
  | some v =>
    rw [h1] at h; injection h with hv; subst hv
    exact List.mem_of_find?_eq_some h1
  | none =>
    rw [h1] at h
    cases h2 : ((twoPartners S S₀).map (outElem S₀)).find? (fun v =>
        (S.sets.filter (fun B => decide (v ∈ B) && decide (B ∉ twoPartners S S₀))).all
          (fun B => decide (B ∉ bigPartners S S₀))) with
    | some v =>
      rw [h2] at h; injection h with hv; subst hv
      exact List.mem_of_find?_eq_some h2
    | none =>
      rw [h2] at h
      exact List.mem_of_head? h

theorem pickCleanElem_all_freq2 {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hS₀ : S₀ ∈ S.sets) {u : ℕ} (h : pickCleanElem S S₀ = some u) (hlt : ¬ 3 ≤ elemFreq S u) :
    ∀ v ∈ (twoPartners S S₀).map (outElem S₀), elemFreq S v = 2 := by
  have htwos_prop := (sc_partition_S0 hR hS₀).2.2.2.2.2.2
  unfold pickCleanElem at h
  dsimp only at h
  cases h1 : ((twoPartners S S₀).map (outElem S₀)).find? (fun v => decide (3 ≤ elemFreq S v)) with
  | some v =>
    rw [h1] at h; injection h with hv; subst hv
    have hge3 : 3 ≤ elemFreq S v := by simpa using List.find?_some h1
    exact absurd hge3 hlt
  | none =>
    intro v hv
    have hlt3 := List.find?_eq_none.mp h1 v hv
    simp only [decide_eq_true_eq] at hlt3
    obtain ⟨Av, hAv, rfl⟩ := List.mem_map.mp hv
    have hvG := (htwos_prop Av hAv).2.2.2.2
    have hge2 := hR.2.2.2.1 _ hvG
    omega

theorem pickCleanElem_second_tier {S : SetSystem} {S₀ : List ℕ} {u : ℕ}
    (h : pickCleanElem S S₀ = some u) (hlt : ¬ 3 ≤ elemFreq S u)
    (hex : ∃ v ∈ (twoPartners S S₀).map (outElem S₀),
      (S.sets.filter (fun B => decide (v ∈ B) && decide (B ∉ twoPartners S S₀))).all
        (fun B => decide (B ∉ bigPartners S S₀)) = true) :
    ∀ B ∈ S.sets, u ∈ B → B ∉ twoPartners S S₀ → B ∉ bigPartners S S₀ := by
  unfold pickCleanElem at h
  dsimp only at h
  cases h1 : ((twoPartners S S₀).map (outElem S₀)).find? (fun v => decide (3 ≤ elemFreq S v)) with
  | some v =>
    rw [h1] at h; injection h with hv; subst hv
    exact absurd (by simpa using List.find?_some h1 : 3 ≤ elemFreq S v) hlt
  | none =>
    rw [h1] at h
    cases h2 : ((twoPartners S S₀).map (outElem S₀)).find? (fun v =>
        (S.sets.filter (fun B => decide (v ∈ B) && decide (B ∉ twoPartners S S₀))).all
          (fun B => decide (B ∉ bigPartners S S₀))) with
    | none =>
      obtain ⟨v, hv, hvp⟩ := hex
      exact absurd hvp (List.find?_eq_none.mp h2 v hv)
    | some v =>
      rw [h2] at h; injection h with hv; subst hv
      intro B hBS huB hBnt
      have hs2 := List.find?_some h2
      have hall := List.all_eq_true.mp hs2 B
        (List.mem_filter.mpr ⟨hBS, Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true huB, decide_eq_true hBnt⟩⟩)
      exact decide_eq_true_eq.mp hall

theorem outElem_eq_headD (S₀ A : List ℕ) :
    outElem S₀ A = (A.filter (fun x => decide (x ∉ S₀))).headD 0 := rfl

theorem twoPartners_eq_filter (S : SetSystem) (S₀ : List ℕ) :
    twoPartners S S₀ = (partnerSets S S₀).filter (fun A => decide (A.length = 2)) := rfl

theorem bigPartners_eq_filter (S : SetSystem) (S₀ : List ℕ) :
    bigPartners S S₀ = (partnerSets S S₀).filter (fun A => decide (3 ≤ A.length)) := rfl

theorem scTakeMany_sets (S : SetSystem) (L : List (List ℕ)) :
    (scTakeMany S L).sets =
      (S.sets.filter (fun B => decide (B ∉ L))).map
        (fun B => B.filter (fun e => !(L.any (fun A => decide (e ∈ A))))) := rfl

theorem scBranchStep_eq (S : SetSystem) (S₀ : List ℕ) :
    scBranchStep S S₀ =
      (match pickCleanElem S S₀ with
       | none => (scTakeSet S S₀, 1)
       | some u => let res := cleanUnitElem (scTakeSet S S₀) u; (res.1, 1 + res.2),
       (scTakeMany (scDropSet S S₀) (partnerSets S S₀), (partnerSets S S₀).length)) := rfl

theorem scBranchStep_c1_le_two (S : SetSystem) (S₀ : List ℕ) :
    (scBranchStep S S₀).1.2 ≤ 2 := by
  unfold scBranchStep
  dsimp only
  cases pickCleanElem S S₀ with
  | none => simp
  | some u =>
    dsimp only
    unfold cleanUnitElem
    dsimp only
    split_ifs
    · cases List.find? _ _ <;> simp
    · simp
    · simp

end Papers.arxiv_1503_02920
