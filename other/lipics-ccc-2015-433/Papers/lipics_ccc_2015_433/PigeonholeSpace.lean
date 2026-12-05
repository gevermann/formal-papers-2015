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

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space-5 $\mathrm{CP}^2$ Refutations of $\mathrm{PHP}_n$ (Section 5)

Formalization of Section 5 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*:

* Helper inequalities (`pairAtMostOneIneq`, `sumAtMostOneIneq`, `bIneq`, `pairAtMostOneSet`)
  for deriving $\sum_{i < n} y_i \le 1$ from pairwise constraints $y_i + y_j \le 1$.
* **Lemma 5.2** (`lemma_5_2_trace`, `lemma_5_2`): polynomial-size $\mathrm{CP}^2$ derivation
  of $\sum_{i < n} y_i \le 1$ in inequality space 4.
* **Theorem 5.1** (`theorem_5_1`): polynomial-size $\mathrm{CP}^2$ refutation of $\mathrm{PHP}_n$
  in inequality space 5.
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

section Lemma52

variable {σ : Type*}

/-- Pairwise at-most-one inequality $y_i + y_j \le 1$, written as $-y_i - y_j \ge -1$. -/
noncomputable def pairAtMostOneIneq {n : ℕ} (y : Fin n → σ) (i j : Fin n) : LinIneq σ :=
  ⟨Finsupp.single (y i) (-1) + Finsupp.single (y j) (-1), -1⟩

/-- Prefix sum at-most-one inequality $A_m : \sum_{i < m} y_i \le 1$, written as
$-\sum_{i < m} y_i \ge -1$. -/
noncomputable def sumAtMostOneIneq {n : ℕ} (y : Fin n → σ) (m : ℕ) : LinIneq σ :=
  ⟨∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), Finsupp.single (y i) (-1), -1⟩

/-- Intermediate inequality $B_k : \sum_{i < k} y_i + y_m \le 1$, written as
$-\sum_{i < k} y_i - y_m \ge -1$. -/
noncomputable def bIneq {n : ℕ} (y : Fin n → σ) (k : ℕ) (m : Fin n) : LinIneq σ :=
  ⟨(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), Finsupp.single (y i) (-1)) +
    Finsupp.single (y m) (-1), -1⟩

/-- Set of all pairwise at-most-one inequalities $y_i + y_j \le 1$ for $i < j < n$. -/
noncomputable def pairAtMostOneSet {n : ℕ} (y : Fin n → σ) : Finset (LinIneq σ) := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).image
    (fun p ↦ pairAtMostOneIneq y p.1 p.2)

private noncomputable def castEnds {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M₁ M₁' M₂ M₂' : Finset (LinIneq σ)} (h₁ : M₁ = M₁') (h₂ : M₂ = M₂')
    (t : CPTrace F P M₁ M₂) : CPTrace F P M₁' M₂' :=
  h₁ ▸ h₂ ▸ t

private lemma size_castEnds {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M₁ M₁' M₂ M₂' : Finset (LinIneq σ)} (h₁ : M₁ = M₁') (h₂ : M₂ = M₂')
    (t : CPTrace F P M₁ M₂) : (castEnds h₁ h₂ t).size = t.size := by
  subst h₁
  subst h₂
  rfl

private lemma finset_sum_finsupp_apply {α : Type*} (S : Finset α) (f : α → σ →₀ ℤ) (x : σ) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma pairAtMostOneIneq_mem {n : ℕ} (y : Fin n → σ) {i j : Fin n} (hij : i < j) :
    pairAtMostOneIneq y i j ∈ pairAtMostOneSet y := by
  classical
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

private lemma coeff_sum_single_inj_mem {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (S : Finset (Fin n)) (c : ℤ) {i : Fin n} (hi : i ∈ S) :
    (∑ j ∈ S, Finsupp.single (y j) c) (y i) = c := by
  rw [finset_sum_finsupp_apply, Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro j _ hji
    exact Finsupp.single_eq_of_ne (hy.ne hji.symm)
  · intro hni
    exact absurd hi hni

private lemma coeff_sum_single_inj_notMem {n : ℕ} (y : Fin n → σ)
    (S : Finset (Fin n)) (c : ℤ) {x : σ} (hx : ∀ j ∈ S, y j ≠ x) :
    (∑ j ∈ S, Finsupp.single (y j) c) x = 0 := by
  rw [finset_sum_finsupp_apply]
  exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (hx j hj).symm

private lemma coeff_sumAtMostOneIneq_mem {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (m : ℕ) {i : Fin n} (hi : (i : ℕ) < m) :
    (sumAtMostOneIneq y m).coeff (y i) = -1 :=
  coeff_sum_single_inj_mem y hy _ (-1) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma coeff_sumAtMostOneIneq_not_lt {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (m : ℕ) {i : Fin n} (hi : ¬ (i : ℕ) < m) :
    (sumAtMostOneIneq y m).coeff (y i) = 0 :=
  coeff_sum_single_inj_notMem y _ (-1) fun j hj hEq ↦ by
    rw [Finset.mem_filter] at hj
    exact hi (hy hEq ▸ hj.2)

private lemma coeff_sumAtMostOneIneq_not_range {n : ℕ} (y : Fin n → σ)
    (m : ℕ) {x : σ} (hx : ∀ i : Fin n, y i ≠ x) :
    (sumAtMostOneIneq y m).coeff x = 0 :=
  coeff_sum_single_inj_notMem y _ (-1) fun j _ ↦ hx j

private lemma coeffBounded_sumAtMostOneIneq {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (m : ℕ) : CoeffBounded 2 (sumAtMostOneIneq y m) := by
  rw [coeffBounded_iff]
  intro x
  by_cases hx : ∃ i : Fin n, y i = x
  · rcases hx with ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < m
    · rw [coeff_sumAtMostOneIneq_mem y hy m hi]; decide
    · rw [coeff_sumAtMostOneIneq_not_lt y hy m hi]; decide
  · push Not at hx
    rw [coeff_sumAtMostOneIneq_not_range y m hx]; decide

private lemma coeffBounded_pairAtMostOneIneq {n : ℕ} (y : Fin n → σ) (i j : Fin n) :
    CoeffBounded 2 (pairAtMostOneIneq y i j) := by
  rw [coeffBounded_iff]
  intro x
  simp only [pairAtMostOneIneq, Finsupp.add_apply]
  by_cases h1 : y i = x <;> by_cases h2 : y j = x <;> simp [h1, h2]

private lemma coeff_bIneq_lt {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (k : ℕ) {m : Fin n} (hkm : k ≤ (m : ℕ)) {i : Fin n} (hi : (i : ℕ) < k) :
    (bIneq y k m).coeff (y i) = -1 := by
  have him : i ≠ m := fun hEq ↦ by subst hEq; omega
  have h1 : (bIneq y k m).coeff (y i) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), Finsupp.single (y j) (-1)) (y i) +
      Finsupp.single (y m) (-1) (y i) := rfl
  rw [h1, coeff_sum_single_inj_mem y hy _ (-1) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
    Finsupp.single_eq_of_ne (hy.ne him), add_zero]

private lemma coeff_bIneq_eq_m {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (k : ℕ) {m : Fin n} (hkm : k ≤ (m : ℕ)) :
    (bIneq y k m).coeff (y m) = -1 := by
  have h1 : (bIneq y k m).coeff (y m) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), Finsupp.single (y j) (-1)) (y m) +
      Finsupp.single (y m) (-1) (y m) := rfl
  rw [h1, coeff_sum_single_inj_notMem y _ (-1) fun j hj hEq ↦ by
    rw [Finset.mem_filter] at hj
    have := hy hEq
    subst this
    omega]
  rw [Finsupp.single_eq_same, zero_add]

private lemma coeff_bIneq_other {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (k : ℕ) (m : Fin n) {i : Fin n} (hik : ¬ (i : ℕ) < k) (him : i ≠ m) :
    (bIneq y k m).coeff (y i) = 0 := by
  have h1 : (bIneq y k m).coeff (y i) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), Finsupp.single (y j) (-1)) (y i) +
      Finsupp.single (y m) (-1) (y i) := rfl
  rw [h1, coeff_sum_single_inj_notMem y _ (-1) fun j hj hEq ↦ by
    rw [Finset.mem_filter] at hj
    exact hik (hy hEq ▸ hj.2)]
  rw [Finsupp.single_eq_of_ne (hy.ne him), add_zero]

private lemma coeff_bIneq_not_range {n : ℕ} (y : Fin n → σ) (k : ℕ) (m : Fin n) {x : σ}
    (hx : ∀ i : Fin n, y i ≠ x) :
    (bIneq y k m).coeff x = 0 := by
  have h1 : (bIneq y k m).coeff x =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), Finsupp.single (y j) (-1)) x +
      Finsupp.single (y m) (-1) x := rfl
  rw [h1, coeff_sum_single_inj_notMem y _ (-1) fun j _ ↦ hx j,
    Finsupp.single_eq_of_ne (hx m).symm, add_zero]

private lemma coeffBounded_one_bIneq {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (k : ℕ) {m : Fin n} (hkm : k ≤ (m : ℕ)) :
    CoeffBounded 1 (bIneq y k m) := by
  rw [coeffBounded_iff]
  intro x
  by_cases hx : ∃ i : Fin n, y i = x
  · rcases hx with ⟨i, rfl⟩
    by_cases hik : (i : ℕ) < k
    · rw [coeff_bIneq_lt y hy k hkm hik]; decide
    · by_cases him : i = m
      · subst him; rw [coeff_bIneq_eq_m y hy k hkm]; decide
      · rw [coeff_bIneq_other y hy k m hik him]; decide
  · push Not at hx
    rw [coeff_bIneq_not_range y k m hx]; decide

private lemma coeffBounded_bIneq {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (k : ℕ) {m : Fin n} (hkm : k ≤ (m : ℕ)) :
    CoeffBounded 2 (bIneq y k m) :=
  (coeffBounded_one_bIneq y hy k hkm).mono (by decide)

private lemma sumAtMostOneIneq_one {n : ℕ} (y : Fin n → σ) (hn : 0 < n) :
    sumAtMostOneIneq y 1 = boolAxiomNeg (y ⟨0, hn⟩) := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 1) = {⟨0, hn⟩} := by
    ext i
    simp [Fin.ext_iff]
  ext x
  · unfold sumAtMostOneIneq
    rw [hfilt, Finset.sum_singleton, coeff_boolAxiomNeg]
  · simp [sumAtMostOneIneq]

private lemma bIneq_one {n : ℕ} (y : Fin n → σ) (m : Fin n) (hn : 0 < n) :
    bIneq y 1 m = pairAtMostOneIneq y ⟨0, hn⟩ m := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 1) = {⟨0, hn⟩} := by
    ext i
    simp [Fin.ext_iff]
  unfold bIneq pairAtMostOneIneq
  rw [hfilt, Finset.sum_singleton]

private lemma bIneq_self {n : ℕ} (y : Fin n → σ) (m : Fin n) :
    bIneq y m m = sumAtMostOneIneq y (m + 1) := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (m : ℕ) + 1) =
      insert m (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hm_not : m ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (m : ℕ)) := by
    simp
  unfold bIneq sumAtMostOneIneq
  rw [hfilt, Finset.sum_insert hm_not, add_comm]

private lemma foldl_posBoolAxioms {n : ℕ} (y : Fin n → σ) (S₀ : LinIneq σ)
    (L : List (Fin n)) (hL : L.Nodup) :
    let terms : List (ℕ × LinIneq σ) := L.map fun i ↦ (1, boolAxiomPos (y i))
    (terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) S₀).coeff =
      S₀.coeff + ∑ i ∈ L.toFinset, Finsupp.single (y i) 1 ∧
    (terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) S₀).rhs = S₀.rhs := by
  classical
  induction L generalizing S₀ with
  | nil => simp
  | cons a t ih =>
    have hnot : a ∉ t := (List.nodup_cons.mp hL).1
    have hnodup : t.Nodup := (List.nodup_cons.mp hL).2
    have hrec := ih (S₀ + ((1 : ℕ) : ℤ) • boolAxiomPos (y a)) hnodup
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rw [hrec.1, List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnot),
        LinIneq.coeff_add, LinIneq.coeff_smul, Nat.cast_one, one_smul, coeff_boolAxiomPos]
      abel
    · rw [hrec.2, LinIneq.rhs_add, LinIneq.rhs_smul, rhs_boolAxiomPos]
      ring

private noncomputable def bStepTrace {n : ℕ} (y : Fin n → σ)
    (hy : Function.Injective y) {m k : ℕ} (hm : m < n) (hkm : k < m) :
    CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      (by classical exact {sumAtMostOneIneq y m, bIneq y k ⟨m, hm⟩})
      (by classical exact {sumAtMostOneIneq y m, bIneq y (k + 1) ⟨m, hm⟩}) := by
  classical
  let mFin : Fin n := ⟨m, hm⟩
  let kFin : Fin n := ⟨k, hkm.trans hm⟩
  let A : LinIneq σ := sumAtMostOneIneq y m
  let B : LinIneq σ := bIneq y k mFin
  let B' : LinIneq σ := bIneq y (k + 1) mFin
  let H : LinIneq σ := pairAtMostOneIneq y kFin mFin
  let T : LinIneq σ := B + H
  let S₀ : LinIneq σ := T + A
  have hAm : CoeffBounded 2 A := coeffBounded_sumAtMostOneIneq y hy m
  have hBk : CoeffBounded 2 B := coeffBounded_bIneq y hy k (le_of_lt hkm)
  have hB'1 : CoeffBounded 1 B' := coeffBounded_one_bIneq y hy (k + 1) hkm
  have hB' : CoeffBounded 2 B' := hB'1.mono (by decide)
  have hH : CoeffBounded 2 H := coeffBounded_pairAtMostOneIneq y kFin mFin
  have hHmem : H ∈ pairAtMostOneSet y := pairAtMostOneIneq_mem y hkm
  have hT_y : ∀ i : Fin n, T.coeff (y i) =
      if (i : ℕ) ≤ k then -1 else if i = mFin then -2 else 0 := by
    intro i
    have hHval : H.coeff (y i) =
        (if i = kFin then -1 else 0) + (if i = mFin then -1 else 0) := by
      simp only [H, pairAtMostOneIneq, Finsupp.add_apply, Finsupp.single_apply]
      congr 1 <;> simp [hy.eq_iff, eq_comm]
    have hkmFin : kFin ≠ mFin := by simp [Fin.ext_iff, kFin, mFin]; omega
    rw [LinIneq.coeff_add, Finsupp.add_apply, hHval]
    by_cases hik : (i : ℕ) < k
    · have hik_le : (i : ℕ) ≤ k := le_of_lt hik
      have hikFin : i ≠ kFin := by simp [Fin.ext_iff, kFin]; omega
      have himFin : i ≠ mFin := by simp [Fin.ext_iff, mFin]; omega
      rw [coeff_bIneq_lt y hy k (le_of_lt hkm) hik]
      simp [hik_le, hikFin, himFin]
    · by_cases hik_eq : i = kFin
      · subst hik_eq
        have hk_nlt : ¬ (kFin : ℕ) < k := by simp [kFin]
        rw [coeff_bIneq_other y hy k mFin hk_nlt hkmFin]
        simp [kFin, hkmFin]
      · have hik_nle : ¬ (i : ℕ) ≤ k := by
          intro hle; apply hik_eq; ext; change (i : ℕ) = k; omega
        by_cases him : i = mFin
        · subst him
          rw [coeff_bIneq_eq_m y hy k (le_of_lt hkm)]
          simp [hik_nle, hkmFin.symm]
        · rw [coeff_bIneq_other y hy k mFin hik him]
          simp [hik_nle, hik_eq, him]
  have hT_nrange : ∀ {x : σ}, (∀ i : Fin n, y i ≠ x) → T.coeff x = 0 := by
    intro x hx
    rw [LinIneq.coeff_add, Finsupp.add_apply, coeff_bIneq_not_range y k mFin hx, zero_add]
    simp [H, pairAtMostOneIneq, Finsupp.single_eq_of_ne (hx kFin).symm,
      Finsupp.single_eq_of_ne (hx mFin).symm]
  have hT_cb : CoeffBounded 2 T := by
    rw [coeffBounded_iff]
    intro x
    by_cases hx : ∃ i : Fin n, y i = x
    · rcases hx with ⟨i, rfl⟩
      rw [hT_y i]
      split_ifs <;> decide
    · push Not at hx
      rw [hT_nrange hx]; decide
  have hS₀_y : ∀ i : Fin n, S₀.coeff (y i) =
      if (i : ℕ) ≤ k ∨ i = mFin then -2 else if (i : ℕ) < m then -1 else 0 := by
    intro i
    rw [LinIneq.coeff_add, Finsupp.add_apply, hT_y i]
    by_cases hik : (i : ℕ) ≤ k
    · have him : (i : ℕ) < m := lt_of_le_of_lt hik hkm
      rw [coeff_sumAtMostOneIneq_mem y hy m him]
      simp [hik]
    · by_cases himFin : i = mFin
      · subst himFin
        have hm_nlt : ¬ (mFin : ℕ) < m := by simp [mFin]
        rw [coeff_sumAtMostOneIneq_not_lt y hy m hm_nlt]
        simp [hik]
      · by_cases him : (i : ℕ) < m
        · rw [coeff_sumAtMostOneIneq_mem y hy m him]
          simp [hik, himFin, him]
        · rw [coeff_sumAtMostOneIneq_not_lt y hy m him]
          simp [hik, himFin, him]
  have hS₀_nrange : ∀ {x : σ}, (∀ i : Fin n, y i ≠ x) → S₀.coeff x = 0 := by
    intro x hx
    rw [LinIneq.coeff_add, Finsupp.add_apply, hT_nrange hx,
      coeff_sumAtMostOneIneq_not_range y m hx, add_zero]
  have hS₀_cb : CoeffBounded 2 S₀ := by
    rw [coeffBounded_iff]
    intro x
    by_cases hx : ∃ i : Fin n, y i = x
    · rcases hx with ⟨i, rfl⟩
      rw [hS₀_y i]
      split_ifs <;> decide
    · push Not at hx
      rw [hS₀_nrange hx]; decide
  have hS₀_rhs : S₀.rhs = -3 := by
    simp [S₀, T, A, B, H, sumAtMostOneIneq, bIneq, pairAtMostOneIneq]
  let M0 : Finset (LinIneq σ) := {A, B}
  let M1 : Finset (LinIneq σ) := insert H M0
  let M2 : Finset (LinIneq σ) := insert T M1
  let M3 : Finset (LinIneq σ) := {A, T}
  let M4 : Finset (LinIneq σ) := insert S₀ M3
  let M5 : Finset (LinIneq σ) := {A, S₀}
  have hM0_card : M0.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hM1_card : M1.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hM0_card)
  have hM2_card : M2.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hM1_card)
  have hM3_card : M3.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hM4_card : M4.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hM3_card)
  have hM5_card : M5.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hP0 : M0.card ≤ 4 ∧ ∀ I ∈ M0, CoeffBounded 2 I := by
    refine ⟨hM0_card.trans (by decide), fun I hI ↦ ?_⟩
    simp only [M0, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have hP1 : M1.card ≤ 4 ∧ ∀ I ∈ M1, CoeffBounded 2 I := by
    refine ⟨hM1_card.trans (by decide), fun I hI ↦ ?_⟩
    rcases Finset.mem_insert.mp hI with rfl | hI0
    · exact hH
    · exact hP0.2 I hI0
  have hP2 : M2.card ≤ 4 ∧ ∀ I ∈ M2, CoeffBounded 2 I := by
    refine ⟨hM2_card, fun I hI ↦ ?_⟩
    rcases Finset.mem_insert.mp hI with rfl | hI1
    · exact hT_cb
    · exact hP1.2 I hI1
  have hP3 : M3.card ≤ 4 ∧ ∀ I ∈ M3, CoeffBounded 2 I := by
    refine ⟨hM3_card.trans (by decide), fun I hI ↦ ?_⟩
    simp only [M3, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have hP4 : M4.card ≤ 4 ∧ ∀ I ∈ M4, CoeffBounded 2 I := by
    refine ⟨hM4_card.trans (by decide), fun I hI ↦ ?_⟩
    rcases Finset.mem_insert.mp hI with rfl | hI3
    · exact hS₀_cb
    · exact hP3.2 I hI3
  have hP5 : M5.card ≤ 4 ∧ ∀ I ∈ M5, CoeffBounded 2 I := by
    refine ⟨hM5_card.trans (by decide), fun I hI ↦ ?_⟩
    simp only [M5, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have t01 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) M0 M1 :=
    CPTrace.single (IsCPStep.of_axiom hHmem (isInsertConfig_insert M0 H)) hP0 hP1
  have hcombT : IsPosLinComb M1 T :=
    IsPosLinComb.add
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
      (Finset.mem_insert_self H M0)
  have t12 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) M1 M2 :=
    CPTrace.single
      (IsCPStep.of_inference (IsCPInference.of_posLinComb hcombT) (isInsertConfig_insert M1 T))
      hP1 hP2
  have hsub23 : M3 ⊆ M2 := by
    intro I hI
    simp only [M3, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self A {B}))
    · exact Finset.mem_insert_self T M1
  have t23 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) M2 M3 :=
    CPTrace.single (IsCPStep.of_subset hsub23) hP2 hP3
  have hcombS₀ : IsPosLinComb M3 S₀ :=
    IsPosLinComb.add (Finset.mem_insert_of_mem (Finset.mem_singleton_self T))
      (Finset.mem_insert_self A {T})
  have t34 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) M3 M4 :=
    CPTrace.single
      (IsCPStep.of_inference (IsCPInference.of_posLinComb hcombS₀) (isInsertConfig_insert M3 S₀))
      hP3 hP4
  have hsub45 : M5 ⊆ M4 := by
    intro I hI
    simp only [M5, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self A {T})
    · exact Finset.mem_insert_self S₀ M3
  have t45 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) M4 M5 :=
    CPTrace.single (IsCPStep.of_subset hsub45) hP4 hP5
  let idxList : List (Fin n) :=
    (List.finRange n).filter fun (i : Fin n) ↦ decide (k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < m)
  have hidx_nodup : idxList.Nodup := (List.nodup_finRange n).filter _
  let terms : List (ℕ × LinIneq σ) := idxList.map fun i ↦ (1, boolAxiomPos (y i))
  let Sfinal : LinIneq σ := terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) S₀
  have hterms_valid : ∀ p ∈ terms, 0 < p.1 ∧
      (p.2 ∈ pairAtMostOneSet y ∪ {A} ∨ IsBoolAxiom p.2) ∧ CoeffBounded 2 p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact ⟨Nat.one_pos, Or.inr (isBoolAxiom_boolAxiomPos (y i)),
      CoeffBounded.boolAxiomPos (by decide) (y i)⟩
  have hpartial : ∀ r ≤ terms.length,
      CoeffBounded 2 ((terms.take r).foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) S₀) := by
    intro r _
    rw [coeffBounded_iff]
    intro x
    have htake : terms.take r = (idxList.take r).map fun i ↦ (1, boolAxiomPos (y i)) := by
      simp [terms, List.map_take]
    rw [htake]
    have hfold := (foldl_posBoolAxioms y S₀ (idxList.take r) hidx_nodup.take).1
    rw [hfold, Finsupp.add_apply]
    by_cases hx : ∃ i : Fin n, y i = x
    · rcases hx with ⟨i, rfl⟩
      rw [hS₀_y i]
      by_cases hi_mem : i ∈ (idxList.take r).toFinset
      · rw [coeff_sum_single_inj_mem y hy _ 1 hi_mem]
        have hi_idx : i ∈ idxList := List.mem_of_mem_take (List.mem_toFinset.mp hi_mem)
        have hi_bounds : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < m := by
          simp only [idxList, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq] at hi_idx
          exact hi_idx
        have hnot1 : ¬ ((i : ℕ) ≤ k ∨ i = mFin) := by
          intro hbad
          rcases hbad with hle | rfl
          · omega
          · exact Nat.lt_irrefl m hi_bounds.2
        simp [hnot1, hi_bounds.2]
      · rw [coeff_sum_single_inj_notMem y _ 1 fun j hj hEq ↦ hi_mem (by rw [← hy hEq]; exact hj)]
        split_ifs <;> decide
    · push Not at hx
      rw [hS₀_nrange hx, coeff_sum_single_inj_notMem y _ 1 fun j _ ↦ hx j]
      decide
  let t6raw := lemma_2_1_add_axioms (F := pairAtMostOneSet y ∪ {A}) (Q := CoeffBounded 2)
    S₀ terms hS₀_cb hterms_valid hpartial
  have hP_frame : ∀ X : Finset (LinIneq σ),
      (X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffBounded 2 Y) →
      (({A} ∪ X).card ≤ 4 ∧ ∀ Y ∈ {A} ∪ X, CoeffBounded 2 Y) := by
    intro X ⟨hXc, hXQ⟩
    refine ⟨?_, fun Y hY ↦ ?_⟩
    · calc ({A} ∪ X).card ≤ ({A} : Finset (LinIneq σ)).card + X.card := Finset.card_union_le _ _
        _ ≤ 1 + 3 := Nat.add_le_add (by simp) hXc
        _ = 4 := rfl
    · rcases Finset.mem_union.mp hY with hYA | hYX
      · rw [Finset.mem_singleton] at hYA; subst hYA; exact hAm
      · exact hXQ Y hYX
  have hK_eq : ∀ I : LinIneq σ, ({A} ∪ {I} : Finset (LinIneq σ)) = {A, I} := by
    intro I; rw [Finset.singleton_union]
  let t6 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      M5 {A, Sfinal} :=
    castEnds (hK_eq S₀) (hK_eq Sfinal)
      (t6raw.frameWithAxioms (P' := fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) hP_frame)
  have hSfinal_coeff : Sfinal.coeff = (2 : ℤ) • B'.coeff := by
    have hfold := (foldl_posBoolAxioms y S₀ idxList hidx_nodup).1
    have htoFin : idxList.toFinset =
        Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < m := by
      ext i
      simp [idxList]
    ext x
    change (terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) S₀).coeff x = (2 * B'.coeff x)
    dsimp only [terms]
    rw [hfold, Finsupp.add_apply, htoFin]
    by_cases hx : ∃ i : Fin n, y i = x
    · rcases hx with ⟨i, rfl⟩
      rw [hS₀_y i]
      by_cases hi1 : (i : ℕ) ≤ k
      · have hnot : i ∉ Finset.univ.filter
            fun j : Fin n ↦ k + 1 ≤ (j : ℕ) ∧ (j : ℕ) < m := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro h; omega
        rw [coeff_sum_single_inj_notMem y _ 1 fun j hj hEq ↦ hnot (by rw [← hy hEq]; exact hj)]
        have hik1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_le hi1
        dsimp only [B']
        rw [coeff_bIneq_lt y hy (k + 1) (m := mFin) hkm hik1]
        simp [hi1]
      · by_cases himFin : i = mFin
        · subst himFin
          have hnot : mFin ∉ Finset.univ.filter
              fun j : Fin n ↦ k + 1 ≤ (j : ℕ) ∧ (j : ℕ) < m := by
            simp [mFin]
          rw [coeff_sum_single_inj_notMem y _ 1 fun j hj hEq ↦ hnot (by rw [← hy hEq]; exact hj)]
          dsimp only [B']
          rw [coeff_bIneq_eq_m y hy (k + 1) (m := mFin) hkm]
          simp [hi1]
        · by_cases him : (i : ℕ) < m
          · have hk1 : k + 1 ≤ (i : ℕ) := by omega
            have hmem : i ∈ Finset.univ.filter
                fun j : Fin n ↦ k + 1 ≤ (j : ℕ) ∧ (j : ℕ) < m := by
              simp [Nat.lt_of_succ_le hk1, him]
            rw [coeff_sum_single_inj_mem y hy _ 1 hmem]
            have hik1 : ¬ (i : ℕ) < k + 1 := by omega
            rw [coeff_bIneq_other y hy (k + 1) mFin hik1 himFin]
            simp [hi1, himFin, him]
          · have hnot : i ∉ Finset.univ.filter
                fun j : Fin n ↦ k + 1 ≤ (j : ℕ) ∧ (j : ℕ) < m := by
              simp [him]
            rw [coeff_sum_single_inj_notMem y _ 1 fun j hj hEq ↦ hnot (by rw [← hy hEq]; exact hj)]
            have hik1 : ¬ (i : ℕ) < k + 1 := by omega
            rw [coeff_bIneq_other y hy (k + 1) mFin hik1 himFin]
            simp [hi1, himFin, him]
    · push Not at hx
      rw [hS₀_nrange hx, coeff_sum_single_inj_notMem y _ 1 fun j _ ↦ hx j,
        coeff_bIneq_not_range y (k + 1) mFin hx]
      ring
  have hSfinal_rhs : Sfinal.rhs = -3 := by
    change (terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) S₀).rhs = -3
    dsimp only [terms]
    rw [(foldl_posBoolAxioms y S₀ idxList hidx_nodup).2, hS₀_rhs]
  have hdiv2 : ∀ x : σ, (2 : ℤ) ∣ Sfinal.coeff x := by
    intro x
    rw [hSfinal_coeff, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right 2 _
  have hcut_eq : Sfinal.divCeil 2 = B' := by
    ext x
    · rw [LinIneq.coeff_divCeil, hSfinal_coeff, Finsupp.smul_apply, smul_eq_mul]
      omega
    · rw [LinIneq.rhs_divCeil, hSfinal_rhs]
      change (-3 + 2 - 1 : ℤ) / 2 = -1
      norm_num
  let M6 : Finset (LinIneq σ) := {A, Sfinal}
  let M7 : Finset (LinIneq σ) := insert B' M6
  let M8 : Finset (LinIneq σ) := {A, B'}
  have hSfinal_cb : CoeffBounded 2 Sfinal := by
    rw [coeffBounded_iff]
    intro x
    rw [hSfinal_coeff, Finsupp.smul_apply, smul_eq_mul]
    have hx := (coeffBounded_iff 1 B').mp hB'1 x
    omega
  have hP6 : M6.card ≤ 4 ∧ ∀ I ∈ M6, CoeffBounded 2 I := by
    refine ⟨(Finset.card_insert_le _ _).trans (by simp), fun I hI ↦ ?_⟩
    simp only [M6, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have hP7 : M7.card ≤ 4 ∧ ∀ I ∈ M7, CoeffBounded 2 I := by
    have hM6_c : M6.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    refine ⟨(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hM6_c) |>.trans (by decide),
      fun I hI ↦ ?_⟩
    rcases Finset.mem_insert.mp hI with rfl | hI6
    · exact hB'
    · exact hP6.2 I hI6
  have hP8 : M8.card ≤ 4 ∧ ∀ I ∈ M8, CoeffBounded 2 I := by
    refine ⟨(Finset.card_insert_le _ _).trans (by simp), fun I hI ↦ ?_⟩
    simp only [M8, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have hcut : IsCutRule M6 B' := by
    rw [← hcut_eq]
    exact IsCutRule.of_divCeil
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self Sfinal)) (by decide) hdiv2
  have t67 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) M6 M7 :=
    CPTrace.single
      (IsCPStep.of_inference (IsCPInference.of_cutRule hcut) (isInsertConfig_insert M6 B')) hP6 hP7
  have hsub78 : M8 ⊆ M7 := by
    intro I hI
    simp only [M8, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self A {Sfinal})
    · exact Finset.mem_insert_self B' M6
  have t78 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) M7 M8 :=
    CPTrace.single (IsCPStep.of_subset hsub78) hP7 hP8
  exact ((((((t01.trans t12).trans t23).trans t34).trans t45).trans t6).trans t67).trans t78

private lemma size_bStepTrace {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    {m k : ℕ} (hm : m < n) (hkm : k < m) :
    (bStepTrace y hy hm hkm).size ≤ 3 * n + 7 := by
  unfold bStepTrace
  simp only [CPTrace.size_trans, CPTrace.size_single, size_castEnds,
    CPTrace.size_frameWithAxioms, size_lemma_2_1_add_axioms]
  have hlen : ((List.finRange n).filter
      fun (i : Fin n) ↦ decide (k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < m)).length ≤ n :=
    (List.length_filter_le _ _).trans_eq (List.length_finRange)
  simp only [List.length_map]
  omega

private noncomputable def bLoopAux {n : ℕ} (y : Fin n → σ)
    (hy : Function.Injective y) {m : ℕ} (hm : m < n) (k : ℕ) :
    ∀ d : ℕ, k + d = m →
    CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      (by classical exact {sumAtMostOneIneq y m, bIneq y k ⟨m, hm⟩})
      (by classical exact {sumAtMostOneIneq y m, bIneq y m ⟨m, hm⟩})
  | 0, hd => by
    classical
    have hkm : k = m := hd
    refine castEnds rfl (by rw [hkm]) (CPTrace.refl ?_)
    refine ⟨(Finset.card_insert_le _ _).trans (by simp), fun I hI ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact coeffBounded_sumAtMostOneIneq y hy m
    · exact coeffBounded_bIneq y hy k (le_of_eq hkm)
  | d + 1, hd =>
    have hkm : k < m := by omega
    (bStepTrace y hy hm hkm).trans
      (bLoopAux y hy hm (k + 1) d (by omega))

private lemma size_bLoopAux {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    {m : ℕ} (hm : m < n) (k d : ℕ) (hd : k + d = m) :
    (bLoopAux y hy hm k d hd).size ≤ d * (3 * n + 7) := by
  induction d generalizing k with
  | zero =>
    simp [bLoopAux, size_castEnds, CPTrace.size_refl]
  | succ d ih =>
    simp only [bLoopAux, CPTrace.size_trans]
    have h1 := size_bStepTrace y hy hm (k := k) (by omega)
    have h2 := ih (k + 1) (by omega)
    nlinarith

private noncomputable def aStepTrace {n : ℕ} (y : Fin n → σ)
    (hy : Function.Injective y) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < n) :
    CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      {sumAtMostOneIneq y m}
      {sumAtMostOneIneq y (m + 1)} := by
  classical
  have h0n : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  let mFin : Fin n := ⟨m, hm⟩
  let zFin : Fin n := ⟨0, h0n⟩
  let A : LinIneq σ := sumAtMostOneIneq y m
  let B₁ : LinIneq σ := bIneq y 1 mFin
  let A' : LinIneq σ := sumAtMostOneIneq y (m + 1)
  have hAm : CoeffBounded 2 A := coeffBounded_sumAtMostOneIneq y hy m
  have hB₁ : CoeffBounded 2 B₁ := coeffBounded_bIneq y hy 1 hm1
  have hA' : CoeffBounded 2 A' := coeffBounded_sumAtMostOneIneq y hy (m + 1)
  have hB₁_mem : B₁ ∈ pairAtMostOneSet y := by
    dsimp only [B₁]
    rw [bIneq_one y mFin h0n]
    exact pairAtMostOneIneq_mem y (show zFin < mFin from hm1)
  have hP0 : ({A} : Finset (LinIneq σ)).card ≤ 4 ∧
      ∀ I ∈ ({A} : Finset (LinIneq σ)), CoeffBounded 2 I :=
    ⟨by simp, fun I hI ↦ by rw [Finset.mem_singleton] at hI; subst hI; exact hAm⟩
  have hP1 : ({A, B₁} : Finset (LinIneq σ)).card ≤ 4 ∧
      ∀ I ∈ ({A, B₁} : Finset (LinIneq σ)), CoeffBounded 2 I := by
    refine ⟨(Finset.card_insert_le _ _).trans (by simp), fun I hI ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have t01 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) {A} {A, B₁} := by
    have hins : IsInsertConfig {A} {A, B₁} B₁ := by
      rw [isInsertConfig_iff]
      intro I
      simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
    exact CPTrace.single (IsCPStep.of_axiom hB₁_mem hins) hP0 hP1
  have t12 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) {A, B₁} {A, A'} :=
    castEnds rfl (by rw [bIneq_self y mFin]) (bLoopAux y hy hm 1 (m - 1) (by omega))
  have hP2 : ({A, A'} : Finset (LinIneq σ)).card ≤ 4 ∧
      ∀ I ∈ ({A, A'} : Finset (LinIneq σ)), CoeffBounded 2 I := by
    refine ⟨(Finset.card_insert_le _ _).trans (by simp), fun I hI ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have hP3 : ({A'} : Finset (LinIneq σ)).card ≤ 4 ∧
      ∀ I ∈ ({A'} : Finset (LinIneq σ)), CoeffBounded 2 I :=
    ⟨by simp, fun I hI ↦ by rw [Finset.mem_singleton] at hI; subst hI; exact hA'⟩
  have hsub23 : ({A'} : Finset (LinIneq σ)) ⊆ {A, A'} := by simp
  have t23 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) {A, A'} {A'} :=
    CPTrace.single (IsCPStep.of_subset hsub23) hP2 hP3
  exact (t01.trans t12).trans t23

private lemma size_aStepTrace {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < n) :
    (aStepTrace y hy hm1 hm).size ≤ n * (3 * n + 7) + 2 := by
  unfold aStepTrace
  simp only [CPTrace.size_trans, CPTrace.size_single, size_castEnds]
  have h := size_bLoopAux y hy hm 1 (m - 1) (by omega)
  have hmle : m - 1 ≤ n := by omega
  nlinarith

private noncomputable def aLoopAux {n : ℕ} (y : Fin n → σ)
    (hy : Function.Injective y) (m : ℕ) (hm1 : 1 ≤ m) :
    ∀ d : ℕ, m + d = n →
    CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      {sumAtMostOneIneq y m}
      {sumAtMostOneIneq y n}
  | 0, hd => by
    have hmn : m = n := hd
    refine castEnds rfl (by rw [hmn]) (CPTrace.refl ?_)
    refine ⟨by simp, fun I hI ↦ ?_⟩
    rw [Finset.mem_singleton] at hI
    subst hI
    exact coeffBounded_sumAtMostOneIneq y hy m
  | d + 1, hd =>
    have hmn : m < n := by omega
    (aStepTrace y hy hm1 hmn).trans (aLoopAux y hy (m + 1) (by omega) d (by omega))

private lemma size_aLoopAux {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (m : ℕ) (hm1 : 1 ≤ m) (d : ℕ) (hd : m + d = n) :
    (aLoopAux y hy m hm1 d hd).size ≤ d * (n * (3 * n + 7) + 2) := by
  induction d generalizing m with
  | zero =>
    simp [aLoopAux, size_castEnds, CPTrace.size_refl]
  | succ d ih =>
    simp only [aLoopAux, CPTrace.size_trans]
    have h1 := size_aStepTrace y hy hm1 (by omega)
    have h2 := ih (m + 1) (by omega) (by omega)
    nlinarith

/-- **Lemma 5.2 (trace form)**: for any injective family `y : Fin n → σ` with `n ≥ 1`,
$\sum_{i < n} y_i \le 1$ is derivable from `pairAtMostOneSet y` in inequality space `≤ 4`
with coefficients bounded by `2` and polynomial size. -/
noncomputable def lemma_5_2_trace {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (hn : 1 ≤ n) :
    CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      ∅ {sumAtMostOneIneq y n} := by
  let A₁ : LinIneq σ := sumAtMostOneIneq y 1
  have hA₁_bool : IsBoolAxiom A₁ := by
    dsimp only [A₁]
    rw [sumAtMostOneIneq_one y hn]
    exact isBoolAxiom_boolAxiomNeg (y ⟨0, hn⟩)
  have hA₁_cb : CoeffBounded 2 A₁ := coeffBounded_sumAtMostOneIneq y hy 1
  have hP0 : (∅ : Finset (LinIneq σ)).card ≤ 4 ∧
      ∀ I ∈ (∅ : Finset (LinIneq σ)), CoeffBounded 2 I :=
    ⟨by simp, fun _ hI ↦ absurd hI (Finset.notMem_empty _)⟩
  have hP1 : ({A₁} : Finset (LinIneq σ)).card ≤ 4 ∧
      ∀ I ∈ ({A₁} : Finset (LinIneq σ)), CoeffBounded 2 I :=
    ⟨by simp, fun I hI ↦ by rw [Finset.mem_singleton] at hI; subst hI; exact hA₁_cb⟩
  have t01 : CPTrace (pairAtMostOneSet y)
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) ∅ {A₁} := by
    have hins : IsInsertConfig ∅ {A₁} A₁ := by
      rw [isInsertConfig_iff]
      intro I
      simp
    exact CPTrace.single (IsCPStep.of_inference (IsCPInference.of_boolAxiom hA₁_bool) hins) hP0 hP1
  exact t01.trans (aLoopAux y hy 1 le_rfl (n - 1) (by omega))

theorem size_lemma_5_2_trace {n : ℕ} (y : Fin n → σ) (hy : Function.Injective y)
    (hn : 1 ≤ n) :
    (lemma_5_2_trace y hy hn).size ≤ 4 * n ^ 3 + 12 * n ^ 2 + 2 * n + 2 := by
  unfold lemma_5_2_trace
  rw [CPTrace.size_trans, CPTrace.size_single]
  have h := size_aLoopAux y hy 1 le_rfl (n - 1) (by omega)
  have hle : n - 1 ≤ n := Nat.sub_le n 1
  nlinarith

/-- **Lemma 5.2**: for `n ≥ 1`, given $y_i + y_j \le 1$ for all $i < j < n$, there is a
$\mathrm{CP}^2$ derivation of $\sum_{i < n} y_i \le 1$ in inequality space at most `4` and
polynomial size. -/
theorem lemma_5_2 {n : ℕ} (hn : 1 ≤ n) :
    ∃ π : CPSpaceDeriv (pairAtMostOneSet (id : Fin n → Fin n)),
      π.Proves (sumAtMostOneIneq id n) ∧
      π.ineqSpace ≤ 4 ∧
      π.CoeffBounded 2 ∧
      π.size ≤ 4 * n ^ 3 + 12 * n ^ 2 + 2 * n + 2 := by
  let t := lemma_5_2_trace (id : Fin n → Fin n) Function.injective_id hn
  refine ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_proves (Finset.mem_singleton_self _),
    t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h.1,
    t.toCPSpaceDeriv_coeffBounded fun _ h ↦ h.2, ?_⟩
  rw [t.toCPSpaceDeriv_size]
  exact size_lemma_5_2_trace id Function.injective_id hn

end Lemma52

section Theorem51

private noncomputable def yCol {n : ℕ} (j : Fin n) (i : Fin (n + 1)) : Fin (n + 1) × Fin n :=
  (i, j)

private lemma yCol_injective {n : ℕ} (j : Fin n) : Function.Injective (yCol j) := by
  intro i₁ i₂ h
  exact (Prod.ext_iff.mp h).1

private lemma pairAtMostOneSet_yCol_subset {n : ℕ} (j : Fin n) :
    pairAtMostOneSet (yCol j) ⊆ phpCP n := by
  classical
  intro I hI
  rw [pairAtMostOneSet, Finset.mem_image] at hI
  rcases hI with ⟨⟨i₁, i₂⟩, hp, rfl⟩
  rw [Finset.mem_filter] at hp
  have hEq : pairAtMostOneIneq (yCol j) i₁ i₂ = phpHoleIneq n i₁ i₂ j := by
    rw [phpHoleIneq_def]
    rfl
  rw [hEq]
  exact phpHoleIneq_mem_phpCP hp.2 j

private noncomputable def colSumIneq (n : ℕ) (j : Fin n) : LinIneq (Fin (n + 1) × Fin n) :=
  sumAtMostOneIneq (yCol j) (n + 1)

private lemma colSumIneq_eq (n : ℕ) (j : Fin n) :
    colSumIneq n j = ⟨∑ i : Fin (n + 1), Finsupp.single (i, j) (-1), -1⟩ := by
  have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < n + 1) = Finset.univ := by
    ext i
    simp [Nat.le_of_lt_succ i.isLt]
  unfold colSumIneq sumAtMostOneIneq yCol
  rw [hfilt]

private noncomputable def runningColSumIneq (n r : ℕ) : LinIneq (Fin (n + 1) × Fin n) :=
  ⟨∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r),
      ∑ i : Fin (n + 1), Finsupp.single (i, j) (-1),
    -(r : ℤ)⟩

private lemma runningColSumIneq_one (n : ℕ) (hn : 0 < n) :
    runningColSumIneq n 1 = colSumIneq n ⟨0, hn⟩ := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < 1) = {⟨0, hn⟩} := by
    ext j
    simp [Fin.ext_iff]
  unfold runningColSumIneq
  rw [hfilt, Finset.sum_singleton, colSumIneq_eq]
  simp

private lemma runningColSumIneq_succ (n r : ℕ) (hr : r < n) :
    runningColSumIneq n r + colSumIneq n ⟨r, hr⟩ = runningColSumIneq n (r + 1) := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hr_not : (⟨r, hr⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r) := by
    simp
  ext x
  · rw [LinIneq.coeff_add, colSumIneq_eq]
    change (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r),
        ∑ i : Fin (n + 1), Finsupp.single (i, j) (-1)) x +
      (∑ i : Fin (n + 1), Finsupp.single (i, ⟨r, hr⟩) (-1)) x =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r + 1),
        ∑ i : Fin (n + 1), Finsupp.single (i, j) (-1)) x
    rw [hfilt, Finset.sum_insert hr_not, Finsupp.add_apply, add_comm]
  · rw [LinIneq.rhs_add, colSumIneq_eq]
    change -(r : ℤ) + (-1) = -((r + 1 : ℕ) : ℤ)
    push_cast
    ring

private lemma coeffBounded_runningColSumIneq (n r : ℕ) :
    CoeffBounded 2 (runningColSumIneq n r) := by
  rw [coeffBounded_iff]
  rintro ⟨i, j⟩
  change ((∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ (j' : ℕ) < r),
      ∑ i' : Fin (n + 1), Finsupp.single (i', j') (-1)) (i, j)).natAbs ≤ 2
  rw [finset_sum_finsupp_apply]
  have hinner : ∀ j' : Fin n,
      (∑ i' : Fin (n + 1), Finsupp.single (i', j') (-1)) (i, j) =
        if j' = j then -1 else 0 := by
    intro j'
    rw [finset_sum_finsupp_apply]
    by_cases hj : j' = j
    · subst hj
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [hi']
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      exact Finset.sum_eq_zero fun i' _ ↦
        Finsupp.single_eq_of_ne (fun h ↦ hj (Prod.ext_iff.mp h).2.symm)
  simp_rw [hinner]
  by_cases hjr : (j : ℕ) < r
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hjnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr⟩) hjnot
  · rw [Finset.sum_eq_zero]
    · decide
    · intro j' hj'
      rw [Finset.mem_filter] at hj'
      have hne : j' ≠ j := fun hEq ↦ hjr (hEq ▸ hj'.2)
      simp [hne]

private noncomputable def colStepTrace (n r : ℕ) (hr : r < n) :
    CPTrace (phpCP n)
      (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      {runningColSumIneq n r}
      {runningColSumIneq n (r + 1)} := by
  classical
  let R := runningColSumIneq n r
  let H := colSumIneq n ⟨r, hr⟩
  let R' := runningColSumIneq n (r + 1)
  have hR_cb : CoeffBounded 2 R := coeffBounded_runningColSumIneq n r
  have hH_cb : CoeffBounded 2 H :=
    coeffBounded_sumAtMostOneIneq (yCol ⟨r, hr⟩) (yCol_injective _) _
  have hR'_cb : CoeffBounded 2 R' := coeffBounded_runningColSumIneq n (r + 1)
  have hsub : pairAtMostOneSet (yCol ⟨r, hr⟩) ⊆ phpCP n ∪ {R} :=
    (pairAtMostOneSet_yCol_subset ⟨r, hr⟩).trans Finset.subset_union_left
  let tCol : CPTrace (phpCP n ∪ {R})
      (fun X ↦ X.card ≤ 4 ∧ ∀ I ∈ X, CoeffBounded 2 I) ∅ {H} :=
    (lemma_5_2_trace (yCol ⟨r, hr⟩) (yCol_injective _) (Nat.succ_pos n)).mono
      hsub (fun _ h ↦ h)
  have hP_frame : ∀ X : Finset (LinIneq (Fin (n + 1) × Fin n)),
      (X.card ≤ 4 ∧ ∀ Y ∈ X, CoeffBounded 2 Y) →
      (({R} ∪ X).card ≤ 5 ∧ ∀ Y ∈ {R} ∪ X, CoeffBounded 2 Y) := by
    intro X ⟨hXc, hXQ⟩
    refine ⟨?_, fun Y hY ↦ ?_⟩
    · calc ({R} ∪ X).card ≤ ({R} : Finset _).card + X.card := Finset.card_union_le _ _
        _ ≤ 1 + 4 := Nat.add_le_add (by simp) hXc
        _ = 5 := rfl
    · rcases Finset.mem_union.mp hY with hYR | hYX
      · rw [Finset.mem_singleton] at hYR; subst hYR; exact hR_cb
      · exact hXQ Y hYX
  let t1 : CPTrace (phpCP n)
      (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      {R} {R, H} :=
    castEnds (Finset.union_empty {R}) (Finset.singleton_union R {H})
      (tCol.frameWithAxioms (P' := fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I) hP_frame)
  let M1 : Finset (LinIneq (Fin (n + 1) × Fin n)) := {R, H}
  let M2 : Finset (LinIneq (Fin (n + 1) × Fin n)) := insert R' M1
  let M3 : Finset (LinIneq (Fin (n + 1) × Fin n)) := {R'}
  have hP1 : M1.card ≤ 5 ∧ ∀ I ∈ M1, CoeffBounded 2 I := by
    refine ⟨(Finset.card_insert_le _ _).trans (by simp), fun I hI ↦ ?_⟩
    simp only [M1, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  have hP2 : M2.card ≤ 5 ∧ ∀ I ∈ M2, CoeffBounded 2 I := by
    have hM1c : M1.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    refine ⟨(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hM1c) |>.trans (by decide),
      fun I hI ↦ ?_⟩
    rcases Finset.mem_insert.mp hI with rfl | hI1
    · exact hR'_cb
    · exact hP1.2 I hI1
  have hP3 : M3.card ≤ 5 ∧ ∀ I ∈ M3, CoeffBounded 2 I :=
    ⟨by simp [M3], fun I hI ↦ by rw [Finset.mem_singleton] at hI; subst hI; exact hR'_cb⟩
  have hcomb : IsPosLinComb M1 R' := by
    have hadd := IsPosLinComb.add (M := M1)
      (Finset.mem_insert_self R {H}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self H))
    rwa [runningColSumIneq_succ n r hr] at hadd
  have t2 : CPTrace (phpCP n)
      (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I) M1 M2 :=
    CPTrace.single
      (IsCPStep.of_inference (IsCPInference.of_posLinComb hcomb) (isInsertConfig_insert M1 R'))
      hP1 hP2
  have t3 : CPTrace (phpCP n)
      (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I) M2 M3 :=
    CPTrace.single
      (IsCPStep.of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self R' M1)))
      hP2 hP3
  exact (t1.trans t2).trans t3

private lemma size_colStepTrace (n r : ℕ) (hr : r < n) :
    (colStepTrace n r hr).size ≤ 4 * (n + 1) ^ 3 + 12 * (n + 1) ^ 2 + 2 * (n + 1) + 4 := by
  classical
  unfold colStepTrace colSumIneq
  simp only [CPTrace.size_trans]
  erw [size_castEnds, CPTrace.size_frameWithAxioms, CPTrace.size_mono,
    CPTrace.size_single, CPTrace.size_single]
  have h := size_lemma_5_2_trace (yCol (n := n) ⟨r, hr⟩) (yCol_injective _) (Nat.succ_pos n)
  omega

private noncomputable def colLoopAux (n r : ℕ) :
    ∀ d : ℕ, r + d = n →
    CPTrace (phpCP n)
      (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I)
      {runningColSumIneq n r}
      {runningColSumIneq n n}
  | 0, hd => by
    have hrn : r = n := hd
    refine castEnds rfl (by rw [hrn]) (CPTrace.refl ?_)
    refine ⟨by simp, fun I hI ↦ ?_⟩
    rw [Finset.mem_singleton] at hI
    subst hI
    exact coeffBounded_runningColSumIneq n r
  | d + 1, hd =>
    have hr : r < n := by omega
    (colStepTrace n r hr).trans (colLoopAux n (r + 1) d (by omega))

private lemma size_colLoopAux (n r d : ℕ) (hd : r + d = n) :
    (colLoopAux n r d hd).size ≤
      d * (4 * (n + 1) ^ 3 + 12 * (n + 1) ^ 2 + 2 * (n + 1) + 4) := by
  induction d generalizing r with
  | zero =>
    simp [colLoopAux, size_castEnds, CPTrace.size_refl]
  | succ d ih =>
    simp only [colLoopAux, CPTrace.size_trans]
    have h1 := size_colStepTrace n r (by omega)
    have h2 := ih (r + 1) (by omega)
    nlinarith

private noncomputable def afterPigeonsIneq (n m : ℕ) : LinIneq (Fin (n + 1) × Fin n) :=
  ⟨∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ m ≤ (i : ℕ)),
      ∑ j : Fin n, Finsupp.single (i, j) (-1),
    (m : ℤ) - (n : ℤ)⟩

private lemma afterPigeonsIneq_zero (n : ℕ) :
    afterPigeonsIneq n 0 = runningColSumIneq n n := by
  have hfilt1 : Finset.univ.filter (fun i : Fin (n + 1) ↦ 0 ≤ (i : ℕ)) = Finset.univ := by
    ext i; simp
  have hfilt2 : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  unfold afterPigeonsIneq runningColSumIneq
  rw [hfilt1, hfilt2, Finset.sum_comm]
  simp

private lemma afterPigeonsIneq_full (n : ℕ) :
    afterPigeonsIneq n (n + 1) = LinIneq.zeroLeOne := by
  have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ n + 1 ≤ (i : ℕ)) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  unfold afterPigeonsIneq
  rw [hfilt, Finset.sum_empty, LinIneq.zeroLeOne_def]
  ext x
  · rfl
  · simp

private lemma afterPigeonsIneq_step (n m : ℕ) (hm : m < n + 1) :
    afterPigeonsIneq n m + (1 : ℤ) • phpPigeonIneq n ⟨m, hm⟩ = afterPigeonsIneq n (m + 1) := by
  have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ m ≤ (i : ℕ)) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin (n + 1) ↦ m + 1 ≤ (i : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hm_not : (⟨m, hm⟩ : Fin (n + 1)) ∉
      Finset.univ.filter (fun i : Fin (n + 1) ↦ m + 1 ≤ (i : ℕ)) := by
    simp
  have hcancel : (∑ j : Fin n, Finsupp.single ((⟨m, hm⟩ : Fin (n + 1)), j) (-1)) +
      (∑ j : Fin n, Finsupp.single ((⟨m, hm⟩ : Fin (n + 1)), j) 1) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      ext ⟨i', j'⟩
      simp
  ext x
  · rw [LinIneq.coeff_add, LinIneq.coeff_smul, one_smul, phpPigeonIneq_def]
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ m ≤ (i : ℕ)),
        ∑ j : Fin n, Finsupp.single (i, j) (-1)) x +
      (∑ j : Fin n, Finsupp.single ((⟨m, hm⟩ : Fin (n + 1)), j) 1) x =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ m + 1 ≤ (i : ℕ)),
        ∑ j : Fin n, Finsupp.single (i, j) (-1)) x
    rw [hfilt, Finset.sum_insert hm_not, Finsupp.add_apply, add_right_comm, ← Finsupp.add_apply,
      hcancel, Finsupp.zero_apply, zero_add]
  · rw [LinIneq.rhs_add, LinIneq.rhs_smul, phpPigeonIneq_def]
    change ((m : ℤ) - (n : ℤ)) + 1 * 1 = ((m + 1 : ℕ) : ℤ) - (n : ℤ)
    push_cast
    ring

private lemma coeffBounded_afterPigeonsIneq (n m : ℕ) :
    CoeffBounded 2 (afterPigeonsIneq n m) := by
  rw [coeffBounded_iff]
  rintro ⟨i, j⟩
  change ((∑ i' ∈ Finset.univ.filter (fun i' : Fin (n + 1) ↦ m ≤ (i' : ℕ)),
      ∑ j' : Fin n, Finsupp.single (i', j') (-1)) (i, j)).natAbs ≤ 2
  rw [finset_sum_finsupp_apply]
  have hinner : ∀ i' : Fin (n + 1),
      (∑ j' : Fin n, Finsupp.single (i', j') (-1)) (i, j) =
        if i' = i then -1 else 0 := by
    intro i'
    rw [finset_sum_finsupp_apply]
    by_cases hi : i' = i
    · subst hi
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      exact Finset.sum_eq_zero fun j' _ ↦
        Finsupp.single_eq_of_ne (fun h ↦ hi (Prod.ext_iff.mp h).1.symm)
  simp_rw [hinner]
  by_cases him : m ≤ (i : ℕ)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · intro hinot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩) hinot
  · rw [Finset.sum_eq_zero]
    · decide
    · intro i' hi'
      rw [Finset.mem_filter] at hi'
      have hne : i' ≠ i := fun hEq ↦ him (hEq ▸ hi'.2)
      simp [hne]

private lemma coeffBounded_phpPigeonIneq (n : ℕ) (i : Fin (n + 1)) :
    CoeffBounded 2 (phpPigeonIneq n i) := by
  rw [coeffBounded_iff]
  rintro ⟨i', j'⟩
  rw [phpPigeonIneq_def]
  change ((∑ j : Fin n, Finsupp.single (i, j) (1 : ℤ)) (i', j')).natAbs ≤ 2
  rw [finset_sum_finsupp_apply]
  by_cases hi : i = i'
  · subst hi
    rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [hj]
    · intro hj; exact absurd (Finset.mem_univ j') hj
  · rw [Finset.sum_eq_zero]
    · decide
    · intro j _; exact Finsupp.single_eq_of_ne (fun h ↦ hi (Prod.ext_iff.mp h).1.symm)

private lemma foldl_afterPigeons (n : ℕ) (k : ℕ) (hk : k ≤ n + 1) :
    let terms : List (ℕ × LinIneq (Fin (n + 1) × Fin n)) :=
      (List.finRange (n + 1)).map fun i ↦ (1, phpPigeonIneq n i)
    (terms.take k).foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) (afterPigeonsIneq n 0) =
      afterPigeonsIneq n k := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n + 1 := hk
    have htake : ((List.finRange (n + 1)).map fun i ↦ (1, phpPigeonIneq n i)).take (k + 1) =
        ((List.finRange (n + 1)).map fun i ↦ (1, phpPigeonIneq n i)).take k ++
          [(1, phpPigeonIneq n ⟨k, hk'⟩)] := by
      rw [← List.map_take, ← List.map_take, List.take_succ_eq_append_getElem (by simp; omega),
        List.map_append, List.map_singleton]
      simp [List.getElem_finRange]
    rw [htake, List.foldl_append, ih (Nat.le_of_lt hk')]
    simp only [List.foldl_cons, List.foldl_nil, Nat.cast_one]
    exact afterPigeonsIneq_step n k hk'

/-- **Theorem 5.1**: for every `n : ℕ`, $\mathrm{PHP}_n$ has a polynomial-size $\mathrm{CP}^2$
refutation with inequality space at most `5`. -/
theorem theorem_5_1 (n : ℕ) :
    ∃ π : CPSpaceDeriv (phpCP n),
      π.IsRefutation ∧
      π.ineqSpace ≤ 5 ∧
      π.CoeffBounded 2 ∧
      π.size ≤ 4 * (n + 1) ^ 4 + 12 * (n + 1) ^ 3 + 10 * (n + 1) ^ 2 + 10 * (n + 1) + 5 := by
  by_cases hn : n = 0
  · subst hn
    have hmem : (LinIneq.zeroLeOne : LinIneq (Fin 1 × Fin 0)) ∈ phpCP 0 := by
      have h0 : phpPigeonIneq 0 0 = LinIneq.zeroLeOne := by
        rw [phpPigeonIneq_def]
        ext x
        · simp [Finset.univ_eq_empty]
        · rfl
      rw [← h0]
      exact phpPigeonIneq_mem_phpCP 0 0
    have hcb : CoeffBounded 2 (LinIneq.zeroLeOne : LinIneq (Fin 1 × Fin 0)) :=
      CoeffBounded.zeroLeOne 2
    have hP0 : (∅ : Finset (LinIneq (Fin 1 × Fin 0))).card ≤ 5 ∧
        ∀ I ∈ (∅ : Finset (LinIneq (Fin 1 × Fin 0))), CoeffBounded 2 I :=
      ⟨by decide, fun _ hI ↦ absurd hI (Finset.notMem_empty _)⟩
    have hP1 : ({LinIneq.zeroLeOne} : Finset (LinIneq (Fin 1 × Fin 0))).card ≤ 5 ∧
        ∀ I ∈ ({LinIneq.zeroLeOne} : Finset (LinIneq (Fin 1 × Fin 0))), CoeffBounded 2 I :=
      ⟨by decide, fun I hI ↦ by rw [Finset.mem_singleton] at hI; subst hI; exact hcb⟩
    have hins : IsInsertConfig (∅ : Finset (LinIneq (Fin 1 × Fin 0)))
        {LinIneq.zeroLeOne} LinIneq.zeroLeOne := by
      rw [isInsertConfig_iff]
      intro I
      simp
    let t : CPTrace (phpCP 0) (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I)
        ∅ {LinIneq.zeroLeOne} :=
      CPTrace.single (IsCPStep.of_axiom hmem hins) hP0 hP1
    refine ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_isRefutation (Finset.mem_singleton_self _),
      t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h.1,
      t.toCPSpaceDeriv_coeffBounded fun _ h ↦ h.2, ?_⟩
    rw [t.toCPSpaceDeriv_size, CPTrace.size_single]
    decide
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let tFirst : CPTrace (phpCP n)
        (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I)
        ∅ {runningColSumIneq n 1} :=
      castEnds rfl (by rw [runningColSumIneq_one n hnpos]; rfl)
        ((lemma_5_2_trace (yCol (n := n) ⟨0, hnpos⟩)
          (yCol_injective _) (Nat.succ_pos n)).mono
          (pairAtMostOneSet_yCol_subset ⟨0, hnpos⟩)
          (fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans (by decide), h2⟩))
    let tCols : CPTrace (phpCP n)
        (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I)
        ∅ {runningColSumIneq n n} :=
      tFirst.trans (colLoopAux n 1 (n - 1) (by omega))
    let terms : List (ℕ × LinIneq (Fin (n + 1) × Fin n)) :=
      (List.finRange (n + 1)).map fun i ↦ (1, phpPigeonIneq n i)
    have hterms : ∀ p ∈ terms, 0 < p.1 ∧
        (p.2 ∈ phpCP n ∨ IsBoolAxiom p.2) ∧ CoeffBounded 2 p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact ⟨Nat.one_pos, Or.inl (phpPigeonIneq_mem_phpCP n i), coeffBounded_phpPigeonIneq n i⟩
    have hpartial : ∀ k ≤ terms.length,
        CoeffBounded 2 ((terms.take k).foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2)
          (afterPigeonsIneq n 0)) := by
      intro k hk
      have hk' : k ≤ n + 1 := by simpa [terms] using hk
      rw [foldl_afterPigeons n k hk']
      exact coeffBounded_afterPigeonsIneq n k
    have hfold_end : terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) (afterPigeonsIneq n 0) =
        LinIneq.zeroLeOne := by
      have hlen : terms.length = n + 1 := by simp [terms]
      rw [← List.take_length (l := terms), hlen, foldl_afterPigeons n (n + 1) le_rfl,
        afterPigeonsIneq_full]
    let tPigeons : CPTrace (phpCP n)
        (fun X ↦ X.card ≤ 5 ∧ ∀ I ∈ X, CoeffBounded 2 I)
        {runningColSumIneq n n} {LinIneq.zeroLeOne} :=
      castEnds (by rw [afterPigeonsIneq_zero]) (by rw [hfold_end])
        ((lemma_2_1_add_axioms (F := phpCP n) (Q := CoeffBounded 2)
          (afterPigeonsIneq n 0) terms (coeffBounded_afterPigeonsIneq n 0) hterms hpartial).mono
          (Finset.Subset.refl _) (fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans (by decide), h2⟩))
    let t := tCols.trans tPigeons
    refine ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_isRefutation (Finset.mem_singleton_self _),
      t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h.1,
      t.toCPSpaceDeriv_coeffBounded fun _ h ↦ h.2, ?_⟩
    rw [t.toCPSpaceDeriv_size]
    have h1 : tFirst.size ≤ 4 * (n + 1) ^ 3 + 12 * (n + 1) ^ 2 + 2 * (n + 1) + 2 := by
      dsimp only [tFirst]
      rw [size_castEnds, CPTrace.size_mono]
      exact size_lemma_5_2_trace (yCol (n := n) ⟨0, hnpos⟩)
        (yCol_injective _) (Nat.succ_pos n)
    have h2 := size_colLoopAux n 1 (n - 1) (by omega)
    have h3 : tPigeons.size = 3 * (n + 1) := by
      dsimp only [tPigeons]
      rw [size_castEnds, CPTrace.size_mono, size_lemma_2_1_add_axioms]
      simp [terms]
    have hsz : t.size = tFirst.size + (colLoopAux n 1 (n - 1) (by omega)).size +
        tPigeons.size := by
      dsimp only [t, tCols]
      simp [CPTrace.size_trans]
    have hle : n - 1 ≤ n := Nat.sub_le n 1
    nlinarith

end Theorem51

end Papers.lipics_ccc_2015_433
