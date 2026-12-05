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
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space Lower Bounds for Small-Coefficient Cutting Planes

Formalization of Section 6 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*:

* Definition 6.1 (`IsSSymmetric`): $s$-symmetric sets of Boolean assignments, together with
  falsifying sets (`falsifyingSet`, `falsifyingSetConfig`) and $k$-assignments (`IsKAssignment`).
* Lemma 6.2 (`lemma_6_2_ineq`, `lemma_6_2_config`): falsifying sets of inequalities with at most
  $b$ distinct coefficients are $b$-symmetric, and falsifying sets of size-$c$ configurations of
  such inequalities are $b^c$-symmetric.
* Lemma 6.3 (`lemma_6_3`): a refutation of $\mathrm{CT}_n$ of space $c$ and at most $b$ distinct
  coefficients induces a sequence of $b^c$-symmetric sets stepping from $\emptyset$ to `Set.univ`
  by shrinking or inserting a single assignment.
* Lemma 6.4 (`symmKCardSet`, `lemma_6_4`): the set $S(s, k)$ of cardinalities of $s$-symmetric
  sets of $k$-assignments satisfies $|S(s, k)| < n^s 2^{k^s}$.
* Theorem 6.5 (`symmetric_sequence_lower_bound`, `theorem_6_5`): $b^c \ge \sqrt{\log_2 \log_2 n}$
  for any refutation of $\mathrm{CT}_n$ with space $c$ and at most $b$ distinct coefficients.
* Theorem 6.6 (`theorem_6_6`, `theorem_6_6_asymptotic`): $\mathrm{CT}_n$ requires inequality space
  $\Omega(\log \log \log n)$ in $\mathrm{CP}^k$ for any fixed $k \in \mathbb{N}$.
* Corollary 6.7 (`paddedCT`, `corollary_6_7`): a padded family of CNFs of linear size with
  linear-size Resolution refutations requiring superconstant $\mathrm{CP}^k$ inequality space.
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 1. Definition 6.1: $s$-Symmetry, Falsifying Sets, and $k$-Assignments -/

section Definitions

/-- **Definition 6.1**: A set `A` of Boolean assignments on `Fin n` is `s`-symmetric if there is a
partition of `Fin n` into `s` (possibly empty) blocks, represented by `f : Fin n → Fin s`, such
that `A` is closed under every permutation of `Fin n` preserving every block. -/
def IsSSymmetric {n : ℕ} (s : ℕ) (A : Set (Fin n → Bool)) : Prop :=
  ∃ f : Fin n → Fin s,
    ∀ (π : Equiv.Perm (Fin n)), (∀ i, f (π i) = f i) → ∀ α ∈ A, (α ∘ π) ∈ A

/-- The set of Boolean assignments falsifying a linear inequality `I`. -/
def falsifyingSet {n : ℕ} (I : LinIneq (Fin n)) : Set (Fin n → Bool) :=
  { α | ¬ I.eval α }

/-- The set of Boolean assignments falsifying at least one inequality in configuration `M`. -/
def falsifyingSetConfig {n : ℕ} (M : Finset (LinIneq (Fin n))) : Set (Fin n → Bool) :=
  { α | ∃ I ∈ M, ¬ I.eval α }

/-- A Boolean assignment on `Fin n` is a `k`-assignment if it assigns `true` to exactly `k`
variables. -/
def IsKAssignment {n : ℕ} (k : ℕ) (α : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i ↦ α i = true).card = k

@[simp] theorem mem_falsifyingSet {n : ℕ} {I : LinIneq (Fin n)} {α : Fin n → Bool} :
    α ∈ falsifyingSet I ↔ ¬ I.eval α := Iff.rfl

theorem mem_falsifyingSetConfig {n : ℕ} {M : Finset (LinIneq (Fin n))} {α : Fin n → Bool} :
    α ∈ falsifyingSetConfig M ↔ ∃ I ∈ M, ¬ I.eval α := Iff.rfl

private lemma isKAssignment_comp_perm {n k : ℕ} {α : Fin n → Bool} (π : Equiv.Perm (Fin n))
    (hα : IsKAssignment k α) : IsKAssignment k (α ∘ π) := by
  unfold IsKAssignment at hα ⊢
  rw [← hα]
  refine Finset.card_bij (fun i _ ↦ π i) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨π.symm j, by simpa [Function.comp_apply] using hj, π.apply_symm_apply j⟩

private lemma isSSymmetric_inter_kAssignment {n s k : ℕ} {A : Set (Fin n → Bool)}
    (hA : IsSSymmetric s A) : IsSSymmetric s (A ∩ { α | IsKAssignment k α }) := by
  rcases hA with ⟨f, hf⟩
  exact ⟨f, fun π hπ α ⟨hαA, hαk⟩ ↦ ⟨hf π hπ α hαA, isKAssignment_comp_perm π hαk⟩⟩

private lemma card_kAssignments (n k : ℕ) :
    (by classical exact (Finset.univ.filter fun α : Fin n → Bool ↦ IsKAssignment k α).card) =
      n.choose k := by
  classical
  calc (Finset.univ.filter fun α : Fin n → Bool ↦ IsKAssignment k α).card
      = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun α _ ↦ Finset.univ.filter fun i ↦ α i = true) ?_ ?_ ?_
        · intro α hα
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hα⟩
        · intro α₁ _ α₂ _ hEq
          funext i
          have hi : (i ∈ Finset.univ.filter fun j ↦ α₁ j = true) ↔
              (i ∈ Finset.univ.filter fun j ↦ α₂ j = true) := by rw [hEq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases h1 : α₁ i <;> cases h2 : α₂ i <;> simp_all
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          refine ⟨fun i ↦ decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by ext i; simp⟩
          unfold IsKAssignment
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [hfilt, hS.2]
    _ = n.choose k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Definitions

/-! ### 2. Lemma 6.2 and Lemma 6.3 -/

section Lemmas62And63

private lemma eval_linIneq_iff_sum_univ {n : ℕ} (I : LinIneq (Fin n)) (α : Fin n → Bool) :
    I.eval α ↔ (∑ x : Fin n, I.coeff x * (if α x then 1 else 0)) ≥ I.rhs := by
  rw [LinIneq.eval_def]
  have hsum : ∑ x ∈ I.coeff.support, I.coeff x * (if α x then 1 else 0) =
      ∑ x : Fin n, I.coeff x * (if α x then 1 else 0) :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  rw [hsum]

/-- **Lemma 6.2 (Part 1)**: If a linear inequality `I` on `Fin n` has at most `b` distinct
coefficients, then its falsifying set is `b`-symmetric. -/
theorem lemma_6_2_ineq {n b : ℕ} (I : LinIneq (Fin n)) (hb : distinctCoeffCount I ≤ b) :
    IsSSymmetric b (falsifyingSet I) := by
  rw [distinctCoeffCount_eq] at hb
  let S : Finset ℤ := Finset.univ.image I.coeff
  have hcard : Fintype.card S ≤ Fintype.card (Fin b) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hb
  rcases Function.Embedding.nonempty_of_card_le hcard with ⟨e⟩
  refine ⟨fun i ↦ e ⟨I.coeff i, Finset.mem_image_of_mem I.coeff (Finset.mem_univ i)⟩, ?_⟩
  intro π hπ α hα
  rw [mem_falsifyingSet] at hα ⊢
  intro heval
  apply hα
  rw [eval_linIneq_iff_sum_univ] at heval ⊢
  have hcoeff : ∀ i : Fin n, I.coeff (π i) = I.coeff i := fun i ↦
    congrArg Subtype.val (e.injective (hπ i))
  have hsum : ∑ x : Fin n, I.coeff x * (if (α ∘ π) x then 1 else 0) =
      ∑ x : Fin n, I.coeff x * (if α x then 1 else 0) := by
    calc ∑ x : Fin n, I.coeff x * (if (α ∘ π) x then 1 else 0)
        = ∑ x : Fin n, I.coeff (π x) * (if α (π x) then 1 else 0) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hcoeff x]; rfl
      _ = ∑ x : Fin n, I.coeff x * (if α x then 1 else 0) :=
          Equiv.sum_comp π (fun x ↦ I.coeff x * (if α x then 1 else 0))
  rwa [hsum] at heval

/-- **Lemma 6.2 (Part 2)**: If a configuration `M` has at most `c` inequalities, each with at most
`b` distinct coefficients (with `1 ≤ b` whenever `n ≥ 1`), then its falsifying set is
`b ^ c`-symmetric. -/
theorem lemma_6_2_config {n b c : ℕ} (M : Finset (LinIneq (Fin n)))
    (hc : M.card ≤ c) (hb1 : n = 0 ∨ 1 ≤ b) (hb : ∀ I ∈ M, distinctCoeffCount I ≤ b) :
    IsSSymmetric (b ^ c) (falsifyingSetConfig M) := by
  classical
  rcases hb1 with rfl | hb1
  · refine ⟨Fin.elim0, fun π _ α hα ↦ ?_⟩
    have hEq : α ∘ π = α := funext fun i ↦ Fin.elim0 i
    rwa [hEq]
  · have hsym : ∀ I : M, IsSSymmetric b (falsifyingSet I.1) :=
      fun I ↦ lemma_6_2_ineq I.1 (hb I.1 I.2)
    choose f hf using hsym
    have hcard : Fintype.card (M → Fin b) ≤ Fintype.card (Fin (b ^ c)) := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pow_le_pow_right hb1 hc
    rcases Function.Embedding.nonempty_of_card_le hcard with ⟨e⟩
    refine ⟨fun i ↦ e (fun I ↦ f I i), ?_⟩
    intro π hπ α hα
    rw [mem_falsifyingSetConfig] at hα ⊢
    rcases hα with ⟨I, hIM, hI⟩
    refine ⟨I, hIM, ?_⟩
    exact hf ⟨I, hIM⟩ π (fun i ↦ congrFun (e.injective (hπ i)) ⟨I, hIM⟩) α hI

/-- **Lemma 6.3**: Any Cutting Planes refutation of $\mathrm{CT}_n$ with inequality space at most
`c` and at most `b` distinct coefficients per inequality induces a sequence of `b ^ c`-symmetric
sets starting at `∅`, ending at `Set.univ`, and advancing at each step either by shrinking or by
inserting a single assignment. -/
theorem lemma_6_3 {n b c : ℕ} (π : CPSpaceDeriv (ctCP n)) (href : π.IsRefutation)
    (hc : π.ineqSpace ≤ c) (hb : π.DistinctCoeffBounded b) :
    ∃ (N : ℕ) (A : Fin (N + 1) → Set (Fin n → Bool)),
      A 0 = ∅ ∧ A (Fin.last N) = Set.univ ∧
      (∀ i, IsSSymmetric (b ^ c) (A i)) ∧
      ∀ i : Fin N, A i.succ ⊆ A i.castSucc ∨ ∃ α, A i.succ = insert α (A i.castSucc) := by
  rw [CPSpaceDeriv.isRefutation_iff] at href
  rw [CPSpaceDeriv.distinctCoeffBounded_iff] at hb
  have hlen : 0 < π.configs.length := List.length_pos_of_ne_nil π.nonempty
  let N : ℕ := π.configs.length - 1
  have hN : N + 1 = π.configs.length := Nat.sub_add_cancel hlen
  let A : Fin (N + 1) → Set (Fin n → Bool) :=
    fun i ↦ falsifyingSetConfig (π.configs[i.1]'(hN ▸ i.2))
  have hb1 : n = 0 ∨ 1 ≤ b := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      have hdz : distinctCoeffCount (LinIneq.zeroLeOne : LinIneq (Fin n)) ≤ b :=
        hb _ (List.getLast_mem π.nonempty) _ href
      rw [distinctCoeffCount_eq] at hdz
      have hpos : 0 < (Finset.univ.image (LinIneq.zeroLeOne : LinIneq (Fin n)).coeff).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
          ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _, by simp⟩⟩
      omega
  refine ⟨N, A, ?_, ?_, ?_, ?_⟩
  · have h0 : π.configs[0]'(hN ▸ (0 : Fin (N + 1)).2) = ∅ := by
      simpa [List.head_eq_getElem] using π.start_empty
    ext α
    simp [A, h0, falsifyingSetConfig]
  · have hlast : π.configs[N]'(hN ▸ (Fin.last N).2) = π.configs.getLast π.nonempty :=
      (List.getLast_eq_getElem _).symm
    ext α
    simp only [A, mem_falsifyingSetConfig, Set.mem_univ, iff_true]
    exact ⟨LinIneq.zeroLeOne, hlast.symm ▸ href, LinIneq.not_eval_zeroLeOne α⟩
  · intro i
    have hmem : π.configs[i.1]'(hN ▸ i.2) ∈ π.configs := List.getElem_mem _
    exact lemma_6_2_config _ ((π.ineqSpace_le_iff c).mp hc _ hmem) hb1 (hb _ hmem)
  · intro i
    have hi : i.1 + 1 < π.configs.length := by omega
    have hstep := (isCPStep_iff _ _ _).mp (π.step_valid i.1 hi)
    rcases hstep with ⟨J, hJF, hins⟩ | ⟨J, hinf, hins⟩ | hsub
    · right
      rw [isInsertConfig_iff] at hins
      rcases (mem_ctCP_iff n J).mp hJF with ⟨α, rfl⟩
      refine ⟨α, ?_⟩
      ext β
      simp only [A, Fin.val_succ, Fin.val_castSucc, mem_falsifyingSetConfig, Set.mem_insert_iff]
      constructor
      · rintro ⟨I, hI, hne⟩
        rcases (hins I).mp hI with rfl | hIM
        · left
          by_contra hβ
          exact hne ((eval_ctIneq_iff n α β).mpr hβ)
        · exact Or.inr ⟨I, hIM, hne⟩
      · rintro (rfl | ⟨I, hIM, hne⟩)
        · exact ⟨ctIneq n β, (hins _).mpr (Or.inl rfl),
            fun h ↦ (eval_ctIneq_iff n β β).mp h rfl⟩
        · exact ⟨I, (hins _).mpr (Or.inr hIM), hne⟩
    · left
      rw [isInsertConfig_iff] at hins
      intro β hβ
      rw [mem_falsifyingSetConfig] at hβ ⊢
      rcases hβ with ⟨I, hI, hne⟩
      rcases (hins I).mp hI with rfl | hIM
      · by_contra hall
        push Not at hall
        exact hne (hinf.eval hall)
      · exact ⟨I, hIM, hne⟩
    · left
      intro β ⟨I, hI, hne⟩
      exact ⟨I, hsub hI, hne⟩

end Lemmas62And63

/-! ### 3. Lemma 6.4: Counting Cardinalities of $s$-Symmetric Sets of $k$-Assignments -/

section Lemma64

/-- The finite set $S(s, k)$ of cardinalities of `s`-symmetric sets of `k`-assignments on
`Fin n`. -/
noncomputable def symmKCardSet (n s k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n.choose k + 1)).filter fun m ↦
    ∃ A : Finset (Fin n → Bool),
      (∀ α ∈ A, IsKAssignment k α) ∧
      IsSSymmetric s (A : Set (Fin n → Bool)) ∧
      A.card = m

theorem mem_symmKCardSet_iff {n s k m : ℕ} :
    m ∈ symmKCardSet n s k ↔
      ∃ A : Finset (Fin n → Bool),
        (∀ α ∈ A, IsKAssignment k α) ∧
        IsSSymmetric s (A : Set (Fin n → Bool)) ∧
        A.card = m := by
  classical
  unfold symmKCardSet
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · rintro ⟨A, hAk, hAsym, rfl⟩
    refine ⟨?_, A, hAk, hAsym, rfl⟩
    have hsub : A ⊆ Finset.univ.filter fun α : Fin n → Bool ↦ IsKAssignment k α :=
      fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAk α hα⟩
    have hle : A.card ≤ n.choose k :=
      (Finset.card_le_card hsub).trans_eq (card_kAssignments n k)
    omega

private abbrev WeakComp (s m : ℕ) :=
  { v : Fin s → Fin (m + 1) // ∑ j : Fin s, (v j : ℕ) = m }

private lemma sum_range_add_choose (m t : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (r + t).choose t = (m + t + 1).choose (t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + t = (m + t) + 1 := by omega
    rw [h1, add_comm, ← Nat.choose_succ_succ]

private lemma card_weakComp (t m : ℕ) :
    Fintype.card (WeakComp (t + 1) m) = (m + t).choose t := by
  induction t generalizing m with
  | zero =>
    rw [Nat.choose_zero_right]
    have : Unique (WeakComp 1 m) :=
      { default := ⟨fun _ ↦ ⟨m, Nat.lt_succ_self m⟩, by simp⟩
        uniq := fun v ↦ by
          ext j; fin_cases j; simpa using v.2 }
    exact Fintype.card_unique
  | succ t ih =>
    let e : WeakComp (t + 2) m ≃ Σ a : Fin (m + 1), WeakComp (t + 1) (m - a.1) :=
      { toFun := fun v ↦
          ⟨v.1 (Fin.last (t + 1)),
            ⟨fun j ↦ ⟨(v.1 j.castSucc).1, by
              have hsum := v.2
              rw [Fin.sum_univ_castSucc] at hsum
              have hj : (v.1 j.castSucc).1 ≤ ∑ k : Fin (t + 1), (v.1 k.castSucc).1 :=
                Finset.single_le_sum (f := fun k : Fin (t + 1) ↦ (v.1 k.castSucc).1)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
              omega⟩, by
              have hsum := v.2
              rw [Fin.sum_univ_castSucc] at hsum
              dsimp only
              omega⟩⟩
        invFun := fun ⟨a, w⟩ ↦
          ⟨Fin.snoc (fun j ↦ ⟨(w.1 j).1, by omega⟩) a, by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have _hw := w.2
            have ha : a.1 ≤ m := Nat.lt_succ_iff.mp a.2
            omega⟩
        left_inv := fun v ↦ by
          ext j
          refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
        right_inv := fun ⟨a, w⟩ ↦ by
          have hheq : ∀ (k₁ k₂ : ℕ), k₁ = k₂ → ∀ (x : WeakComp (t + 1) k₁)
              (y : WeakComp (t + 1) k₂), (∀ j, (x.1 j).1 = (y.1 j).1) → x ≍ y := by
            rintro k _ rfl x y h
            exact heq_of_eq (by ext j; exact h j)
          exact Sigma.ext (by simp) (hheq _ _ (by simp) _ _ fun j ↦ by simp) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [ih]
    have hrev : ∑ a : Fin (m + 1), (m - a.1 + t).choose t =
        ∑ r ∈ Finset.range (m + 1), (r + t).choose t := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (r + t).choose t) (m + 1)]
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
        (Equiv.sum_comp Fin.revPerm (fun r : Fin (m + 1) ↦ (r.1 + t).choose t))
      simp [Fin.val_rev]
    rw [hrev, sum_range_add_choose, add_assoc]

private lemma choose_succ_mul_succ (a b : ℕ) :
    (a + 1).choose (b + 1) * (b + 1) = (a + 1) * a.choose b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      rw [Nat.choose_succ_succ (a + 1) (b + 1), add_mul, ih (b + 1)]
      have h1 := ih b
      have h2 : (a + 1).choose (b + 1) * (b + 2) =
          (a + 1).choose (b + 1) * (b + 1) + (a + 1).choose (b + 1) := by ring
      rw [h2, h1, Nat.choose_succ_succ a b]
      ring

private lemma weakComp_card_lt {m t : ℕ} (hm : 2 ≤ m) :
    (m + t).choose t < m ^ (t + 1) := by
  induction t with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, zero_add, pow_one]
    omega
  | succ t ih =>
    cases t with
    | zero =>
      change (m + 1).choose 1 < m ^ 2
      rw [Nat.choose_one_right]
      nlinarith
    | succ t =>
      have hmul : (m + t + 2).choose (t + 2) * (t + 2) =
          (m + t + 2) * (m + t + 1).choose (t + 1) :=
        choose_succ_mul_succ (m + t + 1) (t + 1)
      have h1 : (m + t + 2) * (m + t + 1).choose (t + 1) < (m + t + 2) * m ^ (t + 2) :=
        Nat.mul_lt_mul_of_pos_left ih (by omega)
      have h2 : m + t + 2 ≤ m * (t + 2) := by nlinarith
      have h3 : (m + t + 2) * m ^ (t + 2) ≤ m ^ (t + 3) * (t + 2) := by
        calc (m + t + 2) * m ^ (t + 2)
            ≤ (m * (t + 2)) * m ^ (t + 2) := Nat.mul_le_mul_right _ h2
          _ = m ^ (t + 3) * (t + 2) := by ring
      exact Nat.lt_of_mul_lt_mul_right (by omega :
        (m + t + 2).choose (t + 2) * (t + 2) < m ^ (t + 3) * (t + 2))

private lemma exists_perm_of_profile_eq {n s : ℕ} (f : Fin n → Fin s) (α β : Fin n → Bool)
    (hprof : ∀ j : Fin s,
      ((Finset.univ.filter fun i ↦ f i = j).filter fun i ↦ α i = true).card =
      ((Finset.univ.filter fun i ↦ f i = j).filter fun i ↦ β i = true).card) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, f (π i) = f i) ∧ β = α ∘ π := by
  classical
  let P (j : Fin s) := { i : Fin n // f i = j }
  have hcardT : ∀ j : Fin s,
      Fintype.card { x : P j // β x.1 = true } = Fintype.card { x : P j // α x.1 = true } := by
    intro j
    have hEq : ∀ γ : Fin n → Bool,
        Fintype.card { x : P j // γ x.1 = true } =
        ((Finset.univ.filter fun i ↦ f i = j).filter fun i ↦ γ i = true).card := fun γ ↦ by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2⟩, x.2⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2⟩,
            (Finset.mem_filter.mp y.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hEq β, hEq α, hprof j]
  have hcardF : ∀ j : Fin s,
      Fintype.card { x : P j // ¬ β x.1 = true } =
      Fintype.card { x : P j // ¬ α x.1 = true } := fun j ↦ by
    have h1 := Fintype.card_congr (Equiv.sumCompl fun x : P j ↦ β x.1 = true)
    have h2 := Fintype.card_congr (Equiv.sumCompl fun x : P j ↦ α x.1 = true)
    rw [Fintype.card_sum] at h1 h2
    have hT := hcardT j
    omega
  let eB : ∀ j : Fin s, P j ≃ P j := fun j ↦
    (Equiv.sumCompl fun x : P j ↦ β x.1 = true).symm.trans
      ((Equiv.sumCongr (Fintype.equivOfCardEq (hcardT j))
        (Fintype.equivOfCardEq (hcardF j))).trans
        (Equiv.sumCompl fun x : P j ↦ α x.1 = true))
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight eB).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨π, fun i ↦ (eB (f i) ⟨i, rfl⟩).2, funext fun i ↦ ?_⟩
  change β i = α (eB (f i) ⟨i, rfl⟩).1
  dsimp only [eB, Equiv.trans_apply]
  by_cases h : β i = true
  · have hs : (Equiv.sumCompl fun x : P (f i) ↦ β x.1 = true).symm ⟨i, rfl⟩ =
        Sum.inl ⟨⟨i, rfl⟩, h⟩ := (Equiv.symm_apply_eq _).mpr rfl
    rw [hs]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact h.trans ((Fintype.equivOfCardEq (hcardT (f i)) ⟨⟨i, rfl⟩, h⟩).2).symm
  · have hs : (Equiv.sumCompl fun x : P (f i) ↦ β x.1 = true).symm ⟨i, rfl⟩ =
        Sum.inr ⟨⟨i, rfl⟩, h⟩ := (Equiv.symm_apply_eq _).mpr rfl
    rw [hs]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    have h1 : β i = false := Bool.eq_false_iff.mpr h
    have h2 : α ((Fintype.equivOfCardEq (hcardF (f i)) ⟨⟨i, rfl⟩, h⟩).1).1 = false :=
      Bool.eq_false_iff.mpr (Fintype.equivOfCardEq (hcardF (f i)) ⟨⟨i, rfl⟩, h⟩).2
    exact h1.trans h2.symm

private lemma card_fiber_profile {n s : ℕ} (f : Fin n → Fin s) (r : Fin s → ℕ) :
    (Finset.univ.filter fun α : Fin n → Bool ↦
      ∀ j : Fin s, ((Finset.univ.filter fun i ↦ f i = j).filter fun i ↦ α i = true).card =
        r j).card =
      ∏ j : Fin s, (Finset.univ.filter fun i ↦ f i = j).card.choose (r j) := by
  let B : Fin s → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i ↦ f i = j
  let P := ∀ j : Fin s, (B j).powersetCard (r j)
  have hcardP : Fintype.card P = ∏ j : Fin s, (B j).card.choose (r j) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_coe, Finset.card_powersetCard]
  rw [← hcardP, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun α j ↦
        ⟨(B j).filter fun i ↦ α.1 i = true,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
            (Finset.mem_filter.mp α.2).2 j⟩⟩
      invFun := fun S ↦
        ⟨fun i ↦ decide (i ∈ (S (f i)).1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
          have hfilt : ((B j).filter fun i ↦ decide (i ∈ (S (f i)).1) = true) = (S j).1 := by
            ext i
            simp only [Finset.mem_filter, B, Finset.mem_univ, true_and, decide_eq_true_eq]
            constructor
            · rintro ⟨rfl, hi⟩; exact hi
            · intro hi
              have hfj : f i = j :=
                (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (S j).2).1 hi)).2
              exact ⟨hfj, hfj.symm ▸ hi⟩
          rw [hfilt]
          exact (Finset.mem_powersetCard.mp (S j).2).2⟩⟩
      left_inv := fun α ↦ by ext i; simp [B]
      right_inv := fun S ↦ by
        ext j i
        simp only [Finset.mem_filter, B, Finset.mem_univ, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨rfl, hi⟩; exact hi
        · intro hi
          have hfj : f i = j :=
            (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (S j).2).1 hi)).2
          exact ⟨hfj, hfj.symm ▸ hi⟩ }

/-- **Lemma 6.4**: For `2 ≤ n` and `1 ≤ k`, the number of distinct cardinalities of `s`-symmetric
sets of `k`-assignments on `Fin n` is strictly less than `n ^ s * 2 ^ (k ^ s)`. -/
theorem lemma_6_4 {n s k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (symmKCardSet n s k).card < n ^ s * 2 ^ (k ^ s) := by
  classical
  cases s with
  | zero =>
    have hempty : symmKCardSet n 0 k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rcases mem_symmKCardSet_iff.mp hm with ⟨_, _, ⟨f, _⟩, _⟩
      exact Fin.elim0 (f ⟨0, by omega⟩)
    rw [hempty, Finset.card_empty]
    positivity
  | succ t =>
    by_cases hk1 : k = 1
    · subst hk1
      have hsub : symmKCardSet n (t + 1) 1 ⊆ Finset.range (n + 1) := by
        unfold symmKCardSet
        simp [Nat.choose_one_right]
      have hle : (symmKCardSet n (t + 1) 1).card ≤ n + 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hpow : n ≤ n ^ (t + 1) := le_self_pow₀ (by omega) (Nat.succ_ne_zero t)
      have h1 : (1 : ℕ) ^ (t + 1) = 1 := one_pow _
      rw [h1, pow_one]
      omega
    · have hk2 : 2 ≤ k := by omega
      let Phi : WeakComp (t + 1) n × Finset (WeakComp (t + 1) k) → ℕ :=
        fun p ↦ ∑ r ∈ p.2, ∏ j : Fin (t + 1), (p.1.1 j : ℕ).choose (r.1 j : ℕ)
      have hsub : symmKCardSet n (t + 1) k ⊆ Finset.univ.image Phi := by
        intro m hm
        rcases mem_symmKCardSet_iff.mp hm with ⟨A, hAk, ⟨f, hf⟩, rfl⟩
        let B : Fin (t + 1) → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i ↦ f i = j
        have hBsum : ∑ j : Fin (t + 1), (B j).card = n := by
          have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
            (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
          simpa [B] using h.symm
        let nv : WeakComp (t + 1) n :=
          ⟨fun j ↦ ⟨(B j).card, by
            have hle := Finset.single_le_sum (f := fun j' : Fin (t + 1) ↦ (B j').card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega⟩, hBsum⟩
        let Orb : WeakComp (t + 1) k → Finset (Fin n → Bool) := fun r ↦
          Finset.univ.filter fun α ↦
            ∀ j : Fin (t + 1), ((B j).filter fun i ↦ α i = true).card = (r.1 j : ℕ)
        let O : Finset (WeakComp (t + 1) k) :=
          Finset.univ.filter fun r ↦ ∃ α ∈ A, α ∈ Orb r
        have hAeq : A = O.biUnion Orb := by
          ext β
          simp only [Finset.mem_biUnion, O, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hβ
            have hβk : (Finset.univ.filter fun i ↦ β i = true).card = k := hAk β hβ
            have hsum : ∑ j : Fin (t + 1), ((B j).filter fun i ↦ β i = true).card = k := by
              have h := Finset.card_eq_sum_card_fiberwise (f := f)
                (s := Finset.univ.filter fun i ↦ β i = true) (t := Finset.univ)
                (fun _ _ ↦ Finset.mem_univ _)
              rw [hβk] at h
              rw [h]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1; ext i; simp [B, and_comm]
            let r : WeakComp (t + 1) k :=
              ⟨fun j ↦ ⟨((B j).filter fun i ↦ β i = true).card, by
                have hle := Finset.single_le_sum
                  (f := fun j' : Fin (t + 1) ↦ ((B j').filter fun i ↦ β i = true).card)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
                omega⟩, hsum⟩
            have hβOrb : β ∈ Orb r :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩
            exact ⟨r, ⟨β, hβ, hβOrb⟩, hβOrb⟩
          · rintro ⟨r, ⟨α, hαA, hαOrb⟩, hβOrb⟩
            have hprof : ∀ j : Fin (t + 1),
                ((B j).filter fun i ↦ α i = true).card =
                ((B j).filter fun i ↦ β i = true).card := fun j ↦ by
              rw [(Finset.mem_filter.mp hαOrb).2 j, (Finset.mem_filter.mp hβOrb).2 j]
            rcases exists_perm_of_profile_eq f α β hprof with ⟨π, hπf, rfl⟩
            exact hf π hπf α hαA
        have hdisj : Set.PairwiseDisjoint (O : Set (WeakComp (t + 1) k)) Orb := by
          intro r₁ _ r₂ _ hne
          change Disjoint (Orb r₁) (Orb r₂)
          rw [Finset.disjoint_left]
          intro α h1 h2
          apply hne
          ext j
          have e1 := (Finset.mem_filter.mp h1).2 j
          have e2 := (Finset.mem_filter.mp h2).2 j
          omega
        refine Finset.mem_image.mpr ⟨(nv, O), Finset.mem_univ _, ?_⟩
        rw [hAeq, Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun r _ ↦
          (card_fiber_profile f (fun j ↦ (r.1 j : ℕ))).symm
      have hle : (symmKCardSet n (t + 1) k).card ≤
          Fintype.card (WeakComp (t + 1) n) * 2 ^ Fintype.card (WeakComp (t + 1) k) := by
        calc (symmKCardSet n (t + 1) k).card
            ≤ (Finset.univ.image Phi).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (WeakComp (t + 1) n × Finset (WeakComp (t + 1) k))).card :=
              Finset.card_image_le
          _ = Fintype.card (WeakComp (t + 1) n) * 2 ^ Fintype.card (WeakComp (t + 1) k) := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset]
      have h1 : Fintype.card (WeakComp (t + 1) n) < n ^ (t + 1) := by
        rw [card_weakComp]; exact weakComp_card_lt hn
      have h2 : Fintype.card (WeakComp (t + 1) k) ≤ k ^ (t + 1) := by
        rw [card_weakComp]; exact le_of_lt (weakComp_card_lt hk2)
      exact hle.trans_lt
        (Nat.mul_lt_mul_of_lt_of_le' h1 (Nat.pow_le_pow_right (by norm_num) h2) (by positivity))

end Lemma64

/-! ### 4. Theorem 6.5 and Theorem 6.6 -/

section Theorems65And66

private lemma exists_eq_of_step_le_succ {N : ℕ} (g : Fin (N + 1) → ℕ)
    (h0 : g 0 = 0) (hstep : ∀ i : Fin N, g i.succ ≤ g i.castSucc + 1)
    {m : ℕ} (hm : m ≤ g (Fin.last N)) : ∃ i : Fin (N + 1), g i = m := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    have hle : m ≤ 0 := by simpa [h0] using hm
    omega
  | succ N ih =>
    by_cases heq : m = g (Fin.last (N + 1))
    · exact ⟨Fin.last (N + 1), heq.symm⟩
    · have hst := hstep (Fin.last N)
      have hlast : (Fin.last N).succ = Fin.last (N + 1) := rfl
      rw [hlast] at hst
      rcases ih (fun j ↦ g j.castSucc) h0 (fun j ↦ hstep j.castSucc) (by omega) with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

private lemma pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  have hprod : ∏ i ∈ Finset.range k, (n * (k - i)) ≤ ∏ i ∈ Finset.range k, (k * (n - i)) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm n k]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i hkn) (k * n)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_range,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hprod' : k.factorial * n ^ k ≤ k.factorial * (k ^ k * n.choose k) := by
    calc k.factorial * n ^ k = n ^ k * k.factorial := mul_comm _ _
      _ ≤ k ^ k * (k.factorial * n.choose k) := hprod
      _ = k.factorial * (k ^ k * n.choose k) := by ring
  exact Nat.le_of_mul_le_mul_left hprod' (Nat.factorial_pos k)

private lemma two_mul_succ_le_two_pow {s : ℕ} (hs : 4 ≤ s) : 2 * (s + 1) ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

private lemma two_mul_le_two_pow_sq {s : ℕ} (hs : 4 ≤ s) : 2 * s ≤ 2 ^ (s ^ 2) := by
  have h1 : 2 * s ≤ 2 ^ s := by have := two_mul_succ_le_two_pow hs; omega
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) s))

/-- Reusable semantic core of Theorem 6.5 (used in both Theorem 6.5 and Corollary 6.7): any
sequence of `s`-symmetric sets (`4 ≤ s`) on `Fin n` (`2 ≤ n`) moving from `∅` to `Set.univ` by
shrinking or single-element insertion satisfies $\sqrt{\log_2 \log_2 n} \le s$. -/
theorem symmetric_sequence_lower_bound {n s N : ℕ} (hn : 2 ≤ n) (hs : 4 ≤ s)
    (A : Fin (N + 1) → Set (Fin n → Bool))
    (h0 : A 0 = ∅) (hN : A (Fin.last N) = Set.univ)
    (hsym : ∀ i, IsSSymmetric s (A i))
    (hstep : ∀ i : Fin N, A i.succ ⊆ A i.castSucc ∨ ∃ α, A i.succ = insert α (A i.castSucc)) :
    Real.sqrt (Real.logb 2 (Real.logb 2 n)) ≤ (s : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hloglogn_pos : (0 : ℝ) < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hlt; linarith
  have hsq : ((s : ℝ) ^ 2) < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have h := mul_self_lt_mul_self (le_of_lt hs_pos) hlt
    simpa [sq, Real.mul_self_sqrt (le_of_lt hloglogn_pos)] using h
  have hpow_lt : ((2 : ℝ) ^ (s ^ 2)) < Real.logb 2 (n : ℝ) := by
    have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hsq
    rw [Real.rpow_logb (by norm_num) (by norm_num) hlogn_pos] at h1
    have hcast : ((2 : ℝ) ^ (s ^ 2)) = (2 : ℝ) ^ ((s : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    rwa [hcast]
  let k : ℕ := 2 ^ s
  have hk_pos : 1 ≤ k := Nat.one_le_pow s 2 (by norm_num)
  have hkn : k ≤ n := by
    have hsk : (s : ℝ) < Real.logb 2 (n : ℝ) := by
      have h1 : (s : ℝ) ≤ (2 : ℝ) ^ (s ^ 2) := by
        have := two_mul_le_two_pow_sq hs
        exact_mod_cast (by omega : s ≤ 2 ^ (s ^ 2))
      linarith
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hsk
    rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos, Real.rpow_natCast] at h2
    exact le_of_lt (by exact_mod_cast h2 : (2 ^ s : ℕ) < n)
  let B : Fin (N + 1) → Finset (Fin n → Bool) :=
    fun i ↦ Finset.univ.filter fun α ↦ α ∈ A i ∧ IsKAssignment k α
  have hB0 : (B 0).card = 0 := by simp [B, h0]
  have hBN : (B (Fin.last N)).card = n.choose k := by
    have hEq : B (Fin.last N) = Finset.univ.filter fun α : Fin n → Bool ↦ IsKAssignment k α := by
      ext α; simp [B, hN]
    rw [hEq, card_kAssignments]
  have hBstep : ∀ i : Fin N, (B i.succ).card ≤ (B i.castSucc).card + 1 := fun i ↦ by
    rcases hstep i with hsub | ⟨α, hins⟩
    · exact (Finset.card_le_card fun β hβ ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
        exact ⟨hsub hβ.1, hβ.2⟩).trans (Nat.le_succ _)
    · exact (Finset.card_le_card (t := insert α (B i.castSucc)) fun β hβ ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hins,
          Set.mem_insert_iff] at hβ
        rcases hβ.1 with rfl | hmem
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem,
              hβ.2⟩)).trans (Finset.card_insert_le _ _)
  have hrange : Finset.range (n.choose k + 1) ⊆ symmKCardSet n s k := by
    intro m hm
    rw [Finset.mem_range] at hm
    rcases exists_eq_of_step_le_succ (fun i ↦ (B i).card) hB0 hBstep
        (m := m) (by rw [hBN]; omega) with ⟨i, hi⟩
    rw [mem_symmKCardSet_iff]
    refine ⟨B i, fun α hα ↦ (Finset.mem_filter.mp hα).2.2, ?_, hi⟩
    have hcoe : (B i : Set (Fin n → Bool)) = A i ∩ { α | IsKAssignment k α } := by ext α; simp [B]
    rw [hcoe]
    exact isSSymmetric_inter_kAssignment (hsym i)
  have hchoose_lt : n.choose k < n ^ s * 2 ^ (k ^ s) := by
    have h1 : n.choose k + 1 ≤ (symmKCardSet n s k).card := by
      simpa using Finset.card_le_card hrange
    have h2 := lemma_6_4 (s := s) hn hk_pos
    omega
  have hnat_ineq : n ^ k < k ^ k * (n ^ s * 2 ^ (k ^ s)) :=
    (pow_le_pow_mul_choose hkn).trans_lt (Nat.mul_lt_mul_of_pos_left hchoose_lt (by positivity))
  have hreal_ineq : ((n : ℝ) ^ k) < (2 : ℝ) ^ (s * k) * (n : ℝ) ^ s * (2 : ℝ) ^ (k ^ s) := by
    have hcast : ((n ^ k : ℕ) : ℝ) < ((k ^ k * (n ^ s * 2 ^ (k ^ s)) : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    push_cast at hcast
    have hkk : (k : ℝ) ^ k = (2 : ℝ) ^ (s * k) := by
      simp only [k, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [hkk] at hcast
    linarith
  have hlog_ineq := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hreal_ineq
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hlog_ineq
  have hks_real : ((k ^ s : ℕ) : ℝ) = (2 : ℝ) ^ (s ^ 2) := by
    have hks : (k ^ s : ℕ) = 2 ^ (s ^ 2) := by simp only [k, ← pow_mul, sq]
    rw [hks]; push_cast; rfl
  have hkey : (k : ℝ) * (Real.logb 2 (n : ℝ) - (s : ℝ)) <
      (s : ℝ) * Real.logb 2 (n : ℝ) + (2 : ℝ) ^ (s ^ 2) := by
    rw [← hks_real]; push_cast at hlog_ineq ⊢; linarith
  have hs_half : (s : ℝ) ≤ Real.logb 2 (n : ℝ) / 2 := by
    have h1 : 2 * (s : ℝ) ≤ (2 : ℝ) ^ (s ^ 2) := by exact_mod_cast two_mul_le_two_pow_sq hs
    linarith
  have hfinal : (k : ℝ) * (Real.logb 2 (n : ℝ) / 2) < ((s : ℝ) + 1) * Real.logb 2 (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : Real.logb 2 (n : ℝ) / 2 ≤
      Real.logb 2 (n : ℝ) - (s : ℝ)) (by positivity : (0 : ℝ) ≤ (k : ℝ))
    linarith
  have hk_lt : (k : ℝ) < 2 * ((s : ℝ) + 1) := by
    have h2 := lt_of_mul_lt_mul_right (by linarith : ((k : ℝ) / 2) * Real.logb 2 (n : ℝ) <
      ((s : ℝ) + 1) * Real.logb 2 (n : ℝ)) (le_of_lt hlogn_pos)
    linarith
  have hcontra : 2 ^ s < 2 * (s + 1) := by
    have hcast : ((2 ^ s : ℕ) : ℝ) < ((2 * (s + 1) : ℕ) : ℝ) := by simpa [k] using hk_lt
    exact_mod_cast hcast
  have hle := two_mul_succ_le_two_pow hs
  omega

private lemma refutation_space_ge_two_of_each_sat {σ : Type*} {F : Finset (LinIneq σ)}
    (hsat : ∀ J ∈ F, ∃ α : σ → Bool, J.eval α)
    (π : CPSpaceDeriv F) (href : π.IsRefutation) : 2 ≤ π.ineqSpace := by
  rw [CPSpaceDeriv.isRefutation_iff] at href
  by_contra hlt
  have hle1 : π.ineqSpace ≤ 1 := by omega
  have hall_sat : ∀ (i : ℕ) (hi : i < π.configs.length),
      ∀ I ∈ π.configs[i], ∃ α : σ → Bool, I.eval α := by
    intro i
    induction i with
    | zero =>
      intro hi I hI
      have h0 : π.configs[0] = ∅ := by simpa [List.head_eq_getElem] using π.start_empty
      rw [h0] at hI; exact absurd hI (Finset.notMem_empty I)
    | succ i ih =>
      intro hi I hI
      have hprev := ih (Nat.lt_of_succ_lt hi)
      have hcard : π.configs[i].card ≤ 1 :=
        (π.ineqSpace_le_iff 1).mp hle1 _ (List.getElem_mem _)
      rcases (isCPStep_iff _ _ _).mp (π.step_valid i hi) with
        ⟨J, hJF, hins⟩ | ⟨J, hinf, hins⟩ | hsub
      · rw [isInsertConfig_iff] at hins
        rcases (hins I).mp hI with rfl | hIM
        · exact hsat I hJF
        · exact hprev I hIM
      · rw [isInsertConfig_iff] at hins
        rcases (hins I).mp hI with rfl | hIM
        · rcases (isCPInference_iff _ _).mp hinf with hbool | hcomb | hcut
          · exact ⟨fun _ ↦ false, hbool.eval _⟩
          · rcases (isPosLinComb_iff _ _).mp hcomb with ⟨S, _, hSM, ⟨I₀, hI₀S⟩, _, _, _⟩
            rcases hprev I₀ (hSM hI₀S) with ⟨α, hα⟩
            refine ⟨α, hcomb.eval fun K hK ↦ ?_⟩
            rwa [Finset.card_le_one.mp hcard _ hK _ (hSM hI₀S)]
          · rcases (isCutRule_iff _ _).mp hcut with ⟨I₀, hI₀M, s, hs, hdiv, rfl⟩
            rcases hprev I₀ hI₀M with ⟨α, hα⟩
            exact ⟨α, LinIneq.eval_divCeil hs hdiv hα⟩
        · exact hprev I hIM
      · exact hprev I (hsub hI)
  rw [List.getLast_eq_getElem] at href
  rcases hall_sat _ _ _ href with ⟨α, hα⟩
  exact LinIneq.not_eval_zeroLeOne α hα

/-- Any Cutting Planes refutation of $\mathrm{CT}_n$ (`1 ≤ n`) has inequality space at least `2`. -/
theorem ctCP_refutation_space_ge_two {n : ℕ} (hn : 1 ≤ n)
    (π : CPSpaceDeriv (ctCP n)) (href : π.IsRefutation) : 2 ≤ π.ineqSpace := by
  refine refutation_space_ge_two_of_each_sat ?_ π href
  intro J hJ
  rcases (mem_ctCP_iff n J).mp hJ with ⟨β, rfl⟩
  refine ⟨fun i ↦ !β i, (eval_ctIneq_iff n β _).mpr fun hEq ↦ ?_⟩
  have h0 := congrFun hEq ⟨0, hn⟩
  cases hb : β ⟨0, hn⟩ <;> simp [hb] at h0

private lemma not_refutation_of_eval_axioms {σ : Type*} {F : Finset (LinIneq σ)}
    (π : CPSpaceDeriv F) (α : σ → Bool)
    (hax : ∀ i (hi : i < π.configs.length), ∀ J ∈ F, J ∈ π.configs[i] → J.eval α) :
    ¬ π.IsRefutation := by
  rw [CPSpaceDeriv.isRefutation_iff]
  intro href
  have hall : ∀ (i : ℕ) (hi : i < π.configs.length), ∀ I ∈ π.configs[i], I.eval α := by
    intro i
    induction i with
    | zero =>
      intro hi I hI
      have h0 : π.configs[0] = ∅ := by simpa [List.head_eq_getElem] using π.start_empty
      rw [h0] at hI; exact absurd hI (Finset.notMem_empty I)
    | succ i ih =>
      intro hi I hI
      have hprev := ih (Nat.lt_of_succ_lt hi)
      rcases (isCPStep_iff _ _ _).mp (π.step_valid i hi) with
        ⟨J, hJF, hins⟩ | ⟨J, hinf, hins⟩ | hsub
      · rw [isInsertConfig_iff] at hins
        rcases (hins I).mp hI with rfl | hIM
        · exact hax (i + 1) hi I hJF hI
        · exact hprev I hIM
      · rw [isInsertConfig_iff] at hins
        rcases (hins I).mp hI with rfl | hIM
        · exact hinf.eval hprev
        · exact hprev I hIM
      · exact hprev I (hsub hI)
  rw [List.getLast_eq_getElem] at href
  exact LinIneq.not_eval_zeroLeOne α (hall _ _ _ href)

/-- Any Cutting Planes refutation of $\mathrm{CT}_n$ (`2 ≤ n`) uses at least `2` distinct
coefficients in some inequality. -/
theorem ctCP_refutation_distinctCoeff_ge_two {n b : ℕ} (hn : 2 ≤ n)
    (π : CPSpaceDeriv (ctCP n)) (href : π.IsRefutation) (hb : π.DistinctCoeffBounded b) :
    2 ≤ b := by
  rw [CPSpaceDeriv.distinctCoeffBounded_iff] at hb
  by_contra hlt
  have hb1 : b ≤ 1 := by omega
  let α₀ : Fin n → Bool := fun i ↦ decide (i.1 = 0)
  refine not_refutation_of_eval_axioms π α₀ (fun i hi J hJF hJM ↦ ?_) href
  rcases (mem_ctCP_iff n J).mp hJF with ⟨β, rfl⟩
  have hd : (Finset.univ.image (ctIneq n β).coeff).card ≤ 1 := by
    rw [← distinctCoeffCount_eq]
    exact (hb _ (List.getElem_mem hi) _ hJM).trans hb1
  rw [eval_ctIneq_iff]
  intro hEq
  have hceq := Finset.card_le_one.mp hd _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨1, by omega⟩ : Fin n)))
  rw [ctIneq_coeff, ctIneq_coeff, ← hEq] at hceq
  simp [α₀] at hceq

/-- **Theorem 6.5**: For `2 ≤ n`, any Cutting Planes refutation of $\mathrm{CT}_n$ with inequality
space at most `c` and at most `b` distinct coefficients per inequality satisfies
$\sqrt{\log_2 \log_2 n} \le b^c$. -/
theorem theorem_6_5 {n b c : ℕ} (hn : 2 ≤ n) (π : CPSpaceDeriv (ctCP n))
    (href : π.IsRefutation) (hc : π.ineqSpace ≤ c) (hb : π.DistinctCoeffBounded b) :
    Real.sqrt (Real.logb 2 (Real.logb 2 n)) ≤ ((b ^ c : ℕ) : ℝ) := by
  have hc2 : 2 ≤ c := (ctCP_refutation_space_ge_two (by omega) π href).trans hc
  have hb2 : 2 ≤ b := ctCP_refutation_distinctCoeff_ge_two hn π href hb
  have h4 : 4 ≤ b ^ c :=
    (by norm_num : 4 = 2 ^ 2).le.trans
      ((Nat.pow_le_pow_left hb2 2).trans (Nat.pow_le_pow_right (by omega) hc2))
  rcases lemma_6_3 π href hc hb with ⟨N, A, h0, hN, hsym, hstep⟩
  exact symmetric_sequence_lower_bound hn h4 A h0 hN hsym hstep

private lemma logb_two_mul_add_two_pos (k : ℕ) : 0 < Real.logb 2 (2 * (k : ℝ) + 2) := by
  have hge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)
  linarith

/-- **Theorem 6.6 (explicit bound)**: For `4 ≤ n`, any $\mathrm{CP}^k$ refutation of
$\mathrm{CT}_n$ with inequality space at most `c` satisfies
$\frac{\log_2 \log_2 \log_2 n}{2 \log_2 (2k + 2)} \le c$. -/
theorem theorem_6_6 {n k c : ℕ} (hn : 4 ≤ n) (π : CPSpaceDeriv (ctCP n))
    (href : π.IsRefutation) (hk : π.CoeffBounded k) (hc : π.ineqSpace ≤ c) :
    Real.logb 2 (Real.logb 2 (Real.logb 2 n)) / (2 * Real.logb 2 (2 * k + 2)) ≤ (c : ℝ) := by
  have hb : π.DistinctCoeffBounded (2 * k + 1) := by
    rw [CPSpaceDeriv.distinctCoeffBounded_iff]
    rw [CPSpaceDeriv.coeffBounded_iff] at hk
    exact fun M hM I hI ↦ distinctCoeffCount_le_of_coeffBounded (hk M hM I hI)
  have h65 := theorem_6_5 (by omega : 2 ≤ n) π href hc hb
  have hlogn_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := h4.symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
            (by exact_mod_cast hn : (4 : ℝ) ≤ (n : ℝ))
  have hloglogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hlogn_ge2
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ))) :=
    Real.sqrt_pos.mpr (by linarith)
  have hle_pow : Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ ((2 * (k : ℝ) + 2) ^ c) := by
    calc Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ)))
        ≤ (((2 * k + 1) ^ c : ℕ) : ℝ) := h65
      _ = ((2 * k + 1 : ℕ) : ℝ) ^ c := by push_cast; rfl
      _ ≤ (2 * (k : ℝ) + 2) ^ c :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith) c
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsqrt_pos hle_pow
  have hlog_sqrt : Real.logb 2 (Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ)))) =
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) / 2 := by
    conv_lhs => rw [Real.logb, Real.log_sqrt (by linarith : (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 n))]
    conv_rhs => rw [Real.logb]
    ring
  rw [hlog_sqrt, Real.logb_pow] at hlog_le
  have hlogk_pos := logb_two_mul_add_two_pos k
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 6.6 (asymptotic form)**: For every fixed `k : ℕ`, there exists a positive constant
`C > 0` such that every $\mathrm{CP}^k$ refutation of $\mathrm{CT}_n$ (`16 ≤ n`) has inequality
space at least $C \cdot \log_2 \log_2 \log_2 n$. -/
theorem theorem_6_6_asymptotic (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 16, ∀ (π : CPSpaceDeriv (ctCP n)),
      π.IsRefutation → π.CoeffBounded k →
      C * Real.logb 2 (Real.logb 2 (Real.logb 2 n)) ≤ (π.ineqSpace : ℝ) := by
  have hlogk_pos := logb_two_mul_add_two_pos k
  refine ⟨1 / (2 * Real.logb 2 (2 * (k : ℝ) + 2)), by positivity, fun n hn π href hk ↦ ?_⟩
  have h := theorem_6_6 (by omega : 4 ≤ n) π href hk le_rfl
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

end Theorems65And66

/-! ### 5. Corollary 6.7: Padded $\mathrm{CT}_m$ Family -/

section Corollary67

private def padEmbed (n : ℕ) : Fin (Nat.log 2 n) ↪ Fin n :=
  ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.log_le_self 2 n)⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

private def mapLit {α β : Type*} (f : α ↪ β) (l : Literal α) : Literal β :=
  ⟨f l.var, l.polarity⟩

private lemma mapLit_injective {α β : Type*} (f : α ↪ β) : Function.Injective (mapLit f) := by
  rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ h
  have hv : f v₁ = f v₂ := congrArg Literal.var h
  have hp : p₁ = p₂ := congrArg Literal.polarity h
  have hveq : v₁ = v₂ := f.injective hv
  subst hveq; subst hp; rfl

private def mapClause {α β : Type*} [DecidableEq β] (f : α ↪ β) (C : Clause α) : Clause β :=
  C.image (mapLit f)

/-- The padded complete tree contradiction on `Fin n` used in Corollary 6.7: the complete tree
contradiction $\mathrm{CT}_m$ on the first $m = \lfloor \log_2 n \rfloor$ variables together with
the positive unit clauses $\{y_j\}$ ($y_j \ge 1$) for the remaining $n - m$ padding variables. -/
def paddedCT (n : ℕ) : CNFFormula (Fin n) :=
  ((ctCNF (Nat.log 2 n)).image (mapClause (padEmbed n))) ∪
  ((Finset.univ.filter fun j : Fin n ↦ Nat.log 2 n ≤ j.1).image fun j ↦
    ({⟨j, true⟩} : Clause (Fin n)))

/-- For every `1 ≤ n`, `paddedCT n` has linear size at most `2 * n`. -/
theorem card_paddedCT_le {n : ℕ} (hn : 1 ≤ n) : (paddedCT n).card ≤ 2 * n := by
  unfold paddedCT
  have h1 : ((ctCNF (Nat.log 2 n)).image (mapClause (padEmbed n))).card ≤ n :=
    Finset.card_image_le.trans ((card_ctCNF _).le.trans (Nat.pow_log_le_self 2 (by omega)))
  have h2 : ((Finset.univ.filter fun j : Fin n ↦ Nat.log 2 n ≤ j.1).image fun j ↦
      ({⟨j, true⟩} : Clause (Fin n))).card ≤ n :=
    Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Fintype.card_fin n))
  have hu := Finset.card_union_le
    ((ctCNF (Nat.log 2 n)).image (mapClause (padEmbed n)))
    ((Finset.univ.filter fun j : Fin n ↦ Nat.log 2 n ≤ j.1).image fun j ↦
      ({⟨j, true⟩} : Clause (Fin n)))
  omega

private def ctPartialClause (m r : ℕ) (hr : r ≤ m) (p : Fin r → Bool) : Clause (Fin m) :=
  Finset.univ.image fun i : Fin r ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hr⟩, !p i⟩

private lemma ctPartialClause_full (m : ℕ) (p : Fin m → Bool) :
    ctPartialClause m m le_rfl p = ctClause m p := by
  ext l
  rw [mem_ctClause_iff]
  simp [ctPartialClause]

private lemma ctPartialClause_zero (m : ℕ) :
    ctPartialClause m 0 (Nat.zero_le m) Fin.elim0 = ∅ := by
  ext l; simp [ctPartialClause]

private lemma isResolvent_ctPartialClause {m r : ℕ} (hr : r < m) (p : Fin r → Bool) :
    IsResolvent
      (ctPartialClause m (r + 1) hr (Fin.snoc p false))
      (ctPartialClause m (r + 1) hr (Fin.snoc p true))
      ⟨r, hr⟩
      (ctPartialClause m r (le_of_lt hr) p) := by
  rw [isResolvent_iff]
  refine ⟨Finset.mem_image.mpr ⟨Fin.last r, Finset.mem_univ _, by simp⟩,
    Finset.mem_image.mpr ⟨Fin.last r, Finset.mem_univ _, by simp⟩, ?_⟩
  rw [resolvent_apply]
  ext l
  simp only [ctPartialClause, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    left
    refine ⟨fun hEq ↦ ?_, ⟨i.castSucc, by simp⟩⟩
    have h1 : i.1 = r := congrArg (fun x : Literal (Fin m) ↦ x.var.1) hEq
    omega
  · rintro (⟨hne, ⟨i, rfl⟩⟩ | ⟨hne, ⟨i, rfl⟩⟩)
    · revert hne
      refine Fin.lastCases (fun hne ↦ absurd (by simp) hne) (fun j _ ↦ ⟨j, by simp⟩) i
    · revert hne
      refine Fin.lastCases (fun hne ↦ absurd (by simp) hne) (fun j _ ↦ ⟨j, by simp⟩) i

private def combineDerivs {α : Type*} [DecidableEq α] {F : CNFFormula α}
    (π₁ π₂ : PropositionalResolution.Derivation F)
    (h₁ : 0 < π₁.steps.length) (h₂ : 0 < π₂.steps.length)
    (v : α) (R : Clause α)
    (hR : IsResolvent (π₁.steps[π₁.steps.length - 1]'(by omega))
      (π₂.steps[π₂.steps.length - 1]'(by omega)) v R) :
    PropositionalResolution.Derivation F where
  steps := π₁.steps ++ π₂.steps ++ [R]
  valid := fun ⟨idx, hidx⟩ ↦ by
    simp only [Fin.getElem_fin]
    have hlen : (π₁.steps ++ π₂.steps ++ [R]).length = π₁.steps.length + π₂.steps.length + 1 := by
      simp [List.length_append, add_assoc]
    by_cases hlt1 : idx < π₁.steps.length
    · have hget : (π₁.steps ++ π₂.steps ++ [R])[idx]'hidx = π₁.steps[idx]'hlt1 := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt1]
      rw [hget]
      rcases π₁.valid ⟨idx, hlt1⟩ with hmem | ⟨j, k, u, hj, hk, hres⟩
      · exact Or.inl hmem
      · right
        refine ⟨⟨j.1, by omega⟩, ⟨k.1, by omega⟩, u, hj, hk, ?_⟩
        simp only [Fin.getElem_fin] at hres ⊢
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left j.2,
          List.getElem_append_left (by simp; omega), List.getElem_append_left k.2]
        exact hres
    · by_cases hlt2 : idx < π₁.steps.length + π₂.steps.length
      · have hidx2 : idx - π₁.steps.length < π₂.steps.length := by omega
        have hget : (π₁.steps ++ π₂.steps ++ [R])[idx]'hidx =
            π₂.steps[idx - π₁.steps.length]'hidx2 := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [hget]
        rcases π₂.valid ⟨idx - π₁.steps.length, hidx2⟩ with hmem | ⟨j, k, u, hj, hk, hres⟩
        · exact Or.inl hmem
        · right
          have hj' : j.1 < idx - π₁.steps.length := hj
          have hk' : k.1 < idx - π₁.steps.length := hk
          refine ⟨⟨π₁.steps.length + j.1, by omega⟩, ⟨π₁.steps.length + k.1, by omega⟩, u,
            show π₁.steps.length + j.1 < idx by omega,
            show π₁.steps.length + k.1 < idx by omega, ?_⟩
          simp only [Fin.getElem_fin] at hres ⊢
          have h1 : (π₁.steps ++ π₂.steps ++ [R])[π₁.steps.length + j.1]'(by omega) =
              π₂.steps[j.1]'j.2 := by
            rw [List.getElem_append_left (by simp),
              List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have h2 : (π₁.steps ++ π₂.steps ++ [R])[π₁.steps.length + k.1]'(by omega) =
              π₂.steps[k.1]'k.2 := by
            rw [List.getElem_append_left (by simp),
              List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          rwa [h1, h2]
      · have heq : idx = π₁.steps.length + π₂.steps.length := by omega
        have hget : (π₁.steps ++ π₂.steps ++ [R])[idx]'hidx = R := by
          rw [List.getElem_append_right (by simp; omega)]; simp [heq]
        rw [hget]
        right
        refine ⟨⟨π₁.steps.length - 1, by omega⟩,
          ⟨π₁.steps.length + (π₂.steps.length - 1), by omega⟩, v,
          show π₁.steps.length - 1 < idx by omega,
          show π₁.steps.length + (π₂.steps.length - 1) < idx by omega, ?_⟩
        have h1 : (π₁.steps ++ π₂.steps ++ [R])[π₁.steps.length - 1]'(by omega) =
            π₁.steps[π₁.steps.length - 1]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
        have h2 : (π₁.steps ++ π₂.steps ++ [R])[π₁.steps.length +
          (π₂.steps.length - 1)]'(by omega) =
            π₂.steps[π₂.steps.length - 1]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        exact h1.symm ▸ h2.symm ▸ hR

private lemma exists_ctPartialDeriv (m d : ℕ) :
    ∀ (r : ℕ) (hdr : r + d = m) (p : Fin r → Bool),
      ∃ π : PropositionalResolution.Derivation (ctCNF m),
        π.steps.length = 2 ^ (d + 1) - 1 ∧
        ∃ hpos : 0 < π.steps.length,
          π.steps[π.steps.length - 1] = ctPartialClause m r (by omega) p := by
  induction d with
  | zero =>
    intro r hdr p
    have hrm : r = m := by omega
    subst hrm
    refine ⟨{ steps := [ctClause r p]
              valid := fun ⟨i, hi⟩ ↦ Or.inl (by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0
                exact ctClause_mem_ctCNF r p) },
      by norm_num, by simp, ?_⟩
    simp [ctPartialClause_full]
  | succ d ih =>
    intro r hdr p
    have hr : r < m := by omega
    rcases ih (r + 1) (by omega) (Fin.snoc p false) with ⟨π₀, hlen₀, hpos₀, hlast₀⟩
    rcases ih (r + 1) (by omega) (Fin.snoc p true) with ⟨π₁, hlen₁, hpos₁, hlast₁⟩
    have hres : IsResolvent (π₀.steps[π₀.steps.length - 1]'(by omega))
        (π₁.steps[π₁.steps.length - 1]'(by omega)) ⟨r, hr⟩
        (ctPartialClause m r (le_of_lt hr) p) := by
      rw [hlast₀, hlast₁]
      exact isResolvent_ctPartialClause hr p
    let π := combineDerivs π₀ π₁ hpos₀ hpos₁ ⟨r, hr⟩ (ctPartialClause m r (le_of_lt hr) p) hres
    have hlen : π.steps.length = 2 ^ (d + 2) - 1 := by
      have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ 2 (by norm_num)
      change (π₀.steps ++ π₁.steps ++ [ctPartialClause m r (le_of_lt hr) p]).length =
        2 ^ (d + 2) - 1
      simp only [List.length_append, List.length_singleton, hlen₀, hlen₁, pow_succ]
      omega
    have hpos : 0 < π.steps.length := by
      have : 2 ^ 1 ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ⟨π, hlen, hpos, ?_⟩
    have hlast_eq : (combineDerivs π₀ π₁ hpos₀ hpos₁ ⟨r, hr⟩
        (ctPartialClause m r (le_of_lt hr) p) hres).steps[
          (combineDerivs π₀ π₁ hpos₀ hpos₁ ⟨r, hr⟩
            (ctPartialClause m r (le_of_lt hr) p) hres).steps.length - 1]'(
              by simp [combineDerivs]) = ctPartialClause m r (le_of_lt hr) p := by
      simp [combineDerivs]
    exact hlast_eq

private lemma isResolvent_mapClause {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {C₁ C₂ R : Clause α} {v : α} (h : IsResolvent C₁ C₂ v R) :
    IsResolvent (mapClause f C₁) (mapClause f C₂) (f v) (mapClause f R) := by
  rw [isResolvent_iff] at h ⊢
  rcases h with ⟨h1, h2, rfl⟩
  refine ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, ?_⟩
  rw [resolvent_apply, resolvent_apply]
  unfold mapClause
  rw [Finset.image_union, Finset.image_erase (mapLit_injective f),
    Finset.image_erase (mapLit_injective f)]
  rfl

private def mapRefutation {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {F : CNFFormula α} (G : CNFFormula β)
    (hFG : ∀ C ∈ F, mapClause f C ∈ G) (ρ : PropositionalResolution.Refutation F) :
    PropositionalResolution.Refutation G where
  steps := ρ.steps.map (mapClause f)
  valid := fun ⟨i, hi⟩ ↦ by
    have hi' : i < ρ.steps.length := by simpa using hi
    simp only [Fin.getElem_fin, List.getElem_map]
    rcases ρ.valid ⟨i, hi'⟩ with hmem | ⟨j, k, v, hj, hk, hres⟩
    · exact Or.inl (hFG _ hmem)
    · right
      refine ⟨⟨j.1, by simp [j.2]⟩, ⟨k.1, by simp [k.2]⟩, f v, hj, hk, ?_⟩
      simp only [Fin.getElem_fin] at hres ⊢
      exact isResolvent_mapClause f hres
  empty_mem := List.mem_map.mpr ⟨∅, ρ.empty_mem, by simp [mapClause]⟩

/-- For every `1 ≤ n`, `paddedCT n` admits a Resolution refutation of linear size at most
`2 * n`. -/
theorem exists_resolution_refutation_paddedCT {n : ℕ} (hn : 1 ≤ n) :
    ∃ ρ : PropositionalResolution.Refutation (paddedCT n), ρ.size ≤ 2 * n := by
  let m := Nat.log 2 n
  rcases exists_ctPartialDeriv m m 0 (Nat.zero_add m) Fin.elim0 with ⟨π, hlen, hpos, hlast⟩
  rw [ctPartialClause_zero] at hlast
  let ρ₀ : PropositionalResolution.Refutation (ctCNF m) :=
    { toDerivation := π
      empty_mem := by rw [← hlast]; exact List.getElem_mem _ }
  let ρ := mapRefutation (padEmbed n) (paddedCT n)
    (fun C hC ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hC)) ρ₀
  refine ⟨ρ, ?_⟩
  rw [PropositionalResolution.Derivation.size_eq_length]
  change (ρ₀.steps.map (mapClause (padEmbed n))).length ≤ 2 * n
  rw [List.length_map]
  change π.steps.length ≤ 2 * n
  rw [hlen]
  have hpow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ]
  omega

private def extendOnes (n : ℕ) (α : Fin (Nat.log 2 n) → Bool) : Fin n → Bool :=
  fun j ↦ if h : j.1 < Nat.log 2 n then α ⟨j.1, h⟩ else true

private lemma extendOnes_padEmbed (n : ℕ) (α : Fin (Nat.log 2 n) → Bool)
    (i : Fin (Nat.log 2 n)) : extendOnes n α (padEmbed n i) = α i := by
  have hval : (padEmbed n i).1 = i.1 := rfl
  unfold extendOnes
  split_ifs with h
  · exact congrArg α (Fin.ext hval)
  · exact absurd (hval.symm ▸ i.2) h

private noncomputable def restrictIneq (n : ℕ) (I : LinIneq (Fin n)) :
    LinIneq (Fin (Nat.log 2 n)) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ I.coeff (padEmbed n i)),
    I.rhs - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Nat.log 2 n ≤ j.1), I.coeff j⟩

private lemma coeff_restrictIneq (n : ℕ) (I : LinIneq (Fin n)) (i : Fin (Nat.log 2 n)) :
    (restrictIneq n I).coeff i = I.coeff (padEmbed n i) := by
  simp [restrictIneq]

private lemma eval_restrictIneq_iff (n : ℕ) (I : LinIneq (Fin n))
    (α : Fin (Nat.log 2 n) → Bool) :
    (restrictIneq n I).eval α ↔ I.eval (extendOnes n α) := by
  rw [eval_linIneq_iff_sum_univ, eval_linIneq_iff_sum_univ]
  have hsplit : ∑ j : Fin n, I.coeff j * (if extendOnes n α j then 1 else 0) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < Nat.log 2 n),
        I.coeff j * (if extendOnes n α j then 1 else 0)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < Nat.log 2 n),
        I.coeff j * (if extendOnes n α j then 1 else 0)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ j.1 < Nat.log 2 n) _).symm
  have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < Nat.log 2 n),
      I.coeff j * (if extendOnes n α j then 1 else 0) =
      ∑ i : Fin (Nat.log 2 n), (restrictIneq n I).coeff i * (if α i then 1 else 0) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ padEmbed n i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ (padEmbed n).injective h)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by rw [coeff_restrictIneq, extendOnes_padEmbed])
  have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < Nat.log 2 n),
      I.coeff j * (if extendOnes n α j then 1 else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Nat.log 2 n ≤ j.1), I.coeff j := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < Nat.log 2 n) =
        (Finset.univ.filter fun j : Fin n ↦ Nat.log 2 n ≤ j.1) := by ext j; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hge : ¬ j.1 < Nat.log 2 n := Nat.not_lt.mpr (Finset.mem_filter.mp hj).2
    simp [extendOnes, hge]
  rw [hsplit, hpart1, hpart2]
  change (∑ i : Fin (Nat.log 2 n), (restrictIneq n I).coeff i * (if α i then 1 else 0)) ≥
      I.rhs - (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Nat.log 2 n ≤ j.1), I.coeff j) ↔ _
  omega

private lemma eval_mapClause_padEmbed {n : ℕ} (C : Clause (Fin (Nat.log 2 n)))
    (α : Fin (Nat.log 2 n) → Bool) :
    evalClause (mapClause (padEmbed n) C) (extendOnes n α) = true ↔
      evalClause C α = true := by
  rw [evalClause_eq_true_iff, evalClause_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hval⟩
    rcases Finset.mem_image.mp hl with ⟨l₀, hl₀, rfl⟩
    refine ⟨l₀, hl₀, ?_⟩
    rw [Literal.eval_eq_true_iff] at hval ⊢
    rwa [mapLit, extendOnes_padEmbed] at hval
  · rintro ⟨l₀, hl₀, hval⟩
    refine ⟨mapLit (padEmbed n) l₀, Finset.mem_image_of_mem _ hl₀, ?_⟩
    rw [Literal.eval_eq_true_iff] at hval ⊢
    rwa [mapLit, extendOnes_padEmbed]

private lemma paddedCT_axiom_sat {n : ℕ} (hn : 2 ≤ n) :
    ∀ J ∈ cnfToCP (paddedCT n), ∃ α : Fin n → Bool, J.eval α := by
  have hm : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ n)
  intro J hJ
  rcases (mem_cnfToCP_iff _ _).mp hJ with ⟨C', hC', rfl⟩
  rcases Finset.mem_union.mp hC' with hC1 | hC2
  · rcases Finset.mem_image.mp hC1 with ⟨C₀, hC₀, rfl⟩
    rcases (mem_ctCNF_iff _ _).mp hC₀ with ⟨β, rfl⟩
    refine ⟨extendOnes n (fun i ↦ !β i), ?_⟩
    rw [eval_clauseToCP, eval_mapClause_padEmbed, eval_ctClause_iff]
    intro hEq
    have h0 := congrFun hEq ⟨0, hm⟩
    cases hb : β ⟨0, hm⟩ <;> simp [hb] at h0
  · rcases Finset.mem_image.mp hC2 with ⟨j, _, rfl⟩
    refine ⟨fun _ ↦ true, ?_⟩
    rw [eval_clauseToCP, evalClause_eq_true_iff]
    exact ⟨⟨j, true⟩, Finset.mem_singleton_self _, by simp⟩

private lemma not_coeffBounded_zero_paddedCT {n : ℕ} (hn : 2 ≤ n)
    (π : CPSpaceDeriv (cnfToCP (paddedCT n))) (href : π.IsRefutation) :
    ¬ π.CoeffBounded 0 := by
  rw [CPSpaceDeriv.coeffBounded_iff]
  intro hk0
  have hno_axiom : ∀ J ∈ cnfToCP (paddedCT n), ¬ CoeffBounded 0 J := by
    intro J hJ hJ0
    rw [coeffBounded_iff] at hJ0
    rcases paddedCT_axiom_sat hn J hJ with ⟨α₂, hα₂⟩
    have hconst : ∀ α β : Fin n → Bool, J.eval α ↔ J.eval β := by
      intro α β
      have hzero : J.coeff = 0 := by
        ext x; have := hJ0 x; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      rw [LinIneq.eval_def, LinIneq.eval_def, hzero]; simp
    rcases (mem_cnfToCP_iff _ _).mp hJ with ⟨C, hC, rfl⟩
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · rcases Finset.mem_image.mp hC1 with ⟨C₀, hC₀, rfl⟩
      rcases (mem_ctCNF_iff _ _).mp hC₀ with ⟨β, rfl⟩
      have h1 : ¬ (clauseToCP (mapClause (padEmbed n) (ctClause (Nat.log 2 n) β))).eval
          (extendOnes n β) := by
        rw [eval_clauseToCP, eval_mapClause_padEmbed, eval_ctClause_iff]; exact fun h ↦ h rfl
      exact h1 ((hconst _ _).mpr hα₂)
    · rcases Finset.mem_image.mp hC2 with ⟨j, _, rfl⟩
      have h1 : ¬ (clauseToCP ({⟨j, true⟩} : Clause (Fin n))).eval (fun _ ↦ false) := by
        rw [eval_clauseToCP, evalClause_eq_true_iff]
        rintro ⟨l, hl, hval⟩
        rw [Finset.mem_singleton] at hl; subst hl; simp at hval
      exact h1 ((hconst _ _).mpr hα₂)
  exact not_refutation_of_eval_axioms π (fun _ ↦ false)
    (fun i hi J hJF hJM ↦ absurd (hk0 _ (List.getElem_mem hi) _ hJM) (hno_axiom J hJF)) href

/-- **Corollary 6.7**: The family `paddedCT n` of propositional CNFs on `n` variables has linear
size (`≤ 2 * n`), linear-size Resolution refutations (`≤ 2 * n`), and requires superconstant
inequality space in $\mathrm{CP}^k$ for every fixed `k : ℕ`. -/
theorem corollary_6_7 :
    (∀ n ≥ 1, (paddedCT n).card ≤ 2 * n) ∧
    (∀ n ≥ 1, ∃ ρ : PropositionalResolution.Refutation (paddedCT n), ρ.size ≤ 2 * n) ∧
    (∀ (k C : ℕ), ∃ N : ℕ, ∀ n ≥ N, ∀ (π : CPSpaceDeriv (cnfToCP (paddedCT n))),
      π.IsRefutation → π.CoeffBounded k → C ≤ π.ineqSpace) := by
  refine ⟨fun _ hn ↦ card_paddedCT_le hn, fun _ hn ↦ exists_resolution_refutation_paddedCT hn, ?_⟩
  intro k C
  let s₀ : ℕ := (2 * k + 1) ^ C + 1
  let M₀ : ℕ := 2 ^ (2 ^ (s₀ ^ 2))
  refine ⟨2 ^ M₀, fun n hn π href hk ↦ ?_⟩
  have hs₀ : 1 ≤ s₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hM₀_ge4 : 4 ≤ M₀ := by
    have h1 : 2 ≤ 2 ^ (s₀ ^ 2) := by
      have : 2 ^ 1 ≤ 2 ^ (s₀ ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      simpa using this
    exact (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by norm_num) h1)
  let m : ℕ := Nat.log 2 n
  have hm_ge : M₀ ≤ m := Nat.le_log_of_pow_le (by norm_num) hn
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by
    have : 2 ^ 4 ≤ 2 ^ M₀ := Nat.pow_le_pow_right (by norm_num) hM₀_ge4
    omega
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have heq : k = 0 := by omega
    subst heq
    exact not_coeffBounded_zero_paddedCT hn2 π href hk
  have hc2 : 2 ≤ π.ineqSpace :=
    refutation_space_ge_two_of_each_sat (paddedCT_axiom_sat hn2) π href
  have hbase2 : 2 ≤ 2 * k + 1 := by omega
  let c : ℕ := π.ineqSpace
  let s : ℕ := (2 * k + 1) ^ c
  have h4 : 4 ≤ s :=
    (by norm_num : 4 = 2 ^ 2).le.trans
      ((Nat.pow_le_pow_left hbase2 2).trans (Nat.pow_le_pow_right (by omega) hc2))
  have href' : LinIneq.zeroLeOne ∈ π.configs.getLast π.nonempty :=
    (CPSpaceDeriv.isRefutation_iff π).mp href
  have hk' := (CPSpaceDeriv.coeffBounded_iff k π).mp hk
  have hlen : 0 < π.configs.length := List.length_pos_of_ne_nil π.nonempty
  let N' : ℕ := π.configs.length - 1
  have hN' : N' + 1 = π.configs.length := Nat.sub_add_cancel hlen
  let A : Fin (N' + 1) → Set (Fin m → Bool) :=
    fun i ↦ { α | ∃ I ∈ π.configs[i.1]'(hN' ▸ i.2), ¬ I.eval (extendOnes n α) }
  have hA0 : A 0 = ∅ := by
    have h0 : π.configs[0]'(hN' ▸ (0 : Fin (N' + 1)).2) = ∅ := by
      simpa [List.head_eq_getElem] using π.start_empty
    ext α; simp [A, h0]
  have hAN : A (Fin.last N') = Set.univ := by
    have hlast : π.configs[N']'(hN' ▸ (Fin.last N').2) = π.configs.getLast π.nonempty :=
      (List.getLast_eq_getElem _).symm
    ext α
    simp only [A, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨LinIneq.zeroLeOne, hlast.symm ▸ href', LinIneq.not_eval_zeroLeOne _⟩
  have hAsym : ∀ i : Fin (N' + 1), IsSSymmetric s (A i) := by
    classical
    intro i
    let M := π.configs[i.1]'(hN' ▸ i.2)
    have hMmem : M ∈ π.configs := List.getElem_mem _
    have hAeq : A i = falsifyingSetConfig (M.image (restrictIneq n)) := by
      ext α
      simp only [A, mem_falsifyingSetConfig, Set.mem_ofPred_eq, Finset.mem_image]
      exact ⟨fun ⟨I, hIM, hne⟩ ↦ ⟨restrictIneq n I, ⟨I, hIM, rfl⟩,
          fun h ↦ hne ((eval_restrictIneq_iff n I α).mp h)⟩,
        fun ⟨_, ⟨I, hIM, rfl⟩, hne⟩ ↦ ⟨I, hIM,
          fun h ↦ hne ((eval_restrictIneq_iff n I α).mpr h)⟩⟩
    rw [hAeq]
    refine lemma_6_2_config (M.image (restrictIneq n))
      (Finset.card_image_le.trans ((π.ineqSpace_le_iff c).mp le_rfl M hMmem))
      (Or.inr (by omega)) fun J hJ ↦ ?_
    rcases Finset.mem_image.mp hJ with ⟨I, hIM, rfl⟩
    refine distinctCoeffCount_le_of_coeffBounded ((coeffBounded_iff k _).mpr fun x ↦ ?_)
    rw [coeff_restrictIneq]
    exact (coeffBounded_iff k I).mp (hk' M hMmem I hIM) (padEmbed n x)
  have hAstep : ∀ i : Fin N',
      A i.succ ⊆ A i.castSucc ∨ ∃ α, A i.succ = insert α (A i.castSucc) := by
    intro i
    have hi : i.1 + 1 < π.configs.length := by omega
    rcases (isCPStep_iff _ _ _).mp (π.step_valid i.1 hi) with
      ⟨J, hJF, hins⟩ | ⟨J, hinf, hins⟩ | hsub
    · rw [isInsertConfig_iff] at hins
      rcases (mem_cnfToCP_iff _ _).mp hJF with ⟨C', hC', rfl⟩
      rcases Finset.mem_union.mp hC' with hC1 | hC2
      · rcases Finset.mem_image.mp hC1 with ⟨C₀, hC₀, rfl⟩
        rcases (mem_ctCNF_iff _ _).mp hC₀ with ⟨β, rfl⟩
        right
        refine ⟨β, ?_⟩
        ext α
        simp only [A, Fin.val_succ, Fin.val_castSucc, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨I, hI, hne⟩
          rcases (hins I).mp hI with rfl | hIM
          · left
            by_contra hα
            exact hne ((eval_clauseToCP _ _).mpr
              ((eval_mapClause_padEmbed _ _).mpr ((eval_ctClause_iff m β α).mpr hα)))
          · exact Or.inr ⟨I, hIM, hne⟩
        · rintro (rfl | ⟨I, hIM, hne⟩)
          · refine ⟨clauseToCP (mapClause (padEmbed n) (ctClause m α)),
              (hins _).mpr (Or.inl rfl), fun h ↦ ?_⟩
            exact (eval_ctClause_iff m α α).mp
              ((eval_mapClause_padEmbed _ _).mp ((eval_clauseToCP _ _).mp h)) rfl
          · exact ⟨I, (hins _).mpr (Or.inr hIM), hne⟩
      · rcases Finset.mem_image.mp hC2 with ⟨j, hj, rfl⟩
        have hge : m ≤ j.1 := (Finset.mem_filter.mp hj).2
        left
        intro α ⟨I, hI, hne⟩
        rcases (hins I).mp hI with rfl | hIM
        · exfalso
          apply hne
          rw [eval_clauseToCP, evalClause_eq_true_iff]
          refine ⟨⟨j, true⟩, Finset.mem_singleton_self _, ?_⟩
          have hnotlt : ¬ j.1 < Nat.log 2 n := by omega
          simp [extendOnes, hnotlt]
        · exact ⟨I, hIM, hne⟩
    · rw [isInsertConfig_iff] at hins
      left
      intro α ⟨I, hI, hne⟩
      rcases (hins I).mp hI with rfl | hIM
      · by_contra hall
        change ¬ ∃ K ∈ π.configs[i.1]'(Nat.lt_of_succ_lt hi), ¬ K.eval (extendOnes n α) at hall
        push Not at hall
        exact hne (hinf.eval hall)
      · exact ⟨I, hIM, hne⟩
    · left
      intro α ⟨I, hI, hne⟩
      exact ⟨I, hsub hI, hne⟩
  have hlb := symmetric_sequence_lower_bound hm2 h4 A hA0 hAN hAsym hAstep
  have hlogm_ge : ((2 : ℝ) ^ (s₀ ^ 2)) ≤ Real.logb 2 (m : ℝ) := by
    have h1 : Real.logb 2 (M₀ : ℝ) = (2 : ℝ) ^ (s₀ ^ 2) := by
      simp only [M₀, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast hm_ge)
  have hloglogm_ge : ((s₀ : ℝ) ^ 2) ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (s₀ ^ 2)) = (s₀ : ℝ) ^ 2 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      push_cast; ring
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlogm_ge
  have hs₀_le : (s₀ : ℝ) ≤ (s : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.le.trans ((Real.sqrt_le_sqrt hloglogm_ge).trans hlb)
  have hs₀_nat : s₀ ≤ s := by exact_mod_cast hs₀_le
  have hpow_lt : (2 * k + 1) ^ C < (2 * k + 1) ^ c := by omega
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2 * k + 1)).mp hpow_lt)

end Corollary67

end Papers.lipics_ccc_2015_433
