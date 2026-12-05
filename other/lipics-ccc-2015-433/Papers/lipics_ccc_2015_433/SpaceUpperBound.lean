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

public import Papers.lipics_ccc_2015_433.SpaceUpperBoundCT

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 3): Constant Inequality Space Upper Bounds (Theorems 3.3 and 3.4)

Formalization of Theorems 3.3 and 3.4 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*:

* **Single-inequality $\mathrm{CT}_n$ clause derivation** (`derive_ctIneq_from_ineq`): deriving
  `ctIneq n α` in space 3 from any single inequality `I ∈ F` falsified by `α`, with explicit
  coefficient bound $\max(1, \sum_i |\lambda_i| + |t|)$.
* **Theorem 3.3** (`theorem_3_3`, `theorem_3_3_fintype`): every unsatisfiable CNF has a Cutting
  Planes refutation in inequality space 5.
* **Theorem 3.4** (`theorem_3_4_bounded`, `theorem_3_4`, `theorem_3_4_fintype`): every
  unsatisfiable finite set of integer linear inequalities has a Cutting Planes refutation in
  inequality space 5, with explicit coefficient and constant-term bounds.
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 4. Deriving `ctIneq n α` from a Single Falsified Inequality & Theorems 3.3–3.4 -/

section Theorems33And34

/-- Given an inequality `I ∈ F` falsified by assignment `α : Fin n → Bool`, derive `{ctIneq n α}`
from `∅` under `F` in inequality space at most `3`, keeping every coefficient bounded by
`B = max 1 (∑ i, |I.coeff i| + |I.rhs|)` and every RHS bounded by `(n + 2) * B + n + 1`. -/
noncomputable def derive_ctIneq_from_ineq {n : ℕ} {F : Finset (LinIneq (Fin n))}
    {I : LinIneq (Fin n)} (hIF : I ∈ F) {α : Fin n → Bool} (hfalse : ¬ I.eval α) :
    let B := max 1 ((∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs)
    CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B ((n + 2) * B + n + 1) Y)
      ∅ {ctIneq n α} := by
  classical
  intro B
  set R : ℕ := (n + 2) * B + n + 1
  have hB1 : 1 ≤ B := le_max_left _ _
  have hR1 : 1 ≤ R := Nat.le_add_left 1 _
  have hsum_le_B : (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs ≤ B := le_max_right _ _
  have hcoeff_le : ∀ i : Fin n, (I.coeff i).natAbs ≤ B := fun i ↦
    (Finset.single_le_sum (f := fun j : Fin n ↦ (I.coeff j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have hQI : CoeffRhsBounded B R I :=
    CoeffRhsBounded.mk ((coeffBounded_iff B I).mpr hcoeff_le) (by
      have : I.rhs.natAbs ≤ B := by omega
      have : B ≤ (n + 2) * B := Nat.le_mul_of_pos_left _ (by omega)
      dsimp [R]; omega)
  -- Partition `Fin n` by sign of `I.coeff i` and value of `α i`.
  let PA : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < I.coeff i ∧ α i = true
  let PZ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < I.coeff i ∧ α i = false
  let NA : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ I.coeff i < 0 ∧ α i = true
  let NZ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ I.coeff i < 0 ∧ α i = false
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i = false
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i = true
  let lam : Fin n → ℕ := fun i ↦ (I.coeff i).natAbs
  -- Step 0: download `I`.
  let t0 : CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y) ∅ {I} :=
    CPTrace.single
      (IsCPStep.of_axiom hIF (isInsertConfig_empty_singleton I))
      ⟨by simp, fun Y hY ↦ absurd hY (Finset.notMem_empty Y)⟩
      ⟨by simp, fun Y hY ↦ by simp only [Finset.mem_singleton] at hY; subst hY; exact hQI⟩
  -- Step 1: add `lam i • boolAxiomNeg i` for `i ∈ PA` (cancels `PA`).
  have hEnd1 : ∀ i ∈ PA, (I.coeff i - (lam i : ℤ)).natAbs ≤ B := by
    intro i hi
    have hpos : 0 < I.coeff i := (Finset.mem_filter.mp hi).2.1
    have hlam : (lam i : ℤ) = I.coeff i := Int.natAbs_of_nonneg (le_of_lt hpos)
    rw [hlam, sub_self]; simp
  have hRhs1 : ∀ U ⊆ PA, (I.rhs - ∑ i ∈ U, (lam i : ℤ)).natAbs ≤ R := by
    intro U _
    have hU_nn : 0 ≤ ∑ i ∈ U, (lam i : ℤ) := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hU_le : ∑ i ∈ U, (lam i : ℤ) ≤ (B : ℤ) := by
      have h1 : ∑ i ∈ U, lam i ≤ ∑ i : Fin n, lam i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have h2 : ∑ i : Fin n, lam i ≤ B := by dsimp [lam]; omega
      exact_mod_cast h1.trans h2
    have hIr : I.rhs.natAbs ≤ B := by omega
    have hBmul : 2 * B ≤ (n + 2) * B := Nat.mul_le_mul_right B (by omega)
    dsimp [R]; omega
  let t1 := addNegBoolAxioms (F := F) hB1 hR1 I PA lam hQI hEnd1 hRhs1
  set I₁ : LinIneq (Fin n) :=
    ⟨I.coeff + ∑ i ∈ PA, Finsupp.single i (-(lam i : ℤ)), I.rhs - ∑ i ∈ PA, (lam i : ℤ)⟩
  have hI₁_coeff : ∀ i : Fin n, I₁.coeff i = if i ∈ PA then 0 else I.coeff i := by
    intro i
    simp only [I₁, Finsupp.add_apply, finset_sum_single_apply]
    by_cases hi : i ∈ PA
    · have hpos : 0 < I.coeff i := (Finset.mem_filter.mp hi).2.1
      have hlam : (lam i : ℤ) = I.coeff i := Int.natAbs_of_nonneg (le_of_lt hpos)
      simp [hi, hlam]
    · simp [hi]
  have hQI₁ : CoeffRhsBounded B R I₁ :=
    CoeffRhsBounded.mk
      ((coeffBounded_iff B I₁).mpr fun i ↦ by
        rw [hI₁_coeff i]; split_ifs <;> [simp; exact hcoeff_le i])
      (hRhs1 PA Finset.Subset.rfl)
  -- Step 2: add `lam i • boolAxiomPos i` for `i ∈ NZ` (cancels `NZ`).
  have hEnd2 : ∀ i ∈ NZ, (I₁.coeff i + (lam i : ℤ)).natAbs ≤ B := by
    intro i hi
    have hneg : I.coeff i < 0 := (Finset.mem_filter.mp hi).2.1
    have hiPA : i ∉ PA := by
      simp only [PA, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hI₁_coeff i, ite_eq_right_iff.mpr fun h ↦ absurd h hiPA]
    have hlam : (lam i : ℤ) = -I.coeff i := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    rw [hlam, add_neg_cancel]; simp
  let t2 := addPosBoolAxioms (F := F) hB1 I₁ NZ lam hQI₁ hEnd2
  set I₂ : LinIneq (Fin n) :=
    ⟨I₁.coeff + ∑ i ∈ NZ, Finsupp.single i (lam i : ℤ), I₁.rhs⟩
  -- Compute `δ = I.rhs - ∑_{i ∈ PA} lam i + ∑_{i ∈ NA} lam i` and show `1 ≤ δ ≤ B`.
  have heval_eq : ∑ i ∈ I.coeff.support, I.coeff i * (if α i then 1 else 0) =
      (∑ i ∈ PA, (lam i : ℤ)) - ∑ i ∈ NA, (lam i : ℤ) := by
    have h1 : ∑ i ∈ I.coeff.support, I.coeff i * (if α i then 1 else 0) =
        ∑ i : Fin n, I.coeff i * (if α i then 1 else 0) :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff] at hi; simp [hi]
    rw [h1]
    have hdisjPN : Disjoint PA NA := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [PA, NA, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hsub : ∑ i : Fin n, I.coeff i * (if α i then 1 else 0) =
        ∑ i ∈ PA ∪ NA, I.coeff i * (if α i then 1 else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hni
      simp only [Finset.mem_union, PA, NA, Finset.mem_filter, Finset.mem_univ, true_and] at hni
      cases hαi : α i
      · simp
      · simp only [hαi, and_true] at hni
        have hc0 : I.coeff i = 0 := by omega
        simp [hc0]
    rw [hsub, Finset.sum_union hdisjPN]
    have hPA : ∑ i ∈ PA, I.coeff i * (if α i then 1 else 0) = ∑ i ∈ PA, (lam i : ℤ) := by
      apply Finset.sum_congr rfl; intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hpos, hαi⟩
      have hlam : (lam i : ℤ) = I.coeff i := Int.natAbs_of_nonneg (le_of_lt hpos)
      simp [hαi, hlam]
    have hNA : ∑ i ∈ NA, I.coeff i * (if α i then 1 else 0) = -∑ i ∈ NA, (lam i : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hneg, hαi⟩
      have hlam : (lam i : ℤ) = -I.coeff i := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      simp [hαi, hlam]
    rw [hPA, hNA]; ring
  have hlt_eval : (∑ i ∈ PA, (lam i : ℤ)) - ∑ i ∈ NA, (lam i : ℤ) < I.rhs := by
    rw [← heval_eq]
    rw [LinIneq.eval_def] at hfalse
    omega
  set δZ : ℤ := I.rhs - (∑ i ∈ PA, (lam i : ℤ)) + ∑ i ∈ NA, (lam i : ℤ)
  have hδ_pos : 1 ≤ δZ := by omega
  have hδ_le_B : δZ ≤ (B : ℤ) := by
    have hPA_nn : 0 ≤ ∑ i ∈ PA, (lam i : ℤ) := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hNA_le : ∑ i ∈ NA, lam i ≤ ∑ i : Fin n, lam i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have _hNA_Z : ∑ i ∈ NA, (lam i : ℤ) ≤ ∑ i : Fin n, (lam i : ℤ) := by exact_mod_cast hNA_le
    have hsumZ : (∑ i : Fin n, (lam i : ℤ)) + (I.rhs.natAbs : ℤ) ≤ (B : ℤ) := by
      exact_mod_cast hsum_le_B
    have hIr_le : I.rhs ≤ (I.rhs.natAbs : ℤ) := Int.le_natAbs
    linarith
  set δ : ℕ := δZ.toNat
  have hδ_eq : (δ : ℤ) = δZ := Int.toNat_of_nonneg (by omega)
  have hδ1 : 1 ≤ δ := by omega
  have hδB : δ ≤ B := by omega
  -- Identify `I₂` with the Lemma 3.1 input on `(PZ, NA)`.
  have hPZNA : Disjoint PZ NA := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [PZ, NA, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h1.2] at h2
  have hI₂_eq : I₂ =
      ⟨(∑ i ∈ PZ, Finsupp.single i (lam i : ℤ)) + (∑ i ∈ NA, Finsupp.single i (-(lam i : ℤ))),
        (δ : ℤ) - ∑ i ∈ NA, (lam i : ℤ)⟩ := by
    ext i
    · simp only [I₂, Finsupp.add_apply, hI₁_coeff i, finset_sum_single_apply]
      by_cases hiPA : i ∈ PA
      · have hiNZ : i ∉ NZ := by
          simp only [PA, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hiPA ⊢; omega
        have hiPZ : i ∉ PZ := by
          simp only [PA, PZ, Finset.mem_filter, Finset.mem_univ, true_and] at hiPA ⊢
          intro h; simp [hiPA.2] at h
        have hiNA : i ∉ NA := by
          simp only [PA, NA, Finset.mem_filter, Finset.mem_univ, true_and] at hiPA ⊢; omega
        simp [hiPA, hiNZ, hiPZ, hiNA]
      · by_cases hiNZ : i ∈ NZ
        · have hiPZ : i ∉ PZ := by
            simp only [NZ, PZ, Finset.mem_filter, Finset.mem_univ, true_and] at hiNZ ⊢; omega
          have hiNA : i ∉ NA := by
            simp only [NZ, NA, Finset.mem_filter, Finset.mem_univ, true_and] at hiNZ ⊢
            intro h; simp [hiNZ.2] at h
          have hneg : I.coeff i < 0 := (Finset.mem_filter.mp hiNZ).2.1
          have hlam : (lam i : ℤ) = -I.coeff i := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
          simp [hiPA, hiNZ, hiPZ, hiNA, hlam]
        · by_cases hiPZ : i ∈ PZ
          · have hiNA : i ∉ NA := Finset.disjoint_left.mp hPZNA hiPZ
            have hpos : 0 < I.coeff i := (Finset.mem_filter.mp hiPZ).2.1
            have hlam : (lam i : ℤ) = I.coeff i := Int.natAbs_of_nonneg (le_of_lt hpos)
            simp [hiPA, hiNZ, hiPZ, hiNA, hlam]
          · by_cases hiNA : i ∈ NA
            · have hneg : I.coeff i < 0 := (Finset.mem_filter.mp hiNA).2.1
              have hlam : (lam i : ℤ) = -I.coeff i := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
              simp [hiPA, hiNZ, hiPZ, hiNA, hlam]
            · simp only [PA, NZ, PZ, NA, Finset.mem_filter, Finset.mem_univ, true_and]
                at hiPA hiNZ hiPZ hiNA
              have hc0 : I.coeff i = 0 := by
                cases hαi : α i <;> simp_all <;> omega
              have hlam0 : lam i = 0 := by simp [lam, hc0]
              simp [hc0, hlam0]
    · simp only [I₂, I₁, hδ_eq, δZ]
      ring
  -- Step 3: apply Lemma 3.1 with `c = B` to obtain `clauseToLinIneq PZ NA`.
  let t3_raw := lemma_3_1_trace (F := F) hPZNA lam hδ1 hδB (fun i _ ↦ hcoeff_le i)
  have ht3_mono : ∀ (X : Finset (LinIneq (Fin n))),
      (X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffBounded B Y ∧ Y.rhs.natAbs ≤ δ + NA.card * B + 1) →
      X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y := by
    intro X ⟨hc, hY⟩
    refine ⟨hc, fun Y hYX ↦ CoeffRhsBounded.mk (hY Y hYX).1 ((hY Y hYX).2.trans ?_)⟩
    have hNAc : NA.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hmul : NA.card * B ≤ n * B := Nat.mul_le_mul_right B hNAc
    have hRdef : R = n * B + 2 * B + n + 1 := by dsimp [R]; ring
    omega
  let t3 := (hI₂_eq ▸ t3_raw).mono Finset.Subset.rfl ht3_mono
  -- Step 4: weaken `clauseToLinIneq PZ NA` to `ctIneq n α` by adding `boolAxiomPos` on `Z \ PZ`
  -- and `boolAxiomNeg` on `A \ NA`.
  set I₃ : LinIneq (Fin n) := clauseToLinIneq PZ NA
  have hPZ_sub : PZ ⊆ Z := fun i hi ↦ by
    simp only [PZ, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have hNA_sub : NA ⊆ A := fun i hi ↦ by
    simp only [NA, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have hQI₃ : CoeffRhsBounded B R I₃ := by
    refine CoeffRhsBounded.mk ((coeffBounded_iff B I₃).mpr fun i ↦ ?_) ?_
    · simp only [I₃, clauseToLinIneq_def, Finsupp.add_apply, finset_sum_single_apply]
      by_cases hiP : i ∈ PZ
      · have hiN : i ∉ NA := Finset.disjoint_left.mp hPZNA hiP
        simp [hiP, hiN, hB1]
      · by_cases hiN : i ∈ NA
        · simp [hiP, hiN, hB1]
        · simp [hiP, hiN]
    · simp only [I₃, clauseToLinIneq_def]
      have hNAc : NA.card ≤ n := (Finset.card_le_univ _).trans (by simp)
      dsimp [R]; omega
  have hEnd4 : ∀ i ∈ Z \ PZ, (I₃.coeff i + ((1 : ℕ) : ℤ)).natAbs ≤ B := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiZ, hiPZ⟩
    have hiNA : i ∉ NA := by
      intro h; have := hNA_sub h
      simp only [Z, A, Finset.mem_filter, Finset.mem_univ, true_and] at hiZ this
      simp [hiZ] at this
    simp only [I₃, clauseToLinIneq_def, Finsupp.add_apply, finset_sum_single_apply]
    simp [hiPZ, hiNA, hB1]
  let t4 := addPosBoolAxioms (F := F) hB1 I₃ (Z \ PZ) (fun _ ↦ 1) hQI₃ hEnd4
  set I₄ : LinIneq (Fin n) :=
    ⟨I₃.coeff + ∑ i ∈ Z \ PZ, Finsupp.single i ((1 : ℕ) : ℤ), I₃.rhs⟩
  have hI₄_coeff : ∀ i : Fin n, I₄.coeff i =
      if i ∈ Z then 1 else if i ∈ NA then -1 else 0 := by
    intro i
    simp only [I₄, I₃, clauseToLinIneq_def, Finsupp.add_apply, finset_sum_single_apply,
      Finset.mem_sdiff]
    by_cases hiZ : i ∈ Z
    · have hiNA : i ∉ NA := by
        intro h; have := hNA_sub h
        simp only [Z, A, Finset.mem_filter, Finset.mem_univ, true_and] at hiZ this
        simp [hiZ] at this
      by_cases hiPZ : i ∈ PZ <;> simp [hiZ, hiPZ, hiNA]
    · have hiPZ : i ∉ PZ := fun h ↦ hiZ (hPZ_sub h)
      by_cases hiNA : i ∈ NA <;> simp [hiZ, hiPZ, hiNA]
  have hQI₄ : CoeffRhsBounded B R I₄ := by
    refine CoeffRhsBounded.mk ((coeffBounded_iff B I₄).mpr fun i ↦ ?_) hQI₃.rhs_le
    rw [hI₄_coeff i]; split_ifs <;> simp [hB1]
  have hEnd5 : ∀ i ∈ A \ NA, (I₄.coeff i - ((1 : ℕ) : ℤ)).natAbs ≤ B := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiNA⟩
    have hiZ : i ∉ Z := by
      simp only [Z, A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA ⊢
      simp [hiA]
    rw [hI₄_coeff i, ite_eq_right_iff.mpr fun h ↦ absurd h hiZ,
      ite_eq_right_iff.mpr fun h ↦ absurd h hiNA]
    simp [hB1]
  have hRhs5 : ∀ U ⊆ A \ NA, (I₄.rhs - ∑ _i ∈ U, ((1 : ℕ) : ℤ)).natAbs ≤ R := by
    intro U _
    have hUc : U.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hNAc : NA.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hr : I₄.rhs = 1 - (NA.card : ℤ) := rfl
    have h2n : 2 * n ≤ (n + 2) * B + n := by
      have : n * 1 ≤ n * B := Nat.mul_le_mul_left n hB1
      have : 2 * 1 ≤ 2 * B := Nat.mul_le_mul_left 2 hB1
      have : (n + 2) * B = n * B + 2 * B := by ring
      omega
    rw [hr]; simp; dsimp [R]; omega
  let t5_raw := addNegBoolAxioms (F := F) hB1 hR1 I₄ (A \ NA) (fun _ ↦ 1) hQI₄ hEnd5 hRhs5
  have hI₅_eq :
      (⟨I₄.coeff + ∑ i ∈ A \ NA, Finsupp.single i (-((1 : ℕ) : ℤ)),
        I₄.rhs - ∑ _i ∈ A \ NA, ((1 : ℕ) : ℤ)⟩ : LinIneq (Fin n)) = ctIneq n α := by
    ext i
    · simp only [Finsupp.add_apply, hI₄_coeff i, finset_sum_single_apply, Finset.mem_sdiff,
        ctIneq_coeff]
      cases hαi : α i
      · have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩
        have hiA : i ∉ A := by simp [A, hαi]
        simp [hiZ, hiA]
      · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩
        have hiZ : i ∉ Z := by simp [Z, hαi]
        by_cases hiNA : i ∈ NA <;> simp [hiZ, hiA, hiNA]
    · rw [ctIneq_rhs]
      have hcard : NA.card + (A \ NA).card = A.card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hNA_sub]
      change 1 - (NA.card : ℤ) - ∑ _i ∈ A \ NA, (1 : ℤ) = 1 - (A.card : ℤ)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      omega
  let t5 := hI₅_eq ▸ t5_raw
  exact ((((t0.trans t1).trans t2).trans t3).trans t4).trans t5

/-- **Theorem 3.4 (with explicit coefficient and RHS bounds)**:
Any unsatisfiable set of inequalities `F` on `Fin n` with
$\sum_i |I.\mathrm{coeff}\ i| + |I.\mathrm{rhs}| \le B$ for all $I \in F$ has a Cutting Planes
refutation in inequality space at most `5`, with every intermediate coefficient bounded by
`max (2 ^ (n + 1)) (max 1 B)` and every intermediate RHS bounded by
`max (2 ^ (n + 2) + n + 1) ((n + 2) * max 1 B + n + 1)`. -/
theorem theorem_3_4_bounded {n : ℕ} {F : Finset (LinIneq (Fin n))}
    (hF : ProofComplexity.CuttingPlanes.IsUnsatisfiable F) {B : ℕ}
    (hB : ∀ I ∈ F, (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs ≤ B) :
    ∃ π : CPSpaceDeriv F,
      π.IsRefutation ∧ π.ineqSpace ≤ 5 ∧
      ∀ M ∈ π.configs, ∀ I ∈ M,
        CoeffBounded (max (2 ^ (n + 1)) (max 1 B)) I ∧
        I.rhs.natAbs ≤ max (2 ^ (n + 2) + n + 1) ((n + 2) * max 1 B + n + 1) := by
  classical
  set B' : ℕ := max (2 ^ (n + 1)) (max 1 B)
  set R' : ℕ := max (2 ^ (n + 2) + n + 1) ((n + 2) * max 1 B + n + 1)
  have hCT : ∀ α : Fin n → Bool,
      CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B' R' Y) ∅ {ctIneq n α} := by
    intro α
    have hex : ∃ I ∈ F, ¬ I.eval α := by
      by_contra hall
      push Not at hall
      exact ProofComplexity.CuttingPlanes.isUnsatisfiable_iff.mp hF
        (ProofComplexity.CuttingPlanes.isSatisfiable_iff.mpr ⟨α, hall⟩)
    let I : LinIneq (Fin n) := Classical.choose hex
    have hIF : I ∈ F := (Classical.choose_spec hex).1
    have hfalse : ¬ I.eval α := (Classical.choose_spec hex).2
    have hBI_le : max 1 ((∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs) ≤ max 1 B :=
      max_le_max_left 1 (hB I hIF)
    have hB_le : max 1 ((∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs) ≤ B' :=
      hBI_le.trans (le_max_right _ _)
    have hR_le : (n + 2) * max 1 ((∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs) + n + 1 ≤ R' :=
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hBI_le) n) 1).trans
        (le_max_right _ _)
    exact (derive_ctIneq_from_ineq hIF hfalse).mono Finset.Subset.rfl fun _ ⟨hc, hY⟩ ↦
      ⟨hc, fun Y hYX ↦ coeffRhsBounded_mono hB_le hR_le (hY Y hYX)⟩
  let t := refute_from_ct_traces (F := F) (Q := CoeffRhsBounded B' R')
    (fun _ h ↦ coeffRhsBounded_mono (le_max_left _ _) (le_max_left _ _) h) hCT
  exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_isRefutation (Finset.mem_singleton_self _),
    t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h.1,
    fun M hM I hI ↦ (coeffRhsBounded_iff B' R' I).mp ((t.toCPSpaceDeriv_inv M hM).2 I hI)⟩

/-- **Theorem 3.4**: Any unsatisfiable finite set of integer linear inequalities on `Fin n` has a
Cutting Planes refutation in inequality space at most `5`. -/
theorem theorem_3_4 {n : ℕ} {F : Finset (LinIneq (Fin n))}
    (hF : ProofComplexity.CuttingPlanes.IsUnsatisfiable F) :
    ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.ineqSpace ≤ 5 := by
  let B : ℕ := F.sup fun I ↦ (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs
  have hB : ∀ I ∈ F, (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs ≤ B :=
    fun I hIF ↦ Finset.le_sup (f := fun J : LinIneq (Fin n) ↦
      (∑ i : Fin n, (J.coeff i).natAbs) + J.rhs.natAbs) hIF
  rcases theorem_3_4_bounded hF hB with ⟨π, href, hspace, _⟩
  exact ⟨π, href, hspace⟩

/-- Transport a linear inequality along a bijection `e : σ ≃ τ`. -/
private noncomputable def mapLinIneq {σ τ : Type*} (e : σ ≃ τ) (I : LinIneq σ) : LinIneq τ :=
  ⟨I.coeff.equivMapDomain e, I.rhs⟩

private lemma mapLinIneq_injective {σ τ : Type*} (e : σ ≃ τ) :
    Function.Injective (mapLinIneq e) := by
  intro I₁ I₂ h
  ext x
  · have hc := congrFun (congrArg DFunLike.coe (congrArg LinIneq.coeff h)) (e x)
    simpa [mapLinIneq] using hc
  · simpa [mapLinIneq] using congrArg LinIneq.rhs h

private lemma eval_mapLinIneq {σ τ : Type*} (e : σ ≃ τ) (I : LinIneq σ) (a : τ → Bool) :
    (mapLinIneq e I).eval a ↔ I.eval (a ∘ e) := by
  classical
  rw [LinIneq.eval_def, LinIneq.eval_def]
  simp only [mapLinIneq]
  have hsum : ∑ y ∈ (I.coeff.equivMapDomain e).support,
        (I.coeff.equivMapDomain e) y * (if a y then 1 else 0) =
      ∑ x ∈ I.coeff.support, I.coeff x * (if (a ∘ e) x then 1 else 0) := by
    refine Finset.sum_nbij e.symm ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hy
      exact Finsupp.mem_support_iff.mpr hy
    · intro y₁ _ y₂ _ h; exact e.symm.injective h
    · intro x hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, e.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hx)
    · intro y _
      simp [Finsupp.equivMapDomain_apply, Function.comp]
  rw [hsum]

private lemma mapLinIneq_isBoolAxiom {σ τ : Type*} (e : σ ≃ τ) {I : LinIneq σ}
    (h : IsBoolAxiom I) : IsBoolAxiom (mapLinIneq e I) := by
  rcases (isBoolAxiom_iff I).mp h with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have heq : mapLinIneq e (boolAxiomPos x) = boolAxiomPos (e x) := by
      ext y
      · simp only [mapLinIneq, coeff_boolAxiomPos, Finsupp.equivMapDomain_apply]
        by_cases hy : e x = y
        · subst hy; simp
        · have hne : x ≠ e.symm y := fun h ↦ hy (by rw [h, e.apply_symm_apply])
          simp [hy, hne]
      · simp [mapLinIneq]
    rw [heq]; exact isBoolAxiom_boolAxiomPos (e x)
  · have heq : mapLinIneq e (boolAxiomNeg x) = boolAxiomNeg (e x) := by
      ext y
      · simp only [mapLinIneq, coeff_boolAxiomNeg, Finsupp.equivMapDomain_apply]
        by_cases hy : e x = y
        · subst hy; simp
        · have hne : x ≠ e.symm y := fun h ↦ hy (by rw [h, e.apply_symm_apply])
          simp [hy, hne]
      · simp [mapLinIneq]
    rw [heq]; exact isBoolAxiom_boolAxiomNeg (e x)

private lemma mapLinIneq_isPosLinComb {σ τ : Type*} (e : σ ≃ τ) {M : Finset (LinIneq σ)}
    {J : LinIneq σ} (h : IsPosLinComb M J) :
    IsPosLinComb (by classical exact M.image (mapLinIneq e)) (mapLinIneq e J) := by
  classical
  have hinv : ∀ I : LinIneq σ, mapLinIneq e.symm (mapLinIneq e I) = I := fun I ↦ by
    ext x
    · simp [mapLinIneq]
    · rfl
  rcases (isPosLinComb_iff M J).mp h with ⟨S, s, hSM, hne, hpos, hcoeff, hrhs⟩
  rw [isPosLinComb_iff]
  refine ⟨S.image (mapLinIneq e), fun K ↦ s (mapLinIneq e.symm K),
    Finset.image_subset_image hSM, hne.image _, ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨I, hIS, rfl⟩
    dsimp only
    rw [hinv I]
    exact hpos I hIS
  · rw [Finset.sum_image fun I₁ _ I₂ _ hEq ↦ mapLinIneq_injective e hEq]
    ext y
    have hrew : ∑ I ∈ S, (s (mapLinIneq e.symm (mapLinIneq e I)) : ℤ) • (mapLinIneq e I).coeff =
        ∑ I ∈ S, (s I : ℤ) • (mapLinIneq e I).coeff :=
      Finset.sum_congr rfl fun I _ ↦ by rw [hinv I]
    rw [hrew]
    simp only [mapLinIneq, Finsupp.equivMapDomain_apply, hcoeff, finsupp_finset_sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
  · rw [Finset.sum_image fun I₁ _ I₂ _ hEq ↦ mapLinIneq_injective e hEq]
    have hrew : ∑ I ∈ S, (s (mapLinIneq e.symm (mapLinIneq e I)) : ℤ) * (mapLinIneq e I).rhs =
        ∑ I ∈ S, (s I : ℤ) * (mapLinIneq e I).rhs :=
      Finset.sum_congr rfl fun I _ ↦ by rw [hinv I]
    rw [hrew]
    simp only [mapLinIneq, hrhs]

private lemma mapLinIneq_isCutRule {σ τ : Type*} (e : σ ≃ τ) {M : Finset (LinIneq σ)}
    {J : LinIneq σ} (h : IsCutRule M J) :
    IsCutRule (by classical exact M.image (mapLinIneq e)) (mapLinIneq e J) := by
  classical
  rcases (isCutRule_iff M J).mp h with ⟨I, hIM, s, hs, hdiv, rfl⟩
  have hdiv' : ∀ y : τ, s ∣ (mapLinIneq e I).coeff y := fun y ↦ by
    simpa [mapLinIneq] using hdiv (e.symm y)
  have heq : mapLinIneq e (I.divCeil s) = (mapLinIneq e I).divCeil s := by
    ext y <;> simp [mapLinIneq]
  rw [heq]
  exact IsCutRule.of_divCeil (Finset.mem_image_of_mem _ hIM) hs hdiv'

private noncomputable def mapCPSpaceDeriv {σ τ : Type*} (e : σ ≃ τ) {F : Finset (LinIneq σ)}
    (π : CPSpaceDeriv F) : CPSpaceDeriv (by classical exact F.image (mapLinIneq e)) := by
  classical
  refine
    { configs := π.configs.map fun M ↦ M.image (mapLinIneq e)
      nonempty := by simp [π.nonempty]
      start_empty := by rw [List.head_map, π.start_empty]; simp
      step_valid := ?_ }
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  rcases (isCPStep_iff F _ _).mp (π.step_valid i hi) with
    ⟨J, hJF, hins⟩ | ⟨J, hinf, hins⟩ | hsub
  · refine IsCPStep.of_axiom (Finset.mem_image_of_mem _ hJF)
      ((isInsertConfig_iff _ _ _).mpr fun K ↦ ?_)
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      rcases ((isInsertConfig_iff _ _ _).mp hins I).mp hI with rfl | hIM
      · exact Or.inl rfl
      · exact Or.inr ⟨I, hIM, rfl⟩
    · rintro (rfl | ⟨I, hIM, rfl⟩)
      · exact ⟨J, ((isInsertConfig_iff _ _ _).mp hins J).mpr (Or.inl rfl), rfl⟩
      · exact ⟨I, ((isInsertConfig_iff _ _ _).mp hins I).mpr (Or.inr hIM), rfl⟩
  · refine IsCPStep.of_inference (J := mapLinIneq e J) ?_
      ((isInsertConfig_iff _ _ _).mpr fun K ↦ ?_)
    · rcases (isCPInference_iff _ _).mp hinf with h | h | h
      · exact IsCPInference.of_boolAxiom (mapLinIneq_isBoolAxiom e h)
      · exact IsCPInference.of_posLinComb (mapLinIneq_isPosLinComb e h)
      · exact IsCPInference.of_cutRule (mapLinIneq_isCutRule e h)
    · simp only [Finset.mem_image]
      constructor
      · rintro ⟨I, hI, rfl⟩
        rcases ((isInsertConfig_iff _ _ _).mp hins I).mp hI with rfl | hIM
        · exact Or.inl rfl
        · exact Or.inr ⟨I, hIM, rfl⟩
      · rintro (rfl | ⟨I, hIM, rfl⟩)
        · exact ⟨J, ((isInsertConfig_iff _ _ _).mp hins J).mpr (Or.inl rfl), rfl⟩
        · exact ⟨I, ((isInsertConfig_iff _ _ _).mp hins I).mpr (Or.inr hIM), rfl⟩
  · exact IsCPStep.of_subset (Finset.image_subset_image hsub)

/-- **Theorem 3.4 (general finite variable type)**: Any unsatisfiable finite set of integer linear
inequalities over a finite type `σ` has a Cutting Planes refutation in inequality space
at most `5`. -/
theorem theorem_3_4_fintype {σ : Type*} [Finite σ] {F : Finset (LinIneq σ)}
    (hF : ProofComplexity.CuttingPlanes.IsUnsatisfiable F) :
    ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.ineqSpace ≤ 5 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let F' : Finset (LinIneq (Fin (Fintype.card σ))) := F.image (mapLinIneq e)
  have hF' : ProofComplexity.CuttingPlanes.IsUnsatisfiable F' := by
    rw [ProofComplexity.CuttingPlanes.isUnsatisfiable_iff,
      ProofComplexity.CuttingPlanes.isSatisfiable_iff]
    rintro ⟨a, ha⟩
    refine ProofComplexity.CuttingPlanes.isUnsatisfiable_iff.mp hF
      (ProofComplexity.CuttingPlanes.isSatisfiable_iff.mpr ⟨a ∘ e, fun I hIF ↦ ?_⟩)
    exact (eval_mapLinIneq e I a).mp (ha (mapLinIneq e I) (Finset.mem_image_of_mem _ hIF))
  rcases theorem_3_4 hF' with ⟨π', href', hspace'⟩
  have hF_back : F'.image (mapLinIneq e.symm) = F := by
    ext I
    simp only [F', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨J, hJF, rfl⟩, rfl⟩
      have hinv : mapLinIneq e.symm (mapLinIneq e J) = J := by
        ext x
        · simp [mapLinIneq]
        · rfl
      rwa [hinv]
    · intro hIF
      refine ⟨mapLinIneq e I, ⟨I, hIF, rfl⟩, ?_⟩
      ext x
      · simp [mapLinIneq]
      · rfl
  let π_raw := mapCPSpaceDeriv e.symm π'
  let π : CPSpaceDeriv F := hF_back ▸ π_raw
  refine ⟨π, ?_, ?_⟩
  · have h01 : mapLinIneq e.symm (LinIneq.zeroLeOne : LinIneq (Fin (Fintype.card σ))) =
        (LinIneq.zeroLeOne : LinIneq σ) := by
      ext x
      · simp [mapLinIneq]
      · rfl
    have hmem : π_raw.IsRefutation := by
      rw [CPSpaceDeriv.isRefutation_iff]
      have hlast : π_raw.configs.getLast π_raw.nonempty =
          (π'.configs.getLast π'.nonempty).image (mapLinIneq e.symm) := by
        dsimp only [π_raw, mapCPSpaceDeriv]
        exact List.getLast_map (f := fun M : Finset (LinIneq (Fin (Fintype.card σ))) ↦
          M.image (mapLinIneq e.symm)) (by simp [π'.nonempty])
      rw [hlast, ← h01]
      exact Finset.mem_image_of_mem _ ((CPSpaceDeriv.isRefutation_iff π').mp href')
    have hcongr : ∀ {G₁ G₂ : Finset (LinIneq σ)} (h : G₁ = G₂) (p : CPSpaceDeriv G₁),
        (h ▸ p : CPSpaceDeriv G₂).IsRefutation ↔ p.IsRefutation := by
      intro G₁ G₂ h p; subst h; rfl
    exact (hcongr hF_back π_raw).mpr hmem
  · have hcongr : ∀ {G₁ G₂ : Finset (LinIneq σ)} (h : G₁ = G₂) (p : CPSpaceDeriv G₁),
        (h ▸ p : CPSpaceDeriv G₂).ineqSpace = p.ineqSpace := by
      intro G₁ G₂ h p; subst h; rfl
    rw [hcongr hF_back π_raw, CPSpaceDeriv.ineqSpace_le_iff]
    intro M hM
    dsimp only [π_raw, mapCPSpaceDeriv] at hM
    rcases List.mem_map.mp hM with ⟨M', hM', rfl⟩
    exact (Finset.card_image_le).trans
      ((π'.ineqSpace_le_iff 5).mp hspace' M' hM')

/-- **Theorem 3.3**: Any unsatisfiable CNF formula on `Fin n` has a Cutting Planes refutation in
inequality space at most `5`. -/
theorem theorem_3_3 {n : ℕ} {F : CNFFormula (Fin n)}
    (hF : ¬ PropositionalResolution.IsSatisfiable F) :
    ∃ π : CPSpaceDeriv (cnfToCP F), π.IsRefutation ∧ π.ineqSpace ≤ 5 :=
  theorem_3_4 ((isUnsatisfiable_cnfToCP_iff F).mpr hF)

/-- **Theorem 3.3 (general finite variable type)**: Any unsatisfiable CNF formula over a
finite type `σ` has a Cutting Planes refutation in inequality space at most `5`. -/
theorem theorem_3_3_fintype {σ : Type*} [Finite σ] [DecidableEq σ] {F : CNFFormula σ}
    (hF : ¬ PropositionalResolution.IsSatisfiable F) :
    ∃ π : CPSpaceDeriv (cnfToCP F), π.IsRefutation ∧ π.ineqSpace ≤ 5 :=
  theorem_3_4_fintype ((isUnsatisfiable_cnfToCP_iff F).mpr hF)

end Theorems33And34

end Papers.lipics_ccc_2015_433
