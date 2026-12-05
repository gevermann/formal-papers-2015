module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco A. Servedio, Li-Yang Tan, and John
   Wright, "Adaptivity Helps for Testing Juntas", lipics-ccc-2015-264, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.264. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2015_264.BoundedDiffs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Product Bounds and Claim 2.15

Formalizes Observations 2.11 and 2.12 (`obs_2_11`, `obs_2_12`), the edge-product difference bound
(`diff_le_valProd`), and Claim 2.15 (`claim_2_15`, `valProdStrict_tail_le`).
-/

public section
noncomputable section

open Finset
open scoped BigOperators unitInterval

namespace Papers.lipics_ccc_2015_264

/-! ### 2. Observations 2.11 & 2.12 and the Edge-Product Bound -/

/-- The `i`-th coordinate summand `1[y is i-mono] · i-bias_ε(y)` from Lemma 2.10. -/
def monoBiasSummand {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) : ℝ :=
  by classical exact if isMonoDir v i y then iBias p v i y else 0

lemma monoBiasSummand_eq {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    monoBiasSummand p v i y =
      by classical exact if isMonoDir v i y then iBias p v i y else 0 := by
  rw [monoBiasSummand]

/-- Model of `Ã(y)` from Lemma 2.10 over coordinate subset `U`. -/
@[expose]
def tildeAModel {n q : ℕ} (p : I) (U : Finset (Fin n)) (v : Fin q → (Fin n → Bool))
    (y : Fin q → Bool) : ℝ :=
  (1 / (U.card : ℝ)) * ∑ i ∈ U, monoBiasSummand p v i y

lemma tildeAModel_eq {n q : ℕ} (p : I) (U : Finset (Fin n)) (v : Fin q → (Fin n → Bool))
    (y : Fin q → Bool) :
    tildeAModel p U v y = (1 / (U.card : ℝ)) * ∑ i ∈ U, monoBiasSummand p v i y := rfl

/-- The `i`-th coordinate averaged-difference term `(*)` at query `j` and prefix `b`. -/
@[expose]
def avgDiffTerm {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (j : Fin q) (b : Fin q → Bool) : ℝ :=
  hybridEval (fun _ ↦ p) (monoBiasSummand p v i) j b (b j) -
    hybridEval (fun _ ↦ p) (monoBiasSummand p v i) j b (!b j)

/-- Ordered `i`-edges `e = (j₁, j₂)` (`j₁ < j₂`) induced by query tuple `v`. -/
@[expose]
def iEdges {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n) : Finset (Fin q × Fin q) :=
  Finset.univ.filter fun e : Fin q × Fin q ↦ e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i

/-- Per-edge factor `1[e is mono] · i-bias_ε(y|_e)` in the product factorization (7)–(8). -/
@[expose]
def edgeFactor {q : ℕ} (p : I) (e : Fin q × Fin q) (y : Fin q → Bool) : ℝ :=
  if y e.1 = y e.2 then (if y e.1 = true then (p : ℝ)⁻¹ else (1 - (p : ℝ))⁻¹) else 0

lemma edgeFactor_eq {q : ℕ} (p : I) (e : Fin q × Fin q) (y : Fin q → Bool) :
    edgeFactor p e y =
      if y e.1 = y e.2 then (if y e.1 = true then (p : ℝ)⁻¹ else (1 - (p : ℝ))⁻¹) else 0 := rfl

/-- The product `val(b, j)` from equation (8), over `i`-edges `(ℓ, r)` with `ℓ < r ≤ j`. -/
def valProd {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (j : Fin q) (b : Fin q → Bool) : ℝ :=
  ∏ e ∈ (iEdges v i).filter (fun e ↦ e.2 ≤ j), edgeFactor p e b

/-- Strict-prefix product `val_<(b, j)` over `i`-edges `(ℓ, r)` with `ℓ < r < j`. -/
def valProdStrict {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (j : Fin q) (b : Fin q → Bool) : ℝ :=
  ∏ e ∈ (iEdges v i).filter (fun e ↦ e.2 < j), edgeFactor p e b

/-- Preceding `i ∈ U` directions for which `v j` has an `i`-neighbor `v j'` with `j' < j`. -/
@[expose]
def precedingDirs {n q : ℕ} (U : Finset (Fin n)) (v : Fin q → (Fin n → Bool))
    (j : Fin q) : Finset (Fin n) :=
  by classical exact U.filter fun i ↦ ∃ j' : Fin q, j' < j ∧ v j' = flipCoord (v j) i

/-- Effective upper envelope `max_{i ∈ precedingDirs U v j} max(val(b, j), val(b^{⊕j}, j))`. -/
@[expose]
def valMax {n q : ℕ} (p : I) (U : Finset (Fin n)) (v : Fin q → (Fin n → Bool))
    (j : Fin q) (b : Fin q → Bool) : ℝ :=
  (precedingDirs U v j).fold max (0 : ℝ) fun i ↦
    max (valProd p v i j b) (valProd p v i j (flipCoord b j))

lemma edgeFactor_nonneg {q : ℕ} (p : I) (e : Fin q × Fin q) (y : Fin q → Bool) :
    0 ≤ edgeFactor p e y := by
  dsimp only [edgeFactor]
  split_ifs
  · exact inv_nonneg.mpr p.2.1
  · exact inv_nonneg.mpr (sub_nonneg.mpr p.2.2)
  · exact le_rfl

lemma valProd_nonneg {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (j : Fin q) (b : Fin q → Bool) : 0 ≤ valProd p v i j b :=
  Finset.prod_nonneg fun e _ ↦ edgeFactor_nonneg p e b

lemma valProdStrict_nonneg {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (j : Fin q) (b : Fin q → Bool) : 0 ≤ valProdStrict p v i j b :=
  Finset.prod_nonneg fun e _ ↦ edgeFactor_nonneg p e b

lemma valMax_nonneg {n q : ℕ} (p : I) (U : Finset (Fin n)) (v : Fin q → (Fin n → Bool))
    (j : Fin q) (b : Fin q → Bool) : 0 ≤ valMax p U v j b := by
  dsimp only [valMax]
  induction (precedingDirs U v j) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

lemma card_iEdges_eq_card_dirEdgeFinset {n q : ℕ} (v : Fin q → (Fin n → Bool))
    (hv : Function.Injective v) (i : Fin n) :
    (iEdges v i).card = (dirEdgeFinset (Finset.univ.image v) i).card := by
  refine Finset.card_bij (fun e _ ↦ if v e.1 i = false then v e.1 else v e.2) ?_ ?_ ?_
  · intro e he; rw [iEdges, Finset.mem_filter] at he
    rw [mem_dirEdgeFinset]
    by_cases h0 : v e.1 i = false
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0))]
      exact ⟨Finset.mem_image_of_mem v (Finset.mem_univ _), h0,
        he.2.2 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
    · have h0' : v e.1 i = true := Bool.eq_true_of_not_eq_false h0
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h))]
      refine ⟨Finset.mem_image_of_mem v (Finset.mem_univ _), ?_, ?_⟩
      · rw [he.2.2, flipCoord_apply_same, h0']; rfl
      · rw [he.2.2, flipCoord_flipCoord]; exact Finset.mem_image_of_mem v (Finset.mem_univ _)
  · intro e₁ h₁ e₂ h₂ heq
    rw [iEdges, Finset.mem_filter] at h₁ h₂
    by_cases a1 : v e₁.1 i = false <;> by_cases a2 : v e₂.1 i = false
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h a1)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h a2))] at heq
      exact Prod.ext (hv heq) (hv (by rw [h₁.2.2, h₂.2.2, hv heq]))
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h a1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (a2 h))] at heq
      have hflip : v e₂.1 = v e₁.2 := by rw [h₁.2.2, heq, h₂.2.2, flipCoord_flipCoord]
      exact False.elim (lt_irrefl _ (lt_trans h₁.2.1 (by
        rw [← hv hflip, hv heq]; exact h₂.2.1)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (a1 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h a2))] at heq
      have hflip : v e₁.1 = v e₂.2 := by rw [h₂.2.2, ← heq, h₁.2.2, flipCoord_flipCoord]
      exact False.elim (lt_irrefl _ (lt_trans h₁.2.1 (by
        rw [hv hflip, hv heq]; exact h₂.2.1)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (a1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (a2 h))] at heq
      have h12 : v e₁.1 = v e₂.1 := by
        simpa [h₁.2.2, h₂.2.2] using congrArg (flipCoord · i) heq
      exact Prod.ext (hv h12) (hv heq)
  · intro x hx; rw [mem_dirEdgeFinset] at hx
    rcases Finset.mem_image.mp hx.1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx.2.2 with ⟨j₂, _, hj₂⟩
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · refine ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hj₂⟩, ?_⟩
      simp [hx.2.1]
    · exfalso; exact (by simp : flipCoord (v j₁) i i ≠ v j₁ i) (congrFun hj₂.symm i)
    · refine ⟨(j₂, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt,
        by rw [hj₂, flipCoord_flipCoord]⟩, ?_⟩
      have htrue : v j₂ i = true := by rw [hj₂, flipCoord_apply_same, hx.2.1]; rfl
      simp [htrue]

lemma iEdges_disjoint {n q : ℕ} {v : Fin q → (Fin n → Bool)}
    (hv : Function.Injective v) {i : Fin n} {e₁ e₂ : Fin q × Fin q}
    (h1 : e₁ ∈ iEdges v i) (h2 : e₂ ∈ iEdges v i) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  rw [iEdges, Finset.mem_filter] at h1 h2
  rcases h1 with ⟨_, h1lt, h1eq⟩; rcases h2 with ⟨_, h2lt, h2eq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact hne (Prod.ext h (hv (by rw [h1eq, h2eq, h])))
  · intro h
    have heq : e₁.2 = e₂.1 := hv (by rw [h1eq, h, h2eq, flipCoord_flipCoord])
    exact absurd (lt_trans h1lt (by rw [← heq, ← h] at h2lt; exact h2lt)) (lt_irrefl _)
  · intro h
    have heq : e₂.2 = e₁.1 := hv (by rw [h2eq, ← h, h1eq, flipCoord_flipCoord])
    exact absurd (lt_trans h2lt (by rw [← heq, h] at h1lt; exact h1lt)) (lt_irrefl _)
  · intro h
    have h12 : flipCoord (v e₁.1) i = flipCoord (v e₂.1) i := by rw [← h1eq, ← h2eq, h]
    exact hne (Prod.ext (hv (by simpa using congrArg (flipCoord · i) h12)) h)

private lemma isMonoDir_iff_iEdges {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    isMonoDir v i y ↔ ∀ e ∈ iEdges v i, y e.1 = y e.2 := by
  constructor
  · intro hy e he; rw [iEdges, Finset.mem_filter] at he; exact hy e.1 e.2 he.2.2
  · intro hy j₁ j₂ hj
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hy (j₁, j₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hj⟩)
    · exfalso; exact (by simp : flipCoord (v j₁) i i ≠ v j₁ i) (congrFun hj.symm i)
    · symm; exact hy (j₂, j₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt,
        by rw [hj, flipCoord_flipCoord]⟩)

lemma monoBiasSummand_eq_prod {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    monoBiasSummand p v i y = ∏ e ∈ iEdges v i, edgeFactor p e y := by
  classical
  rw [monoBiasSummand]
  by_cases hmono : isMonoDir v i y
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmono)), iBias_eq]
    have hmono' := (isMonoDir_iff_iEdges v i y).mp hmono
    rw [Finset.prod_congr rfl (fun e he ↦ by
        rw [edgeFactor, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hmono' e he)))]),
          Finset.prod_ite]
    have h11 : ((iEdges v i).filter fun e ↦ y e.1 = true).card = countOneOne v i y := by
      rw [countOneOne_eq_card]; congr 1; ext e
      simp only [iEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hlt, heq⟩, hy1⟩ ↦ ⟨hlt, heq, hy1,
          by rw [← hmono' e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩), hy1]⟩,
        fun ⟨hlt, heq, hy1, _⟩ ↦ ⟨⟨hlt, heq⟩, hy1⟩⟩
    have h00 : ((iEdges v i).filter fun e ↦ ¬(y e.1 = true)).card = countZeroZero v i y := by
      rw [countZeroZero_eq_card]; congr 1; ext e
      simp only [iEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      exact ⟨fun ⟨⟨hlt, heq⟩, hy1⟩ ↦ ⟨hlt, heq, hy1,
          by rw [← hmono' e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩), hy1]⟩,
        fun ⟨hlt, heq, hy1, _⟩ ↦ ⟨⟨hlt, heq⟩, hy1⟩⟩
    rw [Finset.prod_const, Finset.prod_const, h11, h00, inv_pow, inv_pow]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmono h))]
    rw [isMonoDir_iff_iEdges] at hmono; push Not at hmono
    obtain ⟨e, he, hne⟩ := hmono
    exact (Finset.prod_eq_zero he (by simp [edgeFactor, hne])).symm

lemma sum_product_disjoint_edges {q : ℕ} (p : Fin q → I)
    (S : Finset (Fin q × Fin q))
    (hdisj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hlt : ∀ e ∈ S, e.1 < e.2)
    (g : (Fin q × Fin q) → (Fin q → Bool) → ℝ)
    (hg : ∀ e ∈ S, ∀ z₁ z₂ : Fin q → Bool,
      z₁ e.1 = z₂ e.1 → z₁ e.2 = z₂ e.2 → g e z₁ = g e z₂) :
    (∑ z : Fin q → Bool, (productCoinPMF p z).toReal * ∏ e ∈ S, g e z) =
      ∏ e ∈ S, ∑ z : Fin q → Bool, (productCoinPMF p z).toReal * g e z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp_rw [Finset.prod_empty, mul_one]; exact Cslib.Probability.PMF.sum_toReal _
  | @insert e₀ S he₀ ih =>
    have hdisj' : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 :=
      fun e₁ h1 e₂ h2 ↦ hdisj e₁ (Finset.mem_insert_of_mem h1) e₂ (Finset.mem_insert_of_mem h2)
    have hlt' : ∀ e ∈ S, e.1 < e.2 := fun e he ↦ hlt e (Finset.mem_insert_of_mem he)
    have hg' : ∀ e ∈ S, ∀ z₁ z₂ : Fin q → Bool,
        z₁ e.1 = z₂ e.1 → z₁ e.2 = z₂ e.2 → g e z₁ = g e z₂ :=
      fun e he ↦ hg e (Finset.mem_insert_of_mem he)
    have hS_indep : ∀ e ∈ S, e.1 ≠ e₀.1 ∧ e.1 ≠ e₀.2 ∧ e.2 ≠ e₀.1 ∧ e.2 ≠ e₀.2 :=
      fun e he ↦ hdisj e (Finset.mem_insert_of_mem he) e₀ (Finset.mem_insert_self e₀ S)
        (fun h ↦ he₀ (h ▸ he))
    rw [Finset.prod_insert he₀]
    simp_rw [Finset.prod_insert he₀]
    rw [sum_productCoinPMF_mul_indep p ({e₀.1, e₀.2} : Finset (Fin q)) (g e₀)
        (fun z ↦ ∏ e ∈ S, g e z), ih hdisj' hlt' hg']
    · intro z₁ z₂ hz
      exact hg e₀ (Finset.mem_insert_self e₀ S) z₁ z₂ (hz e₀.1 (by simp)) (hz e₀.2 (by simp))
    · intro z₁ z₂ hz
      refine Finset.prod_congr rfl fun e he ↦ ?_
      obtain ⟨h1, h2, h3, h4⟩ := hS_indep e he
      exact hg' e he z₁ z₂ (hz e.1 (by simp [h1, h2])) (hz e.2 (by simp [h3, h4]))

lemma expect_edgeFactor {q : ℕ} (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Fin q × Fin q) (hne : e.1 ≠ e.2) :
    (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal * edgeFactor p e z) = 1 := by
  classical
  have hpmf : ∀ z, (productCoinPMF (fun _ ↦ p) z).toReal =
      (PaperLib.ProbabilityTheory.bernoulliTable (Fin q) p z).toReal := fun z ↦ by
    rw [productCoinPMF_apply_toReal, PaperLib.ProbabilityTheory.bernoulliTable_apply_toReal]
  have hsplit : ∀ z : Fin q → Bool,
      (productCoinPMF (fun _ ↦ p) z).toReal * edgeFactor p e z =
        (p : ℝ)⁻¹ * (if ∀ x ∈ ({e.1, e.2} : Finset (Fin q)), z x = true then
          (PaperLib.ProbabilityTheory.bernoulliTable (Fin q) p z).toReal else 0) +
        (1 - (p : ℝ))⁻¹ * (if ∀ x ∈ ({e.1, e.2} : Finset (Fin q)), z x = false then
          (PaperLib.ProbabilityTheory.bernoulliTable (Fin q) p z).toReal else 0) := fun z ↦ by
    rw [hpmf z, edgeFactor]
    cases h1 : z e.1 <;> cases h2 : z e.2 <;> simp [h1, h2] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp1' := PaperLib.ProbabilityTheory.bernoulliTable_prescribed_prob p
    ({e.1, e.2} : Finset (Fin q)) (fun _ ↦ true)
  have hp0' := PaperLib.ProbabilityTheory.bernoulliTable_prescribed_prob p
    ({e.1, e.2} : Finset (Fin q)) (fun _ ↦ false)
  simp only [Finset.prod_pair hne, Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte,
    Bool.false_eq_true] at hp1' hp0'
  have hsum1 : (∑ z : Fin q → Bool, if ∀ x ∈ ({e.1, e.2} : Finset (Fin q)), z x = true then
      (PaperLib.ProbabilityTheory.bernoulliTable (Fin q) p z).toReal else 0) =
      (p : ℝ) * (p : ℝ) := by convert hp1'
  have hsum0 : (∑ z : Fin q → Bool, if ∀ x ∈ ({e.1, e.2} : Finset (Fin q)), z x = false then
      (PaperLib.ProbabilityTheory.bernoulliTable (Fin q) p z).toReal else 0) =
      (1 - (p : ℝ)) * (1 - (p : ℝ)) := by convert hp0'
  rw [hsum1, hsum0, ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul,
    ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hp1.ne'), one_mul]; ring

private lemma hybridEval_monoBiasSummand_eq {n q : ℕ} (p : I) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (v : Fin q → (Fin n → Bool)) (hv : Function.Injective v)
    (i : Fin n) (j : Fin q) (b : Fin q → Bool) (c : Bool) :
    hybridEval (fun _ ↦ p) (monoBiasSummand p v i) j b c =
      valProd p v i j (Function.update b j c) := by
  let hyb : (Fin q → Bool) → Fin q → Bool := fun z k ↦
    if k.1 < j.1 then b k else if k = j then c else z k
  have hrew : hybridEval (fun _ ↦ p) (monoBiasSummand p v i) j b c =
      ∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal *
        ∏ e ∈ iEdges v i, edgeFactor p e (hyb z) :=
    Finset.sum_congr rfl fun z _ ↦ by rw [monoBiasSummand_eq_prod]
  rw [hrew, sum_product_disjoint_edges (fun _ ↦ p) (iEdges v i)
    (fun e₁ h1 e₂ h2 hne ↦ iEdges_disjoint hv h1 h2 hne)
    (fun e he ↦ (Finset.mem_filter.mp he).2.1) (fun e z ↦ edgeFactor p e (hyb z))
    (fun e _ z₁ z₂ h1 h2 ↦ by simp [edgeFactor, hyb, h1, h2])]
  have hfactor : ∀ e ∈ iEdges v i,
      (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal * edgeFactor p e (hyb z)) =
        if e.2 ≤ j then edgeFactor p e (Function.update b j c) else 1 := by
    intro e he; have he_lt : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
    by_cases hle : e.2 ≤ j
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
      have h1_lt : e.1.1 < j.1 := lt_of_lt_of_le he_lt hle
      have hcongr : ∀ z, edgeFactor p e (hyb z) = edgeFactor p e (Function.update b j c) :=
        fun z ↦ by
        have hz1 : hyb z e.1 = Function.update b j c e.1 := by
          dsimp only [hyb]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1_lt)),
            Function.update_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (Fin.ne_of_lt h1_lt h))]
        have hz2 : hyb z e.2 = Function.update b j c e.2 := by
          by_cases he2j : e.2 = j
          · subst he2j; simp [hyb]
          · have he2_lt : e.2.1 < j.1 := lt_of_le_of_ne hle (fun h ↦ he2j (Fin.ext h))
            dsimp only [hyb]
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he2_lt)),
              Function.update_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (he2j h))]
        simp [edgeFactor, hz1, hz2]
      simp_rw [hcongr, ← Finset.sum_mul, sum_productCoinPMF_toReal, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]
      have hj_lt : j < e.2 := lt_of_not_ge hle
      have hhyb2 : ∀ z : Fin q → Bool, hyb z e.2 = z e.2 := fun z ↦ by
        dsimp only [hyb]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_lt.mpr (le_of_lt hj_lt) h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_gt hj_lt h))]
      by_cases he1_le : e.1 ≤ j
      · have hconst1 : ∃ a : Bool, ∀ z : Fin q → Bool, hyb z e.1 = a := by
          by_cases he1j : e.1 = j
          · exact ⟨c, fun z ↦ by simp [hyb, he1j]⟩
          · exact ⟨b e.1, fun z ↦ by
              dsimp only [hyb]
              exact ite_eq_left_iff.mpr (fun h ↦
                False.elim (h (lt_of_le_of_ne he1_le (fun h' ↦ he1j (Fin.ext h')))))⟩
        obtain ⟨a, ha⟩ := hconst1
        have hconst_sum : ∀ f' : (Fin q → Bool) → ℝ,
            (∀ z₁ z₂, z₁ e.2 = z₂ e.2 → f' z₁ = f' z₂) →
            (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal * f' z) =
              (p : ℝ) * f' (fun _ ↦ true) + (1 - (p : ℝ)) * f' (fun _ ↦ false) := by
          intro f' hf'; rw [sum_productCoinPMF_coord_expect (fun _ ↦ p) e.2 f']
          have hsub : ∀ d : Bool, (∑ z : Fin q → Bool,
              (productCoinPMF (fun _ ↦ p) z).toReal * f' (Function.update z e.2 d)) =
              f' (fun _ ↦ d) := fun d ↦ by
            simp_rw [show ∀ z, f' (Function.update z e.2 d) = f' (fun _ ↦ d) from
                fun z ↦ hf' _ _ (by simp), ← Finset.sum_mul, sum_productCoinPMF_toReal, one_mul]
          rw [hsub true, hsub false]
        rw [hconst_sum (fun z ↦ edgeFactor p e (hyb z)) (fun z₁ z₂ hz ↦ by
          simp [edgeFactor, ha, hhyb2, hz])]
        simp only [edgeFactor, ha, hhyb2]
        cases a
        · simp [mul_inv_cancel₀ (sub_ne_zero.mpr hp1.ne')]
        · simp [mul_inv_cancel₀ hp0.ne']
      · have hj_lt1 : j < e.1 := lt_of_not_ge he1_le
        have hhyb1 : ∀ z, hyb z e.1 = z e.1 := fun z ↦ by
          dsimp only [hyb]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_lt.mpr (le_of_lt hj_lt1) h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_gt hj_lt1 h))]
        simp_rw [show ∀ z, edgeFactor p e (hyb z) = edgeFactor p e z from
          fun z ↦ by simp [edgeFactor, hhyb1 z, hhyb2 z]]
        exact expect_edgeFactor p hp0 hp1 e (ne_of_lt he_lt)
  rw [Finset.prod_congr rfl hfactor, ← Finset.prod_filter]; rfl

/-- **Observation 2.11**: If `v j` is not incident to any `i`-edge in `v`, `avgDiffTerm = 0`. -/
theorem obs_2_11 {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (j : Fin q) (b : Fin q → Bool) (hno : ∀ j' : Fin q, v j' ≠ flipCoord (v j) i) :
    avgDiffTerm p v i j b = 0 := by
  have hnot_mem : ∀ e ∈ iEdges v i, e.1 ≠ j ∧ e.2 ≠ j := fun e he ↦ by
    rw [iEdges, Finset.mem_filter] at he
    exact ⟨fun h ↦ hno e.2 (h ▸ he.2.2), fun h ↦ hno e.1 (by rw [← h, he.2.2, flipCoord_flipCoord])⟩
  have hcongr : hybridEval (fun _ ↦ p) (monoBiasSummand p v i) j b (b j) =
      hybridEval (fun _ ↦ p) (monoBiasSummand p v i) j b (!b j) :=
    Finset.sum_congr rfl fun z _ ↦ by
      congr 1; rw [monoBiasSummand_eq_prod, monoBiasSummand_eq_prod]
      exact Finset.prod_congr rfl fun e he ↦ by
        obtain ⟨h1, h2⟩ := hnot_mem e he; simp [edgeFactor, h1, h2]
  rw [avgDiffTerm, hcongr, sub_self]

/-- **Observation 2.12**: If `v j` has an `i`-edge to `v j'` with `j < j'`, `avgDiffTerm = 0`. -/
theorem obs_2_12 {n q : ℕ} (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (v : Fin q → (Fin n → Bool)) (hv : Function.Injective v) (i : Fin n)
    (j j' : Fin q) (hlt : j < j') (hedge : v j' = flipCoord (v j) i) (b : Fin q → Bool) :
    avgDiffTerm p v i j b = 0 := by
  let e₀ : Fin q × Fin q := (j, j')
  have he₀ : e₀ ∈ iEdges v i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hedge⟩
  rw [avgDiffTerm, hybridEval_monoBiasSummand_eq p hp0 hp1 v hv i j b (b j),
    hybridEval_monoBiasSummand_eq p hp0 hp1 v hv i j b (!b j)]
  suffices h : valProd p v i j (Function.update b j (b j)) =
      valProd p v i j (Function.update b j (!b j)) by rw [h, sub_self]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have hne : e ≠ e₀ := fun h ↦ absurd (by rw [h] at he; exact he.2 : j' ≤ j) (not_le_of_gt hlt)
  have hd := iEdges_disjoint hv he.1 he₀ hne
  dsimp only [e₀] at hd
  simp [edgeFactor, Function.update_of_ne hd.1, Function.update_of_ne hd.2.2.1]

/-- **Edge-product bound** on `suffixDiff` (equation (8) and display above Section 2.4.2). -/
theorem diff_le_valProd {k q : ℕ} (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (U : Finset (Fin (k + 1))) (hU : U.Nonempty)
    (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v)
    (hprec : ∀ j : Fin q, ((precedingDirs U v j).card : ℝ) < 2 * Real.logb 2 k)
    (f : (Fin q → Bool) → ℝ) (hf : ∀ y, f y = tildeAModel p U v y)
    (j : Fin q) (b : Fin q → Bool) :
    suffixDiff (fun _ ↦ p) f j b ≤
      (2 * Real.logb 2 k / (U.card : ℝ)) * valMax p U v j b := by
  have hU_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hf_eq : suffixDiff (fun _ ↦ p) f j b =
      (1 / (U.card : ℝ)) * |∑ i ∈ U, avgDiffTerm p v i j b| := by
    rw [suffixDiff_eq_abs, hybridEval_eq_sum, hybridEval_eq_sum]
    have hswap : ∀ c,
        (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal *
            f fun l ↦ if l.1 < j.1 then b l else if l = j then c else z l) =
          (1 / (U.card : ℝ)) * ∑ i ∈ U,
            hybridEval (fun _ ↦ p) (monoBiasSummand p v i) j b c := fun c ↦ by
      simp_rw [hf, tildeAModel_eq, mul_left_comm _ (1 / (U.card : ℝ)), ← Finset.mul_sum]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
    rw [hswap (b j), hswap (!b j), ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
      ← Finset.sum_sub_distrib]; rfl
  rw [hf_eq]
  have hsum_prec : (∑ i ∈ U, avgDiffTerm p v i j b) =
      ∑ i ∈ precedingDirs U v j, avgDiffTerm p v i j b := by
    classical
    rw [precedingDirs, ← Finset.sum_filter_add_sum_filter_not U
      (fun i ↦ ∃ j' : Fin q, j' < j ∧ v j' = flipCoord (v j) i)]
    suffices h : (∑ i ∈ U.filter (fun i ↦ ¬∃ j' : Fin q, j' < j ∧ v j' = flipCoord (v j) i),
        avgDiffTerm p v i j b) = 0 by rw [h, add_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2; push Not at hi'
    by_cases hex : ∃ j' : Fin q, v j' = flipCoord (v j) i
    · obtain ⟨j', hj'⟩ := hex
      rcases eq_or_lt_of_le (not_lt.mp fun hlt ↦ hi' j' hlt hj') with rfl | hgt
      · exfalso; exact (by simp : flipCoord (v j) i i ≠ v j i) (congrFun hj'.symm i)
      · exact obs_2_12 p hp0 hp1 v hv i j j' hgt hj' b
    · push Not at hex; exact obs_2_11 p v i j b hex
  have hterm_le : ∀ i ∈ precedingDirs U v j, |avgDiffTerm p v i j b| ≤ valMax p U v j b :=
    fun i hi ↦ by
    rw [avgDiffTerm, hybridEval_monoBiasSummand_eq p hp0 hp1 v hv i j b (b j),
      hybridEval_monoBiasSummand_eq p hp0 hp1 v hv i j b (!b j), Function.update_eq_self j b]
    have hmax : |valProd p v i j b - valProd p v i j (flipCoord b j)| ≤
        max (valProd p v i j b) (valProd p v i j (flipCoord b j)) := by
      have h1 := valProd_nonneg p v i j b; have h2 := valProd_nonneg p v i j (flipCoord b j)
      rw [abs_sub_le_iff]; constructor <;>
        linarith [le_max_left (valProd p v i j b) (valProd p v i j (flipCoord b j)),
          le_max_right (valProd p v i j b) (valProd p v i j (flipCoord b j))]
    refine hmax.trans ?_; dsimp only [valMax]
    have hle_fold : ∀ s : Finset (Fin (k + 1)), ∀ x ∈ s,
        max (valProd p v x j b) (valProd p v x j (flipCoord b j)) ≤
          s.fold max (0 : ℝ) fun i ↦
            max (valProd p v i j b) (valProd p v i j (flipCoord b j)) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ h; cases h
      | insert a s ha ih =>
        intro x hx; rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_max_left _ _
        · exact (ih x hxs).trans (le_max_right _ _)
    exact hle_fold (precedingDirs U v j) i hi
  calc _ = (1 / (U.card : ℝ)) * |∑ i ∈ precedingDirs U v j, avgDiffTerm p v i j b| := by
        rw [hsum_prec]
    _ ≤ (1 / (U.card : ℝ)) * ∑ i ∈ precedingDirs U v j, |avgDiffTerm p v i j b| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (U.card : ℝ)) * ∑ _i ∈ precedingDirs U v j, valMax p U v j b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hterm_le i hi) (by positivity)
    _ = ((precedingDirs U v j).card : ℝ) / (U.card : ℝ) * valMax p U v j b := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * Real.logb 2 k / (U.card : ℝ)) * valMax p U v j b :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hprec j).le hU_pos.le)
          (valMax_nonneg p U v j b)

/-! ### 3. Claim 2.15 and Edge-Product Tail Bounds -/

/-- Squared unit-interval probability `p^2 ∈ [0, 1]` for `Y_l` in Claim 2.15. -/
def sqUnit (p : I) : I :=
  ⟨(p : ℝ) ^ 2, sq_nonneg _, by nlinarith [p.2.1, p.2.2]⟩

/-- Product distribution of `E` independent `{1, p⁻¹}` variables `Y_l` (`p⁻¹` w.p. `p^2`). -/
@[expose]
def yProdPMF (p : I) (E : ℕ) : PMF (Fin E → Bool) :=
  productCoinPMF (fun _ : Fin E ↦ sqUnit p)

/-- Product `∏_{l < E} Y_l` corresponding to Boolean vector `b : Fin E → Bool`. -/
def yProdVal {E : ℕ} (p : I) (b : Fin E → Bool) : ℝ :=
  ∏ l : Fin E, if b l = true then (p : ℝ)⁻¹ else 1

private lemma two_rpow_logb {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ Real.logb 2 x = x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), Real.logb]; field_simp [hlog2]; exact Real.exp_log hx

lemma two_rpow_mul_logb {x a : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (a * Real.logb 2 x) = x ^ a := by
  rw [mul_comm, Real.rpow_mul (by norm_num), two_rpow_logb hx]

private lemma ceil_le_of_half_rpow_le {k s : ℕ} {p : I} {α ν : ℝ}
    (hk2 : 2 ≤ k) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (h : (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν) ≤ (p : ℝ)⁻¹ ^ s) :
    Nat.ceil (((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ))) ≤ s := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_pos : 0 < Real.logb 2 (1 / (p : ℝ)) := by
    rw [Real.logb]; refine div_pos (Real.log_pos ?_) hlog2
    exact one_lt_inv₀ hp0 |>.mpr (by linarith) |>.trans_eq (one_div _).symm
  have hlog_le := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hk_pos, Real.log_pow,
    Real.log_inv, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog_le
  have hdiv : ((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ)) ≤ (s : ℝ) := by
    rw [div_le_iff₀ hlogp_pos, Real.logb, Real.logb, one_div, Real.log_inv]
    have h1 := div_le_div_of_nonneg_right hlog_le hlog2.le
    have h2 : (α - ν) * (Real.log k / Real.log 2) - 1 =
        (-Real.log 2 + (α - ν) * Real.log k) / Real.log 2 := by field_simp [hlog2.ne']; ring
    have h3 : (s : ℝ) * (-Real.log (p : ℝ) / Real.log 2) =
        (s : ℝ) * -Real.log (p : ℝ) / Real.log 2 := by ring
    linarith
  exact Nat.ceil_le.mpr hdiv

private lemma choose_mul_pow_le_claim_2_15 {k E : ℕ} {p : I} {c α ν : ℝ}
    (hk2 : 2 ≤ k) (hc0 : 0 ≤ c) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (hE : (E : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c)
    (hp_log : (Real.exp 1 / 0.3) * Real.logb 2 (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-(1 - c) / 2))
    (hp_k : (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((3 - c) / 2 * ν) ≤
      (k : ℝ) ^ ((1 - c) / 6 * α))
    (hαν : 0.3 * Real.logb 2 k ≤ (α - ν) * Real.logb 2 k - 1) :
    let t := Nat.ceil (((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ)))
    (E.choose t : ℝ) * (p : ℝ) ^ (2 * t) ≤ 4 * (k : ℝ) ^ (-((4 - c) / 3) * α) ∧
      (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν) ≤ (p : ℝ)⁻¹ ^ t := by
  intro t
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_ge1 : 1 ≤ Real.logb 2 k := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
  have hlogp_ge1 : 1 ≤ Real.logb 2 (1 / (p : ℝ)) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hp0).mpr (by linarith))
  have hlogp_pos : 0 < Real.logb 2 (1 / (p : ℝ)) := lt_of_lt_of_le zero_lt_one hlogp_ge1
  have hq_pos : 0 < ((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ)) :=
    div_pos (by linarith) hlogp_pos
  have ht_pos : 1 ≤ t := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hq_pos)
  have ht_real_pos : (0 : ℝ) < t := by exact_mod_cast ht_pos
  have ht_ceil : ((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ)) ≤ t := Nat.le_ceil _
  have hp_inv_t : (p : ℝ)⁻¹ ^ t = (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (1 / (p : ℝ))) := by
    have h2p : (2 : ℝ) ^ Real.logb 2 (1 / (p : ℝ)) = (p : ℝ)⁻¹ :=
      (two_rpow_logb (one_div_pos.mpr hp0)).trans (one_div _)
    rw [← h2p, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hp_inv_lb : (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν) ≤ (p : ℝ)⁻¹ ^ t := by
    rw [hp_inv_t]
    calc (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν)
        = (k : ℝ) ^ (α - ν) / (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ ((α - ν) * Real.logb 2 k) / (2 : ℝ) ^ (1 : ℝ) := by
          rw [two_rpow_mul_logb hk_pos]
      _ = (2 : ℝ) ^ ((α - ν) * Real.logb 2 k - 1) := (Real.rpow_sub (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (1 / (p : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ hlogp_pos).mp ht_ceil)
  refine ⟨?_, hp_inv_lb⟩
  by_cases hEt : E < t
  · rw [Nat.choose_eq_zero_of_lt hEt, Nat.cast_zero, zero_mul]; positivity
  have hp2t_le : (p : ℝ) ^ (2 * t) ≤ 4 * (k : ℝ) ^ (-2 * (α - ν)) := by
    have hpt_le : (p : ℝ) ^ t ≤ 2 * (k : ℝ) ^ (-(α - ν)) := by
      have hinv := inv_anti₀ (by positivity) hp_inv_lb
      rw [inv_pow, inv_inv] at hinv
      exact hinv.trans_eq (by rw [mul_inv, Real.rpow_neg hk_pos.le]; norm_num)
    have hsq := pow_le_pow_left₀ (by positivity) hpt_le 2
    calc (p : ℝ) ^ (2 * t) = ((p : ℝ) ^ t) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ 4 * ((k : ℝ) ^ (-(α - ν))) ^ 2 := by nlinarith
      _ = 4 * (k : ℝ) ^ (-2 * (α - ν)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; ring_nf
  have hchoose_le : (E.choose t : ℝ) ≤ (Real.exp 1 * (E : ℝ) / t) ^ t := by
    have hdesc : (E.choose t : ℝ) * (t.factorial : ℝ) ≤ (E : ℝ) ^ t := by
      have h1 : (E.choose t * t.factorial : ℕ) = E.descFactorial t := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast (h1 ▸ Nat.descFactorial_le_pow E t : E.choose t * t.factorial ≤ E ^ t)
    have hfac : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ (Real.exp 1) ^ t := by
      rw [← Real.exp_nat_mul,
        mul_one]; exact Real.pow_div_factorial_le_exp (t : ℝ) (by positivity) t
    calc (E.choose t : ℝ) ≤ (E : ℝ) ^ t / (t.factorial : ℝ) :=
          (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos t))).mpr hdesc
      _ = ((t : ℝ) ^ t / (t.factorial : ℝ)) * ((E : ℝ) / t) ^ t := by
          rw [div_pow]; field_simp [ht_real_pos.ne']
      _ ≤ (Real.exp 1) ^ t * ((E : ℝ) / t) ^ t := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (Real.exp 1 * (E : ℝ) / t) ^ t := by rw [← mul_pow]; ring_nf
  have hbase_le : Real.exp 1 * (E : ℝ) / t ≤ (p : ℝ) ^ (-(1 + c) / 2) := by
    have ht_ge_03 : 0.3 * Real.logb 2 k / Real.logb 2 (1 / (p : ℝ)) ≤ t :=
      (div_le_div_of_nonneg_right hαν hlogp_pos.le).trans ht_ceil
    have hk_ne : Real.logb 2 k ≠ 0 := by linarith
    have ht_pos' : 0 < 0.3 * Real.logb 2 k / Real.logb 2 (1 / (p : ℝ)) := by
      have : 0 < Real.logb 2 k := by linarith
      positivity
    calc Real.exp 1 * (E : ℝ) / t
        ≤ Real.exp 1 * (Real.logb 2 k / (p : ℝ) ^ c) /
            (0.3 * Real.logb 2 k / Real.logb 2 (1 / (p : ℝ))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hE (Real.exp_pos 1).le)
            ht_pos' ht_ge_03
      _ = ((Real.exp 1 / 0.3) * Real.logb 2 (1 / (p : ℝ))) / (p : ℝ) ^ c := by
          field_simp [hk_ne, hlogp_pos.ne']
      _ ≤ (p : ℝ) ^ (-(1 - c) / 2) / (p : ℝ) ^ c :=
          div_le_div_of_nonneg_right hp_log (Real.rpow_pos_of_pos hp0 c).le
      _ = (p : ℝ) ^ (-(1 + c) / 2) := by rw [← Real.rpow_sub hp0]; congr 1; ring
  have hpow_base : (Real.exp 1 * (E : ℝ) / t) ^ t ≤ ((p : ℝ)⁻¹ ^ t) ^ ((1 + c) / 2) := by
    calc (Real.exp 1 * (E : ℝ) / t) ^ t ≤ ((p : ℝ) ^ (-(1 + c) / 2)) ^ t :=
          pow_le_pow_left₀ (by positivity) hbase_le t
      _ = ((p : ℝ) ^ (-(1 + c) / 2)) ^ (t : ℝ) := (Real.rpow_natCast _ t).symm
      _ = ((p : ℝ)⁻¹ ^ (t : ℝ)) ^ ((1 + c) / 2) := by
          rw [← Real.rpow_mul hp0.le, Real.inv_rpow hp0.le, Real.inv_rpow (by positivity),
            ← Real.rpow_mul hp0.le, ← Real.rpow_neg hp0.le]; congr 1; ring
      _ = ((p : ℝ)⁻¹ ^ t) ^ ((1 + c) / 2) := by rw [Real.rpow_natCast]
  have hp_inv_ub : (p : ℝ)⁻¹ ^ t ≤ (p : ℝ)⁻¹ * (k : ℝ) ^ (α - ν) := by
    have ht_lt : (t : ℝ) < ((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ)) + 1 :=
      Nat.ceil_lt_add_one hq_pos.le
    have hexp_ub : (t : ℝ) * Real.logb 2 (1 / (p : ℝ)) ≤
        Real.logb 2 (1 / (p : ℝ)) + (α - ν) * Real.logb 2 k := by
      have := mul_lt_mul_of_pos_right ht_lt hlogp_pos
      rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at this; linarith
    rw [hp_inv_t]
    calc (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (1 / (p : ℝ)))
        ≤ (2 : ℝ) ^ (Real.logb 2 (1 / (p : ℝ)) + (α - ν) * Real.logb 2 k) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ub
      _ = (p : ℝ)⁻¹ * (k : ℝ) ^ (α - ν) := by
          rw [Real.rpow_add (by norm_num), two_rpow_logb (one_div_pos.mpr hp0),
            two_rpow_mul_logb hk_pos, one_div]
  have hpow_ub : ((p : ℝ)⁻¹ ^ t) ^ ((1 + c) / 2) ≤
      (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((1 + c) / 2 * (α - ν)) := by
    calc ((p : ℝ)⁻¹ ^ t) ^ ((1 + c) / 2)
        ≤ ((p : ℝ)⁻¹ * (k : ℝ) ^ (α - ν)) ^ ((1 + c) / 2) :=
          Real.rpow_le_rpow (by positivity) hp_inv_ub (by linarith)
      _ = (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((1 + c) / 2 * (α - ν)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hp0.le,
            ← Real.rpow_neg hp0.le, ← Real.rpow_mul hk_pos.le]; ring_nf
  have h1 : (k : ℝ) ^ ((1 + c) / 2 * (α - ν)) * (k : ℝ) ^ (-2 * (α - ν)) =
      (k : ℝ) ^ ((3 - c) / 2 * ν) * (k : ℝ) ^ (-(3 - c) / 2 * α) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
  calc (E.choose t : ℝ) * (p : ℝ) ^ (2 * t)
      ≤ ((p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((1 + c) / 2 * (α - ν))) *
          (4 * (k : ℝ) ^ (-2 * (α - ν))) :=
        mul_le_mul (hchoose_le.trans (hpow_base.trans hpow_ub)) hp2t_le
          (by positivity) (by positivity)
    _ = 4 * ((p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((3 - c) / 2 * ν)) *
          (k : ℝ) ^ (-(3 - c) / 2 * α) := by
        calc _ = 4 * ((p : ℝ) ^ (-(1 + c) / 2) *
              ((k : ℝ) ^ ((1 + c) / 2 * (α - ν)) * (k : ℝ) ^ (-2 * (α - ν)))) := by ring
          _ = _ := by rw [h1]; ring
    _ ≤ 4 * (k : ℝ) ^ ((1 - c) / 6 * α) * (k : ℝ) ^ (-(3 - c) / 2 * α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_k (by norm_num)) (by positivity)
    _ = 4 * (k : ℝ) ^ (-((4 - c) / 3) * α) := by
        rw [mul_assoc, ← Real.rpow_add hk_pos]; congr 2; ring

private lemma powersetCard_bernoulli_tail_le {q : ℕ} (p : I) {α : Type*}
    (S : Finset α) (t d : ℕ) (verts : α → Finset (Fin q))
    (hcard : ∀ e ∈ S, (verts e).card = d)
    (hdisj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (verts e₁) (verts e₂))
    (g : (Fin q → Bool) → ℝ)
    (hgn : ∀ b, 0 ≤ g b)
    (hg : ∀ b : Fin q → Bool, 0 < g b → ∃ T ∈ S.powersetCard t,
      (∀ e ∈ T, ∀ x ∈ verts e, b x = true) ∧ g b ≤ (productCoinPMF (fun _ ↦ p) b).toReal) :
    (∑ b : Fin q → Bool, g b) ≤ (S.card.choose t : ℝ) * (p : ℝ) ^ (d * t) := by
  classical
  have hle_sum : ∀ b : Fin q → Bool, g b ≤ ∑ T ∈ S.powersetCard t,
      if ∀ e ∈ T, ∀ x ∈ verts e, b x = true then
        (productCoinPMF (fun _ ↦ p) b).toReal else 0 := fun b ↦ by
    by_cases hpos : 0 < g b
    · obtain ⟨T, hTmem, hTall, hgb⟩ := hg b hpos
      have hs := Finset.single_le_sum (f := fun T' ↦ if ∀ e ∈ T', ∀ x ∈ verts e, b x = true then
        (productCoinPMF (fun _ ↦ p) b).toReal else 0)
        (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hTmem
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hTall))] at hs
      exact hgb.trans hs
    · push Not at hpos; exact (le_antisymm hpos (hgn b)).trans_le (Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  calc _ ≤ ∑ b : Fin q → Bool, ∑ T ∈ S.powersetCard t,
          if ∀ e ∈ T, ∀ x ∈ verts e, b x = true then
            (productCoinPMF (fun _ ↦ p) b).toReal else 0 := Finset.sum_le_sum fun b _ ↦ hle_sum b
    _ = ∑ _ ∈ S.powersetCard t, (p : ℝ) ^ (d * t) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hT' := Finset.mem_powersetCard.mp hT
        let V := T.biUnion verts
        have hV_card : V.card = d * t := by
          rw [Finset.card_biUnion (fun e₁ h1 e₂ h2 hne ↦ hdisj e₁ (hT'.1 h1) e₂ (hT'.1 h2) hne),
            Finset.sum_congr rfl (fun e he ↦ hcard e (hT'.1 he)), Finset.sum_const, hT'.2,
            smul_eq_mul, mul_comm]
        have hiff : ∀ b : Fin q → Bool,
            (∀ e ∈ T, ∀ x ∈ verts e, b x = true) ↔ (∀ x ∈ V, b x = true) := fun b ↦
          ⟨fun h x hx ↦ by rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩; exact h e he x hxe,
            fun h e he x hx ↦ h x (Finset.mem_biUnion.mpr ⟨e, he, hx⟩)⟩
        have hsum_V : (∑ b : Fin q → Bool, if ∀ e ∈ T, ∀ x ∈ verts e, b x = true then
              (productCoinPMF (fun _ ↦ p) b).toReal else 0) =
            ∑ b : Fin q → Bool, if ∀ x ∈ V, b x = true then
              (PaperLib.ProbabilityTheory.bernoulliTable (Fin q) p b).toReal else 0 :=
          Finset.sum_congr rfl fun b _ ↦ by
            simp only [hiff b]; split_ifs
            · rw [productCoinPMF_apply_toReal,
                PaperLib.ProbabilityTheory.bernoulliTable_apply_toReal]
            · rfl
        have hprob := PaperLib.ProbabilityTheory.bernoulliTable_prescribed_prob p V (fun _ ↦ true)
        simp only [Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Finset.prod_const] at hprob
        have hprob' : (∑ b : Fin q → Bool, if ∀ x ∈ V, b x = true then
            (PaperLib.ProbabilityTheory.bernoulliTable (Fin q) p b).toReal else 0) =
            (p : ℝ) ^ V.card := by convert hprob
        rw [hsum_V, hprob', hV_card]
    _ = (S.card.choose t : ℝ) * (p : ℝ) ^ (d * t) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- **Claim 2.15**: Upper tail of `∏_{l < E} Y_l` under independent `{1, p⁻¹}` variables. -/
theorem claim_2_15 {k E : ℕ} {p : I} {c α ν : ℝ}
    (hk2 : 2 ≤ k) (hc0 : 0 ≤ c) (_hc1 : c < 1)
    (_hν0 : 0 ≤ ν) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (hE : (E : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c)
    (hp_log : (Real.exp 1 / 0.3) * Real.logb 2 (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-(1 - c) / 2))
    (hp_k : (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((3 - c) / 2 * ν) ≤
      (k : ℝ) ^ ((1 - c) / 6 * α))
    (hαν : 0.3 * Real.logb 2 k ≤ (α - ν) * Real.logb 2 k - 1) :
    (∑ b : Fin E → Bool,
      if (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν) ≤ yProdVal p b then (yProdPMF p E b).toReal else 0) ≤
      4 * (k : ℝ) ^ (-((4 - c) / 3) * α) := by
  classical
  let t := Nat.ceil (((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ)))
  obtain ⟨hbound, _⟩ := choose_mul_pow_le_claim_2_15 hk2 hc0 hp0 hp1 hE hp_log hp_k hαν
  have htail := powersetCard_bernoulli_tail_le (sqUnit p) (Finset.univ : Finset (Fin E)) t 1
    (fun l ↦ {l}) (fun _ _ ↦ Finset.card_singleton _)
    (fun e₁ _ e₂ _ hne ↦ Finset.disjoint_singleton.mpr hne)
    (fun b ↦ if (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν) ≤ yProdVal p b then (yProdPMF p E b).toReal else 0)
    (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (fun b hbpos ↦ by
      have hb : (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν) ≤ yProdVal p b := by
        by_contra h
        rw [ite_eq_right_iff.mpr fun hx ↦ False.elim (h hx)] at hbpos
        exact lt_irrefl 0 hbpos
      have hval_eq : yProdVal p b = (p : ℝ)⁻¹ ^ (Finset.univ.filter fun l ↦ b l = true).card := by
        rw [yProdVal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hceil := ceil_le_of_half_rpow_le hk2 hp0 hp1 (hval_eq ▸ hb)
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hceil
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_, by
        rw [ite_eq_left_iff.mpr fun hx ↦ False.elim (hx hb), yProdPMF]⟩
      intro l hl x hx; rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_filter.mp (hTsub hl)).2)
  simp only [Finset.card_univ, Fintype.card_fin, one_mul, sqUnit] at htail
  have hsq : ((p : ℝ) ^ 2) ^ t = (p : ℝ) ^ (2 * t) := by rw [← pow_mul]
  exact htail.trans (hsq ▸ hbound)

lemma valProd_le_valProdStrict {n q : ℕ} (p : I) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) ≤ 1 / 2) (v : Fin q → (Fin n → Bool)) (hv : Function.Injective v)
    (i : Fin n) (j : Fin q) (b : Fin q → Bool) :
    valProd p v i j b ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b := by
  have hsub : (iEdges v i).filter (fun e ↦ e.2 < j) ⊆ (iEdges v i).filter (fun e ↦ e.2 ≤ j) :=
    fun e he ↦ by rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, le_of_lt he.2⟩
  let R := ((iEdges v i).filter (fun e ↦ e.2 ≤ j)) \ ((iEdges v i).filter (fun e ↦ e.2 < j))
  have hcard : R.card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at he₁ he₂
    have he1 : e₁.2 = j := le_antisymm he₁.1.2 (not_lt.mp fun h ↦ he₁.2 ⟨he₁.1.1, h⟩)
    have he2 : e₂.2 = j := le_antisymm he₂.1.2 (not_lt.mp fun h ↦ he₂.2 ⟨he₂.1.1, h⟩)
    by_contra hne; exact (iEdges_disjoint hv he₁.1.1 he₂.1.1 hne).2.2.2 (he1.trans he2.symm)
  rw [valProd, valProdStrict, ← Finset.prod_sdiff hsub]
  refine mul_le_mul_of_nonneg_right ?_ (valProdStrict_nonneg p v i j b)
  change (∏ e ∈ R, edgeFactor p e b) ≤ (p : ℝ)⁻¹
  rcases R.eq_empty_or_nonempty with hRe | ⟨e, he⟩
  · rw [hRe, Finset.prod_empty]; exact one_le_inv₀ hp0 |>.mpr (by linarith)
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨he,
        fun x hx ↦ Finset.card_le_one.mp hcard x hx e he⟩,
      Finset.prod_singleton]; dsimp only [edgeFactor]
    split_ifs
    · exact le_rfl
    · exact inv_anti₀ (by linarith) (by linarith)
    · exact inv_nonneg.mpr hp0.le

lemma valProdStrict_flipCoord {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool))
    (i : Fin n) (j : Fin q) (b : Fin q → Bool) :
    valProdStrict p v i j (flipCoord b j) = valProdStrict p v i j b :=
  Finset.prod_congr rfl fun e he ↦ by
    rw [Finset.mem_filter, iEdges, Finset.mem_filter] at he
    simp [edgeFactor, ne_of_lt (lt_trans he.1.2.1 he.2), ne_of_lt he.2]

lemma valProdStrict_tail_le {k q : ℕ} {p : I} {c α ν : ℝ}
    (hk2 : 2 ≤ k) (hc0 : 0 ≤ c) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v)
    (i : Fin (k + 1)) (hE : ((iEdges v i).card : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c)
    (hp_log : (Real.exp 1 / 0.3) * Real.logb 2 (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-(1 - c) / 2))
    (hp_k : (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((3 - c) / 2 * ν) ≤
      (k : ℝ) ^ ((1 - c) / 6 * α))
    (hαν : 0.3 * Real.logb 2 k ≤ (α - ν) * Real.logb 2 k - 1)
    (hp_ν : (p : ℝ)⁻¹ * (1 - (p : ℝ)) ^ (-(Real.logb 2 k / (p : ℝ) ^ c)) ≤ (k : ℝ) ^ ν)
    (j : Fin q) :
    (∑ b : Fin q → Bool,
      if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b then
        (productCoinPMF (fun _ ↦ p) b).toReal else 0) ≤ 4 * (k : ℝ) ^ (-((4 - c) / 3) * α) := by
  classical
  let S := (iEdges v i).filter (fun e ↦ e.2 < j)
  have hS_le : (S.card : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hE
  let yFac : (Fin q × Fin q) → (Fin q → Bool) → ℝ := fun e b ↦
    if b e.1 = true ∧ b e.2 = true then (p : ℝ)⁻¹ else 1
  have hcoup : ∀ b : Fin q → Bool,
      valProdStrict p v i j b ≤ (1 - (p : ℝ))⁻¹ ^ S.card * ∏ e ∈ S, yFac e b := fun b ↦ by
    rw [valProdStrict, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ edgeFactor_nonneg p _ b) fun e _ ↦ ?_
    dsimp only [edgeFactor, yFac]
    have h1p_ge1 : 1 ≤ (1 - (p : ℝ))⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
    by_cases h1 : b e.1 = true <;> by_cases h2 : b e.2 = true
    · simp only [h1, h2, ↓reduceIte]
      exact le_mul_of_one_le_left (inv_nonneg.mpr hp0.le) h1p_ge1
    · have h2f : b e.2 = false := Bool.eq_false_iff.mpr h2
      simp only [h1, h2f, ↓reduceIte, Bool.true_eq_false]
      positivity
    · have h1f : b e.1 = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, h2, ↓reduceIte, Bool.false_eq_true]
      positivity
    · have h1f : b e.1 = false := Bool.eq_false_iff.mpr h1
      have h2f : b e.2 = false := Bool.eq_false_iff.mpr h2
      rw [h1f, h2f]; norm_num
  let t := Nat.ceil (((α - ν) * Real.logb 2 k - 1) / Real.logb 2 (1 / (p : ℝ)))
  obtain ⟨hbound, _⟩ := choose_mul_pow_le_claim_2_15 hk2 hc0 hp0 hp1 hS_le hp_log hp_k hαν
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1m_pos : 0 < 1 - (p : ℝ) := by linarith
  have hν_fac : (k : ℝ) ^ (-ν) ≤ (p : ℝ) * (1 - (p : ℝ)) ^ S.card := by
    have hpow1 := Real.rpow_le_rpow_of_exponent_ge h1m_pos (by linarith) (neg_le_neg hS_le)
    have hinv_le : (p : ℝ)⁻¹ * ((1 - (p : ℝ)) ^ S.card)⁻¹ ≤ (k : ℝ) ^ ν := by
      rw [← Real.rpow_natCast (1 - (p : ℝ)) S.card, ← Real.rpow_neg h1m_pos.le]
      exact (mul_le_mul_of_nonneg_left hpow1 (inv_nonneg.mpr hp0.le)).trans hp_ν
    have h2 := inv_anti₀ (by positivity) hinv_le
    rwa [mul_inv, inv_inv, inv_inv, ← Real.rpow_neg hk_pos.le] at h2
  have himpl : ∀ b : Fin q → Bool,
      (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b →
        t ≤ (S.filter fun e ↦ b e.1 = true ∧ b e.2 = true).card := fun b hb ↦ by
    have h1 : (1 / 2 : ℝ) * (p : ℝ) * (k : ℝ) ^ α ≤ valProdStrict p v i j b :=
      calc _ = (p : ℝ) * ((1 / 2 : ℝ) * (k : ℝ) ^ α) := by ring
        _ ≤ (p : ℝ) * ((p : ℝ)⁻¹ * valProdStrict p v i j b) := mul_le_mul_of_nonneg_left hb hp0.le
        _ = valProdStrict p v i j b := by rw [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
    have h2 : (1 / 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ S.card * (k : ℝ) ^ α ≤ ∏ e ∈ S, yFac e b :=
      calc _ = (1 - (p : ℝ)) ^ S.card * ((1 / 2 : ℝ) * (p : ℝ) * (k : ℝ) ^ α) := by ring
        _ ≤ (1 - (p : ℝ)) ^ S.card * ((1 - (p : ℝ))⁻¹ ^ S.card * ∏ e ∈ S, yFac e b) :=
            mul_le_mul_of_nonneg_left (h1.trans (hcoup b)) (pow_nonneg h1m_pos.le S.card)
        _ = ∏ e ∈ S, yFac e b := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h1m_pos.ne', one_pow, one_mul]
    have h3 : (1 / 2 : ℝ) * (k : ℝ) ^ (α - ν) ≤ ∏ e ∈ S, yFac e b :=
      calc _ = (1 / 2 : ℝ) * (k : ℝ) ^ (-ν) * (k : ℝ) ^ α := by
            rw [mul_assoc, ← Real.rpow_add hk_pos]; congr 2; ring
        _ ≤ (1 / 2 : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) ^ S.card) * (k : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν_fac (by norm_num))
              (by positivity)
        _ = (1 / 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ S.card * (k : ℝ) ^ α := by ring
        _ ≤ ∏ e ∈ S, yFac e b := h2
    have hprod_eq : (∏ e ∈ S, yFac e b) = (p : ℝ)⁻¹ ^ (S.filter fun e ↦ b e.1 = true ∧
      b e.2 = true).card := by
      dsimp only [yFac]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    exact ceil_le_of_half_rpow_le hk2 hp0 hp1 (hprod_eq ▸ h3)
  have htail := powersetCard_bernoulli_tail_le p S t 2 (fun e ↦ {e.1, e.2})
    (fun e he ↦ Finset.card_pair (ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1))
    (fun e₁ h1 e₂ h2 hne ↦ by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hd := iEdges_disjoint hv (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        first | exact hd.1 h | exact hd.2.1 h | exact hd.2.2.1 h | exact hd.2.2.2 h)
    (fun b ↦ if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b then
      (productCoinPMF (fun _ ↦ p) b).toReal else 0)
    (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (fun b hbpos ↦ by
      have hb : (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b := by
        by_contra h
        rw [ite_eq_right_iff.mpr fun hx ↦ False.elim (h hx)] at hbpos
        exact lt_irrefl 0 hbpos
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (himpl b hb)
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨fun e he ↦ (Finset.mem_filter.mp (hTsub he)).1,
        hTcard⟩,
        ?_, by rw [ite_eq_left_iff.mpr fun hx ↦ False.elim (hx hb)]⟩
      intro e he x hx; have h' := (Finset.mem_filter.mp (hTsub he)).2
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h'.1
      · rw [Finset.mem_singleton.mp hx']; exact h'.2)
  exact htail.trans hbound


end Papers.lipics_ccc_2015_264
