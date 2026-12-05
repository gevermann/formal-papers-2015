module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Landsberg and Giorgio Ottaviani,
   "New Lower Bounds for the Border Rank of Matrix Multiplication", toc-v011a011, DOI:
   https://doi.org/10.4086/toc.2015.v011a011. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v011a011.KernelRep
import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic

/-!
# Example 4.1: Multiplicity-free decomposition of $\Lambda^4(M \otimes U) \otimes U$

This module provides the Young diagrams, Weyl-module dimensions, skew-Cauchy decomposition of
$\Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3)$, and 7-summand multiplicity-free Pieri
decomposition of $\Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3) \otimes \mathbb{C}^3$ needed for
Example 4.1 of J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the Border Rank of Matrix
Multiplication* (Theory of Computing, 2015, `doi:10.4086/toc.2015.v011a011`).

## Main results

* `Papers.toc_v011a011.finrank_weyl_ex41`: dimensions of the 7 Weyl modules appearing in
  Example 4.1.
* `Papers.toc_v011a011.example_4_1_ext4_decomp`: the skew-Cauchy decomposition of
  $\Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3)$.
* `Papers.toc_v011a011.example_4_1_dom_decomp`: the multiplicity-free decomposition of
  $\Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3) \otimes \mathbb{C}^3$ into 7 irreducibles.
-/

public section

open scoped TensorProduct BigOperators DirectSum
open TauCeti

namespace Papers.toc_v011a011

section Example41Decomp

/-- Young diagram `(3, 1)` ($\alpha_1$ in Example 4.1). -/
@[expose] def yd31 : YoungDiagram := YoungDiagram.ofRowLens [3, 1] (by decide)

/-- Young diagram `(2, 2)` ($\alpha_2$ in Example 4.1). -/
@[expose] def yd22 : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide)

/-- Young diagram `(2, 1, 1)` ($\alpha_3$ in Example 4.1). -/
@[expose] def yd211 : YoungDiagram := YoungDiagram.ofRowLens [2, 1, 1] (by decide)

/-- Young diagram `(4, 1)` ($\pi + (1)$ in Example 4.1). -/
@[expose] def yd41 : YoungDiagram := YoungDiagram.ofRowLens [4, 1] (by decide)

/-- Young diagram `(3, 2)`. -/
@[expose] def yd32 : YoungDiagram := YoungDiagram.ofRowLens [3, 2] (by decide)

/-- Young diagram `(3, 1, 1)`. -/
@[expose] def yd311 : YoungDiagram := YoungDiagram.ofRowLens [3, 1, 1] (by decide)

/-- Young diagram `(2, 2, 1)`. -/
@[expose] def yd221 : YoungDiagram := YoungDiagram.ofRowLens [2, 2, 1] (by decide)

/-- Row length of `YoungDiagram.ofRowLens w hw` at any index `i : ℕ`. -/
theorem rowLen_ofRowLens_eq {w : List ℕ} {hw : w.SortedGE} (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨i, hi⟩
  · have hnot : (i, 0) ∉ YoungDiagram.ofRowLens w hw := by
      rw [YoungDiagram.mem_ofRowLens]; rintro ⟨h, _⟩; exact hi h
    have h0 : (YoungDiagram.ofRowLens w hw).rowLen i = 0 := by
      by_contra hne
      exact hnot (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
    simp [h0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- Number of rows (`colLen 0`) of `YoungDiagram.ofRowLens w hw` when all entries are positive. -/
private theorem colLen_zero_ofRowLens {w : List ℕ} {hw : w.SortedGE} (hpos : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).colLen 0 = w.length := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens hpos]

/-- Number of cells of `YoungDiagram.ofRowLens w hw` when all entries are positive. -/
private theorem card_ofRowLens {w : List ℕ} {hw : w.SortedGE} (hpos : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).card = w.sum := by
  rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

/-- Explicit cell set of `yd41`. -/
theorem yd41_cells : yd41.cells = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)} := by
  ext ⟨i, j⟩
  simp only [yd41, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, List.length_cons, List.length_nil]
  match i with
  | 0 => simp; omega
  | 1 => simp
  | i + 2 => simp

/-- Explicit cell membership predicate for `yd41 = (4, 1)`. -/
theorem mem_yd41_iff (i j : ℕ) : (i, j) ∈ yd41 ↔ (i = 0 ∧ j < 4) ∨ (i = 1 ∧ j = 0) := by
  rw [← YoungDiagram.mem_cells, yd41_cells]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Number of cells of `yd41 = (4, 1)`. -/
theorem yd41_card : yd41.card = 5 := by
  rw [yd41, card_ofRowLens (by decide)]; rfl

/-- Number of cells of `yd31 = (3, 1)`. -/
theorem yd31_card : yd31.card = 4 := by
  rw [yd31, card_ofRowLens (by decide)]; rfl

/-- First row length of `yd31 = (3, 1)`. -/
theorem yd31_rowLen_zero : yd31.rowLen 0 = 3 := by
  simp [yd31, rowLen_ofRowLens_eq]

/-- Number of rows of `yd31 = (3, 1)`. -/
theorem yd31_colLen_zero : yd31.colLen 0 = 2 := by
  rw [yd31, colLen_zero_ofRowLens (by decide)]; rfl

/-- Number of rows of `yd211 = (2, 1, 1)`. -/
theorem yd211_colLen_zero : yd211.colLen 0 = 3 := by
  rw [yd211, colLen_zero_ofRowLens (by decide)]; rfl

/-- Highest weight of the `GL 3` Weyl module of shape `yd211 = (2, 1, 1)`. -/
theorem weightOfShape_yd211 :
    (weightOfShape 3 yd211).1 = fun i ↦ ((![2, 1, 1] : Fin 3 → ℕ) i : ℤ) := by
  ext i; fin_cases i <;> simp [yd211, weightOfShape_apply, rowLen_ofRowLens_eq]

private theorem yd_ext_rowLen {d₁ d₂ : YoungDiagram} (h : ∀ i, d₁.rowLen i = d₂.rowLen i) :
    d₁ = d₂ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

private theorem rowLen_eq_zero_of_ge_colLen {d : YoungDiagram} {i : ℕ} (hi : d.colLen 0 ≤ i) :
    d.rowLen i = 0 := by
  by_contra hne
  have := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
  omega

private theorem card_eq_sum_three_rows {d : YoungDiagram} (hcol : d.colLen 0 ≤ 3) :
    d.card = d.rowLen 0 + d.rowLen 1 + d.rowLen 2 := by
  rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens]
  have hr : ∀ i, d.colLen 0 ≤ i → d.rowLen i = 0 := fun _ hi ↦ rowLen_eq_zero_of_ge_colLen hi
  match hc : d.colLen 0 with
  | 0 => simp [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega)]
  | 1 => simp [hr 1 (by omega), hr 2 (by omega)]
  | 2 => simp [hr 2 (by omega), List.range_succ]
  | 3 => simp [List.range_succ]; ring
  | k + 4 => omega

private theorem yd211_transpose : yd211.transpose = yd31 := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk, yd211, yd31,
    YoungDiagram.mem_ofRowLens, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨hj, hi⟩
    match j with
    | 0 =>
      have hi' : i < 2 := by simpa using hi
      exact ⟨by omega, by match i with | 0 | 1 => simp | i + 2 => omega⟩
    | 1 =>
      have hi' : i = 0 := by simpa using hi
      subst hi'; exact ⟨by omega, by simp⟩
    | 2 =>
      have hi' : i = 0 := by simpa using hi
      subst hi'; exact ⟨by omega, by simp⟩
    | j + 3 => omega
  · rintro ⟨hi, hj⟩
    match i with
    | 0 =>
      have hj' : j < 3 := by simpa using hj
      exact ⟨by omega, by match j with | 0 | 1 | 2 => simp | j + 3 => omega⟩
    | 1 =>
      have hj' : j = 0 := by simpa using hj
      subst hj'; exact ⟨by omega, by simp⟩
    | i + 2 => omega

private theorem yd31_transpose : yd31.transpose = yd211 := by
  rw [← yd211_transpose, YoungDiagram.transpose_transpose]

private theorem yd22_transpose : yd22.transpose = yd22 := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk, yd22,
    YoungDiagram.mem_ofRowLens, List.length_cons, List.length_nil]
  constructor <;> (rintro ⟨h1, h2⟩; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp
    | 0, j + 2 | 1, j + 2 | i + 2, 0 | i + 2, 1 | i + 2, j + 2 => simp at h1 h2)

/-- Dimensions of the relevant $\mathrm{GL}_3(\mathbb{C})$ Weyl modules in Example 4.1,
verified via `TauCeti.finrank_weylModuleOfShape_eq_weylDimension`. -/
theorem finrank_weyl_ex41 :
    Module.finrank ℂ (weylModuleOfShape ℂ 3 yd211).toSubmodule = 3 ∧
    Module.finrank ℂ (weylModuleOfShape ℂ 3 yd22).toSubmodule = 6 ∧
    Module.finrank ℂ (weylModuleOfShape ℂ 3 yd31).toSubmodule = 15 ∧
    Module.finrank ℂ (weylModuleOfShape ℂ 3 yd41).toSubmodule = 24 ∧
    Module.finrank ℂ (weylModuleOfShape ℂ 3 yd32).toSubmodule = 15 ∧
    Module.finrank ℂ (weylModuleOfShape ℂ 3 yd311).toSubmodule = 6 ∧
    Module.finrank ℂ (weylModuleOfShape ℂ 3 yd221).toSubmodule = 3 := by
  have eval_dim (d : YoungDiagram) (hcol : d.colLen 0 ≤ 3) (r0 r1 r2 k : ℕ)
      (h0 : d.rowLen 0 = r0) (h1 : d.rowLen 1 = r1) (h2 : d.rowLen 2 = r2)
      (hk : (2 : ℤ) * k = ((r0 : ℤ) - r1 + 1) * ((r0 : ℤ) - r2 + 2) * ((r1 : ℤ) - r2 + 1)) :
      Module.finrank ℂ (weylModuleOfShape ℂ 3 d).toSubmodule = k := by
    rw [TauCeti.finrank_weylModuleOfShape_eq_weylDimension ℂ 3 hcol]
    have hmul := TauCeti.weylDimension_mul_superFactorial (weightOfShape 3 d)
    rw [TauCeti.weylDimensionNumerator_eq_prod_prod] at hmul
    have hsf : ((3 - 1).superFactorial : ℤ) = 2 := by decide
    have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    rw [hsf, Fin.prod_univ_three, hI0, hI1, hI2, Finset.prod_pair (by decide),
      Finset.prod_singleton, Finset.prod_empty, mul_one] at hmul
    simp only [weightOfShape_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2] at hmul
    have hmul' : (weylDimension (weightOfShape 3 d) : ℤ) * 2 = (2 : ℤ) * k := by
      rw [hmul, hk]; ring
    omega
  refine ⟨
    eval_dim yd211 (by rw [yd211, colLen_zero_ofRowLens (by decide)]; decide) 2 1 1 3
      (by simp [yd211, rowLen_ofRowLens_eq]) (by simp [yd211, rowLen_ofRowLens_eq])
      (by simp [yd211, rowLen_ofRowLens_eq]) (by decide),
    eval_dim yd22 (by rw [yd22, colLen_zero_ofRowLens (by decide)]; decide) 2 2 0 6
      (by simp [yd22, rowLen_ofRowLens_eq]) (by simp [yd22, rowLen_ofRowLens_eq])
      (by simp [yd22, rowLen_ofRowLens_eq]) (by decide),
    eval_dim yd31 (by rw [yd31, colLen_zero_ofRowLens (by decide)]; decide) 3 1 0 15
      (by simp [yd31, rowLen_ofRowLens_eq]) (by simp [yd31, rowLen_ofRowLens_eq])
      (by simp [yd31, rowLen_ofRowLens_eq]) (by decide),
    eval_dim yd41 (by rw [yd41, colLen_zero_ofRowLens (by decide)]; decide) 4 1 0 24
      (by simp [yd41, rowLen_ofRowLens_eq]) (by simp [yd41, rowLen_ofRowLens_eq])
      (by simp [yd41, rowLen_ofRowLens_eq]) (by decide),
    eval_dim yd32 (by rw [yd32, colLen_zero_ofRowLens (by decide)]; decide) 3 2 0 15
      (by simp [yd32, rowLen_ofRowLens_eq]) (by simp [yd32, rowLen_ofRowLens_eq])
      (by simp [yd32, rowLen_ofRowLens_eq]) (by decide),
    eval_dim yd311 (by rw [yd311, colLen_zero_ofRowLens (by decide)]; decide) 3 1 1 6
      (by simp [yd311, rowLen_ofRowLens_eq]) (by simp [yd311, rowLen_ofRowLens_eq])
      (by simp [yd311, rowLen_ofRowLens_eq]) (by decide),
    eval_dim yd221 (by rw [yd221, colLen_zero_ofRowLens (by decide)]; decide) 2 2 1 3
      (by simp [yd221, rowLen_ofRowLens_eq]) (by simp [yd221, rowLen_ofRowLens_eq])
      (by simp [yd221, rowLen_ofRowLens_eq]) (by decide)⟩

/-- Helper: every partition of `4` fitting inside the `3 × 3` box (`rowLen 0 ≤ 3 ∧ colLen 0 ≤ 3`)
has Young diagram `yd31`, `yd22`, or `yd211`. -/
private theorem mem_ex41_box4_iff (π : Nat.Partition 4) :
    ((YoungDiagram.ofPartition π).rowLen 0 ≤ 3 ∧ (YoungDiagram.ofPartition π).colLen 0 ≤ 3) ↔
      YoungDiagram.ofPartition π = yd31 ∨
      YoungDiagram.ofPartition π = yd22 ∨
      YoungDiagram.ofPartition π = yd211 := by
  constructor
  · rintro ⟨hrow, hcol⟩
    set d := YoungDiagram.ofPartition π
    have hcard : d.card = 4 := YoungDiagram.card_ofPartition π
    have hr1 : d.rowLen 1 ≤ d.rowLen 0 := d.rowLen_anti 0 1 (by omega)
    have hr2 : d.rowLen 2 ≤ d.rowLen 1 := d.rowLen_anti 1 2 (by omega)
    have hsum : d.rowLen 0 + d.rowLen 1 + d.rowLen 2 = 4 := by
      rw [← card_eq_sum_three_rows hcol, hcard]
    have check_eq : ∀ (r0 r1 r2 : ℕ) (t : YoungDiagram),
        d.rowLen 0 = r0 → d.rowLen 1 = r1 → d.rowLen 2 = r2 →
        t.rowLen 0 = r0 → t.rowLen 1 = r1 → t.rowLen 2 = r2 →
        (∀ i ≥ 3, t.rowLen i = 0) → d = t := by
      intro r0 r1 r2 t h0 h1 h2 t0 t1 t2 t3
      refine yd_ext_rowLen fun i ↦ ?_
      match i with
      | 0 => rw [h0, t0]
      | 1 => rw [h1, t1]
      | 2 => rw [h2, t2]
      | i + 3 => rw [rowLen_eq_zero_of_ge_colLen (by omega), t3 (i + 3) (by omega)]
    have hcases : (d.rowLen 0 = 3 ∧ d.rowLen 1 = 1 ∧ d.rowLen 2 = 0) ∨
        (d.rowLen 0 = 2 ∧ d.rowLen 1 = 2 ∧ d.rowLen 2 = 0) ∨
        (d.rowLen 0 = 2 ∧ d.rowLen 1 = 1 ∧ d.rowLen 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; exact check_eq 3 1 0 yd31 h0 h1 h2
        (by simp [yd31, rowLen_ofRowLens_eq]) (by simp [yd31, rowLen_ofRowLens_eq])
        (by simp [yd31, rowLen_ofRowLens_eq]) fun i hi ↦ by
          rw [yd31, rowLen_ofRowLens_eq]; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : [3, 1].length ≤ i)]
    · right; left; exact check_eq 2 2 0 yd22 h0 h1 h2
        (by simp [yd22, rowLen_ofRowLens_eq]) (by simp [yd22, rowLen_ofRowLens_eq])
        (by simp [yd22, rowLen_ofRowLens_eq]) fun i hi ↦ by
          rw [yd22, rowLen_ofRowLens_eq]; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : [2, 2].length ≤ i)]
    · right; right; exact check_eq 2 1 1 yd211 h0 h1 h2
        (by simp [yd211, rowLen_ofRowLens_eq]) (by simp [yd211, rowLen_ofRowLens_eq])
        (by simp [yd211, rowLen_ofRowLens_eq]) fun i hi ↦ by
          rw [yd211, rowLen_ofRowLens_eq]; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : [2, 1, 1].length ≤ i)]
  · rintro (h | h | h) <;> rw [h]
    · exact ⟨by simp [yd31, rowLen_ofRowLens_eq],
        by rw [yd31, colLen_zero_ofRowLens (by decide)]; decide⟩
    · exact ⟨by simp [yd22, rowLen_ofRowLens_eq],
        by rw [yd22, colLen_zero_ofRowLens (by decide)]; decide⟩
    · exact ⟨by simp [yd211, rowLen_ofRowLens_eq],
        by rw [yd211, colLen_zero_ofRowLens (by decide)]; decide⟩

private theorem char_ext4_ex41 (s t : Fin 3 → ℂˣ) :
    ((extTprod (stdRep ℂ 3) (stdRep ℂ 3)).exteriorPower 4).character (diagGL s, diagGL t) =
      MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd211) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd31) +
      MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd22) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd22) +
      MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd31) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd211) := by
  classical
  have heq_diag : ∀ (u : Fin 3 → ℂˣ) (ν : Nat.Partition 4),
      MvPolynomial.eval (fun i ↦ (u i : ℂ)) (TauCeti.schurPoly (Fin 3) ℂ ν) =
        MvPolynomial.eval (fun i ↦ (u i : ℂ))
          (TauCeti.diagramSchurPoly 3 ℂ (YoungDiagram.ofPartition ν)) := fun u ν ↦ by
    rw [← char_weylRepOfShape_ofPartition_diagonal,
      char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  rw [char_extPower_extTprod_diagonal]
  have hcauchy := dual_cauchy_schurPoly (R := ℂ) (fun i : Fin 3 ↦ (s i : ℂ))
    (fun j : Fin 3 ↦ (t j : ℂ)) 4
  simp only [MvPolynomial.aeval_eq_eval] at hcauchy
  rw [← hcauchy]
  have hvanish_out : ∀ π : Nat.Partition 4,
      ¬ ((YoungDiagram.ofPartition π).rowLen 0 ≤ 3 ∧ (YoungDiagram.ofPartition π).colLen 0 ≤ 3) →
      MvPolynomial.eval (fun i : Fin 3 ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin 3) ℂ π) *
        MvPolynomial.eval (fun j : Fin 3 ↦ (t j : ℂ))
          (TauCeti.schurPoly (Fin 3) ℂ π.conjugate) = 0 := by
    intro π hnot
    have hor : 3 < (YoungDiagram.ofPartition π).rowLen 0 ∨
        3 < (YoungDiagram.ofPartition π).colLen 0 := by omega
    rcases hor with hrow | hcol
    · have hcol' : 3 < (YoungDiagram.ofPartition π.conjugate).colLen 0 := by
        rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]; exact hrow
      rw [heq_diag t, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hcol', map_zero, mul_zero]
    · rw [heq_diag s, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hcol, map_zero, zero_mul]
  let box : Finset (Nat.Partition 4) := Finset.univ.filter fun π ↦
    (YoungDiagram.ofPartition π).rowLen 0 ≤ 3 ∧ (YoungDiagram.ofPartition π).colLen 0 ≤ 3
  rw [← Finset.sum_subset (Finset.subset_univ box) fun π _ hπ ↦
    hvanish_out π (fun h ↦ hπ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
  let p211 : Nat.Partition 4 := yd211.toPartition (by rw [yd211, card_ofRowLens (by decide)]; rfl)
  let p22 : Nat.Partition 4 := yd22.toPartition (by rw [yd22, card_ofRowLens (by decide)]; rfl)
  let p31 : Nat.Partition 4 := yd31.toPartition (by rw [yd31, card_ofRowLens (by decide)]; rfl)
  have hbox_eq : box = {p211, p22, p31} := by
    ext π
    simp only [box, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mem_ex41_box4_iff]
    constructor
    · rintro (h | h | h)
      · right; right; exact YoungDiagram.ofPartition_injective (by simp [h, p31])
      · right; left; exact YoungDiagram.ofPartition_injective (by simp [h, p22])
      · left; exact YoungDiagram.ofPartition_injective (by simp [h, p211])
    · rintro (rfl | rfl | rfl)
      · right; right; simp [p211]
      · right; left; simp [p22]
      · left; simp [p31]
  have hp_ne1 : p211 ≠ p22 := fun h ↦ by
    have h' := congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLen 1) h
    simp [p211, p22, yd211, yd22, rowLen_ofRowLens_eq] at h'
  have hp_ne2 : p211 ≠ p31 := fun h ↦ by
    have h' := congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLen 0) h
    simp [p211, p31, yd211, yd31, rowLen_ofRowLens_eq] at h'
  have hp_ne3 : p22 ≠ p31 := fun h ↦ by
    have h' := congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLen 0) h
    simp [p22, p31, yd22, yd31, rowLen_ofRowLens_eq] at h'
  have hc211 : YoungDiagram.ofPartition p211.conjugate = yd31 := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_toPartition, yd211_transpose]
  have hc22 : YoungDiagram.ofPartition p22.conjugate = yd22 := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_toPartition, yd22_transpose]
  have hc31 : YoungDiagram.ofPartition p31.conjugate = yd211 := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_toPartition, yd31_transpose]
  rw [hbox_eq, Finset.sum_insert (by simp [hp_ne1, hp_ne2]),
    Finset.sum_insert (by simp [hp_ne3]), Finset.sum_singleton,
    heq_diag s p211, heq_diag t p211.conjugate, heq_diag s p22, heq_diag t p22.conjugate,
    heq_diag s p31, heq_diag t p31.conjugate, hc211, hc22, hc31]
  simp only [p211, p22, p31, YoungDiagram.ofPartition_toPartition]
  ring

/-- **Example 4.1 (skew-Cauchy decomposition of $\Lambda^4(M \otimes U)$ for $m = n = 3$)**:
$$
  \Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3) \cong
    (S_{2,1,1} \mathbb{C}^3 \otimes S_{3,1} \mathbb{C}^3) \oplus
    (S_{2,2} \mathbb{C}^3 \otimes S_{2,2} \mathbb{C}^3) \oplus
    (S_{3,1} \mathbb{C}^3 \otimes S_{2,1,1} \mathbb{C}^3).
$$ -/
theorem example_4_1_ext4_decomp :
    let summand : Fin 3 → YoungDiagram × YoungDiagram :=
      ![(yd211, yd31), (yd22, yd22), (yd31, yd211)]
    Nonempty (((extTprod (stdRep ℂ 3) (stdRep ℂ 3)).exteriorPower 4).Equiv
      (Representation.directSum fun k : Fin 3 ↦
        extTprod (weylRepOfShape ℂ 3 (summand k).1) (weylRepOfShape ℂ 3 (summand k).2))) := by
  classical
  dsimp only
  let summand : Fin 3 → YoungDiagram × YoungDiagram :=
    ![(yd211, yd31), (yd22, yd22), (yd31, yd211)]
  have hL : IsBiRationalRep ((extTprod (stdRep ℂ 3) (stdRep ℂ 3)).exteriorPower 4) :=
    (IsBiRationalRep.extTprod_isBiRational
      (isPolynomialRep_stdRep (n := 3)).isRationalRep
      (isPolynomialRep_stdRep (n := 3)).isRationalRep).exteriorPower 4
  have hR : IsBiRationalRep (Representation.directSum fun k : Fin 3 ↦
      extTprod (weylRepOfShape ℂ 3 (summand k).1) (weylRepOfShape ℂ 3 (summand k).2)) :=
    IsBiRationalRep.directSum fun k ↦
      IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_weylRepOfShape 3 _).isRationalRep
        (isPolynomialRep_weylRepOfShape 3 _).isRationalRep
  refine IsBiRationalRep.nonempty_equiv_of_forall_trace_diagGL_eq hL hR fun s t ↦ ?_
  rw [IsBiRationalRep.trace_directSum, Fin.sum_univ_three]
  change ((extTprod (stdRep ℂ 3) (stdRep ℂ 3)).exteriorPower 4).character (diagGL s, diagGL t) =
    (extTprod (weylRepOfShape ℂ 3 yd211) (weylRepOfShape ℂ 3 yd31)).character (diagGL s, diagGL t) +
    (extTprod (weylRepOfShape ℂ 3 yd22) (weylRepOfShape ℂ 3 yd22)).character (diagGL s, diagGL t) +
    (extTprod (weylRepOfShape ℂ 3 yd31) (weylRepOfShape ℂ 3 yd211)).character (diagGL s, diagGL t)
  rw [char_ext4_ex41]
  simp only [char_extTprod, char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

/-- The 7 irreducible summand shapes `(ν_k, μ_k)` of $\Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3)
\otimes \mathbb{C}^3$ in Example 4.1. -/
@[expose] def ex41Shape : Fin 7 → YoungDiagram × YoungDiagram :=
  ![(yd211, yd41), (yd211, yd32), (yd211, yd311),
    (yd22, yd32), (yd22, yd221),
    (yd31, yd311), (yd31, yd221)]

/-- The 7 irreducible $\mathrm{GL}_3(\mathbb{C}) \times \mathrm{GL}_3(\mathbb{C})$-representations
in the multiplicity-free decomposition of $\Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3) \otimes
\mathbb{C}^3$. -/
@[expose] noncomputable def ex41Summand (k : Fin 7) :
    Representation ℂ (GL (Fin 3) ℂ × GL (Fin 3) ℂ)
      ((weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule ⊗[ℂ]
       (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule) :=
  extTprod (weylRepOfShape ℂ 3 (ex41Shape k).1) (weylRepOfShape ℂ 3 (ex41Shape k).2)

/-- Action of `ex41Summand k` on a pure tensor. -/
theorem ex41Summand_apply_tmul (k : Fin 7) (g₁ g₂ : GL (Fin 3) ℂ)
    (v₁ : (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule)
    (v₂ : (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule) :
    ex41Summand k (g₁, g₂) (v₁ ⊗ₜ[ℂ] v₂) =
      weylRepOfShape ℂ 3 (ex41Shape k).1 g₁ v₁ ⊗ₜ[ℂ]
        weylRepOfShape ℂ 3 (ex41Shape k).2 g₂ v₂ :=
  extTprod_apply_tmul ..

/-- The first summand `ex41Shape 0 = ((2,1,1), (4,1))` has second-factor first row length `4`. -/
theorem ex41Shape_zero_snd_rowLen_zero : (ex41Shape 0).2.rowLen 0 = 4 := by
  simp [ex41Shape, yd41, rowLen_ofRowLens_eq]

/-- Highest weight of the first factor of `ex41Shape k`. -/
theorem weightOfShape_ex41Shape_fst (k : Fin 7) :
    (weightOfShape 3 (ex41Shape k).1).1 =
      fun i ↦ ((![![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 2, 0],
        ![2, 2, 0], ![3, 1, 0], ![3, 1, 0]] : Fin 7 → Fin 3 → ℕ) k i : ℤ) := by
  ext i; fin_cases k <;> fin_cases i <;>
    simp [ex41Shape, yd211, yd22, yd31, weightOfShape_apply, rowLen_ofRowLens_eq]

/-- Highest weight of the second factor of `ex41Shape k`. -/
theorem weightOfShape_ex41Shape_snd (k : Fin 7) :
    (weightOfShape 3 (ex41Shape k).2).1 =
      fun j ↦ ((![![4, 1, 0], ![3, 2, 0], ![3, 1, 1], ![3, 2, 0],
        ![2, 2, 1], ![3, 1, 1], ![2, 2, 1]] : Fin 7 → Fin 3 → ℕ) k j : ℤ) := by
  ext j; fin_cases k <;> fin_cases j <;>
    simp [ex41Shape, yd41, yd32, yd311, yd221, weightOfShape_apply, rowLen_ofRowLens_eq]

/-- Every shape in `ex41Shape` has at most `3` rows. -/
theorem ex41Shape_colLen_le (k : Fin 7) :
    (ex41Shape k).1.colLen 0 ≤ 3 ∧ (ex41Shape k).2.colLen 0 ≤ 3 := by
  fin_cases k <;>
    exact ⟨by simp [ex41Shape, yd211, yd22, yd31, colLen_zero_ofRowLens],
      by simp [ex41Shape, yd41, yd32, yd311, yd221, colLen_zero_ofRowLens]⟩

/-- Every summand of `ex41Summand` is irreducible. -/
theorem ex41Summand_isIrreducible (k : Fin 7) : (ex41Summand k).IsIrreducible :=
  isIrreducible_extTprod
    ((isIrreducible_weylRepOfShape_iff _).mpr (ex41Shape_colLen_le k).1)
    ((isIrreducible_weylRepOfShape_iff _).mpr (ex41Shape_colLen_le k).2)

/-- Distinct summands of `ex41Summand` are non-isomorphic. -/
theorem ex41Summand_not_equiv {i j : Fin 7} (hij : i ≠ j) :
    IsEmpty ((ex41Summand i).Equiv (ex41Summand j)) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨h1, h2⟩ := eq_of_equiv_extTprod_weylRepOfShape
    (ex41Shape_colLen_le i).1 (ex41Shape_colLen_le i).2
    (ex41Shape_colLen_le j).1 (ex41Shape_colLen_le j).2 e
  have hkey : ∀ k : Fin 7, ((ex41Shape k).1.rowLen 0, (ex41Shape k).1.rowLen 1,
      (ex41Shape k).2.rowLen 0, (ex41Shape k).2.rowLen 1) =
      (![(2, 1, 4, 1), (2, 1, 3, 2), (2, 1, 3, 1), (2, 2, 3, 2),
        (2, 2, 2, 2), (3, 1, 3, 1), (3, 1, 2, 2)] : Fin 7 → ℕ × ℕ × ℕ × ℕ) k := by
    intro k; fin_cases k <;>
      simp [ex41Shape, yd211, yd22, yd31, yd41, yd32, yd311, yd221, rowLen_ofRowLens_eq]
  have hpair := congrArg (fun p : YoungDiagram × YoungDiagram ↦
    (p.1.rowLen 0, p.1.rowLen 1, p.2.rowLen 0, p.2.rowLen 1)) (Prod.ext h1 h2)
  rw [hkey i, hkey j] at hpair
  fin_cases i <;> fin_cases j <;> simp_all

/-- Multiplicity-free decomposition of $\Lambda^4(\mathbb{C}^3 \otimes \mathbb{C}^3) \otimes
\mathbb{C}^3$ into the 7 irreducibles `ex41Summand 0 .. 6`. -/
theorem example_4_1_dom_decomp :
    Nonempty ((domRep 3 3 4).Equiv (Representation.directSum ex41Summand)) := by
  classical
  let yd5 : YoungDiagram := YoungDiagram.ofRowLens [5] (by decide)
  have hbox5 : ∀ (ν : YoungDiagram) (ts : Finset YoungDiagram),
      ν.card = 4 →
      (∀ d ∈ ts, d.card = 5 ∧ d.colLen 0 ≤ 3 ∧ d.InterlacedBy ν) →
      (∀ μ : Nat.Partition 5, (YoungDiagram.ofPartition μ).colLen 0 ≤ 3 →
        (YoungDiagram.ofPartition μ).InterlacedBy ν → YoungDiagram.ofPartition μ ∈ ts) →
      MvPolynomial.hsymm (Fin 3) ℂ 1 * TauCeti.diagramSchurPoly 3 ℂ ν =
        ∑ d ∈ ts, TauCeti.diagramSchurPoly 3 ℂ d := by
    intro ν ts hνcard hts_prop hts_cov
    have h0 := TauCeti.hsymm_mul_diagramSchurPoly (R := ℂ) (N := 3) ν 1
    rw [hνcard] at h0
    rw [h0]
    let filt := Finset.univ.filter fun μ : Nat.Partition 5 ↦
      (YoungDiagram.ofPartition μ).InterlacedBy ν ∧ (YoungDiagram.ofPartition μ).colLen 0 ≤ 3
    have hdrop : (∑ μ : Nat.Partition 5 with (YoungDiagram.ofPartition μ).InterlacedBy ν,
        TauCeti.diagramSchurPoly 3 ℂ (YoungDiagram.ofPartition μ)) =
        ∑ μ ∈ filt, TauCeti.diagramSchurPoly 3 ℂ (YoungDiagram.ofPartition μ) := by
      refine (Finset.sum_subset (fun μ hμ ↦ ?_) (fun μ hμ hnot ↦ ?_)).symm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hμ).2.1⟩
      · have hgt : 3 < (YoungDiagram.ofPartition μ).colLen 0 := by
          have hint := (Finset.mem_filter.mp hμ).2
          by_contra hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint, Nat.le_of_not_lt hle⟩)
        exact TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hgt
    rw [hdrop]
    refine Finset.sum_bij (fun μ _ ↦ YoungDiagram.ofPartition μ)
      (fun μ hμ ↦ hts_cov μ (Finset.mem_filter.mp hμ).2.2 (Finset.mem_filter.mp hμ).2.1)
      (fun _ _ _ _ h ↦ YoungDiagram.ofPartition_injective h)
      (fun d hd ↦ ⟨d.toPartition (hts_prop d hd).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [YoungDiagram.ofPartition_toPartition]
          exact ⟨(hts_prop d hd).2.2, (hts_prop d hd).2.1⟩⟩,
        YoungDiagram.ofPartition_toPartition _⟩)
      (fun _ _ ↦ rfl)
  have h5_enum : ∀ μ : Nat.Partition 5, (YoungDiagram.ofPartition μ).colLen 0 ≤ 3 →
      YoungDiagram.ofPartition μ ∈ ({yd5, yd41, yd32, yd311, yd221} : Finset YoungDiagram) := by
    intro μ hcol
    set d := YoungDiagram.ofPartition μ
    have hsum : d.rowLen 0 + d.rowLen 1 + d.rowLen 2 = 5 := by
      rw [← card_eq_sum_three_rows hcol, YoungDiagram.card_ofPartition]
    have hr1 : d.rowLen 1 ≤ d.rowLen 0 := d.rowLen_anti 0 1 (by omega)
    have hr2 : d.rowLen 2 ≤ d.rowLen 1 := d.rowLen_anti 1 2 (by omega)
    have check_eq : ∀ (r0 r1 r2 : ℕ) (t : YoungDiagram),
        d.rowLen 0 = r0 → d.rowLen 1 = r1 → d.rowLen 2 = r2 →
        t.rowLen 0 = r0 → t.rowLen 1 = r1 → t.rowLen 2 = r2 →
        (∀ i ≥ 3, t.rowLen i = 0) → d = t := by
      intro r0 r1 r2 t h0 h1 h2 t0 t1 t2 t3
      refine yd_ext_rowLen fun i ↦ ?_
      match i with
      | 0 => rw [h0, t0]
      | 1 => rw [h1, t1]
      | 2 => rw [h2, t2]
      | i + 3 => rw [rowLen_eq_zero_of_ge_colLen (by omega), t3 (i + 3) (by omega)]
    have hcases : (d.rowLen 0 = 5 ∧ d.rowLen 1 = 0 ∧ d.rowLen 2 = 0) ∨
        (d.rowLen 0 = 4 ∧ d.rowLen 1 = 1 ∧ d.rowLen 2 = 0) ∨
        (d.rowLen 0 = 3 ∧ d.rowLen 1 = 2 ∧ d.rowLen 2 = 0) ∨
        (d.rowLen 0 = 3 ∧ d.rowLen 1 = 1 ∧ d.rowLen 2 = 1) ∨
        (d.rowLen 0 = 2 ∧ d.rowLen 1 = 2 ∧ d.rowLen 2 = 1) := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; exact check_eq 5 0 0 yd5 h0 h1 h2
        (by simp [yd5, rowLen_ofRowLens_eq]) (by simp [yd5, rowLen_ofRowLens_eq])
        (by simp [yd5, rowLen_ofRowLens_eq]) fun i hi ↦ by
          simp only [yd5, rowLen_ofRowLens_eq, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by simp; omega : [5].length ≤ i)]; rfl
    · right; left; exact check_eq 4 1 0 yd41 h0 h1 h2
        (by simp [yd41, rowLen_ofRowLens_eq]) (by simp [yd41, rowLen_ofRowLens_eq])
        (by simp [yd41, rowLen_ofRowLens_eq]) fun i hi ↦ by
          rw [yd41, rowLen_ofRowLens_eq]; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : [4, 1].length ≤ i)]
    · right; right; left; exact check_eq 3 2 0 yd32 h0 h1 h2
        (by simp [yd32, rowLen_ofRowLens_eq]) (by simp [yd32, rowLen_ofRowLens_eq])
        (by simp [yd32, rowLen_ofRowLens_eq]) fun i hi ↦ by
          rw [yd32, rowLen_ofRowLens_eq]; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : [3, 2].length ≤ i)]
    · right; right; right; left; exact check_eq 3 1 1 yd311 h0 h1 h2
        (by simp [yd311, rowLen_ofRowLens_eq]) (by simp [yd311, rowLen_ofRowLens_eq])
        (by simp [yd311, rowLen_ofRowLens_eq]) fun i hi ↦ by
          rw [yd311, rowLen_ofRowLens_eq]; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : [3, 1, 1].length ≤ i)]
    · right; right; right; right; exact check_eq 2 2 1 yd221 h0 h1 h2
        (by simp [yd221, rowLen_ofRowLens_eq]) (by simp [yd221, rowLen_ofRowLens_eq])
        (by simp [yd221, rowLen_ofRowLens_eq]) fun i hi ↦ by
          rw [yd221, rowLen_ofRowLens_eq]; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : [2, 2, 1].length ≤ i)]
  have hne_row : ∀ {d₁ d₂ : YoungDiagram} (i : ℕ), d₁.rowLen i ≠ d₂.rowLen i → d₁ ≠ d₂ :=
    fun i h heq ↦ h (congrArg (fun d ↦ d.rowLen i) heq)
  have hne_41_32 : yd41 ≠ yd32 := hne_row 0 (by simp [yd41, yd32, rowLen_ofRowLens_eq])
  have hne_41_311 : yd41 ≠ yd311 := hne_row 0 (by simp [yd41, yd311, rowLen_ofRowLens_eq])
  have hne_32_311 : yd32 ≠ yd311 := hne_row 1 (by simp [yd32, yd311, rowLen_ofRowLens_eq])
  have hne_32_221 : yd32 ≠ yd221 := hne_row 0 (by simp [yd32, yd221, rowLen_ofRowLens_eq])
  have hne_311_221 : yd311 ≠ yd221 := hne_row 0 (by simp [yd311, yd221, rowLen_ofRowLens_eq])
  have hpieri_31 : MvPolynomial.hsymm (Fin 3) ℂ 1 * TauCeti.diagramSchurPoly 3 ℂ yd31 =
      TauCeti.diagramSchurPoly 3 ℂ yd41 + TauCeti.diagramSchurPoly 3 ℂ yd32 +
        TauCeti.diagramSchurPoly 3 ℂ yd311 := by
    have h := hbox5 yd31 {yd41, yd32, yd311} (by rw [yd31, card_ofRowLens (by decide)]; rfl)
      (by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;>
          refine ⟨by simp [yd41, yd32, yd311, card_ofRowLens],
            by simp [yd41, yd32, yd311, colLen_zero_ofRowLens],
            YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_⟩ <;>
          (match i with
          | 0 | 1 | 2 => simp [yd31, yd41, yd32, yd311, rowLen_ofRowLens_eq]
          | i + 3 =>
            simp only [yd31, yd41, yd32, yd311, rowLen_ofRowLens_eq, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by simp), List.getElem?_eq_none (by simp)]
            simp))
      (fun μ hcol hint ↦ by
        have hm := h5_enum μ hcol
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h | h
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 1).2; simp [yd5, yd31, rowLen_ofRowLens_eq] at this
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 0).2; simp [yd31, yd221, rowLen_ofRowLens_eq] at this)
    rw [h, Finset.sum_insert (by simp [hne_41_32, hne_41_311]),
      Finset.sum_insert (by simp [hne_32_311]), Finset.sum_singleton]
    ring
  have hpieri_22 : MvPolynomial.hsymm (Fin 3) ℂ 1 * TauCeti.diagramSchurPoly 3 ℂ yd22 =
      TauCeti.diagramSchurPoly 3 ℂ yd32 + TauCeti.diagramSchurPoly 3 ℂ yd221 := by
    have h := hbox5 yd22 {yd32, yd221} (by rw [yd22, card_ofRowLens (by decide)]; rfl)
      (by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;>
          refine ⟨by simp [yd32, yd221, card_ofRowLens],
            by simp [yd32, yd221, colLen_zero_ofRowLens],
            YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_⟩ <;>
          (match i with
          | 0 | 1 | 2 => simp [yd22, yd32, yd221, rowLen_ofRowLens_eq]
          | i + 3 =>
            simp only [yd22, yd32, yd221, rowLen_ofRowLens_eq, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by simp), List.getElem?_eq_none (by simp)]
            simp))
      (fun μ hcol hint ↦ by
        have hm := h5_enum μ hcol
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h | h
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 1).2; simp [yd5, yd22, rowLen_ofRowLens_eq] at this
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 1).2; simp [yd22, yd41, rowLen_ofRowLens_eq] at this
        · exact Or.inl h
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 1).2; simp [yd22, yd311, rowLen_ofRowLens_eq] at this
        · exact Or.inr h)
    rw [h, Finset.sum_insert (by simp [hne_32_221]), Finset.sum_singleton]
  have hpieri_211 : MvPolynomial.hsymm (Fin 3) ℂ 1 * TauCeti.diagramSchurPoly 3 ℂ yd211 =
      TauCeti.diagramSchurPoly 3 ℂ yd311 + TauCeti.diagramSchurPoly 3 ℂ yd221 := by
    have h := hbox5 yd211 {yd311, yd221} (by rw [yd211, card_ofRowLens (by decide)]; rfl)
      (by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;>
          refine ⟨by simp [yd311, yd221, card_ofRowLens],
            by simp [yd311, yd221, colLen_zero_ofRowLens],
            YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_⟩ <;>
          (match i with
          | 0 | 1 | 2 => simp [yd211, yd311, yd221, rowLen_ofRowLens_eq]
          | i + 3 =>
            simp only [yd211, yd311, yd221, rowLen_ofRowLens_eq, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by simp), List.getElem?_eq_none (by simp)]
            simp))
      (fun μ hcol hint ↦ by
        have hm := h5_enum μ hcol
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h | h
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 2).2; simp [yd5, yd211, rowLen_ofRowLens_eq] at this
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 2).2; simp [yd211, yd41, rowLen_ofRowLens_eq] at this
        · exfalso; rw [h, YoungDiagram.interlacedBy_iff] at hint
          have := (hint 2).2; simp [yd211, yd32, rowLen_ofRowLens_eq] at this
        · exact Or.inl h
        · exact Or.inr h)
    rw [h, Finset.sum_insert (by simp [hne_311_221]), Finset.sum_singleton]
  have hR : IsBiRationalRep (Representation.directSum ex41Summand) :=
    IsBiRationalRep.directSum (τ := ex41Summand) fun k ↦
      IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_weylRepOfShape 3 _).isRationalRep
        (isPolynomialRep_weylRepOfShape 3 _).isRationalRep
  refine IsBiRationalRep.nonempty_equiv_of_forall_trace_diagGL_eq
    (isBiRationalRep_domRep 3 3 4) hR fun s t ↦ ?_
  rw [IsBiRationalRep.trace_directSum]
  change (domRep 3 3 4).character (diagGL s, diagGL t) =
    ∑ k : Fin 7, (ex41Summand k).character (diagGL s, diagGL t)
  have htr : (stdRep ℂ 3).character (diagGL t) =
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (MvPolynomial.hsymm (Fin 3) ℂ 1) := by
    rw [char_stdRep, eval_hsymm_one]
    simp only [Matrix.trace, Matrix.diag_apply, diagGL_coe, Matrix.diagonal_apply_eq]
  rw [char_domRep, char_ext4_ex41, htr, Fin.sum_univ_seven]
  simp only [ex41Summand, char_extTprod, char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  simp only [ex41Shape, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e31 := congrArg (MvPolynomial.eval fun j ↦ (t j : ℂ)) hpieri_31
  have e22 := congrArg (MvPolynomial.eval fun j ↦ (t j : ℂ)) hpieri_22
  have e211 := congrArg (MvPolynomial.eval fun j ↦ (t j : ℂ)) hpieri_211
  simp only [map_mul, map_add] at e31 e22 e211
  linear_combination
    MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd211) * e31 +
    MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd22) * e22 +
    MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.diagramSchurPoly 3 ℂ yd31) * e211

end Example41Decomp

end Papers.toc_v011a011
