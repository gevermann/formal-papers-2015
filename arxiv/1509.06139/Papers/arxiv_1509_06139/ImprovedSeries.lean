module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Gittenberger, Zbigniew
   Gołębiewski, "On the number of lambda terms with prescribed size of their De Bruijn
   representation", arXiv:1509.06139 (v1), https://arxiv.org/abs/1509.06139. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_06139.MainTheorem

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Improved Bounds Generating Series and Puiseux Constants (Section 5)

This module formalizes the formal generating series, coefficientwise comparisons, and recursive
Puiseux constants of Section 5 of Gittenberger and
Gołębiewski (`arXiv:1509.06139v1`):

1. **Formal generating series `lImpUpperSeries` and `lImpLowerSeries`**: recursive definitions
   solving `L_{m,M} = varBounded m + z^c L_{m+1,M} + z^d L_{m,M}^2` for `m < M` with terminal
   values `L_∞ - K_M^{(h)}` and `L_∞ - K_M^{(h,H)}` at `m = M`.
2. **Coefficientwise ordering and disc convergence**: unconditional
   `lSeries w m ⪯ lImpUpperSeries w h M m ⪯ lInfSeries` and, assuming
   `HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M)`,
   `0 ⪯ lImpLowerSeries w h H M m ⪯ lSeries w m ⪯ lInfSeries` for `m ≤ M`.
3. **Recursive Puiseux constants and discriminant bounds**: `cImpUpper`, `dImpUpper`, `cImpBar`,
   `cImpLower`, `dImpLower`, `cImpUnder`, and `disc_rho_step_bounds`.

## Source correspondence

- Section 5 (`arxiv_ver.tex:708-760`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Series Definitions and Functional Equations for `L_{m,M}^{(h)}` and `L_{m,M}^{(h,H)}` -/

private noncomputable def varBoundedCount (w : SizeWeights) (m n : ℕ) : ℕ :=
  (Finset.range m).sum fun j ↦ if w.a + w.b * j = n then 1 else 0

private lemma coeff_varBoundedSeries_eq (w : SizeWeights) (m n : ℕ) :
    coeff n (varBoundedSeries w m) = (varBoundedCount w m n : ℝ) := by
  rw [varBoundedSeries_eq_sum, map_sum, varBoundedCount]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private lemma coeff_zero_varBoundedSeries (w : SizeWeights)
    (m : ℕ) (ha_pos : 0 < w.a) : coeff 0 (varBoundedSeries w m) = 0 := by
  rw [coeff_varBoundedSeries_eq, varBoundedCount]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : w.a + w.b * j ≠ 0 := by omega
  simp only [hne, ↓reduceIte]

/-- Recursive nonnegative integer coefficients `L_{m,M,n}^{(h)}` for `L_{m,M}^{(h)}(z)`
(`arxiv_ver.tex:724-729`). -/
noncomputable def lImpUpperCount (w : SizeWeights) [hw : IsAdmissible w]
    (h M m n : ℕ) : ℕ :=
  if M ≤ m then
    lInfCount w n - kBoundedCount w h m n
  else
    varBoundedCount w m n +
      (if w.c ≤ n then lImpUpperCount w h M (m + 1) (n - w.c) else 0) +
      (if w.d = 0 then
         if n = 0 then 0
         else ((Finset.Ico 1 n).attach.sum fun j ↦
           lImpUpperCount w h M m j.1 * lImpUpperCount w h M m (n - j.1))
       else if w.d ≤ n then
         ((Finset.range (n - w.d + 1)).attach.sum fun j ↦
           lImpUpperCount w h M m j.1 * lImpUpperCount w h M m (n - w.d - j.1))
       else 0)
termination_by (M - m, n)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Finset.mem_Ico.mp j.2).2
  · exact Prod.Lex.right _ (by have := (Finset.mem_Ico.mp j.2).1; omega)
  · exact Prod.Lex.right _ (by have := Finset.mem_range.mp j.2; omega)
  · exact Prod.Lex.right _ (by have := Finset.mem_range.mp j.2; omega)

/-- Improved upper-bound generating series `L_{m,M}^{(h)}(z)` (`arxiv_ver.tex:724-729`). -/
noncomputable def lImpUpperSeries (w : SizeWeights) [IsAdmissible w] (h M m : ℕ) :
    PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (lImpUpperCount w h M m n : ℝ)

theorem lImpUpperSeries_def (w : SizeWeights) [IsAdmissible w] (h M m : ℕ) :
    lImpUpperSeries w h M m = PowerSeries.mk fun n ↦ (lImpUpperCount w h M m n : ℝ) := by rfl

@[simp] theorem coeff_lImpUpperSeries (w : SizeWeights) [IsAdmissible w] (h M m n : ℕ) :
    coeff n (lImpUpperSeries w h M m) = (lImpUpperCount w h M m n : ℝ) := by
  rw [lImpUpperSeries_def, coeff_mk]

instance instHasNonnegCoeffsLImpUpper (w : SizeWeights) [IsAdmissible w] (h M m : ℕ) :
    HasNonnegCoeffs (lImpUpperSeries w h M m) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_lImpUpperSeries]; exact Nat.cast_nonneg _

theorem lImpUpperSeries_eq_of_le (w : SizeWeights) [IsAdmissible w] (h : ℕ) {M m : ℕ}
    (hm : M ≤ m) :
    lImpUpperSeries w h M m = lInfSeries w - kBoundedSeries w h m := by
  ext n
  rw [coeff_lImpUpperSeries, map_sub, coeff_lInfSeries, coeff_kBoundedSeries]
  have hle : kBoundedCount w h m n ≤ lInfCount w n := by
    have := coeff_kBoundedSeries_le_lInf w h m n
    rw [coeff_kBoundedSeries, coeff_lInfSeries, Nat.cast_le] at this
    exact this
  have heq : lImpUpperCount w h M m n = lInfCount w n - kBoundedCount w h m n := by
    rw [lImpUpperCount]; simp only [hm, ↓reduceIte]
  rw [heq, Nat.cast_sub hle]

private lemma lImpUpperCount_zero_of_d_zero (w : SizeWeights) [hw : IsAdmissible w] (h M m : ℕ)
    (hd0 : w.d = 0) : lImpUpperCount w h M m 0 = 0 := by
  have ha_pos : 0 < w.a := by have := hw.add_pos; omega
  by_cases hm : M ≤ m
  · have h0 := coeff_zero_lInfSeries_of_a_pos ha_pos
    rw [coeff_lInfSeries, Nat.cast_eq_zero] at h0
    rw [lImpUpperCount]; simp only [hm, h0, Nat.zero_sub, ↓reduceIte]
  · have hv0 : varBoundedCount w m 0 = 0 := by
      rw [varBoundedCount]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : w.a + w.b * j ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
    have hcnot : ¬ w.c ≤ 0 := by have := hw.abs_pos; omega
    rw [lImpUpperCount]
    simp only [hm, hv0, hcnot, hd0, ↓reduceIte]

private lemma coeff_X_pow_mul_sq_of_d_zero (w : SizeWeights) (hd0 : w.d = 0)
    (F : PowerSeries ℝ) (hF0 : coeff 0 F = 0) (n : ℕ) :
    coeff n ((X : PowerSeries ℝ) ^ w.d * F ^ 2) =
      if n = 0 then 0 else ∑ j ∈ Finset.Ico 1 n, coeff j F * coeff (n - j) F := by
  rw [hd0, pow_zero, one_mul, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x F * coeff y F)]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.sum_range_one, Nat.sub_self, hF0, mul_zero, ↓reduceIte]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [hn0, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.sub_self, hF0, mul_zero, add_zero,
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn_pos,
      Nat.sub_zero, hF0, zero_mul, zero_add]

private lemma coeff_X_pow_mul_sq (w : SizeWeights)
    (F : PowerSeries ℝ) (n : ℕ) :
    coeff n ((X : PowerSeries ℝ) ^ w.d * F ^ 2) =
      if w.d ≤ n then
        ∑ j ∈ Finset.range (n - w.d + 1), coeff j F * coeff (n - w.d - j) F
      else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hdn : w.d ≤ n
  · simp only [hdn, ↓reduceIte, sq, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x F * coeff y F)]
  · simp only [hdn, ↓reduceIte]

theorem lImpUpperSeries_eq_of_lt (w : SizeWeights) [hw : IsAdmissible w] (h : ℕ) {M m : ℕ}
    (hm : m < M) :
    lImpUpperSeries w h M m =
      varBoundedSeries w m + (X : PowerSeries ℝ) ^ w.c * lImpUpperSeries w h M (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * (lImpUpperSeries w h M m) ^ 2 := by
  ext n
  have hnot : ¬ M ≤ m := Nat.not_le_of_lt hm
  rw [map_add, map_add, coeff_lImpUpperSeries, coeff_varBoundedSeries_eq, coeff_X_pow_mul']
  conv_lhs => rw [lImpUpperCount]; simp only [hnot, ↓reduceIte]
  push_cast
  congr 1
  · congr 1
    by_cases hcn : w.c ≤ n <;> simp only [hcn, ↓reduceIte, coeff_lImpUpperSeries]
  · by_cases hd0 : w.d = 0
    · have hF0 : coeff 0 (lImpUpperSeries w h M m) = 0 := by
        rw [coeff_lImpUpperSeries, lImpUpperCount_zero_of_d_zero w h M m hd0, Nat.cast_zero]
      rw [coeff_X_pow_mul_sq_of_d_zero w hd0 _ hF0]
      simp only [hd0, ↓reduceIte]
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte]
      · simp only [hn0, ↓reduceIte, coeff_lImpUpperSeries]
        exact Finset.sum_attach (Finset.Ico 1 n)
          (fun j ↦ (lImpUpperCount w h M m j : ℝ) * (lImpUpperCount w h M m (n - j) : ℝ))
    · rw [coeff_X_pow_mul_sq w]
      simp only [hd0, ↓reduceIte]
      by_cases hdn : w.d ≤ n
      · simp only [hdn, ↓reduceIte, coeff_lImpUpperSeries]
        exact Finset.sum_attach (Finset.range (n - w.d + 1))
          (fun j ↦ (lImpUpperCount w h M m j : ℝ) * (lImpUpperCount w h M m (n - w.d - j) : ℝ))
      · simp only [hdn, ↓reduceIte]

/-- Recursive real coefficients `L_{m,M,n}^{(h,H)}` for `L_{m,M}^{(h,H)}(z)`
(`arxiv_ver.tex:731-736`). -/
noncomputable def lImpLowerCoeff (w : SizeWeights) [hw : IsAdmissible w]
    (h H M m n : ℕ) : ℝ :=
  if M ≤ m then
    coeff n (lInfSeries w - kUpperLowerSeries w h H m)
  else
    coeff n (varBoundedSeries w m) +
      (if w.c ≤ n then lImpLowerCoeff w h H M (m + 1) (n - w.c) else 0) +
      (if w.d = 0 then
         if n = 0 then 0
         else ((Finset.Ico 1 n).attach.sum fun j ↦
           lImpLowerCoeff w h H M m j.1 * lImpLowerCoeff w h H M m (n - j.1))
       else if w.d ≤ n then
         ((Finset.range (n - w.d + 1)).attach.sum fun j ↦
           lImpLowerCoeff w h H M m j.1 * lImpLowerCoeff w h H M m (n - w.d - j.1))
       else 0)
termination_by (M - m, n)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Finset.mem_Ico.mp j.2).2
  · exact Prod.Lex.right _ (by have := (Finset.mem_Ico.mp j.2).1; omega)
  · exact Prod.Lex.right _ (by have := Finset.mem_range.mp j.2; omega)
  · exact Prod.Lex.right _ (by have := Finset.mem_range.mp j.2; omega)

/-- Improved lower-bound generating series `L_{m,M}^{(h,H)}(z)` (`arxiv_ver.tex:731-736`). -/
noncomputable def lImpLowerSeries (w : SizeWeights) [IsAdmissible w] (h H M m : ℕ) :
    PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ lImpLowerCoeff w h H M m n

theorem lImpLowerSeries_def (w : SizeWeights) [IsAdmissible w] (h H M m : ℕ) :
    lImpLowerSeries w h H M m = PowerSeries.mk fun n ↦ lImpLowerCoeff w h H M m n := by rfl

@[simp] theorem coeff_lImpLowerSeries (w : SizeWeights) [IsAdmissible w] (h H M m n : ℕ) :
    coeff n (lImpLowerSeries w h H M m) = lImpLowerCoeff w h H M m n := by
  rw [lImpLowerSeries_def, coeff_mk]

theorem lImpLowerSeries_eq_of_le (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {M m : ℕ}
    (hm : M ≤ m) :
    lImpLowerSeries w h H M m = lInfSeries w - kUpperLowerSeries w h H m := by
  ext n
  rw [coeff_lImpLowerSeries, lImpLowerCoeff]
  simp only [hm, ↓reduceIte]

theorem lImpLowerSeries_eq_of_lt (w : SizeWeights) [hw : IsAdmissible w] (h H : ℕ) {M m : ℕ}
    (hm : m < M) :
    lImpLowerSeries w h H M m =
      varBoundedSeries w m + (X : PowerSeries ℝ) ^ w.c * lImpLowerSeries w h H M (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * (lImpLowerSeries w h H M m) ^ 2 := by
  ext n
  have hnot : ¬ M ≤ m := Nat.not_le_of_lt hm
  rw [map_add, map_add, coeff_lImpLowerSeries, coeff_X_pow_mul']
  conv_lhs => rw [lImpLowerCoeff]; simp only [hnot, ↓reduceIte]
  congr 1
  · congr 1
    by_cases hcn : w.c ≤ n <;> simp only [hcn, ↓reduceIte, coeff_lImpLowerSeries]
  · by_cases hd0 : w.d = 0
    · have ha_pos : 0 < w.a := by have := hw.add_pos; omega
      have hv0 : coeff 0 (varBoundedSeries w m) = 0 := coeff_zero_varBoundedSeries w m ha_pos
      have hcnot : ¬ w.c ≤ 0 := by have := hw.abs_pos; omega
      have hF0 : coeff 0 (lImpLowerSeries w h H M m) = 0 := by
        rw [coeff_lImpLowerSeries, lImpLowerCoeff]
        simp only [hnot, hv0, hcnot, hd0, ↓reduceIte, add_zero]
      rw [coeff_X_pow_mul_sq_of_d_zero w hd0 _ hF0]
      simp only [hd0, ↓reduceIte]
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte]
      · simp only [hn0, ↓reduceIte, coeff_lImpLowerSeries]
        exact Finset.sum_attach (Finset.Ico 1 n)
          (fun j ↦ lImpLowerCoeff w h H M m j * lImpLowerCoeff w h H M m (n - j))
    · rw [coeff_X_pow_mul_sq w]
      simp only [hd0, ↓reduceIte]
      by_cases hdn : w.d ≤ n
      · simp only [hdn, ↓reduceIte, coeff_lImpLowerSeries]
        exact Finset.sum_attach (Finset.range (n - w.d + 1))
          (fun j ↦ lImpLowerCoeff w h H M m j * lImpLowerCoeff w h H M m (n - w.d - j))
      · simp only [hdn, ↓reduceIte]

/-! ### Coefficientwise Comparisons and Radius Helpers -/

private lemma lSeries_coeff_zero (w : SizeWeights) [hw : IsAdmissible w] (m : ℕ)
    (hd0 : w.d = 0) : coeff 0 (lSeries w m) = 0 := by
  have h1 := coeff_nonneg (lSeries w m) 0
  have h2 := coeff_lSeries_le_lInf w m 0
  have h3 := coeff_zero_lInfSeries_of_a_pos (by have := hw.add_pos; omega : 0 < w.a)
  linarith

private lemma lImpLowerSeries_zero_of_d_zero (w : SizeWeights) [hw : IsAdmissible w]
    (h H : ℕ) {M m : ℕ} (hm : m < M) (hd0 : w.d = 0) :
    coeff 0 (lImpLowerSeries w h H M m) = 0 := by
  have ha_pos : 0 < w.a := by have := hw.add_pos; omega
  have hnot : ¬ M ≤ m := Nat.not_le_of_lt hm
  have hv0 : coeff 0 (varBoundedSeries w m) = 0 := coeff_zero_varBoundedSeries w m ha_pos
  have hcnot : ¬ w.c ≤ 0 := by have := hw.abs_pos; omega
  rw [coeff_lImpLowerSeries, lImpLowerCoeff]
  simp only [hnot, hv0, hcnot, hd0, ↓reduceIte, add_zero]

private lemma coeff_le_of_rec_le (w : SizeWeights)
    {A B : ℕ → PowerSeries ℝ} {M : ℕ}
    (hA_nn : ∀ m n : ℕ, m ≤ M → 0 ≤ coeff n (A m))
    (hB_nn : ∀ m n : ℕ, m ≤ M → 0 ≤ coeff n (B m))
    (hA_d0 : ∀ m : ℕ, m < M → w.d = 0 → coeff 0 (A m) = 0)
    (hB_d0 : ∀ m : ℕ, m < M → w.d = 0 → coeff 0 (B m) = 0)
    (hBase : ∀ n : ℕ, coeff n (A M) ≤ coeff n (B M))
    (hA_le : ∀ m n : ℕ, m < M →
      coeff n (A m) ≤ coeff n (varBoundedSeries w m + (X : PowerSeries ℝ) ^ w.c * A (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * (A m) ^ 2))
    (hB_ge : ∀ m n : ℕ, m < M →
      coeff n (varBoundedSeries w m + (X : PowerSeries ℝ) ^ w.c * B (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * (B m) ^ 2) ≤ coeff n (B m)) :
    ∀ d n : ℕ, d ≤ M → coeff n (A (M - d)) ≤ coeff n (B (M - d)) := by
  intro d
  induction d with
  | zero => intro n _; simpa using hBase n
  | succ d ih =>
    intro n hd
    have hlt : M - (d + 1) < M := by omega
    have hsucc_eq : M - (d + 1) + 1 = M - d := by omega
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hcA := hA_le (M - (d + 1)) n hlt
      have hcB := hB_ge (M - (d + 1)) n hlt
      rw [map_add, map_add, coeff_X_pow_mul'] at hcA hcB
      have hterm2 : (if w.c ≤ n then coeff (n - w.c) (A (M - (d + 1) + 1)) else 0) ≤
          (if w.c ≤ n then coeff (n - w.c) (B (M - (d + 1) + 1)) else 0) := by
        by_cases hcn : w.c ≤ n
        · simp only [hcn, ↓reduceIte, hsucc_eq]; exact ih (n - w.c) (by omega)
        · simp only [hcn, ↓reduceIte, le_rfl]
      have hterm3 : coeff n ((X : PowerSeries ℝ) ^ w.d * (A (M - (d + 1))) ^ 2) ≤
          coeff n ((X : PowerSeries ℝ) ^ w.d * (B (M - (d + 1))) ^ 2) := by
        by_cases hd0 : w.d = 0
        · rw [coeff_X_pow_mul_sq_of_d_zero w hd0 _ (hA_d0 _ hlt hd0),
            coeff_X_pow_mul_sq_of_d_zero w hd0 _ (hB_d0 _ hlt hd0)]
          by_cases hn0 : n = 0
          · simp only [hn0, ↓reduceIte, le_rfl]
          · simp only [hn0, ↓reduceIte]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj1 := (Finset.mem_Ico.mp hj).1
            have hj2 := (Finset.mem_Ico.mp hj).2
            exact mul_le_mul (ihn j hj2) (ihn (n - j) (by omega))
              (hA_nn _ _ (by omega)) (hB_nn _ _ (by omega))
        · rw [coeff_X_pow_mul_sq w, coeff_X_pow_mul_sq w]
          by_cases hdn : w.d ≤ n
          · simp only [hdn, ↓reduceIte]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj1 : j ≤ n - w.d := by have := Finset.mem_range.mp hj; omega
            have hjn : j < n := by omega
            have hjn2 : n - w.d - j < n := by omega
            exact mul_le_mul (ihn j hjn) (ihn (n - w.d - j) hjn2)
              (hA_nn _ _ (by omega)) (hB_nn _ _ (by omega))
          · simp only [hdn, ↓reduceIte, le_rfl]
      linarith

/-- `[z^n] L_m(z) ≤ [z^n] L_{m,M}^{(h)}(z)` (`arxiv_ver.tex:754-755`). -/
theorem coeff_lSeries_le_lImpUpperSeries (w : SizeWeights) [IsAdmissible w] (h M m n : ℕ) :
    coeff n (lSeries w m) ≤ coeff n (lImpUpperSeries w h M m) := by
  by_cases hm : M ≤ m
  · rw [lImpUpperSeries_eq_of_le w h hm, map_sub]
    have hadd : coeff n (lSeries w m) + coeff n (kSeries w m) = coeff n (lInfSeries w) := by
      rw [← map_add, lSeries_add_kSeries]
    linarith [coeff_kBoundedSeries_le_kSeries w h m n]
  · have hmM : m ≤ M := Nat.le_of_not_ge hm
    have hle := coeff_le_of_rec_le w (A := lSeries w) (B := lImpUpperSeries w h M) (M := M)
      (fun _ n _ ↦ coeff_nonneg _ n) (fun _ n _ ↦ coeff_nonneg _ n)
      (fun k _ hd0 ↦ lSeries_coeff_zero w k hd0)
      (fun k _ hd0 ↦ by rw [coeff_lImpUpperSeries, lImpUpperCount_zero_of_d_zero w h M k hd0,
        Nat.cast_zero])
      (fun n ↦ by
        rw [lImpUpperSeries_eq_of_le w h (le_refl M), map_sub]
        have hadd : coeff n (lSeries w M) + coeff n (kSeries w M) = coeff n (lInfSeries w) := by
          rw [← map_add, lSeries_add_kSeries]
        linarith [coeff_kBoundedSeries_le_kSeries w h M n])
      (fun k n _ ↦ (congrArg (coeff n) (lSeries_eq w k)).le)
      (fun k n hk ↦ (congrArg (coeff n) (lImpUpperSeries_eq_of_lt w h hk)).ge)
      (M - m) n (by omega)
    simpa [Nat.sub_sub_self hmM] using hle

/-- `[z^n] L_{m,M}^{(h)}(z) ≤ [z^n] L_∞(z)` for all `m, M, n`. -/
theorem coeff_lImpUpperSeries_le_lInf (w : SizeWeights) [hw : IsAdmissible w] (h M m n : ℕ) :
    coeff n (lImpUpperSeries w h M m) ≤ coeff n (lInfSeries w) := by
  by_cases hm : M ≤ m
  · rw [lImpUpperSeries_eq_of_le w h hm, map_sub]
    linarith [coeff_nonneg (kBoundedSeries w h m) n]
  · have hmM : m ≤ M := Nat.le_of_not_ge hm
    have hle := coeff_le_of_rec_le w
      (A := lImpUpperSeries w h M) (B := fun _ ↦ lInfSeries w) (M := M)
      (fun _ n _ ↦ coeff_nonneg _ n) (fun _ n _ ↦ coeff_nonneg _ n)
      (fun k _ hd0 ↦ by rw [coeff_lImpUpperSeries, lImpUpperCount_zero_of_d_zero w h M k hd0,
        Nat.cast_zero])
      (fun _ _ _ ↦ coeff_zero_lInfSeries_of_a_pos (by have := hw.add_pos; omega))
      (fun n ↦ by
        rw [lImpUpperSeries_eq_of_le w h (le_refl M), map_sub]
        linarith [coeff_nonneg (kBoundedSeries w h M) n])
      (fun k n hk ↦ (congrArg (coeff n) (lImpUpperSeries_eq_of_lt w h hk)).le)
      (fun k n _ ↦ by
        have h1 := congrArg (coeff n) (lInfSeries_eq w)
        rw [varSeries_eq_varBounded_add_tail w k] at h1
        simp only [map_add] at h1 ⊢
        linarith [coeff_nonneg (varTailSeries w k) n])
      (M - m) n (by omega)
    simpa [Nat.sub_sub_self hmM] using hle

/-- Assuming `HasNonnegCoeffs (L_∞ - K_M^{(h,H)})`, `[z^n] L_{m,M}^{(h,H)}(z) ≥ 0` for all
`m ≤ M` and all `n`. -/
theorem coeff_lImpLowerSeries_nonneg (w : SizeWeights) [hw : IsAdmissible w] {h H M : ℕ}
    (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M))
    (m n : ℕ) (hm : m ≤ M) :
    0 ≤ coeff n (lImpLowerSeries w h H M m) := by
  suffices hrec : ∀ d n : ℕ, d ≤ M → 0 ≤ coeff n (lImpLowerSeries w h H M (M - d)) by
    simpa [Nat.sub_sub_self hm] using hrec (M - m) n (by omega)
  intro d
  induction d with
  | zero =>
    intro n _
    rw [Nat.sub_zero, lImpLowerSeries_eq_of_le w h H (le_refl M)]
    exact coeff_nonneg _ n
  | succ d ih =>
    intro n hd
    have hlt : M - (d + 1) < M := by omega
    have hnot : ¬ M ≤ M - (d + 1) := Nat.not_le_of_lt hlt
    have hsucc_eq : M - (d + 1) + 1 = M - d := by omega
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      rw [coeff_lImpLowerSeries, lImpLowerCoeff]
      simp only [hnot, ↓reduceIte]
      have h1 : 0 ≤ coeff n (varBoundedSeries w (M - (d + 1))) := coeff_nonneg _ n
      have h2 : 0 ≤ if w.c ≤ n then
          lImpLowerCoeff w h H M (M - (d + 1) + 1) (n - w.c) else 0 := by
        by_cases hcn : w.c ≤ n
        · simp only [hcn, ↓reduceIte, hsucc_eq, ← coeff_lImpLowerSeries]
          exact ih (n - w.c) (by omega)
        · simp only [hcn, ↓reduceIte, le_rfl]
      have h3 : 0 ≤ if w.d = 0 then if n = 0 then 0 else
            ((Finset.Ico 1 n).attach.sum fun j ↦
              lImpLowerCoeff w h H M (M - (d + 1)) j.1 *
                lImpLowerCoeff w h H M (M - (d + 1)) (n - j.1))
          else if w.d ≤ n then
            ((Finset.range (n - w.d + 1)).attach.sum fun j ↦
              lImpLowerCoeff w h H M (M - (d + 1)) j.1 *
                lImpLowerCoeff w h H M (M - (d + 1)) (n - w.d - j.1))
          else 0 := by
        by_cases hd0 : w.d = 0
        · simp only [hd0, ↓reduceIte]
          by_cases hn0 : n = 0
          · simp only [hn0, ↓reduceIte, le_rfl]
          · simp only [hn0, ↓reduceIte]
            refine Finset.sum_nonneg fun j _ ↦ ?_
            have hj1 := (Finset.mem_Ico.mp j.2).1
            have hj2 := (Finset.mem_Ico.mp j.2).2
            rw [← coeff_lImpLowerSeries, ← coeff_lImpLowerSeries]
            exact mul_nonneg (ihn j.1 hj2) (ihn (n - j.1) (by omega))
        · simp only [hd0, ↓reduceIte]
          by_cases hdn : w.d ≤ n
          · simp only [hdn, ↓reduceIte]
            refine Finset.sum_nonneg fun j _ ↦ ?_
            have hj1 : j.1 ≤ n - w.d := by have := Finset.mem_range.mp j.2; omega
            rw [← coeff_lImpLowerSeries, ← coeff_lImpLowerSeries]
            exact mul_nonneg (ihn j.1 (by omega)) (ihn (n - w.d - j.1) (by omega))
          · simp only [hdn, ↓reduceIte, le_rfl]
      linarith

/-- Assuming `HasNonnegCoeffs (L_∞ - K_M^{(h,H)})`, `[z^n] L_{m,M}^{(h,H)}(z) ≤ [z^n] L_m(z)`
for all `m ≤ M` and all `n` (`arxiv_ver.tex:754-755`). -/
theorem coeff_lImpLowerSeries_le_lSeries (w : SizeWeights) [IsAdmissible w] {h H M : ℕ}
    (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M))
    {m : ℕ} (hm : m ≤ M) (n : ℕ) :
    coeff n (lImpLowerSeries w h H M m) ≤ coeff n (lSeries w m) := by
  have hle := coeff_le_of_rec_le w (A := lImpLowerSeries w h H M) (B := lSeries w) (M := M)
    (fun k n hk ↦ coeff_lImpLowerSeries_nonneg w hnn k n hk)
    (fun _ n _ ↦ coeff_nonneg _ n)
    (fun k hk hd0 ↦ lImpLowerSeries_zero_of_d_zero w h H hk hd0)
    (fun k _ hd0 ↦ lSeries_coeff_zero w k hd0)
    (fun n ↦ by
      rw [lImpLowerSeries_eq_of_le w h H (le_refl M), map_sub]
      have hadd : coeff n (lSeries w M) + coeff n (kSeries w M) = coeff n (lInfSeries w) := by
        rw [← map_add, lSeries_add_kSeries]
      linarith [coeff_kSeries_le_kUpperLowerSeries w h H M n])
    (fun k n hk ↦ (congrArg (coeff n) (lImpLowerSeries_eq_of_lt w h H hk)).le)
    (fun k n _ ↦ (congrArg (coeff n) (lSeries_eq w k)).ge)
    (M - m) n (by omega)
  simpa [Nat.sub_sub_self hm] using hle

theorem coeff_lImpLowerSeries_le_lInf (w : SizeWeights) [IsAdmissible w] {h H M : ℕ}
    (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M))
    {m : ℕ} (hm : m ≤ M) (n : ℕ) :
    coeff n (lImpLowerSeries w h H M m) ≤ coeff n (lInfSeries w) :=
  (coeff_lImpLowerSeries_le_lSeries w hnn hm n).trans (coeff_lSeries_le_lInf w m n)

/-- Any nonnegative power series dominated coefficientwise by `lInfSeries w` has radius `≥ ρ`. -/
theorem rho_le_radius_of_coeff_le_lInf (w : SizeWeights) [IsAdmissible w]
    {S : PowerSeries ℝ} [HasNonnegCoeffs S]
    (hS : ∀ n : ℕ, coeff n S ≤ coeff n (lInfSeries w)) :
    ENNReal.ofReal (rho w) ≤ S.radius :=
  (lInfSeries_radius w).symm.trans_le <| radius_le_radius_of_norm_coeff_le fun n ↦ by
    rw [Real.norm_of_nonneg (coeff_nonneg S n), Real.norm_of_nonneg (coeff_nonneg _ n)]
    exact hS n

/-- Any nonnegative power series dominated coefficientwise by `lInfSeries w` converges on
`ball 0 (rho w)`. -/
theorem onOpenDisc_rho_of_coeff_le_lInf (w : SizeWeights) [IsAdmissible w]
    {S : PowerSeries ℝ} [HasNonnegCoeffs S]
    (hS : ∀ n : ℕ, coeff n S ≤ coeff n (lInfSeries w)) :
    S.OnOpenDisc (rho w) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hrr
  exact isRestricted_of_lt_radius <| by
    rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hr0.le, ← ENNReal.ofReal_eq_coe_nnreal hr0.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (rho_pos w)).mpr hrr).trans_le
      (rho_le_radius_of_coeff_le_lInf w hS)

/-- Any nonnegative power series dominated coefficientwise by `lInfSeries w` is summable at
`rho w`. -/
theorem summable_rho_of_coeff_le_lInf (w : SizeWeights) [IsAdmissible w]
    {S : PowerSeries ℝ} [HasNonnegCoeffs S]
    (hS : ∀ n : ℕ, coeff n S ≤ coeff n (lInfSeries w)) :
    Summable (fun n : ℕ ↦ coeff n S * (rho w) ^ n) :=
  (lInfSeries_summable_rho w).of_nonneg_of_le
    (fun n ↦ mul_nonneg (coeff_nonneg S n) (pow_nonneg (rho_pos w).le n))
    (fun n ↦ mul_le_mul_of_nonneg_right (hS n) (pow_nonneg (rho_pos w).le n))

/-! ### Recursive Puiseux Constants and Discriminant Lower Bounds -/

/-- Constant term of `L_{m,M}^{(h)}(z)` at `ρ` (Section 5). -/
noncomputable def cImpUpper (w : SizeWeights) [IsAdmissible w] (h M m : ℕ) : ℝ :=
  if M ≤ m then aInf w - cBounded w h m
  else
    let ga := (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
      (rho w) ^ w.c * cImpUpper w h M (m + 1)
    (1 - Real.sqrt (1 - 4 * (rho w) ^ w.d * ga)) / (2 * (rho w) ^ w.d)
termination_by M - m

/-- Square-root Puiseux coefficient of `L_{m,M}^{(h)}(z)` at `ρ` (Section 5). -/
noncomputable def dImpUpper (w : SizeWeights) [IsAdmissible w] (h M m : ℕ) : ℝ :=
  if M ≤ m then bInf w - dBounded w h m
  else
    let ga := (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
      (rho w) ^ w.c * cImpUpper w h M (m + 1)
    (rho w) ^ w.c * dImpUpper w h M (m + 1) / Real.sqrt (1 - 4 * (rho w) ^ w.d * ga)
termination_by M - m

/-- Improved upper asymptotic constant `\overline{\overline{C}}_{m,M}^{(h)}`. -/
noncomputable def cImpBar (w : SizeWeights) [IsAdmissible w] (h M m : ℕ) : ℝ :=
  dImpUpper w h M m / Real.Gamma (-(1 / 2 : ℝ))

/-- Constant term of `L_{m,M}^{(h,H)}(z)` at `ρ` (Section 5). -/
noncomputable def cImpLower (w : SizeWeights) [IsAdmissible w] (h H M m : ℕ) : ℝ :=
  if M ≤ m then aInf w - cUpperLower w h H m
  else
    let ga := (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
      (rho w) ^ w.c * cImpLower w h H M (m + 1)
    (1 - Real.sqrt (1 - 4 * (rho w) ^ w.d * ga)) / (2 * (rho w) ^ w.d)
termination_by M - m

/-- Square-root Puiseux coefficient of `L_{m,M}^{(h,H)}(z)` at `ρ` (Section 5). -/
noncomputable def dImpLower (w : SizeWeights) [IsAdmissible w] (h H M m : ℕ) : ℝ :=
  if M ≤ m then bInf w - dUpperLower w h H m
  else
    let ga := (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
      (rho w) ^ w.c * cImpLower w h H M (m + 1)
    (rho w) ^ w.c * dImpLower w h H M (m + 1) / Real.sqrt (1 - 4 * (rho w) ^ w.d * ga)
termination_by M - m

/-- Improved lower asymptotic constant `\underline{\underline{C}}_{m,M}^{(h,H)}`. -/
noncomputable def cImpUnder (w : SizeWeights) [IsAdmissible w] (h H M m : ℕ) : ℝ :=
  dImpLower w h H M m / Real.Gamma (-(1 / 2 : ℝ))

theorem cImpUpper_ge (w : SizeWeights) [IsAdmissible w] (h : ℕ) {M m : ℕ} (hm : M ≤ m) :
    cImpUpper w h M m = aInf w - cBounded w h m := by rw [cImpUpper]; simp only [hm, ↓reduceIte]

theorem cImpUpper_lt (w : SizeWeights) [IsAdmissible w] (h : ℕ) {M m : ℕ} (hm : m < M) :
    cImpUpper w h M m =
      (1 - Real.sqrt (1 - 4 * (rho w) ^ w.d *
          ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
            (rho w) ^ w.c * cImpUpper w h M (m + 1)))) /
        (2 * (rho w) ^ w.d) := by
  rw [cImpUpper]; simp only [Nat.not_le_of_lt hm, ↓reduceIte]

theorem dImpUpper_ge (w : SizeWeights) [IsAdmissible w] (h : ℕ) {M m : ℕ} (hm : M ≤ m) :
    dImpUpper w h M m = bInf w - dBounded w h m := by rw [dImpUpper]; simp only [hm, ↓reduceIte]

theorem dImpUpper_lt (w : SizeWeights) [IsAdmissible w] (h : ℕ) {M m : ℕ} (hm : m < M) :
    dImpUpper w h M m =
      (rho w) ^ w.c * dImpUpper w h M (m + 1) /
        Real.sqrt (1 - 4 * (rho w) ^ w.d *
          ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
            (rho w) ^ w.c * cImpUpper w h M (m + 1))) := by
  rw [dImpUpper]; simp only [Nat.not_le_of_lt hm, ↓reduceIte]

theorem cImpLower_ge (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {M m : ℕ} (hm : M ≤ m) :
    cImpLower w h H M m = aInf w - cUpperLower w h H m := by
  rw [cImpLower]; simp only [hm, ↓reduceIte]

theorem cImpLower_lt (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {M m : ℕ} (hm : m < M) :
    cImpLower w h H M m =
      (1 - Real.sqrt (1 - 4 * (rho w) ^ w.d *
          ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
            (rho w) ^ w.c * cImpLower w h H M (m + 1)))) /
        (2 * (rho w) ^ w.d) := by
  rw [cImpLower]; simp only [Nat.not_le_of_lt hm, ↓reduceIte]

theorem dImpLower_ge (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {M m : ℕ} (hm : M ≤ m) :
    dImpLower w h H M m = bInf w - dUpperLower w h H m := by
  rw [dImpLower]; simp only [hm, ↓reduceIte]

theorem dImpLower_lt (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {M m : ℕ} (hm : m < M) :
    dImpLower w h H M m =
      (rho w) ^ w.c * dImpLower w h H M (m + 1) /
        Real.sqrt (1 - 4 * (rho w) ^ w.d *
          ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
            (rho w) ^ w.c * cImpLower w h H M (m + 1))) := by
  rw [dImpLower]; simp only [Nat.not_le_of_lt hm, ↓reduceIte]

theorem cImpBar_eq (w : SizeWeights) [IsAdmissible w] (h M m : ℕ) :
    cImpBar w h M m = -dImpUpper w h M m / (2 * √Real.pi) := by
  rw [cImpBar, gamma_neg_one_half]; ring

theorem cImpUnder_eq (w : SizeWeights) [IsAdmissible w] (h H M m : ℕ) :
    cImpUnder w h H M m = -dImpLower w h H M m / (2 * √Real.pi) := by
  rw [cImpUnder, gamma_neg_one_half]; ring

theorem sum_varBounded_rho_lt (w : SizeWeights) [hw : IsAdmissible w] (m : ℕ) :
    ∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j) < (rho w) ^ w.a / (1 - (rho w) ^ w.b) := by
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hb := Nat.ne_of_gt hw.succ_pos
  have h1b : 0 < 1 - (rho w) ^ w.b := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 hb)
  have hsum : (1 - (rho w) ^ w.b) * ∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j) =
      (rho w) ^ w.a * (1 - (rho w) ^ (w.b * m)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]; ring
  rw [lt_div_iff₀' h1b, hsum]
  have hpos_m : 0 < (rho w) ^ w.a * (rho w) ^ (w.b * m) := by positivity
  linarith

theorem four_rho_d_lim_eq (w : SizeWeights) [hw : IsAdmissible w] :
    1 - 4 * (rho w) ^ w.d * ((rho w) ^ w.a / (1 - (rho w) ^ w.b) +
      (rho w) ^ w.c * aInf w) = (rho w) ^ (2 * w.c) := by
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have h1b : 1 - (rho w) ^ w.b ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))).ne'
  have hcp := charPoly_rho w
  rw [charPoly_def, pow_add] at hcp
  have hvar : (rho w) ^ w.a / (1 - (rho w) ^ w.b) =
      (1 - (rho w) ^ w.c) ^ 2 / (4 * (rho w) ^ w.d) := by
    rw [div_eq_div_iff h1b (by positivity)]
    linear_combination -hcp
  rw [hvar, aInf_def, show (2 : ℕ) * w.c = w.c + w.c by omega, pow_add]
  field_simp [(pow_pos hr0 w.d).ne']
  ring

theorem disc_rho_step_bounds (w : SizeWeights) [hw : IsAdmissible w] (m : ℕ)
    {cNext : ℝ} (hc0 : 0 ≤ cNext) (hcInf : cNext ≤ aInf w) :
    let ga := (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) + (rho w) ^ w.c * cNext
    let Da := 1 - 4 * (rho w) ^ w.d * ga
    (rho w) ^ (2 * w.c) < Da ∧ Da ≤ 1 ∧
      0 ≤ (1 - Real.sqrt Da) / (2 * (rho w) ^ w.d) ∧
      (1 - Real.sqrt Da) / (2 * (rho w) ^ w.d) < aInf w := by
  intro ga Da
  have hr0 := rho_pos w
  have hsum_lt := sum_varBounded_rho_lt w m
  have hga_nn : 0 ≤ ga := add_nonneg
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg hr0.le _)
    (mul_nonneg (pow_nonneg hr0.le _) hc0)
  have hga_lt : ga < (rho w) ^ w.a / (1 - (rho w) ^ w.b) + (rho w) ^ w.c * aInf w := by
    have hmul : (rho w) ^ w.c * cNext ≤ (rho w) ^ w.c * aInf w :=
      mul_le_mul_of_nonneg_left hcInf (pow_nonneg hr0.le _)
    linarith
  have hDa_gt : (rho w) ^ (2 * w.c) < Da := by
    have hrd : 0 < (rho w) ^ w.d := pow_pos hr0 w.d
    have h1 := four_rho_d_lim_eq w
    dsimp only [Da]
    nlinarith
  have hDa_le1 : Da ≤ 1 := by
    have hrd : 0 ≤ 4 * (rho w) ^ w.d := by positivity
    dsimp only [Da]; nlinarith
  have hsqrt_le1 : Real.sqrt Da ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDa_le1
  have hsqrt_gt : (rho w) ^ w.c < Real.sqrt Da := by
    have hsq : Real.sqrt ((rho w) ^ (2 * w.c)) = (rho w) ^ w.c := by
      rw [two_mul, pow_add, ← sq, Real.sqrt_sq (pow_nonneg hr0.le _)]
    rw [← hsq]
    exact Real.sqrt_lt_sqrt (pow_nonneg hr0.le _) hDa_gt
  have hval_nn : 0 ≤ (1 - Real.sqrt Da) / (2 * (rho w) ^ w.d) :=
    div_nonneg (sub_nonneg.mpr hsqrt_le1) (by positivity)
  have hval_lt : (1 - Real.sqrt Da) / (2 * (rho w) ^ w.d) < aInf w := by
    rw [aInf_def]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  exact ⟨hDa_gt, hDa_le1, hval_nn, hval_lt⟩

theorem cImpUpper_nonneg_lt_aInf (w : SizeWeights) [IsAdmissible w] (h M : ℕ) :
    ∀ {m : ℕ}, m ≤ M → 0 ≤ cImpUpper w h M m ∧ cImpUpper w h M m < aInf w := by
  suffices hrec : ∀ d : ℕ, d ≤ M →
      0 ≤ cImpUpper w h M (M - d) ∧ cImpUpper w h M (M - d) < aInf w by
    intro m hm
    simpa [Nat.sub_sub_self hm] using hrec (M - m) (by omega)
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, cImpUpper_ge w h (le_refl M)]
    have hc_pos := cBounded_pos w h M
    have hc_lt := cBounded_lt_aInf w h M
    exact ⟨by linarith, by linarith⟩
  | succ d ih =>
    intro hd
    have hlt : M - (d + 1) < M := by omega
    have hsucc : M - (d + 1) + 1 = M - d := by omega
    obtain ⟨h0, hinf⟩ := ih (by omega)
    rw [cImpUpper_lt w h hlt, hsucc]
    have hb := disc_rho_step_bounds w (M - (d + 1)) h0 hinf.le
    exact ⟨hb.2.2.1, hb.2.2.2⟩

theorem dImpUpper_neg (w : SizeWeights) [IsAdmissible w] (h M : ℕ) :
    ∀ {m : ℕ}, m ≤ M → dImpUpper w h M m < 0 := by
  suffices hrec : ∀ d : ℕ, d ≤ M → dImpUpper w h M (M - d) < 0 by
    intro m hm
    simpa [Nat.sub_sub_self hm] using hrec (M - m) (by omega)
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, dImpUpper_ge w h (le_refl M)]
    linarith [bInf_lt_dBounded w h M]
  | succ d ih =>
    intro hd
    have hlt : M - (d + 1) < M := by omega
    have hsucc : M - (d + 1) + 1 = M - d := by omega
    have hd_next : dImpUpper w h M (M - d) < 0 := ih (by omega)
    obtain ⟨h0, hinf⟩ := cImpUpper_nonneg_lt_aInf w h M (by omega : M - d ≤ M)
    have hDa_gt := (disc_rho_step_bounds w (M - (d + 1)) h0 hinf.le).1
    have hDa_pos : 0 < 1 - 4 * (rho w) ^ w.d *
        ((∑ j ∈ Finset.range (M - (d + 1)), (rho w) ^ (w.a + w.b * j)) +
          (rho w) ^ w.c * cImpUpper w h M (M - d)) :=
      (pow_pos (rho_pos w) _).trans hDa_gt
    rw [dImpUpper_lt w h hlt, hsucc]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos (rho_pos w) w.c) hd_next)
      (Real.sqrt_pos.mpr hDa_pos)

theorem cImpBar_pos (w : SizeWeights) [IsAdmissible w] (h M : ℕ) {m : ℕ} (hm : m ≤ M) :
    0 < cImpBar w h M m := by
  rw [cImpBar_eq]
  exact div_pos (neg_pos.mpr (dImpUpper_neg w h M hm)) (by positivity)

end Papers.arxiv_1509_06139
