module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Hassan Jolany, Cristina
   B. Corcino, Takao Komatsu, "On Generalized Multi Poly-Euler and Multi Poly-Bernoulli
   Polynomials", arXiv:1512.05293v1, https://arxiv.org/abs/1512.05293v1. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_05293.MultiPolyEuler
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Bivariate Exponential Generating Series Infrastructure for Section 3

This module provides bivariate exponential generating series `bivarExpGenSeries` in
$K\llbracket X_0, X_1 \rrbracket = \mathrm{MvPowerSeries}\ (\mathrm{Fin}\ 2)\ K$, variable
embeddings `embedT` ($X \mapsto X_0$) and `embedU` ($X \mapsto X_1$), and coefficient/algebraic
compatibility lemmas used in Section 3 of `arXiv:1512.05293`.
-/

public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section BivariateSeries

variable (K : Type*) [Field K]

/-- Bivariate exponential generating series
$\sum_{n, m \ge 0} f(n, m) \frac{X_0^n}{n!} \frac{X_1^m}{m!} \in
K\llbracket X_0, X_1 \rrbracket$. -/
@[expose] noncomputable def bivarExpGenSeries (f : ℕ → ℕ → K) : MvPowerSeries (Fin 2) K :=
  fun d ↦ (((d 0).factorial : K)⁻¹ * ((d 1).factorial : K)⁻¹) * f (d 0) (d 1)

@[simp]
theorem coeff_bivarExpGenSeries (f : ℕ → ℕ → K) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivarExpGenSeries K f) =
      (((d 0).factorial : K)⁻¹ * ((d 1).factorial : K)⁻¹) * f (d 0) (d 1) :=
  rfl

/-- Embedding $K\llbracket X \rrbracket \to K\llbracket X_0, X_1 \rrbracket$ along variable $0$
($T$). -/
@[expose] noncomputable def embedT (F : K⟦X⟧) : MvPowerSeries (Fin 2) K :=
  fun d ↦ if d 1 = 0 then coeff (d 0) F else 0

/-- Embedding $K\llbracket X \rrbracket \to K\llbracket X_0, X_1 \rrbracket$ along variable $1$
($U$). -/
@[expose] noncomputable def embedU (G : K⟦X⟧) : MvPowerSeries (Fin 2) K :=
  fun d ↦ if d 0 = 0 then coeff (d 1) G else 0

@[simp]
theorem coeff_embedT (F : K⟦X⟧) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (embedT K F) = if d 1 = 0 then coeff (d 0) F else 0 :=
  rfl

@[simp]
theorem coeff_embedU (G : K⟦X⟧) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (embedU K G) = if d 0 = 0 then coeff (d 1) G else 0 :=
  rfl

private lemma fin2_finsupp_eq_zero_iff (d : Fin 2 →₀ ℕ) :
    d = 0 ↔ d 0 = 0 ∧ d 1 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

@[simp]
theorem embedT_zero : embedT K 0 = 0 := by
  ext d
  simp [coeff_embedT]

@[simp]
theorem embedU_zero : embedU K 0 = 0 := by
  ext d
  simp [coeff_embedU]

@[simp]
theorem embedT_one : embedT K 1 = 1 := by
  ext d
  rw [coeff_embedT, coeff_one, MvPowerSeries.coeff_one]
  simp only [fin2_finsupp_eq_zero_iff]
  split_ifs <;> simp_all

@[simp]
theorem embedU_one : embedU K 1 = 1 := by
  ext d
  rw [coeff_embedU, coeff_one, MvPowerSeries.coeff_one]
  simp only [fin2_finsupp_eq_zero_iff]
  split_ifs <;> simp_all

theorem embedT_add (F G : K⟦X⟧) : embedT K (F + G) = embedT K F + embedT K G := by
  ext d
  simp only [coeff_embedT, map_add]
  split_ifs <;> simp

theorem embedU_add (F G : K⟦X⟧) : embedU K (F + G) = embedU K F + embedU K G := by
  ext d
  simp only [coeff_embedU, map_add]
  split_ifs <;> simp

theorem embedT_sub (F G : K⟦X⟧) : embedT K (F - G) = embedT K F - embedT K G := by
  ext d
  simp only [coeff_embedT, map_sub]
  split_ifs <;> simp

theorem embedU_sub (F G : K⟦X⟧) : embedU K (F - G) = embedU K F - embedU K G := by
  ext d
  simp only [coeff_embedU, map_sub]
  split_ifs <;> simp

theorem embedT_C (c : K) : embedT K (C c) = MvPowerSeries.C c := by
  ext d
  rw [coeff_embedT, coeff_C, MvPowerSeries.coeff_C]
  simp only [fin2_finsupp_eq_zero_iff]
  split_ifs <;> simp_all

theorem embedU_C (c : K) : embedU K (C c) = MvPowerSeries.C c := by
  ext d
  rw [coeff_embedU, coeff_C, MvPowerSeries.coeff_C]
  simp only [fin2_finsupp_eq_zero_iff]
  split_ifs <;> simp_all

/-- Coefficient of the product of a $T$-series and a $U$-series is the product of coefficients. -/
theorem coeff_embedT_mul_embedU (F G : K⟦X⟧) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (embedT K F * embedU K G) = coeff (d 0) F * coeff (d 1) G := by
  rw [MvPowerSeries.coeff_mul]
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0)
  let b : Fin 2 →₀ ℕ := Finsupp.single 1 (d 1)
  have hab : (a, b) ∈ Finset.antidiagonal d := by
    rw [Finset.mem_antidiagonal]
    ext i
    fin_cases i <;> simp [a, b]
  rw [Finset.sum_eq_single (a, b)]
  · simp [a, b]
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    have hd0 : u 0 + v 0 = d 0 := by simpa using DFunLike.congr_fun huv 0
    have hd1 : u 1 + v 1 = d 1 := by simpa using DFunLike.congr_fun huv 1
    rw [coeff_embedT, coeff_embedU]
    by_cases hu1 : u 1 = 0
    · by_cases hv0 : v 0 = 0
      · exfalso
        apply hne
        ext i <;> fin_cases i <;> simp_all [a, b]
      · simp [hv0]
    · simp [hu1]
  · intro hnot
    exact absurd hab hnot

/-- `embedT` preserves multiplication. -/
theorem embedT_mul (F G : K⟦X⟧) : embedT K (F * G) = embedT K F * embedT K G := by
  ext d
  rw [coeff_embedT, MvPowerSeries.coeff_mul]
  split_ifs with hd1
  · rw [coeff_mul]
    refine Finset.sum_bij (fun p _ ↦ (Finsupp.single 0 p.1, Finsupp.single 0 p.2))
      ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      ext k
      fin_cases k <;> simp [hij, hd1]
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      have h1 := DFunLike.congr_fun (Prod.mk.inj h).1 0
      have h2 := DFunLike.congr_fun (Prod.mk.inj h).2 0
      simp only [Finsupp.single_eq_same] at h1 h2
      exact Prod.ext h1 h2
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      have h0 : u 0 + v 0 = d 0 := by simpa using DFunLike.congr_fun huv 0
      have h1 : u 1 + v 1 = 0 := by simpa [hd1] using DFunLike.congr_fun huv 1
      refine ⟨(u 0, v 0), Finset.mem_antidiagonal.mpr h0, ?_⟩
      ext k <;> fin_cases k <;> simp <;> omega
    · rintro ⟨i, j⟩ _
      simp
  · symm
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have h1 : u 1 + v 1 = d 1 := by simpa using DFunLike.congr_fun huv 1
    rw [coeff_embedT, coeff_embedT]
    by_cases hu1 : u 1 = 0
    · have hv1 : v 1 ≠ 0 := by omega
      simp [hv1]
    · simp [hu1]

/-- `embedU` preserves multiplication. -/
theorem embedU_mul (F G : K⟦X⟧) : embedU K (F * G) = embedU K F * embedU K G := by
  ext d
  rw [coeff_embedU, MvPowerSeries.coeff_mul]
  split_ifs with hd0
  · rw [coeff_mul]
    refine Finset.sum_bij (fun p _ ↦ (Finsupp.single 1 p.1, Finsupp.single 1 p.2))
      ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      ext k
      fin_cases k <;> simp [hij, hd0]
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      have h1 := DFunLike.congr_fun (Prod.mk.inj h).1 1
      have h2 := DFunLike.congr_fun (Prod.mk.inj h).2 1
      simp only [Finsupp.single_eq_same] at h1 h2
      exact Prod.ext h1 h2
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      have h0 : u 0 + v 0 = 0 := by simpa [hd0] using DFunLike.congr_fun huv 0
      have h1 : u 1 + v 1 = d 1 := by simpa using DFunLike.congr_fun huv 1
      refine ⟨(u 1, v 1), Finset.mem_antidiagonal.mpr h1, ?_⟩
      ext k <;> fin_cases k <;> simp <;> omega
    · rintro ⟨i, j⟩ _
      simp
  · symm
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have h0 : u 0 + v 0 = d 0 := by simpa using DFunLike.congr_fun huv 0
    rw [coeff_embedU, coeff_embedU]
    by_cases hu0 : u 0 = 0
    · have hv0 : v 0 ≠ 0 := by omega
      simp [hv0]
    · simp [hu0]

/-- `embedT` preserves natural-number powers. -/
theorem embedT_pow (F : K⟦X⟧) (m : ℕ) : embedT K (F ^ m) = embedT K F ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, embedT_mul, ih]

/-- `embedU` preserves natural-number powers. -/
theorem embedU_pow (G : K⟦X⟧) (m : ℕ) : embedU K (G ^ m) = embedU K G ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, embedU_mul, ih]

/-- `embedT` preserves finite products. -/
theorem embedT_prod {ι : Type*} (s : Finset ι) (f : ι → K⟦X⟧) :
    embedT K (∏ i ∈ s, f i) = ∏ i ∈ s, embedT K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, embedT_mul, ih]

/-- `embedU` preserves finite products. -/
theorem embedU_prod {ι : Type*} (s : Finset ι) (f : ι → K⟦X⟧) :
    embedU K (∏ i ∈ s, f i) = ∏ i ∈ s, embedU K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, embedU_mul, ih]

/-- If a univariate formal power series $F$ has zero constant term, then $[X^n](F^N) = 0$ for all
$n < N$. -/
theorem coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R] {F : R⟦X⟧}
    (h0 : constantCoeff F = 0) {N n : ℕ} (hn : n < N) :
    coeff n (F ^ N) = 0 := by
  induction N generalizing n with
  | zero => omega
  | succ N ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, h0, zero_mul]
    | succ k =>
      rw [ih (by omega), mul_zero]

end BivariateSeries

end Papers.arxiv_1512_05293
