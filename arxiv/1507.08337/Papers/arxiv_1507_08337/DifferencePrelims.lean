module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah El Farissi, Zinelâabidine
   Latreuch, Benharrat Belaïdi, Asim Asiri, "On The Problem Of Entire Functions That Share a
   Small Function With Their Difference Operators", arXiv:1507.08337 (v1),
   https://arxiv.org/abs/1507.08337. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.BorelLemma
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Difference-Operator and Exponential-Polynomial Preliminaries for `arXiv:1507.08337v1`

Algebraic and difference-calculus helpers supporting the formalization of *On The Problem Of
Entire Functions That Share a Small Function With Their Difference Operators*
(`arXiv:1507.08337v1`), kept strictly inside `namespace Papers.arxiv_1507_08337`:

1. Forward-difference calculus for entire, periodic, and exponential-linear functions.
2. Polynomial shift-difference degree formulas (`P(z + a) - P(z)`).
3. Canonical constant-term grouping for finite exponential-polynomial sums via Borel's lemma.

## Main declarations

* `Papers.arxiv_1507_08337.differentiable_fwdDiff_iter`
* `Papers.arxiv_1507_08337.fwdDiff_iter_eq_zero_of_periodic`
* `Papers.arxiv_1507_08337.fwdDiff_iter_eq_zero_of_le`
* `Papers.arxiv_1507_08337.fwdDiff_iter_const_mul`
* `Papers.arxiv_1507_08337.polyShift_sub_natDegree_le`
* `Papers.arxiv_1507_08337.polyShift_sub_natDegree_eq`
* `Papers.arxiv_1507_08337.sum_cexp_poly_group_coeff_eq_zero`
* `Papers.arxiv_1507_08337.sum_cexp_poly_isolated_eq_zero`

## Source correspondence

Internal algebraic and difference-calculus support for `main.tex` (`arXiv:1507.08337v1`).
-/

@[expose] public section

open Function Polynomial ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-! ### Section 1: Forward-Difference Calculus for Entire Functions -/

section ForwardDiffHelpers

/-- Every entire function has entire forward difference `Δ_[c] f`. -/
theorem differentiable_fwdDiff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (Δ_[c] f) :=
  (hf.comp (differentiable_id.add_const c)).sub hf

/-- Every iterated forward difference `(Δ_[c])^[n] f` of an entire function is entire. -/
theorem differentiable_fwdDiff_iter {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((Δ_[c])^[n] f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (differentiable_fwdDiff hf c)

/-- Every entire function is meromorphic on `ℂ`. -/
theorem meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

/-- A finite product of entire functions is entire. -/
theorem differentiable_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun z ↦ ∏ i ∈ insert a s, f i z) = (fun z ↦ f a z * ∏ i ∈ s, f i z) := by
      ext z; exact Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The forward difference of a `c`-periodic function vanishes identically. -/
theorem fwdDiff_eq_zero_of_periodic {f : ℂ → ℂ} {c : ℂ} (hper : Function.Periodic f c) :
    Δ_[c] f = 0 := by
  ext z
  simp [fwdDiff, hper z]

/-- A function is `c`-periodic if and only if `Δ_[c] f = 0`. -/
theorem periodic_iff_fwdDiff_eq_zero {f : ℂ → ℂ} {c : ℂ} :
    Function.Periodic f c ↔ Δ_[c] f = 0 := by
  constructor
  · exact fwdDiff_eq_zero_of_periodic
  · intro h z
    exact sub_eq_zero.mp (congrFun h z)

/-- Iterated forward difference of order `n ≥ 1` of a `c`-periodic function vanishes. -/
theorem fwdDiff_iter_eq_zero_of_periodic {f : ℂ → ℂ} {c : ℂ} (hper : Function.Periodic f c)
    {n : ℕ} (hn : 1 ≤ n) : (Δ_[c])^[n] f = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one,
    fwdDiff_eq_zero_of_periodic hper]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; ext z; simp [fwdDiff]

/-- If `(Δ_[c])^[m] f = 0` and `m ≤ n`, then `(Δ_[c])^[n] f = 0`. -/
theorem fwdDiff_iter_eq_zero_of_le {f : ℂ → ℂ} {c : ℂ} {m n : ℕ}
    (hm : (Δ_[c])^[m] f = 0) (hmn : m ≤ n) : (Δ_[c])^[n] f = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  rw [Nat.add_comm, Function.iterate_add_apply, hm]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; ext z; simp [fwdDiff]

/-- Iterated forward difference distributes over subtraction. -/
theorem fwdDiff_iter_sub (c : ℂ) (f g : ℂ → ℂ) (n : ℕ) :
    (Δ_[c])^[n] (f - g) = (Δ_[c])^[n] f - (Δ_[c])^[n] g := by
  rw [sub_eq_add_neg, fwdDiff_iter_add]
  have hneg : (Δ_[c])^[n] (-g) = -((Δ_[c])^[n] g) := by
    simpa [neg_one_smul] using fwdDiff_iter_const_smul c (-1 : ℂ) g n
  rw [hneg, sub_eq_add_neg]

/-- Iterated forward difference commutes with scalar multiplication by a complex constant. -/
theorem fwdDiff_iter_const_mul (c a : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    (Δ_[c])^[n] (fun z ↦ a * f z) = fun z ↦ a * (Δ_[c])^[n] f z := by
  simpa [Pi.smul_def, smul_eq_mul] using fwdDiff_iter_const_smul c a f n

/-- Iterated forward difference of order `n ≥ 1` with zero step `c = 0` vanishes identically. -/
theorem fwdDiff_iter_zero_step (f : ℂ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (Δ_[(0 : ℂ)])^[n] f = 0 :=
  fwdDiff_iter_eq_zero_of_periodic (fun z ↦ by simp) hn

/-- If `(Δ_[c])^[n] f ≠ 0` for `n ≥ 1`, then `c ≠ 0`. -/
theorem step_ne_zero_of_fwdDiff_iter_ne_zero {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0) : c ≠ 0 := by
  rintro rfl
  exact hΔ (fwdDiff_iter_zero_step f hn)

/-- If `(Δ_[c])^[n] f ≠ 0` for `n ≥ 1`, then `f` is non-periodic of period `c`. -/
theorem not_periodic_of_fwdDiff_iter_ne_zero {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0) : ¬ Function.Periodic f c :=
  fun hper ↦ hΔ (fwdDiff_iter_eq_zero_of_periodic hper hn)

/-- If `f` is non-periodic of period `c`, then `c ≠ 0` and `f` is nonconstant. -/
theorem step_ne_zero_and_nonconst_of_not_periodic {f : ℂ → ℂ} {c : ℂ}
    (hnp : ¬ Function.Periodic f c) : c ≠ 0 ∧ ∃ z w : ℂ, f z ≠ f w := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact hnp (fun z ↦ by simp)
  · by_contra hconst
    push Not at hconst
    exact hnp fun z ↦ hconst (z + c) z

/-- If `(Δ_[c])^[n] f ≠ 0` for `n ≥ 1`, then `f` is nonconstant. -/
theorem nonconst_of_fwdDiff_iter_ne_zero {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0) : ∃ z w : ℂ, f z ≠ f w :=
  (step_ne_zero_and_nonconst_of_not_periodic (not_periodic_of_fwdDiff_iter_ne_zero hn hΔ)).2

/-- Iterated forward difference of `z ↦ exp (α * z + β)`. -/
theorem fwdDiff_iter_cexp_linear (c α β : ℂ) (n : ℕ) (z : ℂ) :
    (Δ_[c])^[n] (fun w ↦ Complex.exp (α * w + β)) z =
      (Complex.exp (α * c) - 1) ^ n * Complex.exp (α * z + β) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (z + c), ih z, pow_succ]
    have hmul : Complex.exp (α * (z + c) + β) =
        Complex.exp (α * c) * Complex.exp (α * z + β) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hmul]
    ring

/-- Forward difference of a product when the first factor is `c`-periodic. -/
theorem fwdDiff_mul_of_periodic_left {p f : ℂ → ℂ} {c : ℂ} (hp : Function.Periodic p c) :
    Δ_[c] (fun z ↦ p z * f z) = fun z ↦ p z * Δ_[c] f z := by
  ext z
  simp only [fwdDiff, hp z]
  ring

/-- Iterated forward difference of a product when the first factor is `c`-periodic. -/
theorem fwdDiff_iter_mul_of_periodic_left {p f : ℂ → ℂ} {c : ℂ} (hp : Function.Periodic p c)
    (n : ℕ) : (Δ_[c])^[n] (fun z ↦ p z * f z) = fun z ↦ p z * (Δ_[c])^[n] f z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, fwdDiff_mul_of_periodic_left hp, ih,
      ← Function.iterate_succ_apply]

/-- Iterated forward difference `(Δ_[c])^[n] f z` expressed as a complex binomial sum. -/
theorem fwdDiff_iter_eq_sum_complex (c : ℂ) (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (Δ_[c])^[n] f z =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * f (z + (k : ℂ) * c) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rfl

/-- If `Δ_[c]^[2] f = Δ_[c] f`, then `(Δ_[c])^[k] f = Δ_[c] f` for every `k ≥ 1`. -/
theorem fwdDiff_iter_eq_fwdDiff_of_sq_eq {f : ℂ → ℂ} {c : ℂ}
    (h : (Δ_[c])^[2] f = Δ_[c] f) {k : ℕ} (hk : 1 ≤ k) :
    (Δ_[c])^[k] f = Δ_[c] f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (Δ_[c])^[1 + (m + 1)] f = Δ_[c] ((Δ_[c])^[1 + m] f) := by
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.iterate_succ_apply']
    rw [hstep, ih]
    simpa [Function.iterate_succ_apply'] using h

/-- If `f` is entire of finite Nevanlinna order, so is `(Δ_[c])^[n] f`. -/
theorem isFiniteNevanlinnaOrder_fwdDiff_iter {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hof : IsFiniteNevanlinnaOrder f) (c : ℂ) (n : ℕ) :
    IsFiniteNevanlinnaOrder ((Δ_[c])^[n] f) := by
  rw [← nevanlinnaOrder_lt_top_iff] at hof ⊢
  exact (nevanlinnaOrder_fwdDiff_iter_le (meromorphic_of_differentiable hf) c n).trans_lt hof

/-- Finite-order entire functions are closed under subtraction. -/
theorem isFiniteNevanlinnaOrder_sub {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hof : IsFiniteNevanlinnaOrder f)
    (hog : IsFiniteNevanlinnaOrder g) : IsFiniteNevanlinnaOrder (f - g) := by
  rw [← nevanlinnaOrder_lt_top_iff] at hof hog ⊢
  exact (nevanlinnaOrder_sub_le (meromorphic_of_differentiable hf)
    (meromorphic_of_differentiable hg)).trans_lt (max_lt hof hog)

/-- Finite-order entire functions are closed under addition. -/
theorem isFiniteNevanlinnaOrder_add {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hof : IsFiniteNevanlinnaOrder f)
    (hog : IsFiniteNevanlinnaOrder g) : IsFiniteNevanlinnaOrder (f + g) := by
  rw [← nevanlinnaOrder_lt_top_iff] at hof hog ⊢
  exact (nevanlinnaOrder_add_le (meromorphic_of_differentiable hf)
    (meromorphic_of_differentiable hg)).trans_lt (max_lt hof hog)

end ForwardDiffHelpers

/-! ### Section 2: Polynomial Shift and Difference Degree Formulas -/

section PolynomialShift

/-- The shifted polynomial `P(X + C a)`. -/
noncomputable def polyShift (P : ℂ[X]) (a : ℂ) : ℂ[X] :=
  P.comp (X + C a)

theorem polyShift_def (P : ℂ[X]) (a : ℂ) : polyShift P a = P.comp (X + C a) := rfl

@[simp]
theorem eval_polyShift (P : ℂ[X]) (a z : ℂ) : (polyShift P a).eval z = P.eval (z + a) := by
  simp [polyShift]

@[simp]
theorem polyShift_zero (P : ℂ[X]) : polyShift P 0 = P := by
  simp [polyShift]

theorem polyShift_add (P : ℂ[X]) (a b : ℂ) :
    polyShift (polyShift P a) b = polyShift P (a + b) := by
  apply Polynomial.funext
  intro z
  simp [add_assoc, add_comm b a]

@[simp]
theorem natDegree_polyShift (P : ℂ[X]) (a : ℂ) : (polyShift P a).natDegree = P.natDegree := by
  rw [polyShift, natDegree_comp, natDegree_X_add_C, mul_one]

@[simp]
theorem leadingCoeff_polyShift (P : ℂ[X]) (a : ℂ) :
    (polyShift P a).leadingCoeff = P.leadingCoeff := by
  rw [polyShift, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_pos.ne')]
  have hm : (X + C a).Monic := monic_X_add_C a
  rw [hm.leadingCoeff, one_pow, mul_one]

theorem coeff_natDegree_polyShift (P : ℂ[X]) (a : ℂ) :
    (polyShift P a).coeff P.natDegree = P.leadingCoeff := by
  have hdeg := natDegree_polyShift P a
  rw [← hdeg, Polynomial.leadingCoeff]
  exact leadingCoeff_polyShift P a

/-- The `X^(d-1)` coefficient of `(X + C a)^d` for `1 ≤ d` is `d * a`. -/
private lemma coeff_sub_one_X_add_C_pow (a : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    ((X + C a) ^ d).coeff (d - 1) = (d : ℂ) * a := by
  rw [add_pow]
  change Polynomial.lcoeff ℂ (d - 1) _ = _
  rw [map_sum]
  have hmem : d - 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (d - 1)]
  · simp only [Polynomial.lcoeff_apply]
    have hsub : d - (d - 1) = 1 := by omega
    rw [hsub, pow_one, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_X_pow_self]
    have hch : d.choose (d - 1) = d := by
      have := Nat.choose_symm (by omega : 1 ≤ d)
      simpa using this
    rw [hch]
    ring
  · intro k _ hne
    simp only [Polynomial.lcoeff_apply]
    rw [← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_X_pow]
    simp [hne.symm]
  · intro hnot; exact absurd hmem hnot

/-- The `(d - 1)`-th coefficient of `polyShift P a - P` equals `d * a * P.leadingCoeff`
when `d = P.natDegree ≥ 1`. -/
theorem coeff_pred_polyShift_sub (P : ℂ[X]) (a : ℂ) (hP : 1 ≤ P.natDegree) :
    (polyShift P a - P).coeff (P.natDegree - 1) = (P.natDegree : ℂ) * a * P.leadingCoeff := by
  set d := P.natDegree
  have hsum : polyShift P a = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * (X + C a) ^ k := by
    conv_lhs => rw [polyShift, P.as_sum_range_C_mul_X_pow, sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hcoeff_sum : (polyShift P a).coeff (d - 1) =
      ∑ k ∈ Finset.range (d + 1), (C (P.coeff k) * (X + C a) ^ k).coeff (d - 1) := by
    rw [hsum]
    exact map_sum (Polynomial.lcoeff ℂ (d - 1)) _ _
  have hd_eq : d + 1 = (d - 1) + 1 + 1 := by omega
  have hd_mid : d - 1 + 1 = d := by omega
  have hlow : ∑ k ∈ Finset.range (d - 1), (C (P.coeff k) * (X + C a) ^ k).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    apply coeff_eq_zero_of_natDegree_lt
    have hlt : k < d - 1 := Finset.mem_range.mp hk
    calc (C (P.coeff k) * (X + C a) ^ k).natDegree
        ≤ (C (P.coeff k)).natDegree + ((X + C a) ^ k).natDegree := natDegree_mul_le
      _ ≤ 0 + k * (X + C a).natDegree := add_le_add (natDegree_C _).le natDegree_pow_le
      _ = k := by simp
      _ < d - 1 := hlt
  have hmid : (C (P.coeff (d - 1)) * (X + C a) ^ (d - 1)).coeff (d - 1) = P.coeff (d - 1) := by
    rw [coeff_C_mul]
    have hm : ((X + C a) ^ (d - 1)).Monic := (monic_X_add_C a).pow (d - 1)
    have hdeg : ((X + C a) ^ (d - 1)).natDegree = d - 1 := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have hlead : ((X + C a) ^ (d - 1)).coeff (d - 1) = 1 := by
      simpa [Polynomial.leadingCoeff, hdeg] using hm.leadingCoeff
    rw [hlead, mul_one]
  have htop : (C (P.coeff d) * (X + C a) ^ d).coeff (d - 1) =
      (d : ℂ) * a * P.leadingCoeff := by
    rw [coeff_C_mul, coeff_sub_one_X_add_C_pow a hP]
    change P.leadingCoeff * ((d : ℂ) * a) = _
    ring
  rw [coeff_sub, hcoeff_sum, hd_eq, Finset.sum_range_succ, Finset.sum_range_succ, hd_mid,
    hlow, hmid, htop]
  ring

/-- For every polynomial `P : ℂ[X]` and `a : ℂ`, `(polyShift P a - P).natDegree ≤ P.natDegree - 1`.
-/
theorem polyShift_sub_natDegree_le (P : ℂ[X]) (a : ℂ) :
    (polyShift P a - P).natDegree ≤ P.natDegree - 1 := by
  by_cases h0 : P.natDegree = 0
  · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC]
    simp [polyShift]
  · have hpos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero h0
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hge : P.natDegree ≤ k := by omega
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [coeff_sub, coeff_natDegree_polyShift, Polynomial.leadingCoeff, sub_self]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_polyShift]),
        coeff_eq_zero_of_natDegree_lt hgt, sub_zero]

/-- For `1 ≤ P.natDegree` and `a ≠ 0`, `(polyShift P a - P).natDegree = P.natDegree - 1`. -/
theorem polyShift_sub_natDegree_eq {P : ℂ[X]} {a : ℂ} (hP : 1 ≤ P.natDegree) (ha : a ≠ 0) :
    (polyShift P a - P).natDegree = P.natDegree - 1 := by
  refine le_antisymm (polyShift_sub_natDegree_le P a) (le_natDegree_of_ne_zero ?_)
  rw [coeff_pred_polyShift_sub P a hP]
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ha)
    (Polynomial.leadingCoeff_ne_zero.mpr hP0)

/-- The `d`-th coefficient of `polyShift P a` equals `P.coeff d` when `P.natDegree ≤ d`. -/
theorem coeff_polyShift_of_natDegree_le {P : ℂ[X]} {d : ℕ} (hP : P.natDegree ≤ d) (a : ℂ) :
    (polyShift P a).coeff d = P.coeff d := by
  rcases eq_or_lt_of_le hP with rfl | hlt
  · exact coeff_natDegree_polyShift P a
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_polyShift]),
      coeff_eq_zero_of_natDegree_lt hlt]

/-- Shifting a polynomial by `a` and subtracting `b`-shifted polynomial drops degree by `1`
when `a ≠ b` and `1 ≤ P.natDegree`. -/
theorem polyShift_sub_polyShift_natDegree_eq {P : ℂ[X]} {a b : ℂ}
    (hP : 1 ≤ P.natDegree) (hab : a ≠ b) :
    (polyShift P a - polyShift P b).natDegree = P.natDegree - 1 := by
  have heq : polyShift P a - polyShift P b = polyShift (polyShift P (a - b) - P) b := by
    apply Polynomial.funext; intro z; simp
  rw [heq, natDegree_polyShift]
  exact polyShift_sub_natDegree_eq hP (sub_ne_zero.mpr hab)

/-- If `f` is a polynomial `p.eval` and `1 ≤ n`, then `(Δ_[c])^[n] p.eval` is a polynomial
evaluation of strictly smaller degree whenever `1 ≤ p.natDegree`. -/
theorem exists_poly_fwdDiff_iter_natDegree_lt (p : ℂ[X]) (c : ℂ) {n : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p.natDegree) :
    ∃ q : ℂ[X], (Δ_[c])^[n] p.eval = q.eval ∧ q.natDegree < p.natDegree := by
  have hstep : ∀ (r : ℂ[X]), ∃ r' : ℂ[X], Δ_[c] r.eval = r'.eval ∧
      r'.natDegree ≤ r.natDegree - 1 := fun r ↦
    ⟨polyShift r c - r, funext fun z ↦ by simp [fwdDiff], polyShift_sub_natDegree_le r c⟩
  have hiter : ∀ (k : ℕ) (r : ℂ[X]), ∃ q : ℂ[X], (Δ_[c])^[k] r.eval = q.eval ∧
      q.natDegree ≤ r.natDegree - k := by
    intro k
    induction k with
    | zero => intro r; exact ⟨r, rfl, by simp⟩
    | succ k ih =>
      intro r
      obtain ⟨r₁, hr₁_eq, hr₁_deg⟩ := hstep r
      obtain ⟨q, hq_eq, hq_deg⟩ := ih r₁
      refine ⟨q, ?_, by omega⟩
      rw [Function.iterate_succ_apply, hr₁_eq, hq_eq]
  obtain ⟨q, hq_eq, hq_deg⟩ := hiter n p
  exact ⟨q, hq_eq, by omega⟩

end PolynomialShift

/-! ### Section 3: Constant-Term Grouping for Exponential-Polynomial Sums -/

section ExpPolyGrouping

/-- Strip the constant term from a polynomial so that two polynomials differ by a constant if
and only if their `polyZeroPart` values coincide. -/
noncomputable def polyZeroPart (P : ℂ[X]) : ℂ[X] :=
  P - C (P.coeff 0)

theorem polyZeroPart_def (P : ℂ[X]) : polyZeroPart P = P - C (P.coeff 0) := rfl

@[simp]
theorem coeff_zero_polyZeroPart (P : ℂ[X]) : (polyZeroPart P).coeff 0 = 0 := by
  simp [polyZeroPart]

theorem coeff_polyZeroPart_of_pos (P : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) :
    (polyZeroPart P).coeff k = P.coeff k := by
  have hk0 : k ≠ 0 := by omega
  simp [polyZeroPart, coeff_C, hk0]

theorem polyZeroPart_eq_iff (P Q : ℂ[X]) :
    polyZeroPart P = polyZeroPart Q ↔ (P - Q).natDegree = 0 := by
  constructor
  · intro h
    have hsub : P - Q = C (P.coeff 0 - Q.coeff 0) := by
      have : P - C (P.coeff 0) = Q - C (Q.coeff 0) := h
      rw [map_sub]
      linear_combination this
    rw [hsub, natDegree_C]
  · intro hdeg
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [coeff_sub] at hC
    dsimp only [polyZeroPart]
    rw [map_sub] at hC
    linear_combination hC

theorem one_le_natDegree_sub_of_polyZeroPart_ne {P Q : ℂ[X]}
    (h : polyZeroPart P ≠ polyZeroPart Q) :
    1 ≤ (polyZeroPart P - polyZeroPart Q).natDegree := by
  by_contra hlt
  have hdeg0 : (polyZeroPart P - polyZeroPart Q).natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : (polyZeroPart P - polyZeroPart Q).coeff 0 = 0 := by simp
  rw [hc0, map_zero] at hC
  exact h (sub_eq_zero.mp hC)

/-- **Exponential-polynomial grouping via Borel's lemma**: if a finite complex linear combination
`∑ i ∈ s, a i * exp ((Q i).eval z)` vanishes for all `z : ℂ`, then for every constant-difference
class `q : ℂ[X]`, the grouped constant coefficient
`∑ i ∈ s.filter (fun i ↦ polyZeroPart (Q i) = q), a i * exp ((Q i).coeff 0)` is zero. -/
theorem sum_cexp_poly_group_coeff_eq_zero {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (Q : ι → ℂ[X])
    (hsum : ∀ z : ℂ, (∑ i ∈ s, a i * Complex.exp ((Q i).eval z)) = 0)
    (q : ℂ[X]) :
    (∑ i ∈ s.filter (fun i ↦ polyZeroPart (Q i) = q),
      a i * Complex.exp ((Q i).coeff 0)) = 0 := by
  classical
  let T : Finset ℂ[X] := s.image (fun i ↦ polyZeroPart (Q i))
  by_cases hq : q ∈ T
  · let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let P : Fin T.card → ℂ[X] := fun j ↦ (e j).val
    let c : Fin T.card → ℂ[X] := fun j ↦
      C (∑ i ∈ s.filter (fun i ↦ polyZeroPart (Q i) = (e j).val),
        a i * Complex.exp ((Q i).coeff 0))
    have hP_pair : Pairwise fun j₁ j₂ : Fin T.card ↦ 1 ≤ (P j₁ - P j₂).natDegree := by
      intro j₁ j₂ hne
      have hne' : (e j₁).val ≠ (e j₂).val := fun hval ↦
        hne (e.injective (Subtype.ext hval))
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (e j₁).property
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (e j₂).property
      dsimp only [P]
      rw [← hi₁, ← hi₂] at hne' ⊢
      exact one_le_natDegree_sub_of_polyZeroPart_ne hne'
    have hsum_T : ∀ z : ℂ,
        (∑ j : Fin T.card, (c j).eval z * Complex.exp ((P j).eval z)) = 0 := by
      intro z
      have hrew : (∑ j : Fin T.card, (c j).eval z * Complex.exp ((P j).eval z)) =
          ∑ r ∈ T, (∑ i ∈ s.filter (fun i ↦ polyZeroPart (Q i) = r),
            a i * Complex.exp ((Q i).coeff 0)) * Complex.exp (r.eval z) := by
        rw [← Finset.sum_coe_sort T]
        refine Fintype.sum_equiv e _ _ fun j ↦ ?_
        simp only [c, P, Polynomial.eval_C]
      rw [hrew]
      have hfib : ∑ r ∈ T, (∑ i ∈ s.filter (fun i ↦ polyZeroPart (Q i) = r),
            a i * Complex.exp ((Q i).coeff 0)) * Complex.exp (r.eval z) =
          ∑ i ∈ s, a i * Complex.exp ((Q i).eval z) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ polyZeroPart (Q i))
          (fun i hi ↦ Finset.mem_image_of_mem (fun i ↦ polyZeroPart (Q i)) hi)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hqi : polyZeroPart (Q i) = r := (Finset.mem_filter.mp hi).2
        have hdecomp : (Q i).eval z = (Q i).coeff 0 + r.eval z := by
          rw [← hqi, polyZeroPart, eval_sub, eval_C]; ring
        rw [hdecomp, Complex.exp_add, mul_assoc]
      rw [hfib, hsum z]
    have hall := (sum_cexp_polynomial_eq_zero_iff hP_pair).mp hsum_T
    have hc_eq := hall (e.symm ⟨q, hq⟩)
    dsimp only [c] at hc_eq
    rw [Equiv.apply_symm_apply] at hc_eq
    exact Polynomial.C_eq_zero.mp hc_eq
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hmem : q ∈ T := Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2⟩
    exact absurd hmem hq

/-- If an index `i₀ ∈ s` has an isolated `polyZeroPart` among all indices of `s` in a vanishing
exponential-polynomial sum, then its coefficient `a i₀` is zero. -/
theorem sum_cexp_poly_isolated_eq_zero {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (Q : ι → ℂ[X])
    (hsum : ∀ z : ℂ, (∑ i ∈ s, a i * Complex.exp ((Q i).eval z)) = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiso : ∀ i ∈ s, polyZeroPart (Q i) = polyZeroPart (Q i₀) → i = i₀) :
    a i₀ = 0 := by
  classical
  have hgrp := sum_cexp_poly_group_coeff_eq_zero s a Q hsum (polyZeroPart (Q i₀))
  have hfilt : s.filter (fun i ↦ polyZeroPart (Q i) = polyZeroPart (Q i₀)) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi, heq⟩ ↦ hiso i hi heq, by rintro rfl; exact ⟨hi₀, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton] at hgrp
  exact (mul_eq_zero.mp hgrp).resolve_right (Complex.exp_ne_zero _)

end ExpPolyGrouping

end Papers.arxiv_1507_08337
