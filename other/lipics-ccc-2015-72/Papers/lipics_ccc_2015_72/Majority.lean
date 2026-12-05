module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhowmick, Shachar Lovett,
   "Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds", lipics-ccc-2015-72, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.72. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_ccc_2015_72.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import PaperLib.Combinatorics.Additive.NonClassicalPolynomial
import PaperLib.Combinatorics.BooleanFunction.MajoritySpectrum
import PaperLib.Computability.Circuit.SmolenskyLowerBound
import Papers.lipics_ccc_2015_72.TaoZiegler

/-!
# Majority Correlation and Lower Bounds for Nonclassical Polynomials

Formalizes Section 4 (Theorems 4.1 and 4.2), the classical Razborov–Smolensky bound over
$\mathbb{F}_2$, and Theorems 1.2 and 1.3 of Abhishek Bhowmick and Shachar Lovett,
*Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds* (LIPIcs CCC 2015,
doi:10.4230/LIPIcs.CCC.2015.72).

All proofs use standard Lean axioms only.

## Main results

* `theorem_4_1`: construction of a nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$ of
  degree at most $\lfloor \log_2 n \rfloor + 1$ with constant correlation $\Omega(1)$ with
  $(-1)^{\mathrm{MAJ}(x)}$ (Theorem 4.1).
* `theorem_1_2`: Boolean-cube correlation form of Theorem 4.1 (Theorem 1.2).
* `razborov_smolensky_majority`: classical Razborov–Smolensky upper bound $1/2 + O(D / \sqrt{n})$
  on agreement with $\mathrm{MAJ}_n$ for degree-$\le D$ polynomials over $\mathbb{F}_2$.
* `theorem_4_2`: agreement upper bound $1/2 + O(2^k d / \sqrt{n})$ for degree-$\le d$,
  depth-$< k$ nonclassical polynomials approximating $\mathrm{MAJ}_n$ (Theorem 4.2).
* `theorem_1_3`: agreement upper bound $1/2 + O(d 2^d / \sqrt{n})$ for degree-$\le d$
  nonclassical polynomials approximating $\mathrm{MAJ}_n$ (Theorem 1.3).
-/

namespace Papers.lipics_ccc_2015_72

open Finset
open scoped BigOperators

public section

/-! ### Combinatorial and Polynomial Helpers -/

private lemma boolToZMod_apply {m n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolToZMod (m := m) b i = if b i then 1 else 0 := rfl

private lemma hammingWeight_eq_sum {p n : ℕ} (x : Fin n → ZMod p) :
    hammingWeight x = ∑ i : Fin n, (x i).val := rfl

private def boolToZModTwoEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) where
  toFun := boolToZMod (m := 2)
  invFun x i := decide (x i = 1)
  left_inv b := by
    ext i
    change decide (boolToZMod (m := 2) b i = 1) = b i
    rw [boolToZMod_apply]
    cases hbi : b i <;> simp
  right_inv x := by
    ext i; rw [boolToZMod_apply]
    have hv : x i = 0 ∨ x i = 1 := by generalize x i = v; revert v; decide
    rcases hv with h | h <;> simp [h]

private lemma expect_boolToZMod_eq {n : ℕ} (F : (Fin n → ZMod 2) → ℂ) :
    (𝔼 b : Fin n → Bool, F (boolToZMod b)) = 𝔼 x : Fin n → ZMod 2, F x :=
  Fintype.expect_equiv (boolToZModTwoEquiv n) _ _ fun _ ↦ rfl

private lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by revert v; decide
private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := by decide
private lemma zmod2_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private def suppZMod {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = 1

private lemma mem_suppZMod_iff {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    i ∈ suppZMod x ↔ x i = 1 := by simp [suppZMod]

private lemma hammingWeight_eq_card_supp {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight x = (suppZMod x).card := by
  rw [hammingWeight_eq_sum, suppZMod, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h, zmod2_val_one]

private lemma hammingWeight_le {n : ℕ} (x : Fin n → ZMod 2) : hammingWeight x ≤ n := by
  rw [hammingWeight_eq_card_supp]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private def suppZModEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun := suppZMod
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := by ext i; rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [suppZMod, h]
  right_inv s := by ext i; simp [suppZMod]

private lemma card_filter_hammingWeight_eq (n i : ℕ) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ hammingWeight x = i).card = n.choose i := by
  have heq :
      (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ hammingWeight x = i).card =
        (Finset.univ.filter fun s : Finset (Fin n) ↦ s.card = i).card := by
    refine Finset.card_bij (fun x _ ↦ suppZMod x) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, (hammingWeight_eq_card_supp x).symm.trans hx.2⟩
    · intro x₁ _ x₂ _ h; exact (suppZModEquiv n).injective h
    · intro s hs; rw [Finset.mem_filter] at hs
      refine ⟨(suppZModEquiv n).symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hammingWeight_eq_card_supp]
        exact congrArg Finset.card ((suppZModEquiv n).apply_symm_apply s) |>.trans hs.2
      · exact (suppZModEquiv n).apply_symm_apply s
  rw [heq]
  have hps :
      (Finset.univ.filter fun s : Finset (Fin n) ↦ s.card = i) =
        Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by ext s; simp
  rw [hps, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_over_hammingWeight {n : ℕ} {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ x : Fin n → ZMod 2, g (hammingWeight x) =
      ∑ i ∈ Finset.range (n + 1), n.choose i • g i := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
      hammingWeight x ∈ Finset.range (n + 1) :=
    fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun x hx ↦ congrArg g (Finset.mem_filter.mp hx).2),
    Finset.sum_const, card_filter_hammingWeight_eq n i]

private lemma isGroupPolynomialOfDegLe_sum {Y G ι : Type*} [AddCommMonoid Y] [AddCommGroup G]
    {d : ℕ} (s : Finset ι) {f : ι → Y → G}
    (hf : ∀ i ∈ s, GroupPolynomial.IsGroupPolynomialOfDegLe d (f i)) :
    GroupPolynomial.IsGroupPolynomialOfDegLe d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isNonclassicalPolyOfDegLe_linear_hammingWeight {n k : ℕ} (hk : 1 ≤ k) (A : ℤ) :
    IsNonclassicalPolyOfDegLe 2 n k
      (fun x : Fin n → ZMod 2 ↦
        (((A * (hammingWeight x : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k : UnitAddCircle)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmono (j : Fin n) :
      GroupPolynomial.IsGroupPolynomialOfDegLe k
        (MultilinearMap.nonClassicalMonomial 2 k (Pi.single j 1)) :=
    MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial (by simp [hk])
  have hsum :
      GroupPolynomial.IsGroupPolynomialOfDegLe k
        (A • ∑ j : Fin n, MultilinearMap.nonClassicalMonomial 2 k (Pi.single j 1)) :=
    (isGroupPolynomialOfDegLe_sum Finset.univ fun j _ ↦ hmono j).smul A
  convert hsum using 1
  ext x
  simp only [Pi.smul_apply, Finset.sum_apply, MultilinearMap.nonClassicalMonomial_apply]
  have hterm (j : Fin n) :
      (((∏ i : Fin n, ((x i).val : ℤ) ^ (Pi.single j (1 : ℕ) i) : ℤ) : ℝ) /
          ((2 : ℕ) : ℝ) ^ ((k - ∑ i : Fin n, Pi.single j (1 : ℕ) i) / (2 - 1) + 1) :
            UnitAddCircle) =
        ((((x j).val : ℝ) / (2 : ℝ) ^ k : ℝ) : UnitAddCircle) := by
    have hprod : (∏ i : Fin n, ((x i).val : ℤ) ^ (Pi.single j (1 : ℕ) i)) = ((x j).val : ℤ) := by
      rw [Finset.prod_eq_single j]
      · simp [Pi.single_eq_same]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsum1 : ∑ i : Fin n, Pi.single j (1 : ℕ) i = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hprod, hsum1, show (k - 1) / (2 - 1) + 1 = k by omega]; push_cast; rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← QuotientAddGroup.mk_sum, ← AddCircle.coe_zsmul]
  congr 1; rw [hammingWeight_eq_sum]; simp only [zsmul_eq_mul]; push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Section 4.1: Constructing a Low-Degree Nonclassical Polynomial Correlated with Majority -/

private lemma clog_two_le_floor_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.clog 2 n ≤ Nat.floor (Real.logb 2 n) + 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : Real.logb 2 (n : ℝ) < (Nat.floor (Real.logb 2 (n : ℝ)) + 1 : ℕ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hrpow : (n : ℝ) < (2 : ℝ) ^ ((Nat.floor (Real.logb 2 (n : ℝ)) + 1 : ℕ) : ℝ) :=
    calc (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      _ < (2 : ℝ) ^ ((Nat.floor (Real.logb 2 (n : ℝ)) + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_natCast] at hrpow; exact_mod_cast hrpow.le

private lemma pow_clog_two_lt_two_mul {n : ℕ} (hn : 2 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  have hk1 : 1 ≤ Nat.clog 2 n := by
    by_contra hlt; have hk0 : Nat.clog 2 n = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) n; rw [hk0, pow_zero] at hle; omega
  have hnot : ¬ Nat.clog 2 n ≤ Nat.clog 2 n - 1 := by omega
  rw [Nat.clog_le_iff_le_pow (by decide)] at hnot
  have : 2 ^ (Nat.clog 2 n - 1) < n := Nat.lt_of_not_ge hnot
  rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ']; omega

private lemma cosh_le_exp_half_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have h1 := Real.exp_bound ht (n := 4) (by norm_num)
  have h2 := Real.exp_bound (by simpa using ht : |-t| ≤ 1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at h1 h2
  norm_num at h1 h2
  have h1' : Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + 5 / 96 * |t| ^ 4 := by
    linarith [(abs_le.mp h1).2]
  have h2' : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + 5 / 96 * |t| ^ 4 := by
    have hneg : (-t) ^ 2 = t ^ 2 := by ring
    have hneg3 : (-t) ^ 3 = -(t ^ 3) := by ring
    have hneg4 : |-t| ^ 4 = |t| ^ 4 := by simp
    linarith [(abs_le.mp h2).2, hneg, hneg3, hneg4]
  have habs4 : |t| ^ 4 = t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hcosh : Real.cosh t ≤ 1 + t ^ 2 / 2 + 5 / 96 * t ^ 4 := by
    rw [Real.cosh_eq]; linarith [habs4]
  have hexp : 1 + t ^ 2 / 2 + t ^ 4 / 8 ≤ Real.exp (t ^ 2 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at h
    norm_num at h; linarith [show (t ^ 2 / 2) ^ 2 / 2 = t ^ 4 / 8 by ring]
  have ht4 : 5 / 96 * t ^ 4 ≤ t ^ 4 / 8 := by nlinarith [pow_nonneg (sq_nonneg t) 2]
  linarith

private lemma hoeffding_lower_tail {n J : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hb_le : 2 * b ≤ Real.sqrt n) (hJ : b * Real.sqrt n < (J : ℝ) + 1) (hn_pos : 0 < n) :
    (∑ j ∈ Finset.Ioc J (n / 2), (n.choose (n / 2 - j) : ℝ)) / (2 : ℝ) ^ n ≤
      Real.exp (-2 * b ^ 2) := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_r
  let t : ℝ := 2 * b / Real.sqrt n
  have ht0 : 0 ≤ t := by positivity
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht0, div_le_one hsqrtn_pos]; exact hb_le
  have hexp_term (j : ℕ) (hj : j ∈ Finset.Ioc J (n / 2)) :
      Real.exp (4 * b ^ 2) * (n.choose (n / 2 - j) : ℝ) ≤
        (n.choose (n / 2 - j) : ℝ) * Real.exp (t * ((n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ))) := by
    have hj_gt : J + 1 ≤ j := (Finset.mem_Ioc.mp hj).1
    have hj_le : j ≤ n / 2 := (Finset.mem_Ioc.mp hj).2
    have hlin_nat : 2 * (J + 1) ≤ n - 2 * (n / 2 - j) := by omega
    have hlin_real : 2 * b * Real.sqrt n ≤ (n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ) := by
      have hcast1 : ((2 * (J + 1) : ℕ) : ℝ) ≤ ((n - 2 * (n / 2 - j) : ℕ) : ℝ) := by
        exact_mod_cast hlin_nat
      have hcast2 : ((n - 2 * (n / 2 - j) : ℕ) : ℝ) = (n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hcast3 : 2 * ((J : ℝ) + 1) = ((2 * (J + 1) : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hexp_le :
        Real.exp (4 * b ^ 2) ≤ Real.exp (t * ((n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ))) := by
      apply Real.exp_le_exp.mpr
      calc 4 * b ^ 2 = t * (2 * b * Real.sqrt n) := by
            simp only [t]; field_simp [hsqrtn_pos.ne']; ring
        _ ≤ t * ((n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hlin_real ht0
    rw [mul_comm (Real.exp (4 * b ^ 2))]
    exact mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
  let s' : Finset ℕ := (Finset.Ioc J (n / 2)).image (fun j ↦ n / 2 - j)
  have hsum_eq_img :
      ∑ j ∈ Finset.Ioc J (n / 2),
          (n.choose (n / 2 - j) : ℝ) * Real.exp (t * ((n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ))) =
        ∑ k ∈ s', (n.choose k : ℝ) * Real.exp (t * ((n : ℝ) - 2 * (k : ℝ))) := by
    symm
    refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ ?_
    have h1 := (Finset.mem_Ioc.mp hj₁).2
    have h2 := (Finset.mem_Ioc.mp hj₂).2
    omega
  have hs'_sub : s' ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hj_le := (Finset.mem_Ioc.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have hsum_inj :
      ∑ j ∈ Finset.Ioc J (n / 2),
          (n.choose (n / 2 - j) : ℝ) * Real.exp (t * ((n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ))) ≤
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * Real.exp (t * ((n : ℝ) - 2 * (k : ℝ))) :=
    hsum_eq_img.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hs'_sub fun _ _ _ ↦ by positivity)
  have hbinom :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.exp (t * ((n : ℝ) - 2 * (k : ℝ))) =
        (2 * Real.cosh t) ^ n := by
    have hpow := add_pow (Real.exp (-t)) (Real.exp t) n
    have heq : 2 * Real.cosh t = Real.exp (-t) + Real.exp t := by rw [Real.cosh_eq]; ring
    rw [heq, hpow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm _ (n.choose k : ℝ)]
    congr 1; rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hk_le]; ring
  have hcosh_pow : (2 * Real.cosh t) ^ n ≤ (2 : ℝ) ^ n * Real.exp (2 * b ^ 2) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (Real.cosh t) ^ n
        ≤ (Real.exp (t ^ 2 / 2)) ^ n :=
          pow_le_pow_left₀ (Real.cosh_pos t).le (cosh_le_exp_half_sq ht1) n
      _ = Real.exp ((n : ℝ) * (t ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * b ^ 2) := by
          congr 1; simp only [t]; rw [div_pow, Real.sq_sqrt hn_r.le]; field_simp [hn_r.ne']
  have hchain :
      Real.exp (4 * b ^ 2) * ∑ j ∈ Finset.Ioc J (n / 2), (n.choose (n / 2 - j) : ℝ) ≤
        (2 : ℝ) ^ n * Real.exp (2 * b ^ 2) := by
    calc Real.exp (4 * b ^ 2) * ∑ j ∈ Finset.Ioc J (n / 2), (n.choose (n / 2 - j) : ℝ)
        = ∑ j ∈ Finset.Ioc J (n / 2), Real.exp (4 * b ^ 2) * (n.choose (n / 2 - j) : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.Ioc J (n / 2),
            (n.choose (n / 2 - j) : ℝ) * Real.exp (t * ((n : ℝ) - 2 * ((n / 2 - j : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun j hj ↦ hexp_term j hj
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * Real.exp (t * ((n : ℝ) - 2 * (k : ℝ))) := hsum_inj
      _ = (2 * Real.cosh t) ^ n := hbinom
      _ ≤ (2 : ℝ) ^ n * Real.exp (2 * b ^ 2) := hcosh_pow
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  have hdiv :
      ∑ j ∈ Finset.Ioc J (n / 2), (n.choose (n / 2 - j) : ℝ) ≤
        (2 : ℝ) ^ n * Real.exp (2 * b ^ 2) / Real.exp (4 * b ^ 2) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hchain
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub, show 2 * b ^ 2 - 4 * b ^ 2 = -2 * b ^ 2 by ring, mul_comm]

private lemma neg_im_expect_even (m k A : ℕ) :
    let f : (Fin (2 * m) → ZMod 2) → UnitAddCircle := fun x ↦
      (((A : ℝ) * ((hammingWeight x : ℝ) - (2 * m : ℝ) / 2) / (2 : ℝ) ^ k : ℝ) : UnitAddCircle);
    -(𝔼 x : Fin (2 * m) → ZMod 2, ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)).im =
      2 * (∑ j ∈ Finset.Icc 1 m, ((2 * m).choose (m - j) : ℝ) *
        Real.sin (2 * Real.pi * (A : ℝ) * (j : ℝ) / (2 : ℝ) ^ k)) / (2 : ℝ) ^ (2 * m) := by
  intro f
  let θ : ℝ → ℝ := fun u ↦ 2 * Real.pi * (A : ℝ) * u / (2 : ℝ) ^ k
  have hθ_neg (u : ℝ) : θ (-u) = -θ u := by simp only [θ]; ring
  let g : ℕ → ℂ := fun i ↦
    (if i ≤ m then (1 : ℂ) else -1) * Complex.exp ((θ ((i : ℝ) - (m : ℝ)) : ℝ) * Complex.I)
  have hterm (x : Fin (2 * m) → ZMod 2) :
      ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x) = g (hammingWeight x) := by
    have hmaj : (-1 : ℂ) ^ (majBool x).val = if hammingWeight x ≤ m then 1 else -1 := by
      by_cases hw : hammingWeight x ≤ 2 * m / 2
      · rw [(majBool_eq_zero_iff x).mpr hw]; simp [show hammingWeight x ≤ m by omega]
      · rw [(majBool_eq_one_iff x).mpr (Nat.lt_of_not_ge hw)]
        simp [zmod2_val_one, show ¬ hammingWeight x ≤ m by omega]
    rw [hmaj]; dsimp [g, f]; congr 1; rw [torusChar_coe]; congr 1; simp only [θ]; push_cast; ring
  rw [Finset.expect_eq_sum_div_card]
  have hcard :
      ((Finset.univ : Finset (Fin (2 * m) → ZMod 2)).card : ℂ) = ((2 : ℝ) ^ (2 * m) : ℝ) := by
    simp [ZMod.card]
  rw [hcard, Complex.div_ofReal_im]; simp_rw [hterm]; rw [sum_over_hammingWeight g]
  simp only [nsmul_eq_mul, Complex.im_sum]
  have him (i : ℕ) : (((2 * m).choose i : ℂ) * g i).im = ((2 * m).choose i : ℝ) *
      (if i ≤ m then Real.sin (θ ((i : ℝ) - m)) else -Real.sin (θ ((i : ℝ) - m))) := by
    have hnat : ((2 * m).choose i : ℂ) = (((2 * m).choose i : ℝ) : ℂ) := by push_cast; rfl
    rw [hnat, Complex.im_ofReal_mul]; congr 1; dsimp [g]
    split_ifs <;> simp [Complex.exp_ofReal_mul_I_im]
  simp_rw [him]
  have hsplit :
      ∑ i ∈ Finset.range (2 * m + 1),
          ((2 * m).choose i : ℝ) *
            (if i ≤ m then Real.sin (θ ((i : ℝ) - m)) else -Real.sin (θ ((i : ℝ) - m))) =
        (∑ i ∈ Finset.range m, ((2 * m).choose i : ℝ) * Real.sin (θ ((i : ℝ) - m))) +
          ((2 * m).choose m : ℝ) * Real.sin (θ ((m : ℝ) - m)) +
          ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1),
            ((2 * m).choose i : ℝ) * (-Real.sin (θ ((i : ℝ) - m))) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m + 1)]
    have hIco : Finset.Ico m (2 * m + 1) = insert m (Finset.Ico (m + 1) (2 * m + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ← add_assoc]
    have hs1 :
        ∑ i ∈ Finset.range m, ((2 * m).choose i : ℝ) *
            (if i ≤ m then Real.sin (θ ((i : ℝ) - m)) else -Real.sin (θ ((i : ℝ) - m))) =
          ∑ i ∈ Finset.range m, ((2 * m).choose i : ℝ) * Real.sin (θ ((i : ℝ) - m)) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.mp hi).le]
    have hs2 :
        ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), ((2 * m).choose i : ℝ) *
            (if i ≤ m then Real.sin (θ ((i : ℝ) - m)) else -Real.sin (θ ((i : ℝ) - m))) =
          ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1),
            ((2 * m).choose i : ℝ) * (-Real.sin (θ ((i : ℝ) - m))) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hgt : ¬ i ≤ m := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [hgt]
    rw [hs1, hs2]; simp
  have hmid0 : ((2 * m).choose m : ℝ) * Real.sin (θ ((m : ℝ) - m)) = 0 := by simp [θ]
  have hleft :
      ∑ i ∈ Finset.range m, ((2 * m).choose i : ℝ) * Real.sin (θ ((i : ℝ) - m)) =
        ∑ j ∈ Finset.Icc 1 m, ((2 * m).choose (m - j) : ℝ) * (-Real.sin (θ (j : ℝ))) := by
    refine Finset.sum_bij (fun i _ ↦ m - i)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega, by omega⟩)
      (fun i₁ h₁ i₂ h₂ h ↦ by
        have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [show m - (m - i) = i by omega, Nat.cast_sub hi.le,
          show (i : ℝ) - m = -((m : ℝ) - i) by ring, hθ_neg, Real.sin_neg]
  have hright :
      ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1),
          ((2 * m).choose i : ℝ) * (-Real.sin (θ ((i : ℝ) - m))) =
        ∑ j ∈ Finset.Icc 1 m, ((2 * m).choose (m - j) : ℝ) * (-Real.sin (θ (j : ℝ))) := by
    refine Finset.sum_bij (fun i _ ↦ i - m)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
        by have := (Finset.mem_Ico.mp hi).2; omega⟩)
      (fun i₁ h₁ i₂ h₂ h ↦ by
        have := (Finset.mem_Ico.mp h₁).1; have := (Finset.mem_Ico.mp h₂).1; omega)
      (fun j hj ↦ ⟨m + j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
        by have := Finset.mem_Icc.mp hj; omega⟩, by omega⟩)
      fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        rw [Nat.cast_sub (by omega : m ≤ i)]
        congr 2
        exact congrArg Nat.cast ((Nat.choose_symm (by omega : i ≤ 2 * m)).symm.trans
          (by rw [show 2 * m - i = m - (i - m) by omega]))
  rw [hsplit, hmid0, add_zero, hleft, hright]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring

private lemma neg_im_expect_odd (m k A : ℕ) :
    let f : (Fin (2 * m + 1) → ZMod 2) → UnitAddCircle := fun x ↦
      (((A : ℝ) * ((hammingWeight x : ℝ) - (2 * m + 1 : ℝ) / 2) / (2 : ℝ) ^ k : ℝ) :
        UnitAddCircle);
    -(𝔼 x : Fin (2 * m + 1) → ZMod 2, ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)).im =
      2 * (∑ j ∈ Finset.Icc 0 m, ((2 * m + 1).choose (m - j) : ℝ) *
        Real.sin (2 * Real.pi * (A : ℝ) * ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ k)) /
        (2 : ℝ) ^ (2 * m + 1) := by
  intro f
  let θ : ℝ → ℝ := fun u ↦ 2 * Real.pi * (A : ℝ) * u / (2 : ℝ) ^ k
  have hθ_neg (u : ℝ) : θ (-u) = -θ u := by simp only [θ]; ring
  let g : ℕ → ℂ := fun i ↦
    (if i ≤ m then (1 : ℂ) else -1) *
      Complex.exp ((θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2) : ℝ) * Complex.I)
  have hterm (x : Fin (2 * m + 1) → ZMod 2) :
      ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x) = g (hammingWeight x) := by
    have hmaj : (-1 : ℂ) ^ (majBool x).val = if hammingWeight x ≤ m then 1 else -1 := by
      by_cases hw : hammingWeight x ≤ (2 * m + 1) / 2
      · rw [(majBool_eq_zero_iff x).mpr hw]; simp [show hammingWeight x ≤ m by omega]
      · rw [(majBool_eq_one_iff x).mpr (Nat.lt_of_not_ge hw)]
        simp [zmod2_val_one, show ¬ hammingWeight x ≤ m by omega]
    rw [hmaj]; dsimp [g, f]; congr 1; rw [torusChar_coe]; congr 1; simp only [θ]; push_cast; ring
  rw [Finset.expect_eq_sum_div_card]
  have hcard :
      ((Finset.univ : Finset (Fin (2 * m + 1) → ZMod 2)).card : ℂ) =
        ((2 : ℝ) ^ (2 * m + 1) : ℝ) := by
    simp [ZMod.card]
  rw [hcard, Complex.div_ofReal_im]; simp_rw [hterm]; rw [sum_over_hammingWeight g]
  simp only [nsmul_eq_mul, Complex.im_sum]
  have him (i : ℕ) : (((2 * m + 1).choose i : ℂ) * g i).im = ((2 * m + 1).choose i : ℝ) *
      (if i ≤ m then Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2))
        else -Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2))) := by
    have hnat : ((2 * m + 1).choose i : ℂ) = (((2 * m + 1).choose i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hnat, Complex.im_ofReal_mul]; congr 1; dsimp [g]
    split_ifs <;> simp [Complex.exp_ofReal_mul_I_im]
  simp_rw [him]
  have hsplit :
      ∑ i ∈ Finset.range (2 * m + 2),
          ((2 * m + 1).choose i : ℝ) *
            (if i ≤ m then Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2))
              else -Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2))) =
        (∑ i ∈ Finset.range (m + 1),
            ((2 * m + 1).choose i : ℝ) * Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2))) +
          ∑ i ∈ Finset.Ico (m + 1) (2 * m + 2),
            ((2 * m + 1).choose i : ℝ) * (-Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2))) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ 2 * m + 2)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]
    · refine Finset.sum_congr rfl fun i hi ↦ by
        have hgt : ¬ i ≤ m := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [hgt]
  have hleft :
      ∑ i ∈ Finset.range (m + 1),
          ((2 * m + 1).choose i : ℝ) * Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2)) =
        ∑ j ∈ Finset.Icc 0 m,
          ((2 * m + 1).choose (m - j) : ℝ) * (-Real.sin (θ ((j : ℝ) + 1 / 2))) := by
    refine Finset.sum_bij (fun i _ ↦ m - i)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := Finset.mem_range.mp hi; omega⟩)
      (fun i₁ h₁ i₂ h₂ h ↦ by
        have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [show m - (m - i) = i by omega, Nat.cast_sub (by omega : i ≤ m),
          show (i : ℝ) - (2 * m + 1 : ℝ) / 2 = -(((m : ℝ) - i) + 1 / 2) by ring, hθ_neg,
          Real.sin_neg]
  have hright :
      ∑ i ∈ Finset.Ico (m + 1) (2 * m + 2),
          ((2 * m + 1).choose i : ℝ) * (-Real.sin (θ ((i : ℝ) - (2 * m + 1 : ℝ) / 2))) =
        ∑ j ∈ Finset.Icc 0 m,
          ((2 * m + 1).choose (m - j) : ℝ) * (-Real.sin (θ ((j : ℝ) + 1 / 2))) := by
    refine Finset.sum_bij (fun i _ ↦ i - (m + 1))
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := (Finset.mem_Ico.mp hi).2; omega⟩)
      (fun i₁ h₁ i₂ h₂ h ↦ by
        have := (Finset.mem_Ico.mp h₁).1; have := (Finset.mem_Ico.mp h₂).1; omega)
      (fun j hj ↦ ⟨m + 1 + j, Finset.mem_Ico.mpr ⟨by omega,
        by have := Finset.mem_Icc.mp hj; omega⟩, by omega⟩)
      fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        rw [Nat.cast_sub (by omega : m + 1 ≤ i),
          show (i : ℝ) - (2 * m + 1 : ℝ) / 2 = ((i : ℝ) - ((m : ℝ) + 1)) + 1 / 2 by ring,
          show m - (i - (m + 1)) = 2 * m + 1 - i by omega]
        congr 1
        · exact congrArg Nat.cast (Nat.choose_symm (by omega : i ≤ 2 * m + 1)).symm
        · push_cast; rfl
  rw [hsplit, hleft, hright]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring

private lemma sin_theta_nonneg_of_le_J {n A k j : ℕ} (hn : 4096 ≤ n)
    (hA_le : (A : ℝ) ≤ Real.sqrt n / 24) (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ k)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hj : j ≤ Nat.floor (3 * Real.sqrt n)) :
    0 ≤ Real.sin (2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrtn_ge : 64 ≤ Real.sqrt n := by
    rw [show (64 : ℝ) = Real.sqrt 4096 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hJ_le : (Nat.floor (3 * Real.sqrt n) : ℝ) ≤ 3 * Real.sqrt n := Nat.floor_le (by positivity)
  have hj_le : (j : ℝ) ≤ 3 * Real.sqrt n := (Nat.cast_le.mpr hj).trans hJ_le
  have hjd_le : (j : ℝ) + δ ≤ 4 * Real.sqrt n := by linarith
  have hmul : 2 * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc 2 * (A : ℝ) * ((j : ℝ) + δ)
        ≤ 2 * (Real.sqrt n / 24) * (4 * Real.sqrt n) := by gcongr
      _ = (1 / 3 : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (1 / 3 : ℝ) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ ≤ (n : ℝ) := by linarith
      _ ≤ (2 : ℝ) ^ k := hn_le
  have hθ_le : 2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k ≤ Real.pi := by
    calc 2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k
        = Real.pi * (2 * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k) := by ring
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      _ = Real.pi := mul_one _
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hθ_le

private lemma sin_bulk_term_lower {n A k j : ℕ} (hn : 4096 ≤ n)
    (hA_ge : Real.sqrt n / 48 ≤ (A : ℝ)) (hA_le : (A : ℝ) ≤ Real.sqrt n / 24)
    (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ k) (hk_lt : (2 : ℝ) ^ k < 2 * (n : ℝ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hj1 : Real.sqrt n / 8 ≤ (j : ℝ)) (hj0 : (j : ℝ) ≤ Real.sqrt n / 4) :
    (1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) * (1 / 256 : ℝ) ≤
      (n.choose (n / 2 - j) : ℝ) *
        Real.sin (2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrtn_ge : 64 ≤ Real.sqrt n := by
    rw [show (64 : ℝ) = Real.sqrt 4096 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h4j : 4 * j ≤ n := by
    have hsq := Real.mul_self_sqrt hn_pos.le
    have hjr : 4 * (j : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hjr
  have hratio := (PaperLib.BooleanCube.choose_half_sub_ratio_bounds (n := n) (r := 0) (s := j)
    (Nat.zero_le j) h4j).1
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at hratio
  have hmid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_j : Real.exp (-8 * (j : ℝ) ^ 2 / n) * (n.choose (n / 2) : ℝ) ≤
      (n.choose (n / 2 - j) : ℝ) := by
    rw [le_div_iff₀ hmid_pos] at hratio
    simpa [sq, mul_assoc, div_mul_eq_mul_div] using hratio
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-8 * (j : ℝ) ^ 2 / n) := by
    have hsqj : (j : ℝ) ^ 2 ≤ (n : ℝ) / 16 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg j) hj0 2
      rwa [div_pow, Real.sq_sqrt hn_pos.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h1
    have harg : -(1 / 2 : ℝ) ≤ -8 * (j : ℝ) ^ 2 / n := by
      rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by ring, div_le_div_iff₀ (by norm_num) hn_pos]
      linarith
    have hadd : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    exact hadd.trans (Real.exp_le_exp.mpr harg)
  have hch_ge : (1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) ≤ (n.choose (n / 2 - j) : ℝ) :=
    (mul_le_mul_of_nonneg_right hexp_ge hmid_pos.le).trans hch_j
  let θ := 2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k
  have hjd_le : (j : ℝ) + δ ≤ Real.sqrt n / 2 := by linarith
  have hjd_ge : Real.sqrt n / 8 ≤ (j : ℝ) + δ := by linarith
  have hA_pos : 0 < (A : ℝ) := by linarith
  have hjd_pos : 0 < (j : ℝ) + δ := by linarith
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_one : θ ≤ 1 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc θ = 2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k := rfl
      _ ≤ 2 * 4 * (Real.sqrt n / 24) * (Real.sqrt n / 2) / (n : ℝ) := by gcongr
      _ = (1 / 6 : ℝ) * (Real.sqrt n * Real.sqrt n) / (n : ℝ) := by ring
      _ = 1 / 6 := by rw [Real.mul_self_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      _ ≤ 1 := by norm_num
  have hθ_ge : (1 / 128 : ℝ) ≤ θ := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hsq := Real.mul_self_sqrt hn_pos.le
    calc (1 / 128 : ℝ)
        = 2 * 3 * (Real.sqrt n / 48) * (Real.sqrt n / 8) / (2 * (n : ℝ)) := by
          field_simp [hn_pos.ne']; linarith
      _ ≤ 2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k := by gcongr
  have hsin_ge : (1 / 256 : ℝ) ≤ Real.sin θ := by
    have hcube := Real.sin_gt_sub_cube hθ_pos
    have : θ ^ 2 ≤ 1 := by nlinarith
    have hhalf : θ / 2 ≤ θ - θ ^ 3 / 6 := by nlinarith [hθ_pos]
    linarith
  exact mul_le_mul hch_ge hsin_ge (by positivity) (by positivity)

private lemma sin_weighted_sum_lower_bound {n A k : ℕ} (hn : 4096 ≤ n)
    (hA_ge : Real.sqrt n / 48 ≤ (A : ℝ)) (hA_le : (A : ℝ) ≤ Real.sqrt n / 24)
    (hn_le : (n : ℝ) ≤ (2 : ℝ) ^ k) (hk_lt : (2 : ℝ) ^ k < 2 * (n : ℝ))
    {s : Finset ℕ} (hs_sub : s ⊆ Finset.Icc 0 (n / 2))
    (hs_sup : Finset.Icc 1 (n / 2) ⊆ s)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (1 / 12000 : ℝ) ≤
      (∑ j ∈ s, (n.choose (n / 2 - j) : ℝ) *
        Real.sin (2 * Real.pi * (A : ℝ) * ((j : ℝ) + δ) / (2 : ℝ) ^ k)) / (2 : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrtn_ge : 64 ≤ Real.sqrt n := by
    rw [show (64 : ℝ) = Real.sqrt 4096 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqrtn_le_n : Real.sqrt n ≤ (n : ℝ) / 64 := by
    have hsq := Real.mul_self_sqrt hn_pos.le; nlinarith
  let J : ℕ := Nat.floor (3 * Real.sqrt n)
  let J₀ : ℕ := Nat.floor (Real.sqrt n / 4)
  let J₁ : ℕ := Nat.ceil (Real.sqrt n / 8)
  have hJ_gt : 3 * Real.sqrt n < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ_le : (J : ℝ) ≤ 3 * Real.sqrt n := Nat.floor_le (by positivity)
  have hJ₀_le : (J₀ : ℝ) ≤ Real.sqrt n / 4 := Nat.floor_le (by positivity)
  have hJ₀_gt : Real.sqrt n / 4 - 1 < (J₀ : ℝ) := Nat.sub_one_lt_floor _
  have hJ₁_ge : Real.sqrt n / 8 ≤ (J₁ : ℝ) := Nat.le_ceil _
  have hJ₁_lt : (J₁ : ℝ) < Real.sqrt n / 8 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1_J₁ : 1 ≤ J₁ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (J₁ : ℝ))
  have hJ₁_J₀ : J₁ ≤ J₀ := by exact_mod_cast (by linarith : (J₁ : ℝ) ≤ (J₀ : ℝ))
  have hJ₀_J : J₀ ≤ J := by exact_mod_cast (by linarith : (J₀ : ℝ) ≤ (J : ℝ))
  have hJ_le_half : J ≤ n / 2 := by
    have : 2 * (J : ℝ) ≤ (n : ℝ) := by linarith
    have : 2 * J ≤ n := by exact_mod_cast this
    omega
  let θ : ℝ → ℝ := fun u ↦ 2 * Real.pi * (A : ℝ) * u / (2 : ℝ) ^ k
  have hIcc_sub : Finset.Icc J₁ J₀ ⊆ s.filter (· ≤ J) := fun j hj ↦ by
    obtain ⟨hj1, hj0⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨hs_sup (Finset.mem_Icc.mpr
      ⟨h1_J₁.trans hj1, hj0.trans (hJ₀_J.trans hJ_le_half)⟩), hj0.trans hJ₀_J⟩
  have hsum_left :
      ((J₀ - J₁ + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) * (1 / 256 : ℝ)) ≤
        ∑ j ∈ s.filter (· ≤ J), (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ)) := by
    have hcard_icc : ((Finset.Icc J₁ J₀).card : ℝ) = ((J₀ - J₁ + 1 : ℕ) : ℝ) := by
      rw [Nat.card_Icc, show J₀ + 1 - J₁ = J₀ - J₁ + 1 by omega]
    calc ((J₀ - J₁ + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) * (1 / 256 : ℝ))
        = ∑ _j ∈ Finset.Icc J₁ J₀, (1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) * (1 / 256 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_icc]
      _ ≤ ∑ j ∈ Finset.Icc J₁ J₀, (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ)) :=
          Finset.sum_le_sum fun j hj ↦ sin_bulk_term_lower hn hA_ge hA_le hn_le hk_lt hδ0 hδ1
            (hJ₁_ge.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1))
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans hJ₀_le)
      _ ≤ ∑ j ∈ s.filter (· ≤ J), (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun j hj _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (sin_theta_nonneg_of_le_J hn hA_le hn_le hδ0 hδ1 (Finset.mem_filter.mp hj).2)
  have hbulk_div :
      (1 / 11000 : ℝ) ≤
        (∑ j ∈ s.filter (· ≤ J), (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ))) /
          (2 : ℝ) ^ n := by
    have hcnt_ge : Real.sqrt n / 10 ≤ ((J₀ - J₁ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hJ₁_J₀, Nat.cast_one]; linarith
    have hmid := PaperLib.BooleanCube.choose_half_ge_two_pow_div (by omega : 1 ≤ n)
    have hmain :
        (1 / 10240 : ℝ) * (2 : ℝ) ^ n ≤
          ((J₀ - J₁ + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) * (1 / 256 : ℝ)) := by
      calc (1 / 10240 : ℝ) * (2 : ℝ) ^ n
          = (Real.sqrt n / 10) *
              ((1 / 2 : ℝ) * ((2 : ℝ) ^ n / (2 * Real.sqrt n)) * (1 / 256 : ℝ)) := by
            field_simp [hsqrtn_pos.ne']; ring
        _ ≤ _ := by gcongr
    have hdiv1 := div_le_div_of_nonneg_right (hmain.trans hsum_left)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    have hdiv2 : (1 / 10240 : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ n = 1 / 10240 := by field_simp
    linarith
  have htail_sub : s.filter (fun j ↦ ¬ j ≤ J) ⊆ Finset.Ioc J (n / 2) := fun j hj ↦ by
    obtain ⟨hjs, hgt⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hgt, (Finset.mem_Icc.mp (hs_sub hjs)).2⟩
  have htail_neg :
      -(∑ j ∈ Finset.Ioc J (n / 2), (n.choose (n / 2 - j) : ℝ)) ≤
        ∑ j ∈ s.filter (fun j ↦ ¬ j ≤ J),
          (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ)) := by
    have h1 :
        -(∑ j ∈ s.filter (fun j ↦ ¬ j ≤ J), (n.choose (n / 2 - j) : ℝ)) ≤
          ∑ j ∈ s.filter (fun j ↦ ¬ j ≤ J),
            (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      nlinarith [Real.neg_one_le_sin (θ ((j : ℝ) + δ)),
        Nat.cast_nonneg (α := ℝ) (n.choose (n / 2 - j))]
    have h2 :
        ∑ j ∈ s.filter (fun j ↦ ¬ j ≤ J), (n.choose (n / 2 - j) : ℝ) ≤
          ∑ j ∈ Finset.Ioc J (n / 2), (n.choose (n / 2 - j) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun _ _ _ ↦ Nat.cast_nonneg _
    linarith
  have hhoeff := hoeffding_lower_tail (n := n) (J := J) (b := 3) (by norm_num)
    (by linarith) hJ_gt (by omega)
  have hexp18 : Real.exp (-2 * (3 : ℝ) ^ 2) ≤ (1 / 262144 : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h18 : (262144 : ℝ) ≤ Real.exp 18 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 18
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
    rw [show (-2 * (3 : ℝ) ^ 2) = -(18 : ℝ) by norm_num, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h18
  have htail_div :
      -(1 / 262144 : ℝ) ≤
        (∑ j ∈ s.filter (fun j ↦ ¬ j ≤ J),
          (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ))) / (2 : ℝ) ^ n := by
    have hle := div_le_div_of_nonneg_right htail_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    rw [neg_div] at hle
    linarith [hhoeff.trans hexp18]
  have hsplit_s :
      (∑ j ∈ s, (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ))) / (2 : ℝ) ^ n =
        (∑ j ∈ s.filter (· ≤ J), (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ))) /
            (2 : ℝ) ^ n +
          (∑ j ∈ s.filter (fun j ↦ ¬ j ≤ J),
            (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ))) / (2 : ℝ) ^ n := by
    rw [← add_div, Finset.sum_filter_add_sum_filter_not s (· ≤ J) _]
  change (1 / 12000 : ℝ) ≤
    (∑ j ∈ s, (n.choose (n / 2 - j) : ℝ) * Real.sin (θ ((j : ℝ) + δ))) / (2 : ℝ) ^ n
  rw [hsplit_s]; linarith

private lemma correlation_large_n {n : ℕ} (hn : 4096 ≤ n) :
    ∃ f : (Fin n → ZMod 2) → UnitAddCircle,
      IsNonclassicalPolyOfDegLe 2 n (Nat.floor (Real.logb 2 n) + 1) f ∧
      (1 / 10000 : ℝ) ≤
        ‖𝔼 x : Fin n → ZMod 2, ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)‖ := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hsqrtn_ge : 64 ≤ Real.sqrt n := by
    rw [show (64 : ℝ) = Real.sqrt 4096 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let k : ℕ := Nat.clog 2 n
  have hk1 : 1 ≤ k := by
    by_contra hlt; have hk0 : k = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) n
    change n ≤ 2 ^ k at hle
    rw [hk0, pow_zero] at hle; omega
  have hk_deg : k ≤ Nat.floor (Real.logb 2 n) + 1 := clog_two_le_floor_logb_add_one hn1
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hpow_lt : (2 : ℝ) ^ k < 2 * (n : ℝ) := by exact_mod_cast pow_clog_two_lt_two_mul hn2
  let A : ℕ := Nat.floor (Real.sqrt n / 24)
  have hA_le : (A : ℝ) ≤ Real.sqrt n / 24 := Nat.floor_le (by positivity)
  have hA_ge : Real.sqrt n / 48 ≤ (A : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (Real.sqrt n / 24); linarith
  let f : (Fin n → ZMod 2) → UnitAddCircle := fun x ↦
    (((A : ℝ) * ((hammingWeight x : ℝ) - (n : ℝ) / 2) / (2 : ℝ) ^ k : ℝ) : UnitAddCircle)
  have hf_deg : IsNonclassicalPolyOfDegLe 2 n (Nat.floor (Real.logb 2 n) + 1) f := by
    have hlin := isNonclassicalPolyOfDegLe_linear_hammingWeight (n := n) hk1 (A : ℤ)
    have hconst := GroupPolynomial.isGroupPolynomialOfDegLe_const k
      (G := UnitAddCircle) (Y := Fin n → ZMod 2)
      (-((A : ℝ) * ((n : ℝ) / 2) / (2 : ℝ) ^ k : ℝ) : UnitAddCircle)
    have hadd := hlin.add hconst
    have hfeq :
        f = (fun x : Fin n → ZMod 2 ↦
              ((((A : ℤ) * (hammingWeight x : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k : UnitAddCircle)) +
            fun _ ↦ (-((A : ℝ) * ((n : ℝ) / 2) / (2 : ℝ) ^ k : ℝ) : UnitAddCircle) := by
      ext x; simp only [Pi.add_apply, f]; rw [← AddCircle.coe_neg, ← AddCircle.coe_add]
      congr 1; push_cast; ring
    rw [hfeq]; exact hadd.mono hk_deg
  refine ⟨f, hf_deg, ?_⟩
  have him_le :
      -(𝔼 x : Fin n → ZMod 2, ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)).im ≤
        ‖𝔼 x : Fin n → ZMod 2, ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  refine le_trans ?_ him_le
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hfe : f = fun x : Fin (2 * m) → ZMod 2 ↦
        (((A : ℝ) * ((hammingWeight x : ℝ) - (2 * m : ℝ) / 2) / (2 : ℝ) ^ k : ℝ) :
          UnitAddCircle) := funext fun x ↦ by dsimp [f]; push_cast; rfl
    rw [hfe, neg_im_expect_even m k A, mul_div_assoc]
    have hlow := sin_weighted_sum_lower_bound (n := 2 * m) (A := A) (k := k) hn hA_ge hA_le
      hn_le_pow hpow_lt (s := Finset.Icc 1 m)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (δ := 0) le_rfl (by norm_num)
    simp only [show 2 * m / 2 = m by omega, add_zero] at hlow; linarith
  · have hfo : f = fun x : Fin (2 * m + 1) → ZMod 2 ↦
        (((A : ℝ) * ((hammingWeight x : ℝ) - (2 * m + 1 : ℝ) / 2) / (2 : ℝ) ^ k : ℝ) :
          UnitAddCircle) := funext fun x ↦ by dsimp [f]; push_cast; rfl
    rw [hfo, neg_im_expect_odd m k A, mul_div_assoc]
    have hlow := sin_weighted_sum_lower_bound (n := 2 * m + 1) (A := A) (k := k) hn hA_ge hA_le
      hn_le_pow hpow_lt (s := Finset.Icc 0 m)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (δ := 1 / 2) (by norm_num) (by norm_num)
    rw [show (2 * m + 1) / 2 = m by omega] at hlow; linarith

private lemma sum_range_choose_eq_Ico (n a : ℕ) (ha : a ≤ n + 1) :
    ∑ k ∈ Finset.range a, n.choose k = ∑ k ∈ Finset.Ico (n + 1 - a) (n + 1), n.choose k := by
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
    (fun k₁ h₁ k₂ h₂ h ↦ by
      have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
    (fun k hk ↦ ⟨n - k, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
      by have := Finset.mem_Ico.mp hk; omega⟩)
    fun k hk ↦ (Nat.choose_symm (by have := Finset.mem_range.mp hk; omega)).symm

private lemma choose_two_mul_div_pow_ge {m : ℕ} (hm1 : 1 ≤ m) (hm4 : 2 * m < 4096) :
    (1 / 128 : ℝ) ≤ ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
  have hmid := PaperLib.BooleanCube.choose_half_ge_two_pow_div (by omega : 1 ≤ 2 * m)
  rw [show 2 * m / 2 = m by omega] at hmid
  have hsqrtn_lt : Real.sqrt (2 * m : ℕ) < 64 := by
    rw [show (64 : ℝ) = Real.sqrt 4096 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hm4)
  have : 0 < Real.sqrt (2 * m : ℕ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * m))
  calc (1 / 128 : ℝ)
      ≤ 1 / (2 * Real.sqrt (2 * m : ℕ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = ((2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (2 * m : ℕ))) / (2 : ℝ) ^ (2 * m) := by field_simp
    _ ≤ ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) :=
        div_le_div_of_nonneg_right hmid (by positivity)

private lemma correlation_small_n {n : ℕ} (hn : n < 4096) :
    ∃ f : (Fin n → ZMod 2) → UnitAddCircle,
      IsNonclassicalPolyOfDegLe 2 n (Nat.floor (Real.logb 2 n) + 1) f ∧
      (1 / 128 : ℝ) ≤
        ‖𝔼 x : Fin n → ZMod 2, ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)‖ := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, (GroupPolynomial.isGroupPolynomialOfDegLe_zero 0).mono (Nat.zero_le _), ?_⟩
    have hterm (x : Fin 0 → ZMod 2) :
        ((-1 : ℂ) ^ (majBool x).val) * torusChar (0 : UnitAddCircle) = 1 := by
      rw [(majBool_eq_zero_iff x).mpr (hammingWeight_le x), torusChar_zero]; simp
    simp only [Pi.zero_apply, hterm, Finset.expect_const, Finset.univ_nonempty, norm_one]
    norm_num
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      refine ⟨0, (GroupPolynomial.isGroupPolynomialOfDegLe_zero 0).mono (Nat.zero_le _), ?_⟩
      have hterm (x : Fin (2 * m) → ZMod 2) :
          ((-1 : ℂ) ^ (majBool x).val) * torusChar ((0 : (Fin (2 * m) → ZMod 2) →
            UnitAddCircle) x) = if hammingWeight x ≤ m then (1 : ℂ) else -1 := by
        simp only [Pi.zero_apply, torusChar_zero, mul_one]
        by_cases hw : hammingWeight x ≤ 2 * m / 2
        · rw [(majBool_eq_zero_iff x).mpr hw]; simp [show hammingWeight x ≤ m by omega]
        · rw [(majBool_eq_one_iff x).mpr (Nat.lt_of_not_ge hw)]
          simp [zmod2_val_one, show ¬ hammingWeight x ≤ m by omega]
      simp_rw [hterm]; rw [Finset.expect_eq_sum_div_card]
      have hcard :
          ((Finset.univ : Finset (Fin (2 * m) → ZMod 2)).card : ℂ) = ((2 : ℝ) ^ (2 * m) : ℝ) := by
        simp [ZMod.card]
      rw [hcard, sum_over_hammingWeight (fun i ↦ if i ≤ m then (1 : ℂ) else -1)]
      have hsum_eq :
          (∑ i ∈ Finset.range (2 * m + 1),
              (2 * m).choose i • (if i ≤ m then (1 : ℂ) else -1)) = ((2 * m).choose m : ℂ) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m + 1),
          show Finset.Ico m (2 * m + 1) = insert m (Finset.Ico (m + 1) (2 * m + 1)) from by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        have h1 : (∑ i ∈ Finset.range m, (2 * m).choose i • (if i ≤ m then (1 : ℂ) else -1)) =
            ∑ i ∈ Finset.range m, ((2 * m).choose i : ℂ) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.mp hi).le]
        have h2 :
            (∑ i ∈ Finset.Ico (m + 1) (2 * m + 1),
                (2 * m).choose i • (if i ≤ m then (1 : ℂ) else -1)) =
              -∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), ((2 * m).choose i : ℂ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ by
            simp [show ¬ i ≤ m by have := (Finset.mem_Ico.mp hi).1; omega]
        have hsym : (∑ i ∈ Finset.range m, ((2 * m).choose i : ℂ)) =
            ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), ((2 * m).choose i : ℂ) := by
          have hnat := sum_range_choose_eq_Ico (2 * m) m (by omega)
          rw [show 2 * m + 1 - m = m + 1 by omega] at hnat; exact_mod_cast hnat
        rw [h1, h2, hsym]; simp
      rw [hsum_eq, norm_div, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact choose_two_mul_div_pow_ge hm1 hn
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let idx0 : Fin (2 * m + 1) := ⟨0, Nat.succ_pos _⟩
      let f : (Fin (2 * m + 1) → ZMod 2) → UnitAddCircle :=
        MultilinearMap.nonClassicalMonomial 2 1 (Pi.single idx0 1)
      have hf_deg : IsNonclassicalPolyOfDegLe 2 (2 * m + 1) (Nat.floor (Real.logb 2 (2 * m +
        1 : ℕ)) + 1) f :=
        (MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial (by simp)).mono (by omega)
      refine ⟨f, hf_deg, ?_⟩
      have hf_val (x : Fin (2 * m + 1) → ZMod 2) :
          f x = ((((x idx0).val : ℝ) / 2 : ℝ) : UnitAddCircle) := by
        simp only [f, MultilinearMap.nonClassicalMonomial_apply]
        have hprod :
            (∏ i : Fin (2 * m + 1), ((x i).val : ℤ) ^ (Pi.single idx0 (1 : ℕ) i)) =
              ((x idx0).val : ℤ) := by
          rw [Finset.prod_eq_single idx0]
          · simp [Pi.single_eq_same]
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
        have hsum1 : ∑ i : Fin (2 * m + 1), Pi.single idx0 (1 : ℕ) i = 1 := by
          rw [Finset.sum_eq_single idx0]
          · simp [Pi.single_eq_same]
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
        rw [hprod, hsum1]; push_cast; norm_num
      have htorus (x : Fin (2 * m + 1) → ZMod 2) : torusChar (f x) = (-1 : ℂ) ^ (x idx0).val := by
        rw [hf_val, torusChar_coe]
        rcases zmod2_eq_zero_or_one (x idx0) with h | h
        · simp [h]
        · rw [h, zmod2_val_one, Nat.cast_one, pow_one,
            show (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) : ℂ) = Real.pi * Complex.I by
              push_cast; ring,
            Complex.exp_pi_mul_I]
      let eSplit : (Fin (2 * m + 1) → ZMod 2) ≃ (ZMod 2 × (Fin (2 * m) → ZMod 2)) :=
        { toFun := fun x ↦ (x idx0, fun i ↦ x i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun x ↦ by
            ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
          right_inv := fun p ↦ by ext <;> simp [idx0] }
      have hw_split (b : ZMod 2) (y : Fin (2 * m) → ZMod 2) :
          hammingWeight (Fin.cons b y) = b.val + hammingWeight y := by
        rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hsum_eq :
          (∑ x : Fin (2 * m + 1) → ZMod 2, ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)) =
            2 * ((2 * m).choose m : ℂ) := by
        simp_rw [htorus]
        rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type_right]
        have hinner (y : Fin (2 * m) → ZMod 2) :
            (∑ b : ZMod 2,
                ((-1 : ℂ) ^ (majBool (eSplit.symm (b, y))).val) *
                  (-1 : ℂ) ^ (eSplit.symm (b, y) idx0).val) =
              if hammingWeight y = m then 2 else 0 := by
          have hz0 (b : ZMod 2) : eSplit.symm (b, y) idx0 = b := rfl
          have hcons (b : ZMod 2) : eSplit.symm (b, y) = Fin.cons b y := rfl
          simp_rw [hz0, hcons]
          rw [zmod2_univ, Finset.sum_pair zmod2_zero_ne_one]
          have hw0 : hammingWeight (Fin.cons (0 : ZMod 2) y) = hammingWeight y := by
            rw [hw_split, ZMod.val_zero, zero_add]
          have hw1 : hammingWeight (Fin.cons (1 : ZMod 2) y) = 1 + hammingWeight y := by
            rw [hw_split, zmod2_val_one]
          have hdiv : (2 * m + 1) / 2 = m := by omega
          rcases lt_trichotomy (hammingWeight y) m with hlt | heq | hgt
          · rw [(majBool_eq_zero_iff _).mpr (by rw [hw0, hdiv]; omega),
              (majBool_eq_zero_iff _).mpr (by rw [hw1, hdiv]; omega),
              ite_eq_right_iff.mpr (by omega)]
            simp [ZMod.val_zero, zmod2_val_one]
          · rw [(majBool_eq_zero_iff _).mpr (by rw [hw0, hdiv, heq]),
              (majBool_eq_one_iff _).mpr (by rw [hw1, hdiv, heq]; omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
            simp [ZMod.val_zero, zmod2_val_one]; norm_num
          · rw [(majBool_eq_one_iff _).mpr (by rw [hw0, hdiv]; omega),
              (majBool_eq_one_iff _).mpr (by rw [hw1, hdiv]; omega),
              ite_eq_right_iff.mpr (by omega)]
            simp [zmod2_val_one]
        simp_rw [hinner]
        rw [sum_over_hammingWeight (fun i ↦ if i = m then (2 : ℂ) else 0), Finset.sum_eq_single m]
        · simp [mul_comm]
        · intro i _ hne; simp [hne]
        · intro hm_mem; exact absurd (Finset.mem_range.mpr (by omega)) hm_mem
      rw [Finset.expect_eq_sum_div_card, hsum_eq]
      have hcard :
          ((Finset.univ : Finset (Fin (2 * m + 1) → ZMod 2)).card : ℂ) =
            ((2 : ℝ) ^ (2 * m + 1) : ℝ) := by simp [ZMod.card]
      rw [hcard, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_succ',
        show 2 * ((2 * m).choose m : ℝ) / (2 * (2 : ℝ) ^ (2 * m)) =
          ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) by ring]
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · exact choose_two_mul_div_pow_ge (Nat.one_le_iff_ne_zero.mpr hm0) (by omega)

/-- **Theorem 4.1**: There is an absolute constant $c > 0$ such that for every $n \in \mathbb{N}$,
there exists a nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$ of degree at most
$\lfloor \log_2 n \rfloor + 1$ whose correlation with $(-1)^{\mathrm{MAJ}(x)}$ is at least $c$. -/
theorem theorem_4_1 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, ∃ f : (Fin n → ZMod 2) → UnitAddCircle,
        IsNonclassicalPolyOfDegLe 2 n (Nat.floor (Real.logb 2 n) + 1) f ∧
        c ≤ ‖𝔼 x : Fin n → ZMod 2,
          ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x)‖ := by
  refine ⟨1 / 10000, by norm_num, fun n ↦ ?_⟩
  by_cases hn : n < 4096
  · obtain ⟨f, hdeg, hcorr⟩ := correlation_small_n hn; exact ⟨f, hdeg, by linarith⟩
  · exact correlation_large_n (Nat.le_of_not_lt hn)

/-- **Theorem 1.2**: Boolean-hypercube correlation form of Theorem 4.1. -/
theorem theorem_1_2 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, ∃ f : (Fin n → ZMod 2) → UnitAddCircle,
        IsNonclassicalPolyOfDegLe 2 n (Nat.floor (Real.logb 2 n) + 1) f ∧
        c ≤ ‖𝔼 b : Fin n → Bool,
          ((-1 : ℂ) ^ (majBool (boolToZMod b)).val) * torusChar (f (boolToZMod b))‖ := by
  obtain ⟨c, hc, h⟩ := theorem_4_1
  refine ⟨c, hc, fun n ↦ ?_⟩
  obtain ⟨f, hdeg, hcorr⟩ := h n
  refine ⟨f, hdeg, ?_⟩
  rwa [expect_boolToZMod_eq (fun x ↦ ((-1 : ℂ) ^ (majBool x).val) * torusChar (f x))]

/-! ### Section 4.2: Razborov–Smolensky Bound and Theorems 4.2 & 1.3 -/

private lemma choose_half_le_two_mul_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ 2 * (2 : ℝ) ^ n / Real.sqrt n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show 2 * m / 2 = m by omega]
    have hsqrt_pi : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; exact Real.two_le_pi
    calc ((2 * m).choose m : ℝ)
        ≤ ((2 * m + 1).choose m : ℝ) := by exact_mod_cast Nat.choose_le_choose m (Nat.le_succ _)
      _ ≤ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) :=
          PaperLib.BooleanFunction.odd_central_binom_le m
      _ ≤ 1 * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) := by gcongr
      _ = 2 * (2 : ℝ) ^ (2 * m) / Real.sqrt (2 * (m : ℝ) + 1) := by rw [one_mul, pow_succ']
      _ ≤ 2 * (2 : ℝ) ^ (2 * m) / Real.sqrt (2 * (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by linarith))
      _ = 2 * (2 : ℝ) ^ (2 * m) / Real.sqrt ↑(2 * m) := by push_cast; rfl
  · rw [show (2 * m + 1) / 2 = m by omega]
    simpa [Nat.cast_add, Nat.cast_mul] using PaperLib.BooleanFunction.odd_central_binom_le_two m

private lemma sum_choose_range_half_le (n : ℕ) :
    (∑ k ∈ Finset.range (n / 2 + 1), (n.choose k : ℝ)) ≤
      (2 : ℝ) ^ n / 2 + (n.choose (n / 2) : ℝ) / 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m / 2 = m by omega]
    have htot : (∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k : ℝ) = (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.sum_range_choose (2 * m)
    have hsym : ∑ k ∈ Finset.range m, ((2 * m).choose k : ℝ) =
        ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), ((2 * m).choose k : ℝ) := by
      have hnat := sum_range_choose_eq_Ico (2 * m) m (by omega)
      rw [show 2 * m + 1 - m = m + 1 by omega] at hnat
      exact_mod_cast hnat
    have hsplit :
        (∑ k ∈ Finset.range (2 * m + 1), ((2 * m).choose k : ℝ)) =
          (∑ k ∈ Finset.range m, ((2 * m).choose k : ℝ)) + ((2 * m).choose m : ℝ) +
          ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), ((2 * m).choose k : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m + 1), add_assoc]
      congr 1
      have hIco : Finset.Ico m (2 * m + 1) = insert m (Finset.Ico (m + 1) (2 * m + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
    rw [hsym, htot] at hsplit
    have hsum_m : (∑ k ∈ Finset.range (m + 1), ((2 * m).choose k : ℝ)) =
        (∑ k ∈ Finset.range m, ((2 * m).choose k : ℝ)) + ((2 * m).choose m : ℝ) :=
      Finset.sum_range_succ _ m
    linarith
  · rw [show (2 * m + 1) / 2 = m by omega]
    have htot :
        (∑ k ∈ Finset.range (2 * m + 2), ((2 * m + 1).choose k : ℝ)) = (2 : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast Nat.sum_range_choose (2 * m + 1)
    have hsym : ∑ k ∈ Finset.range (m + 1), ((2 * m + 1).choose k : ℝ) =
        ∑ k ∈ Finset.Ico (m + 1) (2 * m + 2), ((2 * m + 1).choose k : ℝ) := by
      have hnat := sum_range_choose_eq_Ico (2 * m + 1) (m + 1) (by omega)
      rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega] at hnat
      exact_mod_cast hnat
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun k ↦ ((2 * m + 1).choose k : ℝ)) (by omega : m + 1 ≤ 2 * m + 2)
    rw [htot, ← hsym] at hsplit
    have hnonneg : (0 : ℝ) ≤ ((2 * m + 1).choose m : ℝ) / 2 := by positivity
    linarith

private lemma sum_choose_range_le (n D : ℕ) :
    (∑ k ∈ Finset.range (min n (n / 2 + D) + 1), (n.choose k : ℝ)) ≤
      (2 : ℝ) ^ n / 2 + ((D : ℝ) + 1 / 2) * (n.choose (n / 2) : ℝ) := by
  by_cases hlt : min n (n / 2 + D) + 1 ≤ n / 2 + 1
  · have hsub :
        (∑ k ∈ Finset.range (min n (n / 2 + D) + 1), (n.choose k : ℝ)) ≤
          ∑ k ∈ Finset.range (n / 2 + 1), (n.choose k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun _ _ _ ↦ by positivity
    have h1 := hsub.trans (sum_choose_range_half_le n)
    have hnonneg : (0 : ℝ) ≤ (D : ℝ) * (n.choose (n / 2) : ℝ) := by positivity
    linarith
  · push Not at hlt
    rw [← Finset.sum_range_add_sum_Ico _ hlt.le]
    have h1 := sum_choose_range_half_le n
    have h2 :
        ∑ k ∈ Finset.Ico (n / 2 + 1) (min n (n / 2 + D) + 1), (n.choose k : ℝ) ≤
          (D : ℝ) * (n.choose (n / 2) : ℝ) := by
      calc ∑ k ∈ Finset.Ico (n / 2 + 1) (min n (n / 2 + D) + 1), (n.choose k : ℝ)
          ≤ ∑ _k ∈ Finset.Ico (n / 2 + 1) (min n (n / 2 + D) + 1), (n.choose (n / 2) : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by exact_mod_cast Nat.choose_le_middle k n
        _ = ((min n (n / 2 + D) + 1 - (n / 2 + 1) : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) := by
            simp [Nat.card_Ico]
        _ ≤ (D : ℝ) * (n.choose (n / 2) : ℝ) := by
            gcongr; exact_mod_cast (by omega : min n (n / 2 + D) + 1 - (n / 2 + 1) ≤ D)
    linarith

private lemma totalDegree_prod_X_le {n : ℕ} (s : Finset (Fin n)) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ s.card := by
  calc (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree
      ≤ ∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_X i).le
    _ = s.card := by simp

private lemma exists_poly_indicator_le_half (n : ℕ) :
    ∀ k ≤ n / 2, ∀ x₀ : Fin n → ZMod 2, hammingWeight x₀ = n / 2 - k →
      ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ n / 2 ∧
        ∀ x : Fin n → ZMod 2, hammingWeight x ≤ n / 2 →
          MvPolynomial.eval x P = if x = x₀ then 1 else 0 := by
  intro k
  induction k using Nat.strong_induction_on with | _ k ih =>
    intro hk x₀ hx₀
    let M₀ : MvPolynomial (Fin n) (ZMod 2) := ∏ i ∈ suppZMod x₀, MvPolynomial.X i
    have hM₀_deg : M₀.totalDegree ≤ n / 2 := by
      have h1 : M₀.totalDegree ≤ hammingWeight x₀ :=
        (totalDegree_prod_X_le (suppZMod x₀)).trans_eq (hammingWeight_eq_card_supp x₀).symm
      omega
    by_cases h0 : k = 0
    · subst h0
      refine ⟨M₀, hM₀_deg, fun x hx ↦ ?_⟩
      simp only [M₀, map_prod, MvPolynomial.eval_X]
      split_ifs with heq
      · subst heq; exact Finset.prod_eq_one fun i hi ↦ (mem_suppZMod_iff x i).mp hi
      · have hnot : ¬ suppZMod x₀ ⊆ suppZMod x := fun hsub ↦ by
          have heq_s : suppZMod x₀ = suppZMod x := Finset.eq_of_subset_of_card_le hsub (by
            rw [← hammingWeight_eq_card_supp, ← hammingWeight_eq_card_supp]; omega)
          exact heq ((suppZModEquiv n).injective heq_s.symm)
        obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot
        have hxi0 : x i = 0 := by
          rcases zmod2_eq_zero_or_one (x i) with h | h
          · exact h
          · exact absurd ((mem_suppZMod_iff x i).mpr h) hi2
        exact Finset.prod_eq_zero hi1 hxi0
    · classical
      let F : Finset (Fin n → ZMod 2) :=
        Finset.univ.filter fun y ↦ suppZMod x₀ ⊂ suppZMod y ∧ hammingWeight y ≤ n / 2
      have hF : ∀ y ∈ F, ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ n / 2 ∧
          ∀ x : Fin n → ZMod 2, hammingWeight x ≤ n / 2 →
            MvPolynomial.eval x P = if x = y then 1 else 0 := fun y hy ↦ by
        obtain ⟨hss, hle⟩ := (Finset.mem_filter.mp hy).2
        have hlt_w : hammingWeight x₀ < hammingWeight y := by
          rw [hammingWeight_eq_card_supp, hammingWeight_eq_card_supp]; exact Finset.card_lt_card hss
        exact ih (n / 2 - hammingWeight y) (by omega) (by omega) y (by omega)
      choose P_y hP_deg hP_eval using hF
      refine ⟨M₀ - ∑ y ∈ F.attach, P_y y.1 y.2, ?_, fun x hx ↦ ?_⟩
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hM₀_deg ?_)
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
        exact Finset.sup_le fun y _ ↦ hP_deg y.1 y.2
      · rw [map_sub, map_sum]
        split_ifs with heq
        · subst heq
          have hM1 : MvPolynomial.eval x M₀ = 1 := by
            simp only [M₀, map_prod, MvPolynomial.eval_X]
            exact Finset.prod_eq_one fun i hi ↦ (mem_suppZMod_iff x i).mp hi
          have hsum0 : ∑ y ∈ F.attach, MvPolynomial.eval x (P_y y.1 y.2) = 0 := by
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            rw [hP_eval y.1 y.2 x hx]
            have hne : x ≠ y.1 := fun hxy ↦
              lt_irrefl _ (hxy ▸ (Finset.mem_filter.mp y.2).2.1)
            simp [hne]
          rw [hM1, hsum0, sub_zero]
        · by_cases hsub : suppZMod x₀ ⊆ suppZMod x
          · have hss : suppZMod x₀ ⊂ suppZMod x :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun h ↦ heq ((suppZModEquiv n).injective h.symm)⟩
            have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hss, hx⟩
            have hM1 : MvPolynomial.eval x M₀ = 1 := by
              simp only [M₀, map_prod, MvPolynomial.eval_X]
              exact Finset.prod_eq_one fun i hi ↦ (mem_suppZMod_iff x i).mp (hsub hi)
            have hsum1 : ∑ y ∈ F.attach, MvPolynomial.eval x (P_y y.1 y.2) = 1 := by
              rw [Finset.sum_eq_single ⟨x, hxF⟩]
              · rw [hP_eval x hxF x hx]; simp
              · intro y _ hyne; rw [hP_eval y.1 y.2 x hx]
                simp [show x ≠ y.1 from fun h ↦ hyne (Subtype.ext h.symm)]
              · intro hmem; exact absurd (Finset.mem_attach F ⟨x, hxF⟩) hmem
            rw [hM1, hsum1, sub_self]
          · obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hsub
            have hxi0 : x i = 0 := by
              rcases zmod2_eq_zero_or_one (x i) with h | h
              · exact h
              · exact absurd ((mem_suppZMod_iff x i).mpr h) hi2
            have hM0 : MvPolynomial.eval x M₀ = 0 := by
              simp only [M₀, map_prod, MvPolynomial.eval_X]; exact Finset.prod_eq_zero hi1 hxi0
            have hxnF : x ∉ F := fun hmem ↦ hsub (Finset.mem_filter.mp hmem).2.1.subset
            have hsum0 : ∑ y ∈ F.attach, MvPolynomial.eval x (P_y y.1 y.2) = 0 := by
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              rw [hP_eval y.1 y.2 x hx]
              simp [show x ≠ y.1 from fun h ↦ hxnF (h ▸ y.2)]
            rw [hM0, hsum0, sub_zero]

private lemma exists_poly_indicator_gt_half (n : ℕ) (x₀ : Fin n → ZMod 2)
    (hx₀ : n / 2 < hammingWeight x₀) :
    ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ n / 2 ∧
      ∀ x : Fin n → ZMod 2, n / 2 < hammingWeight x →
        MvPolynomial.eval x P = if x = x₀ then 1 else 0 := by
  let flip : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x i ↦ 1 - x i
  have hflip_weight (x : Fin n → ZMod 2) : hammingWeight (flip x) = n - hammingWeight x := by
    have hsum : hammingWeight (flip x) + hammingWeight x = n := by
      rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
      simp only [flip, ← Finset.sum_add_distrib]
      calc ∑ i : Fin n, ((1 - x i).val + (x i).val)
          = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ ↦ by
            rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h, zmod2_val_one]
        _ = n := by simp
    omega
  have hflip_le : hammingWeight (flip x₀) ≤ n / 2 := by rw [hflip_weight]; omega
  obtain ⟨P₀, hdeg, heval⟩ :=
    exists_poly_indicator_le_half n (n / 2 - hammingWeight (flip x₀)) (by omega)
      (flip x₀) (by omega)
  let subst : Fin n → MvPolynomial (Fin n) (ZMod 2) := fun i ↦ 1 - MvPolynomial.X i
  refine ⟨MvPolynomial.bind₁ subst P₀, ?_, fun x hx ↦ ?_⟩
  · conv_lhs => rw [P₀.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [MvPolynomial.bind₁_monomial]
    refine ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add])).trans ?_
    change (∏ i ∈ m.support, (subst i) ^ m i).totalDegree ≤ _
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, ((subst i) ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i * (subst i).totalDegree :=
          Finset.sum_le_sum fun _ _ ↦ MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i ∈ m.support, m i * 1 := Finset.sum_le_sum fun i _ ↦ by
          gcongr
          exact (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by simp) (MvPolynomial.totalDegree_X i).le)
      _ = m.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
      _ ≤ P₀.totalDegree := Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
      _ ≤ n / 2 := hdeg
  · rw [← MvPolynomial.coe_aeval_eq_eval]
    change MvPolynomial.aeval x (MvPolynomial.bind₁ subst P₀) = if x = x₀ then 1 else 0
    rw [MvPolynomial.aeval_bind₁]
    have hsub : (fun i ↦ MvPolynomial.aeval x (subst i)) = flip x := by
      ext i; simp [subst, flip]
    rw [hsub]
    change MvPolynomial.eval (flip x) P₀ = if x = x₀ then 1 else 0
    rw [heval (flip x) (by rw [hflip_weight]; omega)]
    have hfl_inj : flip x = flip x₀ ↔ x = x₀ :=
      ⟨fun h ↦ funext fun i ↦ sub_right_inj.mp (congr_fun h i), fun h ↦ h ▸ rfl⟩
    simp [hfl_inj]

private lemma card_agree_le_sum_choose (n D : ℕ) (g : MvPolynomial (Fin n) (ZMod 2))
    (hg : g.totalDegree ≤ D) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ MvPolynomial.eval x g = majBool x).card ≤
      ∑ k ∈ Finset.range (min n (n / 2 + D) + 1), n.choose k := by
  classical
  let S : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x : Fin n → ZMod 2 ↦ MvPolynomial.eval x g = majBool x
  let M_idx := {I : Finset (Fin n) // I.card ≤ min n (n / 2 + D)}
  let Φ : (M_idx → ZMod 2) →ₗ[ZMod 2] (↥S → ZMod 2) :=
    { toFun := fun c x ↦ ∑ I : M_idx, c I * ∏ i ∈ I.1, x.1 i
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_assoc, ← Finset.mul_sum] }
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff]
    intro h _
    have hex_ind (x₀ : Fin n → ZMod 2) (_ : x₀ ∈ S) :
        ∃ Q : MvPolynomial (Fin n) (ZMod 2), Q.totalDegree ≤ n / 2 + D ∧
          ∀ x ∈ S, MvPolynomial.eval x Q = if x = x₀ then 1 else 0 := by
      have hg_x : ∀ x ∈ S, MvPolynomial.eval x g = majBool x :=
        fun x hx ↦ (Finset.mem_filter.mp hx).2
      by_cases hw : hammingWeight x₀ ≤ n / 2
      · obtain ⟨P₀, hP₀_deg, hP₀_eval⟩ :=
          exists_poly_indicator_le_half n (n / 2 - hammingWeight x₀) (by omega) x₀ (by omega)
        refine ⟨(1 - g) * P₀, ?_, fun x hx ↦ ?_⟩
        · have h1g : (1 - g).totalDegree ≤ D :=
            (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hg)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by linarith)
        · rw [map_mul, map_sub, map_one, hg_x x hx]
          by_cases hwx : hammingWeight x ≤ n / 2
          · rw [(majBool_eq_zero_iff x).mpr hwx, sub_zero, one_mul, hP₀_eval x hwx]
          · rw [(majBool_eq_one_iff x).mpr (Nat.lt_of_not_ge hwx), sub_self, zero_mul]
            symm
            rw [ite_eq_right_iff]
            intro h
            exact absurd (by rw [h]; exact hw) hwx
      · have hw' : n / 2 < hammingWeight x₀ := Nat.lt_of_not_ge hw
        obtain ⟨P₁, hP₁_deg, hP₁_eval⟩ := exists_poly_indicator_gt_half n x₀ hw'
        refine ⟨g * P₁, (MvPolynomial.totalDegree_mul _ _).trans (by linarith), fun x hx ↦ ?_⟩
        rw [map_mul, hg_x x hx]
        by_cases hwx : hammingWeight x ≤ n / 2
        · rw [(majBool_eq_zero_iff x).mpr hwx, zero_mul]
          symm
          rw [ite_eq_right_iff]
          intro h
          exact absurd (by rw [← h]; exact hwx) hw
        · rw [(majBool_eq_one_iff x).mpr (Nat.lt_of_not_ge hwx), one_mul,
            hP₁_eval x (Nat.lt_of_not_ge hwx)]
    have hin_range (x₀ : Fin n → ZMod 2) (hx₀ : x₀ ∈ S) :
        (fun x : ↥S ↦ if x.1 = x₀ then (1 : ZMod 2) else 0) ∈ LinearMap.range Φ := by
      obtain ⟨Q, hQ_deg, hQ_eval⟩ := hex_ind x₀ hx₀
      let c : M_idx → ZMod 2 := fun I ↦
        ∑ m ∈ Q.support.filter (fun m ↦ m.support = I.1), Q.coeff m
      refine ⟨c, ?_⟩; ext x
      change (∑ I : M_idx, c I * ∏ i ∈ I.1, x.1 i) = if x.1 = x₀ then 1 else 0
      rw [← hQ_eval x.1 x.2]; conv_rhs => rw [Q.as_sum, map_sum]
      have hterm (m : Fin n →₀ ℕ) :
          MvPolynomial.eval x.1 (MvPolynomial.monomial m (Q.coeff m)) =
            Q.coeff m * ∏ i ∈ m.support, x.1 i := by
        rw [MvPolynomial.eval_monomial]; congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        rcases zmod2_eq_zero_or_one (x.1 i) with hxi | hxi
        · simp [hxi, zero_pow (by omega : m i ≠ 0)]
        · simp [hxi]
      simp_rw [hterm]
      have hmaps : ∀ m ∈ Q.support, m.support.card ≤ min n (n / 2 + D) := fun m hm ↦ by
        refine le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) ?_
        calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
          _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi ↦
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          _ ≤ Q.totalDegree := Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
          _ ≤ n / 2 + D := hQ_deg
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin n →₀ ℕ ↦ m.support)
        (t := (Finset.univ : Finset M_idx).map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun m hm ↦ Finset.mem_map.mpr ⟨⟨m.support, hmaps m hm⟩, Finset.mem_univ _, rfl⟩),
        Finset.sum_map]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      dsimp [c]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
    have hdecomp :
        h = ∑ x₀ ∈ S.attach, h x₀ • (fun x : ↥S ↦ if x.1 = x₀.1 then (1 : ZMod 2) else 0) := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [show x.1 ≠ y.1 from fun hxy ↦ hy (Subtype.ext hxy.symm)]
      · intro hmem; exact absurd (Finset.mem_attach S x) hmem
    rw [hdecomp]
    exact Submodule.sum_mem _ fun x₀ _ ↦ Submodule.smul_mem _ _ (hin_range x₀.1 x₀.2)
  have hrank : Module.finrank (ZMod 2) (↥S → ZMod 2) ≤
      Module.finrank (ZMod 2) (M_idx → ZMod 2) := by
    have h1 := LinearMap.finrank_range_le Φ; rw [hsurj, finrank_top] at h1; exact h1
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at hrank
  have hcard_M : Fintype.card M_idx = ∑ k ∈ Finset.range (min n (n / 2 + D) + 1), n.choose k := by
    have hsub : Fintype.card M_idx =
        (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card ≤ min n (n / 2 + D)).card := by
      rw [Fintype.card_subtype]
    rw [hsub]
    have hmaps : ∀ I ∈ (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card ≤ min n (n / 2 + D)),
        I.card ∈ Finset.range (min n (n / 2 + D) + 1) :=
      fun I hI ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hI).2)
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hk_le : k ≤ min n (n / 2 + D) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilt :
        ((Finset.univ.filter fun I : Finset (Fin n) ↦ I.card ≤ min n (n / 2 + D)).filter
            fun I ↦ I.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk_le, h⟩⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact hrank.trans_eq hcard_M

/-- **Razborov–Smolensky bound for Majority**: any classical polynomial
$g \in \mathbb{F}_2[x_1, \dots, x_n]$ of total degree at most $D \ge 1$ agrees with
$\mathrm{MAJ}_n$ on at most a $1/2 + O(D / \sqrt{n})$ fraction of $\mathbb{F}_2^n$. -/
theorem razborov_smolensky_majority :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n D : ℕ), 1 ≤ n → 1 ≤ D → ∀ (g : MvPolynomial (Fin n) (ZMod 2)),
        g.totalDegree ≤ D →
        ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
            MvPolynomial.eval x g = majBool x).card : ℝ) / (2 : ℝ) ^ n ≤
          1 / 2 + C * (D : ℝ) / Real.sqrt n := by
  refine ⟨3, by norm_num, fun n D hn hD g hg ↦ ?_⟩
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hcard :
      ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
          MvPolynomial.eval x g = majBool x).card : ℝ) ≤
        (2 : ℝ) ^ n / 2 + ((D : ℝ) + 1 / 2) * (n.choose (n / 2) : ℝ) :=
    (show ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
        MvPolynomial.eval x g = majBool x).card : ℝ) ≤
      ∑ k ∈ Finset.range (min n (n / 2 + D) + 1), (n.choose k : ℝ) from by
        exact_mod_cast card_agree_le_sum_choose n D g hg).trans (sum_choose_range_le n D)
  have hbin := choose_half_le_two_mul_div_sqrt hn
  have hbin_div : (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n ≤ 2 / Real.sqrt n := by
    rw [div_le_div_iff₀ h2n_pos hsqrtn_pos]
    have hmul := (le_div_iff₀ hsqrtn_pos).mp hbin
    linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  calc ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
          MvPolynomial.eval x g = majBool x).card : ℝ) / (2 : ℝ) ^ n
      ≤ ((2 : ℝ) ^ n / 2 + ((D : ℝ) + 1 / 2) * (n.choose (n / 2) : ℝ)) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hcard h2n_pos.le
    _ = 1 / 2 + ((D : ℝ) + 1 / 2) * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) := by field_simp
    _ ≤ 1 / 2 + ((D : ℝ) + 1 / 2) * (2 / Real.sqrt n) := by gcongr
    _ = 1 / 2 + (2 * (D : ℝ) + 1) / Real.sqrt n := by ring
    _ ≤ 1 / 2 + 3 * (D : ℝ) / Real.sqrt n := by gcongr; linarith

/-- **Theorem 4.2**: Any nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$ of degree at
most $d \ge 1$ and depth strictly less than $k$ agrees with $\mathrm{MAJ}_n$ on at most a
$1/2 + O(2^k d / \sqrt{n})$ fraction of $\mathbb{F}_2^n$. -/
theorem theorem_4_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d k : ℕ), 1 ≤ n → 1 ≤ d → ∀ (f : (Fin n → ZMod 2) → UnitAddCircle),
        IsNonclassicalPolyOfDegLe 2 n d f → HasDepthLt 2 n k f →
        ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x).card : ℝ) /
            (2 : ℝ) ^ n ≤
          1 / 2 + C * ((2 : ℝ) ^ k * (d : ℝ)) / Real.sqrt n := by
  obtain ⟨C, hC, hrs⟩ := razborov_smolensky_majority
  refine ⟨C, hC, fun n d k hn hd f hf_deg hf_depth ↦ ?_⟩
  have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  by_cases hex : ∃ x₀ : Fin n → ZMod 2, f x₀ = majTorus x₀
  · obtain ⟨x₀, hx₀⟩ := hex
    by_cases hk0 : k = 0
    · subst hk0
      have hconst (x : Fin n → ZMod 2) : f x = majTorus x₀ := by
        have h0 := hasDepthLt_iff.mp hf_depth x
        have hx0 := hasDepthLt_iff.mp hf_depth x₀
        simp only [pow_zero, one_nsmul, sub_eq_zero] at h0 hx0; rw [h0, ← hx0, hx₀]
      let g : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.C (majBool x₀)
      have hsub :
          (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x) ⊆
            Finset.univ.filter fun x : Fin n → ZMod 2 ↦ MvPolynomial.eval x g = majBool x := by
        intro x hx; rw [Finset.mem_filter] at hx ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [g, MvPolynomial.eval_C]
        have heq_t : majTorus x₀ = majTorus x := (hconst x).symm.trans hx.2
        rcases zmod2_eq_zero_or_one (majBool x₀) with h0 | h1 <;>
          rcases zmod2_eq_zero_or_one (majBool x) with h0' | h1'
        · rw [h0, h0']
        · rw [majTorus_eq_zero_of_majBool_eq_zero h0,
            majTorus_eq_half_of_majBool_eq_one h1'] at heq_t
          exact absurd heq_t.symm half_ne_zero_unitAddCircle
        · rw [majTorus_eq_half_of_majBool_eq_one h1,
            majTorus_eq_zero_of_majBool_eq_zero h0'] at heq_t
          exact absurd heq_t half_ne_zero_unitAddCircle
        · rw [h1, h1']
      have hcard_le :
          ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x).card : ℝ) ≤
            ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
              MvPolynomial.eval x g = majBool x).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hbound : ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
            MvPolynomial.eval x g = majBool x).card : ℝ) / (2 : ℝ) ^ n ≤
          1 / 2 + C * (1 : ℝ) / Real.sqrt n := by
        simpa using hrs n 1 hn (le_refl 1) g (by simp [g])
      have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      calc ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x).card : ℝ) /
              (2 : ℝ) ^ n
          ≤ ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
                MvPolynomial.eval x g = majBool x).card : ℝ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hcard_le (by positivity)
        _ ≤ 1 / 2 + C * (1 : ℝ) / Real.sqrt n := hbound
        _ ≤ 1 / 2 + C * ((2 : ℝ) ^ 0 * (d : ℝ)) / Real.sqrt n := by
            simp only [pow_zero, one_mul]; gcongr
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hmaj_mem (x : Fin n → ZMod 2) : majTorus x ∈ torusSubgroup 2 k := by
        rw [mem_torusSubgroup_iff]
        rcases zmod2_eq_zero_or_one (majBool x) with h0 | h1
        · rw [majTorus_eq_zero_of_majBool_eq_zero h0, smul_zero]
        · rw [majTorus_eq_half_of_majBool_eq_one h1]
          have h2_half : (2 : ℕ) • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
            rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num
          rw [show k = 1 + (k - 1) by omega, pow_add, pow_one, mul_nsmul, h2_half, smul_zero]
      have hf0_mem : f 0 ∈ torusSubgroup 2 k := by
        have hmem_x0 : f x₀ ∈ torusSubgroup 2 k := hx₀ ▸ hmaj_mem x₀
        have hsub : f x₀ - f 0 ∈ torusSubgroup 2 k :=
          mem_torusSubgroup_iff.mpr (hasDepthLt_iff.mp hf_depth x₀)
        simpa [sub_sub_cancel] using (torusSubgroup 2 k).sub_mem hmem_x0 hsub
      classical
      let φ : torusSubgroup 2 k → ZMod 2 := fun u ↦
        if u.1 = ((1 / 2 : ℝ) : UnitAddCircle) then 1 else 0
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨g, hg_deg, hg_eval⟩ := lemma_2_2 hf_deg hf_depth hf0_mem φ
      have hD : 1 ≤ (2 ^ k - 1) * d := by
        have h2k : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
        exact Nat.mul_pos (by omega) hd
      have hsub :
          (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x) ⊆
            Finset.univ.filter fun x : Fin n → ZMod 2 ↦ MvPolynomial.eval x g = majBool x := by
        intro x hx; rw [Finset.mem_filter] at hx ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        let b : Fin n → Bool := fun i ↦ decide (x i = 1)
        have hbx : boolToZMod (m := 2) b = x := (boolToZModTwoEquiv n).right_inv x
        have hev := hg_eval b
        rw [hbx] at hev
        have hval :
            φ ⟨f x, mem_torusSubgroup_of_hasDepthLt hf_depth hf0_mem x⟩ =
              φ ⟨majTorus x, hmaj_mem x⟩ := congrArg φ (Subtype.ext hx.2)
        rw [hev, hval]
        change (if majTorus x = ((1 / 2 : ℝ) : UnitAddCircle) then (1 : ZMod 2) else 0) = majBool x
        rcases zmod2_eq_zero_or_one (majBool x) with h0 | h1
        · rw [majTorus_eq_zero_of_majBool_eq_zero h0,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm half_ne_zero_unitAddCircle), h0]
        · rw [majTorus_eq_half_of_majBool_eq_one h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h1]
      have hcard_le :
          ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x).card : ℝ) ≤
            ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
              MvPolynomial.eval x g = majBool x).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hbound := hrs n ((2 ^ k - 1) * d) hn hD g hg_deg
      have hD_le : (((2 ^ k - 1) * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * (d : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right d (Nat.sub_le (2 ^ k) 1)
      calc ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x).card : ℝ) /
              (2 : ℝ) ^ n
          ≤ ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦
                MvPolynomial.eval x g = majBool x).card : ℝ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hcard_le (by positivity)
        _ ≤ 1 / 2 + C * (((2 ^ k - 1) * d : ℕ) : ℝ) / Real.sqrt n := hbound
        _ ≤ 1 / 2 + C * ((2 : ℝ) ^ k * (d : ℝ)) / Real.sqrt n := by gcongr
  · push Not at hex
    have hemp : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hex x (Finset.mem_filter.mp hx).2
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity

/-- **Theorem 1.3**: Any nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$ of degree at
most $d \ge 1$ agrees with $\mathrm{MAJ}_n$ on at most a $1/2 + O(d 2^d / \sqrt{n})$ fraction of
$\mathbb{F}_2^n$. -/
theorem theorem_1_3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ (f : (Fin n → ZMod 2) → UnitAddCircle),
        IsNonclassicalPolyOfDegLe 2 n d f →
        ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = majTorus x).card : ℝ) /
            (2 : ℝ) ^ n ≤
          1 / 2 + C * ((d : ℝ) * (2 : ℝ) ^ d) / Real.sqrt n := by
  obtain ⟨C, hC, h42⟩ := theorem_4_2
  refine ⟨C, hC, fun n d hn hd f hf ↦ ?_⟩
  have h := h42 n d d hn hd f hf (hasDepthLt_two_self hf)
  simpa only [mul_comm ((2 : ℝ) ^ d) (d : ℝ)] using h

end

end Papers.lipics_ccc_2015_72
