module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meenu Goyal, P. N. Agrawal, "Bivaraiate
   Generalized Baskakov Kantorovich Operators", arXiv:1505.06071,
   https://arxiv.org/abs/1505.06071. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_06071.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Moments and Weighted Boundedness of Generalized Baskakov-Kantorovich Operators

This module formalizes Section 3 of Meenu Goyal and P. N. Agrawal,
*"Bivariate Generalized Baskakov Kantorovich Operators"* (`arXiv:1505.06071v1`,
`main.tex`, lines 135--235).
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory Finset

/-- The standard univariate Baskakov basis weight
$V_{n,i}(x) = \frac{(n)_i}{i!} \frac{x^i}{(1+x)^{n+i}}$. -/
noncomputable def stdBaskakovWeight (n i : ℕ) (x : ℝ) : ℝ :=
  (pochhammerNat n i / (Nat.factorial i : ℝ)) * (x ^ i / (1 + x) ^ (n + i))

lemma stdBaskakovWeight_def (n i : ℕ) (x : ℝ) :
    stdBaskakovWeight n i x =
      (pochhammerNat n i / (Nat.factorial i : ℝ)) * (x ^ i / (1 + x) ^ (n + i)) := by rfl

lemma stdBaskakovWeight_nonneg (n i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ stdBaskakovWeight n i x := by
  rw [stdBaskakovWeight_def]
  have h1 := pochhammerNat_nonneg n i
  have h3 := pow_nonneg hx i
  have h4 : 0 ≤ (1 + x) ^ (n + i) := pow_nonneg (by linarith) (n + i)
  positivity

/-- The Poisson weight $P_j^a(x) = e^{-ax/(1+x)} \frac{(ax/(1+x))^j}{j!}$. -/
noncomputable def poissonWeight (a : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-a * x / (1 + x)) * ((a * x / (1 + x)) ^ j / (Nat.factorial j : ℝ))

lemma poissonWeight_def (a : ℝ) (j : ℕ) (x : ℝ) :
    poissonWeight a j x =
      Real.exp (-a * x / (1 + x)) * ((a * x / (1 + x)) ^ j / (Nat.factorial j : ℝ)) := by rfl

lemma poissonWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ poissonWeight a j x := by
  rw [poissonWeight_def]
  have h2 : 0 ≤ a * x / (1 + x) := div_nonneg (mul_nonneg ha hx) (by linarith)
  positivity

private lemma choose_div_factorial {k i : ℕ} (hik : i ≤ k) :
    (Nat.choose k i : ℝ) / (Nat.factorial k : ℝ) =
      1 / ((Nat.factorial i : ℝ) * (Nat.factorial (k - i) : ℝ)) := by
  have hfac : (Nat.choose k i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (k - i) : ℝ) =
      (Nat.factorial k : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hfi : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfki : (Nat.factorial (k - i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  rw [div_eq_div_iff hfk (mul_ne_zero hfi hfki)]; linarith

/-- The generalized Baskakov basis weight $W_{n,k}^a(x)$ decomposes as the discrete convolution
of the standard Baskakov weight $V_{n,i}(x)$ and the Poisson weight $P_j^a(x)$. -/
theorem baskakovWeight1D_eq_sum_antidiagonal (a : ℝ) (n k : ℕ) (x : ℝ) :
    baskakovWeight1D a n k x =
      ∑ p ∈ Finset.antidiagonal k, stdBaskakovWeight n p.1 x * poissonWeight a p.2 x := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ stdBaskakovWeight n i x * poissonWeight a j x) k,
    baskakovWeight1D_def, baskakovPoly_def, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [stdBaskakovWeight_def, poissonWeight_def]
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpowx : x ^ k = x ^ i * x ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  have hpow1 : (1 + x) ^ (n + k) = (1 + x) ^ (n + i) * (1 + x) ^ (k - i) := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, mul_pow, hpowx, hpow1]
  have hrew : Real.exp (-a * x / (1 + x)) *
      ((Nat.choose k i : ℝ) * pochhammerNat n i * a ^ (k - i) / (Nat.factorial k : ℝ)) =
      Real.exp (-a * x / (1 + x)) * ((Nat.choose k i : ℝ) / (Nat.factorial k : ℝ)) *
        pochhammerNat n i * a ^ (k - i) := by ring
  rw [hrew, choose_div_factorial hik]; ring

lemma pochhammerNat_add (n r l : ℕ) :
    pochhammerNat n (r + l) = pochhammerNat n r * pochhammerNat (n + r) l := by
  induction l with
  | zero => simp [pochhammerNat_zero]
  | succ l ih => rw [← add_assoc, pochhammerNat_succ, ih, pochhammerNat_succ]; push_cast; ring

private lemma pochhammerNat_succ_left (N m : ℕ) :
    pochhammerNat (N + 1) m * (N : ℝ) = pochhammerNat N (m + 1) := by
  have h := pochhammerNat_add N 1 m
  rw [add_comm 1 m, pochhammerNat_one] at h; linarith

private lemma pochhammerNat_div_factorial_sub (N m : ℕ) :
    pochhammerNat (N + 1) (m + 1) / (Nat.factorial (m + 1) : ℝ) -
      pochhammerNat (N + 1) m / (Nat.factorial m : ℝ) =
      pochhammerNat N (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [pochhammerNat_succ (N + 1) m, ← pochhammerNat_succ_left N m, hfac]
  push_cast; field_simp; ring

private lemma one_sub_mul_sum_pochhammerNat (N M : ℕ) (q : ℝ) :
    (1 - q) * (∑ i ∈ Finset.range (M + 1),
        (pochhammerNat (N + 1) i / (Nat.factorial i : ℝ)) * q ^ i) +
      (pochhammerNat (N + 1) M / (Nat.factorial M : ℝ)) * q ^ (M + 1) =
    ∑ i ∈ Finset.range (M + 1), (pochhammerNat N i / (Nat.factorial i : ℝ)) * q ^ i := by
  induction M with
  | zero => simp [pochhammerNat_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1), ← ih,
      ← pochhammerNat_div_factorial_sub N M, pow_succ q (M + 1)]; ring

private lemma summable_and_tsum_pochhammerNat_pow (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun i : ℕ ↦ (pochhammerNat N i / (Nat.factorial i : ℝ)) * q ^ i) ∧
      (∑' i : ℕ, (pochhammerNat N i / (Nat.factorial i : ℝ)) * q ^ i) = (1 - q)⁻¹ ^ N := by
  induction N with
  | zero =>
    have h0 : ∀ i : ℕ, (pochhammerNat 0 i / (Nat.factorial i : ℝ)) * q ^ i =
        if i = 0 then (1 : ℝ) else 0 := by
      rintro (_ | i)
      · simp [pochhammerNat_zero]
      · have hp : pochhammerNat 0 (i + 1) = 0 := by
          rw [pochhammerNat_def, Finset.prod_range_succ']; simp
        simp [hp]
    simp_rw [h0]
    exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable, by rw [tsum_ite_eq, pow_zero]⟩
  | succ N ih =>
    have h1q : 0 < 1 - q := by linarith
    have hnonneg : ∀ K i : ℕ, 0 ≤ (pochhammerNat K i / (Nat.factorial i : ℝ)) * q ^ i := by
      intro K i
      have h1 := pochhammerNat_nonneg K i
      have h3 := pow_nonneg hq0 i
      positivity
    have hsum_bd : ∀ M : ℕ,
        ∑ i ∈ Finset.range M, (pochhammerNat (N + 1) i / (Nat.factorial i : ℝ)) * q ^ i ≤
          (1 - q)⁻¹ ^ (N + 1) := by
      rintro (_ | M)
      · simp only [Finset.range_zero, Finset.sum_empty]; positivity
      · have hid := one_sub_mul_sum_pochhammerNat N M q
        have htail : 0 ≤ (pochhammerNat (N + 1) M / (Nat.factorial M : ℝ)) * q ^ (M + 1) := by
          rw [pow_succ, ← mul_assoc]; exact mul_nonneg (hnonneg (N + 1) M) hq0
        have hle2 : ∑ i ∈ Finset.range (M + 1),
            (pochhammerNat N i / (Nat.factorial i : ℝ)) * q ^ i ≤ (1 - q)⁻¹ ^ N := by
          rw [← ih.2]; exact ih.1.sum_le_tsum (Finset.range (M + 1)) (fun i _ ↦ hnonneg N i)
        rw [pow_succ, ← div_eq_mul_inv, le_div_iff₀ h1q, mul_comm]; linarith
    have hsumm :
        Summable (fun i : ℕ ↦ (pochhammerNat (N + 1) i / (Nat.factorial i : ℝ)) * q ^ i) :=
      summable_of_sum_range_le (hnonneg (N + 1)) hsum_bd
    refine ⟨hsumm, ?_⟩
    have hshift : (∑' i : ℕ, (pochhammerNat (N + 1) i / (Nat.factorial i : ℝ)) * q ^ i) =
        1 + ∑' m : ℕ,
          (pochhammerNat (N + 1) (m + 1) / (Nat.factorial (m + 1) : ℝ)) * q ^ (m + 1) := by
      have h := hsumm.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, pochhammerNat_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_zero, mul_one] at h
      exact h.symm
    have hshiftN : (∑' i : ℕ, (pochhammerNat N i / (Nat.factorial i : ℝ)) * q ^ i) =
        1 + ∑' m : ℕ, (pochhammerNat N (m + 1) / (Nat.factorial (m + 1) : ℝ)) * q ^ (m + 1) := by
      have h := ih.1.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, pochhammerNat_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_zero, mul_one] at h
      exact h.symm
    have hsumm1 : Summable (fun m : ℕ ↦
        (pochhammerNat (N + 1) (m + 1) / (Nat.factorial (m + 1) : ℝ)) * q ^ (m + 1)) :=
      (summable_nat_add_iff 1).mpr hsumm
    have hdiff :
        (∑' m : ℕ, (pochhammerNat (N + 1) (m + 1) / (Nat.factorial (m + 1) : ℝ)) * q ^ (m + 1)) -
          q * (∑' m : ℕ, (pochhammerNat (N + 1) m / (Nat.factorial m : ℝ)) * q ^ m) =
        ∑' m : ℕ, (pochhammerNat N (m + 1) / (Nat.factorial (m + 1) : ℝ)) * q ^ (m + 1) := by
      rw [← hsumm.tsum_mul_left q, ← hsumm1.tsum_sub (hsumm.mul_left q)]
      refine tsum_congr fun m ↦ ?_
      rw [← pochhammerNat_div_factorial_sub N m, pow_succ q m]; ring
    have hmul : (1 - q) * (∑' i : ℕ, (pochhammerNat (N + 1) i / (Nat.factorial i : ℝ)) * q ^ i) =
        ∑' i : ℕ, (pochhammerNat N i / (Nat.factorial i : ℝ)) * q ^ i := by linarith
    rw [ih.2] at hmul
    rw [pow_succ, ← div_eq_mul_inv, eq_div_iff (ne_of_gt h1q), mul_comm]
    exact hmul

theorem summable_stdBaskakovWeight (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun i : ℕ ↦ stdBaskakovWeight n i x) := by
  have hx1 : 0 < 1 + x := by linarith
  have heq : (fun i : ℕ ↦ stdBaskakovWeight n i x) = fun i : ℕ ↦ ((1 + x) ^ n)⁻¹ *
      ((pochhammerNat n i / (Nat.factorial i : ℝ)) * (x / (1 + x)) ^ i) := by
    ext i; rw [stdBaskakovWeight_def, div_pow, pow_add]; ring
  rw [heq]
  exact (summable_and_tsum_pochhammerNat_pow n (div_nonneg hx (le_of_lt hx1))
    ((div_lt_one hx1).mpr (by linarith))).1.mul_left _

theorem tsum_stdBaskakovWeight (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' i : ℕ, stdBaskakovWeight n i x) = 1 := by
  have hx1 : 0 < 1 + x := by linarith
  have heq : (fun i : ℕ ↦ stdBaskakovWeight n i x) = fun i : ℕ ↦ ((1 + x) ^ n)⁻¹ *
      ((pochhammerNat n i / (Nat.factorial i : ℝ)) * (x / (1 + x)) ^ i) := by
    ext i; rw [stdBaskakovWeight_def, div_pow, pow_add]; ring
  rw [heq, tsum_mul_left, (summable_and_tsum_pochhammerNat_pow n (div_nonneg hx (le_of_lt hx1))
    ((div_lt_one hx1).mpr (by linarith))).2]
  have h1q : (1 - x / (1 + x))⁻¹ = 1 + x := by
    have : 1 - x / (1 + x) = (1 + x)⁻¹ := by rw [inv_eq_one_div]; field_simp; ring
    rw [this, inv_inv]
  rw [h1q, inv_mul_cancel₀ (pow_ne_zero n (ne_of_gt hx1))]

lemma stdBaskakovWeight_add_mul_choose (n r l : ℕ) (x : ℝ) :
    stdBaskakovWeight n (l + r) x * (Nat.choose (l + r) r : ℝ) =
      (pochhammerNat n r / (Nat.factorial r : ℝ)) * x ^ r * stdBaskakovWeight (n + r) l x := by
  rw [stdBaskakovWeight_def, stdBaskakovWeight_def, add_comm l r, pochhammerNat_add n r l]
  have hchoose := choose_div_factorial (Nat.le_add_right r l)
  rw [Nat.add_sub_cancel_left] at hchoose
  have hpow1 : (1 + x) ^ (n + (r + l)) = (1 + x) ^ (n + r + l) := by congr 1; omega
  rw [pow_add x r l, hpow1]
  have hrew : pochhammerNat n r * pochhammerNat (n + r) l / (Nat.factorial (r + l) : ℝ) *
      (x ^ r * x ^ l / (1 + x) ^ (n + r + l)) * (Nat.choose (r + l) r : ℝ) =
      ((Nat.choose (r + l) r : ℝ) / (Nat.factorial (r + l) : ℝ)) *
        pochhammerNat n r * pochhammerNat (n + r) l *
        (x ^ r * x ^ l / (1 + x) ^ (n + r + l)) := by ring
  rw [hrew, hchoose]; ring

theorem summable_stdBaskakovWeight_mul_choose (n r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun i : ℕ ↦ stdBaskakovWeight n i x * (Nat.choose i r : ℝ)) := by
  rw [← summable_nat_add_iff r]; simp_rw [stdBaskakovWeight_add_mul_choose]
  exact (summable_stdBaskakovWeight (n + r) hx).mul_left _

theorem tsum_stdBaskakovWeight_mul_choose (n r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' i : ℕ, stdBaskakovWeight n i x * (Nat.choose i r : ℝ)) =
      (pochhammerNat n r / (Nat.factorial r : ℝ)) * x ^ r := by
  rw [← (summable_stdBaskakovWeight_mul_choose n r hx).sum_add_tsum_nat_add r]
  have hsum0 : ∑ i ∈ Finset.range r, stdBaskakovWeight n i x * (Nat.choose i r : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
  rw [hsum0, zero_add]; simp_rw [stdBaskakovWeight_add_mul_choose]
  rw [tsum_mul_left, tsum_stdBaskakovWeight (n + r) hx, mul_one]

theorem summable_poissonWeight (a x : ℝ) :
    Summable (fun j : ℕ ↦ poissonWeight a j x) :=
  (Real.summable_pow_div_factorial (a * x / (1 + x))).mul_left (Real.exp (-a * x / (1 + x)))

theorem tsum_poissonWeight (a x : ℝ) :
    (∑' j : ℕ, poissonWeight a j x) = 1 := by
  have hexp : (∑' j : ℕ, (a * x / (1 + x)) ^ j / (Nat.factorial j : ℝ)) =
      Real.exp (a * x / (1 + x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a * x / (1 + x))).tsum_eq
  simp_rw [poissonWeight_def]
  rw [tsum_mul_left, hexp, ← Real.exp_add]
  have : -a * x / (1 + x) + a * x / (1 + x) = 0 := by ring
  rw [this, Real.exp_zero]

lemma poissonWeight_add_mul_choose (a : ℝ) (s l : ℕ) (x : ℝ) :
    poissonWeight a (l + s) x * (Nat.choose (l + s) s : ℝ) =
      ((a * x / (1 + x)) ^ s / (Nat.factorial s : ℝ)) * poissonWeight a l x := by
  rw [poissonWeight_def, poissonWeight_def, add_comm l s, pow_add (a * x / (1 + x)) s l]
  have hchoose := choose_div_factorial (Nat.le_add_right s l)
  rw [Nat.add_sub_cancel_left] at hchoose
  have hrew : Real.exp (-a * x / (1 + x)) *
      ((a * x / (1 + x)) ^ s * (a * x / (1 + x)) ^ l / (Nat.factorial (s + l) : ℝ)) *
      (Nat.choose (s + l) s : ℝ) =
      ((Nat.choose (s + l) s : ℝ) / (Nat.factorial (s + l) : ℝ)) *
        Real.exp (-a * x / (1 + x)) * (a * x / (1 + x)) ^ s * (a * x / (1 + x)) ^ l := by ring
  rw [hrew, hchoose]; ring

theorem summable_norm_poissonWeight_mul_choose (a : ℝ) (s : ℕ) (x : ℝ) :
    Summable (fun j : ℕ ↦ ‖poissonWeight a j x * (Nat.choose j s : ℝ)‖) := by
  rw [← summable_nat_add_iff s]; simp_rw [poissonWeight_add_mul_choose, norm_mul]
  refine Summable.mul_left _ ?_
  have heq : (fun l : ℕ ↦ ‖poissonWeight a l x‖) = fun l : ℕ ↦ Real.exp (-a * x / (1 + x)) *
      (|a * x / (1 + x)| ^ l / (Nat.factorial l : ℝ)) := by
    ext l
    have hexp_abs : |Real.exp (-a * x / (1 + x))| = Real.exp (-a * x / (1 + x)) :=
      abs_of_pos (Real.exp_pos _)
    have hfac_abs : |(Nat.factorial l : ℝ)| = (Nat.factorial l : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos l))
    rw [poissonWeight_def, Real.norm_eq_abs, abs_mul,
      abs_div ((a * x / (1 + x)) ^ l) (Nat.factorial l : ℝ), hexp_abs, hfac_abs, abs_pow]
  rw [heq]; exact (Real.summable_pow_div_factorial |a * x / (1 + x)|).mul_left _

theorem summable_poissonWeight_mul_choose (a : ℝ) (s : ℕ) (x : ℝ) :
    Summable (fun j : ℕ ↦ poissonWeight a j x * (Nat.choose j s : ℝ)) :=
  (summable_norm_poissonWeight_mul_choose a s x).of_norm

theorem tsum_poissonWeight_mul_choose (a : ℝ) (s : ℕ) (x : ℝ) :
    (∑' j : ℕ, poissonWeight a j x * (Nat.choose j s : ℝ)) =
      (a * x / (1 + x)) ^ s / (Nat.factorial s : ℝ) := by
  rw [← (summable_poissonWeight_mul_choose a s x).sum_add_tsum_nat_add s]
  have hsum0 : ∑ j ∈ Finset.range s, poissonWeight a j x * (Nat.choose j s : ℝ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]
  rw [hsum0, zero_add]; simp_rw [poissonWeight_add_mul_choose]
  rw [tsum_mul_left, tsum_poissonWeight a x, mul_one]

/-- General Cauchy product identity for `baskakovWeight1D` against a factorized kernel on
`Finset.antidiagonal k`. -/
lemma summable_and_tsum_antidiagonal_stdBaskakov_poisson (a : ℝ) (n : ℕ) (x : ℝ) (g₁ g₂ : ℕ → ℝ)
    (hg₁ : Summable (fun i : ℕ ↦ ‖stdBaskakovWeight n i x * g₁ i‖))
    (hg₂ : Summable (fun j : ℕ ↦ ‖poissonWeight a j x * g₂ j‖)) :
    Summable (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k,
        (stdBaskakovWeight n p.1 x * g₁ p.1) * (poissonWeight a p.2 x * g₂ p.2)) ∧
      (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k,
        (stdBaskakovWeight n p.1 x * g₁ p.1) * (poissonWeight a p.2 x * g₂ p.2)) =
      (∑' i : ℕ, stdBaskakovWeight n i x * g₁ i) * (∑' j : ℕ, poissonWeight a j x * g₂ j) :=
  ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hg₁ hg₂).of_norm,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hg₁ hg₂).symm⟩

private lemma baskakovWeight1D_mul_choose_eq_sum (a : ℝ) (n m k : ℕ) (x : ℝ) :
    baskakovWeight1D a n k x * (Nat.choose k m : ℝ) =
      ∑ r ∈ Finset.range (m + 1), ∑ p ∈ Finset.antidiagonal k,
        (stdBaskakovWeight n p.1 x * (Nat.choose p.1 r : ℝ)) *
          (poissonWeight a p.2 x * (Nat.choose p.2 (m - r) : ℝ)) := by
  rw [baskakovWeight1D_eq_sum_antidiagonal, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hv : (Nat.choose k m : ℝ) =
      ∑ r ∈ Finset.range (m + 1), (Nat.choose p.1 r : ℝ) * (Nat.choose p.2 (m - r) : ℝ) := by
    rw [← Finset.mem_antidiagonal.mp hp, Nat.add_choose_eq p.1 p.2 m,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun r s ↦ p.1.choose r * p.2.choose s) m]
    push_cast; rfl
  rw [hv, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma summable_norm_stdBaskakovWeight_mul_choose (n r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun i : ℕ ↦ ‖stdBaskakovWeight n i x * (Nat.choose i r : ℝ)‖) := by
  refine (summable_stdBaskakovWeight_mul_choose n r hx).congr fun i ↦ ?_
  exact (Real.norm_of_nonneg
    (mul_nonneg (stdBaskakovWeight_nonneg n i hx) (Nat.cast_nonneg _))).symm

/-- Binomial moments of the generalized Baskakov basis weights $W_{n,k}^a(x)$:
$\sum_{k=0}^\infty W_{n,k}^a(x) \binom{k}{m} =
\sum_{r=0}^m \frac{(n)_r}{r!} x^r \frac{(ax/(1+x))^{m-r}}{(m-r)!}$. -/
theorem summable_baskakovWeight1D_mul_choose (a : ℝ) (n m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * (Nat.choose k m : ℝ)) := by
  simp_rw [baskakovWeight1D_mul_choose_eq_sum]
  exact summable_sum fun r _ ↦
    (summable_and_tsum_antidiagonal_stdBaskakov_poisson a n x _ _
      (summable_norm_stdBaskakovWeight_mul_choose n r hx)
      (summable_norm_poissonWeight_mul_choose a (m - r) x)).1

theorem tsum_baskakovWeight1D_mul_choose (a : ℝ) (n m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, baskakovWeight1D a n k x * (Nat.choose k m : ℝ)) =
      ∑ r ∈ Finset.range (m + 1),
        (pochhammerNat n r / (Nat.factorial r : ℝ)) * x ^ r *
          ((a * x / (1 + x)) ^ (m - r) / (Nat.factorial (m - r) : ℝ)) := by
  have hpart : ∀ r ∈ Finset.range (m + 1),
      Summable (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k,
        (stdBaskakovWeight n p.1 x * (Nat.choose p.1 r : ℝ)) *
          (poissonWeight a p.2 x * (Nat.choose p.2 (m - r) : ℝ))) ∧
      (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k,
        (stdBaskakovWeight n p.1 x * (Nat.choose p.1 r : ℝ)) *
          (poissonWeight a p.2 x * (Nat.choose p.2 (m - r) : ℝ))) =
        (pochhammerNat n r / (Nat.factorial r : ℝ)) * x ^ r *
          ((a * x / (1 + x)) ^ (m - r) / (Nat.factorial (m - r) : ℝ)) := by
    intro r _
    have h := summable_and_tsum_antidiagonal_stdBaskakov_poisson a n x
      (fun i ↦ (Nat.choose i r : ℝ)) (fun j ↦ (Nat.choose j (m - r) : ℝ))
      (summable_norm_stdBaskakovWeight_mul_choose n r hx)
      (summable_norm_poissonWeight_mul_choose a (m - r) x)
    rwa [tsum_stdBaskakovWeight_mul_choose n r hx, tsum_poissonWeight_mul_choose a (m - r) x] at h
  simp_rw [baskakovWeight1D_mul_choose_eq_sum]
  rw [(hasSum_sum fun r hr ↦ (hpart r hr).1.hasSum).tsum_eq]
  exact Finset.sum_congr rfl fun r hr ↦ (hpart r hr).2

theorem summable_baskakovWeight1D (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x) := by
  simpa using summable_baskakovWeight1D_mul_choose a n 0 hx

theorem tsum_baskakovWeight1D (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, baskakovWeight1D a n k x) = 1 := by
  simpa [pochhammerNat_zero] using tsum_baskakovWeight1D_mul_choose a n 0 hx

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

private lemma six_mul_choose_three_add (k : ℕ) :
    6 * k.choose 3 + 6 * k.choose 2 + k = k ^ 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 := two_mul_choose_two_add k
    rw [Nat.choose_succ_succ k 2, Nat.choose_succ_succ k 1, Nat.choose_one_right]; linarith

theorem summable_baskakovWeight1D_mul_id (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * (k : ℝ)) := by
  simpa using summable_baskakovWeight1D_mul_choose a n 1 hx

theorem tsum_baskakovWeight1D_mul_id (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, baskakovWeight1D a n k x * (k : ℝ)) = (n : ℝ) * x + a * x / (1 + x) := by
  have h := tsum_baskakovWeight1D_mul_choose a n 1 hx
  simp only [Nat.choose_one_right, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    pochhammerNat_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add,
    Nat.sub_zero, pow_one, pochhammerNat_one, Nat.factorial_one, Nat.sub_self] at h
  linarith

private lemma baskakovWeight1D_mul_sq_eq (a : ℝ) (n : ℕ) (x : ℝ) :
    (fun k : ℕ ↦ baskakovWeight1D a n k x * (k : ℝ) ^ 2) =
      fun k : ℕ ↦ 2 * (baskakovWeight1D a n k x * (Nat.choose k 2 : ℝ)) +
        baskakovWeight1D a n k x * (k : ℝ) := by
  ext k
  have hk : 2 * (Nat.choose k 2 : ℝ) + (k : ℝ) = (k : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_add k
  rw [← hk]; ring

theorem summable_baskakovWeight1D_mul_sq (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * (k : ℝ) ^ 2) := by
  rw [baskakovWeight1D_mul_sq_eq]
  exact ((summable_baskakovWeight1D_mul_choose a n 2 hx).mul_left 2).add
    (summable_baskakovWeight1D_mul_id a n hx)

theorem tsum_baskakovWeight1D_mul_sq (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, baskakovWeight1D a n k x * (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * x ^ 2 + (2 * (n : ℝ) * x * (a * x / (1 + x)) + (n : ℝ) * x) +
        ((a * x / (1 + x)) ^ 2 + a * x / (1 + x)) := by
  have hs2 := summable_baskakovWeight1D_mul_choose a n 2 hx
  have hs1 := summable_baskakovWeight1D_mul_id a n hx
  rw [baskakovWeight1D_mul_sq_eq, (hs2.mul_left 2).tsum_add hs1, tsum_mul_left,
    tsum_baskakovWeight1D_mul_choose a n 2 hx, tsum_baskakovWeight1D_mul_id a n hx]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pochhammerNat_zero,
    pochhammerNat_one, pochhammerNat_two, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one, pow_zero, pow_one, mul_one,
    zero_add]
  ring

private lemma baskakovWeight1D_mul_cube_eq (a : ℝ) (n : ℕ) (x : ℝ) :
    (fun k : ℕ ↦ baskakovWeight1D a n k x * (k : ℝ) ^ 3) =
      fun k : ℕ ↦ 6 * (baskakovWeight1D a n k x * (Nat.choose k 3 : ℝ)) +
        6 * (baskakovWeight1D a n k x * (Nat.choose k 2 : ℝ)) +
        baskakovWeight1D a n k x * (k : ℝ) := by
  ext k
  have hk : 6 * (Nat.choose k 3 : ℝ) + 6 * (Nat.choose k 2 : ℝ) + (k : ℝ) = (k : ℝ) ^ 3 := by
    exact_mod_cast six_mul_choose_three_add k
  rw [← hk]; ring

theorem summable_baskakovWeight1D_mul_cube (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * (k : ℝ) ^ 3) := by
  rw [baskakovWeight1D_mul_cube_eq]
  exact (((summable_baskakovWeight1D_mul_choose a n 3 hx).mul_left 6).add
    ((summable_baskakovWeight1D_mul_choose a n 2 hx).mul_left 6)).add
    (summable_baskakovWeight1D_mul_id a n hx)

theorem tsum_baskakovWeight1D_mul_cube (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, baskakovWeight1D a n k x * (k : ℝ) ^ 3) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3 +
        3 * (n : ℝ) * ((n : ℝ) + 1) * x ^ 2 * (1 + a * x / (1 + x)) +
        (n : ℝ) * x * (1 + 6 * (a * x / (1 + x)) + 3 * (a * x / (1 + x)) ^ 2) +
        (a * x / (1 + x) + 3 * (a * x / (1 + x)) ^ 2 + (a * x / (1 + x)) ^ 3) := by
  have hs3 := summable_baskakovWeight1D_mul_choose a n 3 hx
  have hs2 := summable_baskakovWeight1D_mul_choose a n 2 hx
  have hs1 := summable_baskakovWeight1D_mul_id a n hx
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [baskakovWeight1D_mul_cube_eq, ((hs3.mul_left 6).add (hs2.mul_left 6)).tsum_add hs1,
    (hs3.mul_left 6).tsum_add (hs2.mul_left 6), tsum_mul_left, tsum_mul_left,
    tsum_baskakovWeight1D_mul_choose a n 3 hx, tsum_baskakovWeight1D_mul_choose a n 2 hx,
    tsum_baskakovWeight1D_mul_id a n hx]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pochhammerNat_zero,
    pochhammerNat_one, pochhammerNat_two, pochhammerNat_three, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, hfac3, Nat.cast_one, Nat.cast_ofNat, div_one, pow_zero,
    pow_one, mul_one, zero_add]
  ring

private lemma add_one_pow_le_factorial_mul_choose (k m : ℕ) :
    (k + 1) ^ m ≤ Nat.factorial m * Nat.choose (k + m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : Nat.factorial (m + 1) * Nat.choose (k + (m + 1)) (m + 1) =
        (k + m + 1) * (Nat.factorial m * Nat.choose (k + m) m) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m + 1) k)
      rw [Nat.add_sub_cancel_right] at h1
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
      rw [Nat.add_sub_cancel_right] at h2
      calc
        Nat.factorial (m + 1) * Nat.choose (k + (m + 1)) (m + 1) * Nat.factorial k
          = Nat.choose (k + (m + 1)) (m + 1) * Nat.factorial (m + 1) * Nat.factorial k := by ring
        _ = Nat.factorial (k + (m + 1)) := h1
        _ = (k + m + 1) * Nat.factorial (k + m) := by rw [← Nat.add_assoc, Nat.factorial_succ]
        _ = (k + m + 1) * (Nat.choose (k + m) m * Nat.factorial m * Nat.factorial k) := by
            rw [← h2]
        _ = (k + m + 1) * (Nat.factorial m * Nat.choose (k + m) m) * Nat.factorial k := by ring
    rw [pow_succ', hfac]
    exact Nat.mul_le_mul (by omega) ih

private lemma add_one_pow_le_sum_choose (k m : ℕ) :
    ((k : ℝ) + 1) ^ m ≤
      (Nat.factorial m : ℝ) *
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m (m - j) : ℝ) * (Nat.choose k j : ℝ) := by
  have h1 : ((k : ℝ) + 1) ^ m ≤ (Nat.factorial m : ℝ) * (Nat.choose (k + m) m : ℝ) := by
    exact_mod_cast add_one_pow_le_factorial_mul_choose k m
  have h2 : (Nat.choose (k + m) m : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m (m - j) : ℝ) * (Nat.choose k j : ℝ) := by
    rw [Nat.add_choose_eq k m m,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun j s ↦ k.choose j * m.choose s) m]
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [h2] at h1

theorem summable_stdBaskakovWeight_mul_add_one_pow (n m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun i : ℕ ↦ stdBaskakovWeight n i x * ((i : ℝ) + 1) ^ m) := by
  have hle : ∀ i : ℕ, stdBaskakovWeight n i x * ((i : ℝ) + 1) ^ m ≤
      ∑ j ∈ Finset.range (m + 1), (Nat.factorial m : ℝ) * (Nat.choose m (m - j) : ℝ) *
        (stdBaskakovWeight n i x * (Nat.choose i j : ℝ)) := fun i ↦ by
    refine (mul_le_mul_of_nonneg_left (add_one_pow_le_sum_choose i m)
      (stdBaskakovWeight_nonneg n i hx)).trans_eq ?_
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (stdBaskakovWeight_nonneg n i hx) (by positivity)) hle
    (summable_sum fun j _ ↦ (summable_stdBaskakovWeight_mul_choose n j hx).mul_left _)

theorem summable_norm_poissonWeight_mul_add_one_pow (a : ℝ) (m : ℕ) (x : ℝ) :
    Summable (fun j : ℕ ↦ ‖poissonWeight a j x‖ * ((j : ℝ) + 1) ^ m) := by
  have hle : ∀ j : ℕ, ‖poissonWeight a j x‖ * ((j : ℝ) + 1) ^ m ≤
      ∑ r ∈ Finset.range (m + 1), (Nat.factorial m : ℝ) * (Nat.choose m (m - r) : ℝ) *
        ‖poissonWeight a j x * (Nat.choose j r : ℝ)‖ := fun j ↦ by
    refine (mul_le_mul_of_nonneg_left (add_one_pow_le_sum_choose j m)
      (norm_nonneg (poissonWeight a j x))).trans_eq ?_
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]; ring
  exact Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (by positivity)) hle
    (summable_sum fun r _ ↦ (summable_norm_poissonWeight_mul_choose a r x).mul_left _)

private lemma baskakovWeight1D_mul_add_one_pow_le_sum {a : ℝ} (ha : 0 ≤ a) (n m k : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    baskakovWeight1D a n k x * ((k : ℝ) + 1) ^ m ≤
      ∑ j ∈ Finset.range (m + 1),
        (Nat.factorial m : ℝ) * (Nat.choose m (m - j) : ℝ) *
          (baskakovWeight1D a n k x * (Nat.choose k j : ℝ)) := by
  refine (mul_le_mul_of_nonneg_left (add_one_pow_le_sum_choose k m)
    (baskakovWeight1D_nonneg ha n k hx)).trans_eq ?_
  rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem summable_baskakovWeight1D_mul_add_one_pow {a : ℝ} (ha : 0 ≤ a) (n m : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * ((k : ℝ) + 1) ^ m) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx) (by positivity))
    (fun k ↦ baskakovWeight1D_mul_add_one_pow_le_sum ha n m k hx)
    (summable_sum fun j _ ↦ (summable_baskakovWeight1D_mul_choose a n j hx).mul_left _)

private lemma pochhammerNat_le_pow (n r m : ℕ) (hrm : r ≤ m) :
    pochhammerNat n r ≤ (1 + (m : ℝ)) ^ m * ((n : ℝ) + 1) ^ m := by
  have h1 : pochhammerNat n r ≤ ((1 + (m : ℝ)) * ((n : ℝ) + 1)) ^ r := by
    induction r with
    | zero => simp [pochhammerNat_zero]
    | succ r ih =>
      rw [pochhammerNat_succ, pow_succ]
      have hrm' : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact mul_le_mul (ih (by omega)) (by nlinarith) (by positivity) (by positivity)
  rw [← mul_pow]
  refine h1.trans (pow_le_pow_right₀ ?_ hrm)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

lemma pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) {r m : ℕ} (hrm : r ≤ m) :
    x ^ r ≤ 1 + x ^ m := by
  rcases le_total x 1 with hx1 | hx1
  · have h1 : x ^ r ≤ 1 := pow_le_one₀ hx hx1
    linarith [pow_nonneg hx m]
  · linarith [pow_le_pow_right₀ hx1 hrm]

/-- Uniform polynomial moment bound for the generalized Baskakov basis weights:
for every $a \ge 0$ and $m \in \mathbb{N}$, there exists $C > 0$ such that
$\sum_{k=0}^\infty W_{n,k}^a(x) (k+1)^m \le C (n+1)^m (1 + x^m)$ for all $n \in \mathbb{N}$
and $x \ge 0$. -/
theorem tsum_baskakovWeight1D_mul_add_one_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∃ C > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      (∑' k : ℕ, baskakovWeight1D a n k x * ((k : ℝ) + 1) ^ m) ≤
        C * ((n : ℝ) + 1) ^ m * (1 + x ^ m) := by
  let B : ℝ := (1 + (m : ℝ)) ^ m * (1 + a) ^ m
  let C : ℝ := (Nat.factorial m : ℝ) * (((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ m * B) + 1
  refine ⟨C, by positivity, fun n x hx ↦ ?_⟩
  have hterm_le : ∀ j ∈ Finset.range (m + 1),
      (∑' k : ℕ, baskakovWeight1D a n k x * (Nat.choose k j : ℝ)) ≤
        ((m : ℝ) + 1) * B * ((n : ℝ) + 1) ^ m * (1 + x ^ m) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [tsum_baskakovWeight1D_mul_choose a n j hx]
    have hr_le : ∀ r ∈ Finset.range (j + 1),
        (pochhammerNat n r / (Nat.factorial r : ℝ)) * x ^ r *
          ((a * x / (1 + x)) ^ (j - r) / (Nat.factorial (j - r) : ℝ)) ≤
          B * ((n : ℝ) + 1) ^ m * (1 + x ^ m) := by
      intro r hr
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hrm : r ≤ m := hrj.trans hjm
      have hp1 : pochhammerNat n r / (Nat.factorial r : ℝ) ≤
          (1 + (m : ℝ)) ^ m * ((n : ℝ) + 1) ^ m :=
        (div_le_self (pochhammerNat_nonneg n r)
          (Nat.one_le_cast.mpr (Nat.factorial_pos r))).trans (pochhammerNat_le_pow n r m hrm)
      have hμ0 : 0 ≤ a * x / (1 + x) := div_nonneg (mul_nonneg ha hx) (by linarith)
      have hμa : a * x / (1 + x) ≤ 1 + a := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hp3 : (a * x / (1 + x)) ^ (j - r) / (Nat.factorial (j - r) : ℝ) ≤ (1 + a) ^ m :=
        (div_le_self (pow_nonneg hμ0 _)
          (Nat.one_le_cast.mpr (Nat.factorial_pos (j - r)))).trans
          ((pow_le_pow_left₀ hμ0 hμa (j - r)).trans
            (pow_le_pow_right₀ (by linarith) ((Nat.sub_le j r).trans hjm)))
      have h12 := mul_le_mul hp1 (pow_le_one_add_pow hx hrm) (pow_nonneg hx r) (by positivity)
      refine (mul_le_mul h12 hp3 (by positivity) (by positivity)).trans_eq ?_
      dsimp [B]; ring
    refine (Finset.sum_le_card_nsmul (Finset.range (j + 1)) _ _ hr_le).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have hjm_cast : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hjm 1
    exact (mul_le_mul_of_nonneg_right hjm_cast (by positivity)).trans_eq (by ring)
  have hsum_le : (∑' k : ℕ, baskakovWeight1D a n k x * ((k : ℝ) + 1) ^ m) ≤
      ∑ j ∈ Finset.range (m + 1), (Nat.factorial m : ℝ) * (Nat.choose m (m - j) : ℝ) *
        (∑' k : ℕ, baskakovWeight1D a n k x * (Nat.choose k j : ℝ)) := by
    have hsumm_rhs : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
        (Nat.factorial m : ℝ) * (Nat.choose m (m - j) : ℝ) *
          (baskakovWeight1D a n k x * (Nat.choose k j : ℝ))) :=
      summable_sum fun j _ ↦ (summable_baskakovWeight1D_mul_choose a n j hx).mul_left _
    refine ((summable_baskakovWeight1D_mul_add_one_pow ha n m hx).tsum_le_tsum
      (fun k ↦ baskakovWeight1D_mul_add_one_pow_le_sum ha n m k hx) hsumm_rhs).trans_eq ?_
    rw [(hasSum_sum fun j _ ↦ ((summable_baskakovWeight1D_mul_choose a n j hx).mul_left
      ((Nat.factorial m : ℝ) * (Nat.choose m (m - j) : ℝ))).hasSum).tsum_eq]
    exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
  refine hsum_le.trans ?_
  have hj_le : ∀ j ∈ Finset.range (m + 1),
      (Nat.factorial m : ℝ) * (Nat.choose m (m - j) : ℝ) *
        (∑' k : ℕ, baskakovWeight1D a n k x * (Nat.choose k j : ℝ)) ≤
        (Nat.factorial m : ℝ) * (2 : ℝ) ^ m *
          (((m : ℝ) + 1) * B * ((n : ℝ) + 1) ^ m * (1 + x ^ m)) := by
    intro j hj
    have hch : (Nat.choose m (m - j) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.choose_le_two_pow m (m - j))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _)) (hterm_le j hj)
      (tsum_nonneg fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx) (Nat.cast_nonneg _))
      (by positivity)
  refine (Finset.sum_le_card_nsmul (Finset.range (m + 1)) _ _ hj_le).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have hpos_factor : 0 ≤ ((n : ℝ) + 1) ^ m * (1 + x ^ m) := by positivity
  calc
    ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m *
        (((m : ℝ) + 1) * B * ((n : ℝ) + 1) ^ m * (1 + x ^ m)))
      = ((Nat.factorial m : ℝ) * (((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ m * B)) *
          (((n : ℝ) + 1) ^ m * (1 + x ^ m)) := by push_cast; ring
    _ ≤ C * (((n : ℝ) + 1) ^ m * (1 + x ^ m)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hpos_factor
    _ = C * ((n : ℝ) + 1) ^ m * (1 + x ^ m) := by ring

/-! ### Positivity, Linearity, Monotonicity, and Cauchy--Schwarz -/

lemma cellLeft_le_cellRight (n k : ℕ) :
    (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma cellLeft_nonneg (n k : ℕ) : 0 ≤ (k : ℝ) / ((n : ℝ) + 1) :=
  div_nonneg (Nat.cast_nonneg k) (by positivity)

lemma kantorovichCellAvg1D_const (n k : ℕ) (c : ℝ) :
    kantorovichCellAvg1D n k (fun _ ↦ c) = c := by
  rw [kantorovichCellAvg1D_def, intervalIntegral.integral_const, smul_eq_mul]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

lemma kantorovichCellAvg1D_smul (n k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    kantorovichCellAvg1D n k (fun t ↦ c * f t) = c * kantorovichCellAvg1D n k f := by
  rw [kantorovichCellAvg1D_def, kantorovichCellAvg1D_def, intervalIntegral.integral_const_mul]; ring

lemma kantorovichCellAvg1D_add (n k : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hg : IntervalIntegrable g volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) :
    kantorovichCellAvg1D n k (fun t ↦ f t + g t) =
      kantorovichCellAvg1D n k f + kantorovichCellAvg1D n k g := by
  rw [kantorovichCellAvg1D_def, kantorovichCellAvg1D_def, kantorovichCellAvg1D_def,
    intervalIntegral.integral_add hf hg]; ring

lemma kantorovichCellAvg1D_sub (n k : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hg : IntervalIntegrable g volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) :
    kantorovichCellAvg1D n k (fun t ↦ f t - g t) =
      kantorovichCellAvg1D n k f - kantorovichCellAvg1D n k g := by
  rw [kantorovichCellAvg1D_def, kantorovichCellAvg1D_def, kantorovichCellAvg1D_def,
    intervalIntegral.integral_sub hf hg]; ring

lemma kantorovichCellAvg1D_nonneg (n k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)), 0 ≤ f t) :
    0 ≤ kantorovichCellAvg1D n k f := by
  rw [kantorovichCellAvg1D_def]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (cellLeft_le_cellRight n k) hf)

lemma kantorovichCellAvg1D_mono (n k : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hg : IntervalIntegrable g volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hfg : ∀ t ∈ Set.Icc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)), f t ≤ g t) :
    kantorovichCellAvg1D n k f ≤ kantorovichCellAvg1D n k g := by
  rw [kantorovichCellAvg1D_def, kantorovichCellAvg1D_def]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (cellLeft_le_cellRight n k) hf hg hfg) (by positivity)

lemma abs_kantorovichCellAvg1D_le (n k : ℕ) (f : ℝ → ℝ) :
    |kantorovichCellAvg1D n k f| ≤ kantorovichCellAvg1D n k (fun t ↦ |f t|) := by
  rw [kantorovichCellAvg1D_def, kantorovichCellAvg1D_def, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (cellLeft_le_cellRight n k)) (by positivity)

theorem baskakovKantorovich1D_const (a : ℝ) (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun _ ↦ c) x = c := by
  rw [baskakovKantorovich1D_def]; simp_rw [kantorovichCellAvg1D_const]
  rw [tsum_mul_right, tsum_baskakovWeight1D a n hx, one_mul]

theorem baskakovKantorovich1D_smul (a : ℝ) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    baskakovKantorovich1D a n (fun t ↦ c * f t) x = c * baskakovKantorovich1D a n f x := by
  rw [baskakovKantorovich1D_def, baskakovKantorovich1D_def]
  simp_rw [kantorovichCellAvg1D_smul, ← mul_assoc, mul_comm _ c, mul_assoc]
  exact tsum_mul_left

lemma summable_baskakovWeight1D_smul {a : ℝ} {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k f)) (c : ℝ) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ c * f t)) :=
  (hf.mul_left c).congr fun k ↦ by rw [kantorovichCellAvg1D_smul]; ring

theorem baskakovKantorovich1D_add (a : ℝ) (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (hf_int : ∀ k : ℕ,
      IntervalIntegrable f volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hg_int : ∀ k : ℕ,
      IntervalIntegrable g volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hf : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k f))
    (hg : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k g)) :
    baskakovKantorovich1D a n (fun t ↦ f t + g t) x =
      baskakovKantorovich1D a n f x + baskakovKantorovich1D a n g x := by
  rw [baskakovKantorovich1D_def, baskakovKantorovich1D_def, baskakovKantorovich1D_def,
    ← hf.tsum_add hg]
  exact tsum_congr fun k ↦ by rw [kantorovichCellAvg1D_add n k (hf_int k) (hg_int k), mul_add]

theorem baskakovKantorovich1D_sub (a : ℝ) (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (hf_int : ∀ k : ℕ,
      IntervalIntegrable f volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hg_int : ∀ k : ℕ,
      IntervalIntegrable g volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hf : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k f))
    (hg : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k g)) :
    baskakovKantorovich1D a n (fun t ↦ f t - g t) x =
      baskakovKantorovich1D a n f x - baskakovKantorovich1D a n g x := by
  rw [baskakovKantorovich1D_def, baskakovKantorovich1D_def, baskakovKantorovich1D_def,
    ← hf.tsum_sub hg]
  exact tsum_congr fun k ↦ by rw [kantorovichCellAvg1D_sub n k (hf_int k) (hg_int k), mul_sub]

theorem baskakovKantorovich1D_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hf : ∀ t ≥ 0, 0 ≤ f t) :
    0 ≤ baskakovKantorovich1D a n f x := by
  rw [baskakovKantorovich1D_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx)
    (kantorovichCellAvg1D_nonneg n k fun t ht ↦ hf t ((cellLeft_nonneg n k).trans ht.1))

theorem baskakovKantorovich1D_mono {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf_int : ∀ k : ℕ,
      IntervalIntegrable f volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hg_int : ∀ k : ℕ,
      IntervalIntegrable g volume ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hf : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k f))
    (hg : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k g))
    (hfg : ∀ t ≥ 0, f t ≤ g t) :
    baskakovKantorovich1D a n f x ≤ baskakovKantorovich1D a n g x := by
  rw [baskakovKantorovich1D_def, baskakovKantorovich1D_def]
  refine hf.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left ?_
    (baskakovWeight1D_nonneg ha n k hx)) hg
  exact kantorovichCellAvg1D_mono n k (hf_int k) (hg_int k) fun t ht ↦
    hfg t ((cellLeft_nonneg n k).trans ht.1)

theorem abs_baskakovKantorovich1D_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hf : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ |f t|))) :
    |baskakovKantorovich1D a n f x| ≤ baskakovKantorovich1D a n (fun t ↦ |f t|) x := by
  rw [baskakovKantorovich1D_def, baskakovKantorovich1D_def]
  have hle : ∀ k : ℕ, ‖baskakovWeight1D a n k x * kantorovichCellAvg1D n k f‖ ≤
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ |f t|) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (baskakovWeight1D_nonneg ha n k hx)]
    exact mul_le_mul_of_nonneg_left (abs_kantorovichCellAvg1D_le n k f)
      (baskakovWeight1D_nonneg ha n k hx)
  have hnorm : Summable (fun k : ℕ ↦ ‖baskakovWeight1D a n k x * kantorovichCellAvg1D n k f‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hf
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hf)

lemma le_sqrt_mul_of_forall_pos_le {S A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ε > 0, S ≤ (ε / 2) * A + (1 / (2 * ε)) * B) :
    S ≤ Real.sqrt A * Real.sqrt B := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · rw [Real.sqrt_zero, zero_mul]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    have h1 := h ((B + 1) / (2 * δ)) (by positivity)
    have h2 : (1 / (2 * ((B + 1) / (2 * δ)))) * B ≤ δ := by
      have : (1 / (2 * ((B + 1) / (2 * δ)))) * B = δ * B / (B + 1) := by field_simp
      rw [this, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · rcases eq_or_lt_of_le hB with rfl | hBpos
    · rw [Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      have h1 := h (2 * δ / (A + 1)) (by positivity)
      have h2 : ((2 * δ / (A + 1)) / 2) * A ≤ δ := by
        have : ((2 * δ / (A + 1)) / 2) * A = δ * A / (A + 1) := by field_simp
        rw [this, div_le_iff₀ (by linarith)]; nlinarith
      linarith
    · have hAs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
      have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      have hAs0 : Real.sqrt A ≠ 0 := ne_of_gt hAs
      have hBs0 : Real.sqrt B ≠ 0 := ne_of_gt hBs
      refine (h (Real.sqrt B / Real.sqrt A) (div_pos hBs hAs)).trans_eq ?_
      have h1 : (Real.sqrt B / Real.sqrt A / 2) * A = (1 / 2) * (Real.sqrt A * Real.sqrt B) := by
        calc
          (Real.sqrt B / Real.sqrt A / 2) * A
            = (Real.sqrt B / Real.sqrt A / 2) * (Real.sqrt A ^ 2) := by rw [Real.sq_sqrt hA]
          _ = (1 / 2) * (Real.sqrt A * Real.sqrt B) := by field_simp
      have h2 : (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B =
          (1 / 2) * (Real.sqrt A * Real.sqrt B) := by
        calc
          (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B
            = (1 / (2 * (Real.sqrt B / Real.sqrt A))) * (Real.sqrt B ^ 2) := by
                rw [Real.sq_sqrt hB]
          _ = (1 / 2) * (Real.sqrt A * Real.sqrt B) := by field_simp
      linarith

lemma mul_le_half_eps_sq_add (u v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    u * v ≤ (ε / 2) * u ^ 2 + (1 / (2 * ε)) * v ^ 2 := by
  rw [← sub_nonneg]
  have : (ε / 2) * u ^ 2 + (1 / (2 * ε)) * v ^ 2 - u * v = (ε * u - v) ^ 2 / (2 * ε) := by
    field_simp; ring
  rw [this]; positivity

/-- Cauchy--Schwarz inequality for the univariate operator $K_n^a$. -/
theorem baskakovKantorovich1D_mul_le_sqrt {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x)
    (hfg_int : ∀ k : ℕ, IntervalIntegrable (fun t ↦ f t * g t) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hf2_int : ∀ k : ℕ, IntervalIntegrable (fun t ↦ (f t) ^ 2) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hg2_int : ∀ k : ℕ, IntervalIntegrable (fun t ↦ (g t) ^ 2) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
    (hfg : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ f t * g t)))
    (hf2 : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (f t) ^ 2)))
    (hg2 : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (g t) ^ 2))) :
    baskakovKantorovich1D a n (fun t ↦ f t * g t) x ≤
      Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (f t) ^ 2) x) *
        Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (g t) ^ 2) x) := by
  refine le_sqrt_mul_of_forall_pos_le
    (baskakovKantorovich1D_nonneg ha n hx fun _ _ ↦ sq_nonneg _)
    (baskakovKantorovich1D_nonneg ha n hx fun _ _ ↦ sq_nonneg _) fun ε hε ↦ ?_
  have hs1 := summable_baskakovWeight1D_smul hf2 (ε / 2)
  have hs2 := summable_baskakovWeight1D_smul hg2 (1 / (2 * ε))
  have hlin :
      baskakovKantorovich1D a n (fun t ↦ (ε / 2) * (f t) ^ 2 + (1 / (2 * ε)) * (g t) ^ 2) x =
        (ε / 2) * baskakovKantorovich1D a n (fun t ↦ (f t) ^ 2) x +
          (1 / (2 * ε)) * baskakovKantorovich1D a n (fun t ↦ (g t) ^ 2) x := by
    rw [baskakovKantorovich1D_add a n (fun k ↦ (hf2_int k).const_mul _)
      (fun k ↦ (hg2_int k).const_mul _) hs1 hs2,
      baskakovKantorovich1D_smul, baskakovKantorovich1D_smul]
  rw [← hlin]
  refine baskakovKantorovich1D_mono ha n hx hfg_int
    (fun k ↦ ((hf2_int k).const_mul _).add ((hg2_int k).const_mul _)) hfg
    ((hs1.add hs2).congr fun k ↦ by
      rw [← mul_add, ← kantorovichCellAvg1D_add n k ((hf2_int k).const_mul _)
        ((hg2_int k).const_mul _)])
    fun t _ ↦ mul_le_half_eps_sq_add (f t) (g t) hε

theorem baskakovKantorovich2D_fst (a : ℝ) (n₁ n₂ : ℕ) (f₁ : ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f₁ p.1) x y = baskakovKantorovich1D a n₁ f₁ x := by
  have heq : (fun p : ℝ × ℝ ↦ f₁ p.1) = fun p : ℝ × ℝ ↦ f₁ p.1 * (1 : ℝ) := by ext p; ring
  rw [heq, baskakovKantorovich2D_mul_split a n₁ n₂ f₁ (fun _ ↦ (1 : ℝ)) x y,
    baskakovKantorovich1D_const a n₂ 1 hy, mul_one]

theorem baskakovKantorovich2D_snd (a : ℝ) (n₁ n₂ : ℕ) (f₂ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f₂ p.2) x y = baskakovKantorovich1D a n₂ f₂ y := by
  have heq : (fun p : ℝ × ℝ ↦ f₂ p.2) = fun p : ℝ × ℝ ↦ (1 : ℝ) * f₂ p.2 := by ext p; ring
  rw [heq, baskakovKantorovich2D_mul_split a n₁ n₂ (fun _ ↦ (1 : ℝ)) f₂ x y,
    baskakovKantorovich1D_const a n₁ 1 hx, one_mul]

theorem baskakovKantorovich2D_const (a : ℝ) (n₁ n₂ : ℕ) (c : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun _ ↦ c) x y = c := by
  rw [baskakovKantorovich2D_fst a n₁ n₂ (fun _ ↦ c) x hy, baskakovKantorovich1D_const a n₁ c hx]

theorem baskakovKantorovich2D_smul (a : ℝ) (n₁ n₂ : ℕ) (c : ℝ) (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ c * f p) x y =
      c * baskakovKantorovich2D a n₁ n₂ f x y := by
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def]
  have hcell : ∀ k₁ k₂ : ℕ, kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ c * f p) =
      c * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f := fun k₁ k₂ ↦ by
    rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def]
    simp_rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hcell, ← mul_assoc, mul_comm _ c, mul_assoc, tsum_mul_left]

lemma kantorovichCellAvg2D_nonneg (n₁ n₂ k₁ k₂ : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ∀ u ∈ Set.Icc ((k₁ : ℝ) / ((n₁ : ℝ) + 1)) (((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1)),
      ∀ v ∈ Set.Icc ((k₂ : ℝ) / ((n₂ : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1)),
        0 ≤ f (u, v)) :
    0 ≤ kantorovichCellAvg2D n₁ n₂ k₁ k₂ f := by
  rw [kantorovichCellAvg2D_def]
  refine mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (cellLeft_le_cellRight n₂ k₂) fun v hv ↦ ?_)
  exact intervalIntegral.integral_nonneg (cellLeft_le_cellRight n₁ k₁) fun u hu ↦ hf u hu v hv

theorem baskakovKantorovich2D_nonneg {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ : ℕ) {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : ∀ p ∈ quadrantI, 0 ≤ f p) :
    0 ≤ baskakovKantorovich2D a n₁ n₂ f x y := by
  rw [baskakovKantorovich2D_def]
  refine tsum_nonneg fun k₁ ↦ tsum_nonneg fun k₂ ↦
    mul_nonneg (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy) ?_
  exact kantorovichCellAvg2D_nonneg n₁ n₂ k₁ k₂ fun u hu v hv ↦
    hf (u, v) (mem_quadrantI.mpr
      ⟨(cellLeft_nonneg n₁ k₁).trans hu.1, (cellLeft_nonneg n₂ k₂).trans hv.1⟩)

/-! ### Explicit Cell Averages, Monomial Moments, and Lemma 1(i) -/

lemma kantorovichCellAvg1D_sub_pow (n k r : ℕ) (x : ℝ) :
    kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ r) =
      (1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r)) *
        ∑ m ∈ Finset.range (r + 1),
          (Nat.choose (r + 1) m : ℝ) * ((k : ℝ) - ((n : ℝ) + 1) * x) ^ m := by
  rw [kantorovichCellAvg1D_def]
  have hint : (∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), (t - x) ^ r) =
      ((((k : ℝ) + 1) / ((n : ℝ) + 1) - x) ^ (r + 1) -
        ((k : ℝ) / ((n : ℝ) + 1) - x) ^ (r + 1)) / ((r : ℝ) + 1) :=
    (intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ r) x).trans (integral_pow r)
  rw [hint]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
  set A : ℝ := (k : ℝ) - ((n : ℝ) + 1) * x
  have h1 : (k : ℝ) / ((n : ℝ) + 1) - x = A / ((n : ℝ) + 1) := by dsimp [A]; field_simp
  have h2 : ((k : ℝ) + 1) / ((n : ℝ) + 1) - x = (A + 1) / ((n : ℝ) + 1) := by
    dsimp [A]; field_simp; ring
  have hbinom : (A + 1) ^ (r + 1) - A ^ (r + 1) =
      ∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) * A ^ m := by
    rw [add_pow A 1 (r + 1), Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1, h2, div_pow, div_pow, ← sub_div, hbinom, pow_succ ((n : ℝ) + 1) r]; field_simp

lemma kantorovichCellAvg1D_pow (n k r : ℕ) :
    kantorovichCellAvg1D n k (fun t ↦ t ^ r) =
      (1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r)) *
        ∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) * (k : ℝ) ^ m := by
  simpa using kantorovichCellAvg1D_sub_pow n k r 0

lemma kantorovichCellAvg1D_id (n k : ℕ) :
    kantorovichCellAvg1D n k (fun t ↦ t) = ((k : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
  have h := kantorovichCellAvg1D_pow n k 1
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, mul_one, zero_add] at h
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [h]; push_cast; field_simp; ring

lemma kantorovichCellAvg1D_sq (n k : ℕ) :
    kantorovichCellAvg1D n k (fun t ↦ t ^ 2) =
      ((k : ℝ) ^ 2 + (k : ℝ) + 1 / 3) / ((n : ℝ) + 1) ^ 2 := by
  have h := kantorovichCellAvg1D_pow n k 2
  have hc21 : (Nat.choose 3 1 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 1 = 3)
  have hc22 : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    hc21, hc22, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one, zero_add] at h
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [h]; field_simp; ring

lemma kantorovichCellAvg1D_cube (n k : ℕ) :
    kantorovichCellAvg1D n k (fun t ↦ t ^ 3) =
      ((k : ℝ) ^ 3 + 3 / 2 * (k : ℝ) ^ 2 + (k : ℝ) + 1 / 4) / ((n : ℝ) + 1) ^ 3 := by
  have h := kantorovichCellAvg1D_pow n k 3
  have hc31 : (Nat.choose 4 1 : ℝ) = 4 := by exact_mod_cast (by decide : Nat.choose 4 1 = 4)
  have hc32 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have hc33 : (Nat.choose 4 3 : ℝ) = 4 := by exact_mod_cast (by decide : Nat.choose 4 3 = 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    hc31, hc32, hc33, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one, zero_add] at h
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [h]; field_simp; ring

theorem baskakovKantorovich1D_one (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun _ ↦ (1 : ℝ)) x = 1 :=
  baskakovKantorovich1D_const a n 1 hx

theorem baskakovKantorovich1D_id (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ t) x =
      ((n : ℝ) * x + a * x / (1 + x) + 1 / 2) / ((n : ℝ) + 1) := by
  rw [baskakovKantorovich1D_def]; simp_rw [kantorovichCellAvg1D_id]
  have heq : (fun k : ℕ ↦ baskakovWeight1D a n k x * (((k : ℝ) + 1 / 2) / ((n : ℝ) + 1))) =
      fun k : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
        (baskakovWeight1D a n k x * (k : ℝ) + (1 / 2) * baskakovWeight1D a n k x) := by ext k; ring
  rw [heq, tsum_mul_left, (summable_baskakovWeight1D_mul_id a n hx).tsum_add
    ((summable_baskakovWeight1D a n hx).mul_left (1 / 2)), tsum_mul_left,
    tsum_baskakovWeight1D_mul_id a n hx, tsum_baskakovWeight1D a n hx]; ring

theorem baskakovKantorovich1D_sq (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ t ^ 2) x =
      ((n : ℝ) ^ 2 * x ^ 2 + (n : ℝ) * x ^ 2 + 2 * (n : ℝ) * x +
        2 * a * (n : ℝ) * x ^ 2 / (1 + x) + a ^ 2 * x ^ 2 / (1 + x) ^ 2 +
        2 * a * x / (1 + x) + 1 / 3) / ((n : ℝ) + 1) ^ 2 := by
  rw [baskakovKantorovich1D_def]; simp_rw [kantorovichCellAvg1D_sq]
  have heq : (fun k : ℕ ↦
        baskakovWeight1D a n k x * (((k : ℝ) ^ 2 + (k : ℝ) + 1 / 3) / ((n : ℝ) + 1) ^ 2)) =
      fun k : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ *
        ((baskakovWeight1D a n k x * (k : ℝ) ^ 2 + baskakovWeight1D a n k x * (k : ℝ)) +
          (1 / 3) * baskakovWeight1D a n k x) := by ext k; ring
  have hs2 := summable_baskakovWeight1D_mul_sq a n hx
  have hs1 := summable_baskakovWeight1D_mul_id a n hx
  have hs0 := summable_baskakovWeight1D a n hx
  rw [heq, tsum_mul_left, (hs2.add hs1).tsum_add (hs0.mul_left (1 / 3)),
    hs2.tsum_add hs1, tsum_mul_left, tsum_baskakovWeight1D_mul_sq a n hx,
    tsum_baskakovWeight1D_mul_id a n hx, tsum_baskakovWeight1D a n hx]
  have hx1 : (1 + x) ≠ 0 := by linarith
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

theorem baskakovKantorovich1D_cube (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ t ^ 3) x =
      ((n : ℝ) ^ 3 * x ^ 3 + 3 * (n : ℝ) ^ 2 * x ^ 2 / 2 * (3 + 2 * x) +
        3 * (n : ℝ) * x ^ 2 / 2 + (n : ℝ) * x / 2 * (4 * x ^ 2 + 6 * x + 7) +
        3 * a * x ^ 3 * (n : ℝ) ^ 2 / (1 + x) +
        3 * a * (n : ℝ) * x ^ 2 / (1 + x) * ((3 + x) + a * x / (1 + x)) +
        a * x / (1 + x) * (7 / 2 + 9 / 2 * (a * x / (1 + x)) + a ^ 2 * x ^ 2 / (1 + x) ^ 2) +
        1 / 4) / ((n : ℝ) + 1) ^ 3 := by
  rw [baskakovKantorovich1D_def]; simp_rw [kantorovichCellAvg1D_cube]
  have heq : (fun k : ℕ ↦ baskakovWeight1D a n k x *
        (((k : ℝ) ^ 3 + 3 / 2 * (k : ℝ) ^ 2 + (k : ℝ) + 1 / 4) / ((n : ℝ) + 1) ^ 3)) =
      fun k : ℕ ↦ (((n : ℝ) + 1) ^ 3)⁻¹ *
        (((baskakovWeight1D a n k x * (k : ℝ) ^ 3 +
            (3 / 2) * (baskakovWeight1D a n k x * (k : ℝ) ^ 2)) +
          baskakovWeight1D a n k x * (k : ℝ)) +
          (1 / 4) * baskakovWeight1D a n k x) := by ext k; ring
  have hs3 := summable_baskakovWeight1D_mul_cube a n hx
  have hs2 := summable_baskakovWeight1D_mul_sq a n hx
  have hs1 := summable_baskakovWeight1D_mul_id a n hx
  have hs0 := summable_baskakovWeight1D a n hx
  rw [heq, tsum_mul_left,
    ((hs3.add (hs2.mul_left (3 / 2))).add hs1).tsum_add (hs0.mul_left (1 / 4)),
    (hs3.add (hs2.mul_left (3 / 2))).tsum_add hs1,
    hs3.tsum_add (hs2.mul_left (3 / 2)), tsum_mul_left, tsum_mul_left,
    tsum_baskakovWeight1D_mul_cube a n hx, tsum_baskakovWeight1D_mul_sq a n hx,
    tsum_baskakovWeight1D_mul_id a n hx, tsum_baskakovWeight1D a n hx]
  have hx1 : (1 + x) ≠ 0 := by linarith
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Lemma 1(i), first identity (`\label{lm1}`, `main.tex` line 143): $u_{n,0}^a(x) = 1$. -/
theorem centralMoment1D_zero (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    centralMoment1D a n 0 x = 1 := by
  simpa [centralMoment1D_def] using baskakovKantorovich1D_one a n hx

/-- Lemma 1(i), second identity (`\label{lm1}`, `main.tex` lines 143--144):
$u_{n,1}^a(x) = \frac{1}{n+1}(-x + \frac{ax}{1+x} + \frac{1}{2})$. -/
theorem centralMoment1D_one (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    centralMoment1D a n 1 x = (-x + a * x / (1 + x) + 1 / 2) / ((n : ℝ) + 1) := by
  rw [centralMoment1D_def, baskakovKantorovich1D_def]
  have hcell : ∀ k : ℕ, kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 1) =
      ((k : ℝ) - ((n : ℝ) + 1) * x + 1 / 2) / ((n : ℝ) + 1) := fun k ↦ by
    have h := kantorovichCellAvg1D_sub_pow n k 1 x
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, mul_one, zero_add] at h
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [h]; push_cast; field_simp; ring
  simp_rw [hcell]
  have heq : (fun k : ℕ ↦
        baskakovWeight1D a n k x * (((k : ℝ) - ((n : ℝ) + 1) * x + 1 / 2) / ((n : ℝ) + 1))) =
      fun k : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
        (baskakovWeight1D a n k x * (k : ℝ) +
          (-((n : ℝ) + 1) * x + 1 / 2) * baskakovWeight1D a n k x) := by ext k; ring
  rw [heq, tsum_mul_left, (summable_baskakovWeight1D_mul_id a n hx).tsum_add
    ((summable_baskakovWeight1D a n hx).mul_left _), tsum_mul_left,
    tsum_baskakovWeight1D_mul_id a n hx, tsum_baskakovWeight1D a n hx]; ring

/-- Lemma 1(i), third identity (`\label{lm1}`, `main.tex` lines 144--145):
$u_{n,2}^a(x) = \frac{1}{(n+1)^2}\{(n+1)x^2 + (n-1)x + \frac{a^2x^2}{(1+x)^2}
+ 2ax(\frac{1-x}{1+x}) + \frac{1}{3}\}$. -/
theorem centralMoment1D_two (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    centralMoment1D a n 2 x =
      (((n : ℝ) + 1) * x ^ 2 + ((n : ℝ) - 1) * x + a ^ 2 * x ^ 2 / (1 + x) ^ 2 +
        2 * a * x * ((1 - x) / (1 + x)) + 1 / 3) / ((n : ℝ) + 1) ^ 2 := by
  rw [centralMoment1D_def, baskakovKantorovich1D_def]
  have hcell : ∀ k : ℕ, kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2) =
      (((k : ℝ) - ((n : ℝ) + 1) * x) ^ 2 + ((k : ℝ) - ((n : ℝ) + 1) * x) + 1 / 3) /
        ((n : ℝ) + 1) ^ 2 := fun k ↦ by
    have h := kantorovichCellAvg1D_sub_pow n k 2 x
    have hc21 : (Nat.choose 3 1 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 1 = 3)
    have hc22 : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.choose_zero_right, hc21, hc22, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
      mul_one, zero_add] at h
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [h]; field_simp; ring
  simp_rw [hcell]
  have heq : (fun k : ℕ ↦ baskakovWeight1D a n k x *
        ((((k : ℝ) - ((n : ℝ) + 1) * x) ^ 2 + ((k : ℝ) - ((n : ℝ) + 1) * x) + 1 / 3) /
          ((n : ℝ) + 1) ^ 2)) =
      fun k : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ *
        ((baskakovWeight1D a n k x * (k : ℝ) ^ 2 +
          (1 - 2 * ((n : ℝ) + 1) * x) * (baskakovWeight1D a n k x * (k : ℝ))) +
          ((((n : ℝ) + 1) * x) ^ 2 - ((n : ℝ) + 1) * x + 1 / 3) *
            baskakovWeight1D a n k x) := by ext k; ring
  have hs2 := summable_baskakovWeight1D_mul_sq a n hx
  have hs1 := summable_baskakovWeight1D_mul_id a n hx
  have hs0 := summable_baskakovWeight1D a n hx
  rw [heq, tsum_mul_left,
    (hs2.add (hs1.mul_left _)).tsum_add (hs0.mul_left _),
    hs2.tsum_add (hs1.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_baskakovWeight1D_mul_sq a n hx, tsum_baskakovWeight1D_mul_id a n hx,
    tsum_baskakovWeight1D a n hx]
  have hx1 : (1 + x) ≠ 0 := by linarith
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-! ### Lemma 2 (`\label{l3}`, `main.tex` lines 151--172): Bivariate Test Monomial Moments -/

lemma baskakovKantorovich2D_testMonomial (a : ℝ) (n₁ n₂ i j : ℕ) (x y : ℝ) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial i j) x y =
      baskakovKantorovich1D a n₁ (fun u ↦ u ^ i) x *
        baskakovKantorovich1D a n₂ (fun v ↦ v ^ j) y := by
  have heq : testMonomial i j = fun p : ℝ × ℝ ↦ p.1 ^ i * p.2 ^ j := by
    ext p; exact testMonomial_def i j p
  rw [heq]; exact baskakovKantorovich2D_mul_split a n₁ n₂ (fun u ↦ u ^ i) (fun v ↦ v ^ j) x y

/-- Lemma 2(i) (`\label{l3}`, `main.tex` line 156): $K_{n_1,n_2}^a(e_{0,0}; x, y) = 1$. -/
theorem baskakovKantorovich2D_testMonomial_0_0 (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial 0 0) x y = 1 := by
  rw [baskakovKantorovich2D_testMonomial]
  simp only [pow_zero, baskakovKantorovich1D_one a n₁ hx,
    baskakovKantorovich1D_one a n₂ hy, mul_one]

/-- Lemma 2(ii) (`\label{l3}`, `main.tex` lines 157--158):
$K_{n_1,n_2}^a(e_{1,0}; x, y) = \frac{1}{n_1+1}(n_1 x + \frac{ax}{1+x} + \frac{1}{2})$. -/
theorem baskakovKantorovich2D_testMonomial_1_0 (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial 1 0) x y =
      ((n₁ : ℝ) * x + a * x / (1 + x) + 1 / 2) / ((n₁ : ℝ) + 1) := by
  rw [baskakovKantorovich2D_testMonomial]
  simp only [pow_one, pow_zero, baskakovKantorovich1D_id a n₁ hx,
    baskakovKantorovich1D_one a n₂ hy, mul_one]

/-- Lemma 2(iii) (`\label{l3}`, `main.tex` lines 159--160):
$K_{n_1,n_2}^a(e_{0,1}; x, y) = \frac{1}{n_2+1}(n_2 y + \frac{ay}{1+y} + \frac{1}{2})$. -/
theorem baskakovKantorovich2D_testMonomial_0_1 (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial 0 1) x y =
      ((n₂ : ℝ) * y + a * y / (1 + y) + 1 / 2) / ((n₂ : ℝ) + 1) := by
  rw [baskakovKantorovich2D_testMonomial]
  simp only [pow_zero, pow_one, baskakovKantorovich1D_one a n₁ hx,
    baskakovKantorovich1D_id a n₂ hy, one_mul]

/-- Lemma 2(iv) (`\label{l3}`, `main.tex` lines 161--162):
$K_{n_1,n_2}^a(e_{2,0}; x, y) = \frac{1}{(n_1+1)^2}(n_1^2 x^2 + n_1 x^2 + 2n_1 x
+ \frac{2an_1 x^2}{1+x} + \frac{a^2 x^2}{(1+x)^2} + \frac{2ax}{1+x} + \frac{1}{3})$. -/
theorem baskakovKantorovich2D_testMonomial_2_0 (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial 2 0) x y =
      ((n₁ : ℝ) ^ 2 * x ^ 2 + (n₁ : ℝ) * x ^ 2 + 2 * (n₁ : ℝ) * x +
        2 * a * (n₁ : ℝ) * x ^ 2 / (1 + x) + a ^ 2 * x ^ 2 / (1 + x) ^ 2 +
        2 * a * x / (1 + x) + 1 / 3) / ((n₁ : ℝ) + 1) ^ 2 := by
  rw [baskakovKantorovich2D_testMonomial]
  simp only [pow_zero, baskakovKantorovich1D_sq a n₁ hx,
    baskakovKantorovich1D_one a n₂ hy, mul_one]

/-- Lemma 2(v) (`\label{l3}`, `main.tex` lines 163--164):
$K_{n_1,n_2}^a(e_{0,2}; x, y) = \frac{1}{(n_2+1)^2}(n_2^2 y^2 + n_2 y^2 + 2n_2 y
+ \frac{2an_2 y^2}{1+y} + \frac{a^2 y^2}{(1+y)^2} + \frac{2ay}{1+y} + \frac{1}{3})$. -/
theorem baskakovKantorovich2D_testMonomial_0_2 (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial 0 2) x y =
      ((n₂ : ℝ) ^ 2 * y ^ 2 + (n₂ : ℝ) * y ^ 2 + 2 * (n₂ : ℝ) * y +
        2 * a * (n₂ : ℝ) * y ^ 2 / (1 + y) + a ^ 2 * y ^ 2 / (1 + y) ^ 2 +
        2 * a * y / (1 + y) + 1 / 3) / ((n₂ : ℝ) + 1) ^ 2 := by
  rw [baskakovKantorovich2D_testMonomial]
  simp only [pow_zero, baskakovKantorovich1D_one a n₁ hx,
    baskakovKantorovich1D_sq a n₂ hy, one_mul]

/-- Lemma 2(vi), repaired formula (`\label{l3}`, `main.tex` lines 165--167;
see `README.md`, `## Formalization Notes` §1):
exact third-order monomial moment $K_{n_1,n_2}^a(e_{3,0}; x, y)$. -/
theorem baskakovKantorovich2D_testMonomial_3_0 (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial 3 0) x y =
      ((n₁ : ℝ) ^ 3 * x ^ 3 + 3 * (n₁ : ℝ) ^ 2 * x ^ 2 / 2 * (3 + 2 * x) +
        3 * (n₁ : ℝ) * x ^ 2 / 2 + (n₁ : ℝ) * x / 2 * (4 * x ^ 2 + 6 * x + 7) +
        3 * a * x ^ 3 * (n₁ : ℝ) ^ 2 / (1 + x) +
        3 * a * (n₁ : ℝ) * x ^ 2 / (1 + x) * ((3 + x) + a * x / (1 + x)) +
        a * x / (1 + x) * (7 / 2 + 9 / 2 * (a * x / (1 + x)) + a ^ 2 * x ^ 2 / (1 + x) ^ 2) +
        1 / 4) / ((n₁ : ℝ) + 1) ^ 3 := by
  rw [baskakovKantorovich2D_testMonomial]
  simp only [pow_zero, baskakovKantorovich1D_cube a n₁ hx,
    baskakovKantorovich1D_one a n₂ hy, mul_one]

/-- Lemma 2(vii), repaired formula (`\label{l3}`, `main.tex` lines 168--170;
see `README.md`, `## Formalization Notes` §1):
exact third-order monomial moment $K_{n_1,n_2}^a(e_{0,3}; x, y)$. -/
theorem baskakovKantorovich2D_testMonomial_0_3 (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (testMonomial 0 3) x y =
      ((n₂ : ℝ) ^ 3 * y ^ 3 + 3 * (n₂ : ℝ) ^ 2 * y ^ 2 / 2 * (3 + 2 * y) +
        3 * (n₂ : ℝ) * y ^ 2 / 2 + (n₂ : ℝ) * y / 2 * (4 * y ^ 2 + 6 * y + 7) +
        3 * a * y ^ 3 * (n₂ : ℝ) ^ 2 / (1 + y) +
        3 * a * (n₂ : ℝ) * y ^ 2 / (1 + y) * ((3 + y) + a * y / (1 + y)) +
        a * y / (1 + y) * (7 / 2 + 9 / 2 * (a * y / (1 + y)) + a ^ 2 * y ^ 2 / (1 + y) ^ 2) +
        1 / 4) / ((n₂ : ℝ) + 1) ^ 3 := by
  rw [baskakovKantorovich2D_testMonomial]
  simp only [pow_zero, baskakovKantorovich1D_one a n₁ hx,
    baskakovKantorovich1D_cube a n₂ hy, one_mul]

/-- Counterexample to the printed formula in Lemma 2(vi) (`main.tex` lines 165--167;
see `README.md`, `## Formalization Notes` §1) at $a = 0, n_1 = n_2 = 1, x = y = 1$:
the true moment is $75/32$, whereas the printed expression with $4x^2 + 6x + 5$
evaluates to $71/32 \neq 75/32$. -/
theorem counterexample_lemma2_vi_printed :
    baskakovKantorovich2D 0 1 1 (testMonomial 3 0) 1 1 = 75 / 32 ∧
      baskakovKantorovich2D 0 1 1 (testMonomial 3 0) 1 1 ≠
        (((1 : ℝ) ^ 3 * 1 ^ 3 + 3 * (1 : ℝ) ^ 2 * 1 ^ 2 / 2 * (3 + 2 * 1) +
          3 * (1 : ℝ) * 1 ^ 2 / 2 + (1 : ℝ) * 1 / 2 * (4 * 1 ^ 2 + 6 * 1 + 5) +
          3 * 0 * 1 ^ 3 * (1 : ℝ) ^ 2 / (1 + 1) +
          3 * 0 * (1 : ℝ) * 1 ^ 2 / (1 + 1) * ((3 + 1) + 0 * 1 / (1 + 1)) +
          0 * 1 / (1 + 1) *
            (7 / 2 + 7 / 2 * (0 * 1 / (1 + 1)) + 0 ^ 2 * 1 ^ 2 / (1 + 1) ^ 2) +
          1 / 4) / ((1 : ℝ) + 1) ^ 3) := by
  rw [baskakovKantorovich2D_testMonomial_3_0 0 1 1 (by norm_num) (by norm_num)]; norm_num

/-- Counterexample to the printed formula in Lemma 2(vii) (`main.tex` lines 168--170;
see `README.md`, `## Formalization Notes` §1) at $a = 0, n_1 = n_2 = 1, x = y = 1$:
the true moment is $75/32$, whereas the printed expression with $4y^2 + 6y + 5$
evaluates to $71/32 \neq 75/32$. -/
theorem counterexample_lemma2_vii_printed :
    baskakovKantorovich2D 0 1 1 (testMonomial 0 3) 1 1 = 75 / 32 ∧
      baskakovKantorovich2D 0 1 1 (testMonomial 0 3) 1 1 ≠
        (((1 : ℝ) ^ 3 * 1 ^ 3 + 3 * (1 : ℝ) ^ 2 * 1 ^ 2 / 2 * (3 + 2 * 1) +
          3 * (1 : ℝ) * 1 ^ 2 / 2 + (1 : ℝ) * 1 / 2 * (4 * 1 ^ 2 + 6 * 1 + 5) +
          3 * 0 * 1 ^ 3 * (1 : ℝ) ^ 2 / (1 + 1) +
          3 * 0 * (1 : ℝ) * 1 ^ 2 / (1 + 1) * ((3 + 1) + 0 * 1 / (1 + 1)) +
          0 * 1 / (1 + 1) *
            (7 / 2 + 7 / 2 * (0 * 1 / (1 + 1)) + 0 ^ 2 * 1 ^ 2 / (1 + 1) ^ 2) +
          1 / 4) / ((1 : ℝ) + 1) ^ 3) := by
  rw [baskakovKantorovich2D_testMonomial_0_3 0 1 1 (by norm_num) (by norm_num)]; norm_num

/-! ### Lemma 3 (`\label{l4}`, `main.tex` lines 174--184) and Remark 1 -/

/-- Lemma 3(i) (`\label{l4}`, `main.tex` line 177):
$K_{n_1,n_2}^a(u - x; x, y) = \frac{1}{n_1+1}(-x + \frac{ax}{1+x} + \frac{1}{2})$. -/
theorem baskakovKantorovich2D_sub_fst (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ p.1 - x) x y =
      (-x + a * x / (1 + x) + 1 / 2) / ((n₁ : ℝ) + 1) := by
  rw [baskakovKantorovich2D_fst a n₁ n₂ (fun u ↦ u - x) x hy]
  simpa [centralMoment1D_def] using centralMoment1D_one a n₁ hx

/-- Lemma 3(ii) (`\label{l4}`, `main.tex` line 178):
$K_{n_1,n_2}^a(v - y; x, y) = \frac{1}{n_2+1}(-y + \frac{ay}{1+y} + \frac{1}{2})$. -/
theorem baskakovKantorovich2D_sub_snd (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ p.2 - y) x y =
      (-y + a * y / (1 + y) + 1 / 2) / ((n₂ : ℝ) + 1) := by
  rw [baskakovKantorovich2D_snd a n₁ n₂ (fun v ↦ v - y) hx y]
  simpa [centralMoment1D_def] using centralMoment1D_one a n₂ hy

/-- Lemma 3(iii) (`\label{l4}`, `main.tex` lines 179--180):
$K_{n_1,n_2}^a((u - x)^2; x, y) = \frac{1}{(n_1+1)^2}\{(n_1+1)x^2 + (n_1-1)x
+ \frac{a^2 x^2}{(1+x)^2} + 2ax(\frac{1-x}{1+x}) + \frac{1}{3}\}$. -/
theorem baskakovKantorovich2D_sq_sub_fst (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ (p.1 - x) ^ 2) x y =
      (((n₁ : ℝ) + 1) * x ^ 2 + ((n₁ : ℝ) - 1) * x + a ^ 2 * x ^ 2 / (1 + x) ^ 2 +
        2 * a * x * ((1 - x) / (1 + x)) + 1 / 3) / ((n₁ : ℝ) + 1) ^ 2 := by
  rw [baskakovKantorovich2D_fst a n₁ n₂ (fun u ↦ (u - x) ^ 2) x hy]
  simpa [centralMoment1D_def] using centralMoment1D_two a n₁ hx

/-- Lemma 3(iv) (`\label{l4}`, `main.tex` lines 181--182):
$K_{n_1,n_2}^a((v - y)^2; x, y) = \frac{1}{(n_2+1)^2}\{(n_2+1)y^2 + (n_2-1)y
+ \frac{a^2 y^2}{(1+y)^2} + 2ay(\frac{1-y}{1+y}) + \frac{1}{3}\}$. -/
theorem baskakovKantorovich2D_sq_sub_snd (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ (p.2 - y) ^ 2) x y =
      (((n₂ : ℝ) + 1) * y ^ 2 + ((n₂ : ℝ) - 1) * y + a ^ 2 * y ^ 2 / (1 + y) ^ 2 +
        2 * a * y * ((1 - y) / (1 + y)) + 1 / 3) / ((n₂ : ℝ) + 1) ^ 2 := by
  rw [baskakovKantorovich2D_snd a n₁ n₂ (fun v ↦ (v - y) ^ 2) hx y]
  simpa [centralMoment1D_def] using centralMoment1D_two a n₂ hy

/-- Remark 1, univariate form (`\label{r1}`, `main.tex` lines 186--198):
$K_n^a((t - x)^2; x) \le \frac{\{\delta_n^a(x)\}^2}{n+1}$. -/
theorem baskakovKantorovich1D_sq_sub_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x ≤
      deltaSqBaskakov a n x / ((n : ℝ) + 1) := by
  rw [← centralMoment1D_def, centralMoment1D_two a n hx, deltaSqBaskakov_eq n hx, ← sub_nonneg]
  have hx1 : (1 + x) ≠ 0 := by linarith
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hid : (x * (1 + x) + (1 + a) ^ 2 / ((n : ℝ) + 1)) / ((n : ℝ) + 1) -
      (((n : ℝ) + 1) * x ^ 2 + ((n : ℝ) - 1) * x + a ^ 2 * x ^ 2 / (1 + x) ^ 2 +
        2 * a * x * ((1 - x) / (1 + x)) + 1 / 3) / ((n : ℝ) + 1) ^ 2 =
      ((2 * x + 2 / 3) * (1 + x) ^ 2 + a ^ 2 * (1 + 2 * x) +
        2 * a * (1 + x) * (1 + x ^ 2)) / ((1 + x) ^ 2 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
  rw [hid]; positivity

/-- Remark 1 (`\label{r1}`, `main.tex` lines 186--198):
$K_{n_1,n_2}^a((u - x)^2; x, y) \le \frac{\{\delta_{n_1}^a(x)\}^2}{n_1+1}$. -/
theorem baskakovKantorovich2D_sq_sub_fst_le {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ (p.1 - x) ^ 2) x y ≤
      deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1) := by
  rw [baskakovKantorovich2D_fst a n₁ n₂ (fun u ↦ (u - x) ^ 2) x hy]
  exact baskakovKantorovich1D_sq_sub_le ha n₁ hx

theorem baskakovKantorovich2D_sq_sub_snd_le {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ (p.2 - y) ^ 2) x y ≤
      deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1) := by
  rw [baskakovKantorovich2D_snd a n₁ n₂ (fun v ↦ (v - y) ^ 2) hx y]
  exact baskakovKantorovich1D_sq_sub_le ha n₂ hy


end Papers.arxiv_1505_06071

end
