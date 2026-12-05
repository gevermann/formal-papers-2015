module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael Raymond
   Ekodeck, "PDF Steganography based on Chinese Remainder Theorem", arXiv:1506.01256,
   https://arxiv.org/abs/1506.01256. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.Factorial

/-!
# Unconditional Explicit Chebyshev Bounds on `[2x, 3x]`

Unconditional proof under standard Lean axioms of the key prime-window estimate from
**Section 6.2.3 (`main.tex:516-519`)** of `arXiv:1506.01256`:

$$\forall x \in \mathbb{R}, \quad e^5 \le x \implies
  \frac{2}{10} x \le \vartheta(3x) - \vartheta(2x) \le \frac{17}{10} x.$$

Whereas the source paper cites the analytic estimates of Rosser and Schoenfeld (1962) to obtain
this bound, we establish it completely unconditionally via Chebyshev's elementary factorial
identities for $T(x) = \log \lfloor x \rfloor! = \sum_{d \ge 1} \lfloor x / d \rfloor \Lambda(d)$
together with TauCeti's two-sided Stirling bounds (`Real.log_floor_factorial_le`,
`Real.le_log_floor_factorial`) and `CslibFrontier`'s elementary bound `Nat.lcmUpto_lt_four_pow`:

1. **Upper bound (`theta_three_sub_two_le`)**: the 5-term non-negative combination
   $W(x) = T(3x) - T(2x) - T(3x/2) + T(2x/3) - T(x/6)$ has asymptotic slope
   $\log 3 + \frac{1}{3} \log 2 \approx 1.3297$ and directly implies
   $\vartheta(3x) - \vartheta(2x) \le \frac{17}{10} x$ for all $x \ge e^5$.
2. **Lower bound (`theta_three_sub_two_ge`)**: Chebyshev's 30-identity
   $U(y) = T(y) - T(y/2) - T(y/3) - T(y/5) + T(y/30)$ yields $\psi(y) \le 1.18 y + 37$ for all
   $y \ge 0$ (by strong induction on $\lfloor y \rfloor_+$) and $\psi(3x) \ge U(3x)$, establishing
   $\frac{2}{10} x \le \vartheta(3x) - \vartheta(2x)$ for all $x \ge 800$; eight explicit
   prime-count intervals cover $[148, 800] \supset [e^5, 800]$.

## Main results

* `Papers.arxiv_1506_01256.theta_three_sub_two_le`: unconditional upper bound `≤ 17/10 * x`.
* `Papers.arxiv_1506_01256.theta_three_sub_two_ge`: unconditional lower bound `≥ 2/10 * x`.
* `Papers.arxiv_1506_01256.theta_three_sub_two_bounds`: combined two-sided bound (`main.tex:518`).
-/

public section

namespace Papers.arxiv_1506_01256

open Finset Real
open ArithmeticFunction hiding log

/-! ### Factorial sum `T(x) = log ⌊x⌋₊!` and Chebyshev–Legendre identity -/

/-- Auxiliary log-factorial function `T(x) = Real.log (⌊x⌋₊ ! : ℝ)`. -/
private noncomputable def chebT (x : ℝ) : ℝ :=
  Real.log ((⌊x⌋₊.factorial : ℕ) : ℝ)

private theorem exp_five_gt_148 : (148 : ℝ) < Real.exp 5 := by
  have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2.71828 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private theorem card_filter_dvd_Icc (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card = N / d := by
  have hbij :
      (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) = (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hn1
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hnN)
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hd) (by omega))
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hkN
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hd hab)]
  simp

private theorem log_factorial_eq_sum_vonMangoldt (N : ℕ) :
    Real.log ((N.factorial : ℕ) : ℝ) = ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [← Real.sum_log_eq_log_factorial, hIoc]
  have hstep1 :
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, Λ d := by
    apply Finset.sum_congr rfl
    intro n _
    exact (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [hstep1]
  have hstep2 :
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, Λ d =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then Λ d else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdn, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, le_trans (Nat.le_of_dvd hn_pos hdn) hn_le⟩, hdn⟩
    · rintro ⟨_, hdn⟩
      exact ⟨hdn, Nat.ne_of_gt hn_pos⟩
  rw [hstep2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_dvd_Icc N d hd_pos]

private theorem nat_floor_div_nat {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  cases d with
  | zero => simp
  | succ d =>
    have hd : 0 < d + 1 := Nat.succ_pos d
    have hdR : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
    rw [Nat.floor_eq_iff (div_nonneg hx hdR.le), le_div_iff₀ hdR, div_lt_iff₀ hdR]
    constructor
    · have h1 : (⌊x⌋₊ / (d + 1)) * (d + 1) ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ (d + 1)
      have h1R : (((⌊x⌋₊ / (d + 1)) * (d + 1) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_mul] at h1R
      exact le_trans h1R (Nat.floor_le hx)
    · have h2 : ⌊x⌋₊ < (⌊x⌋₊ / (d + 1) + 1) * (d + 1) := by
        have := Nat.lt_div_mul_add (a := ⌊x⌋₊) hd
        linarith
      have h2R : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (((⌊x⌋₊ / (d + 1) + 1) * (d + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h2
      have h2R' : (⌊x⌋₊ : ℝ) + 1 ≤ ((⌊x⌋₊ / (d + 1) : ℕ) + 1 : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_mul] using h2R
      exact lt_of_lt_of_le (Nat.lt_floor_add_one x) h2R'

private theorem chebT_eq_sum {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebT x = ∑ d ∈ Finset.Icc 1 M, ((⌊x / (d : ℝ)⌋₊ : ℕ) : ℝ) * Λ d := by
  rw [chebT, log_factorial_eq_sum_vonMangoldt ⌊x⌋₊]
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hM
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro d _
    rw [← nat_floor_div_nat hx d]
  · intro d hd hnot
    have hgt : ⌊x⌋₊ < d := by
      simp only [Finset.mem_Icc] at hd hnot
      omega
    have hzero : ⌊x / (d : ℝ)⌋₊ = 0 := by
      rw [nat_floor_div_nat hx d]
      exact Nat.div_eq_of_lt hgt
    simp [hzero]

private theorem theta_sub_le_psi_sub {a b : ℝ} (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤ Chebyshev.psi b - Chebyshev.psi a := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  rw [Chebyshev.theta, Chebyshev.theta, Chebyshev.psi, Chebyshev.psi]
  have hsub1 : (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfl)
  have hsub2 : Finset.Ioc 0 ⌊a⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ := Finset.Ioc_subset_Ioc_right hfl
  rw [← Finset.sum_sdiff_eq_sub hsub1, ← Finset.sum_sdiff_eq_sub hsub2]
  have hsdiff :
      ((Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime) \ ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime) ⊆
        Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊ := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, fun ha ↦ hp.2 ⟨ha, hp.1.2⟩⟩
  calc
    ∑ p ∈ ((Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime) \ ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime),
        Real.log (p : ℝ)
        = ∑ p ∈ ((Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime) \ ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime),
            Λ p := by
          apply Finset.sum_congr rfl
          intro p hp
          have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          exact (ArithmeticFunction.vonMangoldt_apply_prime hp_prime).symm
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊, Λ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff
            (fun n _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

private theorem psi_sub_eq_sum_Ioc {a b : ℝ} (hab : a ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a = ∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Λ d := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  rw [Chebyshev.psi, Chebyshev.psi, ← Finset.sum_sdiff_eq_sub (Finset.Ioc_subset_Ioc_right hfl)]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext d
  simp only [Finset.mem_sdiff, Finset.mem_Ioc]
  omega

private theorem log_three_sub_bound : (1.0986 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0987 :=
  ⟨lt_trans (by norm_num) Real.log_three_gt_d9, lt_trans Real.log_three_lt_d9 (by norm_num)⟩

private theorem log_two_sub_bound : (0.6931 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6932 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩

private theorem log_five_sub_bound : (1.6094 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.6095 :=
  ⟨lt_trans (by norm_num) Real.log_five_gt_d9, lt_trans Real.log_five_lt_d9 (by norm_num)⟩

private theorem log_pi_gt_one : (1.09 : ℝ) < Real.log Real.pi := by
  have h3pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt : Real.log 3 < Real.log Real.pi := Real.log_lt_log (by norm_num) h3pi
  linarith [log_three_sub_bound.1]

/-! ### Part 1: 5-term unconditional upper bound `θ(3x) - θ(2x) ≤ (17 / 10) * x` for `x ≥ e^5` -/

private def weightW (n : ℕ) : ℤ :=
  (n / 2 : ℕ) - (n / 3 : ℕ) - (n / 4 : ℕ) + (n / 9 : ℕ) - (n / 36 : ℕ)

private theorem weightW_add_36 (n : ℕ) : weightW (n + 36) = weightW n := by
  simp only [weightW]; omega

private theorem weightW_mod_36 (n : ℕ) : weightW n = weightW (n % 36) := by
  have hrec : ∀ k r, weightW (36 * k + r) = weightW r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 36 * (k + 1) + r = (36 * k + r) + 36 by ring, weightW_add_36, ih]
  conv_lhs => rw [← Nat.div_add_mod n 36]
  exact hrec (n / 36) (n % 36)

private theorem weightW_nonneg (n : ℕ) : 0 ≤ weightW n := by
  rw [weightW_mod_36]
  have hlt : n % 36 < 36 := Nat.mod_lt n (by decide)
  have hall : ∀ m : Fin 36, 0 ≤ weightW m.val := by decide
  exact hall ⟨n % 36, hlt⟩

private theorem weightW_two : weightW 2 = 1 := by decide

private theorem psi_three_sub_two_le_chebW {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi (3 * x) - Chebyshev.psi (2 * x) ≤
      chebT (3 * x) - chebT (2 * x) - chebT (3 * x / 2) + chebT (2 * x / 3) - chebT (x / 6) := by
  set M := ⌊3 * x⌋₊
  have hM1 : ⌊3 * x⌋₊ ≤ M := le_refl _
  have hM2 : ⌊2 * x⌋₊ ≤ M := Nat.floor_mono (by linarith)
  have hM3 : ⌊3 * x / 2⌋₊ ≤ M := Nat.floor_mono (by linarith)
  have hM4 : ⌊2 * x / 3⌋₊ ≤ M := Nat.floor_mono (by linarith)
  have hM5 : ⌊x / 6⌋₊ ≤ M := Nat.floor_mono (by linarith)
  rw [chebT_eq_sum (by linarith) hM1, chebT_eq_sum (by linarith) hM2,
    chebT_eq_sum (by linarith) hM3, chebT_eq_sum (by linarith) hM4,
    chebT_eq_sum (by linarith) hM5]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  have hcoeff :
      ∀ d ∈ Finset.Icc 1 M,
        (((⌊3 * x / d⌋₊ : ℕ) : ℝ) * Λ d - ((⌊2 * x / d⌋₊ : ℕ) : ℝ) * Λ d -
            ((⌊3 * x / 2 / d⌋₊ : ℕ) : ℝ) * Λ d + ((⌊2 * x / 3 / d⌋₊ : ℕ) : ℝ) * Λ d -
            ((⌊x / 6 / d⌋₊ : ℕ) : ℝ) * Λ d) =
          ((weightW ⌊6 * x / d⌋₊ : ℤ) : ℝ) * Λ d := by
    intro d _
    have h6nonneg : 0 ≤ 6 * x / (d : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg d)
    have hd2 : ⌊3 * x / (d : ℝ)⌋₊ = ⌊6 * x / (d : ℝ)⌋₊ / 2 := by
      rw [show 3 * x / (d : ℝ) = (6 * x / (d : ℝ)) / (2 : ℕ) by push_cast; ring,
        nat_floor_div_nat h6nonneg 2]
    have hd3 : ⌊2 * x / (d : ℝ)⌋₊ = ⌊6 * x / (d : ℝ)⌋₊ / 3 := by
      rw [show 2 * x / (d : ℝ) = (6 * x / (d : ℝ)) / (3 : ℕ) by push_cast; ring,
        nat_floor_div_nat h6nonneg 3]
    have hd4 : ⌊3 * x / 2 / (d : ℝ)⌋₊ = ⌊6 * x / (d : ℝ)⌋₊ / 4 := by
      rw [show 3 * x / 2 / (d : ℝ) = (6 * x / (d : ℝ)) / (4 : ℕ) by push_cast; ring,
        nat_floor_div_nat h6nonneg 4]
    have hd9 : ⌊2 * x / 3 / (d : ℝ)⌋₊ = ⌊6 * x / (d : ℝ)⌋₊ / 9 := by
      rw [show 2 * x / 3 / (d : ℝ) = (6 * x / (d : ℝ)) / (9 : ℕ) by push_cast; ring,
        nat_floor_div_nat h6nonneg 9]
    have hd36 : ⌊x / 6 / (d : ℝ)⌋₊ = ⌊6 * x / (d : ℝ)⌋₊ / 36 := by
      rw [show x / 6 / (d : ℝ) = (6 * x / (d : ℝ)) / (36 : ℕ) by push_cast; ring,
        nat_floor_div_nat h6nonneg 36]
    rw [hd2, hd3, hd4, hd9, hd36, weightW]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    ring
  rw [Finset.sum_congr rfl hcoeff, psi_sub_eq_sum_Ioc (by linarith)]
  have hsub : Finset.Ioc ⌊2 * x⌋₊ M ⊆ Finset.Icc 1 M := by
    intro d hd
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢
    exact ⟨by omega, hd.2⟩
  calc
    ∑ d ∈ Finset.Ioc ⌊2 * x⌋₊ M, Λ d
        = ∑ d ∈ Finset.Ioc ⌊2 * x⌋₊ M, ((weightW ⌊6 * x / d⌋₊ : ℤ) : ℝ) * Λ d := by
          apply Finset.sum_congr rfl
          intro d hd
          simp only [Finset.mem_Ioc] at hd
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
          have h2x_lt : 2 * x < (d : ℝ) := (Nat.floor_lt (by linarith)).mp hd.1
          have hd_le : (d : ℝ) ≤ 3 * x := (Nat.le_floor_iff (by linarith)).mp hd.2
          have hfl6 : ⌊6 * x / (d : ℝ)⌋₊ = 2 := by
            rw [Nat.floor_eq_iff (div_nonneg (by linarith) hd_pos.le)]
            constructor
            · rw [le_div_iff₀ hd_pos]; norm_num; linarith
            · rw [div_lt_iff₀ hd_pos]; norm_num; linarith
          rw [hfl6, weightW_two]
          simp
    _ ≤ ∑ d ∈ Finset.Icc 1 M, ((weightW ⌊6 * x / d⌋₊ : ℤ) : ℝ) * Λ d := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          have hw : (0 : ℝ) ≤ (weightW ⌊6 * x / d⌋₊ : ℤ) := by
            exact_mod_cast weightW_nonneg _
          exact mul_nonneg hw ArithmeticFunction.vonMangoldt_nonneg

/-- Unconditional upper bound (`main.tex:518`): for all `x ≥ e^5`,
`Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) ≤ (17 / 10) * x`. -/
theorem theta_three_sub_two_le {x : ℝ} (hx : Real.exp 5 ≤ x) :
    Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) ≤ (17 / 10 : ℝ) * x := by
  have hx148 : (148 : ℝ) < x := lt_of_lt_of_le exp_five_gt_148 hx
  have hx0 : 0 < x := by linarith
  have hstep1 :
      Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) ≤
        chebT (3 * x) - chebT (2 * x) - chebT (3 * x / 2) + chebT (2 * x / 3) - chebT (x / 6) :=
    le_trans (theta_sub_le_psi_sub (by linarith)) (psi_three_sub_two_le_chebW hx0.le)
  have h1 : chebT (3 * x) ≤ (3 * x) * Real.log (3 * x) - 3 * x + Real.log (3 * x) / 2 + 1 :=
    Real.log_floor_factorial_le (by linarith)
  have h2 : (2 * x) * Real.log (2 * x) - 2 * x - Real.log (2 * x) / 2 + Real.log Real.pi / 2 ≤
      chebT (2 * x) := Real.le_log_floor_factorial (by linarith)
  have h3 : (3 * x / 2) * Real.log (3 * x / 2) - 3 * x / 2 - Real.log (3 * x / 2) / 2 +
      Real.log Real.pi / 2 ≤ chebT (3 * x / 2) := Real.le_log_floor_factorial (by linarith)
  have h4 : chebT (2 * x / 3) ≤
      (2 * x / 3) * Real.log (2 * x / 3) - 2 * x / 3 + Real.log (2 * x / 3) / 2 + 1 :=
    Real.log_floor_factorial_le (by linarith)
  have h5 : (x / 6) * Real.log (x / 6) - x / 6 - Real.log (x / 6) / 2 + Real.log Real.pi / 2 ≤
      chebT (x / 6) := Real.le_log_floor_factorial (by linarith)
  have hl3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
    Real.log_mul (by norm_num) hx0.ne'
  have hl2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx0.ne'
  have hl32x : Real.log (3 * x / 2) = Real.log 3 + Real.log x - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), hl3x]
  have hl23x : Real.log (2 * x / 3) = Real.log 2 + Real.log x - Real.log 3 := by
    rw [Real.log_div (by positivity) (by norm_num), hl2x]
  have hlx6 : Real.log (x / 6) = Real.log x - Real.log 2 - Real.log 3 := by
    rw [Real.log_div hx0.ne' (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hl3x] at h1
  rw [hl2x] at h2
  rw [hl32x] at h3
  rw [hl23x] at h4
  rw [hlx6] at h5
  -- Bound `Real.log x` linearly via `log (x / e^5) ≤ x / e^5 - 1`.
  have hlogx_le : Real.log x ≤ 4 + x / 148 := by
    have hdiv_pos : 0 < x / Real.exp 5 := div_pos hx0 (Real.exp_pos 5)
    have hsub : Real.log (x / Real.exp 5) ≤ x / Real.exp 5 - 1 :=
      Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hx0.ne' (Real.exp_pos 5).ne', Real.log_exp] at hsub
    have hfrac : x / Real.exp 5 ≤ x / 148 :=
      div_le_div_of_nonneg_left hx0.le (by norm_num) exp_five_gt_148.le
    linarith
  have hpi := log_pi_gt_one
  have hl2 := log_two_sub_bound
  have hl3 := log_three_sub_bound
  have hcomb :
      chebT (3 * x) - chebT (2 * x) - chebT (3 * x / 2) + chebT (2 * x / 3) - chebT (x / 6) ≤
        (Real.log 3 + Real.log 2 / 3) * x + (5 / 2 : ℝ) * Real.log x + 2 -
          (3 / 2 : ℝ) * Real.log Real.pi := by
    have hsum :
        (3 * x * (Real.log 3 + Real.log x) - 3 * x + (Real.log 3 + Real.log x) / 2 + 1) -
          (2 * x * (Real.log 2 + Real.log x) - 2 * x - (Real.log 2 + Real.log x) / 2 +
            Real.log Real.pi / 2) -
          (3 * x / 2 * (Real.log 3 + Real.log x - Real.log 2) - 3 * x / 2 -
            (Real.log 3 + Real.log x - Real.log 2) / 2 + Real.log Real.pi / 2) +
          (2 * x / 3 * (Real.log 2 + Real.log x - Real.log 3) - 2 * x / 3 +
            (Real.log 2 + Real.log x - Real.log 3) / 2 + 1) -
          (x / 6 * (Real.log x - Real.log 2 - Real.log 3) - x / 6 -
            (Real.log x - Real.log 2 - Real.log 3) / 2 + Real.log Real.pi / 2) =
        (Real.log 3 + Real.log 2 / 3) * x + (5 / 2 : ℝ) * Real.log x + 2 -
          (3 / 2 : ℝ) * Real.log Real.pi := by ring
    linarith
  nlinarith

/-! ### Part 2: Chebyshev 30-identity and lower bound `(2 / 10) * x ≤ θ(3x) - θ(2x)` -/

private def weight30 (n : ℕ) : ℤ :=
  (n : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) - (n / 5 : ℕ) + (n / 30 : ℕ)

private theorem weight30_add_30 (n : ℕ) : weight30 (n + 30) = weight30 n := by
  simp only [weight30]; omega

private theorem weight30_mod_30 (n : ℕ) : weight30 n = weight30 (n % 30) := by
  have hrec : ∀ k r, weight30 (30 * k + r) = weight30 r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 30 * (k + 1) + r = (30 * k + r) + 30 by ring, weight30_add_30, ih]
  conv_lhs => rw [← Nat.div_add_mod n 30]
  exact hrec (n / 30) (n % 30)

private theorem weight30_bounds (n : ℕ) : 0 ≤ weight30 n ∧ weight30 n ≤ 1 := by
  rw [weight30_mod_30]
  have hlt : n % 30 < 30 := Nat.mod_lt n (by decide)
  have hall : ∀ m : Fin 30, 0 ≤ weight30 m.val ∧ weight30 m.val ≤ 1 := by decide
  exact hall ⟨n % 30, hlt⟩

private theorem weight30_eq_one_of_le_five {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    weight30 n = 1 := by
  interval_cases n <;> decide

private noncomputable def chebU (y : ℝ) : ℝ :=
  chebT y - chebT (y / 2) - chebT (y / 3) - chebT (y / 5) + chebT (y / 30)

private theorem chebU_eq_sum {y : ℝ} (hy : 0 ≤ y) :
    chebU y = ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((weight30 ⌊y / (d : ℝ)⌋₊ : ℤ) : ℝ) * Λ d := by
  set M := ⌊y⌋₊
  have hM2 : ⌊y / 2⌋₊ ≤ M := Nat.floor_mono (by linarith)
  have hM3 : ⌊y / 3⌋₊ ≤ M := Nat.floor_mono (by linarith)
  have hM5 : ⌊y / 5⌋₊ ≤ M := Nat.floor_mono (by linarith)
  have hM30 : ⌊y / 30⌋₊ ≤ M := Nat.floor_mono (by linarith)
  rw [chebU, chebT_eq_sum hy (le_refl M), chebT_eq_sum (by linarith) hM2,
    chebT_eq_sum (by linarith) hM3, chebT_eq_sum (by linarith) hM5,
    chebT_eq_sum (by linarith) hM30]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have hyd : 0 ≤ y / (d : ℝ) := div_nonneg hy (Nat.cast_nonneg d)
  have hd2 : ⌊y / 2 / (d : ℝ)⌋₊ = ⌊y / (d : ℝ)⌋₊ / 2 := by
    rw [show y / 2 / (d : ℝ) = (y / (d : ℝ)) / (2 : ℕ) by push_cast; ring,
      nat_floor_div_nat hyd 2]
  have hd3 : ⌊y / 3 / (d : ℝ)⌋₊ = ⌊y / (d : ℝ)⌋₊ / 3 := by
    rw [show y / 3 / (d : ℝ) = (y / (d : ℝ)) / (3 : ℕ) by push_cast; ring,
      nat_floor_div_nat hyd 3]
  have hd5 : ⌊y / 5 / (d : ℝ)⌋₊ = ⌊y / (d : ℝ)⌋₊ / 5 := by
    rw [show y / 5 / (d : ℝ) = (y / (d : ℝ)) / (5 : ℕ) by push_cast; ring,
      nat_floor_div_nat hyd 5]
  have hd30 : ⌊y / 30 / (d : ℝ)⌋₊ = ⌊y / (d : ℝ)⌋₊ / 30 := by
    rw [show y / 30 / (d : ℝ) = (y / (d : ℝ)) / (30 : ℕ) by push_cast; ring,
      nat_floor_div_nat hyd 30]
  rw [hd2, hd3, hd5, hd30, weight30]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
  ring

private theorem chebU_le_psi {y : ℝ} (hy : 0 ≤ y) : chebU y ≤ Chebyshev.psi y := by
  rw [chebU_eq_sum hy, Chebyshev.psi]
  have hIoc : Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIoc]
  apply Finset.sum_le_sum
  intro d _
  have hw : ((weight30 ⌊y / (d : ℝ)⌋₊ : ℤ) : ℝ) ≤ 1 := by
    exact_mod_cast (weight30_bounds _).2
  nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := d)]

private theorem psi_sub_div_six_le_chebU {y : ℝ} (hy : 0 ≤ y) :
    Chebyshev.psi y - Chebyshev.psi (y / 6) ≤ chebU y := by
  rw [chebU_eq_sum hy, psi_sub_eq_sum_Ioc (by linarith)]
  have hsub : Finset.Ioc ⌊y / 6⌋₊ ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ := by
    intro d hd
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢
    exact ⟨by omega, hd.2⟩
  calc
    ∑ d ∈ Finset.Ioc ⌊y / 6⌋₊ ⌊y⌋₊, Λ d
        = ∑ d ∈ Finset.Ioc ⌊y / 6⌋₊ ⌊y⌋₊, ((weight30 ⌊y / (d : ℝ)⌋₊ : ℤ) : ℝ) * Λ d := by
          apply Finset.sum_congr rfl
          intro d hd
          simp only [Finset.mem_Ioc] at hd
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
          have h1 : 1 ≤ ⌊y / (d : ℝ)⌋₊ := by
            rw [Nat.one_le_floor_iff, le_div_iff₀ hd_pos, one_mul]
            exact (Nat.le_floor_iff hy).mp hd.2
          have h5 : ⌊y / (d : ℝ)⌋₊ ≤ 5 := by
            have hy6_lt : y / 6 < (d : ℝ) := (Nat.floor_lt (by linarith)).mp hd.1
            have hlt6 : ⌊y / (d : ℝ)⌋₊ < 6 := by
              rw [Nat.floor_lt (div_nonneg hy hd_pos.le), div_lt_iff₀ hd_pos]
              norm_num
              linarith
            omega
          rw [weight30_eq_one_of_le_five h1 h5]
          simp
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((weight30 ⌊y / (d : ℝ)⌋₊ : ℤ) : ℝ) * Λ d := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          have hw : (0 : ℝ) ≤ (weight30 ⌊y / (d : ℝ)⌋₊ : ℤ) := by
            exact_mod_cast (weight30_bounds _).1
          exact mul_nonneg hw ArithmeticFunction.vonMangoldt_nonneg

private noncomputable def chebA30 : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

private theorem chebA30_bounds : (0.9212 : ℝ) < chebA30 ∧ chebA30 < 0.9214 := by
  have hl2 := log_two_sub_bound
  have hl3 := log_three_sub_bound
  have hl5 := log_five_sub_bound
  rw [chebA30]
  constructor <;> linarith

private theorem chebU_bounds {y : ℝ} (hy : 30 ≤ y) :
    chebA30 * y - (5 / 2 : ℝ) * Real.log y ≤ chebU y ∧
      chebU y ≤ chebA30 * y + (5 / 2 : ℝ) * Real.log y - 3 := by
  have hy0 : 0 < y := by linarith
  have hu1 : chebT y ≤ y * Real.log y - y + Real.log y / 2 + 1 :=
    Real.log_floor_factorial_le (by linarith)
  have hl1 : y * Real.log y - y - Real.log y / 2 + Real.log Real.pi / 2 ≤ chebT y :=
    Real.le_log_floor_factorial (by linarith)
  have hu2 : chebT (y / 2) ≤ (y / 2) * Real.log (y / 2) - y / 2 + Real.log (y / 2) / 2 + 1 :=
    Real.log_floor_factorial_le (by linarith)
  have hl2 : (y / 2) * Real.log (y / 2) - y / 2 - Real.log (y / 2) / 2 + Real.log Real.pi / 2 ≤
      chebT (y / 2) := Real.le_log_floor_factorial (by linarith)
  have hu3 : chebT (y / 3) ≤ (y / 3) * Real.log (y / 3) - y / 3 + Real.log (y / 3) / 2 + 1 :=
    Real.log_floor_factorial_le (by linarith)
  have hl3 : (y / 3) * Real.log (y / 3) - y / 3 - Real.log (y / 3) / 2 + Real.log Real.pi / 2 ≤
      chebT (y / 3) := Real.le_log_floor_factorial (by linarith)
  have hu5 : chebT (y / 5) ≤ (y / 5) * Real.log (y / 5) - y / 5 + Real.log (y / 5) / 2 + 1 :=
    Real.log_floor_factorial_le (by linarith)
  have hl5 : (y / 5) * Real.log (y / 5) - y / 5 - Real.log (y / 5) / 2 + Real.log Real.pi / 2 ≤
      chebT (y / 5) := Real.le_log_floor_factorial (by linarith)
  have hu30 : chebT (y / 30) ≤
      (y / 30) * Real.log (y / 30) - y / 30 + Real.log (y / 30) / 2 + 1 :=
    Real.log_floor_factorial_le (by linarith)
  have hl30 : (y / 30) * Real.log (y / 30) - y / 30 - Real.log (y / 30) / 2 +
      Real.log Real.pi / 2 ≤ chebT (y / 30) := Real.le_log_floor_factorial (by linarith)
  have hlog2 : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div hy0.ne' (by norm_num)
  have hlog3 : Real.log (y / 3) = Real.log y - Real.log 3 := Real.log_div hy0.ne' (by norm_num)
  have hlog5 : Real.log (y / 5) = Real.log y - Real.log 5 := Real.log_div hy0.ne' (by norm_num)
  have hlog30 : Real.log (y / 30) = Real.log y - Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div hy0.ne' (by norm_num), show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog2] at hu2 hl2
  rw [hlog3] at hu3 hl3
  rw [hlog5] at hu5 hl5
  rw [hlog30] at hu30 hl30
  have hpi := log_pi_gt_one
  have hb2 := log_two_sub_bound
  have hb3 := log_three_sub_bound
  have hb5 := log_five_sub_bound
  rw [chebU, chebA30]
  have hlo_id :
      (y * Real.log y - y - Real.log y / 2 + Real.log Real.pi / 2) -
        (y / 2 * (Real.log y - Real.log 2) - y / 2 + (Real.log y - Real.log 2) / 2 + 1) -
        (y / 3 * (Real.log y - Real.log 3) - y / 3 + (Real.log y - Real.log 3) / 2 + 1) -
        (y / 5 * (Real.log y - Real.log 5) - y / 5 + (Real.log y - Real.log 5) / 2 + 1) +
        (y / 30 * (Real.log y - Real.log 2 - Real.log 3 - Real.log 5) - y / 30 -
          (Real.log y - Real.log 2 - Real.log 3 - Real.log 5) / 2 + Real.log Real.pi / 2) =
      ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) * y -
        (5 / 2 : ℝ) * Real.log y +
        (Real.log 2 + Real.log 3 + Real.log 5 + Real.log Real.pi - 3) := by
    ring
  have hhi_id :
      (y * Real.log y - y + Real.log y / 2 + 1) -
        (y / 2 * (Real.log y - Real.log 2) - y / 2 - (Real.log y - Real.log 2) / 2 +
          Real.log Real.pi / 2) -
        (y / 3 * (Real.log y - Real.log 3) - y / 3 - (Real.log y - Real.log 3) / 2 +
          Real.log Real.pi / 2) -
        (y / 5 * (Real.log y - Real.log 5) - y / 5 - (Real.log y - Real.log 5) / 2 +
          Real.log Real.pi / 2) +
        (y / 30 * (Real.log y - Real.log 2 - Real.log 3 - Real.log 5) - y / 30 +
          (Real.log y - Real.log 2 - Real.log 3 - Real.log 5) / 2 + 1) =
      ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) * y +
        (5 / 2 : ℝ) * Real.log y -
        (Real.log 2 + Real.log 3 + Real.log 5 + (3 / 2 : ℝ) * Real.log Real.pi - 2) := by
    ring
  constructor <;> linarith

private theorem psi_le_log4_mul {y : ℝ} (hy : 0 ≤ y) : Chebyshev.psi y ≤ Real.log 4 * y := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  cases hn : ⌊y⌋₊ with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.psi_zero]
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    exact mul_nonneg h4 hy
  | succ m =>
    have hpos : 1 ≤ m + 1 := Nat.succ_pos m
    rw [Chebyshev.psi_eq_log_lcmUpto]
    have hlt : (Nat.lcmUpto (m + 1) : ℝ) < (4 : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.lcmUpto_lt_four_pow (m + 1) hpos
    have hlog_le : Real.log (Nat.lcmUpto (m + 1) : ℝ) ≤ Real.log ((4 : ℝ) ^ (m + 1)) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos (m + 1))) hlt.le
    rw [Real.log_pow] at hlog_le
    have hfl_le : ((m + 1 : ℕ) : ℝ) ≤ y := by
      rw [← hn]; exact Nat.floor_le hy
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith

private theorem psi_le_linear (y : ℝ) (hy : 0 ≤ y) :
    Chebyshev.psi y ≤ (118 / 100 : ℝ) * y + 37 := by
  have hind : ∀ N : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ = N →
      Chebyshev.psi y ≤ (118 / 100 : ℝ) * y + 37 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro y hy hfl
      by_cases hy175 : y < 175
      · have h1 := psi_le_log4_mul hy
        have hlog4 : Real.log 4 < 1.3864 := by
          rw [Real.log_four_eq]; linarith [log_two_sub_bound.2]
        nlinarith
      · push Not at hy175
        have hfl_sub : ⌊y / 6⌋₊ < N := by
          rw [← hfl]
          have h1 : 175 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy).mpr hy175
          rw [show y / 6 = y / (6 : ℕ) by norm_num, nat_floor_div_nat hy 6]
          omega
        have hih := ih ⌊y / 6⌋₊ hfl_sub (y / 6) (by linarith) rfl
        have hstep := psi_sub_div_six_le_chebU hy
        have hU := (chebU_bounds (by linarith : 30 ≤ y)).2
        have hA := chebA30_bounds.2
        have hlog_y : Real.log y ≤ 4.2 + y / 175 := by
          have hsub : Real.log (y / 175) ≤ y / 175 - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
          rw [Real.log_div (by linarith) (by norm_num)] at hsub
          have hlog175 : Real.log 175 < 5.2 := by
            have h175 : (175 : ℝ) ≤ 2 ^ 2 * 3 ^ 2 * 5 := by norm_num
            have hlt : Real.log 175 ≤ Real.log ((2 : ℝ) ^ 2 * 3 ^ 2 * 5) :=
              Real.log_le_log (by norm_num) h175
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlt
            push_cast at hlt
            linarith [log_two_sub_bound.2, log_three_sub_bound.2, log_five_sub_bound.2]
          linarith
        nlinarith
  exact hind ⌊y⌋₊ y hy rfl

private theorem theta_three_sub_two_ge_of_large {x : ℝ} (hx : 800 ≤ x) :
    (2 / 10 : ℝ) * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) := by
  have hx0 : 0 < x := by linarith
  have hU := (chebU_bounds (y := 3 * x) (by linarith)).1
  have hUpsi := chebU_le_psi (y := 3 * x) (by linarith)
  have hpsi2x := psi_le_linear (2 * x) (by linarith)
  have hth2x : Chebyshev.theta (2 * x) ≤ Chebyshev.psi (2 * x) := Chebyshev.theta_le_psi (2 * x)
  have hdiff3x : Chebyshev.psi (3 * x) - Chebyshev.theta (3 * x) ≤
      Chebyshev.psi ((3 * x) ^ (2 : ℝ)⁻¹) + Chebyshev.psi ((3 * x) ^ (3 : ℝ)⁻¹) +
        Chebyshev.psi ((3 * x) ^ (5 : ℝ)⁻¹) :=
    Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (3 * x)
  have hr2 : Chebyshev.psi ((3 * x) ^ (2 : ℝ)⁻¹) ≤ Real.log 4 * ((3 * x) ^ (2 : ℝ)⁻¹) :=
    psi_le_log4_mul (Real.rpow_nonneg (by linarith) _)
  have hr3 : Chebyshev.psi ((3 * x) ^ (3 : ℝ)⁻¹) ≤ Real.log 4 * ((3 * x) ^ (3 : ℝ)⁻¹) :=
    psi_le_log4_mul (Real.rpow_nonneg (by linarith) _)
  have hr5 : Chebyshev.psi ((3 * x) ^ (5 : ℝ)⁻¹) ≤ Real.log 4 * ((3 * x) ^ (5 : ℝ)⁻¹) :=
    psi_le_log4_mul (Real.rpow_nonneg (by linarith) _)
  -- Compare `(3x)^(1/3) ≤ (1/3) * (3x)^(1/2)` and `(3x)^(1/5) ≤ (1/5) * (3x)^(1/2)`.
  have h3x_ge : (2400 : ℝ) ≤ 3 * x := by linarith
  have h3x_pos : (0 : ℝ) < 3 * x := by linarith
  have hr3_le : (3 * x) ^ (3 : ℝ)⁻¹ ≤ (1 / 3 : ℝ) * (3 * x) ^ (2 : ℝ)⁻¹ := by
    have h6 : (3 : ℝ) ^ (6 : ℕ) ≤ 3 * x := by norm_num; linarith
    have h16 : (3 : ℝ) ≤ (3 * x) ^ (6 : ℝ)⁻¹ := by
      have hpow : ((3 : ℝ) ^ (6 : ℕ)) ^ (6 : ℝ)⁻¹ ≤ (3 * x) ^ (6 : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) h6 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow
      simpa [one_div] using hpow
    have hmul : (3 * x) ^ (3 : ℝ)⁻¹ * (3 * x) ^ (6 : ℝ)⁻¹ = (3 * x) ^ (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add h3x_pos]; congr 1; norm_num
    have hpos3 : 0 ≤ (3 * x) ^ (3 : ℝ)⁻¹ := Real.rpow_nonneg h3x_pos.le _
    nlinarith
  have hr5_le : (3 * x) ^ (5 : ℝ)⁻¹ ≤ (1 / 5 : ℝ) * (3 * x) ^ (2 : ℝ)⁻¹ := by
    have h10 : (5 : ℝ) ^ (10 : ℕ) ≤ (3 * x) ^ (3 : ℕ) := by
      have : (2400 : ℝ) ^ (3 : ℕ) ≤ (3 * x) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h3x_ge 3
      norm_num at this ⊢
      linarith
    have h310 : (5 : ℝ) ≤ (3 * x) ^ (3 / 10 : ℝ) := by
      have hpow : ((5 : ℝ) ^ (10 : ℕ)) ^ (10 : ℝ)⁻¹ ≤ ((3 * x) ^ (3 : ℕ)) ^ (10 : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) h10 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul h3x_pos.le] at hpow
      norm_num at hpow
      exact hpow
    have hmul : (3 * x) ^ (5 : ℝ)⁻¹ * (3 * x) ^ (3 / 10 : ℝ) = (3 * x) ^ (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add h3x_pos]; congr 1; norm_num
    have hpos5 : 0 ≤ (3 * x) ^ (5 : ℝ)⁻¹ := Real.rpow_nonneg h3x_pos.le _
    nlinarith
  -- AM-GM bound on `(3x)^(1/2)`: `2 * 50 * √(3x) ≤ 2500 + 3x`, so `√(3x) ≤ 25 + 3x / 100`.
  have hsqrt_le : (3 * x) ^ (2 : ℝ)⁻¹ ≤ 25 + 3 * x / 100 := by
    have hsq : ((3 * x) ^ (2 : ℝ)⁻¹) ^ 2 = 3 * x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3x_pos.le]; norm_num
    have hnonneg : 0 ≤ ((3 * x) ^ (2 : ℝ)⁻¹ - 50) ^ 2 := sq_nonneg _
    nlinarith
  -- Linear bound on `Real.log (3 * x)`: `log(3x / 2400) ≤ 3x / 2400 - 1`.
  have hlog3x : Real.log (3 * x) ≤ 6.9 + x / 800 := by
    have hsub : Real.log (3 * x / 2400) ≤ 3 * x / 2400 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div h3x_pos.ne' (by norm_num)] at hsub
    have hlog2400 : Real.log 2400 < 7.9 := by
      have hle : (2400 : ℝ) ≤ 2 ^ 5 * 3 * 5 ^ 2 := by norm_num
      have hlt : Real.log 2400 ≤ Real.log ((2 : ℝ) ^ 5 * 3 * 5 ^ 2) :=
        Real.log_le_log (by norm_num) hle
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlt
      push_cast at hlt
      linarith [log_two_sub_bound.2, log_three_sub_bound.2, log_five_sub_bound.2]
    linarith
  have hlog4 : Real.log 4 < 1.3864 := by
    rw [Real.log_four_eq]; linarith [log_two_sub_bound.2]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hA := chebA30_bounds.1
  have hpow_sum :
      (3 * x) ^ (2 : ℝ)⁻¹ + (3 * x) ^ (3 : ℝ)⁻¹ + (3 * x) ^ (5 : ℝ)⁻¹ ≤
        (23 / 15 : ℝ) * (25 + 3 * x / 100) := by
    nlinarith
  have hrem_le :
      Chebyshev.psi (3 * x) - Chebyshev.theta (3 * x) ≤
        1.3864 * ((23 / 15 : ℝ) * (25 + 3 * x / 100)) := by
    have h1 :
        Chebyshev.psi (3 * x) - Chebyshev.theta (3 * x) ≤
          Real.log 4 * ((3 * x) ^ (2 : ℝ)⁻¹ + (3 * x) ^ (3 : ℝ)⁻¹ + (3 * x) ^ (5 : ℝ)⁻¹) := by
      linarith
    have h2 :
        Real.log 4 * ((3 * x) ^ (2 : ℝ)⁻¹ + (3 * x) ^ (3 : ℝ)⁻¹ + (3 * x) ^ (5 : ℝ)⁻¹) ≤
          Real.log 4 * ((23 / 15 : ℝ) * (25 + 3 * x / 100)) :=
      mul_le_mul_of_nonneg_left hpow_sum hlog4_pos.le
    have h3 : 0 ≤ (23 / 15 : ℝ) * (25 + 3 * x / 100) := by positivity
    nlinarith
  nlinarith

private theorem theta_three_sub_two_ge_of_primes {a b k : ℕ} (ps : List ℕ)
    (hsub : ∀ p ∈ ps, Nat.Prime p ∧ 2 * b < p ∧ p ≤ 3 * a)
    (hnodup : ps.Nodup) (hpow : 2 ^ k ≤ 2 * b)
    (hcard : (2 / 10 : ℝ) * (b : ℝ) ≤ (ps.length : ℝ) * ((k : ℝ) * (693 / 1000 : ℝ)))
    {x : ℝ} (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    (2 / 10 : ℝ) * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) := by
  have hmono1 : Chebyshev.theta (3 * (a : ℝ)) ≤ Chebyshev.theta (3 * x) :=
    Chebyshev.theta_mono (by linarith)
  have hmono2 : Chebyshev.theta (2 * x) ≤ Chebyshev.theta (2 * (b : ℝ)) :=
    Chebyshev.theta_mono (by linarith)
  have h3a_cast : ((3 * a : ℕ) : ℝ) = 3 * (a : ℝ) := by push_cast; ring
  have h2b_cast : ((2 * b : ℕ) : ℝ) = 2 * (b : ℝ) := by push_cast; ring
  have hle_2b_3a : 2 * b ≤ 3 * a := by
    cases ps with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, zero_mul] at hcard
      have hb0 : b = 0 := by
        by_contra hbne
        have : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hbne)
        linarith
      subst hb0; omega
    | cons p _ =>
      have hp := hsub p List.mem_cons_self
      omega
  have hdiff :
      Chebyshev.theta (3 * (a : ℝ)) - Chebyshev.theta (2 * (b : ℝ)) =
        ∑ p ∈ Nat.primesLE (3 * a) \ Nat.primesLE (2 * b), Real.log (p : ℝ) := by
    rw [← h3a_cast, ← h2b_cast, Chebyshev.theta_eq_sum_primesLE_log,
      Chebyshev.theta_eq_sum_primesLE_log,
      ← Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hle_2b_3a)]
  have hfin_sub : ps.toFinset ⊆ Nat.primesLE (3 * a) \ Nat.primesLE (2 * b) := by
    intro p hp
    have hpm : p ∈ ps := List.mem_toFinset.mp hp
    rcases hsub p hpm with ⟨hpr, hgt, hle⟩
    simp only [Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨⟨hle, hpr⟩, fun h ↦ by omega⟩
  have hsum_ge :
      (ps.length : ℝ) * ((k : ℝ) * (693 / 1000 : ℝ)) ≤
        ∑ p ∈ Nat.primesLE (3 * a) \ Nat.primesLE (2 * b), Real.log (p : ℝ) := by
    have hlog2 : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [log_two_sub_bound.1]
    have hterm : ∀ p ∈ ps.toFinset, (k : ℝ) * (693 / 1000 : ℝ) ≤ Real.log (p : ℝ) := by
      intro p hp
      rcases hsub p (List.mem_toFinset.mp hp) with ⟨_, hgt, _⟩
      have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ^ k ≤ p)
      have hlog_le : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) h2k_le
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    calc
      (ps.length : ℝ) * ((k : ℝ) * (693 / 1000 : ℝ))
          = (ps.toFinset.card : ℝ) * ((k : ℝ) * (693 / 1000 : ℝ)) := by
            rw [List.toFinset_card_of_nodup hnodup]
      _ = ∑ _p ∈ ps.toFinset, ((k : ℝ) * (693 / 1000 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ ps.toFinset, Real.log (p : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ Nat.primesLE (3 * a) \ Nat.primesLE (2 * b), Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hfin_sub
              (fun p hp _ ↦ Real.log_nonneg (by
                have hpr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
                exact_mod_cast hpr.one_lt.le))
  linarith

/-- Unconditional lower bound (`main.tex:518`): for all `x ≥ e^5`,
`(2 / 10) * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x)`. -/
theorem theta_three_sub_two_ge {x : ℝ} (hx : Real.exp 5 ≤ x) :
    (2 / 10 : ℝ) * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) := by
  have hx148 : (148 : ℝ) ≤ x := (lt_of_lt_of_le exp_five_gt_148 hx).le
  by_cases h800 : 800 ≤ x
  · exact theta_three_sub_two_ge_of_large h800
  by_cases h180 : x ≤ 180
  · exact theta_three_sub_two_ge_of_primes (a := 148) (b := 180) (k := 8)
      [367, 373, 379, 383, 389, 397, 401]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h220 : x ≤ 220
  · exact theta_three_sub_two_ge_of_primes (a := 180) (b := 220) (k := 8)
      [443, 449, 457, 461, 463, 467, 479, 487]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h270 : x ≤ 270
  · exact theta_three_sub_two_ge_of_primes (a := 220) (b := 270) (k := 9)
      [541, 547, 557, 563, 569, 571, 577, 587, 593]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h330 : x ≤ 330
  · exact theta_three_sub_two_ge_of_primes (a := 270) (b := 330) (k := 9)
      [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h405 : x ≤ 405
  · exact theta_three_sub_two_ge_of_primes (a := 330) (b := 405) (k := 9)
      [811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h500 : x ≤ 500
  · exact theta_three_sub_two_ge_of_primes (a := 405) (b := 500) (k := 9)
      [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
        1093, 1097, 1103]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h620 : x ≤ 620
  · exact theta_three_sub_two_ge_of_primes (a := 500) (b := 620) (k := 10)
      [1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
        1361, 1367, 1373, 1381]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  · exact theta_three_sub_two_ge_of_primes (a := 620) (b := 800) (k := 10)
      [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697,
        1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)

/-- **Combined unconditional prime-window estimate (`main.tex:518`)**: for every real `x ≥ e^5`,
`(2 / 10) * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) ≤ (17 / 10) * x`. -/
theorem theta_three_sub_two_bounds {x : ℝ} (hx : Real.exp 5 ≤ x) :
    (2 / 10 : ℝ) * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) ∧
      Chebyshev.theta (3 * x) - Chebyshev.theta (2 * x) ≤ (17 / 10 : ℝ) * x :=
  ⟨theta_three_sub_two_ge hx, theta_three_sub_two_le hx⟩

end Papers.arxiv_1506_01256
