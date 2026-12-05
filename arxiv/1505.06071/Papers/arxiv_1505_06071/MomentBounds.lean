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

public import Papers.arxiv_1505_06071.Moments

/-!
# Moment Asymptotics, Weighted Moment Bounds, and Operator Norm Continuity

This module establishes Lemma 1(ii)--(iii) (rational structure and asymptotic order
$O(n^{-\lfloor(r+1)/2\rfloor})$ of central moments $u_{n,r}^a(x)$), Lemma 4 (`\label{l7}`,
weighted inverse-weight and quadratic moment bounds), and Lemma 5 (`\label{l5}`,
boundedness of $K_{n_1,n_2}^a$ on the weighted space $C_{\gamma_1,\gamma_2}(I)$).
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory BigOperators Polynomial

/-! ### Lemma 1(ii)--(iii): Rationality and Asymptotic Order of Central Moments -/

private noncomputable def stdBaskakovCentralMoment (n s : ℕ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, stdBaskakovWeight n i x * ((i : ℝ) - (n : ℝ) * x) ^ s

private noncomputable def poissonShiftedMoment (a : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, poissonWeight a j x * ((j : ℝ) - x) ^ q

private lemma abs_sub_mul_le_add_one (i n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(i : ℝ) - (n : ℝ) * x| ≤ (1 + (n : ℝ) * x) * ((i : ℝ) + 1) := by
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  rw [abs_le]; constructor <;> nlinarith

private lemma summable_stdBaskakovWeight_mul_pow_mul_sub_pow (n m s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun i : ℕ ↦
      ‖stdBaskakovWeight n i x * ((i : ℝ) + 1) ^ m * ((i : ℝ) - (n : ℝ) * x) ^ s‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    ((summable_stdBaskakovWeight_mul_add_one_pow n (m + s) hx).mul_left ((1 + (n : ℝ) * x) ^ s))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (stdBaskakovWeight_nonneg n i hx),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((i : ℝ) + 1) ^ m), abs_pow]
  have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_mul_le_add_one i n hx) s
  have hnonneg : 0 ≤ stdBaskakovWeight n i x * ((i : ℝ) + 1) ^ m :=
    mul_nonneg (stdBaskakovWeight_nonneg n i hx) (by positivity)
  refine (mul_le_mul_of_nonneg_left hpow hnonneg).trans_eq ?_
  rw [mul_pow, pow_add]; ring

private lemma summable_stdBaskakovWeight_mul_sub_pow (n s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun i : ℕ ↦ ‖stdBaskakovWeight n i x * ((i : ℝ) - (n : ℝ) * x) ^ s‖) := by
  simpa using summable_stdBaskakovWeight_mul_pow_mul_sub_pow n 0 s hx

private lemma summable_poissonWeight_mul_pow_mul_sub_pow (a : ℝ) (m q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ ‖poissonWeight a j x * ((j : ℝ) + 1) ^ m * ((j : ℝ) - x) ^ q‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_norm_poissonWeight_mul_add_one_pow a (m + q) x).mul_left ((1 + x) ^ q))
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ m),
    Real.norm_eq_abs (((j : ℝ) - x) ^ q), abs_pow]
  have h1 := abs_sub_mul_le_add_one j 1 hx
  rw [Nat.cast_one, one_mul] at h1
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 q)
    (by positivity)).trans_eq ?_
  rw [mul_pow, pow_add]; ring

private lemma summable_poissonWeight_mul_sub_pow (a : ℝ) (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ ‖poissonWeight a j x * ((j : ℝ) - x) ^ q‖) := by
  simpa using summable_poissonWeight_mul_pow_mul_sub_pow a 0 q hx

private lemma stdBaskakovWeight_succ_mul (n i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * ((i : ℝ) + 1) * stdBaskakovWeight n (i + 1) x =
      x * ((n : ℝ) + (i : ℝ)) * stdBaskakovWeight n i x := by
  rw [stdBaskakovWeight_def, stdBaskakovWeight_def, pochhammerNat_succ, Nat.factorial_succ,
    pow_succ x i, ← Nat.add_assoc, pow_succ (1 + x) (n + i)]
  have hx1 : 1 + x ≠ 0 := by linarith
  have hpow : (1 + x) ^ (n + i) ≠ 0 := pow_ne_zero _ hx1
  have hfi : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp

private lemma stdBaskakovCentralMoment_zero (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdBaskakovCentralMoment n 0 x = 1 := by
  simpa [stdBaskakovCentralMoment] using tsum_stdBaskakovWeight n hx

private lemma stdBaskakovCentralMoment_succ (n s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdBaskakovCentralMoment n (s + 1) x =
      x * ∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) *
        (stdBaskakovCentralMoment n (l + 1) x +
          (n : ℝ) * (1 + x) * stdBaskakovCentralMoment n l x) := by
  let A : ℕ → ℝ := fun i ↦ (i : ℝ) - (n : ℝ) * x
  let F : ℕ → ℝ := fun i ↦ (1 + x) * (i : ℝ) * stdBaskakovWeight n i x * A i ^ s
  let G : ℕ → ℝ := fun i ↦ (1 + x) * ((i : ℝ) + 1) * stdBaskakovWeight n (i + 1) x * A i ^ s
  have hF_summ : Summable F := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((summable_stdBaskakovWeight_mul_pow_mul_sub_pow n 1 s hx).mul_left (1 + x)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [F, A]
    simp only [abs_mul]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 + x), abs_of_nonneg (Nat.cast_nonneg i),
      abs_of_nonneg (stdBaskakovWeight_nonneg n i hx), pow_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]
    have hi : (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
    have hw : 0 ≤ stdBaskakovWeight n i x := stdBaskakovWeight_nonneg n i hx
    calc (1 + x) * (i : ℝ) * stdBaskakovWeight n i x * |((i : ℝ) - (n : ℝ) * x) ^ s|
      _ = ((1 + x) * stdBaskakovWeight n i x * |((i : ℝ) - (n : ℝ) * x) ^ s|) * (i : ℝ) := by ring
      _ ≤ ((1 + x) * stdBaskakovWeight n i x * |((i : ℝ) - (n : ℝ) * x) ^ s|) * ((i : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (1 + x) * (stdBaskakovWeight n i x * ((i : ℝ) + 1) *
            |((i : ℝ) - (n : ℝ) * x) ^ s|) := by ring
  have hG_summ : Summable G := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((summable_stdBaskakovWeight_mul_pow_mul_sub_pow n 1 s hx).mul_left (x * ((n : ℝ) + 1))))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [G, A]
    rw [stdBaskakovWeight_succ_mul n i hx]
    simp only [abs_mul]
    rw [abs_of_nonneg hx, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + (i : ℝ)),
      abs_of_nonneg (stdBaskakovWeight_nonneg n i hx), pow_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]
    have hni : (n : ℝ) + (i : ℝ) ≤ ((n : ℝ) + 1) * ((i : ℝ) + 1) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith
    have hw : 0 ≤ stdBaskakovWeight n i x := stdBaskakovWeight_nonneg n i hx
    calc x * ((n : ℝ) + (i : ℝ)) * stdBaskakovWeight n i x * |((i : ℝ) - (n : ℝ) * x) ^ s|
      _ = (x * stdBaskakovWeight n i x * |((i : ℝ) - (n : ℝ) * x) ^ s|) *
            ((n : ℝ) + (i : ℝ)) := by ring
      _ ≤ (x * stdBaskakovWeight n i x * |((i : ℝ) - (n : ℝ) * x) ^ s|) *
            (((n : ℝ) + 1) * ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hni (by positivity)
      _ = x * ((n : ℝ) + 1) * (stdBaskakovWeight n i x * ((i : ℝ) + 1) *
            |((i : ℝ) - (n : ℝ) * x) ^ s|) := by ring
  have hFG_diff : ∀ i : ℕ,
      stdBaskakovWeight n i x * ((i : ℝ) - (n : ℝ) * x) ^ (s + 1) = F i - G i := fun i ↦ by
    dsimp [F, G, A]; rw [stdBaskakovWeight_succ_mul n i hx, pow_succ]; ring
  have hF_shift : (∑' i : ℕ, F i) = ∑' i : ℕ, F (i + 1) := by
    have h := (hF_summ.sum_add_tsum_nat_add 1).symm
    have h0 : F 0 = 0 := by simp [F]
    rw [Finset.sum_range_one, h0, zero_add] at h
    exact h
  rw [stdBaskakovCentralMoment]; simp_rw [hFG_diff]
  rw [hF_summ.tsum_sub hG_summ, hF_shift, ← ((summable_nat_add_iff 1).mpr hF_summ).tsum_sub hG_summ]
  have hterm : ∀ i : ℕ, F (i + 1) - G i =
      ∑ l ∈ Finset.range s, x * (Nat.choose s l : ℝ) *
        (stdBaskakovWeight n i x * A i ^ (l + 1) +
          (n : ℝ) * (1 + x) * (stdBaskakovWeight n i x * A i ^ l)) := fun i ↦ by
    dsimp [F, G]; push_cast; rw [stdBaskakovWeight_succ_mul n i hx]
    have hAi : A (i + 1) = A i + 1 := by dsimp [A]; push_cast; ring
    have hbinom : A (i + 1) ^ s - A i ^ s =
        ∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) * A i ^ l := by
      rw [hAi, add_pow (A i) 1 s, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hni : (n : ℝ) + (i : ℝ) = A i + (n : ℝ) * (1 + x) := by dsimp [A]; ring
    calc
      x * ((n : ℝ) + (i : ℝ)) * stdBaskakovWeight n i x * A (i + 1) ^ s -
          x * ((n : ℝ) + (i : ℝ)) * stdBaskakovWeight n i x * A i ^ s
        = x * (A i + (n : ℝ) * (1 + x)) * stdBaskakovWeight n i x *
            (A (i + 1) ^ s - A i ^ s) := by rw [← hni]; ring
      _ = ∑ l ∈ Finset.range s, x * (Nat.choose s l : ℝ) *
            (stdBaskakovWeight n i x * A i ^ (l + 1) +
              (n : ℝ) * (1 + x) * (stdBaskakovWeight n i x * A i ^ l)) := by
          rw [hbinom, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]; ring
  simp_rw [hterm]
  have hpart : ∀ l ∈ Finset.range s,
      Summable (fun i : ℕ ↦ x * (Nat.choose s l : ℝ) *
        (stdBaskakovWeight n i x * A i ^ (l + 1) +
          (n : ℝ) * (1 + x) * (stdBaskakovWeight n i x * A i ^ l))) := fun l _ ↦
    (((summable_stdBaskakovWeight_mul_sub_pow n (l + 1) hx).of_norm).add
      (((summable_stdBaskakovWeight_mul_sub_pow n l hx).of_norm).mul_left _)).mul_left _
  rw [(hasSum_sum fun l hl ↦ (hpart l hl).hasSum).tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hs1 := (summable_stdBaskakovWeight_mul_sub_pow n (l + 1) hx).of_norm
  have hs0 := (summable_stdBaskakovWeight_mul_sub_pow n l hx).of_norm
  rw [tsum_mul_left, hs1.tsum_add (hs0.mul_left _), tsum_mul_left]
  dsimp [stdBaskakovCentralMoment, A]; ring

private lemma poissonShiftedMoment_zero (a x : ℝ) :
    poissonShiftedMoment a 0 x = 1 := by
  simpa [poissonShiftedMoment] using tsum_poissonWeight a x

private lemma poissonShiftedMoment_succ (a : ℝ) (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    poissonShiftedMoment a (q + 1) x =
      (a * x / (1 + x)) *
        (∑ l ∈ Finset.range (q + 1), (Nat.choose q l : ℝ) * poissonShiftedMoment a l x) -
        x * poissonShiftedMoment a q x := by
  let B : ℕ → ℝ := fun j ↦ (j : ℝ) - x
  let F : ℕ → ℝ := fun j ↦ poissonWeight a j x * (j : ℝ) * B j ^ q
  let G : ℕ → ℝ := fun j ↦ x * (poissonWeight a j x * B j ^ q)
  have hF_summ : Summable F := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (summable_poissonWeight_mul_pow_mul_sub_pow a 1 q hx))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [F, B]
    have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
    have hj1_abs : |(j : ℝ) + 1| = (j : ℝ) + 1 := abs_of_nonneg (by positivity)
    simp only [abs_mul, pow_one, hj_abs, hj1_abs]
    have hj : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (abs_nonneg _)) (abs_nonneg _)
  have hG_summ : Summable G := ((summable_poissonWeight_mul_sub_pow a q hx).of_norm).mul_left x
  have hsplit : ∀ j : ℕ, poissonWeight a j x * ((j : ℝ) - x) ^ (q + 1) = F j - G j := fun j ↦ by
    dsimp [F, G, B]; rw [pow_succ]; ring
  rw [poissonShiftedMoment]; simp_rw [hsplit]
  rw [hF_summ.tsum_sub hG_summ, tsum_mul_left]
  congr 1
  have hF_shift : (∑' j : ℕ, F j) = ∑' j : ℕ, F (j + 1) := by
    have h := (hF_summ.sum_add_tsum_nat_add 1).symm
    have h0 : F 0 = 0 := by simp [F]
    rw [Finset.sum_range_one, h0, zero_add] at h
    exact h
  rw [hF_shift]
  have hterm : ∀ j : ℕ, F (j + 1) =
      ∑ l ∈ Finset.range (q + 1), (a * x / (1 + x)) * (Nat.choose q l : ℝ) *
        (poissonWeight a j x * B j ^ l) := fun j ↦ by
    dsimp [F]
    have hp := poissonWeight_add_mul_choose a 1 j x
    simp only [Nat.choose_one_right, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at hp
    push_cast at hp ⊢
    have hBj : B (j + 1) = B j + 1 := by dsimp [B]; push_cast; ring
    rw [hp, hBj, add_pow (B j) 1 q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by simp only [one_pow, mul_one]; ring
  simp_rw [hterm]
  have hpart : ∀ l ∈ Finset.range (q + 1),
      Summable (fun j : ℕ ↦ (a * x / (1 + x)) * (Nat.choose q l : ℝ) *
        (poissonWeight a j x * B j ^ l)) := fun l _ ↦
    ((summable_poissonWeight_mul_sub_pow a l hx).of_norm).mul_left _
  rw [(hasSum_sum fun l hl ↦ (hpart l hl).hasSum).tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tsum_mul_left]; dsimp [poissonShiftedMoment, B]; ring

private lemma baskakovWeight1D_mul_sub_pow_eq_sum (a : ℝ) (n m k : ℕ) (x : ℝ) :
    baskakovWeight1D a n k x * ((k : ℝ) - ((n : ℝ) + 1) * x) ^ m =
      ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) *
        ∑ p ∈ Finset.antidiagonal k,
          (stdBaskakovWeight n p.1 x * ((p.1 : ℝ) - (n : ℝ) * x) ^ s) *
            (poissonWeight a p.2 x * ((p.2 : ℝ) - x) ^ (m - s)) := by
  rw [baskakovWeight1D_eq_sum_antidiagonal, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpk : (k : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by
    exact_mod_cast (Finset.mem_antidiagonal.mp hp).symm
  have hsub : (k : ℝ) - ((n : ℝ) + 1) * x = ((p.1 : ℝ) - (n : ℝ) * x) + ((p.2 : ℝ) - x) := by
    rw [hpk]; ring
  rw [hsub, add_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring

private lemma summable_and_tsum_baskakovWeight1D_mul_sub_pow (a : ℝ) (n m : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * ((k : ℝ) - ((n : ℝ) + 1) * x) ^ m) ∧
      (∑' k : ℕ, baskakovWeight1D a n k x * ((k : ℝ) - ((n : ℝ) + 1) * x) ^ m) =
        ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) *
          (stdBaskakovCentralMoment n s x * poissonShiftedMoment a (m - s) x) := by
  have hpart : ∀ s ∈ Finset.range (m + 1),
      Summable (fun k : ℕ ↦ (Nat.choose m s : ℝ) * ∑ p ∈ Finset.antidiagonal k,
        (stdBaskakovWeight n p.1 x * ((p.1 : ℝ) - (n : ℝ) * x) ^ s) *
          (poissonWeight a p.2 x * ((p.2 : ℝ) - x) ^ (m - s))) ∧
      (∑' k : ℕ, (Nat.choose m s : ℝ) * ∑ p ∈ Finset.antidiagonal k,
        (stdBaskakovWeight n p.1 x * ((p.1 : ℝ) - (n : ℝ) * x) ^ s) *
          (poissonWeight a p.2 x * ((p.2 : ℝ) - x) ^ (m - s))) =
        (Nat.choose m s : ℝ) *
          (stdBaskakovCentralMoment n s x * poissonShiftedMoment a (m - s) x) := by
    intro s _
    have h := summable_and_tsum_antidiagonal_stdBaskakov_poisson a n x
      (fun i ↦ ((i : ℝ) - (n : ℝ) * x) ^ s) (fun j ↦ ((j : ℝ) - x) ^ (m - s))
      (summable_stdBaskakovWeight_mul_sub_pow n s hx)
      (summable_poissonWeight_mul_sub_pow a (m - s) hx)
    exact ⟨h.1.mul_left _, by rw [tsum_mul_left, h.2]; rfl⟩
  simp_rw [baskakovWeight1D_mul_sub_pow_eq_sum]
  refine ⟨summable_sum fun s hs ↦ (hpart s hs).1, ?_⟩
  rw [(hasSum_sum fun s hs ↦ (hpart s hs).1.hasSum).tsum_eq]
  exact Finset.sum_congr rfl fun s hs ↦ (hpart s hs).2

theorem summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow (a : ℝ) (n r : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ r)) := by
  have hsum : Summable (fun k : ℕ ↦ ∑ m ∈ Finset.range (r + 1),
      (Nat.choose (r + 1) m : ℝ) *
        (baskakovWeight1D a n k x * ((k : ℝ) - ((n : ℝ) + 1) * x) ^ m)) :=
    summable_sum fun m _ ↦
      (summable_and_tsum_baskakovWeight1D_mul_sub_pow a n m hx).1.mul_left _
  refine (hsum.mul_left (1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r))).congr fun k ↦ ?_
  rw [kantorovichCellAvg1D_sub_pow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma centralMoment1D_eq_sum (a : ℝ) (n r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    centralMoment1D a n r x =
      (1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r)) *
        ∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) *
          ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) *
            (stdBaskakovCentralMoment n s x * poissonShiftedMoment a (m - s) x) := by
  rw [centralMoment1D_def, baskakovKantorovich1D_def]; simp_rw [kantorovichCellAvg1D_sub_pow]
  have heq : (fun k : ℕ ↦ baskakovWeight1D a n k x *
        ((1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r)) *
          ∑ m ∈ Finset.range (r + 1),
            (Nat.choose (r + 1) m : ℝ) * ((k : ℝ) - ((n : ℝ) + 1) * x) ^ m)) =
      fun k : ℕ ↦ (1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r)) *
        ∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) *
          (baskakovWeight1D a n k x * ((k : ℝ) - ((n : ℝ) + 1) * x) ^ m) := by
    ext k
    rw [← mul_assoc, mul_comm (baskakovWeight1D a n k x), mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [heq, tsum_mul_left]; congr 1
  rw [(hasSum_sum fun m _ ↦
    ((summable_and_tsum_baskakovWeight1D_mul_sub_pow a n m hx).1.mul_left
      (Nat.choose (r + 1) m : ℝ)).hasSum).tsum_eq]
  refine Finset.sum_congr rfl fun m _ ↦ by
    rw [tsum_mul_left, (summable_and_tsum_baskakovWeight1D_mul_sub_pow a n m hx).2]

private lemma exists_poly_finset_sum_eval {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x → f i x = P.eval x) :
    ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x → (∑ i ∈ s, f i x) = P.eval x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun {x} _ ↦ by simp⟩
  | cons a s ha ih =>
    rcases hf a (Finset.mem_cons_self a s) with ⟨Pa, hPa⟩
    rcases ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) with ⟨Ps, hPs⟩
    exact ⟨Pa + Ps, fun {x} hx ↦ by rw [Finset.sum_cons, hPa hx, hPs hx, Polynomial.eval_add]⟩

private lemma exists_poly_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x → f i x = P.eval x / (1 + x) ^ d) :
    ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x → (∑ i ∈ s, f i x) = P.eval x / (1 + x) ^ d := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun {x} _ ↦ by simp⟩
  | cons a s ha ih =>
    rcases hf a (Finset.mem_cons_self a s) with ⟨Pa, hPa⟩
    rcases ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) with ⟨Ps, hPs⟩
    refine ⟨Pa + Ps, fun {x} hx ↦ ?_⟩
    rw [Finset.sum_cons, hPa hx, hPs hx, Polynomial.eval_add, add_div]

private lemma exists_poly_stdBaskakovCentralMoment (n s : ℕ) :
    ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x → stdBaskakovCentralMoment n s x = P.eval x := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | s
    · exact ⟨1, fun {x} hx ↦ by rw [stdBaskakovCentralMoment_zero n hx, Polynomial.eval_one]⟩
    · have hsum : ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x →
          (∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) *
            (stdBaskakovCentralMoment n (l + 1) x +
              (n : ℝ) * (1 + x) * stdBaskakovCentralMoment n l x)) = P.eval x := by
        refine exists_poly_finset_sum_eval (Finset.range s) _ fun l hl ↦ ?_
        rcases ih (l + 1) (Nat.add_lt_add_right (Finset.mem_range.mp hl) 1) with ⟨P₁, hP₁⟩
        rcases ih l (Nat.lt_succ_of_lt (Finset.mem_range.mp hl)) with ⟨P₀, hP₀⟩
        refine ⟨Polynomial.C (Nat.choose s l : ℝ) *
          (P₁ + Polynomial.C (n : ℝ) * (1 + Polynomial.X) * P₀), fun {x} hx ↦ ?_⟩
        rw [hP₁ hx, hP₀ hx]
        simp [Polynomial.eval_mul, Polynomial.eval_add]
      rcases hsum with ⟨P, hP⟩
      refine ⟨Polynomial.X * P, fun {x} hx ↦ ?_⟩
      rw [stdBaskakovCentralMoment_succ n s hx, hP hx, Polynomial.eval_mul, Polynomial.eval_X]

private lemma exists_poly_div_pow_of_le {k r : ℕ} (hkr : k ≤ r) {f : ℝ → ℝ}
    (h : ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x → f x = P.eval x / (1 + x) ^ k) :
    ∃ Q : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x → f x = Q.eval x / (1 + x) ^ r := by
  rcases h with ⟨P, hP⟩
  refine ⟨P * (1 + Polynomial.X) ^ (r - k), fun {x} hx ↦ ?_⟩
  have hx1 : (1 + x) ^ (r - k) ≠ 0 := pow_ne_zero _ (by linarith)
  rw [hP hx, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, ← mul_div_mul_right _ _ hx1, ← pow_add,
    Nat.add_sub_of_le hkr]

private lemma exists_poly_poissonShiftedMoment (a : ℝ) (q : ℕ) :
    ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x →
      poissonShiftedMoment a q x = P.eval x / (1 + x) ^ q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | q
    · exact ⟨1, fun {x} _ ↦ by
        rw [poissonShiftedMoment_zero, Polynomial.eval_one, pow_zero, div_one]⟩
    · have hsum : ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x →
          (∑ l ∈ Finset.range (q + 1), (Nat.choose q l : ℝ) * poissonShiftedMoment a l x) =
            P.eval x / (1 + x) ^ q := by
        refine exists_poly_finset_sum (Finset.range (q + 1)) _ q fun l hl ↦ ?_
        rcases exists_poly_div_pow_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
          (ih l (Finset.mem_range.mp hl)) with ⟨Pl, hPl⟩
        refine ⟨Polynomial.C (Nat.choose q l : ℝ) * Pl, fun {x} hx ↦ ?_⟩
        rw [hPl hx, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
      rcases hsum with ⟨P, hP⟩
      rcases ih q (Nat.lt_succ_self q) with ⟨Q, hQ⟩
      refine ⟨Polynomial.C a * Polynomial.X * P -
        Polynomial.X * (1 + Polynomial.X) * Q, fun {x} hx ↦ ?_⟩
      have hx1 : 1 + x ≠ 0 := by linarith
      have hpow : (1 + x) ^ q ≠ 0 := pow_ne_zero _ hx1
      rw [poissonShiftedMoment_succ a q hx, hP hx, hQ hx, pow_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      field_simp

/-- Lemma 1(ii) (`\label{lm1}`, `main.tex` line 146):
for every $a \in \mathbb{R}$ and $n, r \in \mathbb{N}$, the central moment $u_{n,r}^a(x)$ is a
rational function of $x$ of the form $P(x) / (1 + x)^r$ on $[0, \infty)$. -/
theorem exists_polynomial_centralMoment1D (a : ℝ) (n r : ℕ) :
    ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x →
      centralMoment1D a n r x = P.eval x / (1 + x) ^ r := by
  have hsum : ∃ P : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x →
      (∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) *
        ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) *
          (stdBaskakovCentralMoment n s x * poissonShiftedMoment a (m - s) x)) =
        P.eval x / (1 + x) ^ r := by
    refine exists_poly_finset_sum (Finset.range (r + 1)) _ r fun m hm ↦ ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hinner : ∃ Q : Polynomial ℝ, ∀ {x : ℝ}, 0 ≤ x →
        (∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) *
          (stdBaskakovCentralMoment n s x * poissonShiftedMoment a (m - s) x)) =
          Q.eval x / (1 + x) ^ r := by
      refine exists_poly_finset_sum (Finset.range (m + 1)) _ r fun s _ ↦ ?_
      rcases exists_poly_stdBaskakovCentralMoment n s with ⟨P₁, hP₁⟩
      rcases exists_poly_div_pow_of_le ((Nat.sub_le m s).trans hmr)
        (exists_poly_poissonShiftedMoment a (m - s)) with ⟨P₂, hP₂⟩
      refine ⟨Polynomial.C (Nat.choose m s : ℝ) * (P₁ * P₂), fun {x} hx ↦ ?_⟩
      rw [hP₁ hx, hP₂ hx]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rcases hinner with ⟨Q, hQ⟩
    refine ⟨Polynomial.C (Nat.choose (r + 1) m : ℝ) * Q, fun {x} hx ↦ ?_⟩
    rw [hQ hx, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
  rcases hsum with ⟨P, hP⟩
  refine ⟨Polynomial.C (1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r)) * P, fun {x} hx ↦ ?_⟩
  rw [centralMoment1D_eq_sum a n r hx, hP hx, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]

private lemma stdBaskakovCentralMoment_abs_le (s : ℕ) :
    ∃ C > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      |stdBaskakovCentralMoment n s x| ≤ C * ((n : ℝ) + 1) ^ (s / 2) * (1 + x) ^ s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | s
    · exact ⟨1, zero_lt_one, fun n {x} hx ↦ by rw [stdBaskakovCentralMoment_zero n hx]; simp⟩
    · have hC1 : ∀ l : ℕ, ∃ C > 0, l < s → ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
          |stdBaskakovCentralMoment n (l + 1) x| ≤
            C * ((n : ℝ) + 1) ^ ((l + 1) / 2) * (1 + x) ^ (l + 1) := fun l ↦ by
        by_cases hls : l < s
        · rcases ih (l + 1) (Nat.add_lt_add_right hls 1) with ⟨C, hC_pos, hC⟩
          exact ⟨C, hC_pos, fun _ ↦ hC⟩
        · exact ⟨1, zero_lt_one, fun h ↦ (hls h).elim⟩
      have hC0 : ∀ l : ℕ, ∃ D > 0, l < s → ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
          |stdBaskakovCentralMoment n l x| ≤ D * ((n : ℝ) + 1) ^ (l / 2) * (1 + x) ^ l := fun l ↦ by
        by_cases hls : l < s
        · rcases ih l (Nat.lt_succ_of_lt hls) with ⟨D, hD_pos, hD⟩
          exact ⟨D, hD_pos, fun _ ↦ hD⟩
        · exact ⟨1, zero_lt_one, fun h ↦ (hls h).elim⟩
      classical
      choose C hC_pos hC using hC1; choose D hD_pos hD using hC0
      refine ⟨1 + ∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) * (C l + D l),
        add_pos_of_pos_of_nonneg zero_lt_one
          (Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (le_of_lt (hC_pos l)) (le_of_lt (hD_pos l)))),
        fun n {x} hx ↦ ?_⟩
      rw [stdBaskakovCentralMoment_succ n s hx, abs_mul, abs_of_nonneg hx]
      have hx1 : 1 ≤ 1 + x := by linarith
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hsum_le : |∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) *
          (stdBaskakovCentralMoment n (l + 1) x +
            (n : ℝ) * (1 + x) * stdBaskakovCentralMoment n l x)| ≤
          ∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) * (C l + D l) *
            (((n : ℝ) + 1) ^ ((s + 1) / 2) * (1 + x) ^ s) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
        have hls : l < s := Finset.mem_range.mp hl
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : |stdBaskakovCentralMoment n (l + 1) x| ≤
            C l * ((n : ℝ) + 1) ^ ((s + 1) / 2) * (1 + x) ^ s :=
          (hC l hls n hx).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (le_of_lt (hC_pos l)))
            (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (mul_nonneg (le_of_lt (hC_pos l)) (by positivity)))
        have h2 : |(n : ℝ) * (1 + x) * stdBaskakovCentralMoment n l x| ≤
            D l * ((n : ℝ) + 1) ^ ((s + 1) / 2) * (1 + x) ^ s := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_nonneg (by linarith : 0 ≤ 1 + x)]
          have h_step : (n : ℝ) * (1 + x) * |stdBaskakovCentralMoment n l x| ≤
              D l * ((n : ℝ) + 1) ^ (l / 2 + 1) * (1 + x) ^ (l + 1) := by
            refine (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
              (by linarith)) (hD l hls n hx) (abs_nonneg _) (by positivity)).trans_eq ?_
            rw [pow_succ, pow_succ]; ring
          exact h_step.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (le_of_lt (hD_pos l)))
            (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (mul_nonneg (le_of_lt (hD_pos l)) (by positivity)))
        exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
          (Nat.cast_nonneg _)).trans_eq (by ring)
      refine (mul_le_mul (by linarith : x ≤ 1 + x) hsum_le (abs_nonneg _) (by positivity)).trans ?_
      rw [← Finset.sum_mul]
      calc
        (1 + x) * ((∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) * (C l + D l)) *
            (((n : ℝ) + 1) ^ ((s + 1) / 2) * (1 + x) ^ s))
          = (∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) * (C l + D l)) *
              ((n : ℝ) + 1) ^ ((s + 1) / 2) * (1 + x) ^ (s + 1) := by rw [pow_succ]; ring
        _ ≤ (1 + ∑ l ∈ Finset.range s, (Nat.choose s l : ℝ) * (C l + D l)) *
              ((n : ℝ) + 1) ^ ((s + 1) / 2) * (1 + x) ^ (s + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

private lemma poissonShiftedMoment_abs_le (a : ℝ) (q : ℕ) :
    ∃ D > 0, ∀ {x : ℝ}, 0 ≤ x → |poissonShiftedMoment a q x| ≤ D * (1 + x) ^ q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | q
    · exact ⟨1, zero_lt_one, fun {x} _ ↦ by rw [poissonShiftedMoment_zero]; simp⟩
    · have hDl : ∀ l : ℕ,
          ∃ D > 0, l < q + 1 → ∀ {x : ℝ}, 0 ≤ x →
            |poissonShiftedMoment a l x| ≤ D * (1 + x) ^ l := fun l ↦ by
        by_cases hlq : l < q + 1
        · rcases ih l hlq with ⟨D, hD_pos, hD⟩
          exact ⟨D, hD_pos, fun _ ↦ hD⟩
        · exact ⟨1, zero_lt_one, fun h ↦ (hlq h).elim⟩
      classical
      choose D hD_pos hD using hDl
      rcases ih q (Nat.lt_succ_self q) with ⟨E, hE_pos, hE⟩
      have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range (q + 1), (Nat.choose q l : ℝ) * D l :=
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hD_pos l))
      refine ⟨1 + |a| * (∑ l ∈ Finset.range (q + 1), (Nat.choose q l : ℝ) * D l) + E,
        by positivity, fun {x} hx ↦ ?_⟩
      have hx1 : 1 ≤ 1 + x := by linarith
      rw [poissonShiftedMoment_succ a q hx]
      refine (abs_sub _ _).trans ?_
      have h1 : |(a * x / (1 + x)) *
          ∑ l ∈ Finset.range (q + 1), (Nat.choose q l : ℝ) * poissonShiftedMoment a l x| ≤
          |a| * (∑ l ∈ Finset.range (q + 1), (Nat.choose q l : ℝ) * D l) * (1 + x) ^ (q + 1) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hx, abs_of_pos (by linarith : 0 < 1 + x)]
        have hax : |a| * x / (1 + x) ≤ |a| * (1 + x) := by
          rw [div_le_iff₀ (by linarith)]
          have hx_le : x ≤ (1 + x) * (1 + x) := by nlinarith
          exact (mul_le_mul_of_nonneg_left hx_le (abs_nonneg a)).trans_eq (by ring)
        have hsum : |∑ l ∈ Finset.range (q + 1),
            (Nat.choose q l : ℝ) * poissonShiftedMoment a l x| ≤
            (∑ l ∈ Finset.range (q + 1), (Nat.choose q l : ℝ) * D l) * (1 + x) ^ q := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
          have hlq : l < q + 1 := Finset.mem_range.mp hl
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hD l hlq hx).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (Nat.lt_succ_iff.mp hlq))
            (le_of_lt (hD_pos l)))) (Nat.cast_nonneg _)
        refine (mul_le_mul hax hsum (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [pow_succ]; ring
      have h2 : |x * poissonShiftedMoment a q x| ≤ E * (1 + x) ^ (q + 1) := by
        rw [abs_mul, abs_of_nonneg hx]
        refine (mul_le_mul (by linarith : x ≤ 1 + x) (hE hx) (abs_nonneg _)
          (by linarith)).trans_eq ?_
        rw [pow_succ]; ring
      refine (add_le_add h1 h2).trans ?_
      have hpow_nonneg : 0 ≤ (1 + x) ^ (q + 1) := by positivity
      nlinarith

/-- Lemma 1(iii) (`\label{lm1}`, `main.tex` lines 146--148):
for every $a \ge 0$ and $r \in \mathbb{N}$, there exists $C > 0$ such that
$|u_{n,r}^a(x)| \le C (1 + x)^r / (n + 1)^{\lfloor (r + 1) / 2 \rfloor}$ for all
$n \in \mathbb{N}$ and $x \ge 0$. -/
theorem centralMoment1D_abs_le_order {a : ℝ} (_ha : 0 ≤ a) (r : ℕ) :
    ∃ C > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      |centralMoment1D a n r x| ≤ C * (1 + x) ^ r / ((n : ℝ) + 1) ^ ((r + 1) / 2) := by
  classical
  choose C hC_pos hC_le using stdBaskakovCentralMoment_abs_le
  choose D hD_pos hD_le using poissonShiftedMoment_abs_le a
  let M : ℝ := 1 + ∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) *
    ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) * (C s * D (m - s))
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun s _ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_of_lt (hC_pos s))
        (le_of_lt (hD_pos (m - s))))))
  refine ⟨M, hM_pos, fun n {x} hx ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 r
  have hx1 : 1 ≤ 1 + x := by linarith
  rw [centralMoment1D_eq_sum a n r hx, abs_mul,
    abs_of_pos (div_pos zero_lt_one (mul_pos (by linarith) (pow_pos hn1_pos r)))]
  have hpref : 1 / (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r) ≤ 1 / ((n : ℝ) + 1) ^ r := by
    rw [one_div, one_div]
    exact inv_anti₀ (pow_pos hn1_pos r)
      (le_mul_of_one_le_left (pow_nonneg (le_of_lt hn1_pos) r) hr1)
  have hsum_le : |∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) *
      ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) *
        (stdBaskakovCentralMoment n s x * poissonShiftedMoment a (m - s) x)| ≤
      M * (1 + x) ^ r * ((n : ℝ) + 1) ^ (r - (r + 1) / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hm_le : ∀ m ∈ Finset.range (r + 1),
        |(Nat.choose (r + 1) m : ℝ) * ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) *
          (stdBaskakovCentralMoment n s x * poissonShiftedMoment a (m - s) x)| ≤
        ((Nat.choose (r + 1) m : ℝ) * ∑ s ∈ Finset.range (m + 1),
          (Nat.choose m s : ℝ) * (C s * D (m - s))) *
          ((1 + x) ^ r * ((n : ℝ) + 1) ^ (r - (r + 1) / 2)) := fun m hm ↦ by
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_))
        (Nat.cast_nonneg _)
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (mul_le_mul (hC_le s n hx) (hD_le (m - s) hx) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (le_of_lt (hC_pos s)) (pow_nonneg (le_of_lt hn1_pos) _))
          (pow_nonneg (by linarith) s))).trans ?_
      have hpow : (1 + x) ^ s * (1 + x) ^ (m - s) = (1 + x) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hsm]
      have hrew : (C s * ((n : ℝ) + 1) ^ (s / 2) * (1 + x) ^ s) * (D (m - s) * (1 + x) ^ (m - s)) =
          (C s * D (m - s)) * ((1 + x) ^ m * ((n : ℝ) + 1) ^ (s / 2)) := by
        calc
          (C s * ((n : ℝ) + 1) ^ (s / 2) * (1 + x) ^ s) * (D (m - s) * (1 + x) ^ (m - s))
            = (C s * D (m - s)) * (((1 + x) ^ s * (1 + x) ^ (m - s)) *
                ((n : ℝ) + 1) ^ (s / 2)) := by ring
          _ = (C s * D (m - s)) * ((1 + x) ^ m * ((n : ℝ) + 1) ^ (s / 2)) := by rw [hpow]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hx1 hmr)
        (pow_le_pow_right₀ hn1 (by omega)) (pow_nonneg (le_of_lt hn1_pos) _)
        (pow_nonneg (by linarith) r))
        (mul_nonneg (le_of_lt (hC_pos s)) (le_of_lt (hD_pos (m - s))))
    refine (Finset.sum_le_sum hm_le).trans ?_
    rw [← Finset.sum_mul]
    have hM_le : (∑ m ∈ Finset.range (r + 1), (Nat.choose (r + 1) m : ℝ) *
        ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ) * (C s * D (m - s))) ≤ M := by
      dsimp only [M]; linarith
    exact (mul_le_mul_of_nonneg_right hM_le
      (mul_nonneg (pow_nonneg (by linarith) r)
        (pow_nonneg (le_of_lt hn1_pos) _))).trans_eq (by ring)
  refine (mul_le_mul hpref hsum_le (abs_nonneg _)
    (div_nonneg zero_le_one (pow_nonneg (le_of_lt hn1_pos) r))).trans_eq ?_
  have hpow_split : ((n : ℝ) + 1) ^ r =
      ((n : ℝ) + 1) ^ (r - (r + 1) / 2) * ((n : ℝ) + 1) ^ ((r + 1) / 2) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_ne : ((n : ℝ) + 1) ^ (r - (r + 1) / 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hn1_pos)
  have hpow_ne2 : ((n : ℝ) + 1) ^ ((r + 1) / 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hn1_pos)
  rw [hpow_split]; field_simp

private lemma one_add_sq_div_sq_le_two_mul_deltaSq {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 2 * (deltaSqBaskakov a n x / ((n : ℝ) + 1)) := by
  rw [deltaSqBaskakov_eq n hx, ← sub_nonneg]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hid : 2 * ((x * (1 + x) + (1 + a) ^ 2 / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) -
      (1 + x) ^ 2 / ((n : ℝ) + 1) ^ 2 =
      (2 * (n : ℝ) * x * (1 + x) + x ^ 2 + 1 + 4 * a + 2 * a ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    field_simp; ring
  rw [hid]; positivity

/-- Uniform bound on higher central moments ($r \ge 2$) in terms of
$\{\delta_n^a(x)\}^2 / (n + 1)$, used in Lemma 4(ii) and Theorem 4. -/
theorem centralMoment1D_abs_le_deltaSq {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      |centralMoment1D a n r x| ≤
        C * (1 + x) ^ (r - 2) * (deltaSqBaskakov a n x / ((n : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · refine ⟨1, zero_lt_one, fun n {x} hx ↦ ?_⟩
    have hnonneg : 0 ≤ centralMoment1D a n 2 x := by
      rw [centralMoment1D_def]; exact baskakovKantorovich1D_nonneg ha n hx fun _ _ ↦ sq_nonneg _
    rw [abs_of_nonneg hnonneg, Nat.sub_self, pow_zero, one_mul, one_mul, centralMoment1D_def]
    exact baskakovKantorovich1D_sq_sub_le ha n hx
  · rcases centralMoment1D_abs_le_order ha r with ⟨C, hC_pos, hC⟩
    refine ⟨2 * C, by positivity, fun n {x} hx ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow_n : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ ((r + 1) / 2) :=
      pow_le_pow_right₀ hn1 (by omega)
    have h1 : |centralMoment1D a n r x| ≤ C * (1 + x) ^ r / ((n : ℝ) + 1) ^ 2 :=
      (hC n hx).trans (div_le_div_of_nonneg_left
        (mul_nonneg (le_of_lt hC_pos) (pow_nonneg (by linarith) r))
        (pow_pos hn1_pos 2) hpow_n)
    have hpow_x : (1 + x) ^ r = (1 + x) ^ (r - 2) * (1 + x) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    have hrew : C * (1 + x) ^ r / ((n : ℝ) + 1) ^ 2 =
        C * (1 + x) ^ (r - 2) * ((1 + x) ^ 2 / ((n : ℝ) + 1) ^ 2) := by rw [hpow_x]; ring
    refine (h1.trans_eq hrew).trans ?_
    exact (mul_le_mul_of_nonneg_left (one_add_sq_div_sq_le_two_mul_deltaSq ha n hx)
      (mul_nonneg (le_of_lt hC_pos) (pow_nonneg (by linarith) _))).trans_eq (by ring)

/-! ### Lemma 4, Lemma 5, and Cauchy--Schwarz Corollaries -/

private lemma one_add_pow_le_two_pow_mul (γ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ γ ≤ (2 : ℝ) ^ γ * (1 + x ^ γ) := by
  have h2 : (2 : ℝ) ^ γ = ∑ i ∈ Finset.range (γ + 1), (Nat.choose γ i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose γ).symm
  rw [add_pow 1 x γ, h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [one_pow, one_mul, mul_comm (x ^ (γ - i))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_one_add_pow hx (Nat.sub_le γ i)) (Nat.cast_nonneg _)

private lemma weight1D_mul_one_add_pow_le (γ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    weight1D γ x * (1 + x) ^ γ ≤ (2 : ℝ) ^ γ := by
  rw [weight1D_def, inv_mul_le_iff₀ (by positivity), mul_comm]
  exact one_add_pow_le_two_pow_mul γ hx

private lemma kantorovichCellAvg1D_inv_weight1D_le (n k γ₁ : ℕ) :
    kantorovichCellAvg1D n k (fun t ↦ (weight1D γ₁ t)⁻¹) ≤
      1 + ((k : ℝ) + 1) ^ γ₁ / ((n : ℝ) + 1) ^ γ₁ := by
  rw [← kantorovichCellAvg1D_const n k (1 + ((k : ℝ) + 1) ^ γ₁ / ((n : ℝ) + 1) ^ γ₁)]
  simp_rw [inv_weight1D]
  refine kantorovichCellAvg1D_mono n k
    ((continuous_const.add (continuous_pow γ₁)).intervalIntegrable _ _)
    intervalIntegrable_const fun t ht ↦ add_le_add_right ?_ 1
  rw [← div_pow]
  exact pow_le_pow_left₀ ((cellLeft_nonneg n k).trans ht.1) ht.2 γ₁

theorem summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D {a : ℝ} (ha : 0 ≤ a)
    (n γ₁ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (weight1D γ₁ t)⁻¹)) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx)
      (kantorovichCellAvg1D_nonneg n k fun t ht ↦
        inv_nonneg.mpr (weight1D_nonneg γ₁ ((cellLeft_nonneg n k).trans ht.1))))
    (fun k ↦ mul_le_mul_of_nonneg_left (kantorovichCellAvg1D_inv_weight1D_le n k γ₁)
      (baskakovWeight1D_nonneg ha n k hx)) ?_
  have heq : (fun k : ℕ ↦ baskakovWeight1D a n k x *
        (1 + ((k : ℝ) + 1) ^ γ₁ / ((n : ℝ) + 1) ^ γ₁)) =
      fun k : ℕ ↦ baskakovWeight1D a n k x +
        (((n : ℝ) + 1) ^ γ₁)⁻¹ * (baskakovWeight1D a n k x * ((k : ℝ) + 1) ^ γ₁) := by
    ext k; ring
  rw [heq]
  exact (summable_baskakovWeight1D a n hx).add
    ((summable_baskakovWeight1D_mul_add_one_pow ha n γ₁ hx).mul_left _)

/-- Lemma 4(i) (`\label{l7}`, `main.tex` line 203):
for every $a \ge 0$ and $\gamma_1 \in \mathbb{N}$, there exists $M_1 > 0$ such that
$\omega_{\gamma_1}(x) K_n^a(1 / \omega_{\gamma_1}(t); x) \le M_1$ for all $n \in \mathbb{N}$
and $x \ge 0$. -/
theorem weight1D_mul_baskakovKantorovich1D_inv_weight1D_le {a : ℝ} (ha : 0 ≤ a) (γ₁ : ℕ) :
    ∃ M₁ > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      weight1D γ₁ x * baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x ≤ M₁ := by
  rcases tsum_baskakovWeight1D_mul_add_one_pow_le ha γ₁ with ⟨C, hC_pos, hC⟩
  refine ⟨1 + C, by positivity, fun n {x} hx ↦ ?_⟩
  have hs0 := summable_baskakovWeight1D a n hx
  have hs1 := summable_baskakovWeight1D_mul_add_one_pow ha n γ₁ hx
  have hle : baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x ≤
      1 + (((n : ℝ) + 1) ^ γ₁)⁻¹ *
        ∑' k : ℕ, baskakovWeight1D a n k x * ((k : ℝ) + 1) ^ γ₁ := by
    rw [baskakovKantorovich1D_def]
    refine ((summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n γ₁ hx).tsum_le_tsum
      (fun k ↦ (mul_le_mul_of_nonneg_left (kantorovichCellAvg1D_inv_weight1D_le n k γ₁)
        (baskakovWeight1D_nonneg ha n k hx)).trans_eq (by ring))
      (hs0.add (hs1.mul_left (((n : ℝ) + 1) ^ γ₁)⁻¹))).trans_eq ?_
    rw [hs0.tsum_add (hs1.mul_left _), tsum_baskakovWeight1D a n hx, tsum_mul_left]
  have hbd : baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x ≤
      (1 + C) * (1 + x ^ γ₁) := by
    refine hle.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hC n hx)
      (by positivity : (0 : ℝ) ≤ (((n : ℝ) + 1) ^ γ₁)⁻¹)
    have hn_ne : ((n : ℝ) + 1) ^ γ₁ ≠ 0 := pow_ne_zero _ (by positivity)
    have hrew : (((n : ℝ) + 1) ^ γ₁)⁻¹ * (C * ((n : ℝ) + 1) ^ γ₁ * (1 + x ^ γ₁)) =
        C * (1 + x ^ γ₁) := by field_simp
    rw [hrew] at h2
    have hxpow : 0 ≤ x ^ γ₁ := pow_nonneg hx γ₁
    linarith
  rw [weight1D_def, inv_mul_le_iff₀ (by positivity : 0 < 1 + x ^ γ₁), mul_comm]
  exact hbd

private lemma sq_div_weight1D_eq_add_sum (γ₁ : ℕ) (x t : ℝ) :
    (t - x) ^ 2 / weight1D γ₁ t =
      (t - x) ^ 2 + ∑ j ∈ Finset.range (γ₁ + 1),
        (Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) * (t - x) ^ (j + 2) := by
  rw [div_eq_mul_inv, inv_weight1D, mul_add, mul_one]
  congr 1
  have ht : t = (t - x) + x := by ring
  nth_rw 2 [ht]
  rw [add_pow (t - x) x γ₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add (t - x) j 2]; ring

private lemma intervalIntegrable_finset_sum {α : Type*} (n k : ℕ) (s : Finset α)
    (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by
  induction s using Finset.cons_induction with
  | empty => simp [intervalIntegrable_const]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma kantorovichCellAvg1D_finset_sum {α : Type*} (n k : ℕ) (s : Finset α)
    (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) :
    kantorovichCellAvg1D n k (fun t ↦ ∑ i ∈ s, f i t) =
      ∑ i ∈ s, kantorovichCellAvg1D n k (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [kantorovichCellAvg1D_const]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume
        ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) :=
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [kantorovichCellAvg1D_add n k hfa (intervalIntegrable_finset_sum n k s f hfs), ih hfs]

private lemma kantorovichCellAvg1D_sq_div_weight1D (n k γ₁ : ℕ) (x : ℝ) :
    kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) =
      kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2) +
        ∑ j ∈ Finset.range (γ₁ + 1), (Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + 2)) := by
  have hcont : ∀ r : ℕ, Continuous (fun t : ℝ ↦ (t - x) ^ r) :=
    fun r ↦ (continuous_id.sub continuous_const).pow r
  have hint : ∀ j ∈ Finset.range (γ₁ + 1), IntervalIntegrable
      (fun t ↦ (Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) * (t - x) ^ (j + 2)) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) :=
    fun j _ ↦ (continuous_const.mul (hcont (j + 2))).intervalIntegrable _ _
  simp_rw [sq_div_weight1D_eq_add_sum γ₁ x]
  rw [kantorovichCellAvg1D_add n k ((hcont 2).intervalIntegrable _ _)
    (intervalIntegrable_finset_sum n k _ _ hint),
    kantorovichCellAvg1D_finset_sum n k _ _ hint]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ kantorovichCellAvg1D_smul n k _ _

theorem summable_baskakovWeight1D_kantorovichCellAvg1D_sq_div_weight1D (a : ℝ) (n γ₁ : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x *
        kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t)) := by
  simp_rw [kantorovichCellAvg1D_sq_div_weight1D, mul_add, Finset.mul_sum]
  refine (summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n 2 hx).add
    (summable_sum fun j _ ↦ ?_)
  have heq : (fun k : ℕ ↦ baskakovWeight1D a n k x *
        ((Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + 2)))) =
      fun k : ℕ ↦ ((Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j)) *
        (baskakovWeight1D a n k x *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + 2))) := by ext k; ring
  rw [heq]
  exact (summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n (j + 2) hx).mul_left _

private lemma baskakovKantorovich1D_sq_div_weight1D_eq (a : ℝ) (n γ₁ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x =
      centralMoment1D a n 2 x + ∑ j ∈ Finset.range (γ₁ + 1),
        (Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) * centralMoment1D a n (j + 2) x := by
  rw [baskakovKantorovich1D_def]
  simp_rw [kantorovichCellAvg1D_sq_div_weight1D, mul_add, Finset.mul_sum]
  have hpart : ∀ j ∈ Finset.range (γ₁ + 1),
      Summable (fun k : ℕ ↦ ((Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j)) *
        (baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + 2)))) :=
    fun j _ ↦ (summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n (j + 2) hx).mul_left _
  have heq : (fun k : ℕ ↦ ∑ j ∈ Finset.range (γ₁ + 1),
        baskakovWeight1D a n k x * ((Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + 2)))) =
      fun k : ℕ ↦ ∑ j ∈ Finset.range (γ₁ + 1), ((Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j)) *
        (baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + 2))) := by
    ext k; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum2 : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range (γ₁ + 1),
      baskakovWeight1D a n k x * ((Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) *
        kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + 2)))) := by
    rw [heq]; exact summable_sum hpart
  rw [(summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n 2 hx).tsum_add hsum2,
    ← baskakovKantorovich1D_def, ← centralMoment1D_def]
  congr 1
  rw [heq, (hasSum_sum fun j hj ↦ (hpart j hj).hasSum).tsum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left, ← baskakovKantorovich1D_def, ← centralMoment1D_def]

/-- Lemma 4(ii) (`\label{l7}`, `main.tex` line 204):
for every $a \ge 0$ and $\gamma_1 \in \mathbb{N}$, there exists $M_2 > 0$ such that
$\omega_{\gamma_1}(x) K_n^a((t - x)^2 / \omega_{\gamma_1}(t); x) \le
M_2 \{\delta_n^a(x)\}^2 / (n + 1)$ for all $n \in \mathbb{N}$ and $x \ge 0$. -/
theorem weight1D_mul_baskakovKantorovich1D_sq_div_weight1D_le {a : ℝ} (ha : 0 ≤ a) (γ₁ : ℕ) :
    ∃ M₂ > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      weight1D γ₁ x * baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x ≤
        M₂ * (deltaSqBaskakov a n x / ((n : ℝ) + 1)) := by
  have hC : ∀ j : ℕ, ∃ C > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      |centralMoment1D a n (j + 2) x| ≤
        C * (1 + x) ^ j * (deltaSqBaskakov a n x / ((n : ℝ) + 1)) := fun j ↦ by
    simpa using centralMoment1D_abs_le_deltaSq ha (Nat.le_add_left 2 j)
  classical
  choose C hC_pos hC_le using hC
  let M₂ : ℝ := 1 + (2 : ℝ) ^ γ₁ * ∑ j ∈ Finset.range (γ₁ + 1), (Nat.choose γ₁ j : ℝ) * C j
  have hM₂_pos : 0 < M₂ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hC_pos j))))
  refine ⟨M₂, hM₂_pos, fun n {x} hx ↦ ?_⟩
  rw [baskakovKantorovich1D_sq_div_weight1D_eq a n γ₁ hx, mul_add]
  have h1 : weight1D γ₁ x * centralMoment1D a n 2 x ≤
      1 * (deltaSqBaskakov a n x / ((n : ℝ) + 1)) := by
    rw [one_mul, centralMoment1D_def]
    refine (mul_le_of_le_one_left (baskakovKantorovich1D_nonneg ha n hx fun _ _ ↦ sq_nonneg _)
      (weight1D_le_one γ₁ hx)).trans (baskakovKantorovich1D_sq_sub_le ha n hx)
  have h2 : weight1D γ₁ x * ∑ j ∈ Finset.range (γ₁ + 1),
      (Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) * centralMoment1D a n (j + 2) x ≤
      ((2 : ℝ) ^ γ₁ * ∑ j ∈ Finset.range (γ₁ + 1), (Nat.choose γ₁ j : ℝ) * C j) *
        (deltaSqBaskakov a n x / ((n : ℝ) + 1)) := by
    have hsum_le : ∑ j ∈ Finset.range (γ₁ + 1),
        (Nat.choose γ₁ j : ℝ) * x ^ (γ₁ - j) * centralMoment1D a n (j + 2) x ≤
        (∑ j ∈ Finset.range (γ₁ + 1), (Nat.choose γ₁ j : ℝ) * C j) *
          ((1 + x) ^ γ₁ * (deltaSqBaskakov a n x / ((n : ℝ) + 1))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjγ : j ≤ γ₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcm : centralMoment1D a n (j + 2) x ≤
          C j * (1 + x) ^ j * (deltaSqBaskakov a n x / ((n : ℝ) + 1)) :=
        (le_abs_self _).trans (hC_le j n hx)
      have hx_pow : x ^ (γ₁ - j) ≤ (1 + x) ^ (γ₁ - j) :=
        pow_le_pow_left₀ hx (by linarith) (γ₁ - j)
      have hprod : x ^ (γ₁ - j) * centralMoment1D a n (j + 2) x ≤
          (1 + x) ^ (γ₁ - j) *
            (C j * (1 + x) ^ j * (deltaSqBaskakov a n x / ((n : ℝ) + 1))) :=
        (mul_le_mul_of_nonneg_left hcm (pow_nonneg hx _)).trans
          (mul_le_mul_of_nonneg_right hx_pow
            (mul_nonneg (mul_nonneg (le_of_lt (hC_pos j)) (pow_nonneg (by linarith) j))
              (div_nonneg (deltaSqBaskakov_nonneg a n x) (by positivity))))
      have hpow_eq : (1 + x) ^ (γ₁ - j) * (1 + x) ^ j = (1 + x) ^ γ₁ := by
        rw [← pow_add, Nat.sub_add_cancel hjγ]
      have hrew : (1 + x) ^ (γ₁ - j) *
          (C j * (1 + x) ^ j * (deltaSqBaskakov a n x / ((n : ℝ) + 1))) =
          C j * ((1 + x) ^ γ₁ * (deltaSqBaskakov a n x / ((n : ℝ) + 1))) := by
        calc
          (1 + x) ^ (γ₁ - j) * (C j * (1 + x) ^ j * (deltaSqBaskakov a n x / ((n : ℝ) + 1)))
            = C j * (((1 + x) ^ (γ₁ - j) * (1 + x) ^ j) *
                (deltaSqBaskakov a n x / ((n : ℝ) + 1))) := by ring
          _ = C j * ((1 + x) ^ γ₁ * (deltaSqBaskakov a n x / ((n : ℝ) + 1))) := by rw [hpow_eq]
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hprod.trans_eq hrew) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsum_le (weight1D_nonneg γ₁ hx)).trans ?_
    have hrew2 : weight1D γ₁ x * ((∑ j ∈ Finset.range (γ₁ + 1), (Nat.choose γ₁ j : ℝ) * C j) *
        ((1 + x) ^ γ₁ * (deltaSqBaskakov a n x / ((n : ℝ) + 1)))) =
        (weight1D γ₁ x * (1 + x) ^ γ₁) *
          (∑ j ∈ Finset.range (γ₁ + 1), (Nat.choose γ₁ j : ℝ) * C j) *
          (deltaSqBaskakov a n x / ((n : ℝ) + 1)) := by ring
    rw [hrew2]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (weight1D_mul_one_add_pow_le γ₁ hx)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hC_pos j))))
      (div_nonneg (deltaSqBaskakov_nonneg a n x) (by positivity))
  exact (add_le_add h1 h2).trans_eq (by dsimp [M₂]; ring)

theorem summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ |t - x|)) := by
  have hcont : Continuous (fun t : ℝ ↦ |t - x|) := (continuous_id.sub continuous_const).abs
  have hcont2 : Continuous (fun t : ℝ ↦ (t - x) ^ 2) := (continuous_id.sub continuous_const).pow 2
  have hle : ∀ k : ℕ, baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ |t - x|) ≤
      baskakovWeight1D a n k x +
        baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2) := fun k ↦ by
    have hcell : kantorovichCellAvg1D n k (fun t ↦ |t - x|) ≤
        1 + kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2) := by
      rw [← kantorovichCellAvg1D_const n k 1,
        ← kantorovichCellAvg1D_add n k intervalIntegrable_const (hcont2.intervalIntegrable _ _)]
      refine kantorovichCellAvg1D_mono n k (hcont.intervalIntegrable _ _)
        ((continuous_const.add hcont2).intervalIntegrable _ _) fun t _ ↦ ?_
      nlinarith [sq_nonneg (|t - x| - 1), sq_abs (t - x)]
    exact (mul_le_mul_of_nonneg_left hcell (baskakovWeight1D_nonneg ha n k hx)).trans_eq (by ring)
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx)
      (kantorovichCellAvg1D_nonneg n k fun _ _ ↦ abs_nonneg _))
    hle
    ((summable_baskakovWeight1D a n hx).add
      (summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n 2 hx))

/-- Cauchy--Schwarz bound on the first absolute central moment:
$K_n^a(|t - x|; x) \le \delta_n^a(x) / \sqrt{n + 1}$. -/
theorem baskakovKantorovich1D_abs_sub_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ |t - x|) x ≤
      deltaBaskakov a n x / Real.sqrt ((n : ℝ) + 1) := by
  have hcont : Continuous (fun t : ℝ ↦ |t - x|) := (continuous_id.sub continuous_const).abs
  have h1 : (fun t : ℝ ↦ |t - x| * (1 : ℝ)) = fun t : ℝ ↦ |t - x| := by ext t; ring
  have h2 : (fun t : ℝ ↦ |t - x| ^ 2) = fun t : ℝ ↦ (t - x) ^ 2 := by ext t; exact sq_abs _
  have h3 : (fun _ : ℝ ↦ (1 : ℝ) ^ 2) = fun _ : ℝ ↦ (1 : ℝ) := by ext _; ring
  have hcs := baskakovKantorovich1D_mul_le_sqrt ha n
    (f := fun t ↦ |t - x|) (g := fun _ ↦ (1 : ℝ)) hx
    (fun k ↦ (hcont.mul continuous_const).intervalIntegrable _ _)
    (fun k ↦ (hcont.pow 2).intervalIntegrable _ _)
    (fun _ ↦ intervalIntegrable_const)
    (by rw [h1]; exact summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub ha n hx)
    (by rw [h2]; exact summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n 2 hx)
    (by
      have heq : (fun k : ℕ ↦
            baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun _ ↦ (1 : ℝ) ^ 2)) =
          fun k : ℕ ↦ baskakovWeight1D a n k x := by
        ext k; simp [kantorovichCellAvg1D_const]
      rw [heq]; exact summable_baskakovWeight1D a n hx)
  rw [h1, h2, h3, baskakovKantorovich1D_one a n hx, Real.sqrt_one, mul_one] at hcs
  refine hcs.trans ?_
  rw [deltaBaskakov_def, ← Real.sqrt_div (deltaSqBaskakov_nonneg a n x)]
  exact Real.sqrt_le_sqrt (baskakovKantorovich1D_sq_sub_le ha n hx)

theorem summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub_div_weight1D {a : ℝ} (ha : 0 ≤ a)
    (n γ₁ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x *
        kantorovichCellAvg1D n k (fun t ↦ |t - x| / weight1D γ₁ t)) := by
  have hcont_w : Continuous (fun t : ℝ ↦ (weight1D γ₁ t)⁻¹) := by
    simp_rw [inv_weight1D]; exact continuous_const.add (continuous_pow γ₁)
  have hcont1 : Continuous (fun t : ℝ ↦ |t - x| / weight1D γ₁ t) := by
    simp_rw [div_eq_mul_inv]; exact ((continuous_id.sub continuous_const).abs).mul hcont_w
  have hcont2 : Continuous (fun t : ℝ ↦ (t - x) ^ 2 / weight1D γ₁ t) := by
    simp_rw [div_eq_mul_inv]; exact ((continuous_id.sub continuous_const).pow 2).mul hcont_w
  have hle : ∀ k : ℕ,
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ |t - x| / weight1D γ₁ t) ≤
        baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (weight1D γ₁ t)⁻¹) +
          baskakovWeight1D a n k x *
            kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) := fun k ↦ by
    have hcell : kantorovichCellAvg1D n k (fun t ↦ |t - x| / weight1D γ₁ t) ≤
        kantorovichCellAvg1D n k (fun t ↦ (weight1D γ₁ t)⁻¹) +
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) := by
      rw [← kantorovichCellAvg1D_add n k (hcont_w.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _)]
      refine kantorovichCellAvg1D_mono n k (hcont1.intervalIntegrable _ _)
        ((hcont_w.add hcont2).intervalIntegrable _ _) fun t ht ↦ ?_
      have hw : 0 ≤ (weight1D γ₁ t)⁻¹ :=
        inv_nonneg.mpr (weight1D_nonneg γ₁ ((cellLeft_nonneg n k).trans ht.1))
      have habs : |t - x| ≤ 1 + (t - x) ^ 2 := by
        nlinarith [sq_nonneg (|t - x| - 1), sq_abs (t - x)]
      calc
        |t - x| / weight1D γ₁ t = |t - x| * (weight1D γ₁ t)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (1 + (t - x) ^ 2) * (weight1D γ₁ t)⁻¹ := mul_le_mul_of_nonneg_right habs hw
        _ = (weight1D γ₁ t)⁻¹ + (t - x) ^ 2 / weight1D γ₁ t := by rw [div_eq_mul_inv]; ring
    exact (mul_le_mul_of_nonneg_left hcell (baskakovWeight1D_nonneg ha n k hx)).trans_eq
      (mul_add _ _ _)
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx)
      (kantorovichCellAvg1D_nonneg n k fun t ht ↦ div_nonneg (abs_nonneg _)
        (weight1D_nonneg γ₁ ((cellLeft_nonneg n k).trans ht.1))))
    hle
    ((summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n γ₁ hx).add
      (summable_baskakovWeight1D_kantorovichCellAvg1D_sq_div_weight1D a n γ₁ hx))

/-- Weighted Cauchy--Schwarz bound on $K_n^a(|t - x| / \omega_{\gamma_1}(t); x)$, used in
Theorem 2 (`main.tex` lines 399--415). -/
theorem weight1D_mul_baskakovKantorovich1D_abs_sub_div_weight1D_le {a : ℝ} (ha : 0 ≤ a)
    (γ₁ : ℕ) :
    ∃ M₆ > 0, ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      weight1D γ₁ x * baskakovKantorovich1D a n (fun t ↦ |t - x| / weight1D γ₁ t) x ≤
        M₆ * (deltaBaskakov a n x / Real.sqrt ((n : ℝ) + 1)) := by
  rcases weight1D_mul_baskakovKantorovich1D_inv_weight1D_le ha γ₁ with ⟨M₁, hM₁_pos, hM₁⟩
  rcases weight1D_mul_baskakovKantorovich1D_sq_div_weight1D_le ha γ₁ with ⟨M₂, hM₂_pos, hM₂⟩
  refine ⟨Real.sqrt (M₂ * M₁), Real.sqrt_pos.mpr (mul_pos hM₂_pos hM₁_pos), fun n {x} hx ↦ ?_⟩
  have hcont_w : Continuous (fun t : ℝ ↦ (weight1D γ₁ t)⁻¹) := by
    simp_rw [inv_weight1D]; exact continuous_const.add (continuous_pow γ₁)
  have hcont1 : Continuous (fun t : ℝ ↦ |t - x| / weight1D γ₁ t) := by
    simp_rw [div_eq_mul_inv]; exact ((continuous_id.sub continuous_const).abs).mul hcont_w
  have hcont2 : Continuous (fun t : ℝ ↦ (t - x) ^ 2 / weight1D γ₁ t) := by
    simp_rw [div_eq_mul_inv]; exact ((continuous_id.sub continuous_const).pow 2).mul hcont_w
  have hs1 := summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub_div_weight1D ha n γ₁ hx
  have hs2 := summable_baskakovWeight1D_kantorovichCellAvg1D_sq_div_weight1D a n γ₁ hx
  have hsw := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n γ₁ hx
  have hcs : baskakovKantorovich1D a n (fun t ↦ |t - x| / weight1D γ₁ t) x ≤
      Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x) *
        Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x) := by
    refine le_sqrt_mul_of_forall_pos_le
      (baskakovKantorovich1D_nonneg ha n hx fun t ht ↦
        div_nonneg (sq_nonneg _) (weight1D_nonneg γ₁ ht))
      (baskakovKantorovich1D_nonneg ha n hx fun t ht ↦
        inv_nonneg.mpr (weight1D_nonneg γ₁ ht)) fun ε hε ↦ ?_
    have hs2' := summable_baskakovWeight1D_smul hs2 (ε / 2)
    have hsw' := summable_baskakovWeight1D_smul hsw (1 / (2 * ε))
    have hlin : baskakovKantorovich1D a n
        (fun t ↦ (ε / 2) * ((t - x) ^ 2 / weight1D γ₁ t) +
          (1 / (2 * ε)) * (weight1D γ₁ t)⁻¹) x =
        (ε / 2) * baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x +
          (1 / (2 * ε)) * baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x := by
      rw [baskakovKantorovich1D_add a n (fun _ ↦ (hcont2.const_mul _).intervalIntegrable _ _)
        (fun _ ↦ (hcont_w.const_mul _).intervalIntegrable _ _) hs2' hsw',
        baskakovKantorovich1D_smul, baskakovKantorovich1D_smul]
    rw [← hlin]
    refine baskakovKantorovich1D_mono ha n hx (fun _ ↦ hcont1.intervalIntegrable _ _)
      (fun _ ↦ ((hcont2.const_mul _).add (hcont_w.const_mul _)).intervalIntegrable _ _) hs1
      ((hs2'.add hsw').congr fun k ↦ by
        rw [← mul_add, ← kantorovichCellAvg1D_add n k
          ((hcont2.const_mul _).intervalIntegrable _ _)
          ((hcont_w.const_mul _).intervalIntegrable _ _)])
      fun t ht ↦ ?_
    have h_amgm := mul_le_half_eps_sq_add |t - x| 1 hε
    rw [mul_one, sq_abs, one_pow, mul_one] at h_amgm
    have hw : 0 ≤ (weight1D γ₁ t)⁻¹ := inv_nonneg.mpr (weight1D_nonneg γ₁ ht)
    calc
      |t - x| / weight1D γ₁ t = |t - x| * (weight1D γ₁ t)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((ε / 2) * (t - x) ^ 2 + 1 / (2 * ε)) * (weight1D γ₁ t)⁻¹ :=
          mul_le_mul_of_nonneg_right h_amgm hw
      _ = (ε / 2) * ((t - x) ^ 2 / weight1D γ₁ t) + (1 / (2 * ε)) * (weight1D γ₁ t)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  have hw_nonneg : 0 ≤ weight1D γ₁ x := weight1D_nonneg γ₁ hx
  calc
    weight1D γ₁ x * baskakovKantorovich1D a n (fun t ↦ |t - x| / weight1D γ₁ t) x
      ≤ weight1D γ₁ x *
          (Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x) *
            Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x)) :=
        mul_le_mul_of_nonneg_left hcs hw_nonneg
    _ = Real.sqrt (weight1D γ₁ x *
          baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x) *
        Real.sqrt (weight1D γ₁ x *
          baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x) := by
        rw [Real.sqrt_mul hw_nonneg, Real.sqrt_mul hw_nonneg]
        have hsq : Real.sqrt (weight1D γ₁ x) * Real.sqrt (weight1D γ₁ x) = weight1D γ₁ x :=
          Real.mul_self_sqrt hw_nonneg
        calc
          weight1D γ₁ x *
              (Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x) *
                Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x))
            = (Real.sqrt (weight1D γ₁ x) * Real.sqrt (weight1D γ₁ x)) *
                (Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x) *
                  Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x)) := by
                rw [hsq]
          _ = (Real.sqrt (weight1D γ₁ x) *
                Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2 / weight1D γ₁ t) x)) *
              (Real.sqrt (weight1D γ₁ x) *
                Real.sqrt (baskakovKantorovich1D a n (fun t ↦ (weight1D γ₁ t)⁻¹) x)) := by ring
    _ ≤ Real.sqrt (M₂ * (deltaSqBaskakov a n x / ((n : ℝ) + 1))) * Real.sqrt M₁ :=
        mul_le_mul (Real.sqrt_le_sqrt (hM₂ n hx)) (Real.sqrt_le_sqrt (hM₁ n hx))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (M₂ * M₁) * (deltaBaskakov a n x / Real.sqrt ((n : ℝ) + 1)) := by
        rw [Real.sqrt_mul (le_of_lt hM₂_pos),
          Real.sqrt_div (deltaSqBaskakov_nonneg a n x), ← deltaBaskakov_def,
          Real.sqrt_mul (le_of_lt hM₂_pos)]
        ring

private lemma abs_kantorovichCellAvg2D_le_of_isWeightedContinuous {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) (n₁ n₂ k₁ k₂ : ℕ) :
    |kantorovichCellAvg2D n₁ n₂ k₁ k₂ f| ≤
      weightedNorm γ₁ γ₂ f *
        kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹) *
        kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹) := by
  have hcont1 : Continuous (fun u : ℝ ↦ (weight1D γ₁ u)⁻¹) := by
    simp_rw [inv_weight1D]; exact continuous_const.add (continuous_pow γ₁)
  have hcont2 : Continuous (fun v : ℝ ↦ (weight1D γ₂ v)⁻¹) := by
    simp_rw [inv_weight1D]; exact continuous_const.add (continuous_pow γ₂)
  rw [kantorovichCellAvg2D_def, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1))]
  have h_outer := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun v ↦ ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v))
    (cellLeft_le_cellRight n₂ k₂)
  have h_inner : ∀ v ∈ Set.Icc ((k₂ : ℝ) / ((n₂ : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1)),
      |∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v)| ≤
        (weightedNorm γ₁ γ₂ f * (weight1D γ₂ v)⁻¹) *
          ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1),
            (weight1D γ₁ u)⁻¹ := by
    intro v hv
    have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
    have hcont_fv : ContinuousOn (fun u ↦ f (u, v))
        (Set.uIcc ((k₁ : ℝ) / ((n₁ : ℝ) + 1)) (((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1))) := by
      rw [Set.uIcc_of_le (cellLeft_le_cellRight n₁ k₁)]
      refine hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn ?_
      intro u hu
      exact mem_quadrantI.mpr ⟨(cellLeft_nonneg n₁ k₁).trans hu.1, hv0⟩
    refine (intervalIntegral.abs_integral_le_integral_abs (cellLeft_le_cellRight n₁ k₁)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₁ k₁)
      (hcont_fv.abs.intervalIntegrable)
      ((hcont1.const_mul _).intervalIntegrable _ _) fun u hu ↦ ?_
    have hu0 : 0 ≤ u := (cellLeft_nonneg n₁ k₁).trans hu.1
    refine (abs_le_weightedNorm_div_weight2D hf.bounded hu0 hv0).trans_eq ?_
    rw [weight2D_def, div_eq_mul_inv, mul_inv]; ring
  have hcont_abs_inner : ContinuousOn
      (fun v ↦ |∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v)|)
      (Set.uIcc ((k₂ : ℝ) / ((n₂ : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1))) := by
    let ψ : ℝ × ℝ → ℝ := fun p ↦ f (max p.1 0, max p.2 0)
    have hψ : Continuous ψ :=
      hf.continuousOn.comp_continuous
        ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
        (fun p ↦ mem_quadrantI.mpr ⟨le_max_right p.1 0, le_max_right p.2 0⟩)
    let F : ℝ → ℝ → ℝ := fun v u ↦ ψ (u, v)
    have hF : Continuous F.uncurry :=
      hψ.comp (continuous_snd.prodMk continuous_fst)
    have hcont_param : Continuous
        (fun v ↦
          |∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), ψ (u, v)|) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _).abs
    apply hcont_param.continuousOn.congr
    intro v hv
    rw [Set.uIcc_of_le (cellLeft_le_cellRight n₂ k₂)] at hv
    have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (cellLeft_le_cellRight n₁ k₁)] at hu
    have hu0 : 0 ≤ u := (cellLeft_nonneg n₁ k₁).trans hu.1
    dsimp [ψ]
    rw [max_eq_left hu0, max_eq_left hv0]
  have h_int_mono := intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₂ k₂)
    (hcont_abs_inner.intervalIntegrable (μ := volume))
    (((hcont2.const_mul _).mul_const _).intervalIntegrable _ _) h_inner
  refine (mul_le_mul_of_nonneg_left (h_outer.trans h_int_mono) (by positivity)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    kantorovichCellAvg1D_def, kantorovichCellAvg1D_def]
  ring

/-- Pointwise form of Lemma 5 (`\label{l5}`, equations `\label{eq1}`--`\label{eq2}`,
`main.tex` lines 217--234): for every $a \ge 0$ and $\gamma_1, \gamma_2 \in \mathbb{N}$, there
exists $M_3 > 0$ such that
$|K_{n_1,n_2}^a(f; x, y)| \omega_{\gamma_1,\gamma_2}(x, y) \le M_3 \|f\|_{\gamma_1,\gamma_2}$
for all $f \in C_{\gamma_1,\gamma_2}(I)$, $n_1, n_2 \in \mathbb{N}$, and $x, y \ge 0$. -/
theorem abs_baskakovKantorovich2D_mul_weight2D_le {a : ℝ} (ha : 0 ≤ a) (γ₁ γ₂ : ℕ) :
    ∃ M₃ > 0, ∀ {f : ℝ × ℝ → ℝ}, IsWeightedContinuous γ₁ γ₂ f → ∀ n₁ n₂ : ℕ,
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        |baskakovKantorovich2D a n₁ n₂ f x y| * weight2D γ₁ γ₂ x y ≤
          M₃ * weightedNorm γ₁ γ₂ f := by
  rcases weight1D_mul_baskakovKantorovich1D_inv_weight1D_le ha γ₁ with ⟨M₁, hM₁_pos, hM₁⟩
  rcases weight1D_mul_baskakovKantorovich1D_inv_weight1D_le ha γ₂ with ⟨M₂, hM₂_pos, hM₂⟩
  refine ⟨M₁ * M₂, mul_pos hM₁_pos hM₂_pos, fun {f} hf n₁ n₂ {x y} hx hy ↦ ?_⟩
  have hs1 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₁ γ₁ hx
  have hs2 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy
  have hinner_le : ∀ k₁ : ℕ,
      |∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f| ≤
        weightedNorm γ₁ γ₂ f *
          baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y *
          (baskakovWeight1D a n₁ k₁ x *
            kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹)) := fun k₁ ↦ by
    have hpt : ∀ k₂ : ℕ,
        ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖ ≤
          (weightedNorm γ₁ γ₂ f *
            (baskakovWeight1D a n₁ k₁ x *
              kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹))) *
            (baskakovWeight1D a n₂ k₂ y *
              kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹)) := fun k₂ ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy), baskakovWeight2D_def]
      refine (mul_le_mul_of_nonneg_left
        (abs_kantorovichCellAvg2D_le_of_isWeightedContinuous hf n₁ n₂ k₁ k₂)
        (mul_nonneg (baskakovWeight1D_nonneg ha n₁ k₁ hx)
          (baskakovWeight1D_nonneg ha n₂ k₂ hy))).trans_eq (by ring)
    have hnorm : Summable (fun k₂ : ℕ ↦
        ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hs2.mul_left _)
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hnorm).trans
      ((hnorm.tsum_le_tsum hpt (hs2.mul_left _)).trans_eq ?_)
    rw [tsum_mul_left, ← baskakovKantorovich1D_def]; ring
  have houter_le : |baskakovKantorovich2D a n₁ n₂ f x y| ≤
      weightedNorm γ₁ γ₂ f *
        baskakovKantorovich1D a n₁ (fun u ↦ (weight1D γ₁ u)⁻¹) x *
        baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y := by
    rw [baskakovKantorovich2D_def, ← Real.norm_eq_abs]
    have hpt : ∀ k₁ : ℕ,
        ‖∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖ ≤
          (weightedNorm γ₁ γ₂ f *
            baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y) *
            (baskakovWeight1D a n₁ k₁ x *
              kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹)) := fun k₁ ↦ by
      rw [Real.norm_eq_abs]; exact hinner_le k₁
    have hnorm : Summable (fun k₁ : ℕ ↦
        ‖∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hs1.mul_left _)
    refine (norm_tsum_le_tsum_norm hnorm).trans
      ((hnorm.tsum_le_tsum hpt (hs1.mul_left _)).trans_eq ?_)
    rw [tsum_mul_left, ← baskakovKantorovich1D_def]; ring
  refine (mul_le_mul_of_nonneg_right houter_le (weight2D_nonneg γ₁ γ₂ hx hy)).trans ?_
  have hrew : weightedNorm γ₁ γ₂ f *
      baskakovKantorovich1D a n₁ (fun u ↦ (weight1D γ₁ u)⁻¹) x *
      baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y *
      weight2D γ₁ γ₂ x y =
      ((weight1D γ₁ x * baskakovKantorovich1D a n₁ (fun u ↦ (weight1D γ₁ u)⁻¹) x) *
        (weight1D γ₂ y * baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y)) *
        weightedNorm γ₁ γ₂ f := by
    rw [weight2D_def]; ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (hM₁ n₁ hx) (hM₂ n₂ hy) ?_ (le_of_lt hM₁_pos))
    (weightedNorm_nonneg γ₁ γ₂ f)
  exact mul_nonneg (weight1D_nonneg γ₂ hy)
    (baskakovKantorovich1D_nonneg ha n₂ hy fun t ht ↦ inv_nonneg.mpr (weight1D_nonneg γ₂ ht))

/-- Lemma 5 (`\label{l5}`, equation `\label{m0}`, `main.tex` lines 209--235):
for every $a \ge 0$ and $\gamma_1, \gamma_2 \in \mathbb{N}$, there exists $M_3 > 0$ such that
$\|K_{n_1,n_2}^a(f; \cdot, \cdot)\|_{\gamma_1,\gamma_2} \le M_3 \|f\|_{\gamma_1,\gamma_2}$
for every $f \in C_{\gamma_1,\gamma_2}(I)$ and all $n_1, n_2 \in \mathbb{N}$. -/
theorem weightedNorm_baskakovKantorovich2D_le {a : ℝ} (ha : 0 ≤ a) (γ₁ γ₂ : ℕ) :
    ∃ M₃ > 0, ∀ {f : ℝ × ℝ → ℝ}, IsWeightedContinuous γ₁ γ₂ f → ∀ n₁ n₂ : ℕ,
      weightedNorm γ₁ γ₂ (fun p ↦ baskakovKantorovich2D a n₁ n₂ f p.1 p.2) ≤
        M₃ * weightedNorm γ₁ γ₂ f := by
  rcases abs_baskakovKantorovich2D_mul_weight2D_le ha γ₁ γ₂ with ⟨M₃, hM₃_pos, hM₃⟩
  refine ⟨M₃, hM₃_pos, fun {f} hf n₁ n₂ ↦ ?_⟩
  rw [weightedNorm_def]
  refine csSup_le (Set.Nonempty.image _ ⟨(0, 0), zero_mem_quadrantI⟩) ?_
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  rcases mem_quadrantI.mp hxy with ⟨hx, hy⟩
  exact hM₃ hf n₁ n₂ hx hy

end Papers.arxiv_1505_06071

end
