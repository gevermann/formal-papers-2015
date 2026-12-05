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

public import Papers.arxiv_1509_06139.LowerBound

/-!
# Initial Coefficient Bounds for `L_∞ - K_{13}^{(13,13)}`

This module establishes the nonnegativity of the initial coefficients of
`lInfSeries w - kUpperLowerSeries w 13 13 13` needed before the asymptotic Hankel keyhole regime
kicks in:

1. **General vanishing below `w.a + w.b * m`**: `coeff_kUpperLowerSeries_eq_zero_of_lt` shows that
   `[z^n] K_m^{(h,H)}(z) = 0` whenever `H ≤ m` and `n < w.a + w.b * m` (covering `n < 14` for
   `natWeights` and `n < 15` for `binWeights`).
2. **Exact binary lambda calculus DP (`binDPRev`)**: computes `[z^n] L_∞` and
   `[z^n] K_{13}^{(13,13)}` for `binWeights` (`a = c = d = 2, b = 1`) for `n < 65` in pure `ℕ`
   arithmetic and verifies `K_{13,n}^{(13,13)} ≤ L_{∞,n}` for all `n < 65` by `decide`.

## Source correspondence

- Tail positivity prerequisite for Section 6.1 and Section 6.2
  (`arxiv_ver.tex:763-882`).
-/

public section

open PowerSeries

namespace Papers.arxiv_1509_06139

/-! ### Vanishing of `K_m^{(h,H)}` Below `a + b m` -/

/-- For `H ≤ m`, `[z^n] K_m^{(h,H)}(z) = 0` for every `n < w.a + w.b * m`. -/
theorem coeff_kUpperLowerSeries_eq_zero_of_lt {w : SizeWeights} [hw : IsAdmissible w]
    (h : ℕ) {H m : ℕ} (hm : H ≤ m) :
    ∀ {n : ℕ}, n < w.a + w.b * m → coeff n (kUpperLowerSeries w h H m) = 0 := by
  let K := kUpperLowerSeries w h H m
  have hK_eq : K = varTailSeries w m + (X : PowerSeries ℝ) ^ (w.b + w.c) * K +
      (2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w * K)) := by
    have heq := kUpperLowerSeries_eq w h H m
    rw [kUpperLowerSeries_succ_eq w h hm, lUpperLowerSeries_eq_of_le w hm] at heq
    rw [← mul_assoc, ← pow_add, add_comm w.c w.b] at heq
    have hsmul : (2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w * K)) =
        (X : PowerSeries ℝ) ^ w.d * K * lInfSeries w +
          (X : PowerSeries ℝ) ^ w.d * K * lInfSeries w := by
      rw [two_smul]; ring
    rw [hsmul, ← add_assoc]
    exact heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hcoeff := congrArg (coeff n) hK_eq
    rw [map_add, map_add] at hcoeff
    have h1 : coeff n (varTailSeries w m) = 0 := by
      rw [coeff_varTailSeries]
      have hnot : ¬ (w.a + w.b * m ≤ n ∧ w.b ∣ (n - w.a)) := fun hle ↦ by omega
      simp [hnot]
    have h2 : coeff n ((X : PowerSeries ℝ) ^ (w.b + w.c) * K) = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with hbc
      · have hbc_pos : 0 < w.b + w.c := by have := hw.succ_pos; have := hw.abs_pos; omega
        exact ih (n - (w.b + w.c)) (by omega) (by omega)
      · rfl
    have h3 : coeff n ((2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w * K))) = 0 := by
      rw [coeff_smul, smul_eq_mul, coeff_X_pow_mul']
      split_ifs with hd
      · rw [coeff_mul]
        have hsum0 : ∑ ij ∈ Finset.antidiagonal (n - w.d),
            coeff ij.1 (lInfSeries w) * coeff ij.2 K = 0 := by
          refine Finset.sum_eq_zero fun ij hij ↦ ?_
          have hadd := Finset.mem_antidiagonal.mp hij
          rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
          · rcases Nat.eq_zero_or_pos ij.1 with hj0 | hjpos
            · have ha : 0 < w.a := by have := hw.add_pos; omega
              rw [hj0, coeff_zero_lInfSeries_of_a_pos ha, zero_mul]
            · rw [ih ij.2 (by omega) (by omega), mul_zero]
          · rw [ih ij.2 (by omega) (by omega), mul_zero]
        rw [hsum0, mul_zero]
      · rw [mul_zero]
    rw [hcoeff, h1, h2, h3, add_zero, add_zero]

/-- For `natWeights`, `[z^n] (L_∞ - K_{13}^{(13,13)}) ≥ 0` for all `n < 14`. -/
theorem natWeights_tail_coeff_nonneg_lt {n : ℕ} (hn : n < 14) :
    0 ≤ coeff n (lInfSeries natWeights - kUpperLowerSeries natWeights 13 13 13) := by
  have hk0 : coeff n (kUpperLowerSeries natWeights 13 13 13) = 0 :=
    coeff_kUpperLowerSeries_eq_zero_of_lt 13 (le_refl 13) (by simpa using hn)
  rw [map_sub, hk0, sub_zero]
  exact coeff_nonneg _ n

/-- For `binWeights`, `[z^n] (L_∞ - K_{13}^{(13,13)}) ≥ 0` for all `n < 15`. -/
theorem binWeights_tail_coeff_nonneg_lt {n : ℕ} (hn : n < 15) :
    0 ≤ coeff n (lInfSeries binWeights - kUpperLowerSeries binWeights 13 13 13) := by
  have hk0 : coeff n (kUpperLowerSeries binWeights 13 13 13) = 0 :=
    coeff_kUpperLowerSeries_eq_zero_of_lt 13 (le_refl 13) (by simpa using hn)
  rw [map_sub, hk0, sub_zero]
  exact coeff_nonneg _ n

/-! ### Exact `ℕ` Dynamic Programming for `binWeights` (`n < 65`) -/

private def binStep (n : ℕ) (rev : List (ℕ × ℕ)) : ℕ × ℕ :=
  let Lprev := ((rev.drop 1).head?.map Prod.fst).getD 0
  let Kprev := ((rev.drop 2).head?.map Prod.snd).getD 0
  let ts := rev.drop 1
  let convL := (List.zipWith (fun p q ↦ p.1 * q.1) ts.reverse ts).sum
  let convK := (List.zipWith (fun p q ↦ p.1 * q.2) ts.reverse ts).sum
  let Ln := (if 2 ≤ n then 1 else 0) + (if 2 ≤ n then Lprev else 0) +
    (if 2 ≤ n then convL else 0)
  let Kn := (if 15 ≤ n then 1 else 0) + (if 3 ≤ n then Kprev else 0) +
    (if 2 ≤ n then 2 * convK else 0)
  (Ln, Kn)

private def binDPRev : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    let prev := binDPRev n
    binStep n prev :: prev

private lemma sum_map_list_range (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ih, Finset.sum_range_succ]

private lemma coeff_lInfSeries_binWeights_eq (n : ℕ) :
    lInfCount binWeights n =
      (if 2 ≤ n then 1 else 0) + (if 2 ≤ n then lInfCount binWeights (n - 2) else 0) +
        (if 2 ≤ n then
          ∑ j ∈ Finset.range (n - 1), lInfCount binWeights j * lInfCount binWeights (n - 2 - j)
        else 0) := by
  have heq := congrArg (coeff n) (lInfSeries_eq binWeights)
  rw [map_add, map_add, coeff_lInfSeries, coeff_varSeries, coeff_X_pow_mul',
    coeff_X_pow_mul'] at heq
  simp only [binWeights_a, binWeights_b, binWeights_c, binWeights_d, Nat.one_dvd, and_true]
    at heq
  have h1 : (if 2 ≤ n then 1 else (0 : ℝ)) = ((if 2 ≤ n then 1 else 0 : ℕ) : ℝ) := by
    split_ifs <;> simp
  have h2 : (if 2 ≤ n then coeff (n - 2) (lInfSeries binWeights) else 0) =
      ((if 2 ≤ n then lInfCount binWeights (n - 2) else 0 : ℕ) : ℝ) := by
    split_ifs <;> simp
  have h3 : (if 2 ≤ n then coeff (n - 2) (lInfSeries binWeights ^ 2) else 0) =
      ((if 2 ≤ n then
        ∑ j ∈ Finset.range (n - 1), lInfCount binWeights j * lInfCount binWeights (n - 2 - j)
      else 0 : ℕ) : ℝ) := by
    split_ifs with hn
    · rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ coeff x (lInfSeries binWeights) * coeff y (lInfSeries binWeights)),
        Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    · simp
  rw [h1, h2, h3] at heq
  exact_mod_cast heq

private lemma coeff_kUpperLower_binWeights_eq (n : ℕ) :
    kUpperLowerCount binWeights 13 13 13 n =
      (if 15 ≤ n then 1 else 0) +
        (if 3 ≤ n then kUpperLowerCount binWeights 13 13 13 (n - 3) else 0) +
        (if 2 ≤ n then
          2 * ∑ j ∈ Finset.range (n - 1),
            lInfCount binWeights j * kUpperLowerCount binWeights 13 13 13 (n - 2 - j)
        else 0) := by
  let K := kUpperLowerSeries binWeights 13 13 13
  have hK_eq : K = varTailSeries binWeights 13 + (X : PowerSeries ℝ) ^ 3 * K +
      (2 : ℝ) • ((X : PowerSeries ℝ) ^ 2 * (lInfSeries binWeights * K)) := by
    have heq := kUpperLowerSeries_eq binWeights 13 13 13
    rw [kUpperLowerSeries_succ_eq binWeights 13 (le_refl 13),
      lUpperLowerSeries_eq_of_le binWeights (le_refl 13)] at heq
    simp only [binWeights_b, binWeights_c, binWeights_d] at heq
    rw [← mul_assoc, ← pow_add, show 2 + 1 = 3 by rfl] at heq
    have hsmul : (2 : ℝ) • ((X : PowerSeries ℝ) ^ 2 * (lInfSeries binWeights * K)) =
        (X : PowerSeries ℝ) ^ 2 * K * lInfSeries binWeights +
          (X : PowerSeries ℝ) ^ 2 * K * lInfSeries binWeights := by
      rw [two_smul]; ring
    rw [hsmul, ← add_assoc]
    exact heq
  have heq := congrArg (coeff n) hK_eq
  rw [map_add, map_add, coeff_kUpperLowerSeries, coeff_varTailSeries, coeff_X_pow_mul',
    coeff_smul, smul_eq_mul, coeff_X_pow_mul'] at heq
  simp only [binWeights_a, binWeights_b, Nat.one_dvd, and_true] at heq
  have h1 : (if 15 ≤ n then 1 else (0 : ℝ)) = ((if 15 ≤ n then 1 else 0 : ℕ) : ℝ) := by
    split_ifs <;> simp
  have h2 : (if 3 ≤ n then coeff (n - 3) K else 0) =
      ((if 3 ≤ n then kUpperLowerCount binWeights 13 13 13 (n - 3) else 0 : ℕ) : ℝ) := by
    split_ifs <;> simp [K]
  have h3 : (2 : ℝ) * (if 2 ≤ n then coeff (n - 2) (lInfSeries binWeights * K) else 0) =
      ((if 2 ≤ n then
        2 * ∑ j ∈ Finset.range (n - 1),
          lInfCount binWeights j * kUpperLowerCount binWeights 13 13 13 (n - 2 - j)
      else 0 : ℕ) : ℝ) := by
    split_ifs with hn
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ coeff x (lInfSeries binWeights) * coeff y K),
        Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [K]
    · simp
  rw [h1, h2, h3] at heq
  exact_mod_cast heq

private lemma drop_one_reverse_range (n : ℕ) (hn : 2 ≤ n) :
    (List.range n).reverse.drop 1 = (List.range (n - 1)).reverse := by
  have h : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.drop_succ_cons, List.drop_zero]

private lemma drop_two_reverse_range (n : ℕ) (hn : 3 ≤ n) :
    (List.range n).reverse.drop 2 = (List.range (n - 2)).reverse := by
  have h1 : (List.range n).reverse.drop 2 = ((List.range n).reverse.drop 1).drop 1 := by
    rw [List.drop_drop]
  rw [h1, drop_one_reverse_range n (by omega), drop_one_reverse_range (n - 1) (by omega),
    show n - 1 - 1 = n - 2 by omega]

private lemma zipWith_map_map_sum {α β : Type*} (g : α → α → ℕ) (f₁ f₂ : β → α) (l₁ l₂ : List β) :
    List.zipWith g (l₁.map f₁) (l₂.map f₂) =
      List.zipWith (fun x y ↦ g (f₁ x) (f₂ y)) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp [ih]

private lemma zipWith_range_reverse_range (m : ℕ) (h : ℕ → ℕ → ℕ) :
    (List.zipWith h (List.range m) (List.range m).reverse).sum =
      ∑ j ∈ Finset.range m, h j (m - 1 - j) := by
  have hlen : (List.range m).length = (List.range m).reverse.length := by simp
  have heq : List.zipWith h (List.range m) (List.range m).reverse =
      (List.range m).map fun j ↦ h j (m - 1 - j) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.length_zipWith, List.length_range, List.length_reverse, min_self] at hi1
    simp only [List.getElem_zipWith, List.getElem_range, List.getElem_reverse,
      List.length_range, List.getElem_map]
  rw [heq, sum_map_list_range]

private lemma binDPRev_eq (n : ℕ) :
    binDPRev n = (List.range n).reverse.map fun k ↦
      (lInfCount binWeights k, kUpperLowerCount binWeights 13 13 13 k) := by
  let f : ℕ → ℕ × ℕ := fun k ↦ (lInfCount binWeights k, kUpperLowerCount binWeights 13 13 13 k)
  change binDPRev n = (List.range n).reverse.map f
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binDPRev, ih, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons]
    congr 1
    dsimp only [binStep]
    have hLprev : (if 2 ≤ n then
        ((((List.range n).reverse.map f).drop 1).head?.map Prod.fst).getD 0 else 0) =
        if 2 ≤ n then lInfCount binWeights (n - 2) else 0 := by
      split_ifs with hn
      · rw [← List.map_drop, drop_one_reverse_range n hn]
        have h2 : n - 1 = (n - 2) + 1 := by omega
        rw [h2, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons]
        rfl
      · rfl
    have hKprev : (if 3 ≤ n then
        ((((List.range n).reverse.map f).drop 2).head?.map Prod.snd).getD 0 else 0) =
        if 3 ≤ n then kUpperLowerCount binWeights 13 13 13 (n - 3) else 0 := by
      split_ifs with hn
      · rw [← List.map_drop, drop_two_reverse_range n hn]
        have h3 : n - 2 = (n - 3) + 1 := by omega
        rw [h3, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons]
        rfl
      · rfl
    have hconvL : (if 2 ≤ n then
        (List.zipWith (fun p q ↦ p.1 * q.1)
          (((List.range n).reverse.map f).drop 1).reverse
          (((List.range n).reverse.map f).drop 1)).sum else 0) =
        if 2 ≤ n then
          ∑ j ∈ Finset.range (n - 1), lInfCount binWeights j * lInfCount binWeights (n - 2 - j)
        else 0 := by
      split_ifs with hn
      · rw [← List.map_drop, drop_one_reverse_range n hn, ← List.map_reverse,
          List.reverse_reverse, zipWith_map_map_sum, zipWith_range_reverse_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show n - 1 - 1 - j = n - 2 - j by omega]
      · rfl
    have hconvK : (if 2 ≤ n then
        2 * (List.zipWith (fun p q ↦ p.1 * q.2)
          (((List.range n).reverse.map f).drop 1).reverse
          (((List.range n).reverse.map f).drop 1)).sum else 0) =
        if 2 ≤ n then
          2 * ∑ j ∈ Finset.range (n - 1),
            lInfCount binWeights j * kUpperLowerCount binWeights 13 13 13 (n - 2 - j)
        else 0 := by
      split_ifs with hn
      · congr 1
        rw [← List.map_drop, drop_one_reverse_range n hn, ← List.map_reverse,
          List.reverse_reverse, zipWith_map_map_sum, zipWith_range_reverse_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show n - 1 - 1 - j = n - 2 - j by omega]
      · rfl
    ext
    · dsimp only [f]
      rw [hLprev, hconvL, coeff_lInfSeries_binWeights_eq n]
    · dsimp only [f]
      rw [hKprev, hconvK, coeff_kUpperLower_binWeights_eq n]

private def binTableRev : List (ℕ × ℕ) :=
  [ (11091822745949033, 9388973962163), (5782496157167335, 4864854847951),
    (3015717927623875, 2521447930494), (1573360843277758, 1307290929394),
    (821184564281143, 678003226896), (428770567743039, 351760842327),
    (223973997631968, 182561749789), (117044722358490, 94786244135),
    (61194214259974, 49230789090), (32008141660135, 25581290926),
    (16750724260776, 13297592564), (8770169393258, 6915827409),
    (4594391375601, 3598220337), (2408008453509, 1873207687),
    (1262878091152, 975576308), (662646041812, 508435710),
    (347944638446, 265086226), (182792558075, 138324311),
    (96108150292, 72206411), (50556677634, 37730911),
    (26620080576, 19722322), (14023075765, 10322428),
    (7395529009, 5403702), (3901829718, 2833577),
    (2061428697, 1485823), (1089395667, 780879),
    (576707409, 410224), (305314162, 216180),
    (161996298, 113802), (85926575, 60173),
    (45711211, 31749), (24295796, 16859),
    (12964449, 8918), (6905523, 4762),
    (3698247, 2526), (1974266, 1359),
    (1061969, 723), (568191, 393),
    (307294, 210), (164766, 116),
    (89721, 62), (48197, 35),
    (26477, 19), (14242, 11),
    (7915, 6), (4259, 4),
    (2404, 2), (1292, 1),
    (745, 1), (399, 1),
    (237, 0), (126, 0),
    (78, 0), (41, 0),
    (27, 0), (14, 0),
    (10, 0), (5, 0),
    (4, 0), (2, 0),
    (2, 0), (1, 0),
    (1, 0), (0, 0),
    (0, 0) ]

private def binTableValid : Bool :=
  (List.range 65).all fun k ↦
    decide (binStep k (binTableRev.drop (65 - k)) :: binTableRev.drop (65 - k) =
      binTableRev.drop (65 - (k + 1)))

private lemma binTableValid_eq : binTableValid = true := by decide

private lemma binTable_all_le : binTableRev.all (fun p ↦ decide (p.2 ≤ p.1)) = true := by decide

private lemma binDPRev_eq_drop : ∀ k ≤ 65, binDPRev k = binTableRev.drop (65 - k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk65 : k < 65 := by omega
    have hstep : binStep k (binTableRev.drop (65 - k)) :: binTableRev.drop (65 - k) =
        binTableRev.drop (65 - (k + 1)) := by
      have hall := List.all_eq_true.mp binTableValid_eq
      exact of_decide_eq_true (hall k (List.mem_range.mpr hk65))
    rw [binDPRev, ih hk65.le, hstep]

private lemma binDPRev_all_le : (binDPRev 65).all (fun p ↦ decide (p.2 ≤ p.1)) = true := by
  rw [binDPRev_eq_drop 65 (le_refl 65), Nat.sub_self, List.drop_zero]
  exact binTable_all_le

/-- For `binWeights`, `[z^n] (L_∞ - K_{13}^{(13,13)}) ≥ 0` for all `n < 65`. -/
theorem binWeights_tail_coeff_nonneg_lt_65 {n : ℕ} (hn : n < 65) :
    0 ≤ coeff n (lInfSeries binWeights - kUpperLowerSeries binWeights 13 13 13) := by
  have hall := List.all_eq_true.mp binDPRev_all_le
  rw [binDPRev_eq 65] at hall
  have hmem : (lInfCount binWeights n, kUpperLowerCount binWeights 13 13 13 n) ∈
      (List.range 65).reverse.map (fun k ↦
        (lInfCount binWeights k, kUpperLowerCount binWeights 13 13 13 k)) :=
    List.mem_map.mpr ⟨n, List.mem_reverse.mpr (List.mem_range.mpr hn), rfl⟩
  have hle_nat : kUpperLowerCount binWeights 13 13 13 n ≤ lInfCount binWeights n :=
    of_decide_eq_true (hall _ hmem)
  rw [map_sub, coeff_lInfSeries, coeff_kUpperLowerSeries]
  have hle_r : (kUpperLowerCount binWeights 13 13 13 n : ℝ) ≤ (lInfCount binWeights n : ℝ) :=
    Nat.cast_le.mpr hle_nat
  linarith

end Papers.arxiv_1509_06139
