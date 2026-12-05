module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Li, Xiang-Gen Xia, Wenjie Wang,
   Wei Wang, "A Robust Generalized Chinese Remainder Theorem for Two Integers", arXiv:1510.03277
   (v1), https://arxiv.org/abs/1510.03277v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1510_03277.Defs
public import Papers.arxiv_1510_03277.DynamicRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary and Quotient-Reduction Counterexamples and Standing Non-Vacuity

Formalizes boundary/reduction counterexample disproofs for the literal unguarded statement of
Theorem 2 (Equation `(44)`) over `[0, M d)`, the literal unreduced Step 5–7
quotient equality (Equation `(39)`), and joint non-vacuity of the repaired standing
assumptions from `arXiv:1510.03277v1` (Li, Xia, Wang, Wang, 2015) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1510_03277.standing_hypotheses_nonvacuous`: joint non-vacuity of the
  repaired standing assumptions (`3 ≤ K`, `3 ≤ S.m 0`, `N 0 ≠ N 1`,
  `S.M ≤ N l < S.M * (d - 1)`) witnessed by `example1Moduli` and `![1098, 1898]`.
- `Papers.arxiv_1510_03277.repaired_scaled_hypotheses_nonvacuous`: full joint non-vacuity
  for `th_n_estimate_repaired_scaled`, including `dynamicRange`, unordered remainder selection
  `rTilde`, and non-trivial `0 < τ < M / 8`.
- `Papers.arxiv_1510_03277.literal_th_n_estimate_false_upper`: disproof of literal
  Theorem 2 at the upper boundary $Q_2 = d - 1$ with $\tau = 0$
  (`N = ![1, 2199]`, `Δr = 0`), where `robustEstimate` yields `(2099 / 3, 4501 / 3)`.
- `Papers.arxiv_1510_03277.literal_th_n_estimate_false_lower`: disproof of literal
  Theorem 2 at the lower boundary $Q_1 = 0$ (`N = ![1, 2102]`,
  `Δr = -3`, `τ = 3 < 100 / 8`), where Step 6 admits no pair in `[0, d)` and
  `robustEstimate` yields `(99, 98)`.
- `Papers.arxiv_1510_03277.literal_th_n_estimate_not_universal`: universal negation of the
  literal `[0, D_2(\mathcal{M}))` bound of Theorem 2.
- `Papers.arxiv_1510_03277.literal_step5_unreduced_false`: disproof of the unreduced
  Step 5–7 equality `\hat q_{l,k_i} = \langle \hat Q_l \rangle_{m_{k_i}}` inside
  `[M, M * (d - 1))` with $\tau = 0$ (`N = ![299, 1001]`, `Δr = 0`).

## Source correspondence

- `GCRT_one_cloumn.tex`, Section 4, Steps 5–7 (Equations `(33)`, `(35)`,
  `(39)`), and Theorem 2 (Equation `(44)`).
-/

namespace Papers.arxiv_1510_03277

public section

/-! ### Reusable Helpers for `M = 100`, `K = 3` Counterexample Evaluations -/

private lemma realMod_100 {x r : ℝ} (q : ℤ) (hx : x - (q : ℝ) * 100 = r)
    (hr0 : 0 ≤ r) (hr1 : r < 100) : realMod x 100 = r := by
  rw [realMod_def]
  have hfl : ⌊x / 100⌋ = q := by
    rw [Int.floor_eq_iff, le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith
  rw [hfl, ← hx]

private lemma not_exists_int_mul_100 {d : ℝ} (q : ℤ) (hlo : (q : ℝ) * 100 < d)
    (hhi : d < ((q + 1 : ℤ) : ℝ) * 100) : ¬ ∃ z : ℤ, d = (z : ℝ) * 100 := by
  rintro ⟨z, rfl⟩
  have h1 : (q : ℝ) < (z : ℝ) := by linarith
  have h2 : (z : ℝ) < ((q + 1 : ℤ) : ℝ) := by linarith
  have hz1 : q < z := Int.cast_lt.mp h1
  have hz2 : z < q + 1 := Int.cast_lt.mp h2
  omega

private lemma circDist_100_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a ∧ a < 100)
    (hb : 0 ≤ b ∧ b < 100) : circDist 100 a b = 0 ↔ a = b := by
  rw [circDist_eq_zero_iff (by norm_num : (0 : ℝ) < 100)]
  constructor
  · rintro ⟨z, hz⟩
    have hlt1 : ((-1 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
    have hlt2 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hz1 : (-1 : ℤ) < z := Int.cast_lt.mp hlt1
    have hz2 : z < 1 := Int.cast_lt.mp hlt2
    obtain rfl : z = 0 := by omega
    simp only [Int.cast_zero, zero_mul] at hz
    linarith
  · intro h; subst h; exact ⟨0, by simp⟩

private lemma splitIndex_100_pair {rTilde : Fin 2 → Fin 3 → ℝ} {a b : ℝ}
    (hs : sortedCommonRem 100 rTilde = ![a, a, a, b, b, b]) :
    splitIndex (by decide : 0 < 3) 100 rTilde = ⟨2, by decide⟩ := by
  rw [splitIndex_def]
  dsimp only
  split_ifs with h
  · have hsp : 100 / 2 < pairedGap 100 ![a, a, a, b, b, b] (Classical.choose h) := by
      simpa [hs] using Classical.choose_spec h
    rw [pairedGap_def] at hsp
    generalize hc : Classical.choose h = c at hsp ⊢
    fin_cases c
    · simp [gapD_def] at hsp; norm_num at hsp
    · simp [gapD_def] at hsp; norm_num at hsp
    · rfl
  · exfalso
    refine h ⟨⟨2, by decide⟩, ?_⟩
    rw [hs, pairedGap_def, gapD_def, gapD_def]
    simp; linarith

private lemma cluster1_100_pair {rTilde : Fin 2 → Fin 3 → ℝ} {a b : ℝ}
    (hs : sortedCommonRem 100 rTilde = ![a, a, a, b, b, b]) :
    cluster1 (by decide : 0 < 3) 100 rTilde = ![b, b, b] := by
  ext j; simp only [cluster1_def, splitIndex_100_pair hs, hs]; fin_cases j <;> rfl

private lemma cluster2_100_pair {rTilde : Fin 2 → Fin 3 → ℝ} {a b : ℝ}
    (hs : sortedCommonRem 100 rTilde = ![a, a, a, b, b, b]) :
    cluster2 (by decide : 0 < 3) 100 rTilde = ![a, a, a] := by
  ext j; simp only [cluster2_def, splitIndex_100_pair hs, hs]; fin_cases j <;> simp

private lemma omegaBar_100_pair_gt {rTilde : Fin 2 → Fin 3 → ℝ} {a b : ℝ}
    (hs : sortedCommonRem 100 rTilde = ![a, a, a, b, b, b]) (hba : 50 < b - a) :
    shiftedCluster1 (by decide : 0 < 3) 100 rTilde = ![b - 100, b - 100, b - 100] ∧
      omegaBar (by decide : 0 < 3) 100 rTilde 0 = b - 100 ∧
      omegaBar (by decide : 0 < 3) 100 rTilde 1 = a := by
  have hsh : shiftedCluster1 (by decide : 0 < 3) 100 rTilde = ![b - 100, b - 100, b - 100] := by
    ext j
    rw [shiftedCluster1_def, cluster1_100_pair hs, cluster2_100_pair hs]
    dsimp only
    split_ifs with h
    · exfalso; norm_num at h; linarith
    · fin_cases j <;> rfl
  refine ⟨hsh, ?_, ?_⟩
  · rw [omegaBar_zero, hsh, Fin.sum_univ_three]
    change ((b - 100) + (b - 100) + (b - 100)) / ((3 : ℕ) : ℝ) = b - 100; norm_num; ring
  · rw [omegaBar_one, cluster2_100_pair hs, Fin.sum_univ_three]
    change (a + a + a) / ((3 : ℕ) : ℝ) = a; norm_num; ring

private lemma omegaBar_100_pair_le {rTilde : Fin 2 → Fin 3 → ℝ} {a b : ℝ}
    (hs : sortedCommonRem 100 rTilde = ![a, a, a, b, b, b]) (hba : b - a ≤ 50) :
    shiftedCluster1 (by decide : 0 < 3) 100 rTilde = ![b, b, b] ∧
      omegaBar (by decide : 0 < 3) 100 rTilde 0 = b ∧
      omegaBar (by decide : 0 < 3) 100 rTilde 1 = a := by
  have hsh : shiftedCluster1 (by decide : 0 < 3) 100 rTilde = ![b, b, b] := by
    ext j
    rw [shiftedCluster1_def, cluster1_100_pair hs, cluster2_100_pair hs]
    dsimp only
    split_ifs with h
    · fin_cases j <;> rfl
    · exfalso; norm_num at h; linarith
  refine ⟨hsh, ?_, ?_⟩
  · rw [omegaBar_zero, hsh, Fin.sum_univ_three]
    change (b + b + b) / ((3 : ℕ) : ℝ) = b; norm_num; ring
  · rw [omegaBar_one, cluster2_100_pair hs, Fin.sum_univ_three]
    change (a + a + a) / ((3 : ℕ) : ℝ) = a; norm_num; ring

private lemma realMod_100_matrix (v r : Fin 2 → Fin 3 → ℝ) (q : Fin 2 → Fin 3 → ℤ)
    (hx : ∀ l k, v l k - (q l k : ℝ) * 100 = r l k)
    (hr : ∀ l k, 0 ≤ r l k ∧ r l k < 100) :
    ∀ l k, realMod (v l k) 100 = r l k :=
  fun l k ↦ realMod_100 (q l k) (hx l k) (hr l k).1 (hr l k).2

private lemma flatCommonRem_100_matrix {rTilde r : Fin 2 → Fin 3 → ℝ}
    (hrm : ∀ l k, realMod (rTilde l k) 100 = r l k) :
    flatCommonRem 100 rTilde = ![r 0 0, r 0 1, r 0 2, r 1 0, r 1 1, r 1 2] := by
  ext i; rw [flatCommonRem_def]; fin_cases i <;> exact hrm _ _

private lemma sortedCommonRem_100_id {rTilde : Fin 2 → Fin 3 → ℝ} {a b : ℝ}
    (hflat : flatCommonRem 100 rTilde = ![a, a, a, b, b, b]) (hab : a ≤ b) :
    sortedCommonRem 100 rTilde = ![a, a, a, b, b, b] := by
  have hmono : Monotone (flatCommonRem 100 rTilde ∘ ⇑(Equiv.refl (Fin 6))) := by
    rw [Equiv.coe_refl, Function.comp_id, hflat]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hsort := Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  rw [sortedCommonRem_def, ← hsort, Equiv.coe_refl, Function.comp_id, hflat]

private lemma clusterChoice_100_99_zero {rTilde : Fin 2 → Fin 3 → ℝ}
    (hc1 : cluster1 (by decide : 0 < 3) 100 rTilde = ![99, 99, 99])
    {l : Fin 2} {k : Fin 3} (hrm : realMod (rTilde l k) 100 = 99) :
    clusterChoice (by decide : 0 < 3) 100 rTilde l k = 0 := by
  rw [clusterChoice_def, hc1]
  dsimp only
  split_ifs with h
  · rfl
  · exfalso
    exact h ⟨0, by
      change circDist 100 (realMod (rTilde l k) 100) 99 = 0
      rw [hrm, circDist_100_eq_zero_iff ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]⟩

private lemma clusterChoice_100_99_one {rTilde : Fin 2 → Fin 3 → ℝ}
    (hc1 : cluster1 (by decide : 0 < 3) 100 rTilde = ![99, 99, 99])
    {l : Fin 2} {k : Fin 3} {r : ℝ} (hrm : realMod (rTilde l k) 100 = r)
    (hr0 : 0 ≤ r) (hr1 : r < 100) (hr99 : r ≠ 99) :
    clusterChoice (by decide : 0 < 3) 100 rTilde l k = 1 := by
  rw [clusterChoice_def, hc1]
  dsimp only
  split_ifs with h
  · exfalso
    rcases h with ⟨j, hj⟩
    rw [hrm, circDist_100_eq_zero_iff ⟨hr0, hr1⟩] at hj
    · fin_cases j <;> exact hr99 hj
    · fin_cases j <;> exact ⟨by norm_num, by norm_num⟩
  · rfl

private lemma estQuotient_100_99 {rTilde r : Fin 2 → Fin 3 → ℝ}
    {w0 w1 : ℝ} {q : Fin 2 → Fin 3 → ℤ}
    (hrm : ∀ l k, realMod (rTilde l k) 100 = r l k)
    (hc1 : cluster1 (by decide : 0 < 3) 100 rTilde = ![99, 99, 99])
    (hob0 : omegaBar (by decide : 0 < 3) 100 rTilde 0 = w0)
    (hob1 : omegaBar (by decide : 0 < 3) 100 rTilde 1 = w1)
    (hr_b : ∀ l k, 0 ≤ r l k ∧ r l k < 100)
    (hq : ∀ l k, (q l k : ℝ) - 1 / 2 ≤
        (rTilde l k - (if r l k = 99 then w0 else w1)) / 100 ∧
      (rTilde l k - (if r l k = 99 then w0 else w1)) / 100 < (q l k : ℝ) + 1 / 2)
    (l : Fin 2) (k : Fin 3) :
    estQuotient (by decide : 0 < 3) 100 rTilde l k = q l k := by
  rw [estQuotient_def]
  by_cases hr99 : r l k = 99
  · rw [clusterChoice_100_99_zero hc1 ((hrm l k).trans hr99), hob0]
    have hqlk := hq l k
    split_ifs at hqlk
    exact round_eq_iff.mpr hqlk
  · rw [clusterChoice_100_99_one hc1 (hrm l k) (hr_b l k).1 (hr_b l k).2 hr99, hob1]
    have hqlk := hq l k
    split_ifs at hqlk
    exact round_eq_iff.mpr hqlk

/-! ### Joint Non-Vacuity of Repaired Standing Assumptions -/

/-- Joint non-vacuity of the repaired standing assumptions: there exist $K \ge 3$, a
scaled modulus system $S$ with $m_0 \ge 3$, and distinct integers $N_0, N_1 \in [M, M(d - 1))$,
witnessed by `example1Moduli` ($M = 100$, $m = (3, 5, 7)$, $d = 22$) and `![1098, 1898]`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (K : ℕ) (_ : 3 ≤ K) (S : ScaledModuli K) (N : Fin 2 → ℕ),
      3 ≤ S.m ⟨0, by omega⟩ ∧
      N 0 ≠ N 1 ∧
      S.M ≤ N 0 ∧ N 0 < S.M * (coprimeDynamicRange K S.m - 1) ∧
      S.M ≤ N 1 ∧ N 1 < S.M * (coprimeDynamicRange K S.m - 1) := by
  refine ⟨3, le_rfl, example1Moduli, ![1098, 1898], ?_⟩
  have hd : coprimeDynamicRange 3 example1Moduli.m = 22 := by
    rw [example1Moduli_m, example1_coprimeDynamicRange]
  rw [hd, example1Moduli_M, example1Moduli_m]
  decide

/-! ### Upper Boundary Disproof (`N = ![1, 2199]`, `Δr = 0`, `τ = 0`) -/

private noncomputable def upperRTilde : Fin 2 → Fin 3 → ℝ :=
  fun l k ↦ (((![1, 2199] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ)

private lemma upperRTilde_eq :
    upperRTilde = (![![1, 1, 1], ![99, 199, 99]] : Fin 2 → Fin 3 → ℝ) := by
  ext l k
  simp only [upperRTilde, ScaledModuli.scaledMod_def, example1Moduli_M, example1Moduli_m]
  fin_cases l <;> fin_cases k <;> norm_num

private lemma upper_realMod :
    ∀ l k, realMod (upperRTilde l k) 100 =
      (![![1, 1, 1], ![99, 99, 99]] : Fin 2 → Fin 3 → ℝ) l k := by
  rw [upperRTilde_eq]
  exact realMod_100_matrix _ _ ![![0, 0, 0], ![0, 1, 0]]
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)

private lemma upper_sortedCommonRem :
    sortedCommonRem 100 upperRTilde = ![1, 1, 1, 99, 99, 99] :=
  sortedCommonRem_100_id (flatCommonRem_100_matrix upper_realMod) (by norm_num)

private lemma upper_estQuotient (l : Fin 2) (k : Fin 3) :
    estQuotient (by decide : 0 < 3) 100 upperRTilde l k =
      (![![0, 0, 0], ![1, 2, 1]] : Fin 2 → Fin 3 → ℤ) l k := by
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_gt upper_sortedCommonRem (by norm_num)
  refine estQuotient_100_99 upper_realMod (cluster1_100_pair upper_sortedCommonRem)
    hob0 hob1 (fun l' k' ↦ by fin_cases l' <;> fin_cases k' <;> norm_num) (fun l' k' ↦ ?_) l k
  rw [upperRTilde_eq]
  fin_cases l' <;> fin_cases k' <;> simp; norm_num

private lemma upper_reconstructCoprimePair :
    reconstructCoprimePair example1Moduli.m
      (estQuotientResidueSets (by decide : 0 < 3) example1Moduli upperRTilde) = (7, 15) := by
  have hR : ∀ k : Fin 3,
      estQuotientResidueSets (by decide : 0 < 3) example1Moduli upperRTilde k =
        residuePair (example1Moduli.m k) 7 15 := fun k ↦ by
    rw [estQuotientResidueSets_def, example1Moduli_M, Nat.cast_ofNat, example1Moduli_m]
    fin_cases k <;> simp only [upper_estQuotient, residuePair_def, residueSet_def] <;> decide
  exact reconstructCoprimePair_unique (by decide : 2 ≤ 3) example1Moduli.m_strictMono
    example1Moduli.m_gt_one example1Moduli.m_pairwise_coprime (by decide)
    (by decide) (by rw [example1Moduli_m, example1_coprimeDynamicRange]; decide) hR

private lemma upper_robustEstimate_eq :
    robustEstimate (by decide : 0 < 3) example1Moduli upperRTilde = (2099 / 3, 4501 / 3) := by
  obtain ⟨hsh, _, _⟩ := omegaBar_100_pair_gt upper_sortedCommonRem (by norm_num)
  have hcl2 := cluster2_100_pair upper_sortedCommonRem
  rw [robustEstimate_def]; dsimp only; rw [upper_reconstructCoprimePair]
  split_ifs with hq
  · norm_num at hq
  · have hM : (example1Moduli.M : ℝ) = 100 := by simp
    have hcomb : ∀ i : Fin 6, combinedCluster (by decide : 0 < 3) 100 upperRTilde i =
        (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) i := fun i ↦ by
      rw [combinedCluster_def]; fin_cases i <;> simp [hsh, hcl2] <;> norm_num
    have hvals : ∀ z : Fin 6, (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) z = -1 ∨
        (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) z = 1 := fun z ↦ by fin_cases z <;> simp
    have hpick : ∀ (x' y : ℝ) {x : ℝ}, x = x' →
        (∀ z : Fin 6, circDist 100 x' ((![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) z) = 0 →
          (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) z = y) →
        (∃ i : Fin 6, circDist 100 x'
          (combinedCluster (by decide : 0 < 3) 100 upperRTilde i) = 0) →
        (if h : ∃ i : Fin 6,
            circDist 100 x (combinedCluster (by decide : 0 < 3) 100 upperRTilde i) = 0 then
          combinedCluster (by decide : 0 < 3) 100 upperRTilde (Classical.choose h) else 0) =
            y := by
      rintro x' y x rfl huniq hex
      rw [dite_eq_left_of_eq_true (eq_true hex), hcomb]
      exact huniq (Classical.choose hex) (by simpa [hcomb] using Classical.choose_spec hex)
    have hu : ∀ x y : ℝ, ((x = 99 ∨ x = 199) ∧ y = -1) ∨ (x = 1 ∧ y = 1) →
        ∀ z : Fin 6, circDist 100 x ((![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) z) = 0 →
          (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) z = y := fun x y hxy z hz ↦ by
      rw [circDist_eq_zero_iff (by norm_num : (0 : ℝ) < 100)] at hz
      rcases hvals z with hv | hv <;> rcases hxy with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hv | (rw [hv] at hz; exfalso)
      · exact not_exists_int_mul_100 0 (by norm_num) (by norm_num) hz
      · exact not_exists_int_mul_100 0 (by norm_num) (by norm_num) hz
      · exact not_exists_int_mul_100 1 (by norm_num) (by norm_num) hz
    have hex : ∀ (x : ℝ) (i : Fin 6) (z : ℤ),
        x - (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) i = (z : ℝ) * 100 →
        ∃ j : Fin 6, circDist 100 x
          (combinedCluster (by decide : 0 < 3) 100 upperRTilde j) = 0 := fun x i z h ↦
      ⟨i, by rw [hcomb, circDist_eq_zero_iff (by norm_num)]; exact ⟨z, h⟩⟩
    have hmatch0 : ∀ k : Fin 3,
        (if (estQuotient (by decide : 0 < 3) 100 upperRTilde 0 k %
            (example1Moduli.m k : ℤ)).toNat = 7 % example1Moduli.m k then
          (0 : Fin 2) else 1) = (![1, 1, 0] : Fin 3 → Fin 2) k := fun k ↦ by
      rw [upper_estQuotient, example1Moduli_m]; fin_cases k <;> decide
    have hmatch1 : ∀ k : Fin 3,
        (if (estQuotient (by decide : 0 < 3) 100 upperRTilde 0 k %
            (example1Moduli.m k : ℤ)).toNat = 15 % example1Moduli.m k then
          (0 : Fin 2) else 1) = (![0, 0, 1] : Fin 3 → Fin 2) k := fun k ↦ by
      rw [upper_estQuotient, example1Moduli_m]; fin_cases k <;> decide
    have hm : ∀ l : Fin 2, modifiedCommonRem (by decide : 0 < 3) example1Moduli
        upperRTilde 7 15 l = if l = 0 then -1 / 3 else 1 / 3 := fun l ↦ by
      rw [modifiedCommonRem_def]; dsimp only
      rw [hM, @Finset.filter_true_of_mem _ _ (fun _ ↦ Classical.propDecidable _) _
        (fun k _ ↦ by rw [example1Moduli_m]; fin_cases k <;> decide),
        Finset.card_univ, Fintype.card_fin]
      fin_cases l
      · split_ifs with h0
        · rw [Fin.sum_univ_three]
          rw [hpick 99 (-1) _ (hu 99 (-1) (Or.inl ⟨Or.inl rfl, rfl⟩)) (hex 99 0 1 (by norm_num)),
            hpick 199 (-1) _ (hu 199 (-1) (Or.inl ⟨Or.inr rfl, rfl⟩)) (hex 199 0 2 (by norm_num)),
            hpick 1 1 _ (hu 1 1 (Or.inr ⟨rfl, rfl⟩)) (hex 1 3 0 (by norm_num))]
          · norm_num
          · rw [hmatch0 2, upperRTilde_eq]; norm_num
          · rw [hmatch0 1, upperRTilde_eq]; norm_num
          · rw [hmatch0 0, upperRTilde_eq]; norm_num
        · exfalso; exact h0 rfl
      · split_ifs with h0
        · exfalso; revert h0; decide
        · rw [Fin.sum_univ_three]
          rw [hpick 1 1 _ (hu 1 1 (Or.inr ⟨rfl, rfl⟩)) (hex 1 3 0 (by norm_num)),
            hpick 1 1 _ (hu 1 1 (Or.inr ⟨rfl, rfl⟩)) (hex 1 3 0 (by norm_num)),
            hpick 99 (-1) _ (hu 99 (-1) (Or.inl ⟨Or.inl rfl, rfl⟩)) (hex 99 0 1 (by norm_num))]
          · norm_num
          · rw [hmatch1 2, upperRTilde_eq]; norm_num
          · rw [hmatch1 1, upperRTilde_eq]; norm_num
          · rw [hmatch1 0, upperRTilde_eq]; norm_num
    rw [hM, hm 0, hm 1]; ext <;> norm_num

private lemma reconstructCoprimePair_none_22 (R : Fin 3 → Finset ℕ)
    (hnone : ∀ a ∈ Finset.range 22, ∀ b ∈ Finset.range 22, a ≤ b →
      ¬ (∀ k : Fin 3, residuePair ((![3, 5, 7] : Fin 3 → ℕ) k) a b = R k)) :
    reconstructCoprimePair example1Moduli.m R = (0, 0) := by
  rw [reconstructCoprimePair_def]; dsimp only
  rw [example1Moduli_m, example1_coprimeDynamicRange]
  split_ifs with h
  · exfalso; rcases h with ⟨p, hp1, hp2, hpR⟩
    exact hnone p.1 (Finset.mem_range.mpr (by omega)) p.2 (Finset.mem_range.mpr hp2) hp1 hpR
  · rfl

private lemma example1_d : coprimeDynamicRange 3 example1Moduli.m = 22 := by
  rw [example1Moduli_m, example1_coprimeDynamicRange]

private lemma example1_counterexample_proof {N : Fin 2 → ℕ} {Δr : Fin 2 → Fin 3 → ℝ}
    {τ : ℝ} {q : ℝ × ℝ} {P : Prop}
    (hp : robustEstimate (by decide : 0 < 3) example1Moduli
      (fun l k ↦ ((N l % example1Moduli.scaledMod k : ℕ) : ℝ) + Δr l k) = q)
    (hN_ne : N 0 ≠ N 1) (hP : P) (hΔ : ∀ l k, |Δr l k| ≤ τ)
    (hτ : τ < (example1Moduli.M : ℝ) / 8)
    (hnot : ¬ ((|q.1 - (N 0 : ℝ)| ≤ τ ∧ |q.2 - (N 1 : ℝ)| ≤ τ) ∨
               (|q.1 - (N 1 : ℝ)| ≤ τ ∧ |q.2 - (N 0 : ℝ)| ≤ τ))) :
    let S := example1Moduli
    let rTilde : Fin 2 → Fin 3 → ℝ := fun l k ↦ ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k
    let p := robustEstimate (by decide) S rTilde
    3 ≤ S.m ⟨0, by decide⟩ ∧ N 0 ≠ N 1 ∧ P ∧
    (∀ l k, |Δr l k| ≤ τ) ∧ τ < (S.M : ℝ) / 8 ∧
    ¬ ((|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
       (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ)) := by
  refine ⟨by rw [example1Moduli_m]; decide, hN_ne, hP, hΔ, hτ, ?_⟩
  simpa [hp] using hnot

/-- Disproof of the literal `[0, M d)` error bound at the upper boundary $Q_2 = d - 1$
with zero remainder error: for `example1Moduli`, `N = ![1, 2199]`, `Δr = 0`, and `τ = 0`,
`robustEstimate` outputs `(2099 / 3, 4501 / 3)`, violating the error bound in both matchings. -/
theorem literal_th_n_estimate_false_upper :
    let S := example1Moduli
    let N : Fin 2 → ℕ := ![1, 2199]
    let Δr : Fin 2 → Fin 3 → ℝ := 0
    let rTilde : Fin 2 → Fin 3 → ℝ := fun l k ↦ ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k
    let τ : ℝ := 0
    let p := robustEstimate (by decide) S rTilde
    3 ≤ S.m ⟨0, by decide⟩ ∧ N 0 ≠ N 1 ∧ (∀ l, N l < S.M * coprimeDynamicRange 3 S.m) ∧
    (∀ l k, |Δr l k| ≤ τ) ∧ τ < (S.M : ℝ) / 8 ∧
    ¬ ((|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
       (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ)) := by
  have hEq : (fun l k ↦ (((![1, 2199] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ) +
      (0 : Fin 2 → Fin 3 → ℝ) l k) = upperRTilde := by
    ext l k; simp [upperRTilde]
  exact example1_counterexample_proof (hEq ▸ upper_robustEstimate_eq) (by decide)
    (fun l ↦ by fin_cases l <;> rw [example1_d, example1Moduli_M] <;> decide)
    (fun _ _ ↦ by norm_num) (by rw [example1Moduli_M]; norm_num) (by norm_num)

/-! ### Lower Boundary Disproof (`N = ![1, 2102]`, `Δr = -3`, `τ = 3`) -/

private noncomputable def lowerRTilde : Fin 2 → Fin 3 → ℝ :=
  fun l k ↦ (((![1, 2102] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ) +
    (fun _ _ ↦ (-3 : ℝ)) l k

private lemma lowerRTilde_eq :
    lowerRTilde = (![![-2, -2, -2], ![-1, 99, -1]] : Fin 2 → Fin 3 → ℝ) := by
  ext l k
  simp only [lowerRTilde, ScaledModuli.scaledMod_def, example1Moduli_M, example1Moduli_m]
  fin_cases l <;> fin_cases k <;> norm_num

private lemma lower_realMod :
    ∀ l k, realMod (lowerRTilde l k) 100 =
      (![![98, 98, 98], ![99, 99, 99]] : Fin 2 → Fin 3 → ℝ) l k := by
  rw [lowerRTilde_eq]
  exact realMod_100_matrix _ _ ![![-1, -1, -1], ![-1, 0, -1]]
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)

private lemma lower_sortedCommonRem :
    sortedCommonRem 100 lowerRTilde = ![98, 98, 98, 99, 99, 99] :=
  sortedCommonRem_100_id (flatCommonRem_100_matrix lower_realMod) (by norm_num)

private lemma lower_estQuotient (l : Fin 2) (k : Fin 3) :
    estQuotient (by decide : 0 < 3) 100 lowerRTilde l k =
      (![![-1, -1, -1], ![-1, 0, -1]] : Fin 2 → Fin 3 → ℤ) l k := by
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_le lower_sortedCommonRem (by norm_num)
  refine estQuotient_100_99 lower_realMod (cluster1_100_pair lower_sortedCommonRem)
    hob0 hob1 (fun l' k' ↦ by fin_cases l' <;> fin_cases k' <;> norm_num) (fun l' k' ↦ ?_) l k
  rw [lowerRTilde_eq]
  fin_cases l' <;> fin_cases k' <;> simp <;> norm_num

private lemma lower_reconstructCoprimePair :
    reconstructCoprimePair example1Moduli.m
      (estQuotientResidueSets (by decide : 0 < 3) example1Moduli lowerRTilde) = (0, 0) := by
  have hR : estQuotientResidueSets (by decide : 0 < 3) example1Moduli lowerRTilde =
      ![{2}, {0, 4}, {6}] := by
    funext k
    rw [estQuotientResidueSets_def, example1Moduli_M, Nat.cast_ofNat, example1Moduli_m]
    fin_cases k <;> simp only [lower_estQuotient] <;> decide
  rw [hR]
  exact reconstructCoprimePair_none_22 _ (by decide)

private lemma lower_robustEstimate_eq :
    robustEstimate (by decide : 0 < 3) example1Moduli lowerRTilde = (99, 98) := by
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_le lower_sortedCommonRem (by norm_num)
  rw [robustEstimate_def]; dsimp only; rw [lower_reconstructCoprimePair]
  split_ifs with hq
  · rw [example1Moduli_M]; simp [hob0, hob1]
  · exact absurd rfl hq

/-- Disproof of the literal `[0, M d)` error bound at the lower boundary $Q_1 = 0$: for
`example1Moduli`, `N = ![1, 2102]`, `Δr = -3`, and `τ = 3 < M / 8`, Step 6 admits no valid
quotient pair in `[0, d)` and `robustEstimate` returns `(99, 98)`, violating the error
bound in both matchings. -/
theorem literal_th_n_estimate_false_lower :
    let S := example1Moduli
    let N : Fin 2 → ℕ := ![1, 2102]
    let Δr : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ -3
    let rTilde : Fin 2 → Fin 3 → ℝ := fun l k ↦ ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k
    let τ : ℝ := 3
    let p := robustEstimate (by decide) S rTilde
    3 ≤ S.m ⟨0, by decide⟩ ∧ N 0 ≠ N 1 ∧ (∀ l, N l < S.M * coprimeDynamicRange 3 S.m) ∧
    (∀ l k, |Δr l k| ≤ τ) ∧ τ < (S.M : ℝ) / 8 ∧
    ¬ ((|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
       (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ)) :=
  example1_counterexample_proof lower_robustEstimate_eq (by decide)
    (fun l ↦ by fin_cases l <;> rw [example1_d, example1Moduli_M] <;> decide)
    (fun _ _ ↦ by norm_num) (by rw [example1Moduli_M]; norm_num) (by norm_num)

/-! ### Step 5–7 Unreduced Quotient Equality Disproof (`N = ![299, 1001]`, `Δr = 0`) -/

private noncomputable def step5RTilde : Fin 2 → Fin 3 → ℝ :=
  fun l k ↦ (((![299, 1001] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ)

private lemma step5RTilde_eq :
    step5RTilde = (![![299, 299, 299], ![101, 1, 301]] : Fin 2 → Fin 3 → ℝ) := by
  ext l k
  simp only [step5RTilde, ScaledModuli.scaledMod_def, example1Moduli_M, example1Moduli_m]
  fin_cases l <;> fin_cases k <;> norm_num

private lemma step5_realMod :
    ∀ l k, realMod (step5RTilde l k) 100 =
      (![![99, 99, 99], ![1, 1, 1]] : Fin 2 → Fin 3 → ℝ) l k := by
  rw [step5RTilde_eq]
  exact realMod_100_matrix _ _ ![![2, 2, 2], ![1, 0, 3]]
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)

private lemma step5_sortedCommonRem :
    sortedCommonRem 100 step5RTilde = ![1, 1, 1, 99, 99, 99] := by
  have hflat := flatCommonRem_100_matrix step5_realMod
  let σ : Equiv.Perm (Fin 6) :=
    ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
  have hcomp : flatCommonRem 100 step5RTilde ∘ ⇑σ = ![1, 1, 1, 99, 99, 99] := by
    ext i; fin_cases i <;> simp [hflat, σ]
  have hmono : Monotone (flatCommonRem 100 step5RTilde ∘ ⇑σ) := by
    rw [hcomp]; intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  rw [sortedCommonRem_def, ← Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono, hcomp]

private lemma step5_estQuotient (l : Fin 2) (k : Fin 3) :
    estQuotient (by decide : 0 < 3) 100 step5RTilde l k =
      (![![3, 3, 3], ![1, 0, 3]] : Fin 2 → Fin 3 → ℤ) l k := by
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_gt step5_sortedCommonRem (by norm_num)
  refine estQuotient_100_99 step5_realMod (cluster1_100_pair step5_sortedCommonRem)
    hob0 hob1 (fun l' k' ↦ by fin_cases l' <;> fin_cases k' <;> norm_num) (fun l' k' ↦ ?_) l k
  rw [step5RTilde_eq]
  fin_cases l' <;> fin_cases k' <;> simp <;> norm_num

/-- Disproof of the literal unreduced Step 5–7 quotient equality inside the repaired
interior $[M, M(d - 1))$ with $\tau = 0$: for `example1Moduli` and `N = ![299, 1001]`,
Step 6 reconstructs `(3, 10)` and `k = 0` separates the estimated quotients (`3 ≠ 1`),
yet `estQuotient ... 0 0 = 3` differs from `(3 : ℤ) % 3 = 0` and the unreduced set `{3, 1}`
differs from `{0, 1}`. -/
theorem literal_step5_unreduced_false :
    let S := example1Moduli
    let N : Fin 2 → ℕ := ![299, 1001]
    let rTilde : Fin 2 → Fin 3 → ℝ := fun l k ↦ ((N l % S.scaledMod k : ℕ) : ℝ)
    let k0 : Fin 3 := ⟨0, by decide⟩
    3 ≤ S.m k0 ∧
    N 0 ≠ N 1 ∧
    S.M ≤ N 0 ∧ N 0 < S.M * (coprimeDynamicRange 3 S.m - 1) ∧
    S.M ≤ N 1 ∧ N 1 < S.M * (coprimeDynamicRange 3 S.m - 1) ∧
    reconstructCoprimePair S.m (estQuotientResidueSets (by decide) S rTilde) = (3, 10) ∧
    estQuotient (by decide) (S.M : ℝ) rTilde 0 k0 = 3 ∧
    estQuotient (by decide) (S.M : ℝ) rTilde 0 k0 ≠
      estQuotient (by decide) (S.M : ℝ) rTilde 1 k0 ∧
    ((3 : ℤ) % (S.m k0 : ℤ)) = 0 ∧
    estQuotient (by decide) (S.M : ℝ) rTilde 0 k0 ≠ ((3 % S.m k0 : ℕ) : ℤ) ∧
    literalEstQuotientSet (by decide) (S.M : ℝ) rTilde k0 ≠
      ({((3 % S.m k0 : ℕ) : ℤ), ((10 % S.m k0 : ℕ) : ℤ)} : Finset ℤ) := by
  have hR : ∀ k : Fin 3,
      estQuotientResidueSets (by decide : 0 < 3) example1Moduli step5RTilde k =
        residuePair (example1Moduli.m k) 3 10 := fun k ↦ by
    rw [estQuotientResidueSets_def, example1Moduli_M, Nat.cast_ofNat, example1Moduli_m]
    fin_cases k <;> simp only [step5_estQuotient, residuePair_def, residueSet_def] <;> decide
  have hrec : reconstructCoprimePair example1Moduli.m
      (estQuotientResidueSets (by decide : 0 < 3) example1Moduli step5RTilde) = (3, 10) :=
    reconstructCoprimePair_unique (by decide : 2 ≤ 3) example1Moduli.m_strictMono
      example1Moduli.m_gt_one example1Moduli.m_pairwise_coprime (by decide)
      (by decide) (by rw [example1_d]; decide) hR
  have hq0 : estQuotient (by decide : 0 < 3) 100 step5RTilde 0 ⟨0, by decide⟩ = 3 := by
    rw [step5_estQuotient]; rfl
  have hq1 : estQuotient (by decide : 0 < 3) 100 step5RTilde 1 ⟨0, by decide⟩ = 1 := by
    rw [step5_estQuotient]; rfl
  have hfn : (fun l k ↦ (((![299, 1001] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ)) =
      step5RTilde := rfl
  refine ⟨by rw [example1Moduli_m]; decide, by decide,
    by rw [example1Moduli_M]; decide, by rw [example1_d, example1Moduli_M]; decide,
    by rw [example1Moduli_M]; decide, by rw [example1_d, example1Moduli_M]; decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfn]; exact hrec
  · rw [hfn, example1Moduli_M, Nat.cast_ofNat]; exact hq0
  · rw [hfn, example1Moduli_M, Nat.cast_ofNat, hq0, hq1]; decide
  · rw [example1Moduli_m]; decide
  · rw [hfn, example1Moduli_M, Nat.cast_ofNat, hq0, example1Moduli_m]; decide
  · rw [literalEstQuotientSet_def, hfn, example1Moduli_M, Nat.cast_ofNat, hq0, hq1,
      example1Moduli_m]
    decide

/-! ### Individual Sharpness Disproofs (`N = ![1, 2]` and `N = ![101, 2199]`) -/

private noncomputable def pureLowerRTilde : Fin 2 → Fin 3 → ℝ :=
  fun l k ↦ (((![1, 2] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ) +
    (fun _ _ ↦ (-3 : ℝ)) l k

private lemma pureLowerRTilde_eq :
    pureLowerRTilde = (![![-2, -2, -2], ![-1, -1, -1]] : Fin 2 → Fin 3 → ℝ) := by
  ext l k
  simp only [pureLowerRTilde, ScaledModuli.scaledMod_def, example1Moduli_M, example1Moduli_m]
  fin_cases l <;> fin_cases k <;> norm_num

private lemma pureLower_realMod :
    ∀ l k, realMod (pureLowerRTilde l k) 100 =
      (![![98, 98, 98], ![99, 99, 99]] : Fin 2 → Fin 3 → ℝ) l k := by
  rw [pureLowerRTilde_eq]
  exact realMod_100_matrix _ _ ![![-1, -1, -1], ![-1, -1, -1]]
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)

private lemma pureLower_sortedCommonRem :
    sortedCommonRem 100 pureLowerRTilde = ![98, 98, 98, 99, 99, 99] :=
  sortedCommonRem_100_id (flatCommonRem_100_matrix pureLower_realMod) (by norm_num)

private lemma pureLower_estQuotient (l : Fin 2) (k : Fin 3) :
    estQuotient (by decide : 0 < 3) 100 pureLowerRTilde l k =
      (![![-1, -1, -1], ![-1, -1, -1]] : Fin 2 → Fin 3 → ℤ) l k := by
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_le pureLower_sortedCommonRem (by norm_num)
  refine estQuotient_100_99 pureLower_realMod (cluster1_100_pair pureLower_sortedCommonRem)
    hob0 hob1 (fun l' k' ↦ by fin_cases l' <;> fin_cases k' <;> norm_num) (fun l' k' ↦ ?_) l k
  rw [pureLowerRTilde_eq]
  fin_cases l' <;> fin_cases k' <;> simp <;> norm_num

/-- Pure lower-boundary disproof strictly inside `[0, M(d - 1))`: for `N = ![1, 2]` (both
below `M(d - 1) = 2100`), `Δr = -3`, and `τ = 3 < M / 8`, Step 6 has no quotient pair in
`[0, 22)` and `robustEstimate` returns `(99, 98)`. -/
theorem literal_th_n_estimate_false_pure_lower :
    let S := example1Moduli
    let N : Fin 2 → ℕ := ![1, 2]
    let Δr : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ -3
    let rTilde : Fin 2 → Fin 3 → ℝ := fun l k ↦ ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k
    let τ : ℝ := 3
    let p := robustEstimate (by decide) S rTilde
    3 ≤ S.m ⟨0, by decide⟩ ∧ N 0 ≠ N 1 ∧
    (∀ l, N l < S.M * (coprimeDynamicRange 3 S.m - 1)) ∧
    (∀ l k, |Δr l k| ≤ τ) ∧ τ < (S.M : ℝ) / 8 ∧
    ¬ ((|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
       (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ)) := by
  have hR : estQuotientResidueSets (by decide : 0 < 3) example1Moduli pureLowerRTilde =
      ![{2}, {4}, {6}] := by
    funext k
    rw [estQuotientResidueSets_def, example1Moduli_M, Nat.cast_ofNat, example1Moduli_m]
    fin_cases k <;> simp only [pureLower_estQuotient] <;> decide
  have hrec := hR ▸ reconstructCoprimePair_none_22 ![{2}, {4}, {6}] (by decide)
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_le pureLower_sortedCommonRem (by norm_num)
  have hp : robustEstimate (by decide : 0 < 3) example1Moduli pureLowerRTilde = (99, 98) := by
    rw [robustEstimate_def]; dsimp only; rw [hrec]
    split_ifs with hq
    · rw [example1Moduli_M]; simp [hob0, hob1]
    · exact absurd rfl hq
  exact example1_counterexample_proof hp (by decide)
    (fun l ↦ by fin_cases l <;> rw [example1_d, example1Moduli_M] <;> decide)
    (fun _ _ ↦ by norm_num) (by rw [example1Moduli_M]; norm_num) (by norm_num)

private noncomputable def pureUpperRTilde : Fin 2 → Fin 3 → ℝ :=
  fun l k ↦ (((![101, 2199] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ)

private lemma pureUpperRTilde_eq :
    pureUpperRTilde = (![![101, 101, 101], ![99, 199, 99]] : Fin 2 → Fin 3 → ℝ) := by
  ext l k
  simp only [pureUpperRTilde, ScaledModuli.scaledMod_def, example1Moduli_M, example1Moduli_m]
  fin_cases l <;> fin_cases k <;> norm_num

private lemma pureUpper_realMod :
    ∀ l k, realMod (pureUpperRTilde l k) 100 =
      (![![1, 1, 1], ![99, 99, 99]] : Fin 2 → Fin 3 → ℝ) l k := by
  rw [pureUpperRTilde_eq]
  exact realMod_100_matrix _ _ ![![1, 1, 1], ![0, 1, 0]]
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)
    (fun l k ↦ by fin_cases l <;> fin_cases k <;> norm_num)

private lemma pureUpper_sortedCommonRem :
    sortedCommonRem 100 pureUpperRTilde = ![1, 1, 1, 99, 99, 99] :=
  sortedCommonRem_100_id (flatCommonRem_100_matrix pureUpper_realMod) (by norm_num)

private lemma pureUpper_estQuotient (l : Fin 2) (k : Fin 3) :
    estQuotient (by decide : 0 < 3) 100 pureUpperRTilde l k =
      (![![1, 1, 1], ![1, 2, 1]] : Fin 2 → Fin 3 → ℤ) l k := by
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_gt pureUpper_sortedCommonRem (by norm_num)
  refine estQuotient_100_99 pureUpper_realMod (cluster1_100_pair pureUpper_sortedCommonRem)
    hob0 hob1 (fun l' k' ↦ by fin_cases l' <;> fin_cases k' <;> norm_num) (fun l' k' ↦ ?_) l k
  rw [pureUpperRTilde_eq]
  fin_cases l' <;> fin_cases k' <;> simp <;> norm_num

/-- Pure upper-boundary disproof with `M ≤ N_1, N_2`: for `N = ![101, 2199]` (both at least
`M = 100`, with `N 1 < M d = 2200`), `Δr = 0`, and `τ = 0`, Step 6 has no quotient pair in
`[0, 22)` and `robustEstimate` returns `(-1, 1)`. -/
theorem literal_th_n_estimate_false_pure_upper :
    let S := example1Moduli
    let N : Fin 2 → ℕ := ![101, 2199]
    let Δr : Fin 2 → Fin 3 → ℝ := 0
    let rTilde : Fin 2 → Fin 3 → ℝ := fun l k ↦ ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k
    let τ : ℝ := 0
    let p := robustEstimate (by decide) S rTilde
    3 ≤ S.m ⟨0, by decide⟩ ∧ N 0 ≠ N 1 ∧
    (∀ l, S.M ≤ N l ∧ N l < S.M * coprimeDynamicRange 3 S.m) ∧
    (∀ l k, |Δr l k| ≤ τ) ∧ τ < (S.M : ℝ) / 8 ∧
    ¬ ((|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
       (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ)) := by
  have hR : estQuotientResidueSets (by decide : 0 < 3) example1Moduli pureUpperRTilde =
      ![{1}, {1, 2}, {1}] := by
    funext k
    rw [estQuotientResidueSets_def, example1Moduli_M, Nat.cast_ofNat, example1Moduli_m]
    fin_cases k <;> simp only [pureUpper_estQuotient] <;> decide
  have hrec := hR ▸ reconstructCoprimePair_none_22 ![{1}, {1, 2}, {1}] (by decide)
  obtain ⟨_, hob0, hob1⟩ := omegaBar_100_pair_gt pureUpper_sortedCommonRem (by norm_num)
  have hp : robustEstimate (by decide : 0 < 3) example1Moduli pureUpperRTilde = (-1, 1) := by
    rw [robustEstimate_def]; dsimp only; rw [hrec]
    split_ifs with hq
    · rw [example1Moduli_M]; simp [hob0, hob1]; norm_num
    · exact absurd rfl hq
  have hEq : (fun l k ↦ (((![101, 2199] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ) +
      (0 : Fin 2 → Fin 3 → ℝ) l k) = pureUpperRTilde := by ext l k; simp [pureUpperRTilde]
  exact example1_counterexample_proof (hEq ▸ hp) (by decide)
    (fun l ↦ by fin_cases l <;> rw [example1_d, example1Moduli_M] <;> decide)
    (fun _ _ ↦ by norm_num) (by rw [example1Moduli_M]; norm_num) (by norm_num)

/-- Joint non-vacuity of every hypothesis of `th_n_estimate_repaired_scaled` (including
$N_1 \ne N_2$, unordered remainder selection `rTilde`, and non-trivial remainder error
$0 < \tau < M / 8$), witnessed by `example1Moduli`, `N = ![1098, 1898]`, and `τ = 1`. -/
theorem repaired_scaled_hypotheses_nonvacuous :
    ∃ (K : ℕ) (_ : 3 ≤ K) (S : ScaledModuli K),
      3 ≤ S.m ⟨0, by omega⟩ ∧
      ∃ (N : Fin 2 → ℕ) (rTilde Δr : Fin 2 → Fin K → ℝ) (τ : ℝ),
        N 0 ≠ N 1 ∧
        (∀ l, S.M ≤ N l) ∧
        (∀ l, N l < dynamicRange K 2 S.scaledMod - S.M) ∧
        (∀ k : Fin K, ∃ π : Equiv.Perm (Fin 2),
          ∀ l : Fin 2, rTilde l k = ((N (π l) % S.scaledMod k : ℕ) : ℝ) + Δr (π l) k) ∧
        (∀ l k, |Δr l k| ≤ τ) ∧
        0 < τ ∧ τ < (S.M : ℝ) / 8 := by
  refine ⟨3, le_rfl, example1Moduli, by rw [example1Moduli_m]; decide,
    ![1098, 1898],
    fun l k ↦ (((![1098, 1898] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ) + 1,
    fun _ _ ↦ 1, 1, by decide, ?_, ?_,
    fun _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl⟩,
    fun _ _ ↦ by norm_num, by norm_num, ?_⟩
  · intro l; fin_cases l <;> rw [example1Moduli_M] <;> decide
  · have hD : dynamicRange 3 2 example1Moduli.scaledMod = 2200 := by
      rw [dynamicRange_scaled_eq (by decide) example1Moduli (by rw [example1Moduli_m]; decide),
        example1Moduli_M, example1_d]
    intro l; fin_cases l <;> rw [hD, example1Moduli_M] <;> decide
  · rw [example1Moduli_M]; norm_num

/-- Universal disproof of the literal `[0, D_2(\mathcal{M}))` statement of Theorem 2
(`eq. (44)`): even when $K \ge 3$, $m_0 \ge 3$, $N_1 \ne N_2$,
$M \le N_1, N_2 < D_2(\mathcal{M})$, and $\tau = 0 < M / 8$, the error bound fails. -/
theorem literal_th_n_estimate_not_universal :
    ¬ ∀ (K : ℕ) (_ : 3 ≤ K) (S : ScaledModuli K),
      3 ≤ S.m ⟨0, by omega⟩ →
      ∀ (N : Fin 2 → ℕ),
        N 0 ≠ N 1 →
        (∀ l, N l < dynamicRange K 2 S.scaledMod) →
        ∀ (rTilde Δr : Fin 2 → Fin K → ℝ) (τ : ℝ),
          (∀ l k, rTilde l k = ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k) →
          (∀ l k, |Δr l k| ≤ τ) →
          τ < (S.M : ℝ) / 8 →
          let p := robustEstimate (by omega : 0 < K) S rTilde
          (|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
            (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ) := by
  intro h
  obtain ⟨hm0, hne, hN, hΔ, hτ, hfail⟩ := literal_th_n_estimate_false_pure_upper
  have hD : dynamicRange 3 2 example1Moduli.scaledMod =
      example1Moduli.M * coprimeDynamicRange 3 example1Moduli.m :=
    dynamicRange_scaled_eq (by decide) example1Moduli hm0
  exact hfail (h 3 (by decide) example1Moduli hm0 ![101, 2199] hne
    (fun l ↦ hD ▸ (hN l).2) _ 0 0 (fun _ _ ↦ rfl) hΔ hτ)

end

end Papers.arxiv_1510_03277
