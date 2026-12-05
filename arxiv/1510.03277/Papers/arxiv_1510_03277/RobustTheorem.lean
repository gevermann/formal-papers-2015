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
public import Papers.arxiv_1510_03277.ClusterCases
public import Papers.arxiv_1510_03277.CyclicSort
public import Papers.arxiv_1510_03277.Defs
public import Papers.arxiv_1510_03277.DynamicRange
public import Papers.arxiv_1510_03277.RobustClusters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robust Generalized Chinese Remainder Theorem for Two Integers: Main Theorem and Example 5

Formalizes Theorem 2 (Equations `(36)`, `(43)`, and `(44)`), Appendix C,
the integer rounding bound, unordered residue-set permutation invariance, and Example 5 of
`arXiv:1510.03277v1` (Li, Xia, Wang, Wang, 2015) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1510_03277.th_n_estimate_repaired`: Theorem 2 on the
  repaired interior `[M, M(d - 1))` for arbitrary unordered per-modulus remainder selections.
- `Papers.arxiv_1510_03277.th_n_estimate_repaired_ordered`: ordered remainder specialization.
- `Papers.arxiv_1510_03277.th_n_estimate_repaired_maxErr`: specialization to
  $\tau = \max_{l,k} |\Delta r_{l,k}|$.
- `Papers.arxiv_1510_03277.th_n_estimate_repaired_scaled`: specialization to $K \ge 3$,
  $m_0 \ge 3$.
- `Papers.arxiv_1510_03277.th_n_estimate_repaired_round`: rounded integer estimate bounds.
- `Papers.arxiv_1510_03277.example5_evaluation`: verified computation and error check for
  Example 5.

## Source correspondence

- `GCRT_one_cloumn.tex`, Section 4, Equations `(31)`–`(44)`, Example 5,
  Theorem 2, and Appendix C.

## Formalization notes

- Restricts $N_1, N_2$ from $[0, M d)$ to $[M, M(d - 1))$ ($1 \le Q_l \le d - 2$) and reduces
  $\hat q_{l,k}$ modulo $m_k$ in Steps 5–7; both restrictions are shown necessary in
  `RobustErrata.lean`.
-/

namespace Papers.arxiv_1510_03277

public section

/-! ### Auxiliary Arithmetic, Permutation, and Quotient Rounding Helpers -/

private lemma mod_mul_real_eq {K : ℕ} (S : ScaledModuli K) (N : ℕ) (k : Fin K) :
    ((N % S.scaledMod k : ℕ) : ℝ) =
      (S.M : ℝ) * (((N / S.M) % S.m k : ℕ) : ℝ) + ((N % S.M : ℕ) : ℝ) := by
  have h1 : N % (S.M * S.m k) = S.M * ((N / S.M) % S.m k) + N % S.M := by
    have hlt : S.M * ((N / S.M) % S.m k) + N % S.M < S.M * S.m k := by
      nlinarith [Nat.mod_lt (N / S.M) (S.m_pos k), Nat.mod_lt N S.M_pos]
    conv_lhs =>
      rw [← Nat.div_add_mod N S.M, ← Nat.div_add_mod (N / S.M) (S.m k), mul_add, ← mul_assoc,
        add_assoc]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [ScaledModuli.scaledMod_def, h1]
  push_cast
  rfl

private lemma round_mul_add_div_eq {M x err : ℝ} (hM : 0 < M) (q : ℤ)
    (hx : x = M * (q : ℝ) + err) (herr : |err| < M / 2) :
    round (x / M) = q := by
  rw [round_eq_iff, hx, add_div, mul_div_cancel_left₀ _ hM.ne']
  rw [abs_lt] at herr
  have h1 : -(1 / 2 : ℝ) < err / M := (lt_div_iff₀ hM).mpr (by linarith)
  have h2 : err / M < 1 / 2 := (div_lt_iff₀ hM).mpr (by linarith)
  constructor <;> linarith

private lemma intCast_mod_add_toNat {a m : ℕ} (s : ℤ) (hs : 0 ≤ (a : ℤ) + s) :
    ((((a % m : ℕ) : ℤ) + s) % (m : ℤ)).toNat = ((a : ℤ) + s).toNat % m := by
  set q := ((a : ℤ) + s).toNat
  have hq : (q : ℤ) = (a : ℤ) + s := Int.toNat_of_nonneg hs
  have heq : ((((a % m : ℕ) : ℤ) + s) % (m : ℤ)) = (q : ℤ) % (m : ℤ) := by
    rw [hq, Int.natCast_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [heq, ← Int.natCast_emod, Int.toNat_natCast]

private lemma modEq_prod_all {K : ℕ} {m : Fin K → ℕ}
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) {a b : ℕ}
    (ha : a < ∏ k : Fin K, m k) (hb : b < ∏ k : Fin K, m k)
    (hmod : ∀ k : Fin K, a % m k = b % m k) : a = b := by
  have hprod : ∀ I : Finset (Fin K), a ≡ b [MOD ∏ k ∈ I, m k] := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp [Nat.modEq_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.coprime_prod_right_iff.mpr fun j hj ↦ hm_cop (ne_of_mem_of_not_mem hj hi).symm)]
      exact ⟨hmod i, ih⟩
  exact (hprod Finset.univ).eq_of_lt_of_lt ha hb

private lemma abs_finset_avg_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (Δ : ι → ℝ) {τ : ℝ} (hΔ : ∀ i ∈ S, |Δ i| ≤ τ) :
    |(∑ i ∈ S, Δ i) / (S.card : ℝ)| ≤ τ := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
  calc |∑ i ∈ S, Δ i| ≤ ∑ i ∈ S, |Δ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, τ := Finset.sum_le_sum hΔ
    _ = τ * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Unordered Per-Modulus Permutation Invariance of `robustEstimate` -/

private lemma fin2_perm_ne {π : Equiv.Perm (Fin 2)} : π 0 ≠ π 1 :=
  π.injective.ne (by decide)

private lemma fin2_cases_eq (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private def pairPerm {K : ℕ} (π : Fin K → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin (2 * K)) where
  toFun i :=
    if hi : i.val < K then
      if π ⟨i.val, hi⟩ 0 = 0 then ⟨i.val, by omega⟩ else ⟨K + i.val, by omega⟩
    else
      if π ⟨i.val - K, by omega⟩ 1 = 0 then ⟨i.val - K, by omega⟩ else ⟨i.val, by omega⟩
  invFun j :=
    if hj : j.val < K then
      if (π ⟨j.val, hj⟩).symm 0 = 0 then ⟨j.val, by omega⟩ else ⟨K + j.val, by omega⟩
    else
      if (π ⟨j.val - K, by omega⟩).symm 1 = 0 then ⟨j.val - K, by omega⟩ else ⟨j.val, by omega⟩
  left_inv i := Fin.ext (by
    by_cases hi : i.val < K
    · simp only [hi, dite_true]
      rcases fin2_cases_eq (π ⟨i.val, hi⟩ 0) with hp0 | hp0
      · have hs0 : (π ⟨i.val, hi⟩).symm 0 = 0 := (π ⟨i.val, hi⟩).symm_apply_eq.mpr hp0.symm
        simp [hp0, hs0, hi]
      · have hs1 : (π ⟨i.val, hi⟩).symm 1 = 0 := (π ⟨i.val, hi⟩).symm_apply_eq.mpr hp0.symm
        have hk : ¬ K + i.val < K := by omega
        simp [hp0, hk, hs1]
    · simp only [hi, dite_false]
      rcases fin2_cases_eq (π ⟨i.val - K, by omega⟩ 1) with hp1 | hp1
      · have hs0 : (π ⟨i.val - K, by omega⟩).symm 0 = 1 :=
          (π ⟨i.val - K, by omega⟩).symm_apply_eq.mpr hp1.symm
        have hlt : i.val - K < K := by omega
        simp [hp1, hlt, hs0]; omega
      · have hs1 : (π ⟨i.val - K, by omega⟩).symm 1 = 1 :=
          (π ⟨i.val - K, by omega⟩).symm_apply_eq.mpr hp1.symm
        simp [hp1, hi, hs1])
  right_inv j := Fin.ext (by
    by_cases hj : j.val < K
    · simp only [hj, dite_true]
      rcases fin2_cases_eq ((π ⟨j.val, hj⟩).symm 0) with hs0 | hs0
      · have hp0 : π ⟨j.val, hj⟩ 0 = 0 := by
          simpa [hs0] using (π ⟨j.val, hj⟩).apply_symm_apply 0
        simp [hs0, hj, hp0]
      · have hp1 : π ⟨j.val, hj⟩ 1 = 0 := by
          simpa [hs0] using (π ⟨j.val, hj⟩).apply_symm_apply 0
        have hk : ¬ K + j.val < K := by omega
        simp [hs0, hk, hp1]
    · simp only [hj, dite_false]
      rcases fin2_cases_eq ((π ⟨j.val - K, by omega⟩).symm 1) with hs1 | hs1
      · have hp0 : π ⟨j.val - K, by omega⟩ 0 = 1 := by
          simpa [hs1] using (π ⟨j.val - K, by omega⟩).apply_symm_apply 1
        have hlt : j.val - K < K := by omega
        simp [hs1, hlt, hp0]; omega
      · have hp1 : π ⟨j.val - K, by omega⟩ 1 = 1 := by
          simpa [hs1] using (π ⟨j.val - K, by omega⟩).apply_symm_apply 1
        simp [hs1, hj, hp1])

private lemma flatCommonRem_pairPerm {K : ℕ} (M : ℝ) (rTilde rOrd : Fin 2 → Fin K → ℝ)
    (π : Fin K → Equiv.Perm (Fin 2)) (hperm : ∀ l k, rTilde l k = rOrd (π k l) k)
    (i : Fin (2 * K)) :
    flatCommonRem M rTilde i = flatCommonRem M rOrd (pairPerm π i) := by
  rw [flatCommonRem_def, flatCommonRem_def]
  by_cases hi : i.val < K
  · simp only [hi, dite_true, pairPerm, Equiv.coe_fn_mk]
    rcases fin2_cases_eq (π ⟨i.val, hi⟩ 0) with hp0 | hp0
    · simp [hp0, hi, hperm 0 ⟨i.val, hi⟩]
    · have hk : ¬ K + i.val < K := by omega
      simp [hp0, hk, hperm 0 ⟨i.val, hi⟩]
  · simp only [hi, dite_false, pairPerm, Equiv.coe_fn_mk]
    rcases fin2_cases_eq (π ⟨i.val - K, by omega⟩ 1) with hp1 | hp1
    · have hlt : i.val - K < K := by omega
      simp [hp1, hlt, hperm 1 ⟨i.val - K, by omega⟩]
    · simp [hp1, hi, hperm 1 ⟨i.val - K, by omega⟩]

private lemma sortedCommonRem_eq_of_perm {K : ℕ} (M : ℝ) (rTilde rOrd : Fin 2 → Fin K → ℝ)
    (π : Fin K → Equiv.Perm (Fin 2)) (hperm : ∀ l k, rTilde l k = rOrd (π k l) k) :
    sortedCommonRem M rTilde = sortedCommonRem M rOrd := by
  have hflat : flatCommonRem M rTilde = flatCommonRem M rOrd ∘ ⇑(pairPerm π) :=
    funext (flatCommonRem_pairPerm M rTilde rOrd π hperm)
  have hmono : Monotone (flatCommonRem M rOrd ∘ ⇑((Tuple.sort (flatCommonRem M rTilde)).trans
      (pairPerm π))) := by
    change Monotone ((flatCommonRem M rOrd ∘ ⇑(pairPerm π)) ∘ Tuple.sort (flatCommonRem M rTilde))
    rw [← hflat]
    exact Tuple.monotone_sort (flatCommonRem M rTilde)
  have hsort := Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  rw [sortedCommonRem_def, sortedCommonRem_def, ← hsort]
  ext i
  simp [hflat]

private lemma robustEstimate_eq_of_perm {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde rOrd : Fin 2 → Fin K → ℝ) (π : Fin K → Equiv.Perm (Fin 2))
    (hperm : ∀ l k, rTilde l k = rOrd (π k l) k)
    (hres : ∀ k : Fin K,
      let Qpair := reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)
      estQuotientResidueSets hK S rOrd k = residuePair (S.m k) Qpair.1 Qpair.2) :
    robustEstimate hK S rTilde = robustEstimate hK S rOrd := by
  set M : ℝ := (S.M : ℝ)
  have hsort : sortedCommonRem M rTilde = sortedCommonRem M rOrd :=
    sortedCommonRem_eq_of_perm M rTilde rOrd π hperm
  have hsplit : splitIndex hK M rTilde = splitIndex hK M rOrd := by
    simpa [splitIndex_def] using
      congrArg (fun s ↦
        let := Classical.propDecidable
        if h : ∃ k : Fin K, M / 2 < pairedGap M s k then Classical.choose h else ⟨0, hK⟩) hsort
  have hc1 : cluster1 hK M rTilde = cluster1 hK M rOrd := by
    ext j; simp only [cluster1_def, hsort, hsplit]
  have hc2 : cluster2 hK M rTilde = cluster2 hK M rOrd := by
    simp only [cluster2_def, hsort, hsplit]
  have hsh : shiftedCluster1 hK M rTilde = shiftedCluster1 hK M rOrd := by
    simp only [shiftedCluster1_def, hc1, hc2]
  have hbar : omegaBar hK (S.M : ℝ) rTilde = omegaBar hK (S.M : ℝ) rOrd := by
    ext t; dsimp only [M] at hsh hc2
    rcases fin2_cases_eq t with rfl | rfl
    · rw [omegaBar_zero, omegaBar_zero, hsh]
    · rw [omegaBar_one, omegaBar_one, hc2]
  have hcomb : combinedCluster hK (S.M : ℝ) rTilde = combinedCluster hK (S.M : ℝ) rOrd := by
    ext i; dsimp only [M] at hsh hc2
    rw [combinedCluster_def, combinedCluster_def, hsh, hc2]
  have hchoice : ∀ l k, clusterChoice hK M rTilde l k = clusterChoice hK M rOrd (π k l) k := by
    intro l k
    rw [clusterChoice_def, clusterChoice_def, hperm l k, hc1]
  have hest : ∀ l k,
      estQuotient hK (S.M : ℝ) rTilde l k = estQuotient hK (S.M : ℝ) rOrd (π k l) k := by
    intro l k
    dsimp only [M] at hbar hchoice
    simp only [estQuotient_def, hperm l k, hbar, hchoice l k]
  have hR : estQuotientResidueSets hK S rTilde = estQuotientResidueSets hK S rOrd := by
    ext k r
    simp only [estQuotientResidueSets_def]
    rw [hest 0 k, hest 1 k]
    rcases fin2_cases_eq (π k 0) with hp0 | hp0
    · have hp1 : π k 1 = 1 := by
        have hne := fin2_perm_ne (π := π k); rw [hp0] at hne; omega
      simp [hp0, hp1]
    · have hp1 : π k 1 = 0 := by
        have hne := fin2_perm_ne (π := π k); rw [hp0] at hne; omega
      simp only [hp0, hp1, Finset.mem_insert, Finset.mem_singleton]
      tauto
  rw [robustEstimate_def, robustEstimate_def, hR]
  dsimp only
  split_ifs with hQ
  · rw [hbar]
  · have hmcr : ∀ l : Fin 2,
        modifiedCommonRem hK S rTilde
          (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
          (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2 l =
        modifiedCommonRem hK S rOrd
          (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
          (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2 l := by
      intro l
      rw [modifiedCommonRem_def, modifiedCommonRem_def]
      dsimp only
      rw [hcomb]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkdiff : (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1 % S.m k ≠
          (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2 % S.m k :=
        (@Finset.mem_filter (Fin K) _ (fun _ ↦ Classical.propDecidable _) _ _ |>.mp hk).2
      have hRk := hres k
      dsimp only at hRk
      have hpair : ({(estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat,
            (estQuotient hK (S.M : ℝ) rOrd 1 k % (S.m k : ℤ)).toNat} : Finset ℕ) =
          {(reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1 % S.m k,
            (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2 % S.m k} := by
        rw [← estQuotientResidueSets_def hK S rOrd k, hRk, residuePair_def, residueSet_def]
        simp
      have h0_mem : (estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat ∈
          ({(reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1 % S.m k,
            (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2 % S.m k} :
            Finset ℕ) :=
        hpair ▸ Finset.mem_insert_self _ _
      have h1_mem : (estQuotient hK (S.M : ℝ) rOrd 1 k % (S.m k : ℤ)).toNat ∈
          ({(reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1 % S.m k,
            (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2 % S.m k} :
            Finset ℕ) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hq1_mem : (reconstructCoprimePair S.m
            (estQuotientResidueSets hK S rOrd)).1 % S.m k ∈
          ({(estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat,
            (estQuotient hK (S.M : ℝ) rOrd 1 k % (S.m k : ℤ)).toNat} : Finset ℕ) :=
        hpair.symm ▸ Finset.mem_insert_self _ _
      have hq2_mem : (reconstructCoprimePair S.m
            (estQuotientResidueSets hK S rOrd)).2 % S.m k ∈
          ({(estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat,
            (estQuotient hK (S.M : ℝ) rOrd 1 k % (S.m k : ℤ)).toNat} : Finset ℕ) :=
        hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem hq1_mem hq2_mem
      have hmatch : ∀ {d1 : Decidable (l = 0)} {d2 d3 d4},
          rTilde (@ite (Fin 2) ((estQuotient hK (S.M : ℝ) rTilde 0 k % (S.m k : ℤ)).toNat =
              (@ite ℕ (l = 0) d1
                (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
                (reconstructCoprimePair S.m
                  (estQuotientResidueSets hK S rOrd)).2) % S.m k) d2 0 1) k =
          rOrd (@ite (Fin 2) ((estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat =
              (@ite ℕ (l = 0) d3
                (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
                (reconstructCoprimePair S.m
                  (estQuotientResidueSets hK S rOrd)).2) % S.m k) d4 0 1) k := by
        intro d1 d2 d3 d4
        have hq0 : (estQuotient hK (S.M : ℝ) rTilde 0 k % (S.m k : ℤ)).toNat =
            (estQuotient hK (S.M : ℝ) rOrd (π k 0) k % (S.m k : ℤ)).toNat := by
          rw [hest 0 k]
        have hd : (@ite ℕ (l = 0) d1
            (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
            (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2) =
            (@ite ℕ (l = 0) d3
            (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
            (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).2) := by
          by_cases hl : l = 0
          · rw [ite_eq_left hl, ite_eq_left hl]
          · rw [ite_eq_right hl, ite_eq_right hl]
        by_cases hL : (estQuotient hK (S.M : ℝ) rTilde 0 k % (S.m k : ℤ)).toNat =
            (@ite ℕ (l = 0) d1
              (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
              (reconstructCoprimePair S.m
                (estQuotientResidueSets hK S rOrd)).2) % S.m k
        · rw [ite_eq_left hL]; rw [hq0, hd] at hL
          by_cases hR' : (estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat =
              (@ite ℕ (l = 0) d3
                (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
                (reconstructCoprimePair S.m
                  (estQuotientResidueSets hK S rOrd)).2) % S.m k
          · rw [ite_eq_left hR']
            rcases fin2_cases_eq (π k 0) with hp0 | hp0
            · exact (hperm 0 k).trans (by rw [hp0])
            · exfalso; rw [hp0] at hL
              have hne_q : (estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat ≠
                  (estQuotient hK (S.M : ℝ) rOrd 1 k % (S.m k : ℤ)).toNat := by
                rcases hq1_mem with h | h <;> rcases hq2_mem with h' | h' <;> omega
              exact hne_q (hR'.trans hL.symm)
          · rw [ite_eq_right hR']
            rcases fin2_cases_eq (π k 0) with hp0 | hp0
            · exfalso; rw [hp0] at hL; exact hR' hL
            · exact (hperm 0 k).trans (by rw [hp0])
        · rw [ite_eq_right hL]; rw [hq0, hd] at hL
          by_cases hR' : (estQuotient hK (S.M : ℝ) rOrd 0 k % (S.m k : ℤ)).toNat =
              (@ite ℕ (l = 0) d3
                (reconstructCoprimePair S.m (estQuotientResidueSets hK S rOrd)).1
                (reconstructCoprimePair S.m
                  (estQuotientResidueSets hK S rOrd)).2) % S.m k
          · rw [ite_eq_left hR']
            rcases fin2_cases_eq (π k 0) with hp0 | hp0
            · exfalso; rw [hp0] at hL; exact hL hR'
            · have hp1 : π k 1 = 0 := by
                have hne := fin2_perm_ne (π := π k); rw [hp0] at hne; omega
              exact (hperm 1 k).trans (by rw [hp1])
          · rw [ite_eq_right hR']
            rcases fin2_cases_eq (π k 0) with hp0 | hp0
            · have hp1 : π k 1 = 1 := by
                have hne := fin2_perm_ne (π := π k); rw [hp0] at hne; omega
              exact (hperm 1 k).trans (by rw [hp1])
            · exfalso; rw [hp0] at hL
              rcases fin2_cases_eq l with rfl | rfl
              · rw [ite_eq_left rfl] at hL hR'; rcases hq1_mem with h | h <;> omega
              · rw [ite_eq_right (by omega : ¬ (1 : Fin 2) = 0)] at hL hR'
                rcases hq2_mem with h | h <;> omega
      rw [hmatch]
    rw [hmcr 0, hmcr 1]

/-! ### Unified Step 5–7 Verification Bridge for Both Cases -/

private lemma modifiedCommonRem_eq_avg {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde : Fin 2 → Fin K → ℝ) (Q1 Q2 : ℕ) (l : Fin 2) (Kdiff : Finset (Fin K))
    (hKd : Kdiff = @Finset.filter (Fin K) (fun k ↦ Q1 % S.m k ≠ Q2 % S.m k)
      (fun _ ↦ Classical.propDecidable _) Finset.univ)
    (v : Fin K → ℝ)
    (hv : ∀ k ∈ Kdiff,
      (let M : ℝ := (S.M : ℝ)
       let Qtarget := if l = 0 then Q1 else Q2
       let matchIdx : Fin 2 :=
         if (estQuotient hK M rTilde 0 k % (S.m k : ℤ)).toNat = Qtarget % S.m k
         then 0 else 1
       if h : ∃ i : Fin (2 * K),
           circDist M (rTilde matchIdx k) (combinedCluster hK M rTilde i) = 0 then
         combinedCluster hK M rTilde (Classical.choose h)
       else 0) = v k) :
    modifiedCommonRem hK S rTilde Q1 Q2 l = (∑ k ∈ Kdiff, v k) / (Kdiff.card : ℝ) := by
  rw [modifiedCommonRem_def]
  dsimp only
  rw [← hKd]
  refine congrArg (· / (Kdiff.card : ℝ)) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have h := hv k hk
  dsimp only at h
  have hdif : ∀ idx : Fin 2,
      ((if h : ∃ i : Fin (2 * K),
          circDist (S.M : ℝ) (rTilde idx k) (combinedCluster hK (S.M : ℝ) rTilde i) = 0 then
        combinedCluster hK (S.M : ℝ) rTilde (Classical.choose h)
      else 0) = v k) →
      (@dite ℝ (∃ i : Fin (2 * K),
          circDist (S.M : ℝ) (rTilde idx k) (combinedCluster hK (S.M : ℝ) rTilde i) = 0)
        (Classical.propDecidable _)
        (fun h ↦ combinedCluster hK (S.M : ℝ) rTilde (Classical.choose h))
        (fun _ ↦ 0) = v k) := by
    intro idx hi
    by_cases hex : ∃ i : Fin (2 * K),
        circDist (S.M : ℝ) (rTilde idx k) (combinedCluster hK (S.M : ℝ) rTilde i) = 0
    · rw [dite_eq_left_of_eq_true (eq_true hex)] at hi ⊢; exact hi
    · rw [dite_eq_right_of_eq_false (eq_false hex)] at hi ⊢; exact hi
  by_cases hl : l = 0
  · rw [ite_eq_left hl] at h ⊢
    by_cases hq : (estQuotient hK (S.M : ℝ) rTilde 0 k % (S.m k : ℤ)).toNat = Q1 % S.m k
    · rw [ite_eq_left hq] at h ⊢; exact hdif 0 h
    · rw [ite_eq_right hq] at h ⊢; exact hdif 1 h
  · rw [ite_eq_right hl] at h ⊢
    by_cases hq : (estQuotient hK (S.M : ℝ) rTilde 0 k % (S.m k : ℤ)).toNat = Q2 % S.m k
    · rw [ite_eq_left hq] at h ⊢; exact hdif 0 h
    · rw [ite_eq_right hq] at h ⊢; exact hdif 1 h

private lemma ordered_th_n_estimate_of_clusters {K : ℕ} (hK : 2 ≤ K) (S : ScaledModuli K)
    (hm_pen : 3 ≤ S.m ⟨K - 2, by omega⟩) (N : Fin 2 → ℕ)
    (hN_lo : ∀ l, S.M ≤ N l) (hN_hi : ∀ l, N l < S.M * (coprimeDynamicRange K S.m - 1))
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ} {τ : ℝ}
    (hr : ∀ l k, rTilde l k = ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k)
    (hΔ : ∀ l k, |Δr l k| ≤ τ)
    (s_sh : Fin 2 → ℤ)
    (hs_b : ∀ l, -1 ≤ s_sh l ∧ s_sh l ≤ 1)
    (hest : ∀ l k,
      estQuotient (by omega : 0 < K) (S.M : ℝ) rTilde l k =
        (((N l / S.M) % S.m k : ℕ) : ℤ) + s_sh l)
    (hcomb_diam : ∀ i j : Fin (2 * K),
      |combinedCluster (by omega : 0 < K) (S.M : ℝ) rTilde i -
        combinedCluster (by omega : 0 < K) (S.M : ℝ) rTilde j| < (S.M : ℝ))
    (hcomb_mem : ∀ l k, ∃ i : Fin (2 * K),
      combinedCluster (by omega : 0 < K) (S.M : ℝ) rTilde i =
        ((N l % S.M : ℕ) : ℝ) + Δr l k - (s_sh l : ℝ) * (S.M : ℝ))
    (hbar : (|omegaBar (by omega : 0 < K) (S.M : ℝ) rTilde 0 -
                (((N 0 % S.M : ℕ) : ℝ) - (s_sh 0 : ℝ) * (S.M : ℝ))| ≤ τ ∧
              |omegaBar (by omega : 0 < K) (S.M : ℝ) rTilde 1 -
                (((N 1 % S.M : ℕ) : ℝ) - (s_sh 1 : ℝ) * (S.M : ℝ))| ≤ τ) ∨
            (|omegaBar (by omega : 0 < K) (S.M : ℝ) rTilde 0 -
                (((N 1 % S.M : ℕ) : ℝ) - (s_sh 1 : ℝ) * (S.M : ℝ))| ≤ τ ∧
              |omegaBar (by omega : 0 < K) (S.M : ℝ) rTilde 1 -
                (((N 0 % S.M : ℕ) : ℝ) - (s_sh 0 : ℝ) * (S.M : ℝ))| ≤ τ)) :
    let hKpos : 0 < K := by omega
    let p := robustEstimate hKpos S rTilde
    (∀ k : Fin K,
      let Qpair := reconstructCoprimePair S.m (estQuotientResidueSets hKpos S rTilde)
      estQuotientResidueSets hKpos S rTilde k = residuePair (S.m k) Qpair.1 Qpair.2) ∧
    ((|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
     (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ)) := by
  have hKpos : 0 < K := by omega
  set M : ℝ := (S.M : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr S.M_pos
  set d := coprimeDynamicRange K S.m
  have hd2 : 2 ≤ d := coprimeDynamicRange_ge_two S.m_pos
  have hQ_range : ∀ l : Fin 2, 1 ≤ N l / S.M ∧ N l / S.M ≤ d - 2 := fun l ↦ by
    have hlo : 1 ≤ N l / S.M := (Nat.le_div_iff_mul_le S.M_pos).mpr (by simpa using hN_lo l)
    have hhi : N l / S.M < d - 1 := Nat.div_lt_of_lt_mul (hN_hi l)
    exact ⟨hlo, by omega⟩
  let Qhat : Fin 2 → ℕ := fun l ↦ (((N l / S.M : ℕ) : ℤ) + s_sh l).toNat
  have hQhat_eq : ∀ l : Fin 2, (Qhat l : ℤ) = ((N l / S.M : ℕ) : ℤ) + s_sh l := fun l ↦
    Int.toNat_of_nonneg (by have := (hQ_range l).1; have := (hs_b l).1; omega)
  have hQhat_lt : ∀ l : Fin 2, Qhat l < d := fun l ↦ by
    have := (hQ_range l).2; have := (hs_b l).2; have := hQhat_eq l; omega
  have hR_eq : ∀ k : Fin K,
      estQuotientResidueSets hKpos S rTilde k = residuePair (S.m k) (Qhat 0) (Qhat 1) := fun k ↦ by
    rw [estQuotientResidueSets_def, hest 0 k, hest 1 k,
      intCast_mod_add_toNat (s_sh 0) (by have := (hQ_range 0).1; have := (hs_b 0).1; omega),
      intCast_mod_add_toNat (s_sh 1) (by have := (hQ_range 1).1; have := (hs_b 1).1; omega),
      residuePair_def, residueSet_def]
    simp only [Finset.image_insert, Finset.image_singleton]
    rfl
  have hrec := reconstructCoprimePair_eq_min_max hK S.m_strictMono S.m_gt_one
    S.m_pairwise_coprime hm_pen (hQhat_lt 0) (hQhat_lt 1) hR_eq
  have hres_rec : ∀ k : Fin K,
      estQuotientResidueSets hKpos S rTilde k =
        residuePair (S.m k)
          (reconstructCoprimePair S.m (estQuotientResidueSets hKpos S rTilde)).1
          (reconstructCoprimePair S.m (estQuotientResidueSets hKpos S rTilde)).2 := fun k ↦ by
    rw [hrec, hR_eq k]
    rcases le_total (Qhat 0) (Qhat 1) with h01 | h10
    · simp [min_eq_left h01, max_eq_right h01]
    · rw [min_eq_right h10, max_eq_left h10, residuePair_def, residuePair_def, residueSet_def,
        residueSet_def, Finset.image_insert, Finset.image_singleton,
        Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
  refine ⟨hres_rec, ?_⟩
  rw [robustEstimate_def]; dsimp only; rw [hrec]
  have hN_cast : ∀ l : Fin 2, (N l : ℝ) = M * ((N l / S.M : ℕ) : ℝ) + ((N l % S.M : ℕ) : ℝ) :=
    fun l ↦ by dsimp only [M]; exact_mod_cast (Nat.div_add_mod (N l) S.M).symm
  have hMQ_diff : ∀ l : Fin 2,
      M * (Qhat l : ℝ) + (((N l % S.M : ℕ) : ℝ) - (s_sh l : ℝ) * M) = (N l : ℝ) := fun l ↦ by
    have hQ : (Qhat l : ℝ) = ((N l / S.M : ℕ) : ℝ) + (s_sh l : ℝ) := by
      rw [← Int.cast_natCast (Qhat l), hQhat_eq l]; push_cast; rfl
    rw [hQ, hN_cast l]; ring
  split_ifs with hQ_eq
  · have h01 : Qhat 0 = Qhat 1 := by omega
    have h01R : (Qhat 0 : ℝ) = (Qhat 1 : ℝ) := congrArg Nat.cast h01
    rw [min_eq_left h01.le]
    dsimp only [M] at hMQ_diff hbar
    rcases hbar with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
    · left
      refine ⟨?_, ?_⟩
      · have heq : (S.M : ℝ) * (Qhat 0 : ℝ) + omegaBar hKpos (S.M : ℝ) rTilde 0 - (N 0 : ℝ) =
            omegaBar hKpos (S.M : ℝ) rTilde 0 -
              (((N 0 % S.M : ℕ) : ℝ) - (s_sh 0 : ℝ) * (S.M : ℝ)) := by
          linarith [hMQ_diff 0]
        rwa [heq]
      · have heq : (S.M : ℝ) * (Qhat 0 : ℝ) + omegaBar hKpos (S.M : ℝ) rTilde 1 - (N 1 : ℝ) =
            omegaBar hKpos (S.M : ℝ) rTilde 1 -
              (((N 1 % S.M : ℕ) : ℝ) - (s_sh 1 : ℝ) * (S.M : ℝ)) := by
          rw [h01R]; linarith [hMQ_diff 1]
        rwa [heq]
    · right
      refine ⟨?_, ?_⟩
      · have heq : (S.M : ℝ) * (Qhat 0 : ℝ) + omegaBar hKpos (S.M : ℝ) rTilde 0 - (N 1 : ℝ) =
            omegaBar hKpos (S.M : ℝ) rTilde 0 -
              (((N 1 % S.M : ℕ) : ℝ) - (s_sh 1 : ℝ) * (S.M : ℝ)) := by
          rw [h01R]; linarith [hMQ_diff 1]
        rwa [heq]
      · have heq : (S.M : ℝ) * (Qhat 0 : ℝ) + omegaBar hKpos (S.M : ℝ) rTilde 1 - (N 0 : ℝ) =
            omegaBar hKpos (S.M : ℝ) rTilde 1 -
              (((N 0 % S.M : ℕ) : ℝ) - (s_sh 0 : ℝ) * (S.M : ℝ)) := by
          linarith [hMQ_diff 0]
        rwa [heq]
  · have h01_ne : Qhat 0 ≠ Qhat 1 := fun h ↦ hQ_eq (by simp [h])
    let Kdiff : Finset (Fin K) :=
      @Finset.filter (Fin K) (fun k ↦ min (Qhat 0) (Qhat 1) % S.m k ≠ max (Qhat 0) (Qhat 1) % S.m k)
        (fun _ ↦ Classical.propDecidable _) Finset.univ
    have hKdiff_ne : Kdiff.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hmod : ∀ k : Fin K, min (Qhat 0) (Qhat 1) % S.m k = max (Qhat 0) (Qhat 1) % S.m k := by
        intro k; by_contra hdiff
        have hmem : k ∈ Kdiff :=
          @Finset.mem_filter (Fin K) _ (fun _ ↦ Classical.propDecidable _) _ _ |>.mpr
            ⟨Finset.mem_univ k, hdiff⟩
        rw [hne] at hmem; simp at hmem
      have hd_lt : d < ∏ k : Fin K, S.m k :=
        coprimeDynamicRange_lt_prod hK S.m_strictMono S.m_gt_one
      have heq := modEq_prod_all S.m_pairwise_coprime
        (lt_of_le_of_lt (min_le_left _ _) (lt_trans (hQhat_lt 0) hd_lt))
        (max_lt (lt_trans (hQhat_lt 0) hd_lt) (lt_trans (hQhat_lt 1) hd_lt)) hmod
      exact hQ_eq heq
    have hmcr_bound : ∀ l_true : Fin 2, ∀ l_out : Fin 2,
        (if l_out = 0 then min (Qhat 0) (Qhat 1) else max (Qhat 0) (Qhat 1)) = Qhat l_true →
        |M * (Qhat l_true : ℝ) +
          modifiedCommonRem hKpos S rTilde (min (Qhat 0) (Qhat 1)) (max (Qhat 0) (Qhat 1)) l_out -
          (N l_true : ℝ)| ≤ τ := by
      intro l_true l_out hl_eq
      have hpick : ∀ k ∈ Kdiff,
          (let M' : ℝ := (S.M : ℝ)
           let Qtarget := if l_out = 0 then min (Qhat 0) (Qhat 1) else max (Qhat 0) (Qhat 1)
           let matchIdx : Fin 2 :=
             if (estQuotient hKpos M' rTilde 0 k % (S.m k : ℤ)).toNat = Qtarget % S.m k
             then 0 else 1
           if h : ∃ i : Fin (2 * K),
               circDist M' (rTilde matchIdx k) (combinedCluster hKpos M' rTilde i) = 0 then
             combinedCluster hKpos M' rTilde (Classical.choose h)
           else 0) =
          ((N l_true % S.M : ℕ) : ℝ) + Δr l_true k - (s_sh l_true : ℝ) * M := by
        intro k hk
        dsimp only
        have hkdiff : min (Qhat 0) (Qhat 1) % S.m k ≠ max (Qhat 0) (Qhat 1) % S.m k :=
          (@Finset.mem_filter (Fin K) _ (fun _ ↦ Classical.propDecidable _) _ _ |>.mp hk).2
        have hQ_ne_m : Qhat 0 % S.m k ≠ Qhat 1 % S.m k := by
          rcases le_total (Qhat 0) (Qhat 1) with hle | hle
          · simpa [min_eq_left hle, max_eq_right hle] using hkdiff
          · simpa [min_eq_right hle, max_eq_left hle] using hkdiff.symm
        have hest0 : (estQuotient hKpos M rTilde 0 k % (S.m k : ℤ)).toNat = Qhat 0 % S.m k := by
          rw [hest 0 k]
          exact intCast_mod_add_toNat (s_sh 0)
            (by have := (hQ_range 0).1; have := (hs_b 0).1; omega)
        have hmatch_idx :
            (if (estQuotient hKpos M rTilde 0 k % (S.m k : ℤ)).toNat =
                (if l_out = 0 then min (Qhat 0) (Qhat 1) else max (Qhat 0) (Qhat 1)) % S.m k
              then (0 : Fin 2) else 1) = l_true := by
          rw [hl_eq, hest0]
          fin_cases l_true
          · simp
          · simp [hQ_ne_m]
        dsimp only [M] at hmatch_idx
        rw [hmatch_idx]
        obtain ⟨i_w, hi_w⟩ := hcomb_mem l_true k
        have hcd_w : circDist M (rTilde l_true k) (combinedCluster hKpos M rTilde i_w) = 0 := by
          rw [circDist_eq_zero_iff hMpos, hr l_true k, mod_mul_real_eq S (N l_true) k, hi_w]
          refine ⟨(((N l_true / S.M) % S.m k : ℕ) : ℤ) + s_sh l_true, ?_⟩
          dsimp only [M]; rw [Int.cast_add, Int.cast_natCast]; ring
        have hex : ∃ i : Fin (2 * K),
            circDist M (rTilde l_true k) (combinedCluster hKpos M rTilde i) = 0 := ⟨i_w, hcd_w⟩
        dsimp only [M] at hex
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hsame : circDist M (combinedCluster hKpos M rTilde (Classical.choose hex))
            (combinedCluster hKpos M rTilde i_w) = 0 :=
          circDist_eq_zero_trans hMpos
            ((circDist_eq_zero_symm hMpos).mpr (Classical.choose_spec hex)) hcd_w
        rw [eq_of_circDist_eq_zero_of_abs_lt hMpos hsame (hcomb_diam _ _), hi_w]
      have hcard_ne : (Kdiff.card : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr hKdiff_ne.card_pos).ne'
      have hmcr_eq :
          modifiedCommonRem hKpos S rTilde (min (Qhat 0) (Qhat 1)) (max (Qhat 0) (Qhat 1)) l_out =
            (((N l_true % S.M : ℕ) : ℝ) - (s_sh l_true : ℝ) * M) +
              (∑ k ∈ Kdiff, Δr l_true k) / (Kdiff.card : ℝ) := by
        rw [modifiedCommonRem_eq_avg hKpos S rTilde _ _ l_out Kdiff rfl _ hpick]
        have hconst : ∑ k ∈ Kdiff,
              (((N l_true % S.M : ℕ) : ℝ) + Δr l_true k - (s_sh l_true : ℝ) * M) =
            (Kdiff.card : ℝ) * (((N l_true % S.M : ℕ) : ℝ) - (s_sh l_true : ℝ) * M) +
              ∑ k ∈ Kdiff, Δr l_true k := by
          calc ∑ k ∈ Kdiff, (((N l_true % S.M : ℕ) : ℝ) + Δr l_true k - (s_sh l_true : ℝ) * M)
              = ∑ k ∈ Kdiff, ((((N l_true % S.M : ℕ) : ℝ) - (s_sh l_true : ℝ) * M) +
                  Δr l_true k) := Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (∑ _k ∈ Kdiff, (((N l_true % S.M : ℕ) : ℝ) - (s_sh l_true : ℝ) * M)) +
                  ∑ k ∈ Kdiff, Δr l_true k := Finset.sum_add_distrib
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst, add_div, mul_div_cancel_left₀ _ hcard_ne]
      rw [hmcr_eq]
      have hrem : M * (Qhat l_true : ℝ) + ((((N l_true % S.M : ℕ) : ℝ) - (s_sh l_true : ℝ) * M) +
            (∑ k ∈ Kdiff, Δr l_true k) / (Kdiff.card : ℝ)) - (N l_true : ℝ) =
          (∑ k ∈ Kdiff, Δr l_true k) / (Kdiff.card : ℝ) := by
        linarith [hMQ_diff l_true]
      rw [hrem]
      exact abs_finset_avg_le Kdiff hKdiff_ne (Δr l_true) fun k _ ↦ hΔ l_true k
    rcases le_total (Qhat 0) (Qhat 1) with hle | hle
    · left
      have hm0 : min (Qhat 0) (Qhat 1) = Qhat 0 := min_eq_left hle
      have hm1 : max (Qhat 0) (Qhat 1) = Qhat 1 := max_eq_right hle
      refine ⟨?_, ?_⟩
      · simpa only [hm0] using hmcr_bound 0 0 (by simp [hm0])
      · simpa only [hm1] using hmcr_bound 1 1 (by simp [hm1])
    · right
      have hm0 : min (Qhat 0) (Qhat 1) = Qhat 1 := min_eq_right hle
      have hm1 : max (Qhat 0) (Qhat 1) = Qhat 0 := max_eq_left hle
      refine ⟨?_, ?_⟩
      · simpa only [hm0] using hmcr_bound 1 0 (by simp [hm0])
      · simpa only [hm1] using hmcr_bound 0 1 (by simp [hm1])

/-! ### Repaired Theorem 2 (Ordered and Unordered Variants) -/

private lemma th_n_estimate_repaired_ordered_aux {K : ℕ} (hK : 2 ≤ K) (S : ScaledModuli K)
    (hm_pen : 3 ≤ S.m ⟨K - 2, by omega⟩) (N : Fin 2 → ℕ)
    (hN_lo : ∀ l, S.M ≤ N l) (hN_hi : ∀ l, N l < S.M * (coprimeDynamicRange K S.m - 1))
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ} {τ : ℝ}
    (hr : ∀ l k, rTilde l k = ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < (S.M : ℝ) / 8) :
    let hKpos : 0 < K := by omega
    let p := robustEstimate hKpos S rTilde
    (∀ k : Fin K,
      let Qpair := reconstructCoprimePair S.m (estQuotientResidueSets hKpos S rTilde)
      estQuotientResidueSets hKpos S rTilde k = residuePair (S.m k) Qpair.1 Qpair.2) ∧
    ((|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
     (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ)) := by
  have hKpos : 0 < K := by omega
  set M : ℝ := (S.M : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr S.M_pos
  set r0 : ℝ := ((N 0 % S.M : ℕ) : ℝ)
  set r1 : ℝ := ((N 1 % S.M : ℕ) : ℝ)
  have hr0_b : 0 ≤ r0 ∧ r0 < M :=
    ⟨Nat.cast_nonneg _, by dsimp only [M, r0]; exact_mod_cast Nat.mod_lt (N 0) S.M_pos⟩
  have hr1_b : 0 ≤ r1 ∧ r1 < M :=
    ⟨Nat.cast_nonneg _, by dsimp only [M, r1]; exact_mod_cast Nat.mod_lt (N 1) S.M_pos⟩
  have h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M := fun l k ↦ by
    have hq_eq : rTilde l k =
        M * (((N l / S.M) % S.m k : ℕ) : ℝ) + ((N l % S.M : ℕ) : ℝ) + Δr l k := by
      rw [hr l k, mod_mul_real_eq S (N l) k]
    have hrm := realMod_eq_of_eq_mul_add hMpos (((N l / S.M) % S.m k : ℕ) : ℤ)
      ((N l % S.M : ℕ) : ℝ) (Δr l k) (rTilde l k) (by rw [Int.cast_natCast]; exact hq_eq)
    rw [hrm]; fin_cases l <;> rfl
  by_cases hcase1 : |circDist M r0 r1| < M / 4
  · rcases case1_cluster_decomposition hKpos hMpos hr0_b hr1_b h_mod hΔ hτ hcase1 with
      ⟨hδ_lo, hδ_hi, hdiff, S_sh, σ, hS_lo, hS_hi, hSd_lo, hSd_hi, hcomb_eq, hcomb_diam, hbars⟩
    let δ : ℤ := round ((r0 - r1) / M)
    let r1' : ℝ := r1 + (δ : ℝ) * M
    let s_sh : Fin 2 → ℤ := ![S_sh, S_sh - δ]
    have hs_b : ∀ l : Fin 2, -1 ≤ s_sh l ∧ s_sh l ≤ 1 := fun l ↦ by
      fin_cases l <;> exact ⟨‹_›, ‹_›⟩
    have hω_close : ∀ t : Fin 2,
        |omegaBar hKpos M rTilde t + (S_sh : ℝ) * M - r0| < M / 4 + τ ∧
        |omegaBar hKpos M rTilde t + (S_sh : ℝ) * M - r1'| < M / 4 + τ := by
      have hcd1 : (omegaBar hKpos M rTilde 0 + (S_sh : ℝ) * M) - r0 =
          ((omegaBar hKpos M rTilde 0 + (S_sh : ℝ) * M) - r1') + (r1' - r0) := by ring
      have hcd2 : (omegaBar hKpos M rTilde 0 + (S_sh : ℝ) * M) - r1' =
          ((omegaBar hKpos M rTilde 0 + (S_sh : ℝ) * M) - r0) + (r0 - r1') := by ring
      have hcd3 : (omegaBar hKpos M rTilde 1 + (S_sh : ℝ) * M) - r0 =
          ((omegaBar hKpos M rTilde 1 + (S_sh : ℝ) * M) - r1') + (r1' - r0) := by ring
      have hcd4 : (omegaBar hKpos M rTilde 1 + (S_sh : ℝ) * M) - r1' =
          ((omegaBar hKpos M rTilde 1 + (S_sh : ℝ) * M) - r0) + (r0 - r1') := by ring
      have hr01' : |r1' - r0| < M / 4 := by rwa [abs_sub_comm]
      intro t; rcases fin2_cases_eq t with rfl | rfl <;> rcases hbars with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨lt_of_le_of_lt h0 (by linarith [hMpos]),
          by rw [hcd2]; exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)⟩
      · exact ⟨by rw [hcd1]; exact lt_of_le_of_lt (abs_add_le _ _) (by linarith),
          lt_of_le_of_lt h0 (by linarith [hMpos])⟩
      · exact ⟨by rw [hcd3]; exact lt_of_le_of_lt (abs_add_le _ _) (by linarith),
          lt_of_le_of_lt h1 (by linarith [hMpos])⟩
      · exact ⟨lt_of_le_of_lt h1 (by linarith [hMpos]),
          by rw [hcd4]; exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)⟩
    have hest : ∀ l k,
        estQuotient hKpos M rTilde l k = (((N l / S.M) % S.m k : ℕ) : ℤ) + s_sh l := by
      intro l k; rw [estQuotient_def]
      set t := clusterChoice hKpos M rTilde l k
      fin_cases l
      · have herr_eq : rTilde 0 k - omegaBar hKpos M rTilde t =
            M * (((((N 0 / S.M) % S.m k : ℕ) : ℤ) + S_sh : ℤ) : ℝ) +
              (r0 + Δr 0 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M)) := by
          rw [hr 0 k, mod_mul_real_eq S (N 0) k]
          dsimp only [M, r0]
          rw [Int.cast_add, Int.cast_natCast]
          ring
        have herr_b : |r0 + Δr 0 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M)| < M / 2 := by
          have hsub : r0 + Δr 0 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M) =
              Δr 0 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M - r0) := by ring
          rw [hsub]
          have h1 := abs_sub_le (Δr 0 k) 0 (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M - r0)
          simp only [sub_zero, zero_sub, abs_neg] at h1
          linarith [hΔ 0 k, (hω_close t).1]
        exact round_mul_add_div_eq hMpos _ herr_eq herr_b
      · have herr_eq : rTilde 1 k - omegaBar hKpos M rTilde t =
            M * (((((N 1 / S.M) % S.m k : ℕ) : ℤ) + (S_sh - δ) : ℤ) : ℝ) +
              (r1' + Δr 1 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M)) := by
          rw [hr 1 k, mod_mul_real_eq S (N 1) k]
          dsimp only [M, r1', r1, δ]
          rw [Int.cast_add, Int.cast_sub, Int.cast_natCast]
          ring
        have herr_b : |r1' + Δr 1 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M)| < M / 2 := by
          have hsub : r1' + Δr 1 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M) =
              Δr 1 k - (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M - r1') := by ring
          rw [hsub]
          have h1 := abs_sub_le (Δr 1 k) 0 (omegaBar hKpos M rTilde t + (S_sh : ℝ) * M - r1')
          simp only [sub_zero, zero_sub, abs_neg] at h1
          linarith [hΔ 1 k, (hω_close t).2]
        exact round_mul_add_div_eq hMpos _ herr_eq herr_b
    have hcomb_mem : ∀ l k, ∃ i : Fin (2 * K),
        combinedCluster hKpos M rTilde i =
          ((N l % S.M : ℕ) : ℝ) + Δr l k - (s_sh l : ℝ) * M := by
      intro l k; fin_cases l
      · refine ⟨σ.symm ⟨k.val, by omega⟩, ?_⟩
        simp only [hcomb_eq, Equiv.apply_symm_apply]
        simp [k.isLt, s_sh, r0]
      · refine ⟨σ.symm ⟨K + k.val, by omega⟩, ?_⟩
        simp only [hcomb_eq, Equiv.apply_symm_apply]
        have hnk : ¬ K + k.val < K := by omega
        have hsub : (⟨K + k.val - K, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
        simp only [hnk, dite_false, hsub, s_sh]
        dsimp only [r1', r1, δ]; push_cast; ring
    have hbar' : (|omegaBar hKpos M rTilde 0 - (r0 - (s_sh 0 : ℝ) * M)| ≤ τ ∧
          |omegaBar hKpos M rTilde 1 - (r1 - (s_sh 1 : ℝ) * M)| ≤ τ) ∨
        (|omegaBar hKpos M rTilde 0 - (r1 - (s_sh 1 : ℝ) * M)| ≤ τ ∧
          |omegaBar hKpos M rTilde 1 - (r0 - (s_sh 0 : ℝ) * M)| ≤ τ) := by
      have heq0 : ∀ w : ℝ, w + (S_sh : ℝ) * M - r0 = w - (r0 - (s_sh 0 : ℝ) * M) := fun w ↦ by
        simp only [s_sh, Matrix.cons_val_zero]; ring
      have heq1 : ∀ w : ℝ, w + (S_sh : ℝ) * M - r1' = w - (r1 - (s_sh 1 : ℝ) * M) := fun w ↦ by
        simp only [s_sh, Matrix.cons_val_one, Matrix.cons_val_zero]; dsimp only [r1', δ]
        push_cast; ring
      rcases hbars with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; exact ⟨by rwa [← heq0], by rwa [← heq1]⟩
      · right; exact ⟨by rwa [← heq1], by rwa [← heq0]⟩
    exact ordered_th_n_estimate_of_clusters hK S hm_pen N hN_lo hN_hi hr hΔ s_sh hs_b hest
      (fun i j ↦ lt_trans (hcomb_diam i j) (by dsimp only [M]; linarith [hMpos]))
      hcomb_mem hbar'
  · have hcase2 : M / 4 ≤ |circDist M r0 r1| := not_lt.mp hcase1
    rcases case2_cluster_decomposition hKpos hMpos hr0_b hr1_b h_mod hΔ hτ hcase2 with
      ⟨t0, s0, s1, ρ₀, ρ₁, hs0l, hs0h, hs1l, hs1h, hcomb_diam, hchoices, hcase⟩
    let s_sh : Fin 2 → ℤ := ![s0, s1]
    have hs_b : ∀ l : Fin 2, -1 ≤ s_sh l ∧ s_sh l ≤ 1 := fun l ↦ by
      fin_cases l <;> exact ⟨‹_›, ‹_›⟩
    have havg0 : |(∑ k : Fin K, Δr 0 k) / (K : ℝ)| ≤ τ := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        abs_finset_avg_le Finset.univ ⟨⟨0, hKpos⟩, Finset.mem_univ _⟩ (Δr 0) fun k _ ↦ hΔ 0 k
    have havg1 : |(∑ k : Fin K, Δr 1 k) / (K : ℝ)| ≤ τ := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        abs_finset_avg_le Finset.univ ⟨⟨0, hKpos⟩, Finset.mem_univ _⟩ (Δr 1) fun k _ ↦ hΔ 1 k
    have hw_eq : ∀ k : Fin K,
        omegaBar hKpos M rTilde (clusterChoice hKpos M rTilde 0 k) =
          r0 - (s0 : ℝ) * M + (∑ j : Fin K, Δr 0 j) / (K : ℝ) ∧
        omegaBar hKpos M rTilde (clusterChoice hKpos M rTilde 1 k) =
          r1 - (s1 : ℝ) * M + (∑ j : Fin K, Δr 1 j) / (K : ℝ) := fun k ↦ by
      rcases hchoices k with ⟨hc0, hc1⟩
      rcases hcase with ⟨ht0, _, _, hw0, hw1⟩ | ⟨ht0, _, _, hw0, hw1⟩
      · simp only [ht0, ite_true] at hc0 hc1
        rw [hc0, hc1, hw0, hw1]; exact ⟨rfl, rfl⟩
      · simp only [ht0, Fin.reduceEq, ite_false] at hc0 hc1
        rw [hc0, hc1, hw0, hw1]; exact ⟨rfl, rfl⟩
    have hest : ∀ l k,
        estQuotient hKpos M rTilde l k = (((N l / S.M) % S.m k : ℕ) : ℤ) + s_sh l := by
      intro l k; rw [estQuotient_def]
      rcases hw_eq k with ⟨hw0, hw1⟩
      fin_cases l
      · have herr_eq : rTilde 0 k - omegaBar hKpos M rTilde (clusterChoice hKpos M rTilde 0 k) =
            M * (((((N 0 / S.M) % S.m k : ℕ) : ℤ) + s0 : ℤ) : ℝ) +
              (Δr 0 k - (∑ j : Fin K, Δr 0 j) / (K : ℝ)) := by
          rw [hr 0 k, mod_mul_real_eq S (N 0) k, hw0]
          dsimp only [M, r0]
          rw [Int.cast_add, Int.cast_natCast]
          ring
        have herr_b : |Δr 0 k - (∑ j : Fin K, Δr 0 j) / (K : ℝ)| < M / 2 := by
          have h1 := abs_sub_le (Δr 0 k) 0 ((∑ j : Fin K, Δr 0 j) / (K : ℝ))
          simp only [sub_zero, zero_sub, abs_neg] at h1
          linarith [hΔ 0 k, havg0]
        exact round_mul_add_div_eq hMpos _ herr_eq herr_b
      · have herr_eq : rTilde 1 k - omegaBar hKpos M rTilde (clusterChoice hKpos M rTilde 1 k) =
            M * (((((N 1 / S.M) % S.m k : ℕ) : ℤ) + s1 : ℤ) : ℝ) +
              (Δr 1 k - (∑ j : Fin K, Δr 1 j) / (K : ℝ)) := by
          rw [hr 1 k, mod_mul_real_eq S (N 1) k, hw1]
          dsimp only [M, r1]
          rw [Int.cast_add, Int.cast_natCast]
          ring
        have herr_b : |Δr 1 k - (∑ j : Fin K, Δr 1 j) / (K : ℝ)| < M / 2 := by
          have h1 := abs_sub_le (Δr 1 k) 0 ((∑ j : Fin K, Δr 1 j) / (K : ℝ))
          simp only [sub_zero, zero_sub, abs_neg] at h1
          linarith [hΔ 1 k, havg1]
        exact round_mul_add_div_eq hMpos _ herr_eq herr_b
    have hcomb_mem : ∀ l k, ∃ i : Fin (2 * K),
        combinedCluster hKpos M rTilde i =
          ((N l % S.M : ℕ) : ℝ) + Δr l k - (s_sh l : ℝ) * M := by
      intro l k
      rcases hcase with ⟨_, hsh, hc2, _⟩ | ⟨_, hsh, hc2, _⟩
      · fin_cases l
        · refine ⟨⟨(ρ₀.symm k).val, by omega⟩, ?_⟩
          rw [combinedCluster_def, dite_eq_left_of_eq_true (eq_true (ρ₀.symm k).isLt)]
          simpa [s_sh, r0] using hsh (ρ₀.symm k)
        · refine ⟨⟨K + (ρ₁.symm k).val, by omega⟩, ?_⟩
          have hk : ¬ K + (ρ₁.symm k).val < K := by omega
          have hsub : (⟨K + (ρ₁.symm k).val - K, by omega⟩ : Fin K) = ρ₁.symm k :=
            Fin.ext (by dsimp; omega)
          rw [combinedCluster_def, dite_eq_right_of_eq_false (eq_false hk), hsub]
          simpa [s_sh, r1] using hc2 (ρ₁.symm k)
      · fin_cases l
        · refine ⟨⟨K + (ρ₀.symm k).val, by omega⟩, ?_⟩
          have hk : ¬ K + (ρ₀.symm k).val < K := by omega
          have hsub : (⟨K + (ρ₀.symm k).val - K, by omega⟩ : Fin K) = ρ₀.symm k :=
            Fin.ext (by dsimp; omega)
          rw [combinedCluster_def, dite_eq_right_of_eq_false (eq_false hk), hsub]
          simpa [s_sh, r0] using hc2 (ρ₀.symm k)
        · refine ⟨⟨(ρ₁.symm k).val, by omega⟩, ?_⟩
          rw [combinedCluster_def, dite_eq_left_of_eq_true (eq_true (ρ₁.symm k).isLt)]
          simpa [s_sh, r1] using hsh (ρ₁.symm k)
    have hbar' : (|omegaBar hKpos M rTilde 0 - (r0 - (s_sh 0 : ℝ) * M)| ≤ τ ∧
          |omegaBar hKpos M rTilde 1 - (r1 - (s_sh 1 : ℝ) * M)| ≤ τ) ∨
        (|omegaBar hKpos M rTilde 0 - (r1 - (s_sh 1 : ℝ) * M)| ≤ τ ∧
          |omegaBar hKpos M rTilde 1 - (r0 - (s_sh 0 : ℝ) * M)| ≤ τ) := by
      rcases hcase with ⟨_, _, _, hw0, hw1⟩ | ⟨_, _, _, hw0, hw1⟩
      · left; exact ⟨by simpa [s_sh, hw0] using havg0, by simpa [s_sh, hw1] using havg1⟩
      · right; exact ⟨by simpa [s_sh, hw0] using havg1, by simpa [s_sh, hw1] using havg0⟩
    exact ordered_th_n_estimate_of_clusters hK S hm_pen N hN_lo hN_hi hr hΔ s_sh hs_b hest
      hcomb_diam hcomb_mem hbar'

/-- Repaired Theorem 2 (`eq. (44)`) for ordered erroneous remainders on the
sharp interior range $M \le N_1, N_2 < M (d - 1)$ ($1 \le Q_l \le d - 2$). -/
theorem th_n_estimate_repaired_ordered {K : ℕ} (hK : 2 ≤ K) (S : ScaledModuli K)
    (hm_pen : 3 ≤ S.m ⟨K - 2, by omega⟩) (N : Fin 2 → ℕ)
    (hN_lo : ∀ l, S.M ≤ N l) (hN_hi : ∀ l, N l < S.M * (coprimeDynamicRange K S.m - 1))
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ} {τ : ℝ}
    (hr : ∀ l k, rTilde l k = ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < (S.M : ℝ) / 8) :
    let p := robustEstimate (by omega : 0 < K) S rTilde
    (|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
      (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ) :=
  (th_n_estimate_repaired_ordered_aux hK S hm_pen N hN_lo hN_hi hr hΔ hτ).2

/-- Repaired Theorem 2 (`eq. (44)`) for arbitrary unordered per-modulus
remainder selections $\tilde R_k(N_1, N_2)$ on the sharp interior range
$M \le N_1, N_2 < M (d - 1)$. -/
theorem th_n_estimate_repaired {K : ℕ} (hK : 2 ≤ K) (S : ScaledModuli K)
    (hm_pen : 3 ≤ S.m ⟨K - 2, by omega⟩) (N : Fin 2 → ℕ)
    (hN_lo : ∀ l, S.M ≤ N l) (hN_hi : ∀ l, N l < S.M * (coprimeDynamicRange K S.m - 1))
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ} {τ : ℝ}
    (hr : ∀ k : Fin K, ∃ π : Equiv.Perm (Fin 2),
      ∀ l : Fin 2, rTilde l k = ((N (π l) % S.scaledMod k : ℕ) : ℝ) + Δr (π l) k)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < (S.M : ℝ) / 8) :
    let p := robustEstimate (by omega : 0 < K) S rTilde
    (|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
      (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ) := by
  choose π hπ using hr
  let rOrd : Fin 2 → Fin K → ℝ := fun l k ↦ ((N l % S.scaledMod k : ℕ) : ℝ) + Δr l k
  have haux := th_n_estimate_repaired_ordered_aux hK S hm_pen N hN_lo hN_hi
    (rTilde := rOrd) (fun _ _ ↦ rfl) hΔ hτ
  have heq := robustEstimate_eq_of_perm (by omega : 0 < K) S rTilde rOrd π
    (fun l k ↦ hπ k l) haux.1
  dsimp only
  rw [heq]
  exact haux.2

/-- Specialization of `th_n_estimate_repaired` to $\tau = \max_{l,k} |\Delta r_{l,k}|$. -/
theorem th_n_estimate_repaired_maxErr {K : ℕ} (hK : 2 ≤ K) (S : ScaledModuli K)
    (hm_pen : 3 ≤ S.m ⟨K - 2, by omega⟩) (N : Fin 2 → ℕ)
    (hN_lo : ∀ l, S.M ≤ N l) (hN_hi : ∀ l, N l < S.M * (coprimeDynamicRange K S.m - 1))
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (hr : ∀ k : Fin K, ∃ π : Equiv.Perm (Fin 2),
      ∀ l : Fin 2, rTilde l k = ((N (π l) % S.scaledMod k : ℕ) : ℝ) + Δr (π l) k)
    (hτ : maxErr (by omega : 0 < K) Δr < (S.M : ℝ) / 8) :
    let p := robustEstimate (by omega : 0 < K) S rTilde
    (|p.1 - (N 0 : ℝ)| ≤ maxErr (by omega : 0 < K) Δr ∧
       |p.2 - (N 1 : ℝ)| ≤ maxErr (by omega : 0 < K) Δr) ∨
      (|p.1 - (N 1 : ℝ)| ≤ maxErr (by omega : 0 < K) Δr ∧
       |p.2 - (N 0 : ℝ)| ≤ maxErr (by omega : 0 < K) Δr) :=
  th_n_estimate_repaired hK S hm_pen N hN_lo hN_hi hr (abs_le_maxErr _ Δr) hτ

/-- Specialization of `th_n_estimate_repaired` under Theorem 1 standing
conditions ($K \ge 3$, $m_0 \ge 3$), phrasing the upper bound directly against
$D_2(\mathcal{M}) - M = M (d - 1)$. -/
theorem th_n_estimate_repaired_scaled {K : ℕ} (hK : 3 ≤ K) (S : ScaledModuli K)
    (hm0 : 3 ≤ S.m ⟨0, by omega⟩) (N : Fin 2 → ℕ)
    (hN_lo : ∀ l, S.M ≤ N l) (hN_hi : ∀ l, N l < dynamicRange K 2 S.scaledMod - S.M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ} {τ : ℝ}
    (hr : ∀ k : Fin K, ∃ π : Equiv.Perm (Fin 2),
      ∀ l : Fin 2, rTilde l k = ((N (π l) % S.scaledMod k : ℕ) : ℝ) + Δr (π l) k)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < (S.M : ℝ) / 8) :
    let p := robustEstimate (by omega : 0 < K) S rTilde
    (|p.1 - (N 0 : ℝ)| ≤ τ ∧ |p.2 - (N 1 : ℝ)| ≤ τ) ∨
      (|p.1 - (N 1 : ℝ)| ≤ τ ∧ |p.2 - (N 0 : ℝ)| ≤ τ) := by
  have hm_pen : 3 ≤ S.m ⟨K - 2, by omega⟩ :=
    le_trans hm0 (S.m_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hN_hi' : ∀ l, N l < S.M * (coprimeDynamicRange K S.m - 1) := fun l ↦ by
    have hD := dynamicRange_scaled_eq hK S hm0
    have hlt := hN_hi l
    rw [hD] at hlt
    rwa [Nat.mul_sub_left_distrib, mul_one]
  exact th_n_estimate_repaired (by omega) S hm_pen N hN_lo hN_hi' hr hΔ hτ

/-! ### Integer Rounding Bound (`[\hat N_l]`) -/

private lemma round_sub_nat_bounds {x : ℝ} {n : ℕ} {τ : ℝ} (h : |x - (n : ℝ)| ≤ τ) :
    |round x - (n : ℤ)| ≤ ⌊τ + 1 / 2⌋ ∧ |(round x : ℝ) - (n : ℝ)| ≤ τ + 1 / 2 ∧
      (τ < 1 / 2 → round x = (n : ℤ)) := by
  rw [abs_le] at h
  have h1 : (round x : ℝ) ≤ x + 1 / 2 := round_le_add_half x
  have h2 : x - 1 / 2 < (round x : ℝ) := sub_half_lt_round x
  have hreal : |(round x : ℝ) - (n : ℝ)| ≤ τ + 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hz1 : round x - (n : ℤ) ≤ ⌊τ + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hz2 : -(round x - (n : ℤ)) ≤ ⌊τ + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hint : |round x - (n : ℤ)| ≤ ⌊τ + 1 / 2⌋ := abs_le.mpr ⟨by omega, hz1⟩
  refine ⟨hint, hreal, fun hlt ↦ ?_⟩
  have hnonneg : 0 ≤ τ := le_trans (abs_nonneg _) (abs_le.mpr h)
  have hfl0 : ⌊τ + 1 / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl0, abs_nonpos_iff, sub_eq_zero] at hint
  exact hint

/-- Rounded integer estimates $\big\{[\hat N_1], [\hat N_2]\big\}$ satisfy
$|[\hat N_l] - N_l| \le \lfloor \tau + 1 / 2 \rfloor \le \tau + 1 / 2$, with exact integer
recovery when $\tau < 1 / 2$. -/
theorem th_n_estimate_repaired_round {K : ℕ} (hK : 2 ≤ K) (S : ScaledModuli K)
    (hm_pen : 3 ≤ S.m ⟨K - 2, by omega⟩) (N : Fin 2 → ℕ)
    (hN_lo : ∀ l, S.M ≤ N l) (hN_hi : ∀ l, N l < S.M * (coprimeDynamicRange K S.m - 1))
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ} {τ : ℝ}
    (hr : ∀ k : Fin K, ∃ π : Equiv.Perm (Fin 2),
      ∀ l : Fin 2, rTilde l k = ((N (π l) % S.scaledMod k : ℕ) : ℝ) + Δr (π l) k)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < (S.M : ℝ) / 8) :
    let p := robustEstimate (by omega : 0 < K) S rTilde
    (|round p.1 - (N 0 : ℤ)| ≤ ⌊τ + 1 / 2⌋ ∧ |round p.2 - (N 1 : ℤ)| ≤ ⌊τ + 1 / 2⌋ ∧
       |(round p.1 : ℝ) - (N 0 : ℝ)| ≤ τ + 1 / 2 ∧ |(round p.2 : ℝ) - (N 1 : ℝ)| ≤ τ + 1 / 2 ∧
       (τ < 1 / 2 → round p.1 = (N 0 : ℤ) ∧ round p.2 = (N 1 : ℤ))) ∨
      (|round p.1 - (N 1 : ℤ)| ≤ ⌊τ + 1 / 2⌋ ∧ |round p.2 - (N 0 : ℤ)| ≤ ⌊τ + 1 / 2⌋ ∧
       |(round p.1 : ℝ) - (N 1 : ℝ)| ≤ τ + 1 / 2 ∧ |(round p.2 : ℝ) - (N 0 : ℝ)| ≤ τ + 1 / 2 ∧
       (τ < 1 / 2 → round p.1 = (N 1 : ℤ) ∧ round p.2 = (N 0 : ℤ))) := by
  rcases th_n_estimate_repaired hK S hm_pen N hN_lo hN_hi hr hΔ hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a1, b1, c1⟩ := round_sub_nat_bounds h1
    obtain ⟨a2, b2, c2⟩ := round_sub_nat_bounds h2
    exact Or.inl ⟨a1, a2, b1, b2, fun h ↦ ⟨c1 h, c2 h⟩⟩
  · obtain ⟨a1, b1, c1⟩ := round_sub_nat_bounds h1
    obtain ⟨a2, b2, c2⟩ := round_sub_nat_bounds h2
    exact Or.inr ⟨a1, a2, b1, b2, fun h ↦ ⟨c1 h, c2 h⟩⟩

/-! ### Example 5 Verification -/

/-- Remainder error matrix $\Delta r_{l,k}$ for Example 5 comparing `ex3RTilde` against the true
remainders of `N = ![1098, 1898]` modulo `example1Moduli` (`300, 500, 700`). -/
@[expose] def ex5DeltaR : Fin 2 → Fin 3 → ℝ :=
  ![![11, -6, -1], ![10, 1, 9]]

private lemma ex5DeltaR_def : ex5DeltaR = ![![11, -6, -1], ![10, 1, 9]] := rfl

/-- Example 5 (`GCRT_one_cloumn.tex`, Section 4): for $M = 100$,
$(m_0, m_1, m_2) = (3, 5, 7)$, $\{N_1, N_2\} = \{1098, 1898\}$, and `ex3RTilde`, the maximum
remainder error is $\tau = 11 < 100 / 8 = 12.5$, `combinedCluster` equals `![-8, -3, -1, 7, 8, 9]`,
the modified common remainders are `-2 / 3` and `14 / 3`, `robustEstimate` returns
`(1099 + 1 / 3, 1904 + 2 / 3)`, and the rounded estimates `(1099, 1905)` have maximum integer
error `7 ≤ 11`. -/
theorem example5_evaluation :
    let S := example1Moduli
    let N : Fin 2 → ℕ := ![1098, 1898]
    (∀ l k, ex3RTilde l k = ((N l % S.scaledMod k : ℕ) : ℝ) + ex5DeltaR l k) ∧
    maxErr (by decide : 0 < 3) ex5DeltaR = 11 ∧
    maxErr (by decide : 0 < 3) ex5DeltaR < (S.M : ℝ) / 8 ∧
    combinedCluster (by decide : 0 < 3) 100 ex3RTilde = ![-8, -3, -1, 7, 8, 9] ∧
    modifiedCommonRem (by decide : 0 < 3) S ex3RTilde 11 19 0 = -2 / 3 ∧
    modifiedCommonRem (by decide : 0 < 3) S ex3RTilde 11 19 1 = 14 / 3 ∧
    robustEstimate (by decide : 0 < 3) S ex3RTilde = (1099 + 1 / 3, 1904 + 2 / 3) ∧
    round (robustEstimate (by decide : 0 < 3) S ex3RTilde).1 = 1099 ∧
    round (robustEstimate (by decide : 0 < 3) S ex3RTilde).2 = 1905 ∧
    |round (robustEstimate (by decide : 0 < 3) S ex3RTilde).1 - (N 0 : ℤ)| = 1 ∧
    |round (robustEstimate (by decide : 0 < 3) S ex3RTilde).2 - (N 1 : ℤ)| = 7 ∧
    |(robustEstimate (by decide : 0 < 3) S ex3RTilde).1 - (N 0 : ℝ)| ≤ 11 ∧
    |(robustEstimate (by decide : 0 < 3) S ex3RTilde).2 - (N 1 : ℝ)| ≤ 11 := by
  dsimp only
  have hmod : ∀ l k, ex3RTilde l k =
      (((![1098, 1898] : Fin 2 → ℕ) l % example1Moduli.scaledMod k : ℕ) : ℝ) +
        ex5DeltaR l k := fun l k ↦ by
    rw [ex3RTilde_def, ex5DeltaR_def]
    simp only [ScaledModuli.scaledMod_def, example1Moduli_M, example1Moduli_m]
    fin_cases l <;> fin_cases k <;> norm_num
  have hmax : maxErr (by decide : 0 < 3) ex5DeltaR = 11 := by
    refine le_antisymm ?_ ?_
    · rw [maxErr_def, ex5DeltaR_def]
      refine max_le ?_ ?_ <;> refine Finset.sup'_le _ _ fun k _ ↦ ?_ <;> fin_cases k <;> norm_num
    · simpa [ex5DeltaR_def] using abs_le_maxErr (by decide : 0 < 3) ex5DeltaR 0 0
  have hcomb : combinedCluster (by decide : 0 < 3) 100 ex3RTilde = ![-8, -3, -1, 7, 8, 9] := by
    ext i; rw [combinedCluster_def]; fin_cases i <;>
      simp [ex4_shiftedCluster1, ex3_cluster2]
  have hpick : ∀ (x y : ℝ) (z : ℤ),
      x - y = (z : ℝ) * 100 →
      (∀ i : Fin 6, circDist 100 x (combinedCluster (by decide : 0 < 3) 100 ex3RTilde i) = 0 →
        combinedCluster (by decide : 0 < 3) 100 ex3RTilde i = y) →
      (∃ j : Fin 6, circDist 100 x (combinedCluster (by decide : 0 < 3) 100 ex3RTilde j) = 0) →
      (if h : ∃ i : Fin 6,
          circDist 100 x (combinedCluster (by decide : 0 < 3) 100 ex3RTilde i) = 0 then
        combinedCluster (by decide : 0 < 3) 100 ex3RTilde (Classical.choose h)
      else 0) = y := fun x y z hz huniq hex ↦ by
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact huniq (Classical.choose hex) (Classical.choose_spec hex)
  have huniq : ∀ i j : Fin 6,
      |combinedCluster (by decide : 0 < 3) 100 ex3RTilde i -
        combinedCluster (by decide : 0 < 3) 100 ex3RTilde j| < 100 := fun i j ↦ by
    rw [hcomb]; fin_cases i <;> fin_cases j <;> norm_num
  have hfrom : ∀ (x : ℝ) (i₀ : Fin 6) (z : ℤ),
      x - combinedCluster (by decide : 0 < 3) 100 ex3RTilde i₀ = (z : ℝ) * 100 →
      (if h : ∃ i : Fin 6,
          circDist 100 x (combinedCluster (by decide : 0 < 3) 100 ex3RTilde i) = 0 then
        combinedCluster (by decide : 0 < 3) 100 ex3RTilde (Classical.choose h)
      else 0) = combinedCluster (by decide : 0 < 3) 100 ex3RTilde i₀ := fun x i₀ z hz ↦ by
    have hcd0 : circDist 100 x (combinedCluster (by decide : 0 < 3) 100 ex3RTilde i₀) = 0 :=
      (circDist_eq_zero_iff (by norm_num)).mpr ⟨z, hz⟩
    refine hpick x _ z hz (fun i hi ↦ ?_) ⟨i₀, hcd0⟩
    have h0 := circDist_eq_zero_trans (by norm_num) ((circDist_eq_zero_symm (by norm_num)).mpr hi)
      hcd0
    exact eq_of_circDist_eq_zero_of_abs_lt (by norm_num) h0 (huniq i i₀)
  have hm0 : modifiedCommonRem (by decide : 0 < 3) example1Moduli ex3RTilde 11 19 0 = -2 / 3 := by
    rw [modifiedCommonRem_def]; dsimp only
    rw [example1Moduli_M, Nat.cast_ofNat]
    rw [@Finset.filter_true_of_mem _ _ (fun _ ↦ Classical.propDecidable _) _
      (fun k _ ↦ by rw [example1Moduli_m]; fin_cases k <;> decide),
      Finset.card_univ, Fintype.card_fin]
    simp only [ite_true]
    rw [Fin.sum_univ_three]
    have hm_idx : ∀ k : Fin 3,
        (if (estQuotient (by decide : 0 < 3) 100 ex3RTilde 0 k %
            (example1Moduli.m k : ℤ)).toNat = 11 % example1Moduli.m k then
          (0 : Fin 2) else 1) = 0 := fun k ↦ by
      rw [ex4_estQuotient 0 k, example1Moduli_m]; fin_cases k <;> decide
    simp only [hm_idx 0, hm_idx 1, hm_idx 2]
    rw [hfrom (ex3RTilde 0 0) ⟨5, by decide⟩ 2
        (by rw [hcomb, ex3RTilde_def]; norm_num),
      hfrom (ex3RTilde 0 1) ⟨0, by decide⟩ 1
        (by rw [hcomb, ex3RTilde_def]; norm_num),
      hfrom (ex3RTilde 0 2) ⟨1, by decide⟩ 4
        (by rw [hcomb, ex3RTilde_def]; norm_num),
      hcomb]
    norm_num
  have hm1 : modifiedCommonRem (by decide : 0 < 3) example1Moduli ex3RTilde 11 19 1 = 14 / 3 := by
    rw [modifiedCommonRem_def]; dsimp only
    rw [example1Moduli_M, Nat.cast_ofNat]
    rw [@Finset.filter_true_of_mem _ _ (fun _ ↦ Classical.propDecidable _) _
      (fun k _ ↦ by rw [example1Moduli_m]; fin_cases k <;> decide),
      Finset.card_univ, Fintype.card_fin]
    simp only [Fin.reduceEq, ite_false]
    rw [Fin.sum_univ_three]
    have hm_idx : ∀ k : Fin 3,
        (if (estQuotient (by decide : 0 < 3) 100 ex3RTilde 0 k %
            (example1Moduli.m k : ℤ)).toNat = 19 % example1Moduli.m k then
          (0 : Fin 2) else 1) = 1 := fun k ↦ by
      rw [ex4_estQuotient 0 k, example1Moduli_m]; fin_cases k <;> decide
    simp only [hm_idx 0, hm_idx 1, hm_idx 2]
    rw [hfrom (ex3RTilde 1 0) ⟨4, by decide⟩ 1
        (by rw [hcomb, ex3RTilde_def]; norm_num),
      hfrom (ex3RTilde 1 1) ⟨2, by decide⟩ 4
        (by rw [hcomb, ex3RTilde_def]; norm_num),
      hfrom (ex3RTilde 1 2) ⟨3, by decide⟩ 5
        (by rw [hcomb, ex3RTilde_def]; norm_num),
      hcomb]
    norm_num
  have hrob : robustEstimate (by decide : 0 < 3) example1Moduli ex3RTilde =
      (1099 + 1 / 3, 1904 + 2 / 3) := by
    rw [robustEstimate_def]; dsimp only; rw [ex4_reconstructCoprimePair]
    split_ifs with hq
    · norm_num at hq
    · rw [hm0, hm1, example1Moduli_M]; ext <;> norm_num
  have hr1 : round (robustEstimate (by decide : 0 < 3) example1Moduli ex3RTilde).1 = 1099 := by
    rw [hrob, round_eq_iff]; norm_num
  have hr2 : round (robustEstimate (by decide : 0 < 3) example1Moduli ex3RTilde).2 = 1905 := by
    rw [hrob, round_eq_iff]; norm_num
  refine ⟨hmod, hmax, by rw [hmax, example1Moduli_M]; norm_num, hcomb, hm0, hm1, hrob, hr1, hr2,
    ?_, ?_, ?_, ?_⟩
  · rw [hr1]; norm_num
  · rw [hr2]; norm_num
  · rw [hrob]; norm_num
  · rw [hrob]; norm_num

end

end Papers.arxiv_1510_03277

