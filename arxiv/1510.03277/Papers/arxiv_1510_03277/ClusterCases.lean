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

public import Papers.arxiv_1510_03277.Defs
import Papers.arxiv_1510_03277.CyclicSort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust Generalized CRT for Two Integers: Case 1 and Case 2 Cluster Analysis

Core Case 1 ($|d_M(r_0, r_1)| < M / 4$) and Case 2 ($M / 4 \le |d_M(r_0, r_1)|$) cluster
decompositions supporting Lemma 2, Corollary 2, and Appendix B of
`arXiv:1510.03277v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1510_03277.case1_core`: full Case 1 cluster gap, diameter, and average bounds.
- `Papers.arxiv_1510_03277.dist_bounds_of_M4_le_abs_circDist`: separation bounds
  $M / 4 \le b - a \le 3 M / 4$ for ordered remainders with $|d_M(a, b)| \ge M / 4$.
- `Papers.arxiv_1510_03277.case2_ordered_decomp`: Case 2 cluster identification for ordered
  remainders.
- `Papers.arxiv_1510_03277.d_kM8_core`: unified Lemma 2 core for both cases.

## Source correspondence

- `GCRT_one_cloumn.tex`, Section 4, Lemma 2, and Appendix B.
-/

namespace Papers.arxiv_1510_03277

public section

private lemma interval_abs_diff_lt {ι : Type*} {f : ι → ℝ} {a b d : ℝ}
    (hb : ∀ x : ι, a ≤ f x ∧ f x ≤ b) (hd : b - a < d) (i j : ι) : |f i - f j| < d := by
  rw [abs_lt]; constructor <;> linarith [(hb i).1, (hb i).2, (hb j).1, (hb j).2]

/-- Case 1 core decomposition ($|d_M(r_0, r_1)| < M / 4$): proves uniqueness of the splitting
index, $2\tau$ cluster diameter bounds, $M / 2$ combined cluster diameter, and $\tau$-accurate
cluster averages around $r_0$ and $r_1 + \delta M$. -/
lemma case1_core {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8)
    (hcase1 : |circDist M r0 r1| < M / 4) :
    (∃! k : Fin K, M / 2 < pairedGap M (sortedCommonRem M rTilde) k) ∧
      M / 2 < pairedGap M (sortedCommonRem M rTilde) (splitIndex hK M rTilde) ∧
      cluster1 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
        cluster1 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ ∧
      cluster2 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
        cluster2 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ ∧
      (let δ : ℤ := round ((r0 - r1) / M);
       let r1' : ℝ := r1 + (δ : ℝ) * M;
       -1 ≤ δ ∧ δ ≤ 1 ∧ |r0 - r1'| < M / 4 ∧
         ∃ (S : ℤ) (σ : Equiv.Perm (Fin (2 * K))),
           -1 ≤ S ∧ S ≤ 1 ∧ -1 ≤ S - δ ∧ S - δ ≤ 1 ∧
           (∀ i : Fin (2 * K),
             combinedCluster hK M rTilde i =
               (if h : (σ i).val < K then r0 + Δr 0 ⟨(σ i).val, h⟩
                else r1' + Δr 1 ⟨(σ i).val - K, by omega⟩) - (S : ℝ) * M) ∧
           (∀ i j : Fin (2 * K),
             |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M / 2) ∧
           ((|omegaBar hK M rTilde 0 + (S : ℝ) * M - r0| ≤ τ ∧
               |omegaBar hK M rTilde 1 + (S : ℝ) * M - r1'| ≤ τ) ∨
             (|omegaBar hK M rTilde 0 + (S : ℝ) * M - r1'| ≤ τ ∧
               |omegaBar hK M rTilde 1 + (S : ℝ) * M - r0| ≤ τ))) := by
  have h2K : 0 < 2 * K := by omega
  let δ : ℤ := round ((r0 - r1) / M)
  let r1' : ℝ := r1 + (δ : ℝ) * M
  have hcd : r0 - r1' = circDist M r0 r1 := by dsimp only [r1', δ]; rw [circDist_def]; ring
  have hr01' : |r0 - r1'| < M / 4 := by rwa [hcd]
  have hr01'_b := abs_lt.mp hr01'
  obtain ⟨hδ_lo, hδ_hi⟩ := int_bounds_of_mul_lt hM
    (by linarith [hr0.1, hr1.2]) (by linarith [hr0.2, hr1.1])
  let orig : Fin (2 * K) → ℝ :=
    fun i ↦ if h : i.val < K then r0 + Δr 0 ⟨i.val, h⟩ else r1' + Δr 1 ⟨i.val - K, by omega⟩
  let σ_c := Tuple.sort orig
  let c := orig ∘ σ_c
  have hc_mono : Monotone c := Tuple.monotone_sort orig
  have hfA : ∀ k, r0 - τ ≤ r0 + Δr 0 k ∧ r0 + Δr 0 k ≤ r0 + τ := fun k ↦ by
    have h := abs_le.mp (hΔ 0 k); constructor <;> linarith
  have hfB : ∀ k, r1' - τ ≤ r1' + Δr 1 k ∧ r1' + Δr 1 k ≤ r1' + τ := fun k ↦ by
    have h := abs_le.mp (hΔ 1 k); constructor <;> linarith
  rcases sorted_halves_bounds hK (fun k ↦ r0 + Δr 0 k) (fun k ↦ r1' + Δr 1 k)
      hfA hfB c hc_mono σ_c (fun _ ↦ rfl) with
    ⟨hc0_min, hcLast_max, hcKm1_A, hcKm1_B, hA0_cK, hB0_cK⟩
  let lo : Fin K → ℝ := fun j ↦ c ⟨j.val, by omega⟩
  let hi : Fin K → ℝ := fun j ↦ c ⟨K + j.val, by omega⟩
  have h_lh : (∀ j : Fin K, |lo j - r0| ≤ τ ∧ |hi j - r1'| ≤ τ) ∨
      (∀ j : Fin K, |lo j - r1'| ≤ τ ∧ |hi j - r0| ≤ τ) := by
    have hbnd : ∀ j : Fin K, c ⟨0, h2K⟩ ≤ lo j ∧ lo j ≤ c ⟨K - 1, by omega⟩ ∧
        c ⟨K, by omega⟩ ≤ hi j ∧ hi j ≤ c ⟨2 * K - 1, by omega⟩ := fun j ↦
      ⟨hc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)),
       hc_mono (Fin.mk_le_mk.mpr (by omega)),
       hc_mono (Fin.mk_le_mk.mpr (by omega)),
       hc_mono (Fin.mk_le_mk.mpr (by omega))⟩
    rcases le_total r0 r1' with hle | hle
    · left; intro j; rcases hbnd j with ⟨h0, h1, h2, h3⟩
      have hmin : r0 - τ ≤ min (r0 - τ) (r1' - τ) := le_min (le_refl _) (by linarith)
      have hmax : max (r0 + τ) (r1' + τ) ≤ r1' + τ := max_le (by linarith) (le_refl _)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · right; intro j; rcases hbnd j with ⟨h0, h1, h2, h3⟩
      have hmin : r1' - τ ≤ min (r0 - τ) (r1' - τ) := le_min (by linarith) (le_refl _)
      have hmax : max (r0 + τ) (r1' + τ) ≤ r0 + τ := max_le (le_refl _) (by linarith)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hc_diam_half : c ⟨2 * K - 1, by omega⟩ - c ⟨0, h2K⟩ < M / 2 := by
    have h1 : c ⟨2 * K - 1, by omega⟩ = hi ⟨K - 1, by omega⟩ :=
      congrArg c (Fin.ext (by dsimp; omega))
    have h0 : c ⟨0, h2K⟩ = lo ⟨0, hK⟩ := rfl
    rw [h1, h0]; rcases h_lh with h | h <;>
      linarith [(abs_le.mp (h ⟨K - 1, by omega⟩).2).2, (abs_le.mp (h ⟨0, hK⟩).1).1,
        hr01'_b.1, hr01'_b.2, hτ]
  have hc_diam : c ⟨2 * K - 1, by omega⟩ - c ⟨0, h2K⟩ < M := by linarith
  have hgap_c : M / 2 < pairedGap M c ⟨K - 1, by omega⟩ := by
    rw [pairedGap_def, gapD_of_lt (show (K - 1) + 1 < 2 * K by omega),
      gapD_of_not_lt h2K (by dsimp; omega)]
    have e1 : c ⟨(K - 1) + 1, by omega⟩ = c ⟨K, by omega⟩ :=
      congrArg c (Fin.ext (by dsimp; omega))
    have e2 : c ⟨K - 1 + K, by omega⟩ = c ⟨2 * K - 1, by omega⟩ :=
      congrArg c (Fin.ext (by dsimp; omega))
    have hle_c : c ⟨K - 1, by omega⟩ ≤ c ⟨K, by omega⟩ := hc_mono (Fin.mk_le_mk.mpr (by omega))
    rw [e1, e2]; linarith
  let σ : Equiv.Perm (Fin (2 * K)) := σ_c.symm
  have hcσ : ∀ i : Fin (2 * K), c (σ i) = orig i := fun i ↦ by
    change orig (σ_c (σ_c.symm i)) = orig i; rw [Equiv.apply_symm_apply]
  have hu_eq : ∀ i : Fin (2 * K), flatCommonRem M rTilde i = realMod (c (σ i)) M := fun i ↦ by
    rw [hcσ i, flatCommonRem_def]; dsimp only [orig]; split_ifs with h
    · exact h_mod 0 ⟨i.val, h⟩
    · have heq : r1' + Δr 1 ⟨i.val - K, by omega⟩ =
          (r1 + Δr 1 ⟨i.val - K, by omega⟩) + (δ : ℝ) * M := by dsimp [r1']; ring
      rw [heq, realMod_add_intCast_mul hM δ]; exact h_mod 1 ⟨i.val - K, by omega⟩
  rcases clusters_of_pairedGap_gt_half hK hM rTilde c σ hc_mono hc_diam hu_eq hgap_c with
    ⟨hex_uniq, hsplit_gt, hbranches⟩
  have hfinish : ∀ (S : ℤ) (swap : Bool),
      (S : ℝ) * M ≤ c ⟨2 * K - 1, by omega⟩ → c ⟨0, h2K⟩ < ((S + 1 : ℤ) : ℝ) * M →
      (∀ j : Fin K, shiftedCluster1 hK M rTilde j =
        (if swap then lo j else hi j) - (S : ℝ) * M) →
      (∀ j : Fin K, cluster2 hK M rTilde j =
        (if swap then hi j else lo j) - (S : ℝ) * M) →
      -1 ≤ δ ∧ δ ≤ 1 ∧ |r0 - r1'| < M / 4 ∧
        ∃ (S' : ℤ) (σ' : Equiv.Perm (Fin (2 * K))),
          -1 ≤ S' ∧ S' ≤ 1 ∧ -1 ≤ S' - δ ∧ S' - δ ≤ 1 ∧
          (∀ i : Fin (2 * K), combinedCluster hK M rTilde i = orig (σ' i) - (S' : ℝ) * M) ∧
          (∀ i j : Fin (2 * K),
            |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M / 2) ∧
          ((|omegaBar hK M rTilde 0 + (S' : ℝ) * M - r0| ≤ τ ∧
              |omegaBar hK M rTilde 1 + (S' : ℝ) * M - r1'| ≤ τ) ∨
            (|omegaBar hK M rTilde 0 + (S' : ℝ) * M - r1'| ≤ τ ∧
              |omegaBar hK M rTilde 1 + (S' : ℝ) * M - r0| ≤ τ)) := by
    intro S swap hS_le hc0_lt hsh hc2
    have hτ_nonneg : 0 ≤ τ := le_trans (abs_nonneg _) (hΔ 0 ⟨0, hK⟩)
    have hc0_lo0 : r0 - 3 * M / 8 < c ⟨0, h2K⟩ := by
      have h1 : c ⟨0, h2K⟩ = lo ⟨0, hK⟩ := rfl
      rcases h_lh with h | h <;> linarith [(abs_le.mp (h ⟨0, hK⟩).1).1, hr01'_b.1, hτ]
    have hcLast_hi0 : c ⟨2 * K - 1, by omega⟩ < r0 + 3 * M / 8 := by
      have h1 : c ⟨2 * K - 1, by omega⟩ = hi ⟨K - 1, by omega⟩ :=
        congrArg c (Fin.ext (by dsimp; omega))
      rcases h_lh with h | h <;> linarith [(abs_le.mp (h ⟨K - 1, by omega⟩).2).2, hr01'_b.2, hτ]
    have hc0_lo1 : r1' - 3 * M / 8 < c ⟨0, h2K⟩ := by
      have h1 : c ⟨0, h2K⟩ = lo ⟨0, hK⟩ := rfl
      rcases h_lh with h | h <;> linarith [(abs_le.mp (h ⟨0, hK⟩).1).1, hr01'_b.1, hτ, hM]
    have hcLast_hi1 : c ⟨2 * K - 1, by omega⟩ < r1' + 3 * M / 8 := by
      have h1 : c ⟨2 * K - 1, by omega⟩ = hi ⟨K - 1, by omega⟩ :=
        congrArg c (Fin.ext (by dsimp; omega))
      rcases h_lh with h | h <;> linarith [(abs_le.mp (h ⟨K - 1, by omega⟩).2).2,
        hr01'_b.2, hτ, hM]
    obtain ⟨hS_lo, hS_hi⟩ := int_bounds_of_mul_lt (z := S) hM
      (by push_cast at hc0_lt; linarith [hr0.1]) (by linarith [hr0.2])
    obtain ⟨hSd_lo, hSd_hi⟩ := int_bounds_of_mul_lt (z := S - δ) hM
      (by push_cast at hc0_lt ⊢; dsimp [r1'] at hc0_lo1; linarith [hr1.1])
      (by push_cast; dsimp [r1'] at hcLast_hi1; linarith [hr1.2])
    let σ' : Equiv.Perm (Fin (2 * K)) := if swap then σ_c else (swapHalves K).trans σ_c
    have hcomb_eq : ∀ i : Fin (2 * K),
        combinedCluster hK M rTilde i = orig (σ' i) - (S : ℝ) * M := fun i ↦ by
      rw [combinedCluster_def]; dsimp only [σ']
      cases swap
      · have hsh' : ∀ j, shiftedCluster1 hK M rTilde j = hi j - (S : ℝ) * M := hsh
        have hc2' : ∀ j, cluster2 hK M rTilde j = lo j - (S : ℝ) * M := hc2
        change (if h : i.val < K then shiftedCluster1 hK M rTilde ⟨i.val, h⟩
          else cluster2 hK M rTilde ⟨i.val - K, by omega⟩) =
            orig (σ_c (swapHalves K i)) - (S : ℝ) * M
        by_cases h : i.val < K
        · simp only [h, dite_true, swapHalves_lt h]; rw [hsh']; rfl
        · simp only [h, dite_false, swapHalves_not_lt h]; rw [hc2']; rfl
      · have hsh' : ∀ j, shiftedCluster1 hK M rTilde j = lo j - (S : ℝ) * M := hsh
        have hc2' : ∀ j, cluster2 hK M rTilde j = hi j - (S : ℝ) * M := hc2
        change (if h : i.val < K then shiftedCluster1 hK M rTilde ⟨i.val, h⟩
          else cluster2 hK M rTilde ⟨i.val - K, by omega⟩) = orig (σ_c i) - (S : ℝ) * M
        by_cases h : i.val < K
        · simp only [h, dite_true]; rw [hsh']; rfl
        · simp only [h, dite_false]; rw [hc2']
          exact congrArg (· - (S : ℝ) * M) (congrArg c (Fin.ext (by dsimp; omega)))
    have hcomb_b : ∀ i : Fin (2 * K),
        c ⟨0, h2K⟩ - (S : ℝ) * M ≤ combinedCluster hK M rTilde i ∧
        combinedCluster hK M rTilde i ≤ c ⟨2 * K - 1, by omega⟩ - (S : ℝ) * M := fun i ↦ by
      rw [hcomb_eq i]
      have hc_orig : orig (σ' i) = c (σ_c.symm (σ' i)) := by simp [c]
      rw [hc_orig]
      exact ⟨sub_le_sub_right (hc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))) _,
        sub_le_sub_right (hc_mono (Nat.le_sub_one_of_lt (σ_c.symm (σ' i)).isLt)) _⟩
    have hw0 : omegaBar hK M rTilde 0 + (S : ℝ) * M =
        (∑ j : Fin K, if swap then lo j else hi j) / (K : ℝ) := by
      rw [omegaBar_zero]; exact avg_sub_const_add hK _ _ _ hsh
    have hw1 : omegaBar hK M rTilde 1 + (S : ℝ) * M =
        (∑ j : Fin K, if swap then hi j else lo j) / (K : ℝ) := by
      rw [omegaBar_one]; exact avg_sub_const_add hK _ _ _ hc2
    have hbars : (|omegaBar hK M rTilde 0 + (S : ℝ) * M - r0| ≤ τ ∧
          |omegaBar hK M rTilde 1 + (S : ℝ) * M - r1'| ≤ τ) ∨
        (|omegaBar hK M rTilde 0 + (S : ℝ) * M - r1'| ≤ τ ∧
          |omegaBar hK M rTilde 1 + (S : ℝ) * M - r0| ≤ τ) := by
      rw [hw0, hw1]
      rcases h_lh with hlh | hlh <;> cases swap
      · right; exact ⟨avg_abs_sub_le hK fun j ↦ (hlh j).2, avg_abs_sub_le hK fun j ↦ (hlh j).1⟩
      · left; exact ⟨avg_abs_sub_le hK fun j ↦ (hlh j).1, avg_abs_sub_le hK fun j ↦ (hlh j).2⟩
      · left; exact ⟨avg_abs_sub_le hK fun j ↦ (hlh j).2, avg_abs_sub_le hK fun j ↦ (hlh j).1⟩
      · right; exact ⟨avg_abs_sub_le hK fun j ↦ (hlh j).1, avg_abs_sub_le hK fun j ↦ (hlh j).2⟩
    exact ⟨hδ_lo, hδ_hi, hr01', S, σ', hS_lo, hS_hi, hSd_lo, hSd_hi, hcomb_eq,
      interval_abs_diff_lt hcomb_b (by linarith), hbars⟩
  have hlo_diam : lo ⟨K - 1, by omega⟩ - lo ⟨0, hK⟩ ≤ 2 * τ := by
    rcases h_lh with h | h <;>
      linarith [(abs_le.mp (h ⟨K - 1, by omega⟩).1).2, (abs_le.mp (h ⟨0, hK⟩).1).1]
  have hhi_diam : hi ⟨K - 1, by omega⟩ - hi ⟨0, hK⟩ ≤ 2 * τ := by
    rcases h_lh with h | h <;>
      linarith [(abs_le.mp (h ⟨K - 1, by omega⟩).2).2, (abs_le.mp (h ⟨0, hK⟩).2).1]
  let L : ℤ := ⌊c ⟨0, h2K⟩ / M⌋
  have hfl1 : (L : ℝ) * M ≤ c ⟨0, h2K⟩ := (le_div_iff₀ hM).mp (Int.floor_le _)
  have hfl2 : c ⟨0, h2K⟩ < ((L + 1 : ℤ) : ℝ) * M := by
    push_cast; exact (div_lt_iff₀ hM).mp (Int.lt_floor_add_one _)
  rcases hbranches with ⟨hc1, hc2, hlt⟩ | ⟨hc1, hc2, hge⟩ | ⟨hc1, hc2, hgeK⟩
  · have hc1' : ∀ j, cluster1 hK M rTilde j = hi j - (L : ℝ) * M := hc1
    have hc2' : ∀ j, cluster2 hK M rTilde j = lo j - (L : ℝ) * M := hc2
    have hle : cluster1 hK M rTilde ⟨K - 1, by omega⟩ - cluster2 hK M rTilde ⟨0, hK⟩ ≤ M / 2 := by
      rw [hc1', hc2']
      have h1 : hi ⟨K - 1, by omega⟩ = c ⟨2 * K - 1, by omega⟩ :=
        congrArg c (Fin.ext (by dsimp; omega))
      linarith
    have hsh : ∀ j, shiftedCluster1 hK M rTilde j = hi j - (L : ℝ) * M := fun j ↦ by
      rw [shiftedCluster1_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hc1']
    refine ⟨hex_uniq, hsplit_gt, by rw [hc1', hc1']; linarith, by rw [hc2', hc2']; linarith, ?_⟩
    exact hfinish L false (le_trans hfl1 (hc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))
      hfl2 hsh hc2'
  · have hc1' : ∀ j, cluster1 hK M rTilde j = lo j - (L : ℝ) * M := hc1
    have hc2' : ∀ j, cluster2 hK M rTilde j = hi j - ((L + 1 : ℤ) : ℝ) * M := hc2
    have hgt : M / 2 < cluster1 hK M rTilde ⟨K - 1, by omega⟩ - cluster2 hK M rTilde ⟨0, hK⟩ := by
      rw [hc1', hc2']
      change M / 2 < (c ⟨K - 1, by omega⟩ - (L : ℝ) * M) -
        (c ⟨K + 0, by omega⟩ - ((L + 1 : ℤ) : ℝ) * M)
      have hdif : c ⟨K + 0, by omega⟩ - c ⟨K - 1, by omega⟩ ≤
          c ⟨2 * K - 1, by omega⟩ - c ⟨0, h2K⟩ := by
        have hle1 : c ⟨0, h2K⟩ ≤ c ⟨K - 1, by omega⟩ :=
          hc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hle2 : c ⟨K + 0, by omega⟩ ≤ c ⟨2 * K - 1, by omega⟩ :=
          hc_mono (Fin.mk_le_mk.mpr (by omega))
        linarith
      push_cast; linarith
    have hsh : ∀ j, shiftedCluster1 hK M rTilde j = lo j - ((L + 1 : ℤ) : ℝ) * M := fun j ↦ by
      rw [shiftedCluster1_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt)), hc1']; push_cast; ring
    refine ⟨hex_uniq, hsplit_gt, by rw [hc1', hc1']; linarith, by rw [hc2', hc2']; linarith, ?_⟩
    exact hfinish (L + 1) true hge (by push_cast at hfl2 ⊢; linarith) hsh hc2'
  · have hc1' : ∀ j, cluster1 hK M rTilde j = hi j - ((L + 1 : ℤ) : ℝ) * M := hc1
    have hc2' : ∀ j, cluster2 hK M rTilde j = lo j - ((L + 1 : ℤ) : ℝ) * M := hc2
    have hle : cluster1 hK M rTilde ⟨K - 1, by omega⟩ - cluster2 hK M rTilde ⟨0, hK⟩ ≤ M / 2 := by
      rw [hc1', hc2']
      have h1 : hi ⟨K - 1, by omega⟩ = c ⟨2 * K - 1, by omega⟩ :=
        congrArg c (Fin.ext (by dsimp; omega))
      linarith
    have hsh : ∀ j, shiftedCluster1 hK M rTilde j = hi j - ((L + 1 : ℤ) : ℝ) * M := fun j ↦ by
      rw [shiftedCluster1_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hc1']
    refine ⟨hex_uniq, hsplit_gt, by rw [hc1', hc1']; linarith, by rw [hc2', hc2']; linarith, ?_⟩
    exact hfinish (L + 1) false (le_trans hgeK (hc_mono (Fin.mk_le_mk.mpr (by omega))))
      (by push_cast at hfl2 ⊢; linarith) hsh hc2'

/-- Separation bounds $M / 4 \le b - a \le 3 M / 4$ for ordered remainders $a \le b$ in
$[0, M)$ with $|d_M(a, b)| \ge M / 4$. -/
lemma dist_bounds_of_M4_le_abs_circDist {M a b : ℝ} (hM : 0 < M)
    (ha : 0 ≤ a ∧ a < M) (hb : 0 ≤ b ∧ b < M) (hle : a ≤ b)
    (hM4 : M / 4 ≤ |circDist M a b|) :
    M / 4 ≤ b - a ∧ b - a ≤ 3 * M / 4 := by
  let z : ℤ := round ((a - b) / M)
  have hcd : circDist M a b = a - b - (z : ℝ) * M := circDist_def M a b
  have h1 : -(M / 2) ≤ a - b - (z : ℝ) * M := by rw [← hcd]; exact neg_half_le_circDist hM
  have h2 : a - b - (z : ℝ) * M < M / 2 := by rw [← hcd]; exact circDist_lt_half hM
  have hz_lt : z < 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith)
  have hz_gt : -2 < z := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith)
  rcases (show z = 0 ∨ z = -1 by omega) with hz0 | hz1
  · rw [hz0] at hcd h1 h2
    simp only [Int.cast_zero, zero_mul, sub_zero] at hcd h1 h2
    rw [hcd, abs_of_nonpos (sub_nonpos.mpr hle)] at hM4
    constructor <;> linarith
  · rw [hz1] at hcd h1 h2
    push_cast at hcd h1 h2
    have hpos : 0 ≤ a - b + M := by linarith [ha.1, hb.2]
    rw [show circDist M a b = a - b + M by linarith, abs_of_nonneg hpos] at hM4
    constructor <;> linarith

/-- Case 2 core decomposition for ordered remainders $r_A \le r_B$ satisfying
$M / 4 \le r_B - r_A \le 3 M / 4$. -/
lemma case2_ordered_decomp {K : ℕ} (hK : 0 < K) {M rA rB τ : ℝ} (hM : 0 < M)
    (hrA : 0 ≤ rA ∧ rA < M) (hrB : 0 ≤ rB ∧ rB < M)
    (h_dist : M / 4 ≤ rB - rA ∧ rB - rA ≤ 3 * M / 4)
    {rTilde : Fin 2 → Fin K → ℝ} (ΔA ΔB : Fin K → ℝ)
    (hΔA : ∀ k, |ΔA k| ≤ τ) (hΔB : ∀ k, |ΔB k| ≤ τ) (hτ : τ < M / 8)
    (σ_in : Equiv.Perm (Fin (2 * K)))
    (hu_in : ∀ i : Fin (2 * K),
      flatCommonRem M rTilde i =
        realMod (if h : (σ_in i).val < K then rA + ΔA ⟨(σ_in i).val, h⟩
          else rB + ΔB ⟨(σ_in i).val - K, by omega⟩) M) :
    (∃! k : Fin K, M / 2 < pairedGap M (sortedCommonRem M rTilde) k) ∧
      M / 2 < pairedGap M (sortedCommonRem M rTilde) (splitIndex hK M rTilde) ∧
      cluster1 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
        cluster1 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ ∧
      cluster2 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
        cluster2 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ ∧
      ∃ (matchA : Bool) (sA sB s1_c : ℤ) (ρA ρB : Equiv.Perm (Fin K)),
        -1 ≤ sA ∧ sA ≤ 1 ∧ -1 ≤ sB ∧ sB ≤ 1 ∧
        (∀ i j : Fin (2 * K),
          |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M) ∧
        (matchA = true →
          (∀ j : Fin K, shiftedCluster1 hK M rTilde j = rA + ΔA (ρA j) - (sA : ℝ) * M) ∧
          (∀ j : Fin K, cluster2 hK M rTilde j = rB + ΔB (ρB j) - (sB : ℝ) * M) ∧
          (∀ j : Fin K, cluster1 hK M rTilde j = rA + ΔA (ρA j) - (s1_c : ℝ) * M)) ∧
        (matchA = false →
          (∀ j : Fin K, shiftedCluster1 hK M rTilde j = rB + ΔB (ρB j) - (sB : ℝ) * M) ∧
          (∀ j : Fin K, cluster2 hK M rTilde j = rA + ΔA (ρA j) - (sA : ℝ) * M) ∧
          (∀ j : Fin K, cluster1 hK M rTilde j = rB + ΔB (ρB j) - (s1_c : ℝ) * M)) := by
  have h2K : 0 < 2 * K := by omega
  let fA : Fin K → ℝ := fun k ↦ rA + ΔA k
  let fB : Fin K → ℝ := fun k ↦ rB + ΔB k
  let ρA := Tuple.sort fA
  let ρB := Tuple.sort fB
  let A := fA ∘ ρA
  let B := fB ∘ ρB
  have hA_mono : Monotone A := Tuple.monotone_sort fA
  have hB_mono : Monotone B := Tuple.monotone_sort fB
  have hA_b : ∀ j, rA - τ ≤ A j ∧ A j ≤ rA + τ := fun j ↦ by
    have h := abs_le.mp (hΔA (ρA j)); dsimp [A, fA]; constructor <;> linarith
  have hB_b : ∀ j, rB - τ ≤ B j ∧ B j ≤ rB + τ := fun j ↦ by
    have h := abs_le.mp (hΔB (ρB j)); dsimp [B, fB]; constructor <;> linarith
  have hAB_gap : A ⟨K - 1, by omega⟩ < B ⟨0, hK⟩ := by
    linarith [(hA_b ⟨K - 1, by omega⟩).2, (hB_b ⟨0, hK⟩).1, h_dist.1]
  have hBA_diam : B ⟨K - 1, by omega⟩ - A ⟨0, hK⟩ < M := by
    linarith [(hB_b ⟨K - 1, by omega⟩).2, (hA_b ⟨0, hK⟩).1, h_dist.2]
  let c : Fin (2 * K) → ℝ :=
    fun i ↦ if h : i.val < K then A ⟨i.val, h⟩ else B ⟨i.val - K, by omega⟩
  have hc_mono : Monotone c := fun i₁ i₂ hle ↦ by
    dsimp only [c]; by_cases h1 : i₁.val < K <;> by_cases h2 : i₂.val < K
    · simp only [h1, h2, dite_true]; exact hA_mono hle
    · simp only [h1, h2, dite_true, dite_false]
      have ha : A ⟨i₁.val, h1⟩ ≤ A ⟨K - 1, by omega⟩ :=
        hA_mono (Fin.mk_le_mk.mpr (by omega))
      have hb : B ⟨0, hK⟩ ≤ B ⟨i₂.val - K, by omega⟩ :=
        hB_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
      linarith
    · exfalso; have : i₁.val ≤ i₂.val := hle; omega
    · simp only [h1, h2, dite_false]; exact hB_mono (Fin.mk_le_mk.mpr (by omega))
  have hc0_eq : c ⟨0, h2K⟩ = A ⟨0, hK⟩ := by simp [c, hK]
  have hcKm1_eq : c ⟨K - 1, by omega⟩ = A ⟨K - 1, by omega⟩ := by
    simp [c, show K - 1 < K by omega]
  have hcK_eq : c ⟨K, by omega⟩ = B ⟨0, hK⟩ := by simp [c]
  have hcLast_eq : c ⟨2 * K - 1, by omega⟩ = B ⟨K - 1, by omega⟩ := by
    simp [c, show ¬ 2 * K - 1 < K by omega, show 2 * K - 1 - K = K - 1 by omega]
  have hc_diam : c ⟨2 * K - 1, by omega⟩ - c ⟨0, h2K⟩ < M := by
    rw [hc0_eq, hcLast_eq]; exact hBA_diam
  have hA_diam : A ⟨K - 1, by omega⟩ - A ⟨0, hK⟩ ≤ 2 * τ := by
    linarith [(hA_b ⟨K - 1, by omega⟩).2, (hA_b ⟨0, hK⟩).1]
  have hB_diam : B ⟨K - 1, by omega⟩ - B ⟨0, hK⟩ ≤ 2 * τ := by
    linarith [(hB_b ⟨K - 1, by omega⟩).2, (hB_b ⟨0, hK⟩).1]
  have hgap_c : M / 2 < pairedGap M c ⟨K - 1, by omega⟩ := by
    rw [pairedGap_def, gapD_of_lt (show (K - 1) + 1 < 2 * K by omega),
      gapD_of_not_lt h2K (by dsimp; omega)]
    have e1 : c ⟨(K - 1) + 1, by omega⟩ = c ⟨K, by omega⟩ :=
      congrArg c (Fin.ext (by dsimp; omega))
    have e2 : c ⟨K - 1 + K, by omega⟩ = c ⟨2 * K - 1, by omega⟩ :=
      congrArg c (Fin.ext (by dsimp; omega))
    rw [e1, e2, hcK_eq, hcKm1_eq, hc0_eq, hcLast_eq]; linarith
  let σ : Equiv.Perm (Fin (2 * K)) := σ_in.trans (joinPerm ρA.symm ρB.symm)
  have hu_eq : ∀ i : Fin (2 * K), flatCommonRem M rTilde i = realMod (c (σ i)) M := fun i ↦ by
    rw [hu_in i]; congr 1
    dsimp only [σ, Equiv.trans_apply, c]
    by_cases h : (σ_in i).val < K
    · rw [joinPerm_lt ρA.symm ρB.symm h]; dsimp only
      simp only [h, dite_true, Fin.isLt, Fin.eta, A, Function.comp_apply,
        Equiv.apply_symm_apply, fA]
    · rw [joinPerm_not_lt ρA.symm ρB.symm h]
      have hk : ¬ K + (ρB.symm ⟨(σ_in i).val - K, by omega⟩).val < K := by omega
      dsimp only; simp only [h, dite_false, hk, B, Function.comp_apply]
      have heq : (⟨K + (ρB.symm ⟨(σ_in i).val - K, by omega⟩).val - K, by omega⟩ : Fin K) =
          ρB.symm ⟨(σ_in i).val - K, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, Equiv.apply_symm_apply]
  rcases clusters_of_pairedGap_gt_half hK hM rTilde c σ hc_mono hc_diam hu_eq hgap_c with
    ⟨hex_uniq, hsplit_gt, hbranches⟩
  let L : ℤ := ⌊c ⟨0, h2K⟩ / M⌋
  have hL_range : L = -1 ∨ L = 0 := by
    have hfl1' : (L : ℝ) * M ≤ A ⟨0, hK⟩ := hc0_eq ▸ (le_div_iff₀ hM).mp (Int.floor_le _)
    have hfl2' : A ⟨0, hK⟩ < ((L : ℝ) + 1) * M :=
      hc0_eq ▸ (div_lt_iff₀ hM).mp (Int.lt_floor_add_one _)
    have hA0 := hA_b ⟨0, hK⟩
    have h1 : -2 < L := (Int.cast_lt (R := ℝ)).mp (by
      push_cast; by_contra! hle
      have hmul : ((L : ℝ) + 1) * M ≤ -M := by nlinarith
      linarith [hfl2', hA0.1, hrA.1, hτ, hM])
    have h2 : L < 1 := (Int.cast_lt (R := ℝ)).mp (by
      push_cast; by_contra! hle
      have hmul : M ≤ (L : ℝ) * M := by nlinarith
      linarith [hfl1', hA0.2, h_dist.1, hrB.2, hτ, hM])
    omega
  have h_sh_comb : ∀ (X Y : Fin K → ℝ), Monotone X → Monotone Y →
      Y ⟨K - 1, by omega⟩ < X ⟨0, hK⟩ → X ⟨K - 1, by omega⟩ - Y ⟨0, hK⟩ < M →
      (∀ j, cluster1 hK M rTilde j = X j) → (∀ j, cluster2 hK M rTilde j = Y j) →
      ∃ sh_sub : ℤ, (sh_sub = 0 ∨ sh_sub = 1) ∧
        (∀ j : Fin K, shiftedCluster1 hK M rTilde j = X j - (sh_sub : ℝ) * M) ∧
        (∀ i j : Fin (2 * K),
          |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M) := by
    intro X Y hX hY hYX hXY hc1 hc2
    have hcomb_b : ∀ a b : ℝ, b - a < M →
        (∀ j, a ≤ shiftedCluster1 hK M rTilde j ∧ shiftedCluster1 hK M rTilde j ≤ b) →
        (∀ j, a ≤ Y j ∧ Y j ≤ b) →
        ∀ i j : Fin (2 * K),
          |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M := by
      intro a b hba hsh hYb i j
      refine interval_abs_diff_lt (a := a) (b := b) (fun x ↦ ?_) hba i j
      rw [combinedCluster_def]; split_ifs
      · exact hsh _
      · rw [hc2]; exact hYb _
    have hX_b : ∀ j : Fin K, X ⟨0, hK⟩ ≤ X j ∧ X j ≤ X ⟨K - 1, by omega⟩ := fun j ↦
      ⟨hX (Fin.mk_le_mk.mpr (Nat.zero_le _)), hX (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))⟩
    have hY_b : ∀ j : Fin K, Y ⟨0, hK⟩ ≤ Y j ∧ Y j ≤ Y ⟨K - 1, by omega⟩ := fun j ↦
      ⟨hY (Fin.mk_le_mk.mpr (Nat.zero_le _)), hY (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))⟩
    by_cases hle : X ⟨K - 1, by omega⟩ - Y ⟨0, hK⟩ ≤ M / 2
    · have hsh : ∀ j, shiftedCluster1 hK M rTilde j = X j := fun j ↦ by
        rw [shiftedCluster1_def]; dsimp only
        rw [funext hc1, hc2, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      refine ⟨0, Or.inl rfl, fun j ↦ by rw [hsh]; simp,
        hcomb_b (Y ⟨0, hK⟩) (X ⟨K - 1, by omega⟩) hXY
          (fun j ↦ by rw [hsh]; exact ⟨by linarith [(hY_b ⟨0, hK⟩).2, (hX_b j).1], (hX_b j).2⟩)
          (fun j ↦ ⟨(hY_b j).1, by linarith [(hY_b j).2, hYX, (hX_b ⟨0, hK⟩).2]⟩)⟩
    · have hsh : ∀ j, shiftedCluster1 hK M rTilde j = X j - M := fun j ↦ by
        rw [shiftedCluster1_def]; dsimp only
        rw [funext hc1, hc2, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      refine ⟨1, Or.inr rfl, fun j ↦ by rw [hsh]; simp,
        hcomb_b (X ⟨0, hK⟩ - M) (Y ⟨K - 1, by omega⟩) (by linarith)
          (fun j ↦ by
            rw [hsh]
            exact ⟨sub_le_sub_right (hX_b j).1 _, by linarith [(hX_b j).2, (hY_b ⟨0, hK⟩).2]⟩)
          (fun j ↦ ⟨by linarith [(hY_b j).1, hXY, (hX_b ⟨0, hK⟩).2], (hY_b j).2⟩)⟩
  have h_caseBA :
      ((∀ j : Fin K, cluster1 hK M rTilde j = B j) ∧
        (∀ j : Fin K, cluster2 hK M rTilde j = A j)) →
      cluster1 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
          cluster1 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ ∧
        cluster2 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
          cluster2 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ ∧
        ∃ (matchA : Bool) (sA sB s1_c : ℤ) (ρA' ρB' : Equiv.Perm (Fin K)),
          -1 ≤ sA ∧ sA ≤ 1 ∧ -1 ≤ sB ∧ sB ≤ 1 ∧
          (∀ i j : Fin (2 * K),
            |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M) ∧
          (matchA = true →
            (∀ j : Fin K, shiftedCluster1 hK M rTilde j = rA + ΔA (ρA' j) - (sA : ℝ) * M) ∧
            (∀ j : Fin K, cluster2 hK M rTilde j = rB + ΔB (ρB' j) - (sB : ℝ) * M) ∧
            (∀ j : Fin K, cluster1 hK M rTilde j = rA + ΔA (ρA' j) - (s1_c : ℝ) * M)) ∧
          (matchA = false →
            (∀ j : Fin K, shiftedCluster1 hK M rTilde j = rB + ΔB (ρB' j) - (sB : ℝ) * M) ∧
            (∀ j : Fin K, cluster2 hK M rTilde j = rA + ΔA (ρA' j) - (sA : ℝ) * M) ∧
            (∀ j : Fin K, cluster1 hK M rTilde j = rB + ΔB (ρB' j) - (s1_c : ℝ) * M)) := by
    rintro ⟨hc1, hc2⟩
    rcases h_sh_comb B A hB_mono hA_mono hAB_gap hBA_diam hc1 hc2 with ⟨sh, hsh_r, hsh, hcomb⟩
    refine ⟨by rw [hc1, hc1]; exact hB_diam, by rw [hc2, hc2]; exact hA_diam,
      false, 0, sh, 0, ρA, ρB, by omega, by omega, by rcases hsh_r with rfl | rfl <;> omega,
      by rcases hsh_r with rfl | rfl <;> omega, hcomb,
      (fun h ↦ False.elim (Bool.false_ne_true h)),
      fun _ ↦ ⟨fun j ↦ by rw [hsh]; simp [B, fB],
        fun j ↦ by rw [hc2]; simp [A, fA], fun j ↦ by rw [hc1]; simp [B, fB]⟩⟩
  have hceA : ∀ j : Fin K, c ⟨j.val, by omega⟩ = A j := fun j ↦ by simp [c, j.isLt]
  have hceB : ∀ j : Fin K, c ⟨K + j.val, by omega⟩ = B j := fun j ↦ by simp [c]
  refine ⟨hex_uniq, hsplit_gt, ?_⟩
  rcases hbranches with ⟨hc1, hc2, hlt⟩ | ⟨hc1, hc2, _⟩ | ⟨hc1, hc2, hgeK⟩
  · have hL0 : ⌊c ⟨0, h2K⟩ / M⌋ = 0 := by
      rcases hL_range with hL | hL
      · exfalso; dsimp only [L] at hL; rw [hL] at hlt; push_cast at hlt; rw [hcLast_eq] at hlt
        linarith [(hB_b ⟨K - 1, by omega⟩).1, hrA.1, h_dist.1]
      · exact hL
    exact h_caseBA ⟨fun j ↦ by rw [hc1 j, hL0, hceB]; simp,
      fun j ↦ by rw [hc2 j, hL0, hceA]; simp⟩
  · have hc1' : ∀ j, cluster1 hK M rTilde j = A j - (L : ℝ) * M := fun j ↦ by
      rw [hc1 j, hceA]
    have hc2' : ∀ j, cluster2 hK M rTilde j = B j - ((L + 1 : ℤ) : ℝ) * M := fun j ↦ by
      rw [hc2 j, hceB]
    let X : Fin K → ℝ := fun j ↦ A j - (L : ℝ) * M
    let Y : Fin K → ℝ := fun j ↦ B j - ((L + 1 : ℤ) : ℝ) * M
    have hYX : Y ⟨K - 1, by omega⟩ < X ⟨0, hK⟩ := by dsimp [X, Y]; push_cast; linarith
    have hXY : X ⟨K - 1, by omega⟩ - Y ⟨0, hK⟩ < M := by dsimp [X, Y]; push_cast; linarith
    rcases h_sh_comb X Y (fun _ _ h ↦ sub_le_sub_right (hA_mono h) _)
        (fun _ _ h ↦ sub_le_sub_right (hB_mono h) _) hYX hXY hc1' hc2' with
      ⟨sh, hsh_r, hsh, hcomb⟩
    refine ⟨by rw [hc1', hc1']; linarith, by rw [hc2', hc2']; linarith,
      true, L + sh, L + 1, L, ρA, ρB,
      by rcases hL_range with hL | hL <;> rcases hsh_r with rfl | rfl <;> omega,
      by rcases hL_range with hL | hL <;> rcases hsh_r with rfl | rfl <;> omega,
      by rcases hL_range with hL | hL <;> omega,
      by rcases hL_range with hL | hL <;> omega, hcomb,
      fun _ ↦ ⟨fun j ↦ by rw [hsh]; dsimp [X, A, fA]; push_cast; ring,
        fun j ↦ by rw [hc2']; rfl, fun j ↦ by rw [hc1']; rfl⟩,
      fun h ↦ by cases h⟩
  · have hL_neg1 : ⌊c ⟨0, h2K⟩ / M⌋ = -1 := by
      rcases hL_range with hL | hL
      · exact hL
      · exfalso; dsimp only [L] at hL; rw [hL] at hgeK; push_cast at hgeK; rw [hcKm1_eq] at hgeK
        linarith [(hA_b ⟨K - 1, by omega⟩).2, h_dist.1, hrB.2]
    exact h_caseBA ⟨fun j ↦ by rw [hc1 j, hL_neg1, hceB]; push_cast; ring,
      fun j ↦ by rw [hc2 j, hL_neg1, hceA]; push_cast; ring⟩

/-- Unified Lemma 2 core: combines Case 1 and Case 2 to prove uniqueness of the
splitting index with paired gap strictly exceeding $M / 2$ and the $2\tau$ diameter bounds for
both clusters $\Omega_1$ and $\Omega_2$. -/
lemma d_kM8_core {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8) :
    (∃! k : Fin K, M / 2 < pairedGap M (sortedCommonRem M rTilde) k) ∧
      M / 2 < pairedGap M (sortedCommonRem M rTilde) (splitIndex hK M rTilde) ∧
      cluster1 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
        cluster1 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ ∧
      cluster2 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
        cluster2 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ := by
  by_cases hcase1 : |circDist M r0 r1| < M / 4
  · rcases case1_core hK hM hr0 hr1 h_mod hΔ hτ hcase1 with ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · have hM4 : M / 4 ≤ |circDist M r0 r1| := not_lt.mp hcase1
    rcases le_total r0 r1 with h01 | h10
    · have hdist := dist_bounds_of_M4_le_abs_circDist hM hr0 hr1 h01 hM4
      rcases case2_ordered_decomp hK hM hr0 hr1 hdist (Δr 0) (Δr 1) (hΔ 0) (hΔ 1) hτ
          (rTilde := rTilde) (Equiv.refl _) (fun i ↦ by
            rw [flatCommonRem_def]
            by_cases hi : i.val < K
            · have h2 : (Equiv.refl (Fin (2 * K)) i).val < K := hi
              simp only [hi, dite_true, h2]; simpa using h_mod 0 ⟨i.val, hi⟩
            · have h2 : ¬ (Equiv.refl (Fin (2 * K)) i).val < K := hi
              simp only [hi, dite_false, h2]; simpa using h_mod 1 ⟨i.val - K, by omega⟩) with
        ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, h4⟩
    · have hM4' : M / 4 ≤ |circDist M r1 r0| := by rwa [abs_circDist_symm hM]
      have hdist := dist_bounds_of_M4_le_abs_circDist hM hr1 hr0 h10 hM4'
      rcases case2_ordered_decomp hK hM hr1 hr0 hdist (Δr 1) (Δr 0) (hΔ 1) (hΔ 0) hτ
          (rTilde := rTilde) (swapHalves K) (fun i ↦ by
            rw [flatCommonRem_def]
            by_cases hi : i.val < K
            · have h2 : ¬ (swapHalves K i).val < K := by rw [swapHalves_lt hi]; dsimp; omega
              simp only [hi, dite_true, h2, dite_false]
              have heq : (⟨(swapHalves K i).val - K, by omega⟩ : Fin K) = ⟨i.val, hi⟩ :=
                Fin.ext (by dsimp; rw [swapHalves_lt hi]; dsimp; omega)
              rw [heq]; simpa using h_mod 0 ⟨i.val, hi⟩
            · have h2 : (swapHalves K i).val < K := by rw [swapHalves_not_lt hi]; dsimp; omega
              simp only [hi, dite_false, h2, dite_true]
              have heq : (⟨(swapHalves K i).val, h2⟩ : Fin K) = ⟨i.val - K, by omega⟩ :=
                Fin.ext (by dsimp; rw [swapHalves_not_lt hi])
              rw [heq]; simpa using h_mod 1 ⟨i.val - K, by omega⟩) with ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, h4⟩

end

end Papers.arxiv_1510_03277
