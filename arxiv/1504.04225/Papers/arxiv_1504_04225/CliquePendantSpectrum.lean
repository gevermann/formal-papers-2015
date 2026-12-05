module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifang Liu, Jie Xue, and Litao Guo,
   "On the second largest distance eigenvalue of a graph", arXiv:1504.04225v1,
   https://arxiv.org/abs/1504.04225v1. Original paper copyright (c) 2015 Ruifang Liu, Jie Xue,
   and Litao Guo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1504_04225.CliquePendantCharpoly

import Mathlib.NumberTheory.Real.Irrational

/-!
# Second Largest Distance Eigenvalue and Spectral Determination of $K_s^t$
(Corollary 3.2, Theorem 3.3)

Formalizes Corollary 3.2 and Theorem 3.3 of Section 3 for Ruifang Liu, Jie Xue, and Litao Guo,
*On the second largest distance eigenvalue of a graph* (`arXiv:1504.04225v1`), establishing
$\lambda_2(D(K_s^t)) = \sqrt{2} - 2$ for `2 ≤ t ≤ s` and showing that no two non-isomorphic graphs
in $\mathbb{K}_s^t$ are distance-cospectral.

## Main declarations

- **Second largest distance eigenvalue**:
  `second_distEigenvalue_cliquePendantGraph_of_lt`, `second_distEigenvalue_cliquePendantGraph_eq`,
  `second_distEigenvalue_cliquePendantGraph`.
- **Root multiplicities & spectral determination**:
  `rootMultiplicity_sqrt_two_sub_two_cliquePendantGraph`,
  `rootMultiplicity_neg_one_cliquePendantGraph`, `iso_of_areDistCospectral_cliquePendantGraph`,
  `not_areDistCospectral_of_not_iso_inCliquePendantFamily`.

## Source correspondence

Corresponds to `arXiv:1504.04225v1`, Section 3:
- Corollary 3.2 (`3 ≤ t + 1 ≤ s`, plus `s = t`):
  `second_distEigenvalue_cliquePendantGraph_of_lt`, `second_distEigenvalue_cliquePendantGraph_eq`,
  `second_distEigenvalue_cliquePendantGraph`.
- Theorem 3.3: `rootMultiplicity_sqrt_two_sub_two_cliquePendantGraph`,
  `rootMultiplicity_neg_one_cliquePendantGraph`, `iso_of_areDistCospectral_cliquePendantGraph`,
  `not_areDistCospectral_of_not_iso_inCliquePendantFamily`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_1504_04225

open SimpleGraph

/-! ### 1. Second Largest Distance Eigenvalue (Corollary 3.2) -/

section SecondEigenvalue

private lemma second_of_antitone_eq_of_unique_gt {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ)
    (hf : Antitone f) (c : ℝ) (hc_mem : ∃ i : Fin n, f i = c)
    (hgt_unique : (Finset.univ.filter fun i : Fin n ↦ c < f i).card = 1) :
    f ⟨1, hn⟩ = c := by
  have hle : f ⟨1, hn⟩ ≤ c := by
    by_contra! hlt
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦ c < f i :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le hlt (hf (Fin.le_def.mpr (Nat.zero_le 1)))⟩
    have h1 : (⟨1, hn⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦ c < f i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle2 : 2 ≤ (Finset.univ.filter fun i : Fin n ↦ c < f i).card := by
      have hsub : ({⟨0, by omega⟩, ⟨1, hn⟩} : Finset (Fin n)) ⊆
          Finset.univ.filter fun i : Fin n ↦ c < f i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc
        2 = ({⟨0, by omega⟩, ⟨1, hn⟩} : Finset (Fin n)).card :=
              (Finset.card_pair (by simp [Fin.ext_iff])).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  obtain ⟨i₀, hi₀⟩ := hc_mem
  have hi₀_ne : i₀ ≠ ⟨0, by omega⟩ := by
    intro h0
    rw [Finset.card_eq_one] at hgt_unique
    obtain ⟨j, hj⟩ := hgt_unique
    have hj' : j ∈ Finset.univ.filter fun i : Fin n ↦ c < f i := by
      rw [hj]; exact Finset.mem_singleton_self j
    have hjgt : c < f j := (Finset.mem_filter.mp hj').2
    have hjle : f j ≤ f i₀ := hf (h0 ▸ Fin.le_def.mpr (Nat.zero_le _))
    linarith
  have hi₀_ge : (⟨1, hn⟩ : Fin n) ≤ i₀ := by
    change 1 ≤ i₀.1
    have h0 : i₀.1 ≠ 0 := fun h ↦ hi₀_ne (Fin.ext h)
    omega
  have hge : c ≤ f ⟨1, hn⟩ := hi₀ ▸ hf hi₀_ge
  exact le_antisymm hle hge

private lemma exists_root_Icc_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ r ∈ Set.Icc a b, p.IsRoot r := by
  have h0 : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨ha.le, hb.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hab p.continuous.continuousOn h0
  exact ⟨r, hr_mem, hr_eq⟩

private lemma exists_root_Icc_of_pos_neg {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) :
    ∃ r ∈ Set.Icc a b, p.IsRoot r := by
  have h0 : (0 : ℝ) ∈ Set.Icc (p.eval b) (p.eval a) := ⟨hb.le, ha.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hab p.continuous.continuousOn h0
  exact ⟨r, hr_mem, hr_eq⟩

private lemma monic_cubic_eq_prod {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr₁ : p.IsRoot r₁) (hr₂ : p.IsRoot r₂) (hr₃ : p.IsRoot r₃) :
    p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) := by
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hr₂' : q₁.IsRoot r₂ := by
    have hp2 : p.eval r₂ = 0 := hr₂
    rw [hq₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp2
    exact mul_eq_zero.mp hp2 |>.resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂'
  have hr₃' : q₂.IsRoot r₃ := by
    have hp3 : p.eval r₃ = 0 := hr₃
    rw [hq₁, hq₂, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hp3
    exact mul_eq_zero.mp (mul_eq_zero.mp hp3 |>.resolve_left (sub_ne_zero.mpr h13.symm))
      |>.resolve_left (sub_ne_zero.mpr h23.symm)
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hr₃'
  have hp_eq : p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) * q₃ := by
    rw [hq₁, hq₂, hq₃]; ring
  have hq₃_ne : q₃ ≠ 0 := fun h ↦ hp.ne_zero (by rw [hp_eq, h, mul_zero])
  have hm3 : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) : ℝ[X]).Monic :=
    ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul
      (Polynomial.monic_X_sub_C r₃)
  have hdeg3 : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) : ℝ[X]).natDegree = 3 := by
    have hm12 :
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) : ℝ[X]).Monic :=
      (Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)
    rw [hm12.natDegree_mul' (Polynomial.monic_X_sub_C r₃).ne_zero,
      (Polynomial.monic_X_sub_C r₁).natDegree_mul' (Polynomial.monic_X_sub_C r₂).ne_zero]
    simp
  have hdeg_q₃ : q₃.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hp_eq
    rw [hm3.natDegree_mul' hq₃_ne, hdeg, hdeg3] at hd
    omega
  have hq₃_monic : q₃.Monic := by
    have hlead := congrArg Polynomial.leadingCoeff hp_eq
    rw [Polynomial.leadingCoeff_monic_mul hm3, hp.leadingCoeff] at hlead
    exact hlead.symm
  have hq₃_one : q₃ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq₃_monic hdeg_q₃
  rw [hp_eq, hq₃_one, mul_one]

private lemma monic_quad_eq_prod {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = 2)
    {r₁ r₂ : ℝ} (h12 : r₁ ≠ r₂) (hr₁ : p.IsRoot r₁) (hr₂ : p.IsRoot r₂) :
    p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hr₂' : q₁.IsRoot r₂ := by
    have hp2 : p.eval r₂ = 0 := hr₂
    rw [hq₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp2
    exact mul_eq_zero.mp hp2 |>.resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂'
  have hp_eq : p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * q₂ := by
    rw [hq₁, hq₂]; ring
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ hp.ne_zero (by rw [hp_eq, h, mul_zero])
  have hm2 : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) : ℝ[X]).Monic :=
    (Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)
  have hdeg2 :
      ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) : ℝ[X]).natDegree =
        2 := by
    rw [(Polynomial.monic_X_sub_C r₁).natDegree_mul' (Polynomial.monic_X_sub_C r₂).ne_zero]
    simp
  have hdeg_q₂ : q₂.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hp_eq
    rw [hm2.natDegree_mul' hq₂_ne, hdeg, hdeg2] at hd
    omega
  have hq₂_monic : q₂.Monic := by
    have hlead := congrArg Polynomial.leadingCoeff hp_eq
    rw [Polynomial.leadingCoeff_monic_mul hm2, hp.leadingCoeff] at hlead
    exact hlead.symm
  have hq₂_one : q₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq₂_monic hdeg_q₂
  rw [hp_eq, hq₂_one, mul_one]

private lemma neg_two_thirds_lt_sqrt_two_sub_two : (-2 / 3 : ℝ) < Real.sqrt 2 - 2 := by
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (4 / 3 : ℝ) ^ 2 < 2)]

private lemma count_gt_eq_one_of_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m : Multiset ℝ} (hroots : (distCharpoly G ℝ).roots = m)
    {c r₁ : ℝ} (hc_lt : c < r₁) (hmem_c : c ∈ m) (hunique : ∀ x ∈ m, c < x → x = r₁)
    (hcnt_r₁ : m.count r₁ = 1) (hV : 2 ≤ Fintype.card V) :
    distEigenvalues G ⟨1, hV⟩ = c := by
  classical
  have hm_eq : Finset.univ.val.map (distEigenvalues G) = m := by
    rw [← hroots, distCharpoly_real_eq_prod G, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hc_mem : ∃ i : Fin (Fintype.card V), distEigenvalues G i = c := by
    have hmem' : c ∈ Finset.univ.val.map (distEigenvalues G) := hm_eq ▸ hmem_c
    simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] using hmem'
  have hr₁_mem : r₁ ∈ m := Multiset.count_pos.mp (by omega)
  obtain ⟨i₁, _, hi₁⟩ : ∃ i₁ ∈ Finset.univ, distEigenvalues G i₁ = r₁ := by
    have hmem' : r₁ ∈ Finset.univ.val.map (distEigenvalues G) := hm_eq ▸ hr₁_mem
    simpa only [Multiset.mem_map, Finset.mem_val] using hmem'
  have hfilt :
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ c < distEigenvalues G i) = {i₁} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hci
      have hi_mem : distEigenvalues G i ∈ m :=
        hm_eq ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      have hi_eq : distEigenvalues G i = r₁ := hunique _ hi_mem hci
      by_contra hne
      have hsplit : Finset.univ.val = i₁ ::ₘ (Finset.univ.erase i₁).val := by
        rw [← Finset.insert_val_of_notMem (Finset.notMem_erase i₁ _),
          Finset.insert_erase (Finset.mem_univ i₁)]
      rw [hsplit, Multiset.map_cons, hi₁] at hm_eq
      have hcnt' := congrArg (Multiset.count r₁) hm_eq
      rw [Multiset.count_cons_self, hcnt_r₁] at hcnt'
      have hzero :
          (Multiset.map (distEigenvalues G) (Finset.univ.erase i₁).val).count r₁ = 0 := by
        omega
      have hnotmem : r₁ ∉ Multiset.map (distEigenvalues G) (Finset.univ.erase i₁).val :=
        Multiset.count_eq_zero.mp hzero
      exact hnotmem
        (hi_eq ▸ Multiset.mem_map_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩))
    · rintro rfl
      exact hi₁ ▸ hc_lt
  have hgt_unique :
      (Finset.univ.filter
        fun i : Fin (Fintype.card V) ↦ c < distEigenvalues G i).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  exact second_of_antitone_eq_of_unique_gt hV (distEigenvalues G) (distEigenvalues_antitone G)
    c hc_mem hgt_unique

private lemma exists_roots_cliquePendantCubicPoly {s t : ℕ} (ht : t < s) (ht2 : 2 ≤ t) :
    ∃ r₁ r₂ r₃ : ℝ,
      0 < r₁ ∧ -1 < r₂ ∧ r₂ < -2 / 3 ∧ r₃ < -1 ∧
      cliquePendantCubicPoly s t ℝ =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) := by
  let p := cliquePendantCubicPoly s t ℝ
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast (by omega : 3 ≤ s)
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hstR : (t : ℝ) + 1 ≤ s := by exact_mod_cast ht
  have h0 : p.eval 0 < 0 := by dsimp [p]; rw [cliquePendantCubicPoly_eval]; nlinarith
  have h23 : p.eval (-2 / 3 : ℝ) < 0 := by
    dsimp [p]; rw [cliquePendantCubicPoly_eval]
    have heq : (-2 / 3 : ℝ) ^ 3 + (5 - (s : ℝ) - 3 * (t : ℝ)) * (-2 / 3 : ℝ) ^ 2 +
        (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ)) * (-2 / 3 : ℝ) +
        (2 - 2 * (s : ℝ) - (s : ℝ) * (t : ℝ)) =
        (-2 + 6 * (s : ℝ) - 9 * (s : ℝ) * (t : ℝ)) / 27 := by ring
    rw [heq]; nlinarith
  have hm1 : 0 < p.eval (-1) := by dsimp [p]; rw [cliquePendantCubicPoly_eval]; linarith
  let M : ℝ := 2 * (s : ℝ) + 4 * (t : ℝ) + (s : ℝ) * (t : ℝ) + 10
  have hM_gt : (s : ℝ) + 3 * (t : ℝ) + (s : ℝ) * (t : ℝ) + 6 < M := by dsimp [M]; nlinarith
  have h1 : 1 < M + 5 - (s : ℝ) - 3 * (t : ℝ) := by dsimp [M]; nlinarith
  have hM_pos : 0 < M := by linarith
  have hM_hi : 0 < p.eval M := by
    dsimp [p]; rw [cliquePendantCubicPoly_eval]
    have hhorner :
        M ^ 3 + (5 - (s : ℝ) - 3 * (t : ℝ)) * M ^ 2 +
          (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ)) * M +
          (2 - 2 * (s : ℝ) - (s : ℝ) * (t : ℝ)) =
          M * (M * (M + 5 - (s : ℝ) - 3 * (t : ℝ)) +
            (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ))) +
            (2 - 2 * (s : ℝ) - (s : ℝ) * (t : ℝ)) := by ring
    rw [hhorner]
    have hq1 : 4 * (s : ℝ) + 2 * (t : ℝ) + (s : ℝ) * (t : ℝ) <
        M * (M + 5 - (s : ℝ) - 3 * (t : ℝ)) := by nlinarith
    have hq2 : 2 * (s : ℝ) + (s : ℝ) * (t : ℝ) <
        M * (M * (M + 5 - (s : ℝ) - 3 * (t : ℝ)) +
          (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ))) := by nlinarith
    linarith
  have hmM_lo : p.eval (-M) < 0 := by
    dsimp [p]; rw [cliquePendantCubicPoly_eval]
    have hhorner :
        (-M) ^ 3 + (5 - (s : ℝ) - 3 * (t : ℝ)) * (-M) ^ 2 +
          (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ)) * (-M) +
          (2 - 2 * (s : ℝ) - (s : ℝ) * (t : ℝ)) =
          -M * (M * (M - 5 + (s : ℝ) + 3 * (t : ℝ)) +
            (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ))) +
            (2 - 2 * (s : ℝ) - (s : ℝ) * (t : ℝ)) := by ring
    rw [hhorner]
    have hlin : 1 < M - 5 + (s : ℝ) + 3 * (t : ℝ) := by dsimp [M]; nlinarith
    have hq1 : 10 + 4 * (s : ℝ) + 2 * (t : ℝ) + (s : ℝ) * (t : ℝ) <
        M * (M - 5 + (s : ℝ) + 3 * (t : ℝ)) := by dsimp [M]; nlinarith
    have hq2 : 2 < M * (M * (M - 5 + (s : ℝ) + 3 * (t : ℝ)) +
        (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ))) := by nlinarith
    nlinarith
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := exists_root_Icc_of_mul_neg (by linarith : (0 : ℝ) ≤ M) h0 hM_hi
  obtain ⟨r₂, hr₂_mem, hr₂⟩ :=
    exists_root_Icc_of_pos_neg (by norm_num : (-1 : ℝ) ≤ -2 / 3) hm1 h23
  obtain ⟨r₃, hr₃_mem, hr₃⟩ := exists_root_Icc_of_mul_neg (by linarith : -M ≤ -1) hmM_lo hm1
  have hr₁_gt : 0 < r₁ := lt_of_le_of_ne hr₁_mem.1 fun h ↦ by
    subst h; have h0' : p.eval 0 = 0 := hr₁; linarith
  have hr₂_gt : -1 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by
    have hm1' : p.eval (-1) = 0 := by rw [h]; exact hr₂
    linarith
  have hr₂_lt : r₂ < -2 / 3 := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by
    have h23' : p.eval (-2 / 3) = 0 := by rw [← h]; exact hr₂
    linarith
  have hr₃_lt : r₃ < -1 := lt_of_le_of_ne hr₃_mem.2 fun h ↦ by
    have hm1' : p.eval (-1) = 0 := by rw [← h]; exact hr₃
    linarith
  exact ⟨r₁, r₂, r₃, hr₁_gt, hr₂_gt, hr₂_lt, hr₃_lt,
    monic_cubic_eq_prod (cliquePendantCubicPoly_monic s t ℝ) (cliquePendantCubicPoly_natDegree s t)
      (by linarith) (by linarith) (by linarith) hr₁ hr₂ hr₃⟩

/-- For `2 ≤ t < s`, the second largest distance eigenvalue of `cliquePendantGraph s t ht.le`
equals `√2 - 2`. -/
theorem second_distEigenvalue_cliquePendantGraph_of_lt {s t : ℕ} (ht : t < s) (ht2 : 2 ≤ t) :
    distEigenvalues (cliquePendantGraph s t ht.le) ⟨1, by simp; omega⟩ = Real.sqrt 2 - 2 := by
  obtain ⟨r₁, r₂, r₃, hr₁_gt, hr₂_gt, hr₂_lt, hr₃_lt, hp_split⟩ :=
    exists_roots_cliquePendantCubicPoly ht ht2
  have hchar : distCharpoly (cliquePendantGraph s t ht.le) ℝ =
      (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (s - t - 1) *
        (Polynomial.X - Polynomial.C (Real.sqrt 2 - 2)) ^ (t - 1) *
        (Polynomial.X - Polynomial.C (-2 - Real.sqrt 2)) ^ (t - 1) *
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃)) := by
    rw [distCharpoly_cliquePendantGraph_of_lt_real ht (by omega), ← hp_split]
    have h1 : Polynomial.X + (1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
    have h2 : Polynomial.X + 2 - Polynomial.C (Real.sqrt 2) =
        Polynomial.X - Polynomial.C (Real.sqrt 2 - 2) := by
      simp only [map_sub, Polynomial.C_ofNat]; ring
    have h3 : Polynomial.X + 2 + Polynomial.C (Real.sqrt 2) =
        Polynomial.X - Polynomial.C (-2 - Real.sqrt 2) := by
      simp only [map_sub, map_neg, Polynomial.C_ofNat]; ring
    rw [h1, h2, h3]
  have hne_char : distCharpoly (cliquePendantGraph s t ht.le) ℝ ≠ 0 := by
    rw [distCharpoly_real_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots :
      (distCharpoly (cliquePendantGraph s t ht.le) ℝ).roots =
        (s - t - 1) • ({(-1 : ℝ)} : Multiset ℝ) +
          (t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
          (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
          ({r₁, r₂, r₃} : Multiset ℝ) := by
    rw [hchar] at hne_char ⊢
    have hne123 :
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (s - t - 1) *
          (Polynomial.X - Polynomial.C (Real.sqrt 2 - 2)) ^ (t - 1) *
          (Polynomial.X - Polynomial.C (-2 - Real.sqrt 2)) ^ (t - 1) ≠ 0 :=
      left_ne_zero_of_mul hne_char
    have hne12 :
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (s - t - 1) *
          (Polynomial.X - Polynomial.C (Real.sqrt 2 - 2)) ^ (t - 1) ≠ 0 :=
      left_ne_zero_of_mul hne123
    have hne4 :
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) ≠ 0 := right_ne_zero_of_mul hne_char
    have hne41 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ≠ 0 :=
      left_ne_zero_of_mul hne4
    rw [Polynomial.roots_mul hne_char, Polynomial.roots_mul hne123, Polynomial.roots_mul hne12,
      Polynomial.roots_mul hne4, Polynomial.roots_mul hne41,
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [Multiset.insert_eq_cons]
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq2_lt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hmem : Real.sqrt 2 - 2 ∈
      (s - t - 1) • ({(-1 : ℝ)} : Multiset ℝ) +
        (t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
        (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
        ({r₁, r₂, r₃} : Multiset ℝ) := by
    refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
      (Or.inr ?_)))))
    rw [Multiset.mem_nsmul]
    exact ⟨by omega, Multiset.mem_singleton_self _⟩
  have hunique : ∀ x ∈
      (s - t - 1) • ({(-1 : ℝ)} : Multiset ℝ) +
        (t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
        (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
        ({r₁, r₂, r₃} : Multiset ℝ), Real.sqrt 2 - 2 < x → x = r₁ := by
    intro x hx hgt
    simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_cons,
      Multiset.mem_singleton, or_assoc] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · rfl
    · exfalso; linarith [neg_two_thirds_lt_sqrt_two_sub_two]
    · exfalso; linarith
  have hcnt_r₁ :
      ((s - t - 1) • ({(-1 : ℝ)} : Multiset ℝ) +
        (t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
        (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
        ({r₁, r₂, r₃} : Multiset ℝ)).count r₁ = 1 := by
    have hne_m1 : r₁ ≠ -1 := by linarith
    have hne_c1 : r₁ ≠ Real.sqrt 2 - 2 := by linarith
    have hne_c2 : r₁ ≠ -2 - Real.sqrt 2 := by linarith
    have hne_r2 : r₁ ≠ r₂ := by linarith
    have hne_r3 : r₁ ≠ r₃ := by linarith
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_nsmul, Multiset.count_nsmul,
      Multiset.count_eq_zero.mpr (by simpa using hne_m1),
      Multiset.count_eq_zero.mpr (by simpa using hne_c1),
      Multiset.count_eq_zero.mpr (by simpa using hne_c2),
      Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.count_cons_self, Multiset.count_cons_of_ne hne_r2,
      Multiset.count_eq_zero.mpr (by simpa using hne_r3)]
    simp
  exact count_gt_eq_one_of_roots_eq hroots (by linarith) hmem hunique hcnt_r₁ (by simp; omega)

/-- For `s = t` (`2 ≤ t`), the second largest distance eigenvalue of
`cliquePendantGraph t t le_rfl` also equals `√2 - 2`. -/
theorem second_distEigenvalue_cliquePendantGraph_eq {t : ℕ} (ht2 : 2 ≤ t) :
    distEigenvalues (cliquePendantGraph t t le_rfl) ⟨1, by simp; omega⟩ = Real.sqrt 2 - 2 := by
  let q := cliquePendantQuadPoly t ℝ
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have h0 : q.eval 0 < 0 := by
    dsimp [q]; rw [cliquePendantQuadPoly_eval]; nlinarith
  have hm1 : q.eval (-1) < 0 := by
    dsimp [q]; rw [cliquePendantQuadPoly_eval]
    have heq : (-1 : ℝ) ^ 2 + (4 - 4 * (t : ℝ)) * (-1) + (2 - 2 * (t : ℝ) - (t : ℝ) ^ 2) =
        -((t : ℝ) - 1) ^ 2 := by ring
    rw [heq]; nlinarith
  let M : ℝ := 4 * (t : ℝ) + (t : ℝ) ^ 2 + 10
  have hM_hi : 0 < q.eval M := by
    dsimp [q]; rw [cliquePendantQuadPoly_eval]
    have hhorner :
        M ^ 2 + (4 - 4 * (t : ℝ)) * M + (2 - 2 * (t : ℝ) - (t : ℝ) ^ 2) =
          M * (M + 4 - 4 * (t : ℝ)) + (2 - 2 * (t : ℝ) - (t : ℝ) ^ 2) := by ring
    rw [hhorner]
    have h1 : 10 + (t : ℝ) ^ 2 < M + 4 - 4 * (t : ℝ) := by dsimp [M]; nlinarith
    have h2 : 2 * (t : ℝ) + (t : ℝ) ^ 2 < M * (M + 4 - 4 * (t : ℝ)) := by dsimp [M]; nlinarith
    linarith
  have hmM_lo : 0 < q.eval (-M) := by
    dsimp [q]; rw [cliquePendantQuadPoly_eval]
    have hhorner :
        (-M) ^ 2 + (4 - 4 * (t : ℝ)) * (-M) + (2 - 2 * (t : ℝ) - (t : ℝ) ^ 2) =
          M * (M - 4 + 4 * (t : ℝ)) + (2 - 2 * (t : ℝ) - (t : ℝ) ^ 2) := by ring
    rw [hhorner]
    have h1 : 4 * (t : ℝ) + (t : ℝ) ^ 2 < M - 4 + 4 * (t : ℝ) := by dsimp [M]; nlinarith
    have h2 : 2 * (t : ℝ) + (t : ℝ) ^ 2 < M * (M - 4 + 4 * (t : ℝ)) := by dsimp [M]; nlinarith
    linarith
  obtain ⟨r₁, hr₁_mem, hr₁⟩ :=
    exists_root_Icc_of_mul_neg (by dsimp [M]; nlinarith : (0 : ℝ) ≤ M) h0 hM_hi
  obtain ⟨r₂, hr₂_mem, hr₂⟩ :=
    exists_root_Icc_of_pos_neg (by dsimp [M]; nlinarith : -M ≤ (-1 : ℝ)) hmM_lo hm1
  have hr₁_gt : 0 < r₁ := lt_of_le_of_ne hr₁_mem.1 fun h ↦ by
    subst h
    have h0' : q.eval 0 = 0 := hr₁
    linarith
  have hr₂_lt : r₂ < -1 := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by
    have hm1' : q.eval (-1) = 0 := by rw [← h]; exact hr₂
    linarith
  have hq_split : q = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) :=
    monic_quad_eq_prod (cliquePendantQuadPoly_monic t ℝ) (cliquePendantQuadPoly_natDegree t)
      (by linarith) hr₁ hr₂
  have hchar : distCharpoly (cliquePendantGraph t t le_rfl) ℝ =
      (Polynomial.X - Polynomial.C (Real.sqrt 2 - 2)) ^ (t - 1) *
        (Polynomial.X - Polynomial.C (-2 - Real.sqrt 2)) ^ (t - 1) *
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
    rw [distCharpoly_cliquePendantGraph_eq_real t (by omega), ← hq_split]
    have h2 : Polynomial.X + 2 - Polynomial.C (Real.sqrt 2) =
        Polynomial.X - Polynomial.C (Real.sqrt 2 - 2) := by
      simp only [map_sub, Polynomial.C_ofNat]; ring
    have h3 : Polynomial.X + 2 + Polynomial.C (Real.sqrt 2) =
        Polynomial.X - Polynomial.C (-2 - Real.sqrt 2) := by
      simp only [map_sub, map_neg, Polynomial.C_ofNat]; ring
    rw [h2, h3]
  have hne_char : distCharpoly (cliquePendantGraph t t le_rfl) ℝ ≠ 0 := by
    rw [distCharpoly_real_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots :
      (distCharpoly (cliquePendantGraph t t le_rfl) ℝ).roots =
        (t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
          (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
          ({r₁, r₂} : Multiset ℝ) := by
    rw [hchar] at hne_char ⊢
    have hne12 :
        (Polynomial.X - Polynomial.C (Real.sqrt 2 - 2)) ^ (t - 1) *
          (Polynomial.X - Polynomial.C (-2 - Real.sqrt 2)) ^ (t - 1) ≠ 0 :=
      left_ne_zero_of_mul hne_char
    have hne3 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ≠ 0 :=
      right_ne_zero_of_mul hne_char
    rw [Polynomial.roots_mul hne_char, Polynomial.roots_mul hne12, Polynomial.roots_mul hne3,
      Polynomial.roots_pow, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [Multiset.insert_eq_cons]
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq2_lt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hmem : Real.sqrt 2 - 2 ∈
      (t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
        (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
        ({r₁, r₂} : Multiset ℝ) := by
    refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ?_)))
    rw [Multiset.mem_nsmul]
    exact ⟨by omega, Multiset.mem_singleton_self _⟩
  have hunique : ∀ x ∈
      (t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
        (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
        ({r₁, r₂} : Multiset ℝ), Real.sqrt 2 - 2 < x → x = r₁ := by
    intro x hx hgt
    simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_cons,
      Multiset.mem_singleton, or_assoc] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl
    · exfalso; linarith
  have hcnt_r₁ :
      ((t - 1) • ({Real.sqrt 2 - 2} : Multiset ℝ) +
        (t - 1) • ({-2 - Real.sqrt 2} : Multiset ℝ) +
        ({r₁, r₂} : Multiset ℝ)).count r₁ = 1 := by
    have hne_c1 : r₁ ≠ Real.sqrt 2 - 2 := by linarith
    have hne_c2 : r₁ ≠ -2 - Real.sqrt 2 := by linarith
    have hne_r2 : r₁ ≠ r₂ := by linarith
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
      Multiset.count_eq_zero.mpr (by simpa using hne_c1),
      Multiset.count_eq_zero.mpr (by simpa using hne_c2),
      Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_eq_zero.mpr (by simpa using hne_r2)]
    simp
  exact count_gt_eq_one_of_roots_eq hroots (by linarith) hmem hunique hcnt_r₁ (by simp; omega)

/-- For all `2 ≤ t ≤ s`, the second largest distance eigenvalue of `cliquePendantGraph s t ht`
satisfies `distEigenvalues (cliquePendantGraph s t ht) ⟨1, _⟩ = Real.sqrt 2 - 2`. -/
theorem second_distEigenvalue_cliquePendantGraph {s t : ℕ} (ht : t ≤ s) (ht2 : 2 ≤ t) :
    distEigenvalues (cliquePendantGraph s t ht) ⟨1, by simp; omega⟩ = Real.sqrt 2 - 2 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact second_distEigenvalue_cliquePendantGraph_eq ht2
  · exact second_distEigenvalue_cliquePendantGraph_of_lt hlt ht2

end SecondEigenvalue

/-! ### 2. Spectral Determination of $\mathbb{K}_s^t$ (Theorem 3.3) -/

section SpectralDetermination

private lemma cliquePendantCubicPoly_eval_sqrt_two_sub_two_ne_zero {s t : ℕ} (ht2 : 2 ≤ t) :
    (cliquePendantCubicPoly s t ℝ).eval (Real.sqrt 2 - 2) ≠ 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcubic :
      (cliquePendantCubicPoly s t ℝ).eval (Real.sqrt 2 - 2) =
        (t : ℝ) * (((10 : ℝ) - s) * Real.sqrt 2 - (14 - s)) := by
    rw [cliquePendantCubicPoly_eval]
    have hpol :
        (Real.sqrt 2 - 2) ^ 3 + (5 - (s : ℝ) - 3 * (t : ℝ)) * (Real.sqrt 2 - 2) ^ 2 +
          (6 - 4 * (s : ℝ) - 2 * (t : ℝ) - (s : ℝ) * (t : ℝ)) * (Real.sqrt 2 - 2) +
          (2 - 2 * (s : ℝ) - (s : ℝ) * (t : ℝ)) -
          (t : ℝ) * (((10 : ℝ) - s) * Real.sqrt 2 - (14 - s)) =
          (Real.sqrt 2 ^ 2 - 2) * (Real.sqrt 2 - 1 - (s : ℝ) - 3 * (t : ℝ)) := by
      have h3 : (Real.sqrt 2 - 2) ^ 3 =
          Real.sqrt 2 * Real.sqrt 2 ^ 2 - 6 * Real.sqrt 2 ^ 2 + 12 * Real.sqrt 2 - 8 := by ring
      have h2 : (Real.sqrt 2 - 2) ^ 2 = Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 4 := by ring
      rw [h3, h2]
      ring
    nlinarith [hsq, hpol]
  rw [hcubic, mul_ne_zero_iff]
  refine ⟨by exact_mod_cast (by omega : t ≠ 0), ?_⟩
  intro h0
  by_cases hs10 : (s : ℤ) = 10
  · have hsR : (s : ℝ) = 10 := by exact_mod_cast hs10
    rw [hsR] at h0
    norm_num at h0
  · have hq : Real.sqrt 2 = (((14 - (s : ℤ) : ℤ) / (10 - (s : ℤ) : ℤ) : ℚ) : ℝ) := by
      push_cast
      have hden : ((10 : ℝ) - s) ≠ 0 :=
        fun h ↦ hs10 (by exact_mod_cast (by linarith : (s : ℝ) = 10))
      rw [eq_div_iff hden]
      linarith
    exact irrational_sqrt_two.ne_rat _ hq

private lemma cliquePendantQuadPoly_eval_sqrt_two_sub_two_ne_zero {t : ℕ} (ht2 : 2 ≤ t) :
    (cliquePendantQuadPoly t ℝ).eval (Real.sqrt 2 - 2) ≠ 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad :
      (cliquePendantQuadPoly t ℝ).eval (Real.sqrt 2 - 2) =
        -(t : ℝ) * (4 * Real.sqrt 2 + (t : ℝ) - 6) := by
    rw [cliquePendantQuadPoly_eval]
    have h2 : (Real.sqrt 2 - 2) ^ 2 = Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 4 := by ring
    rw [h2, hsq]
    ring
  rw [hquad, mul_ne_zero_iff]
  refine ⟨by exact_mod_cast (by omega : -(t : ℤ) ≠ 0), ?_⟩
  intro h0
  have hq : Real.sqrt 2 = (((6 - (t : ℤ) : ℤ) / 4 : ℚ) : ℝ) := by
    push_cast
    linarith
  exact irrational_sqrt_two.ne_rat _ hq

private lemma rootMultiplicity_eq_of_eq_X_sub_C_pow_mul {p q : ℝ[X]} (a : ℝ) (m : ℕ)
    (hp : p = (Polynomial.X - Polynomial.C a) ^ m * q) (hq : q.eval a ≠ 0) :
    p.rootMultiplicity a = m := by
  have hmon : ((Polynomial.X - Polynomial.C a) ^ m).Monic := (Polynomial.monic_X_sub_C a).pow m
  have hq_ne : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  have hp_ne : p ≠ 0 := by
    rw [hp]
    exact fun h0 ↦ hq_ne (hmon.isRegular.left (by simp [h0]))
  refine le_antisymm ?_ ?_
  · rw [Polynomial.rootMultiplicity_le_iff hp_ne]
    rintro ⟨c, hc⟩
    rw [hp, pow_succ, mul_assoc] at hc
    have hdiv := hmon.isRegular.left hc
    have hev := congrArg (Polynomial.eval a) hdiv
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul] at hev
    exact hq hev
  · rw [Polynomial.le_rootMultiplicity_iff hp_ne, hp]
    exact dvd_mul_right _ _

/-- Exact multiplicity `t - 1` of the eigenvalue `√2 - 2` in `cliquePendantGraph s t ht` for all
`2 ≤ t ≤ s`. -/
theorem rootMultiplicity_sqrt_two_sub_two_cliquePendantGraph {s t : ℕ} (ht : t ≤ s) (ht2 : 2 ≤ t) :
    (distCharpoly (cliquePendantGraph s t ht) ℝ).rootMultiplicity (Real.sqrt 2 - 2) = t - 1 := by
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hlin_ne :
      (Polynomial.X + 2 + Polynomial.C (Real.sqrt 2) : ℝ[X]).eval (Real.sqrt 2 - 2) ≠ 0 := by
    simp [hsq2.ne']
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [distCharpoly_cliquePendantGraph_eq_real t (by omega)]
    have hfac :
        (Polynomial.X + 2 - Polynomial.C (Real.sqrt 2) : ℝ[X]) ^ (t - 1) *
            (Polynomial.X + 2 + Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
            cliquePendantQuadPoly t ℝ =
          (Polynomial.X - Polynomial.C (Real.sqrt 2 - 2)) ^ (t - 1) *
            ((Polynomial.X + 2 + Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
              cliquePendantQuadPoly t ℝ) := by
      have hsub : Polynomial.X + 2 - Polynomial.C (Real.sqrt 2) =
          Polynomial.X - Polynomial.C (Real.sqrt 2 - 2) := by
        simp only [map_sub, Polynomial.C_ofNat]; ring
      rw [hsub, mul_assoc]
    refine rootMultiplicity_eq_of_eq_X_sub_C_pow_mul _ _ hfac ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, mul_ne_zero_iff]
    exact ⟨pow_ne_zero _ hlin_ne, cliquePendantQuadPoly_eval_sqrt_two_sub_two_ne_zero ht2⟩
  · rw [distCharpoly_cliquePendantGraph_of_lt_real hlt (by omega)]
    have h1_ne : (Polynomial.X + 1 : ℝ[X]).eval (Real.sqrt 2 - 2) ≠ 0 := by
      have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      simp; linarith
    have hfac :
        (Polynomial.X + 1 : ℝ[X]) ^ (s - t - 1) *
            (Polynomial.X + 2 - Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
            (Polynomial.X + 2 + Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
            cliquePendantCubicPoly s t ℝ =
          (Polynomial.X - Polynomial.C (Real.sqrt 2 - 2)) ^ (t - 1) *
            ((Polynomial.X + 1) ^ (s - t - 1) *
              (Polynomial.X + 2 + Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
              cliquePendantCubicPoly s t ℝ) := by
      have hsub : Polynomial.X + 2 - Polynomial.C (Real.sqrt 2) =
          Polynomial.X - Polynomial.C (Real.sqrt 2 - 2) := by
        simp only [map_sub, Polynomial.C_ofNat]; ring
      rw [hsub]; ring
    refine rootMultiplicity_eq_of_eq_X_sub_C_pow_mul _ _ hfac ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, mul_ne_zero_iff]
    exact ⟨⟨pow_ne_zero _ h1_ne, pow_ne_zero _ hlin_ne⟩,
      cliquePendantCubicPoly_eval_sqrt_two_sub_two_ne_zero ht2⟩

/-- Exact multiplicity of `-1` as a root of `distCharpoly (cliquePendantGraph s t ht) ℝ`:
`s - t - 1` when `t < s` and `0` when `s = t` (`s - t - 1` in `ℕ` truncated subtraction). -/
theorem rootMultiplicity_neg_one_cliquePendantGraph {s t : ℕ} (ht : t ≤ s) (ht2 : 2 ≤ t) :
    (distCharpoly (cliquePendantGraph s t ht) ℝ).rootMultiplicity (-1) = s - t - 1 := by
  have hquad_ne : (Polynomial.X ^ 2 + 4 * Polynomial.X + 2 : ℝ[X]).eval (-1) ≠ 0 := by norm_num
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [distCharpoly_cliquePendantGraph_eq t (by omega) ℝ, Nat.sub_self]
    have hres_ne : (cliquePendantQuadPoly t ℝ).eval (-1) ≠ 0 := by
      rw [cliquePendantQuadPoly_eval]
      have heq : (-1 : ℝ) ^ 2 + (4 - 4 * (t : ℝ)) * (-1) + (2 - 2 * (t : ℝ) - (t : ℝ) ^ 2) =
          -((t : ℝ) - 1) ^ 2 := by ring
      rw [heq]
      have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
      nlinarith
    have hfac :
        (Polynomial.X ^ 2 + 4 * Polynomial.X + 2 : ℝ[X]) ^ (t - 1) * cliquePendantQuadPoly t ℝ =
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ 0 *
            ((Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) * cliquePendantQuadPoly t ℝ) := by
      simp
    refine rootMultiplicity_eq_of_eq_X_sub_C_pow_mul _ _ hfac ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, mul_ne_zero_iff]
    exact ⟨pow_ne_zero _ hquad_ne, hres_ne⟩
  · rw [distCharpoly_cliquePendantGraph_of_lt hlt (by omega) ℝ]
    have hcub_ne : (cliquePendantCubicPoly s t ℝ).eval (-1) ≠ 0 := by
      rw [cliquePendantCubicPoly_eval]
      have hst : (t : ℝ) < s := by exact_mod_cast hlt
      linarith
    have hfac :
        (Polynomial.X + 1 : ℝ[X]) ^ (s - t - 1) *
            (Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) *
            cliquePendantCubicPoly s t ℝ =
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (s - t - 1) *
            ((Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) *
              cliquePendantCubicPoly s t ℝ) := by
      have h1 : Polynomial.X + (1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
      rw [h1, mul_assoc]
    refine rootMultiplicity_eq_of_eq_X_sub_C_pow_mul _ _ hfac ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, mul_ne_zero_iff]
    exact ⟨pow_ne_zero _ hquad_ne, hcub_ne⟩

/-- Two distance-cospectral graphs in the clique-pendant family `K_s^t` (`2 ≤ t ≤ s`) have
identical parameters `s₁ = s₂` and `t₁ = t₂` and are therefore isomorphic. -/
theorem iso_of_areDistCospectral_cliquePendantGraph {s₁ t₁ s₂ t₂ : ℕ}
    (ht₁ : t₁ ≤ s₁) (ht₂ : t₂ ≤ s₂) (ht₁2 : 2 ≤ t₁) (ht₂2 : 2 ≤ t₂)
    (hcos : AreDistCospectral (cliquePendantGraph s₁ t₁ ht₁) (cliquePendantGraph s₂ t₂ ht₂)) :
    Nonempty (cliquePendantGraph s₁ t₁ ht₁ ≃g cliquePendantGraph s₂ t₂ ht₂) := by
  have hchar := (areDistCospectral_iff_distCharpoly_eq _ _).mp hcos
  have hmult := congrArg (Polynomial.rootMultiplicity (Real.sqrt 2 - 2)) hchar
  rw [rootMultiplicity_sqrt_two_sub_two_cliquePendantGraph ht₁ ht₁2,
    rootMultiplicity_sqrt_two_sub_two_cliquePendantGraph ht₂ ht₂2] at hmult
  have ht_eq : t₁ = t₂ := by omega
  have hcard := hcos.card_eq
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hs_eq : s₁ = s₂ := by omega
  subst ht_eq; subst hs_eq
  exact ⟨.refl⟩

/-- No two non-isomorphic graphs in the clique-pendant family $\mathbb{K}_s^t$
(`Papers.arxiv_1504_04225.InCliquePendantFamily`) are distance-cospectral. -/
theorem not_areDistCospectral_of_not_iso_inCliquePendantFamily {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : InCliquePendantFamily G) (hH : InCliquePendantFamily H)
    (hni : ¬ Nonempty (G ≃g H)) :
    ¬ AreDistCospectral G H := by
  intro hcos
  rcases hG with ⟨s₁, t₁, ht₁, ht₁2, ⟨isoG⟩⟩
  rcases hH with ⟨s₂, t₂, ht₂, ht₂2, ⟨isoH⟩⟩
  have hcos' : AreDistCospectral (cliquePendantGraph s₁ t₁ ht₁) (cliquePendantGraph s₂ t₂ ht₂) :=
    (Iso.areDistCospectral isoG.symm).trans (hcos.trans (Iso.areDistCospectral isoH))
  obtain ⟨iso⟩ := iso_of_areDistCospectral_cliquePendantGraph ht₁ ht₂ ht₁2 ht₂2 hcos'
  exact hni ⟨isoG.trans (iso.trans isoH.symm)⟩

end SpectralDetermination

end Papers.arxiv_1504_04225
