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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust Generalized CRT for Two Integers: Circular Gaps and Cyclic Sorting

Auxiliary rounding, circular distance, circular gap, and cyclic sorting lemmas supporting the
clustering decomposition (Lemma 2, Appendix A) in `arXiv:1510.03277v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1510_03277.maxErr`: maximum absolute error $\tau = \max_{l,k} |\Delta r_{l,k}|$.
- `Papers.arxiv_1510_03277.sum_gapD`, `Papers.arxiv_1510_03277.sum_pairedGap`: total sum of
  circular gaps equals $M$.
- `Papers.arxiv_1510_03277.cyclic_sort_of_monotone`: cyclic rotation characterizing sorted
  remainders modulo $M$ on an interval of length strictly less than $M$.
- `Papers.arxiv_1510_03277.clusters_of_pairedGap_gt_half`: identification of
  $\Omega_1, \Omega_2$ and uniqueness of the splitting index when some paired gap exceeds $M / 2$.
- `Papers.arxiv_1510_03277.cluster1_monotone`, `Papers.arxiv_1510_03277.cluster2_monotone`:
  monotonicity of the two clusters.

## Source correspondence

- `GCRT_one_cloumn.tex`, Section 4, Lemma 2, and Appendix A.
-/

namespace Papers.arxiv_1510_03277

public section

/-! ### Auxiliary Rounding, Circular Distance, and Error-Bound Lemmas -/

/-- Maximum absolute remainder error $\tau = \max_{l, k} |\Delta r_{l, k}|$. -/
@[expose] noncomputable def maxErr {K : ℕ} (hK : 0 < K) (Δr : Fin 2 → Fin K → ℝ) : ℝ :=
  max ((Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ |Δr 0 k|)
    ((Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ |Δr 1 k|)

/-- Unfolding identity for `maxErr`. -/
lemma maxErr_def {K : ℕ} (hK : 0 < K) (Δr : Fin 2 → Fin K → ℝ) :
    maxErr hK Δr =
      max ((Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ |Δr 0 k|)
        ((Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ |Δr 1 k|) :=
  rfl

/-- Every remainder error $|\Delta r_{l,k}|$ is bounded by `maxErr hK Δr`. -/
lemma abs_le_maxErr {K : ℕ} (hK : 0 < K) (Δr : Fin 2 → Fin K → ℝ) (l : Fin 2) (k : Fin K) :
    |Δr l k| ≤ maxErr hK Δr := by
  rw [maxErr_def]; fin_cases l
  · exact le_trans (Finset.le_sup' (fun j ↦ |Δr 0 j|) (Finset.mem_univ k)) (le_max_left _ _)
  · exact le_trans (Finset.le_sup' (fun j ↦ |Δr 1 j|) (Finset.mem_univ k)) (le_max_right _ _)

/-- The maximum absolute remainder error `maxErr hK Δr` is nonnegative. -/
lemma maxErr_nonneg {K : ℕ} (hK : 0 < K) (Δr : Fin 2 → Fin K → ℝ) : 0 ≤ maxErr hK Δr :=
  le_trans (abs_nonneg _) (abs_le_maxErr hK Δr 0 ⟨0, hK⟩)

/-- Rounding a real number with $|x| < 1 / 2$ yields $0$. -/
lemma round_eq_zero_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) : round x = 0 := by
  rw [abs_lt] at hx
  have h1 : (round x : ℝ) ≤ x + 1 / 2 := round_le_add_half x
  have h2 : x - 1 / 2 < (round x : ℝ) := sub_half_lt_round x
  have hz1 : round x < 1 := Int.cast_lt.mp (show (round x : ℝ) < (1 : ℤ) by push_cast; linarith)
  have hz2 : -1 < round x := Int.cast_lt.mp (show ((-1 : ℤ) : ℝ) < round x by push_cast; linarith)
  omega

/-- Symmetry of vanishing circular distance. -/
lemma circDist_eq_zero_symm {C x y : ℝ} (hC : 0 < C) :
    circDist C x y = 0 ↔ circDist C y x = 0 := by
  rw [circDist_eq_zero_iff hC, circDist_eq_zero_iff hC]
  constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨-z, ?_⟩ <;> push_cast <;> linarith

/-- Transitivity of vanishing circular distance. -/
lemma circDist_eq_zero_trans {C x y z : ℝ} (hC : 0 < C)
    (hxy : circDist C x y = 0) (hyz : circDist C y z = 0) : circDist C x z = 0 := by
  rw [circDist_eq_zero_iff hC] at hxy hyz ⊢
  rcases hxy with ⟨a, ha⟩; rcases hyz with ⟨b, hb⟩; refine ⟨a + b, ?_⟩; push_cast; linarith

/-- Vanishing circular distance is invariant under subtracting integer multiples of $C$. -/
lemma circDist_sub_intCast_right_iff {C x y : ℝ} (hC : 0 < C) (z : ℤ) :
    circDist C x (y - (z : ℝ) * C) = 0 ↔ circDist C x y = 0 := by
  rw [circDist_eq_zero_iff hC, circDist_eq_zero_iff hC]
  constructor <;> rintro ⟨k, hk⟩ <;> [refine ⟨k - z, ?_⟩; refine ⟨k + z, ?_⟩] <;>
    push_cast <;> linarith

/-- Vanishing circular distance is invariant under adding integer multiples of $C$. -/
lemma circDist_add_intCast_left_iff {C x y : ℝ} (hC : 0 < C) (z : ℤ) :
    circDist C (x + (z : ℝ) * C) y = 0 ↔ circDist C x y = 0 := by
  rw [circDist_eq_zero_iff hC, circDist_eq_zero_iff hC]
  constructor <;> rintro ⟨k, hk⟩ <;> [refine ⟨k - z, ?_⟩; refine ⟨k + z, ?_⟩] <;>
    push_cast <;> linarith

/-- Two numbers with vanishing circular distance and $|x - y| < C$ are equal. -/
lemma eq_of_circDist_eq_zero_of_abs_lt {C x y : ℝ} (hC : 0 < C)
    (h0 : circDist C x y = 0) (hlt : |x - y| < C) : x = y := by
  rw [circDist_eq_zero_iff hC] at h0; rcases h0 with ⟨z, hz⟩
  rw [hz, abs_mul, abs_of_pos hC] at hlt
  have hz_abs : |z| < 1 := by exact_mod_cast (by nlinarith : |(z : ℝ)| < 1)
  rw [abs_lt] at hz_abs; have hz0 : z = 0 := by omega
  subst hz0; simp at hz; linarith

/-- Floor formula for `realMod`. -/
lemma realMod_eq_sub_floor {x M : ℝ} : realMod x M = x - (⌊x / M⌋ : ℝ) * M := realMod_def x M

/-- Modulo reduction of $x = M q + r + \Delta r$ agrees with `realMod (r + Δr) M`. -/
lemma realMod_eq_of_eq_mul_add {M : ℝ} (hM : 0 < M) (q : ℤ) (r Δr x : ℝ)
    (hx : x = M * (q : ℝ) + r + Δr) : realMod x M = realMod (r + Δr) M := by
  rw [show x = (r + Δr) + (q : ℝ) * M by linarith, realMod_add_intCast_mul hM q]

/-! ### Circular Gaps, Merge Bounds, and Cyclic Sorting (Appendix A) -/

/-- Distinct integers scaled by $M > 0$ differ in absolute value by at least $M$. -/
lemma mul_abs_sub_ge_of_ne {M : ℝ} (hM : 0 < M) {a b : ℤ} (h : a ≠ b) :
    M ≤ |((a : ℝ) - (b : ℝ)) * M| := by
  rw [abs_mul, abs_of_pos hM]
  rcases (show a ≤ b - 1 ∨ b + 1 ≤ a by omega) with h1 | h1
  · have hR : (a : ℝ) ≤ (b : ℝ) - 1 := by simpa using (Int.cast_le (R := ℝ)).mpr h1
    rw [abs_of_nonpos (by linarith)]; nlinarith
  · have hR : (b : ℝ) + 1 ≤ (a : ℝ) := by simpa using (Int.cast_le (R := ℝ)).mpr h1
    rw [abs_of_nonneg (by linarith)]; nlinarith

/-- Circular gap `gapD M s k` for non-wrapping index `k.val + 1 < 2 * K`. -/
lemma gapD_of_lt {K : ℕ} {M : ℝ} {s : Fin (2 * K) → ℝ} {k : Fin (2 * K)}
    (hk : k.val + 1 < 2 * K) : gapD M s k = s ⟨k.val + 1, hk⟩ - s k := by
  rw [gapD_def]; simp only [hk, dite_true]

/-- Circular gap `gapD M s k` at the wrap-around index `k.val + 1 = 2 * K`. -/
lemma gapD_of_not_lt {K : ℕ} (h2K : 0 < 2 * K) {M : ℝ} {s : Fin (2 * K) → ℝ}
    {k : Fin (2 * K)} (hk : ¬ k.val + 1 < 2 * K) :
    gapD M s k = s ⟨0, h2K⟩ - s k + M := by
  rw [gapD_def]; simp only [hk, dite_false]

/-- Nonnegativity of `gapD M s k` for a monotone sequence in $[0, M)$. -/
lemma gapD_nonneg {K : ℕ} {M : ℝ} (_hM : 0 < M) {s : Fin (2 * K) → ℝ}
    (hs_mono : Monotone s) (hs_lo : ∀ i, 0 ≤ s i) (hs_hi : ∀ i, s i < M)
    (k : Fin (2 * K)) : 0 ≤ gapD M s k := by
  rw [gapD_def]; split_ifs
  · exact sub_nonneg.mpr (hs_mono (Fin.mk_le_mk.mpr (Nat.le_succ _)))
  · linarith [hs_lo ⟨0, by omega⟩, hs_hi k]

/-- Nonnegativity of `pairedGap M s k` for a monotone sequence in $[0, M)$. -/
lemma pairedGap_nonneg {K : ℕ} {M : ℝ} (hM : 0 < M) {s : Fin (2 * K) → ℝ}
    (hs_mono : Monotone s) (hs_lo : ∀ i, 0 ≤ s i) (hs_hi : ∀ i, s i < M)
    (k : Fin K) : 0 ≤ pairedGap M s k :=
  add_nonneg (gapD_nonneg hM hs_mono hs_lo hs_hi _) (gapD_nonneg hM hs_mono hs_lo hs_hi _)

/-- Sum of all $2K$ circular gaps equals $M$. -/
lemma sum_gapD {K : ℕ} (hK : 0 < K) (M : ℝ) (s : Fin (2 * K) → ℝ) :
    ∑ k : Fin (2 * K), gapD M s k = M := by
  have h2K : 0 < 2 * K := by omega
  let g : ℕ → ℝ := fun m ↦ s ⟨m % (2 * K), Nat.mod_lt _ h2K⟩
  let last : Fin (2 * K) := ⟨2 * K - 1, by omega⟩
  have hitem : ∀ k : Fin (2 * K),
      gapD M s k = (g (k.val + 1) - g k.val) + if k = last then M else 0 := fun k ↦ by
    have hk : g k.val = s k := congrArg s (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt k.isLt))
    by_cases h1 : k.val + 1 < 2 * K
    · have hne : k ≠ last := fun h ↦ by
        have := congrArg Fin.val h; dsimp [last] at this; omega
      have h1' : g (k.val + 1) = s ⟨k.val + 1, h1⟩ :=
        congrArg s (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt h1))
      rw [gapD_of_lt h1, h1', hk, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring
    · have heq : k = last := Fin.ext (by dsimp [last]; omega)
      have h0 : g (k.val + 1) = s ⟨0, h2K⟩ :=
        congrArg s (Fin.ext (by dsimp; rw [show k.val + 1 = 2 * K by omega, Nat.mod_self]))
      rw [gapD_of_not_lt h2K h1, h0, hk, ite_eq_left_iff.mpr fun h ↦ absurd heq h]
  rw [Finset.sum_congr rfl fun k _ ↦ hitem k, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m), Finset.sum_range_sub g,
    Finset.sum_ite_eq']
  have hg : g (2 * K) = g 0 := congrArg s (Fin.ext (by dsimp; simp))
  simp [Finset.mem_univ, hg]

/-- Sum of the $K$ paired circular gaps $D_k + D_{k + K}$ equals $M$. -/
lemma sum_pairedGap {K : ℕ} (hK : 0 < K) (M : ℝ) (s : Fin (2 * K) → ℝ) :
    ∑ k : Fin K, pairedGap M s k = M := by
  simp only [pairedGap_def, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin K, gapD M s ⟨k.val, by omega⟩) =
      ∑ i : Fin K, gapD M s ⟨(Fin.castAdd K i).val, by omega⟩ := rfl
  have h2 : (∑ k : Fin K, gapD M s ⟨k.val + K, by omega⟩) =
      ∑ i : Fin K, gapD M s ⟨(Fin.natAdd K i).val, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (gapD M s) (Fin.ext (by simp [Nat.add_comm]))
  rw [h1, h2, ← Fin.sum_univ_add (fun i : Fin (K + K) ↦ gapD M s ⟨i.val, by omega⟩),
    ← Fintype.sum_equiv (finCongr (show 2 * K = K + K by omega)) _ _ fun _ ↦ rfl]
  exact sum_gapD hK M s

/-- Uniqueness of an index whose paired gap strictly exceeds $M / 2$. -/
lemma existsUnique_pairedGap_gt_of_exists {K : ℕ} {M : ℝ}
    {s : Fin (2 * K) → ℝ} (h_nonneg : ∀ k : Fin K, 0 ≤ pairedGap M s k)
    (h_sum : ∑ k : Fin K, pairedGap M s k = M)
    (hex : ∃ k : Fin K, M / 2 < pairedGap M s k) :
    ∃! k : Fin K, M / 2 < pairedGap M s k := by
  rcases hex with ⟨k₀, hk₀⟩; refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩; by_contra hne
  have hle : pairedGap M s k₀ + pairedGap M s k ≤ ∑ i : Fin K, pairedGap M s i := by
    rw [← Finset.sum_pair (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ h_nonneg i
  linarith

/-- Pigeonhole half-bounds when sorting two $K$-element sequences bounded in $[loA, hiA]$ and
$[loB, hiB]$. -/
lemma sorted_halves_bounds {K : ℕ} (hK : 0 < K) (fA fB : Fin K → ℝ)
    {loA hiA loB hiB : ℝ}
    (hfA : ∀ k, loA ≤ fA k ∧ fA k ≤ hiA) (hfB : ∀ k, loB ≤ fB k ∧ fB k ≤ hiB)
    (c : Fin (2 * K) → ℝ) (hc_mono : Monotone c) (σ : Equiv.Perm (Fin (2 * K)))
    (hσ : ∀ i : Fin (2 * K),
      c i = if h : (σ i).val < K then fA ⟨(σ i).val, h⟩ else fB ⟨(σ i).val - K, by omega⟩) :
    min loA loB ≤ c ⟨0, by omega⟩ ∧ c ⟨2 * K - 1, by omega⟩ ≤ max hiA hiB ∧
      c ⟨K - 1, by omega⟩ ≤ hiA ∧ c ⟨K - 1, by omega⟩ ≤ hiB ∧
      loA ≤ c ⟨K, by omega⟩ ∧ loB ≤ c ⟨K, by omega⟩ := by
  have hpig_hi : ∀ (g : Fin K → Fin (2 * K)), Function.Injective g →
      (∀ j, c (g j) < c ⟨K - 1, by omega⟩) → False := fun g hg_inj hg_lt ↦ by
    let f : Fin K → Fin (K - 1) := fun j ↦ ⟨(g j).val, by
      by_contra hge
      exact absurd (hc_mono (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge))) (not_le_of_gt (hg_lt j))⟩
    have hcard := Fintype.card_le_of_injective f fun j₁ j₂ heq ↦
      hg_inj (Fin.ext (by simpa [f] using congrArg Fin.val heq))
    simp only [Fintype.card_fin] at hcard; omega
  have hpig_lo : ∀ (g : Fin K → Fin (2 * K)), Function.Injective g →
      (∀ j, c ⟨K, by omega⟩ < c (g j)) → False := fun g hg_inj hg_gt ↦ by
    have hKlt : ∀ j, K < (g j).val := fun j ↦ by
      by_contra hle
      exact absurd (hc_mono (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hle))) (not_le_of_gt (hg_gt j))
    let f : Fin K → Fin (K - 1) := fun j ↦ ⟨(g j).val - (K + 1), by have := hKlt j; omega⟩
    have hcard := Fintype.card_le_of_injective f fun j₁ j₂ heq ↦ by
      have h1 := hKlt j₁; have h2 := hKlt j₂
      have hv : (g j₁).val - (K + 1) = (g j₂).val - (K + 1) := by
        simpa [f] using congrArg Fin.val heq
      exact hg_inj (Fin.ext (by omega))
    simp only [Fintype.card_fin] at hcard; omega
  have hA : ∀ j : Fin K, loA ≤ c (σ.symm ⟨j.val, by omega⟩) ∧
      c (σ.symm ⟨j.val, by omega⟩) ≤ hiA := fun j ↦ by
    have h := hσ (σ.symm ⟨j.val, by omega⟩)
    simp only [Equiv.apply_symm_apply, j.isLt, dite_true] at h; rw [h]; exact hfA _
  have hB : ∀ j : Fin K, loB ≤ c (σ.symm ⟨K + j.val, by omega⟩) ∧
      c (σ.symm ⟨K + j.val, by omega⟩) ≤ hiB := fun j ↦ by
    have h := hσ (σ.symm ⟨K + j.val, by omega⟩)
    simp only [Equiv.apply_symm_apply, show ¬ K + j.val < K by omega, dite_false] at h
    rw [h]; exact hfB _
  have hgA : Function.Injective (fun j : Fin K ↦ σ.symm ⟨j.val, by omega⟩) :=
    fun _ _ h ↦ Fin.ext (Fin.mk.inj (σ.symm.injective h))
  have hgB : Function.Injective (fun j : Fin K ↦ σ.symm ⟨K + j.val, by omega⟩) :=
    fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (σ.symm.injective h); omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ ⟨0, by omega⟩]; split_ifs
    · exact le_trans (min_le_left _ _) (hfA _).1
    · exact le_trans (min_le_right _ _) (hfB _).1
  · rw [hσ ⟨2 * K - 1, by omega⟩]; split_ifs
    · exact le_trans (hfA _).2 (le_max_left _ _)
    · exact le_trans (hfB _).2 (le_max_right _ _)
  · by_contra! hlt; exact hpig_hi _ hgA fun j ↦ lt_of_le_of_lt (hA j).2 hlt
  · by_contra! hlt; exact hpig_hi _ hgB fun j ↦ lt_of_le_of_lt (hB j).2 hlt
  · by_contra! hlt; exact hpig_lo _ hgA fun j ↦ lt_of_lt_of_le hlt (hA j).1
  · by_contra! hlt; exact hpig_lo _ hgB fun j ↦ lt_of_lt_of_le hlt (hB j).1

/-- Cyclic sorting invariance for a monotone $2K$-tuple of diameter strictly less than $M$. -/
lemma cyclic_sort_of_monotone {K : ℕ} (hK : 0 < K) {M : ℝ} (hM : 0 < M)
    (u c : Fin (2 * K) → ℝ) (σ : Equiv.Perm (Fin (2 * K)))
    (hc_mono : Monotone c) (hc_diam : c ⟨2 * K - 1, by omega⟩ - c ⟨0, by omega⟩ < M)
    (hu_eq : ∀ i, u i = realMod (c (σ i)) M) :
    ∃ (p q : ℕ) (_hp : p < 2 * K) (_hq : q < 2 * K)
      (hpq : q = 0 ∧ p = 0 ∨ 0 < q ∧ p + q = 2 * K),
      (let L := ⌊c ⟨0, by omega⟩ / M⌋
       let s := u ∘ Tuple.sort u
       (∀ m : Fin (2 * K),
         s m = if hm : m.val < q then
             c ⟨m.val + p, by rcases hpq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩ -
               ((L + 1 : ℤ) : ℝ) * M
           else c ⟨m.val - q, by omega⟩ - (L : ℝ) * M) ∧
       (∀ i : Fin (2 * K),
         gapD M s ⟨(q + i.val) % (2 * K), Nat.mod_lt _ (by omega)⟩ = gapD M c i) ∧
       (∀ k : Fin K,
         pairedGap M s ⟨(q + k.val) % K, Nat.mod_lt _ hK⟩ = pairedGap M c k)) := by
  have h2K : 0 < 2 * K := by omega
  let L : ℤ := ⌊c ⟨0, h2K⟩ / M⌋
  let L' : ℤ := ⌊c ⟨2 * K - 1, by omega⟩ / M⌋
  have hL_range : ∀ i : Fin (2 * K), L ≤ ⌊c i / M⌋ ∧ ⌊c i / M⌋ ≤ L' := fun i ↦
    ⟨Int.floor_mono (div_le_div_of_nonneg_right
        (hc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))) hM.le),
      Int.floor_mono (div_le_div_of_nonneg_right (hc_mono (Nat.le_sub_one_of_lt i.isLt)) hM.le)⟩
  have hL'_le : L' ≤ L + 1 := by
    have h0 : c ⟨0, h2K⟩ / M < (L : ℝ) + 1 := Int.lt_floor_add_one _
    have hlast : c ⟨2 * K - 1, by omega⟩ / M < c ⟨0, h2K⟩ / M + 1 := by
      rw [div_add_one hM.ne']; exact div_lt_div_of_pos_right (by linarith) hM
    have hltZ : L' < L + 2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  let S : Finset (Fin (2 * K)) := Finset.univ.filter (fun i ↦ ⌊c i / M⌋ = L + 1)
  have h_pq : ∃ p q : ℕ, p < 2 * K ∧ q < 2 * K ∧
      (q = 0 ∧ p = 0 ∨ 0 < q ∧ p + q = 2 * K) ∧
      (∀ i : Fin (2 * K), i.val < p → ⌊c i / M⌋ = L) ∧
      (∀ i : Fin (2 * K), p ≤ i.val → ⌊c i / M⌋ = if q = 0 then L else L + 1) := by
    by_cases hEq : L' = L
    · refine ⟨0, 0, h2K, h2K, Or.inl ⟨rfl, rfl⟩, fun i hi ↦ by omega, fun i _ ↦ ?_⟩
      simp only [ite_true]; have hr := hL_range i; omega
    · have hL'1 : L' = L + 1 := by have := (hL_range ⟨2 * K - 1, by omega⟩).1; omega
      have hS_ne : S.Nonempty := ⟨⟨2 * K - 1, by omega⟩, by simp [S, L', hL'1]⟩
      let i0 := S.min' hS_ne
      have hi0_fl : ⌊c i0 / M⌋ = L + 1 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
      have hi0_pos : 0 < i0.val := by
        by_contra h0
        have hi0_eq : i0 = ⟨0, h2K⟩ := Fin.ext (by dsimp; omega)
        rw [hi0_eq] at hi0_fl; change L = L + 1 at hi0_fl; omega
      refine ⟨i0.val, 2 * K - i0.val, i0.isLt, by omega, Or.inr ⟨by omega, by omega⟩, ?_, ?_⟩
      · intro i hi
        have hne : ⌊c i / M⌋ ≠ L + 1 := by
          simpa [S] using fun hm ↦ not_le_of_gt (show i < i0 from hi) (Finset.min'_le S i hm)
        have hr := hL_range i; omega
      · intro i hi; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        have hle : L + 1 ≤ ⌊c i / M⌋ := by
          rw [← hi0_fl]; exact Int.floor_mono (div_le_div_of_nonneg_right (hc_mono hi) hM.le)
        have hr := hL_range i; omega
  rcases h_pq with ⟨p, q, hp, hq, hpq, hfl_lt, hfl_ge⟩
  have hpq_lt : ∀ {m : ℕ}, m < q → m + p < 2 * K := fun hm ↦ by
    rcases hpq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hpq_lt_p : ∀ {i : ℕ}, i < p → i + q < 2 * K := fun hi ↦ by
    rcases hpq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let τ_rot : Equiv.Perm (Fin (2 * K)) :=
    { toFun := fun m ↦ if hm : m.val < q then ⟨m.val + p, hpq_lt hm⟩ else ⟨m.val - q, by omega⟩
      invFun := fun i ↦ if hi : i.val < p then ⟨i.val + q, hpq_lt_p hi⟩ else ⟨i.val - p, by omega⟩
      left_inv := fun m ↦ Fin.ext (by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨_, _⟩
        · simp
        · by_cases hm : m.val < q
          · simp [hm, show ¬ m.val + p < p by omega]
          · simp [hm, show m.val - q < p by omega]; omega)
      right_inv := fun i ↦ Fin.ext (by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨_, _⟩
        · simp
        · by_cases hi : i.val < p
          · simp [hi, show ¬ i.val + q < q by omega]
          · simp [hi, show i.val - p < q by omega]; omega) }
  let s' : Fin (2 * K) → ℝ := fun m ↦
    if hm : m.val < q then c ⟨m.val + p, hpq_lt hm⟩ - ((L + 1 : ℤ) : ℝ) * M
    else c ⟨m.val - q, by omega⟩ - (L : ℝ) * M
  have hs'_mod : ∀ m : Fin (2 * K),
      s' m = c (τ_rot m) - (L : ℝ) * M - (if m.val < q then M else 0) := fun m ↦ by
    dsimp only [s', τ_rot, Equiv.coe_fn_mk]; split_ifs <;> push_cast <;> ring
  have hs'_eq : ∀ m : Fin (2 * K), s' m = realMod (c (τ_rot m)) M := fun m ↦ by
    rw [realMod_def, hs'_mod]; split_ifs with hm
    · have hq_pos : 0 < q := by omega
      have hfl := hfl_ge (τ_rot m) (by dsimp [τ_rot]; simp only [hm, dite_true]; omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hfl; rw [hfl]; push_cast; ring
    · have hfl : ⌊c (τ_rot m) / M⌋ = L := by
        rcases hpq with ⟨hq0, _⟩ | ⟨_, _⟩
        · simpa [hq0] using hfl_ge (τ_rot m) (by omega)
        · exact hfl_lt (τ_rot m) (by dsimp [τ_rot]; simp only [hm, dite_false]; omega)
      rw [hfl]; ring
  have hs'_perm : s' = u ∘ ⇑(τ_rot.trans σ.symm) := by
    ext m; change s' m = u (σ.symm (τ_rot m)); rw [hs'_eq, hu_eq]; simp
  have hs'_mono : Monotone s' := fun m₁ m₂ hm₁₂ ↦ by
    rw [hs'_mod, hs'_mod]; by_cases h1 : m₁.val < q <;> by_cases h2 : m₂.val < q
    · simp only [h1, h2, ite_true]; dsimp [τ_rot]; simp only [h1, h2, dite_true]
      linarith [hc_mono (a := ⟨m₁.val + p, hpq_lt h1⟩) (b := ⟨m₂.val + p, hpq_lt h2⟩)
        (Fin.mk_le_mk.mpr (Nat.add_le_add_right hm₁₂ p))]
    · rcases hpq with ⟨_, _⟩ | ⟨_, _⟩
      · omega
      · simp only [h1, h2, ite_true, ite_false]; dsimp [τ_rot]
        simp only [h1, h2, dite_true, dite_false]
        linarith [hc_mono (a := ⟨m₁.val + p, hpq_lt h1⟩) (b := ⟨2 * K - 1, by omega⟩)
            (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (hpq_lt h1))),
          hc_mono (a := ⟨0, h2K⟩) (b := ⟨m₂.val - q, by omega⟩)
            (Fin.mk_le_mk.mpr (Nat.zero_le _))]
    · omega
    · simp only [h1, h2, ite_false]; dsimp [τ_rot]; simp only [h1, h2, dite_false]
      linarith [hc_mono (a := ⟨m₁.val - q, by omega⟩) (b := ⟨m₂.val - q, by omega⟩)
        (Fin.mk_le_mk.mpr (by omega))]
  have hs_eq : u ∘ Tuple.sort u = s' := by
    have hm : Monotone (u ∘ ⇑(τ_rot.trans σ.symm)) := by rwa [← hs'_perm]
    rw [hs'_perm]; exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm).symm
  have hrot_inv : ∀ i : Fin (2 * K),
      τ_rot ⟨(q + i.val) % (2 * K), Nat.mod_lt _ h2K⟩ = i := fun i ↦ by
    apply Fin.ext; dsimp [τ_rot]; rcases hpq with ⟨rfl, rfl⟩ | ⟨_, _⟩
    · simp [Nat.mod_eq_of_lt i.isLt]
    · by_cases hip : i.val < p
      · have hm : (q + i.val) % (2 * K) = q + i.val := Nat.mod_eq_of_lt (by omega)
        simp only [hm, show ¬ q + i.val < q by omega, dite_false]; omega
      · have hm : (q + i.val) % (2 * K) = i.val - p := by
          rw [show q + i.val = (i.val - p) + 1 * (2 * K) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hm, show i.val - p < q by omega, dite_true]; omega
  have hgap_alt : ∀ (f : Fin (2 * K) → ℝ) (k : Fin (2 * K)),
      gapD M f k = f ⟨(k.val + 1) % (2 * K), Nat.mod_lt _ h2K⟩ - f k +
        (if k.val + 1 < 2 * K then 0 else M) := fun f k ↦ by
    by_cases hk : k.val + 1 < 2 * K
    · rw [gapD_of_lt hk, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      rw [show (⟨(k.val + 1) % (2 * K), Nat.mod_lt _ h2K⟩ : Fin (2 * K)) = ⟨k.val + 1, hk⟩ from
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hk)]; ring
    · rw [gapD_of_not_lt h2K hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      rw [show (⟨(k.val + 1) % (2 * K), Nat.mod_lt _ h2K⟩ : Fin (2 * K)) = ⟨0, h2K⟩ from
        Fin.ext (by dsimp; rw [show k.val + 1 = 2 * K by omega, Nat.mod_self])]
  have hgap : ∀ i : Fin (2 * K),
      gapD M (u ∘ Tuple.sort u) ⟨(q + i.val) % (2 * K), Nat.mod_lt _ h2K⟩ = gapD M c i := by
    intro i; rw [hs_eq]
    let j : Fin (2 * K) := ⟨(q + i.val) % (2 * K), Nat.mod_lt _ h2K⟩
    let j' : Fin (2 * K) := ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ h2K⟩
    let i' : Fin (2 * K) := ⟨(i.val + 1) % (2 * K), Nat.mod_lt _ h2K⟩
    have hj'_eq : j' = ⟨(q + i'.val) % (2 * K), Nat.mod_lt _ h2K⟩ := Fin.ext (by
      dsimp [j', j, i']; rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_mod])
    have hτj : c (τ_rot j) = c i := congrArg c (hrot_inv i)
    have hτj' : c (τ_rot j') = c i' := by rw [hj'_eq, hrot_inv]
    have hm_eq : -(if j'.val < q then M else 0) + (if j.val < q then M else 0) +
        (if j.val + 1 < 2 * K then 0 else M) = if i.val + 1 < 2 * K then 0 else M := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨hq_pos, hpq_sum⟩
      · simp [j, j', Nat.mod_eq_of_lt i.isLt]
      · have hjv : j.val = if i.val < p then q + i.val else i.val - p := by
          dsimp [j]; split_ifs with hi
          · exact Nat.mod_eq_of_lt (by omega)
          · rw [show q + i.val = (i.val - p) + 1 * (2 * K) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hj'v : j'.val = if i.val + 1 < p then q + i.val + 1 else i.val + 1 - p := by
          dsimp [j', j]; rw [Nat.mod_add_mod]; split_ifs with hi
          · exact Nat.mod_eq_of_lt (by omega)
          · rw [show q + i.val + 1 = (i.val + 1 - p) + 1 * (2 * K) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hjv, hj'v]
        by_cases h1 : i.val + 1 < p
        · simp [h1, show i.val < p by omega, show ¬ q + i.val + 1 < q by omega,
            show ¬ q + i.val < q by omega, show q + i.val + 1 < 2 * K by omega,
            show i.val + 1 < 2 * K by omega]
        · by_cases h2 : i.val + 1 = p
          · simp [show i.val < p by omega, h2, hq_pos, show ¬ q + i.val < q by omega,
              show ¬ q + i.val + 1 < 2 * K by omega, hp]
          · simp [h1, show ¬ i.val < p by omega, show i.val - p < q by omega,
              show i.val - p + 1 < 2 * K by omega,
              show i.val + 1 - p < q ↔ i.val + 1 < 2 * K by omega]
            split_ifs <;> ring
    rw [hgap_alt s' j, hgap_alt c i, hs'_mod j', hs'_mod j, hτj', hτj]
    change (c i' - (L : ℝ) * M - if j'.val < q then M else 0) -
        (c i - (L : ℝ) * M - if j.val < q then M else 0) +
        (if j.val + 1 < 2 * K then 0 else M) = c i' - c i + if i.val + 1 < 2 * K then 0 else M
    linarith [hm_eq]
  refine ⟨p, q, hp, hq, hpq, fun m ↦ by rw [hs_eq], hgap, fun k ↦ ?_⟩
  rw [pairedGap_def, pairedGap_def]
  let a := (q + k.val) % (2 * K); have ha_lt : a < 2 * K := Nat.mod_lt _ h2K
  have ha1 := hgap ⟨k.val, by omega⟩; have ha2 := hgap ⟨k.val + K, by omega⟩
  have hmod_a : (q + k.val) % K = a % K := (Nat.mod_mod_of_dvd (q + k.val) ⟨2, by ring⟩).symm
  have hmod2 : (q + (k.val + K)) % (2 * K) = (a + K) % (2 * K) := by
    rw [show q + (k.val + K) = q + k.val + K by omega, Nat.add_mod]; simp [a]
  by_cases haK : a < K
  · have h1 : (⟨(⟨(q + k.val) % K, Nat.mod_lt _ hK⟩ : Fin K).val, by omega⟩ : Fin (2 * K)) =
        ⟨a, ha_lt⟩ := Fin.ext (by dsimp; rw [hmod_a, Nat.mod_eq_of_lt haK])
    have h2 : (⟨(⟨(q + k.val) % K, Nat.mod_lt _ hK⟩ : Fin K).val + K, by omega⟩ :
        Fin (2 * K)) = ⟨(q + (k.val + K)) % (2 * K), Nat.mod_lt _ h2K⟩ :=
      Fin.ext (by dsimp; rw [hmod_a, Nat.mod_eq_of_lt haK, hmod2, Nat.mod_eq_of_lt (by omega)])
    rw [h1, h2, ha1, ha2]
  · have ha_sub : a % K = a - K := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 : (⟨(⟨(q + k.val) % K, Nat.mod_lt _ hK⟩ : Fin K).val, by omega⟩ : Fin (2 * K)) =
        ⟨(q + (k.val + K)) % (2 * K), Nat.mod_lt _ h2K⟩ :=
      Fin.ext (by
        dsimp; rw [hmod_a, ha_sub, hmod2, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega)
    have h2 : (⟨(⟨(q + k.val) % K, Nat.mod_lt _ hK⟩ : Fin K).val + K, by omega⟩ :
        Fin (2 * K)) = ⟨a, ha_lt⟩ := Fin.ext (by dsimp; rw [hmod_a, ha_sub]; omega)
    rw [h1, h2, ha1, ha2, add_comm]

/-! ### Sorted Remainders and Cluster Monotonicity -/

/-- Sorted common remainders lie in $[0, \infty)$. -/
lemma sortedCommonRem_nonneg {K : ℕ} {M : ℝ} (hM : 0 < M)
    (rTilde : Fin 2 → Fin K → ℝ) (i : Fin (2 * K)) : 0 ≤ sortedCommonRem M rTilde i := by
  rw [sortedCommonRem_def]; dsimp only [Function.comp_apply]; rw [flatCommonRem_def]
  split_ifs <;> exact realMod_nonneg hM

/-- Sorted common remainders are strictly less than $M$. -/
lemma sortedCommonRem_lt {K : ℕ} {M : ℝ} (hM : 0 < M)
    (rTilde : Fin 2 → Fin K → ℝ) (i : Fin (2 * K)) : sortedCommonRem M rTilde i < M := by
  rw [sortedCommonRem_def]; dsimp only [Function.comp_apply]; rw [flatCommonRem_def]
  split_ifs <;> exact realMod_lt hM

/-- Monotonicity of the first cluster $\Omega_1$. -/
lemma cluster1_monotone {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Monotone (cluster1 hK M rTilde) := fun _ _ hle ↦ by
  rw [cluster1_def, cluster1_def]
  exact sortedCommonRem_monotone M rTilde (Fin.mk_le_mk.mpr (Nat.add_le_add_left hle _))

/-- Monotonicity of the second cluster $\Omega_2$ for both $k_0 = K$ and $k_0 < K$. -/
lemma cluster2_monotone {K : ℕ} (hK : 0 < K) {M : ℝ} (hM : 0 < M)
    (rTilde : Fin 2 → Fin K → ℝ) : Monotone (cluster2 hK M rTilde) := by
  intro j₁ j₂ hle; rw [cluster2_def]; dsimp only
  by_cases hk : (splitIndex hK M rTilde).val + 1 = K
  · simp only [hk, dite_true]; exact sortedCommonRem_monotone M rTilde hle
  · simp only [hk, dite_false]
    by_cases h1 : j₁.val < K - ((splitIndex hK M rTilde).val + 1) <;>
      by_cases h2 : j₂.val < K - ((splitIndex hK M rTilde).val + 1)
    · simp only [h1, h2, dite_true]
      exact sub_le_sub_right (sortedCommonRem_monotone M rTilde (Fin.mk_le_mk.mpr (by omega))) M
    · simp only [h1, h2, dite_true, dite_false]
      have hlt := sortedCommonRem_lt hM rTilde
        ⟨(splitIndex hK M rTilde).val + 1 + K + j₁.val, by omega⟩
      have h0 := sortedCommonRem_nonneg hM rTilde
        ⟨j₂.val - (K - ((splitIndex hK M rTilde).val + 1)), by omega⟩
      linarith
    · exfalso; have : j₁.val ≤ j₂.val := hle; omega
    · simp only [h1, h2, dite_false]
      exact sortedCommonRem_monotone M rTilde (Fin.mk_le_mk.mpr (by omega))

/-! ### Averaging, Permutations, and Cluster Splitting -/

/-- Average of values bounded above by $b$ is at most $b$. -/
lemma avg_le_of_le {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {b : ℝ}
    (hf : ∀ j : Fin K, f j ≤ b) : (∑ j : Fin K, f j) / (K : ℝ) ≤ b := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hK)]
  calc ∑ j : Fin K, f j ≤ ∑ _j : Fin K, b := Finset.sum_le_sum fun j _ ↦ hf j
    _ = b * (K : ℝ) := by simp [mul_comm]

/-- Average of values bounded below by $a$ is at least $a$. -/
lemma le_avg_of_le {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {a : ℝ}
    (hf : ∀ j : Fin K, a ≤ f j) : a ≤ (∑ j : Fin K, f j) / (K : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hK)]
  calc a * (K : ℝ) = ∑ _j : Fin K, a := by simp [mul_comm]
    _ ≤ ∑ j : Fin K, f j := Finset.sum_le_sum fun j _ ↦ hf j

/-- Average of a permuted shifted sequence $r + \Delta(\rho j) - s M$. -/
lemma avg_perm_shift {K : ℕ} (hK : 0 < K) (M r : ℝ) (s : ℤ) (Δ : Fin K → ℝ)
    (ρ : Equiv.Perm (Fin K)) (f : Fin K → ℝ)
    (hf : ∀ j : Fin K, f j = r + Δ (ρ j) - (s : ℝ) * M) :
    (∑ j : Fin K, f j) / (K : ℝ) = r - (s : ℝ) * M + (∑ k : Fin K, Δ k) / (K : ℝ) := by
  have hsum : ∑ j : Fin K, f j = (K : ℝ) * (r - (s : ℝ) * M) + ∑ k : Fin K, Δ k := by
    calc ∑ j : Fin K, f j = ∑ j : Fin K, ((r - (s : ℝ) * M) + Δ (ρ j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hf j]; ring
      _ = (∑ _j : Fin K, (r - (s : ℝ) * M)) + ∑ j : Fin K, Δ (ρ j) := Finset.sum_add_distrib
      _ = (K : ℝ) * (r - (s : ℝ) * M) + ∑ k : Fin K, Δ k := by
          congr 1
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · exact Fintype.sum_equiv ρ _ _ fun _ ↦ rfl
  rw [hsum, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hK.ne')]

/-- Nonvanishing circular distance between perturbed remainders when $|d_M(r_0, r_1)| \ge M / 4$
and perturbations satisfy $|\Delta r| \le \tau < M / 8$. -/
lemma circDist_ne_zero_of_M4 {M r0 r1 d0 d1 τ : ℝ} (hM : 0 < M)
    (hd0 : |d0| ≤ τ) (hd1 : |d1| ≤ τ) (hτ : τ < M / 8)
    (hM4 : M / 4 ≤ |circDist M r0 r1|) : circDist M (r0 + d0) (r1 + d1) ≠ 0 := by
  intro h0; rw [circDist_eq_zero_iff hM] at h0; rcases h0 with ⟨z, hz⟩
  have hbound : |r0 - r1 - (z : ℝ) * M| ≤ 2 * τ := by
    rw [show r0 - r1 - (z : ℝ) * M = d1 - d0 by linarith, abs_le]
    constructor <;> linarith [(abs_le.mp hd0).1, (abs_le.mp hd0).2,
      (abs_le.mp hd1).1, (abs_le.mp hd1).2]
  by_cases hz_eq : round ((r0 - r1) / M) = z
  · rw [circDist_def, hz_eq] at hM4; linarith
  · have hmul := mul_abs_sub_ge_of_ne hM hz_eq
    rw [show ((round ((r0 - r1) / M) : ℝ) - (z : ℝ)) * M =
        (r0 - r1 - (z : ℝ) * M) - circDist M r0 r1 by rw [circDist_def]; ring] at hmul
    linarith [abs_sub (r0 - r1 - (z : ℝ) * M) (circDist M r0 r1),
      abs_circDist_le_half (x := r0) (y := r1) hM]

/-- Circular distance between `cluster1` and `shiftedCluster1` vanishes at every index. -/
lemma circDist_cluster1_shiftedCluster1 {K : ℕ} (hK : 0 < K) {M : ℝ} (hM : 0 < M)
    (rTilde : Fin 2 → Fin K → ℝ) (j : Fin K) :
    circDist M (cluster1 hK M rTilde j) (shiftedCluster1 hK M rTilde j) = 0 := by
  rw [shiftedCluster1_def]; dsimp only; split_ifs
  · rw [circDist_eq_zero_iff hM]; exact ⟨0, by simp⟩
  · rw [circDist_eq_zero_iff hM]; exact ⟨1, by ring⟩

/-- Disjoint block permutation on `Fin (2 * K)` acting by `ρ₀` and `ρ₁` on the two halves. -/
def joinPerm {K : ℕ} (ρ₀ ρ₁ : Equiv.Perm (Fin K)) : Equiv.Perm (Fin (2 * K)) where
  toFun i := if h : i.val < K then ⟨(ρ₀ ⟨i.val, h⟩).val, by omega⟩
    else ⟨K + (ρ₁ ⟨i.val - K, by omega⟩).val, by omega⟩
  invFun j := if h : j.val < K then ⟨(ρ₀.symm ⟨j.val, h⟩).val, by omega⟩
    else ⟨K + (ρ₁.symm ⟨j.val - K, by omega⟩).val, by omega⟩
  left_inv i := Fin.ext (by
    by_cases h : i.val < K
    · simp only [h, dite_true, Fin.isLt, Fin.eta, Equiv.symm_apply_apply]
    · have hk : ¬ K + (ρ₁ ⟨i.val - K, by omega⟩).val < K := by omega
      simp only [h, dite_false, hk, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      omega)
  right_inv j := Fin.ext (by
    by_cases h : j.val < K
    · simp only [h, dite_true, Fin.isLt, Fin.eta, Equiv.apply_symm_apply]
    · have hk : ¬ K + (ρ₁.symm ⟨j.val - K, by omega⟩).val < K := by omega
      simp only [h, dite_false, hk]
      have heq : (⟨K + (ρ₁.symm ⟨j.val - K, by omega⟩).val - K, by omega⟩ : Fin K) =
          ρ₁.symm ⟨j.val - K, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, Equiv.apply_symm_apply]; dsimp; omega)

/-- Application of `joinPerm` on the lower half `i.val < K`. -/
lemma joinPerm_lt {K : ℕ} (ρ₀ ρ₁ : Equiv.Perm (Fin K)) {i : Fin (2 * K)} (h : i.val < K) :
    joinPerm ρ₀ ρ₁ i = ⟨(ρ₀ ⟨i.val, h⟩).val, by omega⟩ := by
  change (if h' : i.val < K then _ else _) = _; simp only [h, dite_true]

/-- Application of `joinPerm` on the upper half `¬ i.val < K`. -/
lemma joinPerm_not_lt {K : ℕ} (ρ₀ ρ₁ : Equiv.Perm (Fin K)) {i : Fin (2 * K)}
    (h : ¬ i.val < K) :
    joinPerm ρ₀ ρ₁ i = ⟨K + (ρ₁ ⟨i.val - K, by omega⟩).val, by omega⟩ := by
  change (if h' : i.val < K then _ else _) = _; simp only [h, dite_false]

/-- Involution swapping the lower and upper $K$-element halves of `Fin (2 * K)`. -/
def swapHalves (K : ℕ) : Equiv.Perm (Fin (2 * K)) where
  toFun i := if h : i.val < K then ⟨K + i.val, by omega⟩ else ⟨i.val - K, by omega⟩
  invFun j := if h : j.val < K then ⟨K + j.val, by omega⟩ else ⟨j.val - K, by omega⟩
  left_inv i := Fin.ext (by
    by_cases h : i.val < K <;> simp [h, show ¬ K + i.val < K by omega,
      show i.val - K < K by omega]; omega)
  right_inv j := Fin.ext (by
    by_cases h : j.val < K <;> simp [h, show ¬ K + j.val < K by omega,
      show j.val - K < K by omega]; omega)

/-- Application of `swapHalves` on the lower half `i.val < K`. -/
lemma swapHalves_lt {K : ℕ} {i : Fin (2 * K)} (h : i.val < K) :
    swapHalves K i = ⟨K + i.val, by omega⟩ := by
  change (if h' : i.val < K then _ else _) = _; simp only [h, dite_true]

/-- Application of `swapHalves` on the upper half `¬ i.val < K`. -/
lemma swapHalves_not_lt {K : ℕ} {i : Fin (2 * K)} (h : ¬ i.val < K) :
    swapHalves K i = ⟨i.val - K, by omega⟩ := by
  change (if h' : i.val < K then _ else _) = _; simp only [h, dite_false]

/-- Identification of `splitIndex`, `cluster1`, and `cluster2` from a paired gap exceeding $M / 2$
on a monotone sequence `c` of diameter strictly less than $M$. -/
lemma clusters_of_pairedGap_gt_half {K : ℕ} (hK : 0 < K) {M : ℝ} (hM : 0 < M)
    (rTilde : Fin 2 → Fin K → ℝ) (c : Fin (2 * K) → ℝ) (σ : Equiv.Perm (Fin (2 * K)))
    (hc_mono : Monotone c) (hc_diam : c ⟨2 * K - 1, by omega⟩ - c ⟨0, by omega⟩ < M)
    (hu_eq : ∀ i, flatCommonRem M rTilde i = realMod (c (σ i)) M)
    (hgap : M / 2 < pairedGap M c ⟨K - 1, by omega⟩) :
    let s := sortedCommonRem M rTilde
    let L : ℤ := ⌊c ⟨0, by omega⟩ / M⌋
    (∃! k : Fin K, M / 2 < pairedGap M s k) ∧
      M / 2 < pairedGap M s (splitIndex hK M rTilde) ∧
      (((∀ j : Fin K, cluster1 hK M rTilde j = c ⟨K + j.val, by omega⟩ - (L : ℝ) * M) ∧
          (∀ j : Fin K, cluster2 hK M rTilde j = c ⟨j.val, by omega⟩ - (L : ℝ) * M) ∧
          c ⟨2 * K - 1, by omega⟩ < ((L + 1 : ℤ) : ℝ) * M) ∨
        ((∀ j : Fin K, cluster1 hK M rTilde j = c ⟨j.val, by omega⟩ - (L : ℝ) * M) ∧
          (∀ j : Fin K, cluster2 hK M rTilde j =
            c ⟨K + j.val, by omega⟩ - ((L + 1 : ℤ) : ℝ) * M) ∧
          ((L + 1 : ℤ) : ℝ) * M ≤ c ⟨2 * K - 1, by omega⟩) ∨
        ((∀ j : Fin K, cluster1 hK M rTilde j =
            c ⟨K + j.val, by omega⟩ - ((L + 1 : ℤ) : ℝ) * M) ∧
          (∀ j : Fin K, cluster2 hK M rTilde j =
            c ⟨j.val, by omega⟩ - ((L + 1 : ℤ) : ℝ) * M) ∧
          ((L + 1 : ℤ) : ℝ) * M ≤ c ⟨K - 1, by omega⟩)) := by
  have h2K : 0 < 2 * K := by omega
  rcases cyclic_sort_of_monotone hK hM (flatCommonRem M rTilde) c σ hc_mono hc_diam hu_eq with
    ⟨p, q, hp, hq, hpq, hs_eq, _, hpg_eq⟩
  let s := sortedCommonRem M rTilde
  let L : ℤ := ⌊c ⟨0, by omega⟩ / M⌋
  have hs_lt : ∀ (m : Fin (2 * K)) (hm : m.val < q),
      s m = c ⟨m.val + p, by rcases hpq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩ -
        ((L + 1 : ℤ) : ℝ) * M := fun m hm ↦ by simpa [s, sortedCommonRem_def, L, hm] using hs_eq m
  have hs_ge : ∀ (m : Fin (2 * K)) (hm : ¬ m.val < q),
      s m = c ⟨m.val - q, by omega⟩ - (L : ℝ) * M := fun m hm ↦ by
    simpa [s, sortedCommonRem_def, L, hm] using hs_eq m
  let k_s : Fin K := ⟨(q + (K - 1)) % K, Nat.mod_lt _ hK⟩
  have hks_gt : M / 2 < pairedGap M s k_s := by
    have h1 := hpg_eq ⟨K - 1, by omega⟩; dsimp only at h1
    change pairedGap M s k_s = pairedGap M c ⟨K - 1, by omega⟩ at h1; linarith
  have hs_nonneg : ∀ k : Fin K, 0 ≤ pairedGap M s k := fun k ↦
    pairedGap_nonneg hM (sortedCommonRem_monotone M rTilde)
      (sortedCommonRem_nonneg hM rTilde) (sortedCommonRem_lt hM rTilde) k
  have hex_uniq :=
    existsUnique_pairedGap_gt_of_exists hs_nonneg (sum_pairedGap hK M s) ⟨k_s, hks_gt⟩
  have hsplit_gt : M / 2 < pairedGap M s (splitIndex hK M rTilde) := by
    rw [splitIndex_def]; dsimp only; split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd ⟨k_s, hks_gt⟩ h
  have hsplit_eq : splitIndex hK M rTilde = k_s := by
    rcases hex_uniq with ⟨k₀, _, hk₀_uniq⟩
    exact (hk₀_uniq (splitIndex hK M rTilde) hsplit_gt).trans (hk₀_uniq k_s hks_gt).symm
  refine ⟨hex_uniq, hsplit_gt, ?_⟩
  by_cases hq0 : q = 0
  · left
    have hp0 : p = 0 := by rcases hpq with ⟨_, h⟩ | ⟨_, _⟩ <;> omega
    have hk0 : (splitIndex hK M rTilde).val + 1 = K := by
      rw [hsplit_eq]; simp [k_s, hq0, Nat.mod_eq_of_lt (show K - 1 < K by omega)]; omega
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · rw [cluster1_def]
      change s ⟨(splitIndex hK M rTilde).val + 1 + j.val, by omega⟩ = _
      rw [show (⟨(splitIndex hK M rTilde).val + 1 + j.val, by omega⟩ : Fin (2 * K)) =
          ⟨K + j.val, by omega⟩ from Fin.ext (by dsimp; rw [hk0]), hs_ge _ (by dsimp; omega)]
      exact congrArg (· - (L : ℝ) * M) (congrArg c (Fin.ext (by dsimp; omega)))
    · rw [cluster2_def]; dsimp only; simp only [hk0, dite_true]
      change s ⟨j.val, by omega⟩ = _; rw [hs_ge _ (by dsimp; omega)]
      exact congrArg (· - (L : ℝ) * M) (congrArg c (Fin.ext (by dsimp; omega)))
    · have hlt := sortedCommonRem_lt hM rTilde ⟨2 * K - 1, by omega⟩
      change s ⟨2 * K - 1, by omega⟩ < M at hlt; rw [hs_ge _ (by dsimp; omega)] at hlt
      rw [show c ⟨2 * K - 1 - q, by omega⟩ = c ⟨2 * K - 1, by omega⟩ from
        congrArg c (Fin.ext (by dsimp; omega))] at hlt
      push_cast; linarith
  · have hpq_sum : p + q = 2 * K := by rcases hpq with ⟨_, _⟩ | ⟨_, h⟩ <;> omega
    have hs_ge0 : ((L + 1 : ℤ) : ℝ) * M ≤ c ⟨0 + p, by omega⟩ := by
      have h0 := sortedCommonRem_nonneg hM rTilde ⟨0, h2K⟩
      change 0 ≤ s ⟨0, h2K⟩ at h0; rw [hs_lt ⟨0, h2K⟩ (by dsimp; omega)] at h0; linarith
    have hc2_ne : ∀ (off : ℕ) (hk_ne : (splitIndex hK M rTilde).val + 1 ≠ K)
        (hsum_eq : (splitIndex hK M rTilde).val + 1 + K = off + q)
        (hoff : off ≤ K) (j : Fin K),
        cluster2 hK M rTilde j = c ⟨off + j.val, by omega⟩ - ((L + 1 : ℤ) : ℝ) * M := by
      intro off hk_ne hsum_eq hoff j
      rw [cluster2_def]; dsimp only; simp only [hk_ne, dite_false]
      by_cases hj : j.val < K - ((splitIndex hK M rTilde).val + 1)
      · simp only [hj, dite_true]
        change s ⟨(splitIndex hK M rTilde).val + 1 + K + j.val, by omega⟩ - M = _
        rw [hs_ge _ (by dsimp; omega),
          show c ⟨(splitIndex hK M rTilde).val + 1 + K + j.val - q, by omega⟩ =
            c ⟨off + j.val, by omega⟩ from congrArg c (Fin.ext (by dsimp; omega))]
        push_cast; ring
      · simp only [hj, dite_false]
        change s ⟨j.val - (K - ((splitIndex hK M rTilde).val + 1)), by omega⟩ = _
        rw [hs_lt _ (by dsimp; omega)]
        exact congrArg (· - ((L + 1 : ℤ) : ℝ) * M) (congrArg c (Fin.ext (by dsimp; omega)))
    by_cases hqK : q ≤ K
    · right; left
      have hks_val : k_s.val = q - 1 := by
        change (q + (K - 1)) % K = q - 1
        rw [show q + (K - 1) = (q - 1) + 1 * K by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hk0 : (splitIndex hK M rTilde).val + 1 = q := by rw [hsplit_eq, hks_val]; omega
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [cluster1_def]
        change s ⟨(splitIndex hK M rTilde).val + 1 + j.val, by omega⟩ = _
        rw [show (⟨(splitIndex hK M rTilde).val + 1 + j.val, by omega⟩ : Fin (2 * K)) =
            ⟨q + j.val, by omega⟩ from Fin.ext (by dsimp; rw [hk0]), hs_ge _ (by dsimp; omega)]
        exact congrArg (· - (L : ℝ) * M) (congrArg c (Fin.ext (by dsimp; omega)))
      · by_cases hk_eq : (splitIndex hK M rTilde).val + 1 = K
        · rw [cluster2_def]; dsimp only; simp only [hk_eq, dite_true]
          change s ⟨j.val, by omega⟩ = _; rw [hs_lt _ (by dsimp; omega)]
          exact congrArg (· - ((L + 1 : ℤ) : ℝ) * M) (congrArg c (Fin.ext (by dsimp; omega)))
        · exact hc2_ne K hk_eq (by omega) (le_refl K) j
      · have hc_le : c ⟨0 + p, by omega⟩ ≤ c ⟨2 * K - 1, by omega⟩ :=
          hc_mono (Fin.mk_le_mk.mpr (by omega))
        linarith
    · right; right
      have hks_val : k_s.val = q - K - 1 := by
        change (q + (K - 1)) % K = q - K - 1
        rw [show q + (K - 1) = (q - K - 1) + 2 * K by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hk0 : (splitIndex hK M rTilde).val + 1 = q - K := by rw [hsplit_eq, hks_val]; omega
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [cluster1_def]
        change s ⟨(splitIndex hK M rTilde).val + 1 + j.val, by omega⟩ = _
        rw [show (⟨(splitIndex hK M rTilde).val + 1 + j.val, by omega⟩ : Fin (2 * K)) =
            ⟨q - K + j.val, by omega⟩ from Fin.ext (by dsimp; rw [hk0]),
          hs_lt _ (by dsimp; omega)]
        exact congrArg (· - ((L + 1 : ℤ) : ℝ) * M) (congrArg c (Fin.ext (by dsimp; omega)))
      · simpa [L] using hc2_ne 0 (by omega) (by omega) (Nat.zero_le K) j
      · have hc_le : c ⟨0 + p, by omega⟩ ≤ c ⟨K - 1, by omega⟩ :=
          hc_mono (Fin.mk_le_mk.mpr (by omega))
        linarith

/-- Symmetry of the absolute circular distance $|d_M(a, b)| = |d_M(b, a)|$. -/
lemma abs_circDist_symm {M a b : ℝ} (hM : 0 < M) : |circDist M a b| = |circDist M b a| := by
  have aux : ∀ x y : ℝ, |circDist M x y| ≤ |circDist M y x| := fun x y ↦ by
    let z := -round ((y - x) / M)
    have h1 : |x - y - (z : ℝ) * M| = |circDist M y x| := by
      rw [circDist_def, show x - y - (z : ℝ) * M = -(y - x - (round ((y - x) / M) : ℝ) * M) by
        push_cast [z]; ring, abs_neg]
    by_cases hzeq : round ((x - y) / M) = z
    · rw [circDist_def, hzeq, h1]
    · have hmul := mul_abs_sub_ge_of_ne hM hzeq
      rw [show ((round ((x - y) / M) : ℝ) - (z : ℝ)) * M =
          (x - y - (z : ℝ) * M) - circDist M x y by rw [circDist_def]; ring] at hmul
      linarith [abs_sub (x - y - (z : ℝ) * M) (circDist M x y),
        abs_circDist_le_half (x := x) (y := y) hM]
  exact le_antisymm (aux a b) (aux b a)

/-- Deviation of the average from $r$ is bounded by $\tau$ when $|f j - r| \le \tau$. -/
lemma avg_abs_sub_le {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {r τ : ℝ}
    (hf : ∀ j : Fin K, |f j - r| ≤ τ) : |(∑ j : Fin K, f j) / (K : ℝ) - r| ≤ τ := by
  have h1 : (∑ j : Fin K, f j) / (K : ℝ) ≤ r + τ :=
    avg_le_of_le hK fun j ↦ sub_le_iff_le_add'.mp (abs_le.mp (hf j)).2
  have h2 : r - τ ≤ (∑ j : Fin K, f j) / (K : ℝ) :=
    le_avg_of_le hK fun j ↦ by linarith [(abs_le.mp (hf j)).1]
  rw [abs_le]; constructor <;> linarith

/-- An integer $z$ with $-2 M < z M < 2 M$ ($M > 0$) satisfies $-1 \le z \le 1$. -/
lemma int_bounds_of_mul_lt {z : ℤ} {M : ℝ} (hM : 0 < M)
    (hlo : -2 * M < (z : ℝ) * M) (hhi : (z : ℝ) * M < 2 * M) : -1 ≤ z ∧ z ≤ 1 := by
  have hz1 : -2 < z := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith)
  have hz2 : z < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith)
  exact ⟨by omega, by omega⟩

/-- Shifted-average identity: if $f j = g j - c$ for all $j$, then adding $c$ to the average of
$f$ recovers the average of $g$. -/
lemma avg_sub_const_add {K : ℕ} (hK : 0 < K) (f g : Fin K → ℝ) (c : ℝ)
    (hf : ∀ j : Fin K, f j = g j - c) :
    (∑ j : Fin K, f j) / (K : ℝ) + c = (∑ j : Fin K, g j) / (K : ℝ) := by
  have hsum : (∑ j : Fin K, f j) = ∑ j : Fin K, (g j - c) := Finset.sum_congr rfl fun j _ ↦ hf j
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hK.ne'), sub_add_cancel]

end

end Papers.arxiv_1510_03277
