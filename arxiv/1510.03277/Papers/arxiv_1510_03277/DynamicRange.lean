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
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_1510_03277.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Range and Error-Free Generalized CRT for Two Integers

Formalization of Section 3 of `arXiv:1510.03277v1` (Li, Xia, Wang, Wang, 2015)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1510_03277.min_union_eq_zero`: minimal collision sets satisfy
  $\min(\mathcal{A} \cup \mathcal{B}) = 0$.
- `Papers.arxiv_1510_03277.coprimeDynamicRange_lt_prod`: $d < \prod_{k=0}^{K-1} m_k$.
- `Papers.arxiv_1510_03277.dynamicRange_coprime_eq`: Lemma 1,
  $D_2(\mathcal{M}') = d$ when $K \ge 2$ and $m_{K-2} \ge 3$ (0-indexed).
- `Papers.arxiv_1510_03277.unique_determination_coprime`,
  `Papers.arxiv_1510_03277.unique_determination_coprime_pair`, and
  `Papers.arxiv_1510_03277.reconstructCoprimePair_unique`: uniqueness and reconstruction for
  pairwise coprime moduli below $d$.
- `Papers.arxiv_1510_03277.dynamicRange_scaled_eq`: Theorem 1,
  $D_2(\mathcal{M}) = M d$ when $K \ge 3$ and $m_0 \ge 3$.
- `Papers.arxiv_1510_03277.crtQuotient`, `Papers.arxiv_1510_03277.crtReconstructSingle`,
  `Papers.arxiv_1510_03277.crtReconstructDistinct`,
  `Papers.arxiv_1510_03277.crtReconstructEqual`,
  `Papers.arxiv_1510_03277.unique_determination_scaled_distinct_commonRem`,
  `Papers.arxiv_1510_03277.unique_determination_scaled_eq_commonRem`: Corollary 1.
- `Papers.arxiv_1510_03277.example1_dynamicRange`,
  `Papers.arxiv_1510_03277.example1_reconstruction`,
  `Papers.arxiv_1510_03277.example2_reconstruction`: Examples 1 and 2.

## Source correspondence

- `GCRT_one_cloumn.tex`, Section 3, Lemma 1, Theorem 1,
  Corollary 1, Equations `(7)–(18)`, and Examples 1–2.
-/

namespace Papers.arxiv_1510_03277

public section

/-! ### Elementary Arithmetic and Pairwise Coprime Helpers -/

private lemma card_eq_two_iff_exists_lt {S : Finset ℕ} (hS : S.card = 2) :
    ∃ a b : ℕ, a < b ∧ S = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
  rcases lt_or_gt_of_ne hxy with h | h <;>
    [exact ⟨x, y, h, rfl⟩; exact ⟨y, x, h, Finset.pair_comm x y⟩]

private lemma pair_eq_pair_cases {a₁ a₂ b₁ b₂ : ℕ} (hdiff : a₁ ≠ a₂)
    (heq : ({a₁, a₂} : Finset ℕ) = {b₁, b₂}) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  have hb : b₁ ∈ ({a₁, a₂} : Finset ℕ) ∧ b₂ ∈ ({a₁, a₂} : Finset ℕ) :=
    ⟨heq ▸ by simp, heq ▸ by simp⟩
  have ha : a₁ ∈ ({b₁, b₂} : Finset ℕ) ∧ a₂ ∈ ({b₁, b₂} : Finset ℕ) :=
    ⟨heq.symm ▸ by simp, heq.symm ▸ by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb ha
  rcases hb.1 with rfl | rfl <;> rcases hb.2 with rfl | rfl <;> simp_all

private lemma residuePair_comm (n a b : ℕ) : residuePair n a b = residuePair n b a := by
  simp [residuePair_def, residueSet_def, Finset.pair_comm]

private lemma modEq_sum_of_residuePair_eq {n a₁ a₂ b₁ b₂ : ℕ}
    (h : residuePair n a₁ a₂ = residuePair n b₁ b₂) : a₁ + a₂ ≡ b₁ + b₂ [MOD n] := by
  have ha : a₁ % n ∈ residuePair n b₁ b₂ ∧ a₂ % n ∈ residuePair n b₁ b₂ :=
    ⟨h ▸ by simp, h ▸ by simp⟩
  have hb : b₁ % n ∈ residuePair n a₁ a₂ ∧ b₂ % n ∈ residuePair n a₁ a₂ :=
    ⟨h.symm ▸ by simp, h.symm ▸ by simp⟩
  simp only [mem_residuePair] at ha hb
  rw [Nat.ModEq, Nat.add_mod, Nat.add_mod b₁ b₂, show a₁ % n + a₂ % n = b₁ % n + b₂ % n by
    rcases ha.1 with _ | _ <;> rcases ha.2 with _ | _ <;>
      rcases hb.1 with _ | _ <;> rcases hb.2 with _ | _ <;> omega]

private lemma prod_dvd_of_pairwise_coprime {K : ℕ} {m : Fin K → ℕ}
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    {I : Finset (Fin K)} {z : ℕ} (hdvd : ∀ i ∈ I, m i ∣ z) : (∏ i ∈ I, m i) ∣ z := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (Nat.coprime_prod_right_iff.mpr fun j hj ↦
      hm_cop (ne_of_mem_of_not_mem hj hi).symm).mul_dvd_of_dvd_of_dvd
      (hdvd i (Finset.mem_insert_self i s)) (ih fun j hj ↦ hdvd j (Finset.mem_insert_of_mem hj))

private lemma modEq_prod_of_forall {K : ℕ} {m : Fin K → ℕ}
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    {I : Finset (Fin K)} {a b : ℕ} (hmod : ∀ i ∈ I, a ≡ b [MOD m i]) :
    a ≡ b [MOD ∏ i ∈ I, m i] := by
  induction I using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_prod_right_iff.mpr fun j hj ↦ hm_cop (ne_of_mem_of_not_mem hj hi).symm)]
    exact ⟨hmod i (Finset.mem_insert_self i s),
      ih fun j hj ↦ hmod j (Finset.mem_insert_of_mem hj)⟩

private lemma mul_prod_dvd_of_forall {K M : ℕ} (hM : 0 < M) {m : Fin K → ℕ}
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) {S : Finset (Fin K)}
    (hS : S.Nonempty) {z : ℕ} (hdvd : ∀ i ∈ S, M * m i ∣ z) : (M * ∏ i ∈ S, m i) ∣ z := by
  obtain ⟨i₀, hi₀⟩ := hS
  obtain ⟨q, hq⟩ := dvd_trans (dvd_mul_right M (m i₀)) (hdvd i₀ hi₀)
  rw [hq]
  exact Nat.mul_dvd_mul_left M (prod_dvd_of_pairwise_coprime hm_cop fun i hi ↦
    (Nat.mul_dvd_mul_iff_left hM).mp (hq ▸ hdvd i hi))

private lemma modEq_mul_prod_of_forall {K M : ℕ} (hM : 0 < M) {m : Fin K → ℕ}
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) {I : Finset (Fin K)}
    (hI : I.Nonempty) {a b : ℕ} (hmod : ∀ i ∈ I, a ≡ b [MOD M * m i]) :
    a ≡ b [MOD M * ∏ i ∈ I, m i] := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (fun i hi ↦ (hmod i hi).symm) (le_of_not_ge hab)).symm
  exact (Nat.modEq_iff_dvd' hab).mpr (mul_prod_dvd_of_forall hM hm_cop hI
    fun i hi ↦ (Nat.modEq_iff_dvd' hab).mp (hmod i hi))

private lemma mod_mul_mod_eq (N M m : ℕ) : (N % (M * m)) % M = N % M :=
  Nat.mod_mod_of_dvd N (dvd_mul_right M m)

private lemma mod_mul_eq_mul_div_mod_add (N M m : ℕ) (hM : 0 < M) (hm : 0 < m) :
    N % (M * m) = M * ((N / M) % m) + N % M := by
  have hlt : M * ((N / M) % m) + N % M < M * m := by
    nlinarith [Nat.mod_lt (N / M) hm, Nat.mod_lt N hM]
  conv_lhs =>
    rw [← Nat.div_add_mod N M, ← Nat.div_add_mod (N / M) m, mul_add, ← mul_assoc, add_assoc]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma div_mod_mul_eq (N M m : ℕ) (hM : 0 < M) (hm : 0 < m) :
    (N % (M * m) - N % M) / M = (N / M) % m := by
  rw [mod_mul_eq_mul_div_mod_add N M m hM hm, Nat.add_sub_cancel, Nat.mul_div_right _ hM]

private lemma residueSet_mod_mul {M m a b : ℕ} :
    residueSet M (residuePair (M * m) a b) = residuePair M a b := by
  ext r; simp only [mem_residueSet, mem_residuePair]; constructor
  · rintro ⟨_, hx | hx, rfl⟩ <;> [left; right] <;> simp [hx]
  · rintro (rfl | rfl) <;> [exact ⟨a % (M * m), Or.inl rfl, mod_mul_mod_eq a M m⟩;
      exact ⟨b % (M * m), Or.inr rfl, mod_mul_mod_eq b M m⟩]

/-! ### Minimal Collision Shifting Property -/

/-- Any two distinct $L$-sets attaining the dynamic range $D_L(\mathcal{N})$ satisfy
$\min(\mathcal{A} \cup \mathcal{B}) = 0$. -/
theorem min_union_eq_zero {K L : ℕ} {n : Fin K → ℕ} (hL : 1 ≤ L)
    {A B : Finset ℕ} (hne : A ≠ B) (hAcard : A.card = L) (hBcard : B.card = L)
    (hAsub : A ⊆ Finset.range (dynamicRange K L n + 1))
    (hBsub : B ⊆ Finset.range (dynamicRange K L n + 1))
    (hres : ∀ k : Fin K, residueSet (n k) A = residueSet (n k) B) :
    (A ∪ B).min' (Finset.Nonempty.mono Finset.subset_union_left
      (Finset.card_pos.mp (by omega))) = 0 := by
  set D := dynamicRange K L n
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  set s := (A ∪ B).min' (hAne.mono Finset.subset_union_left)
  have hs_le : ∀ x ∈ A ∪ B, s ≤ x := fun x hx ↦ Finset.min'_le _ _ hx
  have hmax_le : ∀ x ∈ A ∪ B, x ≤ D := fun x hx ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Finset.union_subset hAsub hBsub) hx))
  have hs_lt_D : s < D := by
    obtain ⟨b, hbB, hbnotA⟩ := Finset.not_subset.mp fun h ↦
      hne (Finset.eq_of_subset_of_card_le h (by rw [hAcard, hBcard])).symm
    obtain ⟨a, haA⟩ := hAne
    exact lt_of_lt_of_le (Finset.min'_lt_max' (A ∪ B) (Finset.mem_union_left B haA)
      (Finset.mem_union_right A hbB) fun h ↦ hbnotA (h ▸ haA)) (Finset.max'_le _ _ _ hmax_le)
  by_contra hs_ne
  have hinj : ∀ {X : Finset ℕ}, X ⊆ A ∪ B → Set.InjOn (· - s) X := fun hX x hx y hy hxy ↦ by
    have := hs_le x (hX hx); have := hs_le y (hX hy); dsimp only at hxy; omega
  have hA'neB' : A.image (· - s) ≠ B.image (· - s) := fun heq ↦ hne (by
    have hfix : ∀ {X : Finset ℕ}, X ⊆ A ∪ B → (X.image (· - s)).image (· + s) = X :=
      fun hX ↦ by rw [Finset.image_image]; exact (Finset.image_congr fun x hx ↦
        Nat.sub_add_cancel (hs_le x (hX hx))).trans Finset.image_id
    simpa [hfix Finset.subset_union_left, hfix Finset.subset_union_right] using
      congrArg (Finset.image (· + s)) heq)
  have hsub_shift : ∀ {X : Finset ℕ}, X ⊆ A ∪ B →
      X.image (· - s) ⊆ Finset.range (D - s + 1) := fun hX y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := hmax_le x (hX hx); exact Finset.mem_range.mpr (by omega)
  have hres_sub : ∀ {X Y : Finset ℕ}, X ⊆ A ∪ B → Y ⊆ A ∪ B →
      (∀ k, residueSet (n k) X = residueSet (n k) Y) →
      ∀ k, residueSet (n k) (X.image (· - s)) ⊆ residueSet (n k) (Y.image (· - s)) :=
    fun hX hY hXY k r hr ↦ by
      obtain ⟨_, hx', rfl⟩ := mem_residueSet.mp hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨y, hy, hyx⟩ := mem_residueSet.mp (hXY k ▸ mem_residueSet.mpr ⟨x, hx, rfl⟩)
      exact mem_residueSet.mpr ⟨y - s, Finset.mem_image_of_mem _ hy,
        Nat.ModEq.add_right_cancel' s (by
          rwa [Nat.sub_add_cancel (hs_le y (hY hy)), Nat.sub_add_cancel (hs_le x (hX hx))])⟩
  have hD_le : D ≤ D - s := dynamicRange_le ⟨by omega, A.image (· - s), B.image (· - s),
    hA'neB', by rw [Finset.card_image_of_injOn (hinj Finset.subset_union_left), hAcard],
    by rw [Finset.card_image_of_injOn (hinj Finset.subset_union_right), hBcard],
    hsub_shift Finset.subset_union_left, hsub_shift Finset.subset_union_right, fun k ↦
      Finset.Subset.antisymm (hres_sub Finset.subset_union_left Finset.subset_union_right hres k)
        (hres_sub Finset.subset_union_right Finset.subset_union_left (fun k ↦ (hres k).symm) k)⟩
  omega

/-! ### Pairwise Coprime Dynamic Range -/

/-- The coprime dynamic range $d$ is at least $2$ whenever all moduli are positive. -/
theorem coprimeDynamicRange_ge_two {K : ℕ} {m : Fin K → ℕ} (hm_pos : ∀ k, 0 < m k) :
    2 ≤ coprimeDynamicRange K m := by
  obtain ⟨I, hI⟩ := exists_eq_coprimeDynamicRange K m; rw [hI]
  have := Finset.prod_pos (s := I) fun i _ ↦ hm_pos i
  have := Finset.prod_pos (s := Iᶜ) fun i _ ↦ hm_pos i
  omega

/-- Strict upper bound $d < \prod_{k=0}^{K-1} m_k$ for $K \ge 2$ and strictly increasing moduli
greater than $1$. -/
theorem coprimeDynamicRange_lt_prod {K : ℕ} (hK : 2 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k) :
    coprimeDynamicRange K m < ∏ k : Fin K, m k := by
  let i₀ : Fin K := ⟨0, by omega⟩; let i₁ : Fin K := ⟨K - 1, by omega⟩
  have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
  have hm₀ : 2 ≤ m i₀ := hm_gt i₀
  have hm₁ : 3 ≤ m i₁ := by have := hm_mono hi₀₁; omega
  have hle : coprimeDynamicRange K m ≤ m i₀ + ∏ j ∈ ({i₀}ᶜ : Finset (Fin K)), m j := by
    simpa [Finset.prod_singleton] using coprimeDynamicRange_le K m {i₀}
  have hprod_ge : m i₁ ≤ ∏ j ∈ ({i₀}ᶜ : Finset (Fin K)), m j :=
    Finset.single_le_prod (fun j _ ↦ Nat.one_le_of_lt (hm_gt j))
      (by simp [Finset.mem_compl, Finset.mem_singleton, ne_of_gt hi₀₁])
  have hsplit : m i₀ * (∏ j ∈ ({i₀}ᶜ : Finset (Fin K)), m j) = ∏ k : Fin K, m k := by
    simpa [Finset.prod_singleton] using Finset.prod_mul_prod_compl ({i₀} : Finset (Fin K)) m
  nlinarith

private lemma hasCollision_scaled_coprime {K M : ℕ} (hK : 2 ≤ K) (hM : 0 < M) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k)
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) :
    HasCollisionBelow K 2 (fun k ↦ M * m k) (M * coprimeDynamicRange K m) := by
  set d := coprimeDynamicRange K m; set Γ := ∏ k : Fin K, m k
  have hd_pos : 0 < d := lt_of_lt_of_le (by omega)
    (coprimeDynamicRange_ge_two fun k ↦ lt_trans Nat.zero_lt_one (hm_gt k))
  have hd_lt : d < Γ := coprimeDynamicRange_lt_prod hK hm_mono hm_gt
  obtain ⟨I, hI⟩ := exists_eq_coprimeDynamicRange K m
  set d₁ := ∏ i ∈ I, m i; set d₂ := ∏ i ∈ Iᶜ, m i
  have hgt_one : ∀ {S : Finset (Fin K)},
      (∏ i ∈ S, m i) + (∏ i ∈ Sᶜ, m i) = d → 1 < ∏ i ∈ S, m i := fun {S} hS ↦ by
    obtain ⟨i, hi⟩ : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have : 1 + Γ = d := (by simpa [h, Γ] using hS); omega
    exact lt_of_lt_of_le (hm_gt i)
      (Finset.single_le_prod (fun j _ ↦ Nat.one_le_of_lt (hm_gt j)) hi)
  have hd₁_gt := hgt_one hI.symm
  have hd₂_gt := hgt_one (by rw [compl_compl, add_comm]; exact hI.symm)
  have hcop₁₂ : Nat.Coprime d₁ d₂ := Nat.coprime_prod_left_iff.mpr fun i hi ↦
    Nat.coprime_prod_right_iff.mpr fun j hj ↦
      hm_cop (fun heq ↦ (Finset.mem_compl.mp hj) (heq ▸ hi))
  have hd₁_ne_d₂ : d₁ ≠ d₂ := fun heq ↦ by rw [heq, Nat.coprime_self] at hcop₁₂; omega
  have hMd_pos : 0 < M * d := Nat.mul_pos hM hd_pos
  have hsub_rng : ∀ {u v : ℕ}, u ≤ M * d → v ≤ M * d →
      ({u, v} : Finset ℕ) ⊆ Finset.range (M * d + 1) := fun hu hv x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  refine ⟨hMd_pos, {0, M * d}, {M * d₁, M * d₂}, ?_, Finset.card_pair hMd_pos.ne,
    Finset.card_pair fun h ↦ hd₁_ne_d₂ ((Nat.mul_right_inj hM.ne').mp h),
    hsub_rng (by omega) (by omega), hsub_rng (by nlinarith) (by nlinarith), fun k ↦ ?_⟩
  · intro heq
    have h0 : (0 : ℕ) ∈ ({M * d₁, M * d₂} : Finset ℕ) := heq ▸ by simp
    have := Nat.mul_pos hM (by omega : 0 < d₁); have := Nat.mul_pos hM (by omega : 0 < d₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0; omega
  · have hMd : M * d = M * d₁ + M * d₂ := by dsimp only [d]; rw [hI, mul_add]
    by_cases hkI : k ∈ I
    · have h1 : (M * d₁) % (M * m k) = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_left M (Finset.dvd_prod_of_mem m hkI))
      have h2 : (M * d) % (M * m k) = (M * d₂) % (M * m k) := by
        rw [hMd, Nat.add_mod, h1, zero_add, Nat.mod_mod]
      simp only [residueSet_def, Finset.image_insert, Finset.image_singleton, Nat.zero_mod]
      rw [h1, h2]
    · have h2 : (M * d₂) % (M * m k) = 0 := Nat.mod_eq_zero_of_dvd
        (Nat.mul_dvd_mul_left M (Finset.dvd_prod_of_mem m (Finset.mem_compl.mpr hkI)))
      have h1 : (M * d) % (M * m k) = (M * d₁) % (M * m k) := by
        rw [hMd, Nat.add_mod, h2, add_zero, Nat.mod_mod]
      simp only [residueSet_def, Finset.image_insert, Finset.image_singleton, Nat.zero_mod]
      rw [h1, h2, Finset.pair_comm]

private lemma scaled_case1_lower {K M D x₂ y₁ y₂ : ℕ} (hK : 1 ≤ K) (hM : 0 < M)
    {m : Fin K → ℕ} (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (hD_lt : D < M * ∏ k : Fin K, m k) (hx₂_pos : 0 < x₂) (hx₂_le : x₂ ≤ D)
    (hy₁₂ : y₁ < y₂) (hy₂_le : y₂ ≤ D) (hne : ({0, x₂} : Finset ℕ) ≠ {y₁, y₂})
    (hres : ∀ k : Fin K, residuePair (M * m k) 0 x₂ = residuePair (M * m k) y₁ y₂)
    (hsum : y₁ + y₂ ≤ M * ∏ k : Fin K, m k) : M * coprimeDynamicRange K m ≤ D := by
  set Γ := ∏ k : Fin K, m k
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hy₁_pos : 0 < y₁ := by
    by_contra hy₁0
    obtain rfl : y₁ = 0 := by omega
    have hmodMΓ : x₂ ≡ y₂ [MOD M * Γ] := modEq_mul_prod_of_forall hM hm_cop huniv_ne fun k _ ↦ by
      have h1 : x₂ % (M * m k) ∈ residuePair (M * m k) 0 y₂ := hres k ▸ by simp
      have h2 : y₂ % (M * m k) ∈ residuePair (M * m k) 0 x₂ := (hres k).symm ▸ by simp
      simp only [mem_residuePair, Nat.zero_mod] at h1 h2; rw [Nat.ModEq]; omega
    exact hne (by rw [hmodMΓ.eq_of_lt_of_lt (by omega) (by omega)])
  let Ix : Finset (Fin K) := Finset.univ.filter fun k ↦ M * m k ∣ y₁
  let Jy : Finset (Fin K) := Finset.univ.filter fun k ↦ M * m k ∣ y₂
  have hIc_sub_J : Ixᶜ ⊆ Jy := fun k hk ↦ by
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Ix, Jy] at hk ⊢
    have h0 : 0 ∈ residuePair (M * m k) y₁ y₂ := hres k ▸ by simp [mem_residuePair]
    simp only [mem_residuePair] at h0
    rcases h0 with h1 | h2
    · exact False.elim (hk (Nat.dvd_of_mod_eq_zero h1.symm))
    · exact Nat.dvd_of_mod_eq_zero h2.symm
  have hnot_dvd : ∀ {y : ℕ}, y ≤ D → 0 < y → (∀ k, M * m k ∣ y) → False := fun hy hp hd ↦ by
    have hdiv := mul_prod_dvd_of_forall hM hm_cop huniv_ne fun k _ ↦ hd k
    have : M * Γ ≤ _ := (by simpa [Γ] using Nat.le_of_dvd hp hdiv); omega
  have hIx_ne : Ix.Nonempty := by
    by_contra h; exact hnot_dvd hy₂_le (by omega) fun k ↦
      (Finset.mem_filter.mp (hIc_sub_J (by simp [Finset.not_nonempty_iff_eq_empty.mp h]))).2
  have hJy_ne : Jy.Nonempty := by
    by_contra h
    have hIc : Ixᶜ = ∅ :=
      Finset.subset_empty.mp ((Finset.not_nonempty_iff_eq_empty.mp h) ▸ hIc_sub_J)
    exact hnot_dvd (by omega) hy₁_pos fun k ↦
      (Finset.mem_filter.mp (by rw [← compl_compl Ix, hIc]; simp : k ∈ Ix)).2
  have hle₁ : M * ∏ i ∈ Ix, m i ≤ y₁ := Nat.le_of_dvd hy₁_pos
    (mul_prod_dvd_of_forall hM hm_cop hIx_ne fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hle₂ : M * ∏ i ∈ Ixᶜ, m i ≤ y₂ := Nat.le_of_dvd (by omega)
    (dvd_trans (Nat.mul_dvd_mul_left M (Finset.prod_dvd_prod_of_subset _ _ m hIc_sub_J))
      (mul_prod_dvd_of_forall hM hm_cop hJy_ne fun j hj ↦ (Finset.mem_filter.mp hj).2))
  have hMd_le_sum : M * coprimeDynamicRange K m ≤ y₁ + y₂ := by
    have := Nat.mul_le_mul_left M (coprimeDynamicRange_le K m Ix); rw [mul_add] at this; omega
  have hsum_modMΓ : x₂ ≡ y₁ + y₂ [MOD M * Γ] := modEq_mul_prod_of_forall hM hm_cop huniv_ne
    fun k _ ↦ by simpa using modEq_sum_of_residuePair_eq (hres k)
  have hsum_le_x₂ : y₁ + y₂ ≤ x₂ := by
    by_contra hlt
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).mp hsum_modMΓ); omega
  omega

private lemma collision_reduce_zero_left {K D : ℕ} {n : Fin K → ℕ}
    (hD : HasCollisionBelow K 2 n D) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ x₂ y₁ y₂ : ℕ, 0 < x₂ → x₂ ≤ D → y₁ < y₂ → y₂ ≤ D →
      ({0, x₂} : Finset ℕ) ≠ {y₁, y₂} →
      (∀ k : Fin K, residuePair (n k) 0 x₂ = residuePair (n k) y₁ y₂) → P x₂ y₁ y₂)
    (hD_eq : D = dynamicRange K 2 n) : ∃ x₂ y₁ y₂ : ℕ, P x₂ y₁ y₂ := by
  rcases hD with ⟨_, A, B, hAB_ne, hAcard, hBcard, hAsub, hBsub, hres⟩
  obtain ⟨a₁, a₂, ha₁₂, rfl⟩ := card_eq_two_iff_exists_lt hAcard
  obtain ⟨b₁, b₂, hb₁₂, rfl⟩ := card_eq_two_iff_exists_lt hBcard
  have hgen : ∀ x₁ x₂ y₁ y₂ : ℕ, x₁ < x₂ → y₁ < y₂ → x₁ ≤ y₁ →
      ({x₁, x₂} : Finset ℕ) ≠ {y₁, y₂} → ({x₁, x₂} : Finset ℕ) ⊆ Finset.range (D + 1) →
      ({y₁, y₂} : Finset ℕ) ⊆ Finset.range (D + 1) →
      (∀ k : Fin K, residuePair (n k) x₁ x₂ = residuePair (n k) y₁ y₂) →
      ∃ x₂' y₁' y₂', P x₂' y₁' y₂' := fun x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hxy₁ hne_xy hX hY hr ↦ by
    have hmin := min_union_eq_zero (K := K) (n := n) (by omega) hne_xy
      (Finset.card_pair hx₁₂.ne) (Finset.card_pair hy₁₂.ne) (hD_eq ▸ hX) (hD_eq ▸ hY)
      fun k ↦ by simpa [residuePair_def] using hr k
    have hle : x₁ ≤ (({x₁, x₂} ∪ {y₁, y₂} : Finset ℕ)).min' ⟨x₁, by simp⟩ := by
      apply Finset.le_min'; intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz; omega
    rw [hmin] at hle; obtain rfl : x₁ = 0 := by omega
    exact ⟨x₂, y₁, y₂, hP x₂ y₁ y₂ hx₁₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hX (by simp))))
      hy₁₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hY (by simp)))) hne_xy hr⟩
  rcases le_total a₁ b₁ with hab | hba
  · exact hgen a₁ a₂ b₁ b₂ ha₁₂ hb₁₂ hab hAB_ne hAsub hBsub
      fun k ↦ by simpa [residuePair_def] using hres k
  · exact hgen b₁ b₂ a₁ a₂ hb₁₂ ha₁₂ hba hAB_ne.symm hBsub hAsub
      fun k ↦ by simpa [residuePair_def] using (hres k).symm

/-- Closed-form dynamic range $D_2(\mathcal{M}') = d$ for pairwise coprime moduli
$1 < m_0 < \cdots < m_{K-1}$ with $K \ge 2$ and $m_{K-2} \ge 3$. -/
theorem dynamicRange_coprime_eq {K : ℕ} (hK : 2 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k)
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (hm_pen : 3 ≤ m ⟨K - 2, by omega⟩) : dynamicRange K 2 m = coprimeDynamicRange K m := by
  set d := coprimeDynamicRange K m; set Γ := ∏ k : Fin K, m k
  have h_upper : HasCollisionBelow K 2 m d := by
    simpa using hasCollision_scaled_coprime hK Nat.zero_lt_one hm_mono hm_gt hm_cop
  have hD_le : dynamicRange K 2 m ≤ d := dynamicRange_le h_upper
  set D := dynamicRange K 2 m
  have hD_lt_Γ : D < Γ := lt_of_le_of_lt hD_le (coprimeDynamicRange_lt_prod hK hm_mono hm_gt)
  obtain ⟨x₂, y₁, y₂, hd_le⟩ := collision_reduce_zero_left (dynamicRange_spec ⟨d, h_upper⟩)
    (fun _ _ _ ↦ d ≤ D) (fun x₂ y₁ y₂ hx₂_pos hx₂_le hy₁₂ hy₂_le hne hres ↦ by
      by_cases hsum : y₁ + y₂ ≤ Γ
      · simpa using scaled_case1_lower (by omega) Nat.zero_lt_one hm_cop
          (by simpa using hD_lt_Γ) hx₂_pos hx₂_le hy₁₂ hy₂_le hne (by simpa using hres)
          (by simpa using hsum)
      · let iLast : Fin K := ⟨K - 1, by omega⟩; let iPen : Fin K := ⟨K - 2, by omega⟩
        have hi_lt : iPen < iLast := Fin.mk_lt_mk.mpr (by omega)
        let P := ∏ i ∈ ({iLast}ᶜ : Finset (Fin K)), m i
        have hm_pen' : 3 ≤ m iPen := hm_pen
        have hP_ge : 3 ≤ P := le_trans hm_pen' (Finset.single_le_prod
          (fun j _ ↦ Nat.one_le_of_lt (hm_gt j)) (by simp [ne_of_lt hi_lt]))
        have hQ_gt : 3 < m iLast := lt_of_le_of_lt hm_pen' (hm_mono hi_lt)
        have hPQ : P * m iLast = Γ := by
          simpa [P, Finset.prod_singleton] using Finset.prod_compl_mul_prod {iLast} m
        have hd_le_PQ : d ≤ P + m iLast := by
          simpa [P, Finset.prod_singleton, compl_compl] using coprimeDynamicRange_le K m {iLast}ᶜ
        nlinarith) rfl
  exact le_antisymm hD_le hd_le

/-- Uniqueness of two integers below `coprimeDynamicRange K m` from their residue pairs. -/
theorem unique_determination_coprime {K : ℕ} (hK : 2 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k)
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (hm_pen : 3 ≤ m ⟨K - 2, by omega⟩) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ < coprimeDynamicRange K m) (ha₂ : a₂ < coprimeDynamicRange K m)
    (hb₁ : b₁ < coprimeDynamicRange K m) (hb₂ : b₂ < coprimeDynamicRange K m)
    (hres : ∀ k : Fin K, residuePair (m k) a₁ a₂ = residuePair (m k) b₁ b₂) :
    ({a₁, a₂} : Finset ℕ) = {b₁, b₂} := by
  set d := coprimeDynamicRange K m; set Γ := ∏ k : Fin K, m k
  have hd_lt : d < Γ := coprimeDynamicRange_lt_prod hK hm_mono hm_gt
  have hsame : ∀ {x y z : ℕ}, x < Γ → y < Γ → z < Γ →
      (∀ k, residuePair (m k) x y = residuePair (m k) z z) → x = z ∧ y = z :=
    fun {x y z} hx hy hz hxyz ↦
      let hmem : ∀ w, w < Γ → (∀ k, w % m k ∈ residuePair (m k) z z) → w = z := fun w hw hwm ↦
        (modEq_prod_of_forall hm_cop fun k _ ↦ by
          simpa [Nat.ModEq, mem_residuePair] using hwm k).eq_of_lt_of_lt hw hz
      ⟨hmem _ hx fun k ↦ hxyz k ▸ by simp, hmem _ hy fun k ↦ hxyz k ▸ by simp⟩
  by_cases ha_eq : a₁ = a₂
  · subst ha_eq
    obtain ⟨rfl, rfl⟩ := hsame (lt_trans hb₁ hd_lt) (lt_trans hb₂ hd_lt) (lt_trans ha₁ hd_lt)
      fun k ↦ (hres k).symm
    rfl
  · have hb_ne : b₁ ≠ b₂ := fun hb_eq ↦ by
      subst hb_eq
      obtain ⟨h1, h2⟩ := hsame (lt_trans ha₁ hd_lt) (lt_trans ha₂ hd_lt) (lt_trans hb₁ hd_lt) hres
      exact ha_eq (h1.trans h2.symm)
    by_contra hne
    have hcol : HasCollisionBelow K 2 m (d - 1) := by
      have hd_ge := coprimeDynamicRange_ge_two fun k ↦ lt_trans Nat.zero_lt_one (hm_gt k)
      refine ⟨by omega, {a₁, a₂}, {b₁, b₂}, hne, Finset.card_pair ha_eq,
        Finset.card_pair hb_ne, ?_, ?_, fun k ↦ by simpa [residuePair_def] using hres k⟩ <;>
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle := dynamicRange_le hcol
    rw [dynamicRange_coprime_eq hK hm_mono hm_gt hm_cop hm_pen] at hle; omega

/-- Exact uniqueness of `reconstructCoprimePair` on sorted pairs `(a, b)` below
`coprimeDynamicRange K m` (covering both `a = b` and `a < b`). -/
theorem reconstructCoprimePair_unique {K : ℕ} (hK : 2 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k)
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (hm_pen : 3 ≤ m ⟨K - 2, by omega⟩) {a b : ℕ} (hab : a ≤ b)
    (hb : b < coprimeDynamicRange K m)
    {R : Fin K → Finset ℕ} (hR : ∀ k : Fin K, R k = residuePair (m k) a b) :
    reconstructCoprimePair m R = (a, b) := by
  classical
  have hex : ∃ p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.2 < coprimeDynamicRange K m ∧
      ∀ k, residuePair (m k) p.1 p.2 = R k := ⟨(a, b), hab, hb, fun k ↦ (hR k).symm⟩
  rw [reconstructCoprimePair_def]; dsimp only; split_ifs
  obtain ⟨hce, he_lt, hres_ce⟩ := Classical.choose_spec hex
  set p := Classical.choose hex
  have hfin := unique_determination_coprime hK hm_mono hm_gt hm_cop hm_pen
    (lt_of_le_of_lt hce he_lt) he_lt (lt_of_le_of_lt hab hb) hb fun k ↦ (hres_ce k).trans (hR k)
  have hmem : p.1 ∈ ({a, b} : Finset ℕ) ∧ p.2 ∈ ({a, b} : Finset ℕ) ∧
      a ∈ ({p.1, p.2} : Finset ℕ) ∧ b ∈ ({p.1, p.2} : Finset ℕ) :=
    ⟨hfin ▸ by simp, hfin ▸ by simp, hfin.symm ▸ by simp, hfin.symm ▸ by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  ext <;> omega

/-- Ordered uniqueness below `coprimeDynamicRange K m`: two sorted pairs with identical residue
pairs are equal. -/
theorem unique_determination_coprime_pair {K : ℕ} (hK : 2 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k)
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (hm_pen : 3 ≤ m ⟨K - 2, by omega⟩)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ < coprimeDynamicRange K m)
    (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ < coprimeDynamicRange K m)
    (hres : ∀ k : Fin K, residuePair (m k) a₁ a₂ = residuePair (m k) b₁ b₂) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have heq : (a₁, a₂) = (b₁, b₂) :=
    (reconstructCoprimePair_unique hK hm_mono hm_gt hm_cop hm_pen ha₁₂ ha₂ fun _ ↦ rfl).symm.trans
      (reconstructCoprimePair_unique hK hm_mono hm_gt hm_cop hm_pen hb₁₂ hb₂ hres)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Unordered reconstruction of `{a, b}` below `coprimeDynamicRange K m` via
`reconstructCoprimePair`. -/
theorem reconstructCoprimePair_eq_min_max {K : ℕ} (hK : 2 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k)
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (hm_pen : 3 ≤ m ⟨K - 2, by omega⟩)
    {a b : ℕ} (ha : a < coprimeDynamicRange K m) (hb : b < coprimeDynamicRange K m)
    {R : Fin K → Finset ℕ} (hR : ∀ k : Fin K, R k = residuePair (m k) a b) :
    reconstructCoprimePair m R = (min a b, max a b) := by
  rcases le_total a b with hab | hba
  · simpa [min_eq_left hab, max_eq_right hab] using
      reconstructCoprimePair_unique hK hm_mono hm_gt hm_cop hm_pen hab hb hR
  · simpa [min_eq_right hba, max_eq_left hba] using
      reconstructCoprimePair_unique hK hm_mono hm_gt hm_cop hm_pen hba ha
        fun k ↦ (hR k).trans (residuePair_comm (m k) a b)

/-! ### Largest Dynamic Range for Scaled Moduli -/

/-- Dynamic range $D_2(\mathcal{M}) = M d$ for scaled moduli $M_k = M m_k$ with $K \ge 3$ and
$m_0 \ge 3$. -/
theorem dynamicRange_scaled_eq {K : ℕ} (hK : 3 ≤ K) (S : ScaledModuli K)
    (hm0 : 3 ≤ S.m ⟨0, by omega⟩) :
    dynamicRange K 2 S.scaledMod = S.M * coprimeDynamicRange K S.m := by
  set d := coprimeDynamicRange K S.m; set Γ := S.gamma
  have hd_lt : d < Γ := coprimeDynamicRange_lt_prod (by omega) S.m_strictMono S.m_gt_one
  have h_upper : HasCollisionBelow K 2 S.scaledMod (S.M * d) := by
    simpa [show S.scaledMod = fun k ↦ S.M * S.m k from rfl, d] using
      hasCollision_scaled_coprime (by omega) S.M_pos S.m_strictMono S.m_gt_one
        S.m_pairwise_coprime
  have hD_le : dynamicRange K 2 S.scaledMod ≤ S.M * d := dynamicRange_le h_upper
  set D := dynamicRange K 2 S.scaledMod
  have hD_lt_MΓ : D < S.M * Γ := lt_of_le_of_lt hD_le (Nat.mul_lt_mul_of_pos_left hd_lt S.M_pos)
  obtain ⟨x₂, y₁, y₂, hMd_le⟩ := collision_reduce_zero_left
    (dynamicRange_spec ⟨S.M * d, h_upper⟩) (fun _ _ _ ↦ S.M * d ≤ D)
    (fun x₂ y₁ y₂ hx₂_pos hx₂_le hy₁₂ hy₂_le hne hres ↦ by
      by_cases hsum : y₁ + y₂ ≤ S.M * Γ
      · exact scaled_case1_lower (by omega) S.M_pos S.m_pairwise_coprime
          (by simpa [Γ, ScaledModuli.gamma_def] using hD_lt_MΓ) hx₂_pos hx₂_le hy₁₂ hy₂_le hne
          (by simpa [ScaledModuli.scaledMod_def] using hres)
          (by simpa [Γ, ScaledModuli.gamma_def] using hsum)
      · let i₀ : Fin K := ⟨0, by omega⟩; let i₁ : Fin K := ⟨1, by omega⟩
        let i₂ : Fin K := ⟨2, by omega⟩
        have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
        have hi₁₂ : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
        let Bprod := ∏ j ∈ ({i₀}ᶜ : Finset (Fin K)), S.m j
        have hsub : ({i₁, i₂} : Finset (Fin K)) ⊆ ({i₀}ᶜ : Finset (Fin K)) := fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_compl] at hj ⊢
          rcases hj with rfl | rfl <;> [exact hi₀₁.ne'; exact (hi₀₁.trans hi₁₂).ne']
        have hB_ge : S.m i₁ * S.m i₂ ≤ Bprod := by
          dsimp only [Bprod]; rw [← Finset.prod_pair hi₁₂.ne, ← Finset.prod_sdiff hsub]
          exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun j _ ↦ S.m_pos j)
        have := S.m_strictMono hi₀₁; have := S.m_strictMono hi₁₂
        have hB_ge_mul : 5 * S.m i₀ < Bprod := by nlinarith [show 3 ≤ S.m i₀ from hm0]
        have hsplitΓ : S.m i₀ * Bprod = Γ := by
          simpa [Bprod, Γ, ScaledModuli.gamma_def, Finset.prod_singleton] using
            Finset.prod_mul_prod_compl {i₀} S.m
        have hd_le_sum : d ≤ S.m i₀ + Bprod := by
          simpa [Bprod, Finset.prod_singleton] using coprimeDynamicRange_le K S.m {i₀}
        have h2d : 2 * d ≤ Γ := by nlinarith [show 3 ≤ S.m i₀ from hm0]
        have h2Md : 2 * (S.M * d) ≤ S.M * Γ := by nlinarith
        omega) rfl
  exact le_antisymm hD_le hMd_le

/-! ### Generalized CRT for Two Integers with Scaled Moduli -/

/-- Cofactor $\Gamma_k = \prod_{j \ne k} m_j = \Gamma / m_k$. -/
@[expose] def ScaledModuli.gammaCofactor {K : ℕ} (S : ScaledModuli K) (k : Fin K) : ℕ :=
  ∏ j ∈ ({k}ᶜ : Finset (Fin K)), S.m j

lemma ScaledModuli.gammaCofactor_def {K : ℕ} (S : ScaledModuli K) (k : Fin K) :
    S.gammaCofactor k = ∏ j ∈ ({k}ᶜ : Finset (Fin K)), S.m j := rfl

lemma ScaledModuli.gammaCofactor_mul_m {K : ℕ} (S : ScaledModuli K) (k : Fin K) :
    S.gammaCofactor k * S.m k = S.gamma := by
  simpa [ScaledModuli.gammaCofactor_def, ScaledModuli.gamma_def, Finset.prod_singleton] using
    Finset.prod_compl_mul_prod {k} S.m

lemma ScaledModuli.m_dvd_gammaCofactor {K : ℕ} (S : ScaledModuli K) {j k : Fin K} (hjk : j ≠ k) :
    S.m j ∣ S.gammaCofactor k :=
  Finset.dvd_prod_of_mem S.m (by simp [Finset.mem_compl, Finset.mem_singleton, hjk])

lemma ScaledModuli.gammaCofactor_coprime {K : ℕ} (S : ScaledModuli K) (k : Fin K) :
    Nat.Coprime (S.gammaCofactor k) (S.m k) := by
  rw [ScaledModuli.gammaCofactor_def, Nat.coprime_prod_left_iff]
  exact fun j hj ↦ S.m_pairwise_coprime (by simpa using hj)

/-- Modular inverse $\overline{\Gamma}_k$ of $\Gamma_k$ modulo $m_k$. -/
@[expose] def ScaledModuli.gammaCofactorInv {K : ℕ} (S : ScaledModuli K) (k : Fin K) : ℕ :=
  (Nat.gcdA (S.gammaCofactor k) (S.m k) % (S.m k : ℤ)).toNat

lemma ScaledModuli.gammaCofactorInv_def {K : ℕ} (S : ScaledModuli K) (k : Fin K) :
    S.gammaCofactorInv k = (Nat.gcdA (S.gammaCofactor k) (S.m k) % (S.m k : ℤ)).toNat := rfl

lemma ScaledModuli.gammaCofactor_mul_inv_modEq {K : ℕ} (S : ScaledModuli K) (k : Fin K) :
    S.gammaCofactor k * S.gammaCofactorInv k ≡ 1 [MOD S.m k] := by
  set a := S.gammaCofactor k; set n := S.m k
  have hgcd : (Nat.gcd a n : ℤ) = 1 := by exact_mod_cast (S.gammaCofactor_coprime k).gcd_eq_one
  have hbez := hgcd ▸ Nat.gcd_eq_gcd_ab a n
  have hb : (S.gammaCofactorInv k : ℤ) = Nat.gcdA a n % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr (S.m_pos k)).ne')
  have hdvd : (n : ℤ) ∣ ((a : ℤ) * (S.gammaCofactorInv k : ℤ) - 1) :=
    ⟨-(a : ℤ) * (Nat.gcdA a n / (n : ℤ)) - Nat.gcdB a n, by
      rw [hb, Int.emod_def, hbez]; ring⟩
  exact (Nat.modEq_iff_dvd.mpr (by simpa using hdvd)).symm

/-- Quotient reconstruction $Q = \bigl(\sum_k \Gamma_k \overline{\Gamma}_k q_k\bigr) \bmod \Gamma$
where $q_k = (r_k - r^c) / M$. -/
@[expose] def crtQuotient {K : ℕ} (S : ScaledModuli K) (r : Fin K → ℕ) (rc : ℕ) : ℕ :=
  (∑ k : Fin K, S.gammaCofactor k * S.gammaCofactorInv k * ((r k - rc) / S.M)) % S.gamma

lemma crtQuotient_def {K : ℕ} (S : ScaledModuli K) (r : Fin K → ℕ) (rc : ℕ) :
    crtQuotient S r rc = (∑ k : Fin K,
      S.gammaCofactor k * S.gammaCofactorInv k * ((r k - rc) / S.M)) % S.gamma := rfl

/-- Single-integer reconstruction $N = M Q + r^c$ from remainders `r` and common remainder
`rc`. -/
@[expose] def crtReconstructSingle {K : ℕ} (S : ScaledModuli K) (r : Fin K → ℕ) (rc : ℕ) : ℕ :=
  S.M * crtQuotient S r rc + rc

lemma crtReconstructSingle_def {K : ℕ} (S : ScaledModuli K) (r : Fin K → ℕ) (rc : ℕ) :
    crtReconstructSingle S r rc = S.M * crtQuotient S r rc + rc := rfl

/-- Correctness of the explicit single-integer CRT quotient formula. -/
theorem crtQuotient_eq {K : ℕ} (S : ScaledModuli K) {N : ℕ} (hN : N < S.M * S.gamma)
    {r : Fin K → ℕ} (hr : ∀ k : Fin K, r k = N % S.scaledMod k)
    {rc : ℕ} (hrc : rc = N % S.M) : crtQuotient S r rc = N / S.M := by
  set Q := N / S.M
  let term : Fin K → ℕ :=
    fun k ↦ S.gammaCofactor k * S.gammaCofactorInv k * ((r k - rc) / S.M)
  have hmod : ∀ j : Fin K, (∑ k : Fin K, term k) ≡ Q [MOD S.m j] := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ j)]
    have hrest : (∑ k ∈ Finset.univ.erase j, term k) ≡ 0 [MOD S.m j] :=
      Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (S.m_dvd_gammaCofactor (Finset.ne_of_mem_erase hk).symm) _) _)
    have hj_term : term j ≡ Q [MOD S.m j] := by
      have hq : (r j - rc) / S.M = Q % S.m j := by
        rw [hr j, hrc, ScaledModuli.scaledMod_def]
        exact div_mod_mul_eq N S.M (S.m j) S.M_pos (S.m_pos j)
      dsimp only [term]; rw [hq]
      simpa using ((S.gammaCofactor_mul_inv_modEq j).mul_right (Q % S.m j)).trans
        (by simpa using Nat.mod_modEq Q (S.m j))
    simpa using hj_term.add hrest
  have hmodΓ : (∑ k : Fin K, term k) ≡ Q [MOD S.gamma] := by
    simpa [ScaledModuli.gamma_def] using modEq_prod_of_forall S.m_pairwise_coprime fun j _ ↦ hmod j
  dsimp only [term] at hmodΓ
  rw [crtQuotient_def, hmodΓ, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hN)]

/-- Correctness of the explicit single-integer CRT reconstruction $N = M Q + r^c$. -/
theorem crtReconstructSingle_eq {K : ℕ} (S : ScaledModuli K) {N : ℕ} (hN : N < S.M * S.gamma)
    {r : Fin K → ℕ} (hr : ∀ k : Fin K, r k = N % S.scaledMod k)
    {rc : ℕ} (hrc : rc = N % S.M) : crtReconstructSingle S r rc = N := by
  rw [crtReconstructSingle_def, crtQuotient_eq S hN hr hrc, hrc, Nat.div_add_mod]

/-- Selects the unique remainder in `Rk` congruent to `rc` modulo `M`. -/
@[expose] def splitRemainder (M : ℕ) (Rk : Finset ℕ) (rc : ℕ) : ℕ :=
  ∑ r ∈ Rk.filter (· % M = rc), r

lemma splitRemainder_def (M : ℕ) (Rk : Finset ℕ) (rc : ℕ) :
    splitRemainder M Rk rc = ∑ r ∈ Rk.filter (· % M = rc), r := rfl

/-- Two-integer CRT reconstruction when the common remainders `rc1 ≠ rc2` are distinct. -/
@[expose] def crtReconstructDistinct {K : ℕ} (S : ScaledModuli K) (R : Fin K → Finset ℕ)
    (rc1 rc2 : ℕ) : ℕ × ℕ :=
  (crtReconstructSingle S (fun k ↦ splitRemainder S.M (R k) rc1) rc1,
    crtReconstructSingle S (fun k ↦ splitRemainder S.M (R k) rc2) rc2)

lemma crtReconstructDistinct_def {K : ℕ} (S : ScaledModuli K) (R : Fin K → Finset ℕ)
    (rc1 rc2 : ℕ) : crtReconstructDistinct S R rc1 rc2 =
      (crtReconstructSingle S (fun k ↦ splitRemainder S.M (R k) rc1) rc1,
        crtReconstructSingle S (fun k ↦ splitRemainder S.M (R k) rc2) rc2) := rfl

/-- Uniqueness for distinct common remainders $r^c_1 \ne r^c_2$ up to $M \Gamma$. -/
theorem unique_determination_scaled_distinct_commonRem {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ < S.M * S.gamma) (ha₂ : a₂ < S.M * S.gamma)
    (hb₁ : b₁ < S.M * S.gamma) (hb₂ : b₂ < S.M * S.gamma)
    (hdiff : a₁ % S.M ≠ a₂ % S.M)
    (hres : ∀ k : Fin K, residuePair (S.scaledMod k) a₁ a₂ = residuePair (S.scaledMod k) b₁ b₂) :
    ({a₁, a₂} : Finset ℕ) = {b₁, b₂} := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hrc : ({a₁ % S.M, a₂ % S.M} : Finset ℕ) = {b₁ % S.M, b₂ % S.M} := by
    simpa [ScaledModuli.scaledMod_def, residueSet_mod_mul, residuePair_def, residueSet_def] using
      congrArg (residueSet S.M) (hres k₀)
  have hsingle : ∀ {u v x' y' : ℕ}, u < S.M * S.gamma → x' < S.M * S.gamma →
      u % S.M ≠ v % S.M → y' % S.M = v % S.M →
      (∀ k : Fin K, residuePair (S.scaledMod k) u v = residuePair (S.scaledMod k) x' y') →
      u = x' := fun {u v x' y'} hu hx' huv hy' hres' ↦ by
    have hmod : ∀ k : Fin K, u ≡ x' [MOD S.M * S.m k] := fun k ↦ by
      have hk : u % S.scaledMod k ∈ residuePair (S.scaledMod k) x' y' := hres' k ▸ by simp
      simp only [mem_residuePair, ScaledModuli.scaledMod_def] at hk
      rcases hk with h1 | h1
      · exact h1
      · have hM : u % S.M = y' % S.M := by simpa [mod_mul_mod_eq] using congrArg (· % S.M) h1
        exact False.elim (huv (hM.trans hy'))
    have hΓ : u ≡ x' [MOD S.M * S.gamma] := by
      simpa [ScaledModuli.gamma_def] using modEq_mul_prod_of_forall S.M_pos S.m_pairwise_coprime
        ⟨k₀, Finset.mem_univ k₀⟩ fun k _ ↦ hmod k
    exact hΓ.eq_of_lt_of_lt hu hx'
  rcases pair_eq_pair_cases hdiff hrc with ⟨hb1a1, hb2a2⟩ | ⟨hb1a2, hb2a1⟩
  · rw [hsingle ha₁ hb₁ hdiff hb2a2 hres, hsingle ha₂ hb₂ hdiff.symm hb1a1 fun k ↦
      (residuePair_comm _ a₁ a₂).symm.trans ((hres k).trans (residuePair_comm _ b₁ b₂))]
  · rw [hsingle ha₁ hb₂ hdiff hb1a2 fun k ↦ (hres k).trans (residuePair_comm _ b₁ b₂),
      hsingle ha₂ hb₁ hdiff.symm hb2a1 fun k ↦ (residuePair_comm _ a₁ a₂).symm.trans (hres k),
      Finset.pair_comm]

/-- Explicit CRT reconstruction when $N_1 \bmod M \ne N_2 \bmod M$ and $N_1, N_2 < M \Gamma$. -/
theorem crtReconstructDistinct_eq {K : ℕ} (S : ScaledModuli K)
    {N₁ N₂ : ℕ} (hN₁ : N₁ < S.M * S.gamma) (hN₂ : N₂ < S.M * S.gamma)
    (hdiff : N₁ % S.M ≠ N₂ % S.M)
    {R : Fin K → Finset ℕ} (hR : ∀ k : Fin K, R k = residuePair (S.scaledMod k) N₁ N₂) :
    crtReconstructDistinct S R (N₁ % S.M) (N₂ % S.M) = (N₁, N₂) := by
  have hsplit : ∀ {u v : ℕ}, u % S.M ≠ v % S.M → ∀ k : Fin K,
      splitRemainder S.M (residuePair (S.scaledMod k) u v) (u % S.M) = u % S.scaledMod k := by
    intro u v huv k; rw [splitRemainder_def, residuePair_def, residueSet_def]
    have hfilter : (({u, v} : Finset ℕ).image (· % S.scaledMod k)).filter
        (· % S.M = u % S.M) = {u % S.scaledMod k} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, ScaledModuli.scaledMod_def]
      refine ⟨?_, fun hr ↦ ⟨⟨u, Or.inl rfl, hr.symm⟩, hr ▸ mod_mul_mod_eq u S.M (S.m k)⟩⟩
      rintro ⟨⟨x, rfl | rfl, rfl⟩, hm⟩
      · rfl
      · rw [mod_mul_mod_eq] at hm; exact False.elim (huv hm.symm)
    rw [hfilter, Finset.sum_singleton]
  rw [crtReconstructDistinct_def]; ext
  · exact crtReconstructSingle_eq S hN₁ (fun k ↦ by rw [hR k]; exact hsplit hdiff k) rfl
  · exact crtReconstructSingle_eq S hN₂
      (fun k ↦ by rw [hR k, residuePair_comm]; exact hsplit hdiff.symm k) rfl

/-- Unordered CRT reconstruction from common remainders extracted directly from $R_0 \bmod M$. -/
theorem crtReconstructDistinct_finset_eq {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    {N₁ N₂ : ℕ} (hN₁ : N₁ < S.M * S.gamma) (hN₂ : N₂ < S.M * S.gamma)
    (hdiff : N₁ % S.M ≠ N₂ % S.M)
    {R : Fin K → Finset ℕ} (hR : ∀ k : Fin K, R k = residuePair (S.scaledMod k) N₁ N₂)
    {rc1 rc2 : ℕ} (hrc : ({rc1, rc2} : Finset ℕ) = residueSet S.M (R ⟨0, hK⟩)) :
    let p := crtReconstructDistinct S R rc1 rc2
    ({p.1, p.2} : Finset ℕ) = {N₁, N₂} := by
  have hrc' : ({N₁ % S.M, N₂ % S.M} : Finset ℕ) = {rc1, rc2} := by
    rw [hrc, hR ⟨0, hK⟩, ScaledModuli.scaledMod_def, residueSet_mod_mul]
    simp [residuePair_def, residueSet_def]
  rcases pair_eq_pair_cases hdiff hrc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [crtReconstructDistinct_eq S hN₁ hN₂ hdiff hR]
  · rw [crtReconstructDistinct_eq S hN₂ hN₁ hdiff.symm
      (fun k ↦ (hR k).trans (residuePair_comm _ N₁ N₂))]
    exact Finset.pair_comm N₂ N₁

/-- Two-integer reconstruction when both common remainders equal `rc`, reducing to
`reconstructCoprimePair` on the quotients and lifting via $N_l = M Q_l + r^c$. -/
@[expose] noncomputable def crtReconstructEqual {K : ℕ} (S : ScaledModuli K)
    (R : Fin K → Finset ℕ) (rc : ℕ) : ℕ × ℕ :=
  let Q := reconstructCoprimePair S.m fun k ↦ (R k).image fun r ↦ (r - rc) / S.M
  (S.M * Q.1 + rc, S.M * Q.2 + rc)

lemma crtReconstructEqual_def {K : ℕ} (S : ScaledModuli K)
    (R : Fin K → Finset ℕ) (rc : ℕ) : crtReconstructEqual S R rc =
      let Q := reconstructCoprimePair S.m fun k ↦ (R k).image fun r ↦ (r - rc) / S.M
      (S.M * Q.1 + rc, S.M * Q.2 + rc) := rfl

private lemma three_le_penultimate_of_three_le {K : ℕ} (hK : 3 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k) : 3 ≤ m ⟨K - 2, by omega⟩ := by
  have hm1 : 3 ≤ m ⟨1, by omega⟩ := by
    have := hm_gt ⟨0, by omega⟩
    have := hm_mono (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin K) < ⟨1, by omega⟩); omega
  exact le_trans hm1 (hm_mono.monotone (Fin.mk_le_mk.mpr (by omega)))

/-- Uniqueness for equal common remainders $r^c_1 = r^c_2$ up to $M d$. -/
theorem unique_determination_scaled_eq_commonRem {K : ℕ} (hK : 3 ≤ K) (S : ScaledModuli K)
    {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ < S.M * coprimeDynamicRange K S.m) (ha₂ : a₂ < S.M * coprimeDynamicRange K S.m)
    (hb₁ : b₁ < S.M * coprimeDynamicRange K S.m) (hb₂ : b₂ < S.M * coprimeDynamicRange K S.m)
    (heq_rem : a₁ % S.M = a₂ % S.M)
    (hres : ∀ k : Fin K, residuePair (S.scaledMod k) a₁ a₂ = residuePair (S.scaledMod k) b₁ b₂) :
    ({a₁, a₂} : Finset ℕ) = {b₁, b₂} := by
  have hrc : residuePair S.M a₁ a₂ = residuePair S.M b₁ b₂ := by
    simpa [ScaledModuli.scaledMod_def, residueSet_mod_mul] using
      congrArg (residueSet S.M) (hres ⟨0, by omega⟩)
  have hrc_b : ∀ z ∈ ({b₁, b₂} : Finset ℕ), z % S.M = a₁ % S.M := fun z hz ↦ by
    have h : z % S.M ∈ residuePair S.M a₁ a₂ := hrc ▸ mem_residueSet.mpr ⟨z, hz, rfl⟩
    simpa [mem_residuePair, heq_rem] using h
  have hrc_b₁ := hrc_b b₁ (by simp); have hrc_b₂ := hrc_b b₂ (by simp)
  set rc := a₁ % S.M
  have himg_res : ∀ x y : ℕ, x % S.M = rc → y % S.M = rc → ∀ k : Fin K,
      (residuePair (S.m k) (x / S.M) (y / S.M)).image (fun q ↦ S.M * q + rc) =
        residuePair (S.scaledMod k) x y := fun x y hx hy k ↦ by
    simp only [residuePair_def, residueSet_def, Finset.image_insert, Finset.image_singleton,
      ScaledModuli.scaledMod_def, mod_mul_eq_mul_div_mod_add _ S.M (S.m k) S.M_pos (S.m_pos k),
      hx, hy]
  have hq_res : ∀ k : Fin K,
      residuePair (S.m k) (a₁ / S.M) (a₂ / S.M) = residuePair (S.m k) (b₁ / S.M) (b₂ / S.M) := by
    intro k
    refine Finset.image_injective (f := fun q ↦ S.M * q + rc) (fun q₁ q₂ hq ↦ by
      dsimp only at hq; exact (Nat.mul_right_inj S.M_pos.ne').mp (by omega)) ?_
    rw [himg_res a₁ a₂ rfl heq_rem.symm k, himg_res b₁ b₂ hrc_b₁ hrc_b₂ k, hres k]
  have hQ_eq := unique_determination_coprime (by omega) S.m_strictMono S.m_gt_one
    S.m_pairwise_coprime (three_le_penultimate_of_three_le hK S.m_strictMono S.m_gt_one)
    (Nat.div_lt_of_lt_mul ha₁) (Nat.div_lt_of_lt_mul ha₂) (Nat.div_lt_of_lt_mul hb₁)
    (Nat.div_lt_of_lt_mul hb₂) hq_res
  have hdiv : ∀ z : ℕ, z % S.M = rc → S.M * (z / S.M) + rc = z := fun z hz ↦ by
    rw [← hz]; exact Nat.div_add_mod z S.M
  simpa [Finset.image_insert, Finset.image_singleton, hdiv a₁ rfl, hdiv a₂ heq_rem.symm,
    hdiv b₁ hrc_b₁, hdiv b₂ hrc_b₂] using congrArg (Finset.image (fun q ↦ S.M * q + rc)) hQ_eq

/-- Uniqueness for equal common remainders stated directly against $D_2(\mathcal{M})$. -/
theorem unique_determination_scaled_eq_commonRem_lt_dynamicRange {K : ℕ} (hK : 3 ≤ K)
    (S : ScaledModuli K) (hm0 : 3 ≤ S.m ⟨0, by omega⟩) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ < dynamicRange K 2 S.scaledMod) (ha₂ : a₂ < dynamicRange K 2 S.scaledMod)
    (hb₁ : b₁ < dynamicRange K 2 S.scaledMod) (hb₂ : b₂ < dynamicRange K 2 S.scaledMod)
    (heq_rem : a₁ % S.M = a₂ % S.M)
    (hres : ∀ k : Fin K, residuePair (S.scaledMod k) a₁ a₂ = residuePair (S.scaledMod k) b₁ b₂) :
    ({a₁, a₂} : Finset ℕ) = {b₁, b₂} := by
  rw [dynamicRange_scaled_eq hK S hm0] at ha₁ ha₂ hb₁ hb₂
  exact unique_determination_scaled_eq_commonRem hK S ha₁ ha₂ hb₁ hb₂ heq_rem hres

/-- Explicit reconstruction for $N_1 \le N_2 < M d$ with $N_1 \bmod M = N_2 \bmod M = r^c$
via $N_l = M Q_l + r^c$. -/
theorem crtReconstructEqual_eq {K : ℕ} (hK : 3 ≤ K) (S : ScaledModuli K)
    {N₁ N₂ : ℕ} (hN₁₂ : N₁ ≤ N₂) (hN₂ : N₂ < S.M * coprimeDynamicRange K S.m)
    (heq_rem : N₁ % S.M = N₂ % S.M)
    {R : Fin K → Finset ℕ} (hR : ∀ k : Fin K, R k = residuePair (S.scaledMod k) N₁ N₂) :
    crtReconstructEqual S R (N₁ % S.M) = (N₁, N₂) := by
  have hqSet : ∀ k : Fin K, (R k).image (fun r ↦ (r - N₁ % S.M) / S.M) =
      residuePair (S.m k) (N₁ / S.M) (N₂ / S.M) := fun k ↦ by
    rw [hR k]
    simp only [residuePair_def, residueSet_def, Finset.image_insert, Finset.image_singleton,
      ScaledModuli.scaledMod_def]
    rw [div_mod_mul_eq N₁ S.M (S.m k) S.M_pos (S.m_pos k), heq_rem,
      div_mod_mul_eq N₂ S.M (S.m k) S.M_pos (S.m_pos k)]
  have hrec := reconstructCoprimePair_unique (by omega) S.m_strictMono S.m_gt_one
    S.m_pairwise_coprime (three_le_penultimate_of_three_le hK S.m_strictMono S.m_gt_one)
    (Nat.div_le_div_right hN₁₂) (Nat.div_lt_of_lt_mul hN₂) hqSet
  rw [crtReconstructEqual_def]; dsimp only; rw [hrec]
  ext <;> [exact Nat.div_add_mod N₁ S.M; rw [heq_rem, Nat.div_add_mod]]

/-- Unordered reconstruction when $N_1, N_2 < M d$ share the same common remainder modulo $M$. -/
theorem crtReconstructEqual_finset_eq {K : ℕ} (hK : 3 ≤ K) (S : ScaledModuli K)
    {N₁ N₂ : ℕ} (hN₁ : N₁ < S.M * coprimeDynamicRange K S.m)
    (hN₂ : N₂ < S.M * coprimeDynamicRange K S.m) (heq_rem : N₁ % S.M = N₂ % S.M)
    {R : Fin K → Finset ℕ} (hR : ∀ k : Fin K, R k = residuePair (S.scaledMod k) N₁ N₂) :
    let p := crtReconstructEqual S R (N₁ % S.M)
    ({p.1, p.2} : Finset ℕ) = {N₁, N₂} := by
  rcases le_total N₁ N₂ with h12 | h21
  · rw [crtReconstructEqual_eq hK S h12 hN₂ heq_rem hR]
  · have hrec := crtReconstructEqual_eq hK S h21 hN₁ heq_rem.symm
      fun k ↦ (hR k).trans (residuePair_comm _ N₁ N₂)
    rw [← heq_rem] at hrec; rw [hrec]; exact Finset.pair_comm N₂ N₁

/-! ### Examples 1 and 2 -/

/-- Modulus system for Examples 1 and 2: $M = 100$ and $(m_0, m_1, m_2) = (3, 5, 7)$. -/
@[expose] def example1Moduli : ScaledModuli 3 where
  M := 100
  M_pos := by decide
  m := ![3, 5, 7]
  m_strictMono := by intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  m_gt_one := by intro k; fin_cases k <;> decide
  m_pairwise_coprime := by intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide

@[simp] lemma example1Moduli_M : example1Moduli.M = 100 := rfl

@[simp] lemma example1Moduli_m : example1Moduli.m = ![3, 5, 7] := rfl

/-- Closed-form coprime dynamic range $d = 22$ for $(m_0, m_1, m_2) = (3, 5, 7)$. -/
theorem example1_coprimeDynamicRange : coprimeDynamicRange 3 ![3, 5, 7] = 22 := by
  rw [coprimeDynamicRange_def]; decide

/-- Example 1: $D_2(\mathcal{M}) = M d = 2200$ for $M = 100$ and $(m_0, m_1, m_2) = (3, 5, 7)$. -/
theorem example1_dynamicRange : dynamicRange 3 2 example1Moduli.scaledMod = 2200 := by
  rw [dynamicRange_scaled_eq (by decide) example1Moduli (by decide), example1Moduli_M,
    example1Moduli_m, example1_coprimeDynamicRange]

/-- Example 1: residue sets of $\{2169, 1095\}$ modulo $300, 500, 700$, distinct common
remainders $\{69, 95\}$, and CRT reconstruction $(2169, 1095)$. -/
theorem example1_reconstruction :
    let R : Fin 3 → Finset ℕ := ![{69, 195}, {95, 169}, {69, 395}]
    (∀ k : Fin 3, residuePair (example1Moduli.scaledMod k) 2169 1095 = R k) ∧
    residueSet example1Moduli.M (R 0) = ({69, 95} : Finset ℕ) ∧
    crtReconstructDistinct example1Moduli R 69 95 = (2169, 1095) := by
  dsimp only
  have hR : ∀ k : Fin 3, residuePair (example1Moduli.scaledMod k) 2169 1095 =
      ![({69, 195} : Finset ℕ), {95, 169}, {69, 395}] k := fun k ↦ by
    fin_cases k <;> simp only [residuePair_def, residueSet_def, Finset.image_insert,
      Finset.image_singleton, ScaledModuli.scaledMod_def, example1Moduli_m, example1Moduli_M] <;>
      decide
  have hlt : 2169 < example1Moduli.M * example1Moduli.gamma ∧
      1095 < example1Moduli.M * example1Moduli.gamma := by
    simp [ScaledModuli.gamma_def, Fin.prod_univ_three]
  exact ⟨hR, by decide,
    crtReconstructDistinct_eq example1Moduli hlt.1 hlt.2 (by decide) fun k ↦ (hR k).symm⟩

/-- Example 2: residue sets of $\{1098, 1898\}$ modulo $300, 500, 700$, equal common remainder
$r^c = 98$, quotient residue sets of $\{10, 18\}$ modulo $3, 5, 7$, and reconstruction
$(1098, 1898)$. -/
theorem example2_reconstruction :
    let R : Fin 3 → Finset ℕ := ![{98, 198}, {98, 398}, {398, 498}]
    let Q : Fin 3 → Finset ℕ := ![{0, 1}, {0, 3}, {3, 4}]
    (∀ k : Fin 3, residuePair (example1Moduli.scaledMod k) 1098 1898 = R k) ∧
    residueSet example1Moduli.M (R 0) = ({98} : Finset ℕ) ∧
    (∀ k : Fin 3, residuePair (example1Moduli.m k) 10 18 = Q k) ∧
    reconstructCoprimePair example1Moduli.m Q = (10, 18) ∧
    crtReconstructEqual example1Moduli R 98 = (1098, 1898) := by
  dsimp only
  have hR : ∀ k : Fin 3, residuePair (example1Moduli.scaledMod k) 1098 1898 =
      ![({98, 198} : Finset ℕ), {98, 398}, {398, 498}] k := fun k ↦ by
    fin_cases k <;> simp only [residuePair_def, residueSet_def, Finset.image_insert,
      Finset.image_singleton, ScaledModuli.scaledMod_def, example1Moduli_m, example1Moduli_M] <;>
      decide
  have hQ : ∀ k : Fin 3, residuePair (example1Moduli.m k) 10 18 =
      ![({0, 1} : Finset ℕ), {0, 3}, {3, 4}] k := fun k ↦ by
    fin_cases k <;> simp only [residuePair_def, residueSet_def, Finset.image_insert,
      Finset.image_singleton, example1Moduli_m] <;> decide
  have hd : coprimeDynamicRange 3 example1Moduli.m = 22 := by
    rw [example1Moduli_m, example1_coprimeDynamicRange]
  exact ⟨hR, by decide, hQ, reconstructCoprimePair_unique (by decide) example1Moduli.m_strictMono
      example1Moduli.m_gt_one example1Moduli.m_pairwise_coprime (by decide) (by decide)
      (by rw [hd]; decide) fun k ↦ (hQ k).symm, by
    rw [show (98 : ℕ) = 1098 % example1Moduli.M by rw [example1Moduli_M]]
    exact crtReconstructEqual_eq (by decide) example1Moduli (by decide)
      (by rw [hd, example1Moduli_M]; decide) (by rw [example1Moduli_M]) fun k ↦ (hR k).symm⟩

/-- Any two $L$-element subsets of $\{0, \ldots, D_L(\mathcal{N}) - 1\}$ sharing all residue sets
modulo $\mathcal{N}$ must coincide (assuming `HasCollisionBelow` is inhabited). -/
theorem unique_determination_lt_dynamicRange {K L : ℕ} {n : Fin K → ℕ}
    (hcol : ∃ D, HasCollisionBelow K L n D) {A B : Finset ℕ}
    (hAcard : A.card = L) (hBcard : B.card = L)
    (hAsub : A ⊆ Finset.range (dynamicRange K L n))
    (hBsub : B ⊆ Finset.range (dynamicRange K L n))
    (hres : ∀ k : Fin K, residueSet (n k) A = residueSet (n k) B) : A = B := by
  by_contra hne
  have hD_pos : 0 < dynamicRange K L n := (dynamicRange_spec hcol).1
  have hD_sub : ∀ {X : Finset ℕ}, X ⊆ Finset.range (dynamicRange K L n) →
      X ⊆ Finset.range ((dynamicRange K L n - 1) + 1) := by
    intro X hX; rwa [Nat.sub_add_cancel hD_pos]
  have hD_ne_one : 1 < dynamicRange K L n := by
    by_contra hle
    have hD1 : dynamicRange K L n = 1 := by omega
    rw [hD1] at hAsub hBsub
    have hcard_le : ∀ {X : Finset ℕ}, X ⊆ Finset.range 1 → X.card ≤ 1 := fun hX ↦
      le_trans (Finset.card_le_card hX) (by simp)
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact hne ((Finset.card_eq_zero.mp hAcard).trans (Finset.card_eq_zero.mp hBcard).symm)
    · have hA1 : A.card = 1 := by have := hcard_le hAsub; omega
      have hB1 : B.card = 1 := by have := hcard_le hBsub; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
      have ha0 : a = 0 := by simpa using hAsub (Finset.mem_singleton_self a)
      have hb0 : b = 0 := by simpa using hBsub (Finset.mem_singleton_self b)
      exact hne (by subst ha0 hb0; rfl)
  have hle := dynamicRange_le ⟨by omega, A, B, hne, hAcard, hBcard,
    hD_sub hAsub, hD_sub hBsub, hres⟩
  omega

/-- Equivalent phrasing of Lemma 1: for strictly increasing pairwise coprime moduli
$1 < m_0 < \cdots < m_{K-1}$ with $K \ge 2$, excluding $\mathcal{M}' = \{2, 2n+1\}$ forces
$m_{K-2} \ge 3$ and hence $D_2(\mathcal{M}') = d$. -/
theorem dynamicRange_coprime_eq_of_ne_two_odd {K : ℕ} (hK : 2 ≤ K) {m : Fin K → ℕ}
    (hm_mono : StrictMono m) (hm_gt : ∀ k, 1 < m k)
    (hm_cop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (hne : ∀ n : ℕ, 0 < n → Set.range m ≠ ({2, 2 * n + 1} : Set ℕ)) :
    dynamicRange K 2 m = coprimeDynamicRange K m := by
  refine dynamicRange_coprime_eq hK hm_mono hm_gt hm_cop ?_
  by_contra hlt
  have hm_pen_le : m ⟨K - 2, by omega⟩ = 2 := by have := hm_gt ⟨K - 2, by omega⟩; omega
  have hK2 : K = 2 := by
    by_contra hne2
    have h0_lt : (⟨0, by omega⟩ : Fin K) < ⟨K - 2, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    have := hm_mono h0_lt
    have := hm_gt ⟨0, by omega⟩
    omega
  subst hK2
  have hm0 : m 0 = 2 := hm_pen_le
  have hcop01 : Nat.Coprime (m 0) (m 1) := hm_cop (by decide)
  rw [hm0] at hcop01
  have hm1_odd : m 1 % 2 = 1 := by
    by_contra hev
    have h2dvd : 2 ∣ m 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.dvd_gcd (dvd_refl 2) h2dvd
    rw [hcop01] at this; omega
  have hm1_gt : 2 < m 1 := by simpa [hm0] using hm_mono (by decide : (0 : Fin 2) < 1)
  refine hne (m 1 / 2) (by omega) ?_
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i
    · left; exact hm0
    · right; change m 1 = _; omega
  · rintro (rfl | rfl)
    · exact ⟨0, hm0⟩
    · exact ⟨1, by omega⟩

end

end Papers.arxiv_1510_03277
