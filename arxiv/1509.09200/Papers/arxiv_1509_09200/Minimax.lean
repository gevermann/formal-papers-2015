module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Prendiville,
"Four variants of the Fourier-analytic transference principle",
arXiv:1509.09200 (v1), https://arxiv.org/abs/1509.09200.
Original paper copyright (c) 2015 Sean Prendiville, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_1509_09200.SupportingHyperplane

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Basic

/-!
# Semi-Finite Minimax Theorem on $\mathbb{R}^n$ and $\mathbb{C}^n$

Semi-finite minimax duality on $\mathbb{R}^n$ and $\mathbb{C}^n$, formalizing Appendix C of
Sean Prendiville, *Four variants of the Fourier-analytic transference principle*
(`arXiv:1509.09200v1`), strictly inside `namespace Papers.arxiv_1509_09200`.

## Main declarations

* `Papers.arxiv_1509_09200.exists_dotProduct_le_of_convexHull`: real semi-finite minimax theorem
  when at least one of the nonempty compact convex strategy sets $A, B \subseteq \mathbb{R}^n$ is
  the convex hull of finitely many points.
* `Papers.arxiv_1509_09200.exists_re_stdInner_le_of_convexHull`: complex semi-finite minimax
  theorem for $\mathrm{Re}\,\langle a, b \rangle$ on $A, B \subseteq \mathbb{C}^n$.

## Source correspondence

Anchored to `BoundedApproximation.tex` (`arXiv:1509.09200v1`):

* Appendix C, `\label{lem:minimax}` (Proposition C.1, lines 1073--1078):
  `exists_dotProduct_le_of_convexHull`.
* Appendix C, `\label{CompMini}` (Corollary C.2, lines 1184--1189):
  `exists_re_stdInner_le_of_convexHull`.
-/

public section

namespace Papers.arxiv_1509_09200

open Filter Finset Function Metric Set Topology
open scoped Pointwise

private lemma continuous_dotProduct_uncurry {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct p.1 p.2) := by
  change Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, p.1 i * p.2 i
  fun_prop

private lemma exists_attained_upper {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_comp : IsCompact A) (hB_comp : IsCompact B) :
    BddBelow ((fun b ↦ sSup ((fun a ↦ dotProduct a b) '' A)) '' B) ∧
      ∃ b₀ ∈ B, ∀ a ∈ A,
        dotProduct a b₀ ≤ sInf ((fun b ↦ sSup ((fun a ↦ dotProduct a b) '' A)) '' B) := by
  let maxA : (Fin n → ℝ) → ℝ := fun b ↦ sSup ((fun a ↦ dotProduct a b) '' A)
  let U : ℝ := sInf (maxA '' B)
  have hbddA : ∀ b, BddAbove ((fun a ↦ dotProduct a b) '' A) := fun b ↦
    (hA_comp.image (continuous_dotProduct_uncurry.comp
      (continuous_id.prodMk continuous_const))).bddAbove
  obtain ⟨a₁, ha₁⟩ := hA_ne
  obtain ⟨m₀, hm₀⟩ := (hB_comp.image (continuous_dotProduct_uncurry.comp
    (continuous_const.prodMk continuous_id) : Continuous fun b ↦ dotProduct a₁ b)).bddBelow
  have hbddU : BddBelow (maxA '' B) := ⟨m₀, by
    rintro _ ⟨b, hb, rfl⟩
    exact (hm₀ (mem_image_of_mem _ hb)).trans (le_csSup (hbddA b) (mem_image_of_mem _ ha₁))⟩
  refine ⟨hbddU, ?_⟩
  have hseq : ∀ m : ℕ, ∃ b ∈ B, maxA b < U + 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨b, hb, rfl⟩, hbm⟩ :=
      exists_lt_of_csInf_lt (hB_ne.image maxA) (lt_add_of_pos_right U hpos)
    exact ⟨b, hb, hbm⟩
  choose b hbB hb_lt using hseq
  obtain ⟨b₀, hb₀B, k, hk_mono, hk_tend⟩ := hB_comp.tendsto_subseq hbB
  refine ⟨b₀, hb₀B, fun a ha ↦ ?_⟩
  have hlhs : Tendsto (fun m ↦ dotProduct a (b (k m))) atTop (𝓝 (dotProduct a b₀)) :=
    continuous_dotProduct_uncurry.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hk_tend)
  have hrhs : Tendsto (fun m : ℕ ↦ U + 1 / ((k m : ℝ) + 1)) atTop (𝓝 U) := by
    simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := U)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk_mono.tendsto_atTop)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦
    (le_csSup (hbddA (b (k m))) (mem_image_of_mem _ ha)).trans (hb_lt (k m)).le)

private lemma exists_attained_lower {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hA_comp : IsCompact A) (hB_comp : IsCompact B) :
    BddAbove ((fun a ↦ sInf ((fun b ↦ dotProduct a b) '' B)) '' A) ∧
      ∃ a₀ ∈ A, ∀ b ∈ B,
        sSup ((fun a ↦ sInf ((fun b ↦ dotProduct a b) '' B)) '' A) ≤ dotProduct a₀ b := by
  let minB : (Fin n → ℝ) → ℝ := fun a ↦ sInf ((fun b ↦ dotProduct a b) '' B)
  let L : ℝ := sSup (minB '' A)
  have hbddB : ∀ a, BddBelow ((fun b ↦ dotProduct a b) '' B) := fun a ↦
    (hB_comp.image (continuous_dotProduct_uncurry.comp
      (continuous_const.prodMk continuous_id))).bddBelow
  obtain ⟨b₁, hb₁⟩ := hB_ne
  obtain ⟨M₀, hM₀⟩ := (hA_comp.image (continuous_dotProduct_uncurry.comp
    (continuous_id.prodMk continuous_const) : Continuous fun a ↦ dotProduct a b₁)).bddAbove
  have hbddL : BddAbove (minB '' A) := ⟨M₀, by
    rintro _ ⟨a, ha, rfl⟩
    exact (csInf_le (hbddB a) (mem_image_of_mem _ hb₁)).trans (hM₀ (mem_image_of_mem _ ha))⟩
  refine ⟨hbddL, ?_⟩
  have hseq : ∀ m : ℕ, ∃ a ∈ A, L - 1 / ((m : ℝ) + 1) < minB a := fun m ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨a, ha, rfl⟩, ham⟩ :=
      exists_lt_of_lt_csSup (hA_ne.image minB) (sub_lt_self L hpos)
    exact ⟨a, ha, ham⟩
  choose a haA ha_gt using hseq
  obtain ⟨a₀, ha₀A, k, hk_mono, hk_tend⟩ := hA_comp.tendsto_subseq haA
  refine ⟨a₀, ha₀A, fun b hb ↦ ?_⟩
  have hlhs : Tendsto (fun m : ℕ ↦ L - 1 / ((k m : ℝ) + 1)) atTop (𝓝 L) := by
    simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := L)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk_mono.tendsto_atTop)
  have hrhs : Tendsto (fun m ↦ dotProduct (a (k m)) b) atTop (𝓝 (dotProduct a₀ b)) :=
    continuous_dotProduct_uncurry.continuousAt.tendsto.comp
      (hk_tend.prodMk_nhds tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦
    (ha_gt (k m)).le.trans (csInf_le (hbddB (a (k m))) (mem_image_of_mem _ hb)))

private lemma exists_le_of_zero_mem_farkasHull {n k : ℕ} {A B : Set (Fin n → ℝ)}
    {p : Fin k → Fin n → ℝ} (hB_conv : Convex ℝ B)
    (hA_hull : A = convexHull ℝ (Set.range p)) (α : ℝ)
    (h0 : (0 : Fin k → ℝ) ∈ convexHull ℝ
      (((fun b j ↦ dotProduct (p j) b - α) '' B) ∪ Set.range (fun j : Fin k ↦ Pi.single j 1))) :
    ∃ b ∈ B, ∀ a ∈ A, dotProduct a b ≤ α := by
  classical
  let v : (Fin n → ℝ) → (Fin k → ℝ) := fun b j ↦ dotProduct (p j) b - α
  let eBasis : Fin k → Fin k → ℝ := fun j ↦ Pi.single j 1
  rw [mem_convexHull_iff_exists_fintype] at h0
  obtain ⟨ι, _, w, z, hw0, hw1, hzG, hz_sum⟩ := h0
  let IB : Finset ι := Finset.univ.filter (fun i ↦ z i ∈ v '' B)
  let IE : Finset ι := Finset.univ.filter (fun i ↦ z i ∉ v '' B)
  have hpart : ∀ f : ι → ℝ, ∑ i, f i = ∑ i ∈ IB, f i + ∑ i ∈ IE, f i := fun f ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ z i ∈ v '' B) f).symm
  have hzE : ∀ i ∈ IE, ∃ j : Fin k, z i = eBasis j := fun i hi ↦ by
    rcases hzG i with hv | ⟨j, hj⟩
    · exact False.elim ((Finset.mem_filter.mp hi).2 hv)
    · exact ⟨j, hj.symm⟩
  let W := ∑ i ∈ IB, w i
  have hW_pos : 0 < W := by
    refine (Finset.sum_nonneg fun i _ ↦ hw0 i).lt_of_ne' fun hW0 ↦ ?_
    have hwIB : ∀ i ∈ IB, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw0 i).mp hW0
    have hwIE1 : ∑ i ∈ IE, w i = 1 := by
      have h1 := hw1; rw [hpart w, hW0, zero_add] at h1; exact h1
    have hcoord_sum : ∑ j : Fin k, (∑ i : ι, w i • z i) j = 1 := by
      calc
        ∑ j : Fin k, (∑ i : ι, w i • z i) j
          = ∑ i : ι, w i * ∑ j : Fin k, z i j := by
              simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ IB, w i * ∑ j : Fin k, z i j + ∑ i ∈ IE, w i * ∑ j : Fin k, z i j := hpart _
        _ = ∑ i ∈ IE, w i := by
              rw [Finset.sum_eq_zero fun i hi ↦ by simp [hwIB i hi], zero_add]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              obtain ⟨j₀, hj₀⟩ := hzE i hi
              simp [hj₀, eBasis]
        _ = 1 := hwIE1
    rw [hz_sum] at hcoord_sum
    simp at hcoord_sum
  choose! bMap hbMap hvMap using fun i (hi : i ∈ IB) ↦ (Finset.mem_filter.mp hi).2
  have hw_sum : ∑ i ∈ IB, W⁻¹ * w i = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hW_pos.ne']
  let b₀ : Fin n → ℝ := ∑ i ∈ IB, (W⁻¹ * w i) • bMap i
  have hb₀_mem : b₀ ∈ B := hB_conv.sum_mem
    (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw0 i)) hw_sum (fun i hi ↦ hbMap i hi)
  have hp_le : ∀ j : Fin k, dotProduct (p j) b₀ ≤ α := by
    intro j
    have hzero_j : (∑ i : ι, w i • z i) j = 0 := by rw [hz_sum]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzero_j
    rw [hpart (fun i ↦ w i * z i j)] at hzero_j
    have hIE_nonneg : 0 ≤ ∑ i ∈ IE, w i * z i j := by
      refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i) ?_
      obtain ⟨j₀, hj₀⟩ := hzE i hi
      rw [hj₀]; simp only [eBasis, Pi.single_apply]; split_ifs <;> norm_num
    have hquot_le : W⁻¹ * ∑ i ∈ IB, w i * z i j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hW_pos.le) (by linarith)
    have hlin : dotProduct (p j) b₀ - α = W⁻¹ * ∑ i ∈ IB, w i * z i j := by
      calc
        dotProduct (p j) b₀ - α
          = ∑ i ∈ IB, (W⁻¹ * w i) * (dotProduct (p j) (bMap i) - α) := by
              simp only [b₀, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sub,
                Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
        _ = ∑ i ∈ IB, W⁻¹ * (w i * z i j) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hvi : z i j = dotProduct (p j) (bMap i) - α := by rw [← hvMap i hi]
              rw [hvi, mul_assoc]
        _ = W⁻¹ * ∑ i ∈ IB, w i * z i j := (Finset.mul_sum _ _ _).symm
    linarith
  refine ⟨b₀, hb₀_mem, fun a ha ↦ ?_⟩
  have hsub : A ⊆ {a : Fin n → ℝ | dotProduct a b₀ ≤ α} := by
    rw [hA_hull]
    refine convexHull_min (by rintro _ ⟨j, rfl⟩; exact hp_le j) ?_
    intro x hx y hy r s hr hs hrs
    simp only [Set.mem_ofPred_eq, add_dotProduct, smul_dotProduct, smul_eq_mul] at hx hy ⊢
    calc
      r * dotProduct x b₀ + s * dotProduct y b₀ ≤ r * α + s * α := by gcongr
      _ = (r + s) * α := by ring
      _ = α := by rw [hrs, one_mul]
  exact hsub ha

private lemma exists_ge_of_zero_notMem_farkasHull {n k : ℕ} (hk : 1 ≤ k) {A B : Set (Fin n → ℝ)}
    {p : Fin k → Fin n → ℝ} (hA_conv : Convex ℝ A) (hpA : ∀ j, p j ∈ A) (α : ℝ)
    (h0 : (0 : Fin k → ℝ) ∉ convexHull ℝ
      (((fun b j ↦ dotProduct (p j) b - α) '' B) ∪ Set.range (fun j : Fin k ↦ Pi.single j 1))) :
    ∃ a ∈ A, ∀ b ∈ B, α ≤ dotProduct a b := by
  let v : (Fin n → ℝ) → (Fin k → ℝ) := fun b j ↦ dotProduct (p j) b - α
  let eBasis : Fin k → Fin k → ℝ := fun j ↦ Pi.single j 1
  let G : Set (Fin k → ℝ) := (v '' B) ∪ Set.range eBasis
  let C : Set (Fin k → ℝ) := convexHull ℝ G
  have h0_int : (0 : Fin k → ℝ) ∉ interior C := fun hmem ↦ h0 (interior_subset hmem)
  obtain ⟨φ₀, hφ₀_ne, hφ₀_le⟩ :=
    exists_supporting_hyperplane_real hk (convex_convexHull ℝ G) h0_int
  let φ : Fin k → ℝ := -φ₀
  have hφ_ne : φ ≠ 0 := neg_ne_zero.mpr hφ₀_ne
  have hφ_nonneg_on_C : ∀ y ∈ C, 0 ≤ dotProduct y φ := fun y hy ↦ by
    have hle := hφ₀_le y (subset_closure hy)
    simp only [zero_dotProduct] at hle
    simpa [φ, dotProduct_neg] using hle
  have hφ_coord_nonneg : ∀ j : Fin k, 0 ≤ φ j := fun j ↦ by
    have he_mem : eBasis j ∈ C :=
      subset_convexHull ℝ G (Set.mem_union_right _ (Set.mem_range_self j))
    simpa [eBasis] using hφ_nonneg_on_C (eBasis j) he_mem
  let Sφ := ∑ j : Fin k, φ j
  have hsum_pos : 0 < Sφ := by
    refine (Finset.sum_nonneg fun j _ ↦ hφ_coord_nonneg j).lt_of_ne' fun hsum0 ↦ hφ_ne ?_
    ext j
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hφ_coord_nonneg i).mp hsum0 j
      (Finset.mem_univ j)
  let w : Fin k → ℝ := fun j ↦ Sφ⁻¹ * φ j
  have hw_sum : ∑ j : Fin k, w j = 1 := by
    dsimp [w]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']
  let a₀ : Fin n → ℝ := ∑ j : Fin k, w j • p j
  have ha₀_mem : a₀ ∈ A := hA_conv.sum_mem
    (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hφ_coord_nonneg j)) hw_sum
    (fun j _ ↦ hpA j)
  refine ⟨a₀, ha₀_mem, fun b hb ↦ ?_⟩
  have hvb_mem : v b ∈ C :=
    subset_convexHull ℝ G (Set.mem_union_left _ (mem_image_of_mem v hb))
  have hprod_nonneg : 0 ≤ Sφ⁻¹ * dotProduct (v b) φ :=
    mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hφ_nonneg_on_C (v b) hvb_mem)
  have hident : Sφ⁻¹ * dotProduct (v b) φ = dotProduct a₀ b - α := by
    calc
      Sφ⁻¹ * dotProduct (v b) φ
        = ∑ j : Fin k, w j * (dotProduct (p j) b - α) := by
            change Sφ⁻¹ * ∑ j : Fin k, (dotProduct (p j) b - α) * φ j = _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
      _ = ∑ j : Fin k, w j * dotProduct (p j) b - (∑ j : Fin k, w j) * α := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = dotProduct a₀ b - α := by
            simp [a₀, sum_dotProduct, smul_dotProduct, smul_eq_mul, hw_sum]
  linarith

private lemma farkas_dichotomy_of_convexHull {n : ℕ} {A B : Set (Fin n → ℝ)}
    {S : Finset (Fin n → ℝ)} (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (hAS : A = convexHull ℝ (S : Set (Fin n → ℝ))) (α : ℝ) :
    (∃ b ∈ B, ∀ a ∈ A, dotProduct a b ≤ α) ∨ (∃ a ∈ A, ∀ b ∈ B, α ≤ dotProduct a b) := by
  classical
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [hAS] at hA_ne
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let p : Fin S.card → Fin n → ℝ := fun j ↦ (eS j).1
  have hp_range : Set.range p = (S : Set (Fin n → ℝ)) := by
    ext z; simp only [Set.mem_range, p]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eS j).2, fun hz ↦ ⟨eS.symm ⟨z, hz⟩, by simp⟩⟩
  have hA_hull : A = convexHull ℝ (Set.range p) := by rw [hp_range, hAS]
  have hpA : ∀ j, p j ∈ A := fun j ↦ hA_hull ▸ subset_convexHull ℝ _ (Set.mem_range_self j)
  by_cases h0 : (0 : Fin S.card → ℝ) ∈ convexHull ℝ
      (((fun b j ↦ dotProduct (p j) b - α) '' B) ∪ Set.range (fun j : Fin S.card ↦ Pi.single j 1))
  · exact Or.inl (exists_le_of_zero_mem_farkasHull hB_conv hA_hull α h0)
  · exact Or.inr (exists_ge_of_zero_notMem_farkasHull (Finset.card_pos.mpr hS_ne)
      hA_conv hpA α h0)

private lemma exists_dotProduct_le_of_left_convexHull {n : ℕ} {A B : Set (Fin n → ℝ)}
    {S : Finset (Fin n → ℝ)}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (hAS : A = convexHull ℝ (S : Set (Fin n → ℝ))) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B, ∀ a ∈ A, ∀ b ∈ B, dotProduct a b₀ ≤ dotProduct a₀ b := by
  set maxA : (Fin n → ℝ) → ℝ := fun b ↦ sSup ((fun a ↦ dotProduct a b) '' A)
  set minB : (Fin n → ℝ) → ℝ := fun a ↦ sInf ((fun b ↦ dotProduct a b) '' B)
  set U : ℝ := sInf (maxA '' B)
  set L : ℝ := sSup (minB '' A)
  obtain ⟨hbddU, b₀, hb₀B, hb₀_le⟩ := exists_attained_upper hA_ne hB_ne hA_comp hB_comp
  obtain ⟨hbddL, a₀, ha₀A, ha₀_ge⟩ := exists_attained_lower hA_ne hB_ne hA_comp hB_comp
  have hUL : U ≤ L := by
    rcases farkas_dichotomy_of_convexHull hA_ne hA_conv hB_conv hAS ((L + U) / 2) with
      ⟨b, hb, hb_le⟩ | ⟨a, ha, ha_ge⟩
    · have hmax_le : maxA b ≤ (L + U) / 2 :=
        csSup_le (hA_ne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hb_le a ha)
      have hU_le : U ≤ (L + U) / 2 := (csInf_le hbddU (mem_image_of_mem maxA hb)).trans hmax_le
      linarith
    · have hmin_ge : (L + U) / 2 ≤ minB a :=
        le_csInf (hB_ne.image _) (by rintro _ ⟨b, hb, rfl⟩; exact ha_ge b hb)
      have hL_ge : (L + U) / 2 ≤ L := hmin_ge.trans (le_csSup hbddL (mem_image_of_mem minB ha))
      linarith
  exact ⟨a₀, ha₀A, b₀, hb₀B, fun a ha b hb ↦ (hb₀_le a ha).trans (hUL.trans (ha₀_ge b hb))⟩

/-- **Semi-finite minimax theorem**: if $A, B \subseteq \mathbb{R}^n$ are nonempty, compact, and
convex, and at least one of $A, B$ is the convex hull of a finite set, then there exist $a_0 \in A$
and $b_0 \in B$ such that $a \cdot b_0 \le a_0 \cdot b$ for all $a \in A$ and $b \in B$. -/
theorem exists_dotProduct_le_of_convexHull {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (hpoly : (∃ S : Finset (Fin n → ℝ), A = convexHull ℝ (S : Set (Fin n → ℝ))) ∨
      (∃ S : Finset (Fin n → ℝ), B = convexHull ℝ (S : Set (Fin n → ℝ)))) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B, ∀ a ∈ A, ∀ b ∈ B, dotProduct a b₀ ≤ dotProduct a₀ b := by
  classical
  rcases hpoly with ⟨S, hAS⟩ | ⟨S, hBS⟩
  · exact exists_dotProduct_le_of_left_convexHull hA_ne hB_ne hA_comp hB_comp hA_conv hB_conv hAS
  · have hnegB : -B = convexHull ℝ ((S.image Neg.neg : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      rw [Finset.coe_image, hBS, ← Set.image_neg_eq_neg]
      exact (-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).image_convexHull (S : Set (Fin n → ℝ))
    obtain ⟨x₀, hx₀, a₀, ha₀, hineq⟩ :=
      exists_dotProduct_le_of_left_convexHull hB_ne.neg hA_ne hB_comp.neg hA_comp
        hB_conv.neg hA_conv hnegB
    refine ⟨a₀, ha₀, -x₀, Set.neg_mem_neg.mp (by simpa using hx₀), fun a ha b hb ↦ ?_⟩
    have h := hineq (-b) (Set.neg_mem_neg.mpr hb) a ha
    rw [neg_dotProduct, dotProduct_comm b a₀, dotProduct_comm x₀ a] at h
    rw [dotProduct_neg]
    linarith

/-- **Complex semi-finite minimax theorem**: if $A, B \subseteq \mathbb{C}^n$ are nonempty, compact,
and convex, and at least one of $A, B$ is the convex hull of finitely many points, then there exist
$a_0 \in A$ and $b_0 \in B$ such that $\mathrm{Re}\,\langle a, b_0 \rangle \le
\mathrm{Re}\,\langle a_0, b \rangle$ for all $a \in A$ and $b \in B$. -/
theorem exists_re_stdInner_le_of_convexHull {n : ℕ} {A B : Set (Fin n → ℂ)}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (hpoly : (∃ S : Finset (Fin n → ℂ), A = convexHull ℝ (S : Set (Fin n → ℂ))) ∨
      (∃ S : Finset (Fin n → ℂ), B = convexHull ℝ (S : Set (Fin n → ℂ)))) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B, ∀ a ∈ A, ∀ b ∈ B, (stdInner a b₀).re ≤ (stdInner a₀ b).re := by
  classical
  let e := complexPiRealCLE n
  have hpoly' :
      (∃ S' : Finset (Fin (n + n) → ℝ), e '' A = convexHull ℝ (S' : Set (Fin (n + n) → ℝ))) ∨
      (∃ S' : Finset (Fin (n + n) → ℝ), e '' B = convexHull ℝ (S' : Set (Fin (n + n) → ℝ))) := by
    rcases hpoly with ⟨S, hAS⟩ | ⟨S, hBS⟩
    · left
      refine ⟨S.image e, ?_⟩
      rw [Finset.coe_image, hAS]
      exact e.toLinearMap.image_convexHull (S : Set (Fin n → ℂ))
    · right
      refine ⟨S.image e, ?_⟩
      rw [Finset.coe_image, hBS]
      exact e.toLinearMap.image_convexHull (S : Set (Fin n → ℂ))
  obtain ⟨_, ⟨a₀, ha₀, rfl⟩, _, ⟨b₀, hb₀, rfl⟩, hineq⟩ :=
    exists_dotProduct_le_of_convexHull (hA_ne.image e) (hB_ne.image e)
      (hA_comp.image e.continuous) (hB_comp.image e.continuous)
      (hA_conv.linear_image e.toLinearMap) (hB_conv.linear_image e.toLinearMap) hpoly'
  refine ⟨a₀, ha₀, b₀, hb₀, fun a ha b hb ↦ ?_⟩
  rw [re_stdInner_eq_dotProduct_complexPiRealCLE, re_stdInner_eq_dotProduct_complexPiRealCLE]
  exact hineq (e a) (mem_image_of_mem e ha) (e b) (mem_image_of_mem e hb)

end Papers.arxiv_1509_09200
