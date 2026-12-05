module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Chlebík, "On the Erdős
   similarity problem", arXiv:1512.05607v1, https://arxiv.org/abs/1512.05607. Original paper
   copyright (c) 2015 Miroslav Chlebík, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_1512_05607.AlmostAllCopies

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Almost-Everywhere and Hausdorff-Exceptional Open Intersections (Section 3, Part II)

This module formalizes Proposition 11, Theorem 12, and Theorem 13 from Section 3 (Avoiding almost
all similar copies) of Miroslav Chlebík, *On the Erdős similarity problem* (`arXiv:1512.05607v1`),
under standard Lean axioms.

Combining the covering lemmas of `Papers.arxiv_1512_05607.AlmostAllCopies` with dyadic scaling
to `simPlane` yields Proposition 11, Theorem 12 (almost-everywhere infinite open intersections for
any $\sigma$-finite Borel measure $\nu$), and Theorem 13 (everywhere-infinite open intersections on
any subset $B \subseteq \mathbb{R} \times (\mathbb{R} \setminus \{0\})$ of $\sigma$-finite
$1$-dimensional Hausdorff measure).

## Main declarations

* `Papers.arxiv_1512_05607.exists_subset_simPlane_measure_sdiff_eq_zero_and_bushOuterMeasure`:
  Proposition 11 for $\sigma$-finite Borel measures on `simPlane`.
* `Papers.arxiv_1512_05607.exists_isOpen_ae_infinite_inter_of_not_isLinearlyBoundedLocallyFinite`:
  Theorem 12 giving open sets $G$ of arbitrarily small measure meeting $\nu$-almost every similar
  copy $a + b X$ in an infinite set.
* `Papers.arxiv_1512_05607.bushOuterMeasure_eq_zero_of_hausdorffMeasure_one_eq_zero`,
  `Papers.arxiv_1512_05607.exists_isOpen_forall_infinite_inter_of_hausdorffMeasure`:
  Theorem 13 on subsets of $\sigma$-finite $1$-dimensional Hausdorff measure.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 3, lines 649–704):
* `\label{eleven}` (Proposition 11, lines 649–667):
  `exists_subset_simPlane_measure_sdiff_eq_zero_and_bushOuterMeasure`.
* `\label{twelve}` (Theorem 12, lines 671–688):
  `exists_isOpen_ae_infinite_inter_of_not_isLinearlyBoundedLocallyFinite`.
* `\label{trinast}` (Theorem 13, lines 693–704):
  `bushOuterMeasure_eq_zero_of_hausdorffMeasure_one_eq_zero`,
  `exists_isOpen_forall_infinite_inter_of_hausdorffMeasure`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1512_05607

/-! ### Proposition 11 and Theorem 12: almost-everywhere open intersections -/

private lemma exists_countable_not_linearlyBounded_subset {X : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) :
    ∃ Y : Set ℝ, Y ⊆ X ∧ Y.Countable ∧ ¬ IsLinearlyBoundedLocallyFinite Y := by
  classical
  have hex : ∀ m : ℕ, ∃ (n : ℕ) (Z : Finset ℝ),
      1 ≤ n ∧ (Z : Set ℝ) ⊆ X ∩ Set.Icc (-(n : ℝ)) n ∧ Z.card = m * n :=
    fun m ↦ exists_finset_subset_Icc_card_eq_of_not_linearlyBounded hX m
  let n : ℕ → ℕ := fun m ↦ (hex m).choose
  let Z : ℕ → Finset ℝ := fun m ↦ (hex m).choose_spec.choose
  have hn1 : ∀ m, 1 ≤ n m := fun m ↦ (hex m).choose_spec.choose_spec.1
  have hZ_sub : ∀ m, (Z m : Set ℝ) ⊆ X ∩ Set.Icc (-(n m : ℝ)) (n m) :=
    fun m ↦ (hex m).choose_spec.choose_spec.2.1
  have hZ_card : ∀ m, (Z m).card = m * n m := fun m ↦ (hex m).choose_spec.choose_spec.2.2
  refine ⟨⋃ m : ℕ, (Z m : Set ℝ), iUnion_subset fun m ↦ (hZ_sub m).trans inter_subset_left,
    countable_iUnion fun m ↦ (Z m).countable_toSet, fun hbd ↦ ?_⟩
  rw [isLinearlyBoundedLocallyFinite_iff] at hbd
  rcases hbd with ⟨M, _, hM⟩
  obtain ⟨m, hm⟩ := exists_nat_gt M
  obtain ⟨hfin, hcard⟩ := hM (n m) (hn1 m)
  have hZm_sub : (Z m : Set ℝ) ⊆ (⋃ k : ℕ, (Z k : Set ℝ)) ∩ Set.Icc (-(n m : ℝ)) (n m) :=
    fun x hx ↦ ⟨mem_iUnion.mpr ⟨m, hx⟩, ((hZ_sub m) hx).2⟩
  have hcard_le : (Z m).card ≤ ((⋃ k : ℕ, (Z k : Set ℝ)) ∩ Set.Icc (-(n m : ℝ)) (n m)).ncard := by
    rw [← Set.ncard_coe_finset (Z m)]
    exact Set.ncard_le_ncard hZm_sub hfin
  have hreal_le : (m : ℝ) * n m ≤ M * n m := by
    have h1 : ((Z m).card : ℝ) ≤ ((⋃ k : ℕ, (Z k : Set ℝ)) ∩ Set.Icc (-(n m : ℝ)) (n m)).ncard :=
      by exact_mod_cast hcard_le
    rw [hZ_card m, Nat.cast_mul] at h1
    exact h1.trans hcard
  have hn_pos : (0 : ℝ) < n m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hn1 m))
  have hm_le : (m : ℝ) ≤ M := (mul_le_mul_iff_left₀ hn_pos).mp hreal_le
  exact hm.not_ge hm_le

private lemma exists_subset_unitSquare_measure_sdiff_eq_zero_and_bushOuterMeasure {X : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ν] :
    ∃ A : Set (ℝ × ℝ), A ⊆ Set.univ ×ˢ Set.Icc (1 : ℝ) 2 ∧
      ν ((Set.univ ×ˢ Set.Icc (1 : ℝ) 2) \ A) = 0 ∧ bushOuterMeasure X A = 0 := by
  obtain ⟨Ha, Hb, C, D, _, hCD, htsum_vol, hdiv⟩ :=
    exists_intervals_tsum_le_one_and_tsum_horizSlice_lineBush_eq_top hX
  let ν₀ : Measure (ℝ × ℝ) := ν.restrict (Set.univ ×ˢ Set.Icc (1 : ℝ) 2)
  have hcomp₀ : IsFiniteMeasureOnCompacts ν₀ :=
    ⟨fun K hK ↦ (Measure.restrict_le_self K).trans_lt hK.measure_lt_top⟩
  let E : ℕ → Set (ℝ × ℝ) := fun i ↦ lineBush X (Set.Ioo (Ha i) (Hb i))
  have hE_open : ∀ i, IsOpen (E i) := fun i ↦ IsOpen.lineBush isOpen_Ioo X
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ (hE_open i).measurableSet
  have hdiv_ae : ∀ᵐ p ∂ν₀,
      ∑' i : ℕ, ENNReal.ofReal (1 + D i - C i)⁻¹ *
        volume (horizSlice (E i) p.2 ∩ Set.Icc (C i) (D i)) = ⊤ := by
    have hstrip_meas : MeasurableSet (Set.univ ×ˢ Set.Icc (1 : ℝ) 2) :=
      (MeasurableSet.univ (α := ℝ)).prod measurableSet_Icc
    exact (ae_restrict_mem hstrip_meas).mono fun p ⟨_, hp2⟩ ↦ hdiv p.2 hp2
  obtain ⟨u, hu⟩ :=
    exists_shifts_forall_measure_compl_iUnion_ge_eq_zero ν₀ E hE_meas C D hCD hdiv_ae
  let A : Set (ℝ × ℝ) :=
    (Set.univ ×ˢ Set.Icc (1 : ℝ) 2) ∩ ⋂ k : ℕ, ⋃ i ≥ k, ((u i, (0 : ℝ)) + ·) '' E i
  refine ⟨A, inter_subset_left, ?_, ?_⟩
  · have hsdiff : (Set.univ ×ˢ Set.Icc (1 : ℝ) 2) \ A =
        (⋃ k : ℕ, (⋃ i ≥ k, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ) ∩
          (Set.univ ×ˢ Set.Icc (1 : ℝ) 2) := by
      ext p; simp [A, and_comm]
    have hcompl_meas : MeasurableSet
        (⋃ k : ℕ, ((⋃ i ≥ k, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ : Set (ℝ × ℝ))) :=
      MeasurableSet.iUnion fun k ↦ (MeasurableSet.iUnion fun i ↦
        MeasurableSet.iUnion fun _ ↦
          ((Homeomorph.addLeft (u i, (0 : ℝ))).isClosedEmbedding.measurableEmbedding
            ).measurableSet_image.mpr (hE_meas i)).compl
    rw [hsdiff, ← Measure.restrict_apply hcompl_meas]
    exact measure_iUnion_null hu
  · refine eq_bot_iff.mpr (le_of_forall_gt fun r hr ↦ ?_)
    have htsum_tail : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, volume (Set.Ioo (Ha (n + k)) (Hb (n + k))))
        atTop (𝓝 0) := by
      have hsum_fin : (∑' i : ℕ, volume (Set.Ioo (Ha i) (Hb i))) < ⊤ :=
        htsum_vol.trans_lt ENNReal.one_lt_top
      exact ENNReal.tendsto_sum_nat_add _ hsum_fin.ne
    obtain ⟨k, hk⟩ := (htsum_tail.eventually (gt_mem_nhds hr)).exists
    let G : Set ℝ := ⋃ i ≥ k, (u i + ·) '' Set.Ioo (Ha i) (Hb i)
    have hcov : A ⊆ lineBush X G := by
      rintro p ⟨_, hp⟩
      have hpk := mem_iInter.mp hp k
      rw [mem_iUnion₂] at hpk
      obtain ⟨i, hik, hpi⟩ := hpk
      have hline : ((u i, (0 : ℝ)) + ·) '' E i =
          lineBush X ((u i + ·) '' Set.Ioo (Ha i) (Hb i)) :=
        (lineBush_add_left (u i) X (Set.Ioo (Ha i) (Hb i))).symm
      rw [hline] at hpi
      exact lineBush_mono_right X
        (subset_iUnion₂ (s := fun i _ ↦ (u i + ·) '' Set.Ioo (Ha i) (Hb i)) i hik) hpi
    have hG_vol : volume G ≤ ∑' n : ℕ, volume (Set.Ioo (Ha (n + k)) (Hb (n + k))) := by
      have hunion : G = ⋃ n : ℕ, (u (n + k) + ·) '' Set.Ioo (Ha (n + k)) (Hb (n + k)) := by
        ext z; simp only [G, mem_iUnion, mem_image, exists_prop]
        refine ⟨?_, fun ⟨n, y, hy, hz⟩ ↦ ⟨n + k, Nat.le_add_left k n, y, hy, hz⟩⟩
        rintro ⟨i, hik, y, hy, hz⟩
        refine ⟨i - k, y, ?_, ?_⟩
        · simpa [Nat.sub_add_cancel hik] using hy
        · simpa [Nat.sub_add_cancel hik] using hz
      rw [hunion]
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_)
      rw [image_add_left, measure_preimage_add]
    exact (bushOuterMeasure_le_of_subset_lineBush hcov).trans_lt (hG_vol.trans_lt hk)

private lemma exists_affine_unitSquare_subset_simPlane :
    ∃ F : ℕ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ m, ∃ α β : ℝ, β ≠ 0 ∧ ∀ p, F m p = (α, (0 : ℝ)) + β • p) ∧
      simPlane ⊆ ⋃ m : ℕ, F m '' (Set.univ ×ˢ Set.Icc (1 : ℝ) 2) := by
  let scale : ℤ → ℝ := fun z ↦ (2 : ℝ) ^ z
  have hscale_ne0 : ∀ z : ℤ, scale z ≠ 0 := fun z ↦ (zpow_pos zero_lt_two z).ne'
  let invF : ℤ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun z ↦
    { toFun := fun p ↦ (0, (0 : ℝ)) + scale z • p
      invFun := fun p ↦ (scale z)⁻¹ • (p - (0, (0 : ℝ)))
      left_inv := fun p ↦ Prod.ext (by simp [inv_mul_cancel_left₀ (hscale_ne0 z)])
        (by simp [inv_mul_cancel_left₀ (hscale_ne0 z)])
      right_inv := fun p ↦ Prod.ext (by simp [mul_inv_cancel_left₀ (hscale_ne0 z)])
        (by simp [mul_inv_cancel_left₀ (hscale_ne0 z)])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let negH : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (0, (0 : ℝ)) + (-1 : ℝ) • p
      invFun := fun p ↦ (-1 : ℝ) • p
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let enc := Encodable.decode₂ (ℤ × Bool)
  let F : ℕ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun m ↦
    match enc m with
    | some (z, false) => invF z
    | some (z, true) => invF z |>.trans negH
    | none => invF 0
  refine ⟨F, fun m ↦ ?_, fun ⟨a, b⟩ hb ↦ ?_⟩
  · rcases h : enc m with _ | ⟨z, b⟩
    · refine ⟨0, scale 0, hscale_ne0 0, fun p ↦ ?_⟩
      simp [F, h, invF]
    · cases b
      · refine ⟨0, scale z, hscale_ne0 z, fun p ↦ ?_⟩
        simp [F, h, invF]
      · refine ⟨0, -scale z, neg_ne_zero.mpr (hscale_ne0 z), fun p ↦ ?_⟩
        simp only [F, h, Homeomorph.trans_apply]
        ext <;> simp [negH, invF]
  · rw [mem_simPlane_iff] at hb
    have hcov_pos : ∀ y : ℝ, 0 < y → ∃ z : ℤ, y ∈ Set.Icc (scale z) (2 * scale z) := by
      intro y hy
      let z : ℤ := ⌊Real.logb 2 y⌋
      have hz_le : (z : ℝ) ≤ Real.logb 2 y := Int.floor_le _
      have hlt_z : Real.logb 2 y < (z : ℝ) + 1 := Int.lt_floor_add_one _
      refine ⟨z, ?_, ?_⟩
      · calc scale z = (2 : ℝ) ^ (z : ℝ) := (Real.rpow_intCast 2 z).symm
          _ ≤ (2 : ℝ) ^ (Real.logb 2 y) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hz_le
          _ = y := Real.rpow_logb zero_lt_two (by norm_num) hy
      · calc y = (2 : ℝ) ^ (Real.logb 2 y) := (Real.rpow_logb zero_lt_two (by norm_num) hy).symm
          _ ≤ (2 : ℝ) ^ ((z : ℝ) + 1) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hlt_z.le
          _ = 2 * scale z := by
              rw [Real.rpow_add zero_lt_two, Real.rpow_intCast, Real.rpow_one, mul_comm]
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · obtain ⟨z, hz⟩ := hcov_pos (-b) (neg_pos.mpr hneg)
      let m := Encodable.encode (z, true)
      have hm : enc m = some (z, true) := Encodable.encodek₂ _
      refine mem_iUnion.mpr ⟨m, ?_⟩
      refine ⟨((scale z)⁻¹ * (-a), (scale z)⁻¹ * (-b)), ⟨trivial, ?_⟩, ?_⟩
      · constructor
        · exact (le_inv_mul_iff₀ (zpow_pos zero_lt_two z)).mpr (by simpa using hz.1)
        · exact (inv_mul_le_iff₀ (zpow_pos zero_lt_two z)).mpr (by simpa [mul_comm] using hz.2)
      · simp only [F, hm, Homeomorph.trans_apply]
        ext <;> simp [negH, invF, scale] <;> field_simp [hscale_ne0 z]
    · obtain ⟨z, hz⟩ := hcov_pos b hpos
      let m := Encodable.encode (z, false)
      have hm : enc m = some (z, false) := Encodable.encodek₂ _
      refine mem_iUnion.mpr ⟨m, ?_⟩
      refine ⟨((scale z)⁻¹ * a, (scale z)⁻¹ * b), ⟨trivial, ?_⟩, ?_⟩
      · constructor
        · exact (le_inv_mul_iff₀ (zpow_pos zero_lt_two z)).mpr (by simpa using hz.1)
        · exact (inv_mul_le_iff₀ (zpow_pos zero_lt_two z)).mpr (by simpa [mul_comm] using hz.2)
      · simp only [F, hm]
        ext <;> simp [invF, scale] <;> field_simp [hscale_ne0 z]

private lemma exists_subset_simPlane_measure_sdiff_eq_zero_and_bushOuterMeasure_finite
    {X : Set ℝ} (hX : ¬ IsLinearlyBoundedLocallyFinite X) (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure ν] :
    ∃ A : Set (ℝ × ℝ), A ⊆ simPlane ∧ ν (simPlane \ A) = 0 ∧ bushOuterMeasure X A = 0 := by
  obtain ⟨F, hF_aff, hF_cov⟩ := exists_affine_unitSquare_subset_simPlane
  have hex_m : ∀ m : ℕ, ∃ Am : Set (ℝ × ℝ),
      Am ⊆ Set.univ ×ˢ Set.Icc (1 : ℝ) 2 ∧
      (ν.comap (F m)) ((Set.univ ×ˢ Set.Icc (1 : ℝ) 2) \ Am) = 0 ∧
      bushOuterMeasure X Am = 0 := fun m ↦ by
    have hcomp : IsFiniteMeasureOnCompacts (ν.comap (F m)) := by
      refine ⟨fun K hK ↦ ?_⟩
      rw [Measure.comap_apply (F m) (F m).injective
        (fun s hs ↦ ((F m).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
          hs)) _ hK.measurableSet]
      exact measure_lt_top ν _
    exact exists_subset_unitSquare_measure_sdiff_eq_zero_and_bushOuterMeasure hX (ν.comap (F m))
  let Am : ℕ → Set (ℝ × ℝ) := fun m ↦ (hex_m m).choose
  have hAm_null : ∀ m, (ν.comap (F m)) ((Set.univ ×ˢ Set.Icc (1 : ℝ) 2) \ Am m) = 0 :=
    fun m ↦ (hex_m m).choose_spec.2.1
  have hAm_bush : ∀ m, bushOuterMeasure X (Am m) = 0 := fun m ↦ (hex_m m).choose_spec.2.2
  let A : Set (ℝ × ℝ) := simPlane ∩ ⋃ m : ℕ, F m '' Am m
  refine ⟨A, inter_subset_left, ?_, ?_⟩
  · have hsdiff_sub : simPlane \ A ⊆
        ⋃ m : ℕ, F m '' ((Set.univ ×ˢ Set.Icc (1 : ℝ) 2) \ Am m) := by
      rintro p ⟨hp_sim, hpA⟩
      obtain ⟨m, q, hqU, rfl⟩ := mem_iUnion.mp (hF_cov hp_sim)
      refine mem_iUnion.mpr ⟨m, q, ⟨hqU, fun hqAm ↦ hpA ?_⟩, rfl⟩
      exact ⟨hp_sim, mem_iUnion.mpr ⟨m, q, hqAm, rfl⟩⟩
    refine measure_mono_null hsdiff_sub (measure_iUnion_null fun m ↦ ?_)
    exact Measure.measure_image_eq_zero_of_comap_eq_zero (F m) ν (F m).injective
      (fun _ hs ↦ ((F m).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
        hs).nullMeasurableSet)
      (hAm_null m)
  · refine le_antisymm ?_ zero_le
    calc bushOuterMeasure X A
        ≤ bushOuterMeasure X (⋃ m : ℕ, F m '' Am m) :=
          (bushOuterMeasure X).mono inter_subset_right
      _ ≤ ∑' m : ℕ, bushOuterMeasure X (F m '' Am m) :=
          measure_iUnion_le _
      _ = 0 := by
          refine tsum_eq_zero_iff.mpr fun m ↦ ?_
          obtain ⟨α, β, hβ, hFm⟩ := hF_aff m
          have him : F m '' Am m = (fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' Am m := by
            ext q; simp [hFm]
          rw [him, bushOuterMeasure_add_smul hβ, hAm_bush m, mul_zero]

/-- If `X ⊆ ℝ` is not linearly bounded locally finite and `ν` is a `σ`-finite
Borel measure on `ℝ × ℝ`, then there exists `A ⊆ simPlane` with `ν(simPlane \ A) = 0` and
`μ_X(A) = 0`. -/
theorem exists_subset_simPlane_measure_sdiff_eq_zero_and_bushOuterMeasure {X : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) (ν : MeasureTheory.Measure (ℝ × ℝ))
    [MeasureTheory.SigmaFinite ν] :
    ∃ A : Set (ℝ × ℝ), A ⊆ simPlane ∧ ν (simPlane \ A) = 0 ∧ bushOuterMeasure X A = 0 := by
  let μn : ℕ → Measure (ℝ × ℝ) := fun n ↦ ν.restrict (spanningSets ν n)
  let ν₀ : Measure (ℝ × ℝ) := Measure.sum fun n ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹) • μn n
  have hν₀_fin : IsFiniteMeasure ν₀ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply_of_countable]
    have hterm : ∀ n : ℕ,
        (((2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹) • μn n) Set.univ ≤
          (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun n ↦ by
      simp only [smul_apply, smul_eq_mul]
      rw [mul_assoc, mul_comm _ (μn n Set.univ)]
      refine mul_le_of_le_one_right zero_le ?_
      exact (mul_le_mul_of_nonneg_right le_self_add zero_le).trans
        (ENNReal.mul_inv_le_one _)
    have hgeom : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) < ⊤ := by
      have : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
        simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      rw [this]; exact ENNReal.one_lt_top
    exact (tsum_le_tsum hterm).trans_lt hgeom
  obtain ⟨A, hA_sub, hA_null, hA_bush⟩ :=
    exists_subset_simPlane_measure_sdiff_eq_zero_and_bushOuterMeasure_finite hX ν₀
  refine ⟨A, hA_sub, ?_, hA_bush⟩
  have hcov : simPlane \ A ⊆ ⋃ n : ℕ, (simPlane \ A) ∩ spanningSets ν n := fun p hp ↦ by
    have hp_univ : p ∈ ⋃ n : ℕ, spanningSets ν n := by
      rw [iUnion_spanningSets]; exact mem_univ p
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp_univ
    exact mem_iUnion.mpr ⟨n, hp, hn⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
  have hterm0 : (((2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹) • μn n) (simPlane \ A) = 0 := by
    have hle := Measure.le_sum (fun m ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1) *
      (μn m Set.univ + 1)⁻¹) • μn m) n (simPlane \ A)
    exact nonpos_iff_eq_zero.mp (hle.trans hA_null.le)
  have hc0 : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))) ?_
    refine ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨?_, by norm_num⟩)
    simpa [μn, Measure.restrict_apply_univ] using (measure_spanningSets_lt_top ν n).ne
  simp only [smul_apply, smul_eq_mul, mul_eq_zero, hc0, false_or] at hterm0
  dsimp only [μn] at hterm0
  rw [Measure.restrict_apply' (measurableSet_spanningSets ν n)] at hterm0
  exact hterm0

/-- If `X ⊆ ℝ` is not linearly bounded locally finite and `ν` is a `σ`-finite Borel
measure on `ℝ × ℝ` (supported on or restricted to `simPlane`), then for every `ε > 0` there
exists an open set `G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` such that `(a + b * X) ∩ G` is
infinite for `ν`-almost every `(a, b) ∈ simPlane`. -/
theorem exists_isOpen_ae_infinite_inter_of_not_isLinearlyBoundedLocallyFinite {X : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) (ν : MeasureTheory.Measure (ℝ × ℝ))
    [MeasureTheory.SigmaFinite ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
      ∀ᵐ p ∂(ν.restrict simPlane), ((fun x ↦ p.1 + p.2 * x) '' X ∩ G).Infinite := by
  classical
  obtain ⟨X₁, hX₁_sub, hX₁_count, hX₁_not⟩ := exists_countable_not_linearlyBounded_subset hX
  have hX₁_inf : X₁.Infinite := fun hfin ↦
    hX₁_not (IsLinearlyBoundedLocallyFinite.of_finite hfin)
  obtain ⟨u, hu_range⟩ := hX₁_count.exists_eq_range hX₁_inf.nonempty
  let K : ℕ → Set ℝ := fun k ↦ u '' {i : ℕ | i < k}
  let Xk : ℕ → Set ℝ := fun k ↦ X₁ \ K k
  have hXk_not : ∀ k : ℕ, ¬ IsLinearlyBoundedLocallyFinite (Xk k) := fun k ↦
    not_isLinearlyBoundedLocallyFinite_sdiff_of_finite hX₁_not ((Set.finite_lt_nat k).image u)
  have hex_Ak : ∀ k : ℕ, ∃ Ak : Set (ℝ × ℝ),
      Ak ⊆ simPlane ∧ ν (simPlane \ Ak) = 0 ∧ bushOuterMeasure (Xk k) Ak = 0 := fun k ↦
    exists_subset_simPlane_measure_sdiff_eq_zero_and_bushOuterMeasure (hXk_not k) ν
  choose Ak hAk_sub hAk_null hAk_bush using hex_Ak
  let A : Set (ℝ × ℝ) := ⋂ k : ℕ, Ak k
  have hA_sub : A ⊆ simPlane := (iInter_subset Ak 0).trans (hAk_sub 0)
  have hA_null : ν (simPlane \ A) = 0 := by
    have hsdiff : simPlane \ A = ⋃ k : ℕ, simPlane \ Ak k := by
      ext p; simp [A]
    rw [hsdiff]
    exact measure_iUnion_null hAk_null
  have hA_tilde : tildeBushOuterMeasure X₁ A = 0 := by
    rw [tildeBushOuterMeasure_apply, ENNReal.iSup_eq_zero]
    intro F
    rw [ENNReal.iSup_eq_zero]
    rintro ⟨hFX₁, hFfin⟩
    have hF_sub_range : F ⊆ Set.range u := hFX₁.trans hu_range.subset
    let k : ℕ := hFfin.toFinset.sup (fun y ↦ if h : y ∈ Set.range u then h.choose else 0) + 1
    have hFK : F ⊆ K k := by
      intro y hy
      have hyu : y ∈ Set.range u := hF_sub_range hy
      refine ⟨hyu.choose, ?_, hyu.choose_spec⟩
      have hle := Finset.le_sup
        (f := fun y ↦ if h : y ∈ Set.range u then h.choose else 0) (hFfin.mem_toFinset.mpr hy)
      have hEq : (if h : y ∈ Set.range u then h.choose else 0) = hyu.choose := dite_eq_left hyu
      rw [hEq] at hle
      exact Nat.lt_succ_of_le hle
    have hsub_Xk : Xk k ⊆ X₁ \ F := sdiff_subset_sdiff_right hFK
    refine le_antisymm ?_ zero_le
    calc bushOuterMeasure (X₁ \ F) A
        ≤ bushOuterMeasure (Xk k) A := bushOuterMeasure_anti hsub_Xk A
      _ ≤ bushOuterMeasure (Xk k) (Ak k) := (bushOuterMeasure (Xk k)).mono (iInter_subset Ak k)
      _ = 0 := hAk_bush k
  obtain ⟨G, hG_open, hG_vol, hG_inf⟩ :=
    (tildeBushOuterMeasure_eq_zero_iff hX₁_inf hA_sub).mp hA_tilde ε hε
  refine ⟨G, hG_open, hG_vol, ?_⟩
  have hae_memA : ∀ᵐ p ∂(ν.restrict simPlane), p ∈ A := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_simPlane]
    have heq : {a | a ∉ A} ∩ simPlane = simPlane \ A := by
      ext p; simp [Set.mem_sdiff, and_comm]
    rw [heq]
    exact hA_null
  exact hae_memA.mono fun p hpA ↦
    (hG_inf p hpA).mono (inter_subset_inter_left G (image_mono hX₁_sub))

/-- Any planar set `A ⊆ ℝ × ℝ` with `μH[1] A = 0` satisfies `μ_Y(A) = 0` for every nonempty `Y`. -/
theorem bushOuterMeasure_eq_zero_of_hausdorffMeasure_one_eq_zero {Y : Set ℝ} (hY : Y.Nonempty)
    {A : Set (ℝ × ℝ)} (hA : μH[(1 : ℝ)] A = 0) : bushOuterMeasure Y A = 0 := by
  obtain ⟨y₀, hy₀⟩ := hY
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  let c : ℝ := 1 + |y₀|
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := (ε : ℝ) / (2 * c)
  have hδ_pos : 0 < δ := by positivity
  have hH_lt : μH[(1 : ℝ)] A < ENNReal.ofReal δ := hA ▸ ENNReal.ofReal_pos.mpr hδ_pos
  rw [Measure.hausdorffMeasure_apply] at hH_lt
  have hlt1 : ⨅ (t : ℕ → Set (ℝ × ℝ)) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ) < ENNReal.ofReal δ :=
    lt_of_le_of_lt
      (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
        ⨅ (t : ℕ → Set (ℝ × ℝ)) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
          ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) 1 zero_lt_one)
      hH_lt
  obtain ⟨t, ht_cov, ht_diam, ht_sum⟩ := by
    simpa only [iInf_lt_iff, exists_prop] using hlt1
  let B : ℕ → Set (ℝ × ℝ) := fun n ↦ t n ∩ A
  have hB_sub : A ⊆ ⋃ n, B n := fun p hp ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ht_cov hp)
    exact mem_iUnion.mpr ⟨n, hn, hp⟩
  let s : ℕ → Set ℝ := fun n ↦ (fun p : ℝ × ℝ ↦ p.1 + p.2 * y₀) '' B n
  have hs_cov : A ⊆ lineBush Y (⋃ n, s n) := fun p hp ↦ by
    obtain ⟨n, hpB⟩ := mem_iUnion.mp (hB_sub hp)
    exact mem_lineBush_iff.mpr ⟨p.1 + p.2 * y₀, ⟨y₀, hy₀, rfl⟩,
      mem_iUnion.mpr ⟨n, p, hpB, rfl⟩⟩
  have hs_vol : ∀ n : ℕ, volume (s n) ≤ ENNReal.ofReal (2 * c) *
      (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) := fun n ↦ by
    by_cases hn : (B n).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hn
      have htne : (t n).Nonempty := ⟨p₀, hp₀.1⟩
      have hdiam_fin : Metric.ediam (t n) ≠ ⊤ := ((ht_diam n).trans_lt ENNReal.one_lt_top).ne
      let r : ℝ := (Metric.ediam (t n)).toReal
      have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
      have hr_eq : ENNReal.ofReal r = Metric.ediam (t n) := ENNReal.ofReal_toReal hdiam_fin
      have hs_sub : s n ⊆ Set.Icc ((p₀.1 + p₀.2 * y₀) - c * r) ((p₀.1 + p₀.2 * y₀) + c * r) := by
        rintro _ ⟨q, hqB, rfl⟩
        have hqp : dist q p₀ ≤ r := by
          have hed : edist q p₀ ≤ Metric.ediam (t n) := Metric.edist_le_ediam_of_mem hqB.1 hp₀.1
          rw [edist_dist, ← hr_eq] at hed
          exact (ENNReal.ofReal_le_ofReal_iff hr_nonneg).mp hed
        have h1 : |q.1 - p₀.1| ≤ r :=
          (Real.dist_eq q.1 p₀.1 ▸ le_max_left (dist q.1 p₀.1) (dist q.2 p₀.2)).trans hqp
        have h2 : |q.2 - p₀.2| ≤ r :=
          (Real.dist_eq q.2 p₀.2 ▸ le_max_right (dist q.1 p₀.1) (dist q.2 p₀.2)).trans hqp
        have hdiff : |(q.1 + q.2 * y₀) - (p₀.1 + p₀.2 * y₀)| ≤ c * r := by
          calc |(q.1 + q.2 * y₀) - (p₀.1 + p₀.2 * y₀)|
              = |(q.1 - p₀.1) + (q.2 - p₀.2) * y₀| := by ring_nf
            _ ≤ |q.1 - p₀.1| + |q.2 - p₀.2| * |y₀| :=
                (abs_add_le _ _).trans (by rw [abs_mul])
            _ ≤ r + r * |y₀| := by gcongr
            _ = c * r := by dsimp [c]; ring
        exact ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩
      calc volume (s n)
          ≤ volume (Set.Icc ((p₀.1 + p₀.2 * y₀) - c * r) ((p₀.1 + p₀.2 * y₀) + c * r)) :=
              measure_mono hs_sub
        _ = ENNReal.ofReal (2 * c * r) := by rw [Real.volume_Icc]; ring_nf
        _ = ENNReal.ofReal (2 * c) * Metric.ediam (t n) := by
            rw [ENNReal.ofReal_mul (by positivity), hr_eq]
        _ = ENNReal.ofReal (2 * c) * (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) := by
            simp [htne, ENNReal.rpow_one]
    · rw [not_nonempty_iff_eq_empty] at hn
      simp [s, hn]
  calc bushOuterMeasure Y A
      ≤ volume (⋃ n, s n) := bushOuterMeasure_le_of_subset_lineBush hs_cov
    _ ≤ ∑' n, volume (s n) := measure_iUnion_le s
    _ ≤ ∑' n, ENNReal.ofReal (2 * c) * (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) :=
        tsum_le_tsum hs_vol
    _ = ENNReal.ofReal (2 * c) * ∑' n, (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (2 * c) * ENNReal.ofReal δ :=
        mul_le_mul_of_nonneg_left ht_sum.le zero_le
    _ = (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have heq : (2 * c) * δ = (ε : ℝ) := by dsimp [δ]; field_simp [hc_pos.ne']
        rw [heq, ENNReal.ofReal_coe_nnreal]

/-- If `X ⊆ ℝ` is not linearly bounded locally finite and `B ⊆ simPlane` has `σ`-finite
1-dimensional Hausdorff measure, then for every `ε > 0` there exists an open set `G ⊆ ℝ` with
`volume G < ENNReal.ofReal ε` such that `(a + b * X) ∩ G` is infinite for every `(a, b) ∈ B`. -/
theorem exists_isOpen_forall_infinite_inter_of_hausdorffMeasure {X : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) {B : Set (ℝ × ℝ)} (hB_sub : B ⊆ simPlane)
    (hB_sig : ∃ B_n : ℕ → Set (ℝ × ℝ), B = ⋃ n : ℕ, B_n n ∧ ∀ n, μH[(1 : ℝ)] (B_n n) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
      ∀ p ∈ B, ((fun x ↦ p.1 + p.2 * x) '' X ∩ G).Infinite := by
  classical
  obtain ⟨X₁, hX₁_sub, hX₁_count, hX₁_not⟩ := exists_countable_not_linearlyBounded_subset hX
  have hX₁_inf : X₁.Infinite := fun hfin ↦
    hX₁_not (IsLinearlyBoundedLocallyFinite.of_finite hfin)
  obtain ⟨u, hu_range⟩ := hX₁_count.exists_eq_range hX₁_inf.nonempty
  let K : ℕ → Set ℝ := fun k ↦ u '' {i : ℕ | i < k}
  let Xk : ℕ → Set ℝ := fun k ↦ X₁ \ K k
  have hXk_not : ∀ k : ℕ, ¬ IsLinearlyBoundedLocallyFinite (Xk k) := fun k ↦
    not_isLinearlyBoundedLocallyFinite_sdiff_of_finite hX₁_not ((Set.finite_lt_nat k).image u)
  have hXk_ne : ∀ k : ℕ, (Xk k).Nonempty := fun k ↦ by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hXk_not k (hemp ▸ IsLinearlyBoundedLocallyFinite.of_finite finite_empty)
  obtain ⟨B_n, hB_eq, hBn_fin⟩ := hB_sig
  subst hB_eq
  let μn : ℕ → Measure (ℝ × ℝ) := fun n ↦ (μH[(1 : ℝ)]).restrict (B_n n)
  let ν : Measure (ℝ × ℝ) := Measure.sum fun n ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹) • μn n
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.sum_apply_of_countable]
    have hterm_le : ∀ n : ℕ,
        (((2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹) • μn n) Set.univ ≤
          (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun n ↦ by
      simp only [smul_apply, smul_eq_mul]
      rw [mul_assoc, mul_comm _ (μn n Set.univ)]
      refine mul_le_of_le_one_right zero_le ?_
      exact (mul_le_mul_of_nonneg_right le_self_add zero_le).trans
        (ENNReal.mul_inv_le_one _)
    have hgeom : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) < ⊤ := by
      have : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
        simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      rw [this]; exact ENNReal.one_lt_top
    exact (tsum_le_tsum hterm_le).trans_lt hgeom
  have hB_tilde : tildeBushOuterMeasure X₁ (⋃ n, B_n n) = 0 := by
    have hAk : ∀ k : ℕ, ∃ Ak : Set (ℝ × ℝ),
        Ak ⊆ simPlane ∧ ν (simPlane \ Ak) = 0 ∧ bushOuterMeasure (Xk k) Ak = 0 := fun k ↦
      exists_subset_simPlane_measure_sdiff_eq_zero_and_bushOuterMeasure (hXk_not k) ν
    choose Ak hAk_sub hAk_null hAk_bush using hAk
    have hH_sdiff_zero : ∀ k n : ℕ, μH[(1 : ℝ)] (B_n n \ Ak k) = 0 := fun k n ↦ by
      have hν_zero : ν (B_n n \ Ak k) = 0 :=
        measure_mono_null (sdiff_subset_sdiff_left fun p hp ↦ hB_sub (mem_iUnion.mpr ⟨n, hp⟩))
          (hAk_null k)
      have hterm0 :
          (((2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹) • μn n) (B_n n \ Ak k) = 0 := by
        have hle := Measure.le_sum (fun m ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1) *
          (μn m Set.univ + 1)⁻¹) • μn m) n (B_n n \ Ak k)
        exact nonpos_iff_eq_zero.mp (hle.trans hν_zero.le)
      have hc0 : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μn n Set.univ + 1)⁻¹ ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))) ?_
        refine ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨?_, by norm_num⟩)
        simpa [μn, Measure.restrict_apply_univ] using (hBn_fin n).ne
      simp only [smul_apply, smul_eq_mul, mul_eq_zero, hc0, false_or] at hterm0
      have hinter0 := Measure.measure_inter_eq_zero_of_restrict hterm0
      simpa [Set.inter_eq_left.mpr sdiff_subset] using hinter0
    have hbush_Xk : ∀ k : ℕ, bushOuterMeasure (Xk k) (⋃ n, B_n n) = 0 := fun k ↦ by
      refine le_antisymm ?_ zero_le
      calc bushOuterMeasure (Xk k) (⋃ n, B_n n)
          ≤ bushOuterMeasure (Xk k) (Ak k ∪ ⋃ n, (B_n n \ Ak k)) :=
            (bushOuterMeasure (Xk k)).mono fun p hp ↦ by
              by_cases hpAk : p ∈ Ak k
              · exact Or.inl hpAk
              · obtain ⟨n, hpn⟩ := mem_iUnion.mp hp
                exact Or.inr (mem_iUnion.mpr ⟨n, hpn, hpAk⟩)
        _ ≤ bushOuterMeasure (Xk k) (Ak k) +
              ∑' n : ℕ, bushOuterMeasure (Xk k) (B_n n \ Ak k) :=
            (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _)
        _ = 0 := by
            rw [hAk_bush k, zero_add]
            exact tsum_eq_zero_iff.mpr fun n ↦
              bushOuterMeasure_eq_zero_of_hausdorffMeasure_one_eq_zero (hXk_ne k)
                (hH_sdiff_zero k n)
    rw [tildeBushOuterMeasure_apply, ENNReal.iSup_eq_zero]
    intro F
    rw [ENNReal.iSup_eq_zero]
    rintro ⟨hFX₁, hFfin⟩
    have hF_sub_range : F ⊆ Set.range u := hFX₁.trans hu_range.subset
    let k : ℕ := hFfin.toFinset.sup (fun y ↦ if h : y ∈ Set.range u then h.choose else 0) + 1
    have hFK : F ⊆ K k := by
      intro y hy
      have hyu : y ∈ Set.range u := hF_sub_range hy
      refine ⟨hyu.choose, ?_, hyu.choose_spec⟩
      have hle := Finset.le_sup
        (f := fun y ↦ if h : y ∈ Set.range u then h.choose else 0) (hFfin.mem_toFinset.mpr hy)
      have hEq : (if h : y ∈ Set.range u then h.choose else 0) = hyu.choose := dite_eq_left hyu
      rw [hEq] at hle
      exact Nat.lt_succ_of_le hle
    have hsub_Xk : Xk k ⊆ X₁ \ F := sdiff_subset_sdiff_right hFK
    refine le_antisymm ?_ zero_le
    calc bushOuterMeasure (X₁ \ F) (⋃ n, B_n n)
        ≤ bushOuterMeasure (Xk k) (⋃ n, B_n n) := bushOuterMeasure_anti hsub_Xk _
      _ = 0 := hbush_Xk k
  obtain ⟨G, hG_open, hG_vol, hG_inf⟩ :=
    (tildeBushOuterMeasure_eq_zero_iff hX₁_inf hB_sub).mp hB_tilde ε hε
  exact ⟨G, hG_open, hG_vol, fun p hp ↦
    (hG_inf p hp).mono (inter_subset_inter_left G (image_mono hX₁_sub))⟩

end Papers.arxiv_1512_05607

end
