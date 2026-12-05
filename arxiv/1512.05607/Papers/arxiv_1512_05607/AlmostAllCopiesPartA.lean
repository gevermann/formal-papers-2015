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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1512_05607.AlmostAllCopiesDichotomy

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Strong Universality Dichotomy and Concrete Benchmarks (Section 3, Part III)

This module proves Part (a) of the Section 3 dichotomy theorem in Miroslav Chlebík, *On the
Erdős similarity problem* (`arXiv:1512.05607v1`), assembles the complete Section 3 Strong
Universality Dichotomy Theorem (Theorem 7), and verifies concrete infinite benchmarks from
Section 1, under standard Lean axioms.

For a linearly bounded locally finite set $X \subseteq \mathbb{R}$, we prove a linear volume
estimate on $[-1, 1] \times [1, 2]$ for the line bush of any measurable $G \subseteq \mathbb{R}$
of finite measure:
$$
\mathrm{vol}\bigl(\mathcal{L}(X, G) \cap ([-1, 1] \times [1, 2])\bigr)
\le C M \mathrm{vol}(G).
$$
Shifting by $2k$ along the $a$-axis yields an explicit threshold $\varepsilon > 0$ such that
$\{(a, b) \in \mathbb{R} \times [1, 2] : a + b X \subseteq G^c\}$ has infinite planar measure
whenever $\mathrm{vol}(G) < \varepsilon$, and scaling gives `IsStronglyUniversalFiniteCompl`.
Combined with Theorem 12 from `AlmostAllCopiesDichotomy`, this yields the full dichotomy theorem
and the iff equivalence `IsStronglyUniversalFiniteCompl X ↔ IsLinearlyBoundedLocallyFinite X`.

## Main declarations

* `Papers.arxiv_1512_05607.exists_eps_infinite_measure_strip_of_isLinearlyBoundedLocallyFinite`:
  Part (a) quantitative strip theorem on $\mathbb{R} \times [1, 2]$.
* `Papers.arxiv_1512_05607.isStronglyUniversalFiniteCompl_of_isLinearlyBoundedLocallyFinite`:
  Part (a) strong universality modulo similarities with respect to finite-measure complements.
* `Papers.arxiv_1512_05607.dichotomy_strongUniversality`,
  `Papers.arxiv_1512_05607.isStronglyUniversalFiniteCompl_iff_isLinearlyBoundedLocallyFinite`:
  the complete Section 3 Strong Universality Dichotomy Theorem (Theorem 7).
* `Papers.arxiv_1512_05607.isLinearlyBoundedLocallyFinite_natRange`,
  `Papers.arxiv_1512_05607.not_isStronglyUniversalFiniteCompl_Icc_zero_one`:
  Section 1 benchmarks on `Set.range (fun n : ℕ ↦ (n : ℝ))` and `Set.Icc (0 : ℝ) 1`.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 3, lines 478–520, and Section 1,
line 137):
* Theorem 7 (Dichotomy Theorem, lines 478–520):
  `exists_eps_infinite_measure_strip_of_isLinearlyBoundedLocallyFinite`,
  `isStronglyUniversalFiniteCompl_of_isLinearlyBoundedLocallyFinite`,
  `dichotomy_strongUniversality`,
  `isStronglyUniversalFiniteCompl_iff_isLinearlyBoundedLocallyFinite`.
* Section 1 benchmarks (line 137):
  `isLinearlyBoundedLocallyFinite_natRange`, `not_isStronglyUniversalFiniteCompl_Icc_zero_one`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1512_05607

/-! ### Part (a) of the Dichotomy Theorem: linear volume bound on `[-1, 1] × [1, 2]` -/

private lemma lineBush_single_inter_rect_volume_le (x d δ : ℝ) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    volume (lineBush {x} (Set.Ioo d (d + δ)) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (if (d - 1) / 2 < x ∧ x < d + 1 + δ then 12 * δ / d else 0) := by
  by_cases hx : (d - 1) / 2 < x ∧ x < d + 1 + δ
  · rw [ite_eq_left hx]
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd_pos : 0 < d := by linarith
    let E : Set (ℝ × ℝ) :=
      lineBush {x} (Set.Ioo d (d + δ)) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)
    have hE_meas : MeasurableSet E :=
      (IsOpen.lineBush isOpen_Ioo {x}).measurableSet.inter
        (measurableSet_Icc.prod measurableSet_Icc)
    have hvol_eq : volume E =
        ∫⁻ a : ℝ in Set.Icc (-1 : ℝ) 1, volume {b : ℝ | (a, b) ∈ E} := by
      have hprod : volume E = ∫⁻ a : ℝ, volume {b : ℝ | (a, b) ∈ E} := by
        rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hE_meas]
        rfl
      rw [hprod]
      symm
      refine setLIntegral_eq_of_support_subset fun a ha ↦ ?_
      by_contra ha_not
      apply ha
      have hemp : {b : ℝ | (a, b) ∈ E} = ∅ := by
        ext b; simp only [E, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_empty_iff_false,
          iff_false, not_and]
        intro _ hmem _
        exact ha_not hmem
      simp [hemp]
    have hslice_le : ∀ a ∈ Set.Icc (-1 : ℝ) 1,
        volume {b : ℝ | (a, b) ∈ E} ≤ ENNReal.ofReal (δ / x) := fun a _ ↦ by
      have hsub : {b : ℝ | (a, b) ∈ E} ⊆ Set.Ioo ((d - a) / x) ((d + δ - a) / x) := by
        intro b hb
        have hmem := hb.1
        rw [mem_lineBush_iff] at hmem
        obtain ⟨z, ⟨w, hwx, hzw⟩, hz⟩ := hmem
        rw [mem_singleton_iff] at hwx; subst hwx
        have hzw' : z = a + b * w := hzw.symm
        rw [hzw'] at hz
        refine ⟨(div_lt_iff₀ hx_pos).mpr ?_, (lt_div_iff₀ hx_pos).mpr ?_⟩
        · linarith [hz.1]
        · linarith [hz.2]
      calc volume {b : ℝ | (a, b) ∈ E}
          ≤ volume (Set.Ioo ((d - a) / x) ((d + δ - a) / x)) := measure_mono hsub
        _ = ENNReal.ofReal ((d + δ - a) / x - (d - a) / x) := Real.volume_Ioo
        _ = ENNReal.ofReal (δ / x) := by
            have heq : (d + δ - a) / x - (d - a) / x = δ / x := by ring
            rw [heq]
    have hvol_le : volume E ≤ ENNReal.ofReal (2 * δ / x) := by
      rw [hvol_eq]
      calc ∫⁻ a in Set.Icc (-1 : ℝ) 1, volume {b : ℝ | (a, b) ∈ E}
          ≤ ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (δ / x) :=
            setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hslice_le)
        _ = ENNReal.ofReal (δ / x) * volume (Set.Icc (-1 : ℝ) 1) := setLIntegral_const _ _
        _ = ENNReal.ofReal (δ / x) * ENNReal.ofReal 2 := by
            rw [Real.volume_Icc]; norm_num
        _ = ENNReal.ofReal (2 * δ / x) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    refine hvol_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ hx_pos hd_pos]
    nlinarith [hx.1]
  · rw [ite_eq_right hx, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    have hemp : lineBush {x} (Set.Ioo d (d + δ)) ∩
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_inter_iff, mem_lineBush_iff, Set.Nonempty, mem_image, mem_singleton_iff,
        mem_Ioo, mem_prod, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hmem ha hb1 hb2
      rcases hmem with ⟨z, ⟨w, hw, hzw⟩, hzd⟩
      subst hw
      have hzw' : z = a + b * w := hzw.symm
      rw [hzw'] at hzd
      have ha1 : -1 ≤ a := ha.1
      have ha2 : a ≤ 1 := ha.2
      have hzd1 : d < a + b * w := hzd.1
      have hzd2 : a + b * w < d + δ := hzd.2
      have hbw_pos : 0 < b * w := by linarith
      have hw_pos : 0 < w := pos_of_mul_pos_right hbw_pos (by linarith)
      have hb_pos : (0 : ℝ) ≤ b := by linarith
      apply hx
      exact ⟨by nlinarith, by nlinarith⟩
    rw [hemp, measure_empty]

private lemma volume_lineBush_Ioo_inter_rect_le {X : Set ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hX : ∀ u : ℝ, 1 ≤ u →
      (X ∩ Set.Icc (-u) u).Finite ∧ ((X ∩ Set.Icc (-u) u).ncard : ℝ) ≤ M * u)
    (d δ : ℝ) (hd : 3 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    volume (lineBush X (Set.Ioo d (d + δ)) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (24 * M * δ) := by
  let u : ℝ := d + 1 + δ
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  obtain ⟨hfin, hcard⟩ := hX u hu1
  let F : Finset ℝ := hfin.toFinset.filter fun x ↦ (d - 1) / 2 < x
  have hsub : lineBush X (Set.Ioo d (d + δ)) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) ⊆
      ⋃ x ∈ F, lineBush {x} (Set.Ioo d (d + δ)) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) := by
    rintro ⟨a, b⟩ ⟨hmem, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    rw [mem_lineBush_iff] at hmem
    obtain ⟨z, ⟨x, hxX, hzx⟩, hzd⟩ := hmem
    have hx_low : (d - 1) / 2 < x := by nlinarith [hzd.1, hb1, hb2, ha2, hzx]
    have hx_high : x < d + 1 + δ := by nlinarith [hzd.2, hb1, ha1, hzx]
    have hx_u : x ∈ X ∩ Set.Icc (-u) u := ⟨hxX, by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hx_u, hx_low⟩
    refine mem_biUnion hxF ⟨mem_lineBush_iff.mpr ⟨z, ⟨x, rfl, hzx⟩, hzd⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  have hF_card : (F.card : ℝ) ≤ 2 * M * d := by
    have hle1 : F.card ≤ (X ∩ Set.Icc (-u) u).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hle2 : (F.card : ℝ) ≤ M * u := (Nat.cast_le.mpr hle1).trans hcard
    have hu_le : u ≤ 2 * d := by dsimp [u]; linarith
    exact hle2.trans ((mul_le_mul_of_nonneg_left hu_le hM0).trans_eq (by ring))
  have hterm : ∀ x ∈ F,
      volume (lineBush {x} (Set.Ioo d (d + δ)) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
        ENNReal.ofReal (12 * δ / d) := by
    intro x hxF
    have hx_low : (d - 1) / 2 < x := (Finset.mem_filter.mp hxF).2
    by_cases hx_high : x < d + 1 + δ
    · exact (lineBush_single_inter_rect_volume_le x d δ hd hδ0 hδ1).trans
        (by rw [ite_eq_left ⟨hx_low, hx_high⟩])
    · refine (lineBush_single_inter_rect_volume_le x d δ hd hδ0 hδ1).trans ?_
      rw [ite_eq_right (fun h ↦ hx_high h.2), ENNReal.ofReal_zero]
      exact zero_le
  calc volume (lineBush X (Set.Ioo d (d + δ)) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
      ≤ volume (⋃ x ∈ F, lineBush {x} (Set.Ioo d (d + δ)) ∩
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := measure_mono hsub
    _ ≤ ∑ x ∈ F, volume (lineBush {x} (Set.Ioo d (d + δ)) ∩
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := measure_biUnion_finset_le F _
    _ ≤ ∑ _x ∈ F, ENNReal.ofReal (12 * δ / d) := Finset.sum_le_sum hterm
    _ = F.card * ENNReal.ofReal (12 * δ / d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((F.card : ℝ) * (12 * δ / d)) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (24 * M * δ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hd_pos : 0 < d := by linarith
        calc (F.card : ℝ) * (12 * δ / d) ≤ (2 * M * d) * (12 * δ / d) :=
              mul_le_mul_of_nonneg_right hF_card (by positivity)
          _ = 24 * M * δ := by field_simp [hd_pos.ne']; ring

private lemma volume_lineBush_Icc_inter_rect_le {X : Set ℝ} {M : ℝ} (_hM0 : 0 ≤ M)
    (hX : ∀ u : ℝ, 1 ≤ u →
      (X ∩ Set.Icc (-u) u).Finite ∧ ((X ∩ Set.Icc (-u) u).ncard : ℝ) ≤ M * u)
    {G : Set ℝ} (hG_sub : G ⊆ Set.Icc (-4 : ℝ) 4) :
    volume (lineBush X G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (6 * M) * volume G := by
  obtain ⟨hfin, hcard⟩ := hX 6 (by norm_num)
  let F : Finset ℝ := hfin.toFinset
  have hsub : lineBush X G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) ⊆
      ⋃ x ∈ F, lineBush {x} G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) := by
    rintro ⟨a, b⟩ ⟨hmem, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    rw [mem_lineBush_iff] at hmem
    obtain ⟨z, ⟨x, hxX, hzx⟩, hzG⟩ := hmem
    obtain ⟨hz1, hz2⟩ := hG_sub hzG
    have hx6 : x ∈ X ∩ Set.Icc (-6 : ℝ) 6 := ⟨hxX, by nlinarith, by nlinarith⟩
    refine mem_biUnion (hfin.mem_toFinset.mpr hx6)
      ⟨mem_lineBush_iff.mpr ⟨z, ⟨x, rfl, hzx⟩, hzG⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  have hterm : ∀ x ∈ F,
      volume (lineBush {x} G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤ volume G := by
    intro x _
    calc volume (lineBush {x} G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
        ≤ volume (lineBush {x} (toMeasurable volume G) ∩
            (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) :=
          measure_mono
            (inter_subset_inter_left _ (lineBush_mono_right {x} (subset_toMeasurable _ _)))
      _ ≤ volume G := by
          let T := toMeasurable volume G
          have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume G
          let ET : Set (ℝ × ℝ) := lineBush {x} T ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)
          have hET_meas : MeasurableSet ET := by
            have heq : ET = ((fun p : ℝ × ℝ ↦ p.1 + p.2 * x) ⁻¹' T) ∩
                (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) := by
              ext p; simp [ET, mem_lineBush_iff]
            rw [heq]
            exact (hT_meas.preimage (Continuous.measurable (by fun_prop))).inter
              (measurableSet_Icc.prod measurableSet_Icc)
          have hvol_eq : volume ET =
              ∫⁻ b : ℝ in Set.Icc (1 : ℝ) 2, volume {a : ℝ | (a, b) ∈ ET} := by
            have hswap : volume ET = ∫⁻ b : ℝ, volume {a : ℝ | (a, b) ∈ ET} := by
              rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply_symm hET_meas]
              rfl
            rw [hswap]
            symm
            refine setLIntegral_eq_of_support_subset fun b hb ↦ ?_
            by_contra hb_not
            apply hb
            have hemp : {a : ℝ | (a, b) ∈ ET} = ∅ := by
              ext a; simp only [ET, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_empty_iff_false,
                iff_false, not_and]
              intro _ _ hmem
              exact hb_not hmem
            simp [hemp]
          have hslice : ∀ b ∈ Set.Icc (1 : ℝ) 2, volume {a : ℝ | (a, b) ∈ ET} ≤ volume G := by
            intro b _
            have hsubT : {a : ℝ | (a, b) ∈ ET} ⊆ (fun a ↦ a + b * x) ⁻¹' T := by
              intro a ha
              have hmem := ha.1
              rw [mem_lineBush_iff] at hmem
              obtain ⟨z, ⟨_, hxeq, rfl⟩, hzT⟩ := hmem
              rw [mem_singleton_iff] at hxeq; subst hxeq
              exact hzT
            calc volume {a : ℝ | (a, b) ∈ ET}
                ≤ volume ((fun a ↦ a + b * x) ⁻¹' T) := measure_mono hsubT
              _ = volume T := by simp
              _ = volume G := measure_toMeasurable G
          rw [hvol_eq]
          calc ∫⁻ b in Set.Icc (1 : ℝ) 2, volume {a : ℝ | (a, b) ∈ ET}
              ≤ ∫⁻ _ in Set.Icc (1 : ℝ) 2, volume G :=
                setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hslice)
            _ = volume G * volume (Set.Icc (1 : ℝ) 2) := setLIntegral_const _ _
            _ = volume G := by rw [Real.volume_Icc]; norm_num
  calc volume (lineBush X G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
      ≤ volume (⋃ x ∈ F, lineBush {x} G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ F, volume (lineBush {x} G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) :=
        measure_biUnion_finset_le F _
    _ ≤ ∑ _x ∈ F, volume G := Finset.sum_le_sum hterm
    _ = F.card * volume G := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (F.card : ℝ) * volume G := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (6 * M) * volume G := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        have hF_le : (F.card : ℝ) = ((X ∩ Set.Icc (-6 : ℝ) 6).ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card _ hfin]
        rw [hF_le]
        exact hcard.trans (by ring_nf; rfl)

private lemma exists_isOpen_cover_ray_unitIntervals {U : Set ℝ} (hU : IsOpen U)
    (hU_sub : U ⊆ Set.Ioi 3) (hU_fin : volume U < ⊤) :
    ∃ (N : ℕ → ℝ × ℝ),
      (∀ n, 3 ≤ (N n).1 ∧ ((N n).1 < (N n).2 ∨ (N n).1 = (N n).2) ∧ (N n).2 - (N n).1 ≤ 1) ∧
      U ⊆ ⋃ n : ℕ, Set.Ioo (N n).1 (N n).2 ∧
      ∑' n : ℕ, ENNReal.ofReal ((N n).2 - (N n).1) ≤ 2 * volume U := by
  classical
  have hcomp_open : ∀ x ∈ U, IsOpen (Set.ordConnectedComponent U x) := fun x hx ↦ by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y (ordConnectedComponent_subset hy)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds y hδ) fun z hz ↦ ?_
    refine mem_ordConnectedComponent_trans hy ?_
    rw [mem_ordConnectedComponent]
    intro w hw
    apply hball
    rw [Metric.mem_ball, Real.dist_eq] at hz ⊢
    have hzab := abs_lt.mp hz
    rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcomp_eq_Ioo : ∀ x ∈ U, ∃ a b : ℝ,
      3 ≤ a ∧ a < b ∧ Set.ordConnectedComponent U x = Set.Ioo a b := fun x hx ↦ by
    let J := Set.ordConnectedComponent U x
    have hJU : J ⊆ U := ordConnectedComponent_subset
    have hJne : J.Nonempty := ⟨x, self_mem_ordConnectedComponent.mpr hx⟩
    have hJopen : IsOpen J := hcomp_open x hx
    have hJconn : OrdConnected J := inferInstance
    have hbdd_below : BddBelow J := ⟨3, fun y hy ↦ (hU_sub (hJU hy)).le⟩
    let a := sInf J
    have ha3 : 3 ≤ a := le_csInf hJne fun y hy ↦ (hU_sub (hJU hy)).le
    have ha_not : a ∉ J := fun haJ ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJopen a haJ
      have hmem : a - δ / 2 ∈ J := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring,
          abs_of_neg (by linarith)]
        linarith)
      exact not_lt_of_ge (csInf_le hbdd_below hmem) (by linarith)
    have hbdd_above : BddAbove J := by
      by_contra hnot
      have hIoi : Set.Ioi a ⊆ J := fun y hy ↦ by
        obtain ⟨w, hwJ, hwa⟩ := exists_lt_of_csInf_lt hJne hy
        obtain ⟨z, hzJ, hyz⟩ := not_bddAbove_iff.mp hnot y
        exact hJconn.out hwJ hzJ ⟨hwa.le, hyz.le⟩
      have htop : volume J = ⊤ :=
        top_unique ((Real.volume_Ioi (a := a)).symm.trans_le (measure_mono hIoi))
      exact hU_fin.ne (top_unique (htop ▸ measure_mono hJU))
    let b := sSup J
    have hb_not : b ∉ J := fun hbJ ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJopen b hbJ
      have hmem : b + δ / 2 ∈ J := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show b + δ / 2 - b = δ / 2 by ring,
          abs_of_pos (by linarith)]
        linarith)
      exact not_lt_of_ge (le_csSup hbdd_above hmem) (by linarith)
    have hx_mem : x ∈ J := self_mem_ordConnectedComponent.mpr hx
    have hax : a < x := lt_of_le_of_ne (csInf_le hbdd_below hx_mem) (fun h ↦ ha_not (h ▸ hx_mem))
    have hxb : x < b := lt_of_le_of_ne (le_csSup hbdd_above hx_mem) (fun h ↦ hb_not (h ▸ hx_mem))
    refine ⟨a, b, ha3, hax.trans hxb, ?_⟩
    ext y
    constructor
    · intro hyJ
      exact ⟨lt_of_le_of_ne (csInf_le hbdd_below hyJ) (fun h ↦ ha_not (h ▸ hyJ)),
        lt_of_le_of_ne (le_csSup hbdd_above hyJ) (fun h ↦ hb_not (h ▸ hyJ))⟩
    · rintro ⟨hay, hyb⟩
      obtain ⟨w, hwJ, hwa⟩ := exists_lt_of_csInf_lt hJne hay
      obtain ⟨z, hzJ, hzb⟩ := exists_lt_of_lt_csSup hJne hyb
      exact hJconn.out hwJ hzJ ⟨hwa.le, hzb.le⟩
  let 𝒞 : Set (Set ℝ) := Set.ordConnectedComponent U '' U
  have h𝒞_disj : 𝒞.PairwiseDisjoint id := by
    rintro J₁ ⟨x₁, _, rfl⟩ J₂ ⟨x₂, _, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro y ⟨hy₁, hy₂⟩
    apply hne
    change y ∈ Set.ordConnectedComponent U x₁ at hy₁
    change y ∈ Set.ordConnectedComponent U x₂ at hy₂
    have hy₁' : x₁ ∈ Set.ordConnectedComponent U y := mem_ordConnectedComponent_comm.mp hy₁
    have hy₂' : x₂ ∈ Set.ordConnectedComponent U y := mem_ordConnectedComponent_comm.mp hy₂
    exact (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hy₁')).symm.trans
      (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hy₂'))
  have h𝒞_count : 𝒞.Countable := by
    refine h𝒞_disj.countable_of_nonempty_interior fun J hJ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hJ
    change (interior (Set.ordConnectedComponent U x)).Nonempty
    rw [(hcomp_open x hx).interior_eq]
    exact ⟨x, self_mem_ordConnectedComponent.mpr hx⟩
  have h𝒞_cov : U = ⋃₀ 𝒞 := by
    ext x
    simp only [𝒞, mem_sUnion, mem_image, exists_exists_and_eq_and]
    exact ⟨fun hx ↦ ⟨x, hx, self_mem_ordConnectedComponent.mpr hx⟩,
      fun ⟨_, _, hy⟩ ↦ ordConnectedComponent_subset hy⟩
  let splitOpen : ℝ × ℝ → ℕ → ℝ × ℝ := fun (a, b) k ↦
    let N : ℕ := 2 * ⌈b - a⌉₊
    if k < N then (a + (k : ℝ) * ((b - a) / N), min b (a + ((k + 2 : ℕ) : ℝ) * ((b - a) / N)))
    else (3, 3)
  have hsplit_open : ∀ a b : ℝ, 3 ≤ a → a < b →
      (∀ k, 3 ≤ (splitOpen (a, b) k).1 ∧
        ((splitOpen (a, b) k).1 < (splitOpen (a, b) k).2 ∨
          (splitOpen (a, b) k).1 = (splitOpen (a, b) k).2) ∧
        (splitOpen (a, b) k).2 - (splitOpen (a, b) k).1 ≤ 1) ∧
      Set.Ioo a b ⊆ ⋃ k : ℕ, Set.Ioo (splitOpen (a, b) k).1 (splitOpen (a, b) k).2 ∧
      (∑' k : ℕ, ENNReal.ofReal ((splitOpen (a, b) k).2 - (splitOpen (a, b) k).1)) ≤
        2 * ENNReal.ofReal (b - a) := fun a b ha3 hab ↦ by
    let N : ℕ := 2 * ⌈b - a⌉₊
    have hN_pos : 0 < N := Nat.mul_pos two_pos (Nat.ceil_pos.mpr (sub_pos.mpr hab))
    have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hstep_pos : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) hN_real
    have hstep_le_half : (b - a) / N ≤ 1 / 2 := by
      have hceil : b - a ≤ (⌈b - a⌉₊ : ℝ) := Nat.le_ceil (b - a)
      have hN_eq : (N : ℝ) = 2 * (⌈b - a⌉₊ : ℝ) := by dsimp [N]; push_cast; ring
      rw [hN_eq, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    refine ⟨fun k ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · dsimp only [splitOpen]
      split_ifs with hlt
      · refine ⟨?_, Or.inl (lt_min ?_ ?_), ?_⟩
        · have hnonneg : (0 : ℝ) ≤ (k : ℝ) * ((b - a) / N) := by positivity
          change 3 ≤ a + (k : ℝ) * ((b - a) / N)
          linarith
        · have hkN : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt
          have h1 : (k : ℝ) * ((b - a) / N) < (N : ℝ) * ((b - a) / N) :=
            mul_lt_mul_of_pos_right hkN hstep_pos
          have h2 : (N : ℝ) * ((b - a) / N) = b - a := by field_simp [hN_real.ne']
          change a + (k : ℝ) * ((b - a) / N) < b
          linarith
        · change a + (k : ℝ) * ((b - a) / N) < a + ((k + 2 : ℕ) : ℝ) * ((b - a) / N)
          push_cast; nlinarith
        · refine (sub_le_sub_right (min_le_right _ _) _).trans ?_
          have heq : a + ((k + 2 : ℕ) : ℝ) * ((b - a) / N) - (a + (k : ℝ) * ((b - a) / N)) =
              2 * ((b - a) / N) := by push_cast; ring
          change a + ((k + 2 : ℕ) : ℝ) * ((b - a) / N) - (a + (k : ℝ) * ((b - a) / N)) ≤ 1
          linarith
      · exact ⟨le_rfl, Or.inr rfl, by norm_num⟩
    · let t : ℝ := (x - a) / ((b - a) / N)
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hx.1) hstep_pos
      have ht_lt : t < N := by
        dsimp [t]; rw [div_lt_iff₀ hstep_pos]
        have heq : (N : ℝ) * ((b - a) / N) = b - a := by field_simp [hN_real.ne']
        linarith [hx.2]
      by_cases ht1 : t ≤ 1
      · refine mem_iUnion.mpr ⟨0, ?_⟩
        dsimp only [splitOpen]; rw [ite_eq_left hN_pos]
        refine ⟨by simpa using hx.1, lt_min hx.2 ?_⟩
        have : x - a ≤ (b - a) / N := by
          dsimp [t] at ht1
          rwa [div_le_one hstep_pos] at ht1
        simp only [zero_add, Nat.cast_ofNat]
        change x < a + 2 * ((b - a) / N)
        linarith
      · push Not at ht1
        let k : ℕ := ⌈t⌉₊ - 1
        have hceil_ge2 : 2 ≤ ⌈t⌉₊ := by
          rw [← Nat.lt_iff_add_one_le, Nat.lt_ceil, Nat.cast_one]
          exact ht1
        have hk_lt_t : (k : ℝ) < t := by
          have hlt_ceil : (⌈t⌉₊ : ℝ) - 1 < t := by
            have := Nat.ceil_lt_add_one ht_pos.le
            linarith
          dsimp [k]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hlt_ceil
        have ht_le_k2 : t < (k + 2 : ℕ) := by
          have hk1 : (k + 1 : ℕ) = ⌈t⌉₊ := Nat.sub_add_cancel (by omega)
          have hle_ceil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
          have : (k + 1 : ℕ) < (k + 2 : ℕ) := by omega
          exact hle_ceil.trans_lt (by rw [← hk1]; exact_mod_cast this)
        have hkN : k < N := by
          rw [← Nat.cast_lt (α := ℝ)]
          exact hk_lt_t.trans ht_lt
        refine mem_iUnion.mpr ⟨k, ?_⟩
        dsimp only [splitOpen]; rw [ite_eq_left hkN]
        refine ⟨?_, lt_min hx.2 ?_⟩
        · have hmul := mul_lt_mul_of_pos_right hk_lt_t hstep_pos
          dsimp [t] at hmul; rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
          change a + (k : ℝ) * ((b - a) / N) < x
          linarith
        · have hmul := mul_lt_mul_of_pos_right ht_le_k2 hstep_pos
          dsimp [t] at hmul; rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
          change x < a + ((k + 2 : ℕ) : ℝ) * ((b - a) / N)
          linarith
    · have hsum_fin : ∀ k : ℕ, k ∉ Finset.range N →
          ENNReal.ofReal ((splitOpen (a, b) k).2 - (splitOpen (a, b) k).1) = 0 := fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        dsimp only [splitOpen]; rw [ite_eq_right hk.not_gt, sub_self, ENNReal.ofReal_zero]
      rw [tsum_eq_sum hsum_fin]
      have hterm_le : ∀ k ∈ Finset.range N,
          ENNReal.ofReal ((splitOpen (a, b) k).2 - (splitOpen (a, b) k).1) ≤
            ENNReal.ofReal (2 * ((b - a) / N)) := fun k hk ↦ by
        dsimp only [splitOpen]; rw [ite_eq_left (Finset.mem_range.mp hk)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (sub_le_sub_right (min_le_right _ _) _).trans_eq ?_
        change a + ((k + 2 : ℕ) : ℝ) * ((b - a) / N) - (a + (k : ℝ) * ((b - a) / N)) =
          2 * ((b - a) / N)
        push_cast; ring
      calc ∑ k ∈ Finset.range N,
            ENNReal.ofReal ((splitOpen (a, b) k).2 - (splitOpen (a, b) k).1)
          ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (2 * ((b - a) / N)) :=
            Finset.sum_le_sum hterm_le
        _ = N * ENNReal.ofReal (2 * ((b - a) / N)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal ((N : ℝ) * (2 * ((b - a) / N))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = 2 * ENNReal.ofReal (b - a) := by
            have heq : (N : ℝ) * (2 * ((b - a) / N)) = 2 * (b - a) := by
              field_simp [hN_real.ne']
            rw [heq, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have h𝒞_count_sub : Countable 𝒞 := h𝒞_count.to_subtype
  obtain ⟨e𝒞, he𝒞_inj⟩ := Countable.exists_injective_nat 𝒞
  let prodEquiv : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let fJ : 𝒞 → ℝ × ℝ := fun J ↦
    let x := J.2.choose
    ((hcomp_eq_Ioo x J.2.choose_spec.1).choose,
     (hcomp_eq_Ioo x J.2.choose_spec.1).choose_spec.choose)
  have hJ_eq : ∀ J : 𝒞, J.1 = Set.Ioo (fJ J).1 (fJ J).2 := fun J ↦
    J.2.choose_spec.2.symm.trans (hcomp_eq_Ioo _ J.2.choose_spec.1).choose_spec.choose_spec.2.2
  have hJ_lt : ∀ J : 𝒞, 3 ≤ (fJ J).1 ∧ (fJ J).1 < (fJ J).2 := fun J ↦
    ⟨(hcomp_eq_Ioo _ J.2.choose_spec.1).choose_spec.choose_spec.1,
     (hcomp_eq_Ioo _ J.2.choose_spec.1).choose_spec.choose_spec.2.1⟩
  let N : ℕ → ℝ × ℝ := fun n ↦
    let p := prodEquiv n
    if h : ∃ J : 𝒞, e𝒞 J = p.1 then splitOpen (fJ h.choose) p.2 else (3, 3)
  refine ⟨N, fun n ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · dsimp only [N]
    split_ifs with h
    · exact (hsplit_open (fJ h.choose).1 (fJ h.choose).2
        (hJ_lt h.choose).1 (hJ_lt h.choose).2).1 _
    · exact ⟨le_rfl, Or.inr rfl, by norm_num⟩
  · let J : 𝒞 := ⟨Set.ordConnectedComponent U y, ⟨y, hy, rfl⟩⟩
    have hyJ : y ∈ Set.Ioo (fJ J).1 (fJ J).2 := by
      rw [← hJ_eq J]
      exact self_mem_ordConnectedComponent.mpr hy
    have hcov := (hsplit_open (fJ J).1 (fJ J).2 (hJ_lt J).1 (hJ_lt J).2).2.1 hyJ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hcov
    let n : ℕ := prodEquiv.symm (e𝒞 J, k)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hn_eq : prodEquiv n = (e𝒞 J, k) := prodEquiv.apply_symm_apply _
    have hex : ∃ J' : 𝒞, e𝒞 J' = (prodEquiv n).1 := ⟨J, by rw [hn_eq]⟩
    have hJ_choose : hex.choose = J := he𝒞_inj (hex.choose_spec.trans (by rw [hn_eq]))
    dsimp only [N]
    rw [dite_eq_left hex, hJ_choose, hn_eq]
    exact hk
  · let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((N n).2 - (N n).1)
    let hfun : 𝒞 × ℕ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal ((splitOpen (fJ p.1) p.2).2 - (splitOpen (fJ p.1) p.2).1)
    let ιFun : 𝒞 × ℕ → ℕ := fun p ↦ prodEquiv.symm (e𝒞 p.1, p.2)
    have hι_inj : Function.Injective ιFun := fun p₁ p₂ hp ↦ by
      have hpair := prodEquiv.symm.injective hp
      exact Prod.ext (he𝒞_inj (Prod.mk.inj hpair).1) (Prod.mk.inj hpair).2
    let rfun : ℕ → ℝ≥0∞ := fun n ↦ if h : ∃ p : 𝒞 × ℕ, ιFun p = n then hfun h.choose else 0
    have hg_eq : ∀ n : ℕ, g n = rfun n := fun n ↦ by
      dsimp only [g, N, rfun]
      by_cases h1 : ∃ J : 𝒞, e𝒞 J = (prodEquiv n).1
      · have h2 : ∃ p : 𝒞 × ℕ, ιFun p = n :=
          ⟨(h1.choose, (prodEquiv n).2), by
            dsimp only [ιFun]; rw [h1.choose_spec, prodEquiv.symm_apply_apply]⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        have hpeq : prodEquiv n = (e𝒞 h2.choose.1, h2.choose.2) := by
          have hs := h2.choose_spec
          dsimp only [ιFun] at hs
          exact (Equiv.eq_symm_apply prodEquiv).mp hs.symm
        have hc : h1.choose = h2.choose.1 := he𝒞_inj (h1.choose_spec.trans (by rw [hpeq]))
        rw [hc, hpeq]
      · have h2 : ¬ ∃ p : 𝒞 × ℕ, ιFun p = n := by
          rintro ⟨p, hp⟩
          apply h1
          refine ⟨p.1, ?_⟩
          rw [← hp, prodEquiv.apply_symm_apply]
        rw [dite_eq_right h1, dite_eq_right h2, sub_self, ENNReal.ofReal_zero]
    have htsum_N_eq : (∑' n : ℕ, g n) ≤ ∑' p : 𝒞 × ℕ, hfun p := by
      have hle_ind : ∑' n : ℕ, g n = ∑' n : ℕ, (Set.range ιFun).indicator rfun n := by
        congr 1; ext n
        rw [hg_eq n]
        by_cases h : n ∈ Set.range ιFun
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]
          dsimp only [rfun]
          rw [dite_eq_right (fun ⟨p, hp⟩ ↦ h ⟨p, hp⟩)]
      rw [hle_ind, ← tsum_subtype (Set.range ιFun) rfun]
      let eRange : 𝒞 × ℕ ≃ Set.range ιFun := Equiv.ofBijective
        (fun p ↦ ⟨ιFun p, mem_range_self p⟩)
        ⟨fun p₁ p₂ hp ↦ hι_inj (Subtype.mk.inj hp), fun ⟨_, p, rfl⟩ ↦ ⟨p, rfl⟩⟩
      rw [← tsum_comp_eq_tsum_of_equiv eRange]
      refine le_of_eq (congr_arg tsum ?_)
      ext p
      have hex : ∃ q : 𝒞 × ℕ, ιFun q = (eRange p).1 := ⟨p, rfl⟩
      dsimp only [rfun]
      rw [dite_eq_left hex, hι_inj hex.choose_spec]
    have htsum_𝒞 : (∑' J : 𝒞, ENNReal.ofReal ((fJ J).2 - (fJ J).1)) = volume U := by
      have hvolJ : ∀ J : 𝒞, ENNReal.ofReal ((fJ J).2 - (fJ J).1) = volume J.1 := fun J ↦ by
        rw [hJ_eq J, Real.volume_Ioo]
      simp_rw [hvolJ]
      have hdisj : Pairwise (fun J₁ J₂ : 𝒞 ↦ Disjoint J₁.1 J₂.1) := fun J₁ J₂ hne ↦
        h𝒞_disj J₁.2 J₂.2 (Subtype.coe_ne_coe.mpr hne)
      have hU_eq : U = ⋃ J : 𝒞, J.1 := by rw [h𝒞_cov, sUnion_eq_iUnion]
      rw [hU_eq, measure_iUnion hdisj (fun J ↦ by rw [hJ_eq J]; exact measurableSet_Ioo)]
    calc ∑' n : ℕ, ENNReal.ofReal ((N n).2 - (N n).1)
        ≤ ∑' p : 𝒞 × ℕ, hfun p := htsum_N_eq
      _ = ∑' J : 𝒞, ∑' k : ℕ, hfun (J, k) := tsum_prod'
      _ ≤ ∑' J : 𝒞, (2 * ENNReal.ofReal ((fJ J).2 - (fJ J).1)) :=
          tsum_le_tsum fun J ↦
            (hsplit_open (fJ J).1 (fJ J).2 (hJ_lt J).1 (hJ_lt J).2).2.2
      _ = 2 * ∑' J : 𝒞, ENNReal.ofReal ((fJ J).2 - (fJ J).1) := ENNReal.tsum_mul_left
      _ = 2 * volume U := by rw [htsum_𝒞]

private lemma volume_lineBush_inter_rect_le {X : Set ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hX : ∀ u : ℝ, 1 ≤ u →
      (X ∩ Set.Icc (-u) u).Finite ∧ ((X ∩ Set.Icc (-u) u).ncard : ℝ) ≤ M * u)
    {G : Set ℝ} (hG_meas : MeasurableSet G) (hG_fin : volume G < ⊤) :
    volume (lineBush X G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (150 * M) * volume G := by
  let G₀ : Set ℝ := G ∩ Set.Icc (-4 : ℝ) 4
  let G₁ : Set ℝ := G ∩ Set.Ioi 3
  let G₂ : Set ℝ := (- ·) '' G ∩ Set.Ioi 3
  have hG_sub : G ⊆ G₀ ∪ G₁ ∪ ((- ·) '' G₂) := by
    intro z hz
    by_cases h4 : |z| ≤ 4
    · exact Or.inl (Or.inl ⟨hz, abs_le.mp h4⟩)
    · push Not at h4
      have hz0 : z ≠ 0 := fun h ↦ by simp only [h, abs_zero] at h4; linarith
      rcases lt_or_gt_of_ne hz0 with hz_neg | hz_pos
      · refine Or.inr ⟨-z, ⟨⟨z, hz, rfl⟩, ?_⟩, neg_neg z⟩
        have hneg_gt : 4 < -z := by rwa [abs_of_neg hz_neg] at h4
        change 3 < -z; linarith
      · refine Or.inl (Or.inr ⟨hz, ?_⟩)
        have hpos_gt : 4 < z := by rwa [abs_of_pos hz_pos] at h4
        change 3 < z; linarith
  have hG₀_le : volume (lineBush X G₀ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (6 * M) * volume G := by
    calc volume (lineBush X G₀ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
        ≤ ENNReal.ofReal (6 * M) * volume G₀ :=
          volume_lineBush_Icc_inter_rect_le hM0 hX inter_subset_right
      _ ≤ ENNReal.ofReal (6 * M) * volume G :=
          mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le
  have hray : ∀ (Y : Set ℝ), (∀ u : ℝ, 1 ≤ u →
      (Y ∩ Set.Icc (-u) u).Finite ∧ ((Y ∩ Set.Icc (-u) u).ncard : ℝ) ≤ M * u) →
      ∀ (H : Set ℝ), MeasurableSet H → H ⊆ Set.Ioi 3 → volume H < ⊤ →
      ∀ r : ℝ≥0∞, volume H < r →
      volume (lineBush Y H ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
        ENNReal.ofReal (48 * M) * r := by
    intro Y hY H _ hH_sub hH_fin r hr
    obtain ⟨U, hHU, hU_open, hU_lt⟩ := H.exists_isOpen_lt_add hH_fin.ne (tsub_pos_of_lt hr).ne'
    have hU_vol_lt : volume U < r := hU_lt.trans_eq (add_tsub_cancel_of_le hr.le)
    let V : Set ℝ := U ∩ Set.Ioi 3
    have hV_open : IsOpen V := hU_open.inter isOpen_Ioi
    have hHV : H ⊆ V := subset_inter hHU hH_sub
    have hV_lt : volume V < r := (measure_mono inter_subset_left).trans_lt hU_vol_lt
    have hV_fin : volume V < ⊤ := hV_lt.trans_le le_top
    obtain ⟨N, hN_prop, hN_cov, hN_sum⟩ :=
      exists_isOpen_cover_ray_unitIntervals hV_open inter_subset_right hV_fin
    have hbush_sub : lineBush Y H ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) ⊆
        ⋃ n : ℕ, lineBush Y (Set.Ioo (N n).1 (N n).2) ∩
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) := by
      rintro p ⟨hp, hpR⟩
      rw [mem_lineBush_iff] at hp
      obtain ⟨z, hzY, hzH⟩ := hp
      obtain ⟨n, hzn⟩ := mem_iUnion.mp (hN_cov (hHV hzH))
      exact mem_iUnion.mpr ⟨n, mem_lineBush_iff.mpr ⟨z, hzY, hzn⟩, hpR⟩
    have hterm : ∀ n : ℕ,
        volume (lineBush Y (Set.Ioo (N n).1 (N n).2) ∩
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
          ENNReal.ofReal (24 * M) * ENNReal.ofReal ((N n).2 - (N n).1) := fun n ↦ by
      rcases (hN_prop n).2.1 with hlt | heq
      · let δ := (N n).2 - (N n).1
        have hδ0 : 0 < δ := sub_pos.mpr hlt
        have heq_Ioo : Set.Ioo (N n).1 (N n).2 = Set.Ioo (N n).1 ((N n).1 + δ) := by
          dsimp [δ]; ring_nf
        rw [heq_Ioo]
        refine (volume_lineBush_Ioo_inter_rect_le hM0 hY (N n).1 δ (hN_prop n).1 hδ0
          (hN_prop n).2.2).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
      · have hemp : Set.Ioo (N n).1 (N n).2 = ∅ := by rw [heq, Set.Ioo_self]
        rw [hemp, lineBush_empty_right, empty_inter, measure_empty]
        exact zero_le
    calc volume (lineBush Y H ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
        ≤ ∑' n : ℕ, volume (lineBush Y (Set.Ioo (N n).1 (N n).2) ∩
            (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) :=
          (measure_mono hbush_sub).trans (measure_iUnion_le _)
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (24 * M) * ENNReal.ofReal ((N n).2 - (N n).1) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (24 * M) * ∑' n : ℕ, ENNReal.ofReal ((N n).2 - (N n).1) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (24 * M) * (2 * volume V) := mul_le_mul_of_nonneg_left hN_sum zero_le
      _ = ENNReal.ofReal (48 * M) * volume V := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (24 * M)) 2,
            ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two]
          congr 2; ring
      _ ≤ ENNReal.ofReal (48 * M) * r := mul_le_mul_of_nonneg_left hV_lt.le zero_le
  have hG₁_le : volume (lineBush X G₁ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (48 * M) * volume G := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    let δ : ℝ := (η : ℝ) / (48 * M + 1)
    have hδ_pos : 0 < δ := by
      have : 0 < (η : ℝ) := NNReal.coe_pos.mpr hη
      positivity
    let r : ℝ≥0∞ := volume G + ENNReal.ofReal δ
    have hr_gt : volume G₁ < r :=
      (measure_mono inter_subset_left).trans_lt
        (ENNReal.lt_add_right hG_fin.ne (ENNReal.ofReal_pos.mpr hδ_pos).ne')
    have hG₁_meas : MeasurableSet G₁ := hG_meas.inter measurableSet_Ioi
    have hG₁_fin : volume G₁ < ⊤ := (measure_mono inter_subset_left).trans_lt hG_fin
    calc volume (lineBush X G₁ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
        ≤ ENNReal.ofReal (48 * M) * r :=
          hray X hX G₁ hG₁_meas inter_subset_right hG₁_fin r hr_gt
      _ = ENNReal.ofReal (48 * M) * volume G + ENNReal.ofReal (48 * M) * ENNReal.ofReal δ :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (48 * M) * volume G + η := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 < 48 * M + 1 := by positivity
          rw [show 48 * M * δ = 48 * M * (η : ℝ) / (48 * M + 1) by dsimp [δ]; ring,
            div_le_iff₀ h1]
          have : 0 ≤ (η : ℝ) := η.coe_nonneg
          nlinarith
  have hG₂_le : volume (lineBush X ((- ·) '' G₂) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (48 * M) * volume G := by
    let X' : Set ℝ := (- ·) '' X
    have hX' : ∀ u : ℝ, 1 ≤ u →
        (X' ∩ Set.Icc (-u) u).Finite ∧ ((X' ∩ Set.Icc (-u) u).ncard : ℝ) ≤ M * u := fun u hu ↦ by
      obtain ⟨hfin, hcard⟩ := hX u hu
      have heq : X' ∩ Set.Icc (-u) u = (- ·) '' (X ∩ Set.Icc (-u) u) := by
        ext x; simp only [X', mem_inter_iff, mem_image, mem_Icc]
        exact ⟨fun ⟨⟨y, hy, hyx⟩, hx1, hx2⟩ ↦ ⟨y, ⟨hy, by linarith, by linarith⟩, hyx⟩,
          fun ⟨y, ⟨hy, hy1, hy2⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, by linarith, by linarith⟩⟩
      rw [heq]
      refine ⟨hfin.image Neg.neg, (Nat.cast_le.mpr (Set.ncard_image_le hfin)).trans hcard⟩
    have him : lineBush X ((- ·) '' G₂) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) =
        (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ''
          (lineBush X' G₂ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := by
      ext ⟨a, b⟩
      simp only [mem_inter_iff, mem_lineBush_iff, Set.Nonempty, mem_image, mem_prod, mem_Icc,
        Prod.exists, Prod.mk.injEq, X']
      constructor
      · rintro ⟨⟨z, ⟨x, hx, hzx⟩, w, hw, hzw⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
        have hzw' : -w = a + b * x := hzw.trans hzx.symm
        refine ⟨-a, b, ⟨⟨w, ⟨-x, ⟨x, hx, rfl⟩, by linarith⟩, hw⟩,
          ⟨by linarith, by linarith⟩, ⟨hb1, hb2⟩⟩, neg_neg a, rfl⟩
      · rintro ⟨a', b', ⟨⟨z, ⟨_, ⟨x, hx, rfl⟩, hzx⟩, hz⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl, rfl⟩
        refine ⟨⟨-z, ⟨x, hx, by linarith⟩, z, hz, rfl⟩,
          ⟨by linarith, by linarith⟩, ⟨hb1, hb2⟩⟩
    have hG₂_meas : MeasurableSet G₂ :=
      ((Homeomorph.neg ℝ).measurableEmbedding.measurableSet_image.mpr hG_meas).inter
        measurableSet_Ioi
    have hvol_neg : volume (lineBush X ((- ·) '' G₂) ∩
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) =
        volume (lineBush X' G₂ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := by
      rw [him]
      have hX'_count : X'.Countable := by
        have hunion : X' = ⋃ n : ℕ, X' ∩ Set.Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) := by
          ext x; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
          refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
          obtain ⟨n, hn⟩ := exists_nat_gt |x|
          exact ⟨n, hx, abs_le.mp (by push_cast; linarith)⟩
        rw [hunion]
        exact countable_iUnion fun n ↦ (hX' ((n + 1 : ℕ) : ℝ) (by push_cast; linarith)).1.countable
      have hS_meas : MeasurableSet
          (lineBush X' G₂ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := by
        have hlin : MeasurableSet (lineBush X' G₂) := by
          have heq : lineBush X' G₂ = ⋃ x ∈ X', (fun p : ℝ × ℝ ↦ p.1 + p.2 * x) ⁻¹' G₂ := by
            ext p
            simp only [mem_lineBush_iff, mem_iUnion, mem_preimage, Set.Nonempty, mem_inter_iff,
              mem_image, exists_prop]
            exact ⟨fun ⟨z, ⟨x, hx, hzx⟩, hz⟩ ↦ ⟨x, hx, by rwa [hzx]⟩,
              fun ⟨x, hx, hp⟩ ↦ ⟨p.1 + p.2 * x, ⟨x, hx, rfl⟩, hp⟩⟩
          rw [heq]
          exact MeasurableSet.biUnion hX'_count fun x _ ↦
            hG₂_meas.preimage (Continuous.measurable (by fun_prop))
        exact hlin.inter (measurableSet_Icc.prod measurableSet_Icc)
      have him' : (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ''
          (lineBush X' G₂ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) =
          Prod.map Neg.neg id ⁻¹' (lineBush X' G₂ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := by
        ext ⟨a, b⟩
        simp only [mem_image, mem_inter_iff, mem_prod, mem_Icc, mem_preimage, Prod.map_apply,
          id_eq, Prod.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨a', b', ⟨ha'L, ha'R⟩, rfl, rfl⟩
          exact ⟨by simpa using ha'L, by simpa using ha'R⟩
        · rintro ⟨hL, hR⟩
          exact ⟨-a, b, ⟨hL, hR⟩, neg_neg a, rfl⟩
      rw [him', Measure.volume_eq_prod ℝ ℝ]
      have hneg_vol : Measure.map Neg.neg (volume : Measure ℝ) = volume := by
        ext s hs
        rw [Measure.map_apply measurable_neg hs]
        have heq_s : Neg.neg ⁻¹' s = (-1 : ℝ) • s := by
          ext x
          rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0)]
          simp
        rw [heq_s, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_neg, abs_one,
          ENNReal.ofReal_one, one_mul]
      have hmap : Measure.map (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
          (volume : Measure ℝ).prod (volume : Measure ℝ) := by
        rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, hneg_vol, Measure.map_id]
      rw [← Measure.map_apply (measurable_neg.prodMap measurable_id) hS_meas, hmap]
    rw [hvol_neg]
    have hG₂_vol_le : volume G₂ ≤ volume G := by
      calc volume G₂ ≤ volume ((- ·) '' G) := measure_mono inter_subset_left
        _ = volume G := by
            have heq : (- ·) '' G = (-1 : ℝ) • G := by
              ext x
              rw [mem_image, mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0)]
              simp only [smul_eq_mul, inv_neg, inv_one, neg_mul, one_mul]
              exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
            rw [heq, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_neg, abs_one,
              ENNReal.ofReal_one, one_mul]
    have hG₂_fin : volume G₂ < ⊤ := hG₂_vol_le.trans_lt hG_fin
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    let δ : ℝ := (η : ℝ) / (48 * M + 1)
    have hδ_pos : 0 < δ := by
      have : 0 < (η : ℝ) := NNReal.coe_pos.mpr hη
      positivity
    let r : ℝ≥0∞ := volume G + ENNReal.ofReal δ
    have hr_gt : volume G₂ < r :=
      hG₂_vol_le.trans_lt
        (ENNReal.lt_add_right hG_fin.ne (ENNReal.ofReal_pos.mpr hδ_pos).ne')
    calc volume (lineBush X' G₂ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
        ≤ ENNReal.ofReal (48 * M) * r :=
          hray X' hX' G₂ hG₂_meas inter_subset_right hG₂_fin r hr_gt
      _ = ENNReal.ofReal (48 * M) * volume G + ENNReal.ofReal (48 * M) * ENNReal.ofReal δ :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (48 * M) * volume G + η := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 < 48 * M + 1 := by positivity
          rw [show 48 * M * δ = 48 * M * (η : ℝ) / (48 * M + 1) by dsimp [δ]; ring,
            div_le_iff₀ h1]
          have : 0 ≤ (η : ℝ) := η.coe_nonneg
          nlinarith
  have hcov_bush : lineBush X G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) ⊆
      (lineBush X G₀ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ∪
      (lineBush X G₁ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ∪
      (lineBush X ((- ·) '' G₂) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := by
    rintro p ⟨hp, hpR⟩
    rw [mem_lineBush_iff] at hp
    obtain ⟨z, hzX, hzG⟩ := hp
    rcases hG_sub hzG with (hz0 | hz1) | hz2
    · exact Or.inl (Or.inl ⟨mem_lineBush_iff.mpr ⟨z, hzX, hz0⟩, hpR⟩)
    · exact Or.inl (Or.inr ⟨mem_lineBush_iff.mpr ⟨z, hzX, hz1⟩, hpR⟩)
    · exact Or.inr ⟨mem_lineBush_iff.mpr ⟨z, hzX, hz2⟩, hpR⟩
  calc volume (lineBush X G ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2))
      ≤ volume (lineBush X G₀ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) +
          volume (lineBush X G₁ ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) +
          volume (lineBush X ((- ·) '' G₂) ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) := by
        refine (measure_mono hcov_bush).trans ((measure_union_le _ _).trans ?_)
        exact add_le_add_left (measure_union_le _ _) _
    _ ≤ ENNReal.ofReal (6 * M) * volume G + ENNReal.ofReal (48 * M) * volume G +
          ENNReal.ofReal (48 * M) * volume G :=
        add_le_add (add_le_add hG₀_le hG₁_le) hG₂_le
    _ = (ENNReal.ofReal (6 * M) + ENNReal.ofReal (48 * M) + ENNReal.ofReal (48 * M)) *
          volume G := by
        ring
    _ = ENNReal.ofReal (102 * M) * volume G := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring
    _ ≤ ENNReal.ofReal (150 * M) * volume G := by
        gcongr; linarith

/-- Quantitative strip bound for linearly bounded locally finite sets: if `X` is linearly bounded
locally finite, then there exists `ε > 0` such that for every measurable `G ⊆ ℝ` with
`volume G < ENNReal.ofReal ε`, the set of parameters `(a, b) ∈ ℝ × [1, 2]` with `a + b * X ⊆ Gᶜ`
has infinite planar measure. -/
theorem exists_eps_infinite_measure_strip_of_isLinearlyBoundedLocallyFinite {X : Set ℝ}
    (hX : IsLinearlyBoundedLocallyFinite X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : Set ℝ, MeasurableSet G → volume G < ENNReal.ofReal ε →
      volume {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 : ℝ) 2 ∧
        (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ} = ⊤ := by
  obtain ⟨M, hM0, hM⟩ := isLinearlyBoundedLocallyFinite_iff_forall_ge_one.mp hX
  let ε : ℝ := 1 / (150 * (M + 1))
  refine ⟨ε, by positivity, fun G hG_meas hG_lt ↦ ?_⟩
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 : ℝ) 2 ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ}
  have hS_meas : MeasurableSet S := by
    have hX_count : X.Countable := hX.countable
    have heq : S = (Set.univ ×ˢ Set.Icc (1 : ℝ) 2) ∩
        ⋂ x ∈ X, (fun p : ℝ × ℝ ↦ p.1 + p.2 * x) ⁻¹' Gᶜ := by
      ext p; simp [S, subset_compl_iff_disjoint_right, disjoint_left]
    rw [heq]
    exact ((MeasurableSet.univ (α := ℝ)).prod measurableSet_Icc).inter
      (MeasurableSet.biInter hX_count fun x _ ↦
        hG_meas.compl.preimage (Continuous.measurable (by fun_prop)))
  have hG_fin : volume G < ⊤ := hG_lt.trans_le le_top
  have hshift : ∀ k : ℕ,
      volume (S ∩ (Set.Ico (2 * (k : ℝ) - 1) (2 * k + 1) ×ˢ Set.Icc (1 : ℝ) 2)) ≥ 1 := by
    intro k
    let Gk : Set ℝ := (fun z : ℝ ↦ z - 2 * (k : ℝ)) '' G
    have hGk_meas : MeasurableSet Gk := by
      have heq : Gk = (fun z : ℝ ↦ z + 2 * (k : ℝ)) ⁻¹' G := by
        ext z; simp [Gk, sub_eq_add_neg]
      rw [heq]
      exact hG_meas.preimage (Continuous.measurable (by fun_prop))
    have hGk_vol : volume Gk = volume G := by
      have heq : Gk = (fun z : ℝ ↦ z + 2 * (k : ℝ)) ⁻¹' G := by
        ext z; simp [Gk, sub_eq_add_neg]
      rw [heq]
      simp
    have hGk_fin : volume Gk < ⊤ := hGk_vol ▸ hG_fin
    have hbush_le : volume (lineBush X Gk ∩ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2)) ≤ 1 := by
      have h1 := volume_lineBush_inter_rect_le hM0 hM hGk_meas hGk_fin
      refine h1.trans ?_
      rw [hGk_vol]
      calc ENNReal.ofReal (150 * M) * volume G
          ≤ ENNReal.ofReal (150 * (M + 1)) * ENNReal.ofReal ε :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith)) hG_lt.le zero_le zero_le
        _ = ENNReal.ofReal ((150 * (M + 1)) * ε) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ = 1 := by
            have heq : (150 * (M + 1)) * ε = 1 := by
              dsimp [ε]; field_simp [show (150 * (M + 1) : ℝ) ≠ 0 by positivity]
            rw [heq, ENNReal.ofReal_one]
    let R₀ : Set (ℝ × ℝ) := Set.Ico (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2
    have hR₀_vol : volume R₀ = 2 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
      norm_num
    have hR₀_sub : R₀ ⊆ (R₀ \ lineBush X Gk) ∪ (lineBush X Gk ∩ R₀) := by
      intro p hp
      by_cases hpB : p ∈ lineBush X Gk
      · exact Or.inr ⟨hpB, hp⟩
      · exact Or.inl ⟨hp, hpB⟩
    have hbush_R₀ : volume (lineBush X Gk ∩ R₀) ≤ 1 :=
      (measure_mono (inter_subset_inter_right _ (prod_mono_left Ico_subset_Icc_self))).trans
        hbush_le
    have hdiff_ge : 1 ≤ volume (R₀ \ lineBush X Gk) := by
      have hle : volume R₀ ≤ volume (R₀ \ lineBush X Gk) + volume (lineBush X Gk ∩ R₀) :=
        (measure_mono hR₀_sub).trans (measure_union_le _ _)
      rw [hR₀_vol] at hle
      have hle' : (2 : ℝ≥0∞) ≤ volume (R₀ \ lineBush X Gk) + 1 :=
        hle.trans (add_le_add_right hbush_R₀ _)
      have h21 : (2 : ℝ≥0∞) - 1 = 1 := by
        rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
      exact h21 ▸ tsub_le_iff_right.mpr hle'
    have hmap : volume (S ∩ (Set.Ico (2 * (k : ℝ) - 1) (2 * k + 1) ×ˢ Set.Icc (1 : ℝ) 2)) ≥
        volume (R₀ \ lineBush X Gk) := by
      have hsub : (fun p : ℝ × ℝ ↦ (p.1 + 2 * k, p.2)) '' (R₀ \ lineBush X Gk) ⊆
          S ∩ (Set.Ico (2 * (k : ℝ) - 1) (2 * k + 1) ×ˢ Set.Icc (1 : ℝ) 2) := by
        rintro _ ⟨⟨a, b⟩, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hnotB⟩, rfl⟩
        refine ⟨⟨⟨hb1, hb2⟩, ?_⟩, ⟨by linarith, by linarith⟩, ⟨hb1, hb2⟩⟩
        rintro _ ⟨x, hxX, rfl⟩ hzG
        apply hnotB
        rw [mem_lineBush_iff]
        exact ⟨a + b * x, ⟨x, hxX, rfl⟩, ⟨a + 2 * k + b * x, hzG, by ring⟩⟩
      have hpres : volume ((fun p : ℝ × ℝ ↦ (p.1 + 2 * k, p.2)) '' (R₀ \ lineBush X Gk)) =
          volume (R₀ \ lineBush X Gk) := by
        have hpre : (fun p : ℝ × ℝ ↦ (p.1 + 2 * k, p.2)) '' (R₀ \ lineBush X Gk) =
            (fun p : ℝ × ℝ ↦ (p.1 - 2 * k, p.2)) ⁻¹' (R₀ \ lineBush X Gk) := by
          ext ⟨a, b⟩
          simp only [mem_image, Prod.exists, Prod.mk.injEq, mem_preimage]
          constructor
          · rintro ⟨a', b', hmem, rfl, rfl⟩
            simpa using hmem
          · intro hmem
            exact ⟨a - 2 * k, b, hmem, by ring, rfl⟩
        have hadd : (fun p : ℝ × ℝ ↦ (p.1 - 2 * k, p.2)) =
            Prod.map (fun a : ℝ ↦ a + (-2 * (k : ℝ))) id := by
          ext ⟨a, b⟩ <;> simp [sub_eq_add_neg, neg_mul]
        rw [hpre, hadd, Measure.volume_eq_prod]
        have hmp : MeasurePreserving (Prod.map (fun a : ℝ ↦ a + (-2 * (k : ℝ))) (id : ℝ → ℝ))
            ((volume : Measure ℝ).prod (volume : Measure ℝ))
            ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          (measurePreserving_add_right (volume : Measure ℝ) (-2 * (k : ℝ))).prod
            (MeasurePreserving.id (volume : Measure ℝ))
        have hnull : NullMeasurableSet (R₀ \ lineBush X Gk)
            ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
          have hlin : MeasurableSet (lineBush X Gk) := by
            have heq : lineBush X Gk = ⋃ x ∈ X, (fun p : ℝ × ℝ ↦ p.1 + p.2 * x) ⁻¹' Gk := by
              ext p
              simp only [mem_lineBush_iff, mem_iUnion, mem_preimage, Set.Nonempty, mem_inter_iff,
                mem_image, exists_prop]
              exact ⟨fun ⟨z, ⟨x, hx, hzx⟩, hz⟩ ↦ ⟨x, hx, by rwa [hzx]⟩,
                fun ⟨x, hx, hp⟩ ↦ ⟨p.1 + p.2 * x, ⟨x, hx, rfl⟩, hp⟩⟩
            rw [heq]
            exact MeasurableSet.biUnion hX.countable fun x _ ↦
              hGk_meas.preimage (Continuous.measurable (by fun_prop))
          exact ((measurableSet_Ico.prod measurableSet_Icc).diff hlin).nullMeasurableSet
        exact hmp.measure_preimage hnull
      exact hpres ▸ measure_mono hsub
    exact hdiff_ge.trans hmap
  let Bk : ℕ → Set (ℝ × ℝ) := fun k ↦
    S ∩ (Set.Ico (2 * (k : ℝ) - 1) (2 * k + 1) ×ˢ Set.Icc (1 : ℝ) 2)
  have hBk_meas : ∀ k : ℕ, MeasurableSet (Bk k) := fun k ↦
    hS_meas.inter (measurableSet_Ico.prod measurableSet_Icc)
  have hBk_disj : Pairwise (fun m n : ℕ ↦ Disjoint (Bk m) (Bk n)) := by
    intro m n hmn
    rw [Set.disjoint_iff]
    rintro ⟨a, b⟩ ⟨⟨_, ⟨hm1, hm2⟩, _⟩, ⟨_, ⟨hn1, hn2⟩, _⟩⟩
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hmn_real : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlt
      push_cast at hmn_real
      linarith
    · have hnm_real : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hgt
      push_cast at hnm_real
      linarith
  have hsum_top : (∑' k : ℕ, volume (Bk k)) = ⊤ := by
    by_contra hlt
    have h0 : Tendsto (fun k : ℕ ↦ volume (Bk k)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hlt
    obtain ⟨k, hk⟩ := (h0.eventually (gt_mem_nhds zero_lt_one)).exists
    exact hk.not_ge (hshift k)
  exact eq_top_iff.mpr (hsum_top.symm.trans_le
    ((measure_iUnion hBk_disj hBk_meas).symm.trans_le
      (measure_mono (iUnion_subset fun _ ↦ inter_subset_left))))

/-- Every linearly bounded locally finite subset of `ℝ` is strongly
universal modulo similarities with respect to sets of finite-measure complement. -/
theorem isStronglyUniversalFiniteCompl_of_isLinearlyBoundedLocallyFinite {X : Set ℝ}
    (hX : IsLinearlyBoundedLocallyFinite X) : IsStronglyUniversalFiniteCompl X := by
  rw [isStronglyUniversalFiniteCompl_iff]
  intro G hG_fin
  obtain ⟨ε, hε, hstrip⟩ := exists_eps_infinite_measure_strip_of_isLinearlyBoundedLocallyFinite hX
  obtain ⟨U, hGU, hU_open, hU_lt⟩ := G.exists_isOpen_lt_add hG_fin.ne one_ne_zero
  have hU_fin : volume U < ⊤ := hU_lt.trans_le le_top
  let M : ℝ := (volume U).toReal + 1
  have hM_pos : 0 < M := by have := @ENNReal.toReal_nonneg (volume U); linarith
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  let U' : Set ℝ := (δ * ·) '' U
  have hU'_meas : MeasurableSet U' :=
    ((Homeomorph.mulLeft₀ δ hδ_pos.ne').measurableEmbedding.measurableSet_image).mpr
      hU_open.measurableSet
  have hU'_lt : volume U' < ENNReal.ofReal ε := by
    have heq : U' = δ • U := by
      ext x
      simp [U', Set.mem_smul_set]
    rw [heq, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos hδ_pos,
      ← ENNReal.ofReal_toReal hU_fin.ne, ← ENNReal.ofReal_mul hδ_pos.le]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
    have hle : δ * (volume U).toReal ≤ δ * M :=
      mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hδ_pos.le
    have hdm : δ * M = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    linarith
  have hstrip_top := hstrip U' hU'_meas hU'_lt
  let S' : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 : ℝ) 2 ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ U'ᶜ}
  have hS'_top : volume S' = ⊤ := hstrip_top
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ}
  have hS_im : S' ⊆ (fun p : ℝ × ℝ ↦ (δ * p.1, δ * p.2)) '' S := by
    rintro ⟨a, b⟩ ⟨⟨hb1, hb2⟩, hsub⟩
    refine ⟨(δ⁻¹ * a, δ⁻¹ * b), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_simPlane_iff]; exact mul_ne_zero (inv_ne_zero hδ_pos.ne') (by linarith)
    · rintro _ ⟨x, hxX, rfl⟩ hzG
      apply hsub ⟨x, hxX, rfl⟩
      refine ⟨δ⁻¹ * a + δ⁻¹ * b * x, hGU hzG, ?_⟩
      dsimp; field_simp [hδ_pos.ne']
    · exact Prod.ext (mul_inv_cancel_left₀ hδ_pos.ne' a) (mul_inv_cancel_left₀ hδ_pos.ne' b)
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hS_im_null : volume ((fun p : ℝ × ℝ ↦ (δ * p.1, δ * p.2)) '' S) = 0 := by
    let T : Set (ℝ × ℝ) := toMeasurable volume S
    have hT_null : volume T = 0 := by rwa [measure_toMeasurable]
    have himT : (fun p : ℝ × ℝ ↦ (δ * p.1, δ * p.2)) '' T =
        Prod.map (fun a : ℝ ↦ δ⁻¹ * a) (fun b : ℝ ↦ δ⁻¹ * b) ⁻¹' T := by
      ext ⟨a, b⟩
      simp only [mem_image, Prod.exists, Prod.mk.injEq, mem_preimage, Prod.map_apply]
      constructor
      · rintro ⟨a', b', hmem, rfl, rfl⟩
        simpa [inv_mul_cancel_left₀ hδ_pos.ne'] using hmem
      · intro hmem
        exact ⟨δ⁻¹ * a, δ⁻¹ * b, hmem, mul_inv_cancel_left₀ hδ_pos.ne' a,
          mul_inv_cancel_left₀ hδ_pos.ne' b⟩
    have he_inv : QuasiMeasurePreserving
        (Prod.map (fun a : ℝ ↦ δ⁻¹ * a) (fun b : ℝ ↦ δ⁻¹ * b))
        (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      have h1 : QuasiMeasurePreserving (fun a : ℝ ↦ δ⁻¹ * a) volume volume := by
        simpa [smul_eq_mul] using
          Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hδ_pos.ne')
      exact h1.prodMap h1
    have hT_im_null : volume ((fun p : ℝ × ℝ ↦ (δ * p.1, δ * p.2)) '' T) = 0 := by
      rw [himT]; exact he_inv.preimage_null hT_null
    exact measure_mono_null (image_mono (subset_toMeasurable volume S)) hT_im_null
  have hS'_zero : volume S' = 0 := measure_mono_null hS_im hS_im_null
  rw [hS'_top] at hS'_zero
  exact ENNReal.top_ne_zero hS'_zero

/-! ### Main Dichotomy Theorem (Theorem 7) and concrete benchmarks -/

/-- Strong universality dichotomy: a subset `X ⊆ ℝ` is strongly universal modulo similarities with
respect to sets of finite-measure complement if and only if `X` is linearly bounded locally finite.
The positive direction additionally yields a threshold `ε > 0` such that every measurable `G ⊆ ℝ`
with `volume G < ENNReal.ofReal ε` avoids `X` on a set of `(a, b) ∈ ℝ × [1, 2]` of infinite
measure; the negative direction strengthens failure of strong universality to arbitrary `σ`-finite
Borel measures `ν` and arbitrary `ε > 0`, giving an open set `G` with `volume G < ENNReal.ofReal ε`
meeting almost every copy `a + b * X` infinitely often. -/
theorem dichotomy_strongUniversality (X : Set ℝ) :
    (IsLinearlyBoundedLocallyFinite X →
      IsStronglyUniversalFiniteCompl X ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ G : Set ℝ, MeasurableSet G → volume G < ENNReal.ofReal ε →
          volume {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 : ℝ) 2 ∧
            (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ} = ⊤) ∧
    (¬ IsLinearlyBoundedLocallyFinite X →
      ¬ IsStronglyUniversalFiniteCompl X ∧
        ∀ (ν : MeasureTheory.Measure (ℝ × ℝ)) [MeasureTheory.SigmaFinite ν]
          {ε : ℝ}, 0 < ε → ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
            ∀ᵐ p ∂(ν.restrict simPlane), ((fun x ↦ p.1 + p.2 * x) '' X ∩ G).Infinite) := by
  refine ⟨fun hX ↦ ⟨isStronglyUniversalFiniteCompl_of_isLinearlyBoundedLocallyFinite hX,
    exists_eps_infinite_measure_strip_of_isLinearlyBoundedLocallyFinite hX⟩, fun hX ↦ ⟨?_, ?_⟩⟩
  · rw [not_isStronglyUniversalFiniteCompl_iff]
    intro ε hε
    obtain ⟨G, hG_open, hG_vol, hG_inf⟩ :=
      exists_isOpen_ae_infinite_inter_of_not_isLinearlyBoundedLocallyFinite hX
        (volume : Measure (ℝ × ℝ)) hε
    refine ⟨G, hG_open, hG_vol, ?_⟩
    have hae : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict simPlane),
        ¬ ((fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ) :=
      hG_inf.mono fun p hp hsub ↦
        hp.nonempty.elim fun z ⟨hzX, hzG⟩ ↦ hsub hzX hzG
    rw [ae_iff] at hae
    rw [Measure.restrict_apply' measurableSet_simPlane] at hae
    have heq : {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ} =
        {a : ℝ × ℝ | ¬¬((fun x ↦ a.1 + a.2 * x) '' X ⊆ Gᶜ)} ∩ simPlane := by
      ext p; simp [and_comm]
    simpa only [not_not] using heq ▸ hae
  · intro ν _ ε hε
    exact exists_isOpen_ae_infinite_inter_of_not_isLinearlyBoundedLocallyFinite hX ν hε

/-- Exact characterization of strong universality: `IsStronglyUniversalFiniteCompl X ↔
IsLinearlyBoundedLocallyFinite X`. -/
theorem isStronglyUniversalFiniteCompl_iff_isLinearlyBoundedLocallyFinite (X : Set ℝ) :
    IsStronglyUniversalFiniteCompl X ↔ IsLinearlyBoundedLocallyFinite X :=
  ⟨fun h ↦ by
    by_contra hnot
    exact (dichotomy_strongUniversality X).2 hnot |>.1 h,
   fun h ↦ (dichotomy_strongUniversality X).1 h |>.1⟩

/-! ### Concrete benchmarks on genuine infinite patterns -/

/-- The positive integers `{(n : ℝ) | n : ℕ}` are linearly bounded locally finite (with constant
`M = 2`) and hence strongly universal modulo similarities with respect to sets of finite-measure
complement. -/
theorem isLinearlyBoundedLocallyFinite_natRange :
    IsLinearlyBoundedLocallyFinite (Set.range (fun n : ℕ ↦ (n : ℝ))) ∧
      IsStronglyUniversalFiniteCompl (Set.range (fun n : ℕ ↦ (n : ℝ))) := by
  have hlin : IsLinearlyBoundedLocallyFinite (Set.range (fun n : ℕ ↦ (n : ℝ))) := by
    rw [isLinearlyBoundedLocallyFinite_iff]
    refine ⟨2, zero_le_two, fun n hn ↦ ?_⟩
    have hsub : Set.range (fun k : ℕ ↦ (k : ℝ)) ∩ Set.Icc (-(n : ℝ)) n ⊆
        ((Finset.range (n + 1)).image (fun k : ℕ ↦ (k : ℝ)) : Set ℝ) := by
      rintro _ ⟨⟨k, rfl⟩, _, hk_le⟩
      have hk_nat : k ≤ n := Nat.cast_le.mp hk_le
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    refine ⟨((Finset.range (n + 1)).image _).finite_toSet.subset hsub, ?_⟩
    have hncard_le : (Set.range (fun k : ℕ ↦ (k : ℝ)) ∩ Set.Icc (-(n : ℝ)) n).ncard ≤ n + 1 := by
      calc (Set.range (fun k : ℕ ↦ (k : ℝ)) ∩ Set.Icc (-(n : ℝ)) n).ncard
          ≤ (((Finset.range (n + 1)).image (fun k : ℕ ↦ (k : ℝ)) : Set ℝ)).ncard :=
            Set.ncard_le_ncard hsub ((Finset.range (n + 1)).image _).finite_toSet
        _ = ((Finset.range (n + 1)).image (fun k : ℕ ↦ (k : ℝ))).card := Set.ncard_coe_finset _
        _ ≤ (Finset.range (n + 1)).card := Finset.card_image_le
        _ = n + 1 := Finset.card_range (n + 1)
    have hreal : ((Set.range (fun k : ℕ ↦ (k : ℝ)) ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ) ≤
        (n : ℝ) + 1 := by exact_mod_cast hncard_le
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  exact ⟨hlin, isStronglyUniversalFiniteCompl_of_isLinearlyBoundedLocallyFinite hlin⟩

/-- The unit interval `Set.Icc (0 : ℝ) 1` is not linearly bounded locally finite (being uncountable
on `[-1, 1]`) and hence is not strongly universal modulo similarities with respect to sets of
finite-measure complement. -/
theorem not_isStronglyUniversalFiniteCompl_Icc_zero_one :
    ¬ IsLinearlyBoundedLocallyFinite (Set.Icc (0 : ℝ) 1) ∧
      ¬ IsStronglyUniversalFiniteCompl (Set.Icc (0 : ℝ) 1) := by
  have hnot : ¬ IsLinearlyBoundedLocallyFinite (Set.Icc (0 : ℝ) 1) := by
    intro h
    have hcount := h.countable
    rw [Cardinal.Real.Icc_countable_iff] at hcount
    linarith
  exact ⟨hnot, fun hu ↦
    hnot ((isStronglyUniversalFiniteCompl_iff_isLinearlyBoundedLocallyFinite _).mp hu)⟩

end Papers.arxiv_1512_05607

end
