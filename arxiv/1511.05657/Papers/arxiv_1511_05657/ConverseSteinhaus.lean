module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Anh Tuan, "A short proof of the
   converse to a theorem of Steinhaus", arXiv:1511.05657 (v1), https://arxiv.org/abs/1511.05657v1.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# A Short Proof of the Converse to a Theorem of Steinhaus

This module formalizes under standard Lean axioms Dang Anh Tuan, *A short proof of the converse
to a theorem of Steinhaus*, `arXiv:1511.05657v1` (2015).

Steinhaus's classical theorem asserts that for every Lebesgue-measurable subset `A ⊆ ℝ` of
strictly positive Lebesgue measure, the difference set `A - A` contains an open interval around
the origin. Mospan showed that this Steinhaus property characterizes Borel measures on `ℝ` that
are absolutely continuous with respect to Lebesgue measure `volume`. Following Dang Anh Tuan's
short proof, we establish:

1. **The Steinhaus property on `ℝ`**: definition `HasSteinhausProperty` over `μ`-null-measurable
   sets (`μ`-measurable sets in the completed sense), together with equivalences via symmetric open
   intervals `(-ε, ε)`, neighborhood membership `A - A ∈ 𝓝 0`, interior membership
   `0 ∈ interior (A - A)`, and restriction to Borel sets `MeasurableSet A`.
2. **Disjoint-translate characterizations of failure of the Steinhaus property**: equivalence of
   `¬ HasSteinhausProperty μ` with the existence of a Borel set (or, for `σ`-finite `μ`, a compact
   set) `A` of positive `μ`-measure and a sequence `t_n → 0` with `A ∩ (A + {t_n}) = ∅`.
3. **Analytical proof ingredients**:
   - indicator convolution integrability and representation
     `volume.real (A ∩ (A + {t})) = ∫ x, 1_A(x) 1_{-A}(t - x) d(volume)` and continuity of
     `t ↦ volume.real (A ∩ (A + {t}))` via `L¹` translation continuity on `Lp ℝ 1 volume`,
     forcing `volume A = 0` whenever `A` is compact with disjoint translates along `t_n → 0`;
   - Tonelli swap showing `∀ᵐ t ∂volume, μ (A + {t}) = 0` whenever `μ` is `σ`-finite and `A` is a
     Lebesgue-null Borel set, yielding a sequence `t_n → 0` with `μ (A + {t_n}) = 0`;
   - geometric-decay subsequence extraction `μ (K + {t (φ k)}) < μ K / 2 ^ (k + 2)` and the
     set-difference construction `A' = K \ ⋃ k, (K + {t (φ k)})` satisfying `MeasurableSet A'`,
     `μ K / 2 < μ A'`, and `A' ∩ (A' + {t (φ k)}) = ∅`.
4. **Equivalent characterizations of `¬ HasSteinhausProperty μ`**: full `List.TFAE` equivalences
   both in `ℝ≥0∞` for `σ`-finite Borel measures and via real-valued `μ.real (A + {t n})` for
   locally finite Borel measures.
5. **Converse to Steinhaus's theorem**: `HasSteinhausProperty μ ↔ μ ≪ volume` for all locally
   finite (and more generally all `σ`-finite) Borel measures `μ` on `ℝ`, with the sufficiency
   direction `μ ≪ volume → HasSteinhausProperty μ` proved with zero typeclass assumptions on `μ`.
6. **Canonical examples, intended-domain witnesses, and hypothesis sharpness**: Lebesgue measure
   `volume`, Dirac measures `Measure.dirac x`, the Cantor–Lebesgue probability measure
   `TauCeti.cantorStieltjesFunction.measure`, a non-translation-invariant Gaussian density measure
   `gaussianDensityMeasure`, a mixed Lebesgue-plus-Cantor measure `mixedLebesgueCantorMeasure`,
   and counting measure `Measure.count` demonstrating indispensability of `σ`-finiteness.

## Main declarations

- `Papers.arxiv_1511_05657.HasSteinhausProperty`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_def`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_iff`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_iff_symm_Ioo`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_iff_mem_nhds_zero`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_iff_zero_mem_interior`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_iff_measurableSet`
- `Papers.arxiv_1511_05657.not_hasSteinhausProperty_iff_exists_measurableSet_disjoint_translate`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_iff_exists_isCompact_disjoint_translate`
- `Papers.arxiv_1511_05657.integrable_indicator_mul_indicator_neg`,
  `Papers.arxiv_1511_05657.volume_real_inter_translate_eq_integral_indicator`,
  `Papers.arxiv_1511_05657.volume_real_inter_translate_zero`,
  `Papers.arxiv_1511_05657.integral_indicator_mul_indicator_neg_zero`,
  `Papers.arxiv_1511_05657.continuous_volume_real_inter_translate`,
  `Papers.arxiv_1511_05657.continuous_integral_indicator_mul_indicator_neg`,
  `Papers.arxiv_1511_05657.volume_eq_zero_of_isCompact_disjoint_translate`,
  `Papers.arxiv_1511_05657.ae_measure_add_singleton_eq_zero_of_volume_eq_zero`,
  `Papers.arxiv_1511_05657.exists_seq_tendsto_zero_measure_add_singleton_eq_zero`,
  `Papers.arxiv_1511_05657.exists_strictMono_diff_iUnion_translate_disjoint`
- `Papers.arxiv_1511_05657.not_hasSteinhausProperty_tfae`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_locallyFinite_tfae`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_iff_exists_isCompact_volume_zero`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_iff_exists_isCompact_tendsto_measure_zero`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_iff_exists_isCompact_tendsto_measureReal_zero`
- `Papers.arxiv_1511_05657.hasSteinhausProperty_of_absolutelyContinuous`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_iff_absolutelyContinuous`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_iff_absolutelyContinuous_of_sigmaFinite`
- `Papers.arxiv_1511_05657.hasSteinhausProperty_volume`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_dirac`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_cantorMeasure`,
  `Papers.arxiv_1511_05657.gaussianDensityMeasure`,
  `Papers.arxiv_1511_05657.gaussianDensityMeasure_def`,
  `Papers.arxiv_1511_05657.isFiniteMeasure_gaussianDensityMeasure`,
  `Papers.arxiv_1511_05657.isLocallyFiniteMeasure_gaussianDensityMeasure`,
  `Papers.arxiv_1511_05657.gaussianDensityMeasure_ne_zero`,
  `Papers.arxiv_1511_05657.absolutelyContinuous_gaussianDensityMeasure`,
  `Papers.arxiv_1511_05657.hasSteinhausProperty_gaussianDensityMeasure`,
  `Papers.arxiv_1511_05657.not_isAddLeftInvariant_gaussianDensityMeasure`,
  `Papers.arxiv_1511_05657.mixedLebesgueCantorMeasure`,
  `Papers.arxiv_1511_05657.mixedLebesgueCantorMeasure_def`,
  `Papers.arxiv_1511_05657.isFiniteMeasure_mixedLebesgueCantorMeasure`,
  `Papers.arxiv_1511_05657.isLocallyFiniteMeasure_mixedLebesgueCantorMeasure`,
  `Papers.arxiv_1511_05657.not_absolutelyContinuous_mixedLebesgueCantorMeasure`,
  `Papers.arxiv_1511_05657.not_hasSteinhausProperty_mixedLebesgueCantorMeasure`,
  `Papers.arxiv_1511_05657.count_not_hasSteinhausProperty_and_not_tendsto_translate_zero`

## Source correspondence

Source: Dang Anh Tuan, *A short proof of the converse to a theorem of Steinhaus*,
`arXiv:1511.05657v1` (`main.tex`).

- `main.tex:65–67` (Definition 1, Steinhaus property SP):
  `HasSteinhausProperty`, `hasSteinhausProperty_def`, `hasSteinhausProperty_iff`,
  `hasSteinhausProperty_iff_symm_Ioo`, `hasSteinhausProperty_iff_mem_nhds_zero`,
  `hasSteinhausProperty_iff_zero_mem_interior`, `hasSteinhausProperty_iff_measurableSet`.
- `main.tex:68–71` (Example 1, Lebesgue, Dirac, and Cantor measures):
  `hasSteinhausProperty_volume`, `not_hasSteinhausProperty_dirac`,
  `not_hasSteinhausProperty_cantorMeasure`.
- `main.tex:72–76` (Remark 1, Borel and compact disjoint-translate characterizations):
  `not_hasSteinhausProperty_iff_exists_measurableSet_disjoint_translate`,
  `not_hasSteinhausProperty_iff_exists_isCompact_disjoint_translate`.
- `main.tex:78–86` (Proposition 1, three equivalent characterizations of non-SP measures):
  `not_hasSteinhausProperty_tfae`, `not_hasSteinhausProperty_locallyFinite_tfae`,
  `not_hasSteinhausProperty_iff_exists_isCompact_volume_zero`,
  `not_hasSteinhausProperty_iff_exists_isCompact_tendsto_measure_zero`,
  `not_hasSteinhausProperty_iff_exists_isCompact_tendsto_measureReal_zero`,
  and `σ`-finiteness sharpness `count_not_hasSteinhausProperty_and_not_tendsto_translate_zero`.
- `main.tex:89–93` (Proof of `(i) → (ii)` via indicator convolution continuity):
  `integrable_indicator_mul_indicator_neg`,
  `volume_real_inter_translate_eq_integral_indicator`, `volume_real_inter_translate_zero`,
  `integral_indicator_mul_indicator_neg_zero`, `continuous_volume_real_inter_translate`,
  `continuous_integral_indicator_mul_indicator_neg`,
  `volume_eq_zero_of_isCompact_disjoint_translate`.
- `main.tex:94–99` (Proof of `(ii) → (iii)` via convolution vanishing almost everywhere):
  `ae_measure_add_singleton_eq_zero_of_volume_eq_zero`,
  `exists_seq_tendsto_zero_measure_add_singleton_eq_zero`.
- `main.tex:100–110` (Proof of `(iii) → (i)` via geometric subsequence and set difference):
  `exists_strictMono_diff_iUnion_translate_disjoint`.
- `main.tex:113–115` (Theorem 1, converse to Steinhaus's theorem on `ℝ`):
  `hasSteinhausProperty_of_absolutelyContinuous`,
  `hasSteinhausProperty_iff_absolutelyContinuous`,
  `hasSteinhausProperty_iff_absolutelyContinuous_of_sigmaFinite`, together with non-Haar density
  and mixed-measure witnesses `gaussianDensityMeasure` and `mixedLebesgueCantorMeasure`.
- `main.tex:116–118` (Remark 2, Simmons's locally compact group generalization: formalized on
  arbitrary locally compact Hausdorff Borel groups in
  `Papers.arxiv_1511_05657.LocallyCompactGroup`).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_1511_05657

/-! ### 1. The Steinhaus Property on `ℝ` -/

/-- A Borel measure `μ` on `ℝ` has the Steinhaus property if for every `μ`-null-measurable set `A`
with `0 < μ A`, the difference set `A - A` contains an open interval `(a, b)` around `0`
(`a < 0 < b`). -/
def HasSteinhausProperty (μ : Measure ℝ) : Prop :=
  ∀ A : Set ℝ, NullMeasurableSet A μ → 0 < μ A →
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Set.Ioo a b ⊆ A - A

/-- Definitional unfolding of `HasSteinhausProperty`. -/
theorem hasSteinhausProperty_def (μ : Measure ℝ) :
    HasSteinhausProperty μ ↔
      ∀ A : Set ℝ, NullMeasurableSet A μ → 0 < μ A →
        ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Set.Ioo a b ⊆ A - A :=
  Iff.rfl

/-- Simp characterization of `HasSteinhausProperty`. -/
@[simp, grind =]
theorem hasSteinhausProperty_iff (μ : Measure ℝ) :
    HasSteinhausProperty μ ↔
      ∀ A : Set ℝ, NullMeasurableSet A μ → 0 < μ A →
        ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Set.Ioo a b ⊆ A - A :=
  Iff.rfl

private lemma exists_Ioo_around_zero_iff_symm (s : Set ℝ) :
    (∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Set.Ioo a b ⊆ s) ↔
      ∃ ε > (0 : ℝ), Set.Ioo (-ε) ε ⊆ s := by
  constructor
  · rintro ⟨a, b, ha, hb, hsub⟩
    refine ⟨min (-a) b, lt_min (neg_pos.mpr ha) hb, fun x hx ↦ hsub ⟨?_, ?_⟩⟩
    · linarith [hx.1, min_le_left (-a) b]
    · linarith [hx.2, min_le_right (-a) b]
  · rintro ⟨ε, hε, hsub⟩
    exact ⟨-ε, ε, neg_lt_zero.mpr hε, hε, hsub⟩

private lemma exists_Ioo_around_zero_iff_mem_nhds (s : Set ℝ) :
    (∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Set.Ioo a b ⊆ s) ↔ s ∈ 𝓝 (0 : ℝ) := by
  rw [exists_Ioo_around_zero_iff_symm, Metric.mem_nhds_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  have hball : Metric.ball (0 : ℝ) ε = Set.Ioo (-ε) ε := by
    ext x
    simp [Metric.mem_ball, abs_lt]
  rw [hball]

/-- Equivalent formulation of `HasSteinhausProperty` using symmetric open intervals `(-ε, ε)`. -/
theorem hasSteinhausProperty_iff_symm_Ioo (μ : Measure ℝ) :
    HasSteinhausProperty μ ↔
      ∀ A : Set ℝ, NullMeasurableSet A μ → 0 < μ A →
        ∃ ε > (0 : ℝ), Set.Ioo (-ε) ε ⊆ A - A := by
  simp_rw [hasSteinhausProperty_def, exists_Ioo_around_zero_iff_symm]

/-- Equivalent formulation of `HasSteinhausProperty` via `A - A ∈ 𝓝 0`. -/
theorem hasSteinhausProperty_iff_mem_nhds_zero (μ : Measure ℝ) :
    HasSteinhausProperty μ ↔
      ∀ A : Set ℝ, NullMeasurableSet A μ → 0 < μ A → A - A ∈ 𝓝 (0 : ℝ) := by
  simp_rw [hasSteinhausProperty_def, exists_Ioo_around_zero_iff_mem_nhds]

/-- Equivalent formulation of `HasSteinhausProperty` via `(0 : ℝ) ∈ interior (A - A)`. -/
theorem hasSteinhausProperty_iff_zero_mem_interior (μ : Measure ℝ) :
    HasSteinhausProperty μ ↔
      ∀ A : Set ℝ, NullMeasurableSet A μ → 0 < μ A → (0 : ℝ) ∈ interior (A - A) := by
  simp_rw [hasSteinhausProperty_iff_mem_nhds_zero, mem_interior_iff_mem_nhds]

/-- On `ℝ`, the Steinhaus property over `μ`-null-measurable sets is equivalent to the same
condition quantified over Borel-measurable sets `MeasurableSet A`, with no extra assumptions on
`μ`. -/
theorem hasSteinhausProperty_iff_measurableSet (μ : Measure ℝ) :
    HasSteinhausProperty μ ↔
      ∀ A : Set ℝ, MeasurableSet A → 0 < μ A →
        ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Set.Ioo a b ⊆ A - A := by
  refine ⟨fun h A hA ↦ h A hA.nullMeasurableSet, fun h A hA hμA ↦ ?_⟩
  obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have hμB : 0 < μ B := by rwa [measure_congr hBae]
  obtain ⟨a, b, ha, hb, hsub⟩ := h B hBm hμB
  exact ⟨a, b, ha, hb, hsub.trans (sub_subset_sub hBA hBA)⟩

/-! ### 2. Disjoint-Translate Characterizations of Non-SP Measures -/

private lemma inter_add_singleton_eq_empty_iff (A : Set ℝ) (t : ℝ) :
    A ∩ (A + {t}) = ∅ ↔ t ∉ A - A := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty ht
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp ht
    refine hempty x ⟨hx, Set.mem_add.mpr ⟨y, hy, t, rfl, ?_⟩⟩
    linarith
  · rintro hnot x ⟨hx, hx'⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx'
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hnot (Set.mem_sub.mpr ⟨y + z, hx, y, hy, by ring⟩)

private lemma notMem_nhds_zero_iff_exists_seq {s : Set ℝ} :
    s ∉ 𝓝 (0 : ℝ) ↔ ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ n : ℕ, t n ∉ s := by
  constructor
  · intro hs
    have hex : ∀ n : ℕ,
        ∃ x : ℝ, x ∈ Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) ∧ x ∉ s := by
      intro n
      by_contra h
      push Not at h
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      exact hs (Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hpos) hpos) h)
    choose t ht_mem ht_notMem using hex
    refine ⟨t, tendsto_zero_iff_norm_tendsto_zero.mpr ?_, ht_notMem⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    exact (abs_lt.mpr (ht_mem n)).le
  · rintro ⟨t, ht, hnot⟩ hs
    obtain ⟨n, hn⟩ := (ht.eventually hs).exists
    exact hnot n hn

/-- A Borel measure `μ` on `ℝ` fails to have the Steinhaus property if and only if there exist a
Borel set `A` with `0 < μ A` and a sequence `t : ℕ → ℝ` converging to `0` such that
`A ∩ (A + {t n}) = ∅` for every `n : ℕ`. -/
theorem not_hasSteinhausProperty_iff_exists_measurableSet_disjoint_translate (μ : Measure ℝ) :
    ¬ HasSteinhausProperty μ ↔
      ∃ A : Set ℝ, MeasurableSet A ∧ 0 < μ A ∧
        ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ n : ℕ, A ∩ (A + {t n}) = ∅ := by
  rw [hasSteinhausProperty_iff_measurableSet]
  simp_rw [exists_Ioo_around_zero_iff_mem_nhds]
  push Not
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [notMem_nhds_zero_iff_exists_seq]
  simp_rw [inter_add_singleton_eq_empty_iff]

/-- A `σ`-finite Borel measure `μ` on `ℝ` fails to have the Steinhaus property if and only if
there exist a compact set `A ⊆ ℝ` with `0 < μ A` and a sequence `t : ℕ → ℝ` converging to `0`
such that `A ∩ (A + {t n}) = ∅` for every `n : ℕ`. -/
theorem not_hasSteinhausProperty_iff_exists_isCompact_disjoint_translate
    (μ : Measure ℝ) [SigmaFinite μ] :
    ¬ HasSteinhausProperty μ ↔
      ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧
        ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ n : ℕ, A ∩ (A + {t n}) = ∅ := by
  rw [not_hasSteinhausProperty_iff_exists_measurableSet_disjoint_translate]
  constructor
  · rintro ⟨B, hBm, hBpos, t, ht, hdisj⟩
    obtain ⟨K, hKB, hKc, hKpos⟩ := hBm.exists_lt_isCompact hBpos
    refine ⟨K, hKc, hKpos, t, ht, fun n ↦ subset_empty_iff.mp ?_⟩
    rw [← hdisj n]
    exact inter_subset_inter hKB (Set.add_subset_add_right hKB)
  · rintro ⟨A, hAc, hApos, t, ht, hdisj⟩
    exact ⟨A, hAc.isClosed.measurableSet, hApos, t, ht, hdisj⟩

/-! ### 3. Analytical Proof Ingredients: Convolution Continuity, Tonelli, and Set Difference -/

private lemma add_singleton_eq_preimage_neg_add (A : Set ℝ) (t : ℝ) :
    A + {t} = (fun x : ℝ ↦ -t + x) ⁻¹' A := by
  ext x
  simp only [Set.mem_add, Set.mem_singleton_iff, mem_preimage]
  refine ⟨?_, fun hx ↦ ⟨-t + x, hx, t, rfl, by ring⟩⟩
  rintro ⟨y, hy, _, rfl, rfl⟩
  convert hy using 1
  ring

private lemma measurableSet_add_singleton {A : Set ℝ} (hA : MeasurableSet A) (t : ℝ) :
    MeasurableSet (A + {t}) := by
  rw [add_singleton_eq_preimage_neg_add]
  exact measurable_const_add (-t) hA

private lemma indicator_inter_add_singleton_eq_mul (A : Set ℝ) (t x : ℝ) :
    (A ∩ (A + {t})).indicator (1 : ℝ → ℝ) x =
      A.indicator (1 : ℝ → ℝ) x * (-A).indicator (1 : ℝ → ℝ) (t - x) := by
  have hmem : x ∈ A + {t} ↔ t - x ∈ -A := by
    rw [add_singleton_eq_preimage_neg_add, mem_preimage, Set.mem_neg, neg_sub]
    exact Iff.of_eq (by congr 1; ring)
  by_cases hxA : x ∈ A <;> by_cases hxT : x ∈ A + {t}
  · rw [Set.indicator_of_mem (Set.mem_inter hxA hxT), Set.indicator_of_mem hxA,
      Set.indicator_of_mem (hmem.mp hxT), Pi.one_apply, Pi.one_apply, mul_one]
  · have hnotI : x ∉ A ∩ (A + {t}) := fun h ↦ hxT h.2
    have hneg : t - x ∉ -A := fun h ↦ hxT (hmem.mpr h)
    rw [Set.indicator_of_notMem hnotI, Set.indicator_of_notMem hneg, mul_zero]
  · have hnotI : x ∉ A ∩ (A + {t}) := fun h ↦ hxA h.1
    rw [Set.indicator_of_notMem hnotI, Set.indicator_of_notMem hxA, zero_mul]
  · have hnotI : x ∉ A ∩ (A + {t}) := fun h ↦ hxA h.1
    rw [Set.indicator_of_notMem hnotI, Set.indicator_of_notMem hxA, zero_mul]

/-- For every Borel set `A ⊆ ℝ` of finite Lebesgue measure and every `t : ℝ`, the indicator
convolution integrand `x ↦ 1_A(x) 1_{-A}(t - x)` is Bochner-integrable with respect to Lebesgue
measure `volume`. -/
theorem integrable_indicator_mul_indicator_neg {A : Set ℝ}
    (hA : MeasurableSet A) (hAfin : volume A ≠ ∞) (t : ℝ) :
    Integrable
      (fun x : ℝ ↦ A.indicator (1 : ℝ → ℝ) x * (-A).indicator (1 : ℝ → ℝ) (t - x))
      volume := by
  have hm : MeasurableSet (A ∩ (A + {t})) := hA.inter (measurableSet_add_singleton hA t)
  have hfin : volume (A ∩ (A + {t})) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt hAfin.lt_top).ne
  have hint : Integrable ((A ∩ (A + {t})).indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const hfin).integrable_indicator hm
  exact hint.congr (Eventually.of_forall (indicator_inter_add_singleton_eq_mul A t))

/-- For every Borel set `A ⊆ ℝ` and every `t : ℝ`, the real Lebesgue measure of `A ∩ (A + {t})`
equals the indicator convolution integral `∫ x, 1_A(x) 1_{-A}(t - x) d(volume)`. -/
theorem volume_real_inter_translate_eq_integral_indicator {A : Set ℝ}
    (hA : MeasurableSet A) (t : ℝ) :
    volume.real (A ∩ (A + {t})) =
      ∫ x, A.indicator (1 : ℝ → ℝ) x * (-A).indicator (1 : ℝ → ℝ) (t - x) ∂volume := by
  have hm : MeasurableSet (A ∩ (A + {t})) := hA.inter (measurableSet_add_singleton hA t)
  rw [← integral_indicator_one hm]
  exact integral_congr_ae (Eventually.of_forall (indicator_inter_add_singleton_eq_mul A t))

/-- At `t = 0`, the real Lebesgue measure of `A ∩ (A + {0})` equals `volume.real A`. -/
theorem volume_real_inter_translate_zero (A : Set ℝ) :
    volume.real (A ∩ (A + {(0 : ℝ)})) = volume.real A := by
  simp

/-- At `t = 0`, the indicator convolution integral of any Borel set `A ⊆ ℝ` evaluates to
`volume.real A`. -/
theorem integral_indicator_mul_indicator_neg_zero {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ x, A.indicator (1 : ℝ → ℝ) x * (-A).indicator (1 : ℝ → ℝ) ((0 : ℝ) - x) ∂volume) =
      volume.real A := by
  rw [← volume_real_inter_translate_eq_integral_indicator hA 0,
    volume_real_inter_translate_zero]

/-- For every Borel set `A ⊆ ℝ` of finite Lebesgue measure, the translation-overlap map
`t ↦ volume.real (A ∩ (A + {t}))` is continuous on `ℝ`. -/
theorem continuous_volume_real_inter_translate {A : Set ℝ}
    (hA : MeasurableSet A) (hAfin : volume A ≠ ∞) :
    Continuous fun t : ℝ ↦ volume.real (A ∩ (A + {t})) := by
  let f : ℝ → ℝ := A.indicator (1 : ℝ → ℝ)
  have hf_int : Integrable f volume := (integrableOn_const hAfin).integrable_indicator hA
  have hf_lp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf_int
  let F : Lp ℝ 1 volume := hf_lp.toLp f
  have hnorm_eq : ∀ t : ℝ,
      ‖(DomAddAct.mk (-t) +ᵥ F) - F‖ =
        2 * volume.real A - 2 * volume.real (A ∩ (A + {t})) := by
    intro t
    have hAt_m : MeasurableSet (A + {t}) := measurableSet_add_singleton hA t
    have hAt_vol : volume (A + {t}) = volume A := by
      rw [add_singleton_eq_preimage_neg_add, measure_preimage_add]
    have hgt_eq : (fun x : ℝ ↦ f (-t + x)) = (A + {t}).indicator (1 : ℝ → ℝ) := by
      ext x
      by_cases hx : x ∈ A + {t}
      · have hx' : -t + x ∈ A := by rwa [add_singleton_eq_preimage_neg_add, mem_preimage] at hx
        dsimp only [f]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        rfl
      · have hx' : -t + x ∉ A := by rwa [add_singleton_eq_preimage_neg_add, mem_preimage] at hx
        dsimp only [f]
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    have hgt_int : Integrable (fun x : ℝ ↦ f (-t + x)) volume := by
      rw [hgt_eq]
      exact (integrableOn_const (hAt_vol ▸ hAfin)).integrable_indicator hAt_m
    have hinter_m : MeasurableSet (A ∩ (A + {t})) := hA.inter hAt_m
    have hinter_fin : volume (A ∩ (A + {t})) < ∞ :=
      (measure_mono inter_subset_left).trans_lt hAfin.lt_top
    have hinter_int : Integrable ((A ∩ (A + {t})).indicator (1 : ℝ → ℝ)) volume :=
      (integrableOn_const hinter_fin.ne).integrable_indicator hinter_m
    have hpnt : ∀ x : ℝ,
        |f (-t + x) - f x| =
          f x + f (-t + x) - 2 * (A ∩ (A + {t})).indicator (1 : ℝ → ℝ) x := by
      intro x
      have hx_iff : -t + x ∈ A ↔ x ∈ A + {t} := by
        rw [add_singleton_eq_preimage_neg_add, mem_preimage]
      by_cases hx1 : x ∈ A <;> by_cases hx2 : x ∈ A + {t}
      · have hx2' : -t + x ∈ A := hx_iff.mpr hx2
        rw [Set.indicator_of_mem (Set.mem_inter hx1 hx2)]
        dsimp only [f]
        rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2', Pi.one_apply]
        norm_num
      · have hnotI : x ∉ A ∩ (A + {t}) := fun h ↦ hx2 h.2
        have hx2' : -t + x ∉ A := fun h ↦ hx2 (hx_iff.mp h)
        rw [Set.indicator_of_notMem hnotI]
        dsimp only [f]
        rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2', Pi.one_apply]
        norm_num
      · have hnotI : x ∉ A ∩ (A + {t}) := fun h ↦ hx1 h.1
        have hx2' : -t + x ∈ A := hx_iff.mpr hx2
        rw [Set.indicator_of_notMem hnotI]
        dsimp only [f]
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2', Pi.one_apply]
        norm_num
      · have hnotI : x ∉ A ∩ (A + {t}) := fun h ↦ hx1 h.1
        have hx2' : -t + x ∉ A := fun h ↦ hx2 (hx_iff.mp h)
        rw [Set.indicator_of_notMem hnotI]
        dsimp only [f]
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2']
        norm_num
    have h1 : ((DomAddAct.mk (-t) +ᵥ F : Lp ℝ 1 volume) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ F (-t + x) :=
      DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-t)) F
    have h2 : (fun x : ℝ ↦ F (-t + x)) =ᵐ[volume] fun x ↦ f (-t + x) :=
      (measurePreserving_add_left volume (-t)).quasiMeasurePreserving.ae hf_lp.coeFn_toLp
    rw [L1.norm_eq_integral_norm]
    have hae : (fun x : ℝ ↦ ‖(((DomAddAct.mk (-t) +ᵥ F) - F : Lp ℝ 1 volume) : ℝ → ℝ) x‖) =ᵐ[volume]
        fun x ↦ f x + f (-t + x) - 2 * (A ∩ (A + {t})).indicator (1 : ℝ → ℝ) x := by
      filter_upwards [Lp.coeFn_sub (DomAddAct.mk (-t) +ᵥ F) F, h1, h2, hf_lp.coeFn_toLp]
        with x hsub h1x h2x hFx
      rw [hsub, Pi.sub_apply, h1x, h2x, hFx, Real.norm_eq_abs, hpnt x]
    have hsum_int : Integrable (fun x : ℝ ↦ f x + f (-t + x)) volume := hf_int.add hgt_int
    rw [integral_congr_ae hae, integral_sub hsum_int (hinter_int.const_mul 2),
      integral_add hf_int hgt_int, integral_const_mul]
    have hint_f : ∫ x, f x ∂volume = volume.real A := integral_indicator_one hA
    have hint_gt : ∫ x, f (-t + x) ∂volume = volume.real A := by
      rw [hgt_eq, integral_indicator_one hAt_m, measureReal_def, hAt_vol, ← measureReal_def]
    have hint_inter : ∫ x, (A ∩ (A + {t})).indicator (1 : ℝ → ℝ) x ∂volume =
        volume.real (A ∩ (A + {t})) :=
      integral_indicator_one hinter_m
    rw [hint_f, hint_gt, hint_inter]
    ring
  have hcont_diff : Continuous fun t : ℝ ↦ (DomAddAct.mk (-t) +ᵥ F) - F := by
    have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    exact ((DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const).sub
      continuous_const
  have hcont_rhs : Continuous fun t : ℝ ↦
      volume.real A - ‖(DomAddAct.mk (-t) +ᵥ F) - F‖ / 2 :=
    continuous_const.sub (hcont_diff.norm.div_const 2)
  refine hcont_rhs.congr fun t ↦ ?_
  rw [hnorm_eq t]
  ring

/-- For every Borel set `A ⊆ ℝ` of finite Lebesgue measure, the indicator convolution
`t ↦ ∫ x, 1_A(x) 1_{-A}(t - x) d(volume)` is continuous on `ℝ`. -/
theorem continuous_integral_indicator_mul_indicator_neg {A : Set ℝ}
    (hA : MeasurableSet A) (hAfin : volume A ≠ ∞) :
    Continuous fun t : ℝ ↦
      ∫ x, A.indicator (1 : ℝ → ℝ) x * (-A).indicator (1 : ℝ → ℝ) (t - x) ∂volume :=
  (continuous_volume_real_inter_translate hA hAfin).congr
    (volume_real_inter_translate_eq_integral_indicator hA)

/-- If `A ⊆ ℝ` is compact and admits a sequence `t_n → 0` such that `A ∩ (A + {t n}) = ∅` for
all `n : ℕ`, then `volume A = 0`. -/
theorem volume_eq_zero_of_isCompact_disjoint_translate {A : Set ℝ} (hA : IsCompact A)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hdisj : ∀ n : ℕ, A ∩ (A + {t n}) = ∅) :
    volume A = 0 := by
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hAfin : volume A ≠ ∞ := hA.measure_lt_top.ne
  have hcont := continuous_volume_real_inter_translate hAm hAfin
  have htend : Tendsto (fun n : ℕ ↦ volume.real (A ∩ (A + {t n}))) atTop
      (𝓝 (volume.real (A ∩ (A + {(0 : ℝ)})))) :=
    (hcont.continuousAt.tendsto).comp ht
  have hzero_seq : (fun n : ℕ ↦ volume.real (A ∩ (A + {t n}))) = fun _ ↦ 0 := by
    ext n
    rw [hdisj n]
    simp
  rw [hzero_seq, volume_real_inter_translate_zero] at htend
  have hreal_zero : volume.real A = 0 := tendsto_nhds_unique htend tendsto_const_nhds
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
  exact hreal_zero.resolve_right hAfin

/-- For every `σ`-finite Borel measure `μ` on `ℝ` and every Borel set `A ⊆ ℝ` with
`volume A = 0`, one has `μ (A + {t}) = 0` for Lebesgue-almost every `t ∈ ℝ`. -/
theorem ae_measure_add_singleton_eq_zero_of_volume_eq_zero
    (μ : Measure ℝ) [SigmaFinite μ] {A : Set ℝ} (hA : MeasurableSet A) (hvol : volume A = 0) :
    ∀ᵐ t ∂volume, μ (A + {t}) = 0 := by
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ A.indicator (1 : ℝ → ℝ≥0∞) (p.2 - p.1)
  have hΦ : Measurable Φ :=
    (measurable_one.indicator hA).comp (measurable_snd.sub measurable_fst)
  have hμ_eq : ∀ t : ℝ, μ (A + {t}) = ∫⁻ x, Φ (t, x) ∂μ := by
    intro t
    rw [← lintegral_indicator_one (measurableSet_add_singleton hA t)]
    refine lintegral_congr fun x ↦ ?_
    have hx_iff : x ∈ A + {t} ↔ x - t ∈ A := by
      rw [add_singleton_eq_preimage_neg_add, mem_preimage, sub_eq_neg_add]
    by_cases hx : x ∈ A + {t}
    · have hx' : x - t ∈ A := hx_iff.mp hx
      dsimp only [Φ]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      rfl
    · have hx' : x - t ∉ A := fun h ↦ hx (hx_iff.mpr h)
      dsimp only [Φ]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have hmeas_fn : Measurable fun t : ℝ ↦ μ (A + {t}) := by
    simp_rw [hμ_eq]
    exact hΦ.lintegral_prod_right'
  have hlint_zero : ∫⁻ t, μ (A + {t}) ∂volume = 0 := by
    simp_rw [hμ_eq]
    rw [lintegral_lintegral_swap hΦ.aemeasurable]
    have hinner : ∀ x : ℝ, ∫⁻ t, Φ (t, x) ∂volume = 0 := by
      intro x
      dsimp only [Φ]
      rw [lintegral_sub_left_eq_self (fun u ↦ A.indicator (1 : ℝ → ℝ≥0∞) u) x,
        lintegral_indicator_one hA, hvol]
    simp [hinner]
  exact (lintegral_eq_zero_iff hmeas_fn).mp hlint_zero

/-- For every `σ`-finite Borel measure `μ` on `ℝ` and every Borel set `A ⊆ ℝ` with
`volume A = 0`, there exists a sequence `t : ℕ → ℝ` converging to `0` such that
`μ (A + {t n}) = 0` for all `n : ℕ`. -/
theorem exists_seq_tendsto_zero_measure_add_singleton_eq_zero
    (μ : Measure ℝ) [SigmaFinite μ] {A : Set ℝ} (hA : MeasurableSet A) (hvol : volume A = 0) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ n : ℕ, μ (A + {t n}) = 0 := by
  have hae := ae_measure_add_singleton_eq_zero_of_volume_eq_zero μ hA hvol
  rw [ae_iff] at hae
  have hex : ∀ n : ℕ, ∃ x : ℝ,
      x ∈ Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) ∧ μ (A + {x}) = 0 := by
    intro n
    by_contra h
    push Not at h
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hvol_pos :
        0 < volume (Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) :=
      isOpen_Ioo.measure_pos volume ⟨0, neg_lt_zero.mpr hpos, hpos⟩
    exact hvol_pos.ne' (measure_mono_null (fun x hx ↦ h x hx) hae)
  choose t ht_mem ht_zero using hex
  refine ⟨t, tendsto_zero_iff_norm_tendsto_zero.mpr ?_, ht_zero⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.norm_eq_abs]
  exact (abs_lt.mpr (ht_mem n)).le

/-- Given a compact set `K ⊆ ℝ` with `0 < μ K` and `μ K ≠ ∞`, together with `t_n → 0` satisfying
`μ (K + {t n}) → 0`, there exists a strictly increasing subsequence `φ : ℕ → ℕ` such that
`μ (K + {t (φ k)}) < μ K / 2 ^ (k + 2)` for every `k : ℕ`, and the Borel difference set
`A' = K \ ⋃ k, (K + {t (φ k)})` satisfies `MeasurableSet A'`, `μ K / 2 < μ A'`,
`A' ∩ (A' + {t (φ k)}) = ∅` for all `k : ℕ`, and `Tendsto (t ∘ φ) atTop (𝓝 0)`. -/
theorem exists_strictMono_diff_iUnion_translate_disjoint {μ : Measure ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hKpos : 0 < μ K) (hKfin : μ K ≠ ∞) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hμt : Tendsto (fun n ↦ μ (K + {t n})) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ k : ℕ, μ (K + {t (φ k)}) < μ K / 2 ^ (k + 2)) ∧
      MeasurableSet (K \ ⋃ k : ℕ, (K + {t (φ k)})) ∧
      μ K / 2 < μ (K \ ⋃ k : ℕ, (K + {t (φ k)})) ∧
      (∀ k : ℕ,
        (K \ ⋃ j : ℕ, (K + {t (φ j)})) ∩ ((K \ ⋃ j : ℕ, (K + {t (φ j)})) + {t (φ k)}) = ∅) ∧
      Tendsto (t ∘ φ) atTop (𝓝 0) := by
  have hev : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, μ (K + {t n}) < μ K / 2 ^ (k + 2) := by
    intro k
    have hbound_pos : 0 < μ K / 2 ^ (k + 2) :=
      ENNReal.div_pos hKpos.ne' (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    exact Filter.eventually_atTop.mp (hμt.eventually (Iio_mem_nhds hbound_pos))
  choose N hN using hev
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1))) k
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_ge : ∀ k : ℕ, N k ≤ φ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right (φ m + 1) (N (m + 1))
  have hφ_lt : ∀ k : ℕ, μ (K + {t (φ k)}) < μ K / 2 ^ (k + 2) :=
    fun k ↦ hN k (φ k) (hφ_ge k)
  let A' : Set ℝ := K \ ⋃ k : ℕ, (K + {t (φ k)})
  have hA'_m : MeasurableSet A' :=
    hK.isClosed.measurableSet.diff
      (MeasurableSet.iUnion fun k ↦ measurableSet_add_singleton hK.isClosed.measurableSet _)
  have htail_le : (∑' k : ℕ, μ (K + {t (φ (k + 1))})) ≤ μ K / 4 := by
    have hterm : ∀ k : ℕ, μ (K + {t (φ (k + 1))}) ≤ (μ K / 8) * (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      refine (hφ_lt (k + 1)).le.trans ?_
      rw [show k + 1 + 2 = 3 + k by omega, pow_add, show (2 : ℝ≥0∞) ^ 3 = 8 by norm_num,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ENNReal.inv_pow]
      exact le_of_eq (by ring)
    calc ∑' k : ℕ, μ (K + {t (φ (k + 1))})
        ≤ ∑' k : ℕ, (μ K / 8) * (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum hterm
      _ = (μ K / 8) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = (μ K / 8) * 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      _ = μ K / 4 := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_comm _ (2 : ℝ≥0∞), ← mul_assoc]
          congr 1
          rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have htail_fin : (∑' k : ℕ, μ (K + {t (φ (k + 1))})) ≠ ∞ :=
    (htail_le.trans_lt (ENNReal.div_lt_top hKfin (by norm_num))).ne
  have hsum_lt : (∑' k : ℕ, μ (K + {t (φ k)})) < μ K / 2 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have h0_lt : μ (K + {t (φ 0)}) < μ K / 4 := by
      simpa [show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] using hφ_lt 0
    have hquarter_add : μ K / 4 + μ K / 4 = μ K / 2 := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← add_mul]
      congr 1
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    exact (ENNReal.add_lt_add_of_lt_of_le htail_fin h0_lt htail_le).trans_eq hquarter_add
  have hμA'_gt : μ K / 2 < μ A' := by
    by_contra hle
    push Not at hle
    have hcov : K ⊆ A' ∪ ⋃ k : ℕ, (K + {t (φ k)}) := fun x hx ↦ by
      by_cases hxU : x ∈ ⋃ k : ℕ, (K + {t (φ k)})
      · exact Or.inr hxU
      · exact Or.inl ⟨hx, hxU⟩
    have hsub : μ K ≤ μ A' + ∑' k : ℕ, μ (K + {t (φ k)}) :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_iUnion_le _)))
    have hA'_fin : μ A' ≠ ∞ :=
      (hle.trans_lt (ENNReal.div_lt_top hKfin (by norm_num))).ne
    have hhalf_add : μ K / 2 + μ K / 2 = μ K := ENNReal.add_halves (μ K)
    have hlt_self : μ K < μ K :=
      calc μ K ≤ μ A' + ∑' k : ℕ, μ (K + {t (φ k)}) := hsub
        _ < μ K / 2 + μ K / 2 := ENNReal.add_lt_add_of_le_of_lt hA'_fin hle hsum_lt
        _ = μ K := hhalf_add
    exact lt_irrefl (μ K) hlt_self
  have hdisj : ∀ k : ℕ, A' ∩ (A' + {t (φ k)}) = ∅ := by
    intro k
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxA', hxT⟩
    have hx_sub : x ∈ K + {t (φ k)} :=
      Set.add_subset_add_right sdiff_subset hxT
    exact hxA'.2 (mem_iUnion.mpr ⟨k, hx_sub⟩)
  exact ⟨φ, hφ_mono, hφ_lt, hA'_m, hμA'_gt, hdisj, ht.comp hφ_mono.tendsto_atTop⟩

/-! ### 4. Equivalent Characterizations of Measures Failing the Steinhaus Property -/

private lemma exists_isCompact_subset_pos_ne_top (μ : Measure ℝ) [SigmaFinite μ] {A : Set ℝ}
    (hA : MeasurableSet A) (hApos : 0 < μ A) :
    ∃ K ⊆ A, IsCompact K ∧ 0 < μ K ∧ μ K ≠ ∞ := by
  have hcov : A = ⋃ n : ℕ, A ∩ spanningSets μ n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hpos_union : 0 < μ (⋃ n : ℕ, A ∩ spanningSets μ n) := hcov ▸ hApos
  have hne : ¬ ∀ n : ℕ, μ (A ∩ spanningSets μ n) = 0 := fun hall ↦
    hpos_union.ne' (measure_iUnion_null_iff.mpr hall)
  push Not at hne
  obtain ⟨n, hn⟩ := hne
  have hBm : MeasurableSet (A ∩ spanningSets μ n) :=
    hA.inter (measurableSet_spanningSets μ n)
  have hBfin : μ (A ∩ spanningSets μ n) < ∞ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
  obtain ⟨K, hKB, hKc, hKpos⟩ := hBm.exists_lt_isCompact (pos_iff_ne_zero.mpr hn)
  exact ⟨K, hKB.trans inter_subset_left, hKc, hKpos, ((measure_mono hKB).trans_lt hBfin).ne⟩

/-- Equivalent characterizations of failure of the Steinhaus property for any `σ`-finite Borel
measure `μ` on `ℝ`:
1. `¬ HasSteinhausProperty μ`;
2. there exists a compact set `A ⊆ ℝ` with `0 < μ A` and `volume A = 0`;
3. there exists a compact set `A ⊆ ℝ` with `0 < μ A` and a sequence `t : ℕ → ℝ` converging to `0`
   such that `μ (A + {t n}) → 0` as `n → ∞`. -/
theorem not_hasSteinhausProperty_tfae (μ : Measure ℝ) [SigmaFinite μ] :
    List.TFAE
      [¬ HasSteinhausProperty μ,
       ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧ volume A = 0,
       ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧
         ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
           Tendsto (fun n ↦ μ (A + {t n})) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := by
    rw [not_hasSteinhausProperty_iff_exists_isCompact_disjoint_translate]
    rintro ⟨A, hAc, hApos, t, ht, hdisj⟩
    exact ⟨A, hAc, hApos, volume_eq_zero_of_isCompact_disjoint_translate hAc ht hdisj⟩
  tfae_have 2 → 3 := by
    rintro ⟨A, hAc, hApos, hvol⟩
    obtain ⟨t, ht, hzero⟩ :=
      exists_seq_tendsto_zero_measure_add_singleton_eq_zero μ hAc.isClosed.measurableSet hvol
    refine ⟨A, hAc, hApos, t, ht, ?_⟩
    simp_rw [hzero]
    exact tendsto_const_nhds
  tfae_have 3 → 1 := by
    rintro ⟨A, hAc, hApos, t, ht, hμt⟩
    obtain ⟨K, hKA, hKc, hKpos, hKfin⟩ :=
      exists_isCompact_subset_pos_ne_top μ hAc.isClosed.measurableSet hApos
    have hKt : Tendsto (fun n ↦ μ (K + {t n})) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      filter_upwards [hμt.eventually (Iio_mem_nhds hε)] with n hn
      exact ((measure_mono (Set.add_subset_add_right hKA)).trans_lt hn).le
    obtain ⟨φ, _, _, hA'_m, hμA'_gt, hdisj, htφ⟩ :=
      exists_strictMono_diff_iUnion_translate_disjoint hKc hKpos hKfin ht hKt
    have hA'_pos : 0 < μ (K \ ⋃ k : ℕ, (K + {t (φ k)})) :=
      (ENNReal.div_pos hKpos.ne' ENNReal.ofNat_ne_top).trans hμA'_gt
    rw [not_hasSteinhausProperty_iff_exists_measurableSet_disjoint_translate]
    exact ⟨K \ ⋃ k : ℕ, (K + {t (φ k)}), hA'_m, hA'_pos, t ∘ φ, htφ, hdisj⟩
  tfae_finish

/-- Equivalent characterizations of failure of the Steinhaus property for any locally finite Borel
measure `μ` on `ℝ`, with real-valued translate mass `μ.real (A + {t n}) → 0` in the third
condition. -/
theorem not_hasSteinhausProperty_locallyFinite_tfae
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    List.TFAE
      [¬ HasSteinhausProperty μ,
       ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧ volume A = 0,
       ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧
         ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
           Tendsto (fun n ↦ μ.real (A + {t n})) atTop (𝓝 0)] := by
  have htfae := not_hasSteinhausProperty_tfae μ
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 2 → 3 := by
    rintro ⟨A, hAc, hApos, hvol⟩
    obtain ⟨t, ht, hzero⟩ :=
      exists_seq_tendsto_zero_measure_add_singleton_eq_zero μ hAc.isClosed.measurableSet hvol
    refine ⟨A, hAc, hApos, t, ht, ?_⟩
    simp_rw [measureReal_def, hzero, ENNReal.toReal_zero]
    exact tendsto_const_nhds
  tfae_have 3 → 1 := by
    rintro ⟨A, hAc, hApos, t, ht, hreal⟩
    have hμt : Tendsto (fun n ↦ μ (A + {t n})) atTop (𝓝 0) := by
      have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (μ.real (A + {t n}))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      refine hofReal.congr fun n ↦ ?_
      have hfin : μ (A + {t n}) ≠ ∞ := (hAc.add isCompact_singleton).measure_lt_top.ne
      rw [measureReal_def, ENNReal.ofReal_toReal hfin]
    have h31 :
        (∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧
          ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
            Tendsto (fun n ↦ μ (A + {t n})) atTop (𝓝 0)) ↔
          ¬ HasSteinhausProperty μ :=
      htfae.out 3 1
    exact h31.mp ⟨A, hAc, hApos, t, ht, hμt⟩
  tfae_finish

/-- For any `σ`-finite Borel measure `μ` on `ℝ`, `¬ HasSteinhausProperty μ` holds if and only if
there exists a compact set `A ⊆ ℝ` with `0 < μ A` and `volume A = 0`. -/
theorem not_hasSteinhausProperty_iff_exists_isCompact_volume_zero
    (μ : Measure ℝ) [SigmaFinite μ] :
    ¬ HasSteinhausProperty μ ↔ ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧ volume A = 0 :=
  (not_hasSteinhausProperty_tfae μ).out 1 2

/-- For any `σ`-finite Borel measure `μ` on `ℝ`, `¬ HasSteinhausProperty μ` holds if and only if
there exist a compact set `A ⊆ ℝ` with `0 < μ A` and a sequence `t_n → 0` with
`μ (A + {t n}) → 0`. -/
theorem not_hasSteinhausProperty_iff_exists_isCompact_tendsto_measure_zero
    (μ : Measure ℝ) [SigmaFinite μ] :
    ¬ HasSteinhausProperty μ ↔
      ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧
        ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
          Tendsto (fun n ↦ μ (A + {t n})) atTop (𝓝 0) :=
  (not_hasSteinhausProperty_tfae μ).out 1 3

/-- For any locally finite Borel measure `μ` on `ℝ`, `¬ HasSteinhausProperty μ` holds if and only
if there exist a compact set `A ⊆ ℝ` with `0 < μ A` and a sequence `t_n → 0` with
`μ.real (A + {t n}) → 0`. -/
theorem not_hasSteinhausProperty_iff_exists_isCompact_tendsto_measureReal_zero
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    ¬ HasSteinhausProperty μ ↔
      ∃ A : Set ℝ, IsCompact A ∧ 0 < μ A ∧
        ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
          Tendsto (fun n ↦ μ.real (A + {t n})) atTop (𝓝 0) :=
  (not_hasSteinhausProperty_locallyFinite_tfae μ).out 1 3

/-! ### 5. Converse to Steinhaus's Theorem -/

/-- Every Borel measure `μ` on `ℝ` that is absolutely continuous with respect to Lebesgue measure
`volume` has the Steinhaus property (requiring no finiteness or regularity assumptions on `μ`). -/
theorem hasSteinhausProperty_of_absolutelyContinuous {μ : Measure ℝ} (hμ : μ ≪ volume) :
    HasSteinhausProperty μ := by
  rw [hasSteinhausProperty_iff_measurableSet]
  intro A hAm hμA
  have hvol_pos : 0 < volume A :=
    pos_iff_ne_zero.mpr fun hvol0 ↦ hμA.ne' (hμ hvol0)
  have hnhds : A - A ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume A hAm hvol_pos
  exact (exists_Ioo_around_zero_iff_mem_nhds (A - A)).mpr hnhds

/-- Converse to Steinhaus's theorem for `σ`-finite Borel measures on `ℝ`: a `σ`-finite Borel
measure `μ` on `ℝ` has the Steinhaus property if and only if `μ` is absolutely continuous with
respect to Lebesgue measure `volume`. -/
theorem hasSteinhausProperty_iff_absolutelyContinuous_of_sigmaFinite
    (μ : Measure ℝ) [SigmaFinite μ] :
    HasSteinhausProperty μ ↔ μ ≪ volume := by
  refine ⟨fun hSP ↦ Measure.AbsolutelyContinuous.mk fun B hBm hvolB ↦ ?_,
    hasSteinhausProperty_of_absolutelyContinuous⟩
  by_contra hμB
  obtain ⟨K, hKB, hKc, hKpos⟩ := hBm.exists_lt_isCompact (pos_iff_ne_zero.mpr hμB)
  have hvolK : volume K = 0 := measure_mono_null hKB hvolB
  exact (not_hasSteinhausProperty_iff_exists_isCompact_volume_zero μ).mpr
    ⟨K, hKc, hKpos, hvolK⟩ hSP

/-- Converse to Steinhaus's theorem for locally finite Borel measures on `ℝ`: a locally finite
Borel measure `μ` on `ℝ` has the Steinhaus property if and only if `μ` is absolutely continuous
with respect to Lebesgue measure `volume`. -/
theorem hasSteinhausProperty_iff_absolutelyContinuous
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    HasSteinhausProperty μ ↔ μ ≪ volume :=
  hasSteinhausProperty_iff_absolutelyContinuous_of_sigmaFinite μ

/-! ### 6. Examples, Intended-Domain Witnesses, and Sharpness of `σ`-Finiteness -/

/-- Lebesgue measure `volume` on `ℝ` has the Steinhaus property. -/
theorem hasSteinhausProperty_volume : HasSteinhausProperty (volume : Measure ℝ) :=
  hasSteinhausProperty_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl

/-- For every `x : ℝ`, the Dirac point-mass measure `Measure.dirac x` does not have the Steinhaus
property. -/
theorem not_hasSteinhausProperty_dirac (x : ℝ) :
    ¬ HasSteinhausProperty (Measure.dirac x) := by
  rw [not_hasSteinhausProperty_iff_exists_isCompact_volume_zero]
  refine ⟨{x}, isCompact_singleton, ?_, Real.volume_singleton⟩
  simp

/-- The Cantor–Lebesgue probability measure `TauCeti.cantorStieltjesFunction.measure` does not
have the Steinhaus property. -/
theorem not_hasSteinhausProperty_cantorMeasure :
    ¬ HasSteinhausProperty TauCeti.cantorStieltjesFunction.measure := by
  intro hSP
  have hac : TauCeti.cantorStieltjesFunction.measure ≪ volume :=
    (hasSteinhausProperty_iff_absolutelyContinuous
      TauCeti.cantorStieltjesFunction.measure).mp hSP
  obtain ⟨S, hSm, hμS, hvolSc⟩ := TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume
  have hμSc : TauCeti.cantorStieltjesFunction.measure Sᶜ = 0 := hac hvolSc
  have huniv_zero : TauCeti.cantorStieltjesFunction.measure Set.univ = 0 := by
    rw [← measure_add_measure_compl hSm, hμS, hμSc, add_zero]
  have huniv_one : TauCeti.cantorStieltjesFunction.measure Set.univ = 1 := measure_univ
  exact zero_ne_one (huniv_zero.symm.trans huniv_one)

/-- Smooth-density non-translation-invariant Borel measure `dμ(x) = exp(-x²) dx` on `ℝ`. -/
noncomputable def gaussianDensityMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2)))

/-- Definitional unfolding of `gaussianDensityMeasure`. -/
theorem gaussianDensityMeasure_def :
    gaussianDensityMeasure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2))) := by
  rfl

/-- `gaussianDensityMeasure` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_gaussianDensityMeasure : IsFiniteMeasure gaussianDensityMeasure := by
  rw [gaussianDensityMeasure_def]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  exact isFiniteMeasure_withDensity_ofReal hint.2

/-- Typeclass instance witnessing finiteness of `gaussianDensityMeasure`. -/
instance : IsFiniteMeasure gaussianDensityMeasure := isFiniteMeasure_gaussianDensityMeasure

/-- `gaussianDensityMeasure` is a locally finite Borel measure on `ℝ`. -/
theorem isLocallyFiniteMeasure_gaussianDensityMeasure :
    IsLocallyFiniteMeasure gaussianDensityMeasure :=
  inferInstance

/-- `gaussianDensityMeasure` is nonzero. -/
theorem gaussianDensityMeasure_ne_zero : gaussianDensityMeasure ≠ 0 := by
  intro hzero
  have h0 : gaussianDensityMeasure (Set.Icc 0 1) = 0 := by simp [hzero]
  rw [gaussianDensityMeasure_def, withDensity_apply _ measurableSet_Icc] at h0
  have hle : ∫⁻ _x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-1)) ∂volume ≤
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-x ^ 2)) ∂volume := by
    refine setLIntegral_mono (by fun_prop) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hx.1, hx.2]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one, h0] at hle
  have hpos : 0 < ENNReal.ofReal (Real.exp (-1)) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact hpos.ne' (le_zero_iff.mp hle)

/-- `gaussianDensityMeasure` is absolutely continuous with respect to `volume`. -/
theorem absolutelyContinuous_gaussianDensityMeasure : gaussianDensityMeasure ≪ volume := by
  rw [gaussianDensityMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- `gaussianDensityMeasure` satisfies the Steinhaus property despite not being a Haar measure. -/
theorem hasSteinhausProperty_gaussianDensityMeasure :
    HasSteinhausProperty gaussianDensityMeasure :=
  hasSteinhausProperty_of_absolutelyContinuous absolutelyContinuous_gaussianDensityMeasure

/-- `gaussianDensityMeasure` is not translation-invariant, confirming that
`hasSteinhausProperty_iff_absolutelyContinuous` applies strictly beyond Haar measures. -/
theorem not_isAddLeftInvariant_gaussianDensityMeasure :
    ¬ gaussianDensityMeasure.IsAddLeftInvariant := by
  intro hinv
  have hpre : (fun x : ℝ ↦ -2 + x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc 2 3 := by
    ext x
    simp only [mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have heq : gaussianDensityMeasure (Set.Icc 2 3) = gaussianDensityMeasure (Set.Icc 0 1) := by
    rw [← hpre, measure_preimage_add]
  have hlow : ENNReal.ofReal (Real.exp (-1)) ≤ gaussianDensityMeasure (Set.Icc 0 1) := by
    rw [gaussianDensityMeasure_def, withDensity_apply _ measurableSet_Icc]
    calc ENNReal.ofReal (Real.exp (-1))
        = ∫⁻ _x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-1)) ∂volume := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-x ^ 2)) ∂volume := by
            refine setLIntegral_mono (by fun_prop) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            exact Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
  have hhigh : gaussianDensityMeasure (Set.Icc 2 3) ≤ ENNReal.ofReal (Real.exp (-4)) := by
    rw [gaussianDensityMeasure_def, withDensity_apply _ measurableSet_Icc]
    calc ∫⁻ x in Set.Icc (2 : ℝ) 3, ENNReal.ofReal (Real.exp (-x ^ 2)) ∂volume
        ≤ ∫⁻ _x in Set.Icc (2 : ℝ) 3, ENNReal.ofReal (Real.exp (-4)) ∂volume := by
            refine setLIntegral_mono (by fun_prop) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            exact Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
      _ = ENNReal.ofReal (Real.exp (-4)) := by
            rw [setLIntegral_const, Real.volume_Icc, show (3 : ℝ) - 2 = 1 by ring,
              ENNReal.ofReal_one, mul_one]
  have hlt : ENNReal.ofReal (Real.exp (-4)) < ENNReal.ofReal (Real.exp (-1)) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by norm_num))
  exact (hlt.trans_le (hlow.trans (heq ▸ hhigh))).false

/-- Mixed finite Borel measure combining Lebesgue measure on `[0, 1]` with the Cantor–Lebesgue
measure, possessing both a nontrivial absolutely continuous component and a singular component. -/
noncomputable def mixedLebesgueCantorMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 1) + TauCeti.cantorStieltjesFunction.measure

/-- Definitional unfolding of `mixedLebesgueCantorMeasure`. -/
theorem mixedLebesgueCantorMeasure_def :
    mixedLebesgueCantorMeasure =
      volume.restrict (Set.Icc 0 1) + TauCeti.cantorStieltjesFunction.measure := by
  rfl

/-- `mixedLebesgueCantorMeasure` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_mixedLebesgueCantorMeasure :
    IsFiniteMeasure mixedLebesgueCantorMeasure := by
  rw [mixedLebesgueCantorMeasure_def]
  have : Fact (volume (Set.Icc (0 : ℝ) 1) < ∞) := ⟨isCompact_Icc.measure_lt_top⟩
  infer_instance

/-- Typeclass instance witnessing finiteness of `mixedLebesgueCantorMeasure`. -/
instance : IsFiniteMeasure mixedLebesgueCantorMeasure :=
  isFiniteMeasure_mixedLebesgueCantorMeasure

/-- `mixedLebesgueCantorMeasure` is a locally finite Borel measure on `ℝ`. -/
theorem isLocallyFiniteMeasure_mixedLebesgueCantorMeasure :
    IsLocallyFiniteMeasure mixedLebesgueCantorMeasure :=
  inferInstance

/-- `mixedLebesgueCantorMeasure` is not absolutely continuous with respect to `volume`. -/
theorem not_absolutelyContinuous_mixedLebesgueCantorMeasure :
    ¬ (mixedLebesgueCantorMeasure ≪ volume) := by
  intro hac
  obtain ⟨S, hSm, hμS, hvolSc⟩ := TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume
  have hmixed_Sc : mixedLebesgueCantorMeasure Sᶜ = 0 := hac hvolSc
  rw [mixedLebesgueCantorMeasure_def, add_apply, add_eq_zero] at hmixed_Sc
  have huniv_zero : TauCeti.cantorStieltjesFunction.measure Set.univ = 0 := by
    rw [← measure_add_measure_compl hSm, hμS, hmixed_Sc.2, add_zero]
  have huniv_one : TauCeti.cantorStieltjesFunction.measure Set.univ = 1 := measure_univ
  exact zero_ne_one (huniv_zero.symm.trans huniv_one)

/-- `mixedLebesgueCantorMeasure` fails to have the Steinhaus property despite having a nonzero
absolutely continuous component. -/
theorem not_hasSteinhausProperty_mixedLebesgueCantorMeasure :
    ¬ HasSteinhausProperty mixedLebesgueCantorMeasure := by
  rw [hasSteinhausProperty_iff_absolutelyContinuous]
  exact not_absolutelyContinuous_mixedLebesgueCantorMeasure

/-- Sharpness of `[SigmaFinite μ]` in the three-way equivalence for `¬ HasSteinhausProperty μ`:
counting measure `Measure.count : Measure ℝ` fails `HasSteinhausProperty` and admits a compact
Lebesgue-null set `{0}` of positive counting measure, yet no compact set of positive counting
measure can have `Measure.count (A + {t n}) → 0`. -/
theorem count_not_hasSteinhausProperty_and_not_tendsto_translate_zero :
    ¬ HasSteinhausProperty (Measure.count : Measure ℝ) ∧
      (∃ A : Set ℝ, IsCompact A ∧ 0 < Measure.count A ∧ volume A = 0) ∧
      ¬ (∃ A : Set ℝ, IsCompact A ∧ 0 < Measure.count A ∧
        ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
          Tendsto (fun n ↦ Measure.count (A + {t n})) atTop (𝓝 0)) := by
  refine ⟨?_, ⟨{(0 : ℝ)}, isCompact_singleton, by simp, Real.volume_singleton⟩, ?_⟩
  · intro hSP
    obtain ⟨a, b, _, hb, hsub⟩ :=
      hSP {(0 : ℝ)} (measurableSet_singleton 0).nullMeasurableSet (by simp)
    have hmem : b / 2 ∈ ({(0 : ℝ)} : Set ℝ) - {(0 : ℝ)} := hsub ⟨by linarith, by linarith⟩
    simp only [Set.sub_singleton, Set.mem_image, Set.mem_singleton_iff, sub_zero,
      exists_eq_left] at hmem
    linarith
  · rintro ⟨A, _, hApos, t, _, hcnt⟩
    have hne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hA0 ↦ by simp [hA0] at hApos
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨n, hn⟩ := (hcnt.eventually (Iio_mem_nhds zero_lt_one)).exists
    have hsub : {x₀ + t n} ⊆ A + {t n} :=
      Set.singleton_subset_iff.mpr (Set.mem_add.mpr ⟨x₀, hx₀, t n, rfl, rfl⟩)
    have hge_one : (1 : ℝ≥0∞) ≤ Measure.count (A + {t n}) := by
      simpa using measure_mono (μ := Measure.count) hsub
    exact (hge_one.trans_lt hn).false

end Papers.arxiv_1511_05657
