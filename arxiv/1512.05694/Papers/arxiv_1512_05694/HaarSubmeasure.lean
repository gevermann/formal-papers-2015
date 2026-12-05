module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_1512_05694.CompactRing

import Mathlib.MeasureTheory.Measure.Real

/-!
# Haar Probability Measure, Residue Counts, and Haar Submeasure

Formalization of the additive Haar probability measure `P` on a compact metric topological ring `Ω`
containing `ℕ+` densely, the coset-neighborhood characterization of topological closure
`closure S = ⋂ n, (S + M_n Ω)`, the coset measure formula `P(r + mΩ) = 1 / m` for
minimal ideal generators `m ∈ minIdealGenSet Ω`, the residue count `R(S : M)` of elements of
`S ⊆ ℕ+` incongruent modulo `M`, and the limit formula for the induced Haar submeasure
`ν*(S) = P(closure S) = lim_{n→∞} R(S : M_n) / M_n`.

## Main declarations

* `Papers.arxiv_1512_05694.mem_add_span_iff`,
  `Papers.arxiv_1512_05694.add_span_eq_iUnion_idealMulSet`,
  `Papers.arxiv_1512_05694.isClopen_add_span`,
  `Papers.arxiv_1512_05694.antitone_add_span_minIdealGenLcm`,
  `Papers.arxiv_1512_05694.closure_eq_iInter_add_minIdealGenLcm`: principal ideal neighborhood
  characterizations, clopenness, antitonicity, and `closure S = ⋂ n, (S + M_n Ω)`.
* `Papers.arxiv_1512_05694.addHaarProbMeasure`, `Papers.arxiv_1512_05694.addHaarProbMeasure_def`,
  `Papers.arxiv_1512_05694.isAddHaarMeasure_addHaarProbMeasure`,
  `Papers.arxiv_1512_05694.isProbabilityMeasure_addHaarProbMeasure`,
  `Papers.arxiv_1512_05694.eq_addHaarProbMeasure`,
  `Papers.arxiv_1512_05694.measure_idealMulSet_of_mem`,
  `Papers.arxiv_1512_05694.measureReal_idealMulSet_of_mem`: additive Haar probability measure on
  `(Ω, +)` for any Borel structure, uniqueness, and `P(r + mΩ) = 1 / m` for `m ∈ minIdealGenSet Ω`.
* `Papers.arxiv_1512_05694.haarProbMeasure`,
  `Papers.arxiv_1512_05694.isAddHaarMeasure_haarProbMeasure`,
  `Papers.arxiv_1512_05694.isProbabilityMeasure_haarProbMeasure`,
  `Papers.arxiv_1512_05694.haarProbMeasure_univ`,
  `Papers.arxiv_1512_05694.haarProbMeasure_real_univ`,
  `Papers.arxiv_1512_05694.haarProbMeasure_idealMulSet_of_mem`,
  `Papers.arxiv_1512_05694.haarProbMeasure_real_idealMulSet_of_mem`: canonical Borel-equipped Haar
  probability measure without requiring `[MeasurableSpace Ω] [BorelSpace Ω]` on `Ω`.
* `Papers.arxiv_1512_05694.residueFinset`, `Papers.arxiv_1512_05694.mem_residueFinset`,
  `Papers.arxiv_1512_05694.residueFinset_empty`, `Papers.arxiv_1512_05694.residueFinset_univ`,
  `Papers.arxiv_1512_05694.residueFinset_mono`, `Papers.arxiv_1512_05694.residueFinset_union`,
  `Papers.arxiv_1512_05694.residueCount`, `Papers.arxiv_1512_05694.residueCount_def`,
  `Papers.arxiv_1512_05694.residueCount_empty`, `Papers.arxiv_1512_05694.residueCount_univ`,
  `Papers.arxiv_1512_05694.residueCount_le`, `Papers.arxiv_1512_05694.residueCount_mono`,
  `Papers.arxiv_1512_05694.residueCount_union_le`,
  `Papers.arxiv_1512_05694.residueCount_eq_natCard_zmod`,
  `Papers.arxiv_1512_05694.card_le_residueCount`,
  `Papers.arxiv_1512_05694.exists_finset_card_eq_residueCount`: residue classes and residue count
  `R(S : M)` of `S ⊆ ℕ+` modulo `M`.
* `Papers.arxiv_1512_05694.pnatCast_image_add_span_eq_biUnion`,
  `Papers.arxiv_1512_05694.measure_pnatCast_image_add_span_of_mem`,
  `Papers.arxiv_1512_05694.measureReal_pnatCast_image_add_span_of_mem`,
  `Papers.arxiv_1512_05694.haarProbMeasure_pnatCast_image_add_span_of_mem`,
  `Papers.arxiv_1512_05694.haarProbMeasure_real_pnatCast_image_add_span_of_mem`: finite disjoint
  coset decomposition of `ι '' S + mΩ` and its Haar measure `R(S : m) / m`.
* `Papers.arxiv_1512_05694.haarSubmeasure`, `Papers.arxiv_1512_05694.haarSubmeasure_def`,
  `Papers.arxiv_1512_05694.haarSubmeasure_eq_measureReal_closure`,
  `Papers.arxiv_1512_05694.haarSubmeasure_empty`, `Papers.arxiv_1512_05694.haarSubmeasure_univ`,
  `Papers.arxiv_1512_05694.haarSubmeasure_nonneg`, `Papers.arxiv_1512_05694.haarSubmeasure_le_one`,
  `Papers.arxiv_1512_05694.haarSubmeasure_mono`, `Papers.arxiv_1512_05694.haarSubmeasure_union_le`,
  `Papers.arxiv_1512_05694.closure_pnatCast_arithProg`,
  `Papers.arxiv_1512_05694.haarSubmeasure_arithProg`,
  `Papers.arxiv_1512_05694.tendsto_residueCount_div_measureReal_closure`,
  `Papers.arxiv_1512_05694.tendsto_residueCount_div_minIdealGenLcm`,
  `Papers.arxiv_1512_05694.polyadicIntegers_tendsto_residueCount_div`: Haar submeasure
  `ν*(S) = P(closure S)`, submeasure properties, arithmetic progression values, and the limit
  theorem `lim_{n→∞} R(S : M_n) / M_n = ν*(S)`.

## Source correspondence

`arXiv:1512.05694v1` (`main.tex`, lines 197–210):

* Lines 197–199 (`cl(S) = ⋂_{n=1}^∞ (S + M_n Ω)`): `Papers.arxiv_1512_05694.mem_add_span_iff`,
  `Papers.arxiv_1512_05694.add_span_eq_iUnion_idealMulSet`,
  `Papers.arxiv_1512_05694.isClopen_add_span`,
  `Papers.arxiv_1512_05694.closure_eq_iInter_add_minIdealGenLcm`.
* Lines 201–202 (Haar probability measure `P` and `P(r + mΩ) = 1 / m`):
  `Papers.arxiv_1512_05694.addHaarProbMeasure`, `Papers.arxiv_1512_05694.eq_addHaarProbMeasure`,
  `Papers.arxiv_1512_05694.measure_idealMulSet_of_mem`,
  `Papers.arxiv_1512_05694.measureReal_idealMulSet_of_mem`,
  `Papers.arxiv_1512_05694.haarProbMeasure`,
  `Papers.arxiv_1512_05694.haarProbMeasure_idealMulSet_of_mem`,
  `Papers.arxiv_1512_05694.haarProbMeasure_real_idealMulSet_of_mem`.
* Lines 203–210 (submeasure `ν*(S) = P(cl(S))`, residue count `R(S : M_n)`, and limit formula):
  `Papers.arxiv_1512_05694.residueFinset`, `Papers.arxiv_1512_05694.residueCount`,
  `Papers.arxiv_1512_05694.card_le_residueCount`,
  `Papers.arxiv_1512_05694.exists_finset_card_eq_residueCount`,
  `Papers.arxiv_1512_05694.pnatCast_image_add_span_eq_biUnion`,
  `Papers.arxiv_1512_05694.measure_pnatCast_image_add_span_of_mem`,
  `Papers.arxiv_1512_05694.haarSubmeasure`,
  `Papers.arxiv_1512_05694.tendsto_residueCount_div_measureReal_closure`,
  `Papers.arxiv_1512_05694.tendsto_residueCount_div_minIdealGenLcm`.
-/

public section

namespace Papers.arxiv_1512_05694

open scoped Pointwise

/-! ### Part 1: Closure via principal ideal neighborhoods -/

private theorem pnatCast_dvd_of_dvd {Ω : Type*} [CommRing Ω] {m M : ℕ+} (h : m ∣ M) :
    ((m : ℕ) : Ω) ∣ ((M : ℕ) : Ω) := by
  obtain ⟨c, hc⟩ := PNat.dvd_iff.mp h
  exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩

private theorem pnatCast_sub_natCast_dvd_of_mod_eq {Ω : Type*} [CommRing Ω] {m : ℕ+} {a b : ℕ}
    (hmod : a % (m : ℕ) = b % (m : ℕ)) :
    ((m : ℕ) : Ω) ∣ ((a : ℕ) : Ω) - ((b : ℕ) : Ω) := by
  have hdvdℤ : ((m : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    rw [← Int.modEq_iff_dvd]
    exact Int.natCast_modEq_iff.mpr hmod.symm
  obtain ⟨c, hc⟩ := hdvdℤ
  refine ⟨(c : Ω), ?_⟩
  have hcast := congrArg (Int.cast : ℤ → Ω) hc
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_mul] using hcast

section ClosureNeighborhoods

/-- Membership in the principal-ideal neighborhood `S + mΩ` is divisibility of `x - s` by `m`
for some `s ∈ S`. -/
@[simp, grind =]
theorem mem_add_span_iff {Ω : Type*} [CommRing Ω] {S : Set Ω} {m : ℕ+} {x : Ω} :
    x ∈ S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω) ↔ ∃ s ∈ S, ((m : ℕ) : Ω) ∣ x - s := by
  rw [Set.mem_add]
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mp (SetLike.mem_coe.mp ha)
  · rintro ⟨s, hs, hdvd⟩
    refine ⟨s, hs, x - s, SetLike.mem_coe.mpr (Ideal.mem_span_singleton.mpr hdvd), ?_⟩
    ring

/-- When `ℕ+` is dense in `Ω`, every neighborhood `S + mΩ` is a finite union of principal ideal
cosets `r + mΩ` over residues `r : Fin m` meeting `S`. -/
theorem add_span_eq_iUnion_idealMulSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (S : Set Ω) (m : ℕ+) :
    S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω) =
      ⋃ r : {r : Fin m // ∃ s ∈ S, s ∈ idealMulSet Ω ((r : ℕ) : Ω) m},
        idealMulSet Ω ((r.1 : ℕ) : Ω) m := by
  ext x
  rw [mem_add_span_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hdvd⟩
    have hmem : s ∈ ⋃ r : Fin m, idealMulSet Ω ((r : ℕ) : Ω) m := by
      rw [iUnion_fin_idealMulSet h_dense m]
      trivial
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
    refine ⟨⟨r, s, hs, hr⟩, ?_⟩
    rw [mem_idealMulSet_iff] at hr ⊢
    rw [show x - ((r : ℕ) : Ω) = (x - s) + (s - ((r : ℕ) : Ω)) by ring]
    exact dvd_add hdvd hr
  · rintro ⟨⟨r, s, hs, hr⟩, hx⟩
    refine ⟨s, hs, ?_⟩
    rw [mem_idealMulSet_iff] at hr hx
    rw [show x - s = (x - ((r : ℕ) : Ω)) - (s - ((r : ℕ) : Ω)) by ring]
    exact dvd_sub hx hr

/-- Every principal-ideal neighborhood `S + mΩ` is clopen when `ℕ+` is dense in `Ω`. -/
theorem isClopen_add_span {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (S : Set Ω) (m : ℕ+) :
    IsClopen (S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω)) := by
  refine ⟨?_, ?_⟩
  · rw [add_span_eq_iUnion_idealMulSet h_dense S m]
    exact isClosed_iUnion_of_finite fun r ↦ isClosed_idealMulSet _ m
  · rw [← idealMulSet_zero_eq Ω m]
    exact (isClopen_idealMulSet h_dense 0 m).isOpen.add_left

/-- The neighborhoods `S + (minIdealGenLcm Ω n)Ω` form an antitone sequence in `n`. -/
theorem antitone_add_span_minIdealGenLcm (Ω : Type*) [CommRing Ω] (S : Set Ω) :
    Antitone fun n : ℕ ↦ S + (Ideal.span {((minIdealGenLcm Ω n : ℕ) : Ω)} : Set Ω) := by
  intro m n hmn
  have hdiv : ((minIdealGenLcm Ω m : ℕ) : Ω) ∣ ((minIdealGenLcm Ω n : ℕ) : Ω) :=
    pnatCast_dvd_of_dvd (minIdealGenLcm_dvd_of_le hmn)
  have hsub : (Ideal.span {((minIdealGenLcm Ω n : ℕ) : Ω)} : Set Ω) ⊆
      (Ideal.span {((minIdealGenLcm Ω m : ℕ) : Ω)} : Set Ω) :=
    Ideal.span_singleton_le_span_singleton.mpr hdiv
  exact Set.add_subset_add_left hsub

/-- Topological closure in `Ω` equals the countable intersection of LCM ideal neighborhoods:
`closure S = ⋂ n, (S + (minIdealGenLcm Ω n)Ω)`. -/
theorem closure_eq_iInter_add_minIdealGenLcm {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (S : Set Ω) :
    closure S = ⋂ n : ℕ, (S + (Ideal.span {((minIdealGenLcm Ω n : ℕ) : Ω)} : Set Ω)) := by
  apply Set.Subset.antisymm
  · refine Set.subset_iInter fun n ↦ closure_minimal ?_ (isClopen_add_span h_dense S _).isClosed
    intro s hs
    rw [mem_add_span_iff]
    exact ⟨s, hs, by simp⟩
  · intro x hx
    rw [Set.mem_iInter] at hx
    have hmem : ∀ n : ℕ, ∃ s ∈ S, ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ x - s :=
      fun n ↦ mem_add_span_iff.mp (hx n)
    choose s hs_mem hs_dvd using hmem
    have hlim : Filter.Tendsto s Filter.atTop (nhds x) := by
      rw [tendsto_iff_forall_sub_dvd h_dense]
      intro m hm
      obtain ⟨n₀, hn₀⟩ := (isCofinalSeq_minIdealGenLcm h_inj).exists_dvd hm
      rw [Filter.eventually_atTop]
      refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
      have hm_dvd_M : ((m : ℕ) : Ω) ∣ ((minIdealGenLcm Ω n : ℕ) : Ω) :=
        pnatCast_dvd_of_dvd (hn₀ n (Nat.lt_of_succ_le hn))
      have hM_dvd_sub : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ s n - x := by
        rw [← neg_sub x (s n)]
        exact dvd_neg.mpr (hs_dvd n)
      exact hm_dvd_M.trans hM_dvd_sub
    exact mem_closure_iff_seq_limit.mpr ⟨s, hs_mem, hlim⟩

end ClosureNeighborhoods

/-! ### Part 2: Additive Haar probability measure and coset measures -/

section HaarBorel

/-- The canonical additive Haar probability measure on a compact metric topological ring `Ω`
equipped with a Borel measurable structure, normalized so that `Set.univ` has measure `1`. -/
@[expose] noncomputable def addHaarProbMeasure (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω] :
    MeasureTheory.Measure Ω :=
  MeasureTheory.Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Ω)

/-- Unfolding lemma for `addHaarProbMeasure`. -/
theorem addHaarProbMeasure_def (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω] :
    addHaarProbMeasure Ω =
      MeasureTheory.Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Ω) :=
  rfl

/-- `addHaarProbMeasure Ω` is an additive Haar measure on `(Ω, +)`. -/
instance isAddHaarMeasure_addHaarProbMeasure (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω] :
    MeasureTheory.Measure.IsAddHaarMeasure (addHaarProbMeasure Ω) :=
  MeasureTheory.Measure.isAddHaarMeasure_addHaarMeasure _

/-- `addHaarProbMeasure Ω` is a probability measure on `Ω`. -/
instance isProbabilityMeasure_addHaarProbMeasure (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω] :
    MeasureTheory.IsProbabilityMeasure (addHaarProbMeasure Ω) :=
  ⟨by
    have hself := MeasureTheory.Measure.addHaarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Ω))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at hself⟩

/-- Any additive left-invariant probability measure on a Borel compact metric topological ring `Ω`
coincides with `addHaarProbMeasure Ω`. -/
theorem eq_addHaarProbMeasure {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (P : MeasureTheory.Measure Ω) [P.IsAddLeftInvariant]
    [MeasureTheory.IsProbabilityMeasure P] :
    P = addHaarProbMeasure Ω := by
  symm
  rw [addHaarProbMeasure_def, MeasureTheory.Measure.addHaarMeasure_eq_iff]
  rw [TopologicalSpace.PositiveCompacts.coe_top]
  exact MeasureTheory.measure_univ

/-- For any minimal ideal generator `m ∈ minIdealGenSet Ω` and any `r : Ω`, every additive
left-invariant probability measure `P` assigns measure `1 / m` to the coset `r + mΩ`. -/
theorem measure_idealMulSet_of_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (P : MeasureTheory.Measure Ω) [P.IsAddLeftInvariant]
    [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) (r : Ω) :
    P (idealMulSet Ω r m) = 1 / (m : ENNReal) := by
  have htrans : ∀ a : Ω, P (idealMulSet Ω a m) = P (idealMulSet Ω 0 m) := by
    intro a
    have hpre : idealMulSet Ω a m = (fun x : Ω ↦ -a + x) ⁻¹' idealMulSet Ω 0 m := by
      ext x
      simp only [Set.mem_preimage, mem_idealMulSet_iff, sub_zero, neg_add_eq_sub]
    rw [hpre, MeasureTheory.measure_preimage_add]
  have hsum_univ : ∑ k : Fin m, P (idealMulSet Ω ((k : ℕ) : Ω) m) = 1 := by
    have huniv : P Set.univ = 1 := MeasureTheory.measure_univ
    rw [← iUnion_fin_idealMulSet h_dense m,
      MeasureTheory.measure_iUnion (pairwiseDisjoint_idealMulSet_of_mem hm)
        (fun k ↦ (isClosed_idealMulSet ((k : ℕ) : Ω) m).measurableSet),
      tsum_fintype] at huniv
    exact huniv
  have hmul : (m : ENNReal) * P (idealMulSet Ω r m) = 1 := by
    have hconst : ∑ _k : Fin m, P (idealMulSet Ω r m) = (m : ENNReal) * P (idealMulSet Ω r m) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum_univ
    rw [htrans ((k : ℕ) : Ω), htrans r]
  have hm_ne_zero : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have hm_ne_top : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (m : ℕ)
  calc
    P (idealMulSet Ω r m) = ((m : ENNReal)⁻¹ * (m : ENNReal)) * P (idealMulSet Ω r m) := by
      rw [ENNReal.inv_mul_cancel hm_ne_zero hm_ne_top, one_mul]
    _ = (m : ENNReal)⁻¹ * ((m : ENNReal) * P (idealMulSet Ω r m)) := mul_assoc _ _ _
    _ = 1 / (m : ENNReal) := by rw [hmul, mul_one, one_div]

/-- Real-valued measure of a principal ideal coset `r + mΩ` for `m ∈ minIdealGenSet Ω`:
`P.real (idealMulSet Ω r m) = 1 / (m : ℝ)`. -/
theorem measureReal_idealMulSet_of_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (P : MeasureTheory.Measure Ω) [P.IsAddLeftInvariant]
    [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) (r : Ω) :
    P.real (idealMulSet Ω r m) = 1 / (m : ℝ) := by
  rw [MeasureTheory.measureReal_def, measure_idealMulSet_of_mem h_dense P hm r,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

end HaarBorel

section CanonicalHaar

/-- Canonical Borel-equipped additive Haar probability measure on a compact metric topological
ring `Ω`, defined on `borel Ω` without requiring a `[MeasurableSpace Ω]` instance on `Ω`. -/
@[expose] noncomputable def haarProbMeasure (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] : @MeasureTheory.Measure Ω (borel Ω) :=
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Ω := @BorelSpace.mk Ω _ (borel Ω) rfl
  addHaarProbMeasure Ω

/-- Unfolding lemma for `haarProbMeasure` relative to `addHaarProbMeasure` on `borel Ω`. -/
theorem haarProbMeasure_def (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] :
    let _ : MeasurableSpace Ω := borel Ω
    have _ : BorelSpace Ω := @BorelSpace.mk Ω _ (borel Ω) rfl
    haarProbMeasure Ω = addHaarProbMeasure Ω :=
  rfl

/-- `haarProbMeasure Ω` is an additive Haar measure with respect to `borel Ω`. -/
theorem isAddHaarMeasure_haarProbMeasure (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] :
    @MeasureTheory.Measure.IsAddHaarMeasure Ω _ _ (borel Ω) (haarProbMeasure Ω) :=
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Ω := @BorelSpace.mk Ω _ (borel Ω) rfl
  isAddHaarMeasure_addHaarProbMeasure Ω

/-- `haarProbMeasure Ω` is a probability measure with respect to `borel Ω`. -/
theorem isProbabilityMeasure_haarProbMeasure (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] :
    @MeasureTheory.IsProbabilityMeasure Ω (borel Ω) (haarProbMeasure Ω) :=
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Ω := @BorelSpace.mk Ω _ (borel Ω) rfl
  isProbabilityMeasure_addHaarProbMeasure Ω

/-- The total `haarProbMeasure Ω` mass of `Set.univ` is `1`. -/
@[simp, grind =]
theorem haarProbMeasure_univ (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] :
    @DFunLike.coe (@MeasureTheory.Measure Ω (borel Ω)) (Set Ω) (fun _ ↦ ENNReal)
      (@MeasureTheory.Measure.instFunLike Ω (borel Ω)) (haarProbMeasure Ω) Set.univ = 1 :=
  let _ : MeasurableSpace Ω := borel Ω
  have _ : MeasureTheory.IsProbabilityMeasure (haarProbMeasure Ω) :=
    isProbabilityMeasure_haarProbMeasure Ω
  MeasureTheory.measure_univ

/-- The total real-valued `haarProbMeasure Ω` mass of `Set.univ` is `1`. -/
@[simp, grind =]
theorem haarProbMeasure_real_univ (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] :
    (haarProbMeasure Ω).real Set.univ = 1 :=
  let _ : MeasurableSpace Ω := borel Ω
  have _ : MeasureTheory.IsProbabilityMeasure (haarProbMeasure Ω) :=
    isProbabilityMeasure_haarProbMeasure Ω
  MeasureTheory.probReal_univ

/-- For `m ∈ minIdealGenSet Ω` and `r : Ω`, `(haarProbMeasure Ω) (idealMulSet Ω r m) = 1 / m`. -/
theorem haarProbMeasure_idealMulSet_of_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) (r : Ω) :
    @DFunLike.coe (@MeasureTheory.Measure Ω (borel Ω)) (Set Ω) (fun _ ↦ ENNReal)
      (@MeasureTheory.Measure.instFunLike Ω (borel Ω))
      (haarProbMeasure Ω) (idealMulSet Ω r m) = 1 / (m : ENNReal) :=
  @measure_idealMulSet_of_mem Ω _ _ _ _ (borel Ω) (@BorelSpace.mk Ω _ (borel Ω) rfl)
    h_dense (haarProbMeasure Ω)
    (@MeasureTheory.Measure.IsAddHaarMeasure.toIsAddLeftInvariant Ω _ _ (borel Ω)
      (haarProbMeasure Ω) (isAddHaarMeasure_haarProbMeasure Ω))
    (isProbabilityMeasure_haarProbMeasure Ω) m hm r

/-- For `m ∈ minIdealGenSet Ω` and `r : Ω`,
`(haarProbMeasure Ω).real (idealMulSet Ω r m) = 1 / (m : ℝ)`. -/
theorem haarProbMeasure_real_idealMulSet_of_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) (r : Ω) :
    (haarProbMeasure Ω).real (idealMulSet Ω r m) = 1 / (m : ℝ) := by
  rw [MeasureTheory.measureReal_def, haarProbMeasure_idealMulSet_of_mem h_dense hm r,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

end CanonicalHaar

/-! ### Part 3: Residue classes, residue count `R(S : M)`, and finite coset unions -/

section ResidueCount

/-- The finset of residues `r : Fin M` attained by some element `s ∈ S ⊆ ℕ+` modulo `M`. -/
@[expose] noncomputable def residueFinset (S : Set ℕ+) (M : ℕ+) : Finset (Fin M) :=
  @Finset.filter (Fin M) (fun r : Fin M ↦ ∃ s ∈ S, (s : ℕ) % (M : ℕ) = (r : ℕ))
    (Classical.decPred _) Finset.univ

/-- Membership in `residueFinset S M`. -/
@[simp, grind =]
theorem mem_residueFinset {S : Set ℕ+} {M : ℕ+} {r : Fin M} :
    r ∈ residueFinset S M ↔ ∃ s ∈ S, (s : ℕ) % (M : ℕ) = (r : ℕ) := by
  simp [residueFinset]

/-- The residue finset of the empty set is empty. -/
@[simp, grind =]
theorem residueFinset_empty (M : ℕ+) : residueFinset ∅ M = ∅ := by
  ext r
  simp

/-- The residue finset of `Set.univ : Set ℕ+` modulo `M` is `Finset.univ`. -/
@[simp, grind =]
theorem residueFinset_univ (M : ℕ+) : residueFinset Set.univ M = Finset.univ := by
  ext r
  simp only [mem_residueFinset, Set.mem_univ, true_and, Finset.mem_univ, iff_true]
  by_cases hr0 : (r : ℕ) = 0
  · refine ⟨M, ?_⟩
    rw [hr0, Nat.mod_self]
  · refine ⟨⟨(r : ℕ), Nat.pos_of_ne_zero hr0⟩, ?_⟩
    exact Nat.mod_eq_of_lt r.isLt

/-- Monotonicity of `residueFinset` in `S`. -/
theorem residueFinset_mono {S T : Set ℕ+} (h : S ⊆ T) (M : ℕ+) :
    residueFinset S M ⊆ residueFinset T M := by
  intro r hr
  rw [mem_residueFinset] at hr ⊢
  obtain ⟨s, hs, hmod⟩ := hr
  exact ⟨s, h hs, hmod⟩

/-- The residue finset of a union is the union of the residue finsets. -/
@[simp, grind =]
theorem residueFinset_union (S T : Set ℕ+) (M : ℕ+) :
    residueFinset (S ∪ T) M = residueFinset S M ∪ residueFinset T M := by
  ext r
  simp only [mem_residueFinset, Set.mem_union, Finset.mem_union]
  constructor
  · rintro ⟨s, hs | hs, hmod⟩
    · exact Or.inl ⟨s, hs, hmod⟩
    · exact Or.inr ⟨s, hs, hmod⟩
  · rintro (⟨s, hs, hmod⟩ | ⟨s, hs, hmod⟩)
    · exact ⟨s, Or.inl hs, hmod⟩
    · exact ⟨s, Or.inr hs, hmod⟩

/-- The residue count `R(S : M)`, defined as the number of residue classes modulo `M` attained by
elements of `S ⊆ ℕ+`. -/
@[expose] noncomputable def residueCount (S : Set ℕ+) (M : ℕ+) : ℕ :=
  (residueFinset S M).card

/-- Unfolding lemma for `residueCount`. -/
theorem residueCount_def (S : Set ℕ+) (M : ℕ+) :
    residueCount S M = (residueFinset S M).card :=
  rfl

/-- `residueCount ∅ M = 0`. -/
@[simp, grind =]
theorem residueCount_empty (M : ℕ+) : residueCount ∅ M = 0 := by
  rw [residueCount_def, residueFinset_empty, Finset.card_empty]

/-- `residueCount Set.univ M = M`. -/
@[simp, grind =]
theorem residueCount_univ (M : ℕ+) : residueCount Set.univ M = (M : ℕ) := by
  rw [residueCount_def, residueFinset_univ, Finset.card_fin]

/-- Upper bound `residueCount S M ≤ M`. -/
theorem residueCount_le (S : Set ℕ+) (M : ℕ+) : residueCount S M ≤ (M : ℕ) := by
  rw [residueCount_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (M : ℕ))

/-- Monotonicity of `residueCount` with respect to set inclusion. -/
theorem residueCount_mono {S T : Set ℕ+} (h : S ⊆ T) (M : ℕ+) :
    residueCount S M ≤ residueCount T M :=
  Finset.card_le_card (residueFinset_mono h M)

/-- Subadditivity of `residueCount` under binary unions. -/
theorem residueCount_union_le (S T : Set ℕ+) (M : ℕ+) :
    residueCount (S ∪ T) M ≤ residueCount S M + residueCount T M := by
  rw [residueCount_def, residueFinset_union]
  exact Finset.card_union_le _ _

/-- `residueCount S M` equals the cardinality of the image of `S` in `ZMod M`. -/
theorem residueCount_eq_natCard_zmod (S : Set ℕ+) (M : ℕ+) :
    residueCount S M = Nat.card ((fun s : ℕ+ ↦ ((s : ℕ) : ZMod M)) '' S) := by
  let f : Fin M → ZMod M := fun r ↦ ((r : ℕ) : ZMod M)
  have hf : Function.Injective f := by
    intro r₁ r₂ hr
    have hval := congrArg ZMod.val hr
    have hNe : NeZero (M : ℕ) := ⟨M.ne_zero⟩
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hval
    exact Fin.ext hval
  have himg : f '' (residueFinset S M : Set (Fin M)) =
      (fun s : ℕ+ ↦ ((s : ℕ) : ZMod M)) '' S := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, mem_residueFinset]
    constructor
    · rintro ⟨r, ⟨s, hs, hmod⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      dsimp only [f]
      rw [← hmod, ZMod.natCast_mod]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨(s : ℕ) % (M : ℕ), Nat.mod_lt (s : ℕ) M.pos⟩, ⟨s, hs, rfl⟩, ?_⟩
      exact ZMod.natCast_mod (s : ℕ) (M : ℕ)
  rw [← himg, Nat.card_image_of_injective hf, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    residueCount_def]

/-- Any finite subset `T ⊆ S` of elements pairwise incongruent modulo `M` has cardinality at most
`residueCount S M`. -/
theorem card_le_residueCount {S : Set ℕ+} {M : ℕ+} {T : Finset ℕ+} (hTS : (T : Set ℕ+) ⊆ S)
    (hT : (T : Set ℕ+).Pairwise fun a b ↦ (a : ℕ) % (M : ℕ) ≠ (b : ℕ) % (M : ℕ)) :
    T.card ≤ residueCount S M := by
  rw [residueCount_def]
  refine Finset.card_le_card_of_injOn (fun a ↦ ⟨(a : ℕ) % (M : ℕ), Nat.mod_lt _ M.pos⟩) ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, mem_residueFinset]
    exact ⟨a, hTS ha, rfl⟩
  · intro a ha b hb hab
    by_contra hne
    exact hT ha hb hne (congrArg Fin.val hab)

/-- There exists a finite subset `T ⊆ S` of pairwise incongruent elements modulo `M` achieving
cardinality `residueCount S M`. -/
theorem exists_finset_card_eq_residueCount (S : Set ℕ+) (M : ℕ+) :
    ∃ T : Finset ℕ+, (T : Set ℕ+) ⊆ S ∧
      (T : Set ℕ+).Pairwise (fun a b ↦ (a : ℕ) % (M : ℕ) ≠ (b : ℕ) % (M : ℕ)) ∧
      T.card = residueCount S M := by
  classical
  have hspec : ∀ r ∈ residueFinset S M, ∃ s ∈ S, (s : ℕ) % (M : ℕ) = (r : ℕ) :=
    fun r hr ↦ mem_residueFinset.mp hr
  let rep : {r : Fin M // r ∈ residueFinset S M} → ℕ+ :=
    fun r ↦ Classical.choose (hspec r.1 r.2)
  have hrep_mem : ∀ r, rep r ∈ S :=
    fun r ↦ (Classical.choose_spec (hspec r.1 r.2)).1
  have hrep_mod : ∀ r, (rep r : ℕ) % (M : ℕ) = (r.1 : ℕ) :=
    fun r ↦ (Classical.choose_spec (hspec r.1 r.2)).2
  have hrep_inj : Function.Injective rep := by
    intro r₁ r₂ h
    apply Subtype.ext
    apply Fin.ext
    rw [← hrep_mod r₁, ← hrep_mod r₂, h]
  refine ⟨(residueFinset S M).attach.image rep, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_image] at ha
    obtain ⟨r, -, rfl⟩ := ha
    exact hrep_mem r
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨r₁, -, rfl⟩ := ha
    obtain ⟨r₂, -, rfl⟩ := hb
    have hr : r₁ ≠ r₂ := fun h ↦ hab (congrArg rep h)
    rw [hrep_mod r₁, hrep_mod r₂]
    exact fun hval ↦ hr (Subtype.ext (Fin.ext hval))
  · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_attach, residueCount_def]

end ResidueCount

section ImageCosetUnion

/-- In any commutative ring `Ω`, `(ι '' S) + mΩ` equals the finite union of cosets `r + mΩ` over
`r ∈ residueFinset S m`. -/
theorem pnatCast_image_add_span_eq_biUnion (Ω : Type*) [CommRing Ω] (S : Set ℕ+) (m : ℕ+) :
    (fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω) =
      ⋃ r ∈ residueFinset S m, idealMulSet Ω ((r : ℕ) : Ω) m := by
  ext x
  rw [mem_add_span_iff, Set.mem_iUnion₂]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hdvd⟩
    let r : Fin m := ⟨(k : ℕ) % (m : ℕ), Nat.mod_lt (k : ℕ) m.pos⟩
    refine ⟨r, mem_residueFinset.mpr ⟨k, hk, rfl⟩, ?_⟩
    rw [mem_idealMulSet_iff]
    have hkr : ((m : ℕ) : Ω) ∣ ((k : ℕ) : Ω) - ((r : ℕ) : Ω) :=
      pnatCast_sub_natCast_dvd_of_mod_eq (by simp [r, Nat.mod_eq_of_lt (Nat.mod_lt _ m.pos)])
    rw [show x - ((r : ℕ) : Ω) = (x - ((k : ℕ) : Ω)) + (((k : ℕ) : Ω) - ((r : ℕ) : Ω)) by ring]
    exact dvd_add hdvd hkr
  · rintro ⟨r, hr, hx⟩
    obtain ⟨k, hk, hmod⟩ := mem_residueFinset.mp hr
    refine ⟨((k : ℕ) : Ω), ⟨k, hk, rfl⟩, ?_⟩
    rw [mem_idealMulSet_iff] at hx
    have hkr : ((m : ℕ) : Ω) ∣ ((k : ℕ) : Ω) - ((r : ℕ) : Ω) :=
      pnatCast_sub_natCast_dvd_of_mod_eq (by rw [hmod, Nat.mod_eq_of_lt r.isLt])
    rw [show x - ((k : ℕ) : Ω) = (x - ((r : ℕ) : Ω)) - (((k : ℕ) : Ω) - ((r : ℕ) : Ω)) by ring]
    exact dvd_sub hx hkr

/-- For `m ∈ minIdealGenSet Ω`, the `P`-measure of `(ι '' S) + mΩ` equals
`(residueCount S m : ENNReal) / m`. -/
theorem measure_pnatCast_image_add_span_of_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (P : MeasureTheory.Measure Ω) [P.IsAddLeftInvariant]
    [MeasureTheory.IsProbabilityMeasure P]
    (S : Set ℕ+) {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) :
    P ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω)) =
      (residueCount S m : ENNReal) / (m : ENNReal) := by
  rw [pnatCast_image_add_span_eq_biUnion]
  have hdisj : Set.PairwiseDisjoint (residueFinset S m : Set (Fin m))
      fun r ↦ idealMulSet Ω ((r : ℕ) : Ω) m :=
    fun r₁ _ r₂ _ hne ↦ pairwiseDisjoint_idealMulSet_of_mem hm hne
  rw [MeasureTheory.measure_biUnion_finset hdisj
    (fun r _ ↦ (isClosed_idealMulSet ((r : ℕ) : Ω) m).measurableSet)]
  calc
    ∑ r ∈ residueFinset S m, P (idealMulSet Ω ((r : ℕ) : Ω) m)
        = ∑ _r ∈ residueFinset S m, (1 / (m : ENNReal)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact measure_idealMulSet_of_mem h_dense P hm ((r : ℕ) : Ω)
    _ = (residueCount S m : ENNReal) / (m : ENNReal) := by
      rw [Finset.sum_const, nsmul_eq_mul, residueCount_def, mul_one_div]

/-- For `m ∈ minIdealGenSet Ω`, the real-valued `P.real`-measure of `(ι '' S) + mΩ` equals
`(residueCount S m : ℝ) / m`. -/
theorem measureReal_pnatCast_image_add_span_of_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (P : MeasureTheory.Measure Ω) [P.IsAddLeftInvariant]
    [MeasureTheory.IsProbabilityMeasure P]
    (S : Set ℕ+) {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) :
    P.real ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω)) =
      (residueCount S m : ℝ) / (m : ℝ) := by
  rw [MeasureTheory.measureReal_def, measure_pnatCast_image_add_span_of_mem h_dense P S hm,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Specialization of `measure_pnatCast_image_add_span_of_mem` to `haarProbMeasure Ω`. -/
theorem haarProbMeasure_pnatCast_image_add_span_of_mem {Ω : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (S : Set ℕ+) {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) :
    @DFunLike.coe (@MeasureTheory.Measure Ω (borel Ω)) (Set Ω) (fun _ ↦ ENNReal)
      (@MeasureTheory.Measure.instFunLike Ω (borel Ω))
      (haarProbMeasure Ω)
      ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω)) =
      (residueCount S m : ENNReal) / (m : ENNReal) :=
  @measure_pnatCast_image_add_span_of_mem Ω _ _ _ _ (borel Ω) (@BorelSpace.mk Ω _ (borel Ω) rfl)
    h_dense (haarProbMeasure Ω)
    (@MeasureTheory.Measure.IsAddHaarMeasure.toIsAddLeftInvariant Ω _ _ (borel Ω)
      (haarProbMeasure Ω) (isAddHaarMeasure_haarProbMeasure Ω))
    (isProbabilityMeasure_haarProbMeasure Ω) S m hm

/-- Specialization of `measureReal_pnatCast_image_add_span_of_mem` to `haarProbMeasure Ω`. -/
theorem haarProbMeasure_real_pnatCast_image_add_span_of_mem {Ω : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (S : Set ℕ+) {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) :
    (haarProbMeasure Ω).real
      ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S + (Ideal.span {((m : ℕ) : Ω)} : Set Ω)) =
      (residueCount S m : ℝ) / (m : ℝ) := by
  rw [MeasureTheory.measureReal_def, haarProbMeasure_pnatCast_image_add_span_of_mem h_dense S hm,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end ImageCosetUnion

/-! ### Part 4: Haar submeasure `ν*(S) = P(cl(S))` and the limit theorem -/

section HaarSubmeasure

/-- The Haar submeasure `ν*(S) = P(closure S)` on subsets `S ⊆ ℕ+`, computed via the canonical
additive Haar probability measure on `Ω`. -/
@[expose] noncomputable def haarSubmeasure (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] (S : Set ℕ+) : ℝ :=
  (haarProbMeasure Ω).real (closure ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S))

/-- Unfolding lemma for `haarSubmeasure`. -/
theorem haarSubmeasure_def (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] (S : Set ℕ+) :
    haarSubmeasure Ω S =
      (haarProbMeasure Ω).real (closure ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S)) :=
  rfl

/-- For any Borel-measurable space structure and additive left-invariant probability measure `P` on
`Ω`, `haarSubmeasure Ω S` equals `P.real (closure (ι '' S))`. -/
theorem haarSubmeasure_eq_measureReal_closure {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [hBorel : BorelSpace Ω]
    (P : MeasureTheory.Measure Ω) [P.IsAddLeftInvariant]
    [MeasureTheory.IsProbabilityMeasure P] (S : Set ℕ+) :
    haarSubmeasure Ω S = P.real (closure ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S)) := by
  have hP : P = addHaarProbMeasure Ω := eq_addHaarProbMeasure P
  rw [hP, haarSubmeasure_def]
  rcases hBorel with ⟨rfl⟩
  rfl

/-- `haarSubmeasure Ω ∅ = 0`. -/
@[simp, grind =]
theorem haarSubmeasure_empty (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] :
    haarSubmeasure Ω ∅ = 0 := by
  let _ : MeasurableSpace Ω := borel Ω
  rw [haarSubmeasure_def, Set.image_empty, closure_empty, MeasureTheory.measureReal_empty]

/-- `haarSubmeasure Ω Set.univ = 1` whenever `ℕ+` is dense in `Ω`. -/
theorem haarSubmeasure_univ {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    haarSubmeasure Ω Set.univ = 1 := by
  rw [haarSubmeasure_def, Set.image_univ, h_dense.closure_range, haarProbMeasure_real_univ]

/-- Nonnegativity of `haarSubmeasure`. -/
theorem haarSubmeasure_nonneg (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] (S : Set ℕ+) :
    0 ≤ haarSubmeasure Ω S := by
  let _ : MeasurableSpace Ω := borel Ω
  rw [haarSubmeasure_def]
  exact MeasureTheory.measureReal_nonneg

/-- Upper bound `haarSubmeasure Ω S ≤ 1`. -/
theorem haarSubmeasure_le_one (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] (S : Set ℕ+) :
    haarSubmeasure Ω S ≤ 1 := by
  let _ : MeasurableSpace Ω := borel Ω
  have _ : MeasureTheory.IsProbabilityMeasure (haarProbMeasure Ω) :=
    isProbabilityMeasure_haarProbMeasure Ω
  rw [haarSubmeasure_def, ← haarProbMeasure_real_univ Ω]
  exact MeasureTheory.measureReal_mono (Set.subset_univ _)

/-- Monotonicity of `haarSubmeasure` under set inclusion. -/
theorem haarSubmeasure_mono {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] {S T : Set ℕ+} (hST : S ⊆ T) :
    haarSubmeasure Ω S ≤ haarSubmeasure Ω T := by
  let _ : MeasurableSpace Ω := borel Ω
  have _ : MeasureTheory.IsProbabilityMeasure (haarProbMeasure Ω) :=
    isProbabilityMeasure_haarProbMeasure Ω
  rw [haarSubmeasure_def, haarSubmeasure_def]
  exact MeasureTheory.measureReal_mono (closure_mono (Set.image_mono hST))

/-- Finite subadditivity of `haarSubmeasure`. -/
theorem haarSubmeasure_union_le (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] (S T : Set ℕ+) :
    haarSubmeasure Ω (S ∪ T) ≤ haarSubmeasure Ω S + haarSubmeasure Ω T := by
  let _ : MeasurableSpace Ω := borel Ω
  rw [haarSubmeasure_def, haarSubmeasure_def, haarSubmeasure_def, Set.image_union, closure_union]
  exact MeasureTheory.measureReal_union_le _ _

/-- The closure in `Ω` of the arithmetic progression `{k : ℕ+ | k % m = r % m}` is the
principal ideal coset `idealMulSet Ω ((r : ℕ) : Ω) m`. -/
theorem closure_pnatCast_arithProg {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (r : ℕ) (m : ℕ+) :
    closure ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' {k : ℕ+ | (k : ℕ) % (m : ℕ) = r % (m : ℕ)}) =
      idealMulSet Ω ((r : ℕ) : Ω) m := by
  let S : Set ℕ+ := {k : ℕ+ | (k : ℕ) % (m : ℕ) = r % (m : ℕ)}
  let r₀ : ℕ := r % (m : ℕ)
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_idealMulSet ((r : ℕ) : Ω) m)
    rintro _ ⟨k, hk, rfl⟩
    rw [mem_idealMulSet_iff]
    exact pnatCast_sub_natCast_dvd_of_mod_eq hk
  · have hprog_sub : {x : Ω | ∃ j : ℕ+, x = ((r₀ : ℕ) : Ω) + ((j : ℕ) : Ω) * ((m : ℕ) : Ω)} ⊆
        (fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S := by
      rintro _ ⟨j, rfl⟩
      let k : ℕ+ := ⟨r₀ + (j : ℕ) * (m : ℕ), Nat.add_pos_right r₀ (Nat.mul_pos j.pos m.pos)⟩
      have hk_coe : (k : ℕ) = r₀ + (j : ℕ) * (m : ℕ) := rfl
      refine ⟨k, ?_, ?_⟩
      · change (k : ℕ) % (m : ℕ) = r % (m : ℕ)
        rw [hk_coe, Nat.add_mul_mod_self_right, Nat.mod_mod]
      · dsimp only
        rw [hk_coe, Nat.cast_add, Nat.cast_mul]
    have hcl := closure_mono hprog_sub
    rw [closure_arithProg h_dense ((r₀ : ℕ) : Ω) m] at hcl
    have heq : idealMulSet Ω ((r₀ : ℕ) : Ω) m = idealMulSet Ω ((r : ℕ) : Ω) m := by
      ext x
      simp only [mem_idealMulSet_iff]
      have hdr : ((m : ℕ) : Ω) ∣ ((r : ℕ) : Ω) - ((r₀ : ℕ) : Ω) :=
        pnatCast_sub_natCast_dvd_of_mod_eq (Nat.mod_mod r (m : ℕ)).symm
      constructor
      · intro hx
        rw [show x - ((r : ℕ) : Ω) = (x - ((r₀ : ℕ) : Ω)) - (((r : ℕ) : Ω) - ((r₀ : ℕ) : Ω))
          by ring]
        exact dvd_sub hx hdr
      · intro hx
        rw [show x - ((r₀ : ℕ) : Ω) = (x - ((r : ℕ) : Ω)) + (((r : ℕ) : Ω) - ((r₀ : ℕ) : Ω))
          by ring]
        exact dvd_add hx hdr
    rwa [heq] at hcl

/-- For `m ∈ minIdealGenSet Ω`, the Haar submeasure of the arithmetic progression
`{k : ℕ+ | k % m = r % m}` is `1 / (m : ℝ)`. -/
theorem haarSubmeasure_arithProg {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (r : ℕ) {m : ℕ+} (hm : m ∈ minIdealGenSet Ω) :
    haarSubmeasure Ω {k : ℕ+ | (k : ℕ) % (m : ℕ) = r % (m : ℕ)} = 1 / (m : ℝ) := by
  rw [haarSubmeasure_def, closure_pnatCast_arithProg h_dense r m,
    haarProbMeasure_real_idealMulSet_of_mem h_dense hm ((r : ℕ) : Ω)]

/-- Main limit formula for an arbitrary Borel additive Haar probability measure `P` on `Ω`:
`lim_{n→∞} R(S : M_n) / M_n = P.real (closure (ι '' S))`. -/
theorem tendsto_residueCount_div_measureReal_closure {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (P : MeasureTheory.Measure Ω) [P.IsAddLeftInvariant]
    [MeasureTheory.IsProbabilityMeasure P] (S : Set ℕ+) :
    Filter.Tendsto
      (fun n : ℕ ↦ (residueCount S (minIdealGenLcm Ω n) : ℝ) /
        ((minIdealGenLcm Ω n : ℕ) : ℝ))
      Filter.atTop
      (nhds (P.real (closure ((fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S)))) := by
  let T : Set Ω := (fun k : ℕ+ ↦ ((k : ℕ) : Ω)) '' S
  let F : ℕ → Set Ω := fun n ↦ T + (Ideal.span {((minIdealGenLcm Ω n : ℕ) : Ω)} : Set Ω)
  have hF_meas : ∀ n : ℕ, MeasureTheory.NullMeasurableSet (F n) P := fun n ↦
    (isClopen_add_span h_dense T (minIdealGenLcm Ω n)).isClosed.measurableSet.nullMeasurableSet
  have hF_anti : Antitone F := antitone_add_span_minIdealGenLcm Ω T
  have hF_fin : ∃ n : ℕ, P (F n) ≠ ⊤ := ⟨0, MeasureTheory.measure_ne_top P (F 0)⟩
  have hlim_enn : Filter.Tendsto (fun n : ℕ ↦ P (F n)) Filter.atTop (nhds (P (⋂ n : ℕ, F n))) :=
    MeasureTheory.tendsto_measure_iInter_atTop hF_meas hF_anti hF_fin
  rw [← closure_eq_iInter_add_minIdealGenLcm h_inj h_dense T] at hlim_enn
  have hlim_real : Filter.Tendsto (fun n : ℕ ↦ P.real (F n)) Filter.atTop
      (nhds (P.real (closure T))) := by
    have hcont : Filter.Tendsto ENNReal.toReal (nhds (P (closure T)))
        (nhds (P (closure T)).toReal) :=
      (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top P (closure T))).tendsto
    exact hcont.comp hlim_enn
  have heq : (fun n : ℕ ↦ P.real (F n)) =
      fun n : ℕ ↦ (residueCount S (minIdealGenLcm Ω n) : ℝ) /
        ((minIdealGenLcm Ω n : ℕ) : ℝ) := by
    ext n
    exact measureReal_pnatCast_image_add_span_of_mem h_dense P S (minIdealGenLcm_mem h_inj n)
  rwa [heq] at hlim_real

/-- Main limit formula for the canonical Haar submeasure `ν*(S) = haarSubmeasure Ω S`:
`lim_{n→∞} R(S : M_n) / M_n = haarSubmeasure Ω S`. -/
theorem tendsto_residueCount_div_minIdealGenLcm {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (S : Set ℕ+) :
    Filter.Tendsto
      (fun n : ℕ ↦ (residueCount S (minIdealGenLcm Ω n) : ℝ) /
        ((minIdealGenLcm Ω n : ℕ) : ℝ))
      Filter.atTop (nhds (haarSubmeasure Ω S)) :=
  @tendsto_residueCount_div_measureReal_closure Ω _ _ _ _ (borel Ω)
    (@BorelSpace.mk Ω _ (borel Ω) rfl) h_inj h_dense (haarProbMeasure Ω)
    (@MeasureTheory.Measure.IsAddHaarMeasure.toIsAddLeftInvariant Ω _ _ (borel Ω)
      (haarProbMeasure Ω) (isAddHaarMeasure_haarProbMeasure Ω))
    (isProbabilityMeasure_haarProbMeasure Ω) S

/-- Concrete instantiation of the residue-count limit formula on the ring of polyadic integers
`PolyadicIntegers`, which carries no ambient `MeasurableSpace` instance. -/
theorem polyadicIntegers_tendsto_residueCount_div (S : Set ℕ+) :
    Filter.Tendsto
      (fun n : ℕ ↦ (residueCount S (minIdealGenLcm PolyadicIntegers n) : ℝ) /
        ((minIdealGenLcm PolyadicIntegers n : ℕ) : ℝ))
      Filter.atTop (nhds (haarSubmeasure PolyadicIntegers S)) :=
  tendsto_residueCount_div_minIdealGenLcm
    (injective_pnatCast_generalizedPolyadicInt Set.univ factorialSeq
      isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial)
    (denseRange_pnatCast_generalizedPolyadicInt Set.univ factorialSeq
      isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial)
    S

end HaarSubmeasure

end Papers.arxiv_1512_05694

end
