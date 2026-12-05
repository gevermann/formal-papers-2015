module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1507_02950.MainTheorems

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Infinite-Dimensional Joint Non-Vacuity Witnesses

This module verifies that the joint hypotheses of the repaired random fixed point theorems and
Theorem 3.3 in `Papers.arxiv_1507_02950.MainTheorems` are non-vacuously satisfied on a
noncompact closed convex subset $E = \overline{B}(0, 1)$ of the infinite-dimensional separable
Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ containing subsets of strictly positive Kuratowski
measure of noncompactness.

## Main declarations

- `exists_infiniteDim_condensing_randomOperator_jointly_satisfies_hypotheses`
  (in `Papers.arxiv_1507_02950`): joint intended-domain witness on $\ell^2(\mathbb{N},
  \mathbb{R})$ for the self-map, Condition (*), Condition $\alpha$, and closed-graph random fixed
  point theorems (Theorems 3.1, 3.3, and 3.4).
- `exists_infiniteDim_lowerSection_operator_jointly_satisfies_hypotheses`
  (in `Papers.arxiv_1507_02950`): joint intended-domain witness on $\ell^2(\mathbb{N},
  \mathbb{R})$ for the lower-section random fixed point theorems (Theorem 3.2).

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Infinite-dimensional joint satisfiability for Section 3 (`lines 359–559`):
  - `exists_infiniteDim_condensing_randomOperator_jointly_satisfies_hypotheses`
  - `exists_infiniteDim_lowerSection_operator_jointly_satisfies_hypotheses`
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Infinite-dimensional joint non-vacuity checks on `ℓ²(ℕ, ℝ)` -/

section InfiniteDimNonVacuity

private abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2Basis (n : ℕ) : L2Seq :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1

private lemma norm_l2Basis (n : ℕ) : ‖l2Basis n‖ = 1 :=
  (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) n (1 : ℝ)).trans norm_one

private lemma dist_l2Basis_of_ne {m n : ℕ} (hmn : m ≠ n) :
    dist (l2Basis m) (l2Basis n) = Real.sqrt 2 := by
  rw [dist_eq_norm]
  have hsq : ‖l2Basis m - l2Basis n‖ ^ 2 = (2 : ℝ) := by
    rw [@norm_sub_sq ℝ, norm_l2Basis m, norm_l2Basis n]
    have hterm : ∀ k : ℕ, inner ℝ ((l2Basis m) k) ((l2Basis n) k) = 0 := fun k ↦ by
      by_cases hkm : k = m
      · subst hkm; dsimp only [l2Basis]; rw [lp.single_apply_ne 2 n 1 hmn, inner_zero_right]
      · dsimp only [l2Basis]; rw [lp.single_apply_ne 2 m 1 hkm, inner_zero_left]
    have horth : @inner ℝ L2Seq _ (l2Basis m) (l2Basis n) = 0 := by
      rw [lp.inner_eq_tsum]
      exact (tsum_congr hterm).trans tsum_zero
    rw [horth]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg (l2Basis m - l2Basis n)), hsq]

private lemma separableSpace_l2_nat : SeparableSpace L2Seq := by
  let S : Set L2Seq :=
    range fun p : Σ n : ℕ, (Fin n → ℚ) ↦
      ∑ i : Fin p.1, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((p.2 i : ℚ) : ℝ)
  refine ⟨⟨S, countable_range _, fun f ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩⟩
  have hhas : HasSum (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (f i)) f :=
    lp.hasSum_single (by norm_num) f
  obtain ⟨N, hs_dist⟩ :=
    (Metric.tendsto_nhds.mp hhas.tendsto_sum_nat (ε / 2) (half_pos hε)).exists
  have hrat : ∀ i : Fin N, ∃ q : ℚ, |f i - (q : ℝ)| < ε / (2 * ((N : ℝ) + 1)) := fun i ↦ by
    obtain ⟨q, hq⟩ := exists_rat_btwn (lt_add_of_pos_right (f i)
      (by positivity : (0 : ℝ) < ε / (2 * ((N : ℝ) + 1))))
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  refine ⟨∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ), ⟨⟨N, q⟩, rfl⟩, ?_⟩
  have hsum_fin : (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i)) =
      ∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (f i) :=
    Fin.sum_univ_eq_sum_range (fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (f i)) N
  have hdiff : dist (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i))
      (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ)) < ε / 2 := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    have hnorm_sum : ‖∑ i : Fin N, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i) -
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ))‖ ≤
        ∑ i : Fin N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i - (q i : ℝ))‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← lp.single_sub]
    have hle_sum : (∑ i : Fin N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i - (q i : ℝ))‖) ≤
        ∑ _i : Fin N, (ε / (2 * ((N : ℝ) + 1))) := Finset.sum_le_sum fun i _ ↦ by
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
      exact (hq i).le
    have hfin_lt : (∑ _i : Fin N, (ε / (2 * ((N : ℝ) + 1)))) < ε / 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (N : ℝ) * (ε / (2 * ((N : ℝ) + 1)))
        _ = (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by field_simp
        _ < (ε / 2) * 1 := by gcongr; exact (div_lt_one hN1).mpr (by linarith)
        _ = ε / 2 := mul_one _
    exact (hnorm_sum.trans hle_sum).trans_lt hfin_lt
  rw [← hsum_fin] at hs_dist
  calc dist f (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ))
    _ ≤ dist f (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i)) +
        dist (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i))
          (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm f]; exact add_lt_add hs_dist hdiff
    _ = ε := add_halves ε

private lemma pos_eKuratowskiMeasure_closedBall_l2 :
    ∃ C : Set (Metric.closedBall (0 : L2Seq) 1),
      0 < Metric.eKuratowskiMeasure (((↑) : Metric.closedBall (0 : L2Seq) 1 → L2Seq) '' C) := by
  let seq : ℕ → Metric.closedBall (0 : L2Seq) 1 := fun n ↦
    ⟨l2Basis n, mem_closedBall_zero_iff.mpr (by rw [norm_l2Basis n])⟩
  refine ⟨range seq, pos_iff_ne_zero.mpr (mt Metric.eKuratowskiMeasure_eq_zero_iff.mp fun htb ↦ ?_)⟩
  rw [← Set.range_comp] at htb
  rw [Metric.totallyBounded_iff] at htb
  obtain ⟨t, ht, hcov⟩ := htb (1 / 2) (by norm_num)
  have hmem : ∀ n, l2Basis n ∈ ⋃ c ∈ t, Metric.ball c (1 / 2) := fun n ↦ hcov (mem_range_self n)
  let g : ℕ → t := fun n ↦ ⟨(mem_iUnion₂.mp (hmem n)).choose,
    (mem_iUnion₂.mp (hmem n)).choose_spec.1⟩
  have hg_ball : ∀ n, dist (l2Basis n) (g n : L2Seq) < 1 / 2 := fun n ↦
    Metric.mem_ball.mp (mem_iUnion₂.mp (hmem n)).choose_spec.2
  have : Finite t := ht
  obtain ⟨m, n, hmn, hgm⟩ := Finite.exists_ne_map_eq_of_infinite g
  have htri : dist (l2Basis m) (l2Basis n) < 1 := by
    calc dist (l2Basis m) (l2Basis n)
      _ ≤ dist (l2Basis m) (g m : L2Seq) + dist (g m : L2Seq) (l2Basis n) := dist_triangle _ _ _
      _ = dist (l2Basis m) (g m : L2Seq) + dist (g n : L2Seq) (l2Basis n) := by rw [hgm]
      _ < 1 / 2 + 1 / 2 := by rw [dist_comm (g n : L2Seq)]; exact add_lt_add (hg_ball m) (hg_ball n)
      _ = 1 := by norm_num
  rw [dist_l2Basis_of_ne hmn] at htri
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

private lemma isCompact_segment_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image ℝ]
  exact isCompact_Icc.image (by fun_prop)

private noncomputable def cCoeff (ω : ℝ) : ℝ :=
  max 0 (min (1 / 2) ω)

private lemma continuous_cCoeff : Continuous cCoeff :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma cCoeff_bounds (ω : ℝ) : 0 ≤ cCoeff ω ∧ cCoeff ω ≤ 1 / 2 := by
  dsimp only [cCoeff]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **Joint intended-domain non-vacuity for condensing self-map and Condition $\alpha$ operators**:
on the infinite-dimensional separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ and the
noncompact closed convex unit ball $E = \overline{B}(0, 1)$, the segment correspondence
$T(\omega, x) = [\frac{1}{2} x, \frac{1}{2} x + c(\omega) e_0]$ jointly satisfies every
hypothesis of the self-map, Condition (*), Condition $\alpha$, and closed-graph random fixed point
theorems (non-vacuously, since $E$ has subsets of positive Kuratowski measure) and admits an
explicit random fixed point. -/
theorem exists_infiniteDim_condensing_randomOperator_jointly_satisfies_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (X : Type)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (E : Set X) (Z : Set E) (T : Ω → E → Set X),
      E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧ SeparableSpace E ∧ ¬ IsCompact E ∧
        (∃ C : Set E, 0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C)) ∧
        Z.Countable ∧ Dense Z ∧ (∀ ω x, T ω x ⊆ E) ∧
        IsRandomOperator T ∧ IsLowerSemicontinuousRandomOperator T ∧
        IsCondensingRandomOperator T ∧
        IsAlmostHemicompactRandomOperator (nonemptyClosedSubsets E) T ∧
        SatisfiesConditionStarRandomOperator Z T ∧
        SatisfiesConditionAlphaRandomOperator T ∧
        (∀ ω, HasNonemptyValues (T ω)) ∧ (∀ ω, HasClosedValues (T ω)) ∧
        (∀ ω, HasConvexValues (T ω)) ∧ (∀ ω, HasClosedValues (SetValuedMap.inv (T ω))) ∧
        (∀ ω, IsClosed (SetValuedMap.graph (T ω))) ∧
        (∀ ω, HasLocalDiagSeparation (T ω)) ∧
        (∀ ω, (fixedPointSet (T ω)).Nonempty) ∧
        ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  let _ : MeasurableSpace L2Seq := borel L2Seq
  have _ : BorelSpace L2Seq := ⟨rfl⟩
  have : SeparableSpace L2Seq := separableSpace_l2_nat
  have : SecondCountableTopology L2Seq := UniformSpace.secondCountable_of_separable L2Seq
  let E : Set L2Seq := Metric.closedBall (0 : L2Seq) 1
  have hE_ne : E.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hE_cl : IsClosed E := Metric.isClosed_closedBall
  have hE_conv : Convex ℝ E := convex_closedBall (0 : L2Seq) 1
  have hE_noncompact : ¬ IsCompact E := fun hc ↦ by
    obtain ⟨C, hC_pos⟩ := pos_eKuratowskiMeasure_closedBall_l2
    have htb : TotallyBounded (((↑) : E → L2Seq) '' C) :=
      hc.totallyBounded.subset (Subtype.coe_image_subset E C)
    exact hC_pos.ne' (Metric.eKuratowskiMeasure_eq_zero_iff.mpr htb)
  let Z : Set E := range (denseSeq E)
  let T : ℝ → E → Set L2Seq := fun ω x ↦
    segment ℝ ((1 / 2 : ℝ) • x.1) ((1 / 2 : ℝ) • x.1 + cCoeff ω • l2Basis 0)
  have hT_self : ∀ ω (x : E), T ω x ⊆ E := fun ω x y hy ↦ by
    have hleft : (1 / 2 : ℝ) • x.1 ∈ E := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      linarith
    have hright : (1 / 2 : ℝ) • x.1 + cCoeff ω • l2Basis 0 ∈ E := by
      rw [mem_closedBall_zero_iff]
      have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      calc ‖(1 / 2 : ℝ) • x.1 + cCoeff ω • l2Basis 0‖
        _ ≤ ‖(1 / 2 : ℝ) • x.1‖ + ‖cCoeff ω • l2Basis 0‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x.1‖ + cCoeff ω * ‖l2Basis 0‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
              Real.norm_of_nonneg (cCoeff_bounds ω).1]
        _ ≤ 1 / 2 + 1 / 2 := by rw [norm_l2Basis 0, mul_one]; linarith [(cCoeff_bounds ω).2]
        _ = 1 := by norm_num
    exact hE_conv.segment_subset hleft hright hy
  have hT_ne : ∀ ω, HasNonemptyValues (T ω) := fun ω ↦
    hasNonemptyValues_iff.mpr fun x ↦ ⟨_, left_mem_segment _ _ _⟩
  have hT_cl : ∀ ω, HasClosedValues (T ω) := fun ω ↦
    hasClosedValues_iff.mpr fun x ↦ (isCompact_segment_real _ _).isClosed
  have hT_conv : ∀ ω, HasConvexValues (T ω) := fun ω ↦
    hasConvexValues_iff.mpr fun x ↦ convex_segment _ _
  have hT_lsc : IsLowerSemicontinuousRandomOperator T :=
    isLowerSemicontinuousRandomOperator_iff.mpr fun ω ↦ by
      rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
      intro V hV
      rw [Metric.isOpen_iff]
      rintro x ⟨y, hyT, hyV⟩
      dsimp only [T] at hyT
      rw [segment_eq_image ℝ] at hyT
      obtain ⟨t, ht, rfl⟩ := hyT
      let f : E → L2Seq := fun z ↦
        (1 - t) • ((1 / 2 : ℝ) • z.1) + t • ((1 / 2 : ℝ) • z.1 + cCoeff ω • l2Basis 0)
      have hf_cont : Continuous f := by
        dsimp only [f]
        fun_prop
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hV.preimage hf_cont) x hyV
      refine ⟨δ, hδ, fun z hz ↦ ⟨f z, ?_, hsub hz⟩⟩
      dsimp only [T]
      rw [segment_eq_image ℝ]
      exact ⟨t, ht, rfl⟩
  have hT_rand : IsRandomOperator T := isRandomOperator_iff.mpr fun x ↦ by
    refine MeasureTheory.isEffrosMeasurable_iff.mpr fun V hV ↦ ?_
    have hopen : IsOpen {ω : ℝ | (T ω x ∩ V).Nonempty} := by
      rw [Metric.isOpen_iff]
      rintro ω ⟨y, hyT, hyV⟩
      dsimp only [T] at hyT
      rw [segment_eq_image ℝ] at hyT
      obtain ⟨t, ht, rfl⟩ := hyT
      let g : ℝ → L2Seq := fun ω' ↦
        (1 - t) • ((1 / 2 : ℝ) • x.1) + t • ((1 / 2 : ℝ) • x.1 + cCoeff ω' • l2Basis 0)
      have hg_cont : Continuous g := by
        dsimp only [g, cCoeff]
        fun_prop
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hV.preimage hg_cont) ω hyV
      refine ⟨δ, hδ, fun ω' hω' ↦ ⟨g ω', ?_, hsub hω'⟩⟩
      dsimp only [T]
      rw [segment_eq_image ℝ]
      exact ⟨t, ht, rfl⟩
    exact hopen.measurableSet
  have hT_cond : IsCondensingRandomOperator T :=
    isCondensingRandomOperator_iff.mpr fun ω ↦
      isCondensingCorrespondence_iff.mpr fun C hC_pos ↦ by
      let K : Set L2Seq := segment ℝ (0 : L2Seq) (cCoeff ω • l2Basis 0)
      have hK_zero : Metric.eKuratowskiMeasure K = 0 :=
        Metric.eKuratowskiMeasure_eq_zero_iff.mpr (isCompact_segment_real _ _).totallyBounded
      have hC_bdd : Bornology.IsBounded (((↑) : E → L2Seq) '' C) :=
        Metric.isBounded_closedBall.subset (Subtype.coe_image_subset E C)
      have hlt_top : Metric.eKuratowskiMeasure (((↑) : E → L2Seq) '' C) < ⊤ :=
        Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hC_bdd
      have himg : SetValuedMap.image (T ω) C ⊆ ((1 / 2 : ℝ) • (((↑) : E → L2Seq) '' C)) + K := by
        rintro y hy
        obtain ⟨x, hxC, hyT⟩ := SetValuedMap.mem_image_iff.mp hy
        dsimp only [T] at hyT
        rw [segment_eq_image ℝ] at hyT
        obtain ⟨t, ht, rfl⟩ := hyT
        refine ⟨(1 / 2 : ℝ) • x.1, Set.smul_mem_smul_set ⟨x, hxC, rfl⟩,
          t • (cCoeff ω • l2Basis 0), ?_, ?_⟩
        · dsimp only [K]
          rw [segment_eq_image ℝ]
          exact ⟨t, ht, by simp⟩
        · dsimp only
          rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      calc Metric.eKuratowskiMeasure (SetValuedMap.image (T ω) C)
        _ ≤ Metric.eKuratowskiMeasure (((1 / 2 : ℝ) • (((↑) : E → L2Seq) '' C)) + K) :=
            Metric.eKuratowskiMeasure_mono himg
        _ ≤ Metric.eKuratowskiMeasure ((1 / 2 : ℝ) • (((↑) : E → L2Seq) '' C)) +
              Metric.eKuratowskiMeasure K := Metric.eKuratowskiMeasure_add_le _ _
        _ = ENNReal.ofReal |(1 / 2 : ℝ)| * Metric.eKuratowskiMeasure (((↑) : E → L2Seq) '' C) := by
            rw [hK_zero, add_zero, Metric.eKuratowskiMeasure_smul]
        _ < Metric.eKuratowskiMeasure (((↑) : E → L2Seq) '' C) := by
            rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            simpa using ENNReal.mul_lt_mul_left hC_pos.ne' hlt_top.ne
              (by norm_num : ENNReal.ofReal (1 / 2) < 1)
  have hT_graph : ∀ ω, IsClosed (SetValuedMap.graph (T ω)) := fun ω ↦ by
    let K : Set L2Seq := segment ℝ (0 : L2Seq) (cCoeff ω • l2Basis 0)
    have heq : SetValuedMap.graph (T ω) =
        (fun p : E × L2Seq ↦ p.2 - (1 / 2 : ℝ) • p.1.1) ⁻¹' K := by
      ext ⟨x, y⟩
      simp only [SetValuedMap.mem_graph_iff, mem_preimage, T, K, segment_eq_image ℝ, mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ht, ?_⟩
        rw [smul_zero, zero_add, smul_add, ← add_assoc, ← add_smul]
        simp
      · rintro ⟨t, ht, h⟩
        refine ⟨t, ht, ?_⟩
        have hy : y = (1 / 2 : ℝ) • x.1 + t • (cCoeff ω • l2Basis 0) := by
          have : y - (1 / 2 : ℝ) • x.1 = t • (cCoeff ω • l2Basis 0) := by simpa using h.symm
          exact eq_add_of_sub_eq' this
        rw [hy, smul_add, ← add_assoc, ← add_smul]
        simp
    have hK_cl : IsClosed K := (isCompact_segment_real _ _).isClosed
    rw [heq]
    exact hK_cl.preimage (by fun_prop)
  have hT_sep : ∀ ω, HasLocalDiagSeparation (T ω) := fun ω ↦
    hasLocalDiagSeparation_of_isClosed_graph (hT_graph ω)
  have hT_almost : IsAlmostHemicompactRandomOperator (nonemptyClosedSubsets E) T :=
    isAlmostHemicompactRandomOperator_iff.mpr fun ω ↦
      (isCondensingRandomOperator_iff.mp hT_cond ω).isAlmostHemicompact_of_isClosed_graph
        hE_cl.isComplete isSigmaGeneratedBy_nonemptyClosedSubsets
        (fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1) (hT_ne ω) (hT_graph ω)
  have hT_alpha : SatisfiesConditionAlphaRandomOperator T :=
    satisfiesConditionAlphaRandomOperator_iff.mpr fun ω ↦
      satisfiesConditionAlpha_iff.mpr fun x₀ hx₀ ε hε ↦ by
      have hU_open : IsOpen {x : E | (T ω x ∩ Metric.ball (x₀ : L2Seq) ε).Nonempty} :=
        (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
          (isLowerSemicontinuousRandomOperator_iff.mp hT_lsc ω)) _ Metric.isOpen_ball
      refine ⟨_, hU_open, ⟨(x₀ : L2Seq), hx₀, Metric.mem_ball_self hε⟩, fun x hx ↦ ?_⟩
      obtain ⟨y, hyT, hyB⟩ := hx
      exact Metric.mem_thickening_iff.mpr
        ⟨y, hyT, by simpa only [dist_comm] using Metric.mem_ball.mp hyB⟩
  have hT_star : SatisfiesConditionStarRandomOperator Z T :=
    satisfiesConditionStarRandomOperator_iff.mpr fun ω ↦
      (satisfiesConditionAlphaRandomOperator_iff.mp hT_alpha ω).satisfiesConditionStar
        (denseRange_denseSeq E)
  have hT_fix : ∀ ω, (fixedPointSet (T ω)).Nonempty := fun ω ↦ by
    let p : L2Seq := (2 * cCoeff ω) • l2Basis 0
    have hpE : p ∈ E := by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (by linarith [(cCoeff_bounds ω).1]), norm_l2Basis 0, mul_one]
      linarith [(cCoeff_bounds ω).2]
    refine ⟨⟨p, hpE⟩, ?_⟩
    rw [mem_fixedPointSet_iff]
    have hhalf : (1 / 2 : ℝ) • p + cCoeff ω • l2Basis 0 = p := by
      dsimp only [p]
      rw [smul_smul, ← add_smul]
      congr 1
      ring
    dsimp only [T]
    exact (congrArg (· ∈ segment ℝ ((1 / 2 : ℝ) • p) ((1 / 2 : ℝ) • p + cCoeff ω • l2Basis 0))
      hhalf).mp (right_mem_segment ℝ _ _)
  have hT_low : ∀ ω, HasClosedValues (SetValuedMap.inv (T ω)) := fun ω ↦
    (hasClosedValues_and_inv_of_isClosed_graph (hT_graph ω)).2
  exact ⟨ℝ, inferInstance, L2Seq, inferInstance, inferInstance, inferInstance, ‹_›, ‹_›,
    E, Z, T, hE_ne, hE_cl, hE_conv, inferInstance, hE_noncompact,
    pos_eKuratowskiMeasure_closedBall_l2, countable_range _, denseRange_denseSeq E,
    hT_self, hT_rand, hT_lsc, hT_cond, hT_almost, hT_star, hT_alpha, hT_ne, hT_cl, hT_conv,
    hT_low, hT_graph, hT_sep, hT_fix,
    randomFixedPoint_of_condensing_conditionAlpha_closedGraph hE_cl.isComplete inferInstance
      hT_rand hT_cond hT_alpha hT_ne hT_graph hT_fix⟩

/-- **Joint intended-domain non-vacuity for lower-section condensing operators**: on the
infinite-dimensional separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ and the noncompact
closed convex unit ball $E = \overline{B}(0, 1)$, the operator whose inverse $U(\omega, y)$ is the
radial retraction contraction $y \mapsto r_1(\frac{1}{4} y + \frac{1}{4} c(\omega) e_0)$ jointly
satisfies every hypothesis of the lower-section random fixed point theorems and admits a random
fixed point. -/
theorem exists_infiniteDim_lowerSection_operator_jointly_satisfies_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (X : Type)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (E : Set X) (T : Ω → E → Set X),
      E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧ SeparableSpace E ∧ ¬ IsCompact E ∧
        (∀ ω, HasNonemptyValues (T ω)) ∧ (∀ ω, HasClosedValues (T ω)) ∧
        (∀ ω, IsClosed (SetValuedMap.graph (T ω))) ∧
        IsRandomOperator (fun ω (x : X) ↦ SetValuedMap.inv (T ω) x) ∧
        (∀ ω, LowerHemicontinuous (fun x : X ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x)) ∧
        IsCondensingRandomOperator
          (fun ω (x : ↥(Set.univ : Set X)) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)) ∧
        (∀ ω (x : X), (SetValuedMap.inv (T ω) x).Nonempty) ∧
        (∀ ω (x : X), Convex ℝ (((↑) : E → X) '' SetValuedMap.inv (T ω) x)) ∧
        IsAlmostHemicompactRandomOperator (nonemptyClosedSubsets E)
          (fun ω (x : E) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)) ∧
        ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  let _ : MeasurableSpace L2Seq := borel L2Seq
  have _ : BorelSpace L2Seq := ⟨rfl⟩
  have : SeparableSpace L2Seq := separableSpace_l2_nat
  have : SecondCountableTopology L2Seq := UniformSpace.secondCountable_of_separable L2Seq
  let E : Set L2Seq := Metric.closedBall (0 : L2Seq) 1
  have hE_ne : E.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hE_cl : IsClosed E := Metric.isClosed_closedBall
  have hE_conv : Convex ℝ E := convex_closedBall (0 : L2Seq) 1
  have hE_noncompact : ¬ IsCompact E := fun hc ↦ by
    obtain ⟨C, hC_pos⟩ := pos_eKuratowskiMeasure_closedBall_l2
    have htb : TotallyBounded (((↑) : E → L2Seq) '' C) :=
      hc.totallyBounded.subset (Subtype.coe_image_subset E C)
    exact hC_pos.ne' (Metric.eKuratowskiMeasure_eq_zero_iff.mpr htb)
  let f : ℝ → L2Seq → L2Seq := fun ω y ↦
    TauCeti.radialRetraction 1 ((1 / 4 : ℝ) • y + ((1 / 4 : ℝ) * cCoeff ω) • l2Basis 0)
  have hf_E : ∀ ω y, f ω y ∈ E := fun ω y ↦
    TauCeti.radialRetraction_mem_closedBall zero_le_one _
  have hf_lip : ∀ ω, LipschitzWith (1 / 2 : ℝ≥0) (f ω) := fun ω ↦ by
    have haff : LipschitzWith (1 / 4 : ℝ≥0)
        (fun y : L2Seq ↦ (1 / 4 : ℝ) • y + ((1 / 4 : ℝ) * cCoeff ω) • l2Basis 0) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        rfl
    have hcomp := (TauCeti.lipschitzWith_radialRetraction zero_le_one (E := L2Seq)).comp haff
    have hconst : (2 : ℝ≥0) * (1 / 4 : ℝ≥0) = (1 / 2 : ℝ≥0) := by norm_num
    rwa [hconst] at hcomp
  have hf_cont_ω : ∀ y, Continuous (fun ω ↦ f ω y) := fun y ↦
    Continuous.radialRetraction continuous_const (fun _ ↦ zero_le_one)
      (continuous_const.add ((continuous_const.mul continuous_cCoeff).smul continuous_const))
  let T : ℝ → E → Set L2Seq := fun ω e ↦ {y : L2Seq | f ω y = (e : L2Seq)}
  have hlow_eq : ∀ ω y, ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) y = {f ω y} :=
    fun ω y ↦ by
      ext z
      simp only [mem_image, SetValuedMap.mem_inv_iff, Subtype.exists, exists_and_right,
        exists_eq_right, T, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hf_E ω y, h.symm⟩⟩
  have hT_ne : ∀ ω, HasNonemptyValues (T ω) := fun ω ↦
    hasNonemptyValues_iff.mpr fun e ↦ by
      refine ⟨(4 : ℝ) • e.1 - cCoeff ω • l2Basis 0, ?_⟩
      simp only [T, mem_ofPred_eq, f]
      have harg : (1 / 4 : ℝ) • ((4 : ℝ) • e.1 - cCoeff ω • l2Basis 0) +
          ((1 / 4 : ℝ) * cCoeff ω) • l2Basis 0 = e.1 := by
        rw [smul_sub, smul_smul, smul_smul]
        norm_num
      rw [harg]
      exact TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.mp e.2)
  have hT_graph : ∀ ω, IsClosed (SetValuedMap.graph (T ω)) := fun ω ↦ by
    have heq : SetValuedMap.graph (T ω) = {p : E × L2Seq | f ω p.2 = (p.1 : L2Seq)} := by
      ext ⟨e, y⟩
      simp [T]
    rw [heq]
    exact isClosed_eq ((hf_lip ω).continuous.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)
  have hT_cl : ∀ ω, HasClosedValues (T ω) := fun ω ↦
    (hasClosedValues_and_inv_of_isClosed_graph (hT_graph ω)).1
  have hU_rand : IsRandomOperator (fun ω (x : L2Seq) ↦ SetValuedMap.inv (T ω) x) :=
    isRandomOperator_iff.mpr fun x ↦ by
      have heq : (fun ω ↦ SetValuedMap.inv (T ω) x) =
          fun ω ↦ {(⟨f ω x, hf_E ω x⟩ : E)} := by
        ext ω e
        simp only [SetValuedMap.mem_inv_iff, T, mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff]
        exact eq_comm
      rw [heq]
      exact MeasureTheory.isEffrosMeasurable_singleton
        ((hf_cont_ω x).subtype_mk _).measurable
  have hU_lsc : ∀ ω, LowerHemicontinuous
      (fun x : L2Seq ↦ ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) x) := fun ω ↦ by
    simp only [hlow_eq]
    exact (hf_lip ω).continuous.lowerHemicontinuous
  have hU_cond : IsCondensingRandomOperator
      (fun ω (x : ↥(Set.univ : Set L2Seq)) ↦
        ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) (x : L2Seq)) :=
    isCondensingRandomOperator_iff.mpr fun ω ↦
      isCondensingCorrespondence_iff.mpr fun C hC_pos ↦ by
      have himg : SetValuedMap.image
          (fun x : ↥(Set.univ : Set L2Seq) ↦
            ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) (x : L2Seq))
          C = f ω '' (((↑) : ↥(Set.univ : Set L2Seq) → L2Seq) '' C) := by
        ext z
        simp only [SetValuedMap.mem_image_iff, hlow_eq, mem_singleton_iff, mem_image]
        constructor
        · rintro ⟨x, hxC, rfl⟩
          exact ⟨(x : L2Seq), ⟨x, hxC, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
          exact ⟨x, hxC, rfl⟩
      rw [himg]
      by_cases hC_bdd : Bornology.IsBounded (((↑) : ↥(Set.univ : Set L2Seq) → L2Seq) '' C)
      · have hlt_top :
            Metric.eKuratowskiMeasure (((↑) : ↥(Set.univ : Set L2Seq) → L2Seq) '' C) < ⊤ :=
          Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hC_bdd
        refine ((hf_lip ω).eKuratowskiMeasure_image_le _).trans_lt ?_
        simpa using ENNReal.mul_lt_mul_left hC_pos.ne' hlt_top.ne
          (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1)
      · have htop :
            Metric.eKuratowskiMeasure (((↑) : ↥(Set.univ : Set L2Seq) → L2Seq) '' C) = ⊤ :=
          eKuratowskiMeasure_eq_top_iff.mpr hC_bdd
        have hf_bdd :
            Bornology.IsBounded (f ω '' (((↑) : ↥(Set.univ : Set L2Seq) → L2Seq) '' C)) :=
          (Metric.isBounded_closedBall (x := (0 : L2Seq)) (r := (1 : ℝ))).subset
            fun _ ⟨y, _, hy⟩ ↦ hy ▸ hf_E ω y
        rw [htop]
        exact Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hf_bdd
  have hU_ne : ∀ ω (x : L2Seq), (SetValuedMap.inv (T ω) x).Nonempty := fun ω x ↦
    ⟨⟨f ω x, hf_E ω x⟩, by simp [T]⟩
  have hU_conv : ∀ ω (x : L2Seq), Convex ℝ (((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) x) :=
    fun ω x ↦ by rw [hlow_eq]; exact convex_singleton _
  have hU_almost : IsAlmostHemicompactRandomOperator (nonemptyClosedSubsets E)
      (fun ω (x : E) ↦ ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) (x : L2Seq)) :=
    isAlmostHemicompactRandomOperator_iff.mpr fun ω ↦ by
      have hlipE : LipschitzWith (1 / 2 : ℝ≥0) (fun x : E ↦ f ω (x : L2Seq)) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ (hf_lip ω).dist_le_mul a.1 b.1
      have hcondE : IsCondensingCorrespondence
          (fun x : E ↦ ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) (x : L2Seq)) :=
        isCondensingCorrespondence_iff.mpr fun C hC_pos ↦ by
          have himg : SetValuedMap.image
              (fun x : E ↦ ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) (x : L2Seq)) C =
              f ω '' (((↑) : E → L2Seq) '' C) := by
            ext z
            simp only [SetValuedMap.mem_image_iff, hlow_eq, mem_singleton_iff, mem_image]
            constructor
            · rintro ⟨x, hxC, rfl⟩
              exact ⟨(x : L2Seq), ⟨x, hxC, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
              exact ⟨x, hxC, rfl⟩
          have hC_bdd : Bornology.IsBounded (((↑) : E → L2Seq) '' C) :=
            Metric.isBounded_closedBall.subset (Subtype.coe_image_subset E C)
          rw [himg]
          refine ((hf_lip ω).eKuratowskiMeasure_image_le _).trans_lt ?_
          simpa using ENNReal.mul_lt_mul_left hC_pos.ne'
            (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hC_bdd).ne
            (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1)
      have hgraphE : IsClosed (SetValuedMap.graph
          (fun x : E ↦ ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) (x : L2Seq))) := by
        have heq : SetValuedMap.graph
            (fun x : E ↦ ((↑) : E → L2Seq) '' SetValuedMap.inv (T ω) (x : L2Seq)) =
            {p : E × L2Seq | p.2 = f ω (p.1 : L2Seq)} := by
          ext ⟨x, y⟩
          simp only [SetValuedMap.mem_graph_iff, hlow_eq, mem_singleton_iff, mem_ofPred_eq]
        rw [heq]
        exact isClosed_eq continuous_snd (hlipE.continuous.comp continuous_fst)
      exact hcondE.isAlmostHemicompact_of_isClosed_graph hE_cl.isComplete
        isSigmaGeneratedBy_nonemptyClosedSubsets
        (fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1)
        (hasNonemptyValues_iff.mpr fun x ↦ by rw [hlow_eq]; exact singleton_nonempty _)
        hgraphE
  exact ⟨ℝ, inferInstance, L2Seq, inferInstance, inferInstance, inferInstance, ‹_›, ‹_›,
    E, T, hE_ne, hE_cl, hE_conv, inferInstance, hE_noncompact, hT_ne, hT_cl,
    hT_graph, hU_rand, hU_lsc, hU_cond, hU_ne, hU_conv, hU_almost,
    randomFixedPoint_of_lowerSection_closedGraph hE_ne hE_cl hE_conv inferInstance hU_rand hU_lsc
      hU_cond hU_ne hU_conv hT_graph⟩

end InfiniteDimNonVacuity

end Papers.arxiv_1507_02950
