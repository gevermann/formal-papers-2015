module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1507_02950.Defs

/-!
# Hemicompactness, Lemma 3.1, and Lemma 3.2

This module formalizes the sequence distance-invariance lemma (Lemma 3.2), hemicompactness of
countably condensing operators on closed subsets of complete metric spaces (Section 3 unnumbered
proposition), and the random fixed point theorem for $\mathrm{cl}\, T$ (Lemma 3.1) from Monica
Patriche, *Random fixed point theorems for lower semicontinuous condensing random operators*
(`arXiv:1507.02950v1`).

## Main declarations

- `Papers.arxiv_1507_02950.eKuratowskiMeasure_range_eq_of_tendsto_dist_zero`: equality of
  `Metric.eKuratowskiMeasure` for sequences with vanishing pairwise distance (Lemma 3.2).
- `Papers.arxiv_1507_02950.IsCountablyCondensingCorrespondence.isHemicompact_of_isComplete`,
  `Papers.arxiv_1507_02950.IsCountablyCondensingCorrespondence.isHemicompact`,
  `Papers.arxiv_1507_02950.IsCountablyCondensingCorrespondence.isHemicompact_singleton`:
  every countably condensing nonempty-valued correspondence on a complete (or closed in a complete
  metric space) subset is hemicompact.
- `Papers.arxiv_1507_02950.IsRandomOperator.exists_randomFixedPoint_closure`: existence of a
  random fixed point for $\mathrm{cl}\, T$ (Lemma 3.1).

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Section 3 (`lines 208–211`, unnumbered proposition):
  `IsCountablyCondensingCorrespondence.isHemicompact`,
  `IsCountablyCondensingCorrespondence.isHemicompact_singleton`.
- Lemma 3.1 (`lines 246–253`):
  `IsRandomOperator.exists_randomFixedPoint_closure`.
- Lemma 3.2 (`lines 257–263`):
  `eKuratowskiMeasure_range_eq_of_tendsto_dist_zero`.
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

/-! ### Shared sequence helpers, Lemma 3.2, and countably condensing hemicompactness -/

section SequencesAndLemma32

/-- Given a nonempty-valued correspondence $T : E \to \mathcal{P}(X)$ and a sequence
$(x_n)$ in $E$ with $d(x_n, T(x_n)) \to 0$, extract a sequence $y_n \in T(x_n)$ with
$d(x_n, y_n) \to 0$. -/
theorem exists_mem_dist_tendsto_zero {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} (hne : HasNonemptyValues T) {x : ℕ → E}
    (hx : Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0)) :
    ∃ y : ℕ → X, (∀ n, y n ∈ T (x n)) ∧ Tendsto (fun n ↦ dist (x n : X) (y n)) atTop (𝓝 0) := by
  have hmem : ∀ n : ℕ, ∃ z ∈ T (x n),
      dist (x n : X) z < distToImage T (x n) + 1 / ((n : ℝ) + 1) := fun n ↦
    (distToImage_lt_iff ((hasNonemptyValues_iff.mp hne) (x n))).mp
      (lt_add_of_pos_right _ (by positivity))
  choose y hy_mem hy_dist using hmem
  refine ⟨y, hy_mem, squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hy_dist n).le) ?_⟩
  simpa using hx.add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma isBounded_range_of_tendsto_dist_zero {X : Type*} [PseudoMetricSpace X]
    {x y : ℕ → X} (hy : Bornology.IsBounded (range y))
    (hd : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    Bornology.IsBounded (range x) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd 1 zero_lt_one
  have hhead : Bornology.IsBounded (x '' {n : ℕ | n < N}) :=
    (Set.finite_lt_nat N).image x |>.isBounded
  have htail : Bornology.IsBounded (x '' {n : ℕ | N ≤ n}) := by
    rcases hy.subset_closedBall (y 0) with ⟨R, hR⟩
    refine Metric.isBounded_iff.mpr ⟨2 * (R + 1), ?_⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    have hm' : dist (x m) (y m) < 1 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN m hm
    have hn' : dist (x n) (y n) < 1 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN n hn
    have hym : dist (y m) (y 0) ≤ R := Metric.mem_closedBall.mp (hR (mem_range_self m))
    have hyn : dist (y n) (y 0) ≤ R := Metric.mem_closedBall.mp (hR (mem_range_self n))
    calc dist (x m) (x n)
      _ ≤ dist (x m) (y m) + dist (y m) (x n) := dist_triangle _ _ _
      _ ≤ dist (x m) (y m) + (dist (y m) (y 0) + dist (y 0) (x n)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ ≤ dist (x m) (y m) + (dist (y m) (y 0) + (dist (y 0) (y n) + dist (y n) (x n))) :=
          add_le_add le_rfl (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ 1 + (R + (R + 1)) := by
          rw [dist_comm (y 0) (y n), dist_comm (y n) (x n)]
          linarith
      _ = 2 * (R + 1) := by ring
  have hsub : range x = x '' {n : ℕ | n < N} ∪ x '' {n : ℕ | N ≤ n} := by
    ext z
    simp only [mem_range, mem_union, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      rcases lt_or_ge n N with hn | hn
      · exact Or.inl ⟨n, hn, rfl⟩
      · exact Or.inr ⟨n, hn, rfl⟩
    · rintro (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩) <;> exact ⟨n, rfl⟩
  rw [hsub]
  exact hhead.union htail

private lemma eKuratowskiMeasure_range_le_of_tendsto_dist_zero {X : Type*} [PseudoMetricSpace X]
    {x y : ℕ → X} (h : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    Metric.eKuratowskiMeasure (range y) ≤ Metric.eKuratowskiMeasure (range x) := by
  by_cases hx_bdd : Bornology.IsBounded (range x)
  · have hx_ne_top : Metric.eKuratowskiMeasure (range x) ≠ ⊤ :=
      (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hx_bdd).ne
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ≥0 := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    let r : ℝ≥0 := (Metric.eKuratowskiMeasure (range x)).toNNReal + δ
    have hr_eq : (r : ℝ≥0∞) = Metric.eKuratowskiMeasure (range x) + δ := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hx_ne_top]
    have hlt_r : Metric.eKuratowskiMeasure (range x) < (r : ℝ≥0∞) :=
      hr_eq ▸ ENNReal.lt_add_right hx_ne_top (ENNReal.coe_ne_zero.mpr hδ_pos.ne')
    rw [Metric.eKuratowskiMeasure_def] at hlt_r
    rcases iInf_lt_iff.mp hlt_r with ⟨s, hs⟩
    rcases iInf_lt_iff.mp hs with ⟨⟨n, hcov⟩, hs_lt⟩
    have hs_le : (s : ℝ) ≤ (r : ℝ) :=
      NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hs_lt).le
    rcases Metric.hasDiamCover_iff.mp hcov with ⟨U, hU, hdU⟩
    have hdist_symm : Tendsto (fun n ↦ dist (y n) (x n)) atTop (𝓝 0) := by
      simpa only [dist_comm] using h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist_symm ((ε : ℝ) / 4) (by positivity)
    let V : Fin (N + n) → Set X := Fin.addCases
      (fun k : Fin N ↦ ({y k.1} : Set X))
      (fun i : Fin n ↦ {z : X | ∃ m ≥ N, y m = z ∧ x m ∈ U i})
    have hV_cov : Metric.HasDiamCover ((r + δ : ℝ≥0) : ℝ) (range y) (N + n) := by
      refine Metric.hasDiamCover_iff.mpr ⟨V, ?_, ?_⟩
      · rintro _ ⟨m, rfl⟩
        rcases lt_or_ge m N with hm | hm
        · refine mem_iUnion.mpr ⟨Fin.castAdd n ⟨m, hm⟩, ?_⟩
          simp only [V, Fin.addCases_left, mem_singleton_iff]
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (hU (mem_range_self m))
          refine mem_iUnion.mpr ⟨Fin.natAdd N i, ?_⟩
          simp only [V, Fin.addCases_right]
          exact ⟨m, hm, rfl, hi⟩
      · refine Fin.addCases (motive := fun k ↦
          Bornology.IsBounded (V k) ∧ Metric.diam (V k) ≤ ((r + δ : ℝ≥0) : ℝ))
          (fun k ↦ ?_) (fun i ↦ ?_)
        · simp only [V, Fin.addCases_left]
          exact ⟨Bornology.isBounded_singleton, by rw [Metric.diam_singleton]; positivity⟩
        · simp only [V, Fin.addCases_right]
          have hdist : ∀ a ∈ {z : X | ∃ m ≥ N, y m = z ∧ x m ∈ U i},
              ∀ b ∈ {z : X | ∃ m ≥ N, y m = z ∧ x m ∈ U i},
              dist a b ≤ ((r + δ : ℝ≥0) : ℝ) := by
            rintro _ ⟨m, hm, rfl, hxm⟩ _ ⟨j, hj, rfl, hxj⟩
            have hm' : dist (y m) (x m) < (ε : ℝ) / 4 := by
              simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN m hm
            have hj' : dist (y j) (x j) < (ε : ℝ) / 4 := by
              simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN j hj
            have hxmj : dist (x m) (x j) ≤ (s : ℝ) :=
              (Metric.dist_le_diam_of_mem (hdU i).1 hxm hxj).trans (hdU i).2
            have hδ_val : (δ : ℝ) = (ε : ℝ) / 2 := rfl
            calc dist (y m) (y j)
              _ ≤ dist (y m) (x m) + dist (x m) (y j) := dist_triangle _ _ _
              _ ≤ dist (y m) (x m) + (dist (x m) (x j) + dist (x j) (y j)) :=
                  add_le_add le_rfl (dist_triangle _ _ _)
              _ ≤ (ε : ℝ) / 4 + ((s : ℝ) + (ε : ℝ) / 4) := by
                  rw [dist_comm (x j) (y j)]
                  linarith
              _ ≤ ((r + δ : ℝ≥0) : ℝ) := by
                  push_cast
                  linarith
          exact ⟨Metric.isBounded_iff.mpr ⟨_, hdist⟩,
            Metric.diam_le_of_forall_dist_le (NNReal.coe_nonneg _) hdist⟩
    calc Metric.eKuratowskiMeasure (range y)
      _ ≤ ((r + δ : ℝ≥0) : ℝ≥0∞) := Metric.eKuratowskiMeasure_le_of_hasDiamCover hV_cov
      _ = Metric.eKuratowskiMeasure (range x) + (ε : ℝ≥0∞) := by
          rw [ENNReal.coe_add, hr_eq, add_assoc, ← ENNReal.coe_add]
          simp [δ, add_halves]
  · rw [eKuratowskiMeasure_eq_top_iff.mpr hx_bdd]
    exact le_top

/-- If two sequences $(x_n)$ and $(y_n)$ in a pseudometric space satisfy
$d(x_n, y_n) \to 0$ as $n \to \infty$, then their ranges have the same extended Kuratowski measure
of noncompactness. -/
theorem eKuratowskiMeasure_range_eq_of_tendsto_dist_zero {X : Type*} [PseudoMetricSpace X]
    {x y : ℕ → X} (h : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    Metric.eKuratowskiMeasure (range x) = Metric.eKuratowskiMeasure (range y) := by
  refine le_antisymm ?_ (eKuratowskiMeasure_range_le_of_tendsto_dist_zero h)
  exact eKuratowskiMeasure_range_le_of_tendsto_dist_zero (by simpa [dist_comm] using h)

/-- On a complete subset $E$ of a metric space $X$, any sequence $(x_n)$ in $E$ whose ambient
range has zero extended Kuratowski measure admits a subsequence converging in $E$. -/
theorem exists_subseq_of_eKuratowskiMeasure_zero {X : Type*} [MetricSpace X]
    {E : Set X} (hE_comp : IsComplete E) {x : ℕ → E}
    (hγ_zero : Metric.eKuratowskiMeasure (((↑) : E → X) '' range x) = 0) :
    ∃ x₀ : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) := by
  have htb : TotallyBounded (closure (range fun n ↦ (x n : X))) := by
    rw [totallyBounded_closure, ← Metric.eKuratowskiMeasure_eq_zero_iff]
    simpa only [← Set.range_comp, Function.comp_def] using hγ_zero
  have hcl_sub : closure (range fun n ↦ (x n : X)) ⊆ E :=
    closure_minimal (range_subset_iff.mpr fun n ↦ (x n).2) hE_comp.isClosed
  have hcomp_closure : IsComplete (closure (range fun n ↦ (x n : X))) := fun _ cf hle ↦
    let ⟨z, _, hz⟩ := hE_comp _ cf (hle.trans (Filter.principal_mono.mpr hcl_sub))
    ⟨z, isClosed_iff_clusterPt.mp isClosed_closure z (cf.left.mono (le_inf hz hle)), hz⟩
  have hcomp : IsCompact (closure (range fun n ↦ (x n : X))) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, hcomp_closure⟩
  obtain ⟨x₀, hx₀_cl, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨⟨x₀, hcl_sub hx₀_cl⟩, φ, hφ_mono, ?_⟩
  rwa [tendsto_subtype_rng]

/-- Every countably condensing correspondence $T : E \to \mathcal{P}(X)$ with nonempty values on
a complete subset $E$ of a metric space is hemicompact. -/
theorem IsCountablyCondensingCorrespondence.isHemicompact_of_isComplete {X : Type*} [MetricSpace X]
    {E : Set X} (hE_comp : IsComplete E) {T : E → Set X} (hne : HasNonemptyValues T)
    (hT : IsCountablyCondensingCorrespondence T) :
    IsHemicompactCorrespondence T := by
  rw [isHemicompactCorrespondence_iff]
  intro x hx_tend
  have hT' := isCountablyCondensingCorrespondence_iff.mp hT
  obtain ⟨y, hy_mem, hdist⟩ := exists_mem_dist_tendsto_zero hne hx_tend
  have hy_bdd : Bornology.IsBounded (range y) :=
    hT'.1.subset (range_subset_iff.mpr fun n ↦ SetValuedMap.mem_image_iff.mpr
      ⟨x n, mem_univ _, hy_mem n⟩)
  have hx_bdd : Bornology.IsBounded (((↑) : E → X) '' range x) := by
    rw [← Set.range_comp]
    exact isBounded_range_of_tendsto_dist_zero hy_bdd hdist
  have hγ_eq : Metric.eKuratowskiMeasure (((↑) : E → X) '' range x) =
      Metric.eKuratowskiMeasure (range y) := by
    rw [← Set.range_comp]
    exact eKuratowskiMeasure_range_eq_of_tendsto_dist_zero hdist
  have hγ_zero : Metric.eKuratowskiMeasure (((↑) : E → X) '' range x) = 0 := by
    by_contra hne_zero
    have hpos : 0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' range x) :=
      pos_iff_ne_zero.mpr hne_zero
    have hlt := hT'.2 (range x) (countable_range x) hx_bdd hpos
    have hle : Metric.eKuratowskiMeasure (range y) ≤
        Metric.eKuratowskiMeasure (SetValuedMap.image T (range x)) :=
      Metric.eKuratowskiMeasure_mono (range_subset_iff.mpr fun n ↦
        SetValuedMap.mem_image_iff.mpr ⟨x n, mem_range_self n, hy_mem n⟩)
    exact (hle.trans_lt hlt).ne hγ_eq.symm
  exact exists_subseq_of_eKuratowskiMeasure_zero hE_comp hγ_zero

/-- Every countably condensing correspondence $T : E \to \mathcal{P}(X)$ with nonempty values on
a closed subset $E$ of a complete metric space is hemicompact. -/
theorem IsCountablyCondensingCorrespondence.isHemicompact {X : Type*} [MetricSpace X]
    [CompleteSpace X] {E : Set X} (hE_cl : IsClosed E) {T : E → Set X}
    (hne : HasNonemptyValues T) (hT : IsCountablyCondensingCorrespondence T) :
    IsHemicompactCorrespondence T :=
  hT.isHemicompact_of_isComplete hE_cl.isComplete hne

/-- Every countably condensing single-valued map $f : E \to X$ on a closed subset $E$ of a
complete metric space is hemicompact when viewed as $x \mapsto \{f(x)\}$. -/
theorem IsCountablyCondensingCorrespondence.isHemicompact_singleton {X : Type*} [MetricSpace X]
    [CompleteSpace X] {E : Set X} (hE_cl : IsClosed E) {f : E → X}
    (hf : IsCountablyCondensingCorrespondence (fun x ↦ {f x})) :
    IsHemicompactCorrespondence (fun x ↦ {f x}) :=
  hf.isHemicompact hE_cl (hasNonemptyValues_iff.mpr fun x ↦ singleton_nonempty (f x))

end SequencesAndLemma32

/-! ### Lemma 3.1: Random fixed point for `cl T` -/

section Lemma31

private lemma distToImage_closure {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (S : E → Set X) (x : E) :
    distToImage (fun y ↦ closure (S y)) x = distToImage S x := by
  simp only [distToImage_def, Metric.infDist_closure]

private lemma isAlmostHemicompact_closure {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {𝒞 : Set (Set E)} {S : E → Set X} (h : IsAlmostHemicompact 𝒞 S) :
    IsAlmostHemicompact 𝒞 (fun y ↦ closure (S y)) := by
  have h' := isAlmostHemicompact_iff.mp h
  refine isAlmostHemicompact_iff.mpr ⟨h'.1, fun x C hC htend ↦ ?_⟩
  simp only [distToImage_closure] at htend ⊢
  exact h'.2 x C hC htend

/-- **Random fixed point theorem for $\mathrm{cl}\, T$**: if $E$ is a complete separable subset of
a metric Borel space $X$, and $T : \Omega \to E \to \mathcal{P}(X)$ is a lower semicontinuous,
$\mathcal{C}$-almost hemicompact random operator with nonempty values such that
$x_\omega \in \overline{T(\omega, x_\omega)}$ for some $x_\omega \in E$ for each
$\omega \in \Omega$, then $\omega, x \mapsto \overline{T(\omega, x)}$ admits a random fixed
point. -/
theorem IsRandomOperator.exists_randomFixedPoint_closure {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {E : Set X}
    (hE_comp : IsComplete E) (hE_sep : SeparableSpace E) {𝒞 : Set (Set E)}
    {T : Ω → E → Set X} (hT_rand : IsRandomOperator T)
    (hne : ∀ ω, HasNonemptyValues (T ω))
    (hT_lsc : IsLowerSemicontinuousRandomOperator T)
    (hT_almost : IsAlmostHemicompactRandomOperator 𝒞 T)
    (hT_fix : ∀ ω : Ω, ∃ x : E, (x : X) ∈ closure (T ω x)) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E (fun ω x ↦ closure (T ω x)) ξ := by
  rcases isEmpty_or_nonempty Ω with hΩ_empty | hΩ_ne
  · exact ⟨isEmptyElim, isRandomFixedPoint_iff.mpr ⟨measurable_of_empty _, isEmptyElim⟩⟩
  obtain ⟨ω₀⟩ := hΩ_ne
  obtain ⟨x_init, _⟩ := hT_fix ω₀
  have : Nonempty E := ⟨x_init⟩
  have : CompleteSpace E := hE_comp.completeSpace_coe
  have : PolishSpace E := inferInstance
  let zseq : ℕ → E := denseSeq E
  have hz_dense : DenseRange zseq := denseRange_denseSeq E
  let Z : Set E := range zseq
  have hZ_cnt : Z.Countable := countable_range zseq
  let F : Ω → Set E := fun ω ↦ fixedPointSet (fun x ↦ closure (T ω x))
  have hF_ne : HasNonemptyValues F := hasNonemptyValues_iff.mpr fun ω ↦ by
    obtain ⟨x, hx⟩ := hT_fix ω
    exact ⟨x, mem_fixedPointSet_iff.mpr hx⟩
  have hF_cl : HasClosedValues F := hasClosedValues_iff.mpr fun ω ↦
    (isAlmostHemicompact_closure
      (isAlmostHemicompactRandomOperator_iff.mp hT_almost ω)).isClosed_fixedPointSet
      (hasNonemptyValues_iff.mpr fun x ↦ ((hasNonemptyValues_iff.mp (hne ω)) x).closure)
      (hasClosedValues_iff.mpr fun _ ↦ isClosed_closure)
  have hF_eff : MeasureTheory.IsEffrosMeasurable F := by
    have h_almost0 := isAlmostHemicompact_iff.mp
      (isAlmostHemicompactRandomOperator_iff.mp hT_almost ω₀)
    refine h_almost0.1.isEffrosMeasurable_of_forall_preimage fun C hC ↦ ?_
    let D : ℕ → Set E := fun n ↦ {x ∈ Z | Metric.infDist x C < 1 / ((n : ℝ) + 1)}
    let L : Set Ω :=
      ⋂ n : ℕ, ⋃ x ∈ D n, {ω : Ω | distToImage (T ω) x < 1 / ((n : ℝ) + 1)}
    have hD_cnt : ∀ n, (D n).Countable := fun n ↦
      hZ_cnt.mono (fun _ hx ↦ hx.1)
    have hL_meas : MeasurableSet L :=
      MeasurableSet.iInter fun n ↦ MeasurableSet.biUnion (hD_cnt n) fun x _ ↦
        (hT_rand.measurable_distToImage hne x) measurableSet_Iio
    have heq : SetValuedMap.preimage F C = L := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, F,
        mem_fixedPointSet_iff, L, mem_iInter, mem_iUnion, mem_ofPred_eq, D]
      constructor
      · rintro ⟨x₀, hx₀_fix, hx₀C⟩ n
        have hδ : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        have hV_ne : (T ω x₀ ∩ Metric.ball (x₀ : X) (1 / (2 * ((n : ℝ) + 1)))).Nonempty :=
          Metric.mem_closure_iff.mp hx₀_fix _ hδ |> fun ⟨y, hyT, hy_dist⟩ ↦
            ⟨y, hyT, Metric.mem_ball.mpr (by simpa only [dist_comm] using hy_dist)⟩
        have hopen_lsc : IsOpen {x : E |
            (T ω x ∩ Metric.ball (x₀ : X) (1 / (2 * ((n : ℝ) + 1)))).Nonempty} :=
          (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
            (isLowerSemicontinuousRandomOperator_iff.mp hT_lsc ω)) _ Metric.isOpen_ball
        have hU_open : IsOpen (Metric.ball x₀ (1 / (2 * ((n : ℝ) + 1))) ∩ {x : E |
            (T ω x ∩ Metric.ball (x₀ : X) (1 / (2 * ((n : ℝ) + 1)))).Nonempty}) :=
          Metric.isOpen_ball.inter hopen_lsc
        have hU_ne : (Metric.ball x₀ (1 / (2 * ((n : ℝ) + 1))) ∩ {x : E |
            (T ω x ∩ Metric.ball (x₀ : X) (1 / (2 * ((n : ℝ) + 1)))).Nonempty}).Nonempty :=
          ⟨x₀, Metric.mem_ball_self hδ, hV_ne⟩
        obtain ⟨k, hkU⟩ := hz_dense.exists_mem_open hU_open hU_ne
        let z : E := zseq k
        refine ⟨z, ⟨⟨k, rfl⟩, ?_⟩, ?_⟩
        · have hz_dist : dist z x₀ < 1 / (2 * ((n : ℝ) + 1)) := Metric.mem_ball.mp hkU.1
          have hC_le : Metric.infDist z C ≤ dist z x₀ := Metric.infDist_le_dist_of_mem hx₀C
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hhalf : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
            one_div_lt_one_div_of_lt hn1 (by linarith)
          exact hC_le.trans_lt (hz_dist.trans hhalf)
        · obtain ⟨y, hyT, hy_ball⟩ := hkU.2
          have hz_dist : dist (z : X) (x₀ : X) < 1 / (2 * ((n : ℝ) + 1)) :=
            Metric.mem_ball.mp hkU.1
          have hy_dist : dist (x₀ : X) y < 1 / (2 * ((n : ℝ) + 1)) := by
            simpa only [dist_comm] using Metric.mem_ball.mp hy_ball
          have hzy : dist (z : X) y < 1 / ((n : ℝ) + 1) := by
            calc dist (z : X) y
              _ ≤ dist (z : X) (x₀ : X) + dist (x₀ : X) y := dist_triangle _ _ _
              _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) :=
                  add_lt_add hz_dist hy_dist
              _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
          exact (distToImage_le_dist_of_mem hyT).trans_lt hzy
      · intro hω
        have hex : ∀ n : ℕ, ∃ x : E,
            Metric.infDist x C < 1 / ((n : ℝ) + 1) ∧
              distToImage (T ω) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
          obtain ⟨x, ⟨_, hxC⟩, hxT⟩ := hω n
          exact ⟨x, hxC, hxT⟩
        choose x hxC hxT using hex
        have hsum_tend :
            Tendsto (fun n ↦ Metric.infDist (x n) C + distToImage (T ω) (x n)) atTop (𝓝 0) := by
          refine squeeze_zero (fun n ↦ add_nonneg Metric.infDist_nonneg (distToImage_nonneg _ _))
            (fun n ↦ (add_lt_add (hxC n) (hxT n)).le) ?_
          rw [← add_zero (0 : ℝ)]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.add
            tendsto_one_div_add_atTop_nhds_zero_nat
        have h_almostω := isAlmostHemicompact_iff.mp
          (isAlmostHemicompactRandomOperator_iff.mp hT_almost ω)
        obtain ⟨x₀, hx₀C, hx₀_zero⟩ := h_almostω.2 x C hC hsum_tend
        exact ⟨x₀, (distToImage_eq_zero_iff_mem_closure
          (hasNonemptyValues_iff.mp (hne ω) x₀)).mp hx₀_zero, hx₀C⟩
    rw [heq]
    exact hL_meas
  obtain ⟨ξ, hξ⟩ := kuratowski_ryll_nardzewski_selection hF_eff hF_ne hF_cl
  exact ⟨ξ, isRandomFixedPoint_iff.mpr ⟨(isEverywhereMeasurableSelection_iff.mp hξ).1,
    fun ω ↦ mem_fixedPointSet_iff.mp ((isEverywhereMeasurableSelection_iff.mp hξ).2 ω)⟩⟩

end Lemma31

end Papers.arxiv_1507_02950
