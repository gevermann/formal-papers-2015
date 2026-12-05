module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1507_02950.HemicompactLemmas

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Local Diagonal Separation, Closed Graph Criteria, and Counterexamples (Lemmas 3.3–3.4)

This module formalizes the repaired forms and compiling counterexamples for Lemma 3.3 and
Lemma 3.4 of Monica Patriche, *Random fixed point theorems for lower semicontinuous condensing
random operators* (`arXiv:1507.02950v1`).

## Main declarations

- `Papers.arxiv_1507_02950.HasLocalDiagSeparation.isAlmostHemicompact`,
  `Papers.arxiv_1507_02950.HasLocalDiagSeparation.isAlmostHemicompact_nonemptyClosedSubsets`:
  repaired Lemma 3.3 under completeness of $E$, with counterexample
  `Papers.arxiv_1507_02950.exists_condensing_localDiagSeparation_not_almostHemicompact` on
  punctured $\ell^2(\mathbb{N}, \mathbb{R}) \setminus \{0\}$.
- `Papers.arxiv_1507_02950.hasLocalDiagSeparation_of_isClosed_graph`,
  `Papers.arxiv_1507_02950.IsCondensingCorrespondence.isAlmostHemicompact_of_isClosed_graph`:
  repaired Lemma 3.4 under closed graph, with counterexample
  `Papers.arxiv_1507_02950.exists_lsc_condensing_closedSections_not_localDiagSeparation` on
  $[0, 1]^2 \subseteq \mathbb{R}^2$.

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Lemma 3.3 (`lines 265–277`):
  - Repaired: `HasLocalDiagSeparation.isAlmostHemicompact`,
    `HasLocalDiagSeparation.isAlmostHemicompact_nonemptyClosedSubsets`.
  - Counterexample: `exists_condensing_localDiagSeparation_not_almostHemicompact`.
- Lemma 3.4 (`lines 314–323`):
  - Repaired: `hasLocalDiagSeparation_of_isClosed_graph`,
    `IsCondensingCorrespondence.isAlmostHemicompact_of_isClosed_graph`.
  - Counterexample: `exists_lsc_condensing_closedSections_not_localDiagSeparation`.

## Formalization notes

- **Lemma 3.3 (`lines 265–277`)**: omits completeness of $E$ (or $X$); disproved on
  $\ell^2(\mathbb{N}, \mathbb{R}) \setminus \{0\}$ with $T(x) = \{\frac{1}{2} x\}$.
- **Lemma 3.4 (`lines 314–323`)**: pointwise closedness of $T(x)$ and $T^{-1}(y)$ does not yield
  a uniform radius $r > 0$ in local diagonal separation (and omits completeness); disproved on
  $[0, 1]^2 \subseteq \mathbb{R}^2$ even for lower semicontinuous closed-convex-valued
  condensing correspondences. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

/-! ### Lemma 3.3: Local diagonal separation criterion, repair, and counterexample -/

section Lemma33

/-- **Repaired local diagonal separation criterion**: on a complete subset $E$ of a metric space
$X$, if $\mathcal{C}$ consists of closed subsets of $E$ that $\sigma$-generate the topology of
$E$, and $T : E \to \mathcal{P}(X)$ is a condensing correspondence with nonempty values satisfying
local diagonal separation, then $T$ is $\mathcal{C}$-almost hemicompact. -/
theorem HasLocalDiagSeparation.isAlmostHemicompact {X : Type*} [MetricSpace X] {E : Set X}
    (hE_comp : IsComplete E) {𝒞 : Set (Set E)} (h𝒞_gen : IsSigmaGeneratedBy 𝒞)
    (h𝒞_cl : ∀ C ∈ 𝒞, IsClosed C) {T : E → Set X} (hne : HasNonemptyValues T)
    (hT_cond : IsCondensingCorrespondence T) (hT_sep : HasLocalDiagSeparation T) :
    IsAlmostHemicompact 𝒞 T := by
  refine isAlmostHemicompact_iff.mpr ⟨h𝒞_gen, fun x C hC hsum ↦ ?_⟩
  have hC_tend : Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun n ↦ le_add_of_nonneg_right (distToImage_nonneg T (x n))) hsum
  have hT_tend : Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ distToImage_nonneg T (x n))
      (fun n ↦ le_add_of_nonneg_left Metric.infDist_nonneg) hsum
  obtain ⟨y, hy_mem, hdist⟩ := exists_mem_dist_tendsto_zero hne hT_tend
  have hγ_eq : Metric.eKuratowskiMeasure (((↑) : E → X) '' range x) =
      Metric.eKuratowskiMeasure (range y) := by
    rw [← Set.range_comp]
    exact eKuratowskiMeasure_range_eq_of_tendsto_dist_zero hdist
  have hγ_zero : Metric.eKuratowskiMeasure (((↑) : E → X) '' range x) = 0 := by
    by_contra hne_zero
    have hpos : 0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' range x) :=
      pos_iff_ne_zero.mpr hne_zero
    have hlt := (isCondensingCorrespondence_iff.mp hT_cond) (range x) hpos
    have hle : Metric.eKuratowskiMeasure (range y) ≤
        Metric.eKuratowskiMeasure (SetValuedMap.image T (range x)) :=
      Metric.eKuratowskiMeasure_mono (range_subset_iff.mpr fun n ↦
        SetValuedMap.mem_image_iff.mpr ⟨x n, mem_range_self n, hy_mem n⟩)
    exact (hle.trans_lt hlt).ne hγ_eq.symm
  obtain ⟨x₀, φ, hφ_mono, hφ_limE⟩ :=
    exists_subseq_of_eKuratowskiMeasure_zero hE_comp hγ_zero
  have hφ_lim : Tendsto ((fun n ↦ (x n : X)) ∘ φ) atTop (𝓝 (x₀ : X)) :=
    (continuous_subtype_val.tendsto x₀).comp hφ_limE
  have hC_ne : C.Nonempty := (isSigmaGeneratedBy_iff.mp h𝒞_gen).1 C hC
  have hx₀C_zero : Metric.infDist x₀ C = 0 :=
    tendsto_nhds_unique (((Metric.continuous_infDist_pt C).tendsto x₀).comp hφ_limE)
      (hC_tend.comp hφ_mono.tendsto_atTop)
  have hx₀C : x₀ ∈ C := ((h𝒞_cl C hC).mem_iff_infDist_zero hC_ne).mpr hx₀C_zero
  have hx₀_mem : (x₀ : X) ∈ T x₀ := by
    by_contra hnot
    obtain ⟨r, hr_pos, hr_sep⟩ := (hasLocalDiagSeparation_iff.mp hT_sep) x₀ hnot
    have h_ev₁ : ∀ᶠ k in atTop, dist (x (φ k)) x₀ < r :=
      Metric.tendsto_nhds.mp hφ_limE r hr_pos
    have h_ev₂ : ∀ᶠ k in atTop, distToImage T (x (φ k)) < r / 2 :=
      (hT_tend.comp hφ_mono.tendsto_atTop) (Iio_mem_nhds (half_pos hr_pos))
    have h_ev₃ : ∀ᶠ k in atTop, dist (x (φ k) : X) (x₀ : X) < r / 2 :=
      Metric.tendsto_nhds.mp hφ_lim (r / 2) (half_pos hr_pos)
    obtain ⟨k, hk₁, hk₂, hk₃⟩ := (h_ev₁.and (h_ev₂.and h_ev₃)).exists
    have hmem_ball : (x₀ : X) ∈ Metric.ball (x (φ k) : X) r := by
      rw [Metric.mem_ball, dist_comm]
      exact hk₃.trans (half_lt_self hr_pos)
    obtain ⟨z, hzT, hzx⟩ :=
      (distToImage_lt_iff ((hasNonemptyValues_iff.mp hne) (x (φ k)))).mp hk₂
    have hz_x₀ : dist (x₀ : X) z < r := by
      calc dist (x₀ : X) z
        _ ≤ dist (x₀ : X) (x (φ k) : X) + dist (x (φ k) : X) z := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by rw [dist_comm (x₀ : X)]; exact add_lt_add hk₃ hzx
        _ = r := add_halves r
    have hmem_thick : (x₀ : X) ∈ Metric.thickening r (T (x (φ k))) :=
      Metric.mem_thickening_iff.mpr ⟨z, hzT, hz_x₀⟩
    exact hr_sep (x (φ k)) hk₁ ⟨hmem_thick, hmem_ball⟩
  exact ⟨x₀, hx₀C, distToImage_zero_of_mem hx₀_mem⟩

/-- Specialization of the repaired local diagonal separation criterion to a closed subset $E$ of a
complete metric space $X$ with $\mathcal{C}$ equal to `nonemptyClosedSubsets E`. -/
theorem HasLocalDiagSeparation.isAlmostHemicompact_nonemptyClosedSubsets {X : Type*}
    [MetricSpace X] [CompleteSpace X] {E : Set X} (hE_cl : IsClosed E) {T : E → Set X}
    (hne : HasNonemptyValues T) (hT_cond : IsCondensingCorrespondence T)
    (hT_sep : HasLocalDiagSeparation T) :
    IsAlmostHemicompact (nonemptyClosedSubsets E) T :=
  hT_sep.isAlmostHemicompact hE_cl.isComplete isSigmaGeneratedBy_nonemptyClosedSubsets
    (fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1) hne hT_cond

private abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2Basis (n : ℕ) : L2Seq :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1

private lemma norm_l2Basis (n : ℕ) : ‖l2Basis n‖ = 1 :=
  (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) n (1 : ℝ)).trans norm_one

private lemma l2Basis_ne_zero (n : ℕ) : l2Basis n ≠ 0 := fun h ↦ by
  have h1 : ‖l2Basis n‖ = 1 := norm_l2Basis n
  rw [h, norm_zero] at h1
  norm_num at h1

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

private lemma not_totallyBounded_of_one_le_dist {X : Type*} [MetricSpace X] {f : ℕ → X}
    (hf : ∀ m n, m ≠ n → 1 ≤ dist (f m) (f n)) : ¬ TotallyBounded (range f) := by
  rw [Metric.totallyBounded_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun t ht hcov ↦ ?_⟩
  have hmem : ∀ n, f n ∈ ⋃ c ∈ t, Metric.ball c (1 / 2) := fun n ↦ hcov (mem_range_self n)
  let g : ℕ → t := fun n ↦ ⟨(mem_iUnion₂.mp (hmem n)).choose,
    (mem_iUnion₂.mp (hmem n)).choose_spec.1⟩
  have hg_ball : ∀ n, dist (f n) (g n : X) < 1 / 2 := fun n ↦
    Metric.mem_ball.mp (mem_iUnion₂.mp (hmem n)).choose_spec.2
  have : Finite t := ht
  obtain ⟨m, n, hne_mn, hgm⟩ := Finite.exists_ne_map_eq_of_infinite g
  have htri : dist (f m) (f n) < 1 := by
    calc dist (f m) (f n)
      _ ≤ dist (f m) (g m : X) + dist (g m : X) (f n) := dist_triangle _ _ _
      _ = dist (f m) (g m : X) + dist (g n : X) (f n) := by rw [hgm]
      _ < 1 / 2 + 1 / 2 := by
          rw [dist_comm (g n : X)]
          exact add_lt_add (hg_ball m) (hg_ball n)
      _ = 1 := by norm_num
  exact absurd htri (not_lt.mpr (hf m n hne_mn))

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
    obtain ⟨q, hq⟩ := exists_rat_btwn (lt_add_of_pos_right (f i) (by positivity :
      (0 : ℝ) < ε / (2 * ((N : ℝ) + 1))))
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  refine ⟨∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ),
    ⟨⟨N, q⟩, rfl⟩, ?_⟩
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
        ∑ _i : Fin N, (ε / (2 * ((N : ℝ) + 1))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
      exact (hq i).le
    have hfin_lt : (∑ _i : Fin N, (ε / (2 * ((N : ℝ) + 1)))) < ε / 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (N : ℝ) * (ε / (2 * ((N : ℝ) + 1)))
        _ = (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by field_simp
        _ < (ε / 2) * 1 := by
            gcongr
            exact (div_lt_one hN1).mpr (by linarith)
        _ = ε / 2 := mul_one _
    exact (hnorm_sum.trans hle_sum).trans_lt hfin_lt
  rw [← hsum_fin] at hs_dist
  calc dist f (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ))
    _ ≤ dist f (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i)) +
        dist (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (f i))
          (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℚ) : ℝ)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm f]
        exact add_lt_add hs_dist hdiff
    _ = ε := add_halves ε

/-- **Counterexample without completeness**: there exist a non-complete metric space $X$
(specifically $\ell^2(\mathbb{N}, \mathbb{R}) \setminus \{0\}$), a nonempty closed bounded
separable subset $E \subseteq X$ containing subsets of positive Kuratowski measure, a family
$\mathcal{C}$ of nonempty closed subsets $\sigma$-generating $\tau_E$, and a condensing
correspondence $T : E \to \mathcal{P}(X)$ with nonempty closed values satisfying local diagonal
separation that fails to be $\mathcal{C}$-almost hemicompact. -/
theorem exists_condensing_localDiagSeparation_not_almostHemicompact :
    ∃ (X : Type) (_ : MetricSpace X) (E : Set X) (𝒞 : Set (Set E)) (T : E → Set X),
      E.Nonempty ∧ IsClosed E ∧ SeparableSpace E ∧ (∀ C ∈ 𝒞, IsClosed C) ∧
        IsSigmaGeneratedBy 𝒞 ∧ HasNonemptyValues T ∧ HasClosedValues T ∧
        IsCondensingCorrespondence T ∧ HasLocalDiagSeparation T ∧
        (∃ C : Set E, 0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C)) ∧
        ¬ IsAlmostHemicompact 𝒞 T := by
  let X := {x : L2Seq // x ≠ 0}
  let E : Set X := {x : X | ‖x.1‖ ≤ 1}
  let e₀ : X := ⟨l2Basis 0, l2Basis_ne_zero 0⟩
  have he₀_mem : e₀ ∈ E := by
    change ‖l2Basis 0‖ ≤ 1
    rw [norm_l2Basis 0]
  have hE_cl : IsClosed E :=
    isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  have : SeparableSpace L2Seq := separableSpace_l2_nat
  have : SecondCountableTopology L2Seq := UniformSpace.secondCountable_of_separable L2Seq
  have : SeparableSpace E := inferInstance
  let half : E → X := fun x ↦ ⟨(1 / 2 : ℝ) • x.1.1, smul_ne_zero (by norm_num) x.1.2⟩
  let T : E → Set X := fun x ↦ {half x}
  refine ⟨X, inferInstance, E, nonemptyClosedSubsets E, T, ⟨e₀, he₀_mem⟩, hE_cl, inferInstance,
    fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1, isSigmaGeneratedBy_nonemptyClosedSubsets,
    hasNonemptyValues_iff.mpr fun x ↦ singleton_nonempty _,
    hasClosedValues_iff.mpr fun x ↦ isClosed_singleton, ?_, ?_, ?_, ?_⟩
  · rw [isCondensingCorrespondence_iff]
    intro C hC_pos
    have hC_bdd : Bornology.IsBounded (((↑) : E → X) '' C) := by
      refine Metric.isBounded_iff.mpr ⟨2, ?_⟩
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
      change dist x.1.1 y.1.1 ≤ 2
      have hx : ‖x.1.1‖ ≤ 1 := x.2
      have hy : ‖y.1.1‖ ≤ 1 := y.2
      calc dist x.1.1 y.1.1 = ‖x.1.1 - y.1.1‖ := dist_eq_norm _ _
        _ ≤ ‖x.1.1‖ + ‖y.1.1‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hlt_top : Metric.eKuratowskiMeasure (((↑) : E → X) '' C) < ⊤ :=
      Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hC_bdd
    have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun x : X ↦ (⟨(1 / 2 : ℝ) • x.1,
        smul_ne_zero (by norm_num) x.2⟩ : X)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        change dist ((1 / 2 : ℝ) • a.1) ((1 / 2 : ℝ) • b.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist a.1 b.1
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
        norm_num
    have himg : SetValuedMap.image T C =
        (fun x : X ↦ (⟨(1 / 2 : ℝ) • x.1, smul_ne_zero (by norm_num) x.2⟩ : X)) ''
          (((↑) : E → X) '' C) := by
      ext z
      simp only [SetValuedMap.mem_image_iff, T, mem_singleton_iff, mem_image]
      constructor
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨(x : X), ⟨x, hxC, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
        exact ⟨x, hxC, rfl⟩
    rw [himg]
    have hle := hlip.eKuratowskiMeasure_image_le (((↑) : E → X) '' C)
    refine hle.trans_lt ?_
    simpa using ENNReal.mul_lt_mul_left hC_pos.ne' hlt_top.ne
      (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1)
  · rw [hasLocalDiagSeparation_iff]
    intro x₀ hx₀
    have hpos : 0 < dist (x₀ : X) (half x₀) :=
      dist_pos.mpr fun h ↦ hx₀ (by simp only [T, mem_singleton_iff, h])
    refine ⟨dist (x₀ : X) (half x₀) / 3, by positivity, fun x hx ⟨hmem_thick, _⟩ ↦ ?_⟩
    obtain ⟨z, hzT, hzx⟩ := Metric.mem_thickening_iff.mp hmem_thick
    rw [mem_singleton_iff] at hzT
    subst hzT
    have hhalf_dist : dist (half x) (half x₀) = (1 / 2 : ℝ) * dist (x : X) (x₀ : X) := by
      change dist ((1 / 2 : ℝ) • x.1.1) ((1 / 2 : ℝ) • x₀.1.1) =
        (1 / 2 : ℝ) * dist x.1.1 x₀.1.1
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have htri : dist (x₀ : X) (half x₀) ≤ dist (x₀ : X) (half x) + dist (half x) (half x₀) :=
      dist_triangle _ _ _
    have hx' : dist (x : X) (x₀ : X) < dist (x₀ : X) (half x₀) / 3 := hx
    linarith
  · let seq : ℕ → E := fun n ↦ ⟨⟨l2Basis n, l2Basis_ne_zero n⟩, by
      change ‖l2Basis n‖ ≤ 1
      rw [norm_l2Basis n]⟩
    refine ⟨range seq, pos_iff_ne_zero.mpr (mt Metric.eKuratowskiMeasure_eq_zero_iff.mp ?_)⟩
    rw [← Set.range_comp]
    refine not_totallyBounded_of_one_le_dist fun m n hmn ↦ ?_
    change 1 ≤ dist (l2Basis m) (l2Basis n)
    rw [dist_l2Basis_of_ne hmn, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · intro halmost
    let seq : ℕ → E := fun n ↦
      ⟨⟨(1 / ((n : ℝ) + 1)) • l2Basis 0, smul_ne_zero (by positivity) (l2Basis_ne_zero 0)⟩, by
        change ‖(1 / ((n : ℝ) + 1)) • l2Basis 0‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_l2Basis 0, mul_one]
        exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hsum : Tendsto (fun n ↦ Metric.infDist (seq n) (univ : Set E) +
        distToImage T (seq n)) atTop (𝓝 0) := by
      have hC_zero : ∀ n, Metric.infDist (seq n) (univ : Set E) = 0 := fun n ↦
        Metric.infDist_zero_of_mem (mem_univ _)
      have hT_eq : ∀ n, distToImage T (seq n) = (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
        rw [distToImage_def, Metric.infDist_singleton]
        change dist ((1 / ((n : ℝ) + 1)) • l2Basis 0)
          ((1 / 2 : ℝ) • ((1 / ((n : ℝ) + 1)) • l2Basis 0)) = _
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [dist_eq_norm, smul_smul, ← sub_smul, norm_smul, norm_l2Basis 0, mul_one,
          Real.norm_of_nonneg (by linarith)]
        ring
      simp only [hC_zero, zero_add, hT_eq]
      have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero] using hlim
    obtain ⟨x₀, -, hx₀_zero⟩ :=
      (isAlmostHemicompact_iff.mp halmost).2 seq univ
        (mem_nonemptyClosedSubsets_iff.mpr ⟨isClosed_univ, ⟨e₀, he₀_mem⟩, mem_univ _⟩) hsum
    have hx₀_mem : (x₀ : X) ∈ T x₀ :=
      (distToImage_eq_zero_iff_mem (singleton_nonempty _) isClosed_singleton).mp hx₀_zero
    rw [mem_singleton_iff] at hx₀_mem
    have hnorm_eq : ‖x₀.1.1‖ = (1 / 2 : ℝ) * ‖x₀.1.1‖ := by
      have hval := congrArg (fun z : X ↦ ‖z.1‖) hx₀_mem
      simpa only [half, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hval
    have hnorm_pos : 0 < ‖x₀.1.1‖ := norm_pos_iff.mpr x₀.1.2
    linarith

end Lemma33

/-! ### Lemma 3.4: Closed-graph local diagonal separation, repair, and counterexample -/

section Lemma34

/-- **Repaired closed-graph local diagonal separation**: if the graph $\mathrm{Gr}(T) \subseteq
E \times X$ of $T : E \to \mathcal{P}(X)$ is closed, then $T$ satisfies local diagonal
separation. -/
theorem hasLocalDiagSeparation_of_isClosed_graph {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} (hG : IsClosed (SetValuedMap.graph T)) :
    HasLocalDiagSeparation T := by
  rw [hasLocalDiagSeparation_iff]
  intro x₀ hx₀
  have hnot_mem : (x₀, (x₀ : X)) ∈ (SetValuedMap.graph T)ᶜ := fun h ↦ hx₀ h
  obtain ⟨u, v, hu_open, hv_open, hx₀u, hx₀v, huv⟩ :=
    isOpen_prod_iff.mp hG.isOpen_compl x₀ (x₀ : X) hnot_mem
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hu_open x₀ hx₀u
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hv_open (x₀ : X) hx₀v
  let r : ℝ := min δ₁ (δ₂ / 2)
  have hr_pos : 0 < r := lt_min hδ₁ (half_pos hδ₂)
  refine ⟨r, hr_pos, fun x hx ⟨hmem_thick, _⟩ ↦ ?_⟩
  obtain ⟨y, hyT, hyx₀⟩ := Metric.mem_thickening_iff.mp hmem_thick
  have hmem_u : x ∈ u := hball₁ (Metric.mem_ball.mpr (hx.trans_le (min_le_left _ _)))
  have hmem_v : y ∈ v := by
    refine hball₂ (Metric.mem_ball.mpr ?_)
    rw [dist_comm]
    exact hyx₀.trans_le ((min_le_right _ _).trans (half_le_self hδ₂.le))
  exact huv (Set.mk_mem_prod hmem_u hmem_v) hyT

/-- **Repaired closed-graph almost hemicompactness**: on a complete subset $E$ of a metric
space $X$, if $T : E \to \mathcal{P}(X)$ is condensing with nonempty values and closed graph,
and $\mathcal{C}$ consists of closed subsets $\sigma$-generating $\tau_E$, then $T$ is
$\mathcal{C}$-almost hemicompact. -/
theorem IsCondensingCorrespondence.isAlmostHemicompact_of_isClosed_graph {X : Type*} [MetricSpace X]
    {E : Set X} (hE_comp : IsComplete E) {𝒞 : Set (Set E)} (h𝒞_gen : IsSigmaGeneratedBy 𝒞)
    (h𝒞_cl : ∀ C ∈ 𝒞, IsClosed C) {T : E → Set X} (hne : HasNonemptyValues T)
    (hT_cond : IsCondensingCorrespondence T) (hG : IsClosed (SetValuedMap.graph T)) :
    IsAlmostHemicompact 𝒞 T :=
  (hasLocalDiagSeparation_of_isClosed_graph hG).isAlmostHemicompact hE_comp h𝒞_gen h𝒞_cl hne
    hT_cond

/-- **Counterexample to closed-sections local separation**: on the compact convex separable
subset $E = [0, 1]^2 \subseteq \mathbb{R}^2$, there exists a lower semicontinuous, condensing
correspondence $T : E \to \mathcal{P}(\mathbb{R}^2)$ with nonempty closed convex values whose
lower sections $T^{-1}(y)$ are all closed in $E$, yet $T$ fails both local diagonal separation
and $\mathcal{C}$-almost hemicompactness. -/
theorem exists_lsc_condensing_closedSections_not_localDiagSeparation :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (E : Set X) (T : E → Set X),
      E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧ SeparableSpace E ∧
        LowerHemicontinuous T ∧ HasNonemptyValues T ∧ HasClosedValues T ∧ HasConvexValues T ∧
        HasClosedValues (SetValuedMap.inv T) ∧ IsCondensingCorrespondence T ∧
        ¬ HasLocalDiagSeparation T ∧ ¬ IsAlmostHemicompact (nonemptyClosedSubsets E) T := by
  let X := ℝ × ℝ
  let E : Set X := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hE_ne : E.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hE_cl : IsClosed E := isClosed_Icc.prod isClosed_Icc
  have hE_conv : Convex ℝ E := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  let T : E → Set X := fun x ↦
    if x.1.1 = 0 then {(0, 1)} else {x.1.1} ×ˢ Set.Icc (0 : ℝ) 1
  have hT_lsc : LowerHemicontinuous T := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro V hV
    rw [Metric.isOpen_iff]
    rintro x ⟨y, hyT, hyV⟩
    by_cases hx0 : x.1.1 = 0
    · simp only [T, hx0, ↓reduceIte, mem_singleton_iff] at hyT
      subst hyT
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (0, 1) hyV
      refine ⟨δ, hδ, fun z hz ↦ ?_⟩
      have hz1 : |z.1.1| < δ := by
        have hdz : dist z x < δ := Metric.mem_ball.mp hz
        have h1 : dist z.1.1 x.1.1 ≤ dist z x := le_max_left _ _
        rw [hx0, Real.dist_eq, sub_zero] at h1
        exact h1.trans_lt hdz
      by_cases hz0 : z.1.1 = 0
      · exact ⟨(0, 1), by simp only [T, hz0, ↓reduceIte, mem_singleton_iff], hyV⟩
      · refine ⟨(z.1.1, 1), ?_, hball (Metric.mem_ball.mpr ?_)⟩
        · simp only [T, hz0, ↓reduceIte]
          exact ⟨rfl, zero_le_one, le_rfl⟩
        · rw [Prod.dist_eq, Real.dist_eq, sub_zero, Real.dist_eq, sub_self, abs_zero]
          exact max_lt hz1 hδ
    · simp only [T, hx0, ↓reduceIte] at hyT
      rcases hyT with ⟨hy1, hy2⟩
      rw [mem_singleton_iff] at hy1
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV y hyV
      have hx_pos : 0 < x.1.1 := lt_of_le_of_ne x.2.1.1 (Ne.symm hx0)
      refine ⟨min δ x.1.1, lt_min hδ hx_pos, fun z hz ↦ ?_⟩
      have hdz : dist z.1.1 x.1.1 < min δ x.1.1 :=
        (le_max_left (dist z.1.1 x.1.1) (dist z.1.2 x.1.2)).trans_lt (Metric.mem_ball.mp hz)
      have hz0 : z.1.1 ≠ 0 := by
        have h1 : x.1.1 - z.1.1 ≤ |z.1.1 - x.1.1| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith [hdz.trans_le (min_le_right δ x.1.1), Real.dist_eq z.1.1 x.1.1]
      refine ⟨(z.1.1, y.2), ?_, hball (Metric.mem_ball.mpr ?_)⟩
      · simp only [T, hz0, ↓reduceIte]
        exact ⟨rfl, hy2⟩
      · rw [Prod.dist_eq]
        dsimp only
        rw [hy1, dist_self, max_eq_left dist_nonneg]
        exact hdz.trans_le (min_le_left δ x.1.1)
  have hT_ne : HasNonemptyValues T := hasNonemptyValues_iff.mpr fun x ↦ by
    by_cases hx0 : x.1.1 = 0
    · exact ⟨(0, 1), by simp only [T, hx0, ↓reduceIte, mem_singleton_iff]⟩
    · refine ⟨(x.1.1, 0), ?_⟩
      simp only [T, hx0, ↓reduceIte]
      exact ⟨rfl, le_rfl, zero_le_one⟩
  have hT_cl : HasClosedValues T := hasClosedValues_iff.mpr fun x ↦ by
    by_cases hx0 : x.1.1 = 0
    · simp only [T, hx0, ↓reduceIte, isClosed_singleton]
    · simp only [T, hx0, ↓reduceIte]
      exact isClosed_singleton.prod isClosed_Icc
  have hT_conv : HasConvexValues T := hasConvexValues_iff.mpr fun x ↦ by
    by_cases hx0 : x.1.1 = 0
    · simp only [T, hx0, ↓reduceIte, convex_singleton]
    · simp only [T, hx0, ↓reduceIte]
      exact (convex_singleton x.1.1).prod (convex_Icc (0 : ℝ) 1)
  have hT_low : HasClosedValues (SetValuedMap.inv T) := hasClosedValues_iff.mpr fun y ↦ by
    by_cases hy0 : y.1 = 0
    · by_cases hy1 : y.2 = 1
      · have heq : SetValuedMap.inv T y = {x : E | x.1.1 = 0} := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_ofPred_eq]
          by_cases hx0 : x.1.1 = 0
          · simp only [T, hx0, ↓reduceIte, mem_singleton_iff]
            exact iff_of_true (Prod.ext hy0 hy1) trivial
          · simp only [T, hx0, ↓reduceIte]
            exact ⟨fun h ↦ absurd (h.1.symm.trans hy0) hx0, False.elim⟩
        rw [heq]
        exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
      · have heq : SetValuedMap.inv T y = ∅ := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_empty_iff_false, iff_false]
          by_cases hx0 : x.1.1 = 0
          · simp only [T, hx0, ↓reduceIte, mem_singleton_iff]
            exact fun h ↦ hy1 (congrArg Prod.snd h)
          · simp only [T, hx0, ↓reduceIte]
            exact fun h ↦ hx0 (h.1.symm.trans hy0)
        rw [heq]
        exact isClosed_empty
    · by_cases hy2 : y.2 ∈ Set.Icc (0 : ℝ) 1
      · have heq : SetValuedMap.inv T y = {x : E | x.1.1 = y.1} := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_ofPred_eq]
          by_cases hx0 : x.1.1 = 0
          · simp only [T, hx0, ↓reduceIte, mem_singleton_iff]
            exact ⟨fun h ↦ absurd (congrArg Prod.fst h) hy0, fun h ↦ absurd h.symm hy0⟩
          · simp only [T, hx0, ↓reduceIte]
            exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, hy2⟩⟩
        rw [heq]
        exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
      · have heq : SetValuedMap.inv T y = ∅ := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_empty_iff_false, iff_false]
          by_cases hx0 : x.1.1 = 0
          · simp only [T, hx0, ↓reduceIte, mem_singleton_iff]
            exact fun h ↦ hy0 (congrArg Prod.fst h)
          · simp only [T, hx0, ↓reduceIte]
            exact fun h ↦ hy2 h.2
        rw [heq]
        exact isClosed_empty
  have hE_comp : IsCompact E := isCompact_Icc.prod isCompact_Icc
  have hT_cond : IsCondensingCorrespondence T := isCondensingCorrespondence_iff.mpr fun C hpos ↦ by
    have htb : TotallyBounded (((↑) : E → X) '' C) :=
      hE_comp.totallyBounded.subset (Subtype.coe_image_subset E C)
    exact False.elim (hpos.ne' (Metric.eKuratowskiMeasure_eq_zero_iff.mpr htb))
  let x₀ : E := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hnot_sep : ¬ HasLocalDiagSeparation T := by
    intro hsep
    have hx₀_not : (x₀ : X) ∉ T x₀ := by
      simp only [T, x₀, ↓reduceIte, mem_singleton_iff]
      intro h
      exact zero_ne_one (congrArg Prod.snd h)
    obtain ⟨r, hr_pos, hr⟩ := (hasLocalDiagSeparation_iff.mp hsep) x₀ hx₀_not
    let t := min (r / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) zero_lt_one
    have ht_le : t ≤ 1 := min_le_right _ _
    let x : E := ⟨(t, 0), ⟨⟨ht_pos.le, ht_le⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
    have hx_dist : dist x x₀ < r := by
      change dist (t, (0 : ℝ)) (0, 0) < r
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, Real.dist_eq, sub_self, abs_zero,
        abs_of_nonneg ht_pos.le, max_eq_left ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hx_mem : (x : X) ∈ T x := by
      simp only [T, x, ht_pos.ne', ↓reduceIte]
      exact ⟨rfl, le_rfl, zero_le_one⟩
    have hx₀_thick : (x₀ : X) ∈ Metric.thickening r (T x) :=
      Metric.mem_thickening_iff.mpr ⟨(x : X), hx_mem, by rw [dist_comm]; exact hx_dist⟩
    have hx₀_ball : (x₀ : X) ∈ Metric.ball (x : X) r := by
      rw [Metric.mem_ball, dist_comm]
      exact hx_dist
    exact hr x hx_dist ⟨hx₀_thick, hx₀_ball⟩
  have hnot_almost : ¬ IsAlmostHemicompact (nonemptyClosedSubsets E) T := by
    intro halmost
    let seq : ℕ → E := fun n ↦ ⟨(1 / ((n : ℝ) + 1), 0),
      ⟨⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
    have hsum : Tendsto (fun n ↦ Metric.infDist (seq n) ({x₀} : Set E) +
        distToImage T (seq n)) atTop (𝓝 0) := by
      have hT0 : ∀ n, distToImage T (seq n) = 0 := fun n ↦ by
        refine distToImage_zero_of_mem ?_
        have hpos : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        simp only [T, seq, hpos, ↓reduceIte]
        exact ⟨rfl, le_rfl, zero_le_one⟩
      have hC_tend : Tendsto (fun n ↦ Metric.infDist (seq n) ({x₀} : Set E)) atTop (𝓝 0) := by
        simp only [Metric.infDist_singleton]
        have heq : (fun n : ℕ ↦ dist (seq n) x₀) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
          ext n
          change dist (1 / ((n : ℝ) + 1), (0 : ℝ)) (0, 0) = _
          rw [Prod.dist_eq, Real.dist_eq, sub_zero, Real.dist_eq, sub_self, abs_zero,
            abs_of_nonneg (by positivity), max_eq_left (by positivity)]
        rw [heq]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [hT0, add_zero] using hC_tend
    obtain ⟨z, hz_eq, hz_zero⟩ :=
      (isAlmostHemicompact_iff.mp halmost).2 seq {x₀}
        (mem_nonemptyClosedSubsets_iff.mpr ⟨isClosed_singleton, singleton_nonempty _⟩) hsum
    rw [mem_singleton_iff] at hz_eq
    subst hz_eq
    have hx₀_mem : (x₀ : X) ∈ T x₀ :=
      (distToImage_eq_zero_iff_mem ((hasNonemptyValues_iff.mp hT_ne) x₀)
        ((hasClosedValues_iff.mp hT_cl) x₀)).mp hz_zero
    simp only [T, x₀, ↓reduceIte, mem_singleton_iff] at hx₀_mem
    exact zero_ne_one (congrArg Prod.snd hx₀_mem)
  exact ⟨X, inferInstance, inferInstance, inferInstance, E, T, hE_ne, hE_cl,
    hE_conv, inferInstance, hT_lsc, hT_ne, hT_cl, hT_conv, hT_low, hT_cond, hnot_sep, hnot_almost⟩

end Lemma34

end Papers.arxiv_1507_02950
