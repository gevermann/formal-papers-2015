module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanqin Bai, Renli Liang, and Zhouwang Yang, "Splitting and successively solving augmented
Lagrangian method for optimization with semicontinuous variables and cardinality constraint",
arXiv:1506.04588 (v1), https://arxiv.org/abs/1506.04588v1. Original paper copyright (c) 2015 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1506_04588.Defs

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# First-Order Stationary Conditions Under the Robinson Constraint Qualification

First-order optimality theory for optimization with semicontinuous variables and a cardinality
constraint (`arXiv:1506.04588v1`). Given a local minimizer `x` of `f` on `probFeasibleSet X a b K`
whose active support `supportFinset x` satisfies the Robinson constraint qualification
`SatisfiesRobinsonCQ X a b x`, we establish:

1. **Robinson normal-cone multiplier vanishing and active-bound separation**:
   `eq_zero_of_satisfiesRobinsonCQ` (proving that complementary nonnegative multipliers paired
   with a Fréchet normal to `X` must all vanish under `SatisfiesRobinsonCQ`) and
   `lt_of_mem_supportFinset_of_satisfiesRobinsonCQ` (`a i < b i` on `supportFinset x`).
2. **Linearized fixed-support cone and Abadie tangent-cone equality**:
   `fixedSupportLinearizedCone`, `posTangentConeAt_fixedSupportFeasibleSet_subset`, and
   `posTangentConeAt_fixedSupportFeasibleSet_eq` on convex `X` under `SatisfiesRobinsonCQ X a b x`.
3. **First-order necessary stationary conditions and fixed-support sufficiency**:
   `exists_supportRestricted_isStationaryMultiplier`, `satisfiesStationaryCond_of_isLocalMinOn`,
   `satisfiesStationaryCond_of_isLocalMinOn_contDiff`, and converse convex sufficiency on fixed
   support `isMinOn_fixedSupportFeasibleSet_of_satisfiesStationaryCond`.
4. **Non-degenerate intended-domain witness**:
   `stationarityBenchmarkObj`, `stationarityBenchmarkLower`, `stationarityBenchmarkUpper`,
   `stationarityBenchmarkPoint`, and `stationarityBenchmark_spec` in `EuclideanSpace ℝ (Fin 3)`
   with `K = 2` (`0 < K < 3`) and `0 < a i < b i`.

## Main declarations

- `Papers.arxiv_1506_04588.eq_zero_of_satisfiesRobinsonCQ`,
  `Papers.arxiv_1506_04588.lt_of_mem_supportFinset_of_satisfiesRobinsonCQ`.
- `Papers.arxiv_1506_04588.fixedSupportLinearizedCone`,
  `Papers.arxiv_1506_04588.posTangentConeAt_fixedSupportFeasibleSet_subset`,
  `Papers.arxiv_1506_04588.posTangentConeAt_fixedSupportFeasibleSet_eq`.
- `Papers.arxiv_1506_04588.exists_supportRestricted_isStationaryMultiplier`,
  `Papers.arxiv_1506_04588.satisfiesStationaryCond_of_isLocalMinOn`,
  `Papers.arxiv_1506_04588.satisfiesStationaryCond_of_isLocalMinOn_contDiff`,
  `Papers.arxiv_1506_04588.isMinOn_fixedSupportFeasibleSet_of_satisfiesStationaryCond`.
- `Papers.arxiv_1506_04588.stationarityBenchmarkObj`,
  `Papers.arxiv_1506_04588.stationarityBenchmarkLower`,
  `Papers.arxiv_1506_04588.stationarityBenchmarkUpper`,
  `Papers.arxiv_1506_04588.stationarityBenchmarkPoint`,
  `Papers.arxiv_1506_04588.stationarityBenchmark_spec`.

## Source correspondence

Corresponds to Section 3 of `arXiv:1506.04588v1`:
- Equation (3.1) (Robinson constraint qualification): `eq_zero_of_satisfiesRobinsonCQ`,
  `lt_of_mem_supportFinset_of_satisfiesRobinsonCQ`, `fixedSupportLinearizedCone`,
  `posTangentConeAt_fixedSupportFeasibleSet_subset`,
  `posTangentConeAt_fixedSupportFeasibleSet_eq`.
- Equations (3.4)–(3.5): `exists_supportRestricted_isStationaryMultiplier`.
- Theorem 3.1 and Equation (3.2): `satisfiesStationaryCond_of_isLocalMinOn`,
  `satisfiesStationaryCond_of_isLocalMinOn_contDiff`,
  `isMinOn_fixedSupportFeasibleSet_of_satisfiesStationaryCond`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1506_04588

open Set Filter
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace Gradient Pointwise NNReal

/-! ### 1. Robinson Normal-Cone Vanishing and Active-Bound Separation -/

section RobinsonVanishing

variable {n : ℕ}

private lemma inner_innerFrechetNormalCone_nonpos_of_mem_posTangentConeAt
    {S : Set (EuclideanSpace ℝ (Fin n))} {x v d : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ VariationalAnalysis.innerFrechetNormalCone S x) (hd : d ∈ posTangentConeAt S x) :
    ⟪v, d⟫_ℝ ≤ 0 :=
  VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    (VariationalAnalysis.mem_innerFrechetNormalCone_iff.mp hv) hd

/-- Under `SatisfiesRobinsonCQ X a b x`, if `-ν + η - κ` belongs to the Fréchet normal cone to `X`
at `x` for nonnegative multipliers `ν, η` vanishing outside `supportFinset x` and complementary to
`x - b` and `-a + x`, together with `κ` vanishing on `supportFinset x`, then `ν = 0`, `η = 0`, and
`κ = 0`. -/
theorem eq_zero_of_satisfiesRobinsonCQ {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ}
    {x ν η κ : EuclideanSpace ℝ (Fin n)} (hrob : SatisfiesRobinsonCQ X a b x)
    (hnorm : -ν + η - κ ∈ VariationalAnalysis.innerFrechetNormalCone X x)
    (hν_nonneg : ∀ i, 0 ≤ ν i) (hη_nonneg : ∀ i, 0 ≤ η i)
    (hν_comp : ∀ i, ν i * (x i - b i) = 0) (hη_comp : ∀ i, η i * (-a i + x i) = 0)
    (hν_supp : ∀ i ∉ supportFinset x, ν i = 0) (hη_supp : ∀ i ∉ supportFinset x, η i = 0)
    (hκ_supp : ∀ j ∈ supportFinset x, κ j = 0) :
    ν = 0 ∧ η = 0 ∧ κ = 0 := by
  obtain ⟨d, hd, s, t, hs, ht, h₁, h₂, h₃⟩ := satisfiesRobinsonCQ_iff_forall.mp hrob
    (fun i ↦ -ν i) (fun i ↦ -η i) (fun j ↦ -κ j)
  have hpair_le : ⟪-ν + η - κ, d⟫_ℝ ≤ 0 :=
    inner_innerFrechetNormalCone_nonpos_of_mem_posTangentConeAt hnorm hd
  have hs_nonpos : ∑ i : ↥(supportFinset x), s i * ν i ≤ 0 := by
    refine Finset.sum_nonpos fun ⟨i, hi⟩ _ ↦ ?_
    by_cases hxb : x i = b i
    · have hact : i ∈ activeUpperFinset b x :=
        mem_activeUpperFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hxb⟩
      exact mul_nonpos_of_nonpos_of_nonneg (hs ⟨i, hi⟩ hact) (hν_nonneg i)
    · have hνi : ν i = 0 :=
        (mul_eq_zero.mp (hν_comp i)).resolve_right (sub_ne_zero.mpr hxb)
      simp [hνi]
  have ht_nonpos : ∑ i : ↥(supportFinset x), t i * η i ≤ 0 := by
    refine Finset.sum_nonpos fun ⟨i, hi⟩ _ ↦ ?_
    by_cases hxa : x i = a i
    · have hact : i ∈ activeLowerFinset a x :=
        mem_activeLowerFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hxa⟩
      exact mul_nonpos_of_nonpos_of_nonneg (ht ⟨i, hi⟩ hact) (hη_nonneg i)
    · have hηi : η i = 0 := (mul_eq_zero.mp (hη_comp i)).resolve_right
        (by intro h0; apply hxa; linarith)
      simp [hηi]
  have hν_sum : ‖ν‖ ^ 2 = ∑ i : ↥(supportFinset x), (ν i) ^ 2 := by
    conv_lhs => rw [← extendSubvec_restrictSubvec_of_eq_zero_outside hν_supp, norm_extendSubvec_sq]
    rfl
  have hη_sum : ‖η‖ ^ 2 = ∑ i : ↥(supportFinset x), (η i) ^ 2 := by
    conv_lhs => rw [← extendSubvec_restrictSubvec_of_eq_zero_outside hη_supp, norm_extendSubvec_sq]
    rfl
  have hκ_outside : ∀ j ∉ (supportFinset x)ᶜ, κ j = 0 := fun j hj ↦
    hκ_supp j (Finset.notMem_compl.mp hj)
  have hκ_sum : ‖κ‖ ^ 2 = ∑ j : ↥(supportFinset x)ᶜ, (κ j) ^ 2 := by
    conv_lhs => rw [← extendSubvec_restrictSubvec_of_eq_zero_outside hκ_outside,
      norm_extendSubvec_sq]
    rfl
  have hinner_ν : ⟪ν, d⟫_ℝ = ∑ i : ↥(supportFinset x), ν i * d i := by
    conv_lhs => rw [← extendSubvec_restrictSubvec_of_eq_zero_outside hν_supp]
    exact inner_extendSubvec_left (supportFinset x) (restrictSubvec (supportFinset x) ν) d
  have hinner_η : ⟪η, d⟫_ℝ = ∑ i : ↥(supportFinset x), η i * d i := by
    conv_lhs => rw [← extendSubvec_restrictSubvec_of_eq_zero_outside hη_supp]
    exact inner_extendSubvec_left (supportFinset x) (restrictSubvec (supportFinset x) η) d
  have hinner_κ : ⟪κ, d⟫_ℝ = ∑ j : ↥(supportFinset x)ᶜ, κ j * d j := by
    conv_lhs => rw [← extendSubvec_restrictSubvec_of_eq_zero_outside hκ_outside]
    exact inner_extendSubvec_left (supportFinset x)ᶜ (restrictSubvec (supportFinset x)ᶜ κ) d
  have hid : ‖ν‖ ^ 2 + ‖η‖ ^ 2 + ‖κ‖ ^ 2 = ⟪-ν + η - κ, d⟫_ℝ +
      (∑ i : ↥(supportFinset x), s i * ν i) + (∑ i : ↥(supportFinset x), t i * η i) := by
    have hpair_eq : ⟪-ν + η - κ, d⟫_ℝ = -⟪ν, d⟫_ℝ + ⟪η, d⟫_ℝ - ⟪κ, d⟫_ℝ := by
      rw [inner_sub_left, inner_add_left, inner_neg_left]
    rw [hpair_eq, hν_sum, hη_sum, hκ_sum, hinner_ν, hinner_η, hinner_κ]
    have hsum₁ : ∑ i : ↥(supportFinset x), (-(ν i * d i) + η i * d i + s i * ν i + t i * η i) =
        ∑ i : ↥(supportFinset x), ((ν i) ^ 2 + (η i) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd₁ : s i = d i + ν i := by linarith [h₁ i]
      have hd₂ : t i = -d i + η i := by linarith [h₂ i]
      rw [hd₁, hd₂]; ring
    have hsum₂ : ∑ j : ↥(supportFinset x)ᶜ, -(κ j * d j) = ∑ j : ↥(supportFinset x)ᶜ, (κ j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [h₃ j]; ring
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum₁ hsum₂
    linarith
  have hsq_nonpos : ‖ν‖ ^ 2 + ‖η‖ ^ 2 + ‖κ‖ ^ 2 ≤ 0 := by linarith
  have hν0 : ‖ν‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ν‖, sq_nonneg ‖η‖, sq_nonneg ‖κ‖]
  have hη0 : ‖η‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ν‖, sq_nonneg ‖η‖, sq_nonneg ‖κ‖]
  have hκ0 : ‖κ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ν‖, sq_nonneg ‖η‖, sq_nonneg ‖κ‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hν0), norm_eq_zero.mp (sq_eq_zero_iff.mp hη0),
    norm_eq_zero.mp (sq_eq_zero_iff.mp hκ0)⟩

/-- If `x ∈ fixedSupportBox a b (supportFinset x)` and `SatisfiesRobinsonCQ X a b x` holds, then
every active support index `i ∈ supportFinset x` satisfies the strict bound separation
`a i < b i`. -/
theorem lt_of_mem_supportFinset_of_satisfiesRobinsonCQ
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ fixedSupportBox a b (supportFinset x)) (hrob : SatisfiesRobinsonCQ X a b x) :
    ∀ i ∈ supportFinset x, a i < b i := by
  intro i hi
  have hbox := (mem_fixedSupportBox_iff.mp hx).1 i hi
  refine lt_of_le_of_ne (hbox.1.trans hbox.2) fun hab ↦ ?_
  have hxa : x i = a i := le_antisymm (hab ▸ hbox.2) hbox.1
  have hxb : x i = b i := hab ▸ hxa
  have hne : x i ≠ 0 := mem_supportFinset_iff.mp hi
  have hactU : i ∈ activeUpperFinset b x := mem_activeUpperFinset_iff.mpr ⟨hne, hxb⟩
  have hactL : i ∈ activeLowerFinset a x := mem_activeLowerFinset_iff.mpr ⟨hne, hxa⟩
  obtain ⟨d, -, s, t, hs, ht, h₁, h₂, -⟩ :=
    satisfiesRobinsonCQ_iff_forall.mp hrob (fun _ ↦ -1) (fun _ ↦ -1) (fun _ ↦ 0)
  have hs_le := hs ⟨i, hi⟩ hactU
  have ht_le := ht ⟨i, hi⟩ hactL
  have heq₁ := h₁ ⟨i, hi⟩
  have heq₂ := h₂ ⟨i, hi⟩
  linarith

end RobinsonVanishing

/-! ### 2. Linearized Fixed-Support Cone and Abadie Tangent-Cone Equality -/

section LinearizedTangentCone

private lemma eq_univ_of_convex_of_closure_eq_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C)
    (hdense : closure C = Set.univ) : C = Set.univ := by
  have hspan : affineSpan ℝ C = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hz : z ∈ closure (affineSpan ℝ C : Set E) := by
      have hsub : closure C ⊆ closure (affineSpan ℝ C : Set E) :=
        closure_mono (subset_affineSpan ℝ C)
      exact hsub (hdense ▸ mem_univ z)
    rwa [(affineSpan ℝ C).isClosed_of_finiteDimensional.closure_eq] at hz
  have hint_ne : (interior C).Nonempty := (hC.interior_nonempty_iff_affineSpan_eq_top).mpr hspan
  have hcl_int : closure (interior C) = Set.univ := by
    rw [hC.closure_interior_eq_closure_of_nonempty_interior hint_ne, hdense]
  obtain ⟨z₀, hz₀⟩ := hint_ne
  refine eq_univ_of_forall fun y ↦ ?_
  have hw_cl : (2 : ℝ) • y - z₀ ∈ closure (interior C) := hcl_int ▸ mem_univ _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  obtain ⟨w, hw_int, hw_dist⟩ := Metric.mem_closure_iff.mp hw_cl r hr
  have hu_ball : z₀ + ((2 : ℝ) • y - z₀ - w) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
    exact hw_dist
  have hu_mem : z₀ + ((2 : ℝ) • y - z₀ - w) ∈ C := interior_subset (hball hu_ball)
  have hw_mem : w ∈ C := interior_subset hw_int
  have hy_mid : ((1 / 2 : ℝ) • (z₀ + ((2 : ℝ) • y - z₀ - w)) + (1 / 2 : ℝ) • w) = y := by
    rw [smul_add, smul_sub, smul_sub, smul_smul]; norm_num; abel
  rw [← hy_mid]
  exact hC hu_mem hw_mem (by positivity) (by positivity) (by norm_num)

variable {n : ℕ}

/-- Linearized fixed-support feasible cone
`{d | (∀ i ∈ activeUpperFinset b x, d i ≤ 0) ∧ (∀ i ∈ activeLowerFinset a x, 0 ≤ d i) ∧
  ∀ j ∉ supportFinset x, d j = 0}` at `x`. -/
def fixedSupportLinearizedCone (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | (∀ i ∈ activeUpperFinset b x, d i ≤ 0) ∧
    (∀ i ∈ activeLowerFinset a x, 0 ≤ d i) ∧
    ∀ j ∉ supportFinset x, d j = 0}

lemma fixedSupportLinearizedCone_def (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fixedSupportLinearizedCone a b x =
      {d | (∀ i ∈ activeUpperFinset b x, d i ≤ 0) ∧
        (∀ i ∈ activeLowerFinset a x, 0 ≤ d i) ∧
        ∀ j ∉ supportFinset x, d j = 0} := rfl

@[simp, grind =]
lemma mem_fixedSupportLinearizedCone_iff {a b : Fin n → ℝ} {x d : EuclideanSpace ℝ (Fin n)} :
    d ∈ fixedSupportLinearizedCone a b x ↔
      (∀ i ∈ activeUpperFinset b x, d i ≤ 0) ∧
        (∀ i ∈ activeLowerFinset a x, 0 ≤ d i) ∧
        ∀ j ∉ supportFinset x, d j = 0 := Iff.rfl

/-- Every positive tangent vector to `fixedSupportFeasibleSet X a b (supportFinset x)` at `x`
belongs to `posTangentConeAt X x ∩ fixedSupportLinearizedCone a b x`. -/
theorem posTangentConeAt_fixedSupportFeasibleSet_subset
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    posTangentConeAt (fixedSupportFeasibleSet X a b (supportFinset x)) x ⊆
      posTangentConeAt X x ∩ fixedSupportLinearizedCone a b x := by
  intro d hd
  have hdX : d ∈ posTangentConeAt X x :=
    tangentConeAt_mono (fun _ hz ↦ (mem_fixedSupportFeasibleSet_iff.mp hz).1) hd
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd with
    ⟨h, w, hh_pos, -, hw_lim, hmem⟩
  refine ⟨hdX, mem_fixedSupportLinearizedCone_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun j hj ↦ ?_⟩⟩
  · rcases mem_activeUpperFinset_iff.mp hi with ⟨hne, hxb⟩
    have hi_supp : i ∈ supportFinset x := mem_supportFinset_iff.mpr hne
    have hwi : Tendsto (fun k ↦ w k i) atTop (𝓝 (d i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto d).comp hw_lim
    refine isClosed_Iic.mem_of_tendsto hwi (Eventually.of_forall fun k ↦ ?_)
    have hbox := (mem_fixedSupportBox_iff.mp (mem_fixedSupportFeasibleSet_iff.mp (hmem k)).2).1
      i hi_supp
    have hle : x i + h k * w k i ≤ b i := hbox.2
    rw [hxb] at hle
    exact nonpos_of_mul_nonpos_right (by linarith) (hh_pos k)
  · rcases mem_activeLowerFinset_iff.mp hi with ⟨hne, hxa⟩
    have hi_supp : i ∈ supportFinset x := mem_supportFinset_iff.mpr hne
    have hwi : Tendsto (fun k ↦ w k i) atTop (𝓝 (d i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto d).comp hw_lim
    refine isClosed_Ici.mem_of_tendsto hwi (Eventually.of_forall fun k ↦ ?_)
    have hbox := (mem_fixedSupportBox_iff.mp (mem_fixedSupportFeasibleSet_iff.mp (hmem k)).2).1
      i hi_supp
    have hge : a i ≤ x i + h k * w k i := hbox.1
    rw [hxa] at hge
    exact nonneg_of_mul_nonneg_right (by linarith) (hh_pos k)
  · have hwj : Tendsto (fun k ↦ w k j) atTop (𝓝 (d j)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto d).comp hw_lim
    have hxj : x j = 0 := notMem_supportFinset_iff.mp hj
    refine tendsto_nhds_unique hwj (tendsto_const_nhds.congr fun k ↦ ?_)
    have hzero := (mem_fixedSupportBox_iff.mp (mem_fixedSupportFeasibleSet_iff.mp (hmem k)).2).2
      j hj
    have heq : x j + h k * w k j = 0 := hzero
    rw [hxj, zero_add] at heq
    exact ((mul_eq_zero.mp heq).resolve_left (hh_pos k).ne').symm

private def radialRobinsonSet (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Set ((↥(supportFinset x) → ℝ) × (↥(supportFinset x) → ℝ) × (↥(supportFinset x)ᶜ → ℝ)) :=
  {u | ∃ γ : ℝ, 0 ≤ γ ∧ ∃ y ∈ X, ∃ s t : ↥(supportFinset x) → ℝ,
    (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeUpperFinset b x → s i ≤ 0) ∧
    (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeLowerFinset a x → t i ≤ 0) ∧
    u = (fun i : ↥(supportFinset x) ↦ γ * (y i - x i) - s i,
      fun i : ↥(supportFinset x) ↦ -γ * (y i - x i) - t i,
      fun j : ↥(supportFinset x)ᶜ ↦ γ * (y j - x j))}

private lemma radialRobinsonSet_eq_univ {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X) (hx : x ∈ X)
    (hrob : SatisfiesRobinsonCQ X a b x) :
    radialRobinsonSet X a b x = Set.univ := by
  have hconv : Convex ℝ (radialRobinsonSet X a b x) := by
    rintro _ ⟨γ₁, hγ₁, y₁, hy₁, s₁, t₁, hs₁, ht₁, rfl⟩
      _ ⟨γ₂, hγ₂, y₂, hy₂, s₂, t₂, hs₂, ht₂, rfl⟩ α β hα hβ hαβ
    let γ : ℝ := α * γ₁ + β * γ₂
    have hγ_nonneg : 0 ≤ γ := by positivity
    by_cases hγ0 : γ = 0
    · have hαγ₁ : α * γ₁ = 0 := by nlinarith
      have hβγ₂ : β * γ₂ = 0 := by nlinarith
      refine ⟨0, le_rfl, x, hx, α • s₁ + β • s₂, α • t₁ + β • t₂,
        fun i hi ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (hs₁ i hi))
          (mul_nonpos_of_nonneg_of_nonpos hβ (hs₂ i hi)),
        fun i hi ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (ht₁ i hi))
          (mul_nonpos_of_nonneg_of_nonpos hβ (ht₂ i hi)), ?_⟩
      ext i <;> simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        zero_mul, neg_zero, zero_sub]
      · linear_combination (y₁ i - x i) * hαγ₁ + (y₂ i - x i) * hβγ₂
      · linear_combination -(y₁ i - x i) * hαγ₁ - (y₂ i - x i) * hβγ₂
      · linear_combination (y₁ i - x i) * hαγ₁ + (y₂ i - x i) * hβγ₂
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nonneg (Ne.symm hγ0)
      let y : EuclideanSpace ℝ (Fin n) := ((α * γ₁) / γ) • y₁ + ((β * γ₂) / γ) • y₂
      have hy_mem : y ∈ X := hX hy₁ hy₂ (by positivity) (by positivity)
        (by rw [← add_div]; exact div_self hγ_pos.ne')
      have hcoord : ∀ k : Fin n, γ * (y k - x k) =
          α * (γ₁ * (y₁ k - x k)) + β * (γ₂ * (y₂ k - x k)) := fun k ↦ by
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hγ_def : γ = α * γ₁ + β * γ₂ := rfl
        field_simp [hγ_pos.ne']
        linear_combination -(x k * γ) * hγ_def
      refine ⟨γ, hγ_nonneg, y, hy_mem, α • s₁ + β • s₂, α • t₁ + β • t₂,
        fun i hi ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (hs₁ i hi))
          (mul_nonpos_of_nonneg_of_nonpos hβ (hs₂ i hi)),
        fun i hi ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (ht₁ i hi))
          (mul_nonpos_of_nonneg_of_nonpos hβ (ht₂ i hi)), ?_⟩
      ext i <;> simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      · linear_combination -(hcoord i)
      · linear_combination hcoord i
      · linear_combination -(hcoord i)
  have hdense : closure (radialRobinsonSet X a b x) = Set.univ := by
    rw [eq_univ_iff_forall]
    rintro ⟨u₁, u₂, u₃⟩
    obtain ⟨d, hd, s, t, hs, ht, h₁, h₂, h₃⟩ := satisfiesRobinsonCQ_iff_forall.mp hrob u₁ u₂ u₃
    rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hX hx] at hd
    let Φ : EuclideanSpace ℝ (Fin n) →
        (↥(supportFinset x) → ℝ) × (↥(supportFinset x) → ℝ) × (↥(supportFinset x)ᶜ → ℝ) :=
      fun v ↦ (fun i ↦ v i - s i, fun i ↦ -v i - t i, fun j ↦ v j)
    have hΦ_cont : Continuous Φ := by
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
      · exact continuous_pi fun i ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) (i : Fin n)).continuous).sub continuous_const
      · exact continuous_pi fun i ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) (i : Fin n)).continuous).neg.sub continuous_const
      · exact continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (j : Fin n)).continuous
    have hΦd : Φ d = (u₁, u₂, u₃) :=
      Prod.ext (funext h₁) (Prod.ext (funext h₂) (funext h₃))
    rw [← hΦd]
    refine closure_mono ?_ (image_closure_subset_closure_image hΦ_cont (mem_image_of_mem Φ hd))
    rintro _ ⟨_, ⟨γ, hγ, y, hy, rfl⟩, rfl⟩
    refine ⟨γ, hγ, y, hy, s, t, hs, ht, ?_⟩
    ext i <;> simp only [Φ, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  exact eq_univ_of_convex_of_closure_eq_univ hconv hdense

private lemma exists_strict_interior_point_of_satisfiesRobinsonCQ
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hX : Convex ℝ X) (hx : x ∈ fixedSupportFeasibleSet X a b (supportFinset x))
    (hrob : SatisfiesRobinsonCQ X a b x) :
    ∃ xInt ∈ X, (∀ i ∈ supportFinset x, a i < xInt i ∧ xInt i < b i) ∧
      ∀ j ∉ supportFinset x, xInt j = 0 := by
  rcases mem_fixedSupportFeasibleSet_iff.mp hx with ⟨hxX, hxBox⟩
  rcases mem_fixedSupportBox_iff.mp hxBox with ⟨hbox, hzero⟩
  have hrad := radialRobinsonSet_eq_univ hX hxX hrob
  have hmem : ((fun _ : ↥(supportFinset x) ↦ (-1 : ℝ)),
      (fun _ : ↥(supportFinset x) ↦ (-1 : ℝ)), (fun _ : ↥(supportFinset x)ᶜ ↦ (0 : ℝ))) ∈
      radialRobinsonSet X a b x := hrad ▸ mem_univ _
  rcases hmem with ⟨γ, hγ, y, hyX, s, t, hs, ht, heq⟩
  rw [Prod.mk.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨h₁, h₂, h₃⟩
  by_cases hγ0 : γ = 0
  · refine ⟨x, hxX, fun i hi ↦ ⟨lt_of_le_of_ne (hbox i hi).1 fun hax ↦ ?_,
      lt_of_le_of_ne (hbox i hi).2 fun hxb ↦ ?_⟩, hzero⟩
    · have hact : i ∈ activeLowerFinset a x :=
        mem_activeLowerFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hax.symm⟩
      have hti := ht ⟨i, hi⟩ hact
      have heqi := congr_fun h₂ ⟨i, hi⟩
      simp only [hγ0, neg_zero, zero_mul, zero_sub] at heqi
      linarith
    · have hact : i ∈ activeUpperFinset b x :=
        mem_activeUpperFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hxb⟩
      have hsi := hs ⟨i, hi⟩ hact
      have heqi := congr_fun h₁ ⟨i, hi⟩
      simp only [hγ0, zero_mul, zero_sub] at heqi
      linarith
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hy_zero : ∀ j ∉ supportFinset x, y j = 0 := fun j hj ↦ by
      have heqj := congr_fun h₃ ⟨j, Finset.mem_compl.mpr hj⟩
      dsimp only at heqj
      rw [hzero j hj, sub_zero] at heqj
      exact (mul_eq_zero.mp heqj.symm).resolve_left hγ_pos.ne'
    have hstep : ∀ i : ↥(supportFinset x), ∃ θ > (0 : ℝ), θ ≤ 1 ∧
        ∀ τ ∈ Set.Ioc (0 : ℝ) θ,
          a i < (1 - τ) * x i + τ * y i ∧ (1 - τ) * x i + τ * y i < b i := by
      rintro ⟨i, hi⟩
      have hbox_i := hbox i hi
      have hlo : ∃ θ₁ > (0 : ℝ), ∀ τ ∈ Set.Ioc (0 : ℝ) θ₁, a i < (1 - τ) * x i + τ * y i := by
        by_cases hxa : x i = a i
        · have hact : i ∈ activeLowerFinset a x :=
            mem_activeLowerFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hxa⟩
          have hti := ht ⟨i, hi⟩ hact
          have heqi := congr_fun h₂ ⟨i, hi⟩
          dsimp only at heqi
          have hpos : 0 < y i - x i := by
            have : 0 < γ * (y i - x i) := by linarith
            exact pos_of_mul_pos_right this hγ_pos.le
          refine ⟨1, one_pos, fun τ hτ ↦ ?_⟩
          rw [← hxa]; nlinarith [hτ.1]
        · have hxa_lt : a i < x i := lt_of_le_of_ne hbox_i.1 (Ne.symm hxa)
          by_cases hdiff : 0 ≤ y i - x i
          · refine ⟨1, one_pos, fun τ hτ ↦ ?_⟩
            nlinarith [hτ.1]
          · push Not at hdiff
            let θ₁ : ℝ := (x i - a i) / (2 * (x i - y i))
            have hθ₁_pos : 0 < θ₁ := div_pos (sub_pos.mpr hxa_lt) (by linarith)
            refine ⟨θ₁, hθ₁_pos, fun τ hτ ↦ ?_⟩
            have hmul : τ * (2 * (x i - y i)) ≤ x i - a i :=
              (le_div_iff₀ (by linarith)).mp hτ.2
            nlinarith [hτ.1]
      have hhi : ∃ θ₂ > (0 : ℝ), ∀ τ ∈ Set.Ioc (0 : ℝ) θ₂, (1 - τ) * x i + τ * y i < b i := by
        by_cases hxb : x i = b i
        · have hact : i ∈ activeUpperFinset b x :=
            mem_activeUpperFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hxb⟩
          have hsi := hs ⟨i, hi⟩ hact
          have heqi := congr_fun h₁ ⟨i, hi⟩
          dsimp only at heqi
          have hneg : y i - x i < 0 := by
            have : γ * (y i - x i) < 0 := by linarith
            exact neg_of_mul_neg_right this hγ_pos.le
          refine ⟨1, one_pos, fun τ hτ ↦ ?_⟩
          rw [← hxb]; nlinarith [hτ.1]
        · have hxb_lt : x i < b i := lt_of_le_of_ne hbox_i.2 hxb
          by_cases hdiff : y i - x i ≤ 0
          · refine ⟨1, one_pos, fun τ hτ ↦ ?_⟩
            nlinarith [hτ.1]
          · push Not at hdiff
            let θ₂ : ℝ := (b i - x i) / (2 * (y i - x i))
            have hθ₂_pos : 0 < θ₂ := div_pos (sub_pos.mpr hxb_lt) (by linarith)
            refine ⟨θ₂, hθ₂_pos, fun τ hτ ↦ ?_⟩
            have hmul : τ * (2 * (y i - x i)) ≤ b i - x i :=
              (le_div_iff₀ (by linarith)).mp hτ.2
            nlinarith [hτ.1]
      rcases hlo with ⟨θ₁, hθ₁, hlo'⟩
      rcases hhi with ⟨θ₂, hθ₂, hhi'⟩
      refine ⟨min 1 (min θ₁ θ₂), lt_min one_pos (lt_min hθ₁ hθ₂), min_le_left _ _, fun τ hτ ↦ ?_⟩
      exact ⟨hlo' τ ⟨hτ.1, hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩,
        hhi' τ ⟨hτ.1, hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
    choose θ hθ_pos hθ_le hθ_mem using hstep
    by_cases hne : (Finset.univ : Finset ↥(supportFinset x)).Nonempty
    · let τ : ℝ := Finset.univ.inf' hne θ
      have hτ_pos : 0 < τ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hθ_pos i
      obtain ⟨i₀, hi₀⟩ := hne
      have hτ_le : τ ≤ 1 := (Finset.inf'_le θ hi₀).trans (hθ_le i₀)
      refine ⟨(1 - τ) • x + τ • y, hX hxX hyX (by linarith) hτ_pos.le (by ring),
        fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          hθ_mem ⟨i, hi⟩ τ ⟨hτ_pos, Finset.inf'_le θ (Finset.mem_univ ⟨i, hi⟩)⟩
      · simp [PiLp.add_apply, PiLp.smul_apply, hzero j hj, hy_zero j hj]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨x, hxX, fun i hi ↦ ?_, hzero⟩
      exact absurd (Finset.mem_univ (⟨i, hi⟩ : ↥(supportFinset x))) (by simp [hne])

private lemma exists_offSupport_generators_of_satisfiesRobinsonCQ
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x xInt : EuclideanSpace ℝ (Fin n)}
    (hX : Convex ℝ X) (hx : x ∈ fixedSupportFeasibleSet X a b (supportFinset x))
    (hrob : SatisfiesRobinsonCQ X a b x) (hxInt : xInt ∈ X)
    (hxInt_box : ∀ i ∈ supportFinset x, a i < xInt i ∧ xInt i < b i)
    (hxInt_zero : ∀ j ∉ supportFinset x, xInt j = 0) :
    ∃ (zPos : ↥(supportFinset x)ᶜ → EuclideanSpace ℝ (Fin n))
      (αPos : ↥(supportFinset x)ᶜ → ℝ) (zNeg : EuclideanSpace ℝ (Fin n)) (αNeg : ℝ),
      (∀ j, 0 < αPos j) ∧ 0 < αNeg ∧
      (∀ j, zPos j ∈ X) ∧ zNeg ∈ X ∧
      (∀ j, ∀ i ∈ supportFinset x, a i ≤ zPos j i ∧ zPos j i ≤ b i) ∧
      (∀ i ∈ supportFinset x, a i ≤ zNeg i ∧ zNeg i ≤ b i) ∧
      (∀ j k : ↥(supportFinset x)ᶜ, zPos j k = if k = j then αPos j else 0) ∧
      (∀ k : ↥(supportFinset x)ᶜ, zNeg k = -αNeg) := by
  classical
  rcases mem_fixedSupportFeasibleSet_iff.mp hx with ⟨hxX, hxBox⟩
  have hzero := (mem_fixedSupportBox_iff.mp hxBox).2
  have hrad := radialRobinsonSet_eq_univ hX hxX hrob
  have hpull : ∀ target : ↥(supportFinset x)ᶜ → ℝ,
      ∃ z ∈ X, ∃ α > (0 : ℝ),
        (∀ i ∈ supportFinset x, a i ≤ z i ∧ z i ≤ b i) ∧
        ∀ k : ↥(supportFinset x)ᶜ, z k = α * target k := by
    intro target
    have hmem : ((fun _ : ↥(supportFinset x) ↦ (0 : ℝ)),
        (fun _ : ↥(supportFinset x) ↦ (0 : ℝ)), target) ∈ radialRobinsonSet X a b x :=
      hrad ▸ mem_univ _
    rcases hmem with ⟨γ, hγ, y, hyX, s, t, _, _, heq⟩
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    have h₃ := heq.2.2
    by_cases hγ0 : γ = 0
    · have ht0 : ∀ k : ↥(supportFinset x)ᶜ, target k = 0 := fun k ↦ by
        have hk := congr_fun h₃ k
        simp only [hγ0, zero_mul] at hk
        exact hk
      refine ⟨xInt, hxInt, 1, one_pos, fun i hi ↦ ⟨(hxInt_box i hi).1.le, (hxInt_box i hi).2.le⟩,
        fun k ↦ ?_⟩
      rw [ht0 k, mul_zero, hxInt_zero k (Finset.mem_compl.mp k.2)]
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
      have hy_k : ∀ k : ↥(supportFinset x)ᶜ, y k = γ⁻¹ * target k := fun k ↦ by
        have hk := congr_fun h₃ k
        dsimp only at hk
        rw [hzero k (Finset.mem_compl.mp k.2), sub_zero] at hk
        field_simp [hγ_pos.ne']
        linarith
      let M : ℝ := ‖y - xInt‖ + 1
      have hM_pos : 0 < M := by positivity
      have hcoord : ∀ i : ↥(supportFinset x), ∃ ε > (0 : ℝ), ε ≤ 1 ∧
          a i ≤ (1 - ε) * xInt i + ε * y i ∧ (1 - ε) * xInt i + ε * y i ≤ b i := by
        rintro ⟨i, hi⟩
        have hbi := hxInt_box i hi
        let r : ℝ := min (xInt i - a i) (b i - xInt i)
        have hr_pos : 0 < r := lt_min (sub_pos.mpr hbi.1) (sub_pos.mpr hbi.2)
        let ε : ℝ := min 1 (r / M)
        have hε_pos : 0 < ε := lt_min one_pos (div_pos hr_pos hM_pos)
        have hdiff_abs : |y i - xInt i| ≤ M := by
          have hproj : |y i - xInt i| ≤ ‖y - xInt‖ := by
            have hsq : |y i - xInt i| ^ 2 ≤ ‖y - xInt‖ ^ 2 := by
              rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
              exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((y - xInt) j)) (Finset.mem_univ i)
            nlinarith [abs_nonneg (y i - xInt i), norm_nonneg (y - xInt)]
          dsimp [M]; linarith
        have hmul_le : ε * |y i - xInt i| ≤ r :=
          calc ε * |y i - xInt i| ≤ (r / M) * M :=
                mul_le_mul (min_le_right _ _) hdiff_abs (abs_nonneg _) (div_pos hr_pos hM_pos).le
            _ = r := div_mul_cancel₀ r hM_pos.ne'
        have habs := abs_le.mp (by rwa [← abs_of_pos hε_pos, ← abs_mul] at hmul_le)
        refine ⟨ε, hε_pos, min_le_left _ _, ?_, ?_⟩
        · have hr1 : r ≤ xInt i - a i := min_le_left _ _
          have : (1 - ε) * xInt i + ε * y i = xInt i + ε * (y i - xInt i) := by ring
          linarith
        · have hr2 : r ≤ b i - xInt i := min_le_right _ _
          have : (1 - ε) * xInt i + ε * y i = xInt i + ε * (y i - xInt i) := by ring
          linarith
      choose εf hε_pos hε_le hε_box using hcoord
      let ε : ℝ := if hne : (Finset.univ : Finset ↥(supportFinset x)).Nonempty then
        Finset.univ.inf' hne εf else 1
      have hε_pos' : 0 < ε := by
        dsimp only [ε]; split_ifs with hne
        · exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hε_pos i
        · exact one_pos
      have hε_le' : ε ≤ 1 := by
        dsimp only [ε]; split_ifs with hne
        · obtain ⟨i₀, hi₀⟩ := hne
          exact (Finset.inf'_le εf hi₀).trans (hε_le i₀)
        · exact le_rfl
      let z : EuclideanSpace ℝ (Fin n) := (1 - ε) • xInt + ε • y
      refine ⟨z, hX hxInt hyX (by linarith) hε_pos'.le (by ring), ε * γ⁻¹,
        mul_pos hε_pos' (inv_pos.mpr hγ_pos), fun i hi ↦ ?_, fun k ↦ ?_⟩
      · have hne : (Finset.univ : Finset ↥(supportFinset x)).Nonempty :=
          ⟨⟨i, hi⟩, Finset.mem_univ _⟩
        have hε_le_i : ε ≤ εf ⟨i, hi⟩ := by
          dsimp only [ε]; split_ifs
          exact Finset.inf'_le εf (Finset.mem_univ ⟨i, hi⟩)
        -- z is on segment [xInt, (1 - ε_i) xInt + ε_i y]
        let t : ℝ := ε / εf ⟨i, hi⟩
        have ht0 : 0 ≤ t := div_nonneg hε_pos'.le (hε_pos ⟨i, hi⟩).le
        have ht1 : t ≤ 1 := (div_le_one (hε_pos ⟨i, hi⟩)).mpr hε_le_i
        have hzi : z i = (1 - t) * xInt i +
            t * ((1 - εf ⟨i, hi⟩) * xInt i + εf ⟨i, hi⟩ * y i) := by
          simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
          field_simp [(hε_pos ⟨i, hi⟩).ne']
          ring
        have hbi := hxInt_box i hi
        have hbi' := hε_box ⟨i, hi⟩
        rw [hzi]
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hxInt_zero k (Finset.mem_compl.mp k.2), mul_zero, zero_add, hy_k k, mul_assoc]
  choose zPos hzPos_X αPos hαPos_pos hzPos_box hzPos_off using
    fun j : ↥(supportFinset x)ᶜ ↦ hpull (fun k ↦ if k = j then 1 else 0)
  obtain ⟨zNeg, hzNeg_X, αNeg, hαNeg_pos, hzNeg_box, hzNeg_off⟩ :=
    hpull (fun _ ↦ -1)
  refine ⟨zPos, αPos, zNeg, αNeg, hαPos_pos, hαNeg_pos, hzPos_X, hzNeg_X, hzPos_box, hzNeg_box,
    fun j k ↦ ?_, fun k ↦ ?_⟩
  · rw [hzPos_off j k]; split_ifs <;> ring
  · rw [hzNeg_off k]; ring

private lemma active_slope_box_eventually
    {a b : Fin n → ℝ} {x xInt d : EuclideanSpace ℝ (Fin n)} {h : ℕ → ℝ}
    {w : ℕ → EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ m, 0 < h m) (hh_lim : Tendsto h atTop (𝓝 0)) (hw_lim : Tendsto w atTop (𝓝 d))
    (hbox : ∀ i ∈ supportFinset x, a i ≤ x i ∧ x i ≤ b i)
    (hxInt_box : ∀ i ∈ supportFinset x, a i < xInt i ∧ xInt i < b i)
    (hd_up : ∀ i ∈ activeUpperFinset b x, d i ≤ 0)
    (hd_lo : ∀ i ∈ activeLowerFinset a x, 0 ≤ d i) (i : Fin n) (hi : i ∈ supportFinset x) :
    ∀ᶠ m in atTop,
      a i ≤ (x i + h m * w m i + h m * δ * xInt i) / (1 + h m * δ) ∧
      (x i + h m * w m i + h m * δ * xInt i) / (1 + h m * δ) ≤ b i := by
  have hbi := hbox i hi
  have hxInt_i := hxInt_box i hi
  have hwi_lim : Tendsto (fun m ↦ w m i) atTop (𝓝 (d i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto d).comp hw_lim
  have hcore_lim :
      Tendsto (fun m ↦ (x i + h m * w m i + h m * δ * xInt i) / (1 + h m * δ))
        atTop (𝓝 (x i)) := by
    have h1 : Tendsto (fun m ↦ x i + h m * w m i + h m * (δ * xInt i)) atTop (𝓝 (x i)) := by
      simpa using ((tendsto_const_nhds (x := x i)).add (hh_lim.mul hwi_lim)).add
        (hh_lim.mul (tendsto_const_nhds (x := δ * xInt i)))
    have h1' : Tendsto (fun m ↦ x i + h m * w m i + h m * δ * xInt i) atTop (𝓝 (x i)) :=
      h1.congr fun m ↦ by ring
    have h2 : Tendsto (fun m ↦ 1 + h m * δ) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hh_lim.mul (tendsto_const_nhds (x := δ)))
    simpa only [← div_eq_mul_inv, div_one] using h1'.mul (h2.inv₀ one_ne_zero)
  have hlo_ev : ∀ᶠ m in atTop,
      a i ≤ (x i + h m * w m i + h m * δ * xInt i) / (1 + h m * δ) := by
    by_cases hxa : x i = a i
    · have hact : i ∈ activeLowerFinset a x :=
        mem_activeLowerFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hxa⟩
      have hpos_slope : 0 < d i + δ * (xInt i - a i) :=
        add_pos_of_nonneg_of_pos (hd_lo i hact) (mul_pos hδ (sub_pos.mpr hxInt_i.1))
      filter_upwards [(hwi_lim.add tendsto_const_nhds).eventually (Ioi_mem_nhds hpos_slope)]
        with m hm
      have hden : 0 < 1 + h m * δ := by have := hh_pos m; positivity
      rw [le_div_iff₀ hden, ← hxa]
      have : x i + h m * w m i + h m * δ * xInt i - x i * (1 + h m * δ) =
          h m * (w m i + δ * (xInt i - x i)) := by ring
      rw [hxa] at this ⊢; nlinarith [hh_pos m]
    · filter_upwards [hcore_lim.eventually
        (Ioi_mem_nhds (lt_of_le_of_ne hbi.1 (Ne.symm hxa)))] with m hm using hm.le
  have hhi_ev : ∀ᶠ m in atTop,
      (x i + h m * w m i + h m * δ * xInt i) / (1 + h m * δ) ≤ b i := by
    by_cases hxb : x i = b i
    · have hact : i ∈ activeUpperFinset b x :=
        mem_activeUpperFinset_iff.mpr ⟨mem_supportFinset_iff.mp hi, hxb⟩
      have hneg_slope : d i + δ * (xInt i - b i) < 0 :=
        add_neg_of_nonpos_of_neg (hd_up i hact)
          (mul_neg_of_pos_of_neg hδ (sub_neg.mpr hxInt_i.2))
      filter_upwards [(hwi_lim.add tendsto_const_nhds).eventually (Iio_mem_nhds hneg_slope)]
        with m hm
      have hden : 0 < 1 + h m * δ := by have := hh_pos m; positivity
      rw [div_le_iff₀ hden, ← hxb]
      have : x i + h m * w m i + h m * δ * xInt i - x i * (1 + h m * δ) =
          h m * (w m i + δ * (xInt i - x i)) := by ring
      rw [hxb] at this ⊢; nlinarith [hh_pos m]
    · filter_upwards [hcore_lim.eventually
        (Iio_mem_nhds (lt_of_le_of_ne hbi.2 hxb))] with m hm using hm.le
  exact hlo_ev.and hhi_ev

private lemma pert_mem_posTangentConeAt_fixedSupportFeasibleSet
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ}
    {x xInt d : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hx : x ∈ fixedSupportFeasibleSet X a b (supportFinset x))
    (hrob : SatisfiesRobinsonCQ X a b x) (hdX : d ∈ posTangentConeAt X x)
    (hdLin : d ∈ fixedSupportLinearizedCone a b x) (hxInt_X : xInt ∈ X)
    (hxInt_box : ∀ i ∈ supportFinset x, a i < xInt i ∧ xInt i < b i)
    (hxInt_zero : ∀ j ∉ supportFinset x, xInt j = 0) {δ : ℝ} (hδ : 0 < δ) :
    d + δ • (xInt - x) ∈ posTangentConeAt (fixedSupportFeasibleSet X a b (supportFinset x)) x := by
  classical
  rcases mem_fixedSupportLinearizedCone_iff.mp hdLin with ⟨hd_up, hd_lo, hd_zero⟩
  rcases mem_fixedSupportBox_iff.mp hx.2 with ⟨hbox, hzero⟩
  obtain ⟨zPos, αPos, zNeg, αNeg, hαPos, hαNeg, hzPos_X, hzNeg_X, hzPos_box, hzNeg_box,
    hzPos_off, hzNeg_off⟩ := exists_offSupport_generators_of_satisfiesRobinsonCQ hX hx hrob
      hxInt_X hxInt_box hxInt_zero
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hdX with
    ⟨h, w, hh_pos, hh_lim, hw_lim, hmemX⟩
  let M : ℕ → ℝ := fun m ↦ ∑ k : ↥(supportFinset x)ᶜ, max 0 (w m k)
  let cPos : ℕ → ↥(supportFinset x)ᶜ → ℝ := fun m j ↦ (M m - w m j) / αPos j
  let cNeg : ℕ → ℝ := fun m ↦ M m / αNeg
  have hcPos_nonneg : ∀ m j, 0 ≤ cPos m j := fun m j ↦
    div_nonneg (sub_nonneg.mpr <| (le_max_right 0 (w m j)).trans <|
      Finset.single_le_sum (f := fun k : ↥(supportFinset x)ᶜ ↦ max 0 (w m k))
        (fun k _ ↦ le_max_left 0 (w m k)) (Finset.mem_univ j)) (hαPos j).le
  have hcNeg_nonneg : ∀ m, 0 ≤ cNeg m := fun m ↦
    div_nonneg (Finset.sum_nonneg fun k _ ↦ le_max_left 0 (w m k)) hαNeg.le
  have hw_off_lim : ∀ j : ↥(supportFinset x)ᶜ, Tendsto (fun m ↦ w m j) atTop (𝓝 0) := fun j ↦ by
    have hj : Tendsto (fun m ↦ w m j) atTop (𝓝 (d j)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (j : Fin n)).continuous.tendsto d).comp hw_lim
    rwa [hd_zero j (Finset.mem_compl.mp j.2)] at hj
  have hM_lim : Tendsto M atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset ↥(supportFinset x)ᶜ) fun k _ ↦
      (((continuous_const (y := (0 : ℝ))).max continuous_id).tendsto 0).comp (hw_off_lim k)
    simpa only [M, Function.comp_def, id_eq, max_self, Finset.sum_const_zero] using hsum
  have hcPos_lim : ∀ j, Tendsto (fun m ↦ cPos m j) atTop (𝓝 0) := fun j ↦ by
    simpa [cPos, sub_zero, zero_div] using (hM_lim.sub (hw_off_lim j)).div_const (αPos j)
  have hcNeg_lim : Tendsto cNeg atTop (𝓝 0) := by
    simpa [cNeg, zero_div] using hM_lim.div_const αNeg
  let S : ℕ → ℝ := fun m ↦ 1 + h m * (δ + cNeg m + ∑ j, cPos m j)
  have hS_pos : ∀ m, 0 < S m := fun m ↦
    add_pos zero_lt_one <| mul_pos (hh_pos m) <| add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hδ (hcNeg_nonneg m))
      (Finset.sum_nonneg fun j _ ↦ hcPos_nonneg m j)
  have hS_lim : Tendsto S atTop (𝓝 1) := by
    have hsum_lim : Tendsto (fun m ↦ δ + cNeg m + ∑ j, cPos m j) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds.add hcNeg_lim).add
        (tendsto_finsetSum Finset.univ fun j _ ↦ hcPos_lim j)
    simpa [S] using tendsto_const_nhds.add (hh_lim.mul hsum_lim)
  let τ : ℕ → ℝ := fun m ↦ h m / S m
  have hτ_pos : ∀ m, 0 < τ m := fun m ↦ div_pos (hh_pos m) (hS_pos m)
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by
    simpa only [τ, ← div_eq_mul_inv, div_one] using hh_lim.mul (hS_lim.inv₀ one_ne_zero)
  let ySeq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    (1 / S m) • (x + h m • w m) + ((h m * δ) / S m) • xInt +
      ((h m * cNeg m) / S m) • zNeg + ∑ j, ((h m * cPos m j) / S m) • zPos j
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (τ m)⁻¹ • (ySeq m - x)
  have hu_eq : ∀ m, uSeq m = w m + δ • (xInt - x) + cNeg m • (zNeg - x) +
      ∑ j, cPos m j • (zPos j - x) := fun m ↦ by
    have hSm : S m ≠ 0 := (hS_pos m).ne'
    have hhm : h m ≠ 0 := (hh_pos m).ne'
    ext i; simp only [uSeq, ySeq, τ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    have hS_def : S m = 1 + h m * (δ + cNeg m + ∑ j, cPos m j) := rfl
    have hsum_div : ∑ j, h m * cPos m j / S m * zPos j i =
        (h m * ∑ j, cPos m j * zPos j i) / S m := by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_sub : ∑ j, cPos m j * (zPos j i - x i) =
        (∑ j, cPos m j * zPos j i) - (∑ j, cPos m j) * x i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum_div, hsum_sub]; field_simp [hSm, hhm]
    linear_combination -(x i * h m) * hS_def
  have hu_lim : Tendsto uSeq atTop (𝓝 (d + δ • (xInt - x))) := by
    rw [funext hu_eq]
    have h1 := hw_lim.add (tendsto_const_nhds (x := δ • (xInt - x)))
    have h2 : Tendsto (fun m ↦ cNeg m • (zNeg - x)) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) :=
      by simpa using hcNeg_lim.smul_const (zNeg - x)
    have h3 : Tendsto (fun m ↦ ∑ j, cPos m j • (zPos j - x)) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
      simpa only [zero_smul, Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset ↥(supportFinset x)ᶜ) fun j _ ↦
          (hcPos_lim j).smul_const (zPos j - x)
    simpa using (h1.add h2).add h3
  have hy_X : ∀ m, ySeq m ∈ X := fun m ↦ by
    let ι := Option (Option ↥(supportFinset x)ᶜ)
    let wt : ι → ℝ := fun
      | none => 1 / S m
      | some none => (h m * δ + h m * cNeg m) / S m
      | some (some j) => (h m * cPos m j) / S m
    let pt : ι → EuclideanSpace ℝ (Fin n) := fun
      | none => x + h m • w m
      | some none => (δ / (δ + cNeg m)) • xInt + (cNeg m / (δ + cNeg m)) • zNeg
      | some (some j) => zPos j
    have hden_pos : 0 < δ + cNeg m := add_pos_of_pos_of_nonneg hδ (hcNeg_nonneg m)
    have hpt_X : ∀ idx : ι, pt idx ∈ X := fun
      | none => hmemX m
      | some none => hX hxInt_X hzNeg_X (div_nonneg hδ.le hden_pos.le)
          (div_nonneg (hcNeg_nonneg m) hden_pos.le) (by field_simp [hden_pos.ne'])
      | some (some j) => hzPos_X j
    have hwt_nonneg : ∀ idx : ι, 0 ≤ wt idx := fun
      | none => div_nonneg zero_le_one (hS_pos m).le
      | some none => div_nonneg (by have := hh_pos m; have := hcNeg_nonneg m; positivity)
          (hS_pos m).le
      | some (some j) => div_nonneg (mul_nonneg (hh_pos m).le (hcPos_nonneg m j)) (hS_pos m).le
    have hwt_sum : ∑ idx : ι, wt idx = 1 := by
      simp only [ι, Fintype.sum_option, wt]
      have hSm : S m ≠ 0 := (hS_pos m).ne'
      have hS_def : S m = 1 + h m * (δ + cNeg m + ∑ j, cPos m j) := rfl
      rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp [hSm]; linarith [hS_def]
    have hy_eq : ySeq m = ∑ idx : ι, wt idx • pt idx := by
      simp only [ι, Fintype.sum_option, wt, pt]
      have hmid : ((h m * δ + h m * cNeg m) / S m) •
          ((δ / (δ + cNeg m)) • xInt + (cNeg m / (δ + cNeg m)) • zNeg) =
          ((h m * δ) / S m) • xInt + ((h m * cNeg m) / S m) • zNeg := by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hden_pos.ne', (hS_pos m).ne']
      rw [hmid]; dsimp only [ySeq]; abel
    rw [hy_eq]; exact hX.sum_mem (fun idx _ ↦ hwt_nonneg idx) hwt_sum fun idx _ ↦ hpt_X idx
  have hy_off : ∀ m, ∀ j ∉ supportFinset x, ySeq m j = 0 := fun m j hj ↦ by
    let k : ↥(supportFinset x)ᶜ := ⟨j, Finset.mem_compl.mpr hj⟩
    have hpos_sum : ∑ idx : ↥(supportFinset x)ᶜ,
        ((h m * cPos m idx) / S m) * zPos idx k = ((h m * cPos m k) / S m) * αPos k := by
      rw [Finset.sum_eq_single k]
      · simp [hzPos_off k k]
      · intro idx _ hne; simp [hzPos_off idx k, Ne.symm hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    change ySeq m k = 0
    simp only [ySeq, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul]
    rw [hzero j hj, hxInt_zero j hj, hzNeg_off k, hpos_sum]
    dsimp only [cPos, cNeg]
    field_simp [(hS_pos m).ne', (hαPos k).ne', hαNeg.ne']; ring
  have hy_box : ∀ᶠ m in atTop, ∀ i ∈ supportFinset x, a i ≤ ySeq m i ∧ ySeq m i ≤ b i := by
    rw [Finset.eventually_all]
    intro i hi
    filter_upwards [active_slope_box_eventually hδ hh_pos hh_lim hw_lim hbox hxInt_box
      hd_up hd_lo i hi] with m ⟨hlo, hhi⟩
    have hden : 0 < 1 + h m * δ := by have := hh_pos m; positivity
    have hSm_pos : 0 < S m := hS_pos m
    have hcore_lo : (1 + h m * δ) * a i ≤ x i + h m * w m i + h m * δ * xInt i := by
      have := (le_div_iff₀ hden).mp hlo; linarith
    have hcore_hi : x i + h m * w m i + h m * δ * xInt i ≤ (1 + h m * δ) * b i := by
      have := (div_le_iff₀ hden).mp hhi; linarith
    have hneg_lo : (h m * cNeg m) * a i ≤ (h m * cNeg m) * zNeg i :=
      mul_le_mul_of_nonneg_left (hzNeg_box i hi).1 (mul_nonneg (hh_pos m).le (hcNeg_nonneg m))
    have hneg_hi : (h m * cNeg m) * zNeg i ≤ (h m * cNeg m) * b i :=
      mul_le_mul_of_nonneg_left (hzNeg_box i hi).2 (mul_nonneg (hh_pos m).le (hcNeg_nonneg m))
    have hpos_lo : (h m * ∑ j, cPos m j) * a i ≤ ∑ j, (h m * cPos m j) * zPos j i := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hzPos_box j i hi).1
        (mul_nonneg (hh_pos m).le (hcPos_nonneg m j))
    have hpos_hi : ∑ j, (h m * cPos m j) * zPos j i ≤ (h m * ∑ j, cPos m j) * b i := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hzPos_box j i hi).2
        (mul_nonneg (hh_pos m).le (hcPos_nonneg m j))
    have hS_split : S m = (1 + h m * δ) + h m * cNeg m + h m * ∑ j, cPos m j := by
      dsimp only [S]; ring
    have hy_i : ySeq m i = ((x i + h m * w m i + h m * δ * xInt i) +
        (h m * cNeg m) * zNeg i + ∑ j, (h m * cPos m j) * zPos j i) / S m := by
      simp only [ySeq, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        smul_eq_mul]
      field_simp [hSm_pos.ne']; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hSm_pos.ne']
    rw [hy_i, le_div_iff₀ hSm_pos, div_le_iff₀ hSm_pos]
    exact ⟨by linear_combination hcore_lo + hneg_lo + hpos_lo - a i * hS_split,
      by linear_combination hcore_hi + hneg_hi + hpos_hi + b i * hS_split⟩
  refine VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr
    ⟨τ, uSeq, hτ_pos, hτ_lim, hu_lim, ?_⟩
  filter_upwards [hy_box] with m hm_box
  have hstep_eq : x + τ m • uSeq m = ySeq m := by
    simp only [uSeq, smul_smul, mul_inv_cancel₀ (hτ_pos m).ne', one_smul, add_sub_cancel]
  rw [hstep_eq]; exact ⟨hy_X m, hm_box, hy_off m⟩

/-- Under convexity of `X`, feasibility `x ∈ fixedSupportFeasibleSet X a b (supportFinset x)`, and
`SatisfiesRobinsonCQ X a b x`, the positive tangent cone to
`fixedSupportFeasibleSet X a b (supportFinset x)` at `x` equals the linearized cone intersection
`posTangentConeAt X x ∩ fixedSupportLinearizedCone a b x`. -/
theorem posTangentConeAt_fixedSupportFeasibleSet_eq
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hX : Convex ℝ X) (hx : x ∈ fixedSupportFeasibleSet X a b (supportFinset x))
    (hrob : SatisfiesRobinsonCQ X a b x) :
    posTangentConeAt (fixedSupportFeasibleSet X a b (supportFinset x)) x =
      posTangentConeAt X x ∩ fixedSupportLinearizedCone a b x := by
  refine Subset.antisymm (posTangentConeAt_fixedSupportFeasibleSet_subset X a b x) ?_
  rintro d ⟨hdX, hdLin⟩
  obtain ⟨xInt, hxInt_X, hxInt_box, hxInt_zero⟩ :=
    exists_strict_interior_point_of_satisfiesRobinsonCQ hX hx hrob
  have hlim_d : Tendsto (fun k : ℕ ↦ d + ((1 : ℝ) / ((k : ℝ) + 1)) • (xInt - x)) atTop (𝓝 d) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (xInt - x)
    simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := d)).add h0
  exact (VariationalAnalysis.isClosed_posTangentConeAt _ x).mem_of_tendsto hlim_d
    (Eventually.of_forall fun k ↦ pert_mem_posTangentConeAt_fixedSupportFeasibleSet
      hX hx hrob hdX hdLin hxInt_X hxInt_box hxInt_zero (by positivity))

end LinearizedTangentCone

/-! ### 3. Necessary Stationary Conditions and Fixed-Support Convex Sufficiency -/

section StationarityAndSufficiency

variable {n : ℕ}

private def stationaryDualCone (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ u ∈ VariationalAnalysis.innerFrechetNormalCone X x,
    ∃ ν η κ : EuclideanSpace ℝ (Fin n),
      (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧
      (∀ i ∉ activeUpperFinset b x, ν i = 0) ∧
      (∀ i ∉ activeLowerFinset a x, η i = 0) ∧
      (∀ j ∈ supportFinset x, κ j = 0) ∧
      w = u + ν - η + κ}

private lemma convex_stationaryDualCone (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Convex ℝ (stationaryDualCone X a b x) := by
  rintro _ ⟨u₁, hu₁, ν₁, η₁, κ₁, hν₁, hη₁, hν₁_act, hη₁_act, hκ₁, rfl⟩
    _ ⟨u₂, hu₂, ν₂, η₂, κ₂, hν₂, hη₂, hν₂_act, hη₂_act, hκ₂, rfl⟩ α β hα hβ _
  refine ⟨α • u₁ + β • u₂,
    VariationalAnalysis.add_mem_innerFrechetNormalCone
      (VariationalAnalysis.smul_mem_innerFrechetNormalCone hα hu₁)
      (VariationalAnalysis.smul_mem_innerFrechetNormalCone hβ hu₂),
    α • ν₁ + β • ν₂, α • η₁ + β • η₂, α • κ₁ + β • κ₂,
    fun i ↦ add_nonneg (mul_nonneg hα (hν₁ i)) (mul_nonneg hβ (hν₂ i)),
    fun i ↦ add_nonneg (mul_nonneg hα (hη₁ i)) (mul_nonneg hβ (hη₂ i)),
    fun i hi ↦ by simp [PiLp.add_apply, PiLp.smul_apply, hν₁_act i hi, hν₂_act i hi],
    fun i hi ↦ by simp [PiLp.add_apply, PiLp.smul_apply, hη₁_act i hi, hη₂_act i hi],
    fun j hj ↦ by simp [PiLp.add_apply, PiLp.smul_apply, hκ₁ j hj, hκ₂ j hj], ?_⟩
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma smul_mem_stationaryDualCone {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c)
    (hw : w ∈ stationaryDualCone X a b x) : c • w ∈ stationaryDualCone X a b x := by
  rcases hw with ⟨u, hu, ν, η, κ, hν, hη, hν_act, hη_act, hκ, rfl⟩
  refine ⟨c • u, VariationalAnalysis.smul_mem_innerFrechetNormalCone hc hu,
    c • ν, c • η, c • κ,
    fun i ↦ mul_nonneg hc (hν i), fun i ↦ mul_nonneg hc (hη i),
    fun i hi ↦ by simp [PiLp.smul_apply, hν_act i hi],
    fun i hi ↦ by simp [PiLp.smul_apply, hη_act i hi],
    fun j hj ↦ by simp [PiLp.smul_apply, hκ j hj], ?_⟩
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma isClosed_stationaryDualCone {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hrob : SatisfiesRobinsonCQ X a b x) :
    IsClosed (stationaryDualCone X a b x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro wSeq wLim hw_mem hw_lim
  choose u hu ν η κ hν hη hν_act hη_act hκ hw_eq using hw_mem
  let μSeq : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun k ↦ (ν k, η k, κ k)
  let rSeq : ℕ → ℝ := fun k ↦ ‖μSeq k‖
  have hν_comp : ∀ k i, ν k i * (x i - b i) = 0 := fun k i ↦ by
    by_cases hi : i ∈ activeUpperFinset b x
    · rw [(mem_activeUpperFinset_iff.mp hi).2, sub_self, mul_zero]
    · rw [hν_act k i hi, zero_mul]
  have hη_comp : ∀ k i, η k i * (-a i + x i) = 0 := fun k i ↦ by
    by_cases hi : i ∈ activeLowerFinset a x
    · rw [(mem_activeLowerFinset_iff.mp hi).2]; ring
    · rw [hη_act k i hi, zero_mul]
  have hν_supp : ∀ k, ∀ i ∉ supportFinset x, ν k i = 0 := fun k i hi ↦
    hν_act k i fun hact ↦ hi (mem_supportFinset_iff.mpr (mem_activeUpperFinset_iff.mp hact).1)
  have hη_supp : ∀ k, ∀ i ∉ supportFinset x, η k i = 0 := fun k i hi ↦
    hη_act k i fun hact ↦ hi (mem_supportFinset_iff.mpr (mem_activeLowerFinset_iff.mp hact).1)
  by_cases hbdd : BddAbove (Set.range rSeq)
  · rcases hbdd with ⟨R, hR⟩
    have hμ_ball : ∀ k, μSeq k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (max R 0) := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR (mem_range_self k)).trans (le_max_left R 0)
    obtain ⟨⟨νLim, ηLim, κLim⟩, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall _ (max R 0)).tendsto_subseq hμ_ball
    rw [Prod.tendsto_iff, Prod.tendsto_iff] at hφ_lim
    rcases hφ_lim with ⟨hν_lim, hη_lim, hκ_lim⟩
    have hu_eq : ∀ k, u (φ k) = wSeq (φ k) - ν (φ k) + η (φ k) - κ (φ k) := fun k ↦ by
      rw [hw_eq (φ k)]; abel
    have hu_lim : Tendsto (u ∘ φ) atTop (𝓝 (wLim - νLim + ηLim - κLim)) := by
      have hlim := (((hw_lim.comp hφ_mono.tendsto_atTop).sub hν_lim).add hη_lim).sub hκ_lim
      exact hlim.congr fun k ↦ (hu_eq k).symm
    have huLim_mem : wLim - νLim + ηLim - κLim ∈ VariationalAnalysis.innerFrechetNormalCone X x :=
      (VariationalAnalysis.isClosed_innerFrechetNormalCone X x).mem_of_tendsto hu_lim
        (Eventually.of_forall fun k ↦ hu (φ k))
    have hcoord_lim : ∀ (z : ℕ → EuclideanSpace ℝ (Fin n)) (zLim : EuclideanSpace ℝ (Fin n)),
        Tendsto z atTop (𝓝 zLim) → ∀ i, Tendsto (fun k ↦ z k i) atTop (𝓝 (zLim i)) :=
      fun z zLim hz i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto zLim).comp hz
    refine ⟨wLim - νLim + ηLim - κLim, huLim_mem, νLim, ηLim, κLim,
      fun i ↦ isClosed_Ici.mem_of_tendsto (hcoord_lim _ _ hν_lim i)
        (Eventually.of_forall fun k ↦ hν (φ k) i),
      fun i ↦ isClosed_Ici.mem_of_tendsto (hcoord_lim _ _ hη_lim i)
        (Eventually.of_forall fun k ↦ hη (φ k) i),
      fun i hi ↦ tendsto_nhds_unique (hcoord_lim _ _ hν_lim i)
        (tendsto_const_nhds.congr fun k ↦ (hν_act (φ k) i hi).symm),
      fun i hi ↦ tendsto_nhds_unique (hcoord_lim _ _ hη_lim i)
        (tendsto_const_nhds.congr fun k ↦ (hη_act (φ k) i hi).symm),
      fun j hj ↦ tendsto_nhds_unique (hcoord_lim _ _ hκ_lim j)
        (tendsto_const_nhds.congr fun k ↦ (hκ (φ k) j hj).symm), by abel⟩
  · exfalso
    have hstep : ∀ m : ℕ, ∃ k ≥ m, (m : ℝ) + 1 ≤ rSeq k := fun m ↦ by
      let M_fin : ℝ := ∑ j ∈ Finset.range m, rSeq j
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.mp hbdd (max ((m : ℝ) + 1) M_fin)
      refine ⟨k, ?_, (le_max_left _ _).trans hk.le⟩
      by_contra hlt
      push Not at hlt
      have hk_le : rSeq k ≤ M_fin :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (μSeq j)) (Finset.mem_range.mpr hlt)
      linarith [le_max_right ((m : ℝ) + 1) M_fin]
    let ψ : ℕ → ℕ := fun m ↦ Nat.recOn m (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      (hstep (ψ m + 1)).choose_spec.1
    have hr_ge : ∀ m : ℕ, (m : ℝ) + 1 ≤ rSeq (ψ m) := fun m ↦ by
      cases m with
      | zero => simpa [ψ] using (hstep 0).choose_spec.2
      | succ m' =>
        have h1 : ((m' : ℝ) + 1) + 1 ≤ ((ψ m' + 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (Nat.succ_le_succ (hψ_mono.id_le m')) 1
        simpa [ψ, Nat.cast_add, Nat.cast_one, add_assoc] using
          h1.trans (hstep (ψ m' + 1)).choose_spec.2
    have hr_pos : ∀ m : ℕ, 0 < rSeq (ψ m) := fun m ↦ lt_of_lt_of_le (by positivity) (hr_ge m)
    have hr_inv_lim : Tendsto (fun m : ℕ ↦ (rSeq (ψ m))⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ inv_nonneg.mpr (hr_pos m).le)
        (fun m ↦ by
          have hm1 : 0 < (m : ℝ) + 1 := by positivity
          rw [← one_div]; exact one_div_le_one_div_of_le hm1 (hr_ge m))
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let qSeq : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun m ↦ (rSeq (ψ m))⁻¹ • μSeq (ψ m)
    have hq_sphere : ∀ m, qSeq m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 1 := fun m ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos m).le)]
      exact inv_mul_cancel₀ (hr_pos m).ne'
    obtain ⟨⟨νBar, ηBar, κBar⟩, hBar_sphere, χ, hχ_mono, hχ_lim⟩ :=
      (isCompact_sphere _ 1).tendsto_subseq hq_sphere
    have hBar_norm : ‖(νBar, ηBar, κBar)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hBar_sphere
    rw [Prod.tendsto_iff, Prod.tendsto_iff] at hχ_lim
    rcases hχ_lim with ⟨hνBar_lim, hηBar_lim, hκBar_lim⟩
    let idx : ℕ → ℕ := fun m ↦ ψ (χ m)
    have hscale_w : Tendsto (fun m ↦ (rSeq (idx m))⁻¹ • wSeq (idx m)) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
      simpa [idx, Function.comp_def] using (hr_inv_lim.comp hχ_mono.tendsto_atTop).smul
        (hw_lim.comp (hψ_mono.comp hχ_mono).tendsto_atTop)
    have hu_scaled_lim : Tendsto (fun m ↦ (rSeq (idx m))⁻¹ • u (idx m)) atTop
        (𝓝 (-νBar + ηBar - κBar)) := by
      have hlim := ((hscale_w.sub hνBar_lim).add hηBar_lim).sub hκBar_lim
      rw [zero_sub] at hlim
      exact hlim.congr fun m ↦ by
        simp only [qSeq, μSeq, idx, Function.comp_apply, Prod.smul_mk]
        rw [hw_eq (ψ (χ m)), smul_add, smul_sub, smul_add]; abel
    have hnorm_Bar : -νBar + ηBar - κBar ∈ VariationalAnalysis.innerFrechetNormalCone X x :=
      (VariationalAnalysis.isClosed_innerFrechetNormalCone X x).mem_of_tendsto hu_scaled_lim
        (Eventually.of_forall fun m ↦ VariationalAnalysis.smul_mem_innerFrechetNormalCone
          (inv_nonneg.mpr (hr_pos (χ m)).le) (hu (idx m)))
    have hcoord_lim : ∀ (z : ℕ → EuclideanSpace ℝ (Fin n)) (zLim : EuclideanSpace ℝ (Fin n)),
        Tendsto z atTop (𝓝 zLim) → ∀ i, Tendsto (fun m ↦ z m i) atTop (𝓝 (zLim i)) :=
      fun z zLim hz i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto zLim).comp hz
    have hνBar_nonneg : ∀ i, 0 ≤ νBar i := fun i ↦
      isClosed_Ici.mem_of_tendsto (hcoord_lim _ _ hνBar_lim i) (Eventually.of_forall fun m ↦
        mul_nonneg (inv_nonneg.mpr (hr_pos (χ m)).le) (hν (idx m) i))
    have hηBar_nonneg : ∀ i, 0 ≤ ηBar i := fun i ↦
      isClosed_Ici.mem_of_tendsto (hcoord_lim _ _ hηBar_lim i) (Eventually.of_forall fun m ↦
        mul_nonneg (inv_nonneg.mpr (hr_pos (χ m)).le) (hη (idx m) i))
    have hνBar_comp : ∀ i, νBar i * (x i - b i) = 0 := fun i ↦
      tendsto_nhds_unique ((hcoord_lim _ _ hνBar_lim i).mul_const (x i - b i))
        (tendsto_const_nhds.congr fun m ↦ by
          change 0 = ((rSeq (idx m))⁻¹ * ν (idx m) i) * (x i - b i)
          rw [mul_assoc, hν_comp (idx m) i, mul_zero])
    have hηBar_comp : ∀ i, ηBar i * (-a i + x i) = 0 := fun i ↦
      tendsto_nhds_unique ((hcoord_lim _ _ hηBar_lim i).mul_const (-a i + x i))
        (tendsto_const_nhds.congr fun m ↦ by
          change 0 = ((rSeq (idx m))⁻¹ * η (idx m) i) * (-a i + x i)
          rw [mul_assoc, hη_comp (idx m) i, mul_zero])
    have hνBar_supp : ∀ i ∉ supportFinset x, νBar i = 0 := fun i hi ↦
      tendsto_nhds_unique (hcoord_lim _ _ hνBar_lim i) (tendsto_const_nhds.congr fun m ↦ by
        change 0 = (rSeq (idx m))⁻¹ * ν (idx m) i
        rw [hν_supp (idx m) i hi, mul_zero])
    have hηBar_supp : ∀ i ∉ supportFinset x, ηBar i = 0 := fun i hi ↦
      tendsto_nhds_unique (hcoord_lim _ _ hηBar_lim i) (tendsto_const_nhds.congr fun m ↦ by
        change 0 = (rSeq (idx m))⁻¹ * η (idx m) i
        rw [hη_supp (idx m) i hi, mul_zero])
    have hκBar_supp : ∀ j ∈ supportFinset x, κBar j = 0 := fun j hj ↦
      tendsto_nhds_unique (hcoord_lim _ _ hκBar_lim j) (tendsto_const_nhds.congr fun m ↦ by
        change 0 = (rSeq (idx m))⁻¹ * κ (idx m) j
        rw [hκ (idx m) j hj, mul_zero])
    rcases eq_zero_of_satisfiesRobinsonCQ hrob hnorm_Bar hνBar_nonneg hηBar_nonneg
      hνBar_comp hηBar_comp hνBar_supp hηBar_supp hκBar_supp with ⟨rfl, rfl, rfl⟩
    have : ‖((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n)),
        (0 : EuclideanSpace ℝ (Fin n)))‖ = 0 := norm_zero
    linarith [hBar_norm]

private lemma mem_stationaryDualCone_of_polar
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hX : Convex ℝ X) (hxX : x ∈ X) (hrob : SatisfiesRobinsonCQ X a b x)
    (hpolar : ∀ d ∈ posTangentConeAt X x ∩ fixedSupportLinearizedCone a b x, ⟪g, d⟫_ℝ ≤ 0) :
    g ∈ stationaryDualCone X a b x := by
  by_contra hnot
  obtain ⟨L, c, hLc, hc_lt⟩ := geometric_hahn_banach_point_closed
    (convex_stationaryDualCone X a b x) (isClosed_stationaryDualCone hrob) hnot
  let d : EuclideanSpace ℝ (Fin n) := -(InnerProductSpace.toDual ℝ _).symm L
  have hLd : ∀ z : EuclideanSpace ℝ (Fin n), L z = -⟪d, z⟫_ℝ := fun z ↦ by
    simp [d, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ stationaryDualCone X a b x :=
    ⟨0, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hxX,
      0, 0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, by simp⟩
  have hc_neg : c < 0 := by simpa using hc_lt 0 hzero_mem
  have hcone_nonpos : ∀ w ∈ stationaryDualCone X a b x, ⟪d, w⟫_ℝ ≤ 0 := by
    intro w hw; by_contra hpos; push Not at hpos
    let t : ℝ := (-c + 1) / ⟪d, w⟫_ℝ
    have ht_pos : 0 < t := div_pos (by linarith) hpos
    have htw := hc_lt (t • w) (smul_mem_stationaryDualCone ht_pos.le hw)
    rw [hLd, inner_smul_right, div_mul_cancel₀ _ hpos.ne'] at htw; linarith
  have hd_tan : d ∈ posTangentConeAt X x := by
    by_contra hd_not
    have hconv_tan : Convex ℝ (posTangentConeAt X x) := by
      rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hX hxX]
      refine Convex.closure ?_
      rintro _ ⟨γ₁, hγ₁, y₁, hy₁, rfl⟩ _ ⟨γ₂, hγ₂, y₂, hy₂, rfl⟩ α β hα hβ _
      let γ : ℝ := α * γ₁ + β * γ₂
      by_cases hγ0 : γ = 0
      · have h1 : α * γ₁ = 0 := by nlinarith
        have h2 : β * γ₂ = 0 := by nlinarith
        exact ⟨0, le_rfl, x, hxX, by
          rw [smul_smul, smul_smul, h1, h2, zero_smul, zero_smul, add_zero, zero_smul]⟩
      · have hγ_pos : 0 < γ := lt_of_le_of_ne (by positivity) (Ne.symm hγ0)
        refine ⟨γ, hγ_pos.le, ((α * γ₁) / γ) • y₁ + ((β * γ₂) / γ) • y₂,
          hX hy₁ hy₂ (by positivity) (by positivity)
            (by rw [← add_div]; exact div_self hγ_pos.ne'), ?_⟩
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hγ_def : γ = α * γ₁ + β * γ₂ := rfl
        field_simp [hγ_pos.ne']; linear_combination -(x i * γ) * hγ_def
    obtain ⟨M_sep, c_sep, hMc, hc_tan⟩ := geometric_hahn_banach_point_closed
      hconv_tan (VariationalAnalysis.isClosed_posTangentConeAt X x) hd_not
    let u_sep : EuclideanSpace ℝ (Fin n) := -(InnerProductSpace.toDual ℝ _).symm M_sep
    have hMu : ∀ z : EuclideanSpace ℝ (Fin n), M_sep z = -⟪u_sep, z⟫_ℝ := fun z ↦ by
      simp [u_sep, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have hc_sep_neg : c_sep < 0 := by
      simpa using hc_tan 0 (VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hxX)
    have hu_polar : ∀ y ∈ X, ⟪u_sep, y - x⟫_ℝ ≤ 0 := by
      intro y hy; have hy_tan := VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hX hxX hy
      by_contra hpos; push Not at hpos
      let t : ℝ := (-c_sep + 1) / ⟪u_sep, y - x⟫_ℝ
      have ht_pos : 0 < t := div_pos (by linarith) hpos
      have hty := hc_tan (t • (y - x))
        (VariationalAnalysis.smul_mem_posTangentConeAt hy_tan ht_pos.le)
      rw [hMu, inner_smul_right, div_mul_cancel₀ _ hpos.ne'] at hty; linarith
    have hu_norm : u_sep ∈ VariationalAnalysis.innerFrechetNormalCone X x := by
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hX hxX]
      exact hu_polar
    have hd_u := hcone_nonpos u_sep
      ⟨u_sep, hu_norm, 0, 0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
        fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp⟩
    rw [hMu] at hMc; rw [real_inner_comm] at hd_u; linarith
  have hd_lin : d ∈ fixedSupportLinearizedCone a b x := by
    classical
    rw [mem_fixedSupportLinearizedCone_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have he_nonneg : ∀ k, 0 ≤ e_i k := fun k ↦ by
        simp only [e_i, EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> norm_num
      have he_mem : e_i ∈ stationaryDualCone X a b x :=
        ⟨0, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hxX,
          e_i, 0, 0, he_nonneg, fun _ ↦ le_rfl,
          fun k hk ↦ by simp [e_i, EuclideanSpace.single, show k ≠ i from fun h ↦ hk (h ▸ hi)],
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp⟩
      simpa [e_i, EuclideanSpace.inner_single_right] using hcone_nonpos e_i he_mem
    · let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have he_nonneg : ∀ k, 0 ≤ e_i k := fun k ↦ by
        simp only [e_i, EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> norm_num
      have he_mem : -e_i ∈ stationaryDualCone X a b x :=
        ⟨0, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hxX,
          0, e_i, 0, fun _ ↦ le_rfl, he_nonneg, fun _ _ ↦ rfl,
          fun k hk ↦ by simp [e_i, EuclideanSpace.single, show k ≠ i from fun h ↦ hk (h ▸ hi)],
          fun _ _ ↦ rfl, by abel⟩
      have hdi : -d i ≤ 0 := by
        simpa [e_i, inner_neg_right, EuclideanSpace.inner_single_right] using
          hcone_nonpos (-e_i) he_mem
      linarith
    · let e_j : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      have he_pos : e_j ∈ stationaryDualCone X a b x :=
        ⟨0, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hxX,
          0, 0, e_j, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun k hk ↦ by simp [e_j, EuclideanSpace.single, show k ≠ j from fun h ↦ hj (h ▸ hk)],
          by simp⟩
      have he_neg : -e_j ∈ stationaryDualCone X a b x :=
        ⟨0, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hxX,
          0, 0, -e_j, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun k hk ↦ by simp [e_j, EuclideanSpace.single, show k ≠ j from fun h ↦ hj (h ▸ hk)],
          by abel⟩
      have hle₁ : d j ≤ 0 := by
        simpa [e_j, EuclideanSpace.inner_single_right] using hcone_nonpos e_j he_pos
      have hle₂ : -d j ≤ 0 := by
        simpa [e_j, inner_neg_right, EuclideanSpace.inner_single_right] using
          hcone_nonpos (-e_j) he_neg
      linarith
  have hpair_g : ⟪g, d⟫_ℝ ≤ 0 := hpolar d ⟨hd_tan, hd_lin⟩
  rw [hLd] at hLc; rw [real_inner_comm] at hpair_g; linarith

/-- Support-restricted first-order stationary multiplier theorem on
`fixedSupportFeasibleSet X a b (supportFinset x)`: if `X` is convex, `x` is a local minimizer of a
differentiable function `f` on `fixedSupportFeasibleSet X a b (supportFinset x)`, and
`SatisfiesRobinsonCQ X a b x` holds, then there exist multipliers `(ν, η, κ)` satisfying the
support-restricted KKT system together with `IsStationaryMultiplier f X a b x ν η κ`. -/
theorem exists_supportRestricted_isStationaryMultiplier
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hx : x ∈ fixedSupportFeasibleSet X a b (supportFinset x))
    (hmin : IsLocalMinOn f (fixedSupportFeasibleSet X a b (supportFinset x)) x)
    (hf : DifferentiableAt ℝ f x) (hrob : SatisfiesRobinsonCQ X a b x) :
    ∃ ν η κ : EuclideanSpace ℝ (Fin n),
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        (∇ f x + ν - η + κ) +ᵥ VariationalAnalysis.innerFrechetNormalCone X x ∧
      (∀ i ∈ supportFinset x, 0 ≤ ν i) ∧ (∀ i ∈ supportFinset x, 0 ≤ η i) ∧
      (∀ i ∈ supportFinset x, ν i * (x i - b i) = 0) ∧
      (∀ i ∈ supportFinset x, η i * (-a i + x i) = 0) ∧
      (∀ i ∉ supportFinset x, ν i = 0) ∧ (∀ i ∉ supportFinset x, η i = 0) ∧
      (∀ j ∈ supportFinset x, κ j = 0) ∧
      IsStationaryMultiplier f X a b x ν η κ := by
  have hfermat : -(fderiv ℝ f x) ∈
      VariationalAnalysis.frechetNormalCone
        (fixedSupportFeasibleSet X a b (supportFinset x)) x :=
    VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin hf.hasFDerivAt
  have hmem_cone : -∇ f x ∈ stationaryDualCone X a b x :=
    mem_stationaryDualCone_of_polar hX hx.1 hrob fun d hd ↦ by
      rw [← posTangentConeAt_fixedSupportFeasibleSet_eq hX hx hrob] at hd
      simpa [inner_neg_left, inner_gradient_left] using
        VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hfermat hd
  rcases hmem_cone with ⟨u, hu, ν, η, κ, hν, hη, hν_act, hη_act, hκ, hw_eq⟩
  have hnorm_vadd : (0 : EuclideanSpace ℝ (Fin n)) ∈
      (∇ f x + ν - η + κ) +ᵥ VariationalAnalysis.innerFrechetNormalCone X x := by
    rw [zero_mem_vadd_innerFrechetNormalCone_iff]
    have heq_u : -(∇ f x + ν - η + κ) = u := by
      ext i; have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hw_eq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hi ⊢; linarith
    rwa [heq_u]
  have hν_comp : ∀ i ∈ supportFinset x, ν i * (x i - b i) = 0 := fun i _ ↦ by
    by_cases hact : i ∈ activeUpperFinset b x
    · rw [(mem_activeUpperFinset_iff.mp hact).2, sub_self, mul_zero]
    · rw [hν_act i hact, zero_mul]
  have hη_comp : ∀ i ∈ supportFinset x, η i * (-a i + x i) = 0 := fun i _ ↦ by
    by_cases hact : i ∈ activeLowerFinset a x
    · rw [(mem_activeLowerFinset_iff.mp hact).2]; ring
    · rw [hη_act i hact, zero_mul]
  have hν_zero : ∀ i ∉ supportFinset x, ν i = 0 := fun i hi ↦
    hν_act i fun hact ↦ hi (mem_supportFinset_iff.mpr (mem_activeUpperFinset_iff.mp hact).1)
  have hη_zero : ∀ i ∉ supportFinset x, η i = 0 := fun i hi ↦
    hη_act i fun hact ↦ hi (mem_supportFinset_iff.mpr (mem_activeLowerFinset_iff.mp hact).1)
  exact ⟨ν, η, κ, hnorm_vadd, fun i _ ↦ hν i, fun i _ ↦ hη i,
    hν_comp, hη_comp, hν_zero, hη_zero, hκ,
    isStationaryMultiplier_of_supportFinset hnorm_vadd (fun i _ ↦ hν i) (fun i _ ↦ hη i)
      hν_comp hη_comp hν_zero hη_zero hκ⟩

/-- First-order necessary optimality conditions under the Robinson constraint qualification: if `X`
is convex, `x ∈ probFeasibleSet X a b K` is a local minimizer of `f` on `probFeasibleSet X a b K`,
`f` is differentiable at `x`, and `SatisfiesRobinsonCQ X a b x` holds, then `x` satisfies
`SatisfiesStationaryCond f X a b x`. -/
theorem satisfiesStationaryCond_of_isLocalMinOn
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hx : x ∈ probFeasibleSet X a b K)
    (hmin : IsLocalMinOn f (probFeasibleSet X a b K) x)
    (hf : DifferentiableAt ℝ f x) (hrob : SatisfiesRobinsonCQ X a b x) :
    SatisfiesStationaryCond f X a b x := by
  obtain ⟨ν, η, κ, -, -, -, -, -, -, -, -, hmult⟩ :=
    exists_supportRestricted_isStationaryMultiplier hX
      (mem_fixedSupportFeasibleSet_supportFinset hx)
      (isLocalMinOn_fixedSupportFeasibleSet_of_probFeasibleSet hx hmin) hf hrob
  exact satisfiesStationaryCond_iff.mpr ⟨ν, η, κ, hmult⟩

/-- Continuously differentiable specialization of `satisfiesStationaryCond_of_isLocalMinOn` for
`ContDiff ℝ 1 f`. -/
theorem satisfiesStationaryCond_of_isLocalMinOn_contDiff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hx : x ∈ probFeasibleSet X a b K)
    (hmin : IsLocalMinOn f (probFeasibleSet X a b K) x)
    (hf : ContDiff ℝ 1 f) (hrob : SatisfiesRobinsonCQ X a b x) :
    SatisfiesStationaryCond f X a b x :=
  satisfiesStationaryCond_of_isLocalMinOn hX hx hmin
    (hf.differentiable one_ne_zero x) hrob

/-- Converse convex sufficiency on fixed support: if `X` is convex, `f` is convex on
`fixedSupportFeasibleSet X a b (supportFinset x)` and differentiable at a feasible point
`x ∈ fixedSupportFeasibleSet X a b (supportFinset x)`, and `SatisfiesStationaryCond f X a b x`
holds, then `x` is a global minimizer of `f` over
`fixedSupportFeasibleSet X a b (supportFinset x)`. -/
theorem isMinOn_fixedSupportFeasibleSet_of_satisfiesStationaryCond
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hf_conv : ConvexOn ℝ (fixedSupportFeasibleSet X a b (supportFinset x)) f)
    (hx : x ∈ fixedSupportFeasibleSet X a b (supportFinset x))
    (hf : DifferentiableAt ℝ f x) (hstat : SatisfiesStationaryCond f X a b x) :
    IsMinOn f (fixedSupportFeasibleSet X a b (supportFinset x)) x := by
  rcases satisfiesStationaryCond_iff.mp hstat with ⟨ν, η, κ, hmult⟩
  rcases isStationaryMultiplier_iff.mp hmult with
    ⟨hnorm, hν_pos, hη_pos, hν_comp, hη_comp, hκ_zero⟩
  rw [zero_mem_vadd_innerFrechetNormalCone_iff,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hX hx.1] at hnorm
  rcases mem_fixedSupportBox_iff.mp hx.2 with ⟨_, hx_zero⟩
  rw [isMinOn_iff]
  intro y hy
  rcases mem_fixedSupportFeasibleSet_iff.mp hy with ⟨hyX, hyBox⟩
  rcases mem_fixedSupportBox_iff.mp hyBox with ⟨hy_box, hy_zero⟩
  have hsubgrad : ⟪∇ f x, y - x⟫_ℝ ≤ f y - f x := by
    let g : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
    have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
      (hf_conv.comp_affineMap (AffineMap.lineMap x y)).subset
        (fun t ht ↦ hf_conv.1.lineMap_mem hx hy ht) (convex_Icc 0 1)
    have hg_deriv : HasDerivAt g (fderiv ℝ f x (y - x)) 0 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) (AffineMap.lineMap x y (0 : ℝ)) := by
        rw [AffineMap.lineMap_apply_zero]; exact hf.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
    have hslope := hg_conv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one hg_deriv
    rw [slope_def_field, sub_zero, div_one] at hslope
    simpa [g, inner_gradient_left] using hslope
  have hnorm_y : ⟪-(∇ f x + ν - η + κ), y - x⟫_ℝ ≤ 0 := hnorm y hyX
  have hν_y : ⟪ν, y - x⟫_ℝ ≤ 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
    change (y i - x i) * ν i ≤ 0
    by_cases hi : i ∈ supportFinset x
    · have hcomp : ν i * x i = ν i * b i := by linarith [hν_comp i]
      nlinarith [(hy_box i hi).2, hν_pos i]
    · rw [hx_zero i hi, hy_zero i hi, sub_self, zero_mul]
  have hη_y : 0 ≤ ⟪η, y - x⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
    change 0 ≤ (y i - x i) * η i
    by_cases hi : i ∈ supportFinset x
    · have hcomp : η i * x i = η i * a i := by linarith [hη_comp i]
      nlinarith [(hy_box i hi).1, hη_pos i]
    · rw [hx_zero i hi, hy_zero i hi, sub_self, zero_mul]
  have hκ_y : ⟪κ, y - x⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (y j - x j) * κ j = 0
    by_cases hj : j ∈ supportFinset x
    · rw [hκ_zero j hj, mul_zero]
    · rw [hx_zero j hj, hy_zero j hj, sub_self, zero_mul]
  have hexpand : ⟪-(∇ f x + ν - η + κ), y - x⟫_ℝ =
      -⟪∇ f x, y - x⟫_ℝ - ⟪ν, y - x⟫_ℝ + ⟪η, y - x⟫_ℝ - ⟪κ, y - x⟫_ℝ := by
    rw [inner_neg_left, inner_add_left, inner_sub_left, inner_add_left]; ring
  linarith

end StationarityAndSufficiency

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness in Dimension 3 -/

section IntendedDomainWitness

/-- Smooth convex quadratic objective
`(1 / 2) * ((x 0 - 1) ^ 2 + (x 1 - 4) ^ 2 + (x 2 - 1 / 2) ^ 2)` on `EuclideanSpace ℝ (Fin 3)`
for the non-degenerate intended-domain stationarity benchmark. -/
def stationarityBenchmarkObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 4) ^ 2 + (x 2 - 1 / 2) ^ 2)

lemma stationarityBenchmarkObj_def (x : EuclideanSpace ℝ (Fin 3)) :
    stationarityBenchmarkObj x =
      (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 4) ^ 2 + (x 2 - 1 / 2) ^ 2) := rfl

/-- Positive lower semicontinuous bound `a = (1, 1, 1)` on `Fin 3`. -/
def stationarityBenchmarkLower : Fin 3 → ℝ := fun _ ↦ 1

lemma stationarityBenchmarkLower_def :
    stationarityBenchmarkLower = fun _ : Fin 3 ↦ (1 : ℝ) := rfl

@[simp, grind =]
lemma stationarityBenchmarkLower_apply (i : Fin 3) :
    stationarityBenchmarkLower i = 1 := rfl

/-- Strictly larger upper semicontinuous bound `b = (3, 3, 3)` on `Fin 3`. -/
def stationarityBenchmarkUpper : Fin 3 → ℝ := fun _ ↦ 3

lemma stationarityBenchmarkUpper_def :
    stationarityBenchmarkUpper = fun _ : Fin 3 ↦ (3 : ℝ) := rfl

@[simp, grind =]
lemma stationarityBenchmarkUpper_apply (i : Fin 3) :
    stationarityBenchmarkUpper i = 3 := rfl

/-- Candidate global minimizer `x* = (1, 3, 0)` on `EuclideanSpace ℝ (Fin 3)` with active lower
bound at index `0`, active upper bound at index `1`, and zero entry at index `2`. -/
def stationarityBenchmarkPoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 3, 0]

lemma stationarityBenchmarkPoint_def :
    stationarityBenchmarkPoint = WithLp.toLp 2 ![1, 3, 0] := rfl

@[simp] lemma stationarityBenchmarkPoint_zero : stationarityBenchmarkPoint 0 = 1 := rfl
@[simp] lemma stationarityBenchmarkPoint_one : stationarityBenchmarkPoint 1 = 3 := rfl
@[simp] lemma stationarityBenchmarkPoint_two : stationarityBenchmarkPoint 2 = 0 := rfl

/-- Non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 3)` with cardinality bound
`K = 2` (`0 < 2 < 3`) and strictly positive separated bounds `0 < a i < b i`:
`stationarityBenchmarkPoint` is feasible with exact support size `2`, globally minimizes
`stationarityBenchmarkObj` over `probFeasibleSet Set.univ a b 2`, satisfies `SatisfiesRobinsonCQ`,
and satisfies `SatisfiesStationaryCond`. -/
theorem stationarityBenchmark_spec :
    (∀ i : Fin 3, 0 < stationarityBenchmarkLower i ∧
      stationarityBenchmarkLower i < stationarityBenchmarkUpper i) ∧
    stationarityBenchmarkPoint ∈
      probFeasibleSet Set.univ stationarityBenchmarkLower stationarityBenchmarkUpper 2 ∧
    (supportFinset stationarityBenchmarkPoint).card = 2 ∧
    IsMinOn stationarityBenchmarkObj
      (probFeasibleSet Set.univ stationarityBenchmarkLower stationarityBenchmarkUpper 2)
      stationarityBenchmarkPoint ∧
    SatisfiesRobinsonCQ Set.univ stationarityBenchmarkLower stationarityBenchmarkUpper
      stationarityBenchmarkPoint ∧
    SatisfiesStationaryCond stationarityBenchmarkObj Set.univ stationarityBenchmarkLower
      stationarityBenchmarkUpper stationarityBenchmarkPoint := by
  have hab : ∀ i : Fin 3, 0 < stationarityBenchmarkLower i ∧
      stationarityBenchmarkLower i < stationarityBenchmarkUpper i := fun _ ↦ by simp
  have hsupp : supportFinset stationarityBenchmarkPoint = ({0, 1} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp
  have hcard : (supportFinset stationarityBenchmarkPoint).card = 2 := by rw [hsupp]; decide
  have hfeas : stationarityBenchmarkPoint ∈
      probFeasibleSet Set.univ stationarityBenchmarkLower stationarityBenchmarkUpper 2 := by
    rw [mem_probFeasibleSet_iff, mem_semicontCardSet_iff, l0Norm_eq_card_supportFinset, hcard]
    refine ⟨trivial, le_rfl, fun i ↦ ?_⟩; fin_cases i <;> simp
  have hmin : IsMinOn stationarityBenchmarkObj
      (probFeasibleSet Set.univ stationarityBenchmarkLower stationarityBenchmarkUpper 2)
      stationarityBenchmarkPoint := by
    rw [isMinOn_iff]; intro x hx
    rcases mem_probFeasibleSet_iff.mp hx with ⟨-, hcard_x, hsemi⟩
    have hval_star : stationarityBenchmarkObj stationarityBenchmarkPoint = 5 / 8 := by
      rw [stationarityBenchmarkObj_def]; norm_num
    rw [hval_star, stationarityBenchmarkObj_def]
    have hx0_sq : 0 ≤ (x 0 - 1) ^ 2 := sq_nonneg _
    have hx1_sq : (x 1 - 4) ^ 2 ≥ 1 := by
      rcases mem_semicontInterval_iff.mp (hsemi 1) with hx1_0 | ⟨_, hx1_hi⟩
      · rw [hx1_0]; norm_num
      · simp only [stationarityBenchmarkUpper_apply] at hx1_hi; nlinarith
    have hx2_sq : 0 ≤ (x 2 - 1 / 2) ^ 2 := sq_nonneg _
    by_cases hall_nz : x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ≠ 0
    · exfalso
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ supportFinset x := fun i _ ↦ by
        fin_cases i <;> simp [hall_nz.1, hall_nz.2.1, hall_nz.2.2]
      have h3 : 3 ≤ EuclideanSpace.l0Norm x := by
        rw [l0Norm_eq_card_supportFinset]; simpa using Finset.card_le_card hsub
      omega
    · rw [not_and_or, not_and_or] at hall_nz; push Not at hall_nz
      rcases hall_nz with hx0 | hx1 | hx2
      · rw [hx0]; nlinarith
      · rw [hx1]; nlinarith
      · rw [hx2]; nlinarith
  have htan_univ : ∀ v : EuclideanSpace ℝ (Fin 3),
      v ∈ posTangentConeAt (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
        stationarityBenchmarkPoint := fun v ↦
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ v, fun _ ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun _ ↦ trivial⟩
  have hrob : SatisfiesRobinsonCQ Set.univ stationarityBenchmarkLower stationarityBenchmarkUpper
      stationarityBenchmarkPoint := by
    rw [satisfiesRobinsonCQ_iff_forall]
    intro u₁ u₂ u₃
    let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦
      if hi : i ∈ supportFinset stationarityBenchmarkPoint then
        if i = 0 then -u₂ ⟨i, hi⟩ else u₁ ⟨i, hi⟩
      else u₃ ⟨i, Finset.mem_compl.mpr hi⟩
    let s : ↥(supportFinset stationarityBenchmarkPoint) → ℝ := fun i ↦ d i - u₁ i
    let t : ↥(supportFinset stationarityBenchmarkPoint) → ℝ := fun i ↦ -d i - u₂ i
    refine ⟨d, htan_univ d, s, t, fun ⟨i, hi⟩ hact ↦ ?_,
      fun ⟨i, hi⟩ hact ↦ ?_, fun i ↦ by simp [s], fun i ↦ by simp [t], fun ⟨j, hj⟩ ↦ ?_⟩
    · have hi1 : i = 1 := by
        rcases mem_activeUpperFinset_iff.mp hact with ⟨_, hxb⟩; fin_cases i <;> simp at hxb ⊢
      subst hi1; have hne0 : (1 : Fin 3) ≠ 0 := by decide
      simp [s, d, hne0]
    · have hi0 : i = 0 := by
        rcases mem_activeLowerFinset_iff.mp hact with ⟨_, hxa⟩; fin_cases i <;> simp at hxa ⊢
      subst hi0; simp [t, d]
    · have hj_not : j ∉ supportFinset stationarityBenchmarkPoint := Finset.mem_compl.mp hj
      simp [d, hj_not]
  have hcd : ContDiff ℝ 1 stationarityBenchmarkObj := by
    rw [funext stationarityBenchmarkObj_def]
    have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    exact contDiff_const.mul
      (((((hc 0).sub contDiff_const).pow 2).add
        (((hc 1).sub contDiff_const).pow 2)).add
        (((hc 2).sub contDiff_const).pow 2))
  exact ⟨hab, hfeas, hcard, hmin, hrob,
    satisfiesStationaryCond_of_isLocalMinOn_contDiff convex_univ hfeas hmin.isLocalMinOn hcd hrob⟩

end IntendedDomainWitness

end Papers.arxiv_1506_04588
