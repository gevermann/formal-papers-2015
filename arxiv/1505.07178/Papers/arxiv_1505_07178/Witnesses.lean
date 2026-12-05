module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinghui Wang and Shuhe Hu, "A note on the
   strong consistency of M-estimates in linear models", arXiv:1505.07178 (v1),
   https://arxiv.org/abs/1505.07178. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_07178.Consistency

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Concrete Non-Vacuity & `L¹ \ ⋃_{q > 1} L^q` Separation Witnesses (`arXiv:1505.07178v1`)

Concrete intended-domain instantiations verifying that all hypotheses of Theorem 1 and Theorem A
are jointly satisfiable on `EuclideanSpace ℝ (Fin 2)` regression models and infinite-product
probability spaces (`Measure.infinitePi`), and formalizing the **Remark** (`main.tex:72`) via an
explicit heavy-tailed regression model where Theorem 1 applies while Theorem A's `δ = 1` moment
condition (`∃ q > 1, E |ψ(e₀)|^q < ∞`) fails.

## Main declarations

- `Papers.arxiv_1505_07178.cyclicBasisDesign`,
  `Papers.arxiv_1505_07178.designGram_cyclicBasisDesign_two_posDef`,
  `Papers.arxiv_1505_07178.hasLeverageDecay_cyclicBasisDesign`: non-degenerate `p = 2` cyclic
  orthonormal regression design `x_i = e_{i mod 2}` with `S₂ = I₂ > 0` and `d_n = O(n⁻¹)`.
- `Papers.arxiv_1505_07178.exists_mEstimate_of_coercive`: global measurable M-estimator selector
  existence for any continuous coercive convex loss `ρ`.
- `Papers.arxiv_1505_07178.rademacherHuber_strongConsistency_witness`: joint `p = 2` Huber
  M-estimation model on Rademacher i.i.d. errors simultaneously instantiating both
  `strongConsistency_mEstimate` (Theorem 1) and `strongConsistency_mEstimate_zhao` (Theorem A).
- `Papers.arxiv_1505_07178.heavyTail_lq2_strict_improvement_witness`: **Remark (`main.tex:72`)**
  strict-improvement witness — a concrete `p = 2` linear model with `L²` regression loss
  (`lqLoss 2`, `lqScore 2`) and heavy-tailed i.i.d. errors `P(|e_i| = 2^k) ∝ 2^{-k} (k+1)^{-3}`
  that satisfies every hypothesis of `strongConsistency_mEstimate` (so `βhat_n → β₀` a.s.), while
  `¬ ∃ q > 1, Integrable (fun ω ↦ |lqScore 2 (e 0 ω)| ^ q) P` refutes Theorem A's `δ = 1` moment
  condition.

## Source correspondence

- `main.tex` (`arXiv:1505.07178v1`), Remark (`line 72`), Huber and `L^q` examples (`lines 49–51`),
  Theorem A (`lines 55–63`), and Theorem 1 (`lines 66–70`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_1505_07178

section CyclicDesignTwoDim

/-- Cyclic standard-basis design in `EuclideanSpace ℝ (Fin 2)`: `x_{2m} = e₀`, `x_{2m+1} = e₁`. -/
noncomputable def cyclicBasisDesign (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single ⟨i % 2, Nat.mod_lt i two_pos⟩ 1

lemma cyclicBasisDesign_def (i : ℕ) :
    cyclicBasisDesign i = EuclideanSpace.single ⟨i % 2, Nat.mod_lt i two_pos⟩ 1 := by
  rfl

private lemma designGram_cyclicBasisDesign_two_eq_one :
    designGram cyclicBasisDesign 2 = 1 := by
  ext j k
  rw [designGram_def, Finset.sum_range_succ, Finset.sum_range_one]
  fin_cases j <;> fin_cases k <;>
    simp [cyclicBasisDesign_def, Matrix.vecMulVec_apply, EuclideanSpace.single]

/-- `S₂ = I₂` is positive definite for `cyclicBasisDesign`. -/
theorem designGram_cyclicBasisDesign_two_posDef :
    (designGram cyclicBasisDesign 2).PosDef := by
  rw [designGram_cyclicBasisDesign_two_eq_one]
  exact Matrix.PosDef.one

private lemma designGram_cyclicBasisDesign_apply_diag (n : ℕ) (j : Fin 2) :
    designGram cyclicBasisDesign n j j =
      ((Finset.range n).filter (fun i ↦ i % 2 = j.val)).card := by
  rw [designGram_def, Finset.card_filter]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, cyclicBasisDesign_def,
    EuclideanSpace.single]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases j <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

private lemma designGram_cyclicBasisDesign_apply_offDiag (n : ℕ) {j k : Fin 2} (hjk : j ≠ k) :
    designGram cyclicBasisDesign n j k = 0 := by
  rw [designGram_def]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, cyclicBasisDesign_def,
    EuclideanSpace.single]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  · rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  · exact absurd rfl hjk

private lemma card_filter_mod_two_ge {n : ℕ} (j : Fin 2) :
    n / 2 ≤ ((Finset.range n).filter (fun i ↦ i % 2 = j.val)).card := by
  let f : ℕ → ℕ := fun m ↦ 2 * m + j.val
  have hf_inj : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
  have hj_lt : j.val < 2 := j.isLt
  have hsub : (Finset.range (n / 2)).image f ⊆
      (Finset.range n).filter (fun i ↦ i % 2 = j.val) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    have hm_lt : m < n / 2 := Finset.mem_range.mp hm
    rw [Finset.mem_filter, Finset.mem_range]
    dsimp [f]
    exact ⟨by omega, by omega⟩
  calc n / 2 = (Finset.range (n / 2)).card := Finset.card_range (n / 2) |>.symm
    _ = ((Finset.range (n / 2)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((Finset.range n).filter (fun i ↦ i % 2 = j.val)).card := Finset.card_le_card hsub

/-- `cyclicBasisDesign` satisfies `d_n = O(n⁻¹)` (`HasLeverageDecay cyclicBasisDesign 1`), and
hence also `d_n = O(n^{-δ})` for every `δ ≤ 1`. -/
theorem hasLeverageDecay_cyclicBasisDesign {δ : ℝ} (hδ : δ ≤ 1) :
    HasLeverageDecay cyclicBasisDesign δ := by
  rw [hasLeverageDecay_def]
  refine ⟨4, by norm_num, 2, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  set c₀ : ℝ := (((Finset.range n).filter (fun i ↦ i % 2 = 0)).card : ℝ)
  set c₁ : ℝ := (((Finset.range n).filter (fun i ↦ i % 2 = 1)).card : ℝ)
  have h2_div : (n : ℝ) / 4 ≤ (n / 2 : ℕ) := by
    have hdiv : n ≤ 2 * (n / 2) + 1 := by omega
    have hge1 : 1 ≤ n / 2 := by omega
    have hdiv_r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    have hge1_r : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hge1
    linarith
  have hc₀_ge : (n : ℝ) / 4 ≤ c₀ := by
    have h1 := card_filter_mod_two_ge (n := n) 0
    change n / 2 ≤ ((Finset.range n).filter (fun i ↦ i % 2 = 0)).card at h1
    exact h2_div.trans (Nat.cast_le.mpr h1)
  have hc₁_ge : (n : ℝ) / 4 ≤ c₁ := by
    have h1 := card_filter_mod_two_ge (n := n) 1
    change n / 2 ≤ ((Finset.range n).filter (fun i ↦ i % 2 = 1)).card at h1
    exact h2_div.trans (Nat.cast_le.mpr h1)
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (by positivity) hc₀_ge
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁_ge
  have hdiag_eq : designGram cyclicBasisDesign n =
      Matrix.diagonal (fun j : Fin 2 ↦ if j.val = 0 then c₀ else c₁) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [designGram_cyclicBasisDesign_apply_diag, Matrix.diagonal_apply_eq]
      fin_cases j <;> rfl
    · rw [designGram_cyclicBasisDesign_apply_offDiag n hjk, Matrix.diagonal_apply_ne _ hjk]
  have hinv_eq : (designGram cyclicBasisDesign n)⁻¹ =
      Matrix.diagonal (fun j : Fin 2 ↦ (if j.val = 0 then c₀ else c₁)⁻¹) := by
    rw [hdiag_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      fin_cases j <;> simp [hc₀_pos.ne', hc₁_pos.ne']
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  have hquad_le : ∀ i < n,
      ⟪cyclicBasisDesign i, (designGram cyclicBasisDesign n)⁻¹.toEuclideanLin
        (cyclicBasisDesign i)⟫_ℝ ≤ 4 * (n : ℝ) ^ (-1 : ℝ) := by
    intro i _
    rw [hinv_eq]
    have h1_le_n : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have h4n : (c₀)⁻¹ ≤ 4 * (n : ℝ) ^ (-1 : ℝ) ∧ (c₁)⁻¹ ≤ 4 * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      refine ⟨?_, ?_⟩
      · rw [inv_le_iff_one_le_mul₀ hc₀_pos]
        calc (1 : ℝ) = (4 / (n : ℝ)) * ((n : ℝ) / 4) := by field_simp [h1_le_n.ne']
          _ ≤ (4 / (n : ℝ)) * c₀ := mul_le_mul_of_nonneg_left hc₀_ge (by positivity)
      · rw [inv_le_iff_one_le_mul₀ hc₁_pos]
        calc (1 : ℝ) = (4 / (n : ℝ)) * ((n : ℝ) / 4) := by field_simp [h1_le_n.ne']
          _ ≤ (4 / (n : ℝ)) * c₁ := mul_le_mul_of_nonneg_left hc₁_ge (by positivity)
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · have hval : ⟪cyclicBasisDesign i, (Matrix.diagonal (fun j : Fin 2 ↦
          (if j.val = 0 then c₀ else c₁)⁻¹)).toEuclideanLin (cyclicBasisDesign i)⟫_ℝ = c₀⁻¹ := by
        simp [cyclicBasisDesign_def, hmod, Matrix.toEuclideanLin, EuclideanSpace.single,
          PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]
      exact h4n.1
    · have hval : ⟪cyclicBasisDesign i, (Matrix.diagonal (fun j : Fin 2 ↦
          (if j.val = 0 then c₀ else c₁)⁻¹)).toEuclideanLin (cyclicBasisDesign i)⟫_ℝ = c₁⁻¹ := by
        simp [cyclicBasisDesign_def, hmod, Matrix.toEuclideanLin, EuclideanSpace.single,
          PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]
      exact h4n.2
  rw [leverageMax_eq_sup' hn_pos]
  have hsup : (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩
      (fun i ↦ ⟪cyclicBasisDesign i,
        (designGram cyclicBasisDesign n)⁻¹.toEuclideanLin (cyclicBasisDesign i)⟫_ℝ) ≤
      4 * (n : ℝ) ^ (-1 : ℝ) :=
    Finset.sup'_le _ _ fun i hi ↦ hquad_le i (Finset.mem_range.mp hi)
  have hpow_mono : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
  exact hsup.trans (mul_le_mul_of_nonneg_left hpow_mono (by norm_num))

end CyclicDesignTwoDim

section GlobalMinimizerExistence

/-- For any convex nonnegative coercive loss `ρ` (`ρ(u) → +∞` as `|u| → ∞`), there exists a
global M-estimate sequence `IsMEstimate ρ x Y βhat` (obtained by projecting onto
`span {x_0, ..., x_{n-1}}` and applying coercive compactness on that finite-dimensional
subspace). -/
theorem exists_mEstimate_of_coercive {p : ℕ} {Ω : Type*} {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ)
    (hnonneg : ∀ u, 0 ≤ ρ u)
    (hcoerc : Tendsto (fun u : ℝ ↦ ρ u) (cocompact ℝ) atTop)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (Y : ℕ → Ω → ℝ) :
    ∃ βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p), IsMEstimate ρ x Y βhat := by
  have hρ_cont : Continuous ρ := by
    have hcont_on : ContinuousOn ρ (interior (Set.univ : Set ℝ)) := hconv.continuousOn_interior
    simpa [interior_univ, continuousOn_univ] using hcont_on
  -- Show for fixed `n, ω` that `F(β) = mEstimateObjective ρ x Y n ω β` attains a global minimum
  -- by restricting to the finite-dimensional span `V = span ℝ {x_0, ..., x_{n-1}}`, on which `F`
  -- is continuous and coercive!
  have hexists_each : ∀ (n : ℕ) (ω : Ω),
      ∃ b : EuclideanSpace ℝ (Fin p), IsMinOn (mEstimateObjective ρ x Y n ω) Set.univ b := by
    intro n ω
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
      Submodule.span ℝ ((fun i ↦ x i) '' (Finset.range n : Set ℕ))
    -- Orthogonal projection `P_V : EuclideanSpace ℝ (Fin p) →L[ℝ] V` leaves `⟪x_i, β⟫` unchanged
    -- for every `i < n`.
    let P_V := V.orthogonalProjectionOnto
    have hinner_proj : ∀ i ∈ Finset.range n, ∀ β : EuclideanSpace ℝ (Fin p),
        ⟪x i, (P_V β : EuclideanSpace ℝ (Fin p))⟫_ℝ = ⟪x i, β⟫_ℝ := by
      intro i hi β
      have hxi_V : x i ∈ V := Submodule.subset_span ⟨i, hi, rfl⟩
      have horth : β - V.starProjection β ∈ Vᗮ :=
        Submodule.sub_starProjection_mem_orthogonal β
      have h0 : ⟪x i, β - (P_V β : EuclideanSpace ℝ (Fin p))⟫_ℝ = 0 := by
        rw [← Submodule.starProjection_apply]
        exact (Submodule.mem_orthogonal V _).mp horth (x i) hxi_V
      rw [inner_sub_right] at h0
      linarith
    have hobj_proj : ∀ β : EuclideanSpace ℝ (Fin p),
        mEstimateObjective ρ x Y n ω (P_V β : EuclideanSpace ℝ (Fin p)) =
          mEstimateObjective ρ x Y n ω β := fun β ↦ by
      simp only [mEstimateObjective_def]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hinner_proj i hi β]
    -- Define `g : V → ℝ` by `v ↦ mEstimateObjective ρ x Y n ω v`.
    let g : V → ℝ := fun v ↦ mEstimateObjective ρ x Y n ω (v : EuclideanSpace ℝ (Fin p))
    have hg_cont : Continuous g := by
      dsimp only [g]
      simp_rw [mEstimateObjective_def]
      refine continuous_finsetSum _ fun i _ ↦ hρ_cont.comp ?_
      exact continuous_const.sub (continuous_const.inner continuous_subtype_val)
    -- Show `g` is coercive on `V`: if `v ∈ V` is nonzero, `max_{i < n} |⟪x_i, v⟫| ≥ c ‖v‖`.
    by_cases hV_sub : Subsingleton V
    · refine ⟨0, fun β _ ↦ ?_⟩
      change mEstimateObjective ρ x Y n ω 0 ≤ mEstimateObjective ρ x Y n ω β
      have h0 : (P_V β : V) = 0 := Subsingleton.elim _ _
      have hcoe0 : ((P_V β : V) : EuclideanSpace ℝ (Fin p)) = 0 := by simp [h0]
      rw [← hobj_proj β, hcoe0]
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV_sub
      -- Unit sphere `S_V` in `V` is compact and nonempty; `v ↦ ∑_{i < n} ⟪x_i, v⟫^2` is strictly
      -- positive on `S_V`.
      let φ : V → ℝ := fun v ↦ ∑ i ∈ Finset.range n, ⟪x i, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2
      have hφ_cont : Continuous φ :=
        continuous_finsetSum _ fun i _ ↦
          (continuous_const.inner continuous_subtype_val).pow 2
      have hφ_pos : ∀ v : V, v ≠ 0 → 0 < φ v := by
        intro v hv
        by_contra hle
        push Not at hle
        have hall0 : ∀ i ∈ Finset.range n, ⟪x i, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ = 0 := by
          intro i hi
          have hle' : ∑ j ∈ Finset.range n, ⟪x j, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2 ≤ 0 := hle
          have hsq0 : ⟪x i, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2 ≤ 0 :=
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg ⟪x j, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ)
              hi).trans hle'
          exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        have hv_orth : (v : EuclideanSpace ℝ (Fin p)) ∈ Vᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          induction hu using Submodule.span_induction with
          | mem w hw =>
            rcases hw with ⟨i, hi, rfl⟩
            exact hall0 i hi
          | zero => simp
          | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
          | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
        have hv_zero : v = 0 := by
          have hself : ⟪(v : EuclideanSpace ℝ (Fin p)), (v : EuclideanSpace ℝ (Fin p))⟫_ℝ = 0 :=
            hv_orth v v.2
          exact Subtype.ext (inner_self_eq_zero.mp hself)
        exact hv hv_zero
      let S_V : Set V := Metric.sphere (0 : V) 1
      have hSV_compact : IsCompact S_V := isCompact_sphere (0 : V) 1
      obtain ⟨v₁, hv₁_ne⟩ := exists_ne (0 : V)
      have hSV_ne : S_V.Nonempty := by
        refine ⟨(‖v₁‖⁻¹ : ℝ) • v₁, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁_ne)]
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hSV_compact.exists_isMinOn hSV_ne hφ_cont.continuousOn
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        have : ‖u₀‖ = 1 := by simpa [S_V] using hu₀_mem
        simp [h0] at this
      set m₀ : ℝ := φ u₀
      have hm₀_pos : 0 < m₀ := hφ_pos u₀ hu₀_ne
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · have hm0 : m₀ = 0 := by simp [m₀, φ]
          linarith
        · exact hpos
      have hφ_lb : ∀ v : V, m₀ * ‖v‖ ^ 2 ≤ φ v := by
        intro v
        by_cases hv : v = 0
        · simp [hv, φ]
        · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : V := (‖v‖⁻¹ : ℝ) • v
          have hu_mem : u ∈ S_V := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_norm, inv_mul_cancel₀ hvn.ne']
          have hle : m₀ ≤ φ u := hu₀_min hu_mem
          have hφ_scale : φ u = (‖v‖ ^ 2)⁻¹ * φ v := by
            dsimp only [φ, u]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Submodule.coe_smul_of_tower, inner_smul_right]
            ring
          rw [hφ_scale] at hle
          have hle' := (le_inv_mul_iff₀ (sq_pos_of_pos hvn)).mp hle
          linarith
      -- Hence for every `v : V`, some `i < n` has `|⟪x_i, v⟫| ≥ √(m₀ / n) ‖v‖`.
      set κ : ℝ := √(m₀ / (n : ℝ))
      have hκ_pos : 0 < κ := by positivity
      set Y_max : ℝ := (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun i ↦ |Y i ω|)
      have hg_coerc : Tendsto g (cocompact V) atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        -- Since `ρ → +∞` on `cocompact ℝ`, find `R > 0` with `|u| ≥ R → ρ u ≥ max B 0`.
        have hB : ∀ᶠ u : ℝ in cocompact ℝ, max B 0 ≤ ρ u :=
          hcoerc.eventually (Filter.eventually_ge_atTop (max B 0))
        rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
          Filter.eventually_atTop] at hB
        obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hB
        set R : ℝ := max (max (-R₁) R₂) 0 + 1
        have hR_coerc : ∀ u : ℝ, R ≤ |u| → max B 0 ≤ ρ u := by
          intro u hu
          rcases le_or_gt 0 u with hu0 | hu0
          · rw [abs_of_nonneg hu0] at hu
            exact hR₂ u (by linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) 0])
          · rw [abs_of_neg hu0] at hu
            exact hR₁ u (by linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) 0])
        -- Outside the compact closed ball of radius `(R + Y_max) / κ` in `V`, `g(v) ≥ B`.
        set rad : ℝ := (R + Y_max) / κ
        have hK : IsCompact (Metric.closedBall (0 : V) rad) := isCompact_closedBall (0 : V) rad
        refine Filter.mem_of_superset hK.compl_mem_cocompact fun v hv ↦ ?_
        have hvn_gt : rad < ‖v‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        -- Find `i₀ < n` with `κ * ‖v‖ ≤ |⟪x_{i₀}, v⟫|`.
        have hex_i :
            ∃ i ∈ Finset.range n, κ * ‖v‖ ≤ |⟪x i, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ| := by
          by_contra hno
          push Not at hno
          have hsum_lt : φ v < (n : ℝ) * (κ * ‖v‖) ^ 2 := by
            have heach : ∀ i ∈ Finset.range n,
                ⟪x i, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2 < (κ * ‖v‖) ^ 2 := fun i hi ↦ by
              rw [← sq_abs]
              refine sq_lt_sq.mpr ?_
              rw [abs_abs, abs_of_nonneg (mul_nonneg hκ_pos.le (norm_nonneg v))]
              exact hno i hi
            calc φ v < ∑ _i ∈ Finset.range n, (κ * ‖v‖) ^ 2 :=
                  Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn_pos⟩ heach
              _ = (n : ℝ) * (κ * ‖v‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          have hκ_sq : (n : ℝ) * (κ * ‖v‖) ^ 2 = m₀ * ‖v‖ ^ 2 := by
            dsimp only [κ]
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [(Nat.cast_pos.mpr hn_pos).ne']
          linarith [hφ_lb v]
        obtain ⟨i₀, hi₀, hi₀_ge⟩ := hex_i
        have hYi₀ : |Y i₀ ω| ≤ Y_max := Finset.le_sup' (fun i ↦ |Y i ω|) hi₀
        have hres_ge : R ≤ |Y i₀ ω - ⟪x i₀, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ| := by
          have hkv' : R + Y_max < ‖v‖ * κ := (div_lt_iff₀ hκ_pos).mp hvn_gt
          have hkv : R + Y_max < κ * ‖v‖ := by linarith
          have htri : |⟪x i₀, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ| - |Y i₀ ω| ≤
              |Y i₀ ω - ⟪x i₀, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ| := by
            rw [abs_sub_comm]
            exact abs_sub_abs_le_abs_sub _ _
          linarith
        have hρ_i₀ : max B 0 ≤ ρ (Y i₀ ω - ⟪x i₀, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ) :=
          hR_coerc _ hres_ge
        have hg_ge : ρ (Y i₀ ω - ⟪x i₀, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ) ≤ g v := by
          dsimp only [g]
          rw [mEstimateObjective_def]
          exact Finset.single_le_sum
            (fun j _ ↦ hnonneg (Y j ω - ⟪x j, (v : EuclideanSpace ℝ (Fin p))⟫_ℝ)) hi₀
        exact (le_max_left B 0).trans (hρ_i₀.trans hg_ge)
      obtain ⟨v_min, hv_min⟩ := hg_cont.exists_forall_le hg_coerc
      refine ⟨(v_min : EuclideanSpace ℝ (Fin p)), fun β _ ↦ ?_⟩
      calc mEstimateObjective ρ x Y n ω (v_min : EuclideanSpace ℝ (Fin p))
          ≤ g (P_V β) := hv_min (P_V β)
        _ = mEstimateObjective ρ x Y n ω β := hobj_proj β
  exact ⟨fun n ω ↦ (hexists_each n ω).choose,
    (isMEstimate_def ρ x Y _).mpr fun n ω ↦ (hexists_each n ω).choose_spec⟩

end GlobalMinimizerExistence

section RademacherHuberJointWitness

/-- Symmetric Rademacher single-coordinate law `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
private noncomputable def fairCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  dsimp only [fairCoinMeasure]
  infer_instance

/-- Infinite product probability measure of i.i.d. Rademacher signs on `ℕ → Bool`. -/
noncomputable def rademacherSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)

/-- `rademacherSeqMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureRademacherSeq : IsProbabilityMeasure rademacherSeqMeasure := by
  have := isProbabilityMeasure_fairCoinMeasure
  dsimp only [rademacherSeqMeasure]
  infer_instance

/-- Rademacher error coordinate `e_i(ω) = ±1` on `ℕ → Bool`. -/
def rademacherError (i : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω i then 1 else -1

private lemma iIndepFun_rademacherError :
    iIndepFun rademacherError rademacherSeqMeasure := by
  have := isProbabilityMeasure_fairCoinMeasure
  let φ : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure) (X := φ)
    (fun _ ↦ measurable_of_countable _)

private lemma identDistrib_rademacherError (i : ℕ) :
    IdentDistrib (rademacherError i) (rademacherError 0)
      rademacherSeqMeasure rademacherSeqMeasure := by
  have := isProbabilityMeasure_fairCoinMeasure
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hm_eval : ∀ k : ℕ, Measurable (fun ω : ℕ → Bool ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hm_g : Measurable g := measurable_of_countable g
  refine ⟨(hm_g.comp (hm_eval i)).aemeasurable, (hm_g.comp (hm_eval 0)).aemeasurable, ?_⟩
  have h1 : rademacherSeqMeasure.map (rademacherError i) =
      (rademacherSeqMeasure.map (fun ω ↦ ω i)).map g :=
    (Measure.map_map hm_g (hm_eval i)).symm
  have h2 : rademacherSeqMeasure.map (rademacherError 0) =
      (rademacherSeqMeasure.map (fun ω ↦ ω 0)).map g :=
    (Measure.map_map hm_g (hm_eval 0)).symm
  rw [h1, h2]
  dsimp only [rademacherSeqMeasure]
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private lemma integral_rademacherError_comp (f : ℝ → ℝ) :
    ∫ ω, f (rademacherError 0 ω) ∂rademacherSeqMeasure =
      (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  have := isProbabilityMeasure_fairCoinMeasure
  let g : Bool → ℝ := fun b ↦ f (if b then 1 else -1)
  have hm_g : Measurable g := measurable_of_countable g
  have hm_eval : Measurable (fun ω : ℕ → Bool ↦ ω 0) := measurable_pi_apply 0
  have hint_f : Integrable g fairCoinMeasure := Integrable.of_finite
  have hmap : rademacherSeqMeasure.map (fun ω ↦ ω 0) = fairCoinMeasure := by
    dsimp only [rademacherSeqMeasure]
    exact Measure.infinitePi_map_eval _ 0
  calc ∫ ω, f (rademacherError 0 ω) ∂rademacherSeqMeasure
      = ∫ ω, g (ω 0) ∂rademacherSeqMeasure := rfl
    _ = ∫ b, g b ∂(rademacherSeqMeasure.map (fun ω ↦ ω 0)) :=
          (integral_map hm_eval.aemeasurable hm_g.aestronglyMeasurable).symm
    _ = ∫ b, g b ∂fairCoinMeasure := by rw [hmap]
    _ = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
          dsimp only [fairCoinMeasure] at hint_f ⊢
          rw [integral_fintype hint_f, Fintype.sum_bool]
          have htrue : (bernoulliMeasure true false
              ⟨1 / 2, by constructor <;> norm_num⟩).real {true} = 1 / 2 := by
            simp
          have hfalse : (bernoulliMeasure true false
              ⟨1 / 2, by constructor <;> norm_num⟩).real {false} = 1 / 2 := by
            norm_num [bernoulliMeasure_real_apply_of_notMem_of_mem]
          rw [htrue, hfalse]
          simp [g]

private lemma hasScoreRegularity_rademacher_huber :
    HasScoreRegularity rademacherSeqMeasure (rademacherError 0) (huberScore 2) (1 / 2) 1 := by
  rw [hasScoreRegularity_def]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rw [integral_rademacherError_comp]
    simp [huberScore_def]
    norm_num
  · rw [integral_rademacherError_comp (fun y ↦ huberScore 2 (y + u))]
    have hu_bounds := abs_lt.mp hu
    have h1 : huberScore 2 (1 + u) = 1 + u := by
      rw [huberScore_def, min_eq_left (by linarith), max_eq_right (by linarith)]
    have h2 : huberScore 2 (-1 + u) = -1 + u := by
      rw [huberScore_def, min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [h1, h2]
    have hsimp : (1 / 2 : ℝ) * (1 + u) + (1 / 2 : ℝ) * (-1 + u) = u := by ring
    rw [hsimp, one_mul]

/-- **Intended-domain joint consistency witness (`p = 2`)**: on the infinite product space
`ℕ → Bool` with i.i.d. Rademacher errors `e_i = ±1`, cyclic basis design `x_i ∈ ℝ²` (`n₀ = 2`,
`S₂ = I₂ > 0`, `d_n = O(n⁻¹)`), true regression vector `β₀ = (3, -2)`, and Huber's loss
`huberLoss 2` (`c = 2`), a global M-estimator sequence `βhat` exists and simultaneously satisfies
all hypotheses of both `strongConsistency_mEstimate` and `strongConsistency_mEstimate_zhao`,
yielding `βhat_n → β₀` almost surely. -/
theorem rademacherHuber_strongConsistency_witness :
    let β₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun j : Fin 2 ↦ if j.val = 0 then 3 else -2
    ∃ βhat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2),
      IsMEstimate (huberLoss 2) cyclicBasisDesign
        (linearModelResponse cyclicBasisDesign β₀ rademacherError) βhat ∧
      (∀ᵐ ω ∂rademacherSeqMeasure, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀)) := by
  intro β₀
  have hcoerc : Tendsto (huberLoss 2) (cocompact ℝ) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
      Filter.eventually_atTop]
    set R : ℝ := max 3 (|B| + 3)
    have hR3 : 3 ≤ R := le_max_left 3 (|B| + 3)
    have hRB : |B| + 3 ≤ R := le_max_right 3 (|B| + 3)
    have hB : B ≤ |B| := le_abs_self B
    refine ⟨⟨-R, fun u hu ↦ ?_⟩, ⟨R, fun u hu ↦ ?_⟩⟩
    · have habs : 2 < |u| := by rw [abs_of_neg (by linarith)]; linarith
      rw [huberLoss_def, ite_eq_right (not_le.mpr habs), abs_of_neg (by linarith)]
      linarith
    · have habs : 2 < |u| := by rw [abs_of_pos (by linarith)]; linarith
      rw [huberLoss_def, ite_eq_right (not_le.mpr habs), abs_of_pos (by linarith)]
      linarith
  have hnonneg : ∀ u, 0 ≤ huberLoss 2 u := fun u ↦ by
    rw [huberLoss_def]
    split_ifs with h
    · positivity
    · have : 2 < |u| := not_le.mp h
      nlinarith
  have hosc_huber : HasOscillationBound (huberScore 2) (1 / 2) 4 := by
    have h := hasOscillationBound_huberScore (Δ := 1 / 2) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    exact h
  obtain ⟨βhat, hM⟩ := exists_mEstimate_of_coercive (convexOn_huberLoss zero_lt_two)
    hnonneg hcoerc cyclicBasisDesign
    (linearModelResponse cyclicBasisDesign β₀ rademacherError)
  have hcons : ∀ᵐ ω ∂rademacherSeqMeasure, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀) :=
    strongConsistency_mEstimate (Δ := 1 / 2) (C₀ := 4) (C₁ := 1) (n₀ := 2)
      (by norm_num) (by norm_num) zero_lt_one
      (hasSubgradientBetween_huberLoss zero_lt_two)
      hosc_huber
      hasScoreRegularity_rademacher_huber
      designGram_cyclicBasisDesign_two_posDef
      (hasLeverageDecay_cyclicBasisDesign le_rfl)
      iIndepFun_rademacherError
      identDistrib_rademacherError
      hM
  -- Also check that `strongConsistency_mEstimate_zhao` applies on the same witness:
  have hm_rad0 : Measurable (fun ω : ℕ → Bool ↦
      |huberScore 2 (rademacherError 0 ω)| ^ (2 : ℝ)) := by
    have hm_e0 : Measurable (rademacherError 0) :=
      (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply 0)
    have hm_sc : Measurable (fun ω : ℕ → Bool ↦ |huberScore 2 (rademacherError 0 ω)|) :=
      continuous_abs.measurable.comp
        ((hasSubgradientBetween_huberLoss zero_lt_two).monotone.measurable.comp hm_e0)
    exact (Real.continuous_rpow_const zero_le_two).measurable.comp hm_sc
  have _hzhao : ∀ᵐ ω ∂rademacherSeqMeasure, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀) :=
    strongConsistency_mEstimate_zhao (Δ := 1 / 2) (C₀ := 4) (C₁ := 1) (δ := 1) (n₀ := 2)
      zero_lt_one le_rfl (by norm_num) (by norm_num) zero_lt_one
      (hasSubgradientBetween_huberLoss zero_lt_two)
      hosc_huber
      hasScoreRegularity_rademacher_huber
      designGram_cyclicBasisDesign_two_posDef
      (hasLeverageDecay_cyclicBasisDesign le_rfl)
      iIndepFun_rademacherError
      identDistrib_rademacherError
      (fun hlt ↦ absurd hlt (lt_irrefl 1))
      (fun _ ↦ ⟨2, one_lt_two, Integrable.of_bound hm_rad0.aestronglyMeasurable 4
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have hb : |huberScore 2 (rademacherError 0 ω)| ≤ 2 := by
            rw [huberScore_def, abs_le]
            exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
          calc |huberScore 2 (rademacherError 0 ω)| ^ (2 : ℝ)
              ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) hb zero_le_two
            _ = 4 := by norm_num)⟩)
      hM
  exact ⟨βhat, hM, hcons⟩

end RademacherHuberJointWitness

section HeavyTailRemarkSeparation

/-! ### Strict `L¹ \ ⋃_{q > 1} L^q` separation witness for the Remark (`main.tex:72`)

We construct a symmetric discrete error distribution on `ℤ \ {0}` (realized on `Bool × ℕ` with
value `val(b, k) = (if b then 1 else -1) * 2^k`) with unnormalized weights
`w(b, k) = 2^{-k} / (k + 1)^3`:
- Total mass `S = ∑_{b, k} w(b, k) = 2 ∑_k 2^{-k} / (k + 1)^3 ∈ (0, ∞)` since
  `∑_k (k + 1)^{-3} < ∞`.
- First absolute moment `∑_{b, k} p(b, k) * 2^k = (2 / S) ∑_k 1 / (k + 1)^3 < ∞`, so `e₀ ∈ L¹` and
  by symmetry `E[e₀] = 0`.
- For `ρ = lqLoss 2` (`ρ(x) = x²`, `ψ = lqScore 2`, `ψ(x) = 2x`), `HasSubgradientBetween`,
  `HasOscillationBound (lqScore 2) 1 4`, and `HasScoreRegularity P (e 0) (lqScore 2) 1 2` all hold
  (`E[2(e₀ + u)] = 2u`!).
- Yet for every `q > 1`, `|ψ(val(true, k))|^q * p(true, k) = (2^{q - 1})^k * 2^q / (S (k + 1)^3)`
  grows exponentially in `k` (since `2^{q - 1} > 1`), so `ψ(e₀) ∉ L^q(P)`!
Thus `strongConsistency_mEstimate` proves `βhat_n → β₀` a.s. on this model, whereas
`strongConsistency_mEstimate_zhao`'s `δ = 1` moment hypothesis (`∃ q > 1, E |ψ(e₀)|^q < ∞`) is
strictly false!
-/

private noncomputable def dyadicHeavyWeight (x : Bool × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 : ℝ) ^ x.2)⁻¹ * (((x.2 : ℝ) + 1) ^ 3)⁻¹)

private lemma summable_dyadicHeavyWeight_real :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹ * (((k : ℝ) + 1) ^ 3)⁻¹) := by
  have hp3 : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 3)⁻¹) := by
    have h1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) ^ 3)) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
    have h2 := (_root_.summable_nat_add_iff 1).mpr h1
    exact h2.congr fun k ↦ by simp [one_div]
  refine hp3.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2k
  exact mul_le_of_le_one_left (by positivity) hinv

private lemma tsum_dyadicHeavyWeight_ne_zero :
    (∑' x : Bool × ℕ, dyadicHeavyWeight x) ≠ 0 := by
  intro h0
  have hle : dyadicHeavyWeight (true, 0) ≤ ∑' x : Bool × ℕ, dyadicHeavyWeight x :=
    le_tsum dyadicHeavyWeight (true, 0)
  rw [h0] at hle
  have hpos : (0 : ℝ≥0∞) < dyadicHeavyWeight (true, 0) := by
    simp [dyadicHeavyWeight]
  exact not_lt_of_ge hle hpos

private lemma tsum_dyadicHeavyWeight_ne_top :
    (∑' x : Bool × ℕ, dyadicHeavyWeight x) ≠ ∞ := by
  have hprod : (∑' x : Bool × ℕ, dyadicHeavyWeight x) =
      ∑' (b : Bool) (k : ℕ), dyadicHeavyWeight (b, k) :=
    tsum_prod (f := fun b k ↦ dyadicHeavyWeight (b, k))
  rw [hprod]
  have hrow : ∀ b : Bool, (∑' k : ℕ, dyadicHeavyWeight (b, k)) < ∞ := fun b ↦ by
    dsimp only [dyadicHeavyWeight]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_dyadicHeavyWeight_real]
    exact ENNReal.ofReal_lt_top
  rw [tsum_fintype]
  simp [(hrow true).ne, (hrow false).ne, ENNReal.add_eq_top]

/-- Normalized probability mass function on `Bool × ℕ` with weights `∝ 2^{-k} (k + 1)^{-3}`. -/
private noncomputable def dyadicHeavyPMF : PMF (Bool × ℕ) :=
  PMF.normalize dyadicHeavyWeight tsum_dyadicHeavyWeight_ne_zero tsum_dyadicHeavyWeight_ne_top

/-- Single-coordinate probability measure on `Bool × ℕ` for the heavy-tailed witness. -/
private noncomputable def dyadicHeavyCoordMeasure : Measure (Bool × ℕ) :=
  dyadicHeavyPMF.toMeasure

private lemma isProbabilityMeasure_dyadicHeavyCoordMeasure :
    IsProbabilityMeasure dyadicHeavyCoordMeasure := by
  dsimp only [dyadicHeavyCoordMeasure]
  infer_instance

/-- Infinite-product probability measure on `ℕ → Bool × ℕ` for i.i.d. heavy-tailed errors. -/
noncomputable def dyadicHeavySeqMeasure : Measure (ℕ → Bool × ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ dyadicHeavyCoordMeasure)

/-- `dyadicHeavySeqMeasure` is a probability measure on `ℕ → Bool × ℕ`. -/
instance instIsProbabilityMeasureDyadicHeavySeq : IsProbabilityMeasure dyadicHeavySeqMeasure := by
  have := isProbabilityMeasure_dyadicHeavyCoordMeasure
  dsimp only [dyadicHeavySeqMeasure]
  infer_instance

/-- Symmetric dyadic heavy-tailed error sequence `e_i(ω) = (±1) * 2^{k_i}`. -/
noncomputable def dyadicHeavyError (i : ℕ) (ω : ℕ → Bool × ℕ) : ℝ :=
  (if (ω i).1 then (1 : ℝ) else -1) * (2 : ℝ) ^ (ω i).2

private lemma lqScore_two_eq (u : ℝ) : lqScore 2 u = 2 * u := by
  rw [lqScore_def]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [ite_eq_right (hu.ne), ite_eq_right (not_lt.mpr hu.le)]
    have hpow : (-u) ^ ((2 : ℝ) - 1) = -u := by
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    rw [hpow]
    ring
  · norm_num
  · rw [ite_eq_right (hu.ne'), ite_eq_left hu]
    have hpow : u ^ ((2 : ℝ) - 1) = u := by
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    rw [hpow]

private lemma iIndepFun_dyadicHeavyError :
    iIndepFun dyadicHeavyError dyadicHeavySeqMeasure := by
  have := isProbabilityMeasure_dyadicHeavyCoordMeasure
  let φ : ℕ → Bool × ℕ → ℝ := fun _ p ↦ (if p.1 then (1 : ℝ) else -1) * (2 : ℝ) ^ p.2
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ dyadicHeavyCoordMeasure) (X := φ)
    (fun _ ↦ measurable_of_countable _)

private lemma identDistrib_dyadicHeavyError (i : ℕ) :
    IdentDistrib (dyadicHeavyError i) (dyadicHeavyError 0)
      dyadicHeavySeqMeasure dyadicHeavySeqMeasure := by
  have := isProbabilityMeasure_dyadicHeavyCoordMeasure
  let g : Bool × ℕ → ℝ := fun p ↦ (if p.1 then (1 : ℝ) else -1) * (2 : ℝ) ^ p.2
  have hm_eval : ∀ k : ℕ, Measurable (fun ω : ℕ → Bool × ℕ ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hm_g : Measurable g := measurable_of_countable g
  refine ⟨(hm_g.comp (hm_eval i)).aemeasurable, (hm_g.comp (hm_eval 0)).aemeasurable, ?_⟩
  have h1 : dyadicHeavySeqMeasure.map (dyadicHeavyError i) =
      (dyadicHeavySeqMeasure.map (fun ω ↦ ω i)).map g :=
    (Measure.map_map hm_g (hm_eval i)).symm
  have h2 : dyadicHeavySeqMeasure.map (dyadicHeavyError 0) =
      (dyadicHeavySeqMeasure.map (fun ω ↦ ω 0)).map g :=
    (Measure.map_map hm_g (hm_eval 0)).symm
  rw [h1, h2]
  dsimp only [dyadicHeavySeqMeasure]
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private lemma dyadicHeavyCoord_singleton_real (b : Bool) (k : ℕ) :
    dyadicHeavyCoordMeasure.real {(b, k)} =
      (∑' x : Bool × ℕ, dyadicHeavyWeight x)⁻¹.toReal *
        (((2 : ℝ) ^ k)⁻¹ * (((k : ℝ) + 1) ^ 3)⁻¹) := by
  dsimp only [dyadicHeavyCoordMeasure]
  rw [measureReal_def, dyadicHeavyPMF.toMeasure_apply_singleton (b, k) (measurableSet_singleton _),
    dyadicHeavyPMF, PMF.normalize_apply, ENNReal.toReal_mul, dyadicHeavyWeight,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

private lemma integrable_dyadicHeavyError_zero :
    Integrable (dyadicHeavyError 0) dyadicHeavySeqMeasure := by
  have := isProbabilityMeasure_dyadicHeavyCoordMeasure
  let g : Bool × ℕ → ℝ := fun p ↦ (if p.1 then (1 : ℝ) else -1) * (2 : ℝ) ^ p.2
  have hm_eval : Measurable (fun ω : ℕ → Bool × ℕ ↦ ω 0) := measurable_pi_apply 0
  have hm_g : Measurable g := measurable_of_countable g
  have hmap : dyadicHeavySeqMeasure.map (fun ω ↦ ω 0) = dyadicHeavyCoordMeasure := by
    dsimp only [dyadicHeavySeqMeasure]
    exact Measure.infinitePi_map_eval _ 0
  have hint_coord : Integrable g dyadicHeavyCoordMeasure := by
    rw [← Measure.sum_smul_dirac dyadicHeavyCoordMeasure]
    refine integrable_sum_dirac (fun x ↦ measure_ne_top _ _) ?_
    -- Summability on `Bool × ℕ` reduces to summability on `ℕ` for `true` and `false`.
    set c_inv : ℝ := (∑' x : Bool × ℕ, dyadicHeavyWeight x)⁻¹.toReal
    have hp3 : Summable (fun k : ℕ ↦ c_inv * (((k : ℝ) + 1) ^ 3)⁻¹) := by
      have h1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) ^ 3)) :=
        Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
      have h2 := ((_root_.summable_nat_add_iff 1).mpr h1).mul_left c_inv
      exact h2.congr fun k ↦ by simp [one_div]
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun b ↦ ?_, Summable.of_finite⟩
    refine hp3.congr fun k ↦ ?_
    have hsing : (dyadicHeavyCoordMeasure {(b, k)}).toReal =
        c_inv * (((2 : ℝ) ^ k)⁻¹ * (((k : ℝ) + 1) ^ 3)⁻¹) := by
      have h := dyadicHeavyCoord_singleton_real b k
      rwa [measureReal_def] at h
    rw [hsing]
    have hnorm_g : ‖g (b, k)‖ = (2 : ℝ) ^ k := by
      cases b <;> simp [g]
    rw [hnorm_g]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    field_simp [h2ne]
  have hint_map : Integrable g (dyadicHeavySeqMeasure.map (fun ω ↦ ω 0)) := by
    rwa [hmap]
  exact (integrable_map_measure hm_g.aestronglyMeasurable hm_eval.aemeasurable).mp hint_map

private lemma integral_dyadicHeavyError_zero :
    ∫ ω, dyadicHeavyError 0 ω ∂dyadicHeavySeqMeasure = 0 := by
  have := isProbabilityMeasure_dyadicHeavyCoordMeasure
  let g : Bool × ℕ → ℝ := fun p ↦ (if p.1 then (1 : ℝ) else -1) * (2 : ℝ) ^ p.2
  have hm_eval : Measurable (fun ω : ℕ → Bool × ℕ ↦ ω 0) := measurable_pi_apply 0
  have hm_g : Measurable g := measurable_of_countable g
  have hmap : dyadicHeavySeqMeasure.map (fun ω ↦ ω 0) = dyadicHeavyCoordMeasure := by
    dsimp only [dyadicHeavySeqMeasure]
    exact Measure.infinitePi_map_eval _ 0
  have hint_g : Integrable g dyadicHeavyCoordMeasure := by
    rw [← hmap, integrable_map_measure hm_g.aestronglyMeasurable hm_eval.aemeasurable]
    exact integrable_dyadicHeavyError_zero
  have hint_eq : ∫ ω, dyadicHeavyError 0 ω ∂dyadicHeavySeqMeasure =
      ∫ p, g p ∂dyadicHeavyCoordMeasure := by
    calc ∫ ω, dyadicHeavyError 0 ω ∂dyadicHeavySeqMeasure
        = ∫ ω, g (ω 0) ∂dyadicHeavySeqMeasure := rfl
      _ = ∫ p, g p ∂(dyadicHeavySeqMeasure.map (fun ω ↦ ω 0)) :=
            (integral_map hm_eval.aemeasurable hm_g.aestronglyMeasurable).symm
      _ = ∫ p, g p ∂dyadicHeavyCoordMeasure := by rw [hmap]
  rw [hint_eq, integral_countable hint_g]
  -- Flip map `(b, k) ↦ (!b, k)` negates each term, so the `tsum` equals its negation.
  let flip : Bool × ℕ ≃ Bool × ℕ :=
    { toFun := fun p ↦ (!p.1, p.2)
      invFun := fun p ↦ (!p.1, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  set hterm : Bool × ℕ → ℝ := fun x ↦ dyadicHeavyCoordMeasure.real {x} • g x
  have hflip_eq : ∑' x, hterm (flip x) = ∑' x, hterm x := Equiv.tsum_eq flip hterm
  have hflip_neg : ∀ x, hterm (flip x) = -hterm x := by
    rintro ⟨b, k⟩
    dsimp only [hterm, flip, Equiv.coe_fn_mk]
    rw [dyadicHeavyCoord_singleton_real (!b) k, dyadicHeavyCoord_singleton_real b k]
    cases b <;> simp [g]
  have hneg_tsum : ∑' x, hterm (flip x) = -(∑' x, hterm x) := by
    simp_rw [hflip_neg, tsum_neg]
  linarith

private lemma hasScoreRegularity_dyadicHeavy_lq2 :
    HasScoreRegularity dyadicHeavySeqMeasure (dyadicHeavyError 0) (lqScore 2) 1 2 := by
  rw [hasScoreRegularity_def]
  have hscore_fn : ∀ y : ℝ, lqScore 2 y = 2 * y := lqScore_two_eq
  simp_rw [hscore_fn]
  have hint0 := integrable_dyadicHeavyError_zero
  have hmean0 := integral_dyadicHeavyError_zero
  refine ⟨?_, fun u _ ↦ ?_⟩
  · rw [integral_const_mul, hmean0, mul_zero]
  · have hlin : (fun ω ↦ 2 * (dyadicHeavyError 0 ω + u)) =
        fun ω ↦ 2 * dyadicHeavyError 0 ω + 2 * u := by ext ω; ring
    rw [hlin, integral_add (hint0.const_mul 2) (integrable_const (2 * u)),
      integral_const_mul, hmean0, mul_zero, zero_add, integral_const, probReal_univ, one_smul,
      abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]

private lemma not_integrable_rpow_dyadicHeavy_lq2 {q : ℝ} (hq : 1 < q) :
    ¬ Integrable (fun ω ↦ |lqScore 2 (dyadicHeavyError 0 ω)| ^ q) dyadicHeavySeqMeasure := by
  have := isProbabilityMeasure_dyadicHeavyCoordMeasure
  intro hint
  let g_q : Bool × ℕ → ℝ := fun p ↦ |2 * ((if p.1 then (1 : ℝ) else -1) * (2 : ℝ) ^ p.2)| ^ q
  have hm_eval : Measurable (fun ω : ℕ → Bool × ℕ ↦ ω 0) := measurable_pi_apply 0
  have hm_gq : Measurable g_q := measurable_of_countable g_q
  have hmap : dyadicHeavySeqMeasure.map (fun ω ↦ ω 0) = dyadicHeavyCoordMeasure := by
    dsimp only [dyadicHeavySeqMeasure]
    exact Measure.infinitePi_map_eval _ 0
  have hint_eq : Integrable (fun ω ↦ g_q (ω 0)) dyadicHeavySeqMeasure := by
    refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
    simp [g_q, dyadicHeavyError, lqScore_two_eq]
  have hint_coord : Integrable g_q dyadicHeavyCoordMeasure := by
    rwa [← hmap, integrable_map_measure hm_gq.aestronglyMeasurable hm_eval.aemeasurable]
  rw [← Measure.sum_smul_dirac dyadicHeavyCoordMeasure] at hint_coord
  have hsumm_all := hint_coord.summable_of_dirac
  -- Restrict summability along the injection `k ↦ (true, k)`.
  have hsumm_true : Summable (fun k : ℕ ↦
      (dyadicHeavyCoordMeasure {(true, k)}).toReal * ‖g_q (true, k)‖) :=
    hsumm_all.comp_injective fun a b hab ↦ by injection hab
  set c_inv : ℝ := (∑' x : Bool × ℕ, dyadicHeavyWeight x)⁻¹.toReal
  have hc_pos : 0 < c_inv :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr tsum_dyadicHeavyWeight_ne_top)
      (ENNReal.inv_ne_top.mpr tsum_dyadicHeavyWeight_ne_zero)
  -- Compute the `k`-th term: `c_inv * 2^q * ((2^{q - 1})^k / (k + 1)^3)`.
  have hterm_eq : ∀ k : ℕ,
      (dyadicHeavyCoordMeasure {(true, k)}).toReal * ‖g_q (true, k)‖ =
        (c_inv * (2 : ℝ) ^ q) * ((2 : ℝ) ^ ((q - 1) * (k : ℝ)) * (((k : ℝ) + 1) ^ 3)⁻¹) := by
    intro k
    have hsing : (dyadicHeavyCoordMeasure {(true, k)}).toReal =
        c_inv * (((2 : ℝ) ^ k)⁻¹ * (((k : ℝ) + 1) ^ 3)⁻¹) := by
      have h := dyadicHeavyCoord_singleton_real true k
      rwa [measureReal_def] at h
    rw [hsing]
    have hg_val : ‖g_q (true, k)‖ = (2 : ℝ) ^ q * (2 : ℝ) ^ ((k : ℝ) * q) := by
      have hinner : |2 * ((if (true, k).1 then (1 : ℝ) else -1) * (2 : ℝ) ^ (true, k).2)| =
          2 * (2 : ℝ) ^ k := by
        simp only [ite_true, one_mul]
        exact abs_of_pos (by positivity)
      change ‖|2 * ((if (true, k).1 then (1 : ℝ) else -1) * (2 : ℝ) ^ (true, k).2)| ^ q‖ = _
      rw [hinner, Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast 2 k,
        ← Real.rpow_mul zero_le_two, Real.norm_of_nonneg (by positivity)]
    rw [hg_val]
    have hpow_comb : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ ((k : ℝ) * q) =
        (2 : ℝ) ^ ((q - 1) * (k : ℝ)) := by
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1
      ring
    calc c_inv * (((2 : ℝ) ^ k)⁻¹ * (((k : ℝ) + 1) ^ 3)⁻¹) *
            ((2 : ℝ) ^ q * (2 : ℝ) ^ ((k : ℝ) * q))
        = (c_inv * (2 : ℝ) ^ q) * ((((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ ((k : ℝ) * q)) *
            (((k : ℝ) + 1) ^ 3)⁻¹) := by ring
      _ = (c_inv * (2 : ℝ) ^ q) *
            ((2 : ℝ) ^ ((q - 1) * (k : ℝ)) * (((k : ℝ) + 1) ^ 3)⁻¹) := by rw [hpow_comb]
  -- Show `(2 : ℝ) ^ ((q - 1) * k) / (k + 1)^3 → +∞`, contradicting `tendsto_atTop_zero`.
  set α : ℝ := (q - 1) * Real.log 2
  have hα_pos : 0 < α := mul_pos (by linarith) (Real.log_pos one_lt_two)
  have htend_inf : Tendsto (fun k : ℕ ↦
      (c_inv * (2 : ℝ) ^ q) * ((2 : ℝ) ^ ((q - 1) * (k : ℝ)) * (((k : ℝ) + 1) ^ 3)⁻¹))
      atTop atTop := by
    -- Note `(k + 1)^3 * exp(-α (k + 1)) → 0` as `k → ∞`.
    have hdecay : Tendsto (fun k : ℕ ↦
        (((k : ℝ) + 1) ^ (3 : ℝ) * Real.exp (-1 * (α * ((k : ℝ) + 1))))) atTop (𝓝 0) := by
      have hy : Tendsto (fun k : ℕ ↦ α * ((k : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hα_pos
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hgam := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 1 zero_lt_one).comp hy
      have hscale : Tendsto (fun k : ℕ ↦ α ^ (-3 : ℝ) *
          ((α * ((k : ℝ) + 1)) ^ (3 : ℝ) * Real.exp (-1 * (α * ((k : ℝ) + 1)))))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using hgam.const_mul (α ^ (-3 : ℝ))
      refine hscale.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with k _
      rw [Real.mul_rpow hα_pos.le (by positivity)]
      have hα_cancel : α ^ (-3 : ℝ) * α ^ (3 : ℝ) = 1 := by
        rw [← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero]
      calc α ^ (-3 : ℝ) * (α ^ (3 : ℝ) * ((k : ℝ) + 1) ^ (3 : ℝ) *
            Real.exp (-1 * (α * ((k : ℝ) + 1))))
          = (α ^ (-3 : ℝ) * α ^ (3 : ℝ)) * (((k : ℝ) + 1) ^ (3 : ℝ) *
              Real.exp (-1 * (α * ((k : ℝ) + 1)))) := by ring
        _ = ((k : ℝ) + 1) ^ (3 : ℝ) * Real.exp (-1 * (α * ((k : ℝ) + 1))) := by
            rw [hα_cancel, one_mul]
    rw [Filter.tendsto_atTop]
    intro B
    set M_const : ℝ := c_inv * (2 : ℝ) ^ q * Real.exp (-α)
    have hM_pos : 0 < M_const := by positivity
    set δ_B : ℝ := M_const / (max B 1)
    have hδ_pos : 0 < δ_B := by positivity
    filter_upwards [hdecay.eventually (Iio_mem_nhds hδ_pos)] with k hk
    have hk_lt : ((k : ℝ) + 1) ^ (3 : ℝ) * Real.exp (-1 * (α * ((k : ℝ) + 1))) < δ_B :=
      Set.mem_Iio.mp hk
    have hpow2_exp : (2 : ℝ) ^ ((q - 1) * (k : ℝ)) =
        Real.exp (-α) * Real.exp (α * ((k : ℝ) + 1)) := by
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]
      congr 1
      dsimp only [α]
      ring
    have hk3_eq : ((k : ℝ) + 1) ^ (3 : ℝ) = ((k : ℝ) + 1) ^ 3 := Real.rpow_natCast _ 3
    have hprod_pos : 0 < ((k : ℝ) + 1) ^ 3 * Real.exp (-1 * (α * ((k : ℝ) + 1))) := by positivity
    have hinv_gt : 1 / δ_B ≤ (Real.exp (α * ((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ 3)⁻¹) := by
      rw [hk3_eq] at hk_lt
      have heq_inv : Real.exp (α * ((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ 3)⁻¹ =
          1 / (((k : ℝ) + 1) ^ 3 * Real.exp (-1 * (α * ((k : ℝ) + 1)))) := by
        rw [show -1 * (α * ((k : ℝ) + 1)) = -(α * ((k : ℝ) + 1)) by ring, Real.exp_neg]
        field_simp
      rw [heq_inv]
      exact one_div_le_one_div_of_le hprod_pos hk_lt.le
    calc B ≤ max B 1 := le_max_left B 1
      _ = M_const * (1 / δ_B) := by dsimp only [δ_B]; field_simp [hM_pos.ne']
      _ ≤ M_const * (Real.exp (α * ((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_gt hM_pos.le
      _ = (c_inv * (2 : ℝ) ^ q) *
            ((2 : ℝ) ^ ((q - 1) * (k : ℝ)) * (((k : ℝ) + 1) ^ 3)⁻¹) := by
          rw [hpow2_exp]; dsimp only [M_const]; ring
  have hzero : Tendsto (fun k : ℕ ↦
      (c_inv * (2 : ℝ) ^ q) * ((2 : ℝ) ^ ((q - 1) * (k : ℝ)) * (((k : ℝ) + 1) ^ 3)⁻¹))
      atTop (𝓝 0) :=
    hsumm_true.tendsto_atTop_zero.congr hterm_eq
  have h1 : ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) ≤ (c_inv * (2 : ℝ) ^ q) *
        ((2 : ℝ) ^ ((q - 1) * (k : ℝ)) * (((k : ℝ) + 1) ^ 3)⁻¹) :=
    htend_inf.eventually (Filter.eventually_ge_atTop 1)
  have h2 : ∀ᶠ k : ℕ in atTop,
      (c_inv * (2 : ℝ) ^ q) *
        ((2 : ℝ) ^ ((q - 1) * (k : ℝ)) * (((k : ℝ) + 1) ^ 3)⁻¹) < 1 :=
    hzero.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  linarith

/-- **Strict-improvement witness (`L¹ \ ⋃_{q > 1} L^q`)**: in the `p = 2` linear model with cyclic
basis design `cyclicBasisDesign` (`S₂ = I₂ > 0`, `d_n = O(n⁻¹)`), convex `L²` loss `lqLoss 2` with
score `lqScore 2`, and symmetric dyadic heavy-tailed i.i.d. errors `dyadicHeavyError` on
`dyadicHeavySeqMeasure`:
1. Every hypothesis of `strongConsistency_mEstimate` holds, and a global M-estimate sequence `βhat`
   exists and converges almost surely to `β₀`.
2. The `δ = 1` higher-moment condition (`∃ q > 1, E |ψ(e₀)|^q < ∞`) fails strictly: for every
   `q > 1`, `¬ Integrable (fun ω ↦ |lqScore 2 (dyadicHeavyError 0 ω)| ^ q) dyadicHeavySeqMeasure`.
-/
theorem heavyTail_lq2_strict_improvement_witness (β₀ : EuclideanSpace ℝ (Fin 2)) :
    HasSubgradientBetween (lqLoss 2) (lqScore 2) ∧
    HasOscillationBound (lqScore 2) 1 4 ∧
    HasScoreRegularity dyadicHeavySeqMeasure (dyadicHeavyError 0) (lqScore 2) 1 2 ∧
    (designGram cyclicBasisDesign 2).PosDef ∧
    HasLeverageDecay cyclicBasisDesign 1 ∧
    iIndepFun dyadicHeavyError dyadicHeavySeqMeasure ∧
    (∀ i, IdentDistrib (dyadicHeavyError i) (dyadicHeavyError 0)
      dyadicHeavySeqMeasure dyadicHeavySeqMeasure) ∧
    (¬ ∃ q : ℝ, 1 < q ∧ Integrable
      (fun ω ↦ |lqScore 2 (dyadicHeavyError 0 ω)| ^ q) dyadicHeavySeqMeasure) ∧
    (∃ βhat : ℕ → (ℕ → Bool × ℕ) → EuclideanSpace ℝ (Fin 2),
      IsMEstimate (lqLoss 2) cyclicBasisDesign
        (linearModelResponse cyclicBasisDesign β₀ dyadicHeavyError) βhat ∧
      (∀ᵐ ω ∂dyadicHeavySeqMeasure, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀))) := by
  have hsub : HasSubgradientBetween (lqLoss 2) (lqScore 2) :=
    hasSubgradientBetween_lqLoss one_le_two
  have hosc : HasOscillationBound (lqScore 2) 1 4 := by
    have h := hasOscillationBound_lqScore one_le_two le_rfl zero_lt_one
    norm_num at h
    exact h
  have hcoerc : Tendsto (lqLoss 2) (cocompact ℝ) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
      Filter.eventually_atTop]
    set R : ℝ := max 1 (|B| + 1)
    refine ⟨⟨-R, fun u hu ↦ ?_⟩, ⟨R, fun u hu ↦ ?_⟩⟩
    · rw [lqLoss_def, Real.rpow_two]
      have h1 : 1 ≤ R := le_max_left 1 (|B| + 1)
      have h2 : |B| + 1 ≤ R := le_max_right 1 (|B| + 1)
      have hu_abs : R ≤ |u| := by rw [abs_of_neg (by linarith)]; linarith
      have hB : B ≤ |B| := le_abs_self B
      nlinarith
    · rw [lqLoss_def, Real.rpow_two]
      have h1 : 1 ≤ R := le_max_left 1 (|B| + 1)
      have h2 : |B| + 1 ≤ R := le_max_right 1 (|B| + 1)
      have hu_abs : R ≤ |u| := by rw [abs_of_pos (by linarith)]; linarith
      have hB : B ≤ |B| := le_abs_self B
      nlinarith
  have hnonneg : ∀ u, 0 ≤ lqLoss 2 u := fun u ↦ by
    rw [lqLoss_def]
    exact Real.rpow_nonneg (abs_nonneg u) 2
  obtain ⟨βhat, hM⟩ := exists_mEstimate_of_coercive (convexOn_lqLoss one_le_two)
    hnonneg hcoerc cyclicBasisDesign
    (linearModelResponse cyclicBasisDesign β₀ dyadicHeavyError)
  have hcons := strongConsistency_mEstimate (Δ := 1) (C₀ := 4) (C₁ := 2) (n₀ := 2)
    zero_lt_one (by norm_num) zero_lt_two hsub hosc hasScoreRegularity_dyadicHeavy_lq2
    designGram_cyclicBasisDesign_two_posDef (hasLeverageDecay_cyclicBasisDesign le_rfl)
    iIndepFun_dyadicHeavyError identDistrib_dyadicHeavyError hM
  refine ⟨hsub, hosc, hasScoreRegularity_dyadicHeavy_lq2, designGram_cyclicBasisDesign_two_posDef,
    hasLeverageDecay_cyclicBasisDesign le_rfl, iIndepFun_dyadicHeavyError,
    identDistrib_dyadicHeavyError, ?_, ⟨βhat, hM, hcons⟩⟩
  rintro ⟨q, hq1, hq_int⟩
  exact not_integrable_rpow_dyadicHeavy_lq2 hq1 hq_int

end HeavyTailRemarkSeparation

end Papers.arxiv_1505_07178
