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

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.PosDef

/-!
# Linear Model M-Estimation Setup, Loss Examples, and Regularity Conditions (`arXiv:1505.07178v1`)

Foundational definitions, canonical M-estimator loss examples, and regularity conditions for the
Wang–Hu linear regression M-estimation paper (`main.tex`, `arXiv:1505.07178v1`, lines 42–63). Note
that `ℕ`-indexed design vectors `x` and errors `e` use `0`-based indexing (`0, ..., n - 1`),
corresponding to `1, ..., n` in the source.

## Main declarations

- `Papers.arxiv_1505_07178.linearModelResponse`,
  `Papers.arxiv_1505_07178.designGram`,
  `Papers.arxiv_1505_07178.leverageMax`,
  `Papers.arxiv_1505_07178.mEstimateObjective`,
  `Papers.arxiv_1505_07178.IsMEstimate`: linear regression model `(1)`, design Gram matrix
  `S_n = ∑_{i < n} x_i x_i'`, maximal leverage `d_n = max_{i < n} x_i' S_n⁻¹ x_i`, and convex
  M-estimate optimality `(2)` on `EuclideanSpace ℝ (Fin p)`.
- `Papers.arxiv_1505_07178.HasSubgradientBetween`,
  `Papers.arxiv_1505_07178.HasOscillationBound`,
  `Papers.arxiv_1505_07178.HasScoreRegularity`,
  `Papers.arxiv_1505_07178.HasLeverageDecay`: convex right/left-derivative selector
  `ψ_- ≤ ψ ≤ ψ_+`, local oscillation condition `(3)`, zero-mean and local-coercivity score
  condition `(4)`, and leverage decay rate `d_n = O(n^{-δ})`.
- `Papers.arxiv_1505_07178.huberLoss`,
  `Papers.arxiv_1505_07178.huberScore`,
  `Papers.arxiv_1505_07178.lqLoss`,
  `Papers.arxiv_1505_07178.lqScore`,
  `Papers.arxiv_1505_07178.quantileLoss`,
  `Papers.arxiv_1505_07178.quantileScore`,
  `Papers.arxiv_1505_07178.ladLoss`: Huber, `L^q` (`1 ≤ q ≤ 2`), and quantile (including LAD at
  `α = 1/2`) loss examples with convexity, subgradient, and oscillation proofs.

## Source correspondence

- `main.tex` (`arXiv:1505.07178v1`), lines 42–63: equations `(1)`, `(2)`, `(3)`, `(4)`,
  `d_n = O(n^{-δ})`, and Huber / `L^q` / regression-quantile / LAD examples.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_1505_07178

section LinearModelDefs

variable {p : ℕ} {Ω : Type*}

/-- Linear regression model response `Y_i = ⟪x_i, β₀⟫ + e_i`. -/
noncomputable def linearModelResponse (x : ℕ → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (e : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ⟪x i, β₀⟫_ℝ + e i ω

lemma linearModelResponse_def (x : ℕ → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (e : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    linearModelResponse x β₀ e i ω = ⟪x i, β₀⟫_ℝ + e i ω := by
  rfl

/-- Design Gram matrix `S_n = ∑_{i < n} x_i x_i'`. -/
def designGram (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp

lemma designGram_def (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    designGram x n = ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp := by
  rfl

@[simp, grind =]
lemma designGram_zero (x : ℕ → EuclideanSpace ℝ (Fin p)) : designGram x 0 = 0 := by
  simp [designGram_def]

lemma designGram_succ (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    designGram x (n + 1) = designGram x n + Matrix.vecMulVec (x n).ofLp (x n).ofLp := by
  simp [designGram_def, Finset.sum_range_succ]

lemma designGram_posSemidef (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    (designGram x n).PosSemidef := by
  classical
  let X : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ x i j
  have hgram : gramMatrix X = designGram x n := by
    ext j k
    simp only [gramMatrix_apply, designGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.of_apply, X]
    exact Fin.sum_univ_eq_sum_range (fun c ↦ (x c).ofLp j * (x c).ofLp k) n
  rw [← hgram]
  exact gramMatrix_posSemidef X

lemma designGram_isSymm (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    (designGram x n).IsSymm :=
  (designGram_posSemidef x n).isHermitian

lemma designGram_sub_posSemidef {x : ℕ → EuclideanSpace ℝ (Fin p)} {m n : ℕ} (hmn : m ≤ n) :
    (designGram x n - designGram x m).PosSemidef := by
  have hdiff : designGram x n - designGram x m =
      ∑ i ∈ Finset.Ico m n, Matrix.vecMulVec (x i).ofLp (x i).ofLp := by
    simp only [designGram_def]
    rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
  rw [hdiff]
  refine Matrix.posSemidef_sum (Finset.Ico m n) fun i _ ↦ ?_
  simpa using Matrix.posSemidef_vecMulVec_self_star (x i).ofLp

lemma designGram_posDef_of_le {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ n : ℕ}
    (hn₀ : (designGram x n₀).PosDef) (hn : n₀ ≤ n) :
    (designGram x n).PosDef := by
  have hsum : designGram x n = designGram x n₀ + (designGram x n - designGram x n₀) := by
    abel
  rw [hsum]
  exact hn₀.add_posSemidef (designGram_sub_posSemidef hn)

lemma designGram_posDef_pos {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ} [NeZero p]
    (hn : (designGram x n).PosDef) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exfalso
    have h0 : (0 : Matrix (Fin p) (Fin p) ℝ).PosDef := designGram_zero x ▸ hn
    have hdot := h0.dotProduct_mulVec_pos (x := Pi.single (0 : Fin p) 1) (by
      intro h
      have := congrFun h 0
      simp at this)
    simp at hdot
  · exact hpos

/-- Maximal leverage `d_n = max_{i < n} x_i' S_n⁻¹ x_i` (totalized to `0` at `n = 0`). -/
noncomputable def leverageMax (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) : ℝ :=
  sSup ((fun i ↦ ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ) '' {i | i < n})

lemma leverageMax_def (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    leverageMax x n =
      sSup ((fun i ↦ ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ) '' {i | i < n}) := by
  rfl

lemma inner_inv_designGram_le_leverageMax {x : ℕ → EuclideanSpace ℝ (Fin p)} {n i : ℕ}
    (hi : i < n) :
    ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ ≤ leverageMax x n := by
  rw [leverageMax_def]
  have hbdd : BddAbove
      ((fun k ↦ ⟪x k, (designGram x n)⁻¹.toEuclideanLin (x k)⟫_ℝ) '' {k | k < n}) :=
    ((Set.finite_lt_nat n).image _).bddAbove
  exact le_csSup hbdd ⟨i, hi, rfl⟩

lemma leverageMax_eq_sup' {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ} (hn : 0 < n) :
    leverageMax x n =
      (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩
        (fun i ↦ ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ) := by
  rw [leverageMax_def]
  set f : ℕ → ℝ := fun i ↦ ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ
  have himg : f '' {i | i < n} = ((Finset.range n).image f : Set ℝ) := by
    ext y
    simp
  rw [himg]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨f 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_range.mpr hn))⟩
    · rintro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, hi, rfl⟩
      exact Finset.le_sup' f hi
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    exact le_csSup (Finset.finite_toSet _).bddAbove
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hi))

/-- M-estimate objective `∑_{i < n} ρ(Y_i - ⟪x_i, β⟫)`. -/
noncomputable def mEstimateObjective (ρ : ℝ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i ∈ Finset.range n, ρ (Y i ω - ⟪x i, β⟫_ℝ)

lemma mEstimateObjective_def (ρ : ℝ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (β : EuclideanSpace ℝ (Fin p)) :
    mEstimateObjective ρ x Y n ω β = ∑ i ∈ Finset.range n, ρ (Y i ω - ⟪x i, β⟫_ℝ) := by
  rfl

/-- An estimator sequence `βhat` is an M-estimate sequence for loss `ρ` if each `βhat n ω`
minimizes `β ↦ ∑_{i < n} ρ(Y_i(ω) - ⟪x_i, β⟫)` globally over `ℝ^p`. -/
def IsMEstimate (ρ : ℝ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin p)) (Y : ℕ → Ω → ℝ)
    (βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ n ω, IsMinOn (mEstimateObjective ρ x Y n ω) Set.univ (βhat n ω)

lemma isMEstimate_def (ρ : ℝ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin p)) (Y : ℕ → Ω → ℝ)
    (βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p)) :
    IsMEstimate ρ x Y βhat ↔
      ∀ n ω, IsMinOn (mEstimateObjective ρ x Y n ω) Set.univ (βhat n ω) := by
  rfl

end LinearModelDefs

section RegularityPredicates

/-- `ψ` satisfies `ψ_-(u) ≤ ψ(u) ≤ ψ_+(u)` everywhere, where `ψ_-` and `ψ_+` are the left and
right derivatives of a convex loss function `ρ : ℝ → ℝ`. -/
def HasSubgradientBetween (ρ ψ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ ρ ∧
    ∀ u : ℝ, derivWithin ρ (Iio u) u ≤ ψ u ∧ ψ u ≤ derivWithin ρ (Ioi u) u

lemma hasSubgradientBetween_def (ρ ψ : ℝ → ℝ) :
    HasSubgradientBetween ρ ψ ↔
      ConvexOn ℝ Set.univ ρ ∧
        ∀ u : ℝ, derivWithin ρ (Iio u) u ≤ ψ u ∧ ψ u ≤ derivWithin ρ (Ioi u) u := by
  rfl

lemma HasSubgradientBetween.monotone {ρ ψ : ℝ → ℝ} (h : HasSubgradientBetween ρ ψ) :
    Monotone ψ := by
  intro u v huv
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hu : ψ u ≤ derivWithin ρ (Ioi u) u := (h.2 u).2
    have hv : derivWithin ρ (Iio v) v ≤ ψ v := (h.2 v).1
    have hs1 : derivWithin ρ (Ioi u) u ≤ slope ρ u v :=
      h.1.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ v) hlt
    have hs2 : slope ρ u v ≤ derivWithin ρ (Iio v) v :=
      h.1.slope_le_leftDeriv_of_mem_interior (mem_univ u) (by simp) hlt
    exact hu.trans (hs1.trans (hs2.trans hv))

/-- Local score oscillation condition: `ψ(u + h) - ψ(u) ≤ C₀` for `h ∈ (0, Δ)` and `u ∈ ℝ`. -/
def HasOscillationBound (ψ : ℝ → ℝ) (Δ C₀ : ℝ) : Prop :=
  ∀ u h : ℝ, 0 < h → h < Δ → ψ (u + h) - ψ u ≤ C₀

lemma hasOscillationBound_def (ψ : ℝ → ℝ) (Δ C₀ : ℝ) :
    HasOscillationBound ψ Δ C₀ ↔ ∀ u h : ℝ, 0 < h → h < Δ → ψ (u + h) - ψ u ≤ C₀ := by
  rfl

/-- Score regularity condition: `E ψ(e₁) = 0` and `|E ψ(e₁ + u)| ≥ C₁ |u|` for `|u| < Δ`. -/
def HasScoreRegularity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e₁ : Ω → ℝ) (ψ : ℝ → ℝ) (Δ C₁ : ℝ) : Prop :=
  (∫ ω, ψ (e₁ ω) ∂P = 0) ∧
    ∀ u : ℝ, |u| < Δ → C₁ * |u| ≤ |∫ ω, ψ (e₁ ω + u) ∂P|

lemma hasScoreRegularity_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e₁ : Ω → ℝ) (ψ : ℝ → ℝ) (Δ C₁ : ℝ) :
    HasScoreRegularity P e₁ ψ Δ C₁ ↔
      (∫ ω, ψ (e₁ ω) ∂P = 0) ∧
        ∀ u : ℝ, |u| < Δ → C₁ * |u| ≤ |∫ ω, ψ (e₁ ω + u) ∂P| := by
  rfl

/-- Leverage decay condition `d_n = O(n^{-δ})`: there exists `C₂ > 0` and `N₀` such that for
all `n ≥ N₀`, `d_n ≤ C₂ * n^{-δ}`. -/
def HasLeverageDecay {p : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin p)) (δ : ℝ) : Prop :=
  ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, leverageMax x n ≤ C₂ * (n : ℝ) ^ (-δ)

lemma hasLeverageDecay_def {p : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin p)) (δ : ℝ) :
    HasLeverageDecay x δ ↔
      ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, leverageMax x n ≤ C₂ * (n : ℝ) ^ (-δ) := by
  rfl

end RegularityPredicates

section CanonicalLossExamples

/-- Huber's loss function `ρ_c(x) = x^2 / 2` for `|x| ≤ c`, `c |x| - c^2 / 2` for `|x| > c`. -/
noncomputable def huberLoss (c x : ℝ) : ℝ :=
  if |x| ≤ c then x ^ 2 / 2 else c * |x| - c ^ 2 / 2

lemma huberLoss_def (c x : ℝ) :
    huberLoss c x = if |x| ≤ c then x ^ 2 / 2 else c * |x| - c ^ 2 / 2 := by
  rfl

/-- Huber score function `ψ_c(x) = max(-c, min(x, c))`. -/
def huberScore (c x : ℝ) : ℝ :=
  max (-c) (min x c)

lemma huberScore_def (c x : ℝ) : huberScore c x = max (-c) (min x c) := by
  rfl

lemma hasDerivAt_huberLoss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (huberLoss c) (huberScore c x) x := by
  have hscore_eq : ∀ t : ℝ, huberScore c t = if t < -c then -c else if t ≤ c then t else c := by
    intro t
    rw [huberScore_def]
    split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_left h2, max_eq_right (by linarith)]
    · rw [min_eq_right (not_le.mp h2).le, max_eq_right (by linarith)]
  have hasDeriv_of_left_right : ∀ {f : ℝ → ℝ} {f' a : ℝ},
      HasDerivWithinAt f f' (Iic a) a → HasDerivWithinAt f f' (Ici a) a →
      HasDerivAt f f' a := fun {f f' a} hl hr ↦ by
    have hu : Iic a ∪ Ici a = Set.univ := Set.Iic_union_Ici
    simpa [hu, hasDerivWithinAt_univ] using hl.union hr
  have hd_half_sq : ∀ a : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) a a := fun a ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * a ^ (2 - 1) * 1) a :=
      (hasDerivAt_id a).pow 2
    have hdiv := hpow.div_const 2
    have hval : ((2 : ℕ) : ℝ) * a ^ (2 - 1) * 1 / 2 = a := by ring
    rwa [hval] at hdiv
  by_cases hx1 : x < -c
  · have hlocal : huberLoss c =ᶠ[𝓝 x] fun t ↦ -c * t - c ^ 2 / 2 := by
      filter_upwards [eventually_lt_nhds hx1] with t ht
      rw [huberLoss_def]
      split_ifs with hle
      · exfalso
        have hlt : c < |t| := by rw [abs_of_nonpos (by linarith)]; linarith
        linarith
      · rw [abs_of_nonpos (by linarith)]
        ring
    have hd : HasDerivAt (fun t : ℝ ↦ -c * t - c ^ 2 / 2) (-c) x := by
      simpa using ((hasDerivAt_id x).const_mul (-c)).sub_const (c ^ 2 / 2)
    rw [hscore_eq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
    exact hd.congr_of_eventuallyEq hlocal
  · push Not at hx1
    by_cases hx2 : x < c
    · by_cases hx1' : -c < x
      · have hlocal : huberLoss c =ᶠ[𝓝 x] fun t ↦ t ^ 2 / 2 := by
          filter_upwards [Ioo_mem_nhds hx1' hx2] with t ht
          rw [huberLoss_def]
          split_ifs with hle
          · rfl
          · exact absurd (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) hle
        rw [hscore_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx1),
          ite_eq_left_iff.mpr fun h ↦ absurd hx2.le h]
        exact (hd_half_sq x).congr_of_eventuallyEq hlocal
      · have hxeq : x = -c := le_antisymm (not_lt.mp hx1') hx1
        subst x
        have hl : HasDerivWithinAt (huberLoss c) (-c) (Iic (-c)) (-c) := by
          have hd : HasDerivAt (fun t : ℝ ↦ -c * t - c ^ 2 / 2) (-c) (-c) := by
            simpa using ((hasDerivAt_id (-c)).const_mul (-c)).sub_const (c ^ 2 / 2)
          refine hd.hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_) (mem_Iic.mpr le_rfl)
          rcases eq_or_lt_of_le (mem_Iic.mp ht) with rfl | hlt
          · rw [huberLoss_def]
            split_ifs with hle
            · ring
            · exfalso; apply hle; simp [abs_of_pos hc]
          · rw [huberLoss_def]
            split_ifs with hle
            · exfalso
              have hlt' : c < |t| := by rw [abs_of_nonpos (by linarith)]; linarith
              linarith
            · rw [abs_of_nonpos (by linarith)]
              ring
        have hr : HasDerivWithinAt (huberLoss c) (-c) (Ici (-c)) (-c) := by
          refine (hd_half_sq (-c)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
            (mem_Ici.mpr le_rfl)
          filter_upwards [Ico_mem_nhdsGE (by linarith : -c < c)] with t ht
          rw [huberLoss_def]
          split_ifs with hle
          · rfl
          · exact absurd (abs_le.mpr ⟨ht.1, ht.2.le⟩) hle
        rw [hscore_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -c ≤ c) h]
        exact hasDeriv_of_left_right hl hr
    · push Not at hx2
      by_cases hx2' : c < x
      · have hlocal : huberLoss c =ᶠ[𝓝 x] fun t ↦ c * t - c ^ 2 / 2 := by
          filter_upwards [eventually_gt_nhds hx2'] with t ht
          rw [huberLoss_def]
          split_ifs with hle
          · exfalso
            have hlt : c < |t| := lt_of_lt_of_le ht (le_abs_self t)
            linarith
          · rw [abs_of_pos (by linarith)]
        have hd : HasDerivAt (fun t : ℝ ↦ c * t - c ^ 2 / 2) c x := by
          simpa using ((hasDerivAt_id x).const_mul c).sub_const (c ^ 2 / 2)
        rw [hscore_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx2')]
        exact hd.congr_of_eventuallyEq hlocal
      · have hxeq : x = c := le_antisymm (not_lt.mp hx2') hx2
        subst x
        have hl : HasDerivWithinAt (huberLoss c) c (Iic c) c := by
          refine (hd_half_sq c).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
            (mem_Iic.mpr le_rfl)
          filter_upwards [Ioc_mem_nhdsLE (by linarith : -c < c)] with t ht
          rw [huberLoss_def]
          split_ifs with hle
          · rfl
          · exact absurd (abs_le.mpr ⟨ht.1.le, ht.2⟩) hle
        have hr : HasDerivWithinAt (huberLoss c) c (Ici c) c := by
          have hd : HasDerivAt (fun t : ℝ ↦ c * t - c ^ 2 / 2) c c := by
            simpa using ((hasDerivAt_id c).const_mul c).sub_const (c ^ 2 / 2)
          refine hd.hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_) (mem_Ici.mpr le_rfl)
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
          · rw [huberLoss_def]
            split_ifs with hle
            · ring
            · exfalso; apply hle; simp [abs_of_pos hc]
          · rw [huberLoss_def]
            split_ifs with hle
            · exfalso
              have hlt' : c < |t| := lt_of_lt_of_le hlt (le_abs_self t)
              linarith
            · rw [abs_of_pos (by linarith)]
        rw [hscore_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        exact hasDeriv_of_left_right hl hr

lemma convexOn_huberLoss {c : ℝ} (hc : 0 < c) : ConvexOn ℝ Set.univ (huberLoss c) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun x ↦ (hasDerivAt_huberLoss hc x).differentiableAt) ?_
  have hderiv : deriv (huberLoss c) = huberScore c := by
    ext x
    exact (hasDerivAt_huberLoss hc x).deriv
  rw [hderiv]
  intro x y hxy
  exact max_le_max_left (-c) (min_le_min_right c hxy)

lemma hasSubgradientBetween_huberLoss {c : ℝ} (hc : 0 < c) :
    HasSubgradientBetween (huberLoss c) (huberScore c) := by
  refine ⟨convexOn_huberLoss hc, fun u ↦ ?_⟩
  have hd := hasDerivAt_huberLoss hc u
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio u),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)]
  exact ⟨le_rfl, le_rfl⟩

/-- `L^q` regression loss function `ρ_q(x) = |x|^q` for `1 ≤ q ≤ 2`. -/
noncomputable def lqLoss (q x : ℝ) : ℝ := |x| ^ q

lemma lqLoss_def (q x : ℝ) : lqLoss q x = |x| ^ q := by rfl

/-- Right-side subgradient selector `ψ_q(x)` of `|x|^q` for `1 ≤ q ≤ 2`: `q * sign(x) * |x|^{q-1}`
for `x ≠ 0` (and `1` at `x = 0` when `q = 1`, `0` at `x = 0` when `q > 1`). -/
noncomputable def lqScore (q x : ℝ) : ℝ :=
  if x = 0 then (if q = 1 then 1 else 0)
  else if 0 < x then q * x ^ (q - 1) else -q * (-x) ^ (q - 1)

lemma lqScore_def (q x : ℝ) :
    lqScore q x =
      if x = 0 then (if q = 1 then 1 else 0)
      else if 0 < x then q * x ^ (q - 1) else -q * (-x) ^ (q - 1) := by
  rfl

lemma convexOn_lqLoss {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ Set.univ (lqLoss q) := by
  have h2 : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_rpow hq
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h_le : |a • x + b • y| ≤ a * |x| + b * |y| := by
    simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)
  have hpow1 : |a • x + b • y| ^ q ≤ (a * |x| + b * |y|) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) h_le (by linarith)
  have hpow2 : (a * |x| + b * |y|) ^ q ≤ a * |x| ^ q + b * |y| ^ q :=
    h2.2 (abs_nonneg x) (abs_nonneg y) ha hb hab
  simpa only [lqLoss_def, smul_eq_mul] using hpow1.trans hpow2

lemma hasSubgradientBetween_lqLoss {q : ℝ} (hq : 1 ≤ q) :
    HasSubgradientBetween (lqLoss q) (lqScore q) := by
  refine ⟨convexOn_lqLoss hq, fun u ↦ ?_⟩
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hlocal : lqLoss q =ᶠ[𝓝 u] fun t ↦ (-t) ^ q := by
      filter_upwards [eventually_lt_nhds hu] with t ht
      rw [lqLoss_def, abs_of_neg ht]
    have hd_raw : HasDerivAt (fun t : ℝ ↦ (-t) ^ q) (-q * (-u) ^ (q - 1)) u := by
      have hneg := (hasDerivAt_id u).neg
      have hpow := Real.hasDerivAt_rpow_const (p := q) (x := -u) (Or.inl (by linarith))
      have hcomp : HasDerivAt (fun t : ℝ ↦ (-t) ^ q) (q * (-u) ^ (q - 1) * (-1)) u :=
        hpow.comp u hneg
      have hval : q * (-u) ^ (q - 1) * (-1) = -q * (-u) ^ (q - 1) := by ring
      rwa [hval] at hcomp
    have hd := hd_raw.congr_of_eventuallyEq hlocal
    have hscore : lqScore q u = -q * (-u) ^ (q - 1) := by
      simp [lqScore_def, hu.ne, not_lt.mpr hu.le]
    rw [hscore, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio u),
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)]
    exact ⟨le_rfl, le_rfl⟩
  · rcases hq.eq_or_lt with rfl | hq1
    · have h_eq : lqLoss 1 = abs := by
        ext t
        simp [lqLoss_def]
      have hl : HasDerivWithinAt (lqLoss 1) (-1) (Iio 0) 0 := by
        rw [h_eq]
        refine (((hasDerivAt_id (0 : ℝ)).neg).hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_)
          (mem_Iic.mpr le_rfl)).mono Iio_subset_Iic_self
        exact abs_of_nonpos (mem_Iic.mp ht)
      have hr : HasDerivWithinAt (lqLoss 1) 1 (Ioi 0) 0 := by
        rw [h_eq]
        refine ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_)
          (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
        exact abs_of_nonneg (mem_Ici.mp ht)
      rw [hl.derivWithin (uniqueDiffWithinAt_Iio 0), hr.derivWithin (uniqueDiffWithinAt_Ioi 0)]
      simp [lqScore_def]
    · have h0 : HasDerivAt (lqLoss q) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hslope : ∀ t : ℝ, t ≠ 0 →
            |slope (lqLoss q) 0 t| = |t| ^ (q - 1) := by
          intro t ht
          rw [slope_def_field, lqLoss_def, lqLoss_def, abs_zero, Real.zero_rpow (by linarith),
            sub_zero, sub_zero, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
          have hpow : |t| ^ q = |t| * |t| ^ (q - 1) := by
            conv_lhs => rw [show q = 1 + (q - 1) by ring]
            rw [Real.rpow_add (abs_pos.mpr ht), Real.rpow_one]
          rw [hpow, mul_div_cancel_left₀ _ (abs_pos.mpr ht).ne']
        have htend_abs : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
          have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (q - 1))) :=
            (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ q - 1)).tendsto 0
          have h0' : |(0 : ℝ)| ^ (q - 1) = 0 := by
            simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
          rw [h0'] at ht0
          exact ht0.mono_left nhdsWithin_le_nhds
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine htend_abs.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hslope t ht).symm
      have hscore : lqScore q 0 = 0 := by simp [lqScore_def, hq1.ne']
      rw [hscore, h0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0),
        h0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)]
      exact ⟨le_rfl, le_rfl⟩
  · have hlocal : lqLoss q =ᶠ[𝓝 u] fun t ↦ t ^ q := by
      filter_upwards [eventually_gt_nhds hu] with t ht
      rw [lqLoss_def, abs_of_pos ht]
    have hd_raw : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * u ^ (q - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hd := hd_raw.congr_of_eventuallyEq hlocal
    have hscore : lqScore q u = q * u ^ (q - 1) := by
      simp [lqScore_def, hu.ne', hu]
    rw [hscore, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio u),
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)]
    exact ⟨le_rfl, le_rfl⟩

/-- Regression quantile check loss `ρ_α(x) = α x_+ + (1 - α) (-x)_+` for `0 < α < 1`. -/
def quantileLoss (α x : ℝ) : ℝ :=
  α * max x 0 + (1 - α) * max (-x) 0

lemma quantileLoss_def (α x : ℝ) :
    quantileLoss α x = α * max x 0 + (1 - α) * max (-x) 0 := by
  rfl

/-- Right-continuous quantile score `ψ_α(x) = α` for `x ≥ 0` and `α - 1` for `x < 0`. -/
noncomputable def quantileScore (α x : ℝ) : ℝ :=
  if 0 ≤ x then α else α - 1

lemma quantileScore_def (α x : ℝ) :
    quantileScore α x = if 0 ≤ x then α else α - 1 := by
  rfl

/-- Least absolute deviation (LAD) loss `|x| / 2`, corresponding to `α = 1 / 2`. -/
noncomputable def ladLoss (x : ℝ) : ℝ :=
  quantileLoss (1 / 2) x

lemma ladLoss_eq_half_abs (x : ℝ) : ladLoss x = |x| / 2 := by
  rw [ladLoss, quantileLoss_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]
    ring
  · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]
    ring

lemma convexOn_quantileLoss {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ConvexOn ℝ Set.univ (quantileLoss α) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max x 0) :=
    ConvexOn.sup (convexOn_id convex_univ) (convexOn_const 0 convex_univ)
  have hneg : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      linarith⟩
  have h2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (-x) 0) :=
    ConvexOn.sup hneg (convexOn_const 0 convex_univ)
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1' := h1.2 hx hy ha hb hab
  have h2' := h2.2 hx hy ha hb hab
  simp only [quantileLoss_def, smul_eq_mul] at h1' h2' ⊢
  nlinarith [sub_nonneg.mpr hα1]

lemma hasSubgradientBetween_quantileLoss {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    HasSubgradientBetween (quantileLoss α) (quantileScore α) := by
  refine ⟨convexOn_quantileLoss hα0 hα1, fun u ↦ ?_⟩
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hlocal : quantileLoss α =ᶠ[𝓝 u] fun t ↦ (α - 1) * t := by
      filter_upwards [eventually_lt_nhds hu] with t ht
      rw [quantileLoss_def, max_eq_right ht.le, max_eq_left (by linarith)]
      ring
    have hd : HasDerivAt (quantileLoss α) (α - 1) u := by
      have hd0 : HasDerivAt (fun t : ℝ ↦ (α - 1) * t) (α - 1) u := by
        simpa using (hasDerivAt_id u).const_mul (α - 1)
      exact hd0.congr_of_eventuallyEq hlocal
    have hscore : quantileScore α u = α - 1 := by simp [quantileScore_def, not_le.mpr hu]
    rw [hscore, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio u),
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)]
    exact ⟨le_rfl, le_rfl⟩
  · have hl : HasDerivWithinAt (quantileLoss α) (α - 1) (Iio 0) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (α - 1) * t) (α - 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (α - 1)
      refine (hd.hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_) (mem_Iic.mpr le_rfl)).mono
        Iio_subset_Iic_self
      have ht0 : t ≤ 0 := mem_Iic.mp ht
      rw [quantileLoss_def, max_eq_right ht0, max_eq_left (by linarith)]
      ring
    have hr : HasDerivWithinAt (quantileLoss α) α (Ioi 0) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ α * t) α 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
      refine (hd.hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_) (mem_Ici.mpr le_rfl)).mono
        Ioi_subset_Ici_self
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      rw [quantileLoss_def, max_eq_left ht0, max_eq_right (by linarith)]
      ring
    rw [hl.derivWithin (uniqueDiffWithinAt_Iio 0), hr.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    simp [quantileScore_def]
  · have hlocal : quantileLoss α =ᶠ[𝓝 u] fun t ↦ α * t := by
      filter_upwards [eventually_gt_nhds hu] with t ht
      rw [quantileLoss_def, max_eq_left ht.le, max_eq_right (by linarith)]
      ring
    have hd : HasDerivAt (quantileLoss α) α u := by
      have hd0 : HasDerivAt (fun t : ℝ ↦ α * t) α u := by
        simpa using (hasDerivAt_id u).const_mul α
      exact hd0.congr_of_eventuallyEq hlocal
    have hscore : quantileScore α u = α := by simp [quantileScore_def, hu.le]
    rw [hscore, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio u),
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)]
    exact ⟨le_rfl, le_rfl⟩

lemma ladLoss_def (x : ℝ) : ladLoss x = quantileLoss (1 / 2) x := by rfl

lemma hasOscillationBound_huberScore {c Δ : ℝ} (hc : 0 ≤ c) :
    HasOscillationBound (huberScore c) Δ (2 * c) := by
  intro u h _ _
  have hbound : ∀ t : ℝ, -c ≤ huberScore c t ∧ huberScore c t ≤ c := fun t ↦ by
    rw [huberScore_def]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  linarith [hbound (u + h), hbound u]

lemma hasOscillationBound_quantileScore (α Δ : ℝ) :
    HasOscillationBound (quantileScore α) Δ 1 := by
  intro u h _ _
  rw [quantileScore_def, quantileScore_def]
  split_ifs <;> linarith

lemma hasOscillationBound_lqScore {q Δ : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hΔ : 0 < Δ) :
    HasOscillationBound (lqScore q) Δ (2 * q * Δ ^ (q - 1)) := by
  intro u h hh0 hhΔ
  have hr0 : 0 ≤ q - 1 := by linarith
  have hr1 : q - 1 ≤ 1 := by linarith
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ b →
      b ^ (q - 1) - a ^ (q - 1) ≤ (b - a) ^ (q - 1) := by
    intro a b ha hb hab
    have hle : b ^ (q - 1) ≤ a ^ (q - 1) + (b - a) ^ (q - 1) := by
      have h1 := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hr0 hr1
      simpa [add_sub_cancel] using h1
    linarith
  have hpow_le : h ^ (q - 1) ≤ Δ ^ (q - 1) :=
    Real.rpow_le_rpow hh0.le hhΔ.le hr0
  have hΔ_nn : 0 ≤ Δ ^ (q - 1) := Real.rpow_nonneg hΔ.le _
  have hq_nn : 0 ≤ q := by linarith
  have hlq_nonneg : ∀ t : ℝ, 0 ≤ t → lqScore q t ≤ q * t ^ (q - 1) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rcases hq1.eq_or_lt with rfl | hq_lt
      · simp [lqScore_def]
      · simp [lqScore_def, hq_lt.ne', Real.zero_rpow (by linarith : q - 1 ≠ 0)]
    · simp [lqScore_def, ht_pos.ne', ht_pos]
  have hlq_ge_nonneg : ∀ t : ℝ, 0 ≤ t → q * t ^ (q - 1) ≤ lqScore q t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rcases hq1.eq_or_lt with rfl | hq_lt
      · simp [lqScore_def]
      · simp [lqScore_def, hq_lt.ne', Real.zero_rpow (by linarith : q - 1 ≠ 0)]
    · simp [lqScore_def, ht_pos.ne', ht_pos]
  have hlq_neg : ∀ t : ℝ, t < 0 → lqScore q t = -q * (-t) ^ (q - 1) := fun t ht ↦ by
    simp [lqScore_def, ht.ne, not_lt.mpr ht.le]
  have h_zero_le : lqScore q 0 ≤ q * Δ ^ (q - 1) := by
    rcases hq1.eq_or_lt with rfl | hq_lt
    · simp [lqScore_def]
    · have h0 : lqScore q 0 = 0 := by simp [lqScore_def, hq_lt.ne']
      rw [h0]
      positivity
  have h_zero_ge : 0 ≤ lqScore q 0 := by
    rcases hq1.eq_or_lt with rfl | hq_lt
    · simp [lqScore_def]
    · simp [lqScore_def, hq_lt.ne']
  rcases le_total 0 u with hu | hu
  · have h1 := hlq_nonneg (u + h) (by linarith)
    have h2 := hlq_ge_nonneg u hu
    have h3 := hsub hu (by linarith) (by linarith : u ≤ u + h)
    calc lqScore q (u + h) - lqScore q u
        ≤ q * (u + h) ^ (q - 1) - q * u ^ (q - 1) := by linarith
      _ = q * ((u + h) ^ (q - 1) - u ^ (q - 1)) := by ring
      _ ≤ q * (u + h - u) ^ (q - 1) := mul_le_mul_of_nonneg_left h3 hq_nn
      _ = q * h ^ (q - 1) := by ring_nf
      _ ≤ q * Δ ^ (q - 1) := mul_le_mul_of_nonneg_left hpow_le hq_nn
      _ ≤ 2 * q * Δ ^ (q - 1) := by linarith [mul_nonneg hq_nn hΔ_nn]
  · rcases le_total 0 (u + h) with huh | huh
    · have h1 := hlq_nonneg (u + h) huh
      have h2 : (u + h) ^ (q - 1) ≤ Δ ^ (q - 1) :=
        Real.rpow_le_rpow huh (by linarith) hr0
      rcases hu.eq_or_lt with rfl | hu_lt
      · calc lqScore q (0 + h) - lqScore q 0
            ≤ q * (0 + h) ^ (q - 1) - 0 := by linarith
          _ ≤ q * Δ ^ (q - 1) := by simpa using mul_le_mul_of_nonneg_left h2 hq_nn
          _ ≤ 2 * q * Δ ^ (q - 1) := by linarith [mul_nonneg hq_nn hΔ_nn]
      · rw [hlq_neg u hu_lt]
        have h3 : (-u) ^ (q - 1) ≤ Δ ^ (q - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hr0
        calc lqScore q (u + h) - -q * (-u) ^ (q - 1)
            ≤ q * (u + h) ^ (q - 1) + q * (-u) ^ (q - 1) := by linarith
          _ ≤ q * Δ ^ (q - 1) + q * Δ ^ (q - 1) := by gcongr
          _ = 2 * q * Δ ^ (q - 1) := by ring
    · have hu_lt : u < 0 := by linarith
      rw [hlq_neg u hu_lt]
      rcases huh.eq_or_lt with huh0 | huh_lt
      · have h3 : (-u) ^ (q - 1) ≤ Δ ^ (q - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hr0
        rw [huh0]
        calc lqScore q 0 - -q * (-u) ^ (q - 1)
            = lqScore q 0 + q * (-u) ^ (q - 1) := by ring
          _ ≤ q * Δ ^ (q - 1) + q * Δ ^ (q - 1) := by gcongr
          _ = 2 * q * Δ ^ (q - 1) := by ring
      · rw [hlq_neg (u + h) huh_lt]
        have h4 := hsub (by linarith : 0 ≤ -(u + h)) (by linarith : 0 ≤ -u) (by linarith)
        calc -q * (-(u + h)) ^ (q - 1) - -q * (-u) ^ (q - 1)
            = q * ((-u) ^ (q - 1) - (-(u + h)) ^ (q - 1)) := by ring
          _ ≤ q * (-u - -(u + h)) ^ (q - 1) := mul_le_mul_of_nonneg_left h4 hq_nn
          _ = q * h ^ (q - 1) := by ring_nf
          _ ≤ q * Δ ^ (q - 1) := mul_le_mul_of_nonneg_left hpow_le hq_nn
          _ ≤ 2 * q * Δ ^ (q - 1) := by linarith [mul_nonneg hq_nn hΔ_nn]

end CanonicalLossExamples

end Papers.arxiv_1505_07178
