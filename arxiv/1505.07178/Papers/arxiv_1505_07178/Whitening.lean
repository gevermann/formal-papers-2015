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

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_1505_07178.Lemmas

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Whitened Design Vectors, Convexity Radius Reduction, and Chen–Zhao Spectral Rate
(`arXiv:1505.07178v1`)

Algebraic and spectral whitening infrastructure for `main.tex` (`arXiv:1505.07178v1`, Appendix,
lines 91–115, 245–269):
- Whitened design vectors `x_{ni} = S_n^{-1/2} x_i` (`whitenedDesign`), satisfying
  `‖x_{ni}‖^2 = x_i' S_n⁻¹ x_i ≤ d_n`, `∑_{i < n} ⟪x_{ni}, u⟫^2 = ‖u‖^2`, and
  `⟪x_i, S_n^{-1/2} v⟫ = ⟪x_{ni}, v⟫`.
- Convexity reduction from a strict positive lower bound on the `S_n^{1/2}`-sphere of radius
  `c_n` to `‖S_n^{1/2} (βhat_n - β₀)‖ ≤ c_n` (`norm_sqrt_sub_le_of_sphere_pos`).
- Chen–Zhao spectral trace bound (`main.tex:260–268`): for `M = n₀ ≤ n`,
  `μ(S_n⁻¹) * ζ(S_{n₀}) ≤ tr(S_n⁻¹ * S_{n₀}) = ∑_{i < n₀} x_i' S_n⁻¹ x_i ≤ n₀ * d_n`, giving
  `‖v‖^2 ≤ (n₀ / ζ(S_{n₀})) * d_n * ‖S_n^{1/2} v‖^2` and
  `‖v‖ ≤ √(n₀ * C₂ / ζ(S_{n₀})) * n^{-δ/2} * ‖S_n^{1/2} v‖`
  (`eigenvalues₀_zero_inv_designGram_mul_le`, `norm_le_const_mul_rpow_norm_sqrt_designGram`).

## Main declarations

- `Papers.arxiv_1505_07178.whitenedDesign`,
  `Papers.arxiv_1505_07178.norm_sq_whitenedDesign`,
  `Papers.arxiv_1505_07178.norm_whitenedDesign_le_sqrt_leverageMax`,
  `Papers.arxiv_1505_07178.sum_inner_whitenedDesign_sq`,
  `Papers.arxiv_1505_07178.inner_inv_sqrt_designGram`: whitened design vectors and exact
  quadratic / leverage identities (`main.tex:91–104`, Eqs. `(A.1)`–`(A.3)`).
- `Papers.arxiv_1505_07178.mEstimateObjective_sub_eq_sum_intervalIntegral_add_linear`,
  `Papers.arxiv_1505_07178.norm_sqrt_sub_le_of_sphere_pos`: objective increment identity in
  whitened coordinates and global convex-minimizer confinement inside
  `{β | ‖S_n^{1/2}(β - β₀)‖ ≤ c_n}` from positivity on the boundary sphere
  (`main.tex:105–115, 245–254`).
- `Papers.arxiv_1505_07178.trace_inv_designGram_mul_le`,
  `Papers.arxiv_1505_07178.eigenvalues₀_zero_inv_designGram_mul_le`,
  `Papers.arxiv_1505_07178.norm_sq_le_div_eigenvalues₀_last_mul_leverageMax`,
  `Papers.arxiv_1505_07178.norm_le_const_mul_rpow_norm_sqrt_designGram`: Chen–Zhao (1995) trace
  and Rayleigh quotient bounds (`main.tex:256–268`).

## Source correspondence

- `main.tex` (`arXiv:1505.07178v1`), Appendix lines 91–115 and 245–269.

## Formalization notes

- `main.tex:262–265`: the LHS on `main.tex:262` writes `ζ(S_M) (ζ(S_M))⁻¹ ≤ ζ(S_M) tr(S_n⁻¹)`, a
  minor typo for `μ(S_n⁻¹) ζ(S_M) ≤ tr(S_n⁻¹ S_M)` (direct specialization of `tr(AB) ≥ μ(A) ζ(B)`
  on `main.tex:258` to `A = S_n⁻¹`, `B = S_M`); the RHS `tr(S_n⁻¹ S_M) ≤ M d_n ≤ M C₂ n⁻¹` and
  conclusion `‖βhat_n‖ ≤ C₅ n^{-1/2} ‖S_n^{1/2} βhat_n‖` with `C₅ = √(n₀ C₂ / ζ(S_{n₀}))` follow
  cleanly.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1505_07178

section WhitenedDesign

variable {p : ℕ}

/-- Whitened design vector `x_{ni} = (CFC.sqrt S_n)⁻¹ x_i` (`main.tex:91`). -/
noncomputable def whitenedDesign (x : ℕ → EuclideanSpace ℝ (Fin p)) (n i : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin (x i)

lemma whitenedDesign_def (x : ℕ → EuclideanSpace ℝ (Fin p)) (n i : ℕ) :
    whitenedDesign x n i = (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin (x i) := by
  rfl

private lemma isHermitian_sqrt_designGram (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    (CFC.sqrt (designGram x n)).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (designGram x n))).isHermitian

private lemma isHermitian_inv_sqrt_designGram (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    ((CFC.sqrt (designGram x n))⁻¹).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (designGram x n))).inv.isHermitian

private lemma inv_sqrt_mul_inv_sqrt_designGram {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ}
    (hS : (designGram x n).PosDef) :
    (CFC.sqrt (designGram x n))⁻¹ * (CFC.sqrt (designGram x n))⁻¹ = (designGram x n)⁻¹ := by
  rw [Matrix.PosSemidef.inv_sqrt hS.posSemidef]
  exact CFC.sqrt_mul_sqrt_self (designGram x n)⁻¹ hS.inv.posSemidef.nonneg

private lemma sqrt_mul_inv_sqrt_designGram {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ}
    (hS : (designGram x n).PosDef) :
    CFC.sqrt (designGram x n) * (CFC.sqrt (designGram x n))⁻¹ = 1 ∧
      (CFC.sqrt (designGram x n))⁻¹ * CFC.sqrt (designGram x n) = 1 := by
  have hdet : IsUnit (CFC.sqrt (designGram x n)).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (hS.isStrictlyPositive.isUnit_cfcSqrt (designGram x n))
  exact ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩

/-- Under positive definiteness of `S_n`, `(CFC.sqrt S_n)⁻¹ (CFC.sqrt S_n v) = v`. -/
theorem inv_sqrt_toEuclideanLin_sqrt_designGram {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ}
    (hS : (designGram x n).PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin ((CFC.sqrt (designGram x n)).toEuclideanLin v) =
      v := by
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    (sqrt_mul_inv_sqrt_designGram hS).2, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Under positive definiteness of `S_n`, `‖x_{ni}‖^2 = ⟪x_i, S_n⁻¹ x_i⟫`. -/
theorem norm_sq_whitenedDesign {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ}
    (hS : (designGram x n).PosDef) (i : ℕ) :
    ‖whitenedDesign x n i‖ ^ 2 = ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, whitenedDesign_def]
  have hquad := ((CFC.sqrt (designGram x n))⁻¹).inner_toEuclideanLin_toEuclideanLin
    (1 : Matrix (Fin p) (Fin p) ℝ) (x i)
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one] at hquad
  change _ = ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ
  rw [hquad, (isHermitian_inv_sqrt_designGram x n).eq, inv_sqrt_mul_inv_sqrt_designGram hS]

/-- Under positive definiteness of `S_n`, `‖x_{ni}‖^2 ≤ leverageMax x n` for every `i < n`. -/
theorem norm_sq_whitenedDesign_le_leverageMax {x : ℕ → EuclideanSpace ℝ (Fin p)} {n i : ℕ}
    (hS : (designGram x n).PosDef) (hi : i < n) :
    ‖whitenedDesign x n i‖ ^ 2 ≤ leverageMax x n :=
  (norm_sq_whitenedDesign hS i).trans_le (inner_inv_designGram_le_leverageMax hi)

/-- Under positive definiteness of `S_n`, `0 ≤ leverageMax x n` whenever `0 < n`. -/
theorem leverageMax_nonneg {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ}
    (hS : (designGram x n).PosDef) (hn : 0 < n) :
    0 ≤ leverageMax x n :=
  (sq_nonneg ‖whitenedDesign x n 0‖).trans (norm_sq_whitenedDesign_le_leverageMax hS hn)

/-- Under positive definiteness of `S_n`, `‖x_{ni}‖ ≤ √(leverageMax x n)` for every `i < n`. -/
theorem norm_whitenedDesign_le_sqrt_leverageMax {x : ℕ → EuclideanSpace ℝ (Fin p)} {n i : ℕ}
    (hS : (designGram x n).PosDef) (hi : i < n) :
    ‖whitenedDesign x n i‖ ≤ √(leverageMax x n) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sq_whitenedDesign_le_leverageMax hS hi)

/-- Inner product symmetry of `(CFC.sqrt S_n)⁻¹`: `⟪x_i, S_n^{-1/2} v⟫ = ⟪x_{ni}, v⟫`. -/
theorem inner_inv_sqrt_designGram (x : ℕ → EuclideanSpace ℝ (Fin p)) (n i : ℕ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ⟪x i, (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin v⟫_ℝ = ⟪whitenedDesign x n i, v⟫_ℝ := by
  rw [whitenedDesign_def, ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (isHermitian_inv_sqrt_designGram x n).eq]

private lemma sum_inner_design_sq (x : ℕ → EuclideanSpace ℝ (Fin p)) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin p)) :
    ∑ i ∈ Finset.range n, ⟪x i, w⟫_ℝ ^ 2 = ⟪w, (designGram x n).toEuclideanLin w⟫_ℝ := by
  rw [designGram_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.sum_mulVec]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Matrix.vecMulVec_mulVec, Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  calc (∑ j : Fin p, (w.ofLp j * (x i).ofLp j)) ^ 2
      = (∑ j : Fin p, (w.ofLp j * (x i).ofLp j)) *
          (∑ k : Fin p, ((x i).ofLp k * w.ofLp k)) := by
        rw [sq]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = ∑ j : Fin p, ((x i).ofLp j * (∑ k : Fin p, ((x i).ofLp k * w.ofLp k)) * w.ofLp j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact isotropy of the whitened design (Eq. `(A.1)`, `main.tex:93`): if `S_n` is positive
definite, then `∑_{i < n} ⟪x_{ni}, v⟫^2 = ‖v‖^2` for every `v : EuclideanSpace ℝ (Fin p)`. -/
theorem sum_inner_whitenedDesign_sq {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ}
    (hS : (designGram x n).PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    ∑ i ∈ Finset.range n, ⟪whitenedDesign x n i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ∀ i, ⟪whitenedDesign x n i, v⟫_ℝ =
      ⟪x i, (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin v⟫_ℝ := fun i ↦
    (inner_inv_sqrt_designGram x n i v).symm
  simp_rw [h1]
  rw [sum_inner_design_sq]
  have hquad := ((CFC.sqrt (designGram x n))⁻¹).inner_toEuclideanLin_toEuclideanLin
    (designGram x n) v
  rw [(isHermitian_inv_sqrt_designGram x n).eq] at hquad
  have hmat : (CFC.sqrt (designGram x n))⁻¹ * designGram x n * (CFC.sqrt (designGram x n))⁻¹ =
      1 := by
    have hsq := CFC.sqrt_mul_sqrt_self (designGram x n) hS.posSemidef.nonneg
    calc (CFC.sqrt (designGram x n))⁻¹ * designGram x n * (CFC.sqrt (designGram x n))⁻¹
        = ((CFC.sqrt (designGram x n))⁻¹ * CFC.sqrt (designGram x n)) *
            (CFC.sqrt (designGram x n) * (CFC.sqrt (designGram x n))⁻¹) := by
          nth_rewrite 2 [← hsq]
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
          rw [(sqrt_mul_inv_sqrt_designGram hS).2, (sqrt_mul_inv_sqrt_designGram hS).1]
      _ = 1 := Matrix.mul_one 1
  rw [hquad, hmat]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

end WhitenedDesign

section ConvexityReduction

variable {p : ℕ} {Ω : Type*}

/-- Objective increment identity (`main.tex:113`) along the whitened perturbation
`β = β₀ - S_n^{-1/2} v`:
`mEstimateObjective ρ x Y n ω (β₀ - S_n^{-1/2} v) - mEstimateObjective ρ x Y n ω β₀ =
  ∑_{i < n} ∫ t in 0..⟪x_{ni}, v⟫, (ψ(e_i(ω) + t) - ψ(e_i(ω))) + ∑_{i < n} ⟪x_{ni}, v⟫ * ψ(e_i(ω))`.
-/
theorem mEstimateObjective_sub_eq_sum_intervalIntegral_add_linear {ρ ψ : ℝ → ℝ}
    (hsub : HasSubgradientBetween ρ ψ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (e : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (v : EuclideanSpace ℝ (Fin p)) :
    mEstimateObjective ρ x (linearModelResponse x β₀ e) n ω
        (β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin v) -
      mEstimateObjective ρ x (linearModelResponse x β₀ e) n ω β₀ =
      ∑ i ∈ Finset.range n,
          (∫ t in (0 : ℝ)..⟪whitenedDesign x n i, v⟫_ℝ, (ψ (e i ω + t) - ψ (e i ω))) +
        ∑ i ∈ Finset.range n, ⟪whitenedDesign x n i, v⟫_ℝ * ψ (e i ω) := by
  rw [mEstimateObjective_def, mEstimateObjective_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ i,
      linearModelResponse x β₀ e i ω -
          ⟪x i, β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin v⟫_ℝ =
        e i ω + ⟪whitenedDesign x n i, v⟫_ℝ := fun i ↦ by
    rw [linearModelResponse_def, inner_sub_right, inner_inv_sqrt_designGram]
    ring
  have hterm0 : ∀ i, linearModelResponse x β₀ e i ω - ⟪x i, β₀⟫_ℝ = e i ω := fun i ↦ by
    rw [linearModelResponse_def]
    ring
  simp_rw [hterm, hterm0]
  exact sum_sub_eq_sum_intervalIntegral_add_linear hsub (fun i ↦ e i ω)
    (fun i ↦ ⟪whitenedDesign x n i, v⟫_ℝ) n

private lemma convexOn_mEstimateObjective {ρ : ℝ → ℝ} (hρ : ConvexOn ℝ Set.univ ρ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ConvexOn ℝ Set.univ (mEstimateObjective ρ x Y n ω) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [mEstimateObjective_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have harg : Y i ω - ⟪x i, a • β₁ + b • β₂⟫_ℝ =
      a • (Y i ω - ⟪x i, β₁⟫_ℝ) + b • (Y i ω - ⟪x i, β₂⟫_ℝ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, smul_eq_mul, smul_eq_mul]
    calc Y i ω - (a * ⟪x i, β₁⟫_ℝ + b * ⟪x i, β₂⟫_ℝ)
        = (a + b) * Y i ω - (a * ⟪x i, β₁⟫_ℝ + b * ⟪x i, β₂⟫_ℝ) := by rw [hab, one_mul]
      _ = a * (Y i ω - ⟪x i, β₁⟫_ℝ) + b * (Y i ω - ⟪x i, β₂⟫_ℝ) := by ring
  rw [harg]
  simpa only [smul_eq_mul] using hρ.2 (mem_univ _) (mem_univ _) ha hb hab

/-- **Convexity radius confinement (`main.tex:105–112, 245–254`)**: if `ρ` is convex on `ℝ`, `S_n`
is positive definite, `βhat` minimizes `mEstimateObjective ρ x Y n ω` globally, and
`mEstimateObjective ρ x Y n ω β₀ < mEstimateObjective ρ x Y n ω (β₀ - S_n^{-1/2} (c_n • u))` for
every unit vector `u` (`‖u‖ = 1`), where `0 < c_n`, then `‖S_n^{1/2} (βhat - β₀)‖ ≤ c_n`. -/
theorem norm_sqrt_sub_le_of_sphere_pos {ρ : ℝ → ℝ} (hρ : ConvexOn ℝ Set.univ ρ)
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hS : (designGram x n).PosDef) {ω : Ω} {β₀ βhat : EuclideanSpace ℝ (Fin p)} {c_n : ℝ}
    (hc : 0 < c_n) (hmin : IsMinOn (mEstimateObjective ρ x Y n ω) Set.univ βhat)
    (hsphere : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
      mEstimateObjective ρ x Y n ω β₀ <
        mEstimateObjective ρ x Y n ω
          (β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin (c_n • u))) :
    ‖(CFC.sqrt (designGram x n)).toEuclideanLin (βhat - β₀)‖ ≤ c_n := by
  by_contra hgt
  have hlt : c_n < ‖(CFC.sqrt (designGram x n)).toEuclideanLin (βhat - β₀)‖ := not_le.mp hgt
  set w : EuclideanSpace ℝ (Fin p) := -((CFC.sqrt (designGram x n)).toEuclideanLin (βhat - β₀))
  have hw_norm : c_n < ‖w‖ := by rw [norm_neg]; exact hlt
  have hw_pos : 0 < ‖w‖ := hc.trans hw_norm
  let u : EuclideanSpace ℝ (Fin p) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hw_pos.ne']
  set t : ℝ := c_n / ‖w‖
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hw_pos).mpr hw_norm.le
  have h_end : βhat = β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin w := by
    have hinv := inv_sqrt_toEuclideanLin_sqrt_designGram hS (βhat - β₀)
    have hlin : (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin w = -(βhat - β₀) := by
      simp only [w, map_neg, hinv]
    rw [hlin]
    abel
  have h_pt : (1 - t) • β₀ + t • βhat =
      β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin (c_n • u) := by
    have htu : t • w = c_n • u := by
      simp only [t, u, smul_smul, div_eq_mul_inv]
    calc (1 - t) • β₀ + t • βhat
        = (1 - t) • β₀ + t • (β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin w) := by
          rw [h_end]
      _ = ((1 - t) + t) • β₀ - t • (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin w := by
          rw [smul_sub, ← add_sub_assoc, ← add_smul]
      _ = β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin (t • w) := by
          rw [sub_add_cancel, one_smul, map_smul]
      _ = β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin (c_n • u) := by
          rw [htu]
  have hconv := (convexOn_mEstimateObjective hρ x Y n ω).2 (mem_univ β₀) (mem_univ βhat)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv
  rw [h_pt] at hconv
  have hle_min : mEstimateObjective ρ x Y n ω βhat ≤ mEstimateObjective ρ x Y n ω β₀ :=
    hmin (mem_univ β₀)
  have hstrict := hsphere u hu_norm
  have hle_rhs : (1 - t) * mEstimateObjective ρ x Y n ω β₀ +
      t * mEstimateObjective ρ x Y n ω βhat ≤ mEstimateObjective ρ x Y n ω β₀ := by
    nlinarith
  linarith

end ConvexityReduction

section SpectralLeverageRate

variable {p : ℕ}

private lemma trace_mul_vecMulVec (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    (M * Matrix.vecMulVec v v).trace = ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Trace–leverage bound (`main.tex:263`): for `n₀ ≤ n`,
`tr(S_n⁻¹ * S_{n₀}) = ∑_{i < n₀} ⟪x_i, S_n⁻¹ x_i⟫ ≤ n₀ * leverageMax x n`. -/
theorem trace_inv_designGram_mul_le {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ n : ℕ}
    (hn : n₀ ≤ n) :
    ((designGram x n)⁻¹ * designGram x n₀).trace ≤ (n₀ : ℝ) * leverageMax x n := by
  nth_rewrite 2 [designGram_def]
  rw [Finset.mul_sum, Matrix.trace_sum]
  calc ∑ i ∈ Finset.range n₀, ((designGram x n)⁻¹ * Matrix.vecMulVec (x i).ofLp (x i).ofLp).trace
      = ∑ i ∈ Finset.range n₀, ⟪x i, (designGram x n)⁻¹.toEuclideanLin (x i)⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ trace_mul_vecMulVec _ (x i).ofLp
    _ ≤ ∑ _i ∈ Finset.range n₀, leverageMax x n :=
        Finset.sum_le_sum fun i hi ↦
          inner_inv_designGram_le_leverageMax ((Finset.mem_range.mp hi).trans_le hn)
    _ = (n₀ : ℝ) * leverageMax x n := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Chen–Zhao inverse-eigenvalue bound (`main.tex:262–264`)**: for `p > 0`, `S_{n₀}` positive
definite, and `n₀ ≤ n`,
`λ_max(S_n⁻¹) * λ_min(S_{n₀}) ≤ (n₀ : ℝ) * leverageMax x n`. -/
theorem eigenvalues₀_zero_inv_designGram_mul_le [NeZero p]
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ n : ℕ}
    (hS₀ : (designGram x n₀).PosDef) (hn : n₀ ≤ n) :
    (designGram_posDef_of_le hS₀ hn).inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
      hS₀.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (n₀ : ℝ) * leverageMax x n := by
  have hSn := designGram_posDef_of_le hS₀ hn
  exact (eigenvalues₀_zero_mul_eigenvalues₀_last_le_trace_mul
    hSn.inv.posSemidef hS₀.posSemidef).trans (trace_inv_designGram_mul_le hn)

/-- Squared Euclidean norm bound from `S_n^{1/2} v` (`main.tex:262–267`): for `p > 0`, `S_{n₀}`
positive definite, and `n₀ ≤ n`,
`‖v‖ ^ 2 ≤ ((n₀ : ℝ) / λ_min(S_{n₀})) * leverageMax x n * ‖S_n^{1/2} v‖ ^ 2`. -/
theorem norm_sq_le_div_eigenvalues₀_last_mul_leverageMax [NeZero p]
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ n : ℕ}
    (hS₀ : (designGram x n₀).PosDef) (hn : n₀ ≤ n) (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ^ 2 ≤
      ((n₀ : ℝ) /
          hS₀.isHermitian.eigenvalues₀
            ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
        leverageMax x n * ‖(CFC.sqrt (designGram x n)).toEuclideanLin v‖ ^ 2 := by
  have hSn := designGram_posDef_of_le hS₀ hn
  set ζ₀ : ℝ :=
    hS₀.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hζ₀_pos : 0 < ζ₀ := posDef_eigenvalues₀_last_pos hS₀
  set w : EuclideanSpace ℝ (Fin p) := (CFC.sqrt (designGram x n)).toEuclideanLin v
  have hv_eq : v = (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin w :=
    (inv_sqrt_toEuclideanLin_sqrt_designGram hSn v).symm
  have hnorm_sq : ‖v‖ ^ 2 = ⟪w, (designGram x n)⁻¹.toEuclideanLin w⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hv_eq]
    have hquad := ((CFC.sqrt (designGram x n))⁻¹).inner_toEuclideanLin_toEuclideanLin
      (1 : Matrix (Fin p) (Fin p) ℝ) w
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.mul_one] at hquad
    change _ = ⟪w, (designGram x n)⁻¹.toEuclideanLin w⟫_ℝ
    rw [hquad, (isHermitian_inv_sqrt_designGram x n).eq, inv_sqrt_mul_inv_sqrt_designGram hSn]
  have hray : ⟪w, (designGram x n)⁻¹.toEuclideanLin w⟫_ℝ ≤
      hSn.inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖w‖ ^ 2 :=
    hSn.inv.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq w
  have hμ_le : hSn.inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      ((n₀ : ℝ) / ζ₀) * leverageMax x n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hζ₀_pos]
    exact eigenvalues₀_zero_inv_designGram_mul_le hS₀ hn
  exact (hnorm_sq.trans_le hray).trans (mul_le_mul_of_nonneg_right hμ_le (sq_nonneg ‖w‖))

/-- Explicit spectral-leverage constant `C₅ > 0` in `‖v‖ ≤ C₅ * n^{-δ/2} * ‖S_n^{1/2} v‖`
(`main.tex:265`). -/
noncomputable def designRateConst {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ : ℕ}
    (hS₀ : (designGram x n₀).PosDef) (C₂ : ℝ) : ℝ :=
  if h : p = 0 then 1
  else
    have : NeZero p := ⟨h⟩
    √((n₀ : ℝ) * C₂ /
        hS₀.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) + 1

lemma designRateConst_pos {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ : ℕ}
    (hS₀ : (designGram x n₀).PosDef) (C₂ : ℝ) :
    0 < designRateConst hS₀ C₂ := by
  rw [designRateConst]
  split_ifs
  · exact zero_lt_one
  · positivity

/-- **Euclidean norm rate (`main.tex:265–268`)**: if `S_{n₀}` is positive definite, `n₀ ≤ n`, and
`leverageMax x n ≤ C₂ * (n : ℝ) ^ (-δ)` (`0 ≤ C₂`), then
`‖v‖ ≤ designRateConst hS₀ C₂ * (n : ℝ) ^ (-δ / 2) * ‖S_n^{1/2} v‖`
(valid for all `p : ℕ`, including `p = 0`). -/
theorem norm_le_const_mul_rpow_norm_sqrt_designGram
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ n : ℕ} {C₂ δ : ℝ}
    (hS₀ : (designGram x n₀).PosDef) (hn : n₀ ≤ n) (hC₂ : 0 ≤ C₂)
    (hd : leverageMax x n ≤ C₂ * (n : ℝ) ^ (-δ)) (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ≤ designRateConst hS₀ C₂ * (n : ℝ) ^ (-δ / 2) *
      ‖(CFC.sqrt (designGram x n)).toEuclideanLin v‖ := by
  rw [designRateConst]
  split_ifs with hp
  · subst hp
    have hv0 : v = 0 := Subsingleton.elim _ _
    simp [hv0]
  · have : NeZero p := ⟨hp⟩
    have hn₀_pos : 0 < n₀ := designGram_posDef_pos hS₀
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn₀_pos.trans_le hn
    set ζ₀ : ℝ :=
      hS₀.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hζ₀_pos : 0 < ζ₀ := posDef_eigenvalues₀_last_pos hS₀
    have hsq := norm_sq_le_div_eigenvalues₀_last_mul_leverageMax hS₀ hn v
    have hsq2 : ‖v‖ ^ 2 ≤
        ((n₀ : ℝ) * C₂ / ζ₀) * (n : ℝ) ^ (-δ) *
          ‖(CFC.sqrt (designGram x n)).toEuclideanLin v‖ ^ 2 := by
      calc ‖v‖ ^ 2
          ≤ ((n₀ : ℝ) / ζ₀) * leverageMax x n *
              ‖(CFC.sqrt (designGram x n)).toEuclideanLin v‖ ^ 2 := hsq
        _ ≤ ((n₀ : ℝ) / ζ₀) * (C₂ * (n : ℝ) ^ (-δ)) *
              ‖(CFC.sqrt (designGram x n)).toEuclideanLin v‖ ^ 2 := by
            gcongr
        _ = ((n₀ : ℝ) * C₂ / ζ₀) * (n : ℝ) ^ (-δ) *
              ‖(CFC.sqrt (designGram x n)).toEuclideanLin v‖ ^ 2 := by ring
    have hroot := Real.sqrt_le_sqrt hsq2
    rw [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow ((n : ℝ) ^ (-δ)),
      ← Real.rpow_mul hn_pos.le, show -δ * (1 / 2 : ℝ) = -δ / 2 by ring] at hroot
    exact hroot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _))
      (norm_nonneg _))

end SpectralLeverageRate

end Papers.arxiv_1505_07178
