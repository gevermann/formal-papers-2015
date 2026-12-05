module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Deprez, Mario V. Wüthrich,
   "Construction of Directed Assortative Configuration Graphs", arXiv:1510.00575v2,
   https://arxiv.org/abs/1510.00575v2. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_00575.Model
public import PaperLib.Statistics.Dependence.Copula.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Copula Construction, Assortativity Bounds, and Diagonal Example

This module formalizes the copula construction of consistent edge-type distributions, Pearson's
assortativity coefficient, discrete Hoeffding covariance identities, Fréchet–Hoeffding bounds,
mixture intermediate-value attainment, and the diagonal $4 \times 4$ example from Section 4 of
*Construction of Directed Assortative Configuration Graphs* (`arXiv:1510.00575v2` by Philippe Deprez
and Mario V. Wüthrich).

## Main declarations

- `edgeOutCdf`, `edgeInCdf`, `edgeOutCdfUnit`, `edgeInCdfUnit`: marginal cumulative degree
  distributions for edge out- and in-degrees.
- `copulaEdgeDist`, `isConsistentDegreeDist_copulaEdgeDist`, `copulaEdgeDist_indep_apply`:
  copula construction of consistent edge-type distributions and the independent specialization.
- `edgeOutMean`, `edgeInMean`, `edgeOutVar`, `edgeInVar`, `edgeCov`, `assortativityCoeff`,
  `abs_assortativityCoeff_le_one`, `assortativityCoeff_mem_Icc`: Pearson assortativity
  coefficient and Cauchy–Schwarz bounds.
- `edgeCov_eq_hoeffding`, `edgeCov_copulaEdgeDist_eq_hoeffding`,
  `assortativityCoeff_copulaEdgeDist_eq_hoeffding`, `assortativityCoeff_copulaEdgeDist_mono`,
  `frechetLower_le_assortativityCoeff_of_consistent`,
  `assortativityCoeff_le_frechetUpper_of_consistent`, `exists_mix_assortativityCoeff_eq`:
  discrete Hoeffding identity, concordance monotonicity, universal Fréchet–Hoeffding bounds for
  consistent distributions, and mixture attainment.
- `diagNodeDist`, `diagEdgeDist`, `isConsistentDegreeDist_diagEdgeDist`,
  `eq_diagEdgeDist_of_consistent`, `assortativityCoeff_diagEdgeDist`,
  `diagEdgeParam_eq_of_assortativityCoeff`, `diag_assortativityCoeff_bounds`,
  `diag_lowerBound_eq_neg_one_iff`, `assortativityCoeff_diagEdgeDist_half`: the $J = K = 4$
  diagonal family, uniqueness, closed-form assortativity, sharp bounds, and $p = 1/2$ cases.

## Source correspondence

- `Final.tex`, Section 4 (Discussion and examples):
  - Marginal edge CDFs $Q^+(k)$ and $Q^-(j)$, copula construction Eq. (4.1).
  - Assortativity coefficient $\rho_Q$, discrete Hoeffding identity, Fréchet–Hoeffding extremal
    copulas $W, M, \Pi$, and convex-mixture attainment.
  - Diagonal node-type family $P_p$ ($J = K = 4$), consistent family $Q_q$, closed form and
    sharp bounds for $\rho_q$, and $p = 1/2$ specialization.
-/

@[expose] public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_1510_00575

section MarginalCDFs

private lemma fin_Iic_last {N : ℕ} : Finset.Iic (Fin.last N) = Finset.univ := by
  ext x; simp [Fin.le_last]

private lemma fin_Iic_succ {N : ℕ} (k : Fin N) :
    Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
  ext x
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]
  omega

private lemma fin_succ_notMem_Iic_castSucc {N : ℕ} (k : Fin N) :
    k.succ ∉ Finset.Iic k.castSucc := by
  simp [Fin.le_iff_val_le_val]

/-- Cumulative out-degree distribution $Q^+(k) = \frac{1}{z}\sum_{k'=1}^k k' p_{k'}^+$ indexed by
`k : Fin (K + 1)` (with $Q^+(0) = 0$). -/
noncomputable def edgeOutCdf {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) : ℝ :=
  (∑ k' ∈ Finset.Iic k, (k' : ℝ) * outMarginalP P k') / meanOutDegree P

/-- Unfolding formula for `edgeOutCdf`. -/
lemma edgeOutCdf_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) :
    edgeOutCdf P k = (∑ k' ∈ Finset.Iic k, (k' : ℝ) * outMarginalP P k') / meanOutDegree P :=
  rfl

/-- At degree $0$, `edgeOutCdf P 0` vanishes. -/
@[simp]
theorem edgeOutCdf_zero {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    edgeOutCdf P 0 = 0 := by
  simp [edgeOutCdf]

/-- Every value of `edgeOutCdf` is nonnegative. -/
lemma edgeOutCdf_nonneg {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) :
    0 ≤ edgeOutCdf P k :=
  div_nonneg (Finset.sum_nonneg fun k' _ ↦
    mul_nonneg (Nat.cast_nonneg k') (outMarginalP_nonneg P k')) (meanOutDegree_nonneg P)

/-- The cumulative out-degree distribution `edgeOutCdf P` is monotone. -/
theorem edgeOutCdf_mono {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    Monotone (edgeOutCdf P) := fun _ _ hk ↦
  div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iic_subset_Iic.mpr hk) fun k' _ _ ↦
    mul_nonneg (Nat.cast_nonneg k') (outMarginalP_nonneg P k')) (meanOutDegree_nonneg P)

/-- One-step increment of `edgeOutCdf`: $Q^+(k + 1) = Q^+(k) + (k + 1) p_{k+1}^+ / z$. -/
theorem edgeOutCdf_succ {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin K) :
    edgeOutCdf P k.succ =
      edgeOutCdf P k.castSucc + ((k : ℕ) + 1 : ℝ) * outMarginalP P k.succ / meanOutDegree P := by
  rw [edgeOutCdf, edgeOutCdf, fin_Iic_succ,
    Finset.sum_insert (fin_succ_notMem_Iic_castSucc k), Fin.val_succ, Nat.cast_add, Nat.cast_one,
    add_comm ((((k : ℕ) : ℝ) + 1) * outMarginalP P k.succ), add_div]

/-- At the maximal out-degree $K$, `edgeOutCdf P (Fin.last K)` equals $1$ when $z > 0$. -/
@[simp]
theorem edgeOutCdf_last {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P) :
    edgeOutCdf P (Fin.last K) = 1 := by
  rw [edgeOutCdf, fin_Iic_last, ← meanOutDegree_def, div_self hz.ne']

/-- Every value of `edgeOutCdf` is at most $1$ when $z > 0$. -/
lemma edgeOutCdf_le_one {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P) (k : Fin (K + 1)) :
    edgeOutCdf P k ≤ 1 := by
  simpa [edgeOutCdf_last P hz] using edgeOutCdf_mono P (Fin.le_last k)

/-- Unit-interval valued cumulative out-degree distribution $Q^+ : \mathrm{Fin}\,(K + 1) \to [0, 1]$
when $z > 0$. -/
noncomputable def edgeOutCdfUnit {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P) (k : Fin (K + 1)) :
    unitInterval :=
  ⟨edgeOutCdf P k, edgeOutCdf_nonneg P k, edgeOutCdf_le_one P hz k⟩

/-- Coercion of `edgeOutCdfUnit` to `ℝ` equals `edgeOutCdf`. -/
@[simp, grind =]
lemma coe_edgeOutCdfUnit {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P) (k : Fin (K + 1)) :
    (edgeOutCdfUnit P hz k : ℝ) = edgeOutCdf P k := rfl

/-- At degree $0$, `edgeOutCdfUnit` equals $0$. -/
@[simp]
lemma edgeOutCdfUnit_zero {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P) :
    edgeOutCdfUnit P hz 0 = 0 := Subtype.ext (edgeOutCdf_zero P)

/-- At maximal degree $K$, `edgeOutCdfUnit` equals $1$. -/
@[simp]
lemma edgeOutCdfUnit_last {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P) :
    edgeOutCdfUnit P hz (Fin.last K) = 1 := Subtype.ext (edgeOutCdf_last P hz)

/-- Monotonicity of `edgeOutCdfUnit`. -/
lemma edgeOutCdfUnit_mono {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P) :
    Monotone (edgeOutCdfUnit P hz) := fun _ _ h ↦ edgeOutCdf_mono P h

/-- Cumulative in-degree distribution $Q^-(j) = \frac{1}{z}\sum_{j'=1}^j j' p_{j'}^-$ indexed by
`j : Fin (J + 1)` (with $Q^-(0) = 0$). -/
noncomputable def edgeInCdf {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) : ℝ :=
  (∑ j' ∈ Finset.Iic j, (j' : ℝ) * inMarginalP P j') / meanOutDegree P

/-- Unfolding formula for `edgeInCdf`. -/
lemma edgeInCdf_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) :
    edgeInCdf P j = (∑ j' ∈ Finset.Iic j, (j' : ℝ) * inMarginalP P j') / meanOutDegree P :=
  rfl

/-- At degree $0$, `edgeInCdf P 0` vanishes. -/
@[simp]
theorem edgeInCdf_zero {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    edgeInCdf P 0 = 0 := by
  simp [edgeInCdf]

/-- Every value of `edgeInCdf` is nonnegative. -/
lemma edgeInCdf_nonneg {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) :
    0 ≤ edgeInCdf P j :=
  div_nonneg (Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (Nat.cast_nonneg j') (inMarginalP_nonneg P j')) (meanOutDegree_nonneg P)

/-- The cumulative in-degree distribution `edgeInCdf P` is monotone. -/
theorem edgeInCdf_mono {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    Monotone (edgeInCdf P) := fun _ _ hj ↦
  div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iic_subset_Iic.mpr hj) fun j' _ _ ↦
    mul_nonneg (Nat.cast_nonneg j') (inMarginalP_nonneg P j')) (meanOutDegree_nonneg P)

/-- One-step increment of `edgeInCdf`: $Q^-(j + 1) = Q^-(j) + (j + 1) p_{j+1}^- / z$. -/
theorem edgeInCdf_succ {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin J) :
    edgeInCdf P j.succ =
      edgeInCdf P j.castSucc + ((j : ℕ) + 1 : ℝ) * inMarginalP P j.succ / meanOutDegree P := by
  rw [edgeInCdf, edgeInCdf, fin_Iic_succ,
    Finset.sum_insert (fin_succ_notMem_Iic_castSucc j), Fin.val_succ, Nat.cast_add, Nat.cast_one,
    add_comm ((((j : ℕ) : ℝ) + 1) * inMarginalP P j.succ), add_div]

/-- At the maximal in-degree $J$, `edgeInCdf P (Fin.last J)` equals $1$ when mean in- and
out-degrees are positive and equal. -/
@[simp]
theorem edgeInCdf_last {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P) :
    edgeInCdf P (Fin.last J) = 1 := by
  rw [edgeInCdf, fin_Iic_last, ← meanInDegree_def, hbal, div_self hz.ne']

/-- Every value of `edgeInCdf` is at most $1$ when mean in- and out-degrees are positive and
equal. -/
lemma edgeInCdf_le_one {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P) (j : Fin (J + 1)) :
    edgeInCdf P j ≤ 1 := by
  simpa [edgeInCdf_last P hz hbal] using edgeInCdf_mono P (Fin.le_last j)

/-- Unit-interval valued cumulative in-degree distribution $Q^- : \mathrm{Fin}\,(J + 1) \to [0, 1]$
when mean in- and out-degrees are positive and equal. -/
noncomputable def edgeInCdfUnit {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P) (j : Fin (J + 1)) :
    unitInterval :=
  ⟨edgeInCdf P j, edgeInCdf_nonneg P j, edgeInCdf_le_one P hz hbal j⟩

/-- Coercion of `edgeInCdfUnit` to `ℝ` equals `edgeInCdf`. -/
@[simp, grind =]
lemma coe_edgeInCdfUnit {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P) (j : Fin (J + 1)) :
    (edgeInCdfUnit P hz hbal j : ℝ) = edgeInCdf P j := rfl

/-- At degree $0$, `edgeInCdfUnit` equals $0$. -/
@[simp]
lemma edgeInCdfUnit_zero {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P) :
    edgeInCdfUnit P hz hbal 0 = 0 := Subtype.ext (edgeInCdf_zero P)

/-- At maximal degree $J$, `edgeInCdfUnit` equals $1$. -/
@[simp]
lemma edgeInCdfUnit_last {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P) :
    edgeInCdfUnit P hz hbal (Fin.last J) = 1 := Subtype.ext (edgeInCdf_last P hz hbal)

/-- Monotonicity of `edgeInCdfUnit`. -/
lemma edgeInCdfUnit_mono {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P) :
    Monotone (edgeInCdfUnit P hz hbal) := fun _ _ h ↦ edgeInCdf_mono P h

end MarginalCDFs

section CopulaConstruction

private lemma sum_sub_castSucc_succ {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih fun x ↦ f x.castSucc
    have hlast : (Fin.last N).succ = Fin.last (N + 1) := by ext; simp
    have h0 : (0 : Fin (N + 1)).castSucc = 0 := by ext; simp
    simp only [← Fin.castSucc_succ]
    rw [hstep, h0, hlast]
    ring

/-- Planar rectangle mass assigned by a bivariate copula `C` to cell `(k, j) : Fin K × Fin J`. -/
noncomputable def copulaEdgeWeight {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) (x : Fin K × Fin J) : ℝ :=
  C.rectVol (edgeOutCdfUnit P hz x.1.castSucc) (edgeOutCdfUnit P hz x.1.succ)
    (edgeInCdfUnit P hz hbal x.2.castSucc) (edgeInCdfUnit P hz hbal x.2.succ)

/-- Nonnegativity of `copulaEdgeWeight`. -/
lemma copulaEdgeWeight_nonneg {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) (x : Fin K × Fin J) :
    0 ≤ copulaEdgeWeight P hz hbal C x :=
  C.rectVol_nonneg (edgeOutCdfUnit_mono P hz (Fin.castSucc_le_succ x.1))
    (edgeInCdfUnit_mono P hz hbal (Fin.castSucc_le_succ x.2))

/-- Row sums of `copulaEdgeWeight` telescope to the consistent out-degree edge marginal. -/
lemma sum_copulaEdgeWeight_row {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) (k : Fin K) :
    ∑ j : Fin J, copulaEdgeWeight P hz hbal C (k, j) =
      ((k : ℕ) + 1 : ℝ) * outMarginalP P k.succ / meanOutDegree P := by
  have hterm : ∀ j : Fin J, copulaEdgeWeight P hz hbal C (k, j) =
      (C (edgeOutCdfUnit P hz k.succ) (edgeInCdfUnit P hz hbal j.succ) -
        C (edgeOutCdfUnit P hz k.castSucc) (edgeInCdfUnit P hz hbal j.succ)) -
      (C (edgeOutCdfUnit P hz k.succ) (edgeInCdfUnit P hz hbal j.castSucc) -
        C (edgeOutCdfUnit P hz k.castSucc) (edgeInCdfUnit P hz hbal j.castSucc)) := by
    intro j; rw [copulaEdgeWeight, ProbabilityTheory.Copula.rectVol_def]; ring
  simp_rw [hterm]
  rw [sum_sub_castSucc_succ fun j ↦
    C (edgeOutCdfUnit P hz k.succ) (edgeInCdfUnit P hz hbal j) -
      C (edgeOutCdfUnit P hz k.castSucc) (edgeInCdfUnit P hz hbal j)]
  simp only [edgeInCdfUnit_last, edgeInCdfUnit_zero, ProbabilityTheory.Copula.one_right,
    ProbabilityTheory.Copula.zero_right, coe_edgeOutCdfUnit, sub_zero]
  rw [edgeOutCdf_succ]; ring

/-- Column sums of `copulaEdgeWeight` telescope to the consistent in-degree edge marginal. -/
lemma sum_copulaEdgeWeight_col {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) (j : Fin J) :
    ∑ k : Fin K, copulaEdgeWeight P hz hbal C (k, j) =
      ((j : ℕ) + 1 : ℝ) * inMarginalP P j.succ / meanOutDegree P := by
  have hterm : ∀ k : Fin K, copulaEdgeWeight P hz hbal C (k, j) =
      (C (edgeOutCdfUnit P hz k.succ) (edgeInCdfUnit P hz hbal j.succ) -
        C (edgeOutCdfUnit P hz k.succ) (edgeInCdfUnit P hz hbal j.castSucc)) -
      (C (edgeOutCdfUnit P hz k.castSucc) (edgeInCdfUnit P hz hbal j.succ) -
        C (edgeOutCdfUnit P hz k.castSucc) (edgeInCdfUnit P hz hbal j.castSucc)) := by
    intro k; rw [copulaEdgeWeight, ProbabilityTheory.Copula.rectVol_def]; ring
  simp_rw [hterm]
  rw [sum_sub_castSucc_succ fun k ↦
    C (edgeOutCdfUnit P hz k) (edgeInCdfUnit P hz hbal j.succ) -
      C (edgeOutCdfUnit P hz k) (edgeInCdfUnit P hz hbal j.castSucc)]
  simp only [edgeOutCdfUnit_last, edgeOutCdfUnit_zero, ProbabilityTheory.Copula.one_left,
    ProbabilityTheory.Copula.zero_left, coe_edgeInCdfUnit, sub_zero]
  rw [edgeInCdf_succ]; ring

/-- The copula rectangle weights form a finite probability distribution on `Fin K × Fin J`. -/
theorem isProbDist_copulaEdgeWeight {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) :
    ProbabilityTheory.IsProbDist (copulaEdgeWeight P hz hbal C) := by
  refine ⟨copulaEdgeWeight_nonneg P hz hbal C, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [sum_copulaEdgeWeight_row]
  have hincr : ∀ k : Fin K, ((k : ℕ) + 1 : ℝ) * outMarginalP P k.succ / meanOutDegree P =
      edgeOutCdf P k.succ - edgeOutCdf P k.castSucc := fun k ↦ by rw [edgeOutCdf_succ]; ring
  simp_rw [hincr]
  rw [sum_sub_castSucc_succ (edgeOutCdf P), edgeOutCdf_last P hz, edgeOutCdf_zero, sub_zero]

/-- The edge-type distribution `copulaEdgeDist P hz hbal C : PMF (Fin K × Fin J)` constructed from a
bivariate copula `C` and balanced node-type distribution `P`. -/
noncomputable def copulaEdgeDist {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) : PMF (Fin K × Fin J) :=
  (isProbDist_copulaEdgeWeight P hz hbal C).toPMF

/-- Real-valued probability mass evaluation of `copulaEdgeDist`. -/
@[simp, grind =]
theorem copulaEdgeDist_apply {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) (k : Fin K) (j : Fin J) :
    (copulaEdgeDist P hz hbal C (k, j)).toReal =
      C.rectVol (edgeOutCdfUnit P hz k.castSucc) (edgeOutCdfUnit P hz k.succ)
        (edgeInCdfUnit P hz hbal j.castSucc) (edgeInCdfUnit P hz hbal j.succ) :=
  (isProbDist_copulaEdgeWeight P hz hbal C).toReal_toPMF_apply (k, j)

/-- The out-degree marginal of `copulaEdgeDist P hz hbal C` equals `(k + 1) p_{k+1}^+ / z`. -/
theorem outMarginalQ_copulaEdgeDist {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) (k : Fin K) :
    outMarginalQ (copulaEdgeDist P hz hbal C) k =
      ((k : ℕ) + 1 : ℝ) * outMarginalP P k.succ / meanOutDegree P := by
  rw [outMarginalQ_eq_sum]
  simpa [copulaEdgeDist_apply, copulaEdgeWeight] using sum_copulaEdgeWeight_row P hz hbal C k

/-- The in-degree marginal of `copulaEdgeDist P hz hbal C` equals `(j + 1) p_{j+1}^- / z`. -/
theorem inMarginalQ_copulaEdgeDist {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (hz : 0 < meanOutDegree P) (hbal : meanInDegree P = meanOutDegree P)
    (C : ProbabilityTheory.Copula) (j : Fin J) :
    inMarginalQ (copulaEdgeDist P hz hbal C) j =
      ((j : ℕ) + 1 : ℝ) * inMarginalP P j.succ / meanOutDegree P := by
  rw [inMarginalQ_eq_sum]
  simpa [copulaEdgeDist_apply, copulaEdgeWeight] using sum_copulaEdgeWeight_col P hz hbal C j

/-- For every bivariate copula `C`, `copulaEdgeDist P hz hbal C` satisfies the consistency
conditions with `P`. -/
theorem isConsistentDegreeDist_copulaEdgeDist {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) (C : ProbabilityTheory.Copula) :
    IsConsistentDegreeDist P (copulaEdgeDist P hz hbal C) :=
  ⟨outMarginalQ_copulaEdgeDist P hz hbal C, inMarginalQ_copulaEdgeDist P hz hbal C⟩

/-- Under the independence copula `Copula.indep`, the edge-type mass at `(k, j)` factors as
`(k + 1) * (j + 1) * p_{k+1}^+ * p_{j+1}^- / z^2`. -/
theorem copulaEdgeDist_indep_apply {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) (k : Fin K) (j : Fin J) :
    (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.indep (k, j)).toReal =
      ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * outMarginalP P k.succ *
        inMarginalP P j.succ / meanOutDegree P ^ 2 := by
  rw [copulaEdgeDist_apply, ProbabilityTheory.Copula.rectVol_def]
  simp only [ProbabilityTheory.Copula.indep_apply, coe_edgeOutCdfUnit, coe_edgeInCdfUnit]
  rw [show ∀ a b c d : ℝ, a * b - a * d - c * b + c * d = (a - c) * (b - d) from fun _ _ _ _ ↦
    by ring, edgeOutCdf_succ, edgeInCdf_succ]
  ring

end CopulaConstruction

section AssortativityAndHoeffding

/-- Mean out-degree of an edge-type distribution `Q`. -/
noncomputable def edgeOutMean {J K : ℕ} (Q : PMF (Fin K × Fin J)) : ℝ :=
  ∑ k : Fin K, ((k : ℕ) + 1 : ℝ) * outMarginalQ Q k

/-- Unfolding formula for `edgeOutMean`. -/
lemma edgeOutMean_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeOutMean Q = ∑ k : Fin K, ((k : ℕ) + 1 : ℝ) * outMarginalQ Q k := rfl

/-- Mean in-degree of an edge-type distribution `Q`. -/
noncomputable def edgeInMean {J K : ℕ} (Q : PMF (Fin K × Fin J)) : ℝ :=
  ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * inMarginalQ Q j

/-- Unfolding formula for `edgeInMean`. -/
lemma edgeInMean_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeInMean Q = ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * inMarginalQ Q j := rfl

/-- Out-degree variance of an edge-type distribution `Q`. -/
noncomputable def edgeOutVar {J K : ℕ} (Q : PMF (Fin K × Fin J)) : ℝ :=
  ∑ k : Fin K, ((k : ℕ) + 1 : ℝ) ^ 2 * outMarginalQ Q k - edgeOutMean Q ^ 2

/-- Unfolding formula for `edgeOutVar`. -/
lemma edgeOutVar_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeOutVar Q = ∑ k : Fin K, ((k : ℕ) + 1 : ℝ) ^ 2 * outMarginalQ Q k - edgeOutMean Q ^ 2 :=
  rfl

/-- In-degree variance of an edge-type distribution `Q`. -/
noncomputable def edgeInVar {J K : ℕ} (Q : PMF (Fin K × Fin J)) : ℝ :=
  ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) ^ 2 * inMarginalQ Q j - edgeInMean Q ^ 2

/-- Unfolding formula for `edgeInVar`. -/
lemma edgeInVar_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeInVar Q = ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) ^ 2 * inMarginalQ Q j - edgeInMean Q ^ 2 := rfl

/-- Centered-square representation of `edgeOutVar`. -/
theorem edgeOutVar_eq_sum_sq {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeOutVar Q = ∑ k : Fin K, (((k : ℕ) + 1 : ℝ) - edgeOutMean Q) ^ 2 * outMarginalQ Q k := by
  have hexp : ∀ k : Fin K, (((k : ℕ) + 1 : ℝ) - edgeOutMean Q) ^ 2 * outMarginalQ Q k =
      ((k : ℕ) + 1 : ℝ) ^ 2 * outMarginalQ Q k -
        2 * edgeOutMean Q * (((k : ℕ) + 1 : ℝ) * outMarginalQ Q k) +
        edgeOutMean Q ^ 2 * outMarginalQ Q k := fun k ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← edgeOutMean_def, sum_outMarginalQ, edgeOutVar_def]
  ring

/-- Nonnegativity of `edgeOutVar`. -/
lemma edgeOutVar_nonneg {J K : ℕ} (Q : PMF (Fin K × Fin J)) : 0 ≤ edgeOutVar Q := by
  rw [edgeOutVar_eq_sum_sq]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (outMarginalQ_nonneg Q k)

/-- Centered-square representation of `edgeInVar`. -/
theorem edgeInVar_eq_sum_sq {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeInVar Q = ∑ j : Fin J, (((j : ℕ) + 1 : ℝ) - edgeInMean Q) ^ 2 * inMarginalQ Q j := by
  have hexp : ∀ j : Fin J, (((j : ℕ) + 1 : ℝ) - edgeInMean Q) ^ 2 * inMarginalQ Q j =
      ((j : ℕ) + 1 : ℝ) ^ 2 * inMarginalQ Q j -
        2 * edgeInMean Q * (((j : ℕ) + 1 : ℝ) * inMarginalQ Q j) +
        edgeInMean Q ^ 2 * inMarginalQ Q j := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← edgeInMean_def, sum_inMarginalQ, edgeInVar_def]
  ring

/-- Nonnegativity of `edgeInVar`. -/
lemma edgeInVar_nonneg {J K : ℕ} (Q : PMF (Fin K × Fin J)) : 0 ≤ edgeInVar Q := by
  rw [edgeInVar_eq_sum_sq]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (inMarginalQ_nonneg Q j)

/-- Degree covariance of an edge-type distribution `Q`. -/
noncomputable def edgeCov {J K : ℕ} (Q : PMF (Fin K × Fin J)) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
    ((Q (k, j)).toReal - outMarginalQ Q k * inMarginalQ Q j)

/-- Unfolding formula for `edgeCov`. -/
lemma edgeCov_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeCov Q = ∑ k : Fin K, ∑ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
      ((Q (k, j)).toReal - outMarginalQ Q k * inMarginalQ Q j) := rfl

/-- Centered product representation of `edgeCov`. -/
theorem edgeCov_eq_centered {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeCov Q = ∑ k : Fin K, ∑ j : Fin J,
      (((k : ℕ) + 1 : ℝ) - edgeOutMean Q) * (((j : ℕ) + 1 : ℝ) - edgeInMean Q) *
        (Q (k, j)).toReal := by
  have h1 : edgeCov Q =
      (∑ k : Fin K, ∑ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * (Q (k, j)).toReal) -
        edgeOutMean Q * edgeInMean Q := by
    rw [edgeCov_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ k : Fin K, ∑ j : Fin J,
          ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * (outMarginalQ Q k * inMarginalQ Q j)
          = ∑ k : Fin K, ((k : ℕ) + 1 : ℝ) * outMarginalQ Q k * edgeInMean Q := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [show ∀ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
              (outMarginalQ Q k * inMarginalQ Q j) = ((k : ℕ) + 1 : ℝ) * outMarginalQ Q k *
                (((j : ℕ) + 1 : ℝ) * inMarginalQ Q j) from fun _ ↦ by ring,
              ← Finset.mul_sum, ← edgeInMean_def]
      _ = edgeOutMean Q * edgeInMean Q := by rw [← Finset.sum_mul, ← edgeOutMean_def]
  have hexp : ∀ k : Fin K, ∀ j : Fin J,
      (((k : ℕ) + 1 : ℝ) - edgeOutMean Q) * (((j : ℕ) + 1 : ℝ) - edgeInMean Q) *
        (Q (k, j)).toReal =
      ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) * (Q (k, j)).toReal -
        edgeInMean Q * (((k : ℕ) + 1 : ℝ) * (Q (k, j)).toReal) -
        edgeOutMean Q * (((j : ℕ) + 1 : ℝ) * (Q (k, j)).toReal) +
        edgeOutMean Q * edgeInMean Q * (Q (k, j)).toReal := fun _ _ ↦ by ring
  have hs1 : ∑ k : Fin K, ∑ j : Fin J,
      edgeInMean Q * (((k : ℕ) + 1 : ℝ) * (Q (k, j)).toReal) =
      edgeInMean Q * edgeOutMean Q := by
    simp_rw [← Finset.mul_sum, ← outMarginalQ_eq_sum, edgeOutMean_def]
  have hs2 : ∑ k : Fin K, ∑ j : Fin J,
      edgeOutMean Q * (((j : ℕ) + 1 : ℝ) * (Q (k, j)).toReal) =
      edgeOutMean Q * edgeInMean Q := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← inMarginalQ_eq_sum, edgeInMean_def]
  have hs3 : ∑ k : Fin K, ∑ j : Fin J, edgeOutMean Q * edgeInMean Q * (Q (k, j)).toReal =
      edgeOutMean Q * edgeInMean Q := by
    simp_rw [← Finset.mul_sum]
    rw [← Fintype.sum_prod_type', Q.sum_toReal_eq_one, mul_one]
  rw [h1]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs3]
  ring

/-- Covariance Cauchy–Schwarz inequality: `edgeCov Q ^ 2 ≤ edgeOutVar Q * edgeInVar Q`. -/
theorem edgeCov_sq_le_var_mul {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeCov Q ^ 2 ≤ edgeOutVar Q * edgeInVar Q := by
  let f : Fin K × Fin J → ℝ := fun x ↦
    (((x.1 : ℕ) + 1 : ℝ) - edgeOutMean Q) * Real.sqrt (Q x).toReal
  let g : Fin K × Fin J → ℝ := fun x ↦
    (((x.2 : ℕ) + 1 : ℝ) - edgeInMean Q) * Real.sqrt (Q x).toReal
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hfg : ∑ x : Fin K × Fin J, f x * g x = edgeCov Q := by
    rw [edgeCov_eq_centered, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f, g]
    rw [show (((k : ℕ) + 1 : ℝ) - edgeOutMean Q) * Real.sqrt (Q (k, j)).toReal *
        ((((j : ℕ) + 1 : ℝ) - edgeInMean Q) * Real.sqrt (Q (k, j)).toReal) =
        (((k : ℕ) + 1 : ℝ) - edgeOutMean Q) * (((j : ℕ) + 1 : ℝ) - edgeInMean Q) *
          (Real.sqrt (Q (k, j)).toReal * Real.sqrt (Q (k, j)).toReal) by ring,
      Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hf2 : ∑ x : Fin K × Fin J, f x ^ 2 = edgeOutVar Q := by
    rw [edgeOutVar_eq_sum_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [show ∀ j : Fin J, f (k, j) ^ 2 =
      (((k : ℕ) + 1 : ℝ) - edgeOutMean Q) ^ 2 * (Q (k, j)).toReal from fun j ↦ by
      dsimp [f]; rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg],
      ← Finset.mul_sum, ← outMarginalQ_eq_sum]
  have hg2 : ∑ x : Fin K × Fin J, g x ^ 2 = edgeInVar Q := by
    rw [edgeInVar_eq_sum_sq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [show ∀ k : Fin K, g (k, j) ^ 2 =
      (((j : ℕ) + 1 : ℝ) - edgeInMean Q) ^ 2 * (Q (k, j)).toReal from fun k ↦ by
      dsimp [g]; rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg],
      ← Finset.mul_sum, ← inMarginalQ_eq_sum]
  rwa [hfg, hf2, hg2] at hcs

/-- Pearson's assortativity coefficient $\rho_Q$ of an edge-type distribution `Q`. -/
noncomputable def assortativityCoeff {J K : ℕ} (Q : PMF (Fin K × Fin J)) : ℝ :=
  edgeCov Q / (Real.sqrt (edgeOutVar Q) * Real.sqrt (edgeInVar Q))

/-- Unfolding formula for `assortativityCoeff`. -/
lemma assortativityCoeff_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    assortativityCoeff Q = edgeCov Q / (Real.sqrt (edgeOutVar Q) * Real.sqrt (edgeInVar Q)) :=
  rfl

/-- The assortativity coefficient always has absolute value at most $1$. -/
theorem abs_assortativityCoeff_le_one {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    |assortativityCoeff Q| ≤ 1 := by
  rw [assortativityCoeff_def, abs_div]
  set d := Real.sqrt (edgeOutVar Q) * Real.sqrt (edgeInVar Q)
  have hd_nonneg : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hd_nonneg]
  by_cases hd : d = 0
  · simp [hd]
  · rw [div_le_one (hd_nonneg.lt_of_ne' hd)]
    dsimp [d]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (edgeOutVar_nonneg Q)]
    exact Real.sqrt_le_sqrt (edgeCov_sq_le_var_mul Q)

/-- The assortativity coefficient lies in $[-1, 1]$. -/
theorem assortativityCoeff_mem_Icc {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    -1 ≤ assortativityCoeff Q ∧ assortativityCoeff Q ≤ 1 :=
  abs_le.mp (abs_assortativityCoeff_le_one Q)

private lemma edgeOutMean_eq_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q₁ Q₂ : PMF (Fin K × Fin J)}
    (h₁ : IsConsistentDegreeDist P Q₁) (h₂ : IsConsistentDegreeDist P Q₂) :
    edgeOutMean Q₁ = edgeOutMean Q₂ :=
  Finset.sum_congr rfl fun k _ ↦ by rw [h₁.satisfiesC1 k, h₂.satisfiesC1 k]

private lemma edgeInMean_eq_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q₁ Q₂ : PMF (Fin K × Fin J)}
    (h₁ : IsConsistentDegreeDist P Q₁) (h₂ : IsConsistentDegreeDist P Q₂) :
    edgeInMean Q₁ = edgeInMean Q₂ :=
  Finset.sum_congr rfl fun j _ ↦ by rw [h₁.satisfiesC2 j, h₂.satisfiesC2 j]

private lemma edgeOutVar_eq_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q₁ Q₂ : PMF (Fin K × Fin J)}
    (h₁ : IsConsistentDegreeDist P Q₁) (h₂ : IsConsistentDegreeDist P Q₂) :
    edgeOutVar Q₁ = edgeOutVar Q₂ := by
  rw [edgeOutVar_def, edgeOutVar_def, edgeOutMean_eq_of_consistent h₁ h₂]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [h₁.satisfiesC1 k, h₂.satisfiesC1 k]

private lemma edgeInVar_eq_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q₁ Q₂ : PMF (Fin K × Fin J)}
    (h₁ : IsConsistentDegreeDist P Q₁) (h₂ : IsConsistentDegreeDist P Q₂) :
    edgeInVar Q₁ = edgeInVar Q₂ := by
  rw [edgeInVar_def, edgeInVar_def, edgeInMean_eq_of_consistent h₁ h₂]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [h₁.satisfiesC2 j, h₂.satisfiesC2 j]

private lemma sum_nat_add_one_mul_sub_general {N : ℕ} (g : Fin (N + 1) → ℝ) :
    ∑ i : Fin N, ((i : ℕ) + 1 : ℝ) * (g i.succ - g i.castSucc) =
      (N : ℝ) * g (Fin.last N) - ∑ i : Fin N, g i.castSucc := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih fun x ↦ g x.castSucc
    have hlast : (Fin.last N).succ = Fin.last (N + 1) := by ext; simp
    simp only [← Fin.castSucc_succ, Fin.val_castSucc, Fin.val_last]
    rw [hstep, Fin.sum_univ_castSucc, hlast]
    push_cast; ring

private lemma sum_nat_add_one_mul_sub {N : ℕ} (g : Fin (N + 1) → ℝ)
    (h0 : g 0 = 0) (hlast : g (Fin.last N) = 0) :
    ∑ i : Fin N, ((i : ℕ) + 1 : ℝ) * (g i.succ - g i.castSucc) = - ∑ i : Fin N, g i.succ := by
  have h1 := sum_nat_add_one_mul_sub_general g
  rw [hlast, mul_zero, zero_sub] at h1
  have h2 := sum_sub_castSucc_succ g
  rw [hlast, h0, sub_zero, Finset.sum_sub_distrib, sub_eq_zero] at h2
  rw [h1, h2]

/-- Discrete joint cumulative distribution function of an edge-type distribution `Q`. -/
noncomputable def edgeJointCdf {J K : ℕ} (Q : PMF (Fin K × Fin J))
    (k : Fin (K + 1)) (j : Fin (J + 1)) : ℝ :=
  ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k'.succ ≤ k),
    ∑ j' ∈ Finset.univ.filter (fun j' : Fin J ↦ j'.succ ≤ j), (Q (k', j')).toReal

/-- Discrete out-degree cumulative distribution function of `Q`. -/
noncomputable def edgeOutMarginalCdf {J K : ℕ} (Q : PMF (Fin K × Fin J))
    (k : Fin (K + 1)) : ℝ :=
  ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k'.succ ≤ k), outMarginalQ Q k'

/-- Discrete in-degree cumulative distribution function of `Q`. -/
noncomputable def edgeInMarginalCdf {J K : ℕ} (Q : PMF (Fin K × Fin J))
    (j : Fin (J + 1)) : ℝ :=
  ∑ j' ∈ Finset.univ.filter (fun j' : Fin J ↦ j'.succ ≤ j), inMarginalQ Q j'

private lemma filter_succ_le_zero {N : ℕ} :
    Finset.univ.filter (fun i : Fin N ↦ i.succ ≤ 0) = ∅ := by ext i; simp

private lemma filter_succ_le_last {N : ℕ} :
    Finset.univ.filter (fun i : Fin N ↦ i.succ ≤ Fin.last N) = Finset.univ := by
  ext i; simp [Fin.le_last]

private lemma filter_succ_le_succ {N : ℕ} (i₀ : Fin N) :
    Finset.univ.filter (fun i : Fin N ↦ i.succ ≤ i₀.succ) =
      insert i₀ (Finset.univ.filter (fun i : Fin N ↦ i.succ ≤ i₀.castSucc)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  omega

private lemma notMem_filter_succ_le_castSucc {N : ℕ} (i₀ : Fin N) :
    i₀ ∉ Finset.univ.filter (fun i : Fin N ↦ i.succ ≤ i₀.castSucc) := by
  simp [Fin.le_iff_val_le_val]

private lemma edgeJointCdf_zero_left {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin (J + 1)) :
    edgeJointCdf Q 0 j = 0 := by simp [edgeJointCdf]

private lemma edgeJointCdf_zero_right {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin (K + 1)) :
    edgeJointCdf Q k 0 = 0 := by simp [edgeJointCdf]

private lemma edgeOutMarginalCdf_zero {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeOutMarginalCdf Q 0 = 0 := by simp [edgeOutMarginalCdf]

private lemma edgeInMarginalCdf_zero {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeInMarginalCdf Q 0 = 0 := by simp [edgeInMarginalCdf]

private lemma edgeOutMarginalCdf_last {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeOutMarginalCdf Q (Fin.last K) = 1 := by simp [edgeOutMarginalCdf, filter_succ_le_last]

private lemma edgeInMarginalCdf_last {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeInMarginalCdf Q (Fin.last J) = 1 := by simp [edgeInMarginalCdf, filter_succ_le_last]

private lemma edgeJointCdf_last_left {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin (J + 1)) :
    edgeJointCdf Q (Fin.last K) j = edgeInMarginalCdf Q j := by
  rw [edgeJointCdf, filter_succ_le_last, edgeInMarginalCdf, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j' _ ↦ (inMarginalQ_eq_sum Q j').symm

private lemma edgeJointCdf_last_right {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin (K + 1)) :
    edgeJointCdf Q k (Fin.last J) = edgeOutMarginalCdf Q k := by
  rw [edgeJointCdf, edgeOutMarginalCdf]
  exact Finset.sum_congr rfl fun k' _ ↦ by rw [filter_succ_le_last, outMarginalQ_eq_sum]

private lemma edgeOutMarginalCdf_sub {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin K) :
    edgeOutMarginalCdf Q k.succ - edgeOutMarginalCdf Q k.castSucc = outMarginalQ Q k := by
  rw [edgeOutMarginalCdf, edgeOutMarginalCdf, filter_succ_le_succ,
    Finset.sum_insert (notMem_filter_succ_le_castSucc k)]
  ring

private lemma edgeInMarginalCdf_sub {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin J) :
    edgeInMarginalCdf Q j.succ - edgeInMarginalCdf Q j.castSucc = inMarginalQ Q j := by
  rw [edgeInMarginalCdf, edgeInMarginalCdf, filter_succ_le_succ,
    Finset.sum_insert (notMem_filter_succ_le_castSucc j)]
  ring

private lemma edgeJointCdf_rect {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin K) (j : Fin J) :
    edgeJointCdf Q k.succ j.succ - edgeJointCdf Q k.succ j.castSucc -
        edgeJointCdf Q k.castSucc j.succ + edgeJointCdf Q k.castSucc j.castSucc =
      (Q (k, j)).toReal := by
  have hrow : ∀ j' : Fin (J + 1),
      edgeJointCdf Q k.succ j' - edgeJointCdf Q k.castSucc j' =
        ∑ j'' ∈ Finset.univ.filter (fun j'' : Fin J ↦ j''.succ ≤ j'), (Q (k, j'')).toReal := by
    intro j'
    rw [edgeJointCdf, edgeJointCdf, filter_succ_le_succ,
      Finset.sum_insert (notMem_filter_succ_le_castSucc k)]
    ring
  rw [show edgeJointCdf Q k.succ j.succ - edgeJointCdf Q k.succ j.castSucc -
      edgeJointCdf Q k.castSucc j.succ + edgeJointCdf Q k.castSucc j.castSucc =
    (edgeJointCdf Q k.succ j.succ - edgeJointCdf Q k.castSucc j.succ) -
      (edgeJointCdf Q k.succ j.castSucc - edgeJointCdf Q k.castSucc j.castSucc) by ring,
    hrow j.succ, hrow j.castSucc, filter_succ_le_succ,
    Finset.sum_insert (notMem_filter_succ_le_castSucc j)]
  ring

private lemma sum_hoeffding_rect {J K : ℕ} (Δ : Fin (K + 1) → Fin (J + 1) → ℝ)
    (h0L : ∀ j, Δ 0 j = 0) (hlastL : ∀ j, Δ (Fin.last K) j = 0)
    (h0R : ∀ k, Δ k 0 = 0) (hlastR : ∀ k, Δ k (Fin.last J) = 0) :
    ∑ k : Fin K, ∑ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
        (Δ k.succ j.succ - Δ k.succ j.castSucc - Δ k.castSucc j.succ + Δ k.castSucc j.castSucc) =
      ∑ k : Fin K, ∑ j : Fin J, Δ k.succ j.succ := by
  let h : Fin (K + 1) → ℝ := fun k ↦ ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * (Δ k j.succ - Δ k j.castSucc)
  have h_eq : ∀ k : Fin (K + 1), h k = - ∑ j : Fin J, Δ k j.succ := fun k ↦
    sum_nat_add_one_mul_sub (Δ k) (h0R k) (hlastR k)
  have hterm : ∀ k : Fin K, ∑ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
      (Δ k.succ j.succ - Δ k.succ j.castSucc - Δ k.castSucc j.succ + Δ k.castSucc j.castSucc) =
      ((k : ℕ) + 1 : ℝ) * (h k.succ - h k.castSucc) := fun k ↦ by
    dsimp [h]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [sum_nat_add_one_mul_sub h (by simp [h, h0L]) (by simp [h, hlastL])]
  simp_rw [h_eq, Finset.sum_neg_distrib, neg_neg]

/-- **Discrete Hoeffding covariance identity**: for any edge-type distribution `Q`, `edgeCov Q`
equals the sum of joint-minus-product CDF differences. -/
theorem edgeCov_eq_hoeffding {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    edgeCov Q = ∑ k : Fin K, ∑ j : Fin J,
      (edgeJointCdf Q k.succ j.succ -
        edgeOutMarginalCdf Q k.succ * edgeInMarginalCdf Q j.succ) := by
  let Δ : Fin (K + 1) → Fin (J + 1) → ℝ := fun k j ↦
    edgeJointCdf Q k j - edgeOutMarginalCdf Q k * edgeInMarginalCdf Q j
  have h0L : ∀ j, Δ 0 j = 0 := fun j ↦ by simp [Δ, edgeJointCdf_zero_left, edgeOutMarginalCdf_zero]
  have hlastL : ∀ j, Δ (Fin.last K) j = 0 := fun j ↦ by
    simp [Δ, edgeJointCdf_last_left, edgeOutMarginalCdf_last]
  have h0R : ∀ k, Δ k 0 = 0 := fun k ↦ by simp [Δ, edgeJointCdf_zero_right, edgeInMarginalCdf_zero]
  have hlastR : ∀ k, Δ k (Fin.last J) = 0 := fun k ↦ by
    simp [Δ, edgeJointCdf_last_right, edgeInMarginalCdf_last]
  rw [← sum_hoeffding_rect Δ h0L hlastL h0R hlastR, edgeCov_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff :
      Δ k.succ j.succ - Δ k.succ j.castSucc - Δ k.castSucc j.succ + Δ k.castSucc j.castSucc =
        (Q (k, j)).toReal - outMarginalQ Q k * inMarginalQ Q j := by
    have hsplit :
        Δ k.succ j.succ - Δ k.succ j.castSucc - Δ k.castSucc j.succ + Δ k.castSucc j.castSucc =
        (edgeJointCdf Q k.succ j.succ - edgeJointCdf Q k.succ j.castSucc -
            edgeJointCdf Q k.castSucc j.succ + edgeJointCdf Q k.castSucc j.castSucc) -
          (edgeOutMarginalCdf Q k.succ - edgeOutMarginalCdf Q k.castSucc) *
            (edgeInMarginalCdf Q j.succ - edgeInMarginalCdf Q j.castSucc) := by dsimp [Δ]; ring
    rw [hsplit, edgeJointCdf_rect, edgeOutMarginalCdf_sub, edgeInMarginalCdf_sub]
  rw [hdiff]

private lemma edgeJointCdf_copulaEdgeDist {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) (C : ProbabilityTheory.Copula)
    (k : Fin (K + 1)) (j : Fin (J + 1)) :
    edgeJointCdf (copulaEdgeDist P hz hbal C) k j =
      C (edgeOutCdfUnit P hz k) (edgeInCdfUnit P hz hbal j) := by
  let Q := copulaEdgeDist P hz hbal C
  have hinner : ∀ k' : Fin K,
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin J ↦ j'.succ ≤ j), (Q (k', j')).toReal =
        C (edgeOutCdfUnit P hz k'.succ) (edgeInCdfUnit P hz hbal j) -
          C (edgeOutCdfUnit P hz k'.castSucc) (edgeInCdfUnit P hz hbal j) := by
    intro k'
    induction j using Fin.inductionOn with
    | zero => simp
    | succ j₀ ihj =>
      rw [filter_succ_le_succ, Finset.sum_insert (notMem_filter_succ_le_castSucc j₀), ihj]
      simp only [Q, copulaEdgeDist_apply, ProbabilityTheory.Copula.rectVol_def]
      ring
  induction k using Fin.inductionOn with
  | zero => simp [edgeJointCdf_zero_left]
  | succ k₀ ihk =>
    rw [edgeJointCdf, filter_succ_le_succ, Finset.sum_insert (notMem_filter_succ_le_castSucc k₀)]
    change (∑ j' ∈ Finset.univ.filter (fun j' : Fin J ↦ j'.succ ≤ j), (Q (k₀, j')).toReal) +
        edgeJointCdf Q k₀.castSucc j =
      C (edgeOutCdfUnit P hz k₀.succ) (edgeInCdfUnit P hz hbal j)
    rw [hinner k₀, ihk]
    ring

private lemma edgeOutMarginalCdf_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hQ : IsConsistentDegreeDist P Q) (k : Fin (K + 1)) :
    edgeOutMarginalCdf Q k = edgeOutCdf P k := by
  induction k using Fin.inductionOn with
  | zero => simp [edgeOutMarginalCdf_zero]
  | succ k₀ ih =>
    rw [edgeOutMarginalCdf, filter_succ_le_succ,
      Finset.sum_insert (notMem_filter_succ_le_castSucc k₀)]
    change outMarginalQ Q k₀ + edgeOutMarginalCdf Q k₀.castSucc = edgeOutCdf P k₀.succ
    rw [ih, hQ.satisfiesC1 k₀, edgeOutCdf_succ]
    ring

private lemma edgeInMarginalCdf_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hQ : IsConsistentDegreeDist P Q) (j : Fin (J + 1)) :
    edgeInMarginalCdf Q j = edgeInCdf P j := by
  induction j using Fin.inductionOn with
  | zero => simp [edgeInMarginalCdf_zero]
  | succ j₀ ih =>
    rw [edgeInMarginalCdf, filter_succ_le_succ,
      Finset.sum_insert (notMem_filter_succ_le_castSucc j₀)]
    change inMarginalQ Q j₀ + edgeInMarginalCdf Q j₀.castSucc = edgeInCdf P j₀.succ
    rw [ih, hQ.satisfiesC2 j₀, edgeInCdf_succ]
    ring

/-- **Hoeffding representation of edge covariance** for the copula edge distribution. -/
theorem edgeCov_copulaEdgeDist_eq_hoeffding {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) (C : ProbabilityTheory.Copula) :
    edgeCov (copulaEdgeDist P hz hbal C) = ∑ k : Fin K, ∑ j : Fin J,
      (C (edgeOutCdfUnit P hz k.succ) (edgeInCdfUnit P hz hbal j.succ) -
        (edgeOutCdfUnit P hz k.succ : ℝ) * (edgeInCdfUnit P hz hbal j.succ : ℝ)) := by
  have hc := isConsistentDegreeDist_copulaEdgeDist P hz hbal C
  rw [edgeCov_eq_hoeffding]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeJointCdf_copulaEdgeDist, edgeOutMarginalCdf_of_consistent hc,
    edgeInMarginalCdf_of_consistent hc, coe_edgeOutCdfUnit, coe_edgeInCdfUnit]

/-- **Hoeffding representation of the assortativity coefficient** for `copulaEdgeDist`. -/
theorem assortativityCoeff_copulaEdgeDist_eq_hoeffding {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) (C : ProbabilityTheory.Copula) :
    assortativityCoeff (copulaEdgeDist P hz hbal C) =
      (∑ k : Fin K, ∑ j : Fin J,
        (C (edgeOutCdfUnit P hz k.succ) (edgeInCdfUnit P hz hbal j.succ) -
          (edgeOutCdfUnit P hz k.succ : ℝ) * (edgeInCdfUnit P hz hbal j.succ : ℝ))) /
        (Real.sqrt (edgeOutVar (copulaEdgeDist P hz hbal C)) *
          Real.sqrt (edgeInVar (copulaEdgeDist P hz hbal C))) := by
  rw [assortativityCoeff_def, edgeCov_copulaEdgeDist_eq_hoeffding]

/-- Monotonicity of `assortativityCoeff (copulaEdgeDist P hz hbal C)` in the concordance order
`C₁ ≤ C₂`. -/
theorem assortativityCoeff_copulaEdgeDist_mono {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) {C₁ C₂ : ProbabilityTheory.Copula} (hC : C₁ ≤ C₂) :
    assortativityCoeff (copulaEdgeDist P hz hbal C₁) ≤
      assortativityCoeff (copulaEdgeDist P hz hbal C₂) := by
  have hc₁ := isConsistentDegreeDist_copulaEdgeDist P hz hbal C₁
  have hc₂ := isConsistentDegreeDist_copulaEdgeDist P hz hbal C₂
  rw [assortativityCoeff_def, assortativityCoeff_def,
    edgeOutVar_eq_of_consistent hc₁ hc₂, edgeInVar_eq_of_consistent hc₁ hc₂]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [edgeCov_copulaEdgeDist_eq_hoeffding, edgeCov_copulaEdgeDist_eq_hoeffding]
  exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ sub_le_sub_right (hC _ _) _

private lemma frechetLower_le_edgeJointCdf {J K : ℕ} (Q : PMF (Fin K × Fin J))
    (k : Fin (K + 1)) (j : Fin (J + 1)) :
    max (edgeOutMarginalCdf Q k + edgeInMarginalCdf Q j - 1) 0 ≤ edgeJointCdf Q k j := by
  refine max_le ?_ (Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦
    ENNReal.toReal_nonneg)
  let Sk := Finset.univ.filter (fun k' : Fin K ↦ k'.succ ≤ k)
  let Sj := Finset.univ.filter (fun j' : Fin J ↦ j'.succ ≤ j)
  have hcompl : 0 ≤ ∑ k' ∈ Finset.univ \ Sk, ∑ j' ∈ Finset.univ \ Sj, (Q (k', j')).toReal :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have h1 : (∑ k' ∈ Finset.univ \ Sk, ∑ j' ∈ Finset.univ \ Sj, (Q (k', j')).toReal) =
      ∑ k' ∈ Finset.univ \ Sk, (outMarginalQ Q k' - ∑ j' ∈ Sj, (Q (k', j')).toReal) := by
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ Sj), outMarginalQ_eq_sum]
  have h2 : (∑ k' ∈ Finset.univ \ Sk, (outMarginalQ Q k' - ∑ j' ∈ Sj, (Q (k', j')).toReal)) =
      (1 - edgeOutMarginalCdf Q k) - (edgeInMarginalCdf Q j - edgeJointCdf Q k j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sdiff_eq_sub (Finset.subset_univ Sk),
      sum_outMarginalQ, ← edgeOutMarginalCdf, sub_eq_sub_iff_add_eq_add]
    have hsplit : ∑ k' ∈ Finset.univ \ Sk, ∑ j' ∈ Sj, (Q (k', j')).toReal =
        (∑ k' : Fin K, ∑ j' ∈ Sj, (Q (k', j')).toReal) -
          ∑ k' ∈ Sk, ∑ j' ∈ Sj, (Q (k', j')).toReal :=
      Finset.sum_sdiff_eq_sub (Finset.subset_univ Sk)
    rw [hsplit, ← edgeJointCdf]
    have hin : ∑ k' : Fin K, ∑ j' ∈ Sj, (Q (k', j')).toReal = edgeInMarginalCdf Q j := by
      rw [Finset.sum_comm, edgeInMarginalCdf]
      exact Finset.sum_congr rfl fun j' _ ↦ (inMarginalQ_eq_sum Q j').symm
    rw [hin]
  linarith

private lemma edgeJointCdf_le_frechetUpper {J K : ℕ} (Q : PMF (Fin K × Fin J))
    (k : Fin (K + 1)) (j : Fin (J + 1)) :
    edgeJointCdf Q k j ≤ min (edgeOutMarginalCdf Q k) (edgeInMarginalCdf Q j) := by
  refine le_min ?_ ?_
  · rw [edgeJointCdf, edgeOutMarginalCdf]
    refine Finset.sum_le_sum fun k' _ ↦ ?_
    rw [outMarginalQ_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      ENNReal.toReal_nonneg
  · rw [edgeJointCdf, Finset.sum_comm, edgeInMarginalCdf]
    refine Finset.sum_le_sum fun j' _ ↦ ?_
    rw [inMarginalQ_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      ENNReal.toReal_nonneg

/-- **Universal Fréchet–Hoeffding lower bound**: every consistent edge-type distribution `Q` has
assortativity at least that of the countermonotonicity copula `Copula.frechetLower`. -/
theorem frechetLower_le_assortativityCoeff_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hQ : IsConsistentDegreeDist P Q) :
    assortativityCoeff (copulaEdgeDist P hQ.meanOutDegree_pos hQ.meanInDegree_eq
      ProbabilityTheory.Copula.frechetLower) ≤ assortativityCoeff Q := by
  have hc := isConsistentDegreeDist_copulaEdgeDist P hQ.meanOutDegree_pos hQ.meanInDegree_eq
    ProbabilityTheory.Copula.frechetLower
  rw [assortativityCoeff_def, assortativityCoeff_def,
    edgeOutVar_eq_of_consistent hc hQ, edgeInVar_eq_of_consistent hc hQ]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [edgeCov_copulaEdgeDist_eq_hoeffding, edgeCov_eq_hoeffding]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hlb := frechetLower_le_edgeJointCdf Q k.succ j.succ
  rw [edgeOutMarginalCdf_of_consistent hQ, edgeInMarginalCdf_of_consistent hQ] at hlb ⊢
  have hlb' : ProbabilityTheory.Copula.frechetLower
      (edgeOutCdfUnit P hQ.meanOutDegree_pos k.succ)
      (edgeInCdfUnit P hQ.meanOutDegree_pos hQ.meanInDegree_eq j.succ) ≤
      edgeJointCdf Q k.succ j.succ := by
    simpa [ProbabilityTheory.Copula.frechetLower_apply] using hlb
  exact sub_le_sub_right hlb' _

/-- **Universal Fréchet–Hoeffding upper bound**: every consistent edge-type distribution `Q` has
assortativity at most that of the comonotonicity copula `Copula.frechetUpper`. -/
theorem assortativityCoeff_le_frechetUpper_of_consistent {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hQ : IsConsistentDegreeDist P Q) :
    assortativityCoeff Q ≤ assortativityCoeff (copulaEdgeDist P hQ.meanOutDegree_pos
      hQ.meanInDegree_eq ProbabilityTheory.Copula.frechetUpper) := by
  have hc := isConsistentDegreeDist_copulaEdgeDist P hQ.meanOutDegree_pos hQ.meanInDegree_eq
    ProbabilityTheory.Copula.frechetUpper
  rw [assortativityCoeff_def, assortativityCoeff_def,
    edgeOutVar_eq_of_consistent hQ hc, edgeInVar_eq_of_consistent hQ hc]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [edgeCov_copulaEdgeDist_eq_hoeffding, edgeCov_eq_hoeffding]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hub := edgeJointCdf_le_frechetUpper Q k.succ j.succ
  rw [edgeOutMarginalCdf_of_consistent hQ, edgeInMarginalCdf_of_consistent hQ] at hub ⊢
  have hub' : edgeJointCdf Q k.succ j.succ ≤
      ProbabilityTheory.Copula.frechetUpper
        (edgeOutCdfUnit P hQ.meanOutDegree_pos k.succ)
        (edgeInCdfUnit P hQ.meanOutDegree_pos hQ.meanInDegree_eq j.succ) := by
    simpa [ProbabilityTheory.Copula.frechetUpper_apply] using hub
  exact sub_le_sub_right hub' _

/-- Under the independence copula `Copula.indep`, the assortativity coefficient vanishes. -/
@[simp]
theorem assortativityCoeff_copulaEdgeDist_indep {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) :
    assortativityCoeff (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.indep) = 0 := by
  simp [assortativityCoeff_copulaEdgeDist_eq_hoeffding]

/-- The lower Fréchet–Hoeffding assortativity bound is always nonpositive. -/
theorem assortativityCoeff_frechetLower_nonpos {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) :
    assortativityCoeff (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.frechetLower) ≤ 0 := by
  have hle : ProbabilityTheory.Copula.frechetLower ≤ ProbabilityTheory.Copula.indep :=
    ProbabilityTheory.Copula.le_def.mpr fun u v ↦ by
      simpa [ProbabilityTheory.Copula.frechetLower_apply] using
        ProbabilityTheory.Copula.frechetLower_le ProbabilityTheory.Copula.indep u v
  simpa only [assortativityCoeff_copulaEdgeDist_indep] using
    assortativityCoeff_copulaEdgeDist_mono P hz hbal hle

/-- The upper Fréchet–Hoeffding assortativity bound is always nonnegative. -/
theorem assortativityCoeff_frechetUpper_nonneg {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) :
    0 ≤ assortativityCoeff (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.frechetUpper) := by
  have hle : ProbabilityTheory.Copula.indep ≤ ProbabilityTheory.Copula.frechetUpper :=
    ProbabilityTheory.Copula.le_def.mpr fun u v ↦ by
      simpa [ProbabilityTheory.Copula.frechetUpper_apply] using
        ProbabilityTheory.Copula.le_frechetUpper ProbabilityTheory.Copula.indep u v
  simpa only [assortativityCoeff_copulaEdgeDist_indep] using
    assortativityCoeff_copulaEdgeDist_mono P hz hbal hle

/-- Linearity of `edgeCov` under convex mixtures `Copula.mix`. -/
theorem edgeCov_copulaEdgeDist_mix {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P)
    (t : unitInterval) (C₁ C₂ : ProbabilityTheory.Copula) :
    edgeCov (copulaEdgeDist P hz hbal (ProbabilityTheory.Copula.mix t C₁ C₂)) =
      (1 - (t : ℝ)) * edgeCov (copulaEdgeDist P hz hbal C₁) +
        (t : ℝ) * edgeCov (copulaEdgeDist P hz hbal C₂) := by
  rw [edgeCov_copulaEdgeDist_eq_hoeffding, edgeCov_copulaEdgeDist_eq_hoeffding,
    edgeCov_copulaEdgeDist_eq_hoeffding]
  simp_rw [ProbabilityTheory.Copula.mix_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linearity of `assortativityCoeff` under convex mixtures `Copula.mix`. -/
theorem assortativityCoeff_copulaEdgeDist_mix {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P)
    (t : unitInterval) (C₁ C₂ : ProbabilityTheory.Copula) :
    assortativityCoeff (copulaEdgeDist P hz hbal (ProbabilityTheory.Copula.mix t C₁ C₂)) =
      (1 - (t : ℝ)) * assortativityCoeff (copulaEdgeDist P hz hbal C₁) +
        (t : ℝ) * assortativityCoeff (copulaEdgeDist P hz hbal C₂) := by
  have hm := isConsistentDegreeDist_copulaEdgeDist P hz hbal
    (ProbabilityTheory.Copula.mix t C₁ C₂)
  have h1 := isConsistentDegreeDist_copulaEdgeDist P hz hbal C₁
  have h2 := isConsistentDegreeDist_copulaEdgeDist P hz hbal C₂
  rw [assortativityCoeff_def, assortativityCoeff_def, assortativityCoeff_def,
    edgeCov_copulaEdgeDist_mix, edgeOutVar_eq_of_consistent hm h1,
    edgeInVar_eq_of_consistent hm h1, edgeOutVar_eq_of_consistent h2 h1,
    edgeInVar_eq_of_consistent h2 h1]
  ring

/-- **Convex-mixture intermediate-value attainment**: every assortativity value between the
Fréchet–Hoeffding bounds is attained by a convex mixture of `Copula.frechetLower` and
`Copula.frechetUpper`. -/
theorem exists_mix_assortativityCoeff_eq {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (hz : 0 < meanOutDegree P)
    (hbal : meanInDegree P = meanOutDegree P) {r : ℝ}
    (hr : r ∈ Set.Icc
      (assortativityCoeff (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.frechetLower))
      (assortativityCoeff (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.frechetUpper))) :
    ∃ lmbda : unitInterval,
      assortativityCoeff (copulaEdgeDist P hz hbal
        (ProbabilityTheory.Copula.mix lmbda ProbabilityTheory.Copula.frechetLower
          ProbabilityTheory.Copula.frechetUpper)) = r := by
  set ρL := assortativityCoeff (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.frechetLower)
  set ρU := assortativityCoeff (copulaEdgeDist P hz hbal ProbabilityTheory.Copula.frechetUpper)
  rcases eq_or_lt_of_le (hr.1.trans hr.2) with heq | hlt
  · refine ⟨0, ?_⟩
    rw [assortativityCoeff_copulaEdgeDist_mix]
    have hrl : r = ρL := le_antisymm (hr.2.trans_eq heq.symm) hr.1
    rw [hrl]
    simp; rfl
  · have hden : 0 < ρU - ρL := sub_pos.mpr hlt
    let t : ℝ := (r - ρL) / (ρU - ρL)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hr.2 ρL)
    refine ⟨⟨t, ht0, ht1⟩, ?_⟩
    rw [assortativityCoeff_copulaEdgeDist_mix]
    change (1 - t) * ρL + t * ρU = r
    have ht_mul : t * (ρU - ρL) = r - ρL := div_mul_cancel₀ _ hden.ne'
    linarith

end AssortativityAndHoeffding

section DiagonalExample

/-- Weight function for the diagonal $J = K = 4$ node-type distribution $P_p$ concentrated on
`(2, 2)` and `(4, 4)`. -/
def diagNodeWeight (p : ℝ) (x : Fin 5 × Fin 5) : ℝ :=
  if x = (2, 2) then p else if x = (4, 4) then 1 - p else 0

/-- For $p \in (0, 1)$, `diagNodeWeight p` is a finite probability distribution. -/
lemma isProbDist_diagNodeWeight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.IsProbDist (diagNodeWeight p) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp [diagNodeWeight]; split_ifs <;> linarith
  · norm_num [diagNodeWeight, Fintype.sum_prod_type, Fin.sum_univ_five]

/-- The diagonal node-type distribution $P_p$ on `Fin 5 × Fin 5` with masses $p$ at `(2, 2)` and
$1 - p$ at `(4, 4)`. -/
noncomputable def diagNodeDist (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : PMF (Fin 5 × Fin 5) :=
  (isProbDist_diagNodeWeight hp0 hp1).toPMF

/-- Pointwise evaluation of `diagNodeDist`. -/
@[simp, grind =]
lemma diagNodeDist_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Fin 5 × Fin 5) :
    (diagNodeDist p hp0 hp1 x).toReal = diagNodeWeight p x :=
  (isProbDist_diagNodeWeight hp0 hp1).toReal_toPMF_apply x

private lemma outMarginalP_diagNodeDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : Fin (4 + 1)) :
    outMarginalP (diagNodeDist p hp0 hp1) k = ∑ j : Fin (4 + 1), diagNodeWeight p (j, k) := by
  rw [outMarginalP_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ diagNodeDist_apply hp0 hp1 (j, k)

private lemma inMarginalP_diagNodeDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : Fin (4 + 1)) :
    inMarginalP (diagNodeDist p hp0 hp1) j = ∑ k : Fin (4 + 1), diagNodeWeight p (j, k) := by
  rw [inMarginalP_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ diagNodeDist_apply hp0 hp1 (j, k)

/-- The mean out-degree of `diagNodeDist p` equals $4 - 2p$. -/
@[simp]
theorem meanOutDegree_diagNodeDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    meanOutDegree (diagNodeDist p hp0 hp1) = 4 - 2 * p := by
  rw [meanOutDegree_def]
  simp_rw [outMarginalP_diagNodeDist]
  simp [diagNodeWeight, Fin.sum_univ_five]
  ring

/-- The mean in-degree of `diagNodeDist p` equals `meanOutDegree (diagNodeDist p) = 4 - 2p`. -/
@[simp]
theorem meanInDegree_diagNodeDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    meanInDegree (diagNodeDist p hp0 hp1) = meanOutDegree (diagNodeDist p hp0 hp1) := by
  rw [meanInDegree_def, meanOutDegree_diagNodeDist]
  simp_rw [inMarginalP_diagNodeDist]
  simp [diagNodeWeight, Fin.sum_univ_five]
  ring

/-- Weight function for the diagonal $4 \times 4$ edge-type family $Q_q$ on `Fin 4 × Fin 4`. -/
noncomputable def diagEdgeWeight (p q : ℝ) (x : Fin 4 × Fin 4) : ℝ :=
  if x = (1, 1) then (3 * p + q - 2) / (2 - p)
  else if x = (1, 3) ∨ x = (3, 1) then (2 - 2 * p - q) / (2 - p)
  else if x = (3, 3) then q / (2 - p)
  else 0

/-- For $p \in (0, 1)$ and $q \in [\max(2 - 3p, 0), 2 - 2p]$, `diagEdgeWeight p q` is a finite
probability distribution. -/
lemma isProbDist_diagEdgeWeight {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_lo : max (2 - 3 * p) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * p) :
    ProbabilityTheory.IsProbDist (diagEdgeWeight p q) := by
  have h2p : 0 < 2 - p := by linarith
  have hq0 : 0 ≤ q := (le_max_right _ _).trans hq_lo
  have hq3 : 0 ≤ 3 * p + q - 2 := by linarith [(le_max_left (2 - 3 * p) 0).trans hq_lo]
  have hq2 : 0 ≤ 2 - 2 * p - q := by linarith
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp [diagEdgeWeight]
    split_ifs <;> first | exact div_nonneg (by assumption) h2p.le | exact le_rfl
  · simp [diagEdgeWeight, Fintype.sum_prod_type, Fin.sum_univ_four]
    field_simp [h2p.ne']
    ring

/-- The diagonal $4 \times 4$ edge-type distribution $Q_q$ on `Fin 4 × Fin 4`. -/
noncomputable def diagEdgeDist (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hq_lo : max (2 - 3 * p) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * p) : PMF (Fin 4 × Fin 4) :=
  (isProbDist_diagEdgeWeight hp0 hp1 hq_lo hq_hi).toPMF

/-- Pointwise evaluation of `diagEdgeDist`. -/
@[simp, grind =]
lemma diagEdgeDist_apply {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_lo : max (2 - 3 * p) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * p) (x : Fin 4 × Fin 4) :
    (diagEdgeDist p q hp0 hp1 hq_lo hq_hi x).toReal = diagEdgeWeight p q x :=
  (isProbDist_diagEdgeWeight hp0 hp1 hq_lo hq_hi).toReal_toPMF_apply x

/-- Every `diagEdgeDist p q` is consistent with `diagNodeDist p`. -/
theorem isConsistentDegreeDist_diagEdgeDist {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_lo : max (2 - 3 * p) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * p) :
    IsConsistentDegreeDist (diagNodeDist p hp0 hp1)
      (diagEdgeDist p q hp0 hp1 hq_lo hq_hi) := by
  have h2p : 2 - p ≠ 0 := by linarith
  have h42p : 4 - 2 * p = 2 * (2 - p) := by ring
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · rw [outMarginalQ_eq_sum, outMarginalP_diagNodeDist, meanOutDegree_diagNodeDist, h42p]
    simp_rw [diagEdgeDist_apply]
    fin_cases k <;> simp [diagEdgeWeight, diagNodeWeight, Fin.sum_univ_four] <;>
      field_simp [h2p] <;> ring
  · rw [inMarginalQ_eq_sum, inMarginalP_diagNodeDist, meanOutDegree_diagNodeDist, h42p]
    simp_rw [diagEdgeDist_apply]
    fin_cases j <;> simp [diagEdgeWeight, diagNodeWeight, Fin.sum_univ_four] <;>
      field_simp [h2p] <;> ring

private lemma toReal_eq_zero_of_sum_eq_zero {N : ℕ} {f : Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i : Fin N, f i = 0) (i : Fin N) : f i = 0 := by
  have hi := Finset.single_le_sum (fun x _ ↦ hf x) (Finset.mem_univ i)
  linarith [hf i]

/-- Every edge-type distribution `Q` consistent with `diagNodeDist p` belongs to the family
`diagEdgeDist p q` with parameter $q = (2 - p) Q(3, 3)$. -/
theorem eq_diagEdgeDist_of_consistent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Q : PMF (Fin 4 × Fin 4)} (hQ : IsConsistentDegreeDist (diagNodeDist p hp0 hp1) Q) :
    ∃ (hq_lo : max (2 - 3 * p) 0 ≤ (2 - p) * (Q (3, 3)).toReal)
      (hq_hi : (2 - p) * (Q (3, 3)).toReal ≤ 2 - 2 * p),
      Q = diagEdgeDist p ((2 - p) * (Q (3, 3)).toReal) hp0 hp1 hq_lo hq_hi := by
  set q : ℝ := (2 - p) * (Q (3, 3)).toReal
  have h2p : 0 < 2 - p := by linarith
  have hnn : ∀ k j : Fin 4, 0 ≤ (Q (k, j)).toReal := fun _ _ ↦ ENNReal.toReal_nonneg
  have hc1 : ∀ k : Fin 4, ∑ j : Fin 4, (Q (k, j)).toReal =
      ((k : ℕ) + 1 : ℝ) * (∑ j' : Fin 5, diagNodeWeight p (j', k.succ)) / (4 - 2 * p) := fun k ↦ by
    simpa [outMarginalQ_eq_sum, outMarginalP_diagNodeDist, meanOutDegree_diagNodeDist] using
      hQ.satisfiesC1 k
  have hc2 : ∀ j : Fin 4, ∑ k : Fin 4, (Q (k, j)).toReal =
      ((j : ℕ) + 1 : ℝ) * (∑ k' : Fin 5, diagNodeWeight p (j.succ, k')) / (4 - 2 * p) := fun j ↦ by
    simpa [inMarginalQ_eq_sum, inMarginalP_diagNodeDist, meanOutDegree_diagNodeDist] using
      hQ.satisfiesC2 j
  have hk0 : ∀ j, (Q (0, j)).toReal = 0 := toReal_eq_zero_of_sum_eq_zero (hnn 0) (by
    simpa [diagNodeWeight, Fin.sum_univ_five] using hc1 0)
  have hk2 : ∀ j, (Q (2, j)).toReal = 0 := toReal_eq_zero_of_sum_eq_zero (hnn 2) (by
    simpa [diagNodeWeight, Fin.sum_univ_five] using hc1 2)
  have hj0 : ∀ k, (Q (k, 0)).toReal = 0 := toReal_eq_zero_of_sum_eq_zero (fun k ↦ hnn k 0) (by
    simpa [diagNodeWeight, Fin.sum_univ_five] using hc2 0)
  have hj2 : ∀ k, (Q (k, 2)).toReal = 0 := toReal_eq_zero_of_sum_eq_zero (fun k ↦ hnn k 2) (by
    simpa [diagNodeWeight, Fin.sum_univ_five] using hc2 2)
  have hrow3 : (Q (3, 1)).toReal + (Q (3, 3)).toReal = (2 - 2 * p) / (2 - p) := by
    have h := hc1 3
    have h1 : ∑ j : Fin 4, (Q (3, j)).toReal = (Q (3, 1)).toReal + (Q (3, 3)).toReal := by
      simp [Fin.sum_univ_four, hj0 3, hj2 3]
    have h2 : ∑ j' : Fin 5, diagNodeWeight p (j', (3 : Fin 4).succ) = 1 - p := by
      simp [diagNodeWeight]
    rw [h1, h2] at h
    rw [h, show (4 - 2 * p) = 2 * (2 - p) by ring,
      show (((3 : Fin 4) : ℕ) + 1 : ℝ) * (1 - p) = 2 * (2 - 2 * p) by norm_num; ring,
      mul_div_mul_left _ _ two_ne_zero]
  have hq31 : (Q (3, 1)).toReal = (2 - 2 * p - q) / (2 - p) := by
    dsimp [q]; field_simp [h2p.ne'] at hrow3 ⊢; linarith
  have hcol3 : (Q (1, 3)).toReal + (Q (3, 3)).toReal = (2 - 2 * p) / (2 - p) := by
    have h := hc2 3
    have h1 : ∑ k : Fin 4, (Q (k, 3)).toReal = (Q (1, 3)).toReal + (Q (3, 3)).toReal := by
      simp [Fin.sum_univ_four, hk0 3, hk2 3]
    have h2 : ∑ k' : Fin 5, diagNodeWeight p ((3 : Fin 4).succ, k') = 1 - p := by
      simp [diagNodeWeight]
    rw [h1, h2] at h
    rw [h, show (4 - 2 * p) = 2 * (2 - p) by ring,
      show (((3 : Fin 4) : ℕ) + 1 : ℝ) * (1 - p) = 2 * (2 - 2 * p) by norm_num; ring,
      mul_div_mul_left _ _ two_ne_zero]
  have hq13 : (Q (1, 3)).toReal = (2 - 2 * p - q) / (2 - p) := by
    dsimp [q]; field_simp [h2p.ne'] at hcol3 ⊢; linarith
  have hrow1 : (Q (1, 1)).toReal + (Q (1, 3)).toReal = p / (2 - p) := by
    have h := hc1 1
    have h1 : ∑ j : Fin 4, (Q (1, j)).toReal = (Q (1, 1)).toReal + (Q (1, 3)).toReal := by
      simp [Fin.sum_univ_four, hj0 1, hj2 1]
    have h2 : ∑ j' : Fin 5, diagNodeWeight p (j', (1 : Fin 4).succ) = p := by
      simp [diagNodeWeight]
    rw [h1, h2] at h
    rw [h, show (4 - 2 * p) = 2 * (2 - p) by ring,
      show (((1 : Fin 4) : ℕ) + 1 : ℝ) * p = 2 * p by norm_num,
      mul_div_mul_left _ _ two_ne_zero]
  have hq11 : (Q (1, 1)).toReal = (3 * p + q - 2) / (2 - p) := by
    rw [hq13] at hrow1; field_simp [h2p.ne'] at hrow1 ⊢; linarith
  have hq_lo : max (2 - 3 * p) 0 ≤ q := by
    refine max_le ?_ (mul_nonneg h2p.le (hnn 3 3))
    have h11 := hnn 1 1; rw [hq11, div_nonneg_iff] at h11
    rcases h11 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hq_hi : q ≤ 2 - 2 * p := by
    have h31 := hnn 3 1; rw [hq31, div_nonneg_iff] at h31
    rcases h31 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  refine ⟨hq_lo, hq_hi, PMF.ext fun x ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (Q.apply_ne_top x),
    ← ENNReal.ofReal_toReal ((diagEdgeDist p q hp0 hp1 hq_lo hq_hi).apply_ne_top x),
    diagEdgeDist_apply]
  congr 1
  rcases x with ⟨k, j⟩
  fin_cases k <;> fin_cases j <;>
    simp [diagEdgeWeight, hk0, hk2, hj0, hj2, hq11, hq13, hq31]
  dsimp [q]; field_simp [h2p.ne']

/-- Closed-form assortativity formula $\rho_q = \frac{q(2 - p) - 4(1 - p)^2}{2p(1 - p)}$ for
`diagEdgeDist p q`. -/
theorem assortativityCoeff_diagEdgeDist {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_lo : max (2 - 3 * p) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * p) :
    assortativityCoeff (diagEdgeDist p q hp0 hp1 hq_lo hq_hi) =
      (q * (2 - p) - 4 * (1 - p) ^ 2) / (2 * p * (1 - p)) := by
  let Q := diagEdgeDist p q hp0 hp1 hq_lo hq_hi
  have h2p : 2 - p ≠ 0 := by linarith
  have hp1_pos : 0 < 1 - p := by linarith
  have hmOut : edgeOutMean Q = (8 - 6 * p) / (2 - p) := by
    rw [edgeOutMean]; simp_rw [outMarginalQ_eq_sum, Q, diagEdgeDist_apply]
    simp [diagEdgeWeight, Fin.sum_univ_four]; field_simp [h2p]; ring
  have hmIn : edgeInMean Q = (8 - 6 * p) / (2 - p) := by
    rw [edgeInMean]; simp_rw [inMarginalQ_eq_sum, Q, diagEdgeDist_apply]
    simp [diagEdgeWeight, Fin.sum_univ_four]; field_simp [h2p]; ring
  have hvOut : edgeOutVar Q = 8 * p * (1 - p) / (2 - p) ^ 2 := by
    rw [edgeOutVar, hmOut]; simp_rw [outMarginalQ_eq_sum, Q, diagEdgeDist_apply]
    simp [diagEdgeWeight, Fin.sum_univ_four]; field_simp [h2p]; ring
  have hvIn : edgeInVar Q = 8 * p * (1 - p) / (2 - p) ^ 2 := by
    rw [edgeInVar, hmIn]; simp_rw [inMarginalQ_eq_sum, Q, diagEdgeDist_apply]
    simp [diagEdgeWeight, Fin.sum_univ_four]; field_simp [h2p]; ring
  have hcov : edgeCov Q = 4 * (q * (2 - p) - 4 * (1 - p) ^ 2) / (2 - p) ^ 2 := by
    rw [edgeCov]; simp_rw [outMarginalQ_eq_sum, inMarginalQ_eq_sum, Q, diagEdgeDist_apply]
    simp [diagEdgeWeight, Fin.sum_univ_four]; field_simp [h2p]; ring
  rw [assortativityCoeff, hcov, hvOut, hvIn, Real.mul_self_sqrt (by positivity)]
  field_simp [h2p, hp0.ne', hp1_pos.ne']; ring

/-- Inversion expressing the edge-type parameter $q$ in terms of $p$ and $\rho_q$. -/
theorem diagEdgeParam_eq_of_assortativityCoeff {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_lo : max (2 - 3 * p) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * p) :
    q = 2 * (1 - p) * (2 + p * (assortativityCoeff (diagEdgeDist p q hp0 hp1 hq_lo hq_hi) - 2)) /
      (2 - p) := by
  rw [assortativityCoeff_diagEdgeDist]
  have h2p : 2 - p ≠ 0 := by linarith
  have hp1_pos : 1 - p ≠ 0 := by linarith
  field_simp [h2p, hp0.ne', hp1_pos]; ring

/-- Sharp bounds $-\min\{p / (2(1-p)), 2(1-p) / p\} \le \rho_q \le 1$ for every valid parameter
$q$. -/
theorem diag_assortativityCoeff_bounds {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_lo : max (2 - 3 * p) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * p) :
    -min (p / (2 * (1 - p))) (2 * (1 - p) / p) ≤
        assortativityCoeff (diagEdgeDist p q hp0 hp1 hq_lo hq_hi) ∧
      assortativityCoeff (diagEdgeDist p q hp0 hp1 hq_lo hq_hi) ≤ 1 := by
  rw [assortativityCoeff_diagEdgeDist]
  have h2p : 0 < 2 - p := by linarith
  have hden : 0 < 2 * p * (1 - p) := by positivity
  have h1mp : 0 < 1 - p := by linarith
  constructor
  · have hq_lb : (max (2 - 3 * p) 0 * (2 - p) - 4 * (1 - p) ^ 2) / (2 * p * (1 - p)) ≤
        (q * (2 - p) - 4 * (1 - p) ^ 2) / (2 * p * (1 - p)) := by gcongr
    refine le_trans ?_ hq_lb
    rcases le_total (2 - 3 * p) 0 with hcase | hcase
    · rw [max_eq_right hcase, zero_mul, zero_sub]
      have hmin : min (p / (2 * (1 - p))) (2 * (1 - p) / p) = 2 * (1 - p) / p :=
        min_eq_right (by rw [div_le_div_iff₀ hp0 (by positivity)]; nlinarith)
      rw [hmin]; field_simp [hp0.ne', h1mp.ne']; ring_nf; rfl
    · rw [max_eq_left hcase]
      have hmin : min (p / (2 * (1 - p))) (2 * (1 - p) / p) = p / (2 * (1 - p)) :=
        min_eq_left (by rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith)
      rw [hmin]; field_simp [hp0.ne', h1mp.ne']; ring_nf; rfl
  · rw [div_le_one hden]; nlinarith [mul_le_mul_of_nonneg_right hq_hi h2p.le]

/-- Attainment of the lower bound $\rho_q = -\min\{p/(2(1-p)), 2(1-p)/p\}$ at
$q = \max(2 - 3p, 0)$. -/
theorem assortativityCoeff_diagEdgeDist_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (hq_lo : max (2 - 3 * p) 0 ≤ max (2 - 3 * p) 0) (hq_hi : max (2 - 3 * p) 0 ≤ 2 - 2 * p),
      assortativityCoeff (diagEdgeDist p (max (2 - 3 * p) 0) hp0 hp1 hq_lo hq_hi) =
        -min (p / (2 * (1 - p))) (2 * (1 - p) / p) := by
  refine ⟨le_rfl, max_le (by linarith) (by linarith), ?_⟩
  rw [assortativityCoeff_diagEdgeDist]
  have h1mp : 0 < 1 - p := by linarith
  rcases le_total (2 - 3 * p) 0 with hcase | hcase
  · rw [max_eq_right hcase, zero_mul, zero_sub]
    have hmin : min (p / (2 * (1 - p))) (2 * (1 - p) / p) = 2 * (1 - p) / p :=
      min_eq_right (by rw [div_le_div_iff₀ hp0 (by positivity)]; nlinarith)
    rw [hmin]; field_simp [hp0.ne', h1mp.ne']; ring
  · rw [max_eq_left hcase]
    have hmin : min (p / (2 * (1 - p))) (2 * (1 - p) / p) = p / (2 * (1 - p)) :=
      min_eq_left (by rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith)
    rw [hmin]; field_simp [hp0.ne', h1mp.ne']; ring

/-- Attainment of the upper bound $\rho_q = 1$ at $q = 2 - 2p$. -/
theorem assortativityCoeff_diagEdgeDist_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (hq_lo : max (2 - 3 * p) 0 ≤ 2 - 2 * p) (hq_hi : 2 - 2 * p ≤ 2 - 2 * p),
      assortativityCoeff (diagEdgeDist p (2 - 2 * p) hp0 hp1 hq_lo hq_hi) = 1 := by
  refine ⟨max_le (by linarith) (by linarith), le_rfl, ?_⟩
  rw [assortativityCoeff_diagEdgeDist]
  have hp1_pos : 1 - p ≠ 0 := by linarith
  field_simp [hp0.ne', hp1_pos]; ring

/-- Characterization of maximal negative assortativity: the lower bound equals $-1$ if and only
if $p = 2 / 3$. -/
theorem diag_lowerBound_eq_neg_one_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -min (p / (2 * (1 - p))) (2 * (1 - p) / p) = -1 ↔ p = 2 / 3 := by
  have h1mp : 0 < 1 - p := by linarith
  rw [neg_inj, min_eq_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · have : p = 2 * (1 - p) := (div_eq_one_iff_eq (by positivity)).mp h1; linarith
    · have : 2 * (1 - p) = p := (div_eq_one_iff_eq hp0.ne').mp h2; linarith
  · rintro rfl; left; refine ⟨by norm_num, by norm_num⟩

/-- Specialization of the diagonal model to $p = 1/2$: $\rho_q = 3q - 2$. -/
theorem assortativityCoeff_diagEdgeDist_half {q : ℝ}
    (hq_lo : max (2 - 3 * (1 / 2 : ℝ)) 0 ≤ q) (hq_hi : q ≤ 2 - 2 * (1 / 2 : ℝ)) :
    assortativityCoeff (diagEdgeDist (1 / 2) q (by norm_num) (by norm_num) hq_lo hq_hi) =
      3 * q - 2 := by
  rw [assortativityCoeff_diagEdgeDist]; ring

/-- For $p = 1/2$, $\rho_q$ ranges in $[-1/2, 1]$ with non-assortativity at $q = 2/3$, minimal
assortativity $-1/2$ at $q = 1/2$, and maximal assortativity $1$ at $q = 1$. -/
theorem diagEdgeDist_half_specializations :
    (∃ h1 h2, assortativityCoeff (diagEdgeDist (1 / 2) (1 / 2) (by norm_num) (by norm_num) h1 h2) =
      -1 / 2) ∧
    (∃ h1 h2, assortativityCoeff (diagEdgeDist (1 / 2) (2 / 3) (by norm_num) (by norm_num) h1 h2) =
      0) ∧
    (∃ h1 h2, assortativityCoeff (diagEdgeDist (1 / 2) 1 (by norm_num) (by norm_num) h1 h2) =
      1) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, ?_⟩⟩ <;>
  · rw [assortativityCoeff_diagEdgeDist_half]; norm_num

end DiagonalExample

end Papers.arxiv_1510_00575
