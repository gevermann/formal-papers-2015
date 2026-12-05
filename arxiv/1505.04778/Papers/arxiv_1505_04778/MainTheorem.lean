/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Iguchi, Dustin G. Mixon, Jesse
   Peterson, Soledad Villar, "On the tightness of an SDP relaxation of k-means",
   arXiv:1505.04778 (v1), https://arxiv.org/abs/1505.04778. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
module

public import Papers.arxiv_1505_04778.Defs
public import Papers.arxiv_1505_04778.Certificate
public import Papers.arxiv_1505_04778.Concentration
public import Papers.arxiv_1505_04778.NumeratorBound
public import Papers.arxiv_1505_04778.RhoBound
public import Papers.arxiv_1505_04778.SpectralNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_1505_04778.Duality

/-!
# Main Exact-Recovery Theorem and Intended-Domain Witness (Section 1 / Section 4, Theorem 2)

Formalization of Theorem 2 from Takayuki Iguchi, Dustin G. Mixon,
Jesse Peterson, and Soledad Villar, *On the tightness of an SDP relaxation of $k$-means*
(`arXiv:1505.04778v1`), together with an explicit non-degenerate intended-domain witness in
`ℝ²` demonstrating joint satisfiability of the admissible ball law and separation condition.

## Main declarations

- `main_theorem`: high-probability (`1 - c₁ e^{-c₂ n}`) exact recovery (optimality and
  uniqueness) of the planted cluster matrix by the $k$-means SDP relaxation whenever
  `\Delta > 2 + (k^2 / m) \mathrm{Cond}(\gamma)`.
- `exists_intended_domain_main_theorem_witness`: non-vacuity witness (`k = 2, m = 2`, uniform
  circle distribution, `\Delta = 7 > 6`).

## Source correspondence

- `clustering_2015_05_16.tex`:
  - Theorem 2: `main_theorem`,
    `exists_intended_domain_main_theorem_witness`.

## Formalization notes

`main_theorem` uses `bound_on_rho_repaired` (`RhoBound.lean`) rather than the printed intermediate
inequality of Lemma 14, and uses `bound_on_rhs`
(`Concentration.lean`) under `\Delta > 2 \ge 1` (Lemma 12).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator ProbabilityTheory

namespace Papers.arxiv_1505_04778

/-! ### 1. Separation Condition and Strict-Certificate Uniqueness Helpers -/

section Helpers

private lemma prob_measureReal_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (_hP : IsProbabilityMeasure P) {A B : Set Ω} (h : A ⊆ B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (by simp) (measure_mono h)

private lemma prob_measureReal_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (_hP : IsProbabilityMeasure P) (A B : Set Ω) : P.real (A ∪ B) ≤ P.real A + P.real B := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_add (by simp) (by simp)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (measure_union_le A B)

private lemma params_of_separation_condition {k m : ℕ}
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (hsep : 2 + ((k : ℝ) ^ 2 / (m : ℝ)) * centerCond γ < minCenterDist γ) :
    1 ≤ m ∧ 2 ≤ k ∧ 2 < minCenterDist γ ∧ 1 ≤ centerCond γ := by
  have hk : 2 ≤ k := by
    by_contra hk_lt
    push Not at hk_lt
    have hmin0 : minCenterDist γ = 0 := by
      rw [minCenterDist_def]; dsimp only
      split_ifs with h
      · obtain ⟨⟨a, b⟩, hp⟩ := h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        omega
      · rfl
    have hcond0 : centerCond γ = 0 := by simp [centerCond_def, hmin0]
    rw [hmin0, hcond0] at hsep
    linarith
  have hcond_nonneg : 0 ≤ centerCond γ := by rw [centerCond_def]; positivity
  have hΔ2 : 2 < minCenterDist γ := by
    have hterm : 0 ≤ ((k : ℝ) ^ 2 / (m : ℝ)) * centerCond γ := by positivity
    linarith
  have hmin_le_max : minCenterDist γ ≤ maxCenterDist γ := by
    let pairs := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
    have hp : ((⟨0, by omega⟩ : Fin k), (⟨1, by omega⟩ : Fin k)) ∈ pairs := by
      simp [pairs, Fin.ext_iff]
    rw [minCenterDist_def, maxCenterDist_def]; dsimp only
    split_ifs with h1
    · exact (Finset.inf'_le (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp).trans
        (Finset.le_sup' (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp)
    · exact (h1 ⟨_, hp⟩).elim
  have hcond1 : 1 ≤ centerCond γ := by
    rw [centerCond_def, one_le_div (by positivity)]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)])
  have hm : 1 ≤ m := by
    by_contra hm0
    push Not at hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hdist0 : ‖γ ⟨0, by omega⟩ - γ ⟨1, by omega⟩‖ = 0 := by
      rw [EuclideanSpace.norm_eq]; simp
    have hmin_le0 : minCenterDist γ ≤ 0 := by
      rw [minCenterDist_def]; dsimp only
      let pairs := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
      have hp : ((⟨0, by omega⟩ : Fin k), (⟨1, by omega⟩ : Fin k)) ∈ pairs := by
        simp [pairs, Fin.ext_iff]
      split_ifs with h
      · exact (Finset.inf'_le (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp).trans_eq hdist0
      · exact (h ⟨_, hp⟩).elim
    linarith
  exact ⟨hm, hk, hΔ2, hcond1⟩

private lemma projClusterOrth_isSymm_local {k : ℕ} (n : Fin k → ℕ) :
    (projClusterOrth n).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, projClusterOrth_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · by_cases h1 : p.1 = q.1 <;> simp [hpq, Ne.symm hpq, h1, Ne.symm]

private lemma projClusterSpan_mulVec_apply_local {k : ℕ} (n : Fin k → ℕ)
    (v : (Σ t : Fin k, Fin (n t)) → ℝ) (p : Σ t : Fin k, Fin (n t)) :
    (projClusterSpan n *ᵥ v) p = ((n p.1 : ℝ))⁻¹ * ∑ j : Fin (n p.1), v ⟨p.1, j⟩ := by
  simp only [Matrix.mulVec, dotProduct, projClusterSpan_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
  · simp [Finset.mul_sum]
  · intro a _ hap; simp [Ne.symm hap]
  · intro hp; exact (hp (Finset.mem_univ p.1)).elim

private lemma projClusterOrth_mulVec_self_local {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (v : (Σ t : Fin k, Fin (n t)) → ℝ) :
    projClusterOrth n *ᵥ (projClusterOrth n *ᵥ v) = projClusterOrth n *ᵥ v := by
  have hspan : projClusterSpan n *ᵥ (projClusterOrth n *ᵥ v) = 0 := by
    ext p
    rw [projClusterSpan_mulVec_apply_local, Pi.zero_apply]
    have hna : (n p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn p.1; omega)
    have hterm (j : Fin (n p.1)) : (projClusterOrth n *ᵥ v) ⟨p.1, j⟩ =
        v ⟨p.1, j⟩ - ((n p.1 : ℝ))⁻¹ * ∑ r : Fin (n p.1), v ⟨p.1, r⟩ := by
      simp only [projClusterOrth_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        projClusterSpan_mulVec_apply_local]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hna]; ring
  nth_rw 1 [projClusterOrth_def]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hspan, sub_zero]

private lemma dual_certificate_corollary_unique {k m : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a)
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m))
    (hrho : ∀ a b, a ≠ b → 0 < certificateRho (sqDistMatrix x) a b)
    (hcert : 2 * ‖centeredPointMatrix x‖ ^ 2 +
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
        (‖WithLp.toLp 2 (projOrthOnes (n a) *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix x)) a b *ᵥ onesVec (Fin (n b))))‖ *
          ‖WithLp.toLp 2 (projOrthOnes (n b) *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix x)) b a *ᵥ onesVec (Fin (n a))))‖) /
          certificateRho (sqDistMatrix x) a b <
      certificateZ (sqDistMatrix x)) :
    IsPrimalOptimal (sqDistMatrix x) k (plantedPartitionMatrix n) ∧
      ∀ Y, IsPrimalOptimal (sqDistMatrix x) k Y → Y = plantedPartitionMatrix n := by
  let D := sqDistMatrix x
  let X := plantedPartitionMatrix n
  let z := certificateZ D
  let α := optimalAlpha D z
  let β := certificateOffDiag D
  let Q := dualSlackMatrix D z α β
  let A := projClusterOrth n * (blockSlackMatrix D - β) * projClusterOrth n
  have hD : D.IsSymm := sqDistMatrix_isSymm x
  have hA_lt : ‖A‖ < z := by
    have hsplit : A = projClusterOrth n * blockSlackMatrix D * projClusterOrth n -
        projClusterOrth n * β * projClusterOrth n := by
      dsimp only [A]; rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsplit]
    exact lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add
      (projClusterOrth_mul_blockSlackMatrix_mul_projClusterOrth_opNorm hn x).le
      (projClusterOrth_mul_certificateOffDiag_mul_projClusterOrth_opNorm_le hk hn hD hrho))) hcert
  have hX_opt : IsPrimalOptimal D k X := dual_certificate_corollary hk hn x hrho hcert.le
  have hQ_psd : Q.PosSemidef := certificateQ_posSemidef_of_opNorm_le hk hn hD hA_lt.le
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian
  have hdual : IsDualFeasible D z α β := (isDualFeasible_def D z α β).mpr
    ⟨certificateOffDiag_isSymm hn hD, certificateOffDiag_nonneg hk hn D, hQ_psd⟩
  refine ⟨hX_opt, fun Y hY_opt ↦ ?_⟩
  obtain ⟨hX_feas, hX_max⟩ := (isPrimalOptimal_def D k X).mp hX_opt
  obtain ⟨hY_feas, hY_max⟩ := (isPrimalOptimal_def D k Y).mp hY_opt
  obtain ⟨hY_psd, _, hY_ones, _⟩ := (isPrimalFeasible_def k Y).mp hY_feas
  have hY_symm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hY_psd.isHermitian
  have hobj_eq : -(D * Y).trace = dualObj k z α := by
    rw [le_antisymm (hX_max Y hY_feas) (hY_max X hX_feas), dualObj_optimalAlpha_eq hn D z]
  obtain ⟨hQY_tr, hβY_zero⟩ := (complementary_slackness_iff D hY_feas hdual).mp hobj_eq
  have hQY_zero : Q * Y = 0 := (hQ_psd.trace_mul_eq_zero_iff hY_psd).mp hQY_tr
  have hPQP : projClusterOrth n * Q * projClusterOrth n = z • projClusterOrth n + A := by
    have hQ_eq : Q = z • ((1 : Matrix _ _ ℝ) - blockRankTwoMatrix n) +
        (blockSlackMatrix D - β) := by
      dsimp only [Q, α, β]; rw [dualSlackMatrix_optimalAlpha_eq, add_sub_assoc]
    rw [hQ_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      projClusterOrth_mul_one_sub_blockRankTwoMatrix_mul_projClusterOrth hn]
  have hker_const : ∀ (v : (Σ t : Fin k, Fin (n t)) → ℝ), Q *ᵥ v = 0 →
      ∀ (a : Fin k) (i₁ i₂ : Fin (n a)), v ⟨a, i₁⟩ = v ⟨a, i₂⟩ := by
    intro v hv a i₁ i₂
    let vΛ := projClusterSpan n *ᵥ v
    let vOrth := projClusterOrth n *ᵥ v
    have hv_decomp : v = vΛ + vOrth := by
      ext p; simp [vΛ, vOrth, projClusterOrth_def, Matrix.sub_mulVec]
    have hvΛ_eq : vΛ =
        ∑ c : Fin k, (((n c : ℝ))⁻¹ * ∑ j : Fin (n c), v ⟨c, j⟩) • clusterIndicator n c := by
      ext p
      dsimp only [vΛ]
      rw [projClusterSpan_mulVec_apply_local, Finset.sum_apply]
      simp only [Pi.smul_apply, clusterIndicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro c _ hcp; simp [Ne.symm hcp]
      · intro hp; exact (hp (Finset.mem_univ p.1)).elim
    have hQvΛ : Q *ᵥ vΛ = 0 := by
      rw [hvΛ_eq, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Matrix.mulVec_smul, certificateQ_mulVec_clusterIndicator hk hn hD c, smul_zero]
    have hvOrth_fix : projClusterOrth n *ᵥ vOrth = vOrth :=
      projClusterOrth_mulVec_self_local hn v
    have hquad_zero : vOrth ⬝ᵥ (Q *ᵥ vOrth) = 0 := by
      have h0 : v ⬝ᵥ (Q *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      have hcross : vΛ ⬝ᵥ (Q *ᵥ vOrth) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm.eq, hQvΛ, zero_dotProduct]
      rw [hv_decomp, Matrix.mulVec_add, hQvΛ, zero_add, add_dotProduct, hcross, zero_add] at h0
      exact h0
    have hquad_proj : vOrth ⬝ᵥ (Q *ᵥ vOrth) =
        vOrth ⬝ᵥ ((projClusterOrth n * Q * projClusterOrth n) *ᵥ vOrth) := by
      calc vOrth ⬝ᵥ (Q *ᵥ vOrth)
          = (projClusterOrth n *ᵥ vOrth) ⬝ᵥ (Q *ᵥ vOrth) := by rw [hvOrth_fix]
        _ = (vOrth ᵥ* projClusterOrth n) ⬝ᵥ (Q *ᵥ vOrth) := by
            rw [← Matrix.mulVec_transpose, (projClusterOrth_isSymm_local n).eq]
        _ = vOrth ⬝ᵥ (projClusterOrth n *ᵥ (Q *ᵥ (projClusterOrth n *ᵥ vOrth))) := by
            rw [← Matrix.dotProduct_mulVec, hvOrth_fix]
        _ = vOrth ⬝ᵥ ((projClusterOrth n * Q * projClusterOrth n) *ᵥ vOrth) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    let u : EuclideanSpace ℝ (Σ t : Fin k, Fin (n t)) := WithLp.toLp 2 vOrth
    have hu_norm_sq : vOrth ⬝ᵥ vOrth = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, sq]
    have hcs : |vOrth ⬝ᵥ (A *ᵥ vOrth)| ≤ ‖A‖ * ‖u‖ ^ 2 := by
      have hinner : vOrth ⬝ᵥ (A *ᵥ vOrth) = ⟪u, WithLp.toLp 2 (A *ᵥ vOrth)⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [hinner]
      calc |⟪u, WithLp.toLp 2 (A *ᵥ vOrth)⟫_ℝ|
          ≤ ‖u‖ * ‖WithLp.toLp 2 (A *ᵥ vOrth)‖ := abs_real_inner_le_norm u _
        _ ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec A u) (norm_nonneg u)
        _ = ‖A‖ * ‖u‖ ^ 2 := by ring
    have hneg : -(‖A‖ * ‖u‖ ^ 2) ≤ vOrth ⬝ᵥ (A *ᵥ vOrth) := (abs_le.mp hcs).1
    have hbound : (z - ‖A‖) * ‖u‖ ^ 2 ≤ 0 := by
      rw [hquad_proj, hPQP, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, hvOrth_fix, smul_eq_mul, hu_norm_sq] at hquad_zero
      linarith
    have hu_zero : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖]))
    have hvOrth_zero : vOrth = 0 := by
      ext p; simpa [u] using congr_arg (fun w : EuclideanSpace ℝ _ ↦ w.ofLp p) hu_zero
    have hv_eq : v = vΛ := by rw [hv_decomp, hvOrth_zero, add_zero]
    rw [hv_eq]; simp only [vΛ, projClusterSpan_mulVec_apply_local]
  have hY_col_const : ∀ (q : Σ t : Fin k, Fin (n t)) (a : Fin k) (i₁ i₂ : Fin (n a)),
      Y ⟨a, i₁⟩ q = Y ⟨a, i₂⟩ q := fun q a i₁ i₂ ↦
    hker_const (fun r ↦ Y r q) (by
      ext p; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
        congr_fun (congr_fun hQY_zero p) q) a i₁ i₂
  have hY_block_const : ∀ (a b : Fin k) (i₁ i₂ : Fin (n a)) (j₁ j₂ : Fin (n b)),
      Y ⟨a, i₁⟩ ⟨b, j₁⟩ = Y ⟨a, i₂⟩ ⟨b, j₂⟩ := fun a b i₁ i₂ j₁ j₂ ↦
    calc Y ⟨a, i₁⟩ ⟨b, j₁⟩ = Y ⟨a, i₂⟩ ⟨b, j₁⟩ := hY_col_const ⟨b, j₁⟩ a i₁ i₂
      _ = Y ⟨b, j₁⟩ ⟨a, i₂⟩ := hY_symm.apply ⟨b, j₁⟩ ⟨a, i₂⟩
      _ = Y ⟨b, j₂⟩ ⟨a, i₂⟩ := hY_col_const ⟨a, i₂⟩ b j₁ j₂
      _ = Y ⟨a, i₂⟩ ⟨b, j₂⟩ := hY_symm.apply ⟨a, i₂⟩ ⟨b, j₂⟩
  have hY_off : ∀ (a b : Fin k), a ≠ b → ∀ (i : Fin (n a)) (j : Fin (n b)),
      Y ⟨a, i⟩ ⟨b, j⟩ = 0 := by
    intro a b hab i j
    have hex_u (c d : Fin k) (hcd : c ≠ d) : ∃ r : Fin (n c), 0 < certificateVec D c d r := by
      by_contra! hall
      have hsum : certificateRho D c d ≤ 0 := by
        rw [certificateRho_def]; simp only [dotProduct, onesVec_apply, mul_one]
        exact Finset.sum_nonpos fun r _ ↦ hall r
      linarith [hrho c d hcd]
    obtain ⟨i₀, hi₀⟩ := hex_u a b hab
    obtain ⟨j₀, hj₀⟩ := hex_u b a hab.symm
    have hβ_pos : 0 < β ⟨a, i₀⟩ ⟨b, j₀⟩ := by
      simp only [β, certificateOffDiag_apply, hab, ↓reduceIte]
      have hrho_ba : 0 < certificateRho D b a := hrho b a hab.symm
      positivity
    exact (hY_block_const a b i i₀ j j₀).trans
      ((mul_eq_zero.mp (hβY_zero ⟨a, i₀⟩ ⟨b, j₀⟩)).resolve_left hβ_pos.ne')
  have hY_diag : ∀ (a : Fin k) (i j : Fin (n a)), Y ⟨a, i⟩ ⟨a, j⟩ = ((n a : ℝ))⁻¹ := by
    intro a i j
    have hrow := congr_fun hY_ones ⟨a, i⟩
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Fintype.sum_sigma] at hrow
    rw [Finset.sum_eq_single a] at hrow
    · have hsum_const : ∑ s : Fin (n a), Y ⟨a, i⟩ ⟨a, s⟩ = (n a : ℝ) * Y ⟨a, i⟩ ⟨a, j⟩ := by
        have hconst : ∀ s : Fin (n a), Y ⟨a, i⟩ ⟨a, s⟩ = Y ⟨a, i⟩ ⟨a, j⟩ :=
          fun s ↦ hY_block_const a a i i s j
        simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_const] at hrow
      exact eq_inv_of_mul_eq_one_right hrow
    · intro b _ hba; exact Finset.sum_eq_zero fun s _ ↦ hY_off a b hba.symm i s
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [plantedPartitionMatrix_apply]
  split_ifs with hab
  · subst hab; exact hY_diag a i j
  · exact hY_off a b hab i j

private lemma measurableSet_main_theorem_bad_event {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (hmeas_r : ∀ a i, Measurable (r a i))
    (pairs : Finset (Fin k × Fin k))
    (t_rhs t_psi : ℝ) (t_num t_rho : Fin k × Fin k → ℝ) :
    MeasurableSet
      (({ω | certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) < t_rhs} ∪
        {ω | t_psi < ‖centeredPointMatrix (stochasticBallPoint γ r ω)‖}) ∪
       (⋃ p ∈ pairs,
          {ω | t_num p <
            ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix (sqDistMatrix (stochasticBallPoint γ r ω))) p.1 p.2 *ᵥ
                onesVec (Fin n)))‖ ^ 2}) ∪
       (⋃ p ∈ pairs,
          {ω | certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) p.1 p.2 < t_rho p})) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let X := (Σ _ : Fin k, Fin n) → EuclideanSpace ℝ (Fin m)
  have hcont_sum : ∀ {s : Finset (Fin n)} {f : Fin n → X → ℝ},
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hstep : (fun x : X ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hstep]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hx_meas : Measurable (stochasticBallPoint γ r) := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    simp only [stochasticBallPoint_apply]
    exact (hmeas_r p.1 p.2).add measurable_const
  have hD_cont (u v : Σ _ : Fin k, Fin n) : Continuous (fun x : X ↦ sqDistMatrix x u v) := by
    simp only [sqDistMatrix_apply]; fun_prop
  have hrow_D_cont (c : Fin k) (i : Fin n) :
      Continuous (fun x : X ↦ (blockOf (sqDistMatrix x) c c *ᵥ onesVec (Fin n)) i) := by
    simp only [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply, mul_one]
    exact hcont_sum fun j _ ↦ hD_cont ⟨c, i⟩ ⟨c, j⟩
  have htot_D_cont (c : Fin k) :
      Continuous (fun x : X ↦
        onesVec (Fin n) ⬝ᵥ (blockOf (sqDistMatrix x) c c *ᵥ onesVec (Fin n))) := by
    simp only [dotProduct, onesVec_apply, one_mul]
    exact hcont_sum fun i _ ↦ hrow_D_cont c i
  have hM_cont (u v : Σ _ : Fin k, Fin n) :
      Continuous (fun x : X ↦ blockSlackMatrix (sqDistMatrix x) u v) := by
    simp only [blockSlackMatrix_apply]
    exact ((hD_cont u v).add (continuous_const.mul ((continuous_const.mul (htot_D_cont u.1)).sub
      (continuous_const.mul (hrow_D_cont u.1 u.2))))).add
      (continuous_const.mul ((continuous_const.mul (htot_D_cont v.1)).sub
        (continuous_const.mul (hrow_D_cont v.1 v.2))))
  have hblock_row_cont (a b : Fin k) (i : Fin n) :
      Continuous (fun x : X ↦
        (blockOf (blockSlackMatrix (sqDistMatrix x)) a b *ᵥ onesVec (Fin n)) i) := by
    simp only [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply, mul_one]
    exact hcont_sum fun j _ ↦ hM_cont ⟨a, i⟩ ⟨b, j⟩
  have hz_cont : Continuous (fun x : X ↦ certificateZ (sqDistMatrix x)) := by
    simp only [certificateZ_def]
    split_ifs with h
    · classical
      let S := Finset.univ.filter fun p : Σ _a : Fin k, Σ _b : Fin k, Fin n ↦ p.1 ≠ p.2.1
      have hS_ind (T : Finset (Σ _a : Fin k, Σ _b : Fin k, Fin n)) (hT : T.Nonempty) :
          Continuous (fun x : X ↦ T.inf' hT fun p ↦
            2 * (n : ℝ) / ((n : ℝ) + (n : ℝ)) *
              (blockOf (blockSlackMatrix (sqDistMatrix x)) p.1 p.2.1 *ᵥ
                onesVec (Fin n)) p.2.2) := by
        refine Finset.Nonempty.cons_induction (fun p ↦ ?_) (fun p T hp hT' ih ↦ ?_) hT
        · exact continuous_const.mul (hblock_row_cont p.1 p.2.1 p.2.2)
        · have hcons :
              (fun x : X ↦ (T.cons p hp).inf' (Finset.cons_nonempty (a := p) hp) fun q ↦
                2 * (n : ℝ) / ((n : ℝ) + (n : ℝ)) *
                  (blockOf (blockSlackMatrix (sqDistMatrix x)) q.1 q.2.1 *ᵥ onesVec (Fin n))
                    q.2.2) =
              fun x : X ↦
                min (2 * (n : ℝ) / ((n : ℝ) + (n : ℝ)) *
                    (blockOf (blockSlackMatrix (sqDistMatrix x)) p.1 p.2.1 *ᵥ onesVec (Fin n))
                      p.2.2)
                  (T.inf' hT' fun q ↦
                    2 * (n : ℝ) / ((n : ℝ) + (n : ℝ)) *
                      (blockOf (blockSlackMatrix (sqDistMatrix x)) q.1 q.2.1 *ᵥ onesVec (Fin n))
                        q.2.2) := by
            ext x
            exact Finset.inf'_cons hT' _
          rw [hcons]
          exact (continuous_const.mul (hblock_row_cont p.1 p.2.1 p.2.2)).min ih
      exact hS_ind S h
    · exact continuous_const
  have hpsi_cont : Continuous (fun x : X ↦ ‖centeredPointMatrix x‖) := by
    have hentry_bnd (x y : X) (coord : Fin m) (p : Σ _ : Fin k, Fin n) :
        |centeredPointMatrix x coord p - centeredPointMatrix y coord p| ≤ 2 * dist x y := by
      simp only [centeredPointMatrix_apply, clusterCentroid_def, Finset.card_univ,
        Fintype.card_fin]
      let cx : EuclideanSpace ℝ (Fin m) := (1 / (n : ℝ)) • ∑ i : Fin n, x ⟨p.1, i⟩
      let cy : EuclideanSpace ℝ (Fin m) := (1 / (n : ℝ)) • ∑ i : Fin n, y ⟨p.1, i⟩
      have hsub_eq :
          (x p - ((n : ℝ))⁻¹ • ∑ i : Fin n, x ⟨p.1, i⟩).ofLp coord -
              (y p - ((n : ℝ))⁻¹ • ∑ i : Fin n, y ⟨p.1, i⟩).ofLp coord =
            ((x p - y p) - (cx - cy)).ofLp coord := by
        have hv : (x p - cx) - (y p - cy) = (x p - y p) - (cx - cy) := by abel
        have hcx : cx = ((n : ℝ))⁻¹ • ∑ i : Fin n, x ⟨p.1, i⟩ := by simp [cx]
        have hcy : cy = ((n : ℝ))⁻¹ • ∑ i : Fin n, y ⟨p.1, i⟩ := by simp [cy]
        rw [← hcx, ← hcy, ← hv]
        rfl
      rw [hsub_eq]
      have hcoord_le :
          |((x p - y p) - (cx - cy)).ofLp coord| ≤ ‖(x p - y p) - (cx - cy)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((x p - y p) - (cx - cy)) coord
      have hc_le : ‖cx - cy‖ ≤ dist x y := by
        have hc_eq : cx - cy = (n : ℝ)⁻¹ • ∑ i : Fin n, (x ⟨p.1, i⟩ - y ⟨p.1, i⟩) := by
          dsimp [cx, cy]; rw [one_div, ← smul_sub, Finset.sum_sub_distrib]
        rw [hc_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsum_le : ‖∑ i : Fin n, (x ⟨p.1, i⟩ - y ⟨p.1, i⟩)‖ ≤ (n : ℝ) * dist x y := by
          calc ‖∑ i : Fin n, (x ⟨p.1, i⟩ - y ⟨p.1, i⟩)‖
              ≤ ∑ i : Fin n, ‖x ⟨p.1, i⟩ - y ⟨p.1, i⟩‖ := norm_sum_le _ _
            _ ≤ ∑ _ : Fin n, dist x y := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y _
            _ = (n : ℝ) * dist x y := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (x ⟨p.1, i⟩ - y ⟨p.1, i⟩)‖
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = dist x y := by field_simp [hn_pos.ne']
      calc |((x p - y p) - (cx - cy)).ofLp coord|
          ≤ ‖(x p - y p) - (cx - cy)‖ := hcoord_le
        _ ≤ ‖x p - y p‖ + ‖cx - cy‖ := norm_sub_le _ _
        _ ≤ dist x y + dist x y := add_le_add (dist_le_pi_dist x y p) hc_le
        _ = 2 * dist x y := by ring
    have hop_bnd (x y : X) :
        ‖centeredPointMatrix x - centeredPointMatrix y‖ ≤
          2 * ((m : ℝ) * (k : ℝ) * (n : ℝ)) * dist x y := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      let dM := centeredPointMatrix x - centeredPointMatrix y
      change ‖WithLp.toLp 2 (dM *ᵥ v.ofLp)‖ ≤ _
      have hw_le (coord : Fin m) :
          |(dM *ᵥ v.ofLp) coord| ≤ 2 * ((k : ℝ) * (n : ℝ)) * dist x y * ‖v‖ := by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ p : Σ _ : Fin k, Fin n, dM coord p * v.ofLp p|
            ≤ ∑ p : Σ _ : Fin k, Fin n, |dM coord p * v.ofLp p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Σ _ : Fin k, Fin n, (2 * dist x y * ‖v‖) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [abs_mul]
              have hv_le : |v.ofLp p| ≤ ‖v‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p
              exact mul_le_mul (hentry_bnd x y coord p) hv_le (abs_nonneg _) (by positivity)
          _ = ((k : ℝ) * (n : ℝ)) * (2 * dist x y * ‖v‖) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma,
                Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
          _ = 2 * ((k : ℝ) * (n : ℝ)) * dist x y * ‖v‖ := by ring
      have hw_sq :
          ‖WithLp.toLp 2 (dM *ᵥ v.ofLp)‖ ^ 2 ≤
            (2 * ((m : ℝ) * (k : ℝ) * (n : ℝ)) * dist x y * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left hm_pos.le hm1
        have hb1_nn : 0 ≤ 2 * ((k : ℝ) * (n : ℝ)) * dist x y * ‖v‖ := by positivity
        calc ∑ coord : Fin m, ((dM *ᵥ v.ofLp) coord) ^ 2
            ≤ ∑ _ : Fin m, (2 * ((k : ℝ) * (n : ℝ)) * dist x y * ‖v‖) ^ 2 := by
              refine Finset.sum_le_sum fun coord _ ↦ sq_le_sq.mpr ?_
              rw [abs_of_nonneg hb1_nn]
              exact hw_le coord
          _ = (m : ℝ) * (2 * ((k : ℝ) * (n : ℝ)) * dist x y * ‖v‖) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (m : ℝ) ^ 2 * (2 * ((k : ℝ) * (n : ℝ)) * dist x y * ‖v‖) ^ 2 :=
              mul_le_mul_of_nonneg_right hm_le_sq (sq_nonneg _)
          _ = (2 * ((m : ℝ) * (k : ℝ) * (n : ℝ)) * dist x y * ‖v‖) ^ 2 := by ring
      have habs := sq_le_sq.mp hw_sq
      have hb2_nn : 0 ≤ 2 * ((m : ℝ) * (k : ℝ) * (n : ℝ)) * dist x y * ‖v‖ := by positivity
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hb2_nn] at habs
    rw [Metric.continuous_iff]
    intro y ε₀ hε₀
    let C_lip : ℝ := 2 * ((m : ℝ) * (k : ℝ) * (n : ℝ)) + 1
    refine ⟨ε₀ / C_lip, div_pos hε₀ (by positivity), fun x hx ↦ ?_⟩
    rw [Real.dist_eq]
    calc |‖centeredPointMatrix x‖ - ‖centeredPointMatrix y‖|
        ≤ ‖centeredPointMatrix x - centeredPointMatrix y‖ := abs_norm_sub_norm_le _ _
      _ ≤ 2 * ((m : ℝ) * (k : ℝ) * (n : ℝ)) * dist x y := hop_bnd x y
      _ < C_lip * (ε₀ / C_lip) := by
          have h1 : 2 * ((m : ℝ) * (k : ℝ) * (n : ℝ)) * dist x y ≤ C_lip * dist x y :=
            mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) dist_nonneg
          have h2 : C_lip * dist x y < C_lip * (ε₀ / C_lip) :=
            mul_lt_mul_of_pos_left hx (by positivity)
          linarith
      _ = ε₀ := mul_div_cancel₀ _ (by positivity)
  have hnum_cont (p : Fin k × Fin k) :
      Continuous (fun x : X ↦
        ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
          (blockOf (blockSlackMatrix (sqDistMatrix x)) p.1 p.2 *ᵥ onesVec (Fin n)))‖ ^ 2) := by
    have heq :
        (fun x : X ↦
          ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix x)) p.1 p.2 *ᵥ onesVec (Fin n)))‖ ^ 2) =
        fun x : X ↦ ∑ i : Fin n,
          ((projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix x)) p.1 p.2 *ᵥ onesVec (Fin n))) i) ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    refine hcont_sum fun i _ ↦ Continuous.pow (by
      change Continuous (fun x : X ↦ ∑ j : Fin n, projOrthOnes n i j *
        (blockOf (blockSlackMatrix (sqDistMatrix x)) p.1 p.2 *ᵥ onesVec (Fin n)) j)
      exact hcont_sum fun j _ ↦ continuous_const.mul (hblock_row_cont p.1 p.2 j)) 2
  have hrho_cont (p : Fin k × Fin k) :
      Continuous (fun x : X ↦ certificateRho (sqDistMatrix x) p.1 p.2) := by
    simp only [certificateRho_def, dotProduct, certificateVec_apply, onesVec_apply, mul_one]
    exact hcont_sum fun i _ ↦ (hblock_row_cont p.1 p.2 i).sub (hz_cont.mul continuous_const)
  exact (((hx_meas (isOpen_lt hz_cont continuous_const).measurableSet).union
    (hx_meas (isOpen_lt continuous_const hpsi_cont).measurableSet)).union
    (Finset.measurableSet_biUnion pairs fun p _ ↦
      hx_meas (isOpen_lt continuous_const (hnum_cont p)).measurableSet)).union
    (Finset.measurableSet_biUnion pairs fun p _ ↦
      hx_meas (isOpen_lt (hrho_cont p) continuous_const).measurableSet)

end Helpers

/-! ### 2. Main Exact-Recovery Theorem (Theorem 2) -/

private lemma finset_biUnion_measureReal_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (F : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ p ∈ F, E p) ≤ ∑ p ∈ F, P.real (E p) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hqs]
    exact (prob_measureReal_union_le hP _ _).trans (add_le_add_right ih _)

private lemma main_theorem_deterministic_step {k m n : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hn : 1 ≤ n)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (x : (Σ _ : Fin k, Fin n) → EuclideanSpace ℝ (Fin m))
    {Δ M κ δ C_N C_R C_Z C_rhs K_psi K_frac ε : ℝ}
    {C_num C_rho : Fin k × Fin k → ℝ}
    (hΔ_def : Δ = minCenterDist γ) (hM_def : M = maxCenterDist γ)
    (hκ_eq : M ^ 2 = Δ ^ 2 * κ) (hΔ_pos : 0 < Δ) (hδ_pos : 0 < δ)
    (hCN_pos : 0 < C_N) (hCR_pos : 0 < C_R)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hε_CR : C_R * ε ≤ Δ / 2) (hε_CZ : C_Z * ε ≤ δ)
    (hε_psi : K_psi * ε ≤ δ / 2) (hε_frac : K_frac * ε ≤ δ / 2)
    (hKpsi : 16 * (k : ℝ) ≤ K_psi)
    (hKfrac :
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 * Δ * C_N + 4 * M ^ 2 * C_R) / (2 * Δ ^ 2) ≤ K_frac)
    (hCZ_abs : |C_rhs| ≤ C_Z)
    (hCN_sup : ∀ a b : Fin k, a ≠ b → C_num (a, b) ≤ C_N)
    (hCR_sup : ∀ a b : Fin k, a ≠ b → C_rho (a, b) ≤ C_R)
    (hbr : 2 * (k : ℝ) / (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) + 3 * δ = Δ * (Δ - 2))
    (hω_rhs : (n : ℝ) * Δ * (Δ - 2) + C_rhs * (n : ℝ) * ε ≤ certificateZ (sqDistMatrix x))
    (hω_psi : ‖centeredPointMatrix x‖ ≤
      ((1 + ε) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) / Real.sqrt (m : ℝ) + ε) * Real.sqrt ((k * n : ℝ)))
    (hω_num : ∀ a b : Fin k, a ≠ b →
      ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
        (blockOf (blockSlackMatrix (sqDistMatrix x)) a b *ᵥ onesVec (Fin n)))‖ ^ 2 ≤
        4 * (n : ℝ) ^ 3 * ‖γ a - γ b‖ ^ 2 / (m : ℝ) + C_num (a, b) * (n : ℝ) ^ 3 * ε)
    (hω_rho : ∀ a b : Fin k, a ≠ b →
      (n : ℝ) ^ 2 * (‖γ a - γ b‖ ^ 2 - Δ ^ 2 + 2 * Δ) - C_rho (a, b) * (n : ℝ) ^ 2 * ε ≤
        certificateRho (sqDistMatrix x) a b) :
    IsPrimalOptimal (sqDistMatrix x) k (plantedPartitionMatrix fun _ : Fin k ↦ n) ∧
      ∀ Y, IsPrimalOptimal (sqDistMatrix x) k Y →
        Y = plantedPartitionMatrix fun _ : Fin k ↦ n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Dmat := sqDistMatrix x
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs, Fin.ext_iff]⟩
  have hrho_pair (a b : Fin k) (hab : a ≠ b) :
      (n : ℝ) ^ 2 * (2 * Δ - C_R * ε) ≤ certificateRho Dmat a b := by
    have hp : (a, b) ∈ pairs := by simp [pairs, hab]
    have h1 := hω_rho a b hab
    have hΔ_le : Δ ≤ ‖γ a - γ b‖ := by
      rw [hΔ_def, minCenterDist_def]; dsimp only
      split_ifs with h
      · exact Finset.inf'_le (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp
      · exact (h hpairs_ne).elim
    have hsq : Δ ^ 2 ≤ ‖γ a - γ b‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hΔ_pos.le, abs_of_nonneg (norm_nonneg _)])
    have hCR_ge : C_rho (a, b) ≤ C_R := hCR_sup a b hab
    have hn_sq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hmul1 : (n : ℝ) ^ 2 * (2 * Δ) ≤
        (n : ℝ) ^ 2 * (‖γ a - γ b‖ ^ 2 - Δ ^ 2 + 2 * Δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hn_sq
    have hmul2 : C_rho (a, b) * (n : ℝ) ^ 2 * ε ≤ C_R * ε * (n : ℝ) ^ 2 := by
      calc C_rho (a, b) * (n : ℝ) ^ 2 * ε
          = (C_rho (a, b) * ε) * (n : ℝ) ^ 2 := by ring
        _ ≤ (C_R * ε) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR_ge hε_pos.le) hn_sq
    linarith [show (n : ℝ) ^ 2 * (2 * Δ - C_R * ε) =
      (n : ℝ) ^ 2 * (2 * Δ) - C_R * ε * (n : ℝ) ^ 2 by ring]
  have hrho_pos (a b : Fin k) (hab : a ≠ b) : 0 < certificateRho Dmat a b := by
    have h1 := hrho_pair a b hab
    have h2 : 0 < 2 * Δ - C_R * ε := by linarith
    have hn_sq : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    exact lt_of_lt_of_le (mul_pos hn_sq h2) h1
  have hpsi_term :
      2 * ‖centeredPointMatrix x‖ ^ 2 ≤ (n : ℝ) * (2 * (k : ℝ) / (m : ℝ) + K_psi * ε) := by
    have hσ_le1 : Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (integral_norm_sq_le_one hD)
    have h1 : ‖centeredPointMatrix x‖ ≤
        ((1 + ε) / Real.sqrt (m : ℝ) + ε) * Real.sqrt ((k * n : ℝ)) := by
      have hmul : (1 + ε) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) ≤ (1 + ε) * 1 :=
        mul_le_mul_of_nonneg_left hσ_le1 (by positivity)
      have hdiv : (1 + ε) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) / Real.sqrt (m : ℝ) ≤
          (1 + ε) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hnum : (1 + ε) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) / Real.sqrt (m : ℝ) + ε ≤
          (1 + ε) / Real.sqrt (m : ℝ) + ε := by linarith
      exact hω_psi.trans (mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _))
    have hsq : ‖centeredPointMatrix x‖ ^ 2 ≤
        (((1 + ε) / Real.sqrt (m : ℝ) + ε) * Real.sqrt ((k * n : ℝ))) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
    have hsqrt_m_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
    have hsq_exp : ((1 + ε) / Real.sqrt (m : ℝ) + ε) ^ 2 ≤ 1 / (m : ℝ) + 8 * ε := by
      have h1m : (1 / Real.sqrt (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      have hinv_le1 : 1 / Real.sqrt (m : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hsqrt_m_ge1
      have hsq_le1 : (1 / Real.sqrt (m : ℝ)) ^ 2 ≤ 1 := by
        rw [h1m, div_le_one hm_pos]; exact_mod_cast hm
      have hdiff :
          ((1 + ε) / Real.sqrt (m : ℝ) + ε) ^ 2 - 1 / (m : ℝ) =
            ε * ((2 + ε) * (1 / Real.sqrt (m : ℝ)) ^ 2 +
              2 * (1 + ε) * (1 / Real.sqrt (m : ℝ)) + ε) := by rw [← h1m]; ring
      have hbracket :
          (2 + ε) * (1 / Real.sqrt (m : ℝ)) ^ 2 +
            2 * (1 + ε) * (1 / Real.sqrt (m : ℝ)) + ε ≤ 8 := by
        calc (2 + ε) * (1 / Real.sqrt (m : ℝ)) ^ 2 +
              2 * (1 + ε) * (1 / Real.sqrt (m : ℝ)) + ε
            ≤ (2 + 1) * 1 + 2 * (1 + 1) * 1 + 1 := by gcongr
          _ = 8 := by norm_num
      have hmul_eps := mul_le_mul_of_nonneg_left hbracket hε_pos.le
      linarith
    calc 2 * ‖centeredPointMatrix x‖ ^ 2
        ≤ 2 * (((1 + ε) / Real.sqrt (m : ℝ) + ε) * Real.sqrt ((k * n : ℝ))) ^ 2 := by linarith
      _ = 2 * ((1 + ε) / Real.sqrt (m : ℝ) + ε) ^ 2 * (Real.sqrt ((k * n : ℝ)) ^ 2) := by ring
      _ = 2 * ((1 + ε) / Real.sqrt (m : ℝ) + ε) ^ 2 * ((k : ℝ) * (n : ℝ)) := by
          rw [Real.sq_sqrt (by positivity)]
      _ ≤ 2 * (1 / (m : ℝ) + 8 * ε) * ((k : ℝ) * (n : ℝ)) := by gcongr
      _ = (n : ℝ) * (2 * (k : ℝ) / (m : ℝ) + (16 * (k : ℝ)) * ε) := by ring
      _ ≤ (n : ℝ) * (2 * (k : ℝ) / (m : ℝ) + K_psi * ε) := by gcongr
  have hpair_term (a b : Fin k) (hab : a ≠ b) :
      (‖WithLp.toLp 2 (projOrthOnes n *ᵥ
          (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ *
        ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
          (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖) /
        certificateRho Dmat a b ≤
      (n : ℝ) * ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε)) := by
    have hp_ab : (a, b) ∈ pairs := by simp [pairs, hab]
    have hM_nn : 0 ≤ M := by
      rw [hM_def, maxCenterDist_def]; dsimp only
      split_ifs with h
      · exact (norm_nonneg _).trans
          (Finset.le_sup' (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp_ab)
      · exact (h hpairs_ne).elim
    have hM_ab : ‖γ a - γ b‖ ^ 2 ≤ M ^ 2 := by
      have hle : ‖γ a - γ b‖ ≤ M := by
        rw [hM_def, maxCenterDist_def]; dsimp only
        split_ifs with h
        · exact Finset.le_sup' (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp_ab
        · exact (h hpairs_ne).elim
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nn])
    have hM_ba : ‖γ b - γ a‖ ^ 2 ≤ M ^ 2 := by rw [norm_sub_rev]; exact hM_ab
    have hCN_ab : C_num (a, b) ≤ C_N := hCN_sup a b hab
    have hCN_ba : C_num (b, a) ≤ C_N := hCN_sup b a hab.symm
    let B_num : ℝ := (n : ℝ) ^ 3 * (4 * M ^ 2 / (m : ℝ) + C_N * ε)
    have hB_num_nn : 0 ≤ B_num := by dsimp [B_num]; positivity
    have hva_sq : ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
        (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ ^ 2 ≤ B_num := by
      have h1 := hω_num a b hab
      have h2 : 4 * (n : ℝ) ^ 3 * ‖γ a - γ b‖ ^ 2 / (m : ℝ) ≤
          4 * (n : ℝ) ^ 3 * M ^ 2 / (m : ℝ) := by gcongr
      have h3 : C_num (a, b) * (n : ℝ) ^ 3 * ε ≤ C_N * (n : ℝ) ^ 3 * ε := by gcongr
      have hB_eq : B_num = 4 * (n : ℝ) ^ 3 * M ^ 2 / (m : ℝ) + C_N * (n : ℝ) ^ 3 * ε := by
        dsimp [B_num]; ring
      linarith
    have hvb_sq : ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
        (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖ ^ 2 ≤ B_num := by
      have h1 := hω_num b a hab.symm
      have h2 : 4 * (n : ℝ) ^ 3 * ‖γ b - γ a‖ ^ 2 / (m : ℝ) ≤
          4 * (n : ℝ) ^ 3 * M ^ 2 / (m : ℝ) := by gcongr
      have h3 : C_num (b, a) * (n : ℝ) ^ 3 * ε ≤ C_N * (n : ℝ) ^ 3 * ε := by gcongr
      have hB_eq : B_num = 4 * (n : ℝ) ^ 3 * M ^ 2 / (m : ℝ) + C_N * (n : ℝ) ^ 3 * ε := by
        dsimp [B_num]; ring
      linarith
    have hprod_num :
        ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ *
          ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖ ≤ B_num := by
      have hsq_prod :
          (‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ *
            ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖) ^ 2 ≤ B_num ^ 2 := by
        rw [mul_pow, sq B_num]
        exact mul_le_mul hva_sq hvb_sq (sq_nonneg _) hB_num_nn
      have habs := sq_le_sq.mp hsq_prod
      rwa [abs_of_nonneg (by positivity), abs_of_nonneg hB_num_nn] at habs
    have hden_pos : 0 < (n : ℝ) ^ 2 * (2 * Δ - C_R * ε) := by
      have : 0 < 2 * Δ - C_R * ε := by linarith
      positivity
    calc (‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ *
          ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖) /
          certificateRho Dmat a b
        ≤ B_num / ((n : ℝ) ^ 2 * (2 * Δ - C_R * ε)) :=
          div_le_div₀ hB_num_nn hprod_num hden_pos (hrho_pair a b hab)
      _ = (n : ℝ) * ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε)) := by
          dsimp [B_num]
          have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
          field_simp [hn2_ne]
  have hcard_lt :
      (∑ a : Fin k, ∑ _ ∈ Finset.univ.filter (fun b : Fin k ↦ a < b), (1 : ℝ)) =
        (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hsum_nat :
        (∑ a : Fin k, (Finset.univ.filter (fun b : Fin k ↦ a < b)).card) * 2 = k * (k - 1) := by
      have hcard_off :
          (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)).card = k * (k - 1) := by
        have hcompl :
            (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)).card +
              (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2)).card =
              (Finset.univ : Finset (Fin k × Fin k)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext p; simp [em']
          · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
        have hdiag :
            (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2)).card = k := by
          have heq : Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2) =
              Finset.univ.image (fun a : Fin k ↦ (a, a)) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h⟩, fun ⟨a, ha⟩ ↦ by cases ha; rfl⟩
          rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
            Finset.card_univ, Fintype.card_fin]
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcompl
        have hk_mul : k * k = k * (k - 1) + k := by
          cases k with
          | zero => omega
          | succ k' => simp [Nat.mul_succ]
        linarith
      have hsplit_off :
          (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)).card =
            (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card +
              (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_iff_lt_or_gt
        · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
      have hlt_eq_gt :
          (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1)).card =
            (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p q _ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      have hsigma :
          (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card =
            ∑ a : Fin k, (Finset.univ.filter (fun b : Fin k ↦ a < b)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_filter]
      linarith
    have hcast : ((∑ a : Fin k, (Finset.univ.filter (fun b : Fin k ↦ a < b)).card : ℕ) : ℝ) * 2 =
        ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ) := Nat.cast_sub (by omega : 1 ≤ k)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast at hcast
    rw [hk1_cast] at hcast
    norm_num at hcast
    linarith
  have hsum_pairs :
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
        (‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ *
          ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖) /
          certificateRho Dmat a b ≤
      (n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) + δ / 2) := by
    have hle_sum :
        ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ *
            ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖) /
            certificateRho Dmat a b ≤
        ∑ a : Fin k, ∑ _ ∈ Finset.univ.filter (fun b : Fin k ↦ a < b),
          ((n : ℝ) * ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε))) := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b hb ↦ ?_
      exact hpair_term a b (ne_of_lt (Finset.mem_filter.mp hb).2)
    have hfactor_sum :
        (∑ a : Fin k, ∑ _ ∈ Finset.univ.filter (fun b : Fin k ↦ a < b),
          ((n : ℝ) * ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε)))) =
        (n : ℝ) * (((k : ℝ) * ((k : ℝ) - 1) / 2) *
          ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε))) := by
      calc (∑ a : Fin k, ∑ _ ∈ Finset.univ.filter (fun b : Fin k ↦ a < b),
            ((n : ℝ) * ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε))))
          = (∑ a : Fin k, ∑ _ ∈ Finset.univ.filter (fun b : Fin k ↦ a < b), (1 : ℝ)) *
              ((n : ℝ) * ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
        _ = ((k : ℝ) * ((k : ℝ) - 1) / 2) *
              ((n : ℝ) * ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε))) := by
            rw [hcard_lt]
        _ = (n : ℝ) * (((k : ℝ) * ((k : ℝ) - 1) / 2) *
              ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε))) := by ring
    have hfrac_diff :
        ((k : ℝ) * ((k : ℝ) - 1) / 2) *
          ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε)) ≤
          (k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) + δ / 2 := by
      have hden1 : Δ ≤ 2 * Δ - C_R * ε := by linarith
      have hden1_pos : 0 < 2 * Δ - C_R * ε := by linarith
      have hden_pos : 0 < 2 * Δ * (2 * Δ - C_R * ε) := by positivity
      have hnum_id :
          ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε) -
              (4 * M ^ 2 / (m : ℝ)) / (2 * Δ)) *
            (2 * Δ * (2 * Δ - C_R * ε)) =
          ε * (2 * Δ * C_N + (4 * M ^ 2 / (m : ℝ)) * C_R) := by
        have hne1 : 2 * Δ - C_R * ε ≠ 0 := hden1_pos.ne'
        have hne2 : 2 * Δ ≠ 0 := by positivity
        calc ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε) -
                (4 * M ^ 2 / (m : ℝ)) / (2 * Δ)) *
              (2 * Δ * (2 * Δ - C_R * ε))
            = (4 * M ^ 2 / (m : ℝ) + C_N * ε) * (2 * Δ) -
                (4 * M ^ 2 / (m : ℝ)) * (2 * Δ - C_R * ε) := by
              rw [sub_mul]
              congr 1
              · calc (4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε) *
                      (2 * Δ * (2 * Δ - C_R * ε))
                    = ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε) *
                        (2 * Δ - C_R * ε)) * (2 * Δ) := by ring
                  _ = (4 * M ^ 2 / (m : ℝ) + C_N * ε) * (2 * Δ) := by
                      rw [div_mul_cancel₀ _ hne1]
              · calc (4 * M ^ 2 / (m : ℝ)) / (2 * Δ) * (2 * Δ * (2 * Δ - C_R * ε))
                    = ((4 * M ^ 2 / (m : ℝ)) / (2 * Δ) * (2 * Δ)) * (2 * Δ - C_R * ε) := by ring
                  _ = (4 * M ^ 2 / (m : ℝ)) * (2 * Δ - C_R * ε) := by
                      rw [div_mul_cancel₀ _ hne2]
          _ = ε * (2 * Δ * C_N + (4 * M ^ 2 / (m : ℝ)) * C_R) := by ring
      have hdiff_id :
          (4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε) - (4 * M ^ 2 / (m : ℝ)) / (2 * Δ) =
            ε * (2 * Δ * C_N + (4 * M ^ 2 / (m : ℝ)) * C_R) / (2 * Δ * (2 * Δ - C_R * ε)) :=
        (eq_div_iff hden_pos.ne').mpr hnum_id
      have h1m : (4 * M ^ 2 / (m : ℝ)) * C_R ≤ 4 * M ^ 2 * C_R := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hdiv : 4 * M ^ 2 / (m : ℝ) ≤ 4 * M ^ 2 := div_le_self (by positivity) hm1
        exact mul_le_mul_of_nonneg_right hdiv hCR_pos.le
      have hden_prod : 2 * Δ ^ 2 ≤ 2 * Δ * (2 * Δ - C_R * ε) := by
        calc 2 * Δ ^ 2 = (2 * Δ) * Δ := by ring
          _ ≤ (2 * Δ) * (2 * Δ - C_R * ε) := mul_le_mul_of_nonneg_left hden1 (by positivity)
      have hnum_le :
          ε * (2 * Δ * C_N + (4 * M ^ 2 / (m : ℝ)) * C_R) ≤
            ε * (2 * Δ * C_N + 4 * M ^ 2 * C_R) := by gcongr
      have hdiv_le :
          ε * (2 * Δ * C_N + (4 * M ^ 2 / (m : ℝ)) * C_R) / (2 * Δ * (2 * Δ - C_R * ε)) ≤
            ε * (2 * Δ * C_N + 4 * M ^ 2 * C_R) / (2 * Δ ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_prod
      have hk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hbase_eq :
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * ((4 * M ^ 2 / (m : ℝ)) / (2 * Δ)) =
            (k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) := by
        rw [hκ_eq]
        have hne : 2 * Δ ≠ 0 := by positivity
        field_simp [hne]
        ring
      have hK_le :
          ((k : ℝ) * ((k : ℝ) - 1) / 2) *
            (ε * (2 * Δ * C_N + 4 * M ^ 2 * C_R) / (2 * Δ ^ 2)) ≤ K_frac * ε := by
        calc ((k : ℝ) * ((k : ℝ) - 1) / 2) *
              (ε * (2 * Δ * C_N + 4 * M ^ 2 * C_R) / (2 * Δ ^ 2))
            = (((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 * Δ * C_N + 4 * M ^ 2 * C_R) /
                (2 * Δ ^ 2)) * ε := by ring
          _ ≤ K_frac * ε := mul_le_mul_of_nonneg_right hKfrac hε_pos.le
      have hmul_div := mul_le_mul_of_nonneg_left hdiv_le hk_nn
      have hdistrib :
          ((k : ℝ) * ((k : ℝ) - 1) / 2) *
            ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε)) =
          ((k : ℝ) * ((k : ℝ) - 1) / 2) *
            ((4 * M ^ 2 / (m : ℝ) + C_N * ε) / (2 * Δ - C_R * ε) -
              (4 * M ^ 2 / (m : ℝ)) / (2 * Δ)) +
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * ((4 * M ^ 2 / (m : ℝ)) / (2 * Δ)) := by ring
      rw [hdiff_id] at hdistrib
      linarith
    rw [hfactor_sum] at hle_sum
    exact hle_sum.trans (mul_le_mul_of_nonneg_left hfrac_diff hn_pos.le)
  have hcert_lhs :
      2 * ‖centeredPointMatrix x‖ ^ 2 +
        ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)))‖ *
            ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix Dmat) b a *ᵥ onesVec (Fin n)))‖) /
            certificateRho Dmat a b <
      (n : ℝ) * (Δ * (Δ - 2) - δ) := by
    have hscalar :
        2 * (k : ℝ) / (m : ℝ) + K_psi * ε +
          ((k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) + δ / 2) <
        Δ * (Δ - 2) - δ := by
      clear hω_rhs hω_psi hω_num hω_rho hrho_pair hrho_pos hpsi_term hpair_term hsum_pairs
      linarith
    have h1 := mul_lt_mul_of_pos_left hscalar hn_pos
    have hadd := add_le_add hpsi_term hsum_pairs
    have hfac :
        (n : ℝ) * (2 * (k : ℝ) / (m : ℝ) + K_psi * ε) +
          (n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) + δ / 2) =
        (n : ℝ) * (2 * (k : ℝ) / (m : ℝ) + K_psi * ε +
          ((k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) + δ / 2)) := by ring
    exact lt_of_le_of_lt hadd (hfac ▸ h1)
  have hrhs_ge : (n : ℝ) * (Δ * (Δ - 2) - δ) ≤ certificateZ Dmat := by
    have hneg_ge : -δ ≤ C_rhs * ε := by
      have h1 : -|C_rhs| ≤ C_rhs := neg_abs_le C_rhs
      have h2 : -(|C_rhs| * ε) ≤ C_rhs * ε := by
        have h := mul_le_mul_of_nonneg_right h1 hε_pos.le
        linarith
      have h3 : |C_rhs| * ε ≤ C_Z * ε := mul_le_mul_of_nonneg_right hCZ_abs hε_pos.le
      linarith
    have hmul : -(n : ℝ) * δ ≤ C_rhs * (n : ℝ) * ε := by
      have h := mul_le_mul_of_nonneg_left hneg_ge hn_pos.le
      calc -(n : ℝ) * δ = (n : ℝ) * (-δ) := by ring
        _ ≤ (n : ℝ) * (C_rhs * ε) := h
        _ = C_rhs * (n : ℝ) * ε := by ring
    calc (n : ℝ) * (Δ * (Δ - 2) - δ)
        = -(n : ℝ) * δ + (n : ℝ) * Δ * (Δ - 2) := by ring
      _ ≤ C_rhs * (n : ℝ) * ε + (n : ℝ) * Δ * (Δ - 2) := add_le_add_left hmul _
      _ = (n : ℝ) * Δ * (Δ - 2) + C_rhs * (n : ℝ) * ε := add_comm _ _
      _ ≤ certificateZ Dmat := hω_rhs
  exact dual_certificate_corollary_unique hk (fun _ ↦ hn) x hrho_pos
    (lt_of_lt_of_le hcert_lhs hrhs_ge)

section MainTheorem

/-- Main exact-recovery theorem (Theorem 2): under the separation condition
`\Delta > 2 + (k^2 / m) \mathrm{Cond}(\gamma)`, the $k$-means SDP relaxation uniquely recovers
the planted clusters in the $(\mathcal{D}, \gamma, n)$-stochastic ball model with probability
`1 - e^{-\Omega_{\mathcal{D}, \gamma}(n)}`. -/
theorem main_theorem.{u} {k m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (hsep : 2 + ((k : ℝ) ^ 2 / (m : ℝ)) * centerCond γ < minCenterDist γ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
      IsStochasticBallSample P D r →
      1 - c₁ * Real.exp (-c₂ * (n : ℝ)) ≤
        P.real {ω | IsPrimalOptimal
          (sqDistMatrix (stochasticBallPoint γ r ω)) k
          (plantedPartitionMatrix fun _ : Fin k ↦ n) ∧
          ∀ Y, IsPrimalOptimal (sqDistMatrix (stochasticBallPoint γ r ω)) k Y →
            Y = plantedPartitionMatrix fun _ : Fin k ↦ n} := by
  obtain ⟨hm, hk, hΔ2, hcond1⟩ := params_of_separation_condition γ hsep
  have hΔ_pos : 0 < minCenterDist γ := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ : ℝ := minCenterDist γ
  let M : ℝ := maxCenterDist γ
  let κ : ℝ := centerCond γ
  have hκ_eq : M ^ 2 = Δ ^ 2 * κ := by
    dsimp [κ, M, Δ]; rw [centerCond_def]; field_simp [hΔ_pos.ne']
  have hstrict :
      2 * (k : ℝ) / (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) < Δ * (Δ - 2) := by
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hterm1 : 2 * (k : ℝ) ≤ (k : ℝ) * Δ := by nlinarith
    have hterm2 : 2 * (k : ℝ) ≤ (k : ℝ) * Δ * κ := by nlinarith
    have hnum : 2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * Δ * κ ≤ (k : ℝ) ^ 2 * Δ * κ := by nlinarith
    have hdiv :
        2 * (k : ℝ) / (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ) ≤
          Δ * (((k : ℝ) ^ 2 / (m : ℝ)) * κ) := by
      have h1 := div_le_div_of_nonneg_right hnum hm_pos.le
      calc 2 * (k : ℝ) / (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ)
          = (2 * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * Δ * κ) / (m : ℝ) := by ring
        _ ≤ ((k : ℝ) ^ 2 * Δ * κ) / (m : ℝ) := h1
        _ = Δ * (((k : ℝ) ^ 2 / (m : ℝ)) * κ) := by ring
    have hsep' : ((k : ℝ) ^ 2 / (m : ℝ)) * κ < Δ - 2 := by dsimp [Δ, κ]; linarith
    have hmul := mul_lt_mul_of_pos_left hsep' hΔ_pos
    linarith
  let δ : ℝ := (Δ * (Δ - 2) -
    (2 * (k : ℝ) / (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * Δ * κ / (m : ℝ))) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs, Fin.ext_iff]⟩
  choose C_num_sub hC_num_sub using
    fun p : {p : Fin k × Fin k // p.1 ≠ p.2} ↦ bound_on_numerator hm hD γ p.2
  let C_num : Fin k × Fin k → ℝ := fun p ↦ if hp : p.1 ≠ p.2 then C_num_sub ⟨p, hp⟩ else 0
  choose C_rho_sub hC_rho_sub using
    fun p : {p : Fin k × Fin k // p.1 ≠ p.2} ↦ bound_on_rho_repaired hm hk hD γ hΔ_pos p.2
  let C_rho : Fin k × Fin k → ℝ := fun p ↦ if hp : p.1 ≠ p.2 then C_rho_sub ⟨p, hp⟩ else 0
  obtain ⟨C_rhs, hC_rhs⟩ := bound_on_rhs hm hk hD γ (by linarith : 1 ≤ minCenterDist γ)
  let C_N : ℝ := max 1 (pairs.sup' hpairs_ne C_num)
  let C_R : ℝ := max 1 (pairs.sup' hpairs_ne C_rho)
  let C_Z : ℝ := |C_rhs| + 1
  have hCN_pos : 0 < C_N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCR_pos : 0 < C_R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCZ_pos : 0 < C_Z := by dsimp [C_Z]; positivity
  let K_psi : ℝ := 16 * (k : ℝ) + 1
  let K_frac : ℝ :=
    ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 * Δ * C_N + 4 * M ^ 2 * C_R) / (2 * Δ ^ 2) + 1
  have hk1 : 0 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hKpsi_pos : 0 < K_psi := by dsimp [K_psi]; positivity
  have hKfrac_pos : 0 < K_frac := by dsimp [K_frac]; positivity
  let ε : ℝ :=
    min 1 (min (Δ / (2 * C_R)) (min (δ / C_Z) (min (δ / (2 * K_psi)) (δ / (2 * K_frac)))))
  have hε_pos : 0 < ε :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_CR : C_R * ε ≤ Δ / 2 := by
    have h1 : ε ≤ Δ / (2 * C_R) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hCR_pos.le
    have hne : (2 * C_R) ≠ 0 := by positivity
    calc C_R * ε ≤ C_R * (Δ / (2 * C_R)) := h2
      _ = Δ / 2 := by field_simp [hne]
  have hε_CZ : C_Z * ε ≤ δ := by
    have h1 : ε ≤ δ / C_Z := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hCZ_pos.le
    calc C_Z * ε ≤ C_Z * (δ / C_Z) := h2
      _ = δ := by field_simp [hCZ_pos.ne']
  have hε_psi : K_psi * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * K_psi) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 hKpsi_pos.le
    have hne : (2 * K_psi) ≠ 0 := by positivity
    calc K_psi * ε ≤ K_psi * (δ / (2 * K_psi)) := h2
      _ = δ / 2 := by field_simp [hne]
  have hε_frac : K_frac * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * K_frac) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 hKfrac_pos.le
    have hne : (2 * K_frac) ≠ 0 := by positivity
    calc K_frac * ε ≤ K_frac * (δ / (2 * K_frac)) := h2
      _ = δ / 2 := by field_simp [hne]
  obtain ⟨c₁_rhs, hc₁_rhs, c₂_rhs, hc₂_rhs, h11⟩ := hC_rhs hε_pos
  choose c₁_12_sub hc₁_12_sub c₂_12_sub hc₂_12_sub h12_sub using
    fun p : {p : Fin k × Fin k // p.1 ≠ p.2} ↦ hC_num_sub p hε_pos hε_le1
  choose c₁_13_sub hc₁_13_sub c₂_13_sub hc₂_13_sub h13_sub using
    fun p : {p : Fin k × Fin k // p.1 ≠ p.2} ↦ hC_rho_sub p hε_pos
  let c₁_12 : Fin k × Fin k → ℝ := fun p ↦ if hp : p.1 ≠ p.2 then c₁_12_sub ⟨p, hp⟩ else 1
  let c₂_12 : Fin k × Fin k → ℝ := fun p ↦ if hp : p.1 ≠ p.2 then c₂_12_sub ⟨p, hp⟩ else 1
  let c₁_13 : Fin k × Fin k → ℝ := fun p ↦ if hp : p.1 ≠ p.2 then c₁_13_sub ⟨p, hp⟩ else 1
  let c₂_13 : Fin k × Fin k → ℝ := fun p ↦ if hp : p.1 ≠ p.2 then c₂_13_sub ⟨p, hp⟩ else 1
  have hc₁_12 (p : Fin k × Fin k) : 0 < c₁_12 p := by
    by_cases hp : p.1 ≠ p.2
    · dsimp [c₁_12]; rw [dite_eq_left hp]; exact hc₁_12_sub ⟨p, hp⟩
    · dsimp [c₁_12]; rw [dite_eq_right hp]; exact zero_lt_one
  have hc₂_12 (p : Fin k × Fin k) : 0 < c₂_12 p := by
    by_cases hp : p.1 ≠ p.2
    · dsimp [c₂_12]; rw [dite_eq_left hp]; exact hc₂_12_sub ⟨p, hp⟩
    · dsimp [c₂_12]; rw [dite_eq_right hp]; exact zero_lt_one
  have hc₁_13 (p : Fin k × Fin k) : 0 < c₁_13 p := by
    by_cases hp : p.1 ≠ p.2
    · dsimp [c₁_13]; rw [dite_eq_left hp]; exact hc₁_13_sub ⟨p, hp⟩
    · dsimp [c₁_13]; rw [dite_eq_right hp]; exact zero_lt_one
  have hc₂_13 (p : Fin k × Fin k) : 0 < c₂_13 p := by
    by_cases hp : p.1 ≠ p.2
    · dsimp [c₂_13]; rw [dite_eq_left hp]; exact hc₂_13_sub ⟨p, hp⟩
    · dsimp [c₂_13]; rw [dite_eq_right hp]; exact zero_lt_one
  have h12 (p : Fin k × Fin k) (hp : p ∈ pairs) {n : ℕ} (hn : n ≥ 1) {Ω : Type u}
      [MeasurableSpace Ω] (P : Measure Ω) (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
      (hr : IsStochasticBallSample P D r) :
      P.real {ω |
        4 * (n : ℝ) ^ 3 * ‖γ p.1 - γ p.2‖ ^ 2 / (m : ℝ) + C_num p * (n : ℝ) ^ 3 * ε <
          ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix (stochasticBallPoint γ r ω))) p.1 p.2 *ᵥ
              onesVec (Fin n)))‖ ^ 2} ≤ c₁_12 p * Real.exp (-c₂_12 p * (n : ℝ)) := by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    simpa [C_num, c₁_12, c₂_12, hne] using h12_sub ⟨p, hne⟩ n hn P r hr
  have h13 (p : Fin k × Fin k) (hp : p ∈ pairs) {n : ℕ} (hn : n ≥ 1) {Ω : Type u}
      [MeasurableSpace Ω] (P : Measure Ω) (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
      (hr : IsStochasticBallSample P D r) :
      P.real {ω |
        certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) p.1 p.2 <
          (n : ℝ) ^ 2 * (‖γ p.1 - γ p.2‖ ^ 2 - minCenterDist γ ^ 2 + 2 * minCenterDist γ) -
            C_rho p * (n : ℝ) ^ 2 * ε} ≤ c₁_13 p * Real.exp (-c₂_13 p * (n : ℝ)) := by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    simpa [C_rho, c₁_13, c₂_13, hne] using h13_sub ⟨p, hne⟩ n hn P r hr
  obtain ⟨c₁_14, hc₁_14, c₂_14, hc₂_14, h14⟩ :=
    bound_on_spectral_norm_of_psi hm (by omega : 1 ≤ k) hD γ hε_pos
  let c₁ : ℝ := 1 + c₁_rhs + c₁_14 + (∑ p ∈ pairs, c₁_12 p) + (∑ p ∈ pairs, c₁_13 p)
  have hc₁ : 0 < c₁ := by
    have s1 : 0 ≤ ∑ p ∈ pairs, c₁_12 p := Finset.sum_nonneg fun p _ ↦ (hc₁_12 p).le
    have s2 : 0 ≤ ∑ p ∈ pairs, c₁_13 p := Finset.sum_nonneg fun p _ ↦ (hc₁_13 p).le
    dsimp [c₁]; linarith
  let c₂ : ℝ := min (min c₂_rhs c₂_14)
    (min (pairs.inf' hpairs_ne c₂_12) (pairs.inf' hpairs_ne c₂_13))
  have hc₂ : 0 < c₂ := lt_min (lt_min hc₂_rhs hc₂_14)
    (lt_min ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hc₂_12 p)
      ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hc₂_13 p))
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn Ω _ P r hr ↦ ?_⟩
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨hP, _, hmeas_r, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E_rhs := {ω | certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) <
    (n : ℝ) * Δ * (Δ - 2) + C_rhs * (n : ℝ) * ε}
  let E_psi := {ω |
    ((1 + ε) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) / Real.sqrt (m : ℝ) + ε) * Real.sqrt ((k * n : ℝ)) <
      ‖centeredPointMatrix (stochasticBallPoint γ r ω)‖}
  let E_num (p : Fin k × Fin k) := {ω |
    4 * (n : ℝ) ^ 3 * ‖γ p.1 - γ p.2‖ ^ 2 / (m : ℝ) + C_num p * (n : ℝ) ^ 3 * ε <
      ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
        (blockOf (blockSlackMatrix (sqDistMatrix (stochasticBallPoint γ r ω))) p.1 p.2 *ᵥ
          onesVec (Fin n)))‖ ^ 2}
  let E_rho (p : Fin k × Fin k) := {ω |
    certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) p.1 p.2 <
      (n : ℝ) ^ 2 * (‖γ p.1 - γ p.2‖ ^ 2 - Δ ^ 2 + 2 * Δ) - C_rho p * (n : ℝ) ^ 2 * ε}
  let E_bad : Set Ω := E_rhs ∪ E_psi ∪ (⋃ p ∈ pairs, E_num p) ∪ (⋃ p ∈ pairs, E_rho p)
  have hsub_compl : E_badᶜ ⊆ {ω | IsPrimalOptimal
      (sqDistMatrix (stochasticBallPoint γ r ω)) k
      (plantedPartitionMatrix fun _ : Fin k ↦ n) ∧
      ∀ Y, IsPrimalOptimal (sqDistMatrix (stochasticBallPoint γ r ω)) k Y →
        Y = plantedPartitionMatrix fun _ : Fin k ↦ n} := by
    intro ω hω
    simp only [E_bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
    rcases hω with ⟨⟨⟨hω_rhs, hω_psi⟩, hω_num⟩, hω_rho⟩
    simp only [E_rhs, E_psi, E_num, E_rho, Set.mem_ofPred_eq,
      not_lt] at hω_rhs hω_psi hω_num hω_rho
    exact main_theorem_deterministic_step hm hk hn hD γ (stochasticBallPoint γ r ω)
      rfl rfl hκ_eq hΔ_pos hδ_pos hCN_pos hCR_pos hε_pos hε_le1 hε_CR hε_CZ hε_psi hε_frac
      (by dsimp [K_psi]; linarith) (by dsimp [K_frac]; linarith) (by dsimp [C_Z]; linarith)
      (fun a b hab ↦ (Finset.le_sup' C_num (by simp [pairs, hab])).trans (le_max_right _ _))
      (fun a b hab ↦ (Finset.le_sup' C_rho (by simp [pairs, hab])).trans (le_max_right _ _))
      (by dsimp [δ]; ring) hω_rhs hω_psi
      (fun a b hab ↦ hω_num (a, b) (by simp [pairs, hab]))
      (fun a b hab ↦ hω_rho (a, b) (by simp [pairs, hab]))
  have hE_bad_meas : MeasurableSet E_bad :=
    measurableSet_main_theorem_bad_event hm hn γ r hmeas_r pairs _ _ _ _
  have hsum12 :
      P.real (⋃ p ∈ pairs, E_num p) ≤ (∑ p ∈ pairs, c₁_12 p) * Real.exp (-c₂ * (n : ℝ)) := by
    calc P.real (⋃ p ∈ pairs, E_num p)
        ≤ ∑ p ∈ pairs, P.real (E_num p) := finset_biUnion_measureReal_le hP pairs E_num
      _ ≤ ∑ p ∈ pairs, c₁_12 p * Real.exp (-c₂_12 p * (n : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ h12 p hp hn P r hr
      _ ≤ ∑ p ∈ pairs, c₁_12 p * Real.exp (-c₂ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) (hc₁_12 p).le
          have hc2_le : c₂ ≤ c₂_12 p :=
            (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le c₂_12 hp))
          exact mul_le_mul_of_nonneg_right (neg_le_neg hc2_le) hn_pos.le
      _ = (∑ p ∈ pairs, c₁_12 p) * Real.exp (-c₂ * (n : ℝ)) := (Finset.sum_mul _ _ _).symm
  have hsum13 :
      P.real (⋃ p ∈ pairs, E_rho p) ≤ (∑ p ∈ pairs, c₁_13 p) * Real.exp (-c₂ * (n : ℝ)) := by
    calc P.real (⋃ p ∈ pairs, E_rho p)
        ≤ ∑ p ∈ pairs, P.real (E_rho p) := finset_biUnion_measureReal_le hP pairs E_rho
      _ ≤ ∑ p ∈ pairs, c₁_13 p * Real.exp (-c₂_13 p * (n : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ h13 p hp hn P r hr
      _ ≤ ∑ p ∈ pairs, c₁_13 p * Real.exp (-c₂ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) (hc₁_13 p).le
          have hc2_le : c₂ ≤ c₂_13 p :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le c₂_13 hp))
          exact mul_le_mul_of_nonneg_right (neg_le_neg hc2_le) hn_pos.le
      _ = (∑ p ∈ pairs, c₁_13 p) * Real.exp (-c₂ * (n : ℝ)) := (Finset.sum_mul _ _ _).symm
  have hbad_le : P.real E_bad ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
    have u1 := prob_measureReal_union_le hP
      (E_rhs ∪ E_psi ∪ ⋃ p ∈ pairs, E_num p) (⋃ p ∈ pairs, E_rho p)
    have u2 := prob_measureReal_union_le hP (E_rhs ∪ E_psi) (⋃ p ∈ pairs, E_num p)
    have u3 := prob_measureReal_union_le hP E_rhs E_psi
    have hrhs_le : P.real E_rhs ≤ c₁_rhs * Real.exp (-c₂ * (n : ℝ)) := by
      refine (h11 n hn P r hr).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₁_rhs.le)
      have hc2_le : c₂ ≤ c₂_rhs := (min_le_left _ _).trans (min_le_left _ _)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hc2_le) hn_pos.le
    have hpsi_le : P.real E_psi ≤ c₁_14 * Real.exp (-c₂ * (n : ℝ)) := by
      refine (h14 n hn P r hr).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₁_14.le)
      have hc2_le : c₂ ≤ c₂_14 := (min_le_left _ _).trans (min_le_right _ _)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hc2_le) hn_pos.le
    have hexp_pos : 0 ≤ Real.exp (-c₂ * (n : ℝ)) := (Real.exp_pos _).le
    have hc1_eq : c₁ * Real.exp (-c₂ * (n : ℝ)) =
        Real.exp (-c₂ * (n : ℝ)) + c₁_rhs * Real.exp (-c₂ * (n : ℝ)) +
          c₁_14 * Real.exp (-c₂ * (n : ℝ)) + (∑ p ∈ pairs, c₁_12 p) * Real.exp (-c₂ * (n : ℝ)) +
          (∑ p ∈ pairs, c₁_13 p) * Real.exp (-c₂ * (n : ℝ)) := by
      dsimp [c₁]; ring
    linarith
  have hcompl : P.real E_bad + P.real E_badᶜ = 1 := by
    simpa [Measure.real] using probReal_add_probReal_compl hE_bad_meas
  have hmono : P.real E_badᶜ ≤ P.real {ω | IsPrimalOptimal
      (sqDistMatrix (stochasticBallPoint γ r ω)) k
      (plantedPartitionMatrix fun _ : Fin k ↦ n) ∧
      ∀ Y, IsPrimalOptimal (sqDistMatrix (stochasticBallPoint γ r ω)) k Y →
        Y = plantedPartitionMatrix fun _ : Fin k ↦ n} := prob_measureReal_mono hP hsub_compl
  linarith

end MainTheorem

/-! ### 3. Non-Degenerate Intended-Domain Witness -/

section Witness

private def circleParam2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private def circleAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal ((2 * Real.pi)⁻¹)) • (volume.restrict (Set.Ioc 0 (2 * Real.pi)))

private def uniformCircle2DLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  circleAngleMeasure.map circleParam2D

private lemma circleParam2D_norm (θ : ℝ) : ‖circleParam2D θ‖ = 1 := by
  have hsq : ‖circleParam2D θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [circleParam2D, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (circleParam2D θ)]

private lemma exists_cos_sin_of_sq_add_sq_eq_one {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    ∃ θ₀ : ℝ, Real.cos θ₀ = a ∧ Real.sin θ₀ = c := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg (a + 1)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg (a - 1)]
  let θ₁ := Real.arccos a
  have hcos : Real.cos θ₁ = a := Real.cos_arccos ha1 ha2
  have hsin_sq : Real.sin θ₁ ^ 2 = c ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ₁
    rw [hcos] at this
    linarith
  have hsin_cases : Real.sin θ₁ = c ∨ Real.sin θ₁ = -c := by
    have hfac : (Real.sin θ₁ - c) * (Real.sin θ₁ + c) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hsin_cases with h1 | h2
  · exact ⟨θ₁, hcos, h1⟩
  · exact ⟨-θ₁, by rw [Real.cos_neg, hcos], by rw [Real.sin_neg, h2, neg_neg]⟩

private lemma isStochasticBallLaw_uniformCircle2DLaw :
    IsStochasticBallLaw uniformCircle2DLaw := by
  have hcirc_eq : circleParam2D = fun θ : ℝ ↦
      Real.cos θ • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.sin θ • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext θ i; fin_cases i <;> simp [circleParam2D]
  have hcirc_cont : Continuous circleParam2D := by
    rw [hcirc_eq]; fun_prop
  have hcirc_meas : Measurable circleParam2D := hcirc_cont.measurable
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have _hprob_ang : IsProbabilityMeasure circleAngleMeasure := by
    refine ⟨?_⟩
    simp only [circleAngleMeasure, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ h2pi_pos.ne', ENNReal.ofReal_one]
  have hprob_circ : IsProbabilityMeasure uniformCircle2DLaw :=
    ⟨by rw [uniformCircle2DLaw, Measure.map_apply hcirc_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [isStochasticBallLaw_def]
  refine ⟨hprob_circ, ?_, ?_, ?_⟩
  · rw [ae_iff]
    have hpre : circleParam2D ⁻¹' {r : EuclideanSpace ℝ (Fin 2) | ¬ ‖r‖ ≤ 1} = ∅ := by
      ext θ; simp [circleParam2D_norm θ]
    have hmeas_set : MeasurableSet {r : EuclideanSpace ℝ (Fin 2) | ¬ ‖r‖ ≤ 1} :=
      (isClosed_le continuous_norm continuous_const).measurableSet.compl
    rw [uniformCircle2DLaw, Measure.map_apply hcirc_meas hmeas_set, hpre, measure_empty]
  · intro U
    have hU_meas : Measurable (Matrix.toEuclideanLin U.1) :=
      (Matrix.toEuclideanLin U.1).continuous_of_finiteDimensional.measurable
    rw [uniformCircle2DLaw, Measure.map_map hU_meas hcirc_meas]
    let a := U.1 0 0
    let b := U.1 0 1
    let c := U.1 1 0
    let d := U.1 1 1
    have horth := U.2.1
    have h00 : a ^ 2 + c ^ 2 = 1 := by
      have h := congrFun (congrFun horth 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, a, c, sq] using h
    have h11 : b ^ 2 + d ^ 2 = 1 := by
      have h := congrFun (congrFun horth 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, b, d, sq] using h
    have h01 : a * b + c * d = 0 := by
      have h := congrFun (congrFun horth 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
    obtain ⟨θ₀, hcos0, hsin0⟩ := exists_cos_sin_of_sq_add_sq_eq_one h00
    have hdet_sq : (a * d - b * c) ^ 2 = 1 := by
      have hlag : (a * d - b * c) ^ 2 + (a * b + c * d) ^ 2 =
          (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by ring
      rw [h00, h11, h01] at hlag
      linarith
    have hdet_cases : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
      have hfac : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hmap_periodic_eq (g : ℝ → ℝ) (hg_meas : Measurable g)
        (hg_shift : ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), MeasurableSet S →
          ∫ θ in (0)..(2 * Real.pi), S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D (g θ)) =
            ∫ θ in (0)..(2 * Real.pi), S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D θ)) :
        circleAngleMeasure.map (fun θ ↦ circleParam2D (g θ)) =
          circleAngleMeasure.map circleParam2D := by
      refine Measure.ext fun S hS ↦ ?_
      change (circleAngleMeasure.map (circleParam2D ∘ g)) S =
        (circleAngleMeasure.map circleParam2D) S
      rw [Measure.map_apply (hcirc_meas.comp hg_meas) hS, Measure.map_apply hcirc_meas hS]
      simp only [circleAngleMeasure, smul_apply, smul_eq_mul]
      congr 1
      have h1 : (volume.restrict (Set.Ioc 0 (2 * Real.pi)))
          ((circleParam2D ∘ g) ⁻¹' S) =
          ENNReal.ofReal (∫ θ in (0)..(2 * Real.pi),
            S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D (g θ))) := by
        have hind : (fun θ : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D (g θ))) =
            ((circleParam2D ∘ g) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
          ext θ; rfl
        rw [hind, intervalIntegral.integral_of_le h2pi_pos.le,
          integral_indicator ((hcirc_meas.comp hg_meas) hS)]
        simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real_def,
          Measure.restrict_apply_univ]
        exact (ENNReal.ofReal_toReal
          (measure_ne_top (volume.restrict (Set.Ioc 0 (2 * Real.pi))) _)).symm
      have h2 : (volume.restrict (Set.Ioc 0 (2 * Real.pi))) (circleParam2D ⁻¹' S) =
          ENNReal.ofReal (∫ θ in (0)..(2 * Real.pi),
            S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D θ)) := by
        have hind : (fun θ : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D θ)) =
            (circleParam2D ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
          ext θ; rfl
        rw [hind, intervalIntegral.integral_of_le h2pi_pos.le,
          integral_indicator (hcirc_meas hS)]
        simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real_def,
          Measure.restrict_apply_univ]
        exact (ENNReal.ofReal_toReal
          (measure_ne_top (volume.restrict (Set.Ioc 0 (2 * Real.pi))) _)).symm
      rw [h1, h2, hg_shift S hS]
    rcases hdet_cases with hdet1 | hdetm1
    · have hsum_sq : (d - a) ^ 2 + (b + c) ^ 2 = 0 := by
        have hid : (d - a) ^ 2 + (b + c) ^ 2 =
            (a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2) - 2 * (a * d - b * c) := by ring
        rw [h00, h11, hdet1] at hid
        linarith
      have hda : d = a := by nlinarith [sq_nonneg (d - a), sq_nonneg (b + c)]
      have hbc : b = -c := by nlinarith [sq_nonneg (d - a), sq_nonneg (b + c)]
      have hcomp : (⇑(Matrix.toEuclideanLin U.1) ∘ circleParam2D) =
          fun θ ↦ circleParam2D (θ + θ₀) := by
        ext θ i
        fin_cases i <;>
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, circleParam2D, a, b, c, d, hda, hbc, hcos0, hsin0,
            Real.cos_add, Real.sin_add] <;> ring
      rw [hcomp]
      refine hmap_periodic_eq (fun θ ↦ θ + θ₀) (measurable_id.add_const θ₀) fun S _ ↦ ?_
      let h : ℝ → ℝ := fun θ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D θ)
      have hper : Function.Periodic h (2 * Real.pi) := by
        intro θ
        have hcp : circleParam2D (θ + 2 * Real.pi) = circleParam2D θ := by
          ext i; fin_cases i <;> simp [circleParam2D]
        simp [h, hcp]
      rw [intervalIntegral.integral_comp_add_right h θ₀, zero_add]
      simpa [add_comm] using hper.intervalIntegral_add_eq θ₀ 0
    · have hsum_sq : (d + a) ^ 2 + (b - c) ^ 2 = 0 := by
        have hid : (d + a) ^ 2 + (b - c) ^ 2 =
            (a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2) + 2 * (a * d - b * c) := by ring
        rw [h00, h11, hdetm1] at hid
        linarith
      have hda : d = -a := by nlinarith [sq_nonneg (d + a), sq_nonneg (b - c)]
      have hbc : b = c := by nlinarith [sq_nonneg (d + a), sq_nonneg (b - c)]
      have hcomp : (⇑(Matrix.toEuclideanLin U.1) ∘ circleParam2D) =
          fun θ ↦ circleParam2D (θ₀ - θ) := by
        ext θ i
        fin_cases i <;>
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, circleParam2D, a, b, c, d, hda, hbc, hcos0, hsin0,
            Real.cos_sub, Real.sin_sub]
        ring
      rw [hcomp]
      refine hmap_periodic_eq (fun θ ↦ θ₀ - θ) (measurable_const.sub measurable_id) fun S _ ↦ ?_
      let h : ℝ → ℝ := fun θ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (circleParam2D θ)
      have hper : Function.Periodic h (2 * Real.pi) := by
        intro θ
        have hcp : circleParam2D (θ + 2 * Real.pi) = circleParam2D θ := by
          ext i; fin_cases i <;> simp [circleParam2D]
        simp [h, hcp]
      rw [intervalIntegral.integral_comp_sub_left h θ₀, sub_zero]
      have h1 := hper.intervalIntegral_add_eq (θ₀ - 2 * Real.pi) 0
      have hsub_eq : θ₀ - 2 * Real.pi + 2 * Real.pi = θ₀ := by ring
      have h0_eq : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
      rw [hsub_eq, h0_eq] at h1
      exact h1
  · intro ε hε
    have hpre : circleParam2D ⁻¹' {r : EuclideanSpace ℝ (Fin 2) | 1 - ε ≤ ‖r‖} = Set.univ := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, circleParam2D_norm]
      linarith
    have huniv : uniformCircle2DLaw.real {r : EuclideanSpace ℝ (Fin 2) | 1 - ε ≤ ‖r‖} = 1 := by
      rw [Measure.real, uniformCircle2DLaw,
        Measure.map_apply hcirc_meas (isClosed_le continuous_const continuous_norm).measurableSet,
        hpre, measure_univ, ENNReal.toReal_one]
    linarith

/-- Non-vacuity witness showing that the separation hypothesis and admissible ball law of
`main_theorem` are jointly satisfied on a non-degenerate two-cluster Euclidean configuration. -/
theorem exists_intended_domain_main_theorem_witness :
    ∃ (k m : ℕ) (D : Measure (EuclideanSpace ℝ (Fin m)))
      (γ : Fin k → EuclideanSpace ℝ (Fin m)),
      1 ≤ m ∧ 2 ≤ k ∧ IsStochasticBallLaw D ∧
      2 + ((k : ℝ) ^ 2 / (m : ℝ)) * centerCond γ < minCenterDist γ := by
  let γ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun a ↦
    if a = 0 then 0 else WithLp.toLp 2 ![7, 0]
  have hdist01 : ‖γ 0 - γ 1‖ = 7 := by
    have hsq : ‖γ 0 - γ 1‖ ^ 2 = 49 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [γ, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (γ 0 - γ 1)]
  have hmin : minCenterDist γ = 7 := by
    rw [minCenterDist_def]; dsimp only
    let S := Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2
    have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
    split_ifs with h
    · refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ ‖γ p.1 - γ p.2‖)
          (by simp [S] : (0, 1) ∈ S)).trans_eq hdist01
      · rw [Finset.le_inf'_iff]; intro p hp
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp_all [S, norm_sub_rev]
    · exact (h hS).elim
  have hmax : maxCenterDist γ = 7 := by
    rw [maxCenterDist_def]; dsimp only
    let S := Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2
    have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
    split_ifs with h
    · refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro p hp
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp_all [S, norm_sub_rev]
      · exact hdist01.ge.trans (Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖γ p.1 - γ p.2‖)
          (by simp [S] : (0, 1) ∈ S))
    · exact (h hS).elim
  refine ⟨2, 2, uniformCircle2DLaw, γ, by omega, le_rfl, isStochasticBallLaw_uniformCircle2DLaw, ?_⟩
  rw [centerCond_def, hmin, hmax]
  norm_num

end Witness

end Papers.arxiv_1505_04778
