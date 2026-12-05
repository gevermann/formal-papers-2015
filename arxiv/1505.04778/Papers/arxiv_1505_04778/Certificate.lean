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
public import PaperLib.Analysis.Matrix.RayleighBound
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Deterministic Dual Certificate for the $k$-Means SDP Relaxation

Formalization of Section 3 of Takayuki Iguchi, Dustin G. Mixon,
Jesse Peterson, and Soledad Villar, *On the tightness of an SDP relaxation of $k$-means*
(`arXiv:1505.04778v1`), under standard Lean axioms.

## Main results

- `dualSlackMatrix_optimalAlpha_eq`: block decomposition `Q = z(I - E) + M - B` from
  Eqs. (10)–(11).
- `eigen_blockRankTwoMatrix`: spectral characterization of `E` (Lemma 5).
- `certificateVec_nonneg`, `certificateRho_symm`, `certificateOffDiag_isSymm`,
  `certificateOffDiag_nonneg`, `certificateOffDiag_mulVec_ones`,
  `certificateQ_mulVec_clusterIndicator`, `certificateQ_posSemidef_of_opNorm_le`: feasibility and
  annihilation properties of `(z, u_{(a,b)}, \rho_{(a,b)}, B)` from Eqs. (12)–(15).
- `dual_certificate_theorem`: deterministic dual certificate theorem
  (Theorem 6).
- `projClusterOrth_mul_blockSlackMatrix_mul_projClusterOrth_opNorm`,
  `projClusterOrth_mul_certificateOffDiag_mul_projClusterOrth_opNorm_le`,
  `dual_certificate_corollary`: operator-norm bound and Euclidean-point corollary
  (Corollary 7).

## Source correspondence

- `clustering_2015_05_16.tex`:
  - Eqs. (10)–(11) (`\eqref{eq.definition of E}`, `\eqref{eq.definition of M}`):
    `dualSlackMatrix_optimalAlpha_eq`.
  - Lemma 5: `eigen_blockRankTwoMatrix`.
  - Eqs. (12)–(14) (`\eqref{eq.requirement for B}`, `\eqref{eq.bound on z}`,
    `\eqref{eq.how to construct B}`): `certificateVec_nonneg`, `certificateRho_symm`,
    `certificateOffDiag_isSymm`, `certificateOffDiag_nonneg`, `certificateOffDiag_mulVec_ones`,
    `certificateQ_mulVec_clusterIndicator`, `certificateQ_posSemidef_of_opNorm_le`.
  - Theorem 6 (`\label{thm.dual certificate}`, Eq. (15)): `dual_certificate_theorem`.
  - Corollary 7:
    `projClusterOrth_mul_blockSlackMatrix_mul_projClusterOrth_opNorm`,
    `projClusterOrth_mul_certificateOffDiag_mul_projClusterOrth_opNorm_le`,
    `dual_certificate_corollary`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1505_04778

/-! ### 1. Block Decomposition `Q = z(I - E) + M - B` -/

section BlockDecomposition

/-- Block decomposition `Q(z, \alpha(z), B) = z(I - E) + M - B` from Eqs. (10)–(11). -/
theorem dualSlackMatrix_optimalAlpha_eq {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ)
    (z : ℝ) (B : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) :
    dualSlackMatrix D z (optimalAlpha D z) B =
      z • ((1 : Matrix _ _ ℝ) - blockRankTwoMatrix n) + blockSlackMatrix D - B := by
  ext p q
  simp only [dualSlackMatrix_apply, optimalAlpha_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, blockRankTwoMatrix_apply, blockSlackMatrix_apply,
    smul_eq_mul]
  split_ifs <;> ring

end BlockDecomposition

/-! ### 2. Spectral Properties of `E` and Cluster Orthogonal Projections -/

section EigenOfE

theorem card_sigma_pos {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a) :
    0 < Fintype.card (Σ t : Fin k, Fin (n t)) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_pos (fun a _ ↦ Nat.succ_le_iff.mp (hn a)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

private theorem blockRankTwoMatrix_isSymm {k : ℕ} (n : Fin k → ℕ) :
    (blockRankTwoMatrix n).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, blockRankTwoMatrix_apply]
  ring

private theorem blockRankTwoMatrix_mulVec_eq {k : ℕ} (n : Fin k → ℕ)
    (w : (Σ t : Fin k, Fin (n t)) → ℝ) (p : Σ t : Fin k, Fin (n t)) :
    (blockRankTwoMatrix n *ᵥ w) p =
      ((1 / 2 : ℝ) * ∑ q, w q) * ((n p.1 : ℝ))⁻¹ +
        ((1 / 2 : ℝ) * ∑ q, ((n q.1 : ℝ))⁻¹ * w q) := by
  simp only [Matrix.mulVec, dotProduct, blockRankTwoMatrix_apply]
  trans ∑ q : Σ t : Fin k, Fin (n t),
      ((1 / 2 : ℝ) * w q * ((n p.1 : ℝ))⁻¹ + (1 / 2 : ℝ) * (((n q.1 : ℝ))⁻¹ * w q))
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem blockRankTwoMatrix_rank_le_two {k : ℕ} (n : Fin k → ℕ) :
    (blockRankTwoMatrix n).rank ≤ 2 := by
  let u₁ : (Σ t : Fin k, Fin (n t)) → ℝ := fun p ↦ ((n p.1 : ℝ))⁻¹
  let u₂ : (Σ t : Fin k, Fin (n t)) → ℝ := onesVec _
  have hspan : LinearMap.range (blockRankTwoMatrix n).mulVecLin ≤
      Submodule.span ℝ ({u₁, u₂} : Set ((Σ t : Fin k, Fin (n t)) → ℝ)) := by
    rintro _ ⟨w, rfl⟩
    have hw : (blockRankTwoMatrix n).mulVecLin w =
        ((1 / 2 : ℝ) * ∑ q, w q) • u₁ + ((1 / 2 : ℝ) * ∑ q, ((n q.1 : ℝ))⁻¹ * w q) • u₂ := by
      ext p
      simp only [Matrix.mulVecLin_apply, blockRankTwoMatrix_mulVec_eq, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, u₁, u₂, onesVec_apply, mul_one]
    rw [hw]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · simp
    · simp
  calc
    (blockRankTwoMatrix n).rank =
        Module.finrank ℝ (LinearMap.range (blockRankTwoMatrix n).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ ({u₁, u₂} : Set _)) := Submodule.finrank_mono hspan
    _ ≤ ({u₁, u₂} : Finset _).card := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        finrank_span_le_card (R := ℝ) ({u₁, u₂} : Set _)
    _ ≤ 2 := Finset.card_insert_le _ _

private theorem one_le_blockRankTwoMatrix_rank {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a) :
    1 ≤ (blockRankTwoMatrix n).rank := by
  by_contra hlt
  have hzero : (blockRankTwoMatrix n).rank = 0 := by omega
  have hmat : blockRankTwoMatrix n = 0 := by
    ext p q
    have hcol : (blockRankTwoMatrix n).mulVecLin (Pi.single q 1) = 0 := by
      have hsub : LinearMap.range (blockRankTwoMatrix n).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hzero
      have hmem : (blockRankTwoMatrix n).mulVecLin (Pi.single q 1) ∈
          LinearMap.range (blockRankTwoMatrix n).mulVecLin := ⟨Pi.single q 1, rfl⟩
      rw [hsub, Submodule.mem_bot] at hmem
      exact hmem
    have hp := congr_fun hcol p
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hp
  let a₀ : Fin k := ⟨0, hk⟩
  let p₀ : Σ t : Fin k, Fin (n t) := ⟨a₀, ⟨0, hn a₀⟩⟩
  have hp₀ := congr_fun (congr_fun hmat p₀) p₀
  have hna : (n a₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn a₀; omega)
  simp only [blockRankTwoMatrix_apply, Matrix.zero_apply, p₀] at hp₀
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (((n a₀ : ℝ))⁻¹ + ((n a₀ : ℝ))⁻¹) := by
    have : (0 : ℝ) < ((n a₀ : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hn a₀))
    linarith
  linarith

private theorem blockRankTwoMatrix_trace {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a) :
    (blockRankTwoMatrix n).trace = (k : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, blockRankTwoMatrix_apply, Fintype.sum_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  trans ∑ _a : Fin k, (1 : ℝ)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hna : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn a; omega)
    field_simp [hna]
    ring
  · simp

private theorem onesVec_dotProduct_blockRankTwoMatrix_mulVec {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a) :
    onesVec (Σ t : Fin k, Fin (n t)) ⬝ᵥ
        (blockRankTwoMatrix n *ᵥ onesVec (Σ t : Fin k, Fin (n t))) =
      (k : ℝ) * (Fintype.card (Σ t : Fin k, Fin (n t)) : ℝ) := by
  simp only [dotProduct, Matrix.mulVec, onesVec_apply, one_mul, mul_one, blockRankTwoMatrix_apply]
  have hsum_inv : ∑ p : Σ t : Fin k, Fin (n t), ((n p.1 : ℝ))⁻¹ = (k : ℝ) := by
    rw [Fintype.sum_sigma]
    have hterm : ∀ a : Fin k, ∑ _i : Fin (n a), ((n a : ℝ))⁻¹ = 1 := by
      intro a
      have hna : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn a; omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hna
    simp [hterm]
  calc
    ∑ p : Σ t : Fin k, Fin (n t), ∑ q : Σ t : Fin k, Fin (n t),
        (1 / 2 : ℝ) * (((n p.1 : ℝ))⁻¹ + ((n q.1 : ℝ))⁻¹) =
      (1 / 2 : ℝ) * (∑ p : Σ t : Fin k, Fin (n t), ∑ _q : Σ t : Fin k, Fin (n t),
        ((n p.1 : ℝ))⁻¹ +
      ∑ _p : Σ t : Fin k, Fin (n t), ∑ q : Σ t : Fin k, Fin (n t), ((n q.1 : ℝ))⁻¹) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 / 2 : ℝ) * ((Fintype.card (Σ t : Fin k, Fin (n t)) : ℝ) * (k : ℝ) +
        (Fintype.card (Σ t : Fin k, Fin (n t)) : ℝ) * (k : ℝ)) := by
        congr 1
        congr 1
        · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, hsum_inv]
        · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_inv]
    _ = (k : ℝ) * (Fintype.card (Σ t : Fin k, Fin (n t)) : ℝ) := by ring

private theorem eigen_blockRankTwoMatrix_le_top {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a) (hE : (blockRankTwoMatrix n).IsHermitian) :
    (k : ℝ) ≤ hE.eigenvalues₀ ⟨0, card_sigma_pos hk hn⟩ := by
  have hne : Nonempty (Σ t : Fin k, Fin (n t)) := ⟨⟨⟨0, hk⟩, ⟨0, hn ⟨0, hk⟩⟩⟩⟩
  let x₀ : EuclideanSpace ℝ (Σ t : Fin k, Fin (n t)) := WithLp.toLp 2 (onesVec _)
  have hx₀_norm : ‖x₀‖ ^ 2 = (Fintype.card (Σ t : Fin k, Fin (n t)) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀, onesVec_apply]
  have hx₀_pos : (0 : ℝ) < ‖x₀‖ ^ 2 := by
    rw [hx₀_norm]
    exact Nat.cast_pos.mpr (card_sigma_pos hk hn)
  have hray := hE.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x₀
  have hinner : ⟪x₀, (blockRankTwoMatrix n).toEuclideanLin x₀⟫_ℝ = (k : ℝ) * ‖x₀‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hof : ((blockRankTwoMatrix n).toEuclideanLin x₀).ofLp =
        blockRankTwoMatrix n *ᵥ onesVec _ := rfl
    have hx₀_eq : x₀.ofLp = onesVec _ := rfl
    rw [hof, hx₀_eq, onesVec_dotProduct_blockRankTwoMatrix_mulVec hn, hx₀_norm]
  rw [hinner] at hray
  exact le_of_mul_le_mul_right hray hx₀_pos

/-- Spectral characterization of the rank-at-most-2 matrix `E`
(Lemma 5):
`\mathrm{rank}(E) \in \{1, 2\}`, its largest eigenvalue satisfies `\lambda \ge k` and has maximal
magnitude among all eigenvalues, when `\mathrm{rank}(E) = 2` it has a negative eigenvalue, and every
eigenvector with nonzero eigenvalue lies in `\mathrm{span}\{1_a\}_{a=1}^k`. -/
theorem eigen_blockRankTwoMatrix {k : ℕ} (hk : 1 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (hE : (blockRankTwoMatrix n).IsHermitian) :
    (blockRankTwoMatrix n).rank ∈ ({1, 2} : Set ℕ) ∧
      (k : ℝ) ≤ hE.eigenvalues₀ ⟨0, card_sigma_pos hk hn⟩ ∧
      (∀ i, |hE.eigenvalues₀ i| ≤ hE.eigenvalues₀ ⟨0, card_sigma_pos hk hn⟩) ∧
      ((blockRankTwoMatrix n).rank = 2 → ∃ i, hE.eigenvalues₀ i < 0) ∧
      ∀ (μ : ℝ) (w : (Σ t : Fin k, Fin (n t)) → ℝ),
        μ ≠ 0 → blockRankTwoMatrix n *ᵥ w = μ • w →
          w ∈ Submodule.span ℝ (Set.range (clusterIndicator n)) := by
  have htrace : ∑ i, hE.eigenvalues₀ i = (k : ℝ) := by
    have htr := hE.trace_eq_sum_eigenvalues
    rw [blockRankTwoMatrix_trace hn] at htr
    simp only [Matrix.IsHermitian.eigenvalues, RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm] at htr
    exact htr.symm
  have : NeZero (Fintype.card (Σ t : Fin k, Fin (n t))) :=
    ⟨Nat.ne_of_gt (card_sigma_pos hk hn)⟩
  let i₀ : Fin (Fintype.card (Σ t : Fin k, Fin (n t))) := ⟨0, card_sigma_pos hk hn⟩
  have hi₀_ge : (k : ℝ) ≤ hE.eigenvalues₀ i₀ := eigen_blockRankTwoMatrix_le_top hk hn hE
  have h1 := one_le_blockRankTwoMatrix_rank hk hn
  have h2 := blockRankTwoMatrix_rank_le_two n
  refine ⟨?_, hi₀_ge, ?_, ?_, ?_⟩
  · have hr : (blockRankTwoMatrix n).rank = 1 ∨ (blockRankTwoMatrix n).rank = 2 := by omega
    rcases hr with h | h <;> simp [h]
  · intro i
    have hle : hE.eigenvalues₀ i ≤ hE.eigenvalues₀ i₀ := hE.eigenvalues₀_antitone (Fin.zero_le i)
    by_cases hi : 0 ≤ hE.eigenvalues₀ i
    · rwa [abs_of_nonneg hi]
    · rw [abs_of_neg (not_le.mp hi)]
      by_contra! hgt
      have hcard_nz :
          Fintype.card {j : Fin (Fintype.card (Σ t : Fin k, Fin (n t))) //
            hE.eigenvalues₀ j ≠ 0} ≤ 2 := by
        rw [← Matrix.IsHermitian.rank_eq_card_non_zero_eigenvalues₀ hE]; exact h2
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hine : i ≠ i₀ := fun h ↦ by subst h; linarith
      have hj_zero : ∀ j, j ≠ i₀ → j ≠ i → hE.eigenvalues₀ j = 0 := by
        intro j hj0 hji; by_contra hjz
        let s3 : Finset {m // hE.eigenvalues₀ m ≠ 0} :=
          insert ⟨i₀, by linarith⟩ (insert ⟨i, ne_of_lt (not_le.mp hi)⟩ {⟨j, hjz⟩})
        have hsub : s3 ⊆ Finset.univ := Finset.subset_univ _
        have hm1 : (⟨i, ne_of_lt (not_le.mp hi)⟩ : {m // hE.eigenvalues₀ m ≠ 0}) ∉
            ({⟨j, hjz⟩} : Finset _) := by
          simp [Subtype.ext_iff, hji.symm]
        have hm2 : (⟨i₀, by linarith⟩ : {m // hE.eigenvalues₀ m ≠ 0}) ∉
            insert ⟨i, ne_of_lt (not_le.mp hi)⟩ ({⟨j, hjz⟩} : Finset _) := by
          simp [Subtype.ext_iff, hine.symm, hj0.symm]
        have hcard3 : 3 ≤ Fintype.card {m // hE.eigenvalues₀ m ≠ 0} := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem hm2, Finset.card_insert_of_notMem hm1,
            Finset.card_singleton, Finset.card_univ] at this
        omega
      have hsum2 : hE.eigenvalues₀ i₀ + hE.eigenvalues₀ i = ∑ j, hE.eigenvalues₀ j := by
        rw [← Finset.sum_pair hine.symm]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hj_zero j hj.1 hj.2
      linarith
  · intro hrank2
    by_contra! hnonneg
    have hcard_nz :
        Fintype.card {i : Fin (Fintype.card (Σ t : Fin k, Fin (n t))) //
          hE.eigenvalues₀ i ≠ 0} = 2 := by
      rw [← Matrix.IsHermitian.rank_eq_card_non_zero_eigenvalues₀ hE]
      exact hrank2
    have hi₀_ne : hE.eigenvalues₀ i₀ ≠ 0 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith
    have hex_i₁ : ∃ i₁ : Fin (Fintype.card (Σ t : Fin k, Fin (n t))),
        i₁ ≠ i₀ ∧ hE.eigenvalues₀ i₁ ≠ 0 := by
      by_contra! hall
      have hsub : ∀ x : {i : Fin (Fintype.card (Σ t : Fin k, Fin (n t))) //
          hE.eigenvalues₀ i ≠ 0}, x ∈ ({⟨i₀, hi₀_ne⟩} : Finset _) := fun x ↦ by
        rw [Finset.mem_singleton, Subtype.ext_iff]; by_contra hne; exact x.2 (hall x.1 hne)
      have := Finset.card_le_card (s := Finset.univ) fun x _ ↦ hsub x
      rw [Finset.card_singleton, Finset.card_univ] at this; omega
    obtain ⟨i₁, hi₁_ne, hi₁_nz⟩ := hex_i₁
    have hi₁_pos : 0 < hE.eigenvalues₀ i₁ := lt_of_le_of_ne (hnonneg i₁) (Ne.symm hi₁_nz)
    have hsum_ge : hE.eigenvalues₀ i₀ + hE.eigenvalues₀ i₁ ≤ ∑ i, hE.eigenvalues₀ i := by
      rw [← Finset.sum_pair hi₁_ne.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hnonneg i
    linarith
  · intro μ w hμ hw
    let c₁ : ℝ := (1 / 2 : ℝ) * ∑ q, w q
    let c₂ : ℝ := (1 / 2 : ℝ) * ∑ q, ((n q.1 : ℝ))⁻¹ * w q
    have hEw : blockRankTwoMatrix n *ᵥ w =
        ∑ a : Fin k, (c₁ * ((n a : ℝ))⁻¹ + c₂) • clusterIndicator n a := by
      ext p
      rw [blockRankTwoMatrix_mulVec_eq, Finset.sum_apply]
      simp only [Pi.smul_apply, clusterIndicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ p.1]
      simp [c₁, c₂]
    have hmem : blockRankTwoMatrix n *ᵥ w ∈
        Submodule.span ℝ (Set.range (clusterIndicator n)) := by
      rw [hEw]
      refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨a, rfl⟩
    have hw_eq : w = μ⁻¹ • (blockRankTwoMatrix n *ᵥ w) := by
      rw [hw, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ hmem

private theorem projClusterOrth_mulVec_cluster_const {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a) (f : Fin k → ℝ) :
    projClusterOrth n *ᵥ (fun p : Σ t : Fin k, Fin (n t) ↦ f p.1) = 0 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, projClusterOrth_apply, Pi.zero_apply]
  have h1 : ∑ q : Σ t : Fin k, Fin (n t), (if p = q then (1 : ℝ) else 0) * f q.1 = f p.1 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Ne.symm hqp]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  have h2 : ∑ q : Σ t : Fin k, Fin (n t),
      (if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0) * f q.1 = f p.1 := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single p.1]
    · have hna : (n p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn p.1; omega)
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hna]
    · intro a _ hap
      simp [Ne.symm hap]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p.1))
  calc
    ∑ q : Σ t : Fin k, Fin (n t),
        ((if p = q then (1 : ℝ) else 0) - (if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0)) * f q.1 =
      (∑ q : Σ t : Fin k, Fin (n t), (if p = q then (1 : ℝ) else 0) * f q.1) -
        (∑ q : Σ t : Fin k, Fin (n t),
          (if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0) * f q.1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
    _ = f p.1 - f p.1 := by rw [h1, h2]
    _ = 0 := sub_self _

private theorem projClusterOrth_isSymm {k : ℕ} (n : Fin k → ℕ) :
    (projClusterOrth n).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, projClusterOrth_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [hpq, hqp, ↓reduceIte, zero_sub, neg_inj]
    by_cases h1 : p.1 = q.1
    · rw [h1]
    · have h2 : q.1 ≠ p.1 := Ne.symm h1
      simp [h1, h2]

private theorem projClusterOrth_mul_self {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a) :
    projClusterOrth n * projClusterOrth n = projClusterOrth n := by
  ext p q
  simp only [Matrix.mul_apply, projClusterOrth_apply]
  have h1 : ∑ r : Σ t : Fin k, Fin (n t),
      (if p = r then (1 : ℝ) else 0) * (if r = q then 1 else 0) =
      if p = q then 1 else 0 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hrp
      simp [Ne.symm hrp]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  have h2 : ∑ r : Σ t : Fin k, Fin (n t),
      (if p = r then (1 : ℝ) else 0) * (if r.1 = q.1 then ((n r.1 : ℝ))⁻¹ else 0) =
      if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hrp
      simp [Ne.symm hrp]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  have h3 : ∑ r : Σ t : Fin k, Fin (n t),
      (if p.1 = r.1 then ((n p.1 : ℝ))⁻¹ else 0) * (if r = q then 1 else 0) =
      if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0 := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hrq
      simp [hrq]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))
  have h4 : ∑ r : Σ t : Fin k, Fin (n t),
      (if p.1 = r.1 then ((n p.1 : ℝ))⁻¹ else 0) *
        (if r.1 = q.1 then ((n r.1 : ℝ))⁻¹ else 0) =
      if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0 := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single p.1]
    · by_cases hpq : p.1 = q.1
      · have hna : (n p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn p.1; omega)
        simp only [hpq, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hna]
      · simp [hpq]
    · intro a _ hap
      simp [Ne.symm hap]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p.1))
  calc
    ∑ r : Σ t : Fin k, Fin (n t),
        ((if p = r then (1 : ℝ) else 0) - (if p.1 = r.1 then ((n p.1 : ℝ))⁻¹ else 0)) *
        ((if r = q then 1 else 0) - (if r.1 = q.1 then ((n r.1 : ℝ))⁻¹ else 0)) =
      (∑ r : Σ t : Fin k, Fin (n t),
        (if p = r then (1 : ℝ) else 0) * (if r = q then 1 else 0)) -
      (∑ r : Σ t : Fin k, Fin (n t),
        (if p = r then (1 : ℝ) else 0) * (if r.1 = q.1 then ((n r.1 : ℝ))⁻¹ else 0)) -
      (∑ r : Σ t : Fin k, Fin (n t),
        (if p.1 = r.1 then ((n p.1 : ℝ))⁻¹ else 0) * (if r = q then 1 else 0)) +
      (∑ r : Σ t : Fin k, Fin (n t),
        (if p.1 = r.1 then ((n p.1 : ℝ))⁻¹ else 0) *
          (if r.1 = q.1 then ((n r.1 : ℝ))⁻¹ else 0)) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = (if p = q then 1 else 0) - (if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0) := by
        rw [h1, h2, h3, h4]
        ring

/-- `P_{\Lambda^\perp} E P_{\Lambda^\perp} = 0`. -/
theorem projClusterOrth_mul_blockRankTwoMatrix_mul_projClusterOrth
    {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a) :
    projClusterOrth n * blockRankTwoMatrix n * projClusterOrth n = 0 := by
  have hleft : projClusterOrth n * blockRankTwoMatrix n = 0 := by
    ext p q
    have hcol := projClusterOrth_mulVec_cluster_const hn
      (fun a : Fin k ↦ (1 / 2 : ℝ) * (((n a : ℝ))⁻¹ + ((n q.1 : ℝ))⁻¹))
    have hp := congr_fun hcol p
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, blockRankTwoMatrix_apply] using hp
  rw [hleft, Matrix.zero_mul]

/-- `P_{\Lambda^\perp} (I - E) P_{\Lambda^\perp} = P_{\Lambda^\perp}`. -/
theorem projClusterOrth_mul_one_sub_blockRankTwoMatrix_mul_projClusterOrth
    {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a) :
    projClusterOrth n * ((1 : Matrix _ _ ℝ) - blockRankTwoMatrix n) * projClusterOrth n =
      projClusterOrth n := by
  calc
    projClusterOrth n * ((1 : Matrix _ _ ℝ) - blockRankTwoMatrix n) * projClusterOrth n =
      projClusterOrth n * 1 * projClusterOrth n -
        projClusterOrth n * blockRankTwoMatrix n * projClusterOrth n := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = projClusterOrth n * projClusterOrth n - 0 := by
        rw [Matrix.mul_one, projClusterOrth_mul_blockRankTwoMatrix_mul_projClusterOrth hn]
    _ = projClusterOrth n := by
        rw [sub_zero, projClusterOrth_mul_self hn]

end EigenOfE

/-! ### 3. Dual Certificate Vector, Scalar Normalizations, and Positive Semidefiniteness -/

section CertificateConstruction

private theorem blockSlackMatrix_isSymm {k : ℕ} {n : Fin k → ℕ}
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm) :
    (blockSlackMatrix D).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, blockSlackMatrix_apply]
  have hpq : D q p = D p q := hD.apply p q
  rw [hpq]
  ring

private theorem blockOf_blockSlackMatrix_diag_mulVec_ones {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (a : Fin k) :
    blockOf (blockSlackMatrix D) a a *ᵥ onesVec (Fin (n a)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, blockOf_apply, blockSlackMatrix_apply, onesVec_apply,
    mul_one, one_mul, Pi.zero_apply]
  have hna : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn a; omega)
  let s1 : ℝ := ∑ j : Fin (n a), D ⟨a, i⟩ ⟨a, j⟩
  let s2 : ℝ := ∑ r : Fin (n a), ∑ j : Fin (n a), D ⟨a, r⟩ ⟨a, j⟩
  change ∑ j : Fin (n a),
      (D ⟨a, i⟩ ⟨a, j⟩ + (1 / 2 : ℝ) * ((((n a : ℝ)) ^ 2)⁻¹ * s2 - 2 * ((n a : ℝ))⁻¹ * s1) +
        (1 / 2 : ℝ) * ((((n a : ℝ)) ^ 2)⁻¹ * s2 -
          2 * ((n a : ℝ))⁻¹ * ∑ x : Fin (n a), D ⟨a, j⟩ ⟨a, x⟩)) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change s1 +
      (1 / 2 : ℝ) * ((((n a : ℝ)) ^ 2)⁻¹ * ((n a : ℝ) * s2) -
        2 * ((n a : ℝ))⁻¹ * ((n a : ℝ) * s1)) +
      (1 / 2 : ℝ) * ((((n a : ℝ)) ^ 2)⁻¹ * ((n a : ℝ) * s2) - 2 * ((n a : ℝ))⁻¹ * s2) = 0
  field_simp [hna]
  ring

/-- Nonnegativity `u_{(a,b)} \ge 0` from Eqs. (13)–(14). -/
theorem certificateVec_nonneg {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ)
    {a b : Fin k} (hab : a ≠ b) (i : Fin (n a)) :
    0 ≤ certificateVec D a b i := by
  let _ := hk
  rw [certificateVec_apply, certificateZ_def]
  dsimp only
  let S := Finset.univ.filter fun p : Σ a : Fin k, Σ _b : Fin k, Fin (n a) ↦ p.1 ≠ p.2.1
  have hmem : (⟨a, b, i⟩ : Σ a : Fin k, Σ _b : Fin k, Fin (n a)) ∈ S := by
    simp [S, hab]
  have hS : S.Nonempty := ⟨⟨a, b, i⟩, hmem⟩
  dsimp only [S] at hS hmem
  simp only [hS, ↓reduceDIte]
  have hinf := Finset.inf'_le
    (fun p : Σ a : Fin k, Σ _b : Fin k, Fin (n a) ↦
      (2 * (n p.1 : ℝ) / ((n p.1 : ℝ) + (n p.2.1 : ℝ))) *
        (blockOf (blockSlackMatrix D) p.1 p.2.1 *ᵥ onesVec (Fin (n p.2.1))) p.2.2) hmem
  dsimp only at hinf
  have hna : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr (hn a)
  have hnb : (0 : ℝ) < (n b : ℝ) := Nat.cast_pos.mpr (hn b)
  have hratio : (0 : ℝ) < ((n a : ℝ) + (n b : ℝ)) / (2 * (n a : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hinf (le_of_lt hratio)
  have hcancel :
      (2 * (n a : ℝ) / ((n a : ℝ) + (n b : ℝ))) *
        (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b))) i *
        (((n a : ℝ) + (n b : ℝ)) / (2 * (n a : ℝ))) =
      (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b))) i := by
    field_simp [ne_of_gt hna, ne_of_gt (add_pos hna hnb)]
  rw [hcancel] at hmul
  linarith

/-- Symmetry `\rho_{(a,b)} = \rho_{(b,a)}` when `D` is symmetric (Eq. (14)). -/
theorem certificateRho_symm {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm)
    (a b : Fin k) :
    certificateRho D a b = certificateRho D b a := by
  have hM : (blockSlackMatrix D).IsSymm := blockSlackMatrix_isSymm hD
  have hformula : ∀ u v : Fin k,
      certificateRho D u v =
        (∑ i : Fin (n u), ∑ j : Fin (n v), blockSlackMatrix D ⟨u, i⟩ ⟨v, j⟩) -
          certificateZ D * (((n u : ℝ) + (n v : ℝ)) / 2) := by
    intro u v
    rw [certificateRho_def]
    simp only [dotProduct, certificateVec_apply, onesVec_apply, mul_one, Matrix.mulVec,
      blockOf_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    have hnu : (n u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn u; omega)
    field_simp [hnu]
  rw [hformula a b, hformula b a, Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact hM.apply ⟨b, j⟩ ⟨a, i⟩
  · ring

/-- Symmetry of the off-diagonal dual certificate matrix `B` when `D` is symmetric. -/
theorem certificateOffDiag_isSymm {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm) :
    (certificateOffDiag D).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, certificateOffDiag_apply]
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceIte]
  · have hqp : q.1 ≠ p.1 := Ne.symm hpq
    simp only [hpq, hqp, ↓reduceIte]
    rw [certificateRho_symm hn hD q.1 p.1]
    ring

/-- Entrywise nonnegativity `B_{pq} \ge 0` of the dual certificate matrix `B`. -/
theorem certificateOffDiag_nonneg {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ)
    (p q : Σ t : Fin k, Fin (n t)) :
    0 ≤ certificateOffDiag D p q := by
  rw [certificateOffDiag_apply]
  split_ifs with hpq
  · exact le_rfl
  · have hu1 : 0 ≤ certificateVec D p.1 q.1 p.2 := certificateVec_nonneg hk hn D hpq p.2
    have hu2 : 0 ≤ certificateVec D q.1 p.1 q.2 :=
      certificateVec_nonneg hk hn D (Ne.symm hpq) q.2
    have hrho : 0 ≤ certificateRho D q.1 p.1 := by
      rw [certificateRho_def]
      simp only [dotProduct, onesVec_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ certificateVec_nonneg hk hn D (Ne.symm hpq) j
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hrho) hu1) hu2

/-- Block row-sum identity `B^{(a,b)} 1 = u_{(a,b)}` for `a \ne b` (Eq. (14)). -/
theorem certificateOffDiag_mulVec_ones {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm)
    {a b : Fin k} (hab : a ≠ b) :
    blockOf (certificateOffDiag D) a b *ᵥ onesVec (Fin (n b)) = certificateVec D a b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, blockOf_apply, certificateOffDiag_apply, hab, ↓reduceIte,
    onesVec_apply, mul_one]
  have hsum :
      ∑ j : Fin (n b), (certificateRho D b a)⁻¹ * certificateVec D a b i *
        certificateVec D b a j =
      (certificateRho D b a)⁻¹ * certificateVec D a b i * certificateRho D b a := by
    rw [certificateRho_def]
    simp only [dotProduct, onesVec_apply, mul_one, ← Finset.mul_sum]
  rw [hsum]
  by_cases hrho : certificateRho D b a = 0
  · rw [hrho, inv_zero, zero_mul, zero_mul]
    have hrho_ab : certificateRho D a b = 0 := by
      rw [certificateRho_symm hn hD a b, hrho]
    rw [certificateRho_def] at hrho_ab
    simp only [dotProduct, onesVec_apply, mul_one] at hrho_ab
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      certificateVec_nonneg hk hn D hab i').mp hrho_ab
    exact (hall i (Finset.mem_univ i)).symm
  · field_simp [hrho]

/-- Annihilation `Q 1_a = 0` of every cluster indicator vector (Eq. (12)). -/
theorem certificateQ_mulVec_clusterIndicator {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a)
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm)
    (a : Fin k) :
    dualSlackMatrix D (certificateZ D) (optimalAlpha D (certificateZ D))
        (certificateOffDiag D) *ᵥ clusterIndicator n a = 0 := by
  rw [dualSlackMatrix_optimalAlpha_eq]
  ext p
  rcases p with ⟨c, i⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, blockRankTwoMatrix_apply, clusterIndicator_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Pi.zero_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    by_cases hca : c = a
    · subst hca
      have hna : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn c; omega)
      have h1 : ∑ j : Fin (n c),
          certificateZ D * ((if (⟨c, i⟩ : Σ t : Fin k, Fin (n t)) = ⟨c, j⟩ then (1 : ℝ) else 0) -
            (1 / 2 : ℝ) * (((n c : ℝ))⁻¹ + ((n c : ℝ))⁻¹)) = 0 := by
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_ite_eq Finset.univ i, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hna]
        ring
      have h2 : ∑ j : Fin (n c), blockSlackMatrix D ⟨c, i⟩ ⟨c, j⟩ = 0 := by
        have hrow := congr_fun (blockOf_blockSlackMatrix_diag_mulVec_ones hn D c) i
        simpa [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply] using hrow
      have h3 : ∑ j : Fin (n c), certificateOffDiag D ⟨c, i⟩ ⟨c, j⟩ = 0 := by
        simp [certificateOffDiag_apply]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, add_zero, sub_self]
    · have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn c; omega)
      have hna : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn a; omega)
      have h1 : ∑ j : Fin (n a),
          certificateZ D * ((if (⟨c, i⟩ : Σ t : Fin k, Fin (n t)) = ⟨a, j⟩ then (1 : ℝ) else 0) -
            (1 / 2 : ℝ) * (((n c : ℝ))⁻¹ + ((n a : ℝ))⁻¹)) =
          -certificateZ D * (((n c : ℝ) + (n a : ℝ)) / (2 * (n c : ℝ))) := by
        have hne : ∀ j : Fin (n a), (⟨c, i⟩ : Σ t : Fin k, Fin (n t)) ≠ ⟨a, j⟩ := by
          intro j h
          exact hca (congr_arg Sigma.fst h)
        simp only [hne, ↓reduceIte, zero_sub, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hnc, hna]
        ring
      have h3 : ∑ j : Fin (n a), certificateOffDiag D ⟨c, i⟩ ⟨a, j⟩ =
          (blockOf (blockSlackMatrix D) c a *ᵥ onesVec (Fin (n a))) i -
            certificateZ D * (((n c : ℝ) + (n a : ℝ)) / (2 * (n c : ℝ))) := by
        have hrow := congr_fun (certificateOffDiag_mulVec_ones hk hn hD hca) i
        simpa [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply, certificateVec_apply]
          using hrow
      have h2 : ∑ j : Fin (n a), blockSlackMatrix D ⟨c, i⟩ ⟨a, j⟩ =
          (blockOf (blockSlackMatrix D) c a *ᵥ onesVec (Fin (n a))) i := by
        simp [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
      ring
  · intro t _ hta
    simp [hta]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- Positive semidefiniteness `Q \succeq 0` under the spectral-norm bound
`\|P_{\Lambda^\perp}(M - B)P_{\Lambda^\perp}\|_{2 \to 2} \le z` (Eq. (15)). -/
theorem certificateQ_posSemidef_of_opNorm_le {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a)
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm)
    (hcert : ‖projClusterOrth n * (blockSlackMatrix D - certificateOffDiag D) *
      projClusterOrth n‖ ≤ certificateZ D) :
    (dualSlackMatrix D (certificateZ D) (optimalAlpha D (certificateZ D))
      (certificateOffDiag D)).PosSemidef := by
  let Q := dualSlackMatrix D (certificateZ D) (optimalAlpha D (certificateZ D))
    (certificateOffDiag D)
  have hQ_eq : Q = certificateZ D • ((1 : Matrix _ _ ℝ) - blockRankTwoMatrix n) +
      (blockSlackMatrix D - certificateOffDiag D) := by
    dsimp only [Q]
    rw [dualSlackMatrix_optimalAlpha_eq, add_sub_assoc]
  have hQ_symm : Q.IsSymm := by
    rw [hQ_eq]
    exact (((Matrix.isSymm_one).sub (blockRankTwoMatrix_isSymm n)).smul _).add
      ((blockSlackMatrix_isSymm hD).sub (certificateOffDiag_isSymm hn hD))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ_symm, fun x ↦ ?_⟩
  rw [star_trivial]
  let xΛ := projClusterSpan n *ᵥ x
  let xOrth := projClusterOrth n *ᵥ x
  have hx_decomp : x = xΛ + xOrth := by
    ext p
    simp [xΛ, xOrth, projClusterOrth_def, Matrix.sub_mulVec]
  have hxΛ_eq : xΛ =
      ∑ a : Fin k, (((n a : ℝ))⁻¹ * ∑ j : Fin (n a), x ⟨a, j⟩) • clusterIndicator n a := by
    ext p
    simp only [xΛ, Matrix.mulVec, dotProduct, projClusterSpan_apply, Finset.sum_apply,
      Pi.smul_apply, clusterIndicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
    · simp [Finset.mul_sum]
    · intro a _ hap
      simp [Ne.symm hap]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p.1))
  have hQxΛ : Q *ᵥ xΛ = 0 := by
    rw [hxΛ_eq, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Matrix.mulVec_smul, certificateQ_mulVec_clusterIndicator hk hn hD a, smul_zero]
  have hxOrth_fix : projClusterOrth n *ᵥ xOrth = xOrth := by
    simp [xOrth, Matrix.mulVec_mulVec, projClusterOrth_mul_self hn]
  have hquad_orth : x ⬝ᵥ (Q *ᵥ x) = xOrth ⬝ᵥ (Q *ᵥ xOrth) := by
    conv_lhs => rw [hx_decomp]
    rw [Matrix.mulVec_add, hQxΛ, zero_add, add_dotProduct]
    have hcross : xΛ ⬝ᵥ (Q *ᵥ xOrth) = 0 := by
      have hsym : xΛ ⬝ᵥ (Q *ᵥ xOrth) = xOrth ⬝ᵥ (Q *ᵥ xΛ) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hQ_symm.apply j i]
        ring
      rw [hsym, hQxΛ, dotProduct_zero]
    rw [hcross, zero_add]
  have hquad_proj : xOrth ⬝ᵥ (Q *ᵥ xOrth) =
      xOrth ⬝ᵥ ((projClusterOrth n * Q * projClusterOrth n) *ᵥ xOrth) := by
    have hstep1 : (projClusterOrth n *ᵥ xOrth) ⬝ᵥ (Q *ᵥ xOrth) =
        xOrth ⬝ᵥ ((projClusterOrth n * Q) *ᵥ xOrth) := by
      calc
        (projClusterOrth n *ᵥ xOrth) ⬝ᵥ (Q *ᵥ xOrth) =
            ∑ i, ∑ r, projClusterOrth n i r * xOrth r * (Q *ᵥ xOrth) i := by
          simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
        _ = ∑ r, ∑ i, xOrth r * (projClusterOrth n r i * (Q *ᵥ xOrth) i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(projClusterOrth_isSymm n).apply r i]; ring
        _ = xOrth ⬝ᵥ ((projClusterOrth n * Q) *ᵥ xOrth) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
            mul_assoc]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
    calc
      xOrth ⬝ᵥ (Q *ᵥ xOrth) = (projClusterOrth n *ᵥ xOrth) ⬝ᵥ (Q *ᵥ xOrth) := by
        rw [hxOrth_fix]
      _ = xOrth ⬝ᵥ ((projClusterOrth n * Q) *ᵥ xOrth) := hstep1
      _ = xOrth ⬝ᵥ ((projClusterOrth n * Q) *ᵥ (projClusterOrth n *ᵥ xOrth)) := by
        rw [hxOrth_fix]
      _ = xOrth ⬝ᵥ ((projClusterOrth n * Q * projClusterOrth n) *ᵥ xOrth) := by
        rw [Matrix.mulVec_mulVec]
  let A := projClusterOrth n * (blockSlackMatrix D - certificateOffDiag D) * projClusterOrth n
  have hPQP : projClusterOrth n * Q * projClusterOrth n =
      certificateZ D • projClusterOrth n + A := by
    rw [hQ_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      projClusterOrth_mul_one_sub_blockRankTwoMatrix_mul_projClusterOrth hn]
  rw [hquad_orth, hquad_proj, hPQP, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, hxOrth_fix, smul_eq_mul]
  let u : EuclideanSpace ℝ (Σ t : Fin k, Fin (n t)) := WithLp.toLp 2 xOrth
  have hu_norm_sq : xOrth ⬝ᵥ xOrth = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, dotProduct, sq]
  have hcs : |xOrth ⬝ᵥ (A *ᵥ xOrth)| ≤ ‖A‖ * ‖u‖ ^ 2 := by
    have hinner : xOrth ⬝ᵥ (A *ᵥ xOrth) = ⟪u, WithLp.toLp 2 (A *ᵥ xOrth)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hinner]
    calc
      |⟪u, WithLp.toLp 2 (A *ᵥ xOrth)⟫_ℝ| ≤ ‖u‖ * ‖WithLp.toLp 2 (A *ᵥ xOrth)‖ :=
        abs_real_inner_le_norm u _
      _ ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec A u) (norm_nonneg u)
      _ = ‖A‖ * ‖u‖ ^ 2 := by ring
  have hneg : -(‖A‖ * ‖u‖ ^ 2) ≤ xOrth ⬝ᵥ (A *ᵥ xOrth) := (abs_le.mp hcs).1
  rw [hu_norm_sq]
  have hdiff : 0 ≤ (certificateZ D - ‖A‖) * ‖u‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hcert) (sq_nonneg _)
  linarith

end CertificateConstruction

/-! ### 4. Theorem 6: Deterministic Dual Certificate Theorem -/

section DualCertificateTheorem

private theorem plantedPartitionMatrix_isPrimalFeasible {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ a, 1 ≤ n a) :
    IsPrimalFeasible k (plantedPartitionMatrix n) := by
  rw [isPrimalFeasible_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext p q
      rw [Matrix.conjTranspose_apply, star_trivial, plantedPartitionMatrix_apply,
        plantedPartitionMatrix_apply]
      by_cases hpq : p.1 = q.1
      · simp [hpq]
      · simp [hpq, Ne.symm hpq]
    · rw [star_trivial]
      simp only [dotProduct, Matrix.mulVec, plantedPartitionMatrix_apply, Fintype.sum_sigma]
      refine Finset.sum_nonneg fun a _ ↦ ?_
      have hinner : ∀ _i : Fin (n a),
          ∑ b : Fin k, ∑ j : Fin (n b), (if a = b then ((n a : ℝ))⁻¹ else 0) * v ⟨b, j⟩ =
          ((n a : ℝ))⁻¹ * ∑ j : Fin (n a), v ⟨a, j⟩ := by
        intro _i
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, Finset.mul_sum]
        · intro b _ hba
          simp [Ne.symm hba]
        · intro ha
          exact False.elim (ha (Finset.mem_univ a))
      have hblock :
          ∑ i : Fin (n a), v ⟨a, i⟩ *
            ∑ b : Fin k, ∑ j : Fin (n b), (if a = b then ((n a : ℝ))⁻¹ else 0) * v ⟨b, j⟩ =
          ((n a : ℝ))⁻¹ * (∑ i : Fin (n a), v ⟨a, i⟩) ^ 2 := by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hinner i], ← Finset.sum_mul, sq]
        ring
      rw [hblock]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  · simp only [Matrix.trace, Matrix.diag, plantedPartitionMatrix_apply, ↓reduceIte,
      Fintype.sum_sigma]
    have hterm : ∀ a : Fin k, ∑ _i : Fin (n a), ((n a : ℝ))⁻¹ = 1 := by
      intro a
      have hna : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn a; omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hna
    simp [hterm]
  · ext p
    simp only [Matrix.mulVec, dotProduct, plantedPartitionMatrix_apply, onesVec_apply, mul_one,
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single p.1]
    · have hna : (n p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn p.1; omega)
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hna
    · intro a _ hap
      simp [Ne.symm hap]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p.1))
  · intro p q
    rw [plantedPartitionMatrix_apply]
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl

private theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {Q Y : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (Q * Y).trace := by
  classical
  let U : Matrix ι ι ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let d : ι → ℝ := hY.isHermitian.eigenvalues
  have hY_spec : Y = U * Matrix.diagonal d * Uᴴ := by
    have hspec := hY.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [U, d, Matrix.star_eq_conjTranspose] using hspec
  rw [hY_spec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hd : 0 ≤ d i := hY.eigenvalues_nonneg i
  have hdiag : 0 ≤ (Uᴴ * (Q * U)) i i := by
    have hq := hQ.re_dotProduct_nonneg (U.col i)
    simp only [RCLike.re_to_real, star_trivial] at hq
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, mul_assoc,
      mul_left_comm, mul_comm, Finset.mul_sum, Finset.sum_mul] using hq
  exact mul_nonneg hdiag hd

private theorem primal_neg_trace_le_dualObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} {k : ℕ} {z : ℝ} {α : ι → ℝ} {β Y : Matrix ι ι ℝ}
    (hdual : IsDualFeasible D z α β) (hprimal : IsPrimalFeasible k Y) :
    -(D * Y).trace ≤ dualObj k z α := by
  rw [isDualFeasible_def] at hdual
  rw [isPrimalFeasible_def] at hprimal
  rcases hdual with ⟨_, hβ_nonneg, hQ_psd⟩
  rcases hprimal with ⟨hY_psd, hY_tr, hY_ones, hY_nonneg⟩
  have hY_symm : Y.IsSymm := hY_psd.isHermitian
  let Q := dualSlackMatrix D z α β
  have hQY_nonneg : 0 ≤ (Q * Y).trace := trace_mul_nonneg_of_posSemidef hQ_psd hY_psd
  have hβY_nonneg : 0 ≤ (β * Y).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hβ_nonneg i j) (hY_nonneg j i)
  have htr_a1 : (Matrix.vecMulVec α (onesVec ι) * Y).trace = ∑ i : ι, α i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply,
      mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hi := congr_fun hY_ones i
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one] at hi
    have hsym : ∑ j : ι, Y j i = ∑ j : ι, Y i j :=
      Finset.sum_congr rfl fun j _ ↦ hY_symm.apply i j
    rw [hsym, hi, mul_one]
  have htr_1a : (Matrix.vecMulVec (onesVec ι) α * Y).trace = ∑ i : ι, α i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply,
      one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hj := congr_fun hY_ones j
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one] at hj
    rw [hj, mul_one]
  have htr_Q : (Q * Y).trace = dualObj k z α - (β * Y).trace + (D * Y).trace := by
    simp only [Q, dualSlackMatrix_def, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      hY_tr, htr_a1, htr_1a, dualObj_def]
    ring
  linarith

/-- Theorem 6: the planted cluster matrix `X` is optimal for the
$k$-means SDP relaxation Eq. (3) whenever the certificate condition Eq. (15) holds. -/
theorem dual_certificate_theorem {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm)
    (hcert : ‖projClusterOrth n * (blockSlackMatrix D - certificateOffDiag D) *
      projClusterOrth n‖ ≤ certificateZ D) :
    IsPrimalOptimal D k (plantedPartitionMatrix n) := by
  have hX_feas := plantedPartitionMatrix_isPrimalFeasible hn
  have hX_unpack := (isPrimalFeasible_def k (plantedPartitionMatrix n)).mp hX_feas
  rcases hX_unpack with ⟨hX_psd, hX_tr, hX_ones, _⟩
  let z := certificateZ D
  let α := optimalAlpha D z
  let β := certificateOffDiag D
  let Q := dualSlackMatrix D z α β
  have hdual : IsDualFeasible D z α β := by
    rw [isDualFeasible_def]
    exact ⟨certificateOffDiag_isSymm hn hD, certificateOffDiag_nonneg hk hn D,
      certificateQ_posSemidef_of_opNorm_le hk hn hD hcert⟩
  have hQX_zero : Q * plantedPartitionMatrix n = 0 := by
    ext p q
    simp only [Matrix.mul_apply, plantedPartitionMatrix_apply, mul_ite, mul_zero,
      Fintype.sum_sigma, Matrix.zero_apply]
    rw [Finset.sum_eq_single q.1]
    · simp only [↓reduceIte]
      have hcol := congr_fun (certificateQ_mulVec_clusterIndicator hk hn hD q.1) p
      simp only [Matrix.mulVec, dotProduct, clusterIndicator_apply, mul_ite, mul_one, mul_zero,
        Fintype.sum_sigma, Pi.zero_apply] at hcol
      rw [Finset.sum_eq_single q.1] at hcol
      · simp only [↓reduceIte] at hcol
        rw [← Finset.sum_mul, hcol, zero_mul]
      · intro a _ haq; simp [haq]
      · intro hq; exact False.elim (hq (Finset.mem_univ q.1))
    · intro a _ haq; simp [haq]
    · intro hq; exact False.elim (hq (Finset.mem_univ q.1))
  have hβX_tr : (β * plantedPartitionMatrix n).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, plantedPartitionMatrix_apply,
      β, certificateOffDiag_apply]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hpq : p.1 = q.1
    · simp [hpq]
    · have hqp : q.1 ≠ p.1 := Ne.symm hpq
      simp [hpq, hqp]
  have hX_symm : (plantedPartitionMatrix n).IsSymm := hX_psd.isHermitian
  have htr_a1 :
      (Matrix.vecMulVec α (onesVec _) * plantedPartitionMatrix n).trace = ∑ p, α p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply,
      mul_one]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]
    have hp := congr_fun hX_ones p
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one] at hp
    have hsym : ∑ q, plantedPartitionMatrix n q p = ∑ q, plantedPartitionMatrix n p q :=
      Finset.sum_congr rfl fun q _ ↦ hX_symm.apply p q
    rw [hsym, hp, mul_one]
  have htr_1a :
      (Matrix.vecMulVec (onesVec _) α * plantedPartitionMatrix n).trace = ∑ p, α p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply,
      one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum]
    have hq := congr_fun hX_ones q
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one] at hq
    rw [hq, mul_one]
  have hcompl : -(D * plantedPartitionMatrix n).trace = dualObj k z α := by
    have h0 : (Q * plantedPartitionMatrix n).trace = 0 := by rw [hQX_zero, Matrix.trace_zero]
    have htr_Q : (Q * plantedPartitionMatrix n).trace =
        dualObj k z α - (β * plantedPartitionMatrix n).trace +
          (D * plantedPartitionMatrix n).trace := by
      simp only [Q, dualSlackMatrix_def, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        hX_tr, htr_a1, htr_1a, dualObj_def]
      ring
    linarith
  rw [isPrimalOptimal_def]
  refine ⟨hX_feas, fun Y hY ↦ ?_⟩
  rw [hcompl]
  exact primal_neg_trace_le_dualObj hdual hY

end DualCertificateTheorem

/-! ### 5. Corollary 7: Operator-Norm Bounds and Euclidean-Point Certificate -/

section DualCertificateCorollary

private theorem projClusterOrth_mulVec_ones {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a) :
    projClusterOrth n *ᵥ onesVec (Σ t : Fin k, Fin (n t)) = 0 := by
  have h1 : onesVec (Σ t : Fin k, Fin (n t)) = fun _ ↦ 1 := by
    ext p; exact onesVec_apply p
  rw [h1]
  exact projClusterOrth_mulVec_cluster_const hn (fun _ ↦ 1)

private theorem projClusterOrth_mul_blockSlackMatrix_mul_projClusterOrth_eq
    {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) :
    projClusterOrth n * blockSlackMatrix D * projClusterOrth n =
      projClusterOrth n * D * projClusterOrth n := by
  let f : (Σ t : Fin k, Fin (n t)) → ℝ := fun p ↦
    (1 / 2 : ℝ) * ((((n p.1 : ℝ)) ^ 2)⁻¹ *
      (onesVec (Fin (n p.1)) ⬝ᵥ (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1)))) -
      2 * ((n p.1 : ℝ))⁻¹ * (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1))) p.2)
  have hM : blockSlackMatrix D =
      D + Matrix.vecMulVec f (onesVec _) + Matrix.vecMulVec (onesVec _) f := by
    ext p q
    simp only [blockSlackMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, onesVec_apply,
      mul_one, one_mul, f]
  have hones_r : Matrix.vecMulVec f (onesVec _) * projClusterOrth n = 0 := by
    ext p q
    have hcol := congr_fun (projClusterOrth_mulVec_ones hn) q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply, mul_one, Matrix.zero_apply]
    rw [← Finset.mul_sum]
    have hsym : ∑ r, projClusterOrth n r q = ∑ r, projClusterOrth n q r :=
      Finset.sum_congr rfl fun r _ ↦ (projClusterOrth_isSymm n).apply q r
    rw [hsym]
    have hsum0 : ∑ r, projClusterOrth n q r = 0 := by
      simpa [Matrix.mulVec, dotProduct, onesVec_apply] using hcol
    rw [hsum0, mul_zero]
  have hones_l : projClusterOrth n * Matrix.vecMulVec (onesVec _) f = 0 := by
    ext p q
    have hrow := congr_fun (projClusterOrth_mulVec_ones hn) p
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply, one_mul, Matrix.zero_apply]
    rw [← Finset.sum_mul]
    have hsum0 : ∑ r, projClusterOrth n p r = 0 := by
      simpa [Matrix.mulVec, dotProduct, onesVec_apply] using hrow
    rw [hsum0, zero_mul]
  rw [hM, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_assoc (projClusterOrth n) (Matrix.vecMulVec f (onesVec _)) (projClusterOrth n),
    hones_r, Matrix.mul_zero, add_zero, hones_l, Matrix.zero_mul, add_zero]

private def pointCoordMatrix {k m : ℕ} {n : Fin k → ℕ}
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Σ t : Fin k, Fin (n t)) ℝ :=
  fun coord p ↦ (x p).ofLp coord

private theorem pointCoordMatrix_apply {k m : ℕ} {n : Fin k → ℕ}
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m))
    (coord : Fin m) (p : Σ t : Fin k, Fin (n t)) :
    pointCoordMatrix x coord p = (x p).ofLp coord := rfl

private theorem centeredPointMatrix_eq_mul_projClusterOrth {k m : ℕ} {n : Fin k → ℕ}
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m)) :
    centeredPointMatrix x = pointCoordMatrix x * projClusterOrth n := by
  ext coord p
  simp only [centeredPointMatrix_apply, Matrix.mul_apply, pointCoordMatrix_apply,
    projClusterOrth_apply, clusterCentroid_def, Finset.card_univ, Fintype.card_fin,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have h1 : ∑ q : Σ t : Fin k, Fin (n t),
      (x q).ofLp coord * (if q = p then (1 : ℝ) else 0) = (x p).ofLp coord := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [hqp]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  have h2 : ∑ q : Σ t : Fin k, Fin (n t),
      (x q).ofLp coord * (if q.1 = p.1 then ((n q.1 : ℝ))⁻¹ else 0) =
      ((n p.1 : ℝ))⁻¹ * ∑ i : Fin (n p.1), (x ⟨p.1, i⟩).ofLp coord := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
    · simp only [↓reduceIte, ← Finset.sum_mul]
      ring
    · intro a _ hap
      simp [hap]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p.1))
  calc
    (x p).ofLp coord - ((n p.1 : ℝ))⁻¹ * ∑ i : Fin (n p.1), (x ⟨p.1, i⟩).ofLp coord =
      (∑ q, (x q).ofLp coord * (if q = p then (1 : ℝ) else 0)) -
        (∑ q, (x q).ofLp coord * (if q.1 = p.1 then ((n q.1 : ℝ))⁻¹ else 0)) := by
        rw [h1, h2]
    _ = ∑ q, (x q).ofLp coord *
        ((if q = p then (1 : ℝ) else 0) - (if q.1 = p.1 then ((n q.1 : ℝ))⁻¹ else 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Exact spectral-norm identity
`\|P_{\Lambda^\perp} M P_{\Lambda^\perp}\|_{2 \to 2} = 2 \|\Psi\|_{2 \to 2}^2` for Euclidean
squared distances (Corollary 7). -/
theorem projClusterOrth_mul_blockSlackMatrix_mul_projClusterOrth_opNorm
    {k m : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m)) :
    ‖projClusterOrth n * blockSlackMatrix (sqDistMatrix x) * projClusterOrth n‖ =
      2 * ‖centeredPointMatrix x‖ ^ 2 := by
  rw [projClusterOrth_mul_blockSlackMatrix_mul_projClusterOrth_eq hn]
  let ν : (Σ t : Fin k, Fin (n t)) → ℝ := fun p ↦ ‖x p‖ ^ 2
  have hD : sqDistMatrix x =
      Matrix.vecMulVec ν (onesVec _) + Matrix.vecMulVec (onesVec _) ν -
        (2 : ℝ) • ((pointCoordMatrix x)ᵀ * pointCoordMatrix x) := by
    ext p q
    simp only [sqDistMatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, onesVec_apply, mul_one, one_mul, Matrix.mul_apply,
      Matrix.transpose_apply, pointCoordMatrix_apply, smul_eq_mul, ν]
    have hinner : ∑ coord : Fin m, (x p).ofLp coord * (x q).ofLp coord = ⟪x p, x q⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hinner, norm_sub_sq_real]
    ring
  have hones_r : Matrix.vecMulVec ν (onesVec _) * projClusterOrth n = 0 := by
    ext p q
    have hcol := congr_fun (projClusterOrth_mulVec_ones hn) q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply, mul_one, Matrix.zero_apply]
    rw [← Finset.mul_sum]
    have hsym : ∑ r, projClusterOrth n r q = ∑ r, projClusterOrth n q r :=
      Finset.sum_congr rfl fun r _ ↦ (projClusterOrth_isSymm n).apply q r
    rw [hsym]
    have hsum0 : ∑ r, projClusterOrth n q r = 0 := by
      simpa [Matrix.mulVec, dotProduct, onesVec_apply] using hcol
    rw [hsum0, mul_zero]
  have hones_l : projClusterOrth n * Matrix.vecMulVec (onesVec _) ν = 0 := by
    ext p q
    have hrow := congr_fun (projClusterOrth_mulVec_ones hn) p
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply, one_mul, Matrix.zero_apply]
    rw [← Finset.sum_mul]
    have hsum0 : ∑ r, projClusterOrth n p r = 0 := by
      simpa [Matrix.mulVec, dotProduct, onesVec_apply] using hrow
    rw [hsum0, zero_mul]
  have hPDP : projClusterOrth n * sqDistMatrix x * projClusterOrth n =
      -(2 : ℝ) • ((centeredPointMatrix x)ᴴ * centeredPointMatrix x) := by
    rw [hD, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_assoc (projClusterOrth n) (Matrix.vecMulVec ν (onesVec _)) (projClusterOrth n),
      hones_r, Matrix.mul_zero, zero_add, hones_l, Matrix.zero_mul, zero_sub,
      Matrix.mul_smul, Matrix.smul_mul, ← neg_smul, centeredPointMatrix_eq_mul_projClusterOrth x]
    congr 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      (projClusterOrth_isSymm n).eq]
    simp only [Matrix.mul_assoc]
  rw [hPDP, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

private theorem embedBlock_apply {k : ℕ} {n : Fin k → ℕ} (a b : Fin k)
    (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) (p q : Σ t : Fin k, Fin (n t)) :
    embedBlock a b C p q = if h : p.1 = a ∧ q.1 = b then C (h.1 ▸ p.2) (h.2 ▸ q.2) else 0 := by
  rw [embedBlock_def]

private theorem certificateOffDiag_eq_sum_embedBlock {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) :
    certificateOffDiag D =
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
        (embedBlock a b (blockOf (certificateOffDiag D) a b) +
          embedBlock b a (blockOf (certificateOffDiag D) b a)) := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.sum_apply, Matrix.add_apply, embedBlock_apply, blockOf_apply]
  rcases lt_trichotomy p.1 q.1 with hpq | hpq | hqp
  · rw [Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single q.1]
      · simp only [ne_of_lt hpq, and_self, false_and, ↓reduceDIte, add_zero]
      · intro b _hb hbq
        simp only [hbq.symm, (ne_of_lt hpq).symm, and_false, ↓reduceDIte, add_zero]
      · intro hq; exfalso; apply hq; simp [hpq]
    · intro a _ hap
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hab : a < b := (Finset.mem_filter.mp hb).2
      have h1 : ¬ (p.1 = a ∧ q.1 = b) := fun h ↦ hap h.1.symm
      have h2 : ¬ (p.1 = b ∧ q.1 = a) := fun h ↦ ne_of_lt (lt_trans (h.2 ▸ hpq) (h.1 ▸ hab)) rfl
      simp only [h1, h2, ↓reduceDIte, add_zero]
    · intro hp; exact False.elim (hp (Finset.mem_univ p.1))
  · rw [certificateOffDiag_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpq))]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have hab : a < b := (Finset.mem_filter.mp hb).2
    have h1 : ¬ (p.1 = a ∧ q.1 = b) := fun h ↦ ne_of_lt hab (h.1.symm.trans (hpq.trans h.2))
    have h2 : ¬ (p.1 = b ∧ q.1 = a) := fun h ↦ ne_of_lt hab (h.2.symm.trans (hpq.symm.trans h.1))
    simp only [h1, h2, ↓reduceDIte, add_zero]
  · rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single p.1]
      · simp only [ne_of_gt hqp, and_self, false_and, ↓reduceDIte, zero_add]
      · intro b _hb hbp
        simp only [ne_of_gt hqp, hbp.symm, false_and, ↓reduceDIte, add_zero]
      · intro hp; exfalso; apply hp; simp [hqp]
    · intro a _ haq
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hab : a < b := (Finset.mem_filter.mp hb).2
      have h1 : ¬ (p.1 = a ∧ q.1 = b) := fun h ↦ ne_of_lt (lt_trans (h.1 ▸ hqp) (h.2 ▸ hab)) rfl
      have h2 : ¬ (p.1 = b ∧ q.1 = a) := fun h ↦ haq h.2.symm
      simp only [h1, h2, ↓reduceDIte, add_zero]
    · intro hq; exact False.elim (hq (Finset.mem_univ q.1))

private theorem embedBlock_mulVec_apply {k : ℕ} {n : Fin k → ℕ} (a b : Fin k)
    (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) (w : (Σ t : Fin k, Fin (n t)) → ℝ)
    (p : Σ t : Fin k, Fin (n t)) :
    (embedBlock a b C *ᵥ w) p =
      if h : p.1 = a then (C *ᵥ fun j : Fin (n b) ↦ w ⟨b, j⟩) (h ▸ p.2) else 0 := by
  simp only [Matrix.mulVec, dotProduct, embedBlock_apply]
  rw [Fintype.sum_sigma]
  by_cases hp : p.1 = a
  · rcases p with ⟨pa, pi⟩
    dsimp only at hp; subst hp
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [and_self, ↓reduceDIte]
    · intro c _ hcb; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [hcb, and_false, ↓reduceDIte, zero_mul]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · simp only [hp, ↓reduceDIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [false_and, ↓reduceDIte, zero_mul]

private theorem projClusterOrth_mulVec_apply {k : ℕ} {n : Fin k → ℕ}
    (w : (Σ t : Fin k, Fin (n t)) → ℝ) (p : Σ t : Fin k, Fin (n t)) :
    (projClusterOrth n *ᵥ w) p = (projOrthOnes (n p.1) *ᵥ fun i ↦ w ⟨p.1, i⟩) p.2 := by
  rcases p with ⟨a, i⟩
  simp only [Matrix.mulVec, dotProduct, projClusterOrth_apply, projOrthOnes_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
  · intro b _ hba; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (⟨a, i⟩ : Σ t : Fin k, Fin (n t)) ≠ ⟨b, j⟩ :=
      fun h ↦ hba (Sigma.mk.inj_iff.mp h).1.symm
    simp [hne, Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private theorem projClusterOrth_mul_embedBlock_mul_projClusterOrth {k : ℕ} {n : Fin k → ℕ}
    (a b : Fin k) (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) :
    projClusterOrth n * embedBlock a b C * projClusterOrth n =
      embedBlock a b (projOrthOnes (n a) * C * projOrthOnes (n b)) := by
  refine Matrix.ext fun p q ↦ ?_
  have hcol : (projClusterOrth n * embedBlock a b C * projClusterOrth n) p q =
      (projClusterOrth n *ᵥ (embedBlock a b C *ᵥ (projClusterOrth n *ᵥ Pi.single q 1))) p := by
    have h1 : projClusterOrth n *ᵥ Pi.single q 1 = fun r ↦ projClusterOrth n r q := by
      ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  rw [hcol, projClusterOrth_mulVec_apply, embedBlock_apply]
  by_cases hp : p.1 = a
  · rcases p with ⟨pa, pi⟩
    dsimp only at hp; subst hp
    have hinner :
        (fun i : Fin (n pa) ↦ (embedBlock pa b C *ᵥ (projClusterOrth n *ᵥ Pi.single q 1)) ⟨pa, i⟩) =
        if hq : q.1 = b then C *ᵥ (projOrthOnes (n b) *ᵥ Pi.single (hq ▸ q.2) 1) else 0 := by
      ext i; rw [embedBlock_mulVec_apply]; simp only [↓reduceDIte]
      by_cases hq : q.1 = b
      · rcases q with ⟨qb, qj⟩
        dsimp only at hq; subst hq
        simp only [↓reduceDIte]; congr 1; ext j; rw [projClusterOrth_mulVec_apply]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      · simp only [hq, ↓reduceDIte, Pi.zero_apply]
        have hzero : (fun j : Fin (n b) ↦ (projClusterOrth n *ᵥ Pi.single q 1) ⟨b, j⟩) = 0 := by
          ext j; rw [projClusterOrth_mulVec_apply]
          have hsingle :
              ∀ r : Fin (n b), (Pi.single q (1 : ℝ) : (Σ t : Fin k, Fin (n t)) → ℝ) ⟨b, r⟩ = 0 :=
            fun r ↦ by
              have hne : (⟨b, r⟩ : Σ t : Fin k, Fin (n t)) ≠ q := fun h ↦ hq (by rw [← h])
              simp [hne]
          simp [Matrix.mulVec, dotProduct, hsingle]
        rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
    rw [hinner]
    by_cases hq : q.1 = b
    · rcases q with ⟨qb, qj⟩
      dsimp only at hq; subst hq
      simp only [and_self, ↓reduceDIte]
      have h1 : projOrthOnes (n qb) *ᵥ Pi.single qj 1 = fun r ↦ projOrthOnes (n qb) r qj := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]
      rw [Finset.sum_comm]
    · simp only [hq, and_false, ↓reduceDIte, Matrix.mulVec_zero, Pi.zero_apply]
  · simp only [hp, false_and, ↓reduceDIte]
    have hzero : (fun i : Fin (n p.1) ↦
        (embedBlock a b C *ᵥ (projClusterOrth n *ᵥ Pi.single q 1)) ⟨p.1, i⟩) = 0 := by
      ext i; rw [embedBlock_mulVec_apply]; simp only [hp, ↓reduceDIte, Pi.zero_apply]
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]

private theorem opNorm_embedBlock_add_transpose_le {k : ℕ} {n : Fin k → ℕ} {a b : Fin k}
    (hab : a ≠ b) (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) :
    ‖embedBlock a b C + embedBlock b a Cᵀ‖ ≤ ‖C‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun v ↦ ?_
  let S := embedBlock a b C + embedBlock b a Cᵀ
  let va : EuclideanSpace ℝ (Fin (n a)) := WithLp.toLp 2 fun i ↦ v.ofLp ⟨a, i⟩
  let vb : EuclideanSpace ℝ (Fin (n b)) := WithLp.toLp 2 fun j ↦ v.ofLp ⟨b, j⟩
  have hS_a : ∀ i : Fin (n a), (S *ᵥ v.ofLp) ⟨a, i⟩ = (C *ᵥ vb.ofLp) i := fun i ↦ by
    simp only [S, Matrix.add_mulVec, Pi.add_apply, embedBlock_mulVec_apply, ↓reduceDIte, hab,
      add_zero]; rfl
  have hS_b : ∀ j : Fin (n b), (S *ᵥ v.ofLp) ⟨b, j⟩ = (Cᵀ *ᵥ va.ofLp) j := fun j ↦ by
    simp only [S, Matrix.add_mulVec, Pi.add_apply, embedBlock_mulVec_apply, hab.symm, ↓reduceDIte,
      zero_add]; rfl
  have hS_other : ∀ p : Σ t : Fin k, Fin (n t), p.1 ≠ a → p.1 ≠ b → (S *ᵥ v.ofLp) p = 0 :=
    fun p hpa hpb ↦ by
      simp only [S, Matrix.add_mulVec, Pi.add_apply, embedBlock_mulVec_apply, hpa, hpb,
        ↓reduceDIte, add_zero]
  let Sv : EuclideanSpace ℝ (Σ t : Fin k, Fin (n t)) :=
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) S) v
  have hSv_apply : ∀ p, Sv.ofLp p = (S *ᵥ v.ofLp) p := fun _ ↦ rfl
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hnorm_sq : ‖Sv‖ ^ 2 ≤ (‖C‖ * ‖v‖) ^ 2 := by
    have hlhs : ‖Sv‖ ^ 2 =
        ‖WithLp.toLp 2 (C *ᵥ vb.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (Cᵀ *ᵥ va.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [hSv_apply]
      simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sigma]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
      have hrest : ∑ c ∈ (Finset.univ.erase a).erase b,
          ∑ i : Fin (n c), ((S *ᵥ v.ofLp) ⟨c, i⟩) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hS_other ⟨c, i⟩ (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          (Finset.mem_erase.mp hc).1, sq, mul_zero]
      rw [hrest, add_zero]; simp_rw [hS_a, hS_b]
    have hv_sq : ‖va‖ ^ 2 + ‖vb‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [va, vb, Real.norm_eq_abs, sq_abs, Fintype.sum_sigma]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
      have hrest_nn : 0 ≤ ∑ c ∈ (Finset.univ.erase a).erase b,
          ∑ i : Fin (n c), (v.ofLp ⟨c, i⟩) ^ 2 :=
        Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith
    have hCT : ‖Cᵀ‖ = ‖C‖ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.l2_opNorm_conjTranspose C
    have hb1 : ‖WithLp.toLp 2 (C *ᵥ vb.ofLp)‖ ^ 2 ≤ (‖C‖ * ‖vb‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec C vb) 2
    have hb2 : ‖WithLp.toLp 2 (Cᵀ *ᵥ va.ofLp)‖ ^ 2 ≤ (‖C‖ * ‖va‖) ^ 2 := by
      have h := Matrix.l2_opNorm_mulVec Cᵀ va; rw [hCT] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hlhs]
    calc
      ‖WithLp.toLp 2 (C *ᵥ vb.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (Cᵀ *ᵥ va.ofLp)‖ ^ 2 ≤
        (‖C‖ * ‖vb‖) ^ 2 + (‖C‖ * ‖va‖) ^ 2 := add_le_add hb1 hb2
      _ = ‖C‖ ^ 2 * (‖va‖ ^ 2 + ‖vb‖ ^ 2) := by ring
      _ ≤ ‖C‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
      _ = (‖C‖ * ‖v‖) ^ 2 := by ring
  change ‖Sv‖ ≤ ‖C‖ * ‖v‖
  nlinarith [norm_nonneg Sv, mul_nonneg (norm_nonneg C) (norm_nonneg v)]

private theorem opNorm_vecMulVec_le {d₁ d₂ : ℕ} (u : Fin d₁ → ℝ) (w : Fin d₂ → ℝ) :
    ‖Matrix.vecMulVec u w‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun y ↦ ?_
  have heq : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (Matrix.vecMulVec u w)) y = ⟪WithLp.toLp 2 w, y⟫_ℝ • WithLp.toLp 2 u := by
    ext i
    change (Matrix.vecMulVec u w *ᵥ y.ofLp) i = (⟪WithLp.toLp 2 w, y⟫_ℝ • WithLp.toLp 2 u).ofLp i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, norm_smul, Real.norm_eq_abs]
  calc |⟪WithLp.toLp 2 w, y⟫_ℝ| * ‖WithLp.toLp 2 u‖ ≤
      (‖WithLp.toLp 2 w‖ * ‖y‖) * ‖WithLp.toLp 2 u‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ * ‖y‖ := by ring

private theorem projOrthOnes_mulVec_ones {d : ℕ} (hd : 1 ≤ d) :
    projOrthOnes d *ᵥ onesVec (Fin d) = 0 := by
  ext i
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mulVec, dotProduct, projOrthOnes_apply, onesVec_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Pi.zero_apply]
  rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ (1 : ℝ))]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [hd0]; ring

private theorem projOrthOnes_mulVec_certificateVec {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (a b : Fin k) :
    projOrthOnes (n a) *ᵥ certificateVec D a b =
      projOrthOnes (n a) *ᵥ (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b))) := by
  let c := certificateZ D * (((n a : ℝ) + (n b : ℝ)) / (2 * (n a : ℝ)))
  have hvec : certificateVec D a b =
      (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b))) - c • onesVec (Fin (n a)) := by
    ext i; simp [certificateVec_apply, c]
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul, projOrthOnes_mulVec_ones (hn a), smul_zero,
    sub_zero]

/-- Spectral-norm upper bound on `P_{\Lambda^\perp} B P_{\Lambda^\perp}` (Corollary 7). -/
theorem projClusterOrth_mul_certificateOffDiag_mul_projClusterOrth_opNorm_le
    {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    {D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ} (hD : D.IsSymm)
    (hrho : ∀ a b, a ≠ b → 0 < certificateRho D a b) :
    ‖projClusterOrth n * certificateOffDiag D * projClusterOrth n‖ ≤
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
        (‖WithLp.toLp 2 (projOrthOnes (n a) *ᵥ
            (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b))))‖ *
          ‖WithLp.toLp 2 (projOrthOnes (n b) *ᵥ
            (blockOf (blockSlackMatrix D) b a *ᵥ onesVec (Fin (n a))))‖) /
          certificateRho D a b := by
  let _ := hk
  have hdecomp : projClusterOrth n * certificateOffDiag D * projClusterOrth n =
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
        (embedBlock a b
            (projOrthOnes (n a) * blockOf (certificateOffDiag D) a b * projOrthOnes (n b)) +
          embedBlock b a
            (projOrthOnes (n b) * blockOf (certificateOffDiag D) b a * projOrthOnes (n a))) := by
    conv_lhs => rw [certificateOffDiag_eq_sum_embedBlock D]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_add, Matrix.add_mul,
      projClusterOrth_mul_embedBlock_mul_projClusterOrth]
  rw [hdecomp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hab : a ≠ b := ne_of_lt (Finset.mem_filter.mp hb).2
  let C := projOrthOnes (n a) * blockOf (certificateOffDiag D) a b * projOrthOnes (n b)
  let va := projOrthOnes (n a) *ᵥ (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b)))
  let vb := projOrthOnes (n b) *ᵥ (blockOf (blockSlackMatrix D) b a *ᵥ onesVec (Fin (n a)))
  have hCT : Cᵀ = projOrthOnes (n b) * blockOf (certificateOffDiag D) b a * projOrthOnes (n a) := by
    have hB_symm := certificateOffDiag_isSymm hn hD
    ext j i
    simp only [C, Matrix.transpose_apply, Matrix.mul_apply, projOrthOnes_apply, blockOf_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hB_symm.apply ⟨b, s⟩ ⟨a, r⟩]
    by_cases hjs : j = s <;> by_cases hri : r = i
    · subst hjs hri; ring
    · subst hjs; have hir : i ≠ r := Ne.symm hri; simp only [hri, hir, ↓reduceIte]; ring
    · subst hri; have hsj : s ≠ j := Ne.symm hjs; simp only [hjs, hsj, ↓reduceIte]; ring
    · have hsj : s ≠ j := Ne.symm hjs; have hir : i ≠ r := Ne.symm hri
      simp only [hjs, hsj, hri, hir, ↓reduceIte]; ring
  have hC_rank1 : C = (certificateRho D a b)⁻¹ • Matrix.vecMulVec va vb := by
    dsimp only [va, vb]
    rw [← projOrthOnes_mulVec_certificateVec hn D a b,
      ← projOrthOnes_mulVec_certificateVec hn D b a]
    ext i j
    simp only [C, Matrix.mul_apply, blockOf_apply, certificateOffDiag_apply, hab, ↓reduceIte,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [certificateRho_symm hn hD b a]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hsym : projOrthOnes (n b) r j = projOrthOnes (n b) j r := by
      simp only [projOrthOnes_apply]
      by_cases h : r = j
      · subst h; rfl
      · simp [h, Ne.symm h]
    rw [hsym]; ring
  have hrho_pos : 0 < certificateRho D a b := hrho a b hab
  calc ‖embedBlock a b C + embedBlock b a (projOrthOnes (n b) * blockOf (certificateOffDiag D) b a *
        projOrthOnes (n a))‖ =
      ‖embedBlock a b C + embedBlock b a Cᵀ‖ := by rw [← hCT]
    _ ≤ ‖C‖ := opNorm_embedBlock_add_transpose_le hab C
    _ = (certificateRho D a b)⁻¹ * ‖Matrix.vecMulVec va vb‖ := by
        rw [hC_rank1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrho_pos)]
    _ ≤ (certificateRho D a b)⁻¹ * (‖WithLp.toLp 2 va‖ * ‖WithLp.toLp 2 vb‖) :=
        mul_le_mul_of_nonneg_left (opNorm_vecMulVec_le va vb) (inv_nonneg.mpr (le_of_lt hrho_pos))
    _ = (‖WithLp.toLp 2 va‖ * ‖WithLp.toLp 2 vb‖) / certificateRho D a b :=
        (div_eq_inv_mul _ _).symm

/-- Corollary 7: sufficient spectral-norm and block-margin
condition guaranteeing primal optimality of the planted cluster matrix for Euclidean data. -/
theorem dual_certificate_corollary {k m : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m))
    (hrho : ∀ a b, a ≠ b → 0 < certificateRho (sqDistMatrix x) a b)
    (hcert : 2 * ‖centeredPointMatrix x‖ ^ 2 +
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b),
        (‖WithLp.toLp 2 (projOrthOnes (n a) *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix x)) a b *ᵥ onesVec (Fin (n b))))‖ *
          ‖WithLp.toLp 2 (projOrthOnes (n b) *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix x)) b a *ᵥ onesVec (Fin (n a))))‖) /
          certificateRho (sqDistMatrix x) a b ≤
      certificateZ (sqDistMatrix x)) :
    IsPrimalOptimal (sqDistMatrix x) k (plantedPartitionMatrix n) := by
  let D := sqDistMatrix x
  have hsplit : projClusterOrth n * (blockSlackMatrix D - certificateOffDiag D) *
      projClusterOrth n =
      projClusterOrth n * blockSlackMatrix D * projClusterOrth n -
        projClusterOrth n * certificateOffDiag D * projClusterOrth n := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have htri : ‖projClusterOrth n * (blockSlackMatrix D - certificateOffDiag D) *
      projClusterOrth n‖ ≤ certificateZ D := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans hcert)
    · exact le_of_eq (projClusterOrth_mul_blockSlackMatrix_mul_projClusterOrth_opNorm hn x)
    · exact projClusterOrth_mul_certificateOffDiag_mul_projClusterOrth_opNorm_le
        hk hn (sqDistMatrix_isSymm x) hrho
  exact dual_certificate_theorem hk hn (sqDistMatrix_isSymm x) htri

end DualCertificateCorollary

end Papers.arxiv_1505_04778
