module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1506_03692.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Second-Eigenvalue Dual-Hyperplane Bounds and Untransposed Counterexample

Section 1 (lines 101–105) of `arXiv:1506.03692v1` (*Some monoids of Pisot matrices* by Artur
Avila and Vincent Delecroix):
1. **Second-Eigenvalue Dual-Hyperplane Bound**: for any norm on `Fin d → ℝ`, every eigenvalue
   `μ ≠ r` of `A` (`A *ᵥ v = r • v`) satisfies `‖μ‖ ≤ sup_{x ∈ H_v \ {0}} ‖Aᵀ x‖ / ‖x‖` (and
   `‖μ‖ ^ m ≤ dualHyperplaneNorm ((Aᵀ) ^ m) v`).
2. **Untransposed Counterexample**: `introCounterexampleMatrix` shows that omitting transposition
   on `A` fails this bound (`dualHyperplaneNorm (A.map Int.cast) ![1, 1, 1] ≤ 9 / 2 < 5`).

## Main declarations

* `norm_eigenvalue_pow_le_sSup_dualHyperplane_transpose_pow`,
  `norm_eigenvalue_le_sSup_dualHyperplane_transpose`,
  `norm_eigenvalue_pow_le_dualHyperplaneNorm_transpose_pow`,
  `norm_eigenvalue_le_dualHyperplaneNorm_transpose`,
  `norm_second_eigenvalue_le_sSup_dualHyperplane_transpose_of_isPrimitive`,
  `norm_second_eigenvalue_pow_le_dualHyperplaneNorm_transpose_pow_of_isPrimitive`,
  `norm_second_eigenvalue_le_dualHyperplaneNorm_transpose_of_isPrimitive`.
* `introCounterexampleMatrix`, `isStrictlyPositive_introCounterexampleMatrix`,
  `isPrimitive_introCounterexampleMatrix_real`, `perronRoot_introCounterexampleMatrix`,
  `charpoly_introCounterexampleMatrix`, `five_mem_spectrum_introCounterexampleMatrix`,
  `dualHyperplaneNorm_introCounterexampleMatrix_le`,
  `dualHyperplaneNorm_introCounterexampleMatrix_lt_five`,
  `exists_counterexample_untransposed_dualHyperplaneNorm`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 1 (lines 101–105).

## Formalization notes

- Section 1, lines 101–105 (`arXiv:1506.03692v1`): the introductory display omits transposition on
  `A` (`‖A x‖ / ‖x‖` over `x ∈ v^⊥ \ {0}`), whereas Section 3 correctly uses `B = Aᵀ`.
  `introCounterexampleMatrix` (`![![10, 6, 6], ![5, 9, 8], ![5, 8, 9]]`) is strictly positive
  with Perron vector `![1, 1, 1]`, Perron root `22`, and second eigenvalue `5`, while
  `dualHyperplaneNorm (A.map Int.cast) ![1, 1, 1] ≤ 9 / 2 < 5`.
-/

public section

namespace Papers.arxiv_1506_03692

open Filter Matrix Polynomial Set Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.Operator

/-! ### 1. Second-eigenvalue dual-hyperplane inequality and untransposed counterexample -/


section SecondEigenvalueBound

private def reVec {d : ℕ} (w : Fin d → ℂ) : Fin d → ℝ := fun i ↦ (w i).re
private lemma continuous_reVec {d : ℕ} : Continuous (reVec (d := d)) :=
  continuous_pi fun i ↦ Complex.continuous_re.comp (continuous_apply i)
private lemma reVec_smul_real {d : ℕ} (c : ℝ) (w : Fin d → ℂ) :
    reVec ((c : ℂ) • w) = c • reVec w := by ext i; simp [reVec]
private lemma reVec_map_ofReal_mulVec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℂ) :
    reVec ((B.map Complex.ofReal) *ᵥ w) = B *ᵥ reVec w := by ext i; simp [reVec, mulVec, dotProduct]
private lemma map_ofReal_pow {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    (B.map Complex.ofReal) ^ m = (B ^ m).map Complex.ofReal := by
  induction m with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ m ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma bddAbove_dualHyperplane_quotients_equiv {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    BddAbove ((fun x : Fin d → ℝ ↦ ‖e (B *ᵥ x)‖ / ‖e x‖) ''
      ((dualHyperplane v : Set (Fin d → ℝ)) \ {0})) := by
  have _ : FiniteDimensional ℝ E := Module.Finite.equiv e
  let cle := e.toContinuousLinearEquiv
  let L : E →L[ℝ] E := cle.toContinuousLinearMap.comp
    (B.mulVecLin.toContinuousLinearMap.comp cle.symm.toContinuousLinearMap)
  refine ⟨‖L‖, ?_⟩; rintro _ ⟨x, ⟨_, hx0⟩, rfl⟩
  have hex0 : e x ≠ 0 := fun h ↦
    (Set.mem_singleton_iff.not.mp hx0) (e.injective (h.trans (map_zero e).symm))
  rw [div_le_iff₀ (norm_pos_iff.mpr hex0), show e (B *ᵥ x) = L (e x) by simp [L, cle]]
  exact L.le_opNorm (e x)

private lemma norm_le_sSup_dualHyperplane_of_mulVec_eq_smul {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {B : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {w : Fin d → ℂ} (hw : w ≠ 0)
    {ν : ℂ} (hBw : (B.map Complex.ofReal) *ᵥ w = ν • w)
    (horth : (fun i ↦ (v i : ℂ)) ⬝ᵥ w = 0) :
    ‖ν‖ ≤ sSup ((fun x : Fin d → ℝ ↦ ‖e (B *ᵥ x)‖ / ‖e x‖) ''
      ((dualHyperplane v : Set (Fin d → ℝ)) \ {0})) := by
  have _ : FiniteDimensional ℝ E := Module.Finite.equiv e
  let cle := e.toContinuousLinearEquiv
  let g : ℂ → ℝ := fun u ↦ ‖e (reVec (u • w))‖
  have hg_cont : Continuous g := continuous_norm.comp
    (cle.continuous.comp (continuous_reVec.comp (continuous_id.smul continuous_const)))
  obtain ⟨u₀, hu₀S, hu₀_max⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩ hg_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
  have hgu₀_pos : 0 < g u₀ := by
    obtain ⟨i, hwi⟩ := Function.ne_iff.mp hw
    rcases (by by_contra h; push Not at h; exact hwi (Complex.ext h.1 h.2) :
        (w i).re ≠ 0 ∨ (w i).im ≠ 0) with hre | him
    · have hne0 : reVec ((1 : ℂ) • w) ≠ 0 := fun h0 ↦ hre (by simpa [reVec] using congrFun h0 i)
      exact (norm_pos_iff.mpr fun h0 ↦ hne0 (e.injective (h0.trans (map_zero e).symm))).trans_le
        (hu₀_max (by simp))
    · have hne0 : reVec ((-Complex.I) • w) ≠ 0 :=
        fun h0 ↦ him (by simpa [reVec] using congrFun h0 i)
      exact (norm_pos_iff.mpr fun h0 ↦ hne0 (e.injective (h0.trans (map_zero e).symm))).trans_le
        (hu₀_max (by simp))
  have h_orth_smul (c : ℂ) : reVec (c • w) ∈ dualHyperplane v := by
    rw [mem_dualHyperplane_iff]
    have hdot : (fun i ↦ (v i : ℂ)) ⬝ᵥ (c • w) = 0 := by rw [dotProduct_smul, horth, smul_zero]
    simpa [reVec, dotProduct] using congrArg Complex.re hdot
  have hbdd := bddAbove_dualHyperplane_quotients_equiv e B v
  by_cases hν0 : ν = 0
  · subst hν0; rw [norm_zero]
    have hx0_ne : reVec (u₀ • w) ≠ 0 := fun h0 ↦ hgu₀_pos.ne' (by simp [g, h0])
    exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (le_csSup hbdd ⟨reVec (u₀ • w), ⟨h_orth_smul u₀, hx0_ne⟩, rfl⟩)
  · have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
    let c : ℂ := u₀ * (‖ν‖ : ℂ) * ν⁻¹
    have hc_mem : c ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simp [c, hu₀_norm, Complex.norm_real, mul_inv_cancel₀ hν_pos.ne']
    let x : Fin d → ℝ := reVec (c • w)
    have hcν : c * ν = (‖ν‖ : ℂ) * u₀ := by
      dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hν0, mul_one, mul_comm]
    have hBx : B *ᵥ x = ‖ν‖ • reVec (u₀ • w) := by
      rw [← reVec_map_ofReal_mulVec, mulVec_smul, hBw, smul_smul, hcν, ← smul_smul, reVec_smul_real]
    have heBx : ‖e (B *ᵥ x)‖ = ‖ν‖ * g u₀ := by
      rw [hBx, map_smul, norm_smul, Real.norm_of_nonneg hν_pos.le]
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have hzero : ‖e (B *ᵥ x)‖ = 0 := by simp [hx0]
      linarith [mul_pos hν_pos hgu₀_pos]
    have hex_pos : 0 < ‖e x‖ :=
      norm_pos_iff.mpr fun h0 ↦ hx_ne (e.injective (h0.trans (map_zero e).symm))
    calc ‖ν‖ ≤ ‖ν‖ * (g u₀ / ‖e x‖) :=
          le_mul_of_one_le_right hν_pos.le ((one_le_div hex_pos).mpr (hu₀_max hc_mem))
      _ = ‖e (B *ᵥ x)‖ / ‖e x‖ := by rw [heBx, mul_div_assoc]
      _ ≤ _ := le_csSup hbdd ⟨x, ⟨h_orth_smul c, hx_ne⟩, rfl⟩

/-- **Second-eigenvalue dual-hyperplane power bound (arbitrary norm)**: if `A *ᵥ v = r • v` and
`μ ≠ r` is a complex eigenvalue of `A`, then for every norm `x ↦ ‖e x‖` on `Fin d → ℝ` and `m : ℕ`,
`‖μ‖ ^ m ≤ sup_{x ∈ H_v \ {0}} ‖e (((Aᵀ) ^ m) *ᵥ x)‖ / ‖e x‖`. -/
theorem norm_eigenvalue_pow_le_sSup_dualHyperplane_transpose_pow {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {r : ℝ} (hAv : A *ᵥ v = r • v)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (r : ℂ)) (m : ℕ) :
    ‖μ‖ ^ m ≤ sSup ((fun x : Fin d → ℝ ↦ ‖e (((Aᵀ) ^ m) *ᵥ x)‖ / ‖e x‖) ''
      ((dualHyperplane v : Set (Fin d → ℝ)) \ {0})) := by
  have hT : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  obtain ⟨w, hw0, hATw⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (show μ ∈ spectrum ℂ (Aᵀ.map Complex.ofReal) by rwa [hT, spectrum_transpose])
  let vC : Fin d → ℂ := fun i ↦ (v i : ℂ)
  have hAvC : (A.map Complex.ofReal) *ᵥ vC = (r : ℂ) • vC := by
    ext i; simpa [vC, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
  have horth : vC ⬝ᵥ w = 0 := by
    have h1 : vC ⬝ᵥ ((Aᵀ.map Complex.ofReal) *ᵥ w) = μ * (vC ⬝ᵥ w) := by
      rw [hATw, dotProduct_smul, smul_eq_mul]
    have h2 : vC ⬝ᵥ ((Aᵀ.map Complex.ofReal) *ᵥ w) = (r : ℂ) * (vC ⬝ᵥ w) := by
      rw [hT, dotProduct_mulVec, vecMul_transpose, hAvC, smul_dotProduct, smul_eq_mul]
    exact (mul_eq_zero.mp (by linear_combination h1.symm.trans h2 :
      (μ - (r : ℂ)) * (vC ⬝ᵥ w) = 0)).resolve_left (sub_ne_zero.mpr hne)
  rw [← norm_pow]
  exact norm_le_sSup_dualHyperplane_of_mulVec_eq_smul e hw0
    (map_ofReal_pow Aᵀ m ▸ pow_mulVec_eq_pow_smul hATw m) horth

/-- **Second-eigenvalue dual-hyperplane bound (arbitrary norm)**: if `A *ᵥ v = r • v` and `μ ≠ r`
is a complex eigenvalue of `A`, then `‖μ‖ ≤ sup_{x ∈ H_v \ {0}} ‖e (Aᵀ *ᵥ x)‖ / ‖e x‖`. -/
theorem norm_eigenvalue_le_sSup_dualHyperplane_transpose {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {r : ℝ} (hAv : A *ᵥ v = r • v)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (r : ℂ)) :
    ‖μ‖ ≤ sSup ((fun x : Fin d → ℝ ↦ ‖e (Aᵀ *ᵥ x)‖ / ‖e x‖) ''
      ((dualHyperplane v : Set (Fin d → ℝ)) \ {0})) := by
  simpa only [pow_one] using norm_eigenvalue_pow_le_sSup_dualHyperplane_transpose_pow e hAv hμ hne 1

/-- **Second-eigenvalue `L^∞` dual-hyperplane power bound**: if `A *ᵥ v = r • v` and `μ ≠ r` is a
complex eigenvalue of `A`, then `‖μ‖ ^ m ≤ dualHyperplaneNorm ((Aᵀ) ^ m) v` for all `m : ℕ`. -/
theorem norm_eigenvalue_pow_le_dualHyperplaneNorm_transpose_pow {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {r : ℝ} (hAv : A *ᵥ v = r • v)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (r : ℂ)) (m : ℕ) :
    ‖μ‖ ^ m ≤ dualHyperplaneNorm ((Aᵀ) ^ m) v := by
  rw [dualHyperplaneNorm_def]
  exact norm_eigenvalue_pow_le_sSup_dualHyperplane_transpose_pow
    (LinearEquiv.refl ℝ (Fin d → ℝ)) hAv hμ hne m

/-- **Second-eigenvalue `L^∞` dual-hyperplane bound**: if `A *ᵥ v = r • v` and `μ ≠ r` is a complex
eigenvalue of `A`, then `‖μ‖ ≤ dualHyperplaneNorm Aᵀ v`. -/
theorem norm_eigenvalue_le_dualHyperplaneNorm_transpose {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {r : ℝ} (hAv : A *ᵥ v = r • v)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (r : ℂ)) :
    ‖μ‖ ≤ dualHyperplaneNorm Aᵀ v := by
  simpa only [pow_one] using norm_eigenvalue_pow_le_dualHyperplaneNorm_transpose_pow hAv hμ hne 1

private lemma mem_spectrum_and_ne_perronRoot_of_mem_erase {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsPrimitive) {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = perronRoot A • v)
    {μ : ℂ} (hμ : μ ∈ (A.map Complex.ofReal).charpoly.roots.erase (perronRoot A : ℂ)) :
    μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧ μ ≠ (perronRoot A : ℂ) := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have hchar : (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
    rw [show A.map Complex.ofReal = A.map Complex.ofRealHom by ext i j; rfl, A.charpoly_map]
  have hmultC : (A.map Complex.ofReal).charpoly.rootMultiplicity (perronRoot A : ℂ) = 1 := by
    rw [hchar, ← Complex.ofRealHom_eq_coe,
      ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective]
    exact hA.isIrreducible.rootMultiplicity_charpoly_eq_one hv hAv
  have hnot_mem :
      (perronRoot A : ℂ) ∉ (A.map Complex.ofReal).charpoly.roots.erase (perronRoot A : ℂ) := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, Polynomial.count_roots, hmultC]
  exact ⟨mem_spectrum_iff_isRoot_charpoly.mpr ((mem_roots
    (A.map Complex.ofReal).charpoly_monic.ne_zero).mp (Multiset.mem_of_mem_erase hμ)),
    fun heq ↦ hnot_mem (heq ▸ hμ)⟩

/-- **Primitive Perron–Frobenius second-eigenvalue bound (arbitrary norm)**: for primitive `A` on
`Fin d` (`d ≥ 1`) with positive Perron eigenvector `v`, every non-Perron root `μ` of
`(A.map Complex.ofReal).charpoly` satisfies `‖μ‖ ≤ sup_{x ∈ H_v \ {0}} ‖e (Aᵀ *ᵥ x)‖ / ‖e x‖`. -/
theorem norm_second_eigenvalue_le_sSup_dualHyperplane_transpose_of_isPrimitive {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsPrimitive) {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = perronRoot A • v)
    {μ : ℂ} (hμ : μ ∈ (A.map Complex.ofReal).charpoly.roots.erase (perronRoot A : ℂ)) :
    ‖μ‖ ≤ sSup ((fun x : Fin d → ℝ ↦ ‖e (Aᵀ *ᵥ x)‖ / ‖e x‖) ''
      ((dualHyperplane v : Set (Fin d → ℝ)) \ {0})) :=
  let ⟨hmem, hne⟩ := mem_spectrum_and_ne_perronRoot_of_mem_erase hA hv hAv hμ
  norm_eigenvalue_le_sSup_dualHyperplane_transpose e hAv hmem hne
/-- **Primitive Perron–Frobenius second-eigenvalue `L^∞` power bound**: for primitive `A` on
`Fin d` (`d ≥ 1`) with positive Perron eigenvector `v`, every non-Perron root `μ` of
`(A.map Complex.ofReal).charpoly` satisfies `‖μ‖ ^ m ≤ dualHyperplaneNorm ((Aᵀ) ^ m) v`. -/
theorem norm_second_eigenvalue_pow_le_dualHyperplaneNorm_transpose_pow_of_isPrimitive {d : ℕ}
    [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsPrimitive)
    {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = perronRoot A • v)
    {μ : ℂ} (hμ : μ ∈ (A.map Complex.ofReal).charpoly.roots.erase (perronRoot A : ℂ)) (m : ℕ) :
    ‖μ‖ ^ m ≤ dualHyperplaneNorm ((Aᵀ) ^ m) v :=
  let ⟨hmem, hne⟩ := mem_spectrum_and_ne_perronRoot_of_mem_erase hA hv hAv hμ
  norm_eigenvalue_pow_le_dualHyperplaneNorm_transpose_pow hAv hmem hne m
/-- **Primitive Perron–Frobenius second-eigenvalue `L^∞` bound**: for primitive `A` on `Fin d`
(`d ≥ 1`) with positive Perron eigenvector `v`, every non-Perron root `μ` of
`(A.map Complex.ofReal).charpoly` satisfies `‖μ‖ ≤ dualHyperplaneNorm Aᵀ v`. -/
theorem norm_second_eigenvalue_le_dualHyperplaneNorm_transpose_of_isPrimitive {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsPrimitive) {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = perronRoot A • v)
    {μ : ℂ} (hμ : μ ∈ (A.map Complex.ofReal).charpoly.roots.erase (perronRoot A : ℂ)) :
    ‖μ‖ ≤ dualHyperplaneNorm Aᵀ v := by
  simpa only [pow_one] using
    norm_second_eigenvalue_pow_le_dualHyperplaneNorm_transpose_pow_of_isPrimitive hA hv hAv hμ 1
end SecondEigenvalueBound

section IntroCounterexample

/-- Strictly positive `3 × 3` integer matrix witnessing that the untransposed dual-hyperplane
Rayleigh quotient can be strictly smaller than the second largest eigenvalue modulus. -/
def introCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![10, 6, 6], ![5, 9, 8], ![5, 8, 9]]
theorem introCounterexampleMatrix_def :
    introCounterexampleMatrix = Matrix.of ![![10, 6, 6], ![5, 9, 8], ![5, 8, 9]] := by rfl
@[simp, grind =] theorem introCounterexampleMatrix_apply (i j : Fin 3) :
    introCounterexampleMatrix i j =
      (![![10, 6, 6], ![5, 9, 8], ![5, 8, 9]] : Fin 3 → Fin 3 → ℤ) i j := by rfl

/-- `introCounterexampleMatrix` is entrywise strictly positive. -/
theorem isStrictlyPositive_introCounterexampleMatrix :
    introCounterexampleMatrix.IsStrictlyPositive := by
  rw [isStrictlyPositive_iff]; intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `introCounterexampleMatrix` cast to `ℝ` is primitive. -/
theorem isPrimitive_introCounterexampleMatrix_real :
    (introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)).IsPrimitive :=
  isPrimitive_map_intCast_iff.mpr isStrictlyPositive_introCounterexampleMatrix.isPrimitive

/-- `![1, 1, 1]` is a right Perron eigenvector of `introCounterexampleMatrix` for `22`. -/
theorem mulVec_introCounterexampleMatrix_ones :
    (introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ (![1, 1, 1] : Fin 3 → ℝ) =
      (22 : ℝ) • (![1, 1, 1] : Fin 3 → ℝ) := by
  ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three]

/-- The Perron root of `introCounterexampleMatrix` over `ℝ` equals `22`. -/
@[simp] theorem perronRoot_introCounterexampleMatrix :
    perronRoot (introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) = 22 :=
  perronRoot_eq_of_isIrreducible_mulVec
    isPrimitive_introCounterexampleMatrix_real.isIrreducible (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) mulVec_introCounterexampleMatrix_ones

/-- Characteristic polynomial `(X - 22) * (X - 5) * (X - 1)` of `introCounterexampleMatrix`. -/
theorem charpoly_introCounterexampleMatrix :
    (introCounterexampleMatrix.map (Int.cast : ℤ → ℂ)).charpoly = (X - 22) * (X - 5) * (X - 1) := by
  have hZ : introCounterexampleMatrix.charpoly = (X - 22) * (X - 5) * (X - 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]; simp [introCounterexampleMatrix_apply]; ring
  rw [show introCounterexampleMatrix.map (Int.cast : ℤ → ℂ) =
      introCounterexampleMatrix.map (Int.castRingHom ℂ) from rfl, Matrix.charpoly_map, hZ]
  simp

/-- `(5 : ℂ)` lies in the complex spectrum of `introCounterexampleMatrix`. -/
theorem five_mem_spectrum_introCounterexampleMatrix :
    (5 : ℂ) ∈ spectrum ℂ (introCounterexampleMatrix.map (Int.cast : ℤ → ℂ)) := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_introCounterexampleMatrix]
  simp [Polynomial.IsRoot]

private lemma abs_combo_le {a b c s : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ s) (hc : |c| ≤ s) :
    |-(7 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - (1 / 2 : ℝ) * c| ≤ (9 / 2 : ℝ) * s := by
  have h1 := abs_sub (-(7 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ((1 / 2 : ℝ) * c)
  have h2 := abs_add_le (-(7 / 2 : ℝ) * a) ((1 / 2 : ℝ) * b)
  simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1 h2
  linarith

/-- On `dualHyperplane ![1, 1, 1]`, the untransposed `L^∞` norm of `introCounterexampleMatrix` is
at most `9 / 2`. -/
theorem dualHyperplaneNorm_introCounterexampleMatrix_le :
    dualHyperplaneNorm (introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) ![1, 1, 1] ≤ 9 / 2 := by
  rw [dualHyperplaneNorm_le_iff (by norm_num)]
  intro z hz
  have hzsum : z 0 + z 1 + z 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using mem_dualHyperplane_iff.mp hz
  have h0 : |z 0| ≤ ‖z‖ := Real.norm_eq_abs (z 0) ▸ norm_le_pi_norm z 0
  have h1 : |z 1| ≤ ‖z‖ := Real.norm_eq_abs (z 1) ▸ norm_le_pi_norm z 1
  have h2 : |z 2| ≤ ‖z‖ := Real.norm_eq_abs (z 2) ▸ norm_le_pi_norm z 2
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg z))]
  intro i; rw [Real.norm_eq_abs]; fin_cases i
  · change |((introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ z) 0| ≤ _
    rw [show ((introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ z) 0 = 4 * z 0 by
      simp [mulVec, dotProduct, Fin.sum_univ_three]; linarith,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith [norm_nonneg z]
  · change |((introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ z) 1| ≤ _
    rw [show ((introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ z) 1 =
        -(7 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 - (1 / 2 : ℝ) * z 2 by
      simp [mulVec, dotProduct, Fin.sum_univ_three]; linarith]
    exact abs_combo_le h0 h1 h2
  · change |((introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ z) 2| ≤ _
    rw [show ((introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ z) 2 =
        -(7 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 2 - (1 / 2 : ℝ) * z 1 by
      simp [mulVec, dotProduct, Fin.sum_univ_three]; linarith]
    exact abs_combo_le h0 h2 h1

/-- On `dualHyperplane ![1, 1, 1]`, the untransposed `L^∞` norm of `introCounterexampleMatrix` is
strictly less than its second largest eigenvalue `5`. -/
theorem dualHyperplaneNorm_introCounterexampleMatrix_lt_five :
    dualHyperplaneNorm (introCounterexampleMatrix.map (Int.cast : ℤ → ℝ)) ![1, 1, 1] < 5 :=
  dualHyperplaneNorm_introCounterexampleMatrix_le.trans_lt (by norm_num)

/-- **Counterexample to the untransposed dual-hyperplane second-eigenvalue bound**: there exist a
strictly positive `3 × 3` integer matrix `M`, a strictly positive Perron eigenvector `v`, and a
non-dominant complex eigenvalue `μ` with `dualHyperplaneNorm (M.map Int.cast) v < ‖μ‖`. -/
theorem exists_counterexample_untransposed_dualHyperplaneNorm :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℝ) (μ : ℂ),
      M.IsStrictlyPositive ∧ (M.map (Int.cast : ℤ → ℝ)).IsPrimitive ∧ (∀ i, 0 < v i) ∧
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ v = perronRoot (M.map (Int.cast : ℤ → ℝ)) • v ∧
      μ ∈ spectrum ℂ (M.map (Int.cast : ℤ → ℂ)) ∧
      μ ≠ (perronRoot (M.map (Int.cast : ℤ → ℝ)) : ℂ) ∧
      dualHyperplaneNorm (M.map (Int.cast : ℤ → ℝ)) v < ‖μ‖ :=
  ⟨introCounterexampleMatrix, ![1, 1, 1], 5, isStrictlyPositive_introCounterexampleMatrix,
    isPrimitive_introCounterexampleMatrix_real, fun i ↦ by fin_cases i <;> norm_num,
    perronRoot_introCounterexampleMatrix ▸ mulVec_introCounterexampleMatrix_ones,
    five_mem_spectrum_introCounterexampleMatrix,
    by rw [perronRoot_introCounterexampleMatrix]; norm_num,
    by simpa using dualHyperplaneNorm_introCounterexampleMatrix_lt_five⟩

end IntroCounterexample

end Papers.arxiv_1506_03692
