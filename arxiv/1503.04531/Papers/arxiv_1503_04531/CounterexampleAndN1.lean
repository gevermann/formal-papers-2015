module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1503_04531.ActionAngle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# `Vind` Counterexample and Single-Particle Controllability (`N = 1`)

This module formalizes the explicit $3 \times 3$ counterexample showing that the literal
eigenvalue-independence formulation (Lemma 1 / Lemma 2 (2)) fails under `Vind`, together with the
complete single-particle controllability theory (Proposition 1, `N = 1`) for `arXiv:1503.04531`.

## Main declarations

- Counterexample to literal `Vind`:
  `Papers.arxiv_1503_04531.exists_Vplus_inter_Vind_not_closure_eq_torus`
- One-particle case (Proposition 1):
  `Papers.arxiv_1503_04531.velFlip_hamFlow_N1`,
  `Papers.arxiv_1503_04531.hamFlow_period_N1`,
  `Papers.arxiv_1503_04531.hamFlow_half_period_N1`,
  `Papers.arxiv_1503_04531.hamFlow_minimal_period_N1`,
  `Papers.arxiv_1503_04531.N1_single_particle_controllability`,
  `Papers.arxiv_1503_04531.N1_single_particle_controllability_period`

## Source correspondence

Corresponds to `main.tex`:

- Non-resonance definition (Lemma 1, `main.tex:205-207`) and orbit-closure claim
  (Lemma 2 (2), `main.tex:407-411, 1550`)
- Single-particle controllability (`main.tex:432-458, 1554-1573`), Proposition 1

## Formalization notes

Literal `main.tex:205-207` defines `Vind` using $\mathbb{Q}$-linear independence of the
eigenvalues $\omega_k^2$ of $V$, and `main.tex:1550` writes the torus velocity as
$(\omega_1^2, \dots, \omega_N^2)$ instead of $(\omega_1, \dots, \omega_N)$.
`exists_Vplus_inter_Vind_not_closure_eq_torus` constructs a concrete $3 \times 3$ matrix in
$\mathbf{V}^+ \cap \mathbf{V}_{ind}$ failing Lemma 2 (2), whereas the repaired
orbit-closure theorem `closure_hamFlow_nonneg_eq_invTorus` in `ActionAngle.lean` holds under
`VindSharp` ($\mathbb{Q}$-linear independence of $\omega_k = \sqrt{\lambda_k}$).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_1503_04531

noncomputable section

section VindCounterexample

private noncomputable def counterexAlpha : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)

private lemma counterexAlpha_pos : 0 < counterexAlpha := by rw [counterexAlpha]; positivity

private lemma counterexAlpha_sq : counterexAlpha ^ 2 = Real.sqrt 2 := by
  rw [counterexAlpha, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma linearIndependent_counterex_eigs :
    LinearIndependent ℚ ![1, Real.sqrt 2, (1 + counterexAlpha) ^ 2] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hexp : (1 + counterexAlpha) ^ 2 = 1 + Real.sqrt 2 + 2 * counterexAlpha := by
    rw [← counterexAlpha_sq]; ring
  have hsum : (g 0 + g 2 : ℝ) + (g 1 + g 2 : ℝ) * Real.sqrt 2 +
      (2 * (g 2 : ℝ)) * counterexAlpha = 0 := by
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
      mul_one, hexp] at hg
    linarith
  have hg2 : g 2 = 0 := by
    by_contra hc
    let p : ℚ := -(g 0 + g 2) / (2 * g 2)
    let q : ℚ := -(g 1 + g 2) / (2 * g 2)
    have hc2 : (2 * g 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hc
    have hc2R : (2 : ℝ) * (g 2 : ℝ) ≠ 0 := by
      simpa using Rat.cast_ne_zero (α := ℝ).mpr hc2
    have hα : counterexAlpha = (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by
      dsimp [p, q]; push_cast; field_simp; linarith
    have hsq : Real.sqrt 2 =
        (p : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2 + 2 * (p : ℝ) * (q : ℝ) * Real.sqrt 2 := by
      have h2 := congrArg (· ^ 2) hα
      rw [counterexAlpha_sq] at h2; nth_rw 1 [h2]
      linear_combination (q : ℝ) ^ 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    have hpq : 2 * p * q - 1 = 0 := by
      by_contra hne
      have hneR : 2 * (p : ℝ) * (q : ℝ) - 1 ≠ 0 := by
        simpa using Rat.cast_ne_zero (α := ℝ).mpr hne
      exact irrational_sqrt_two.ne_rat (-(p ^ 2 + 2 * q ^ 2) / (2 * p * q - 1)) (by
        push_cast; rw [eq_div_iff hneR]; linarith)
    have hpqR : 2 * (p : ℝ) * (q : ℝ) - 1 = 0 := by simpa using congrArg ((↑) : ℚ → ℝ) hpq
    have hsum0 : (p : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2 = 0 := by
      linear_combination -hsq - hpqR * Real.sqrt 2
    have hpq0 : p ^ 2 + 2 * q ^ 2 = 0 :=
      Rat.cast_injective (α := ℝ) (by simpa using hsum0)
    have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    rw [hp0, hq0] at hpq; norm_num at hpq
  have hg1 : g 1 = 0 := by
    rw [hg2] at hsum; simp only [Rat.cast_zero, add_zero, mul_zero, zero_mul] at hsum
    by_contra h1
    have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    exact irrational_sqrt_two.ne_rat (-g 0 / g 1) (by push_cast; rw [eq_div_iff h1R]; linarith)
  have hg0 : g 0 = 0 := by
    rw [hg1, hg2] at hsum; simp only [Rat.cast_zero, add_zero, zero_mul, mul_zero] at hsum
    exact Rat.cast_injective (α := ℝ) (by simpa using hsum)
  intro i; fin_cases i <;> assumption

private noncomputable def counterexU : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 : ℝ) • Matrix.of fun i j ↦ (![1 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) i *
    (![1 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) j

private lemma counterexU_transpose : counterexUᵀ = counterexU := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [counterexU] <;> ring

private lemma counterexU_mul_self : counterexU * counterexU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [counterexU, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma counterexU_col_zero (j : Fin 3) : counterexU j 0 ≠ 0 := by
  fin_cases j <;> norm_num [counterexU]

private noncomputable def counterexOmega : Fin 3 → ℝ := ![1, counterexAlpha, 1 + counterexAlpha]

private lemma counterexOmega_pos (j : Fin 3) : 0 < counterexOmega j := by
  fin_cases j <;> dsimp [counterexOmega]
  · norm_num
  · exact counterexAlpha_pos
  · linarith [counterexAlpha_pos]

private lemma counterexOmega_strictMono : StrictMono (fun j : Fin 3 ↦ counterexOmega j ^ 2) := by
  have h01 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h12 : Real.sqrt 2 < (1 + counterexAlpha) ^ 2 := by
    rw [← counterexAlpha_sq]; nlinarith [counterexAlpha_pos]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · simpa [counterexOmega, counterexAlpha_sq] using h01
  · simpa [counterexOmega] using h01.trans h12
  · simpa [counterexOmega, counterexAlpha_sq] using h12

private noncomputable def counterexVMat : Matrix (Fin 3) (Fin 3) ℝ :=
  counterexU * Matrix.diagonal (fun j ↦ counterexOmega j ^ 2) * counterexU

private lemma counterexVMat_isHermitian : counterexVMat.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  dsimp [counterexVMat]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    counterexU_transpose, Matrix.mul_assoc]

private lemma counterexVMat_posDef : counterexVMat.PosDef := by
  have hD : (Matrix.diagonal (fun j : Fin 3 ↦ counterexOmega j ^ 2)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ sq_pos_of_pos (counterexOmega_pos j)
  have hU : Function.Injective counterexU.mulVec :=
    Function.HasLeftInverse.injective ⟨counterexU.mulVec, fun x ↦ by
      rw [Matrix.mulVec_mulVec, counterexU_mul_self, Matrix.one_mulVec]⟩
  simpa only [counterexVMat, Matrix.conjTranspose_eq_transpose_of_trivial, counterexU_transpose]
    using hD.conjTranspose_mul_mul_same hU

private noncomputable def counterexV : SymMatrix 3 :=
  ⟨counterexVMat, counterexVMat_isHermitian.eq⟩

private lemma counterexV_in_Vplus : counterexV ∈ Vplus 3 := by
  rw [mem_Vplus_iff, mem_posDefSet_iff]
  refine ⟨counterexVMat_posDef, Submodule.eq_top_iff'.mpr fun ψ ↦ ?_⟩
  rw [mem_mixingSubspace_iff]
  let w : Fin 3 → CoordSpace 3 := fun j ↦ WithLp.toLp 2 (counterexU.col j)
  have hUcol : ∀ j : Fin 3, counterexU *ᵥ counterexU.col j = Pi.single j 1 := fun j ↦ by
    rw [← Matrix.mulVec_single_one counterexU j, Matrix.mulVec_mulVec, counterexU_mul_self,
      Matrix.one_mulVec]
  have hx_exp : ∀ x : CoordSpace 3, x = ∑ j : Fin 3, (counterexU *ᵥ x.ofLp) j • w j := fun x ↦ by
    have hmul : counterexU *ᵥ (counterexU *ᵥ x.ofLp) = x.ofLp := by
      rw [Matrix.mulVec_mulVec, counterexU_mul_self, Matrix.one_mulVec]
    ext i; have hi := congrFun hmul i
    rw [WithLp.ofLp_sum 2 (Fin 3 → ℝ) Finset.univ (fun j ↦ (counterexU *ᵥ x.ofLp) j • w j)]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hi, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change counterexU i j * (counterexU *ᵥ x.ofLp) j = (counterexU *ᵥ x.ofLp) j * counterexU i j
    ring
  have he0_exp : eVec 0 = ∑ j : Fin 3, counterexU j 0 • w j := by
    refine (hx_exp (eVec 0)).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1
    have hsym := congrFun (congrFun counterexU_transpose j) 0
    simp only [Matrix.transpose_apply] at hsym
    simp [Matrix.mulVec, dotProduct, eVec_apply, ← hsym]
  have hw_eig : ∀ j : Fin 3,
      Matrix.toEuclideanLin counterexVMat (w j) = (counterexOmega j ^ 2) • w j := fun j ↦ by
    ext i
    have hmul : counterexVMat *ᵥ counterexU.col j =
        (counterexOmega j ^ 2) • counterexU.col j := by
      calc counterexVMat *ᵥ counterexU.col j
          = (counterexU * Matrix.diagonal (fun k ↦ counterexOmega k ^ 2)) *ᵥ
              (counterexU *ᵥ counterexU.col j) := by
              dsimp [counterexVMat]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = counterexU *ᵥ (Matrix.diagonal (fun k ↦ counterexOmega k ^ 2) *ᵥ Pi.single j 1) := by
              rw [hUcol j, Matrix.mulVec_mulVec]
        _ = counterexU *ᵥ (counterexOmega j ^ 2 • Pi.single j (1 : ℝ)) := by
              congr 1; ext k; by_cases hk : k = j <;> simp [hk, Matrix.mulVec_diagonal]
        _ = (counterexOmega j ^ 2) • counterexU.col j := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, w] using congrFun hmul i
  have hVk_mem : ∀ k : ℕ, Matrix.toEuclideanLin (counterexVMat ^ k) (eVec 0) ∈
      mixingCoordSubspace counterexVMat := fun k ↦ by
    rw [mixingCoordSubspace_def]; exact Submodule.subset_span ⟨k, rfl⟩
  have hV1 : Matrix.toEuclideanLin counterexVMat (eVec 0) =
      ∑ j : Fin 3, (counterexU j 0 * counterexOmega j ^ 2) • w j := by
    nth_rw 1 [he0_exp]; simp only [map_sum, map_smul, hw_eig, smul_smul]
  have hV2 : Matrix.toEuclideanLin (counterexVMat ^ 2) (eVec 0) =
      ∑ j : Fin 3, (counterexU j 0 * (counterexOmega j ^ 2) ^ 2) • w j := by
    have hsq : Matrix.toEuclideanLin (counterexVMat ^ 2) (eVec 0) =
        Matrix.toEuclideanLin counterexVMat (Matrix.toEuclideanLin counterexVMat (eVec 0)) := by
      simp [pow_two, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hsq, hV1]; simp only [map_sum, map_smul, hw_eig, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  have hw_mem : ∀ j : Fin 3, w j ∈ mixingCoordSubspace counterexVMat := fun j ↦ by
    let pick : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (0, 1)]
    let a := counterexOmega (pick j).1 ^ 2
    let b := counterexOmega (pick j).2 ^ 2
    have hab_ne : (counterexOmega j ^ 2 - a) * (counterexOmega j ^ 2 - b) ≠ 0 := by
      fin_cases j <;> exact mul_ne_zero
        (sub_ne_zero.mpr (counterexOmega_strictMono.injective.ne (by decide)))
        (sub_ne_zero.mpr (counterexOmega_strictMono.injective.ne (by decide)))
    have hzero : ∀ i : Fin 3, i ≠ j →
        (counterexOmega i ^ 2 - a) * (counterexOmega i ^ 2 - b) = 0 := fun i hij ↦ by
      fin_cases j <;> fin_cases i <;>
        first | exact absurd rfl hij | (dsimp [pick, a, b]; ring)
    have hcomb : (a * b) • eVec 0 + (-(a + b)) • Matrix.toEuclideanLin counterexVMat (eVec 0) +
        (1 : ℝ) • Matrix.toEuclideanLin (counterexVMat ^ 2) (eVec 0) =
        (counterexU j 0 * ((counterexOmega j ^ 2 - a) * (counterexOmega j ^ 2 - b))) • w j := by
      nth_rw 1 [he0_exp]; rw [hV1, hV2, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin 3,
          (a * b) • (counterexU i 0 • w i) +
            (-(a + b)) • ((counterexU i 0 * counterexOmega i ^ 2) • w i) +
            (1 : ℝ) • ((counterexU i 0 * (counterexOmega i ^ 2) ^ 2) • w i) =
          (counterexU i 0 * ((counterexOmega i ^ 2 - a) * (counterexOmega i ^ 2 - b))) • w i := by
        intro i
        rw [smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
        congr 1; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hzero i hij, mul_zero, zero_smul])
        (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    have hmem_comb := Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ (a * b) (by simpa using hVk_mem 0))
        (Submodule.smul_mem _ (-(a + b)) (by simpa using hVk_mem 1)))
      (Submodule.smul_mem _ (1 : ℝ) (hVk_mem 2))
    rw [hcomb] at hmem_comb
    let d := counterexU j 0 * ((counterexOmega j ^ 2 - a) * (counterexOmega j ^ 2 - b))
    have hcne : d ≠ 0 := mul_ne_zero (counterexU_col_zero j) hab_ne
    have hw' := Submodule.smul_mem _ d⁻¹ hmem_comb
    rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at hw'
  have hspan_all : ∀ x : CoordSpace 3, x ∈ mixingCoordSubspace counterexVMat := fun x ↦ by
    rw [hx_exp x]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw_mem j)
  exact ⟨hspan_all (qPart ψ), hspan_all (pPart ψ)⟩

private lemma counterexV_eig_perm :
    ∃ σ : Equiv.Perm (Fin 3), ∀ j : Fin 3, specEig counterexV (σ j) = counterexOmega j ^ 2 := by
  let f : Fin 3 → ℝ := specEig counterexV
  let g : Fin 3 → ℝ := fun j ↦ counterexOmega j ^ 2
  have hchar : counterexVMat.charpoly = (Matrix.diagonal g).charpoly := by
    dsimp [counterexVMat]
    rw [Matrix.charpoly_mul_comm (counterexU * Matrix.diagonal g) counterexU,
      ← Matrix.mul_assoc, counterexU_mul_self, Matrix.one_mul]
  have hprod : ∏ i : Fin 3, (Polynomial.X - Polynomial.C (f i)) =
      ∏ j : Fin 3, (Polynomial.X - Polynomial.C (g j)) := by
    have h1 := counterexV.2.isHermitian.charpoly_eq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [show counterexV.2.isHermitian.eigenvalues = f from
      funext fun i ↦ (specEig_def counterexV i).symm] at h1
    have h2 : (Matrix.diagonal g).charpoly =
        ∏ j : Fin 3, (Polynomial.X - Polynomial.C (g j)) := by
      simp [Matrix.charpoly_diagonal]
    rw [← h1]; dsimp [counterexV]; rw [hchar, h2]
  have hmem : ∀ j : Fin 3, ∃ k : Fin 3, f k = g j := fun j ↦ by
    have hev := congrArg (Polynomial.eval (g j)) hprod
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    have hrhs : ∏ i : Fin 3, (g j - g i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (g j))
    rw [hrhs, Finset.prod_eq_zero_iff] at hev
    obtain ⟨k, _, hk⟩ := hev; exact ⟨k, (sub_eq_zero.mp hk).symm⟩
  let φ : Fin 3 → Fin 3 := fun j ↦ Classical.choose (hmem j)
  have hφ : ∀ j : Fin 3, f (φ j) = g j := fun j ↦ Classical.choose_spec (hmem j)
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦
    counterexOmega_strictMono.injective (show g j₁ = g j₂ by rw [← hφ j₁, ← hφ j₂, h])
  exact ⟨Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩), hφ⟩

private lemma counterexV_in_Vind : counterexV ∈ Vind 3 := by
  rw [mem_Vind_iff]; refine ⟨counterexVMat_posDef, ?_⟩
  obtain ⟨σ, hσ⟩ := counterexV_eig_perm
  have hcomp :
      (fun j : Fin 3 ↦ counterexOmega j ^ 2) = counterexV.2.isHermitian.eigenvalues ∘ σ :=
    funext fun j ↦ by rw [← hσ j, specEig_def]; rfl
  have hli : LinearIndependent ℚ (fun j : Fin 3 ↦ counterexOmega j ^ 2) := by
    have heq :
        (fun j : Fin 3 ↦ counterexOmega j ^ 2) = ![1, Real.sqrt 2, (1 + counterexAlpha) ^ 2] := by
      ext j; fin_cases j <;> simp [counterexOmega, counterexAlpha_sq]
    rw [heq]; exact linearIndependent_counterex_eigs
  rw [hcomp] at hli; exact (linearIndependent_equiv σ).mp hli

/-- **Counterexample to literal Lemma 2 (2)** (see `README.md`):
there exist $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}$ (using `Vind` with $\mathbb{Q}$-linearly
independent eigenvalues $\omega_k^2$) and $\psi_0 \in \mathcal{M}_{1/2}$ such that the forward
orbit closure $\overline{\{e^{tA}\psi_0 : t \ge 0\}}$ is strictly smaller than the invariant
torus $T(r_1(\psi_0), r_2(\psi_0), r_3(\psi_0))$. -/
theorem exists_Vplus_inter_Vind_not_closure_eq_torus :
    ∃ (V : SymMatrix 3) (ψ₀ : PhaseSpace 3),
      V ∈ Vplus 3 ∩ Vind 3 ∧
      ψ₀ ∈ energySurface (V : Matrix (Fin 3) (Fin 3) ℝ) (1 / 2) ∧
      closure {hamFlow (V : Matrix (Fin 3) (Fin 3) ℝ) t ψ₀ | t ≥ 0} ≠
        invTorus V (action V ψ₀) := by
  obtain ⟨σ, hσ⟩ := counterexV_eig_perm
  have hVpos : counterexV ∈ posDefSet 3 := (mem_posDefSet_iff counterexV).mpr counterexVMat_posDef
  have hfreq : ∀ j : Fin 3, freq counterexV (σ j) = counterexOmega j := fun j ↦ by
    rw [freq_def, hσ j, Real.sqrt_sq (counterexOmega_pos j).le]
  let c : ℝ := 1 / Real.sqrt 3
  have hc_sq : c ^ 2 = 1 / 3 := by dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let ψ₀ : PhaseSpace 3 := c • (PVec counterexV (σ 0) + PVec counterexV (σ 1) +
    PVec counterexV (σ 2))
  let ψ₁ : PhaseSpace 3 := c • (PVec counterexV (σ 0) + PVec counterexV (σ 1) -
    PVec counterexV (σ 2))
  have hq0 : ∀ k : Fin 3, qTilde counterexV ψ₀ k = 0 := fun k ↦ by simp [ψ₀]
  have hp0 : ∀ j : Fin 3, pTilde counterexV ψ₀ (σ j) = c := fun j ↦ by
    fin_cases j <;> simp [ψ₀, σ.injective.eq_iff]
  have hq1 : ∀ k : Fin 3, qTilde counterexV ψ₁ k = 0 := fun k ↦ by simp [ψ₁]
  have hp1 : ∀ j : Fin 3, pTilde counterexV ψ₁ (σ j) = if j = 2 then -c else c := fun j ↦ by
    fin_cases j <;> simp [ψ₁, σ.injective.eq_iff]
  have hact0 : ∀ j : Fin 3, actionSq counterexV ψ₀ (σ j) = c ^ 2 := fun j ↦ by
    rw [actionSq_def, hq0, hp0 j]; ring
  have hact1 : ∀ j : Fin 3, actionSq counterexV ψ₁ (σ j) = c ^ 2 := fun j ↦ by
    rw [actionSq_def, hq1, hp1 j]; split_ifs <;> ring
  have hE0 : ψ₀ ∈ energySurface (counterexV : Matrix (Fin 3) (Fin 3) ℝ) (1 / 2) := by
    rw [mem_energySurface_iff, hamiltonian_eq_half_sum_actionSq,
      ← Equiv.sum_comp σ (fun k ↦ actionSq counterexV ψ₀ k)]
    simp only [hact0, hc_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hψ1_torus : ψ₁ ∈ invTorus counterexV (action counterexV ψ₀) := by
    rw [mem_invTorus_iff]
    intro k
    obtain ⟨j, rfl⟩ := σ.surjective k; rw [action_def, action_def, hact1 j, hact0 j]
  let w : Fin 3 → PhaseSpace 3 → ℂ := fun k ψ ↦ (pTilde counterexV ψ k : ℂ) +
    Complex.I * ((freq counterexV k * qTilde counterexV ψ k : ℝ) : ℂ)
  let Φ : PhaseSpace 3 → ℂ := fun ψ ↦ w (σ 0) ψ * w (σ 1) ψ - (c : ℂ) * w (σ 2) ψ
  have hw_cont : ∀ k, Continuous (w k) := fun k ↦
    (Complex.continuous_ofReal.comp (continuous_pTilde counterexV k)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_qTilde counterexV k))))
  have hΦ_cont : Continuous Φ :=
    ((hw_cont (σ 0)).mul (hw_cont (σ 1))).sub (continuous_const.mul (hw_cont (σ 2)))
  have hw_flow : ∀ k (t : ℝ),
      w k (hamFlow (counterexV : Matrix (Fin 3) (Fin 3) ℝ) t ψ₀) =
        Complex.exp (Complex.I * ((freq counterexV k * t : ℝ) : ℂ)) * w k ψ₀ := fun k t ↦ by
    dsimp [w]
    rw [qTilde_hamFlow hVpos, pTilde_hamFlow hVpos,
      mul_comm Complex.I ((freq counterexV k * t : ℝ) : ℂ), Complex.exp_ofReal_mul_I, hq0 k]
    have hωne : freq counterexV k ≠ 0 := (freq_pos hVpos k).ne'
    simp only [mul_zero, zero_add, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hωne]; ring
  have hΦ_orbit : ∀ t : ℝ,
      Φ (hamFlow (counterexV : Matrix (Fin 3) (Fin 3) ℝ) t ψ₀) = 0 := fun t ↦ by
    dsimp [Φ]
    rw [hw_flow (σ 0) t, hw_flow (σ 1) t, hw_flow (σ 2) t]
    have hw0 : w (σ 0) ψ₀ = (c : ℂ) := by simp [w, hq0, hp0 0]
    have hw1 : w (σ 1) ψ₀ = (c : ℂ) := by simp [w, hq0, hp0 1]
    have hw2 : w (σ 2) ψ₀ = (c : ℂ) := by simp [w, hq0, hp0 2]
    rw [hw0, hw1, hw2]
    have hres : freq counterexV (σ 0) + freq counterexV (σ 1) = freq counterexV (σ 2) := by
      rw [hfreq 0, hfreq 1, hfreq 2]; simp [counterexOmega]
    have hexp : Complex.exp (Complex.I * ((freq counterexV (σ 0) * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((freq counterexV (σ 1) * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((freq counterexV (σ 2) * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← hres]; congr 1; push_cast; ring
    calc
      Complex.exp (Complex.I * ((freq counterexV (σ 0) * t : ℝ) : ℂ)) * (c : ℂ) *
            (Complex.exp (Complex.I * ((freq counterexV (σ 1) * t : ℝ) : ℂ)) * (c : ℂ)) -
          (c : ℂ) * (Complex.exp (Complex.I * ((freq counterexV (σ 2) * t : ℝ) : ℂ)) * (c : ℂ))
        = (Complex.exp (Complex.I * ((freq counterexV (σ 0) * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((freq counterexV (σ 1) * t : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((freq counterexV (σ 2) * t : ℝ) : ℂ))) *
            ((c : ℂ) * (c : ℂ)) := by ring
      _ = 0 := by rw [hexp, sub_self, zero_mul]
  have hΦ_closure : ∀ φ ∈ closure {hamFlow (counterexV : Matrix (Fin 3) (Fin 3) ℝ) t ψ₀ | t ≥ 0},
      Φ φ = 0 := (isClosed_singleton.preimage hΦ_cont).closure_subset_iff.mpr
    (by rintro _ ⟨t, _, rfl⟩; exact hΦ_orbit t)
  have hΦ_ψ1 : Φ ψ₁ ≠ 0 := by
    have hw10 : w (σ 0) ψ₁ = (c : ℂ) := by simp [w, hq1, hp1 0]
    have hw11 : w (σ 1) ψ₁ = (c : ℂ) := by simp [w, hq1, hp1 1]
    have hw12 : w (σ 2) ψ₁ = -(c : ℂ) := by simp [w, hq1, hp1 2]
    dsimp [Φ]; rw [hw10, hw11, hw12]
    have hc2C : (c : ℂ) * (c : ℂ) = (1 / 3 : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hc_sq]; norm_num
    rw [show (c : ℂ) * (c : ℂ) - (c : ℂ) * -(c : ℂ) = 2 * ((c : ℂ) * (c : ℂ)) by ring, hc2C]
    norm_num
  refine ⟨counterexV, ψ₀, ⟨counterexV_in_Vplus, counterexV_in_Vind⟩, hE0, fun heq ↦ ?_⟩
  rw [← heq] at hψ1_torus; exact hΦ_ψ1 (hΦ_closure ψ₁ hψ1_torus)

end VindCounterexample

section SingleParticleN1

/-- Commutation identity `I e^{tA} = e^{-tA} I` for $N = 1$ (`main.tex:1558`). -/
theorem velFlip_hamFlow_N1 (V : Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ) (ψ : PhaseSpace 1) :
    velFlip (hamFlow V t ψ) = hamFlow V (-t) (velFlip ψ) := by
  let A : PhaseSpace 1 →L[ℝ] PhaseSpace 1 := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  have hcomm : velFlip.comp A = -(A.comp velFlip) := by
    ext φ x
    change (velFlip (A φ)) x = -(A (velFlip φ)) x
    simp only [A]
    cases x with
    | inl i =>
      have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [← qPart_apply, ← qPart_apply, qPart_velFlip, hamMatrix_toEuclideanCLM_apply,
        qPart_mkPhase, hamMatrix_toEuclideanCLM_apply, qPart_mkPhase, pPart_velFlip_apply]
      simp
    | inr i =>
      have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [← pPart_apply, ← pPart_apply, pPart_velFlip_apply, hamMatrix_toEuclideanCLM_apply,
        pPart_mkPhase, hamMatrix_toEuclideanCLM_apply, pPart_mkPhase, qPart_velFlip]
      simp
  let γ : ℝ → PhaseSpace 1 := fun s ↦ velFlip (hamFlow V (-s) ψ)
  have hγ : ∀ s : ℝ, HasDerivAt γ (A (γ s)) s := fun s ↦ by
    have hcomp := ((hasDerivAt_hamFlow V ψ (-s)).scomp s (hasDerivAt_id s).neg).congr_deriv (by
      simp only [neg_smul, one_smul]; rfl)
    refine (velFlip.hasFDerivAt.comp_hasDerivAt s hcomp).congr_deriv ?_
    have hc := congrArg (fun L : PhaseSpace 1 →L[ℝ] PhaseSpace 1 ↦ L (hamFlow V (-s) ψ)) hcomm
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at hc
    dsimp [γ]; rw [map_neg, hc, neg_neg]
  simpa [γ, neg_zero] using hamFlow_eq_of_hasDerivAt V hγ (-t)

private noncomputable def coordComplexN1 (V : SymMatrix 1) (ψ : PhaseSpace 1) : ℂ :=
  ((freq V 0 * qTilde V ψ 0 : ℝ) : ℂ) + ((pTilde V ψ 0 : ℝ) : ℂ) * Complex.I

private lemma norm_sq_coordComplexN1 {V : SymMatrix 1} (hV : V ∈ posDefSet 1) (ψ : PhaseSpace 1) :
    ‖coordComplexN1 V ψ‖ ^ 2 = 2 * hamiltonian (V : Matrix (Fin 1) (Fin 1) ℝ) ψ := by
  rw [hamiltonian_eq_half_sum_actionSq, Fin.sum_univ_one, ← Complex.normSq_eq_norm_sq,
    coordComplexN1, Complex.normSq_add_mul_I, actionSq_def, ← freq_sq hV 0]
  ring

private lemma coordComplexN1_injective {V : SymMatrix 1} (hV : V ∈ posDefSet 1) :
    Function.Injective (coordComplexN1 V) := by
  intro ψ₁ ψ₂ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [coordComplexN1, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self,
    add_zero, zero_add] at hre him
  have hq : qTilde V ψ₁ 0 = qTilde V ψ₂ 0 := mul_left_cancel₀ (freq_pos hV 0).ne' hre
  rw [phase_eq_sum_QVec_PVec V ψ₁, phase_eq_sum_QVec_PVec V ψ₂, Fin.sum_univ_one,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hq, him]

private lemma coordComplexN1_hamFlow {V : SymMatrix 1} (hV : V ∈ posDefSet 1) (s : ℝ)
    (ψ : PhaseSpace 1) :
    coordComplexN1 V (hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) s ψ) =
      Complex.exp (-(Complex.I * ((freq V 0 * s : ℝ) : ℂ))) * coordComplexN1 V ψ := by
  have hωne : freq V 0 ≠ 0 := (freq_pos hV 0).ne'
  dsimp [coordComplexN1]
  rw [qTilde_hamFlow hV, pTilde_hamFlow hV, Complex.exp_neg,
    mul_comm Complex.I ((freq V 0 * s : ℝ) : ℂ), Complex.exp_ofReal_mul_I]
  have hinv : ((Real.cos (freq V 0 * s) : ℂ) + (Real.sin (freq V 0 * s) : ℂ) * Complex.I)⁻¹ =
      (Real.cos (freq V 0 * s) : ℂ) - (Real.sin (freq V 0 * s) : ℂ) * Complex.I := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : (Real.cos (freq V 0 * s) : ℂ) ^ 2 + (Real.sin (freq V 0 * s) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (freq V 0 * s)
    linear_combination h1 - (Real.sin (freq V 0 * s) : ℂ) ^ 2 * Complex.I_sq
  rw [hinv]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
  field_simp [hωne]; ring_nf; rw [Complex.I_sq]; ring

/-- Complete rotation period $T_0 = 2\pi / \omega_1$ returns every state to itself for $N = 1$
(`main.tex:441-443`). -/
theorem hamFlow_period_N1 {V : SymMatrix 1} (hV : V ∈ posDefSet 1) (ψ : PhaseSpace 1) :
    hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / freq V 0) ψ = ψ := by
  apply coordComplexN1_injective hV
  rw [coordComplexN1_hamFlow hV, mul_div_cancel₀ _ (freq_pos hV 0).ne']
  have hexp : Complex.exp (-(Complex.I * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
    rw [Complex.exp_neg, show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I, inv_one]
  rw [hexp, one_mul]

/-- Half-period $T_0 / 2 = \pi / \omega_1$ maps every state $\psi$ to $-\psi$ for $N = 1$
(`main.tex:445`). -/
theorem hamFlow_half_period_N1 {V : SymMatrix 1} (hV : V ∈ posDefSet 1) (ψ : PhaseSpace 1) :
    hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) (Real.pi / freq V 0) ψ = -ψ := by
  apply coordComplexN1_injective hV
  rw [coordComplexN1_hamFlow hV, mul_div_cancel₀ _ (freq_pos hV 0).ne']
  have hexp : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp, neg_one_mul]
  simp only [coordComplexN1, qTilde_neg, pTilde_neg]; push_cast; ring

/-- Minimality of the first return time $T_0 = 2\pi / \omega_1$ for nonzero states at $N = 1$
(`main.tex:440-442`). -/
theorem hamFlow_minimal_period_N1 {V : SymMatrix 1} (hV : V ∈ posDefSet 1) {ψ : PhaseSpace 1}
    (hψ : ψ ≠ 0) {t : ℝ} (ht0 : 0 < t) (htT : t < 2 * Real.pi / freq V 0) :
    hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) t ψ ≠ ψ := by
  intro heq
  have h1 := congrArg (coordComplexN1 V) heq
  rw [coordComplexN1_hamFlow hV] at h1
  have hz : coordComplexN1 V ψ ≠ 0 := fun h0 ↦
    hψ (coordComplexN1_injective hV (by simpa [coordComplexN1] using h0))
  have hexp : Complex.exp (-(Complex.I * ((freq V 0 * t : ℝ) : ℂ))) = 1 :=
    mul_right_cancel₀ hz (by simpa using h1)
  have hpos : Complex.exp (((freq V 0 * t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [mul_comm ((freq V 0 * t : ℝ) : ℂ) Complex.I]
    exact inv_eq_one.mp (by simpa [Complex.exp_neg] using hexp)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpos
  have hkR : freq V 0 * t = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_inj.mp
    (mul_right_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring))
  have hωpos : 0 < freq V 0 := freq_pos hV 0
  have hlo : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hhi : (k : ℝ) < 1 := by
    have hlt : freq V 0 * t < 2 * Real.pi := by rwa [← lt_div_iff₀' hωpos]
    nlinarith [Real.pi_pos]
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hlo
  have hk1 : k < 1 := by exact_mod_cast hhi
  omega

/-- **Proposition 1** (`main.tex:449-458, 1554-1573`): for $N = 1$, positive-definite
$V \in \mathbf{V}$, $h > 0$, $\psi, \psi' \in \mathcal{M}_h$, and $t \ge T_0 = 2\pi / \omega_1$,
there exists $0 < t_1 < T_0$ with $0 < t - t_1$ such that
$e^{A(t - t_1)} I e^{A t_1} \psi = \psi'$. -/
theorem N1_single_particle_controllability {V : SymMatrix 1} (hV : V ∈ posDefSet 1) {h : ℝ}
    (hh : 0 < h) {ψ ψ' : PhaseSpace 1}
    (hψ : ψ ∈ energySurface (V : Matrix (Fin 1) (Fin 1) ℝ) h)
    (hψ' : ψ' ∈ energySurface (V : Matrix (Fin 1) (Fin 1) ℝ) h)
    {t : ℝ} (ht : 2 * Real.pi / freq V 0 ≤ t) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < 2 * Real.pi / freq V 0 ∧ 0 < t - t₁ ∧
      hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) (t - t₁)
        (velFlip (hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) t₁ ψ)) = ψ' := by
  have hωpos : 0 < freq V 0 := freq_pos hV 0
  have hωne : freq V 0 ≠ 0 := hωpos.ne'
  let T₀ : ℝ := 2 * Real.pi / freq V 0
  have hT₀_pos : 0 < T₀ := by positivity
  have hnorm_Iψ : ‖coordComplexN1 V (velFlip ψ)‖ ^ 2 = 2 * h := by
    rw [norm_sq_coordComplexN1 hV, hamiltonian_velFlip, (mem_energySurface_iff _ _ _).mp hψ]
  have hnorm_ψ' : ‖coordComplexN1 V ψ'‖ ^ 2 = 2 * h := by
    rw [norm_sq_coordComplexN1 hV, (mem_energySurface_iff _ _ _).mp hψ']
  have hzI_ne : coordComplexN1 V (velFlip ψ) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_Iψ; linarith
  have hz'_ne : coordComplexN1 V ψ' ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_ψ'; linarith
  let u₀ : ℂ := coordComplexN1 V (velFlip ψ) / coordComplexN1 V ψ'
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hnorm_eq : ‖coordComplexN1 V (velFlip ψ)‖ = ‖coordComplexN1 V ψ'‖ := by
      nlinarith [norm_nonneg (coordComplexN1 V (velFlip ψ)), norm_nonneg (coordComplexN1 V ψ')]
    rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hz'_ne)]
  let u : Circle := ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
  let θ : ℝ := Complex.arg u₀
  have hu_exp : Complex.exp (Complex.I * (θ : ℂ)) = u₀ := by
    have hcoe := congrArg Subtype.val (Circle.exp_arg u)
    rw [Circle.coe_exp] at hcoe; simpa [u, θ, mul_comm] using hcoe
  let r₀ : ℝ := t - θ / freq V 0
  let k : ℤ := Int.ceil (r₀ / T₀) - 1
  let t₁ : ℝ := (r₀ - (k : ℝ) * T₀) / 2
  have hk_lo : (k : ℝ) < r₀ / T₀ := by
    dsimp [k]; push_cast; linarith [Int.ceil_lt_add_one (r₀ / T₀)]
  have hk_hi : r₀ / T₀ ≤ (k : ℝ) + 1 := by
    dsimp [k]; push_cast; linarith [Int.le_ceil (r₀ / T₀)]
  have ht₁_pos : 0 < t₁ := by
    have hlt := (lt_div_iff₀ hT₀_pos).mp hk_lo; dsimp [t₁]; linarith
  have ht₁_lt : t₁ < T₀ := by
    have hle := (div_le_iff₀ hT₀_pos).mp hk_hi; dsimp [t₁]; linarith
  refine ⟨t₁, ht₁_pos, ht₁_lt, sub_pos.mpr (ht₁_lt.trans_le ht), ?_⟩
  rw [velFlip_hamFlow_N1]
  have hcomp := congrArg (fun L : PhaseSpace 1 →L[ℝ] PhaseSpace 1 ↦ L (velFlip ψ))
    (hamFlow_add (V : Matrix (Fin 1) (Fin 1) ℝ) (t - t₁) (-t₁))
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [← hcomp]; apply coordComplexN1_injective hV; rw [coordComplexN1_hamFlow hV]
  have hang : freq V 0 * (t - t₁ + -t₁) = θ + (k : ℝ) * (2 * Real.pi) := by
    have h2t : 2 * t₁ = t - θ / freq V 0 - (k : ℝ) * (2 * Real.pi / freq V 0) := by
      dsimp [t₁, r₀, T₀]; ring
    calc freq V 0 * (t - t₁ + -t₁) = freq V 0 * (t - 2 * t₁) := by ring
      _ = freq V 0 * (θ / freq V 0 + (k : ℝ) * (2 * Real.pi / freq V 0)) := by rw [h2t]; ring
      _ = θ + (k : ℝ) * (2 * Real.pi) := by field_simp [hωne]
  rw [hang]
  have hexp : Complex.exp (-(Complex.I * ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) = u₀⁻¹ := by
    rw [Complex.exp_neg]; congr 1; push_cast
    rw [mul_add, Complex.exp_add, hu_exp, mul_comm Complex.I ((k : ℂ) * (2 * Real.pi)),
      mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]; dsimp [u₀]; field_simp [hzI_ne, hz'_ne]

/-- Exact period specialization $t = T_0$ of Proposition 1 (`main.tex:449-458`). -/
theorem N1_single_particle_controllability_period {V : SymMatrix 1} (hV : V ∈ posDefSet 1)
    {h : ℝ} (hh : 0 < h) {ψ ψ' : PhaseSpace 1}
    (hψ : ψ ∈ energySurface (V : Matrix (Fin 1) (Fin 1) ℝ) h)
    (hψ' : ψ' ∈ energySurface (V : Matrix (Fin 1) (Fin 1) ℝ) h) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < 2 * Real.pi / freq V 0 ∧ 0 < 2 * Real.pi / freq V 0 - t₁ ∧
      hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / freq V 0 - t₁)
        (velFlip (hamFlow (V : Matrix (Fin 1) (Fin 1) ℝ) t₁ ψ)) = ψ' :=
  N1_single_particle_controllability hV hh hψ hψ' le_rfl

end SingleParticleN1

end

end Papers.arxiv_1503_04531
