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
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Dominant Eigenspaces and Adapted Cocycle Localization (Lemma 4)

Section 2 (Lemma 4, lines 155–167) of `arXiv:1506.03692v1` (*Some
monoids of Pisot matrices* by Artur Avila and Vincent Delecroix):
1. **Dominant Eigenspaces & Jordan Blocks**: `dominantJordanBlockSize` (connected to
   `Module.End.JordanChainBasis`), `complexDominantEigenspace`, and `dominantEigenspace`.
2. **Adapted Cocycle Localization**: `exists_basis_dominantEigenspace_mem_cocycleDomain` and
   `exists_basis_dominantEigenspace_mem_cocycleDomain_sl`.

## Main declarations

* `isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot`,
  `exists_isDominantEigenvalue`, `mapsTo_sub_smul_maxGenEigenspace`,
  `nilpotentPartMaxGenEigenspace`, `dominantJordanBlockSize`,
  `range_pow_pred_eq_span_jordanChainBasis`,
  `range_nilpotentPartMaxGenEigenspace_pow_eq_span_jordanChainBasis`,
  `complexDominantEigenspace`, `dominantEigenspace`.
* `exists_basis_dominantEigenspace_mem_cocycleDomain`,
  `exists_basis_dominantEigenspace_mem_cocycleDomain_sl`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 2 (Lemma 4, lines 155–167).
-/

public section

namespace Papers.arxiv_1506_03692

open Filter Matrix Polynomial Set Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.Operator

/-! ### 2. Dominant Jordan blocks and the dominant eigenspace -/

section DominantEigenspace

/-- A complex scalar `μ` is a dominant eigenvalue of `A : Matrix (Fin d) (Fin d) ℝ` if and only if
`μ ∈ spectrum ℂ (A.map Complex.ofReal)` and `‖μ‖ = perronRoot A`. -/
@[simp] theorem isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℂ} :
    IsDominantEigenvalue A μ ↔
      μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧ ‖μ‖ = perronRoot A := by
  let _ : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
  rw [isDominantEigenvalue_iff]
  have hhd_of_mem : ∀ {z : ℂ}, z ∈ spectrum ℂ (A.map Complex.ofReal) → 0 < d := fun {z} hz ↦ by
    by_contra hd0; obtain rfl : d = 0 := by omega
    have hspec := mem_spectrum_iff_isRoot_charpoly.mp hz
    rw [Polynomial.eq_one_of_monic_natDegree_zero (A.map Complex.ofReal).charpoly_monic (by simp)]
      at hspec
    simp [Polynomial.IsRoot] at hspec
  have hle_ρ : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), ‖z‖ ≤ perronRoot A := fun z hz ↦ by
    have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (hhd_of_mem hz)
    have h1 : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)) ↦ (‖k‖₊ : ENNReal))
        z hz
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp h1
  refine ⟨fun ⟨hμ, hmax⟩ ↦ ⟨hμ, ?_⟩,
    fun ⟨hμ, hnorm⟩ ↦ ⟨hμ, fun z hz ↦ (hle_ρ z hz).trans_eq hnorm.symm⟩⟩
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (hhd_of_mem hμ)
  refine le_antisymm (hle_ρ μ hμ) ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg μ)).mp ?_)
  rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectralRadius_eq_of_unital]
  exact iSup₂_le fun z hz ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hmax z hz)

/-- Every real matrix on `Fin d` (`d ≥ 1`) admits at least one complex dominant eigenvalue. -/
theorem exists_isDominantEigenvalue {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ μ : ℂ, IsDominantEigenvalue A μ := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (A.map Complex.ofReal))
  have hμ₀_spec : μ₀ ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rwa [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  let S : Finset ℂ := (A.map Complex.ofReal).charpoly.roots.toFinset
  have hmemS : ∀ z, z ∈ S ↔ z ∈ spectrum ℂ (A.map Complex.ofReal) := fun z ↦ by
    rw [Multiset.mem_toFinset, mem_roots (A.map Complex.ofReal).charpoly_monic.ne_zero,
      mem_spectrum_iff_isRoot_charpoly]
  obtain ⟨μ, hμS, hmax⟩ := S.exists_max_image (fun z : ℂ ↦ ‖z‖) ⟨μ₀, (hmemS μ₀).mpr hμ₀_spec⟩
  exact ⟨μ, isDominantEigenvalue_iff.mpr ⟨(hmemS μ).mp hμS, fun z hz ↦ hmax z ((hmemS z).mpr hz)⟩⟩

/-- `(toLin' (A.map Complex.ofReal) - μ • 1)` preserves the generalized `μ`-eigenspace. -/
theorem mapsTo_sub_smul_maxGenEigenspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    Set.MapsTo ((Matrix.toLin' (A.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
        μ • (1 : Module.End ℂ (Fin d → ℂ)))
      (Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ : Set (Fin d → ℂ))
      (Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ : Set (Fin d → ℂ)) := by
  rw [show μ • (1 : Module.End ℂ (Fin d → ℂ)) = algebraMap ℂ (Module.End ℂ (Fin d → ℂ)) μ from
    (Algebra.algebraMap_eq_smul_one μ).symm]
  exact Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes _ μ) μ

/-- The nilpotent endomorphism `(f_ℂ - μ • 1)|_{W_μ}` on the generalized `μ`-eigenspace
`W_μ = Module.End.maxGenEigenspace (toLin' (A.map Complex.ofReal)) μ`. -/
noncomputable def nilpotentPartMaxGenEigenspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    Module.End ℂ (Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ) :=
  ((Matrix.toLin' (A.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
    μ • (1 : Module.End ℂ (Fin d → ℂ))).restrict (mapsTo_sub_smul_maxGenEigenspace A μ)
theorem nilpotentPartMaxGenEigenspace_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    nilpotentPartMaxGenEigenspace A μ =
      ((Matrix.toLin' (A.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
        μ • (1 : Module.End ℂ (Fin d → ℂ))).restrict
          (mapsTo_sub_smul_maxGenEigenspace A μ) := by rfl
@[simp, grind =] theorem coe_nilpotentPartMaxGenEigenspace_apply {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ)
    (w : Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    (nilpotentPartMaxGenEigenspace A μ w : Fin d → ℂ) =
      ((Matrix.toLin' (A.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
        μ • (1 : Module.End ℂ (Fin d → ℂ))) w.1 := by rfl
@[simp] theorem coe_nilpotentPartMaxGenEigenspace_pow_apply {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) (m : ℕ)
    (w : Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ((nilpotentPartMaxGenEigenspace A μ ^ m) w : Fin d → ℂ) =
      (((Matrix.toLin' (A.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
        μ • (1 : Module.End ℂ (Fin d → ℂ))) ^ m) w.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change (nilpotentPartMaxGenEigenspace A μ ((nilpotentPartMaxGenEigenspace A μ ^ m) w) :
        Fin d → ℂ) =
      ((Matrix.toLin' (A.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
        μ • (1 : Module.End ℂ (Fin d → ℂ)))
        ((((Matrix.toLin' (A.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
          μ • (1 : Module.End ℂ (Fin d → ℂ))) ^ m) w.1)
    rw [coe_nilpotentPartMaxGenEigenspace_apply, ih]

theorem nilpotentPartMaxGenEigenspace_pow_dim_eq_zero {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    nilpotentPartMaxGenEigenspace A μ ^ d = 0 := by
  refine LinearMap.ext fun w ↦ Subtype.ext ?_
  rw [coe_nilpotentPartMaxGenEigenspace_pow_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  obtain ⟨v, hv⟩ := w
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank (K := ℂ) (V := Fin d → ℂ),
    Module.finrank_fin_fun] at hv
  exact Module.End.mem_genEigenspace_nat.mp hv

/-- `nilpotentPartMaxGenEigenspace A μ` is nilpotent. -/
theorem isNilpotent_nilpotentPartMaxGenEigenspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : ℂ) : IsNilpotent (nilpotentPartMaxGenEigenspace A μ) :=
  ⟨d, nilpotentPartMaxGenEigenspace_pow_dim_eq_zero A μ⟩

/-- Maximal size `k` of a Jordan block associated with a complex dominant eigenvalue of `A` (`0`
when `d = 0`). -/
noncomputable def dominantJordanBlockSize {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
    nilpotentPartMaxGenEigenspace A μ ^ (k - 1) ≠ 0}
theorem dominantJordanBlockSize_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    dominantJordanBlockSize A =
      sSup {k : ℕ | 1 ≤ k ∧ ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
        nilpotentPartMaxGenEigenspace A μ ^ (k - 1) ≠ 0} := by rfl

private lemma le_dim_of_mem_dominantJordanBlockSize_set {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ} (hk : k ∈ {k : ℕ | 1 ≤ k ∧ ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
      nilpotentPartMaxGenEigenspace A μ ^ (k - 1) ≠ 0}) : k ≤ d := by
  rcases hk with ⟨_, μ, _, hne⟩
  by_contra hgt; obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show d ≤ k - 1 by omega)
  rw [hr, pow_add, nilpotentPartMaxGenEigenspace_pow_dim_eq_zero, zero_mul] at hne; exact hne rfl

private lemma bddAbove_dominantJordanBlockSize_set {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove {k : ℕ | 1 ≤ k ∧ ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
      nilpotentPartMaxGenEigenspace A μ ^ (k - 1) ≠ 0} :=
  ⟨d, fun _ hk ↦ le_dim_of_mem_dominantJordanBlockSize_set hk⟩

@[simp] theorem dominantJordanBlockSize_of_eq_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    dominantJordanBlockSize A = 0 := by
  rw [dominantJordanBlockSize_def]
  have hemp : {k : ℕ | 1 ≤ k ∧ ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
      nilpotentPartMaxGenEigenspace A μ ^ (k - 1) ≠ 0} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ μ hdom _
    have hroot := mem_spectrum_iff_isRoot_charpoly.mp (isDominantEigenvalue_iff.mp hdom).1
    rw [Polynomial.eq_one_of_monic_natDegree_zero (A.map Complex.ofReal).charpoly_monic (by simp)]
      at hroot
    simp [Polynomial.IsRoot] at hroot
  rw [hemp]; simp

/-- Every real matrix on `Fin d` (`d ≥ 1`) has `1 ≤ dominantJordanBlockSize A`. -/
theorem one_le_dominantJordanBlockSize {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ dominantJordanBlockSize A := by
  obtain ⟨μ, hμ⟩ := exists_isDominantEigenvalue A
  have hspec := (isDominantEigenvalue_iff.mp hμ).1
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hspec
  obtain ⟨v, hv⟩ := hspec.exists_hasEigenvector
  have hvW : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ :=
    Module.End.eigenspace_le_maxGenEigenspace hv.1
  have hne0 : nilpotentPartMaxGenEigenspace A μ ^ 0 ≠ 0 := fun h0 ↦ hv.2 (by
    simpa only [pow_zero, one_apply_eq_self, LinearMap.zero_apply, ZeroMemClass.coe_zero] using
      congrArg Subtype.val (LinearMap.congr_fun h0 ⟨v, hvW⟩))
  exact le_csSup (bddAbove_dominantJordanBlockSize_set A) ⟨le_rfl, μ, hμ, hne0⟩

/-- `dominantJordanBlockSize A` never exceeds the ambient dimension `d`. -/
theorem dominantJordanBlockSize_le_dim {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    dominantJordanBlockSize A ≤ d := by
  rw [dominantJordanBlockSize_def]
  rcases {k : ℕ | 1 ≤ k ∧ ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
      nilpotentPartMaxGenEigenspace A μ ^ (k - 1) ≠ 0}.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp
  · exact csSup_le hne fun _ hk ↦ le_dim_of_mem_dominantJordanBlockSize_set hk

/-- For `d ≥ 1`, some dominant eigenvalue `μ` achieves
`(N_μ) ^ (dominantJordanBlockSize A - 1) ≠ 0`. -/
theorem exists_pow_pred_dominantJordanBlockSize_ne_zero {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
      nilpotentPartMaxGenEigenspace A μ ^ (dominantJordanBlockSize A - 1) ≠ 0 := by
  set S := {k : ℕ | 1 ≤ k ∧ ∃ μ : ℂ, IsDominantEigenvalue A μ ∧
    nilpotentPartMaxGenEigenspace A μ ^ (k - 1) ≠ 0} with hS
  have h1 : 1 ≤ dominantJordanBlockSize A := one_le_dominantJordanBlockSize A
  have hne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [dominantJordanBlockSize_def, ← hS, hemp] at h1; simp at h1
  exact (Nat.sSup_mem hne (bddAbove_dominantJordanBlockSize_set A)).2

/-- For every dominant eigenvalue `μ` of `A`, `(N_μ) ^ dominantJordanBlockSize A = 0`. -/
theorem nilpotentPartMaxGenEigenspace_pow_dominantJordanBlockSize_eq_zero {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {μ : ℂ} (hμ : IsDominantEigenvalue A μ) :
    nilpotentPartMaxGenEigenspace A μ ^ dominantJordanBlockSize A = 0 := by
  by_contra hne
  have hk_lt : dominantJordanBlockSize A + 1 ≤ dominantJordanBlockSize A :=
    le_csSup (bddAbove_dominantJordanBlockSize_set A) ⟨by omega, μ, hμ, by simpa using hne⟩
  omega

/-- **Bottom-eigenvector span for Jordan-chain bases**: for any `JordanChainBasis` `c` of `N` with
all chain lengths `≤ k` (`1 ≤ k`), `LinearMap.range (N ^ (k - 1))` equals the span of the bottom
vectors `(N ^ (k - 1)) (c.head i)` of the chains of maximal length `k`. -/
theorem range_pow_pred_eq_span_jordanChainBasis {K W ι : Type*} [Semiring K] [AddCommMonoid W]
    [Module K W] {N : Module.End K W} (c : N.JordanChainBasis ι) {k : ℕ} (hk : 1 ≤ k)
    (hlen : ∀ i : ι, c.len i ≤ k) :
    LinearMap.range (N ^ (k - 1)) =
      Submodule.span K (Set.range fun i : {i : ι // c.len i = k} ↦ (N ^ (k - 1)) (c.head i.1)) := by
  rw [c.range_pow (k - 1)]; congr 1; ext x; constructor
  · rintro ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩
    have hli := hlen i; exact ⟨⟨i, by omega⟩, by simp [show j = 0 by omega]⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨⟨i, ⟨0, by omega⟩⟩, by simp⟩

/-- For any dominant eigenvalue `μ` of `A` (`d ≥ 1`) and any `JordanChainBasis` `c` of
`nilpotentPartMaxGenEigenspace A μ`,
`LinearMap.range (N_μ ^ (dominantJordanBlockSize A - 1))` is spanned by the bottom eigenvectors of
the chains of length `dominantJordanBlockSize A`. -/
theorem range_nilpotentPartMaxGenEigenspace_pow_eq_span_jordanChainBasis {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) {μ : ℂ} (hμ : IsDominantEigenvalue A μ) {ι : Type*}
    (c : (nilpotentPartMaxGenEigenspace A μ).JordanChainBasis ι) :
    LinearMap.range (nilpotentPartMaxGenEigenspace A μ ^ (dominantJordanBlockSize A - 1)) =
      Submodule.span ℂ (Set.range fun i : {i : ι // c.len i = dominantJordanBlockSize A} ↦
        (nilpotentPartMaxGenEigenspace A μ ^ (dominantJordanBlockSize A - 1)) (c.head i.1)) := by
  refine range_pow_pred_eq_span_jordanChainBasis c (one_le_dominantJordanBlockSize A) fun i ↦ ?_
  by_contra hlt; push Not at hlt
  have hzero := LinearMap.congr_fun
    (nilpotentPartMaxGenEigenspace_pow_dominantJordanBlockSize_eq_zero A hμ) (c.head i)
  rw [LinearMap.zero_apply, ← c.basis_apply ⟨i, ⟨dominantJordanBlockSize A, hlt⟩⟩] at hzero
  exact (c.basis.ne_zero _) hzero

/-- The *complex dominant eigenspace* `⨁_{‖μ‖ = λ} W_μ.subtype '' range (N_μ ^ (k - 1))` spanned by
the eigenvectors of all Jordan blocks of maximal size `k = dominantJordanBlockSize A` associated
with dominant eigenvalues of `A`. -/
noncomputable def complexDominantEigenspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℂ (Fin d → ℂ) :=
  ⨆ μ ∈ {z ∈ spectrum ℂ (A.map Complex.ofReal) | ‖z‖ = perronRoot A},
    Submodule.map (Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ).subtype
      (LinearMap.range (nilpotentPartMaxGenEigenspace A μ ^ (dominantJordanBlockSize A - 1)))
theorem complexDominantEigenspace_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    complexDominantEigenspace A =
      ⨆ μ ∈ {z ∈ spectrum ℂ (A.map Complex.ofReal) | ‖z‖ = perronRoot A},
        Submodule.map (Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ).subtype
          (LinearMap.range
            (nilpotentPartMaxGenEigenspace A μ ^ (dominantJordanBlockSize A - 1))) := by rfl
theorem complexDominantEigenspace_eq_biSup_isDominantEigenvalue {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    complexDominantEigenspace A =
      ⨆ (μ : ℂ) (_ : IsDominantEigenvalue A μ),
        Submodule.map (Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) μ).subtype
          (LinearMap.range
            (nilpotentPartMaxGenEigenspace A μ ^ (dominantJordanBlockSize A - 1))) := by
  rw [complexDominantEigenspace_def]
  refine iSup_congr fun μ ↦ ?_
  by_cases h : IsDominantEigenvalue A μ
  · have hmem := isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot.mp h
    simp [h, hmem]
  · have hnmem : ¬(μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧ ‖μ‖ = perronRoot A) := by
      rwa [← isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot]
    simp [h, hnmem]

/-- The *real dominant eigenspace* `ℝ^d ∩ complexDominantEigenspace A` of a real `d × d` matrix `A`,
defined as the preimage of `complexDominantEigenspace A` under `ℝ^d ↪ ℂ^d`. -/
noncomputable def dominantEigenspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Fin d → ℝ) :=
  ((complexDominantEigenspace A).restrictScalars ℝ).comap
    ({ toFun := fun u i ↦ (u i : ℂ)
       map_add' := fun u v ↦ by ext i; simp
       map_smul' := fun c u ↦ by ext i; simp } : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ))
theorem dominantEigenspace_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    dominantEigenspace A =
      ((complexDominantEigenspace A).restrictScalars ℝ).comap
        ({ toFun := fun u i ↦ (u i : ℂ)
           map_add' := fun u v ↦ by ext i; simp
           map_smul' := fun c u ↦ by ext i; simp } : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ)) := by rfl
@[simp, grind =] theorem mem_dominantEigenspace_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {u : Fin d → ℝ} :
    u ∈ dominantEigenspace A ↔ (fun i ↦ (u i : ℂ)) ∈ complexDominantEigenspace A := by rfl

end DominantEigenspace


/-! ### 3. Adapted cocycle localization of the dominant eigenspace (Lemma 4) -/


private lemma pow_map_glInt {d : ℕ} (g : GL (Fin d) ℤ) (r : ℕ) :
    ((g ^ r : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) =
      ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one]
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  | succ r ih => rw [pow_succ, pow_succ, Units.val_mul, ← ih]; ext a b; simp [Matrix.mul_apply]

section DominantEigenspaceLocalization
private lemma toLin'_map_ofReal_pow_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (v : Fin d → ℂ) :
    (((Matrix.toLin' (B.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) ^ r) v) =
      ((B ^ r).map Complex.ofReal) *ᵥ v := by
  induction r generalizing v with
  | zero =>
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal = 1 := by
      ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
    simp [h1]
  | succ r ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      pow_succ']
    congr 1; ext a b; simp [Matrix.mul_apply]

private lemma tendsto_finset_sum_nhds {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds (x := (0 : E)) (f := l)
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma perronRoot_pos_of_glInt {d : ℕ} [NeZero d] (g : GL (Fin d) ℤ) :
    0 < Matrix.perronRoot ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) := by
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  obtain ⟨μ, hμ⟩ := exists_isDominantEigenvalue M
  obtain ⟨hspec, hnorm⟩ :=
    isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot.mp hμ
  rw [← hnorm, norm_pos_iff]; intro h0; subst h0
  have hmem : (0 : ℂ) ∈ (M.map Complex.ofReal).charpoly.roots :=
    (Polynomial.mem_roots (M.map Complex.ofReal).charpoly_monic.ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec)
  have hdet0 : (M.map Complex.ofReal).det = 0 := by
    rw [Matrix.det_eq_prod_roots_charpoly, Multiset.prod_eq_zero hmem]
  have hdet_eq : (M.map Complex.ofReal).det = ((g : Matrix (Fin d) (Fin d) ℤ).det : ℂ) := by
    rw [show M.map Complex.ofReal = (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ) by
      ext i j; simp [M]]
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_det (Int.castRingHom ℂ) (g : Matrix (Fin d) (Fin d) ℤ)).symm
  have habs : |(g : Matrix (Fin d) (Fin d) ℤ).det| = 1 :=
    Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hz0 : (g : Matrix (Fin d) (Fin d) ℤ).det = 0 := Int.cast_eq_zero.mp (hdet_eq ▸ hdet0)
  simp [hz0] at habs

private lemma exists_phase_align_seq {ι : Type*} [Finite ι] (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (B : ℕ) :
    ∃ q : ℕ → ℕ, (∀ l, l + B ≤ q l) ∧ ∀ i : ι, Tendsto (fun l ↦ (u i) ^ (q l)) atTop (𝓝 1) := by
  cases nonempty_fintype ι
  let z : ℕ → ι → ℂ := fun n i ↦ (u i) ^ n
  have hz_ball : ∀ n, z n ∈ Metric.closedBall (0 : ι → ℂ) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [norm_pow, hu i, one_pow]
  obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := 1)) hz_ball
  let ψ : ℕ → ℕ := Nat.rec 0 fun l prev ↦ φ prev + l + B + 1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun l ↦ by
    have hle : ψ l ≤ φ (ψ l) := hφ_mono.id_le (ψ l)
    change ψ l < φ (ψ l) + l + B + 1; omega
  let s : ℕ → ℕ := fun l ↦ φ (ψ l)
  have hs_gap : ∀ l, s l + (l + B) ≤ s (l + 1) := fun l ↦ by
    have hle : φ (ψ l) + l + B + 1 ≤ φ (φ (ψ l) + l + B + 1) :=
      hφ_mono.id_le (φ (ψ l) + l + B + 1)
    change φ (ψ l) + (l + B) ≤ φ (φ (ψ l) + l + B + 1); omega
  refine ⟨fun l ↦ s (l + 1) - s l, fun l ↦ by dsimp only; have := hs_gap l; omega, fun i ↦ ?_⟩
  have hsl_lim : Tendsto (fun l ↦ (u i) ^ (s l)) atTop (𝓝 (x i)) :=
    (tendsto_pi_nhds.mp (hφ_lim.comp hψ_mono.tendsto_atTop)) i
  have hsl1_lim : Tendsto (fun l ↦ (u i) ^ (s (l + 1))) atTop (𝓝 (x i)) :=
    hsl_lim.comp (tendsto_add_atTop_nat 1)
  have hxi_norm : ‖x i‖ = 1 := tendsto_nhds_unique hsl_lim.norm (by simp [hu i])
  have hxi_ne : x i ≠ 0 := fun h0 ↦ by simp [h0] at hxi_norm
  have hdiv := hsl1_lim.div hsl_lim hxi_ne; rw [div_self hxi_ne] at hdiv
  refine hdiv.congr fun l ↦ ?_
  have hadd : (s (l + 1) - s l) + s l = s (l + 1) := Nat.sub_add_cancel (by have := hs_gap l; omega)
  have hui_ne : (u i) ^ (s l) ≠ 0 := pow_ne_zero _ fun h0 ↦ by have := hu i; simp [h0] at this
  calc (u i) ^ (s (l + 1)) / (u i) ^ (s l)
      = (u i) ^ ((s (l + 1) - s l) + s l) / (u i) ^ (s l) := by rw [hadd]
    _ = (u i) ^ (s (l + 1) - s l) * (u i) ^ (s l) / (u i) ^ (s l) := by rw [pow_add]
    _ = (u i) ^ (s (l + 1) - s l) := mul_div_cancel_right₀ _ hui_ne

private lemma choose_le_pow (n j : ℕ) : n.choose j ≤ n ^ j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => simp
    | succ n =>
      exact (Nat.choose_succ_right_eq (n + 1) j ▸
        Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans
        ((Nat.mul_le_mul (ih (n + 1)) (Nat.sub_le _ _)).trans_eq (pow_succ (n + 1) j).symm)

private lemma choose_mono_initial {n k : ℕ} (hn : 2 * k ≤ n) :
    ∀ {a b : ℕ}, a ≤ b → b + 1 ≤ k → n.choose a ≤ n.choose b := by
  intro a b hab hbk
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (by omega) (by omega)).trans (Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos b))
      rw [Nat.choose_succ_right_eq n b]; exact Nat.mul_le_mul_left _ (by omega)

private lemma choose_ratio_tendsto_zero {m : ℕ → ℕ} {k j : ℕ} (hj : j < k - 1)
    (hm : ∀ l, l + 2 * k + 1 ≤ m l) :
    Tendsto (fun l ↦ ((m l).choose j : ℝ) / ((m l).choose (k - 1) : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun l ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat ((k - 1 : ℕ) : ℝ)).comp (tendsto_add_atTop_nat 1))
  have hml := hm l
  have hmono : (m l).choose j ≤ (m l).choose (k - 2) :=
    choose_mono_initial (k := k) (by omega) (by omega) (by omega)
  have hstep := Nat.choose_succ_right_eq (m l) (k - 2)
  rw [show k - 2 + 1 = k - 1 by omega] at hstep
  have hbound_real : ((m l).choose j : ℝ) * ((l + 1 : ℕ) : ℝ) ≤
      ((m l).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul hmono (by omega : l + 1 ≤ m l - (k - 2))).trans_eq hstep.symm
  have hpos_ch : (0 : ℝ) < ((m l).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m l)
  rw [Function.comp_apply, div_le_div_iff₀ hpos_ch (by positivity)]; linarith

private lemma subdominant_coeff_tendsto_zero {d k j : ℕ} {q : ℕ → ℕ} {lam : ℝ} {μ : ℂ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (hjd : j < d) (hq : ∀ l, l + (2 * d + 1) ≤ q l)
    (hlam : 0 < lam) (hμ_lt : ‖μ‖ < lam) :
    Tendsto (fun l ↦
      ((((q l + (k - 1)).choose (k - 1) : ℝ) * lam ^ (q l))⁻¹ : ℂ) *
        ((q l + (k - 1)).choose j : ℂ) * μ ^ (q l + (k - 1) - j)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let r : ℝ := ‖μ‖ / lam
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg μ) hlam.le
  have hr1 : r < 1 := (div_lt_one hlam).mpr hμ_lt
  let p : ℕ → ℕ := fun l ↦ q l + (k - 1) - d
  have hp_atTop : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun l ↦ by have := hq l; change l ≤ q l + (k - 1) - d; omega) tendsto_id
  let C : ℝ := (2 : ℝ) ^ d * lam ^ (k - 1) / lam ^ j
  have hlim0 : Tendsto (fun l ↦ C * ((p l : ℝ) ^ d * r ^ (p l))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one d hr0 hr1).comp hp_atTop).const_mul C
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hlim0
  have hql := hq l; set n := q l + (k - 1)
  have hch_ge1 : (1 : ℝ) ≤ (n.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (by omega : k - 1 ≤ n))
  have hinv_le : ((n.choose (k - 1) : ℝ) * lam ^ (q l))⁻¹ ≤ (lam ^ (q l))⁻¹ := by
    rw [mul_inv]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hch_ge1)
  have hch_pow : (n.choose j : ℝ) ≤ (2 : ℝ) ^ d * (p l : ℝ) ^ d := by
    have hle : n ≤ 2 * p l := by change n ≤ 2 * (q l + (k - 1) - d); omega
    exact_mod_cast (choose_le_pow n j).trans ((Nat.pow_le_pow_right (by omega) hjd.le).trans
      ((Nat.pow_le_pow_left hle d).trans_eq (Nat.mul_pow 2 (p l) d)))
  have hlam_pow : lam ^ (n - j) * (lam ^ (q l))⁻¹ = lam ^ (k - 1) / lam ^ j := by
    have hnj : n - j + j = q l + (k - 1) := by omega
    field_simp [hlam.ne']; rw [← pow_add, hnj, pow_add]
  have hr_pow : r ^ (n - j) ≤ r ^ (p l) :=
    pow_le_pow_of_le_one hr0 hr1.le (by change q l + (k - 1) - d ≤ n - j; omega)
  simp only [norm_mul, norm_inv, Complex.norm_real, Complex.norm_natCast, norm_pow,
    Real.norm_of_nonneg hlam.le]
  calc ((‖(n.choose (k - 1) : ℝ)‖ * lam ^ q l)⁻¹ * (n.choose j : ℝ) * ‖μ‖ ^ (n - j))
      = (n.choose (k - 1) : ℝ)⁻¹ * (lam ^ q l)⁻¹ * (n.choose j : ℝ) * ‖μ‖ ^ (n - j) := by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_inv]
    _ ≤ (lam ^ q l)⁻¹ * ((2 : ℝ) ^ d * (p l : ℝ) ^ d) * (r * lam) ^ (n - j) := by
        rw [div_mul_cancel₀ ‖μ‖ hlam.ne', ← mul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hinv_le hch_pow (by positivity) (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ d * (lam ^ (n - j) * (lam ^ q l)⁻¹)) * ((p l : ℝ) ^ d * r ^ (n - j)) := by
        rw [mul_pow]; ring
    _ = C * ((p l : ℝ) ^ d * r ^ (n - j)) := by rw [hlam_pow]; dsimp only [C]; ring
    _ ≤ C * ((p l : ℝ) ^ d * r ^ (p l)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_pow (by positivity))
          (by dsimp only [C]; positivity)

private lemma rescaled_pow_apply_maxGenEigenspace {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {μ : ℂ} {m : ℕ} (hdm : d ≤ m)
    (w : Module.End.maxGenEigenspace (Matrix.toLin' (M.map Complex.ofReal)) μ) :
    (((Matrix.toLin' (M.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) ^ m) w.1) =
      ∑ j ∈ Finset.range d,
        (((m.choose j : ℂ) * μ ^ (m - j)) •
          (((Matrix.toLin' (M.map Complex.ofReal) : Module.End ℂ (Fin d → ℂ)) -
            μ • (1 : Module.End ℂ (Fin d → ℂ))) ^ j) w.1) := by
  let fC : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' (M.map Complex.ofReal)
  let N : Module.End ℂ (Fin d → ℂ) := fC - μ • (1 : Module.End ℂ (Fin d → ℂ))
  have hcomm : Commute N (μ • (1 : Module.End ℂ (Fin d → ℂ))) :=
    Commute.smul_right (Commute.one_right N) μ
  have hpow_add := hcomm.add_pow m
  rw [sub_add_cancel fC (μ • (1 : Module.End ℂ (Fin d → ℂ)))] at hpow_add
  have happ : ∀ j ∈ Finset.range (m + 1),
      (N ^ j * (μ • (1 : Module.End ℂ (Fin d → ℂ))) ^ (m - j) *
        (m.choose j : Module.End ℂ (Fin d → ℂ))) w.1 =
      ((m.choose j : ℂ) * μ ^ (m - j)) • (N ^ j) w.1 := fun j _ ↦ by
    rw [← nsmul_eq_mul', LinearMap.smul_apply, smul_pow, one_pow, _root_.mul_apply_eq_comp]
    change (m.choose j) • ((N ^ j) ((μ ^ (m - j) • (1 : Module.End ℂ (Fin d → ℂ))) w.1)) = _
    rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, mul_comm]
  change (fC ^ m) w.1 = ∑ j ∈ Finset.range d, ((m.choose j : ℂ) * μ ^ (m - j)) • (N ^ j) w.1
  rw [hpow_add, LinearMap.sum_apply, Finset.sum_congr rfl happ]
  refine (Finset.sum_subset (Finset.range_mono (by omega : d ≤ m + 1)) fun j _ hnot ↦ ?_).symm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hnot))
  obtain ⟨v, hv⟩ := w
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank (K := ℂ) (V := Fin d → ℂ),
    Module.finrank_fin_fun] at hv
  have hw_gen : (N ^ d) v = 0 := Module.End.mem_genEigenspace_nat.mp hv
  rw [add_comm d r, pow_add, _root_.mul_apply_eq_comp]
  change ((m.choose (r + d) : ℂ) * μ ^ (m - (r + d))) • (N ^ r) ((N ^ d) v) = 0
  rw [hw_gen, map_zero, smul_zero]

private lemma exists_limiting_projection_matrix {d : ℕ} [NeZero d] (g : GL (Fin d) ℤ) :
    let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
    ∃ (m : ℕ → ℕ) (c : ℕ → ℝ) (S_inf : Matrix (Fin d) (Fin d) ℝ),
      (∀ l, 0 < c l) ∧
      Tendsto (fun l ↦ c l • (M ^ (m l))) atTop (𝓝 S_inf) ∧
      LinearMap.range S_inf.mulVecLin = dominantEigenspace M := by
  classical
  intro M
  let fC : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' (M.map Complex.ofReal)
  let lam : ℝ := Matrix.perronRoot M
  have hlam : 0 < lam := perronRoot_pos_of_glInt g
  set k : ℕ := dominantJordanBlockSize M
  have hk1 : 1 ≤ k := one_le_dominantJordanBlockSize M
  have hkd : k ≤ d := dominantJordanBlockSize_le_dim M
  let DomSet : Set ℂ := {μ : ℂ | IsDominantEigenvalue M μ}
  have _ : Finite DomSet :=
    ((M.map Complex.ofReal).charpoly.roots.toFinset.finite_toSet).subset fun μ hμ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (M.map Complex.ofReal).charpoly_monic.ne_zero,
        ← Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact (isDominantEigenvalue_iff.mp hμ).1
  have hu_norm : ∀ μ : DomSet, ‖μ.1 / (lam : ℂ)‖ = 1 := fun μ ↦ by
    rw [norm_div, (isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot.mp μ.2).2,
      Complex.norm_real, Real.norm_of_nonneg hlam.le, div_self hlam.ne']
  obtain ⟨q, hq_gap, hq_lim⟩ :=
    exists_phase_align_seq (fun μ : DomSet ↦ μ.1 / (lam : ℂ)) hu_norm (2 * d + 1)
  set m : ℕ → ℕ := fun l ↦ q l + (k - 1)
  have hm_def : ∀ l, m l = q l + (k - 1) := fun _ ↦ rfl
  let c : ℕ → ℝ := fun l ↦ (((m l).choose (k - 1) : ℝ) * lam ^ (q l))⁻¹
  have hc_pos : ∀ l, 0 < c l := fun l ↦ by
    have hch : 0 < (m l).choose (k - 1) := Nat.choose_pos (by rw [hm_def]; omega)
    positivity
  have hW_lim : ∀ (μ : ℂ) (w : fC.maxGenEigenspace μ),
      Tendsto (fun l ↦ (c l : ℂ) • (fC ^ (m l)) w.1) atTop
        (𝓝 (if IsDominantEigenvalue M μ then ((fC - μ • 1) ^ (k - 1)) w.1 else 0)) := by
    intro μ w
    have hrew : (fun l ↦ (c l : ℂ) • (fC ^ (m l)) w.1) = fun l ↦
        ∑ j ∈ Finset.range d,
          ((c l : ℂ) * ((m l).choose j : ℂ) * μ ^ (m l - j)) • ((fC - μ • 1) ^ j) w.1 := by
      funext l
      rw [rescaled_pow_apply_maxGenEigenspace M (by have := hq_gap l; rw [hm_def]; omega) w,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_assoc]
    rw [hrew]
    by_cases hdom : IsDominantEigenvalue M μ
    · simp only [hdom, ↓reduceIte]
      have htrunc : ∀ l,
          (∑ j ∈ Finset.range d,
            ((c l : ℂ) * ((m l).choose j : ℂ) * μ ^ (m l - j)) • ((fC - μ • 1) ^ j) w.1) =
          ∑ j ∈ Finset.range k,
            ((c l : ℂ) * ((m l).choose j : ℂ) * μ ^ (m l - j)) • ((fC - μ • 1) ^ j) w.1 := by
        intro l
        refine (Finset.sum_subset (Finset.range_mono hkd) fun j _ hnot ↦ ?_).symm
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hnot))
        have hzero_k : ((fC - μ • 1) ^ k) w.1 = 0 := by
          rw [← coe_nilpotentPartMaxGenEigenspace_pow_apply M μ k w,
            nilpotentPartMaxGenEigenspace_pow_dominantJordanBlockSize_eq_zero M hdom,
            LinearMap.zero_apply, ZeroMemClass.coe_zero]
        rw [add_comm k r, pow_add, _root_.mul_apply_eq_comp]
        change ((c l : ℂ) * ((m l).choose (r + k) : ℂ) * μ ^ (m l - (r + k))) •
          ((fC - μ • 1) ^ r) (((fC - μ • 1) ^ k) w.1) = 0
        rw [hzero_k, map_zero, smul_zero]
      simp_rw [htrunc]
      have hsum_lim : Tendsto (fun l ↦
          ∑ j ∈ Finset.range k,
            ((c l : ℂ) * ((m l).choose j : ℂ) * μ ^ (m l - j)) • ((fC - μ • 1) ^ j) w.1) atTop
          (𝓝 (∑ j ∈ Finset.range k,
            (if j = k - 1 then (1 : ℂ) else 0) • ((fC - μ • 1) ^ j) w.1)) := by
        refine tendsto_finset_sum_nhds _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        refine Tendsto.smul ?_ tendsto_const_nhds
        rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
        · simp only [↓reduceIte]
          refine (hq_lim ⟨μ, hdom⟩).congr fun l ↦ ?_
          have hml_sub : m l - (k - 1) = q l := by rw [hm_def]; omega
          have hch_ne : ((m l).choose (k - 1) : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by rw [hm_def]; omega : k - 1 ≤ m l)).ne'
          have hlamC_ne : (lam : ℂ) ^ (q l) ≠ 0 :=
            pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlam.ne')
          dsimp only [c]
          rw [hml_sub, div_pow, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast,
            Complex.ofReal_pow]
          field_simp [hch_ne, hlamC_ne]
        · simp only [hlt.ne, ↓reduceIte]
          have hnorm_μ : ‖μ‖ = lam :=
            (isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot.mp hdom).2
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hratio := choose_ratio_tendsto_zero (m := m) hlt fun l ↦ by
            have := hq_gap l; rw [hm_def]; omega
          have hscaled : Tendsto (fun l ↦
              (((m l).choose j : ℝ) / ((m l).choose (k - 1) : ℝ)) * lam ^ (k - 1 - j)) atTop
              (𝓝 0) := by simpa only [zero_mul] using hratio.mul_const (lam ^ (k - 1 - j))
          refine hscaled.congr fun l ↦ ?_
          have hsub_eq : m l - j = q l + (k - 1 - j) := by rw [hm_def]; omega
          have hlam_ne : M.perronRoot ^ (q l) ≠ 0 := pow_ne_zero _ hlam.ne'
          simp only [c, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (by positivity),
            Complex.norm_natCast, norm_pow, hnorm_μ, hsub_eq, pow_add,
            Real.norm_of_nonneg (Nat.cast_nonneg _)]
          dsimp only [lam]; rw [mul_inv, div_eq_mul_inv]
          calc ((m l).choose j : ℝ) * ((m l).choose (k - 1) : ℝ)⁻¹ * M.perronRoot ^ (k - 1 - j)
              = ((m l).choose (k - 1) : ℝ)⁻¹ * ((M.perronRoot ^ q l)⁻¹ * M.perronRoot ^ q l) *
                  ((m l).choose j : ℝ) * M.perronRoot ^ (k - 1 - j) := by
                  rw [inv_mul_cancel₀ hlam_ne, mul_one]; ring
            _ = _ := by ring
      simpa [Finset.mem_range.mpr (by omega : k - 1 < k)] using hsum_lim
    · simp only [hdom, ↓reduceIte]
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hμ_spec : μ ∈ spectrum ℂ (M.map Complex.ofReal) := by
          rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum,
            ← Module.End.hasGenEigenvalue_iff_hasEigenvalue (NeZero.pos d)]
          refine (Submodule.ne_bot_iff _).mpr ⟨w.1, ?_, fun h ↦ hw0 (Subtype.ext h)⟩
          have hw2 : w.1 ∈ Module.End.genEigenspace fC μ (Module.finrank ℂ (Fin d → ℂ)) :=
            (Module.End.maxGenEigenspace_eq_genEigenspace_finrank fC μ).le w.2
          rwa [Module.finrank_fin_fun] at hw2
        have hμ_le : ‖μ‖ ≤ lam := by
          obtain ⟨μ₀, hμ₀⟩ := exists_isDominantEigenvalue M
          rw [show lam = ‖μ₀‖ from
            (isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot.mp hμ₀).2.symm]
          exact (isDominantEigenvalue_iff.mp hμ₀).2 μ hμ_spec
        have hμ_lt : ‖μ‖ < lam := lt_of_le_of_ne hμ_le fun heq ↦
          hdom (isDominantEigenvalue_iff_mem_spectrum_and_norm_eq_perronRoot.mpr
            ⟨hμ_spec, heq⟩)
        have hsum0 : Tendsto (fun l ↦
            ∑ j ∈ Finset.range d,
              ((c l : ℂ) * ((m l).choose j : ℂ) * μ ^ (m l - j)) • ((fC - μ • 1) ^ j) w.1) atTop
            (𝓝 (∑ _j ∈ Finset.range d, (0 : Fin d → ℂ))) :=
          tendsto_finset_sum_nhds _ fun j hj ↦ by
            have h0 := (subdominant_coeff_tendsto_zero hk1 hkd (Finset.mem_range.mp hj) hq_gap
              hlam hμ_lt).smul (tendsto_const_nhds (x := ((fC - μ • 1) ^ j) w.1))
            rw [zero_smul] at h0
            refine h0.congr fun l ↦ ?_; dsimp only [c]; rw [hm_def]; norm_cast
        simpa using hsum0
  let Conv : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∃ y, Tendsto (fun l ↦ (c l : ℂ) • (fC ^ (m l)) v) atTop (𝓝 y)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨_, hy₁⟩ ⟨_, hy₂⟩ ↦ ⟨_, by simpa only [map_add, smul_add] using hy₁.add hy₂⟩
      smul_mem' := fun a _ ⟨_, hy⟩ ↦
        ⟨_, (hy.const_smul a).congr fun l ↦ by rw [map_smul, smul_comm]⟩ }
  have hConv_top : Conv = ⊤ :=
    eq_top_iff.mpr ((fC.iSup_maxGenEigenspace_eq_top).symm ▸ iSup_le fun μ v hv ↦
      ⟨_, hW_lim μ ⟨v, hv⟩⟩)
  let S : ℕ → Matrix (Fin d) (Fin d) ℝ := fun l ↦ c l • (M ^ (m l))
  have hS_entry : ∀ i j : Fin d, ∃ a : ℝ, Tendsto (fun l ↦ S l i j) atTop (𝓝 a) := fun i j ↦ by
    obtain ⟨y, hy⟩ : Pi.single j (1 : ℂ) ∈ Conv := hConv_top ▸ Submodule.mem_top
    refine ⟨(y i).re, (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp hy) i)).congr fun l ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [Pi.smul_apply, toLin'_map_ofReal_pow_apply, Matrix.mulVec_single_one]; simp [S]
  let S_inf : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (hS_entry i j).choose
  have hS_lim : Tendsto S atTop (𝓝 S_inf) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ (hS_entry i j).choose_spec
  let TC : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' (S_inf.map Complex.ofReal)
  have hTC_lim : ∀ v : Fin d → ℂ,
      Tendsto (fun l ↦ (c l : ℂ) • (fC ^ (m l)) v) atTop (𝓝 (TC v)) := fun v ↦ by
    have h1 : ∀ l, (c l : ℂ) • (fC ^ (m l)) v = ((S l).map Complex.ofReal) *ᵥ v := fun l ↦ by
      rw [toLin'_map_ofReal_pow_apply]
      ext i; simp [S, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    simp_rw [h1]
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [TC, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact tendsto_finset_sum_nhds _ fun j _ ↦
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hS_lim) i)) j)).mul tendsto_const_nhds
  have hTC_range : LinearMap.range TC = complexDominantEigenspace M := by
    rw [complexDominantEigenspace_eq_biSup_isDominantEigenvalue,
      ← Submodule.map_top, ← fC.iSup_maxGenEigenspace_eq_top, Submodule.map_iSup]
    refine iSup_congr fun μ ↦ ?_
    by_cases hdom : IsDominantEigenvalue M μ
    · rw [iSup_pos hdom]
      have hact : ∀ (w : Fin d → ℂ) (hw : w ∈ fC.maxGenEigenspace μ),
          TC w = ((nilpotentPartMaxGenEigenspace M μ ^ (k - 1)) ⟨w, hw⟩ : Fin d → ℂ) :=
        fun w hw ↦ by
          have huniq := tendsto_nhds_unique (hTC_lim w) (hW_lim μ ⟨w, hw⟩)
          simp only [hdom, ↓reduceIte] at huniq
          exact huniq.trans (coe_nilpotentPartMaxGenEigenspace_pow_apply M μ (k - 1)
            ⟨w, hw⟩).symm
      rw [SetLike.ext_iff]; intro z; constructor
      · rintro ⟨w, hw, rfl⟩; exact Submodule.mem_map.mpr ⟨_, ⟨⟨w, hw⟩, rfl⟩, (hact w hw).symm⟩
      · intro hz; obtain ⟨u, ⟨⟨w, hw⟩, rfl⟩, huz⟩ := Submodule.mem_map.mp hz
        exact Submodule.mem_map.mpr ⟨w, hw, (hact w hw).trans huz⟩
    · rw [iSup_neg hdom, Submodule.eq_bot_iff]
      rintro _ ⟨w, hw, rfl⟩
      have huniq := tendsto_nhds_unique (hTC_lim w) (hW_lim μ ⟨w, hw⟩)
      simpa only [hdom, ↓reduceIte] using huniq
  refine ⟨m, c, S_inf, hc_pos, hS_lim, ?_⟩
  ext u
  rw [LinearMap.mem_range, mem_dominantEigenspace_iff, ← hTC_range, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨fun i ↦ (y i : ℂ), by
      subst hy; ext i; simp [TC, Matrix.mulVec, dotProduct]⟩,
    fun ⟨z, hz⟩ ↦ ⟨fun j ↦ (z j).re, funext fun i ↦ by
      simpa [TC, Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hz i)⟩⟩

private lemma span_eq_top_of_isOpen_nonempty {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) : Submodule.span ℝ U = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀
  rw [eq_top_iff]; intro v _
  rw [show v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
  have hδ_pos : 0 < r / 2 := half_pos hr_pos
  have hy₁_mem : y₀ + (r / 2) • Pi.single i (1 : ℝ) ∈ U := hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hnorm_le : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; by_cases h : j = i <;> simp [h]
    linarith [mul_le_mul_of_nonneg_left hnorm_le hδ_pos.le])
  have hsub : (r / 2) • Pi.single i (1 : ℝ) ∈ Submodule.span ℝ U := by
    simpa only [add_sub_cancel_left] using Submodule.sub_mem (Submodule.span ℝ U)
      (Submodule.subset_span hy₁_mem) (Submodule.subset_span hy₀)
  rw [show Pi.single i (1 : ℝ) = (r / 2)⁻¹ • ((r / 2) • Pi.single i (1 : ℝ)) from
    (inv_smul_smul₀ hδ_pos.ne' _).symm]
  exact Submodule.smul_mem (Submodule.span ℝ U) (r / 2)⁻¹ hsub

private lemma glIntAct_pow_mem_cocycleDomain {α : Type*} {d : ℕ}
    {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D)
    (n : ℕ) (x : ℕ → α) {p : ℙ ℝ (Fin d → ℝ)} (hp : p ∈ cocycleDomain A D n x) (r : ℕ) :
    glIntAct (matCocycle A n x ^ r) p ∈ cocycleDomain A D n x := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', glIntAct_mul]
    exact glIntAct_matCocycle_cocycleDomain_subset hD n x ⟨_, ih, rfl⟩

/-- **Dominant eigenspace localization in adapted cocycle domains**: for `d ≥ 1`, an adapted
projective domain `D ⊆ ℙ ℝ (Fin d → ℝ)` for `A : α → GL(d, ℤ)`, an infinite word `x : ℕ → α`, and
any level `n : ℕ`, the cocycle domain `cocycleDomain A D n x` contains an `ℝ`-basis of the
dominant eigenspace of `matCocycle A n x`. -/
theorem exists_basis_dominantEigenspace_mem_cocycleDomain {α : Type*} {d : ℕ} [NeZero d]
    (A : α → GL (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D)
    (x : ℕ → α) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι)
      (b : Module.Basis ι ℝ
        (dominantEigenspace
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)))),
      ∀ (i : ι) (hb : (b i : Fin d → ℝ) ≠ 0),
        Projectivization.mk ℝ (b i : Fin d → ℝ) hb ∈ cocycleDomain A D n x := by
  let g : GL (Fin d) ℤ := matCocycle A n x
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  obtain ⟨m, c, S_inf, hc_pos, hS_lim, hrange⟩ := exists_limiting_projection_matrix g
  let Dn : Set (ℙ ℝ (Fin d → ℝ)) := cocycleDomain A D n x
  have hDn_int_ne : (interior Dn).Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hD.interior_nonempty
    refine ⟨glIntAct g p₀, ?_⟩
    dsimp only [Dn]; rw [cocycleDomain_def, ← image_interior_glIntAct]
    exact ⟨p₀, hp₀, rfl⟩
  let U : Set (Fin d → ℝ) := Subtype.val '' ((Projectivization.mk' ℝ) ⁻¹' interior Dn)
  have hU_open : IsOpen U :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).isOpenMap _
      (isOpen_interior.preimage Projectivization.isOpenQuotientMap_mk'.continuous)
  have hU_ne : U.Nonempty := by
    obtain ⟨q, hq⟩ := hDn_int_ne
    refine ⟨q.rep, ⟨q.rep, q.rep_ne_zero⟩, ?_, rfl⟩
    change Projectivization.mk' ℝ ⟨q.rep, q.rep_ne_zero⟩ ∈ interior Dn
    rwa [Projectivization.mk'_eq_mk, q.mk_rep]
  let fE : (Fin d → ℝ) →ₗ[ℝ] dominantEigenspace M :=
    S_inf.mulVecLin.codRestrict (dominantEigenspace M) fun y ↦ by
      rw [← hrange]; exact LinearMap.mem_range_self _ y
  have hfE_surj : Function.Surjective fE := fun ⟨z, hz⟩ ↦ by
    rw [← hrange] at hz; obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hz; exact ⟨y, Subtype.ext hy⟩
  have hspan_V : Submodule.span ℝ (fE '' U) = ⊤ := by
    rw [← Submodule.map_span, span_eq_top_of_isOpen_nonempty hU_open hU_ne, Submodule.map_top,
      LinearMap.range_eq_top.mpr hfE_surj]
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℝ (fE '' U)
  have _ : Finite s := hs_indep.finite
  let _ : Fintype s := Fintype.ofFinite s
  let b : Module.Basis s ℝ (dominantEigenspace M) :=
    Module.Basis.mk hs_indep (by rw [Subtype.range_coe, hs_span, hspan_V])
  have hDn_closed : IsClosed Dn := by
    dsimp only [Dn]; rw [cocycleDomain_eq_wordDomain]; exact hD.isClosed_wordDomain _
  refine ⟨s, inferInstance, b, fun i hb ↦ ?_⟩
  obtain ⟨_, ⟨⟨y', hy0⟩, hy_int, rfl⟩, hy_eq⟩ := hs_sub i.2
  have hbi_val : (b i : Fin d → ℝ) = S_inf *ᵥ y' := by rw [Module.Basis.mk_apply, ← hy_eq]; rfl
  have hp_mem : Projectivization.mk ℝ y' hy0 ∈ Dn :=
    interior_subset (by simpa [Projectivization.mk'_eq_mk] using hy_int)
  have hvec_ne : ∀ l : ℕ, (c l • (M ^ (m l))) *ᵥ y' ≠ 0 := fun l ↦ by
    rw [Matrix.smul_mulVec]
    exact smul_ne_zero (hc_pos l).ne'
      (pow_map_glInt g (m l) ▸ mulVec_ne_zero_of_glInt (g ^ (m l)) hy0)
  have hproj_mem : ∀ l : ℕ,
      Projectivization.mk ℝ ((c l • (M ^ (m l))) *ᵥ y') (hvec_ne l) ∈ Dn := fun l ↦ by
    have hscale : Projectivization.mk ℝ ((c l • (M ^ (m l))) *ᵥ y') (hvec_ne l) =
        Projectivization.mk ℝ (((g ^ (m l) : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
          (Int.cast : ℤ → ℝ) *ᵥ y')
          (mulVec_ne_zero_of_glInt (g ^ (m l)) hy0) := by
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨Units.mk0 (c l) (hc_pos l).ne', ?_⟩
      change (Units.mk0 (c l) (hc_pos l).ne' : ℝˣ) •
          (((g ^ (m l) : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ y') =
        (c l • M ^ m l) *ᵥ y'
      rw [Units.smul_def, Units.val_mk0, pow_map_glInt, Matrix.smul_mulVec]
    rw [hscale, ← glIntAct_mk (g ^ (m l)) hy0]
    exact glIntAct_pow_mem_cocycleDomain hD n x hp_mem (m l)
  have hvec_lim : Tendsto (fun l ↦ (c l • (M ^ (m l))) *ᵥ y') atTop (𝓝 (b i : Fin d → ℝ)) := by
    rw [hbi_val]; refine tendsto_pi_nhds.mpr fun a ↦ ?_; simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finset_sum_nhds _ fun j _ ↦
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hS_lim) a)) j).mul tendsto_const_nhds
  let seqSub : ℕ → {v : Fin d → ℝ // v ≠ 0} := fun l ↦ ⟨(c l • (M ^ (m l))) *ᵥ y', hvec_ne l⟩
  have hsub_lim : Tendsto seqSub atTop (𝓝 ⟨(b i : Fin d → ℝ), hb⟩) :=
    tendsto_subtype_rng.mpr hvec_lim
  have hproj_lim : Tendsto (fun l ↦ Projectivization.mk ℝ ((c l • (M ^ (m l))) *ᵥ y') (hvec_ne l))
      atTop (𝓝 (Projectivization.mk ℝ (b i : Fin d → ℝ) hb)) := by
    simpa only [Function.comp_def, Projectivization.mk'_eq_mk, seqSub] using
      Projectivization.isOpenQuotientMap_mk'.continuous.continuousAt.tendsto.comp hsub_lim
  exact hDn_closed.mem_of_tendsto hproj_lim (Eventually.of_forall hproj_mem)

/-- **`SL(d, ℤ)` dominant eigenspace localization in adapted cocycle domains**: for `d ≥ 1`, an
adapted projective domain `D ⊆ ℙ ℝ (Fin d → ℝ)` for `A : α → SL(d, ℤ)`, an infinite word
`x : ℕ → α`, and any `n : ℕ`, `cocycleDomain` contains an `ℝ`-basis of the dominant eigenspace of
the level-`n` cocycle matrix. -/
theorem exists_basis_dominantEigenspace_mem_cocycleDomain_sl {α : Type*} {d : ℕ} [NeZero d]
    (A : α → SpecialLinearGroup (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted (fun i ↦ SpecialLinearGroup.toGL (A i)) D)
    (x : ℕ → α) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι)
      (b : Module.Basis ι ℝ (dominantEigenspace
        ((matCocycle (fun i ↦ SpecialLinearGroup.toGL (A i)) n x :
          Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)))),
      ∀ (i : ι) (hb : (b i : Fin d → ℝ) ≠ 0), Projectivization.mk ℝ (b i : Fin d → ℝ) hb ∈
        cocycleDomain (fun i ↦ SpecialLinearGroup.toGL (A i)) D n x :=
  exists_basis_dominantEigenspace_mem_cocycleDomain _ hD x n
end DominantEigenspaceLocalization

end Papers.arxiv_1506_03692
