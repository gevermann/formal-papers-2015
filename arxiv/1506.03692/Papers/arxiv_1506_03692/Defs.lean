module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotMatrix
public import TauCeti.Probability.Process.PathLaw.Shift
public import TauCeti.Topology.Algebra.Projectivization.Action

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Pisot Matrix Semigroups, Shift Cocycles, Adapted Domains, and Dual Hyperplane Seminorms

Core definitions and foundational properties for `arXiv:1506.03692v1` (*Some monoids of Pisot
matrices* by Artur Avila and Vincent Delecroix):
1. **Dominant Eigenvalues and Nonnegative Pisot Matrices**: `IsDominantEigenvalue` and
   `IsNonnegPisot`, with bridges to `Matrix.IsPisotMatrix` for unimodular (`|det M| = 1`)
   and primitive integer matrices via Perron-Frobenius simplicity.
2. **Fully Subtractive and Brun Generator Families**: `fullySubtractiveMatrix` (`det = 1`),
   `brunMatrix` (`|det| = 1`), and word products `fullySubtractiveProd` / `brunProd`.
3. **Projective Actions, Shift Cocycles, and Adapted Domains**: `glIntHomeomorph`,
   `glIntAct`, `IsAdapted`, `wordGL`,
   `matCocycle`, `wordDomain`, `cocycleDomain`,
   and `limitDomain` (nonempty on compact `ℙ ℝ (Fin d → ℝ)`).
4. **Dual Hyperplanes and Restricted Seminorms**: `dualHyperplane`,
   `dualHyperplaneNorm` (unit-ball formula and transpose submultiplicativity),
   `projHyperplaneNorm`, and `projSetNorm`.

## Main declarations

* `IsDominantEigenvalue`, `IsNonnegPisot`,
  `IsNonnegPisot.isPisotMatrix_of_abs_det_eq_one`,
  `Matrix.isNonnegPisot_iff_nonneg_and_isPisotMatrix_of_abs_det_eq_one`,
  `Matrix.isNonnegPisot_of_isPrimitive_of_norm_lt_one`,
  `Matrix.isPisotMatrix_of_isPrimitive_of_norm_lt_one`.
* `fullySubtractiveMatrix`, `fullySubtractiveSL`, `fullySubtractiveGL`,
  `fullySubtractiveProd`, `brunMatrix`, `brunGL`, `brunProd`.
* `glIntHomeomorph`, `glIntAct`, `IsAdapted`,
  `wordGL`, `matCocycle`, `matCocycle_add`,
  `shift_iterate_length_periodicWord`, `matCocycle_length_periodicWord`,
  `wordDomain`, `cocycleDomain`, `limitDomain`,
  `IsAdapted.limitDomain_nonempty`.
* `dualHyperplane`, `dualHyperplaneNorm`,
  `dualHyperplaneNorm_mul_transpose_le`, `projHyperplaneNorm`,
  `projHyperplaneNorm_mul_transpose_le`, `projSetNorm`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  - Section 1 (lines 44-90, Theorem 1, Theorem 2): `IsDominantEigenvalue`,
    `IsNonnegPisot`, `fullySubtractiveMatrix`, `fullySubtractiveProd`,
    `brunMatrix`, `brunProd`.
  - Section 2 (lines 127-154, Definition 3): `glIntHomeomorph`,
    `glIntAct`, `IsAdapted`, `isAdapted_univ`,
    `wordGL`, `matCocycle`, `wordDomain`,
    `cocycleDomain`, `limitDomain`.
  - Section 3 (lines 244-295, Lemma 5): `dualHyperplane`,
    `dualHyperplaneNorm`, `projHyperplaneNorm`, `projSetNorm`.

## Formalization notes

Definition 3 and Lemma 5 in `arXiv:1506.03692v1` state `\mathrm{SL}(d, \mathbb{Z})` and
apply the framework in Section 5 to Brun matrices where `\det A_{Br}^{(2)} = -1`; formulating the
projective action and shift cocycle on `GL (Fin d) ℤ` covers both uniformly.
-/

public section

namespace Papers.arxiv_1506_03692

open Matrix Polynomial Set Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.Operator

/-! ### 1. Dominant eigenvalues and nonnegative Pisot matrices -/


section DominantAndPisot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex scalar `μ` is a *dominant eigenvalue* of `A : Matrix ι ι ℝ` if `μ` lies in the
complex spectrum of `A` and achieves maximum modulus over all complex eigenvalues of `A`. -/
def IsDominantEigenvalue (A : Matrix ι ι ℝ) (μ : ℂ) : Prop :=
  μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧ ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), ‖z‖ ≤ ‖μ‖
theorem isDominantEigenvalue_def (A : Matrix ι ι ℝ) (μ : ℂ) :
    IsDominantEigenvalue A μ ↔
      μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), ‖z‖ ≤ ‖μ‖ := by rfl
@[grind =] theorem isDominantEigenvalue_iff {A : Matrix ι ι ℝ} {μ : ℂ} :
    IsDominantEigenvalue A μ ↔
      μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), ‖z‖ ≤ ‖μ‖ := by rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma map_ofReal_transpose (A : Matrix ι ι ℝ) :
    Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
omit [Fintype ι] [DecidableEq ι] in
private lemma map_ofReal_map_intCast (M : Matrix ι ι ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).map Complex.ofReal = M.map (Int.cast : ℤ → ℂ) := by ext i j; simp
private lemma charpoly_map_ofReal (A : Matrix ι ι ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
  have h : A.map Complex.ofReal = A.map Complex.ofRealHom := by ext i j; rfl
  rw [h, A.charpoly_map Complex.ofRealHom]

@[simp] theorem isDominantEigenvalue_transpose_iff {A : Matrix ι ι ℝ} {μ : ℂ} :
    IsDominantEigenvalue Aᵀ μ ↔ IsDominantEigenvalue A μ := by
  simp only [isDominantEigenvalue_iff, map_ofReal_transpose, spectrum_transpose]

/-- For an entrywise nonnegative real matrix `A` on a nonempty finite index type,
`(perronRoot A : ℂ)` is a dominant eigenvalue of `A`. -/
theorem isDominantEigenvalue_perronRoot_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : IsDominantEigenvalue A (perronRoot A : ℂ) := by
  obtain ⟨r, hr0, hρ, v, _, hv0, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : perronRoot A = r := by rw [perronRoot_def, hρ, ENNReal.toReal_ofReal hr0]
  rw [← hr_eq] at hρ hAv hr0
  have hvC_ne : (fun i ↦ (v i : ℂ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0; exact fun h ↦ hi (by simpa using congrFun h i)
  have hAvC : A.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) =
      (perronRoot A : ℂ) • (fun i ↦ (v i : ℂ)) := by
    ext i; simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
  refine ⟨mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hvC_ne, hAvC⟩, fun z hz ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)) ↦ (‖k‖₊ : ENNReal)) z hz
  rw [hρ, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hr0).mp hle

/-- For an irreducible real matrix `A` on a nonempty finite index type, `(perronRoot A : ℂ)` is a
dominant eigenvalue of `A`. -/
theorem isDominantEigenvalue_perronRoot_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : IsDominantEigenvalue A (perronRoot A : ℂ) :=
  isDominantEigenvalue_perronRoot_of_nonneg hA.nonneg

/-- A square integer matrix `M` satisfies `IsNonnegPisot` if it has nonnegative entries and
a simple dominant eigenvalue `μ` such that every other complex eigenvalue has modulus `< 1`. -/
def IsNonnegPisot (M : Matrix ι ι ℤ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧
    ∃ μ : ℂ, IsDominantEigenvalue (M.map (Int.cast : ℤ → ℝ)) μ ∧
      (M.map (Int.cast : ℤ → ℂ)).charpoly.rootMultiplicity μ = 1 ∧
      ∀ z ∈ spectrum ℂ (M.map (Int.cast : ℤ → ℂ)), z ≠ μ → ‖z‖ < 1
theorem isNonnegPisot_def (M : Matrix ι ι ℤ) :
    IsNonnegPisot M ↔ (∀ i j, 0 ≤ M i j) ∧
      ∃ μ : ℂ, IsDominantEigenvalue (M.map (Int.cast : ℤ → ℝ)) μ ∧
        (M.map (Int.cast : ℤ → ℂ)).charpoly.rootMultiplicity μ = 1 ∧
        ∀ z ∈ spectrum ℂ (M.map (Int.cast : ℤ → ℂ)), z ≠ μ → ‖z‖ < 1 := by rfl
@[grind =] theorem isNonnegPisot_iff {M : Matrix ι ι ℤ} :
    IsNonnegPisot M ↔ (∀ i j, 0 ≤ M i j) ∧
      ∃ μ : ℂ, IsDominantEigenvalue (M.map (Int.cast : ℤ → ℝ)) μ ∧
        (M.map (Int.cast : ℤ → ℂ)).charpoly.rootMultiplicity μ = 1 ∧
        ∀ z ∈ spectrum ℂ (M.map (Int.cast : ℤ → ℂ)), z ≠ μ → ‖z‖ < 1 := by rfl

@[simp] theorem isNonnegPisot_transpose_iff {M : Matrix ι ι ℤ} :
    IsNonnegPisot Mᵀ ↔ IsNonnegPisot M := by
  have hmapR : Mᵀ.map (Int.cast : ℤ → ℝ) = (M.map (Int.cast : ℤ → ℝ))ᵀ := rfl
  have hmapC : Mᵀ.map (Int.cast : ℤ → ℂ) = (M.map (Int.cast : ℤ → ℂ))ᵀ := rfl
  simp only [isNonnegPisot_iff, hmapR, hmapC, isDominantEigenvalue_transpose_iff,
    charpoly_transpose, spectrum_transpose]
  exact and_congr_left' ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Every entrywise nonnegative integer matrix satisfying `Matrix.IsPisotMatrix` satisfies
`IsNonnegPisot`. -/
theorem isNonnegPisot_of_nonneg_of_isPisotMatrix {M : Matrix ι ι ℤ}
    (hnn : ∀ i j, 0 ≤ M i j) (hP : M.IsPisotMatrix) : IsNonnegPisot M := by
  obtain ⟨β, hβ1, hmultR, hroots⟩ := isPisotMatrix_iff.mp hP
  let MR : Matrix ι ι ℝ := M.map (Int.cast : ℤ → ℝ)
  let MC : Matrix ι ι ℂ := M.map (Int.cast : ℤ → ℂ)
  have hMC_eq : MC = MR.map Complex.ofReal := (map_ofReal_map_intCast M).symm
  have hmultC : MC.charpoly.rootMultiplicity (β : ℂ) = 1 := by
    rw [hMC_eq, charpoly_map_ofReal, ← Complex.ofRealHom_eq_coe,
      ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective, hmultR]
  have hmemC : (β : ℂ) ∈ spectrum ℂ MC := mem_spectrum_iff_isRoot_charpoly.mpr
    ((rootMultiplicity_pos MC.charpoly_monic.ne_zero).mp (hmultC ▸ zero_lt_one))
  have hother : ∀ z ∈ spectrum ℂ MC, z ≠ (β : ℂ) → ‖z‖ < 1 := fun z hz hne ↦
    hroots z ((mem_roots MC.charpoly_monic.ne_zero).mpr (mem_spectrum_iff_isRoot_charpoly.mp hz))
      hne
  refine ⟨hnn, (β : ℂ), ?_, hmultC, hother⟩
  rw [isDominantEigenvalue_iff, map_ofReal_map_intCast]
  refine ⟨hmemC, fun z hz ↦ ?_⟩
  by_cases hzeq : z = (β : ℂ)
  · rw [hzeq]
  · rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hβ1.le)]
    exact ((hother z hz hzeq).trans hβ1).le

omit [Fintype ι] [DecidableEq ι] in
private lemma norm_prod_le_one_of_forall_le_one {S : Multiset ℂ} (hS : ∀ z ∈ S, ‖z‖ ≤ 1) :
    ‖S.prod‖ ≤ 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg a)
      (ih fun z hz ↦ hS z (Multiset.mem_cons_of_mem hz))).trans (hS a (Multiset.mem_cons_self a s))

/-- On a nontrivial index type (`card ι ≥ 2`), every unimodular (`|M.det| = 1`) matrix satisfying
`IsNonnegPisot` satisfies `Matrix.IsPisotMatrix`. -/
theorem IsNonnegPisot.isPisotMatrix_of_abs_det_eq_one [Nontrivial ι] {M : Matrix ι ι ℤ}
    (hdet : |M.det| = 1) (h : IsNonnegPisot M) : M.IsPisotMatrix := by
  obtain ⟨hnn, μ, hdom, hmultC, hother⟩ := h
  let MR : Matrix ι ι ℝ := M.map (Int.cast : ℤ → ℝ)
  let MC : Matrix ι ι ℂ := M.map (Int.cast : ℤ → ℂ)
  have hMC_eq : MC = MR.map Complex.ofReal := (map_ofReal_map_intCast M).symm
  set R : Multiset ℂ := MC.charpoly.roots
  have hcardR : R.card = Fintype.card ι := by
    rw [← (IsAlgClosed.splits MC.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  have hcount : Multiset.count μ R = 1 := (Polynomial.count_roots _).trans hmultC
  have hμ_mem : μ ∈ R := Multiset.count_pos.mp (hcount ▸ zero_lt_one)
  have hnot_mem_erase : μ ∉ R.erase μ := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, hcount]
  have hcard_erase : 0 < (R.erase μ).card := by
    have hgt : 1 < Fintype.card ι := Fintype.one_lt_card
    rw [Multiset.card_erase_of_mem hμ_mem, hcardR, Nat.pred_eq_sub_one]; omega
  obtain ⟨w, hw_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_erase
  have herase_lt : ∀ z ∈ R.erase μ, ‖z‖ < 1 := fun z hz ↦
    hother z (mem_spectrum_iff_isRoot_charpoly.mpr
      ((mem_roots MC.charpoly_monic.ne_zero).mp (Multiset.mem_of_mem_erase hz)))
      (fun heq ↦ hnot_mem_erase (heq ▸ hz))
  have hprod_erase_lt : ‖(R.erase μ).prod‖ < 1 := by
    rw [← Multiset.cons_erase hw_mem, Multiset.prod_cons, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg w)
      (norm_prod_le_one_of_forall_le_one fun z hz ↦
        (herase_lt z (Multiset.mem_of_mem_erase hz)).le)).trans_lt (herase_lt w hw_mem)
  have hdetC : ‖MC.det‖ = 1 := by
    have hdet_eq : MC.det = (M.det : ℂ) := by
      simpa [MC, RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom ℂ) M).symm
    rw [hdet_eq, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      hdet, Int.cast_one]
  have hnorm_prod : ‖μ‖ * ‖(R.erase μ).prod‖ = 1 := by
    rw [← norm_mul, ← Multiset.prod_cons, Multiset.cons_erase hμ_mem,
      ← det_eq_prod_roots_charpoly MC, hdetC]
  have h1_lt_μ : 1 < ‖μ‖ := by
    by_contra hle; push Not at hle
    linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (R.erase μ).prod)]
  have hdom_ρ : IsDominantEigenvalue MR (perronRoot MR : ℂ) :=
    isDominantEigenvalue_perronRoot_of_nonneg fun i j ↦ by simp [MR, hnn i j]
  have hnorm_eq : ‖μ‖ = ‖(perronRoot MR : ℂ)‖ :=
    le_antisymm (hdom_ρ.2 μ hdom.1) (hdom.2 _ hdom_ρ.1)
  have h1_lt_ρ : 1 < perronRoot MR := by
    rwa [hnorm_eq, Complex.norm_real, Real.norm_of_nonneg (perronRoot_nonneg MR)] at h1_lt_μ
  have hμ_eq : μ = (perronRoot MR : ℂ) := by
    by_contra hne
    have hlt := hother (perronRoot MR : ℂ) (hMC_eq ▸ hdom_ρ.1) (Ne.symm hne)
    rw [← hnorm_eq] at hlt; exact (h1_lt_μ.trans hlt).false
  subst hμ_eq
  refine ⟨perronRoot MR, h1_lt_ρ, ?_, fun z hz hne ↦ hother z
    (mem_spectrum_iff_isRoot_charpoly.mpr ((mem_roots MC.charpoly_monic.ne_zero).mp hz)) hne⟩
  have hmultR : MC.charpoly.rootMultiplicity (Complex.ofRealHom (perronRoot MR)) = 1 := hmultC
  rwa [hMC_eq, charpoly_map_ofReal,
    ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective] at hmultR

/-- On a nontrivial index type, a unimodular integer matrix (`|M.det| = 1`) satisfies
`IsNonnegPisot` iff it is entrywise nonnegative and satisfies `Matrix.IsPisotMatrix`. -/
theorem isNonnegPisot_iff_nonneg_and_isPisotMatrix_of_abs_det_eq_one [Nontrivial ι]
    {M : Matrix ι ι ℤ} (hdet : |M.det| = 1) :
    IsNonnegPisot M ↔ (∀ i j, 0 ≤ M i j) ∧ M.IsPisotMatrix :=
  ⟨fun h ↦ ⟨h.1, h.isPisotMatrix_of_abs_det_eq_one hdet⟩,
    fun ⟨hnn, hP⟩ ↦ isNonnegPisot_of_nonneg_of_isPisotMatrix hnn hP⟩

/-- Every primitive integer matrix on a nontrivial finite index type has Perron root `> 1`. -/
theorem one_lt_perronRoot_of_isPrimitive [Nontrivial ι] {M : Matrix ι ι ℤ}
    (hprim : M.IsPrimitive) : 1 < perronRoot (M.map (Int.cast : ℤ → ℝ)) := by
  let MR : Matrix ι ι ℝ := M.map (Int.cast : ℤ → ℝ)
  have hirr : MR.IsIrreducible := (isPrimitive_map_intCast_iff.mpr hprim).isIrreducible
  obtain ⟨_, k, _, hpos⟩ := isPrimitive_iff_nonneg_and_exists_isStrictlyPositive.mp hprim
  obtain ⟨r, hr0, u, hu, hMu⟩ := hirr.exists_mulVec_eq_smul
  have hr_eq : perronRoot MR = r := perronRoot_eq_of_isIrreducible_mulVec hirr hr0.le hu hMu
  rw [← hr_eq] at hMu hr0
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  obtain ⟨j₀, hj₀_ne⟩ := exists_ne i₀
  have hpowR : MR ^ k = (M ^ k).map (Int.cast : ℤ → ℝ) := by
    simpa [MR, RingHom.mapMatrix_apply] using (map_pow (Int.castRingHom ℝ).mapMatrix M k).symm
  have hentry_ge_one : ∀ a b : ι, (1 : ℝ) ≤ (MR ^ k) a b := fun a b ↦ by
    rw [hpowR, map_apply]; exact_mod_cast Int.add_one_le_iff.mpr (hpos a b)
  have hpow_eig : (MR ^ k *ᵥ u) i₀ = perronRoot MR ^ k * u i₀ := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (pow_mulVec_eq_pow_smul hMu k) i₀
  have hsum_ge : 2 * u i₀ ≤ (MR ^ k *ᵥ u) i₀ := by
    calc 2 * u i₀ = u i₀ + u i₀ := two_mul (u i₀)
      _ ≤ (MR ^ k) i₀ i₀ * u i₀ + (MR ^ k) i₀ j₀ * u j₀ :=
        add_le_add (le_mul_of_one_le_left (hu i₀).le (hentry_ge_one i₀ i₀))
          ((hi₀_min j₀ (Finset.mem_univ j₀)).trans
            (le_mul_of_one_le_left (hu j₀).le (hentry_ge_one i₀ j₀)))
      _ = ∑ j ∈ ({i₀, j₀} : Finset ι), (MR ^ k) i₀ j * u j := by rw [Finset.sum_pair hj₀_ne.symm]
      _ ≤ ∑ j : ι, (MR ^ k) i₀ j * u j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
          mul_nonneg (zero_le_one.trans (hentry_ge_one i₀ j)) (hu j).le
      _ = (MR ^ k *ᵥ u) i₀ := rfl
  have h1_lt_pow : 1 < perronRoot MR ^ k :=
    lt_of_mul_lt_mul_right (by linarith [hu i₀]) (hu i₀).le
  by_contra hle; push Not at hle; exact h1_lt_pow.not_ge (pow_le_one₀ hr0.le hle)

private lemma rootMultiplicity_perronRoot_eq_one_of_isPrimitive [Nonempty ι] {M : Matrix ι ι ℤ}
    (hprim : M.IsPrimitive) :
    (M.map (Int.cast : ℤ → ℝ)).charpoly.rootMultiplicity
      (perronRoot (M.map (Int.cast : ℤ → ℝ))) = 1 := by
  have hirr : (M.map (Int.cast : ℤ → ℝ)).IsIrreducible :=
    (isPrimitive_map_intCast_iff.mpr hprim).isIrreducible
  obtain ⟨r, hr0, u, hu, hMu⟩ := hirr.exists_mulVec_eq_smul
  have hr_eq := perronRoot_eq_of_isIrreducible_mulVec hirr hr0.le hu hMu
  rw [← hr_eq] at hMu; exact hirr.rootMultiplicity_charpoly_eq_one hu hMu

/-- **Pisot criterion (`IsNonnegPisot`) for primitive integer matrices**: if `M : Matrix ι ι ℤ` on
a nonempty finite index type is primitive and every complex eigenvalue distinct from its Perron
root has modulus `< 1`, then `IsNonnegPisot M`. -/
theorem isNonnegPisot_of_isPrimitive_of_norm_lt_one [Nonempty ι] {M : Matrix ι ι ℤ}
    (hprim : M.IsPrimitive)
    (hspec : ∀ z ∈ spectrum ℂ (M.map (Int.cast : ℤ → ℂ)),
      z ≠ (perronRoot (M.map (Int.cast : ℤ → ℝ)) : ℂ) → ‖z‖ < 1) : IsNonnegPisot M := by
  have hirr : (M.map (Int.cast : ℤ → ℝ)).IsIrreducible :=
    (isPrimitive_map_intCast_iff.mpr hprim).isIrreducible
  refine ⟨hprim.nonneg, (perronRoot (M.map (Int.cast : ℤ → ℝ)) : ℂ),
    isDominantEigenvalue_perronRoot_of_isIrreducible hirr, ?_, hspec⟩
  rw [← map_ofReal_map_intCast, charpoly_map_ofReal, ← Complex.ofRealHom_eq_coe,
    ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective]
  exact rootMultiplicity_perronRoot_eq_one_of_isPrimitive hprim

/-- **Pisot criterion (`IsPisotMatrix`) for primitive integer matrices**: if `M : Matrix ι ι ℤ` on
a nontrivial finite index type is primitive and every complex eigenvalue distinct from its Perron
root has modulus `< 1`, then `M.IsPisotMatrix`. -/
theorem isPisotMatrix_of_isPrimitive_of_norm_lt_one [Nontrivial ι] {M : Matrix ι ι ℤ}
    (hprim : M.IsPrimitive)
    (hspec : ∀ z ∈ spectrum ℂ (M.map (Int.cast : ℤ → ℂ)),
      z ≠ (perronRoot (M.map (Int.cast : ℤ → ℝ)) : ℂ) → ‖z‖ < 1) : M.IsPisotMatrix :=
  ⟨perronRoot (M.map (Int.cast : ℤ → ℝ)), one_lt_perronRoot_of_isPrimitive hprim,
    rootMultiplicity_perronRoot_eq_one_of_isPrimitive hprim, fun z hz hne ↦ hspec z
      (mem_spectrum_iff_isRoot_charpoly.mpr
        ((mem_roots (M.map (Int.cast : ℤ → ℂ)).charpoly_monic.ne_zero).mp hz)) hne⟩

end DominantAndPisot

/-! ### 2. Fully subtractive and Brun continued-fraction matrices -/

section FullySubtractiveAndBrun

/-- The `k`-th `d × d` *fully subtractive* integer matrix `A_{FS, d}^{(k)}`, with `1` along column
`k` and along the main diagonal, and `0` elsewhere. -/
def fullySubtractiveMatrix (d : ℕ) (k : Fin d) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j ↦ if j = k ∨ i = j then 1 else 0
theorem fullySubtractiveMatrix_def (d : ℕ) (k : Fin d) :
    fullySubtractiveMatrix d k = Matrix.of fun i j ↦ if j = k ∨ i = j then 1 else 0 := by rfl
@[simp, grind =] theorem fullySubtractiveMatrix_apply (d : ℕ) (k i j : Fin d) :
    fullySubtractiveMatrix d k i j = if j = k ∨ i = j then 1 else 0 := by rfl
theorem fullySubtractiveMatrix_nonneg (d : ℕ) (k i j : Fin d) :
    0 ≤ fullySubtractiveMatrix d k i j := by rw [fullySubtractiveMatrix_apply]; split_ifs <;> decide

/-- Every fully subtractive matrix `fullySubtractiveMatrix d k` has determinant `1`. -/
@[simp] theorem det_fullySubtractiveMatrix (d : ℕ) (k : Fin d) :
    (fullySubtractiveMatrix d k).det = 1 := by
  rw [det_apply]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin d)) (fun σ _ hσ ↦ ?_) (by simp)).trans (by simp)
  have hzero : (∏ i : Fin d, if i = k ∨ σ i = i then (1 : ℤ) else 0) = 0 := by
    by_cases hσk : σ k = k
    · have hex : ∃ x : Fin d, σ x ≠ x := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨x, hx⟩ := hex
      have hxk : x ≠ k := fun h ↦ hx (h ▸ hσk)
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx, hxk])
    · have hk_inv : σ.symm k ≠ k := fun h ↦ hσk ((congrArg σ h).symm.trans (σ.apply_symm_apply k))
      exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) (by simp [hk_inv, hk_inv.symm])
  simp only [fullySubtractiveMatrix_apply, hzero, smul_zero]

/-- The `k`-th `d × d` fully subtractive matrix packaged as an element of `SL(d, ℤ)`. -/
def fullySubtractiveSL (d : ℕ) (k : Fin d) : SpecialLinearGroup (Fin d) ℤ :=
  ⟨fullySubtractiveMatrix d k, det_fullySubtractiveMatrix d k⟩
theorem fullySubtractiveSL_def (d : ℕ) (k : Fin d) :
    fullySubtractiveSL d k = ⟨fullySubtractiveMatrix d k, det_fullySubtractiveMatrix d k⟩ := by rfl
@[simp, grind =] theorem coe_fullySubtractiveSL (d : ℕ) (k : Fin d) :
    (fullySubtractiveSL d k : Matrix (Fin d) (Fin d) ℤ) = fullySubtractiveMatrix d k := by rfl

/-- The `k`-th `d × d` fully subtractive matrix packaged as an element of `GL(d, ℤ)`. -/
def fullySubtractiveGL (d : ℕ) (k : Fin d) : GL (Fin d) ℤ :=
  SpecialLinearGroup.toGL (fullySubtractiveSL d k)
theorem fullySubtractiveGL_def (d : ℕ) (k : Fin d) :
    fullySubtractiveGL d k = SpecialLinearGroup.toGL (fullySubtractiveSL d k) := by rfl
@[simp, grind =] theorem coe_fullySubtractiveGL (d : ℕ) (k : Fin d) :
    (fullySubtractiveGL d k : Matrix (Fin d) (Fin d) ℤ) = fullySubtractiveMatrix d k := by rfl

/-- Product of `d × d` fully subtractive matrices along a finite word `w : List (Fin d)`. -/
def fullySubtractiveProd (d : ℕ) (w : List (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  (w.map (fullySubtractiveMatrix d)).prod
theorem fullySubtractiveProd_def (d : ℕ) (w : List (Fin d)) :
    fullySubtractiveProd d w = (w.map (fullySubtractiveMatrix d)).prod := by rfl
@[simp, grind =] theorem fullySubtractiveProd_nil (d : ℕ) : fullySubtractiveProd d [] = 1 := by rfl
@[simp, grind =] theorem fullySubtractiveProd_cons (d : ℕ) (k : Fin d) (w : List (Fin d)) :
    fullySubtractiveProd d (k :: w) = fullySubtractiveMatrix d k * fullySubtractiveProd d w := by
  rfl
@[simp] theorem fullySubtractiveProd_append (d : ℕ) (w₁ w₂ : List (Fin d)) :
    fullySubtractiveProd d (w₁ ++ w₂) =
      fullySubtractiveProd d w₁ * fullySubtractiveProd d w₂ := by
  simp [fullySubtractiveProd_def]

/-- Every entry of `fullySubtractiveProd d w` is nonnegative. -/
theorem fullySubtractiveProd_nonneg (d : ℕ) (w : List (Fin d)) (i j : Fin d) :
    0 ≤ fullySubtractiveProd d w i j := by
  induction w generalizing i j with
  | nil => rw [fullySubtractiveProd_nil, Matrix.one_apply]; split_ifs <;> decide
  | cons k w ih =>
    rw [fullySubtractiveProd_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (fullySubtractiveMatrix_nonneg d k i l) (ih l j)

@[simp] theorem det_fullySubtractiveProd (d : ℕ) (w : List (Fin d)) :
    (fullySubtractiveProd d w).det = 1 := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

/-- Explicit `3 × 3` matrix form of `fullySubtractiveMatrix 3 0`. -/
theorem fullySubtractiveMatrix_three_zero :
    fullySubtractiveMatrix 3 0 = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Explicit `3 × 3` matrix form of `fullySubtractiveMatrix 3 1`. -/
theorem fullySubtractiveMatrix_three_one :
    fullySubtractiveMatrix 3 1 = Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Explicit `3 × 3` matrix form of `fullySubtractiveMatrix 3 2`. -/
theorem fullySubtractiveMatrix_three_two :
    fullySubtractiveMatrix 3 2 = Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The three `3 × 3` *Brun continued-fraction matrices* indexed by `Fin 3`. -/
def brunMatrix : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]],
    Matrix.of ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1]],
    Matrix.of ![![1, 0, 1], ![1, 0, 0], ![0, 1, 0]]]
theorem brunMatrix_def :
    brunMatrix = ![Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]],
      Matrix.of ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1]],
      Matrix.of ![![1, 0, 1], ![1, 0, 0], ![0, 1, 0]]] := by rfl
@[simp, grind =] theorem brunMatrix_zero :
    brunMatrix 0 = Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] := by rfl
@[simp, grind =] theorem brunMatrix_one :
    brunMatrix 1 = Matrix.of ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] := by rfl
@[simp, grind =] theorem brunMatrix_two :
    brunMatrix 2 = Matrix.of ![![1, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by rfl
theorem brunMatrix_nonneg (i a b : Fin 3) : 0 ≤ brunMatrix i a b := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> decide
theorem det_brunMatrix_zero : (brunMatrix 0).det = 1 := by decide
theorem det_brunMatrix_one : (brunMatrix 1).det = -1 := by decide
theorem det_brunMatrix_two : (brunMatrix 2).det = 1 := by decide
/-- `brunMatrix 1` has determinant `-1 ≠ 1`, witnessing `A_{Br}^{(2)} ∉ SL(3, ℤ)`. -/
theorem det_brunMatrix_one_ne_one : (brunMatrix 1).det ≠ 1 := by decide
@[simp] theorem abs_det_brunMatrix (i : Fin 3) : |(brunMatrix i).det| = 1 := by
  fin_cases i <;> decide
theorem isUnit_det_brunMatrix (i : Fin 3) : IsUnit (brunMatrix i).det :=
  Int.isUnit_iff_abs_eq.mpr (abs_det_brunMatrix i)

/-- The `i`-th Brun matrix packaged as an element of `GL(3, ℤ)`. -/
noncomputable def brunGL (i : Fin 3) : GL (Fin 3) ℤ :=
  GeneralLinearGroup.mk'' (brunMatrix i) (isUnit_det_brunMatrix i)
theorem brunGL_def (i : Fin 3) :
    brunGL i = GeneralLinearGroup.mk'' (brunMatrix i) (isUnit_det_brunMatrix i) := by rfl
@[simp, grind =] theorem coe_brunGL (i : Fin 3) :
    (brunGL i : Matrix (Fin 3) (Fin 3) ℤ) = brunMatrix i := by rfl

/-- Product of `3 × 3` Brun matrices along a finite word `w : List (Fin 3)`. -/
def brunProd (w : List (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ := (w.map brunMatrix).prod
theorem brunProd_def (w : List (Fin 3)) : brunProd w = (w.map brunMatrix).prod := by rfl
@[simp, grind =] theorem brunProd_nil : brunProd [] = 1 := by rfl
@[simp, grind =] theorem brunProd_cons (i : Fin 3) (w : List (Fin 3)) :
    brunProd (i :: w) = brunMatrix i * brunProd w := by rfl
@[simp] theorem brunProd_append (w₁ w₂ : List (Fin 3)) :
    brunProd (w₁ ++ w₂) = brunProd w₁ * brunProd w₂ := by simp [brunProd]
/-- Every entry of `brunProd w` is nonnegative. -/
theorem brunProd_nonneg (w : List (Fin 3)) (a b : Fin 3) : 0 ≤ brunProd w a b := by
  induction w generalizing a b with
  | nil => rw [brunProd_nil, Matrix.one_apply]; split_ifs <;> decide
  | cons i w ih =>
    rw [brunProd_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (brunMatrix_nonneg i a c) (ih c b)
@[simp] theorem abs_det_brunProd (w : List (Fin 3)) : |(brunProd w).det| = 1 := by
  induction w with
  | nil => simp
  | cons i _ ih => rw [brunProd_cons, det_mul, abs_mul, abs_det_brunMatrix, ih, mul_one]

end FullySubtractiveAndBrun


/-! ### 3. Projective `GL(d, ℤ)` action, adapted domains, and shift cocycle -/


section GLIntAction

variable {d : ℕ}

/-- Homeomorphism of `ℙ ℝ (Fin d → ℝ)` induced by `g : GL (Fin d) ℤ` via scalar extension to `ℝ`. -/
noncomputable def glIntHomeomorph (g : GL (Fin d) ℤ) : ℙ ℝ (Fin d → ℝ) ≃ₜ ℙ ℝ (Fin d → ℝ) where
  toFun p := GeneralLinearGroup.map (Int.castRingHom ℝ) g • p
  invFun p := (GeneralLinearGroup.map (Int.castRingHom ℝ) g)⁻¹ • p
  left_inv p := inv_smul_smul _ p
  right_inv p := smul_inv_smul _ p
  continuous_toFun :=
    Projectivization.continuous_map _ (LinearMap.continuous_of_finiteDimensional _)
  continuous_invFun :=
    Projectivization.continuous_map _ (LinearMap.continuous_of_finiteDimensional _)
theorem glIntHomeomorph_def (g : GL (Fin d) ℤ) (p : ℙ ℝ (Fin d → ℝ)) :
    glIntHomeomorph g p = GeneralLinearGroup.map (Int.castRingHom ℝ) g • p := by rfl

/-- Projective action of `g : GL (Fin d) ℤ` on `p : ℙ ℝ (Fin d → ℝ)`. -/
noncomputable def glIntAct (g : GL (Fin d) ℤ) (p : ℙ ℝ (Fin d → ℝ)) : ℙ ℝ (Fin d → ℝ) :=
  glIntHomeomorph g p
theorem glIntAct_def (g : GL (Fin d) ℤ) (p : ℙ ℝ (Fin d → ℝ)) :
    glIntAct g p = glIntHomeomorph g p := by rfl
@[simp] theorem coe_glIntHomeomorph (g : GL (Fin d) ℤ) :
    (glIntHomeomorph g : ℙ ℝ (Fin d → ℝ) → ℙ ℝ (Fin d → ℝ)) = glIntAct g := by rfl
@[simp, grind =] theorem glIntAct_one (p : ℙ ℝ (Fin d → ℝ)) : glIntAct 1 p = p := by
  simp [glIntAct_def, glIntHomeomorph_def]
@[simp, grind =] theorem glIntAct_mul (g₁ g₂ : GL (Fin d) ℤ) (p : ℙ ℝ (Fin d → ℝ)) :
    glIntAct (g₁ * g₂) p = glIntAct g₁ (glIntAct g₂ p) := by
  simp [glIntAct_def, glIntHomeomorph_def, mul_smul]
@[simp] theorem glIntAct_inv_apply (g : GL (Fin d) ℤ) (p : ℙ ℝ (Fin d → ℝ)) :
    glIntAct g⁻¹ (glIntAct g p) = p := by rw [← glIntAct_mul, inv_mul_cancel, glIntAct_one]
@[simp] theorem glIntAct_apply_inv (g : GL (Fin d) ℤ) (p : ℙ ℝ (Fin d → ℝ)) :
    glIntAct g (glIntAct g⁻¹ p) = p := by rw [← glIntAct_mul, mul_inv_cancel, glIntAct_one]

/-- Multiplying a nonzero real vector `v : Fin d → ℝ` by `g ∈ GL(d, ℤ)` yields a nonzero vector. -/
theorem mulVec_ne_zero_of_glInt (g : GL (Fin d) ℤ) {v : Fin d → ℝ} (hv : v ≠ 0) :
    ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v ≠ 0 := by
  have hsmul : GeneralLinearGroup.map (Int.castRingHom ℝ) g • v ≠ 0 :=
    (smul_ne_zero_iff_ne _).mpr hv
  rw [Units.smul_def] at hsmul
  have heq : (GeneralLinearGroup.map (Int.castRingHom ℝ) g : Matrix (Fin d) (Fin d) ℝ) =
      (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) := by ext i j; rfl
  rwa [heq] at hsmul

@[simp, grind =] theorem glIntAct_mk (g : GL (Fin d) ℤ) {v : Fin d → ℝ} (hv : v ≠ 0) :
    glIntAct g (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v)
        (mulVec_ne_zero_of_glInt g hv) := by
  rw [glIntAct_def, glIntHomeomorph_def, Projectivization.smul_mk]; congr 1

theorem continuous_glIntAct (g : GL (Fin d) ℤ) : Continuous (glIntAct g) :=
  (glIntHomeomorph g).continuous
theorem isOpenMap_glIntAct (g : GL (Fin d) ℤ) : IsOpenMap (glIntAct g) :=
  (glIntHomeomorph g).isOpenMap
theorem isClosedMap_glIntAct (g : GL (Fin d) ℤ) : IsClosedMap (glIntAct g) :=
  (glIntHomeomorph g).isClosedMap
@[simp] theorem image_interior_glIntAct (g : GL (Fin d) ℤ) (S : Set (ℙ ℝ (Fin d → ℝ))) :
    glIntAct g '' interior S = interior (glIntAct g '' S) := by
  simpa only [coe_glIntHomeomorph] using (glIntHomeomorph g).image_interior S
@[simp] theorem image_closure_glIntAct (g : GL (Fin d) ℤ) (S : Set (ℙ ℝ (Fin d → ℝ))) :
    glIntAct g '' closure S = closure (glIntAct g '' S) := by
  simpa only [coe_glIntHomeomorph] using (glIntHomeomorph g).image_closure S

end GLIntAction

section Adapted

variable {α : Type*} {d : ℕ}

/-- A projective subset `D ⊆ ℙ ℝ (Fin d → ℝ)` is *adapted* to `A : α → GL(d, ℤ)` if `D` is
nonempty, equals `closure (interior D)`, and satisfies `A i '' D ⊆ D` for all `i : α`. -/
def IsAdapted (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) : Prop :=
  D.Nonempty ∧ D = closure (interior D) ∧ ∀ i : α, glIntAct (A i) '' D ⊆ D
theorem isAdapted_def (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) :
    IsAdapted A D ↔ D.Nonempty ∧ D = closure (interior D) ∧ ∀ i : α, glIntAct (A i) '' D ⊆ D := by
  rfl
@[simp, grind =] theorem isAdapted_iff {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))} :
    IsAdapted A D ↔ D.Nonempty ∧ D = closure (interior D) ∧ ∀ i : α, glIntAct (A i) '' D ⊆ D := by
  rfl
theorem IsAdapted.nonempty {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) : D.Nonempty := hD.1
theorem IsAdapted.eq_closure_interior {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) : D = closure (interior D) := hD.2.1
theorem IsAdapted.image_subset {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) (i : α) : glIntAct (A i) '' D ⊆ D := hD.2.2 i
theorem IsAdapted.isClosed {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) : IsClosed D := hD.eq_closure_interior ▸ isClosed_closure
theorem IsAdapted.isCompact {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) : IsCompact D := hD.isClosed.isCompact
theorem IsAdapted.interior_nonempty {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) : (interior D).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hD.nonempty.ne_empty (by rw [hD.eq_closure_interior, hemp, closure_empty])

/-- For `d ≥ 1` (`[NeZero d]`), `Set.univ : Set (ℙ ℝ (Fin d → ℝ))` is adapted to any `A`. -/
theorem isAdapted_univ [NeZero d] (A : α → GL (Fin d) ℤ) : IsAdapted A Set.univ := by
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  exact ⟨Set.univ_nonempty, by simp, fun _ ↦ Set.subset_univ _⟩

end Adapted



section ShiftCocycle

variable {α : Type*} {d : ℕ}

/-- Finite-word product `A^{(i_0)} ⋯ A^{(i_{n-1})}` in `GL(d, ℤ)` along `w : List α`. -/
def wordGL (A : α → GL (Fin d) ℤ) (w : List α) : GL (Fin d) ℤ := (w.map A).prod
theorem wordGL_def (A : α → GL (Fin d) ℤ) (w : List α) : wordGL A w = (w.map A).prod := by rfl
@[simp, grind =] theorem wordGL_nil (A : α → GL (Fin d) ℤ) : wordGL A [] = 1 := by rfl
@[simp, grind =] theorem wordGL_cons (A : α → GL (Fin d) ℤ) (i : α) (w : List α) :
    wordGL A (i :: w) = A i * wordGL A w := by rfl
@[simp] theorem wordGL_append (A : α → GL (Fin d) ℤ) (w₁ w₂ : List α) :
    wordGL A (w₁ ++ w₂) = wordGL A w₁ * wordGL A w₂ := by simp [wordGL]
@[simp] theorem coe_wordGL_fullySubtractiveGL (d : ℕ) (w : List (Fin d)) :
    (wordGL (fullySubtractiveGL d) w : Matrix (Fin d) (Fin d) ℤ) =
      fullySubtractiveProd d w := by
  induction w with
  | nil => rfl
  | cons k _ ih =>
    rw [wordGL_cons, GeneralLinearGroup.coe_mul, coe_fullySubtractiveGL, ih,
      fullySubtractiveProd_cons]
@[simp] theorem coe_wordGL_brunGL (w : List (Fin 3)) :
    (wordGL brunGL w : Matrix (Fin 3) (Fin 3) ℤ) = brunProd w := by
  induction w with
  | nil => rfl
  | cons i _ ih => rw [wordGL_cons, GeneralLinearGroup.coe_mul, coe_brunGL, ih, brunProd_cons]

/-- Matrix cocycle `A_n(x) = A^{(x_0)} ⋯ A^{(x_{n-1})}` in `GL(d, ℤ)` over `ℕ → α`. -/
def matCocycle (A : α → GL (Fin d) ℤ) (n : ℕ) (x : ℕ → α) : GL (Fin d) ℤ :=
  (List.ofFn fun k : Fin n ↦ A (x k)).prod
theorem matCocycle_def (A : α → GL (Fin d) ℤ) (n : ℕ) (x : ℕ → α) :
    matCocycle A n x = (List.ofFn fun k : Fin n ↦ A (x k)).prod := by rfl
theorem matCocycle_eq_wordGL (A : α → GL (Fin d) ℤ) (n : ℕ) (x : ℕ → α) :
    matCocycle A n x = wordGL A (List.ofFn fun k : Fin n ↦ x k) := by
  simp [matCocycle, wordGL, List.map_ofFn, Function.comp_def]
@[simp, grind =] theorem matCocycle_zero (A : α → GL (Fin d) ℤ) (x : ℕ → α) :
    matCocycle A 0 x = 1 := by simp [matCocycle]
@[simp] theorem matCocycle_one (A : α → GL (Fin d) ℤ) (x : ℕ → α) :
    matCocycle A 1 x = A (x 0) := by simp [matCocycle]
theorem matCocycle_succ_left (A : α → GL (Fin d) ℤ) (n : ℕ) (x : ℕ → α) :
    matCocycle A (n + 1) x = A (x 0) * matCocycle A n (TauCeti.Probability.shift α x) := by
  rw [matCocycle_def, List.ofFn_succ, List.prod_cons, Fin.val_zero]; congr 1
theorem matCocycle_succ_right (A : α → GL (Fin d) ℤ) (n : ℕ) (x : ℕ → α) :
    matCocycle A (n + 1) x = matCocycle A n x * A (x n) := by
  rw [matCocycle_def, List.ofFn_succ', List.prod_concat]; rfl

/-- **Shift cocycle property**: `A_{m + n}(x) = A_m(x) A_n(T^m x)`. -/
@[simp] theorem matCocycle_add (A : α → GL (Fin d) ℤ) (m n : ℕ) (x : ℕ → α) :
    matCocycle A (m + n) x =
      matCocycle A m x * matCocycle A n ((TauCeti.Probability.shift α)^[m] x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, matCocycle_succ_left, ih (TauCeti.Probability.shift α x), ← mul_assoc,
      ← matCocycle_succ_left, Function.iterate_succ_apply]

@[simp] theorem shift_iterate_length_periodicWord (w : List α) (hw : w ≠ []) :
    (TauCeti.Probability.shift α)^[w.length] (List.periodicWord w hw) = List.periodicWord w hw := by
  funext k; simp [TauCeti.Probability.shift_iterate_apply, List.periodicWord_add_length]

@[simp] theorem matCocycle_length_periodicWord (A : α → GL (Fin d) ℤ) (w : List α) (hw : w ≠ []) :
    matCocycle A w.length (List.periodicWord w hw) = wordGL A w := by
  rw [matCocycle_eq_wordGL]; congr 1
  have heq : (fun k : Fin w.length ↦ List.periodicWord w hw k) = fun k : Fin w.length ↦ w[k.1] := by
    funext k; exact List.periodicWord_of_lt w hw k.isLt
  rw [heq, List.ofFn_getElem]

@[simp] theorem matCocycle_mul_length_periodicWord (A : α → GL (Fin d) ℤ)
    (w : List α) (hw : w ≠ []) (k : ℕ) :
    matCocycle A (k * w.length) (List.periodicWord w hw) = wordGL A w ^ k := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Nat.succ_mul, Nat.add_comm, matCocycle_add, shift_iterate_length_periodicWord,
      matCocycle_length_periodicWord, ih, pow_succ']

/-- Finite-word projective domain `D^{(w)} = A^{(w)} D`. -/
noncomputable def wordDomain (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (w : List α) :
    Set (ℙ ℝ (Fin d → ℝ)) := glIntAct (wordGL A w) '' D
theorem wordDomain_def (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (w : List α) :
    wordDomain A D w = glIntAct (wordGL A w) '' D := by rfl
@[simp, grind =] theorem mem_wordDomain_iff {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    {w : List α} {p : ℙ ℝ (Fin d → ℝ)} :
    p ∈ wordDomain A D w ↔ ∃ q ∈ D, glIntAct (wordGL A w) q = p := by rfl
@[simp] theorem wordDomain_nil (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) :
    wordDomain A D [] = D := by simp [wordDomain_def]
@[simp] theorem wordDomain_cons (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (i : α)
    (w : List α) :
    wordDomain A D (i :: w) = glIntAct (A i) '' wordDomain A D w := by
  simp [wordDomain_def, ← Set.image_image]
theorem wordDomain_append (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (w₁ w₂ : List α) :
    wordDomain A D (w₁ ++ w₂) = glIntAct (wordGL A w₁) '' wordDomain A D w₂ := by
  simp [wordDomain_def, ← Set.image_image]
theorem IsAdapted.wordDomain_subset {A : α → GL (Fin d) ℤ}
    {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D) (w : List α) :
    wordDomain A D w ⊆ D := by
  induction w with
  | nil => simp
  | cons i _ ih => rw [wordDomain_cons]; exact (Set.image_mono ih).trans (hD.image_subset i)
theorem IsAdapted.wordDomain_nonempty {A : α → GL (Fin d) ℤ}
    {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D) (w : List α) :
    (wordDomain A D w).Nonempty := hD.nonempty.image _
theorem IsAdapted.isClosed_wordDomain {A : α → GL (Fin d) ℤ}
    {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D) (w : List α) :
    IsClosed (wordDomain A D w) :=
  (isClosedMap_glIntAct (wordGL A w)) D hD.isClosed
theorem IsAdapted.isCompact_wordDomain {A : α → GL (Fin d) ℤ}
    {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D) (w : List α) :
    IsCompact (wordDomain A D w) :=
  hD.isCompact.image (continuous_glIntAct (wordGL A w))

/-- Level-`n` cocycle domain `D_n(x) = A_n(x) D` along an infinite word `x : ℕ → α`. -/
noncomputable def cocycleDomain (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (n : ℕ)
    (x : ℕ → α) : Set (ℙ ℝ (Fin d → ℝ)) := glIntAct (matCocycle A n x) '' D
theorem cocycleDomain_def (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (n : ℕ) (x : ℕ → α) :
    cocycleDomain A D n x = glIntAct (matCocycle A n x) '' D := by rfl
theorem cocycleDomain_eq_wordDomain (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (n : ℕ)
    (x : ℕ → α) : cocycleDomain A D n x = wordDomain A D (List.ofFn fun k : Fin n ↦ x k) := by
  rw [cocycleDomain_def, wordDomain_def, matCocycle_eq_wordGL]
@[simp, grind =] theorem cocycleDomain_zero (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ)))
    (x : ℕ → α) : cocycleDomain A D 0 x = D := by simp [cocycleDomain_def]
@[simp] theorem cocycleDomain_one (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (x : ℕ → α) :
    cocycleDomain A D 1 x = glIntAct (A (x 0)) '' D := by simp [cocycleDomain_def]
theorem cocycleDomain_succ_left (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (n : ℕ)
    (x : ℕ → α) : cocycleDomain A D (n + 1) x =
      glIntAct (A (x 0)) ''
        cocycleDomain A D n (TauCeti.Probability.shift α x) := by
  simp only [cocycleDomain_def, matCocycle_succ_left, ← Set.image_image,
    glIntAct_mul]
theorem cocycleDomain_add (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (m n : ℕ)
    (x : ℕ → α) : cocycleDomain A D (m + n) x =
      glIntAct (matCocycle A m x) ''
        cocycleDomain A D n ((TauCeti.Probability.shift α)^[m] x) := by
  simp only [cocycleDomain_def, matCocycle_add, ← Set.image_image, glIntAct_mul]

/-- For an adapted domain `D`, `n ↦ cocycleDomain A D n x` is antitone. -/
theorem cocycleDomain_antitone {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) (x : ℕ → α) :
    Antitone (fun n ↦ cocycleDomain A D n x) := by
  intro m n hmn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  dsimp only; rw [cocycleDomain_add, cocycleDomain_eq_wordDomain A D k]
  exact Set.image_mono (hD.wordDomain_subset _)

/-- For an adapted domain `D`, `A_n(x)` maps `D_n(x)` into itself. -/
theorem glIntAct_matCocycle_cocycleDomain_subset {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D) (n : ℕ) (x : ℕ → α) :
    glIntAct (matCocycle A n x) '' cocycleDomain A D n x ⊆
      cocycleDomain A D n x :=
  Set.image_mono (by simpa only [cocycleDomain_zero] using cocycleDomain_antitone hD x n.zero_le)

/-- Nested intersection limit domain `D_∞(x) = ⋂ n : ℕ, D_n(x)`. -/
noncomputable def limitDomain (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (x : ℕ → α) :
    Set (ℙ ℝ (Fin d → ℝ)) := ⋂ n : ℕ, cocycleDomain A D n x
theorem limitDomain_def (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (x : ℕ → α) :
    limitDomain A D x = ⋂ n : ℕ, cocycleDomain A D n x := by rfl
@[simp, grind =] theorem mem_limitDomain_iff {A : α → GL (Fin d) ℤ} {D : Set (ℙ ℝ (Fin d → ℝ))}
    {x : ℕ → α} {p : ℙ ℝ (Fin d → ℝ)} :
    p ∈ limitDomain A D x ↔ ∀ n : ℕ, p ∈ cocycleDomain A D n x := Set.mem_iInter
theorem limitDomain_subset_cocycleDomain (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ)))
    (n : ℕ) (x : ℕ → α) : limitDomain A D x ⊆ cocycleDomain A D n x := Set.iInter_subset _ n
theorem limitDomain_subset (A : α → GL (Fin d) ℤ) (D : Set (ℙ ℝ (Fin d → ℝ))) (x : ℕ → α) :
    limitDomain A D x ⊆ D := by
  simpa only [cocycleDomain_zero] using limitDomain_subset_cocycleDomain A D 0 x
theorem IsAdapted.isClosed_limitDomain {A : α → GL (Fin d) ℤ}
    {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D) (x : ℕ → α) :
    IsClosed (limitDomain A D x) :=
  isClosed_iInter fun n ↦ cocycleDomain_eq_wordDomain A D n x ▸ hD.isClosed_wordDomain _

/-- **Cantor intersection for adapted projective domains**: for an adapted domain `D` and any
infinite word `x : ℕ → α`, the limit domain `D_∞(x) = ⋂ n, D_n(x)` is nonempty. -/
theorem IsAdapted.limitDomain_nonempty {A : α → GL (Fin d) ℤ}
    {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D) (x : ℕ → α) :
    (limitDomain A D x).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ cocycleDomain A D n x) (fun n ↦ cocycleDomain_antitone hD x (Nat.le_succ n))
    (fun n ↦ cocycleDomain_eq_wordDomain A D n x ▸ hD.wordDomain_nonempty _)
    (by simpa only [cocycleDomain_zero] using hD.isCompact)
    (fun n ↦ cocycleDomain_eq_wordDomain A D n x ▸ hD.isClosed_wordDomain _)

end ShiftCocycle


/-! ### 4. Dual hyperplanes and restricted `L^∞` matrix seminorms -/


section DualHyperplaneNorm

variable {d : ℕ}

/-- The *dual hyperplane* `H_v = {z : Fin d → ℝ | v ⬝ᵥ z = 0}` orthogonal to `v : Fin d → ℝ`. -/
def dualHyperplane (v : Fin d → ℝ) : Submodule ℝ (Fin d → ℝ) where
  carrier := {z : Fin d → ℝ | v ⬝ᵥ z = 0}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, dotProduct_add] at ha hb ⊢; linarith
  zero_mem' := by simp
  smul_mem' c _ hz := by
    simp only [Set.mem_ofPred_eq, dotProduct_smul, smul_eq_mul] at hz ⊢; simp [hz]
theorem dualHyperplane_def (v : Fin d → ℝ) :
    (dualHyperplane v : Set (Fin d → ℝ)) = {z : Fin d → ℝ | v ⬝ᵥ z = 0} := by rfl
@[simp, grind =] theorem mem_dualHyperplane_iff {v z : Fin d → ℝ} :
    z ∈ dualHyperplane v ↔ v ⬝ᵥ z = 0 := by rfl
@[simp] theorem dualHyperplane_smul {c : ℝ} (hc : c ≠ 0) (v : Fin d → ℝ) :
    dualHyperplane (c • v) = dualHyperplane v := by ext z; simp [smul_dotProduct, hc]

/-- **Transpose-hyperplane duality**: `Aᵀ *ᵥ z ∈ H_v` if and only if `z ∈ H_{A *ᵥ v}`. -/
theorem mulVec_transpose_mem_dualHyperplane_iff {A : Matrix (Fin d) (Fin d) ℝ} {v z : Fin d → ℝ} :
    Aᵀ *ᵥ z ∈ dualHyperplane v ↔ z ∈ dualHyperplane (A *ᵥ v) := by
  rw [mem_dualHyperplane_iff, mem_dualHyperplane_iff, dotProduct_mulVec, vecMul_transpose]

/-- Restricted `L^∞` matrix seminorm `‖B‖_v = sup_{z ∈ H_v \ {0}} ‖B *ᵥ z‖ / ‖z‖`. -/
noncomputable def dualHyperplaneNorm (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  sSup ((fun z : Fin d → ℝ ↦ ‖B *ᵥ z‖ / ‖z‖) '' ((dualHyperplane v : Set (Fin d → ℝ)) \ {0}))
theorem dualHyperplaneNorm_def (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    dualHyperplaneNorm B v =
      sSup ((fun z : Fin d → ℝ ↦ ‖B *ᵥ z‖ / ‖z‖) ''
        ((dualHyperplane v : Set (Fin d → ℝ)) \ {0})) := by rfl

/-- The Rayleigh quotients `‖B *ᵥ z‖ / ‖z‖` on `H_v \ {0}` are bounded above by `‖B‖`. -/
theorem bddAbove_dualHyperplane_quotients (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    BddAbove ((fun z : Fin d → ℝ ↦ ‖B *ᵥ z‖ / ‖z‖) ''
      ((dualHyperplane v : Set (Fin d → ℝ)) \ {0})) := by
  refine ⟨‖B‖, ?_⟩; rintro _ ⟨z, ⟨_, hz0⟩, rfl⟩; rw [Set.mem_singleton_iff] at hz0
  exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).mpr (linfty_opNorm_mulVec B z)

theorem dualHyperplaneNorm_le_opNorm (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    dualHyperplaneNorm B v ≤ ‖B‖ := by
  rw [dualHyperplaneNorm_def]
  rcases (((dualHyperplane v : Set (Fin d → ℝ)) \ {0})).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨z, ⟨_, hz0⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hz0
    exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).mpr (linfty_opNorm_mulVec B z)

/-- `dualHyperplaneNorm B v` is nonnegative for all `d`, `B`, and `v`. -/
theorem dualHyperplaneNorm_nonneg (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    0 ≤ dualHyperplaneNorm B v := by
  rw [dualHyperplaneNorm_def]
  rcases (((dualHyperplane v : Set (Fin d → ℝ)) \ {0})).eq_empty_or_nonempty with hemp | ⟨z, hz⟩
  · simp [hemp]
  · exact le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_csSup (bddAbove_dualHyperplane_quotients B v) ⟨z, hz, rfl⟩)

/-- Operator bound `‖B *ᵥ z‖ ≤ dualHyperplaneNorm B v * ‖z‖` for `z ∈ dualHyperplane v`. -/
theorem norm_mulVec_le_dualHyperplaneNorm {B : Matrix (Fin d) (Fin d) ℝ} {v z : Fin d → ℝ}
    (hz : z ∈ dualHyperplane v) : ‖B *ᵥ z‖ ≤ dualHyperplaneNorm B v * ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).mp
      (le_csSup (bddAbove_dualHyperplane_quotients B v) ⟨z, ⟨hz, hz0⟩, rfl⟩)

/-- For `0 ≤ C`, `dualHyperplaneNorm B v ≤ C` iff `∀ z ∈ dualHyperplane v, ‖B *ᵥ z‖ ≤ C * ‖z‖`. -/
theorem dualHyperplaneNorm_le_iff {B : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {C : ℝ}
    (hC : 0 ≤ C) : dualHyperplaneNorm B v ≤ C ↔ ∀ z ∈ dualHyperplane v, ‖B *ᵥ z‖ ≤ C * ‖z‖ := by
  refine ⟨fun h z hz ↦ (norm_mulVec_le_dualHyperplaneNorm hz).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg z)), fun h ↦ ?_⟩
  rw [dualHyperplaneNorm_def]
  rcases (((dualHyperplane v : Set (Fin d → ℝ)) \ {0})).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, hC]
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hz0
    exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).mpr (h z hz)

/-- Unit-ball supremum characterization of `dualHyperplaneNorm`. -/
theorem dualHyperplaneNorm_eq_sSup_unitBall (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    dualHyperplaneNorm B v =
      sSup ((fun z : Fin d → ℝ ↦ ‖B *ᵥ z‖) ''
        {z : Fin d → ℝ | z ∈ dualHyperplane v ∧ ‖z‖ ≤ 1}) := by
  set U : Set (Fin d → ℝ) := {z : Fin d → ℝ | z ∈ dualHyperplane v ∧ ‖z‖ ≤ 1}
  have h0U : (0 : Fin d → ℝ) ∈ U := ⟨(dualHyperplane v).zero_mem, by simp⟩
  have hbdd : BddAbove ((fun z : Fin d → ℝ ↦ ‖B *ᵥ z‖) '' U) := by
    refine ⟨dualHyperplaneNorm B v, ?_⟩; rintro _ ⟨z, ⟨hz, hzn⟩, rfl⟩
    exact (norm_mulVec_le_dualHyperplaneNorm hz).trans
      (mul_le_of_le_one_right (dualHyperplaneNorm_nonneg B v) hzn)
  have hM0 : 0 ≤ sSup ((fun z : Fin d → ℝ ↦ ‖B *ᵥ z‖) '' U) :=
    le_trans (by simp) (le_csSup hbdd ⟨0, h0U, rfl⟩)
  refine le_antisymm ((dualHyperplaneNorm_le_iff hM0).mpr fun z hz ↦ ?_) ?_
  · by_cases hz0 : z = 0
    · simp [hz0]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let w : Fin d → ℝ := ‖z‖⁻¹ • z
      have hwU : w ∈ U := ⟨(dualHyperplane v).smul_mem ‖z‖⁻¹ hz, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hw_le : ‖B *ᵥ w‖ ≤ sSup ((fun u : Fin d → ℝ ↦ ‖B *ᵥ u‖) '' U) :=
        le_csSup hbdd ⟨w, hwU, rfl⟩
      have hw_eq : ‖B *ᵥ w‖ = ‖B *ᵥ z‖ / ‖z‖ := by
        rw [mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
      rwa [hw_eq, div_le_iff₀ hpos] at hw_le
  · refine csSup_le ⟨0, 0, h0U, by simp⟩ ?_; rintro _ ⟨z, ⟨hz, hzn⟩, rfl⟩
    exact (norm_mulVec_le_dualHyperplaneNorm hz).trans
      (mul_le_of_le_one_right (dualHyperplaneNorm_nonneg B v) hzn)

/-- Scale invariance `‖B‖_{c • v} = ‖B‖_v` for `c ≠ 0`. -/
@[simp] theorem dualHyperplaneNorm_smul (B : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : c ≠ 0)
    (v : Fin d → ℝ) : dualHyperplaneNorm B (c • v) = dualHyperplaneNorm B v := by
  simp only [dualHyperplaneNorm_def, dualHyperplane_smul hc]

/-- **Submultiplicativity of `dualHyperplaneNorm` along transpose multiplication**:
`‖B₂ * A₁ᵀ‖_{A₁ *ᵥ v} ≤ ‖B₂‖_v * ‖A₁ᵀ‖_{A₁ *ᵥ v}`. -/
theorem dualHyperplaneNorm_mul_transpose_le (B₂ A₁ : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    dualHyperplaneNorm (B₂ * A₁ᵀ) (A₁ *ᵥ v) ≤
      dualHyperplaneNorm B₂ v * dualHyperplaneNorm A₁ᵀ (A₁ *ᵥ v) := by
  refine (dualHyperplaneNorm_le_iff (mul_nonneg (dualHyperplaneNorm_nonneg B₂ v)
    (dualHyperplaneNorm_nonneg A₁ᵀ (A₁ *ᵥ v)))).mpr fun z hz ↦ ?_
  have hz' : A₁ᵀ *ᵥ z ∈ dualHyperplane v := mulVec_transpose_mem_dualHyperplane_iff.mpr hz
  calc ‖(B₂ * A₁ᵀ) *ᵥ z‖ = ‖B₂ *ᵥ (A₁ᵀ *ᵥ z)‖ := by rw [mulVec_mulVec]
    _ ≤ dualHyperplaneNorm B₂ v * ‖A₁ᵀ *ᵥ z‖ := norm_mulVec_le_dualHyperplaneNorm hz'
    _ ≤ dualHyperplaneNorm B₂ v * (dualHyperplaneNorm A₁ᵀ (A₁ *ᵥ v) * ‖z‖) :=
      mul_le_mul_of_nonneg_left (norm_mulVec_le_dualHyperplaneNorm hz)
        (dualHyperplaneNorm_nonneg B₂ v)
    _ = (dualHyperplaneNorm B₂ v * dualHyperplaneNorm A₁ᵀ (A₁ *ᵥ v)) * ‖z‖ := (mul_assoc _ _ _).symm

/-- Lift of `dualHyperplaneNorm` to a projective point `p : ℙ ℝ (Fin d → ℝ)`. -/
noncomputable def projHyperplaneNorm (B : Matrix (Fin d) (Fin d) ℝ) (p : ℙ ℝ (Fin d → ℝ)) : ℝ :=
  dualHyperplaneNorm B p.rep
theorem projHyperplaneNorm_def (B : Matrix (Fin d) (Fin d) ℝ) (p : ℙ ℝ (Fin d → ℝ)) :
    projHyperplaneNorm B p = dualHyperplaneNorm B p.rep := by rfl
@[simp, grind =] theorem projHyperplaneNorm_mk (B : Matrix (Fin d) (Fin d) ℝ) {v : Fin d → ℝ}
    (hv : v ≠ 0) : projHyperplaneNorm B (Projectivization.mk ℝ v hv) = dualHyperplaneNorm B v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [projHyperplaneNorm_def, ← ha, Units.smul_def, dualHyperplaneNorm_smul B a.ne_zero v]
theorem projHyperplaneNorm_le_opNorm (B : Matrix (Fin d) (Fin d) ℝ) (p : ℙ ℝ (Fin d → ℝ)) :
    projHyperplaneNorm B p ≤ ‖B‖ := dualHyperplaneNorm_le_opNorm B p.rep
theorem projHyperplaneNorm_nonneg (B : Matrix (Fin d) (Fin d) ℝ) (p : ℙ ℝ (Fin d → ℝ)) :
    0 ≤ projHyperplaneNorm B p := dualHyperplaneNorm_nonneg B p.rep
theorem projHyperplaneNorm_le_iff {B : Matrix (Fin d) (Fin d) ℝ} {p : ℙ ℝ (Fin d → ℝ)}
    {C : ℝ} (hC : 0 ≤ C) :
    projHyperplaneNorm B p ≤ C ↔ ∀ z ∈ dualHyperplane p.rep, ‖B *ᵥ z‖ ≤ C * ‖z‖ :=
  dualHyperplaneNorm_le_iff hC

/-- **Projective submultiplicativity along `GL(d, ℤ)` transpose step**:
`‖B₂ * (g_ℝ)ᵀ‖_{g • p} ≤ ‖B₂‖_p * ‖(g_ℝ)ᵀ‖_{g • p}`. -/
theorem projHyperplaneNorm_mul_transpose_le (B₂ : Matrix (Fin d) (Fin d) ℝ)
    (g : GeneralLinearGroup (Fin d) ℤ) (p : ℙ ℝ (Fin d → ℝ)) :
    projHyperplaneNorm (B₂ * ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ)
        (glIntAct g p) ≤
      projHyperplaneNorm B₂ p *
        projHyperplaneNorm ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
          (glIntAct g p) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [glIntAct_mk, projHyperplaneNorm_mk, projHyperplaneNorm_mk,
    projHyperplaneNorm_mk]
  exact dualHyperplaneNorm_mul_transpose_le B₂ _ v

/-- Supremum `‖B‖_S = sup_{p ∈ S} ‖B‖_p` of `projHyperplaneNorm` over `S ⊆ ℙ ℝ (Fin d → ℝ)`.
-/
noncomputable def projSetNorm (B : Matrix (Fin d) (Fin d) ℝ) (S : Set (ℙ ℝ (Fin d → ℝ))) : ℝ :=
  sSup (projHyperplaneNorm B '' S)
theorem projSetNorm_def (B : Matrix (Fin d) (Fin d) ℝ) (S : Set (ℙ ℝ (Fin d → ℝ))) :
    projSetNorm B S = sSup (projHyperplaneNorm B '' S) := by rfl
theorem bddAbove_image_projHyperplaneNorm (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Set (ℙ ℝ (Fin d → ℝ))) : BddAbove (projHyperplaneNorm B '' S) := by
  refine ⟨‖B‖, ?_⟩; rintro _ ⟨p, _, rfl⟩; exact projHyperplaneNorm_le_opNorm B p
theorem projSetNorm_nonneg (B : Matrix (Fin d) (Fin d) ℝ) (S : Set (ℙ ℝ (Fin d → ℝ))) :
    0 ≤ projSetNorm B S := by
  rw [projSetNorm_def]
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · exact (projHyperplaneNorm_nonneg B p).trans
      (le_csSup (bddAbove_image_projHyperplaneNorm B S) ⟨p, hp, rfl⟩)
theorem projHyperplaneNorm_le_projSetNorm {B : Matrix (Fin d) (Fin d) ℝ}
    {S : Set (ℙ ℝ (Fin d → ℝ))} {p : ℙ ℝ (Fin d → ℝ)} (hp : p ∈ S) :
    projHyperplaneNorm B p ≤ projSetNorm B S :=
  le_csSup (bddAbove_image_projHyperplaneNorm B S) ⟨p, hp, rfl⟩
theorem projSetNorm_mono {B : Matrix (Fin d) (Fin d) ℝ} {S₁ S₂ : Set (ℙ ℝ (Fin d → ℝ))}
    (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) : projSetNorm B S₁ ≤ projSetNorm B S₂ :=
  csSup_le_csSup (bddAbove_image_projHyperplaneNorm B S₂) (hS₁.image _) (Set.image_mono hsub)

/-- For `0 ≤ C`, `projSetNorm B S ≤ C` iff `∀ p ∈ S, projHyperplaneNorm B p ≤ C`. -/
theorem projSetNorm_le_iff {B : Matrix (Fin d) (Fin d) ℝ} {S : Set (ℙ ℝ (Fin d → ℝ))}
    {C : ℝ} (hC : 0 ≤ C) : projSetNorm B S ≤ C ↔ ∀ p ∈ S, projHyperplaneNorm B p ≤ C := by
  refine ⟨fun h p hp ↦ (projHyperplaneNorm_le_projSetNorm hp).trans h, fun h ↦ ?_⟩
  rw [projSetNorm_def]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hC]
  · refine csSup_le (hS.image _) ?_; rintro _ ⟨p, hp, rfl⟩; exact h p hp

end DualHyperplaneNorm

end Papers.arxiv_1506_03692
