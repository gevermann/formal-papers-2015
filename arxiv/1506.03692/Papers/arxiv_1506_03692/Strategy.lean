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

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Transposed Cocycle Contraction Strategy (Lemma 5)

Section 3 (Lemma 5, lines 270–306) of `arXiv:1506.03692v1` (*Some monoids of Pisot
matrices* by Artur Avila and Vincent Delecroix): propagation of `‖B_1(x)‖_{D_1(x)} ≤ 1` to
`‖B_n(x)‖_{D_n(x)} ≤ 1`, and the periodic eigenvalue bound showing nonempty periodic products
`wordGL A w` have at most one complex eigenvalue of modulus `> 1` (with algebraic multiplicity).

## Main declarations

* `projSetNorm_transpose_matCocycle_le_one`,
  `countP_one_lt_norm_roots_wordGL_le_one`,
  `subsingleton_one_lt_norm_spectrum_wordGL`,
  `strategy_sl`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 3 (Lemma 5, lines 270–306).
-/

public section

namespace Papers.arxiv_1506_03692

open Filter Matrix Polynomial Set Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.Operator

private lemma pow_map_glInt {d : ℕ} (g : GL (Fin d) ℤ) (r : ℕ) :
    ((g ^ r : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) =
      ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one]
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  | succ r ih => rw [pow_succ, pow_succ, Units.val_mul, ← ih]; ext a b; simp [Matrix.mul_apply]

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

section StrategyLemma

/-- **Transposed cocycle contraction propagation**: if `D` is adapted to `A : α → GL(d, ℤ)` and
each transposed generator `B^{(i)} = (A^{(i)})ᵀ` satisfies `‖B^{(i)}‖_{D^{(i)}} ≤ 1`, then for
every infinite word `x : ℕ → α` and every `n : ℕ`, `‖B_n(x)‖_{D_n(x)} ≤ 1`. -/
theorem projSetNorm_transpose_matCocycle_le_one {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D)
    (hB : ∀ i : α,
      projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (A i) '' D) ≤ 1)
    (x : ℕ → α) (n : ℕ) :
    projSetNorm
      ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (cocycleDomain A D n x) ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rw [matCocycle_zero, cocycleDomain_zero, projSetNorm_le_iff zero_le_one]
    intro p _; rw [projHyperplaneNorm_le_iff zero_le_one]; intro z _
    have hone : (((1 : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
      rw [Units.val_one]; ext i j; simp [Matrix.one_apply, eq_comm]
    rw [hone, Matrix.one_mulVec, one_mul]
  | succ n ih =>
    rw [cocycleDomain_succ_left, matCocycle_succ_left, projSetNorm_le_iff zero_le_one]
    rintro _ ⟨p, hp, rfl⟩
    have hmul_T :
        (((A (x 0) * matCocycle A n (TauCeti.Probability.shift α x) : GL (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ =
        ((matCocycle A n (TauCeti.Probability.shift α x) : Matrix (Fin d) (Fin d) ℤ).map
          (Int.cast : ℤ → ℝ))ᵀ *
          ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
      rw [Units.val_mul]; ext i j; simp [Matrix.mul_apply, mul_comm]
    rw [hmul_T]
    have h1 := (projHyperplaneNorm_le_projSetNorm hp).trans
      (ih (TauCeti.Probability.shift α x))
    have hpD : p ∈ D := by
      simpa only [cocycleDomain_zero] using
        cocycleDomain_antitone hD (TauCeti.Probability.shift α x) n.zero_le hp
    have h2 := (projHyperplaneNorm_le_projSetNorm
      (Set.mem_image_of_mem (glIntAct (A (x 0))) hpD)).trans (hB (x 0))
    exact (projHyperplaneNorm_mul_transpose_le _ (A (x 0)) p).trans
      ((mul_le_mul h1 h2 (projHyperplaneNorm_nonneg _ _) zero_le_one).trans_eq (one_mul 1))

private lemma countP_eq_sum_toFinset_filter_count (R : Multiset ℂ) (p : ℂ → Prop)
    [DecidablePred p] :
    R.countP p = ∑ μ ∈ R.toFinset.filter p, R.count μ := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsub : s.toFinset.filter p ⊆ (a ::ₘ s).toFinset.filter p :=
      Finset.filter_subset_filter p (Multiset.toFinset_subset.mpr (Multiset.subset_cons s a))
    have hsum_s : ∑ μ ∈ s.toFinset.filter p, s.count μ =
        ∑ μ ∈ (a ::ₘ s).toFinset.filter p, s.count μ :=
      Finset.sum_subset hsub fun μ hμ hnot ↦ by
        rw [Finset.mem_filter, Multiset.mem_toFinset] at hμ hnot
        exact Multiset.count_eq_zero.mpr fun hms ↦ hnot ⟨hms, hμ.2⟩
    rw [Multiset.countP_cons, ih, hsum_s, show ∑ μ ∈ (a ::ₘ s).toFinset.filter p,
        (a ::ₘ s).count μ = ∑ μ ∈ (a ::ₘ s).toFinset.filter p, s.count μ +
        ∑ μ ∈ (a ::ₘ s).toFinset.filter p, (if μ = a then 1 else 0) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [Multiset.count_cons, add_comm]]
    by_cases hpa : p a
    · have hmem : a ∈ (a ::ₘ s).toFinset.filter p :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a s), hpa⟩
      simp only [hpa, hmem, ↓reduceIte, Finset.sum_ite_eq']
    · have hnot : a ∉ (a ::ₘ s).toFinset.filter p := fun hm ↦ hpa (Finset.mem_filter.mp hm).2
      simp only [hpa, hnot, ↓reduceIte, Finset.sum_ite_eq']

private lemma finrank_finset_sup_eq_sum {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {g : ι → Submodule K V}
    (hg : iSupIndep g) (T : Finset ι) :
    Module.finrank K ↥(T.sup g) = ∑ i ∈ T, Module.finrank K (g i) := by
  classical
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sup_cons, Finset.sum_cons, ← ih]
    have hdisj : Disjoint (g a) (s.sup g) := by
      rw [Finset.sup_eq_iSup]
      exact hg.disjoint_biSup (show a ∉ (s : Set ι) from Finset.mem_coe.not.mpr ha)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (g a) (s.sup g)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim; exact hdim

private lemma norm_ofReal_vec {d : ℕ} (u : Fin d → ℝ) : ‖(fun i ↦ (u i : ℂ))‖ = ‖u‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
  · rw [Complex.norm_real]; exact norm_le_pi_norm u i
  · simpa only [Complex.norm_real] using norm_le_pi_norm (fun j ↦ (u j : ℂ)) i

/-- **Periodic strategy bound (with algebraic multiplicity)**: under the hypotheses of
`projSetNorm_transpose_matCocycle_le_one`, for any nonempty finite word `w : List α`, the periodic
product `wordGL A w` has at most one complex eigenvalue of modulus strictly greater than
`1`, counted with algebraic multiplicity. -/
theorem countP_one_lt_norm_roots_wordGL_le_one {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D)
    (hB : ∀ i : α,
      projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (A i) '' D) ≤ 1)
    {w : List α} (hw : w ≠ []) :
    (((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ)).charpoly.roots.countP
      fun z ↦ 1 < ‖z‖) ≤ 1 := by
  classical
  obtain ⟨p, hp_lim⟩ := hD.limitDomain_nonempty (List.periodicWord w hw)
  let Bw : Matrix (Fin d) (Fin d) ℝ :=
    ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
  have hBw_charpoly :
      ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ)).charpoly =
        (Bw.map Complex.ofReal).charpoly := by
    rw [show Bw.map Complex.ofReal =
      ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ))ᵀ by ext i j; simp [Bw],
      Matrix.charpoly_transpose]
  have horbit_real : ∀ (k : ℕ) {u : Fin d → ℝ}, u ∈ dualHyperplane p.rep →
      ‖(Bw ^ k) *ᵥ u‖ ≤ ‖u‖ := fun k {u} hu ↦ by
    have hpow_T : (((wordGL A w ^ k : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
        (Int.cast : ℤ → ℝ))ᵀ = Bw ^ k := by rw [pow_map_glInt, Matrix.transpose_pow]
    have hp_mem : p ∈ cocycleDomain A D (k * w.length) (List.periodicWord w hw) :=
      (mem_limitDomain_iff.mp hp_lim) (k * w.length)
    have hset_le := projSetNorm_transpose_matCocycle_le_one A hD hB (List.periodicWord w hw)
      (k * w.length)
    rw [matCocycle_mul_length_periodicWord, hpow_T] at hset_le
    simpa only [one_mul] using (projHyperplaneNorm_le_iff zero_le_one).mp
      ((projHyperplaneNorm_le_projSetNorm hp_mem).trans hset_le) u hu
  let fC : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' (Bw.map Complex.ofReal)
  let Sgt : Finset ℂ := fC.charpoly.roots.toFinset.filter (fun z ↦ 1 < ‖z‖)
  let Wgt : Submodule ℂ (Fin d → ℂ) := Sgt.sup fC.maxGenEigenspace
  have hcount_eq :
      (((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ)).charpoly.roots.countP
        fun z ↦ 1 < ‖z‖) = Module.finrank ℂ Wgt := by
    rw [hBw_charpoly, ← Matrix.charpoly_toLin' (Bw.map Complex.ofReal),
      countP_eq_sum_toFinset_filter_count,
      finrank_finset_sup_eq_sum (Module.End.independent_maxGenEigenspace fC) Sgt]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [Polynomial.count_roots, LinearMap.finrank_maxGenEigenspace_eq]
  rw [hcount_eq]
  let φ : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦ (fun i ↦ (p.rep i : ℂ)) ⬝ᵥ z
      map_add' := fun z₁ z₂ ↦ dotProduct_add _ z₁ z₂
      map_smul' := fun c z ↦ by simp [dotProduct_smul] }
  let HC : Submodule ℂ (Fin d → ℂ) := LinearMap.ker φ
  have hHC_dim : d - 1 ≤ Module.finrank ℂ HC := by
    have hsum := φ.finrank_range_add_finrank_ker
    have hr_le : Module.finrank ℂ (LinearMap.range φ) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    rw [Module.finrank_fin_fun] at hsum; dsimp only [HC]; omega
  let BddSub : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∃ C : ℝ, ∀ k : ℕ, ‖(fC ^ k) v‖ ≤ C}
      zero_mem' := ⟨0, fun _ ↦ by simp⟩
      add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun k ↦ by
        rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ k) (h₂ k))⟩
      smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨‖c‖ * C, fun k ↦ by
        rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg c)⟩ }
  have hHC_le_Bdd : HC ≤ BddSub := fun z hz ↦ by
    rw [LinearMap.mem_ker] at hz
    let z_re : Fin d → ℝ := fun i ↦ (z i).re
    let z_im : Fin d → ℝ := fun i ↦ (z i).im
    have hre_mem : z_re ∈ dualHyperplane p.rep := by
      rw [mem_dualHyperplane_iff]; simpa [φ, z_re, dotProduct] using congrArg Complex.re hz
    have him_mem : z_im ∈ dualHyperplane p.rep := by
      rw [mem_dualHyperplane_iff]; simpa [φ, z_im, dotProduct] using congrArg Complex.im hz
    refine ⟨‖z_re‖ + ‖z_im‖, fun k ↦ ?_⟩
    have hsplit : ((Bw ^ k).map Complex.ofReal) *ᵥ z =
        (fun i ↦ (((Bw ^ k) *ᵥ z_re) i : ℂ)) +
          Complex.I • (fun i ↦ (((Bw ^ k) *ᵥ z_im) i : ℂ)) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj : z j = (z_re j : ℂ) + Complex.I * (z_im j : ℂ) := by
        simp [z_re, z_im, mul_comm Complex.I]
      rw [hzj]; ring
    rw [toLin'_map_ofReal_pow_apply, hsplit]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Complex.norm_I, one_mul, norm_ofReal_vec, norm_ofReal_vec]
      exact add_le_add (horbit_real k hre_mem) (horbit_real k him_mem))
  by_contra hgt1; push Not at hgt1
  have hsup_le : Module.finrank ℂ ↥(Wgt ⊔ HC) ≤ d := (Submodule.finrank_le _).trans (by simp)
  have hinf_pos : 1 ≤ Module.finrank ℂ ↥(Wgt ⊓ HC) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Wgt HC; omega
  let I : Submodule ℂ (Fin d → ℂ) := Wgt ⊓ BddSub
  have hI_pos : 1 ≤ Module.finrank ℂ I :=
    hinf_pos.trans (Submodule.finrank_mono (inf_le_inf_left Wgt hHC_le_Bdd))
  have _ : Nontrivial I := Module.nontrivial_of_finrank_pos (zero_lt_one.trans_le hI_pos)
  have hI_maps : Set.MapsTo fC I I := by
    rintro v ⟨hvW, C, hC⟩
    refine ⟨?_, C, fun k ↦ ?_⟩
    · have hmap_W : Submodule.map fC Wgt ≤ Wgt := by
        dsimp only [Wgt]; rw [Finset.sup_eq_iSup, Submodule.map_iSup]
        refine iSup_le fun μ ↦ ?_; rw [Submodule.map_iSup]
        refine iSup_le fun hμ ↦
          (le_iSup₂ (f := fun z (_ : z ∈ Sgt) ↦ fC.maxGenEigenspace z) μ hμ).trans' ?_
        rintro _ ⟨u, hu, rfl⟩; exact Module.End.mapsTo_maxGenEigenspace_of_comm rfl μ hu
      exact hmap_W ⟨v, hvW, rfl⟩
    · have hk1 := hC (k + 1); rw [pow_succ, _root_.mul_apply_eq_comp] at hk1; exact hk1
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (fC.restrict hI_maps)
  obtain ⟨u, hu_eig, hu_ne⟩ := hν.exists_hasEigenvector
  have hu0_ne : (u : Fin d → ℂ) ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  have hfC_u : fC u.1 = ν • u.1 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu_eig)
  obtain ⟨huW, C, hC⟩ := u.2
  have hu_pow : ∀ k : ℕ, ‖ν‖ ^ k * ‖(‖u.1‖ : ℂ)‖ ≤ C := fun k ↦ by
    have hpow : (fC ^ k) u.1 = (ν ^ k) • u.1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp, ih, map_smul, hfC_u, smul_smul, pow_succ]
    have hk := hC k; rw [hpow, norm_smul, norm_pow] at hk
    simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u.1)] using hk
  have hν_le_one : ‖ν‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact (norm_ne_zero_iff.mpr hu0_ne) (Complex.ofReal_eq_zero.mp
      (Complex.eq_zero_of_one_lt_norm_of_pow_mul_norm_le hgt hu_pow))
  have hu_max : u.1 ∈ fC.maxGenEigenspace ν :=
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hfC_u)
  have hν_mem : ν ∈ Sgt := by
    by_contra hnot
    have hdisj : Disjoint (fC.maxGenEigenspace ν) Wgt := by
      dsimp only [Wgt]; rw [Finset.sup_eq_iSup]
      exact (Module.End.independent_maxGenEigenspace fC).disjoint_biSup
        (show ν ∉ (Sgt : Set ℂ) from Finset.mem_coe.not.mpr hnot)
    exact hu0_ne (Submodule.disjoint_def.mp hdisj u.1 hu_max huW)
  exact ((Finset.mem_filter.mp hν_mem).2).not_ge hν_le_one

/-- **Periodic strategy bound (spectrum subsingleton)**: under the hypotheses of
`projSetNorm_transpose_matCocycle_le_one`, for any nonempty finite word `w : List α`, the set of
complex eigenvalues of `wordGL A w` with modulus `> 1` is a subsingleton. -/
theorem subsingleton_one_lt_norm_spectrum_wordGL {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted A D)
    (hB : ∀ i : α, projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (glIntAct (A i) '' D) ≤ 1)
    {w : List α} (hw : w ≠ []) :
    {z ∈ spectrum ℂ ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ)) |
      1 < ‖z‖}.Subsingleton := by
  intro z₁ ⟨hz₁_spec, hz₁_gt⟩ z₂ ⟨hz₂_spec, hz₂_gt⟩; by_contra hne
  let MC : Matrix (Fin d) (Fin d) ℂ :=
    (wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ)
  have hz₁_mem : z₁ ∈ MC.charpoly.roots := (Polynomial.mem_roots MC.charpoly_monic.ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz₁_spec)
  have hz₂_erase : z₂ ∈ MC.charpoly.roots.erase z₁ :=
    (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr
      ((Polynomial.mem_roots MC.charpoly_monic.ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz₂_spec))
  have hle_roots : z₁ ::ₘ z₂ ::ₘ 0 ≤ MC.charpoly.roots := by
    rw [← Multiset.cons_erase hz₁_mem]
    exact Multiset.cons_le_cons z₁ (Multiset.singleton_le.mpr hz₂_erase)
  have h2 : 2 ≤ MC.charpoly.roots.countP (fun z ↦ 1 < ‖z‖) := by
    have hpair : (z₁ ::ₘ z₂ ::ₘ (0 : Multiset ℂ)).countP (fun z ↦ 1 < ‖z‖) = 2 := by
      rw [Multiset.countP_cons_of_pos (p := fun z ↦ 1 < ‖z‖) (z₂ ::ₘ 0) hz₁_gt,
        Multiset.countP_cons_of_pos (p := fun z ↦ 1 < ‖z‖) 0 hz₂_gt, Multiset.countP_zero]
    exact hpair ▸ Multiset.countP_le_of_le (p := fun z ↦ 1 < ‖z‖) hle_roots
  have h1 := countP_one_lt_norm_roots_wordGL_le_one A hD hB hw; dsimp only [MC] at h2; omega

/-- **`SL(d, ℤ)` cocycle contraction strategy**: for `A : α → SL(d, ℤ)` and an adapted domain `D`
such that `‖(A i)ᵀ‖_{A i '' D} ≤ 1` for all `i : α`, every level-`n` transposed cocycle satisfies
`‖B_n(x)‖_{D_n(x)} ≤ 1`, and every nonempty finite-word product has at most one complex eigenvalue
of modulus strictly greater than `1` (both with algebraic multiplicity and as a set). -/
theorem strategy_sl {α : Type*} {d : ℕ}
    (A : α → SpecialLinearGroup (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted (fun i ↦ SpecialLinearGroup.toGL (A i)) D)
    (hB : ∀ i : α, projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (glIntAct (SpecialLinearGroup.toGL (A i)) '' D) ≤ 1) :
    (∀ (x : ℕ → α) (n : ℕ), projSetNorm
      ((matCocycle (fun i ↦ SpecialLinearGroup.toGL (A i)) n x :
        Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (cocycleDomain (fun i ↦ SpecialLinearGroup.toGL (A i)) D n x) ≤ 1) ∧
    (∀ {w : List α}, w ≠ [] → (((wordGL (fun i ↦ SpecialLinearGroup.toGL (A i)) w :
      Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ)).charpoly.roots.countP
        fun z ↦ 1 < ‖z‖) ≤ 1) ∧
    (∀ {w : List α}, w ≠ [] → {z ∈ spectrum ℂ ((wordGL (fun i ↦ SpecialLinearGroup.toGL (A i)) w :
      Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ)) | 1 < ‖z‖}.Subsingleton) :=
  ⟨projSetNorm_transpose_matCocycle_le_one _ hD hB,
    fun hw ↦ countP_one_lt_norm_roots_wordGL_le_one _ hD hB hw,
    fun hw ↦ subsingleton_one_lt_norm_spectrum_wordGL _ hD hB hw⟩
end StrategyLemma

end Papers.arxiv_1506_03692
