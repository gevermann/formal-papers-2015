module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Landsberg and Giorgio Ottaviani,
   "New Lower Bounds for the Border Rank of Matrix Multiplication", toc-v011a011, DOI:
   https://doi.org/10.4086/toc.2015.v011a011. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v011a011.MatrixMultiplication
public import Papers.toc_v011a011.RepHelpers
public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic

/-!
# Representation-theoretic analysis of the Koszul kernel (Section 4)

This module formalizes Section 4 of J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the
Border Rank of Matrix Multiplication* (Theory of Computing, 2015,
`doi:10.4086/toc.2015.v011a011`):

## Main definitions

* `Papers.toc_v011a011.domRep`, `Papers.toc_v011a011.codRep`, and
  `Papers.toc_v011a011.psiRepMap`: the $\mathrm{GL}(M) \times \mathrm{GL}(U)$-equivariant
  Koszul map $\psi_p : \Lambda^p(M \otimes U) \otimes U \to M^* \otimes \Lambda^{p+1}(M \otimes U)$.
* `Papers.toc_v011a011.koszulDomRep` and `Papers.toc_v011a011.koszulCodRep`: the
  $\mathrm{GL}(M) \times \mathrm{GL}(U) \times \mathrm{GL}(L)$-representations on the domain and
  codomain of $(M_{\langle m, n, l \rangle})_A^{\wedge p}$.
* `Papers.toc_v011a011.addFirstRowBox`, `addFirstRowPartition`, and `kernelPartitions`:
  the partitions $\pi = (m, \nu_1, \dots, \nu_{n-1}) \vdash p$ and $\pi + (1)$ indexing the
  kernel summands in Lemma 4.2.

## Main results

* `Papers.toc_v011a011.koszulFlattening_matrixMulTensor_isIntertwining`:
  $\mathrm{GL}(M) \times \mathrm{GL}(U) \times \mathrm{GL}(L)$-equivariance of
  $(M_{\langle m, n, l \rangle})_A^{\wedge p}$.
* `Papers.toc_v011a011.lemma_4_2` and `Papers.toc_v011a011.lemma_4_2_finrank_ker`:
  **Lemma 4.2**, showing that $\ker (M_{\langle m, n, l \rangle})_A^{\wedge p}$ contains a
  $\mathrm{GL}(M) \times \mathrm{GL}(U) \times \mathrm{GL}(L)$-equivariant copy of
  $\bigoplus_{\pi} S_{\pi'} M \otimes S_{\pi + (1)} U \otimes L$.
-/

public section

open scoped TensorProduct BigOperators DirectSum Matrix
open TauCeti

namespace Papers.toc_v011a011

private theorem tmul_ne_zero {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {v₁ : V₁} {v₂ : V₂} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    v₁ ⊗ₜ[ℂ] v₂ ≠ 0 := by
  intro h0
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ V₁, f v₁ ≠ 0 := by
    by_contra! H; exact h₁ ((Module.forall_dual_apply_eq_zero_iff ℂ v₁).mp H)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℂ V₂, g v₂ ≠ 0 := by
    by_contra! H; exact h₂ ((Module.forall_dual_apply_eq_zero_iff ℂ v₂).mp H)
  have hval : TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b ↦ f a * g b)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])) (v₁ ⊗ₜ[ℂ] v₂) =
      f v₁ * g v₂ := rfl
  rw [h0, map_zero] at hval; exact mul_ne_zero hf hg hval.symm

section PsiRepAndLemma42

/-- Canonical coordinate equivalence `(Fin m → ℂ) ⊗ (Fin n → ℂ) ≃ₗ[ℂ] (Fin m × Fin n → ℂ)`. -/
noncomputable def muEquiv (m n : ℕ) :
    ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] (Fin m × Fin n → ℂ) :=
  ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))).equivFun

@[simp]
theorem muEquiv_tmul (m n : ℕ) (v : Fin m → ℂ) (u : Fin n → ℂ) (q : Fin m × Fin n) :
    muEquiv m n (v ⊗ₜ[ℂ] u) q = v q.1 * u q.2 := by
  rcases q with ⟨i, j⟩
  rw [muEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  simp [mul_comm]

/-- The domain representation $\Lambda^p(M \otimes U) \otimes U$ of
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def domRep (m n p : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ)
      (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) :=
  Representation.tprod ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p)
    ((stdRep ℂ n).comp (MonoidHom.snd (GL (Fin m) ℂ) (GL (Fin n) ℂ)) : Representation ℂ _ _)

/-- Action of `domRep m n p` on pure tensors `ω ⊗ₜ u`. -/
@[simp]
theorem domRep_apply_tmul (m n p : ℕ) (g : GL (Fin m) ℂ × GL (Fin n) ℂ)
    (ω : ⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) (u : Fin n → ℂ) :
    domRep m n p g (ω ⊗ₜ[ℂ] u) =
      (exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) g) ω) ⊗ₜ[ℂ] (stdRep ℂ n g.2 u) := by
  simp only [domRep, Representation.tprod_apply, Representation.exteriorPower_apply,
    TensorProduct.map_tmul]; rfl

/-- `domRep m n p` is bi-rational. -/
theorem isBiRationalRep_domRep (m n p : ℕ) : IsBiRationalRep (domRep m n p) :=
  ((IsBiRationalRep.extTprod_isBiRational (isPolynomialRep_stdRep (n := m)).isRationalRep
    (isPolynomialRep_stdRep (n := n)).isRationalRep).exteriorPower p).tprod
    (IsBiRationalRep.comp_snd (isPolynomialRep_stdRep (n := n)).isRationalRep)

/-- Character of `domRep m n p` factors as the character of $\Lambda^p(M \otimes U)$ times the
character of $U$. -/
theorem char_domRep (m n p : ℕ) (g : GL (Fin m) ℂ × GL (Fin n) ℂ) :
    (domRep m n p).character g =
      ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p).character g *
        (stdRep ℂ n).character g.2 := by
  rw [domRep, Representation.char_tensor, Pi.mul_apply]; rfl

/-- The codomain representation $M^* \otimes \Lambda^{p+1}(M \otimes U)$ of
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def codRep (m n p : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ)
      (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
  Representation.tprod
    ((stdDualRep ℂ m).comp (MonoidHom.fst (GL (Fin m) ℂ) (GL (Fin n) ℂ)) : Representation ℂ _ _)
    ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower (p + 1))

/-- The $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-equivariant Koszul map
$\psi_p : \Lambda^p(M \otimes U) \otimes U \to M^* \otimes \Lambda^{p+1}(M \otimes U)$
(Section 3, eq. 3.2 and Section 4). -/
noncomputable def psiRepMap (m n p : ℕ) :
    (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) →ₗ[ℂ]
      (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
  TensorProduct.lift
    { toFun := fun ω ↦
        { toFun := fun u ↦
            ∑ i : Fin m, (Pi.basisFun ℂ (Fin m)).dualBasis i ⊗ₜ[ℂ]
              wedgeRight p ω (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u)
          map_add' := fun u₁ u₂ ↦ by
            simp only [TensorProduct.tmul_add, map_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [RingHom.id_apply, TensorProduct.tmul_smul, map_smul, Finset.smul_sum] }
      map_add' := fun ω₁ ω₂ ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun c ω ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, TensorProduct.tmul_smul, Finset.smul_sum] }

@[simp]
theorem psiRepMap_tmul (m n p : ℕ) (ω : ⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) (u : Fin n → ℂ) :
    psiRepMap m n p (ω ⊗ₜ[ℂ] u) =
      ∑ i : Fin m, (Pi.basisFun ℂ (Fin m)).dualBasis i ⊗ₜ[ℂ]
        wedgeRight p ω (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u) := by
  simp [psiRepMap]

/-- Canonical trace-element invariance: for any `g ∈ GL (Fin m) ℂ`,
`∑ i, (stdDualRep g (e_i^*)) ⊗ₜ (stdRep g (e_i)) = ∑ j, e_j^* ⊗ₜ e_j`. -/
private theorem sum_dualBasis_tmul_basisFun_invariant (m : ℕ) (g : GL (Fin m) ℂ) :
    (∑ i : Fin m, stdDualRep ℂ m g ((Pi.basisFun ℂ (Fin m)).dualBasis i) ⊗ₜ[ℂ]
        stdRep ℂ m g (Pi.basisFun ℂ (Fin m) i)) =
      ∑ j : Fin m, (Pi.basisFun ℂ (Fin m)).dualBasis j ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin m) j := by
  let b := Pi.basisFun ℂ (Fin m)
  have hdual : ∀ i : Fin m,
      stdDualRep ℂ m g (b.dualBasis i) =
        ∑ k : Fin m, ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k • b.dualBasis k := by
    intro i
    apply b.ext
    intro k
    rw [stdDualRep_apply, Module.Dual.transpose_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.dualBasis_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hmul : (((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ b k) =
        fun r ↦ ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) r k := by
      ext r; simp [b, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    change (b.dualBasis i) (((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ b k) = _
    rw [hmul, Module.Basis.dualBasis_apply]
    rfl
  have hstd : ∀ i : Fin m,
      stdRep ℂ m g (b i) =
        ∑ j : Fin m, (g : Matrix (Fin m) (Fin m) ℂ) j i • b j := by
    intro i
    ext j
    simp [b, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply]
  change (∑ i : Fin m, stdDualRep ℂ m g (b.dualBasis i) ⊗ₜ[ℂ] stdRep ℂ m g (b i)) =
    ∑ j : Fin m, b.dualBasis j ⊗ₜ[ℂ] b j
  have hstep : (∑ i : Fin m, stdDualRep ℂ m g (b.dualBasis i) ⊗ₜ[ℂ] stdRep ℂ m g (b i)) =
      ∑ k : Fin m, ∑ j : Fin m,
        (∑ i : Fin m, (g : Matrix (Fin m) (Fin m) ℂ) j i *
          ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k) •
          (b.dualBasis k ⊗ₜ[ℂ] b j) := by
    trans ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m,
        ((g : Matrix (Fin m) (Fin m) ℂ) j i *
          ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k) •
          (b.dualBasis k ⊗ₜ[ℂ] b j)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdual i, hstd i, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul]
  rw [hstep]
  have hginv : (g : Matrix (Fin m) (Fin m) ℂ) *
      ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1 := by simp
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : ∀ j : Fin m,
      (∑ i : Fin m, (g : Matrix (Fin m) (Fin m) ℂ) j i *
        ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k) =
        if j = k then 1 else 0 := fun j ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hginv j) k
  simp_rw [hmul]
  rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · simp
  · intro j _ hjk; simp [hjk]

/-- `psiRepMap m n p` is `GL (Fin m) ℂ × GL (Fin n) ℂ`-equivariant. -/
theorem psiRepMap_isIntertwining (m n p : ℕ) :
    (domRep m n p).IsIntertwiningMap (codRep m n p) (psiRepMap m n p) := by
  refine ⟨fun ⟨g₁, g₂⟩ z ↦ ?_⟩
  refine TensorProduct.inductionOn z (fun ω u ↦ ?_) (fun x y hx hy ↦ by
    rw [map_add, map_add, map_add, map_add, hx, hy])
  simp only [domRep, codRep, Representation.tprod_apply, MonoidHom.comp_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd, Representation.exteriorPower_apply,
    TensorProduct.map_tmul, psiRepMap_tmul, map_sum]
  simp_rw [map_wedgeRight, extTprod_apply_tmul]
  let Φ : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] (Fin m → ℂ)) →ₗ[ℂ]
      (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
    TensorProduct.lift
      { toFun := fun α ↦
          { toFun := fun v ↦
              α ⊗ₜ[ℂ] wedgeRight p
                (exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) (g₁, g₂)) ω)
                (v ⊗ₜ[ℂ] stdRep ℂ n g₂ u)
            map_add' := fun v₁ v₂ ↦ by
              simp [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add]
            map_smul' := fun c v ↦ by
              simp [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul] }
        map_add' := fun α₁ α₂ ↦ by
          apply LinearMap.ext; intro v; simp [TensorProduct.add_tmul]
        map_smul' := fun c α ↦ by
          apply LinearMap.ext; intro v; simp [← TensorProduct.smul_tmul'] }
  have hΦ := congrArg Φ (sum_dualBasis_tmul_basisFun_invariant m g₁)
  simp only [map_sum, Φ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk] at hΦ
  exact hΦ.symm

/-- `psiRepMap m n p` bundled as a `Representation.IntertwiningMap`. -/
noncomputable def psiRepIntertwining (m n p : ℕ) :
    Representation.IntertwiningMap (domRep m n p) (codRep m n p) :=
  (psiRepMap m n p).intertwiningMap_of_isIntertwiningMap (domRep m n p) (codRep m n p)
    (psiRepMap_isIntertwining m n p).isIntertwining

/-- `psiRepMap m n p` and `psiMap m n p` are linearly conjugate, hence have equal kernel
dimensions. -/
theorem finrank_ker_psiRepMap_eq_psiMap (m n p : ℕ) :
    Module.finrank ℂ (LinearMap.ker (psiRepMap m n p)) =
      Module.finrank ℂ (LinearMap.ker (psiMap m n p)) := by
  let extMu (k : ℕ) :
      ⋀[ℂ]^k ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] ⋀[ℂ]^k (Fin m × Fin n → ℂ) :=
    LinearEquiv.ofLinearMap
      (exteriorPower.map k (muEquiv m n).toLinearMap)
      (exteriorPower.map k (muEquiv m n).symm.toLinearMap)
      (by rw [← exteriorPower.map_comp]; simp)
      (by rw [← exteriorPower.map_comp]; simp)
  let eDom : (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ]
      (⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :=
    TensorProduct.congr (extMu p) (LinearEquiv.refl ℂ _)
  let eCod : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ≃ₗ[ℂ]
      ((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) :=
    TensorProduct.congr (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun (extMu (p + 1))
  have hcomm : eCod.toLinearMap.comp (psiRepMap m n p) = (psiMap m n p).comp eDom.toLinearMap := by
    apply TensorProduct.ext'
    intro ω u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eDom, eCod,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, psiRepMap_tmul, psiMap_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdual_eq : (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun
        ((Pi.basisFun ℂ (Fin m)).dualBasis i) = Pi.single i (1 : ℂ) := by
      ext j
      simp [Module.Basis.equivFun_apply, Pi.single_apply, eq_comm]
    have hmu_eq : muEquiv m n (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u) =
        fun q : Fin m × Fin n ↦ if q.1 = i then u q.2 else 0 := by
      funext ⟨i', j'⟩
      simp only [muEquiv_tmul, Pi.basisFun_apply, Pi.single_apply]
      by_cases h : i' = i <;> simp [h]
    rw [hdual_eq]
    congr 1
    rw [← hmu_eq]
    exact map_wedgeRight p (muEquiv m n).toLinearMap ω (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u)
  have hker_map : (LinearMap.ker (psiRepMap m n p)).map eDom.toLinearMap =
      LinearMap.ker (psiMap m n p) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := LinearMap.congr_fun hcomm y
      simp only [LinearMap.comp_apply, hy, map_zero] at this
      exact this.symm
    · intro hx
      refine ⟨eDom.symm x, ?_, eDom.apply_symm_apply x⟩
      apply eCod.injective
      rw [map_zero]
      have := LinearMap.congr_fun hcomm (eDom.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] at this
      rw [this, hx]
  rw [← hker_map, LinearEquiv.finrank_map_eq]

/-- Relation between `ker (koszulFlattening p (matrixMulTensor m n l))` and
`ker (psiRepMap m n p)`: the kernel dimension multiplies by `l`. -/
theorem finrank_ker_koszulFlattening_eq_mul_psiRepMap (m n l p : ℕ) :
    Module.finrank ℂ (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))) =
      l * Module.finrank ℂ (LinearMap.ker (psiRepMap m n p)) := by
  have hfac := koszulFlattening_matrixMulTensor_factorization m n l p
  dsimp only at hfac
  set domEquiv : (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) ≃ₗ[ℂ]
      ((⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
    (TensorProduct.congr
      ((Module.Basis.dualBasis (Pi.basisFun ℂ (Fin n × Fin l))).equivFun.trans
        ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm)
      (LinearEquiv.refl ℂ _)).trans
      ((TensorProduct.comm ℂ _ _).trans (TensorProduct.assoc ℂ _ _ _).symm)
  set codEquiv : (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)) ≃ₗ[ℂ]
      (((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
    (TensorProduct.congr (LinearEquiv.refl ℂ _)
      ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm).trans
      ((TensorProduct.assoc ℂ _ _ _).symm.trans
        (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)))
  have hker_eq : (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))).map
      domEquiv.toLinearMap = LinearMap.ker ((psiMap m n p).rTensor (Fin l → ℂ)) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := LinearMap.congr_fun hfac y
      simp only [LinearMap.comp_apply, hy, map_zero] at this
      exact this.symm
    · intro hx
      refine ⟨domEquiv.symm x, ?_, domEquiv.apply_symm_apply x⟩
      apply codEquiv.injective
      rw [LinearEquiv.map_zero]
      have := LinearMap.congr_fun hfac (domEquiv.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] at this
      rw [this, hx]
  -- Compute `finrank (ker (f.rTensor L)) = l * finrank (ker f)` via rank-nullity + `range`.
  have hrange_eq : Module.finrank ℂ (LinearMap.range ((psiMap m n p).rTensor (Fin l → ℂ))) =
      Module.finrank ℂ (LinearMap.range (psiMap m n p)) * l := by
    -- Use `ker (f.rTensor (Fin l → ℂ)) ≃ Fin l → ker f`.
    let eDomL : ((⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) ≃ₗ[ℂ]
        (Fin l → (⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
      TensorProduct.piScalarRight ℂ ℂ _ (Fin l)
    let eCodL : (((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) ≃ₗ[ℂ]
        (Fin l → ((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ))) :=
      TensorProduct.piScalarRight ℂ ℂ _ (Fin l)
    have hpi : eCodL.toLinearMap.comp ((psiMap m n p).rTensor (Fin l → ℂ)) =
        (LinearMap.piMap fun _ : Fin l ↦ psiMap m n p).comp eDomL.toLinearMap := by
      apply TensorProduct.ext'
      intro x v
      ext k
      simp [eDomL, eCodL, LinearMap.coe_piMap, Pi.map_apply]
    have hmap_r : (LinearMap.range ((psiMap m n p).rTensor (Fin l → ℂ))).map eCodL.toLinearMap =
        LinearMap.range (LinearMap.piMap fun _ : Fin l ↦ psiMap m n p) := by
      rw [← LinearMap.range_comp, hpi, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have hpi_range : LinearMap.range (LinearMap.piMap fun _ : Fin l ↦ psiMap m n p) =
        Submodule.pi Set.univ fun _ : Fin l ↦ LinearMap.range (psiMap m n p) := by
      ext f
      simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · rintro ⟨g, rfl⟩ k; exact ⟨g k, rfl⟩
      · intro h; choose g hg using h; exact ⟨g, funext hg⟩
    let eRan : (Submodule.pi Set.univ fun _ : Fin l ↦ LinearMap.range (psiMap m n p)) ≃ₗ[ℂ]
        (Fin l → LinearMap.range (psiMap m n p)) :=
      { toFun := fun f k ↦ ⟨f.1 k, f.2 k (Set.mem_univ k)⟩
        invFun := fun g ↦ ⟨fun k ↦ (g k).1, fun k _ ↦ (g k).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [← LinearEquiv.finrank_map_eq eCodL, hmap_r, hpi_range, eRan.finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker ((psiMap m n p).rTensor (Fin l → ℂ))
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (psiMap m n p)
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, hrange_eq] at hrn1
  rw [← LinearEquiv.finrank_map_eq domEquiv, hker_eq, finrank_ker_psiRepMap_eq_psiMap]
  nlinarith

/-- **Target weight bound on `codRep m n p`**: for any `ν, μ : YoungDiagram` with `m < μ.rowLen 0`,
every `GL m ℂ × GL n ℂ`-intertwining map from `S_ν M ⊗ S_μ U` to `codRep m n p` is zero. -/
theorem intertwining_codRep_eq_zero_of_lt_rowLen {m n p : ℕ} {ν μ : YoungDiagram}
    (hμ_row : m < μ.rowLen 0)
    (φ : Representation.IntertwiningMap
      (extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ)) (codRep m n p)) :
    φ = 0 := by
  classical
  -- If `ν.colLen 0 > m` or `μ.colLen 0 > n`, the domain is zero.
  by_cases hν : ν.colLen 0 ≤ m
  swap
  · have hbot : weylModuleOfShape ℂ m ν = ⊥ :=
      (weylModuleOfShape_eq_bot_iff ℂ m ν).mpr (Nat.lt_of_not_le hν)
    have hsub : Subsingleton (weylModuleOfShape ℂ m ν).toSubmodule := by
      rw [hbot, Subrepresentation.toSubmodule_bot]; infer_instance
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro a b
    rw [Subsingleton.elim a 0, TensorProduct.zero_tmul, map_zero, map_zero]
  by_cases hμ : μ.colLen 0 ≤ n
  swap
  · have hbot : weylModuleOfShape ℂ n μ = ⊥ :=
      (weylModuleOfShape_eq_bot_iff ℂ n μ).mpr (Nat.lt_of_not_le hμ)
    have hsub : Subsingleton (weylModuleOfShape ℂ n μ).toSubmodule := by
      rw [hbot, Subrepresentation.toSubmodule_bot]; infer_instance
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro a b
    rw [Subsingleton.elim b 0, TensorProduct.tmul_zero, map_zero, map_zero]
  -- Both Weyl modules are irreducible, so `extTprod` is irreducible.
  have hirr : (extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ)).IsIrreducible :=
    isIrreducible_extTprod ((isIrreducible_weylRepOfShape_iff ν).mpr hν)
      ((isIrreducible_weylRepOfShape_iff μ).mpr hμ)
  -- Since `ker φ` is a subrepresentation of an irreducible representation, either `φ = 0` or `φ`
  -- is injective. Suppose `φ ≠ 0` and derive a contradiction at `(1, diagGL t)`, `t = (2,1,...,1)`.
  by_contra hφne
  let kerSub : Subrepresentation (extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ)) :=
    { toSubmodule := LinearMap.ker φ.toLinearMap
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [LinearMap.mem_ker] at hv ⊢
        have hcomp := LinearMap.congr_fun (φ.isIntertwining' g) v
        simp only [LinearMap.comp_apply] at hcomp
        rw [hcomp, hv, map_zero] }
  have hker_bot : kerSub = ⊥ := (eq_bot_or_eq_top kerSub).resolve_right fun htop ↦ by
    apply hφne
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ kerSub.toSubmodule := by rw [htop]; trivial
    exact hv
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp
    (congrArg Subrepresentation.toSubmodule hker_bot)
  -- Pick nonzero `v₀ ∈ S_ν M` and highest-weight vector `u₀ ∈ (S_μ U)_{weightOfShape n μ}`.
  have : Nontrivial (weylModuleOfShape ℂ m ν).toSubmodule :=
    ((isIrreducible_weylRepOfShape_iff ν).mpr hν).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : (weylModuleOfShape ℂ m ν).toSubmodule)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := ℂ) hμ)
  have hw_ne : φ (v₀ ⊗ₜ[ℂ] u₀) ≠ 0 := by
    intro h0
    exact tmul_ne_zero hv₀ hu₀_ne (hinj (h0.trans (map_zero φ).symm))
  -- Note `0 < n` because `0 < m + 1 ≤ μ.rowLen 0`, so `(0, 0) ∈ μ`, so `1 ≤ μ.colLen 0 ≤ n`.
  have hn_pos : 0 < n := by
    have h00 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hcol : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h00
    omega
  -- Choose `t : Fin n → ℂˣ` with `t 0 = 2` and `t j = 1` for `j ≠ 0`.
  let twoU : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let t : Fin n → ℂˣ := fun j ↦ if j = ⟨0, hn_pos⟩ then twoU else 1
  -- Compute the action of `(1, diagGL t)` on `w := φ (v₀ ⊗ₜ u₀)`.
  set w := φ (v₀ ⊗ₜ[ℂ] u₀)
  have hw_eig : codRep m n p (1, diagGL t) w = ((2 : ℂ) ^ (μ.rowLen 0)) • w := by
    have h1 := LinearMap.congr_fun (φ.isIntertwining' (1, diagGL t)) (v₀ ⊗ₜ[ℂ] u₀)
    simp only [LinearMap.comp_apply] at h1
    have h2 : extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ) (1, diagGL t)
        (v₀ ⊗ₜ[ℂ] u₀) = ((weightChar ℂ (weightOfShape n μ).1 t : ℂˣ) : ℂ) • (v₀ ⊗ₜ[ℂ] u₀) := by
      simp only [extTprod_apply_tmul, map_one, one_apply_eq_self,
        apply_of_mem_weightSpace hu₀_mem t, TensorProduct.tmul_smul]
    rw [h2, map_smul] at h1
    have hwt : ((weightChar ℂ (weightOfShape n μ).1 t : ℂˣ) : ℂ) = (2 : ℂ) ^ (μ.rowLen 0) := by
      rw [weightChar_apply, torusCharacter_def]
      rw [Finset.prod_eq_single (⟨0, hn_pos⟩ : Fin n) _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · simp [t, twoU, weightOfShape_apply]
      · intro j _ hj; simp [t, hj]
    rw [hwt] at h1
    exact h1.symm
  -- Now expand `w` in the standard basis of `M* ⊗ ⋀^(p + 1)(M ⊗ U)`:
  let _ : LinearOrder (Fin m × Fin n) :=
    LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  let bM := Pi.basisFun ℂ (Fin m)
  let bU := Pi.basisFun ℂ (Fin n)
  let bMU := bM.tensorProduct bU
  let bExt := bMU.exteriorPower (p + 1)
  let bCod := bM.dualBasis.tensorProduct bExt
  have hex_coord : ∃ idx, bCod.repr w idx ≠ 0 := by
    by_contra! H
    exact hw_ne (bCod.repr.injective (by rw [LinearEquiv.map_zero]; exact Finsupp.ext H))
  obtain ⟨⟨a, S⟩, hcoord_ne⟩ := hex_coord
  have hdiag_ext : ∀ (S' : Set.powersetCard (Fin m × Fin n) (p + 1)),
      exteriorPower.map (p + 1) (extTprod (stdRep ℂ m) (stdRep ℂ n) (1, diagGL t)) (bExt S') =
        ((2 : ℂ) ^ (S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card) •
          bExt S' := by
    intro S'
    have hmu : ∀ q : Fin m × Fin n,
        extTprod (stdRep ℂ m) (stdRep ℂ n) (1, diagGL t) (bMU q) = (t q.2 : ℂ) • bMU q := by
      rintro ⟨i, j⟩
      simp only [bMU, bM, bU, Module.Basis.tensorProduct_apply, extTprod_apply_tmul, map_one,
        one_apply_eq_self, stdRep_diagGL_apply_basisFun, TensorProduct.tmul_smul]
    rw [bMU.map_exteriorPower_of_apply _ (fun q ↦ (t q.2 : ℂ)) hmu (p + 1) S']
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)]
    have h1 : (∏ q ∈ S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩),
        (t q.2 : ℂ)) =
        (2 : ℂ) ^ (S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card := by
      trans ∏ _q ∈ S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩), (2 : ℂ)
      · exact Finset.prod_congr rfl fun q hq ↦ by simp [t, twoU, (Finset.mem_filter.mp hq).2]
      · simp
    have h2 : (∏ q ∈ S'.1.filter (fun q : Fin m × Fin n ↦ ¬ q.2 = ⟨0, hn_pos⟩),
        (t q.2 : ℂ)) = 1 :=
      Finset.prod_eq_one fun q hq ↦ by simp [t, (Finset.mem_filter.mp hq).2]
    rw [h1, h2, mul_one]
  have hcoord_act : bCod.repr (codRep m n p (1, diagGL t) w) (a, S) =
      ((2 : ℂ) ^ (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card) *
        bCod.repr w (a, S) := by
    let coord : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ]
        ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) →ₗ[ℂ] ℂ :=
      (Finsupp.lapply (a, S)).comp bCod.repr.toLinearMap
    change coord (codRep m n p (1, diagGL t) w) = _
    conv_lhs => rw [← bCod.sum_repr w]
    rw [map_sum, map_sum]
    have hb_act : ∀ idx : Fin m × Set.powersetCard (Fin m × Fin n) (p + 1),
        codRep m n p (1, diagGL t) (bCod idx) =
          ((2 : ℂ) ^ (idx.2.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card) •
            bCod idx := fun ⟨i, S'⟩ ↦ by
      have htr_id : Module.Dual.transpose
          (LinearMap.id : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (bM.coord i) = bM.coord i :=
        LinearMap.ext fun _ ↦ rfl
      simp [bCod, codRep, hdiag_ext S', TensorProduct.tmul_smul, htr_id]
    simp_rw [map_smul, hb_act, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single (a, S)]
    · have hself : coord (bCod (a, S)) = 1 := by simp [coord, Module.Basis.repr_self]
      rw [hself]; ring
    · intro idx _ hidx
      have hzero : coord (bCod idx) = 0 := by simp [coord, Module.Basis.repr_self, hidx]
      simp [hzero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hcoord_eig : bCod.repr (codRep m n p (1, diagGL t) w) (a, S) =
      ((2 : ℂ) ^ (μ.rowLen 0)) * bCod.repr w (a, S) := by
    rw [hw_eig, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hpow_eq : (2 : ℂ) ^ (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card =
      (2 : ℂ) ^ (μ.rowLen 0) :=
    mul_right_cancel₀ hcoord_ne (hcoord_act.symm.trans hcoord_eig)
  have hpow_nat : 2 ^ (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card =
      2 ^ (μ.rowLen 0) := by
    exact_mod_cast hpow_eq
  have hcard_eq : (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card =
      μ.rowLen 0 := Nat.pow_right_injective (by norm_num) hpow_nat
  have hcard_le : (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card ≤ m := by
    have hsub : S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩) ⊆
        Finset.univ.image (fun i : Fin m ↦ (i, (⟨0, hn_pos⟩ : Fin n))) := by
      intro ⟨i, j⟩ hq
      have hj := (Finset.mem_filter.mp hq).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext rfl hj.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  omega

/-- Add one box to the first row of a Young diagram `d`, producing `d + (1)`. -/
def addFirstRowBox (d : YoungDiagram) : YoungDiagram where
  cells := insert (0, d.rowLen 0) d.cells
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_insert] at ha ⊢
    rcases ha with rfl | had
    · have hb0 : b.1 = 0 := Nat.eq_zero_of_le_zero hba.1
      have hb1 : b.2 ≤ d.rowLen 0 := hba.2
      rcases eq_or_lt_of_le hb1 with hEq | hLt
      · left; exact Prod.ext hb0 hEq
      · right
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hb0]
        exact hLt
    · right
      exact d.isLowerSet hba had

@[simp]
theorem addFirstRowBox_rowLen_zero (d : YoungDiagram) :
    (addFirstRowBox d).rowLen 0 = d.rowLen 0 + 1 := by
  have h1 : ∀ j, (0, j) ∈ addFirstRowBox d ↔ j < d.rowLen 0 + 1 := fun j ↦ by
    change (0, j) ∈ insert (0, d.rowLen 0) d.cells ↔ j < d.rowLen 0 + 1
    rw [Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Prod.mk.injEq]
    simp only [true_and]
    omega
  exact le_antisymm
    (by
      by_contra hlt
      push Not at hlt
      have hmem : (0, d.rowLen 0 + 1) ∈ addFirstRowBox d :=
        YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      exact (lt_irrefl _) ((h1 _).mp hmem))
    (Nat.succ_le_of_lt
      (YoungDiagram.mem_iff_lt_rowLen.mp ((h1 (d.rowLen 0)).mpr (Nat.lt_succ_self _))))

@[simp]
theorem addFirstRowBox_rowLen_succ (d : YoungDiagram) (i : ℕ) :
    (addFirstRowBox d).rowLen (i + 1) = d.rowLen (i + 1) := by
  have h1 : ∀ j, (i + 1, j) ∈ addFirstRowBox d ↔ (i + 1, j) ∈ d := fun j ↦ by
    change (i + 1, j) ∈ insert (0, d.rowLen 0) d.cells ↔ (i + 1, j) ∈ d
    rw [Finset.mem_insert, YoungDiagram.mem_cells, Prod.mk.injEq]
    simp
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hm : (i + 1, d.rowLen (i + 1)) ∈ addFirstRowBox d :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp ((h1 _).mp hm))
  · by_contra hlt
    push Not at hlt
    have hm : (i + 1, (addFirstRowBox d).rowLen (i + 1)) ∈ d :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp ((h1 _).mpr hm))

@[simp]
theorem addFirstRowBox_card (d : YoungDiagram) :
    (addFirstRowBox d).card = d.card + 1 := by
  change (insert (0, d.rowLen 0) d.cells).card = d.cells.card + 1
  have hnot : (0, d.rowLen 0) ∉ d.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    exact lt_irrefl _
  exact Finset.card_insert_of_notMem hnot

/-- `addFirstRowBox d` is interlaced by `d`. -/
theorem addFirstRowBox_interlacedBy (d : YoungDiagram) :
    (addFirstRowBox d).InterlacedBy d := by
  rw [YoungDiagram.interlacedBy_iff]
  intro i
  rw [addFirstRowBox_rowLen_succ]
  refine ⟨d.rowLen_anti i (i + 1) (Nat.le_succ i), ?_⟩
  cases i with
  | zero => rw [addFirstRowBox_rowLen_zero]; omega
  | succ i => rw [addFirstRowBox_rowLen_succ]

/-- Partition `π + (1)` obtained by adding `1` to the first part of `π : p.Partition`. -/
noncomputable def addFirstRowPartition {p : ℕ} (π : p.Partition) : (p + 1).Partition :=
  (addFirstRowBox (YoungDiagram.ofPartition π)).toPartition
    (by rw [addFirstRowBox_card, YoungDiagram.card_ofPartition])

@[simp]
theorem ofPartition_addFirstRowPartition {p : ℕ} (π : p.Partition) :
    YoungDiagram.ofPartition (addFirstRowPartition π) =
      addFirstRowBox (YoungDiagram.ofPartition π) :=
  YoungDiagram.ofPartition_toPartition _

/-- The finite set of partitions $\pi = (m, \nu_1, \dots, \nu_{n-1}) \vdash p$ indexing the
kernel summands in Lemma 4.2: first part equals `m` and at most `n` parts. -/
noncomputable def kernelPartitions (m n p : ℕ) : Finset p.Partition := by
  classical
  exact Finset.univ.filter fun π : p.Partition ↦
    (YoungDiagram.ofPartition π).rowLen 0 = m ∧ (YoungDiagram.ofPartition π).colLen 0 ≤ n

/-- Membership characterization of `kernelPartitions m n p`. -/
theorem mem_kernelPartitions_iff {m n p : ℕ} {π : p.Partition} :
    π ∈ kernelPartitions m n p ↔
      (YoungDiagram.ofPartition π).rowLen 0 = m ∧ (YoungDiagram.ofPartition π).colLen 0 ≤ n := by
  classical simp [kernelPartitions]

/-- **Decomposition of $\Lambda^p(M \otimes U) \otimes U$**:
as a $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-representation,
$$
  \Lambda^p(M \otimes U) \otimes U \cong
    \bigoplus_{\pi \vdash p} \bigoplus_{\mu = \pi + \square}
      S_{\pi'} M \otimes S_\mu U.
$$ -/
theorem domRep_decomp_equiv (m n p : ℕ) :
    Nonempty ((domRep m n p).Equiv
      (Representation.directSum fun pair :
          Σ π : p.Partition,
            {μ : (p + 1).Partition //
              (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)))) := by
  classical
  have hL : IsBiRationalRep (domRep m n p) := isBiRationalRep_domRep m n p
  have hR : IsBiRationalRep (Representation.directSum fun pair :
      Σ π : p.Partition,
        {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
      extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1))) :=
    IsBiRationalRep.directSum
      (τ := fun pair :
          Σ π : p.Partition,
            {μ : (p + 1).Partition //
              (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)))
      fun pair ↦ IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_weylRepOfShape m _).isRationalRep
        (isPolynomialRep_weylRepOfShape n _).isRationalRep
  refine IsBiRationalRep.nonempty_equiv_of_forall_trace_diagGL_eq hL hR fun s t ↦ ?_
  rw [IsBiRationalRep.trace_directSum]
  change (domRep m n p).character (diagGL s, diagGL t) =
    ∑ pair :
        Σ π : p.Partition,
          {μ : (p + 1).Partition //
            (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)},
      (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1))).character (diagGL s, diagGL t)
  rw [domRep, Representation.char_tensor, Pi.mul_apply, char_extPower_extTprod_diagonal]
  have htr : Representation.character
      ((stdRep ℂ n).comp (MonoidHom.snd (GL (Fin m) ℂ) (GL (Fin n) ℂ)) : Representation ℂ _ _)
      (diagGL s, diagGL t) =
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ 1) := by
    change (stdRep ℂ n).character (diagGL t) = _
    rw [char_stdRep, eval_hsymm_one]
    simp only [Matrix.trace, Matrix.diag_apply, diagGL_coe, Matrix.diagonal_apply_eq]
  rw [htr]
  -- Expand LHS by dual Cauchy (with conjugate reindexing) and Pieri `h_1 * s_π`.
  have hcauchy := dual_cauchy_schurPoly (R := ℂ) (fun i : Fin m ↦ (s i : ℂ))
    (fun j : Fin n ↦ (t j : ℂ)) p
  simp only [MvPolynomial.aeval_eq_eval] at hcauchy
  rw [← hcauchy]
  -- Reindex `π ↦ π.conjugate` in `hcauchy`.
  have hreidx :
      (∑ μ : p.Partition,
        MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ μ) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ.conjugate)) =
      ∑ π : p.Partition,
        MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ π.conjugate) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ π) :=
    Fintype.sum_equiv
      { toFun := Nat.Partition.conjugate
        invFun := Nat.Partition.conjugate
        left_inv := Nat.Partition.conjugate_conjugate
        right_inv := Nat.Partition.conjugate_conjugate }
      _ _ fun π ↦ by simp [Nat.Partition.conjugate_conjugate]
  rw [hreidx, Finset.sum_mul, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have heq_diag : ∀ {k : ℕ} (ν : k.Partition),
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ ν) =
        MvPolynomial.eval (fun j ↦ (t j : ℂ))
          (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition ν)) := fun ν ↦ by
    rw [← char_weylRepOfShape_ofPartition_diagonal,
      char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  have hpieri : MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ π) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ 1) =
      ∑ μ : (p + 1).Partition with
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π),
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ) := by
    rw [heq_diag, mul_comm, ← map_mul]
    have h0 := TauCeti.hsymm_mul_diagramSchurPoly (R := ℂ) (N := n) (YoungDiagram.ofPartition π) 1
    rw [YoungDiagram.card_ofPartition] at h0
    rw [h0, map_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ (heq_diag μ).symm
  rw [mul_assoc, hpieri, Finset.mul_sum]
  symm
  have hterm : ∀ μ : {μ : (p + 1).Partition //
      (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)},
      (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.conjugate))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1))).character (diagGL s, diagGL t) =
      MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ π.conjugate) *
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ.1) := fun μ ↦ by
    simp [char_extTprod, char_weylRepOfShape_ofPartition_diagonal]
  simp_rw [hterm]
  exact (Finset.sum_subtype
    (Finset.univ.filter fun μ : (p + 1).Partition ↦
      (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π))
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun μ ↦
      MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ π.conjugate) *
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ))).symm

/-- **Lemma 4.2 (equivariant $\psi_p$ form)**: there exists an injective
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-intertwining map from
$\bigoplus_{\pi \in \mathrm{kernelPartitions}(m, n, p)} S_{\pi'} M \otimes S_{\pi + (1)} U$
into $\ker \psi_p$. -/
theorem lemma_4_2_psi (m n p : ℕ) :
    ∃ ι : (⨁ π : kernelPartitions m n p,
        (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))).toSubmodule)
      →ₗ[ℂ] LinearMap.ker (psiRepMap m n p),
      Function.Injective ι ∧
      ∀ (g : GL (Fin m) ℂ × GL (Fin n) ℂ) (x),
        (ι ((Representation.directSum fun π : kernelPartitions m n p ↦
          extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
            (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1)))) g x) :
          ⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) =
          domRep m n p g (ι x) := by
  classical
  obtain ⟨e⟩ := domRep_decomp_equiv m n p
  -- Index embedding `π ↦ ⟨π.1, ⟨addFirstRowPartition π.1, ...⟩⟩`.
  let emb : kernelPartitions m n p →
      Σ π : p.Partition,
        {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} :=
    fun π ↦ ⟨π.1, ⟨addFirstRowPartition π.1, by
      rw [ofPartition_addFirstRowPartition]
      exact addFirstRowBox_interlacedBy _⟩⟩
  have hemb_inj : Function.Injective emb := fun π₁ π₂ h ↦ Subtype.ext (congrArg Sigma.fst h)
  let incl : (⨁ π : kernelPartitions m n p,
      (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate)).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))).toSubmodule)
      →ₗ[ℂ] (⨁ pair : Σ π : p.Partition, {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)},
      (weylModuleOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate)).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)).toSubmodule) :=
    DirectSum.toModule ℂ _ _ fun π ↦ DirectSum.lof ℂ _
      (fun pair : Σ π : p.Partition, {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
        (weylModuleOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)).toSubmodule)
      (emb π)
  have hincl_inj : Function.Injective incl := by
    intro x y hxy
    ext π
    have hcomp_eq : (DirectSum.component ℂ _ _ (emb π)).comp incl = DirectSum.component ℂ _ _ π :=
      DirectSum.linearMap_ext ℂ fun π' ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, incl, DirectSum.toModule_lof]
        by_cases h : π' = π
        · subst h; rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
        · have hne : emb π' ≠ emb π := fun h' ↦ h (hemb_inj h')
          rw [DirectSum.component.of, DirectSum.component.of]
          simp only [hne, h, ↓reduceDIte]
    have hx := LinearMap.congr_fun hcomp_eq x
    have hy := LinearMap.congr_fun hcomp_eq y
    change incl x (emb π) = x π at hx
    change incl y (emb π) = y π at hy
    rw [← hx, ← hy, hxy]
  let rawMap := e.symm.toLinearEquiv.toLinearMap.comp incl
  have hraw_inter : ∀ g,
      rawMap.comp ((Representation.directSum fun π : kernelPartitions m n p ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1)))) g) =
        (domRep m n p g).comp rawMap := fun g ↦
    DirectSum.linearMap_ext ℂ fun π ↦ LinearMap.ext fun v ↦ by
      change rawMap ((Representation.directSum fun π : kernelPartitions m n p ↦
          extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
            (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1)))) g
          (DirectSum.lof ℂ _ _ π v)) =
        domRep m n p g (rawMap (DirectSum.lof ℂ _ _ π v))
      rw [Representation.directSum_apply, DirectSum.lmap_lof]
      change e.symm.toLinearMap (incl (DirectSum.lof ℂ _ _ π _)) =
        domRep m n p g (e.symm.toLinearMap (incl (DirectSum.lof ℂ _ _ π v)))
      simp only [incl, DirectSum.toModule_lof]
      have h := LinearMap.congr_fun (e.symm.isIntertwining' g) (DirectSum.lof ℂ _ _ (emb π) v)
      simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof] at h
      exact h
  have hvanish : (psiRepMap m n p).comp rawMap = 0 :=
    DirectSum.linearMap_ext ℂ fun π ↦ LinearMap.ext fun v ↦ by
      change psiRepMap m n p (rawMap (DirectSum.lof ℂ _ _ π v)) = 0
      let φπ : Representation.IntertwiningMap
          (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
            (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))))
          (codRep m n p) :=
        ((psiRepMap m n p).comp
          (rawMap.comp (DirectSum.lof ℂ _ _ π))).intertwiningMap_of_isIntertwiningMap
          _ _ fun g w ↦ by
            simp only [LinearMap.comp_apply]
            have h1 := LinearMap.congr_fun (hraw_inter g) (DirectSum.lof ℂ _ _ π w)
            simp only [LinearMap.comp_apply, Representation.directSum_apply,
              DirectSum.lmap_lof] at h1
            rw [h1]; exact (psiRepMap_isIntertwining m n p).isIntertwining g _
      have hrow : m < (YoungDiagram.ofPartition (addFirstRowPartition π.1)).rowLen 0 := by
        rw [ofPartition_addFirstRowPartition, addFirstRowBox_rowLen_zero,
          (mem_kernelPartitions_iff.mp π.2).1]; omega
      exact congrArg (fun f ↦ f v) (intertwining_codRep_eq_zero_of_lt_rowLen hrow φπ)
  refine ⟨rawMap.codRestrict (LinearMap.ker (psiRepMap m n p)) (LinearMap.congr_fun hvanish),
    fun _ _ hxy ↦ hincl_inj (e.symm.injective (congrArg Subtype.val hxy)),
    fun g ↦ LinearMap.congr_fun (hraw_inter g)⟩

/-- Conjugate a representation `ρ` along a linear equivalence `e : V ≃ₗ[ℂ] W`. -/
noncomputable def conjRep {G V W : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) :
    Representation ℂ G W where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

@[simp]
theorem conjRep_apply {G V W : Type*} [Monoid G] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V)
    (g : G) (x : W) :
    conjRep e ρ g x = e (ρ g (e.symm x)) := by
  simp [conjRep]

/-- Coordinate equivalence `(Fin n → ℂ)* ⊗ (Fin l → ℂ)* ≃ (Fin n × Fin l → ℂ)` for
`B = U* ⊗ L*`. -/
noncomputable def bDualEquiv (n l : ℕ) :
    (Module.Dual ℂ (Fin n → ℂ) ⊗[ℂ] Module.Dual ℂ (Fin l → ℂ)) ≃ₗ[ℂ]
      (Fin n × Fin l → ℂ) :=
  (TensorProduct.congr (Pi.basisFun ℂ (Fin n)).dualBasis.equivFun
    (Pi.basisFun ℂ (Fin l)).dualBasis.equivFun).trans (muEquiv n l)

/-- Coordinate equivalence `(Fin n × Fin l → ℂ)* ≃ (Fin n → ℂ) ⊗ (Fin l → ℂ)` for
`B* ≃ U ⊗ L`. -/
noncomputable def bStarEquiv (n l : ℕ) :
    Module.Dual ℂ (Fin n × Fin l → ℂ) ≃ₗ[ℂ] ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)) :=
  (Module.Basis.dualBasis (Pi.basisFun ℂ (Fin n × Fin l))).equivFun.trans
    ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm

/-- Coordinate equivalence `(Fin m → ℂ)* ⊗ (Fin l → ℂ) ≃ (Fin m × Fin l → ℂ)` for
`C = M* ⊗ L`. -/
noncomputable def cDualEquiv (m l : ℕ) :
    (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) ≃ₗ[ℂ] (Fin m × Fin l → ℂ) :=
  (TensorProduct.congr (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun
    (LinearEquiv.refl ℂ (Fin l → ℂ))).trans (muEquiv m l)

/-- Natural `GL(M) × GL(U)`-representation on `A = M ⊗ U ≃ (Fin m × Fin n → ℂ)`. -/
noncomputable def repA (m n : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) (Fin m × Fin n → ℂ) :=
  conjRep (muEquiv m n) (extTprod (stdRep ℂ m) (stdRep ℂ n))

/-- Natural `GL(U) × GL(L)`-representation on `B = U* ⊗ L* ≃ (Fin n × Fin l → ℂ)`. -/
noncomputable def repB (n l : ℕ) :
    Representation ℂ (GL (Fin n) ℂ × GL (Fin l) ℂ) (Fin n × Fin l → ℂ) :=
  conjRep (bDualEquiv n l) (extTprod (stdDualRep ℂ n) (stdDualRep ℂ l))

/-- Natural `GL(M) × GL(L)`-representation on `C = M* ⊗ L ≃ (Fin m × Fin l → ℂ)`. -/
noncomputable def repC (m l : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin l) ℂ) (Fin m × Fin l → ℂ) :=
  conjRep (cDualEquiv m l) (extTprod (stdDualRep ℂ m) (stdRep ℂ l))

private def projMU (m n l : ℕ) :
    (GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ) →* (GL (Fin m) ℂ × GL (Fin n) ℂ) where
  toFun g := (g.1, g.2.1)
  map_one' := rfl
  map_mul' _ _ := rfl

private def projUL (m n l : ℕ) :
    (GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ) →* (GL (Fin n) ℂ × GL (Fin l) ℂ) :=
  MonoidHom.snd _ _

private def projML (m n l : ℕ) :
    (GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ) →* (GL (Fin m) ℂ × GL (Fin l) ℂ) where
  toFun g := (g.1, g.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

private def assocProdHom (m n l : ℕ) :
    (GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ) →*
      ((GL (Fin m) ℂ × GL (Fin n) ℂ) × GL (Fin l) ℂ) where
  toFun g := ((g.1, g.2.1), g.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Natural `GL(M) × GL(U) × GL(L)`-representation on the domain `B* ⊗ ⋀^p A` of
`(M_{\langle m, n, l \rangle})_A^{\wedge p}`. -/
noncomputable def koszulDomRep (m n l p : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ)
      (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) :=
  Representation.tprod
    ((repB n l).dual.comp (projUL m n l) : Representation ℂ _ _)
    (Representation.exteriorPower ((repA m n).comp (projMU m n l)) p)

/-- Natural `GL(M) × GL(U) × GL(L)`-representation on the codomain `⋀^{p+1} A ⊗ C` of
`(M_{\langle m, n, l \rangle})_A^{\wedge p}`. -/
noncomputable def koszulCodRep (m n l p : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ)
      (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)) :=
  Representation.tprod
    (Representation.exteriorPower ((repA m n).comp (projMU m n l)) (p + 1))
    ((repC m l).comp (projML m n l) : Representation ℂ _ _)

private theorem bStarEquiv_isIntertwining (n l : ℕ) :
    (repB n l).dual.IsIntertwiningMap (extTprod (stdRep ℂ n) (stdRep ℂ l)) (bStarEquiv n l) := by
  refine ⟨fun ⟨gU, gL⟩ β ↦ ?_⟩
  let b := Pi.basisFun ℂ (Fin n × Fin l)
  let bn := Pi.basisFun ℂ (Fin n)
  let bl := Pi.basisFun ℂ (Fin l)
  have hcoord : ∀ (α : Module.Dual ℂ (Fin n × Fin l → ℂ)) (q : Fin n × Fin l),
      b.dualBasis.equivFun α q = α (b q) := fun α q ↦ by
    rw [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]
  have hsingle : ∀ (q : Fin n × Fin l),
      b q = bDualEquiv n l (bn.dualBasis q.1 ⊗ₜ[ℂ] bl.dualBasis q.2) := fun ⟨j', k'⟩ ↦ by
    ext ⟨r, s⟩
    have h1 : bn.dualBasis.equivFun (bn.dualBasis j') = Pi.single j' (1 : ℂ) := by
      ext x
      simp [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr,
        Pi.single_apply, Finsupp.single_apply, eq_comm]
    have h2 : bl.dualBasis.equivFun (bl.dualBasis k') = Pi.single k' (1 : ℂ) := by
      ext y
      simp [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr,
        Pi.single_apply, Finsupp.single_apply, eq_comm]
    rw [bDualEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, h1, h2, muEquiv_tmul]
    simp only [b, Pi.basisFun_apply, Pi.single_apply, Prod.mk.injEq]
    by_cases hj : r = j' <;> by_cases hk : s = k' <;> simp [hj, hk]
  have hbDual_apply : ∀ (α : Module.Dual ℂ (Fin n → ℂ)) (γ : Module.Dual ℂ (Fin l → ℂ))
      (q : Fin n × Fin l), bDualEquiv n l (α ⊗ₜ[ℂ] γ) q = α (bn q.1) * γ (bl q.2) :=
    fun α γ ⟨j, k⟩ ↦ by
      have hα : bn.dualBasis.equivFun α j = α (bn j) := by
        rw [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]
      have hγ : bl.dualBasis.equivFun γ k = γ (bl k) := by
        rw [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]
      rw [bDualEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, muEquiv_tmul, hα, hγ]
  have hdual_eval : ∀ {d : ℕ} (g : GL (Fin d) ℂ) (i j : Fin d),
      stdDualRep ℂ d g⁻¹ ((Pi.basisFun ℂ (Fin d)).dualBasis i) (Pi.basisFun ℂ (Fin d) j) =
        (g : Matrix (Fin d) (Fin d) ℂ) i j := fun {d} g i j ↦ by
    rw [stdDualRep_apply, Module.Dual.transpose_apply, inv_inv]
    have hmul : ((g : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.basisFun ℂ (Fin d) j) =
        fun r ↦ (g : Matrix (Fin d) (Fin d) ℂ) r j := by
      ext r; simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    change (Pi.basisFun ℂ (Fin d)).dualBasis i
      ((g : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.basisFun ℂ (Fin d) j) = _
    rw [hmul, Module.Basis.dualBasis_apply]
    rfl
  suffices hlin : (bStarEquiv n l).toLinearMap.comp ((repB n l).dual (gU, gL)) =
      (extTprod (stdRep ℂ n) (stdRep ℂ l) (gU, gL)).comp (bStarEquiv n l).toLinearMap from
    LinearMap.congr_fun hlin β
  apply b.dualBasis.ext
  rintro ⟨j, k⟩
  apply (muEquiv n l).injective
  ext ⟨j', k'⟩
  have hmu_bStar : ∀ α : Module.Dual ℂ (Fin n × Fin l → ℂ),
      muEquiv n l (bStarEquiv n l α) = b.dualBasis.equivFun α := fun α ↦
    (bn.tensorProduct bl).equivFun.apply_symm_apply (b.dualBasis.equivFun α)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hmu_bStar, hcoord]
  change (b.dualBasis (j, k)) (repB n l (gU, gL)⁻¹ (b (j', k'))) =
    muEquiv n l (extTprod (stdRep ℂ n) (stdRep ℂ l) (gU, gL)
      (bStarEquiv n l (b.dualBasis (j, k)))) (j', k')
  rw [hsingle (j', k')]
  simp only [repB, conjRep_apply, LinearEquiv.symm_apply_apply, extTprod_apply_tmul, Prod.inv_mk]
  rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr, hbDual_apply, hdual_eval, hdual_eval]
  have hb_jk : bStarEquiv n l (b.dualBasis (j, k)) = bn j ⊗ₜ[ℂ] bl k := by
    apply (muEquiv n l).injective
    rw [hmu_bStar]
    ext ⟨r, s⟩
    rw [hcoord, Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_apply,
      muEquiv_tmul]
    simp only [bn, bl, Pi.basisFun_apply, Pi.single_apply, Prod.mk.injEq]
    by_cases hj : r = j <;> by_cases hk : s = k <;> simp [hj, hk]
  rw [hb_jk, extTprod_apply_tmul, muEquiv_tmul]
  simp [bn, bl, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]

private noncomputable def extMuEquiv (m n k : ℕ) :
    ⋀[ℂ]^k ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] ⋀[ℂ]^k (Fin m × Fin n → ℂ) :=
  LinearEquiv.ofLinearMap
    (exteriorPower.map k (muEquiv m n).toLinearMap)
    (exteriorPower.map k (muEquiv m n).symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

private noncomputable def kerDomEquiv (m n l p : ℕ) :
    (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) ≃ₗ[ℂ]
      ((⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
  ((TensorProduct.congr (bStarEquiv n l) (extMuEquiv m n p).symm).trans
    (TensorProduct.comm ℂ _ _)).trans (TensorProduct.assoc ℂ _ _ _).symm

private noncomputable def kerCodEquiv (m n l p : ℕ) :
    (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)) ≃ₗ[ℂ]
      ((Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ⊗[ℂ]
        (Fin l → ℂ)) :=
  (TensorProduct.congr (extMuEquiv m n (p + 1)).symm (cDualEquiv m l).symm).trans
    ((TensorProduct.assoc ℂ _ _ _).symm.trans
      (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)))

private theorem kerDomEquiv_isIntertwining (m n l p : ℕ) :
    (koszulDomRep m n l p).IsIntertwiningMap
      ((extTprod (domRep m n p) (stdRep ℂ l)).comp (assocProdHom m n l))
      (kerDomEquiv m n l p) := by
  refine ⟨fun ⟨gM, gU, gL⟩ v ↦ ?_⟩
  suffices hlin : (kerDomEquiv m n l p).toLinearMap.comp (koszulDomRep m n l p (gM, gU, gL)) =
      (extTprod (domRep m n p) (stdRep ℂ l) ((gM, gU), gL)).comp
        (kerDomEquiv m n l p).toLinearMap from
    LinearMap.congr_fun hlin v
  apply TensorProduct.ext'
  intro β ω
  have hb : bStarEquiv n l ((repB n l).dual (gU, gL) β) =
      extTprod (stdRep ℂ n) (stdRep ℂ l) (gU, gL) (bStarEquiv n l β) :=
    (bStarEquiv_isIntertwining n l).isIntertwining (gU, gL) β
  have hfun : (muEquiv m n).symm.toLinearMap.comp (repA m n (gM, gU)) =
      (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU)).comp (muEquiv m n).symm.toLinearMap := by
    ext w; simp [repA]
  have hext : (extMuEquiv m n p).symm (exteriorPower.map p (repA m n (gM, gU)) ω) =
      exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU))
        ((extMuEquiv m n p).symm ω) := by
    change exteriorPower.map p (muEquiv m n).symm.toLinearMap
        (exteriorPower.map p (repA m n (gM, gU)) ω) =
      exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU))
        (exteriorPower.map p (muEquiv m n).symm.toLinearMap ω)
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp,
      ← LinearMap.comp_apply, ← exteriorPower.map_comp, hfun]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, koszulDomRep,
    Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
    Representation.exteriorPower_apply, projUL, projMU, MonoidHom.coe_snd, MonoidHom.coe_mk,
    OneHom.coe_mk]
  let x := bStarEquiv n l β
  let η := (extMuEquiv m n p).symm ω
  have hleft : kerDomEquiv m n l p
      (((repB n l).dual (gU, gL) β) ⊗ₜ[ℂ] (exteriorPower.map p (repA m n (gM, gU)) ω)) =
      (TensorProduct.assoc ℂ _ _ _).symm
        (TensorProduct.comm ℂ _ _
          (extTprod (stdRep ℂ n) (stdRep ℂ l) (gU, gL) x ⊗ₜ[ℂ]
            exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU)) η)) := by
    simp only [kerDomEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    rw [hb, hext]
  have hright : extTprod (domRep m n p) (stdRep ℂ l) ((gM, gU), gL)
      (kerDomEquiv m n l p (β ⊗ₜ[ℂ] ω)) =
      extTprod (domRep m n p) (stdRep ℂ l) ((gM, gU), gL)
        ((TensorProduct.assoc ℂ _ _ _).symm (TensorProduct.comm ℂ _ _ (x ⊗ₜ[ℂ] η))) := rfl
  rw [hleft, hright]
  let F : ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
      ((⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
    ((TensorProduct.assoc ℂ _ _ _).symm.toLinearMap.comp
      (TensorProduct.comm ℂ _ _).toLinearMap).comp
      (((TensorProduct.mk ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)) _).flip
          (exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU)) η)).comp
        (extTprod (stdRep ℂ n) (stdRep ℂ l) (gU, gL)))
  let G : ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
      ((⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
    (extTprod (domRep m n p) (stdRep ℂ l) ((gM, gU), gL)).comp
      (((TensorProduct.assoc ℂ _ _ _).symm.toLinearMap.comp
        (TensorProduct.comm ℂ _ _).toLinearMap).comp
        ((TensorProduct.mk ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)) _).flip η))
  change F x = G x
  suffices hFG : F = G from LinearMap.congr_fun hFG x
  apply TensorProduct.ext'
  intro u v'
  simp [F, G, domRep]

private theorem kerCodEquiv_isIntertwining (m n l p : ℕ) :
    (koszulCodRep m n l p).IsIntertwiningMap
      ((extTprod (codRep m n p) (stdRep ℂ l)).comp (assocProdHom m n l))
      (kerCodEquiv m n l p) := by
  refine ⟨fun ⟨gM, gU, gL⟩ v ↦ ?_⟩
  suffices hlin : (kerCodEquiv m n l p).toLinearMap.comp (koszulCodRep m n l p (gM, gU, gL)) =
      (extTprod (codRep m n p) (stdRep ℂ l) ((gM, gU), gL)).comp
        (kerCodEquiv m n l p).toLinearMap from
    LinearMap.congr_fun hlin v
  apply TensorProduct.ext'
  intro ω c
  have hc : (cDualEquiv m l).symm (repC m l (gM, gL) c) =
      extTprod (stdDualRep ℂ m) (stdRep ℂ l) (gM, gL) ((cDualEquiv m l).symm c) := by
    simp [repC]
  have hfun : (muEquiv m n).symm.toLinearMap.comp (repA m n (gM, gU)) =
      (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU)).comp (muEquiv m n).symm.toLinearMap := by
    ext w; simp [repA]
  have hext : (extMuEquiv m n (p + 1)).symm (exteriorPower.map (p + 1) (repA m n (gM, gU)) ω) =
      exteriorPower.map (p + 1) (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU))
        ((extMuEquiv m n (p + 1)).symm ω) := by
    change exteriorPower.map (p + 1) (muEquiv m n).symm.toLinearMap
        (exteriorPower.map (p + 1) (repA m n (gM, gU)) ω) =
      exteriorPower.map (p + 1) (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU))
        (exteriorPower.map (p + 1) (muEquiv m n).symm.toLinearMap ω)
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp,
      ← LinearMap.comp_apply, ← exteriorPower.map_comp, hfun]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, koszulCodRep,
    Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
    Representation.exteriorPower_apply, projMU, projML, MonoidHom.coe_mk, OneHom.coe_mk]
  let η := (extMuEquiv m n (p + 1)).symm ω
  let y := (cDualEquiv m l).symm c
  have hleft : kerCodEquiv m n l p
      ((exteriorPower.map (p + 1) (repA m n (gM, gU)) ω) ⊗ₜ[ℂ] (repC m l (gM, gL) c)) =
      TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)
        ((TensorProduct.assoc ℂ _ _ _).symm
          (exteriorPower.map (p + 1) (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU)) η ⊗ₜ[ℂ]
            extTprod (stdDualRep ℂ m) (stdRep ℂ l) (gM, gL) y)) := by
    simp only [kerCodEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    rw [hext, hc]
  have hright : extTprod (codRep m n p) (stdRep ℂ l) ((gM, gU), gL)
      (kerCodEquiv m n l p (ω ⊗ₜ[ℂ] c)) =
      extTprod (codRep m n p) (stdRep ℂ l) ((gM, gU), gL)
        (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)
          ((TensorProduct.assoc ℂ _ _ _).symm (η ⊗ₜ[ℂ] y))) := rfl
  rw [hleft, hright]
  let F : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
      ((Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ⊗[ℂ]
        (Fin l → ℂ)) :=
    ((TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)).toLinearMap.comp
      (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap).comp
      ((TensorProduct.mk ℂ (⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)))
          (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ))
          (exteriorPower.map (p + 1) (extTprod (stdRep ℂ m) (stdRep ℂ n) (gM, gU)) η)).comp
        (extTprod (stdDualRep ℂ m) (stdRep ℂ l) (gM, gL)))
  let G : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
      ((Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ⊗[ℂ]
        (Fin l → ℂ)) :=
    (extTprod (codRep m n p) (stdRep ℂ l) ((gM, gU), gL)).comp
      (((TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)).toLinearMap.comp
        (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap).comp
        (TensorProduct.mk ℂ (⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)))
          (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) η))
  change F y = G y
  suffices hFG : F = G from LinearMap.congr_fun hFG y
  apply TensorProduct.ext'
  intro α w
  simp [F, G, codRep]

private theorem kerCodEquiv_comp_koszulFlattening (m n l p : ℕ) :
    (kerCodEquiv m n l p).toLinearMap.comp (koszulFlattening p (matrixMulTensor m n l)) =
      ((psiRepMap m n p).rTensor (Fin l → ℂ)).comp (kerDomEquiv m n l p).toLinearMap := by
  have hfac := koszulFlattening_matrixMulTensor_factorization m n l p
  dsimp only at hfac
  let eDom : (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ]
      (⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :=
    TensorProduct.congr (extMuEquiv m n p) (LinearEquiv.refl ℂ _)
  let eCod : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ]
        ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ≃ₗ[ℂ]
      ((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) :=
    TensorProduct.congr (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun (extMuEquiv m n (p + 1))
  have hcomm : eCod.toLinearMap.comp (psiRepMap m n p) = (psiMap m n p).comp eDom.toLinearMap := by
    apply TensorProduct.ext'
    intro ω u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eDom, eCod,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, psiRepMap_tmul, psiMap_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdual_eq : (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun
        ((Pi.basisFun ℂ (Fin m)).dualBasis i) = Pi.single i (1 : ℂ) := by
      ext j
      simp [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr, Pi.single_apply, eq_comm]
    have hmu_eq : muEquiv m n (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u) =
        fun q : Fin m × Fin n ↦ if q.1 = i then u q.2 else 0 := by
      funext ⟨i', j'⟩
      simp only [muEquiv_tmul, Pi.basisFun_apply, Pi.single_apply]
      by_cases h : i' = i <;> simp [h]
    rw [hdual_eq]
    congr 1
    rw [← hmu_eq]
    exact map_wedgeRight p (muEquiv m n).toLinearMap ω (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u)
  have hkerDom_aux :
      ((TensorProduct.comm ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ))
          (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)))).trans
          (TensorProduct.assoc ℂ _ _ _).symm).toLinearMap.comp
        (TensorProduct.congr (LinearEquiv.refl ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)))
          (extMuEquiv m n p).symm).toLinearMap =
      (eDom.symm.toLinearMap.rTensor (Fin l → ℂ)).comp
        ((TensorProduct.comm ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ))
          (⋀[ℂ]^p (Fin m × Fin n → ℂ))).trans
          (TensorProduct.assoc ℂ _ _ _).symm).toLinearMap := by
    apply TensorProduct.ext'
    intro x ω
    let F : ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
        ((⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
      (((TensorProduct.comm ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ))
            (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)))).trans
          (TensorProduct.assoc ℂ _ _ _).symm).toLinearMap.comp
        (TensorProduct.congr (LinearEquiv.refl ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)))
          (extMuEquiv m n p).symm).toLinearMap).comp
        ((TensorProduct.mk ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ))
          (⋀[ℂ]^p (Fin m × Fin n → ℂ))).flip ω)
    let G : ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
        ((⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
      ((eDom.symm.toLinearMap.rTensor (Fin l → ℂ)).comp
        ((TensorProduct.comm ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ))
            (⋀[ℂ]^p (Fin m × Fin n → ℂ))).trans
          (TensorProduct.assoc ℂ _ _ _).symm).toLinearMap).comp
        ((TensorProduct.mk ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin l → ℂ))
          (⋀[ℂ]^p (Fin m × Fin n → ℂ))).flip ω)
    change F x = G x
    suffices hFG : F = G from LinearMap.congr_fun hFG x
    apply TensorProduct.ext'
    intro u v
    simp [F, G, eDom]
  have hkerDom : (kerDomEquiv m n l p).toLinearMap =
      (eDom.symm.toLinearMap.rTensor (Fin l → ℂ)).comp
        ((TensorProduct.congr
          ((Module.Basis.dualBasis (Pi.basisFun ℂ (Fin n × Fin l))).equivFun.trans
            ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm)
          (LinearEquiv.refl ℂ _)).trans
          ((TensorProduct.comm ℂ _ _).trans (TensorProduct.assoc ℂ _ _ _).symm)).toLinearMap := by
    apply TensorProduct.ext'; intro β ω
    exact LinearMap.congr_fun hkerDom_aux (bStarEquiv n l β ⊗ₜ[ℂ] ω)
  have hkerCod_aux :
      ((TensorProduct.assoc ℂ (⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)))
          (Module.Dual ℂ (Fin m → ℂ)) (Fin l → ℂ)).symm.trans
          (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _))).toLinearMap.comp
        (TensorProduct.congr (extMuEquiv m n (p + 1)).symm
          (TensorProduct.congr (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun.symm
            (LinearEquiv.refl ℂ (Fin l → ℂ)))).toLinearMap =
      (eCod.symm.toLinearMap.rTensor (Fin l → ℂ)).comp
        ((TensorProduct.assoc ℂ (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ))
          (Fin m → ℂ) (Fin l → ℂ)).symm.trans
          (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _))).toLinearMap := by
    apply TensorProduct.ext'
    intro ω y
    let F : ((Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
        ((Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ]
          ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ⊗[ℂ] (Fin l → ℂ)) :=
      (((TensorProduct.assoc ℂ (⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)))
            (Module.Dual ℂ (Fin m → ℂ)) (Fin l → ℂ)).symm.trans
          (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _))).toLinearMap.comp
        (TensorProduct.congr (extMuEquiv m n (p + 1)).symm
          (TensorProduct.congr (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun.symm
            (LinearEquiv.refl ℂ (Fin l → ℂ)))).toLinearMap).comp
        (TensorProduct.mk ℂ (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ))
          ((Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) ω)
    let G : ((Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
        ((Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ]
          ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ⊗[ℂ] (Fin l → ℂ)) :=
      ((eCod.symm.toLinearMap.rTensor (Fin l → ℂ)).comp
        ((TensorProduct.assoc ℂ (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ))
            (Fin m → ℂ) (Fin l → ℂ)).symm.trans
          (TensorProduct.congr (TensorProduct.comm ℂ _ _)
            (LinearEquiv.refl ℂ _))).toLinearMap).comp
        (TensorProduct.mk ℂ (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ))
          ((Fin m → ℂ) ⊗[ℂ] (Fin l → ℂ)) ω)
    change F y = G y
    suffices hFG : F = G from LinearMap.congr_fun hFG y
    apply TensorProduct.ext'
    intro a b
    simp [F, G, eCod]
  have hkerCod : (kerCodEquiv m n l p).toLinearMap =
      (eCod.symm.toLinearMap.rTensor (Fin l → ℂ)).comp
        ((TensorProduct.congr (LinearEquiv.refl ℂ _)
          ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm).trans
          ((TensorProduct.assoc ℂ _ _ _).symm.trans
            (TensorProduct.congr (TensorProduct.comm ℂ _ _)
              (LinearEquiv.refl ℂ _)))).toLinearMap := by
    apply TensorProduct.ext'; intro ω c
    have hc : (cDualEquiv m l).symm c =
        TensorProduct.congr (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun.symm
          (LinearEquiv.refl ℂ (Fin l → ℂ)) ((muEquiv m l).symm c) := by
      rw [cDualEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
      rfl
    have h1 := LinearMap.congr_fun hkerCod_aux (ω ⊗ₜ[ℂ] (muEquiv m l).symm c)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, ← hc] at h1
    exact h1
  have hcomm_symm : eCod.symm.toLinearMap.comp (psiMap m n p) =
      (psiRepMap m n p).comp eDom.symm.toLinearMap := by
    apply LinearMap.ext; intro x
    apply eCod.injective
    have h1 := LinearMap.congr_fun hcomm (eDom.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at h1 ⊢
    exact h1.symm
  rw [hkerCod, hkerDom, LinearMap.comp_assoc, hfac, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hcomm_symm,
    LinearMap.rTensor_comp, LinearMap.comp_assoc]

/-- **$\mathrm{GL}(M) \times \mathrm{GL}(U) \times \mathrm{GL}(L)$-equivariance of
$(M_{\langle m, n, l \rangle})_A^{\wedge p}$**: the Koszul flattening of `matrixMulTensor m n l`
intertwines `koszulDomRep m n l p` and `koszulCodRep m n l p`. -/
theorem koszulFlattening_matrixMulTensor_isIntertwining (m n l p : ℕ) :
    (koszulDomRep m n l p).IsIntertwiningMap (koszulCodRep m n l p)
      (koszulFlattening p (matrixMulTensor m n l)) := by
  refine ⟨fun g z ↦ ?_⟩
  apply (kerCodEquiv m n l p).injective
  have h1 := LinearMap.congr_fun (kerCodEquiv_comp_koszulFlattening m n l p)
    (koszulDomRep m n l p g z)
  have h2 := LinearMap.congr_fun (kerCodEquiv_comp_koszulFlattening m n l p) z
  have hcod := (kerCodEquiv_isIntertwining m n l p).isIntertwining g
    (koszulFlattening p (matrixMulTensor m n l) z)
  have hdom := (kerDomEquiv_isIntertwining m n l p).isIntertwining g z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply,
    assocProdHom, MonoidHom.coe_mk, OneHom.coe_mk] at h1 h2 hcod hdom
  rw [hcod, h2, h1, hdom]
  have hlin : ((psiRepMap m n p).rTensor (Fin l → ℂ)).comp
        (extTprod (domRep m n p) (stdRep ℂ l) ((g.1, g.2.1), g.2.2)) =
      (extTprod (codRep m n p) (stdRep ℂ l) ((g.1, g.2.1), g.2.2)).comp
        ((psiRepMap m n p).rTensor (Fin l → ℂ)) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, extTprod_apply_tmul, LinearMap.rTensor_tmul]
    congr 1
    exact (psiRepMap_isIntertwining m n p).isIntertwining (g.1, g.2.1) a
  exact LinearMap.congr_fun hlin (kerDomEquiv m n l p z)

private theorem rTensor_fin_injective {V W : Type*}
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (l : ℕ) {f : V →ₗ[ℂ] W} (hf : Function.Injective f) :
    Function.Injective (f.rTensor (Fin l → ℂ)) := by
  let eV : (V ⊗[ℂ] (Fin l → ℂ)) ≃ₗ[ℂ] (Fin l → V) := TensorProduct.piScalarRight ℂ ℂ V (Fin l)
  let eW : (W ⊗[ℂ] (Fin l → ℂ)) ≃ₗ[ℂ] (Fin l → W) := TensorProduct.piScalarRight ℂ ℂ W (Fin l)
  have hpi : eW.toLinearMap.comp (f.rTensor (Fin l → ℂ)) =
      (LinearMap.piMap fun _ : Fin l ↦ f).comp eV.toLinearMap := by
    apply TensorProduct.ext'
    intro y v
    ext k
    simp [eV, eW, LinearMap.coe_piMap, Pi.map_apply]
  intro x y hxy
  apply eV.injective
  have h1 := congrArg eW hxy
  change (eW.toLinearMap.comp (f.rTensor (Fin l → ℂ))) x =
    (eW.toLinearMap.comp (f.rTensor (Fin l → ℂ))) y at h1
  rw [hpi] at h1
  funext k
  exact hf (congrFun h1 k)

private theorem lemma_4_2_lift {m n l p : ℕ} {DS : Type*} [AddCommMonoid DS] [Module ℂ DS]
    (ρ₁ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) DS)
    (ι₀ : DS →ₗ[ℂ] LinearMap.ker (psiRepMap m n p))
    (hι₀_inj : Function.Injective ι₀)
    (hι₀_eqv : ∀ (g : GL (Fin m) ℂ × GL (Fin n) ℂ) (y : DS),
      (ι₀ (ρ₁ g y) : ⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) =
        domRep m n p g (ι₀ y)) :
    ∃ ι : (DS ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
        LinearMap.ker (koszulFlattening p (matrixMulTensor m n l)),
      Function.Injective ι ∧
      ∀ (g : GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ) (x),
        (ι ((extTprod ρ₁ (stdRep ℂ l)) ((g.1, g.2.1), g.2.2) x) :
          Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) =
          koszulDomRep m n l p g (ι x) := by
  let ι₀' : DS →ₗ[ℂ] (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) :=
    (LinearMap.ker (psiRepMap m n p)).subtype.comp ι₀
  let rawMap : (DS ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
      (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) :=
    (kerDomEquiv m n l p).symm.toLinearMap.comp (ι₀'.rTensor (Fin l → ℂ))
  have hvanish : ∀ x,
      rawMap x ∈ LinearMap.ker (koszulFlattening p (matrixMulTensor m n l)) := by
    intro x
    rw [LinearMap.mem_ker]
    apply (kerCodEquiv m n l p).injective
    rw [(kerCodEquiv m n l p).map_zero]
    have hfac := LinearMap.congr_fun (kerCodEquiv_comp_koszulFlattening m n l p) (rawMap x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hfac
    have hraw : kerDomEquiv m n l p (rawMap x) = (ι₀'.rTensor (Fin l → ℂ)) x :=
      (kerDomEquiv m n l p).apply_symm_apply _
    rw [hfac, hraw, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hcomp0 : (psiRepMap m n p).comp ι₀' = 0 := LinearMap.ext fun y ↦ (ι₀ y).2
    rw [hcomp0, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hrTensor_inj : Function.Injective (ι₀'.rTensor (Fin l → ℂ)) :=
    rTensor_fin_injective l (fun _ _ h ↦ hι₀_inj (Subtype.ext h))
  have heqv : ∀ (g : GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ) (x : DS ⊗[ℂ] (Fin l → ℂ)),
      rawMap ((extTprod ρ₁ (stdRep ℂ l)) ((g.1, g.2.1), g.2.2) x) =
        koszulDomRep m n l p g (rawMap x) := by
    intro g x
    apply (kerDomEquiv m n l p).injective
    have hinter := (kerDomEquiv_isIntertwining m n l p).isIntertwining g (rawMap x)
    simp only [LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply, assocProdHom,
      MonoidHom.coe_mk, OneHom.coe_mk] at hinter
    have hraw : ∀ z, kerDomEquiv m n l p (rawMap z) = (ι₀'.rTensor (Fin l → ℂ)) z := fun z ↦
      (kerDomEquiv m n l p).apply_symm_apply _
    rw [hinter, hraw, hraw]
    have hlin : (ι₀'.rTensor (Fin l → ℂ)).comp
          ((extTprod ρ₁ (stdRep ℂ l)) ((g.1, g.2.1), g.2.2)) =
        (extTprod (domRep m n p) (stdRep ℂ l) ((g.1, g.2.1), g.2.2)).comp
          (ι₀'.rTensor (Fin l → ℂ)) := by
      apply TensorProduct.ext'
      intro y v
      simp only [LinearMap.comp_apply, extTprod_apply_tmul, LinearMap.rTensor_tmul, ι₀',
        Submodule.coe_subtype]
      congr 1
      exact hι₀_eqv (g.1, g.2.1) y
    exact LinearMap.congr_fun hlin x
  exact ⟨rawMap.codRestrict (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))) hvanish,
    fun _ _ hxy ↦ hrTensor_inj ((kerDomEquiv m n l p).symm.injective (congrArg Subtype.val hxy)),
    heqv⟩

/-- **Lemma 4.2** (Landsberg–Ottaviani, `toc-v011a011`, §4.1):
$\ker (M_{\langle m, n, l \rangle})_A^{\wedge p}$ contains a
$\mathrm{GL}(M) \times \mathrm{GL}(U) \times \mathrm{GL}(L)$-equivariant copy of
$\bigoplus_{\pi} S_{\pi'} M \otimes S_{\pi + (1)} U \otimes L$ over
$\pi \in \mathrm{kernelPartitions}(m, n, p)$. -/
theorem lemma_4_2 (m n l p : ℕ) :
    ∃ ι : ((⨁ π : kernelPartitions m n p,
        (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))).toSubmodule)
        ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
      LinearMap.ker (koszulFlattening p (matrixMulTensor m n l)),
      Function.Injective ι ∧
      ∀ (g : GL (Fin m) ℂ × GL (Fin n) ℂ × GL (Fin l) ℂ) (x),
        (ι ((extTprod
          (Representation.directSum fun π : kernelPartitions m n p ↦
            extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
              (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))))
          (stdRep ℂ l)) ((g.1, g.2.1), g.2.2) x) :
          Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) =
          koszulDomRep m n l p g (ι x) := by
  classical
  obtain ⟨ι₀, hι₀_inj, hι₀_eqv⟩ := lemma_4_2_psi m n p
  exact lemma_4_2_lift _ ι₀ hι₀_inj hι₀_eqv

/-- **Lemma 4.2 (dimension lower bound)**:
$\dim \ker (M_{\langle m, n, l \rangle})_A^{\wedge p} \ge
l \sum_{\pi \in \mathrm{kernelPartitions}(m, n, p)}
\dim S_{\pi'} M \cdot \dim S_{\pi + (1)} U$. -/
theorem lemma_4_2_finrank_ker (m n l p : ℕ) :
    l * (∑ π ∈ kernelPartitions m n p,
        Module.finrank ℂ
          (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.conjugate)).toSubmodule *
        Module.finrank ℂ
          (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π))).toSubmodule) ≤
      Module.finrank ℂ (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))) := by
  classical
  obtain ⟨ι₀, hι₀, _⟩ := lemma_4_2_psi m n p
  rw [finrank_ker_koszulFlattening_eq_mul_psiRepMap]; refine Nat.mul_le_mul_left l ?_
  let F : p.Partition → Type := fun π ↦
    (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.conjugate)).toSubmodule ⊗[ℂ]
    (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π))).toSubmodule
  have hds := (DirectSum.linearEquivFunOnFintype ℂ (kernelPartitions m n p)
    (fun π ↦ F π.1)).finrank_eq
  rw [Module.finrank_pi_fintype,
    Finset.sum_coe_sort (kernelPartitions m n p) (fun π ↦ Module.finrank ℂ (F π))] at hds
  exact (hds.trans (Finset.sum_congr rfl fun _ _ ↦ Module.finrank_tensorProduct)).symm.trans_le
    (LinearMap.finrank_le_finrank_of_injective hι₀)

end PsiRepAndLemma42

end Papers.toc_v011a011
