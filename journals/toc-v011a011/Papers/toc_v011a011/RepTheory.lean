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

public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# Representation-theoretic decompositions (Appendix A and eq. 2.2)

This module formalizes the representation-theoretic identities used in Sections 2.2 and 4 and
summarized in Appendix A of J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the Border
Rank of Matrix Multiplication* (Theory of Computing, 2015, `doi:10.4086/toc.2015.v011a011`),
building directly on `TauCeti`'s Weyl modules, Schur–Weyl duality, Schur polynomial Pieri and
Cauchy identities, and Weyl's unitarian trick.

## Main definitions

* `Papers.toc_v011a011.extTprod`: external tensor product of representations of `G₁` and `G₂`
  as a representation of `G₁ × G₂`.
* `Papers.toc_v011a011.IsBiRationalRep`: rational representations of
  `GL (Fin m) ℂ × GL (Fin n) ℂ`.

## Main results

* `Papers.toc_v011a011.dual_cauchy_schurPoly`: the dual Cauchy identity
  $\sum_{\mu \vdash p} s_\mu(f) s_{\mu'}(g) = e_p(f_i g_j)$.
* `Papers.toc_v011a011.IsBiRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`:
  two-factor unitarian trick determining bi-rational representations of
  `GL (Fin m) ℂ × GL (Fin n) ℂ` by their diagonal characters.
* `Papers.toc_v011a011.appendix_A1_schur_weyl`, `appendix_A1_symPower_equiv`,
  `appendix_A1_extPower_equiv`: Appendix A.1 identities.
* `Papers.toc_v011a011.appendix_A2_skew_cauchy` (eq. A.1),
  `Papers.toc_v011a011.appendix_A2_sym_cauchy` (eq. A.2),
  `appendix_A2_sym2_tprod`, `appendix_A2_ext2_tprod`, and `equation_2_2_decomposition`:
  Cauchy and skew-Cauchy $\mathrm{GL}(A) \times \mathrm{GL}(B)$-module decompositions.
* `Papers.toc_v011a011.appendix_A3_pieri_std`, `appendix_A3_pieri_sym`,
  `appendix_A3_pieri_ext`: Appendix A.3 Pieri rules for $\mathrm{GL}(V)$-representations.
-/

public section

open scoped TensorProduct BigOperators
open MvPolynomial Finset TauCeti

namespace Papers.toc_v011a011

section DualCauchy

variable {R : Type*} [CommSemiring R]

/-- Generating function of evaluated elementary symmetric polynomials:
`∑_m e_m(ψ) X^m = ∏_a (1 + ψ(a) X)`. -/
private theorem mk_aeval_esymm_eq_prod {α S : Type*} [Fintype α]
    [CommSemiring S] [Algebra R S] (ψ : α → S) :
    PowerSeries.mk (fun m ↦ MvPolynomial.aeval ψ (MvPolynomial.esymm α R m)) =
      ∏ a : α, (1 + PowerSeries.C (ψ a) * PowerSeries.X) := by
  simp_rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  exact TauCeti.mk_multiset_esymm_eq_prod_one_add_X ψ

/-- `eₙ` of the products `fᵢ gⱼ`, grouped by the first index:
`eₙ(fᵢ gⱼ) = ∑_l ∏ᵢ fᵢ^{lᵢ} e_{lᵢ}(g)` over exponent vectors `l` of total degree `n`. -/
theorem aeval_esymm_prod_eq_sum_finsuppAntidiag {σ τ S : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [CommSemiring S] [Algebra R S] (f : σ → S) (g : τ → S) (n : ℕ) :
    MvPolynomial.aeval (fun p : σ × τ ↦ f p.1 * g p.2) (MvPolynomial.esymm (σ × τ) R n) =
      ∑ l ∈ Finset.finsuppAntidiag Finset.univ n,
        ∏ i, f i ^ l i * MvPolynomial.aeval g (MvPolynomial.esymm τ R (l i)) := by
  have hscale (i : σ) (m : ℕ) : f i ^ m * MvPolynomial.aeval g (MvPolynomial.esymm τ R m) =
      MvPolynomial.aeval (fun j ↦ f i * g j) (MvPolynomial.esymm τ R m) := by
    classical
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  have h : PowerSeries.mk (fun m ↦ MvPolynomial.aeval (fun p : σ × τ ↦ f p.1 * g p.2)
      (MvPolynomial.esymm (σ × τ) R m)) =
      ∏ i, PowerSeries.mk fun m ↦ f i ^ m * MvPolynomial.aeval g (MvPolynomial.esymm τ R m) := by
    simp only [hscale, mk_aeval_esymm_eq_prod, Fintype.prod_prod_type]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using congrArg (PowerSeries.coeff n) h

/-- Partition-conjugate reindexing of the weight-refined branching rule: for shapes `μ` whose
conjugate has weight `c`, the branching splits over vertical strips `μ / ν`. -/
private theorem card_weight_conjugate_eq_sum_verticalStrip {k n : ℕ} (c : Fin (k + 1) → ℕ)
    (μ : (n + c (Fin.last k)).Partition)
    [DecidablePred fun ν : n.Partition ↦
      (YoungDiagram.ofPartition μ).IsVerticalStrip (YoungDiagram.ofPartition ν)] :
    Nat.card {T : BoundedSSYT (k + 1) (YoungDiagram.ofPartition μ.conjugate) //
        ⇑(BoundedSSYT.weight T) = c} =
      ∑ ν : n.Partition with
          (YoungDiagram.ofPartition μ).IsVerticalStrip (YoungDiagram.ofPartition ν),
        Nat.card {T : BoundedSSYT k (YoungDiagram.ofPartition ν.conjugate) //
          ⇑(BoundedSSYT.weight T) = fun i ↦ c i.castSucc} := by
  classical
  rw [BoundedSSYT.card_weight_eq_sum_interlacingShapes]
  symm
  refine Finset.sum_bij_ne_zero
    (fun ν _ _ ↦ YoungDiagram.ofPartition ν.conjugate)
    (fun ν hν hne ↦ ?_)
    (fun ν₁ _ _ ν₂ _ _ h ↦ by
      have h1 := YoungDiagram.ofPartition_injective h
      simpa [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate h1)
    (fun d hd hne ↦ ?_)
    (fun _ _ _ ↦ rfl)
  · refine Finset.mem_filter.mpr ⟨YoungDiagram.mem_interlacingShapes.mpr ⟨?_, ?_⟩, ?_⟩
    · have hv := (Finset.mem_filter.mp hν).2
      rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose] at hv
      simpa [YoungDiagram.ofPartition_conjugate] using hv
    · refine not_lt.mp fun hlt ↦ hne ?_
      have := BoundedSSYT.isEmpty_of_lt_colLen hlt
      exact Nat.card_of_isEmpty
    · rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  · obtain ⟨hd_int, hd_card⟩ := Finset.mem_filter.mp hd
    have hcard_d : d.card = n := by rw [YoungDiagram.card_ofPartition] at hd_card; omega
    let ν := (d.toPartition hcard_d).conjugate
    have hν_conj : YoungDiagram.ofPartition ν.conjugate = d := by
      simp [ν, Nat.Partition.conjugate_conjugate, YoungDiagram.ofPartition_toPartition]
    refine ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, hν_conj⟩
    · rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose]
      have h1 : (YoungDiagram.ofPartition μ).transpose = YoungDiagram.ofPartition μ.conjugate :=
        (YoungDiagram.ofPartition_conjugate μ).symm
      have h2 : (YoungDiagram.ofPartition ν).transpose = d := by
        rw [← YoungDiagram.ofPartition_conjugate, hν_conj]
      rw [h1, h2]
      exact (YoungDiagram.mem_interlacingShapes.mp hd_int).1
    · rwa [hν_conj]

/-- Dual Pieri iteration: `∏ᵢ e_{cᵢ} = ∑_{μ ⊢ n} K_{μ', c} s_μ`. -/
private theorem prod_esymm_eq_sum_card_smul (N : ℕ) :
    ∀ (k : ℕ) (c : Fin k → ℕ) (n : ℕ), ∑ i, c i = n →
      ∏ i, MvPolynomial.esymm (Fin N) R (c i) =
        ∑ μ : n.Partition,
          (Nat.card {T : BoundedSSYT k (YoungDiagram.ofPartition μ.conjugate) //
            ⇑(BoundedSSYT.weight T) = c} : R) •
            TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition μ)
  | 0, c, n, hc => by
    rw [Fin.sum_univ_zero] at hc
    subst hc
    have hbot : YoungDiagram.ofPartition (default : Nat.Partition 0) = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition _)).trans
        YoungDiagram.cells_bot.symm)
    have hbot_c : YoungDiagram.ofPartition (default : Nat.Partition 0).conjugate = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition _)).trans
        YoungDiagram.cells_bot.symm)
    have hcard : Nat.card {T : BoundedSSYT 0 (YoungDiagram.ofPartition
        (default : Nat.Partition 0).conjugate) // ⇑(BoundedSSYT.weight T) = c} = 1 := by
      rw [hbot_c, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun T T' ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
        ⟨⟨default, Subsingleton.elim _ _⟩⟩⟩
    rw [Fin.prod_univ_zero, Fintype.sum_unique, hcard, hbot, TauCeti.diagramSchurPoly_bot,
      Nat.cast_one, one_smul]
  | k + 1, c, n, hc => by
    classical
    rw [Fin.sum_univ_castSucc] at hc
    subst hc
    have pieri (ν : (∑ i : Fin k, c i.castSucc).Partition) :
        MvPolynomial.esymm (Fin N) R (c (Fin.last k)) *
            TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition ν) =
          ∑ μ : (∑ i : Fin k, c i.castSucc + c (Fin.last k)).Partition with
              (YoungDiagram.ofPartition μ).IsVerticalStrip (YoungDiagram.ofPartition ν),
            TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition μ) := by
      have h := TauCeti.esymm_mul_diagramSchurPoly (R := R) (N := N)
        (YoungDiagram.ofPartition ν) (c (Fin.last k))
      rwa [YoungDiagram.card_ofPartition] at h
    rw [Fin.prod_univ_castSucc, prod_esymm_eq_sum_card_smul N k _ _ rfl, mul_comm, Finset.mul_sum]
    simp_rw [mul_smul_comm, pieri, Finset.smul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [card_weight_conjugate_eq_sum_verticalStrip, Nat.cast_sum, Finset.sum_smul,
      Finset.sum_filter]

/-- Product of elementary symmetric polynomials expanded in the Schur basis with conjugate
coefficients: `∏ᵢ e_{lᵢ}(y) = ∑_{μ ⊢ n} ([x^l] s_{μ'}(x)) s_μ(y)`. -/
theorem prod_esymm_eq_sum_coeff_schurPoly_conjugate_smul_schurPoly {σ : Type*} [Fintype σ]
    (τ : Type*) [Fintype τ] {n : ℕ} {l : σ →₀ ℕ} (hl : l.degree = n) :
    ∏ i, MvPolynomial.esymm τ R (l i) =
      ∑ μ : n.Partition, (TauCeti.schurPoly σ R μ.conjugate).coeff l •
        TauCeti.schurPoly τ R μ := by
  classical
  let eσ := Fintype.equivFin σ
  let d : Fin (Fintype.card σ) →₀ ℕ := Finsupp.equivMapDomain eσ l
  have hdeg : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, ← hl, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Fintype.sum_equiv eσ.symm _ _ fun i ↦ by simp [d]
  have h0 := prod_esymm_eq_sum_card_smul (R := R) (Fintype.card τ) (Fintype.card σ) d n hdeg
  apply_fun MvPolynomial.rename (Fintype.equivFin τ).symm at h0
  rw [map_prod, map_sum] at h0
  simp only [MvPolynomial.rename_esymm, map_smul, ← TauCeti.schurPoly_eq_rename] at h0
  rw [Fintype.prod_equiv eσ _ (fun i ↦ MvPolynomial.esymm τ R (d i)) (fun i ↦ by simp [d]), h0]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1
  rw [TauCeti.coeff_schurPoly,
    Nat.card_congr (Equiv.subtypeEquivRight fun T ↦ DFunLike.coe_fn_eq),
    BoundedSSYT.card_weight_eq]
  congr 2
  simp [d, eσ, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]

/-- **The dual Cauchy identity** in degree `n`:
$\sum_{\mu \vdash n} s_\mu(f) s_{\mu'}(g) = e_n(f_i g_j)$. -/
theorem dual_cauchy_schurPoly {σ τ S : Type*} [Fintype σ] [Fintype τ]
    [CommSemiring S] [Algebra R S] (f : σ → S) (g : τ → S) (n : ℕ) :
    ∑ μ : n.Partition,
        MvPolynomial.aeval f (TauCeti.schurPoly σ R μ) *
        MvPolynomial.aeval g (TauCeti.schurPoly τ R μ.conjugate) =
      MvPolynomial.aeval (fun p : σ × τ ↦ f p.1 * g p.2) (MvPolynomial.esymm (σ × τ) R n) := by
  classical
  rw [aeval_esymm_prod_eq_sum_finsuppAntidiag]
  have h (l : σ →₀ ℕ) (hl : l ∈ Finset.finsuppAntidiag Finset.univ n) :
      ∏ i, f i ^ l i * MvPolynomial.aeval g (MvPolynomial.esymm τ R (l i)) =
        ∑ μ : n.Partition,
          algebraMap R S ((TauCeti.schurPoly σ R μ.conjugate).coeff l) * (∏ i, f i ^ l i) *
            MvPolynomial.aeval g (TauCeti.schurPoly τ R μ) := by
    rw [Finset.prod_mul_distrib, ← map_prod,
      prod_esymm_eq_sum_coeff_schurPoly_conjugate_smul_schurPoly (R := R) τ
        (by rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.mp hl).1]),
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
    ring
  have hreidx :
      (∑ μ : n.Partition,
        MvPolynomial.aeval f (TauCeti.schurPoly σ R μ) *
        MvPolynomial.aeval g (TauCeti.schurPoly τ R μ.conjugate)) =
      ∑ μ : n.Partition,
        MvPolynomial.aeval f (TauCeti.schurPoly σ R μ.conjugate) *
        MvPolynomial.aeval g (TauCeti.schurPoly τ R μ) :=
    Fintype.sum_equiv
      { toFun := Nat.Partition.conjugate
        invFun := Nat.Partition.conjugate
        left_inv := Nat.Partition.conjugate_conjugate
        right_inv := Nat.Partition.conjugate_conjugate }
      _ _ fun μ ↦ by simp [Nat.Partition.conjugate_conjugate]
  rw [hreidx]
  simp only [Finset.sum_congr rfl h,
    (TauCeti.isHomogeneous_schurPoly _).aeval_eq_sum_finsuppAntidiag, Finset.sum_mul]
  exact Finset.sum_comm

end DualCauchy

section TwoFactorUnitaryTrick

/-- External tensor product of a `G₁`-representation and a `G₂`-representation as a
representation of `G₁ × G₂`. -/
noncomputable def extTprod {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Monoid G₁] [Monoid G₂]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G₁ V₁) (ρ₂ : Representation k G₂ V₂) :
    Representation k (G₁ × G₂) (V₁ ⊗[k] V₂) :=
  Representation.tprod
    (ρ₁.comp (MonoidHom.fst G₁ G₂) : Representation k (G₁ × G₂) V₁)
    (ρ₂.comp (MonoidHom.snd G₁ G₂) : Representation k (G₁ × G₂) V₂)

@[simp]
theorem extTprod_apply_tmul {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Monoid G₁] [Monoid G₂]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G₁ V₁) (ρ₂ : Representation k G₂ V₂)
    (g₁ : G₁) (g₂ : G₂) (v₁ : V₁) (v₂ : V₂) :
    extTprod ρ₁ ρ₂ (g₁, g₂) (v₁ ⊗ₜ[k] v₂) = ρ₁ g₁ v₁ ⊗ₜ[k] ρ₂ g₂ v₂ := by
  simp [extTprod]

/-- The character of an external tensor product `extTprod ρ₁ ρ₂` at `(g₁, g₂)` is the product of
the characters `ρ₁.character g₁ * ρ₂.character g₂`. -/
@[simp]
theorem char_extTprod {k G₁ G₂ V₁ V₂ : Type*} [Field k] [Group G₁] [Group G₂]
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (ρ₁ : Representation k G₁ V₁) (ρ₂ : Representation k G₂ V₂) (g₁ : G₁) (g₂ : G₂) :
    (extTprod ρ₁ ρ₂).character (g₁, g₂) = ρ₁.character g₁ * ρ₂.character g₂ := by
  rw [extTprod, Representation.char_tensor, Pi.mul_apply]
  rfl

/-- A representation of `GL (Fin m) ℂ × GL (Fin n) ℂ` is **bi-rational** if its restrictions to
each factor `GL (Fin m) ℂ` and `GL (Fin n) ℂ` are rational representations. -/
def IsBiRationalRep {m n : ℕ} {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W) : Prop :=
  IsRationalRep (ρ.comp (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) ∧
    IsRationalRep (ρ.comp (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ)))

namespace IsBiRationalRep

section

variable {m n : ℕ}

/-- A bi-rational representation is finite-dimensional. -/
theorem finite {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W} (h : IsBiRationalRep ρ) :
    Module.Finite ℂ W :=
  h.1.finite

/-- The unitary-group product inclusion `U(m) × U(n) →* GL m ℂ × GL n ℂ`. -/
def unitaryProdHom (m n : ℕ) :
    (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) →*
      (GL (Fin m) ℂ × GL (Fin n) ℂ) :=
  MonoidHom.prodMap Unitary.toUnits Unitary.toUnits

section Basic

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
  {σ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W'}

/-- Matrix coefficients of a bi-rational representation restricted to `U(m) × U(n)` are
continuous. -/
theorem continuous_dual_apply_unitaryProd (h : IsBiRationalRep ρ) (f : Module.Dual ℂ W) (w : W) :
    Continuous fun u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
      f (ρ (unitaryProdHom m n u) w) := by
  have := h.finite
  let b := Module.finBasis ℂ W
  have heq : (fun u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
      f (ρ (unitaryProdHom m n u) w)) =
      fun u ↦ ∑ i, (f (ρ (Unitary.toUnits u.1, 1) (b i))) *
        (b.coord i (ρ (1, Unitary.toUnits u.2) w)) := by
    funext ⟨u₁, u₂⟩
    have hsplit : unitaryProdHom m n (u₁, u₂) =
        (Unitary.toUnits u₁, 1) * (1, Unitary.toUnits u₂) := by
      ext <;> simp [unitaryProdHom]
    rw [hsplit, map_mul, mul_apply_eq_comp]
    conv_lhs => rw [← b.sum_repr (ρ (1, Unitary.toUnits u₂) w)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq]
  have hterm : ∀ i, Continuous fun u :
      Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
        f (ρ (Unitary.toUnits u.1, 1) (b i)) * b.coord i (ρ (1, Unitary.toUnits u.2) w) := fun i ↦
    ((h.1.continuous_dual_apply_toUnits f (b i)).comp continuous_fst).mul
      ((h.2.continuous_dual_apply_toUnits (b.coord i) w).comp continuous_snd)
  clear heq
  induction (Finset.univ : Finset (Fin (Module.finrank ℂ W))) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s hi ih =>
    simpa only [Finset.sum_cons, Function.comp_def] using
      continuous_add.comp ((hterm i).prodMk ih)

/-- Every bi-rational representation of `GL m ℂ × GL n ℂ` is completely reducible. -/
theorem isSemisimpleRepresentation (h : IsBiRationalRep ρ) : ρ.IsSemisimpleRepresentation := by
  have := h.finite
  let ρu : Representation ℂ (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) W :=
    ρ.comp (unitaryProdHom m n)
  have hss : ρu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous ρu h.continuous_dual_apply_unitaryProd
  -- A subspace is `GL m × GL n`-invariant iff it is `U(m) × U(n)`-invariant.
  let iso : Subrepresentation ρu ≃o Subrepresentation ρ :=
    { toFun := fun S ↦
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun ⟨g₁, g₂⟩ v hv ↦ by
            have h1 : ρ (1, g₂) v ∈ S.toSubmodule :=
              h.2.apply_mem_of_forall_unitary
                (fun u₂ w hw ↦ by
                  simpa [ρu, unitaryProdHom] using S.apply_mem_toSubmodule (1, u₂) hw)
                g₂ hv
            have h2 : ρ (g₁, 1) (ρ (1, g₂) v) ∈ S.toSubmodule :=
              h.1.apply_mem_of_forall_unitary
                (fun u₁ w hw ↦ by
                  simpa [ρu, unitaryProdHom] using S.apply_mem_toSubmodule (u₁, 1) hw)
                g₁ h1
            have hmul : (g₁, g₂) = (g₁, 1) * (1, g₂) := by ext <;> simp
            rw [hmul, map_mul, mul_apply_eq_comp]
            exact h2 }
      invFun := fun S ↦
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun u _ hv ↦ S.apply_mem_toSubmodule (unitaryProdHom m n u) hv }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_rel_iff' := by rfl }
  exact iso.complementedLattice_iff.mp hss

/-- A `U(m) × U(n)`-intertwining map between bi-rational representations intertwines
`GL m ℂ × GL n ℂ`. -/
theorem isIntertwiningMap_of_unitaryProd (hρ : IsBiRationalRep ρ) (hσ : IsBiRationalRep σ)
    {φ : W →ₗ[ℂ] W'}
    (hφ : Representation.IsIntertwiningMap
      (ρ.comp (unitaryProdHom m n) : Representation ℂ _ W)
      (σ.comp (unitaryProdHom m n) : Representation ℂ _ W') φ) :
    ρ.IsIntertwiningMap σ φ := by
  let ρ₁ : Representation ℂ (GL (Fin m) ℂ) W := ρ.comp (MonoidHom.inl _ _)
  let σ₁ : Representation ℂ (GL (Fin m) ℂ) W' := σ.comp (MonoidHom.inl _ _)
  let ρ₂ : Representation ℂ (GL (Fin n) ℂ) W := ρ.comp (MonoidHom.inr _ _)
  let σ₂ : Representation ℂ (GL (Fin n) ℂ) W' := σ.comp (MonoidHom.inr _ _)
  have h1 : ρ₁.IsIntertwiningMap σ₁ φ :=
    hρ.1.isIntertwiningMap_of_comp_toUnits hσ.1
      ⟨fun u₁ w ↦ by simpa [ρ₁, σ₁, unitaryProdHom] using hφ.isIntertwining (u₁, 1) w⟩
  have h2 : ρ₂.IsIntertwiningMap σ₂ φ :=
    hρ.2.isIntertwiningMap_of_comp_toUnits hσ.2
      ⟨fun u₂ w ↦ by simpa [ρ₂, σ₂, unitaryProdHom] using hφ.isIntertwining (1, u₂) w⟩
  refine ⟨fun ⟨g₁, g₂⟩ w ↦ ?_⟩
  have hmul : (g₁, g₂) = (g₁, 1) * (1, g₂) := by ext <;> simp
  rw [hmul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  have step2 := h2.isIntertwining g₂ w
  have step1 := h1.isIntertwining g₁ (ρ (1, g₂) w)
  simp only [ρ₁, σ₁, ρ₂, σ₂, MonoidHom.comp_apply, MonoidHom.inl_apply,
    MonoidHom.inr_apply] at step1 step2
  rw [step1, step2]

/-- **Two-factor unitarian trick**: bi-rational representations of `GL (Fin m) ℂ × GL (Fin n) ℂ`
whose characters agree on all pairs of invertible diagonal matrices `(diagGL s, diagGL t)` are
equivalent. -/
theorem nonempty_equiv_of_forall_character_diagGL_eq (hρ : IsBiRationalRep ρ)
    (hσ : IsBiRationalRep σ)
    (h : ∀ (s : Fin m → ℂˣ) (t : Fin n → ℂˣ),
      ρ.character (diagGL s, diagGL t) = σ.character (diagGL s, diagGL t)) :
    Nonempty (ρ.Equiv σ) := by
  have := hρ.finite
  have := hσ.finite
  let ρu : Representation ℂ (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) W :=
    ρ.comp (unitaryProdHom m n)
  let σu : Representation ℂ (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) W' :=
    σ.comp (unitaryProdHom m n)
  have : ρu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous ρu hρ.continuous_dual_apply_unitaryProd
  have : σu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous σu hσ.continuous_dual_apply_unitaryProd
  have hchar : ρu.character = σu.character := funext fun ⟨u₁, u₂⟩ ↦ by
    obtain ⟨z₁, hz₁⟩ := exists_isConj_unitaryTorusHom u₁
    obtain ⟨z₂, hz₂⟩ := exists_isConj_unitaryTorusHom u₂
    obtain ⟨c₁, hc₁⟩ := isConj_iff.mp hz₁
    obtain ⟨c₂, hc₂⟩ := isConj_iff.mp hz₂
    rw [← Representation.char_conj ρu (u₁, u₂) (c₁, c₂),
      ← Representation.char_conj σu (u₁, u₂) (c₁, c₂)]
    have hconj : (c₁, c₂) * (u₁, u₂) * (c₁, c₂)⁻¹ = (c₁ * u₁ * c₁⁻¹, c₂ * u₂ * c₂⁻¹) := by
      ext <;> simp
    rw [hconj, hc₁, hc₂]
    simpa [ρu, σu, unitaryProdHom, Representation.character, toUnits_unitaryTorusHom] using h _ _
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
    ρu σu hchar
  have hint := hρ.isIntertwiningMap_of_unitaryProd hσ
    ⟨fun u w ↦ by
      have he := LinearMap.congr_fun (e.isIntertwining' u) w
      simpa only [ρu, σu, MonoidHom.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Representation.Equiv.toLinearEquiv_apply] using he⟩
  exact ⟨.mk e.toLinearEquiv fun g ↦ LinearMap.ext fun w ↦ hint.isIntertwining g w⟩

end Basic

/-- Trace-form two-factor unitarian trick requiring only `[AddCommMonoid]` on the carriers (useful
for `Representation.directSum` of `TensorProduct` carriers). -/
theorem nonempty_equiv_of_forall_trace_diagGL_eq {W W' : Type*}
    [AddCommMonoid W] [Module ℂ W] [AddCommMonoid W'] [Module ℂ W']
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    {σ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W'}
    (hρ : IsBiRationalRep ρ) (hσ : IsBiRationalRep σ)
    (h : ∀ (s : Fin m → ℂˣ) (t : Fin n → ℂˣ),
      LinearMap.trace ℂ W (ρ (diagGL s, diagGL t)) =
        LinearMap.trace ℂ W' (σ (diagGL s, diagGL t))) :
    Nonempty (ρ.Equiv σ) := by
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup W' := Module.addCommMonoidToAddCommGroup ℂ
  exact nonempty_equiv_of_forall_character_diagGL_eq hρ hσ h

/-- Trace of a finite direct sum of representations, stated with `[AddCommMonoid]` carriers. -/
theorem trace_directSum {k G ι : Type*} [Field k] [Monoid G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, Module.Finite k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (g : G) :
    LinearMap.trace k (DirectSum ι V) (Representation.directSum ρ g) =
      ∑ i, LinearMap.trace k (V i) (ρ i g) :=
  @Representation.char_directSum k G ι _ _ _ V (fun _ ↦ Module.addCommMonoidToAddCommGroup k)
    _ _ ρ g

/-- A rational representation pulled back along the second projection is bi-rational. -/
theorem comp_snd {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ₂ : Representation ℂ (GL (Fin n) ℂ) V} (h₂ : IsRationalRep ρ₂) :
    IsBiRationalRep (ρ₂.comp (MonoidHom.snd (GL (Fin m) ℂ) (GL (Fin n) ℂ))) := by
  have := h₂.finite
  constructor
  · have heq : (ρ₂.comp (MonoidHom.snd (GL (Fin m) ℂ) (GL (Fin n) ℂ))).comp
        (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ)) =
        Representation.trivial ℂ (GL (Fin m) ℂ) V := by
      ext g v; simp
    rw [heq, isRationalRep_iff_forall_dual_apply_mem_rationalFunctions]
    intro f w
    exact Subalgebra.algebraMap_mem
      (TauCeti.Matrix.GeneralLinearGroup.rationalFunctions ℂ m) (f w)
  · exact h₂

/-- External tensor products of rational representations are bi-rational. -/
theorem extTprod_isBiRational {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (GL (Fin m) ℂ) V₁} {ρ₂ : Representation ℂ (GL (Fin n) ℂ) V₂}
    (h₁ : IsRationalRep ρ₁) (h₂ : IsRationalRep ρ₂) :
    IsBiRationalRep (extTprod ρ₁ ρ₂) := by
  have := h₁.finite
  have := h₂.finite
  have htriv₁ : IsRationalRep (Representation.trivial ℂ (GL (Fin m) ℂ) V₂) := by
    rw [isRationalRep_iff_forall_dual_apply_mem_rationalFunctions]
    intro f w
    exact Subalgebra.algebraMap_mem
      (TauCeti.Matrix.GeneralLinearGroup.rationalFunctions ℂ m) (f w)
  have htriv₂ : IsRationalRep (Representation.trivial ℂ (GL (Fin n) ℂ) V₁) := by
    rw [isRationalRep_iff_forall_dual_apply_mem_rationalFunctions]
    intro f w
    exact Subalgebra.algebraMap_mem
      (TauCeti.Matrix.GeneralLinearGroup.rationalFunctions ℂ n) (f w)
  constructor
  · have heq : (extTprod ρ₁ ρ₂).comp (MonoidHom.inl _ _) =
        ρ₁.tprod (Representation.trivial ℂ (GL (Fin m) ℂ) V₂) := by
      ext g v₁ v₂; simp [extTprod]
    rw [heq]; exact h₁.tprod htriv₁
  · have heq : (extTprod ρ₁ ρ₂).comp (MonoidHom.inr _ _) =
        (Representation.trivial ℂ (GL (Fin n) ℂ) V₁).tprod ρ₂ := by
      ext g v₁ v₂; simp [extTprod]
    rw [heq]; exact htriv₂.tprod h₂

private theorem isRationalRep_prod {k : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (GL (Fin k) ℂ) V₁} {ρ₂ : Representation ℂ (GL (Fin k) ℂ) V₂}
    (h₁ : IsRationalRep ρ₁) (h₂ : IsRationalRep ρ₂) : IsRationalRep (ρ₁.prod ρ₂) := by
  have := h₁.finite
  have := h₂.finite
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f vw ↦ ?_
  have heq : (fun g ↦ f ((ρ₁.prod ρ₂) g vw)) =
      (fun g ↦ (f ∘ₗ LinearMap.inl ℂ V₁ V₂) (ρ₁ g vw.1)) +
      (fun g ↦ (f ∘ₗ LinearMap.inr ℂ V₁ V₂) (ρ₂ g vw.2)) := by
    funext g
    simp only [Pi.add_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      ← map_add]
    congr 1; ext <;> simp [Representation.prod]
  rw [heq]
  exact Subalgebra.add_mem _ (h₁.dual_apply_mem_rationalFunctions _ _)
    (h₂.dual_apply_mem_rationalFunctions _ _)

/-- Binary direct sums (`Representation.prod`) of bi-rational representations are bi-rational. -/
theorem prod {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    {σ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W'}
    (hρ : IsBiRationalRep ρ) (hσ : IsBiRationalRep σ) :
    IsBiRationalRep (ρ.prod σ) := by
  constructor
  · have heq : (ρ.prod σ).comp (MonoidHom.inl _ _) =
        Representation.prod (ρ.comp (MonoidHom.inl _ _) : Representation ℂ _ W)
          (σ.comp (MonoidHom.inl _ _) : Representation ℂ _ W') := by
      ext g <;> simp [Representation.prod]
    rw [heq]; exact isRationalRep_prod hρ.1 hσ.1
  · have heq : (ρ.prod σ).comp (MonoidHom.inr _ _) =
        Representation.prod (ρ.comp (MonoidHom.inr _ _) : Representation ℂ _ W)
          (σ.comp (MonoidHom.inr _ _) : Representation ℂ _ W') := by
      ext g <;> simp [Representation.prod]
    rw [heq]; exact isRationalRep_prod hρ.2 hσ.2

/-- Finite direct sums of bi-rational representations are bi-rational. -/
theorem directSum {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    {τ : ∀ i, Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) (V i)}
    (h : ∀ i, IsBiRationalRep (τ i)) :
    IsBiRationalRep (Representation.directSum τ) := by
  let _ (i : ι) : AddCommGroup (V i) := Module.addCommMonoidToAddCommGroup ℂ
  constructor
  · have heq : (Representation.directSum τ).comp (MonoidHom.inl _ _) =
        Representation.directSum fun i ↦
          ((τ i).comp (MonoidHom.inl _ _) : Representation ℂ _ (V i)) := by
      ext g i v; simp
    rw [heq]; exact IsRationalRep.directSum fun i ↦ (h i).1
  · have heq : (Representation.directSum τ).comp (MonoidHom.inr _ _) =
        Representation.directSum fun i ↦
          ((τ i).comp (MonoidHom.inr _ _) : Representation ℂ _ (V i)) := by
      ext g i v; simp
    rw [heq]; exact IsRationalRep.directSum fun i ↦ (h i).2

/-- Exterior powers of bi-rational representations are bi-rational. -/
theorem exteriorPower {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    (h : IsBiRationalRep ρ) (p : ℕ) :
    IsBiRationalRep (ρ.exteriorPower p) := by
  constructor
  · have heq : (ρ.exteriorPower p).comp (MonoidHom.inl _ _) =
        Representation.exteriorPower
          (ρ.comp (MonoidHom.inl _ _) : Representation ℂ _ W) p := by
      ext g; simp [Representation.exteriorPower_apply]
    rw [heq]; exact h.1.exteriorPower p
  · have heq : (ρ.exteriorPower p).comp (MonoidHom.inr _ _) =
        Representation.exteriorPower
          (ρ.comp (MonoidHom.inr _ _) : Representation ℂ _ W) p := by
      ext g; simp [Representation.exteriorPower_apply]
    rw [heq]; exact h.2.exteriorPower p

/-- Symmetric powers of bi-rational representations are bi-rational. -/
theorem symmetricPower {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    (h : IsBiRationalRep ρ) (p : ℕ) :
    IsBiRationalRep (ρ.symmetricPower p) := by
  constructor
  · have heq : (ρ.symmetricPower p).comp (MonoidHom.inl _ _) =
        Representation.symmetricPower
          (ρ.comp (MonoidHom.inl _ _) : Representation ℂ _ W) p := by
      ext g; simp [Representation.symmetricPower_apply]
    rw [heq]; exact h.1.symmetricPower p
  · have heq : (ρ.symmetricPower p).comp (MonoidHom.inr _ _) =
        Representation.symmetricPower
          (ρ.comp (MonoidHom.inr _ _) : Representation ℂ _ W) p := by
      ext g; simp [Representation.symmetricPower_apply]
    rw [heq]; exact h.2.symmetricPower p

/-- Tensor products of bi-rational representations are bi-rational. -/
theorem tprod {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    {σ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W'}
    (hρ : IsBiRationalRep ρ) (hσ : IsBiRationalRep σ) :
    IsBiRationalRep (ρ.tprod σ) := by
  constructor
  · have heq : (ρ.tprod σ).comp (MonoidHom.inl _ _) =
        Representation.tprod (ρ.comp (MonoidHom.inl _ _) : Representation ℂ _ W)
          (σ.comp (MonoidHom.inl _ _) : Representation ℂ _ W') := by
      ext g v w; simp
    rw [heq]; exact hρ.1.tprod hσ.1
  · have heq : (ρ.tprod σ).comp (MonoidHom.inr _ _) =
        Representation.tprod (ρ.comp (MonoidHom.inr _ _) : Representation ℂ _ W)
          (σ.comp (MonoidHom.inr _ _) : Representation ℂ _ W') := by
      ext g v w; simp
    rw [heq]; exact hρ.2.tprod hσ.2

end

end IsBiRationalRep

end TwoFactorUnitaryTrick

section AppendixA

/-! ### Appendix A.1: Representations of `GL(V)` and Schur–Weyl duality -/

/-- **Appendix A.1 (Schur–Weyl duality)**: recall of `TauCeti.schurWeylDecomposition`,
$V^{\otimes d} \cong \bigoplus_{|\pi|=d,\,\ell(\pi)\le v} [\pi] \otimes S_\pi V$ as a
$\mathfrak{S}_d \times \mathrm{GL}(V)$-module. -/
theorem appendix_A1_schur_weyl (v d : ℕ) :
    Nonempty ((permTensorPowerRep ℂ v d).Equiv
      (Representation.directSum fun μ : {μ : d.Partition // μ.parts.card ≤ v} ↦
        Representation.tprod ((spechtModuleℂ μ.1).ρ.comp (MonoidHom.fst _ (GL (Fin v) ℂ)))
          ((schurFunctor v (YoungDiagram.ofPartition μ.1)).ρ.comp
            (MonoidHom.snd (Equiv.Perm (Fin d)) _)))) :=
  ⟨TauCeti.schurWeylDecomposition v d⟩

/-- **Appendix A.1**: $S_{(d)} V \cong S^d V$ as $\mathrm{GL}(V)$-representations. -/
theorem appendix_A1_symPower_equiv (n d : ℕ) :
    Nonempty ((weylRepOfShape ℂ n (YoungDiagram.ofPartition (Nat.Partition.indiscrete d))).Equiv
      (symPowerRep ℂ n d)) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape n _).isRationalRep
    (isPolynomialRep_symPowerRep (n := n) (d := d)).isRationalRep fun t ↦ ?_
  rw [char_weylRepOfShape_ofPartition_diagonal, char_symPowerRep_diagonal,
    TauCeti.schurPoly_indiscrete]

/-- **Appendix A.1**: $S_{(1^d)} V \cong \Lambda^d V$ as $\mathrm{GL}(V)$-representations. -/
theorem appendix_A1_extPower_equiv (n d : ℕ) :
    Nonempty ((weylRepOfShape ℂ n (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones d))).Equiv
      (extPowerRep ℂ n d)) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape n _).isRationalRep
    (isPolynomialRep_extPowerRep (n := n) (d := d)).isRationalRep fun t ↦ ?_
  rw [char_weylRepOfShape_ofPartition_diagonal, char_extPowerRep_diagonal,
    TauCeti.schurPoly_ones]

/-! ### Appendix A.2: Cauchy and skew-Cauchy decomposition formulas -/

/-- Character of $\Lambda^p(\mathbb{C}^m \otimes \mathbb{C}^n)$ on pairs of diagonal matrices
`(diagGL s, diagGL t)`. -/
theorem char_extPower_extTprod_diagonal (m n p : ℕ) (s : Fin m → ℂˣ) (t : Fin n → ℂˣ) :
    ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p).character (diagGL s, diagGL t) =
      MvPolynomial.eval (fun q : Fin m × Fin n ↦ (s q.1 : ℂ) * (t q.2 : ℂ))
        (MvPolynomial.esymm (Fin m × Fin n) ℂ p) := by
  let b := (Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))
  have hdiag : ∀ q : Fin m × Fin n,
      extTprod (stdRep ℂ m) (stdRep ℂ n) (diagGL s, diagGL t) (b q) =
        ((s q.1 : ℂ) * (t q.2 : ℂ)) • b q := fun ⟨i, j⟩ ↦ by
    simp only [b, Module.Basis.tensorProduct_apply, extTprod_apply_tmul,
      stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    rw [mul_comm]
  rw [Representation.character, Representation.exteriorPower_apply,
    b.trace_map_exteriorPower_of_apply _ _ p hdiag]
  simp only [MvPolynomial.esymm, MvPolynomial.eval_sum, MvPolynomial.eval_prod,
    MvPolynomial.eval_X]
  exact (Finset.sum_subtype (Finset.powersetCard p Finset.univ)
    (fun _ ↦ Finset.mem_powersetCard_univ)
    fun S : Finset (Fin m × Fin n) ↦ ∏ q ∈ S, (s q.1 : ℂ) * (t q.2 : ℂ)).symm

/-- Character of $S^p(\mathbb{C}^m \otimes \mathbb{C}^n)$ on pairs of diagonal matrices
`(diagGL s, diagGL t)`. -/
theorem char_symPower_extTprod_diagonal (m n p : ℕ) (s : Fin m → ℂˣ) (t : Fin n → ℂˣ) :
    ((extTprod (stdRep ℂ m) (stdRep ℂ n)).symmetricPower p).character (diagGL s, diagGL t) =
      MvPolynomial.eval (fun q : Fin m × Fin n ↦ (s q.1 : ℂ) * (t q.2 : ℂ))
        (MvPolynomial.hsymm (Fin m × Fin n) ℂ p) := by
  let b := (Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))
  have hdiag : ∀ q : Fin m × Fin n,
      extTprod (stdRep ℂ m) (stdRep ℂ n) (diagGL s, diagGL t) (b q) =
        ((s q.1 : ℂ) * (t q.2 : ℂ)) • b q := fun ⟨i, j⟩ ↦ by
    simp only [b, Module.Basis.tensorProduct_apply, extTprod_apply_tmul,
      stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    rw [mul_comm]
  rw [Representation.character, Representation.symmetricPower_apply,
    b.trace_map_symmetricPower_of_apply _ _ p hdiag, TauCeti.eval_hsymm]

/-- **Appendix A.2, eq. (A.1) (Skew Cauchy decomposition)**: as
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-representations,
$$
  \Lambda^p(\mathbb{C}^m \otimes \mathbb{C}^n) \cong
    \bigoplus_{|\pi| = p} S_\pi \mathbb{C}^m \otimes S_{\pi'} \mathbb{C}^n.
$$ -/
theorem appendix_A2_skew_cauchy (m n p : ℕ) :
    Nonempty (((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p).Equiv
      (Representation.directSum fun π : p.Partition ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition π.conjugate)))) := by
  have hL : IsBiRationalRep ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p) :=
    (IsBiRationalRep.extTprod_isBiRational
      (isPolynomialRep_stdRep (n := m)).isRationalRep
      (isPolynomialRep_stdRep (n := n)).isRationalRep).exteriorPower p
  have hR : IsBiRationalRep (Representation.directSum fun π : p.Partition ↦
      extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition π.conjugate))) :=
    IsBiRationalRep.directSum
      (τ := fun π : p.Partition ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition π.conjugate)))
      fun π ↦ IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_weylRepOfShape m _).isRationalRep
        (isPolynomialRep_weylRepOfShape n _).isRationalRep
  refine IsBiRationalRep.nonempty_equiv_of_forall_trace_diagGL_eq hL hR fun s t ↦ ?_
  rw [IsBiRationalRep.trace_directSum]
  change ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p).character (diagGL s, diagGL t) =
    ∑ π : p.Partition,
      (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition π.conjugate))).character (diagGL s, diagGL t)
  rw [char_extPower_extTprod_diagonal]
  simp only [char_extTprod, char_weylRepOfShape_ofPartition_diagonal]
  simpa only [MvPolynomial.aeval_eq_eval] using
    (dual_cauchy_schurPoly (R := ℂ) (fun i : Fin m ↦ (s i : ℂ)) (fun j : Fin n ↦ (t j : ℂ)) p).symm

/-- **Appendix A.2, eq. (A.2) (Symmetric Cauchy decomposition)**: as
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-representations,
$$
  S^p(\mathbb{C}^m \otimes \mathbb{C}^n) \cong
    \bigoplus_{|\pi| = p} S_\pi \mathbb{C}^m \otimes S_\pi \mathbb{C}^n.
$$ -/
theorem appendix_A2_sym_cauchy (m n p : ℕ) :
    Nonempty (((extTprod (stdRep ℂ m) (stdRep ℂ n)).symmetricPower p).Equiv
      (Representation.directSum fun π : p.Partition ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition π)))) := by
  have hL : IsBiRationalRep ((extTprod (stdRep ℂ m) (stdRep ℂ n)).symmetricPower p) :=
    (IsBiRationalRep.extTprod_isBiRational
      (isPolynomialRep_stdRep (n := m)).isRationalRep
      (isPolynomialRep_stdRep (n := n)).isRationalRep).symmetricPower p
  have hR : IsBiRationalRep (Representation.directSum fun π : p.Partition ↦
      extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition π))) :=
    IsBiRationalRep.directSum
      (τ := fun π : p.Partition ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition π)))
      fun π ↦ IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_weylRepOfShape m _).isRationalRep
        (isPolynomialRep_weylRepOfShape n _).isRationalRep
  refine IsBiRationalRep.nonempty_equiv_of_forall_trace_diagGL_eq hL hR fun s t ↦ ?_
  rw [IsBiRationalRep.trace_directSum]
  change ((extTprod (stdRep ℂ m) (stdRep ℂ n)).symmetricPower p).character (diagGL s, diagGL t) =
    ∑ π : p.Partition,
      (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition π))).character (diagGL s, diagGL t)
  rw [char_symPower_extTprod_diagonal]
  simp only [char_extTprod, char_weylRepOfShape_ofPartition_diagonal]
  simpa only [MvPolynomial.aeval_eq_eval] using
    (TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℂ)
      (fun i : Fin m ↦ (s i : ℂ)) (fun j : Fin n ↦ (t j : ℂ)) p).symm

/-- The only two partitions of `2` are `(2)` and `(1, 1)`. -/
private theorem partition_two_univ :
    (Finset.univ : Finset (Nat.Partition 2)) =
      {Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨l, hl⟩ := Quotient.exists_rep π.parts
  have hparts : π.parts = (l : Multiset ℕ) := hl.symm
  have hsum : l.sum = 2 := by simpa [hparts] using π.parts_sum
  have hpos : ∀ a ∈ l, 0 < a := fun a ha ↦ π.parts_pos (by simp [hparts, ha])
  rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    left; ext; simp [hparts, hsum, Nat.Partition.indiscrete_parts]
  · have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    simp only [List.sum_cons] at hsum
    have hl'0 : l' = [] := by
      cases l' with
      | nil => rfl
      | cons c cs =>
        have hc : 0 < c := hpos c (by simp)
        simp only [List.sum_cons] at hsum
        omega
    subst hl'0
    simp only [List.sum_nil, add_zero] at hsum
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    right; ext
    rw [TauCeti.Nat.Partition.ones_parts, hparts, ha1, hb1]
    rfl

private theorem indiscrete_two_ne_ones_two :
    Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
  intro h
  have hc := congrArg (fun π : Nat.Partition 2 ↦ π.parts.card) h
  simp [Nat.Partition.indiscrete_parts, TauCeti.Nat.Partition.ones_parts] at hc

private theorem conjugate_indiscrete_two :
    (Nat.Partition.indiscrete 2).conjugate = TauCeti.Nat.Partition.ones 2 := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate]
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition,
    Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0), TauCeti.Nat.Partition.ones_parts]
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [Multiset.filter_singleton, Multiset.replicate_succ, Multiset.replicate_zero]

/-- **Appendix A.2 (`p = 2` symmetric decomposition)**:
$S^2(\mathbb{C}^m \otimes \mathbb{C}^n) \cong (S^2 \mathbb{C}^m \otimes S^2 \mathbb{C}^n) \oplus
(\Lambda^2 \mathbb{C}^m \otimes \Lambda^2 \mathbb{C}^n)$. -/
theorem appendix_A2_sym2_tprod (m n : ℕ) :
    Nonempty (((extTprod (stdRep ℂ m) (stdRep ℂ n)).symmetricPower 2).Equiv
      ((extTprod (symPowerRep ℂ m 2) (symPowerRep ℂ n 2)).prod
        (extTprod (extPowerRep ℂ m 2) (extPowerRep ℂ n 2)))) := by
  have hL : IsBiRationalRep ((extTprod (stdRep ℂ m) (stdRep ℂ n)).symmetricPower 2) :=
    (IsBiRationalRep.extTprod_isBiRational
      (isPolynomialRep_stdRep (n := m)).isRationalRep
      (isPolynomialRep_stdRep (n := n)).isRationalRep).symmetricPower 2
  have hR : IsBiRationalRep ((extTprod (symPowerRep ℂ m 2) (symPowerRep ℂ n 2)).prod
      (extTprod (extPowerRep ℂ m 2) (extPowerRep ℂ n 2))) :=
    IsBiRationalRep.prod
      (IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_symPowerRep (n := m) (d := 2)).isRationalRep
        (isPolynomialRep_symPowerRep (n := n) (d := 2)).isRationalRep)
      (IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_extPowerRep (n := m) (d := 2)).isRationalRep
        (isPolynomialRep_extPowerRep (n := n) (d := 2)).isRationalRep)
  refine IsBiRationalRep.nonempty_equiv_of_forall_character_diagGL_eq hL hR fun s t ↦ ?_
  rw [char_symPower_extTprod_diagonal, Representation.char_prod]
  simp only [char_extTprod, char_symPowerRep_diagonal, char_extPowerRep_diagonal]
  have hcauchy := TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℂ)
    (fun i : Fin m ↦ (s i : ℂ)) (fun j : Fin n ↦ (t j : ℂ)) 2
  simp only [MvPolynomial.aeval_eq_eval] at hcauchy
  rw [← hcauchy, partition_two_univ, Finset.sum_pair indiscrete_two_ne_ones_two]
  simp only [TauCeti.schurPoly_indiscrete, TauCeti.schurPoly_ones]

/-- **Appendix A.2 (`p = 2` exterior decomposition)**:
$\Lambda^2(\mathbb{C}^m \otimes \mathbb{C}^n) \cong
(S^2 \mathbb{C}^m \otimes \Lambda^2 \mathbb{C}^n)
\oplus (\Lambda^2 \mathbb{C}^m \otimes S^2 \mathbb{C}^n)$. -/
theorem appendix_A2_ext2_tprod (m n : ℕ) :
    Nonempty (((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower 2).Equiv
      ((extTprod (symPowerRep ℂ m 2) (extPowerRep ℂ n 2)).prod
        (extTprod (extPowerRep ℂ m 2) (symPowerRep ℂ n 2)))) := by
  have hL : IsBiRationalRep ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower 2) :=
    (IsBiRationalRep.extTprod_isBiRational
      (isPolynomialRep_stdRep (n := m)).isRationalRep
      (isPolynomialRep_stdRep (n := n)).isRationalRep).exteriorPower 2
  have hR : IsBiRationalRep ((extTprod (symPowerRep ℂ m 2) (extPowerRep ℂ n 2)).prod
      (extTprod (extPowerRep ℂ m 2) (symPowerRep ℂ n 2))) :=
    IsBiRationalRep.prod
      (IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_symPowerRep (n := m) (d := 2)).isRationalRep
        (isPolynomialRep_extPowerRep (n := n) (d := 2)).isRationalRep)
      (IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_extPowerRep (n := m) (d := 2)).isRationalRep
        (isPolynomialRep_symPowerRep (n := n) (d := 2)).isRationalRep)
  refine IsBiRationalRep.nonempty_equiv_of_forall_character_diagGL_eq hL hR fun s t ↦ ?_
  rw [char_extPower_extTprod_diagonal, Representation.char_prod]
  simp only [char_extTprod, char_symPowerRep_diagonal, char_extPowerRep_diagonal]
  have hcauchy := dual_cauchy_schurPoly (R := ℂ)
    (fun i : Fin m ↦ (s i : ℂ)) (fun j : Fin n ↦ (t j : ℂ)) 2
  simp only [MvPolynomial.aeval_eq_eval] at hcauchy
  have hconj2 : (TauCeti.Nat.Partition.ones 2).conjugate = Nat.Partition.indiscrete 2 := by
    rw [← conjugate_indiscrete_two, Nat.Partition.conjugate_conjugate]
  rw [← hcauchy, partition_two_univ, Finset.sum_pair indiscrete_two_ne_ones_two,
    conjugate_indiscrete_two, hconj2]
  simp only [TauCeti.schurPoly_indiscrete, TauCeti.schurPoly_ones]

/-- **Section 2.2, eq. (2.2)**: tensor product of two skew-Cauchy decompositions for the
`(t + 1)`-minors of $T_A^{\wedge p}$:
$$
  \Lambda^{t+1}(\mathbb{C}^{d_1} \otimes \mathbb{C}^b) \otimes
  \Lambda^{t+1}(\mathbb{C}^{d_2} \otimes \mathbb{C}^c) \cong
  \bigoplus_{|\mu|=t+1,\, |\nu|=t+1}
    (S_\mu \mathbb{C}^{d_1} \otimes S_{\mu'} \mathbb{C}^b) \otimes
    (S_\nu \mathbb{C}^{d_2} \otimes S_{\nu'} \mathbb{C}^c),
$$
specialized at $d_1 = \binom{a}{p}$ and $d_2 = \binom{a}{p+1}$. -/
theorem equation_2_2_decomposition (a b c p t : ℕ) :
    Nonempty (
      (extTprod
        ((extTprod (stdRep ℂ (a.choose p)) (stdRep ℂ b)).exteriorPower (t + 1))
        ((extTprod (stdRep ℂ (a.choose (p + 1))) (stdRep ℂ c)).exteriorPower (t + 1))).Equiv
      (extTprod
        (Representation.directSum fun μ : (t + 1).Partition ↦
          extTprod (weylRepOfShape ℂ (a.choose p) (YoungDiagram.ofPartition μ))
            (weylRepOfShape ℂ b (YoungDiagram.ofPartition μ.conjugate)))
        (Representation.directSum fun ν : (t + 1).Partition ↦
          extTprod (weylRepOfShape ℂ (a.choose (p + 1)) (YoungDiagram.ofPartition ν))
            (weylRepOfShape ℂ c (YoungDiagram.ofPartition ν.conjugate))))) := by
  obtain ⟨e₁⟩ := appendix_A2_skew_cauchy (a.choose p) b (t + 1)
  obtain ⟨e₂⟩ := appendix_A2_skew_cauchy (a.choose (p + 1)) c (t + 1)
  exact ⟨Representation.Equiv.mk (TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv)
    fun ⟨g₁, g₂⟩ ↦ by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
        extTprod_apply_tmul]
      have h1 := LinearMap.congr_fun (e₁.isIntertwining' g₁) x
      have h2 := LinearMap.congr_fun (e₂.isIntertwining' g₂) y
      simp only [LinearMap.comp_apply] at h1 h2
      exact congrArg₂ (TensorProduct.tmul ℂ) h1 h2⟩

/-! ### Appendix A.3: The Pieri rules for `GL(V)`-representations -/

/-- The degree-1 complete homogeneous symmetric polynomial evaluates to the sum of the variables:
`h₁(f) = ∑ i, f i`. -/
theorem eval_hsymm_one {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] (f : σ → R) :
    MvPolynomial.eval f (MvPolynomial.hsymm σ R 1) = ∑ i : σ, f i := by
  rw [TauCeti.eval_hsymm]
  refine Fintype.sum_equiv
    { toFun := fun s : Sym σ 1 ↦ (Multiset.card_eq_one.mp s.2).choose
      invFun := fun i : σ ↦ ⟨{i}, Multiset.card_singleton i⟩
      left_inv := fun s ↦ Subtype.ext (Multiset.card_eq_one.mp s.2).choose_spec.symm
      right_inv := fun i ↦
        Multiset.singleton_inj.mp
          (Multiset.card_eq_one.mp (Multiset.card_singleton i)).choose_spec.symm }
    _ _ fun s ↦ ?_
  have hs : (s : Multiset σ) = {(Multiset.card_eq_one.mp s.2).choose} :=
    (Multiset.card_eq_one.mp s.2).choose_spec
  rw [hs, Multiset.map_singleton, Multiset.prod_singleton]
  rfl

/-- **Appendix A.3 (Pieri rule for `S_π V ⊗ S^d V`)**:
$S_\pi \mathbb{C}^n \otimes S^d \mathbb{C}^n \cong
\bigoplus_{\mu / \pi\text{ horiz. }d\text{-strip}} S_\mu \mathbb{C}^n$. -/
theorem appendix_A3_pieri_sym (n d : ℕ) (π : YoungDiagram) :
    Nonempty (((weylRepOfShape ℂ n π).tprod (symPowerRep ℂ n d)).Equiv
      (Representation.directSum
        fun μ : {μ : (π.card + d).Partition // (YoungDiagram.ofPartition μ).InterlacedBy π} ↦
          weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1))) := by
  classical
  have hL : IsRationalRep ((weylRepOfShape ℂ n π).tprod (symPowerRep ℂ n d)) :=
    (isPolynomialRep_weylRepOfShape n π).isRationalRep.tprod
      (isPolynomialRep_symPowerRep (n := n) (d := d)).isRationalRep
  have hR : IsRationalRep (Representation.directSum
      fun μ : {μ : (π.card + d).Partition // (YoungDiagram.ofPartition μ).InterlacedBy π} ↦
        weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1)) :=
    IsRationalRep.directSum fun μ ↦ (isPolynomialRep_weylRepOfShape n _).isRationalRep
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq hL hR fun t ↦ ?_
  rw [Representation.char_tensor, Pi.mul_apply,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, char_symPowerRep_diagonal,
    Representation.char_directSum, mul_comm, ← map_mul, TauCeti.hsymm_mul_diagramSchurPoly,
    map_sum]
  simp only [char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  exact Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    fun μ ↦ MvPolynomial.eval (fun i ↦ (t i : ℂ))
      (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition μ))

/-- **Appendix A.3 (Pieri rule for `S_π V ⊗ V`)**:
$S_\pi \mathbb{C}^n \otimes \mathbb{C}^n \cong
\bigoplus_{\mu = \pi + \square} S_\mu \mathbb{C}^n$. -/
theorem appendix_A3_pieri_std (n : ℕ) (π : YoungDiagram) :
    Nonempty (((weylRepOfShape ℂ n π).tprod (stdRep ℂ n)).Equiv
      (Representation.directSum
        fun μ : {μ : (π.card + 1).Partition // (YoungDiagram.ofPartition μ).InterlacedBy π} ↦
          weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1))) := by
  classical
  have hL : IsRationalRep ((weylRepOfShape ℂ n π).tprod (stdRep ℂ n)) :=
    (isPolynomialRep_weylRepOfShape n π).isRationalRep.tprod
      (isPolynomialRep_stdRep (n := n)).isRationalRep
  have hR : IsRationalRep (Representation.directSum
      fun μ : {μ : (π.card + 1).Partition // (YoungDiagram.ofPartition μ).InterlacedBy π} ↦
        weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1)) :=
    IsRationalRep.directSum fun μ ↦ (isPolynomialRep_weylRepOfShape n _).isRationalRep
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq hL hR fun t ↦ ?_
  rw [Representation.char_tensor, Pi.mul_apply,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, char_stdRep,
    Representation.char_directSum]
  have htr : Matrix.trace ((diagGL t : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      MvPolynomial.eval (fun i ↦ (t i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ 1) := by
    rw [eval_hsymm_one]
    simp only [Matrix.trace, Matrix.diag_apply, diagGL_coe, Matrix.diagonal_apply_eq]
  rw [htr, mul_comm, ← map_mul, TauCeti.hsymm_mul_diagramSchurPoly, map_sum]
  simp only [char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  exact Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    fun μ ↦ MvPolynomial.eval (fun i ↦ (t i : ℂ))
      (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition μ))

/-- **Appendix A.3 (Pieri rule for `S_π V ⊗ Λ^d V`)**:
$S_\pi \mathbb{C}^n \otimes \Lambda^d \mathbb{C}^n \cong
\bigoplus_{\mu / \pi\text{ vert. }d\text{-strip}} S_\mu \mathbb{C}^n$. -/
theorem appendix_A3_pieri_ext (n d : ℕ) (π : YoungDiagram) :
    Nonempty (((weylRepOfShape ℂ n π).tprod (extPowerRep ℂ n d)).Equiv
      (Representation.directSum
        fun μ : {μ : (π.card + d).Partition // (YoungDiagram.ofPartition μ).IsVerticalStrip π} ↦
          weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1))) := by
  classical
  have hL : IsRationalRep ((weylRepOfShape ℂ n π).tprod (extPowerRep ℂ n d)) :=
    (isPolynomialRep_weylRepOfShape n π).isRationalRep.tprod
      (isPolynomialRep_extPowerRep (n := n) (d := d)).isRationalRep
  have hR : IsRationalRep (Representation.directSum
      fun μ : {μ : (π.card + d).Partition // (YoungDiagram.ofPartition μ).IsVerticalStrip π} ↦
        weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1)) :=
    IsRationalRep.directSum fun μ ↦ (isPolynomialRep_weylRepOfShape n _).isRationalRep
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq hL hR fun t ↦ ?_
  rw [Representation.char_tensor, Pi.mul_apply,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, char_extPowerRep_diagonal,
    Representation.char_directSum, mul_comm, ← map_mul, TauCeti.esymm_mul_diagramSchurPoly,
    map_sum]
  simp only [char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  exact Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    fun μ ↦ MvPolynomial.eval (fun i ↦ (t i : ℂ))
      (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition μ))

end AppendixA

end Papers.toc_v011a011
