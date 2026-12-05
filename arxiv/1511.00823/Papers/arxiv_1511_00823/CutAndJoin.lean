module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Zheng, "Genus Expanded Cut-and-Join
   operators and generalized Hurwtiz numbers", arXiv:1511.00823 (v5),
   https://arxiv.org/abs/1511.00823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1511_00823.GeneralizedHurwitz
public import Papers.arxiv_1511_00823.TimePolynomial

import PaperLib.RepresentationTheory.SymmetricGroup.ThreeIrreducibles

/-!
# Genus-Expanded Cut-and-Join Operators, Schur Eigenfunctions, and Center Isomorphism

This module formalizes genus-expanded cut-and-join differential operators, their genus-expanded
Schur eigenfunctions, and their algebra isomorphism with the center of the symmetric group algebra
under standard Lean axioms, corresponding to Theorem A and Section 3 of Quan Zheng's paper
(`arXiv:1511.00823v5`).

Given $d \ge 0$ and $\Delta \vdash d$, the genus-expanded cut-and-join operator $W(\Delta, z)$ acts
on time-variable polynomials $R[p_1, p_2, \dots]$ over any commutative
$\mathbb{C}[z, z^{-1}]$-algebra $R$ by weighting each surgery transition
$p_\Gamma \frac{\partial}{\partial p_{\Gamma'}}$ with $\mu_0^{h_+, d}(\Gamma', \Delta, \Gamma)$ and
the lost-genus power $z^{d + \ell(\Gamma') - \ell(\Delta) - \ell(\Gamma)}$. Rescaling by
$z^{-d + \ell(\Delta)}$ yields $\hat{W}(\Delta, z)$, whose restrictions to `WeightedTimePoly R d`
generate a commutative $\mathbb{C}$-subalgebra $\mathcal{W}_d \simeq Z(\mathbb{C}[S_d])$.

## Main declarations

* `Papers.arxiv_1511_00823.cutAndJoinOp`, `Papers.arxiv_1511_00823.normalizedCutAndJoinOp`,
  `Papers.arxiv_1511_00823.hurwitzGenus_zero_three_formula`,
  `Papers.arxiv_1511_00823.two_mul_hurwitzGenus_zero_three_add_two_mul_card`:
  operators $W(\Delta, z)$ and $\hat{W}(\Delta, z)$, three-point Riemann--Hurwitz genus relation,
  and lost-genus identity.
* `Papers.arxiv_1511_00823.genusExpandedSchur`,
  `Papers.arxiv_1511_00823.genusExpandedSchur_mem_weightedTimePoly`,
  `Papers.arxiv_1511_00823.genusExpandedSchur_ne_zero`,
  `Papers.arxiv_1511_00823.psumAlgHom_genusExpandedSchur_eval_one`:
  genus-expanded Schur polynomials $S_\lambda\{p, z\}$ and $z = 1$ Schur specialization.
* `Papers.arxiv_1511_00823.cutAndJoinOp_timeMonomial`,
  `Papers.arxiv_1511_00823.cutAndJoinDegOp`,
  `Papers.arxiv_1511_00823.normalizedCutAndJoinDegOp`,
  `Papers.arxiv_1511_00823.cutAndJoinOp_genusExpandedSchur`,
  `Papers.arxiv_1511_00823.normalizedCutAndJoinOp_genusExpandedSchur`:
  monomial action, `WeightedTimePoly R d` restriction, and Schur eigenfunction equations.
* `Papers.arxiv_1511_00823.cutAndJoinOp_two_indiscrete`,
  `Papers.arxiv_1511_00823.cutAndJoinOp_three_singletonSecondRow`:
  explicit formulas for $W((2), z)$ ($d = 2$) and $W((2, 1), z)$ ($d = 3$) on $R[p_1, p_2, \dots]$.
* `Papers.arxiv_1511_00823.centerStructureConst`,
  `Papers.arxiv_1511_00823.centerStructureConst_eq_structureConstant`,
  `Papers.arxiv_1511_00823.cutAndJoinOp_comp_apply_of_mem_weightedTimePoly`,
  `Papers.arxiv_1511_00823.cutAndJoinDegOp_mul`,
  `Papers.arxiv_1511_00823.cutAndJoinOp_mul_discrepancy_d2`,
  `Papers.arxiv_1511_00823.normalizedCutAndJoinOp_mul_discrepancy_d2`:
  structure constants $C_{\Delta_1 \Delta_2}^{\Delta_3}$, degree-$d$ product formula, and degree-$4$
  unrestricted witnesses.
* `Papers.arxiv_1511_00823.cutAndJoinSubalgebra`,
  `Papers.arxiv_1511_00823.cutAndJoinCenterAlgEquiv`,
  `Papers.arxiv_1511_00823.cutAndJoinScalarSubalgebra`,
  `Papers.arxiv_1511_00823.cutAndJoinScalarCenterAlgEquiv`:
  $\mathbb{C}$-algebra isomorphisms $\mathcal{W}_d \simeq Z(\mathbb{C}[S_d])$ over
  $\mathbb{C}[z, z^{-1}]$ and at any $z \in \mathbb{C}^\times$.

## Source correspondence

Source file: `main.tex` (`arXiv:1511.00823v5`, Theorem A lines 126--138 and Section 3 lines
286--411):

* Eq. (1), Eq. (15), and Eq. (16) (lines 114--119, 289--298): `cutAndJoinOp`,
  `hurwitzGenus_zero_three_formula`, `two_mul_hurwitzGenus_zero_three_add_two_mul_card`.
* Eq. (17) (lines 317--319): `genusExpandedSchur`, `psumAlgHom_genusExpandedSchur_eval_one`.
* Lemma 3.3, Eq. (19) and Eq. (20) (lines 328--336): `cutAndJoinOp_timeMonomial`,
  `cutAndJoinOp_genusExpandedSchur`.
* Example 3.4 (lines 340--354): `cutAndJoinOp_two_indiscrete`,
  `cutAndJoinOp_three_singletonSecondRow`.
* Theorem A (Eq. (2)--Eq. (3)) and Theorem 3.5 (Eq. (21)--Eq. (23)) (lines 126--138, 357--386):
  `centerStructureConst`, `centerStructureConst_eq_structureConstant`,
  `cutAndJoinOp_comp_apply_of_mem_weightedTimePoly`, `cutAndJoinDegOp_mul`.
* Corollary 3.6, Eq. (24)--Eq. (27) (lines 388--411): `normalizedCutAndJoinOp`,
  `normalizedCutAndJoinDegOp_mul`, `normalizedCutAndJoinOp_genusExpandedSchur`,
  `cutAndJoinSubalgebra`, `cutAndJoinCenterAlgEquiv`, `cutAndJoinScalarCenterAlgEquiv`.

## Formalization notes

* **Weighted-degree-$d$ domain in Theorem A, Theorem 3.5, and Corollary 3.6 (`arXiv:1511.00823v5`,
  `main.tex:126--138, 357--411`)**: The statements write the product formula
  $W(\Delta_1, z) W(\Delta_2, z) = \sum_{\Delta_3 \vdash d}
  z^{d - \ell(\Delta_1) - \ell(\Delta_2) + \ell(\Delta_3)} C_{\Delta_1 \Delta_2}^{\Delta_3}
  W(\Delta_3, z)$ "as operators on the functions of the time-variables $p = (p_1, p_2, \dots)$",
  while the proof (lines 370--386) checks equality on the weighted-degree-$d$ basis $p_{\Gamma'}$
  ($\Gamma' \vdash d$), matching Remark 3.2 (lines 307--310, "keep the degree $d$ invariant"). On
  `WeightedTimePoly R d`, the product identity and center isomorphism hold unconditionally
  (`cutAndJoinDegOp_mul`, `cutAndJoinCenterAlgEquiv`). On higher-degree polynomials, Leibniz
  cross-terms appear: for $d = 2$, $\Delta_1 = \Delta_2 = (2)$, and $f = p_2^2$ (weighted degree
  $4$), $W((2), z)(W((2), z)(p_2^2)) = 2 z^2 p_2^2 + 2 p_1^4 \ne 2 z^2 p_2^2$
  (`cutAndJoinOp_mul_discrepancy_d2`, `normalizedCutAndJoinOp_mul_discrepancy_d2`).
-/

public section

open scoped BigOperators DirectSum MonoidAlgebra

namespace Papers.arxiv_1511_00823

private theorem algebraMap_rat_eq_algebraMap_complex (R : Type*) [CommRing R] [Algebra ℚ R]
    [Algebra ℂ R] (q : ℚ) : algebraMap ℚ R q = algebraMap ℂ R (q : ℂ) :=
  DFunLike.congr_fun
    ((inferInstance : Subsingleton (ℚ →+* R)).elim (algebraMap ℚ R)
      ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))) q

/-! ### Section 1: Genus-expanded cut-and-join operators and lost-genus identity -/

section CutAndJoinDef

variable (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [Algebra (LaurentPolynomial ℂ) R]

/-- The genus-expanded cut-and-join differential operator
$W(\Delta, z) = \sum_{\Gamma, \Gamma' \vdash d} \frac{d!}{|C_{\Gamma'}|}
z^{d + \ell(\Gamma') - \ell(\Delta) - \ell(\Gamma)} \mu_0^{h_+, d}(\Gamma', \Delta, \Gamma)
p_\Gamma \frac{\partial}{\partial p_{\Gamma'}}$
associated to $\Delta \vdash d$ over a commutative $\mathbb{C}[z, z^{-1}]$-algebra $R$. -/
noncomputable def cutAndJoinOp {d : ℕ} (Δ : d.Partition) : Module.End R (MvPolynomial ℕ+ R) :=
  ∑ Γ : d.Partition, ∑ Γ' : d.Partition,
    (algebraMap ℂ R (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
        hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ]) *
      zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ))) •
      (Algebra.lsmul R R (MvPolynomial ℕ+ R) (timeMonomial R Γ) * timePDeriv R Γ')

/-- Definitional expansion of `cutAndJoinOp`. -/
theorem cutAndJoinOp_def {d : ℕ} (Δ : d.Partition) :
    cutAndJoinOp R Δ =
      ∑ Γ : d.Partition, ∑ Γ' : d.Partition,
        (algebraMap ℂ R (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
            hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ]) *
          zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ))) •
          (Algebra.lsmul R R (MvPolynomial ℕ+ R) (timeMonomial R Γ) * timePDeriv R Γ') := by rfl

/-- Pointwise action of `cutAndJoinOp R Δ` on an arbitrary polynomial $f \in R[p_1, p_2, \dots]$. -/
theorem cutAndJoinOp_apply {d : ℕ} (Δ : d.Partition) (f : MvPolynomial ℕ+ R) :
    cutAndJoinOp R Δ f =
      ∑ Γ : d.Partition, ∑ Γ' : d.Partition,
        (algebraMap ℂ R (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
            hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ]) *
          zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ))) •
          (timeMonomial R Γ * timePDeriv R Γ' f) := by
  rw [cutAndJoinOp_def, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun Γ _ ↦ by
    rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Three-point genus-$0$ Riemann--Hurwitz relation for the surgery source genus
$h_+ = \mathrm{hurwitzGenus}(0, d, (\Gamma', \Delta, \Gamma))$:
$2d - (2 - 2h_+) = (d - \ell(\Gamma')) + (d - \ell(\Delta)) + (d - \ell(\Gamma))$. -/
theorem hurwitzGenus_zero_three_formula {d : ℕ} (Γ' Δ Γ : d.Partition) :
    2 * (d : ℚ) - (2 - 2 * hurwitzGenus 0 d ![Γ', Δ, Γ]) =
      ((d : ℚ) - (Γ'.parts.card : ℚ)) + ((d : ℚ) - (Δ.parts.card : ℚ)) +
        ((d : ℚ) - (Γ.parts.card : ℚ)) := by
  have hf := (hurwitzFormula_iff_eq_hurwitzGenus 0 _ d ![Γ', Δ, Γ]).mpr rfl
  rw [hurwitzFormula_def, Fin.sum_univ_three] at hf; simpa [add_assoc] using hf

/-- Integer Euler-defect form of the lost-genus identity for genus-$0$ three-point surgery:
$(2h_+ - 2) + 2\ell(\Gamma') = d + \ell(\Gamma') - \ell(\Delta) - \ell(\Gamma)$. -/
theorem hurwitzEulerDefect_zero_three_add_two_mul_card {d : ℕ} (Γ' Δ Γ : d.Partition) :
    hurwitzEulerDefect 0 d ![Γ', Δ, Γ] + 2 * (Γ'.parts.card : ℤ) =
      (d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ) := by
  rw [hurwitzEulerDefect_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Rational source-genus form of the lost-genus identity:
$(2h_+ - 2) + 2\ell(\Gamma') = d + \ell(\Gamma') - \ell(\Delta) - \ell(\Gamma)$. -/
theorem two_mul_hurwitzGenus_zero_three_add_two_mul_card {d : ℕ} (Γ' Δ Γ : d.Partition) :
    (2 * hurwitzGenus 0 d ![Γ', Δ, Γ] - 2) + 2 * (Γ'.parts.card : ℚ) =
      (d : ℚ) + (Γ'.parts.card : ℚ) - (Δ.parts.card : ℚ) - (Γ.parts.card : ℚ) := by
  rw [two_mul_hurwitzGenus_sub_two]
  exact_mod_cast hurwitzEulerDefect_zero_three_add_two_mul_card Γ' Δ Γ

/-- The normalized genus-expanded cut-and-join operator
$\hat{W}(\Delta, z) = z^{-d + \ell(\Delta)} W(\Delta, z)$. -/
noncomputable def normalizedCutAndJoinOp {d : ℕ} (Δ : d.Partition) :
    Module.End R (MvPolynomial ℕ+ R) :=
  zPow R (-(d : ℤ) + (Δ.parts.card : ℤ)) • cutAndJoinOp R Δ

/-- Definitional expansion of `normalizedCutAndJoinOp`. -/
theorem normalizedCutAndJoinOp_def {d : ℕ} (Δ : d.Partition) :
    normalizedCutAndJoinOp R Δ = zPow R (-(d : ℤ) + (Δ.parts.card : ℤ)) • cutAndJoinOp R Δ := by rfl

/-- Rescaling `normalizedCutAndJoinOp R Δ` by $z^{d - \ell(\Delta)}$ recovers `cutAndJoinOp R Δ`. -/
theorem cutAndJoinOp_eq_zPow_smul_normalizedCutAndJoinOp {d : ℕ} (Δ : d.Partition) :
    cutAndJoinOp R Δ = zPow R ((d : ℤ) - (Δ.parts.card : ℤ)) • normalizedCutAndJoinOp R Δ := by
  rw [normalizedCutAndJoinOp_def, smul_smul, ← zPow_add,
    show ((d : ℤ) - (Δ.parts.card : ℤ)) + (-(d : ℤ) + (Δ.parts.card : ℤ)) = 0 by ring,
    zPow_zero, one_smul]

end CutAndJoinDef

/-! ### Section 2: Genus-expanded Schur functions -/

section GenusExpandedSchur

variable (R : Type*) [CommSemiring R] [Algebra ℂ R] [Algebra (LaurentPolynomial ℂ) R]

/-- The genus-expanded Schur polynomial
$S_\lambda\{p, z\} = \sum_{\Gamma' \vdash d} z^{-d - \ell(\Gamma')} \frac{\dim \lambda}{d!}
\phi_\lambda(\Gamma') p_{\Gamma'} \in R[p_1, p_2, \dots]$ associated to $\lambda \vdash d$. -/
noncomputable def genusExpandedSchur {d : ℕ} (lam : d.Partition) : MvPolynomial ℕ+ R :=
  ∑ Γ' : d.Partition,
    (zPow R (-(d : ℤ) - (Γ'.parts.card : ℤ)) *
      algebraMap ℂ R (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ')) •
      timeMonomial R Γ'

/-- Definitional expansion of `genusExpandedSchur`. -/
theorem genusExpandedSchur_def {d : ℕ} (lam : d.Partition) :
    genusExpandedSchur R lam =
      ∑ Γ' : d.Partition,
        (zPow R (-(d : ℤ) - (Γ'.parts.card : ℤ)) *
          algebraMap ℂ R (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ')) •
          timeMonomial R Γ' := by rfl

/-- Every genus-expanded Schur polynomial $S_\lambda\{p, z\}$ ($\lambda \vdash d$) belongs to
`WeightedTimePoly R d`. -/
theorem genusExpandedSchur_mem_weightedTimePoly {d : ℕ} (lam : d.Partition) :
    genusExpandedSchur R lam ∈ WeightedTimePoly R d :=
  Submodule.sum_mem _ fun Γ' _ ↦
    Submodule.smul_mem _ _ (timeMonomial_mem_weightedTimePoly R Γ')

private theorem partitionToFinsupp_inj {d : ℕ} {Δ₁ Δ₂ : d.Partition}
    (h : TauCeti.SymmetricFunction.partitionToFinsupp Δ₁ =
      TauCeti.SymmetricFunction.partitionToFinsupp Δ₂) : Δ₁ = Δ₂ :=
  Nat.Partition.ext <| Multiset.ext.mpr fun r ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact DFunLike.congr_fun h ⟨r, hr⟩

/-- Coefficient of the partition monomial `partitionToFinsupp Γ` in `genusExpandedSchur R lam`. -/
@[simp, grind =]
theorem coeff_partitionToFinsupp_genusExpandedSchur {d : ℕ} (lam Γ : d.Partition) :
    (genusExpandedSchur R lam).coeff (TauCeti.SymmetricFunction.partitionToFinsupp Γ) =
      algebraMap ℂ R (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ) *
        zPow R (-(d : ℤ) - (Γ.parts.card : ℤ)) := by
  classical
  rw [genusExpandedSchur_def, MvPolynomial.coeff_sum, Finset.sum_eq_single Γ]
  · rw [MvPolynomial.coeff_smul, timeMonomial_def, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one, mul_comm]
  · exact fun Γ' _ hne ↦ by
      rw [MvPolynomial.coeff_smul, timeMonomial_def, MvPolynomial.coeff_monomial,
        ite_eq_right (fun h ↦ hne (partitionToFinsupp_inj h)), smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ Γ) h

/-- Coefficient of $p_1^d$ (`partitionToFinsupp (ones d)`) in `genusExpandedSchur R lam`:
$\frac{\dim \lambda}{d!} z^{-2d}$. -/
@[grind =]
theorem coeff_ones_genusExpandedSchur {d : ℕ} (lam : d.Partition) :
    (genusExpandedSchur R lam).coeff
        (TauCeti.SymmetricFunction.partitionToFinsupp (TauCeti.Nat.Partition.ones d)) =
      algebraMap ℂ R ((irrepDim lam : ℂ) / (d.factorial : ℂ)) * zPow R (-2 * (d : ℤ)) := by
  rw [coeff_partitionToFinsupp_genusExpandedSchur, normalizedChar_ones, mul_one,
    TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  congr 2; ring

/-- Over any $\mathbb{C}[z, z^{-1}]$-algebra $S$ into which $\mathbb{C}$ injects, scaling
`genusExpandedSchur S lam` by $c \in \mathbb{C}$ vanishes if and only if $c = 0$. -/
theorem smul_genusExpandedSchur_eq_zero_iff_of_injective {S : Type*} [CommRing S] [Algebra ℂ S]
    [Algebra (LaurentPolynomial ℂ) S] (hinj : Function.Injective (algebraMap ℂ S))
    {d : ℕ} (lam : d.Partition) (c : ℂ) : c • genusExpandedSchur S lam = 0 ↔ c = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hc ↦ by rw [hc, zero_smul]⟩
  have hcoeff : (c • genusExpandedSchur S lam).coeff
      (TauCeti.SymmetricFunction.partitionToFinsupp (TauCeti.Nat.Partition.ones d)) = 0 := by
    rw [h0]; rfl
  rw [MvPolynomial.coeff_smul, coeff_ones_genusExpandedSchur, Algebra.smul_def, ← mul_assoc,
    ← map_mul] at hcoeff
  have hmul := congrArg (· * zPow S (2 * (d : ℤ))) hcoeff
  rw [zero_mul, mul_assoc, ← zPow_add, show (-2 * (d : ℤ)) + (2 * (d : ℤ)) = 0 by ring,
    zPow_zero, mul_one, ← map_zero (algebraMap ℂ S)] at hmul
  exact (mul_eq_zero.mp (hinj hmul)).resolve_right (div_ne_zero
    (Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)) (Nat.cast_ne_zero.mpr d.factorial_ne_zero))

/-- Over `LaurentPolynomial ℂ`, scaling `genusExpandedSchur` by $c \in \mathbb{C}$ gives $0$ if
and only if $c = 0$. -/
@[grind =]
theorem smul_genusExpandedSchur_eq_zero_iff {d : ℕ} (lam : d.Partition) (c : ℂ) :
    c • genusExpandedSchur (LaurentPolynomial ℂ) lam = 0 ↔ c = 0 :=
  smul_genusExpandedSchur_eq_zero_iff_of_injective
    (fun _ _ hxy ↦ by
      simpa [← LaurentPolynomial.C_eq_algebraMap] using
        congrArg (laurentEvalAlgHom one_ne_zero) hxy) lam c

/-- Every genus-expanded Schur function $S_\lambda\{p, z\}$ over $\mathbb{C}[z, z^{-1}]$ is
nonzero. -/
theorem genusExpandedSchur_ne_zero {d : ℕ} (lam : d.Partition) :
    genusExpandedSchur (LaurentPolynomial ℂ) lam ≠ 0 := fun h ↦
  one_ne_zero ((smul_genusExpandedSchur_eq_zero_iff lam 1).mp (by rw [one_smul, h]))

/-- Evaluating $S_\lambda\{p, z\}$ at a nonzero complex scalar $z \ne 0$ specializes every Laurent
power $T^m$ to $z^m$. -/
theorem map_laurentEvalAlgHom_genusExpandedSchur {z : ℂ} (hz : z ≠ 0) {d : ℕ} (lam : d.Partition) :
    MvPolynomial.map (laurentEvalAlgHom hz).toRingHom
        (genusExpandedSchur (LaurentPolynomial ℂ) lam) =
      ∑ Γ' : d.Partition, (z ^ (-(d : ℤ) - (Γ'.parts.card : ℤ)) *
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ')) •
          timeMonomial ℂ Γ' := by
  rw [genusExpandedSchur_def, map_sum]; refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
    map_timeMonomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, zPow_laurent,
    laurentEvalAlgHom_T, AlgHom.commutes, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]; rfl

/-- Specializing $S_\lambda\{p, z\}$ at $z = 1$ and mapping time variables $p_k$ to power-sum
symmetric functions recovers the degree-$d$ stable Schur function `TauCeti.stableSchur ℂ lam`. -/
theorem psumAlgHom_genusExpandedSchur_eval_one {d : ℕ} (lam : d.Partition) :
    TauCeti.SymmetricFunction.psumAlgHom ℂ
        (MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
          (genusExpandedSchur (LaurentPolynomial ℂ) lam)) =
      DirectSum.of _ d (TauCeti.stableSchur ℂ lam) := by
  rw [map_laurentEvalAlgHom_genusExpandedSchur one_ne_zero lam, map_sum]
  simp_rw [one_zpow, one_mul, map_smul, psumAlgHom_timeMonomial]
  exact sum_normalizedChar_of_stablePsumPart_eq_of_stableSchur lam

end GenusExpandedSchur

/-! ### Section 3: Action on time monomials, degree-`d` restriction, and Schur eigenfunctions -/

section MonomialAndEigenfunctions

variable (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [Algebra (LaurentPolynomial ℂ) R]

/-- Action of `cutAndJoinOp R Δ` on any degree-$d$ time monomial $p_{\Gamma'}$ ($\Gamma' \vdash d$):
$W(\Delta, z) p_{\Gamma'} = \sum_{\Gamma \vdash d} \frac{d!}{|C_{\Gamma'}|}
z^{d + \ell(\Gamma') - \ell(\Delta) - \ell(\Gamma)} \mu_0^{h_+, d}(\Gamma', \Delta, \Gamma)
p_\Gamma$. -/
theorem cutAndJoinOp_timeMonomial {d : ℕ} (Δ Γ' : d.Partition) :
    cutAndJoinOp R Δ (timeMonomial R Γ') =
      ∑ Γ : d.Partition,
        (algebraMap ℂ R (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
            hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ]) *
          zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ))) •
          timeMonomial R Γ := by
  classical
  rw [cutAndJoinOp_apply]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.sum_eq_single Γ']
  · rw [timePDeriv_timeMonomial, ite_eq_left rfl, mul_one]
  · exact fun Γ'' _ hne ↦ by rw [timePDeriv_timeMonomial, ite_eq_right hne, mul_zero, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ Γ') h

/-- Action of `normalizedCutAndJoinOp R Δ` on a degree-$d$ time monomial $p_{\Gamma'}$. -/
theorem normalizedCutAndJoinOp_timeMonomial {d : ℕ} (Δ Γ' : d.Partition) :
    normalizedCutAndJoinOp R Δ (timeMonomial R Γ') =
      ∑ Γ : d.Partition,
        (algebraMap ℂ R (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
            hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ]) *
          zPow R ((Γ'.parts.card : ℤ) - (Γ.parts.card : ℤ))) •
          timeMonomial R Γ := by
  rw [normalizedCutAndJoinOp_def, LinearMap.smul_apply, cutAndJoinOp_timeMonomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [smul_smul]; congr 1
  calc zPow R (-(d : ℤ) + (Δ.parts.card : ℤ)) *
        (algebraMap ℂ R _ *
          zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ)))
      = algebraMap ℂ R _ *
          (zPow R (-(d : ℤ) + (Δ.parts.card : ℤ)) *
            zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) -
              (Γ.parts.card : ℤ))) := by ring
    _ = algebraMap ℂ R _ * zPow R ((Γ'.parts.card : ℤ) - (Γ.parts.card : ℤ)) := by
        rw [← zPow_add]; congr 2; ring

private theorem eq_sum_timeMonomialBasis_of_mem_weightedTimePoly {S : Type*} [CommSemiring S]
    {d : ℕ} {f : MvPolynomial ℕ+ S} (hf : f ∈ WeightedTimePoly S d) :
    f = ∑ Γ' : d.Partition, ((timeMonomialBasis S d).repr ⟨f, hf⟩ Γ') • timeMonomial S Γ' := by
  have hrepr := congrArg Subtype.val ((timeMonomialBasis S d).sum_repr ⟨f, hf⟩)
  change (∑ Γ' : d.Partition,
      (((timeMonomialBasis S d).repr ⟨f, hf⟩ Γ') • timeMonomialBasis S d Γ' :
        WeightedTimePoly S d)).1 = f at hrepr
  refine hrepr.symm.trans ?_
  rw [Submodule.coe_sum]
  exact Finset.sum_congr rfl fun Γ' _ ↦ by rw [Submodule.coe_smul, coe_timeMonomialBasis_apply]

/-- Every genus-expanded cut-and-join operator `cutAndJoinOp R Δ` ($\Delta \vdash d$) preserves the
weighted-degree-$d$ submodule `WeightedTimePoly R d`. -/
theorem cutAndJoinOp_mem_weightedTimePoly {d : ℕ} (Δ : d.Partition) {f : MvPolynomial ℕ+ R}
    (hf : f ∈ WeightedTimePoly R d) : cutAndJoinOp R Δ f ∈ WeightedTimePoly R d := by
  rw [eq_sum_timeMonomialBasis_of_mem_weightedTimePoly hf, map_sum]
  refine Submodule.sum_mem _ fun Γ' _ ↦ ?_
  rw [map_smul, cutAndJoinOp_timeMonomial]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Γ _ ↦
    Submodule.smul_mem _ _ (timeMonomial_mem_weightedTimePoly R Γ))

/-- Every normalized cut-and-join operator `normalizedCutAndJoinOp R Δ` ($\Delta \vdash d$)
preserves `WeightedTimePoly R d`. -/
theorem normalizedCutAndJoinOp_mem_weightedTimePoly {d : ℕ} (Δ : d.Partition)
    {f : MvPolynomial ℕ+ R} (hf : f ∈ WeightedTimePoly R d) :
    normalizedCutAndJoinOp R Δ f ∈ WeightedTimePoly R d :=
  Submodule.smul_mem _ _ (cutAndJoinOp_mem_weightedTimePoly R Δ hf)

/-- The restriction of `cutAndJoinOp R Δ` ($\Delta \vdash d$) to an $R$-linear endomorphism of
`WeightedTimePoly R d`. -/
noncomputable def cutAndJoinDegOp {d : ℕ} (Δ : d.Partition) :
    Module.End R (WeightedTimePoly R d) :=
  (cutAndJoinOp R Δ).restrict fun _ hf ↦ cutAndJoinOp_mem_weightedTimePoly R Δ hf

/-- Definitional expansion of `cutAndJoinDegOp`. -/
theorem cutAndJoinDegOp_def {d : ℕ} (Δ : d.Partition) :
    cutAndJoinDegOp R Δ =
      (cutAndJoinOp R Δ).restrict fun _ hf ↦ cutAndJoinOp_mem_weightedTimePoly R Δ hf := by rfl

@[simp, grind =]
theorem coe_cutAndJoinDegOp_apply {d : ℕ} (Δ : d.Partition) (f : WeightedTimePoly R d) :
    (cutAndJoinDegOp R Δ f : MvPolynomial ℕ+ R) = cutAndJoinOp R Δ f.1 := by rfl

/-- The restriction of `normalizedCutAndJoinOp R Δ` ($\Delta \vdash d$) to an $R$-linear
endomorphism of `WeightedTimePoly R d`. -/
noncomputable def normalizedCutAndJoinDegOp {d : ℕ} (Δ : d.Partition) :
    Module.End R (WeightedTimePoly R d) :=
  (normalizedCutAndJoinOp R Δ).restrict fun _ hf ↦
    normalizedCutAndJoinOp_mem_weightedTimePoly R Δ hf

/-- Definitional expansion of `normalizedCutAndJoinDegOp`. -/
theorem normalizedCutAndJoinDegOp_def {d : ℕ} (Δ : d.Partition) :
    normalizedCutAndJoinDegOp R Δ =
      (normalizedCutAndJoinOp R Δ).restrict fun _ hf ↦
        normalizedCutAndJoinOp_mem_weightedTimePoly R Δ hf := by rfl

@[simp, grind =]
theorem coe_normalizedCutAndJoinDegOp_apply {d : ℕ} (Δ : d.Partition)
    (f : WeightedTimePoly R d) :
    (normalizedCutAndJoinDegOp R Δ f : MvPolynomial ℕ+ R) = normalizedCutAndJoinOp R Δ f.1 := by rfl

/-- Scaling relation $\hat{W}(\Delta, z)|_d = z^{-d + \ell(\Delta)} W(\Delta, z)|_d$ in
`Module.End R (WeightedTimePoly R d)`. -/
theorem normalizedCutAndJoinDegOp_eq_smul {d : ℕ} (Δ : d.Partition) :
    normalizedCutAndJoinDegOp R Δ =
      zPow R (-(d : ℤ) + (Δ.parts.card : ℤ)) • cutAndJoinDegOp R Δ :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

private theorem sum_normalizedChar_hurwitz_three {d : ℕ} (lam Δ Γ : d.Partition) :
    (∑ Γ' : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ' *
          (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
            hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ])) =
      normalizedChar lam Δ * (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ) := by
  simp_rw [hurwitzNumber_hurwitzGenus, genHurwitzNumber_eq_sum_normalizedChar,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (2 : ℤ) - 2 * ((0 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  have hexp : (∑ Γ' : d.Partition,
      ((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ' *
        (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
          ∑ kap : d.Partition, ((irrepDim kap : ℂ) / (d.factorial : ℂ)) ^ 2 *
            (normalizedChar kap Γ' * normalizedChar kap Δ * normalizedChar kap Γ))) =
      ∑ kap : d.Partition,
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) *
          (((irrepDim kap : ℂ) / (d.factorial : ℂ)) ^ 2 *
            (normalizedChar kap Δ * normalizedChar kap Γ))) *
        (∑ Γ' : d.Partition, normalizedChar lam Γ' * ((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
          normalizedChar kap Γ') := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  simp only [sum_normalizedChar_mul_div_conjClassCard, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hdim : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  field_simp

/-- **Genus-expanded Schur eigenfunction equation**: $S_\lambda\{p, z\}$ is an eigenfunction of
$W(\Delta, z)$ with eigenvalue $\phi_\lambda(\Delta) z^{d - \ell(\Delta)}$. -/
theorem cutAndJoinOp_genusExpandedSchur {d : ℕ} (Δ lam : d.Partition) :
    cutAndJoinOp R Δ (genusExpandedSchur R lam) =
      (algebraMap ℂ R (normalizedChar lam Δ) * zPow R ((d : ℤ) - (Δ.parts.card : ℤ))) •
        genusExpandedSchur R lam := by
  rw [genusExpandedSchur_def, map_sum, Finset.smul_sum]
  simp_rw [map_smul, cutAndJoinOp_timeMonomial, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  let c₁ := fun Γ' : d.Partition ↦ ((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ'
  let c₂ := fun Γ' : d.Partition ↦ ((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
    hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ]
  have hterm : ∀ Γ' : d.Partition,
      zPow R (-(d : ℤ) - (Γ'.parts.card : ℤ)) * algebraMap ℂ R (c₁ Γ') *
          (algebraMap ℂ R (c₂ Γ') *
            zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ))) =
        (zPow R ((d : ℤ) - (Δ.parts.card : ℤ)) * zPow R (-(d : ℤ) - (Γ.parts.card : ℤ))) *
          algebraMap ℂ R (c₁ Γ' * c₂ Γ') := fun Γ' ↦ by
    have hz : zPow R (-(d : ℤ) - (Γ'.parts.card : ℤ)) *
        zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ)) =
        zPow R ((d : ℤ) - (Δ.parts.card : ℤ)) * zPow R (-(d : ℤ) - (Γ.parts.card : ℤ)) := by
      rw [← zPow_add, ← zPow_add]; congr 1; ring
    rw [map_mul (algebraMap ℂ R) (c₁ Γ') (c₂ Γ'), ← hz]; ring
  change (∑ Γ' : d.Partition, zPow R _ * algebraMap ℂ R (c₁ Γ') *
    (algebraMap ℂ R (c₂ Γ') * zPow R _)) = _
  simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
  dsimp only [c₁, c₂]
  rw [sum_normalizedChar_hurwitz_three, map_mul]; ring

/-- **Normalized cut-and-join eigenfunction equation**: $S_\lambda\{p, z\}$ is an eigenfunction of
$\hat{W}(\Delta, z)$ with complex eigenvalue $\phi_\lambda(\Delta)$. -/
theorem normalizedCutAndJoinOp_genusExpandedSchur {d : ℕ} (Δ lam : d.Partition) :
    normalizedCutAndJoinOp R Δ (genusExpandedSchur R lam) =
      algebraMap ℂ R (normalizedChar lam Δ) • genusExpandedSchur R lam := by
  rw [normalizedCutAndJoinOp_def, LinearMap.smul_apply, cutAndJoinOp_genusExpandedSchur, smul_smul]
  congr 1
  calc zPow R (-(d : ℤ) + (Δ.parts.card : ℤ)) *
        (algebraMap ℂ R (normalizedChar lam Δ) * zPow R ((d : ℤ) - (Δ.parts.card : ℤ)))
      = algebraMap ℂ R (normalizedChar lam Δ) *
          (zPow R (-(d : ℤ) + (Δ.parts.card : ℤ)) *
            zPow R ((d : ℤ) - (Δ.parts.card : ℤ))) := by ring
    _ = algebraMap ℂ R (normalizedChar lam Δ) := by
        rw [← zPow_add, show (-(d : ℤ) + (Δ.parts.card : ℤ)) + ((d : ℤ) - (Δ.parts.card : ℤ)) = 0
          by ring, zPow_zero, mul_one]

/-- Restricted degree-$d$ eigenfunction equation for `normalizedCutAndJoinDegOp`. -/
theorem normalizedCutAndJoinDegOp_genusExpandedSchur {d : ℕ} (Δ lam : d.Partition) :
    normalizedCutAndJoinDegOp R Δ
        ⟨genusExpandedSchur R lam, genusExpandedSchur_mem_weightedTimePoly R lam⟩ =
      algebraMap ℂ R (normalizedChar lam Δ) •
        ⟨genusExpandedSchur R lam, genusExpandedSchur_mem_weightedTimePoly R lam⟩ :=
  Subtype.ext (normalizedCutAndJoinOp_genusExpandedSchur R Δ lam)

end MonomialAndEigenfunctions

/-! ### Section 4: Explicit low-degree differential operators (`d = 2` and `d = 3`) -/

section LowDegreeExamples

variable (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [Algebra (LaurentPolynomial ℂ) R]

/-- For the identity partition $(1^d) \vdash d$, `cutAndJoinOp R (ones d)` equals
$\sum_{\Gamma \vdash d} p_\Gamma \frac{\partial}{\partial p_\Gamma}$ on all of
`MvPolynomial ℕ+ R`. -/
theorem cutAndJoinOp_ones (d : ℕ) :
    cutAndJoinOp R (TauCeti.Nat.Partition.ones d) =
      ∑ Γ : d.Partition,
        Algebra.lsmul R R (MvPolynomial ℕ+ R) (timeMonomial R Γ) * timePDeriv R Γ := by
  classical
  rw [cutAndJoinOp_def]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  have hhurw : ∀ Γ' : d.Partition,
      hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', TauCeti.Nat.Partition.ones d, Γ])
          ![Γ', TauCeti.Nat.Partition.ones d, Γ] =
        if Γ' = Γ then (conjClassCard Γ' : ℂ) / (d.factorial : ℂ) else 0 := fun Γ' ↦ by
    simp_rw [hurwitzNumber_hurwitzGenus, genHurwitzNumber_eq_sum_normalizedChar,
      show (2 : ℤ) - 2 * ((0 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hprod : ∀ lam : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
          ∏ i : Fin 3, normalizedChar lam (![Γ', TauCeti.Nat.Partition.ones d, Γ] i) =
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
          normalizedChar lam Γ' * normalizedChar lam Γ := fun lam ↦ by
      rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, normalizedChar_ones,
        mul_one]; ring
    simp_rw [hprod]; exact sum_irrepDim_sq_div_mul_normalizedChar Γ' Γ
  rw [Finset.sum_eq_single Γ]
  · have hc : (conjClassCard Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (conjClassCard_ne_zero Γ)
    have hf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    rw [hhurw Γ, ite_eq_left rfl, show ((d.factorial : ℂ) / (conjClassCard Γ : ℂ)) *
        ((conjClassCard Γ : ℂ) / (d.factorial : ℂ)) = 1 by field_simp,
      map_one, one_mul, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate,
      show (d : ℤ) + (Γ.parts.card : ℤ) - (d : ℤ) - (Γ.parts.card : ℤ) = 0 by ring,
      zPow_zero, one_smul]
  · exact fun Γ' _ hne ↦ by rw [hhurw Γ', ite_eq_right hne, mul_zero, map_zero, zero_mul, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ Γ) h

/-- Explicit differential-operator formula for $W((2), z)$ ($\Delta = (2) \vdash 2$) in
`Module.End R (MvPolynomial ℕ+ R)`:
$W((2), z) = \frac{1}{2} z^2 p_2 \frac{\partial^2}{\partial p_1^2} +
p_1^2 \frac{\partial}{\partial p_2}$. -/
theorem cutAndJoinOp_two_indiscrete :
    cutAndJoinOp R (Nat.Partition.indiscrete 2) =
      (algebraMap ℂ R (1 / 2 : ℂ) * zPow R 2) •
        (Algebra.lsmul R R (MvPolynomial ℕ+ R) (MvPolynomial.X 2 : MvPolynomial ℕ+ R) *
          (MvPolynomial.pderiv (R := R) 1).toLinearMap ^ 2) +
      Algebra.lsmul R R (MvPolynomial ℕ+ R) ((MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ 2) *
        (MvPolynomial.pderiv (R := R) 2).toLinearMap := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  rw [cutAndJoinOp_def, univ_partition_two, Finset.sum_pair indiscrete_two_ne_ones_two,
    Finset.sum_pair indiscrete_two_ne_ones_two, Finset.sum_pair indiscrete_two_ne_ones_two]
  simp only [hurwitzNumber_hurwitzGenus, genHurwitzNumber_zero_two_indiscrete,
    indiscrete_two_ne_ones_two, indiscrete_two_ne_ones_two.symm, ↓reduceIte,
    mul_zero, map_zero, zero_mul, zero_smul, zero_add, add_zero,
    conjClassCard_ones, conjClassCard_indiscrete_two,
    Nat.Partition.indiscrete_parts h2, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_singleton, Multiset.card_replicate,
    timeMonomial_indiscrete R h2, timeMonomial_ones R 2,
    timePDeriv_ones R 2, timePDeriv_indiscrete R h2]
  have htwo_eq : (⟨2, Nat.pos_of_ne_zero h2⟩ : ℕ+) = (2 : ℕ+) := rfl
  rw [htwo_eq, Algebra.mul_smul_comm, smul_smul, algebraMap_rat_eq_algebraMap_complex R]
  congr 1
  · congr 1
    rw [show (((2 : ℕ).factorial : ℂ) / (1 : ℕ) * (1 / 2 : ℂ)) = 1 by norm_num,
      show (((2 : ℕ).factorial : ℚ)⁻¹ : ℚ) = (1 / 2 : ℚ) by norm_num,
      show ((1 / 2 : ℚ) : ℂ) = (1 / 2 : ℂ) by norm_num,
      show ((2 : ℕ) : ℤ) + (2 : ℕ) - (1 : ℕ) - (1 : ℕ) = 2 by norm_num,
      map_one, one_mul, mul_comm (zPow R 2)]
  · rw [show (((2 : ℕ).factorial : ℂ) / (1 : ℕ) * (1 / 2 : ℂ)) = 1 by norm_num,
      show ((2 : ℕ) : ℤ) + (1 : ℕ) - (1 : ℕ) - (2 : ℕ) = 0 by norm_num,
      map_one, zPow_zero, one_mul, one_smul]

/-- Pointwise differential action of $W((2), z)$ on any polynomial $f \in R[p_1, p_2, \dots]$. -/
theorem cutAndJoinOp_two_indiscrete_apply (f : MvPolynomial ℕ+ R) :
    cutAndJoinOp R (Nat.Partition.indiscrete 2) f =
      (algebraMap ℂ R (1 / 2 : ℂ) * zPow R 2) •
        (MvPolynomial.X 2 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f)) +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 2 f := by
  rw [cutAndJoinOp_two_indiscrete, LinearMap.add_apply, LinearMap.smul_apply, sq]; rfl

/-- Explicit differential-operator formula for $W((2, 1), z)$ ($\Delta = (2, 1) \vdash 3$) in
`Module.End R (MvPolynomial ℕ+ R)`:
$W((2, 1), z) = z^2\bigl(2 p_3 \frac{\partial^2}{\partial p_1 \partial p_2} +
\frac{1}{2} p_1 p_2 \frac{\partial^3}{\partial p_1^3}\bigr) +
\bigl(p_1^3 \frac{\partial^2}{\partial p_1 \partial p_2} +
3 p_1 p_2 \frac{\partial}{\partial p_3}\bigr)$. -/
theorem cutAndJoinOp_three_singletonSecondRow :
    cutAndJoinOp R (TauCeti.Nat.Partition.singletonSecondRow 1) =
      zPow R 2 •
        ((2 : ℕ) •
            (Algebra.lsmul R R (MvPolynomial ℕ+ R) (MvPolynomial.X 3 : MvPolynomial ℕ+ R) *
              ((MvPolynomial.pderiv (R := R) 1).toLinearMap *
                (MvPolynomial.pderiv (R := R) 2).toLinearMap)) +
          algebraMap ℂ R (1 / 2 : ℂ) •
            (Algebra.lsmul R R (MvPolynomial ℕ+ R)
                (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial ℕ+ R) *
              (MvPolynomial.pderiv (R := R) 1).toLinearMap ^ 3)) +
      (Algebra.lsmul R R (MvPolynomial ℕ+ R) ((MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ 3) *
          ((MvPolynomial.pderiv (R := R) 1).toLinearMap *
            (MvPolynomial.pderiv (R := R) 2).toLinearMap) +
        (3 : ℕ) •
          (Algebra.lsmul R R (MvPolynomial ℕ+ R)
              (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial ℕ+ R) *
            (MvPolynomial.pderiv (R := R) 3).toLinearMap)) := by
  change cutAndJoinOp R (d := 3) (TauCeti.Nat.Partition.singletonSecondRow 1) = _
  have h3 : (3 : ℕ) ≠ 0 := by decide
  have h1 : (1 : ℕ) ≠ 0 := by decide
  have hne := TauCeti.partition_three_pairwise_ne
  have hins : Nat.Partition.indiscrete 3 ∉
      ({TauCeti.Nat.Partition.singletonSecondRow 1, TauCeti.Nat.Partition.ones 3} :
        Finset (3 : ℕ).Partition) := by simp [hne.1, hne.2.1]
  rw [cutAndJoinOp_def, univ_partition_three, Finset.sum_insert hins, Finset.sum_pair hne.2.2,
    Finset.sum_insert hins, Finset.sum_pair hne.2.2,
    Finset.sum_insert hins, Finset.sum_pair hne.2.2,
    Finset.sum_insert hins, Finset.sum_pair hne.2.2]
  simp only [hurwitzNumber_hurwitzGenus, genHurwitzNumber_zero_three_singletonSecondRow,
    hne.1, hne.1.symm, hne.2.1, hne.2.1.symm, hne.2.2, hne.2.2.symm,
    and_self, and_false, false_and, true_or, or_true, or_self, ↓reduceIte,
    mul_zero, map_zero, zero_mul, zero_smul, zero_add, add_zero,
    conjClassCard_indiscrete_three, conjClassCard_singletonSecondRow_one, conjClassCard_ones,
    Nat.Partition.indiscrete_parts h3, TauCeti.Nat.Partition.singletonSecondRow_parts,
    TauCeti.Nat.Partition.ones_parts, Multiset.insert_eq_cons, Multiset.card_cons,
    Multiset.card_singleton, Multiset.card_replicate,
    timeMonomial_indiscrete R h3, timeMonomial_singletonSecondRow R 1, timeMonomial_ones R 3,
    timePDeriv_indiscrete R h3, timePDeriv_singletonSecondRow R h1, timePDeriv_ones R 3]
  have hX3 : (⟨3, Nat.pos_of_ne_zero h3⟩ : ℕ+) = (3 : ℕ+) := rfl
  have hX2 : (⟨1 + 1, Nat.succ_pos 1⟩ : ℕ+) = (2 : ℕ+) := rfl
  rw [hX3, hX2, (commute_pderiv_toLinearMap R 2 1).eq,
    mul_comm (MvPolynomial.X 2 : MvPolynomial ℕ+ R) (MvPolynomial.X 1),
    Algebra.mul_smul_comm, smul_smul, algebraMap_rat_eq_algebraMap_complex R]
  have hc1 : algebraMap ℂ R (((3 : ℕ).factorial : ℂ) / (3 : ℕ) * 1) *
      zPow R (((3 : ℕ) : ℤ) + (1 + 1 : ℕ) - (1 + 1 : ℕ) - (1 : ℕ)) = (2 : ℕ) • zPow R 2 := by
    rw [show (((3 : ℕ).factorial : ℂ) / (3 : ℕ) * 1) = (2 : ℕ) by norm_num,
      show ((3 : ℕ) : ℤ) + (1 + 1 : ℕ) - (1 + 1 : ℕ) - (1 : ℕ) = 2 by norm_num,
      map_natCast, ← nsmul_eq_mul]
  have hc2 : algebraMap ℂ R (((3 : ℕ).factorial : ℂ) / (2 : ℕ) * 1) *
      zPow R (((3 : ℕ) : ℤ) + (1 : ℕ) - (1 + 1 : ℕ) - (1 + 1 : ℕ)) = (3 : ℕ) • (1 : R) := by
    rw [show (((3 : ℕ).factorial : ℂ) / (2 : ℕ) * 1) = (3 : ℕ) by norm_num,
      show ((3 : ℕ) : ℤ) + (1 : ℕ) - (1 + 1 : ℕ) - (1 + 1 : ℕ) = 0 by norm_num,
      zPow_zero, mul_one, map_natCast, nsmul_one]
  have hc3 : algebraMap ℂ R (((3 : ℕ).factorial : ℂ) / (1 : ℕ) * (1 / 2 : ℂ)) *
      zPow R (((3 : ℕ) : ℤ) + (3 : ℕ) - (1 + 1 : ℕ) - (1 + 1 : ℕ)) *
      algebraMap ℂ R ((((3 : ℕ).factorial : ℚ)⁻¹ : ℚ) : ℂ) =
      zPow R 2 * algebraMap ℂ R (1 / 2 : ℂ) := by
    rw [show (((3 : ℕ).factorial : ℂ) / (1 : ℕ) * (1 / 2 : ℂ)) = 3 by norm_num,
      show (((3 : ℕ).factorial : ℚ)⁻¹ : ℚ) = (1 / 6 : ℚ) by norm_num,
      show ((1 / 6 : ℚ) : ℂ) = (1 / 6 : ℂ) by norm_num,
      show ((3 : ℕ) : ℤ) + (3 : ℕ) - (1 + 1 : ℕ) - (1 + 1 : ℕ) = 2 by norm_num]
    calc algebraMap ℂ R 3 * zPow R 2 * algebraMap ℂ R (1 / 6 : ℂ)
        = zPow R 2 * (algebraMap ℂ R 3 * algebraMap ℂ R (1 / 6 : ℂ)) := by ring
      _ = zPow R 2 * algebraMap ℂ R (1 / 2 : ℂ) := by rw [← map_mul]; congr 2; norm_num
  have hc4 : algebraMap ℂ R (((3 : ℕ).factorial : ℂ) / (3 : ℕ) * (1 / 2 : ℂ)) *
      zPow R (((3 : ℕ) : ℤ) + (1 + 1 : ℕ) - (1 + 1 : ℕ) - (3 : ℕ)) = 1 := by
    rw [show (((3 : ℕ).factorial : ℂ) / (3 : ℕ) * (1 / 2 : ℂ)) = 1 by norm_num,
      show ((3 : ℕ) : ℤ) + (1 + 1 : ℕ) - (1 + 1 : ℕ) - (3 : ℕ) = 0 by norm_num,
      map_one, zPow_zero, mul_one]
  rw [hc1, hc2, hc3, hc4, one_smul, smul_add, smul_assoc (2 : ℕ) (zPow R 2),
    smul_comm (2 : ℕ) (zPow R 2), smul_assoc (3 : ℕ) (1 : R), one_smul, mul_smul]
  abel

/-- Pointwise differential action of $W((2, 1), z)$ on any polynomial $f \in R[p_1, p_2, \dots]$. -/
theorem cutAndJoinOp_three_singletonSecondRow_apply (f : MvPolynomial ℕ+ R) :
    cutAndJoinOp R (TauCeti.Nat.Partition.singletonSecondRow 1) f =
      zPow R 2 •
        ((2 : ℕ) • (MvPolynomial.X 3 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f)) +
          algebraMap ℂ R (1 / 2 : ℂ) •
            (MvPolynomial.X 1 * MvPolynomial.X 2 *
              MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f)))) +
      (MvPolynomial.X 1 ^ 3 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f) +
        (3 : ℕ) • (MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.pderiv 3 f)) := by
  rw [cutAndJoinOp_three_singletonSecondRow, pow_three]; rfl

end LowDegreeExamples

/-! ### Section 5: Center structure constants and operator product formula -/

section ProductFormulaAndCounterexample

variable (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [Algebra (LaurentPolynomial ℂ) R]

/-- The symmetric-group center structure constant
$C_{\Delta_1 \Delta_2}^{\Delta_3} = \frac{d!}{|C_{\Delta_3}|}
\mu_0^{h, d}(\Delta_1, \Delta_2, \Delta_3) \in \mathbb{C}$. -/
noncomputable def centerStructureConst {d : ℕ} (Δ₁ Δ₂ Δ₃ : d.Partition) : ℂ :=
  ((d.factorial : ℂ) / (conjClassCard Δ₃ : ℂ)) *
    hurwitzNumber 0 (hurwitzGenus 0 d ![Δ₁, Δ₂, Δ₃]) ![Δ₁, Δ₂, Δ₃]

/-- Definitional expansion of `centerStructureConst`. -/
theorem centerStructureConst_def {d : ℕ} (Δ₁ Δ₂ Δ₃ : d.Partition) :
    centerStructureConst Δ₁ Δ₂ Δ₃ =
      ((d.factorial : ℂ) / (conjClassCard Δ₃ : ℂ)) *
        hurwitzNumber 0 (hurwitzGenus 0 d ![Δ₁, Δ₂, Δ₃]) ![Δ₁, Δ₂, Δ₃] := by
  rfl

/-- Symmetry $C_{\Delta_1 \Delta_2}^{\Delta_3} = C_{\Delta_2 \Delta_1}^{\Delta_3}$ in the first two
partition arguments. -/
theorem centerStructureConst_comm {d : ℕ} (Δ₁ Δ₂ Δ₃ : d.Partition) :
    centerStructureConst Δ₁ Δ₂ Δ₃ = centerStructureConst Δ₂ Δ₁ Δ₃ := by
  rw [centerStructureConst_def, centerStructureConst_def, hurwitzNumber_hurwitzGenus,
    hurwitzNumber_hurwitzGenus]; congr 1
  have he : (![Δ₂, Δ₁, Δ₃] : Fin 3 → d.Partition) = ![Δ₁, Δ₂, Δ₃] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [he, genHurwitzNumber_comp_equiv]

/-- Identification of `centerStructureConst` with the conjugacy-class multiplication structure
constants `TauCeti.structureConstant` of $Z(\mathbb{C}[S_d])$. -/
theorem centerStructureConst_eq_structureConstant {d : ℕ} (Δ₁ Δ₂ Δ₃ : d.Partition) :
    centerStructureConst Δ₁ Δ₂ Δ₃ =
      (TauCeti.structureConstant (TauCeti.partitionEquivConjClasses d Δ₁)
        (TauCeti.partitionEquivConjClasses d Δ₂)
        (TauCeti.partitionEquivConjClasses d Δ₃) : ℂ) := by
  let sc := fun x : d.Partition ↦
    (TauCeti.structureConstant (TauCeti.partitionEquivConjClasses d Δ₁)
      (TauCeti.partitionEquivConjClasses d Δ₂) (TauCeti.partitionEquivConjClasses d x) : ℂ)
  have hchar_mul : ∀ lam : d.Partition,
      normalizedChar lam Δ₁ * normalizedChar lam Δ₂ =
        ∑ Δ' : d.Partition, sc Δ' * normalizedChar lam Δ' := fun lam ↦ by
    have hmul := congrArg
      (fun z : Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) ↦
        (Subalgebra.val _ z * TauCeti.spechtBlockIdempotent ℂ lam).coeff 1)
      (centralClassSum_mul ℂ Δ₁ Δ₂)
    rw [map_mul, map_sum, Subalgebra.coe_val, mul_assoc,
      centralClassSum_mul_spechtBlockIdempotent, mul_smul_comm,
      centralClassSum_mul_spechtBlockIdempotent, smul_smul,
      mul_comm (normalizedChar lam Δ₂), MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hmul
    have hrhs : ∀ Δ' : d.Partition,
        (((sc Δ' • centralClassSum ℂ Δ' :
            Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) :
              MonoidAlgebra ℂ (Equiv.Perm (Fin d))) *
          TauCeti.spechtBlockIdempotent ℂ lam).coeff 1 =
        (sc Δ' * normalizedChar lam Δ') * (TauCeti.spechtBlockIdempotent ℂ lam).coeff 1 :=
      fun Δ' ↦ by
        change (sc Δ' • (centralClassSum ℂ Δ' : MonoidAlgebra ℂ _) *
          TauCeti.spechtBlockIdempotent ℂ lam).coeff 1 = _
        rw [Algebra.smul_mul_assoc, centralClassSum_mul_spechtBlockIdempotent, smul_smul,
          MonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]
    dsimp only [sc] at hrhs
    simp_rw [hrhs, ← Finset.sum_mul] at hmul
    have he_ne : (TauCeti.spechtBlockIdempotent ℂ lam).coeff 1 ≠ 0 := by
      rw [TauCeti.spechtBlockIdempotent_coeff_one, ← irrepDim_eq_finrank_rat]
      exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr d.factorial_ne_zero))
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)))
    exact mul_right_cancel₀ he_ne hmul
  simp_rw [centerStructureConst_def, hurwitzNumber_hurwitzGenus,
    genHurwitzNumber_eq_sum_normalizedChar,
    show (2 : ℤ) - 2 * ((0 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  have hprod : ∀ lam : d.Partition,
      ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
        ∏ i : Fin 3, normalizedChar lam (![Δ₁, Δ₂, Δ₃] i) =
      ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
        (normalizedChar lam Δ₁ * normalizedChar lam Δ₂) * normalizedChar lam Δ₃ := fun lam ↦ by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hsum : (∑ lam : d.Partition, ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
        ∏ i : Fin 3, normalizedChar lam (![Δ₁, Δ₂, Δ₃] i)) =
      ∑ x : d.Partition, sc x *
        (if x = Δ₃ then (conjClassCard x : ℂ) / (d.factorial : ℂ) else 0) := by
    simp_rw [hprod, hchar_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← sum_irrepDim_sq_div_mul_normalizedChar x Δ₃, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; dsimp only [sc]
  have hc : (conjClassCard Δ₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (conjClassCard_ne_zero Δ₃)
  have hf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  field_simp

/-- Multiplication of central class sums in $Z(\mathbb{C}[S_d])$ expands with coefficients
`centerStructureConst Δ₁ Δ₂ Δ₃`. -/
theorem centralClassSum_mul_eq_sum_centerStructureConst {d : ℕ} (Δ₁ Δ₂ : d.Partition) :
    centralClassSum ℂ Δ₁ * centralClassSum ℂ Δ₂ =
      ∑ Δ₃ : d.Partition, centerStructureConst Δ₁ Δ₂ Δ₃ • centralClassSum ℂ Δ₃ := by
  rw [centralClassSum_mul ℂ Δ₁ Δ₂]
  exact Finset.sum_congr rfl fun Δ₃ _ ↦ by rw [centerStructureConst_eq_structureConstant]

private theorem genHurwitzNumber_zero_four_reassoc {d : ℕ} (Γ' Δ₁ Δ₂ Δ : d.Partition) :
    (∑ Δ' : d.Partition, hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ₂, Δ']) ![Γ', Δ₂, Δ'] *
        ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
        hurwitzNumber 0 (hurwitzGenus 0 d ![Δ', Δ₁, Δ]) ![Δ', Δ₁, Δ]) =
      ∑ Δ₃ : d.Partition, centerStructureConst Δ₁ Δ₂ Δ₃ *
        hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ₃, Δ]) ![Γ', Δ₃, Δ] := by
  simp only [centerStructureConst_def, hurwitzNumber_hurwitzGenus]
  have hsnoc : ∀ (a b c : d.Partition), Fin.snoc ![a, b] c = ![a, b, c] := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have hcons : ∀ (a b c : d.Partition), Fin.cons a ![b, c] = ![a, b, c] := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have hlhs : (∑ Δ' : d.Partition,
        genHurwitzNumber 0 ![Γ', Δ₂, Δ'] * ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
          genHurwitzNumber 0 ![Δ', Δ₁, Δ]) =
      genHurwitzNumber 0 (Fin.append ![Γ', Δ₂] ![Δ₁, Δ]) := by
    rw [genHurwitzNumber_gluing_finAdd 0 0 ![Γ', Δ₂] ![Δ₁, Δ]]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hsnoc, hcons]
  have happ_perm : Fin.append ![Γ', Δ₂] ![Δ₁, Δ] =
      Fin.append ![Δ₁, Δ₂] ![Γ', Δ] ∘ Equiv.swap 0 2 := by ext i; fin_cases i <;> rfl
  rw [hlhs, happ_perm, genHurwitzNumber_comp_equiv 0 (Equiv.swap 0 2),
    genHurwitzNumber_gluing_finAdd 0 0 ![Δ₁, Δ₂] ![Γ', Δ]]
  refine Finset.sum_congr rfl fun Δ₃ _ ↦ ?_
  rw [hsnoc, hcons]
  have hswap3 : (![Δ₃, Γ', Δ] : Fin 3 → d.Partition) = ![Γ', Δ₃, Δ] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [hswap3, genHurwitzNumber_comp_equiv 0 (Equiv.swap 0 1)]; ring

/-- Composition of $W(\Delta_1, z)$ and $W(\Delta_2, z)$ on any degree-$d$ time monomial
$p_{\Gamma'}$ ($\Gamma' \vdash d$). -/
theorem cutAndJoinOp_comp_timeMonomial {d : ℕ} (Δ₁ Δ₂ Γ' : d.Partition) :
    cutAndJoinOp R Δ₁ (cutAndJoinOp R Δ₂ (timeMonomial R Γ')) =
      ∑ Δ₃ : d.Partition,
        (algebraMap ℂ R (centerStructureConst Δ₁ Δ₂ Δ₃) *
          zPow R ((d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) + (Δ₃.parts.card : ℤ))) •
          cutAndJoinOp R Δ₃ (timeMonomial R Γ') := by
  simp_rw [cutAndJoinOp_timeMonomial, map_sum, map_smul, cutAndJoinOp_timeMonomial,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Δ _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]; congr 1
  let c₁ := fun Δ' : d.Partition ↦ ((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
    hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ₂, Δ']) ![Γ', Δ₂, Δ']
  let c₂ := fun Δ' : d.Partition ↦ ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
    hurwitzNumber 0 (hurwitzGenus 0 d ![Δ', Δ₁, Δ]) ![Δ', Δ₁, Δ]
  have hstep : ∀ Δ' : d.Partition,
      algebraMap ℂ R (c₁ Δ') *
        zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ₂.parts.card : ℤ) - (Δ'.parts.card : ℤ)) *
        (algebraMap ℂ R (c₂ Δ') *
          zPow R ((d : ℤ) + (Δ'.parts.card : ℤ) - (Δ₁.parts.card : ℤ) - (Δ.parts.card : ℤ))) =
      zPow R (2 * (d : ℤ) + (Γ'.parts.card : ℤ) - (Δ₁.parts.card : ℤ) -
          (Δ₂.parts.card : ℤ) - (Δ.parts.card : ℤ)) *
        algebraMap ℂ R (c₁ Δ' * c₂ Δ') := fun Δ' ↦ by
    have hz : zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ₂.parts.card : ℤ) - (Δ'.parts.card : ℤ)) *
        zPow R ((d : ℤ) + (Δ'.parts.card : ℤ) - (Δ₁.parts.card : ℤ) - (Δ.parts.card : ℤ)) =
        zPow R (2 * (d : ℤ) + (Γ'.parts.card : ℤ) - (Δ₁.parts.card : ℤ) -
          (Δ₂.parts.card : ℤ) - (Δ.parts.card : ℤ)) := by rw [← zPow_add]; congr 1; ring
    rw [map_mul (algebraMap ℂ R) (c₁ Δ') (c₂ Δ'), ← hz]; ring
  change (∑ Δ' : d.Partition, algebraMap ℂ R (c₁ Δ') * zPow R _ *
    (algebraMap ℂ R (c₂ Δ') * zPow R _)) = _
  simp_rw [hstep, ← Finset.mul_sum, ← map_sum]
  have hsum_c : (∑ Δ' : d.Partition, c₁ Δ' * c₂ Δ') =
      ((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
        ∑ Δ₃ : d.Partition, centerStructureConst Δ₁ Δ₂ Δ₃ *
          hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ₃, Δ]) ![Γ', Δ₃, Δ] := by
    rw [← genHurwitzNumber_zero_four_reassoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Δ' _ ↦ by dsimp only [c₁, c₂]; ring
  rw [hsum_c, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Δ₃ _ ↦ ?_
  have hz : zPow R (2 * (d : ℤ) + (Γ'.parts.card : ℤ) - (Δ₁.parts.card : ℤ) -
        (Δ₂.parts.card : ℤ) - (Δ.parts.card : ℤ)) =
      zPow R ((d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) + (Δ₃.parts.card : ℤ)) *
        zPow R ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ₃.parts.card : ℤ) - (Δ.parts.card : ℤ)) := by
    rw [← zPow_add]; congr 1; ring
  rw [hz, show ((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
      (centerStructureConst Δ₁ Δ₂ Δ₃ *
        hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ₃, Δ]) ![Γ', Δ₃, Δ]) =
    centerStructureConst Δ₁ Δ₂ Δ₃ * (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
      hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ₃, Δ]) ![Γ', Δ₃, Δ]) by ring, map_mul]
  ring

/-- **Genus-expanded cut-and-join product identity on `WeightedTimePoly R d`**: for every weighted
homogeneous polynomial $f \in \mathrm{WeightedTimePoly}(R, d)$ of weighted degree $d$,
$W(\Delta_1, z)(W(\Delta_2, z) f) = \sum_{\Delta_3 \vdash d} C_{\Delta_1 \Delta_2}^{\Delta_3}
z^{d - \ell(\Delta_1) - \ell(\Delta_2) + \ell(\Delta_3)} W(\Delta_3, z) f$. -/
theorem cutAndJoinOp_comp_apply_of_mem_weightedTimePoly {d : ℕ} (Δ₁ Δ₂ : d.Partition)
    {f : MvPolynomial ℕ+ R} (hf : f ∈ WeightedTimePoly R d) :
    cutAndJoinOp R Δ₁ (cutAndJoinOp R Δ₂ f) =
      ∑ Δ₃ : d.Partition,
        (algebraMap ℂ R (centerStructureConst Δ₁ Δ₂ Δ₃) *
          zPow R ((d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) + (Δ₃.parts.card : ℤ))) •
          cutAndJoinOp R Δ₃ f := by
  have hf_eq := eq_sum_timeMonomialBasis_of_mem_weightedTimePoly hf
  conv_lhs => rw [hf_eq]
  rw [map_sum, map_sum]
  simp_rw [map_smul, cutAndJoinOp_comp_timeMonomial, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Δ₃ _ ↦ ?_
  conv_rhs => rw [hf_eq]
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_comm]

/-- **Operator product formula in `Module.End R (WeightedTimePoly R d)`**:
$W(\Delta_1, z)|_d \cdot W(\Delta_2, z)|_d = \sum_{\Delta_3 \vdash d}
C_{\Delta_1 \Delta_2}^{\Delta_3} z^{d - \ell(\Delta_1) - \ell(\Delta_2) + \ell(\Delta_3)}
W(\Delta_3, z)|_d$. -/
theorem cutAndJoinDegOp_mul {d : ℕ} (Δ₁ Δ₂ : d.Partition) :
    cutAndJoinDegOp R Δ₁ * cutAndJoinDegOp R Δ₂ =
      ∑ Δ₃ : d.Partition,
        (algebraMap ℂ R (centerStructureConst Δ₁ Δ₂ Δ₃) *
          zPow R ((d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) + (Δ₃.parts.card : ℤ))) •
          cutAndJoinDegOp R Δ₃ := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, coe_cutAndJoinDegOp_apply, coe_cutAndJoinDegOp_apply,
    cutAndJoinOp_comp_apply_of_mem_weightedTimePoly R Δ₁ Δ₂ f.2,
    LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Degree-$d$ genus-expanded cut-and-join operators commute pairwise. -/
theorem commute_cutAndJoinDegOp {d : ℕ} (Δ₁ Δ₂ : d.Partition) :
    Commute (cutAndJoinDegOp R Δ₁) (cutAndJoinDegOp R Δ₂) := by
  change cutAndJoinDegOp R Δ₁ * cutAndJoinDegOp R Δ₂ =
    cutAndJoinDegOp R Δ₂ * cutAndJoinDegOp R Δ₁
  rw [cutAndJoinDegOp_mul, cutAndJoinDegOp_mul]
  exact Finset.sum_congr rfl fun Δ₃ _ ↦ by
    rw [centerStructureConst_comm Δ₁ Δ₂ Δ₃,
      show (d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) + (Δ₃.parts.card : ℤ) =
        (d : ℤ) - (Δ₂.parts.card : ℤ) - (Δ₁.parts.card : ℤ) + (Δ₃.parts.card : ℤ) by ring]

private theorem centerStructureConst_two_indiscrete_self :
    centerStructureConst (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2)
      (Nat.Partition.indiscrete 2) = 0 := by
  rw [centerStructureConst_def, hurwitzNumber_hurwitzGenus,
    genHurwitzNumber_zero_two_indiscrete, ite_eq_left rfl, mul_zero]

private theorem centerStructureConst_two_indiscrete_ones :
    centerStructureConst (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2)
      (TauCeti.Nat.Partition.ones 2) = 1 := by
  rw [centerStructureConst_def, hurwitzNumber_hurwitzGenus,
    genHurwitzNumber_zero_two_indiscrete, ite_eq_right indiscrete_two_ne_ones_two,
    conjClassCard_ones]; norm_num

private theorem pderiv_X_sq {S : Type*} [CommSemiring S] (i j : ℕ+) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial ℕ+ S) ^ 2) =
      if j = i then 2 • MvPolynomial.X j else 0 := by
  rw [sq, Derivation.leibniz]
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, two_smul]
  · rw [ite_eq_right hji, MvPolynomial.pderiv_X_of_ne hji, smul_zero, add_zero]

private theorem cutAndJoinOp_two_indiscrete_comp_X2_sq :
    cutAndJoinOp R (Nat.Partition.indiscrete 2)
        (cutAndJoinOp R (Nat.Partition.indiscrete 2)
          ((MvPolynomial.X 2 : MvPolynomial ℕ+ R) ^ 2)) =
      2 • zPow R 2 • (MvPolynomial.X 2 : MvPolynomial ℕ+ R) ^ 2 +
        2 • (MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ 4 := by
  have h12 : (1 : ℕ+) ≠ (2 : ℕ+) := by decide
  have hstep1 : cutAndJoinOp R (Nat.Partition.indiscrete 2)
      ((MvPolynomial.X 2 : MvPolynomial ℕ+ R) ^ 2) =
      2 • ((MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ 2 * MvPolynomial.X 2) := by
    rw [cutAndJoinOp_two_indiscrete_apply, pderiv_X_sq, ite_eq_right h12.symm, map_zero,
      mul_zero, smul_zero, zero_add, pderiv_X_sq, ite_eq_left rfl, mul_smul_comm]
  rw [hstep1, cutAndJoinOp_two_indiscrete_apply]
  have hd1_a : MvPolynomial.pderiv 1
      ((2 : ℕ) • ((MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ 2 * MvPolynomial.X 2)) =
      4 • ((MvPolynomial.X 1 : MvPolynomial ℕ+ R) * MvPolynomial.X 2) := by
    rw [map_nsmul, Derivation.leibniz, pderiv_X_sq, ite_eq_left rfl,
      MvPolynomial.pderiv_X_of_ne h12.symm, smul_zero, zero_add, smul_comm (MvPolynomial.X 2),
      smul_eq_mul, mul_comm (MvPolynomial.X 2), smul_smul]; rfl
  have hd1_b : MvPolynomial.pderiv 1
      ((4 : ℕ) • ((MvPolynomial.X 1 : MvPolynomial ℕ+ R) * MvPolynomial.X 2)) =
      4 • (MvPolynomial.X 2 : MvPolynomial ℕ+ R) := by
    rw [map_nsmul, Derivation.leibniz, MvPolynomial.pderiv_X_self 1,
      MvPolynomial.pderiv_X_of_ne h12.symm, smul_zero, zero_add, smul_eq_mul, mul_one]
  have hd2 : MvPolynomial.pderiv 2
      ((2 : ℕ) • ((MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ 2 * MvPolynomial.X 2)) =
      2 • (MvPolynomial.X 1 : MvPolynomial ℕ+ R) ^ 2 := by
    rw [map_nsmul, Derivation.leibniz, pderiv_X_sq, ite_eq_right h12,
      MvPolynomial.pderiv_X_self 2, smul_zero, add_zero, smul_eq_mul, mul_one]
  rw [hd1_a, hd1_b, hd2, mul_smul_comm, ← sq (MvPolynomial.X 2), mul_smul_comm,
    ← pow_add (MvPolynomial.X 1 : MvPolynomial ℕ+ R) 2 2]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul R 4, smul_smul]
  have hsc : (algebraMap ℂ R (1 / 2 : ℂ) * zPow R 2) * ((4 : ℕ) : R) =
      algebraMap ℂ R (2 : ℕ) * zPow R 2 := by
    rw [← map_natCast (algebraMap ℂ R) 4]
    calc (algebraMap ℂ R (1 / 2 : ℂ) * zPow R 2) * algebraMap ℂ R (4 : ℕ)
        = (algebraMap ℂ R (1 / 2 : ℂ) * algebraMap ℂ R (4 : ℕ)) * zPow R 2 := by ring
      _ = algebraMap ℂ R (2 : ℕ) * zPow R 2 := by rw [← map_mul]; congr 2; norm_num
  rw [hsc, ← smul_smul, map_natCast, Nat.cast_smul_eq_nsmul]

private theorem cutAndJoinOp_ones_two_X2_sq :
    cutAndJoinOp R (TauCeti.Nat.Partition.ones 2) ((MvPolynomial.X 2 : MvPolynomial ℕ+ R) ^ 2) =
      2 • (MvPolynomial.X 2 : MvPolynomial ℕ+ R) ^ 2 := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have h12 : (1 : ℕ+) ≠ (2 : ℕ+) := by decide
  have hp1 : (MvPolynomial.pderiv (R := R) 1).toLinearMap
      ((MvPolynomial.X 2 : MvPolynomial ℕ+ R) ^ 2) = 0 := by
    change MvPolynomial.pderiv 1 _ = 0; rw [pderiv_X_sq, ite_eq_right h12.symm]
  have hp2 : (MvPolynomial.pderiv (R := R) 2).toLinearMap
      ((MvPolynomial.X 2 : MvPolynomial ℕ+ R) ^ 2) = 2 • MvPolynomial.X 2 := by
    change MvPolynomial.pderiv 2 _ = _; rw [pderiv_X_sq, ite_eq_left rfl]
  rw [cutAndJoinOp_ones R 2, LinearMap.sum_apply, univ_partition_two,
    Finset.sum_pair indiscrete_two_ne_ones_two, timeMonomial_indiscrete R h2,
    timePDeriv_indiscrete R h2, timeMonomial_ones R 2, timePDeriv_ones R 2]
  have hX2 : (⟨2, Nat.pos_of_ne_zero h2⟩ : ℕ+) = (2 : ℕ+) := rfl
  rw [hX2, mul_apply_eq_comp, Algebra.lsmul_coe, hp2, mul_apply_eq_comp, Algebra.lsmul_coe,
    LinearMap.smul_apply, sq ((MvPolynomial.pderiv (R := R) 1).toLinearMap), mul_apply_eq_comp,
    hp1, map_zero, smul_zero]
  dsimp only
  rw [smul_zero, add_zero, smul_eq_mul, mul_smul_comm, ← sq (MvPolynomial.X 2)]

private theorem eval_one_X2_sq_add_X1_pow4_ne (m₁ m₂ : ℤ) :
    MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
        (2 • zPow (LaurentPolynomial ℂ) m₁ •
            (MvPolynomial.X 2 : MvPolynomial ℕ+ (LaurentPolynomial ℂ)) ^ 2 +
          2 • zPow (LaurentPolynomial ℂ) m₂ •
            (MvPolynomial.X 1 : MvPolynomial ℕ+ (LaurentPolynomial ℂ)) ^ 4) ≠
      MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
        (2 • zPow (LaurentPolynomial ℂ) m₁ •
          (MvPolynomial.X 2 : MvPolynomial ℕ+ (LaurentPolynomial ℂ)) ^ 2) := by
  have h1_ne_2 : (1 : ℕ+) ≠ (2 : ℕ+) := by decide
  have hs_ne : Finsupp.single (2 : ℕ+) 2 ≠ Finsupp.single (1 : ℕ+) 4 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp [Finsupp.single_eq_of_ne h1_ne_2] at this
  have hmap_z : ∀ (m : ℤ) (k : ℕ+) (e : ℕ),
      MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
          (zPow (LaurentPolynomial ℂ) m •
            (MvPolynomial.X k : MvPolynomial ℕ+ (LaurentPolynomial ℂ)) ^ e) =
        (MvPolynomial.X k : MvPolynomial ℕ+ ℂ) ^ e := fun m k e ↦ by
    rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, zPow_laurent, laurentEvalAlgHom_T, one_zpow,
      map_one, one_mul, map_pow, MvPolynomial.map_X]
  intro heq
  have hc := congrArg (fun p : MvPolynomial ℕ+ ℂ ↦ p.coeff (Finsupp.single (1 : ℕ+) 4)) heq
  rw [map_add, map_nsmul, map_nsmul, hmap_z, hmap_z] at hc
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hs_ne, ite_false, ite_true] at hc
  norm_num at hc

/-- **Unrestricted-domain discrepancy witness (`d = 2, Δ₁ = Δ₂ = (2), f = p_2^2`)**: On the
weighted-degree-$4$ polynomial $f = p_2^2$, $W((2), z)(W((2), z)(p_2^2)) = 2 z^2 p_2^2 + 2 p_1^4$
while the degree-$2$ structure-constant sum yields $2 z^2 p_2^2$ (both over $\mathbb{C}[z, z^{-1}]$
and at $z = 1$), so the unrestricted operator product equality fails on
`MvPolynomial ℕ+ (LaurentPolynomial ℂ)`. -/
theorem cutAndJoinOp_mul_discrepancy_d2 :
    let Δ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let f : MvPolynomial ℕ+ (LaurentPolynomial ℂ) := MvPolynomial.X 2 ^ 2
    let rhsOp : Module.End (LaurentPolynomial ℂ) (MvPolynomial ℕ+ (LaurentPolynomial ℂ)) :=
      ∑ Δ₃ : (2 : ℕ).Partition,
        (algebraMap ℂ (LaurentPolynomial ℂ) (centerStructureConst Δ Δ Δ₃) *
          zPow (LaurentPolynomial ℂ)
            ((2 : ℤ) - (Δ.parts.card : ℤ) - (Δ.parts.card : ℤ) + (Δ₃.parts.card : ℤ))) •
          cutAndJoinOp (LaurentPolynomial ℂ) Δ₃
    cutAndJoinOp (LaurentPolynomial ℂ) Δ (cutAndJoinOp (LaurentPolynomial ℂ) Δ f) =
        2 • zPow (LaurentPolynomial ℂ) 2 • MvPolynomial.X 2 ^ 2 + 2 • MvPolynomial.X 1 ^ 4 ∧
      rhsOp f = 2 • zPow (LaurentPolynomial ℂ) 2 • MvPolynomial.X 2 ^ 2 ∧
      cutAndJoinOp (LaurentPolynomial ℂ) Δ * cutAndJoinOp (LaurentPolynomial ℂ) Δ ≠ rhsOp ∧
      MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
          (cutAndJoinOp (LaurentPolynomial ℂ) Δ (cutAndJoinOp (LaurentPolynomial ℂ) Δ f)) ≠
        MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom (rhsOp f) := by
  intro Δ f rhsOp
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have hlhs := cutAndJoinOp_two_indiscrete_comp_X2_sq (LaurentPolynomial ℂ)
  have hrhs : rhsOp f = 2 • zPow (LaurentPolynomial ℂ) 2 • MvPolynomial.X 2 ^ 2 := by
    dsimp only [rhsOp, Δ, f]
    rw [LinearMap.sum_apply, univ_partition_two, Finset.sum_pair indiscrete_two_ne_ones_two,
      centerStructureConst_two_indiscrete_self, centerStructureConst_two_indiscrete_ones,
      map_zero, zero_mul, zero_smul, LinearMap.zero_apply, zero_add, map_one, one_mul,
      Nat.Partition.indiscrete_parts h2, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_singleton, Multiset.card_replicate,
      show (2 : ℤ) - (1 : ℕ) - (1 : ℕ) + (2 : ℕ) = 2 by norm_num, LinearMap.smul_apply,
      cutAndJoinOp_ones_two_X2_sq, smul_comm]
  have heval_ne : MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
        (cutAndJoinOp (LaurentPolynomial ℂ) Δ (cutAndJoinOp (LaurentPolynomial ℂ) Δ f)) ≠
      MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom (rhsOp f) := by
    dsimp only [Δ, f]; rw [hlhs, hrhs]
    simpa only [zPow_zero, one_smul] using eval_one_X2_sq_add_X1_pow4_ne 2 0
  exact ⟨hlhs, hrhs, fun hop ↦ heval_ne (congrArg _ (congrArg (fun T : Module.End _ _ ↦ T f) hop)),
    heval_ne⟩

/-- **Unrestricted-domain discrepancy witness for normalized operators (`d = 2, Δ₁ = Δ₂ = (2),
f = p_2^2`)**: On $f = p_2^2$, $\hat{W}((2), z)(\hat{W}((2), z)(p_2^2)) = 2 p_2^2 + 2 z^{-2} p_1^4$
while $\sum_{\Delta_3 \vdash 2} C_{(2),(2)}^{\Delta_3} \hat{W}(\Delta_3, z)(p_2^2) = 2 p_2^2$, so
the unrestricted normalized product equality fails over $\mathbb{C}[z, z^{-1}]$ and at $z = 1$. -/
theorem normalizedCutAndJoinOp_mul_discrepancy_d2 :
    let Δ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let f : MvPolynomial ℕ+ (LaurentPolynomial ℂ) := MvPolynomial.X 2 ^ 2
    let rhsOp : Module.End (LaurentPolynomial ℂ) (MvPolynomial ℕ+ (LaurentPolynomial ℂ)) :=
      ∑ Δ₃ : (2 : ℕ).Partition,
        algebraMap ℂ (LaurentPolynomial ℂ) (centerStructureConst Δ Δ Δ₃) •
          normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ₃
    normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ
          (normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ f) =
        2 • MvPolynomial.X 2 ^ 2 + 2 • zPow (LaurentPolynomial ℂ) (-2) • MvPolynomial.X 1 ^ 4 ∧
      rhsOp f = 2 • MvPolynomial.X 2 ^ 2 ∧
      normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ *
          normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ ≠ rhsOp ∧
      MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
          (normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ
            (normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ f)) ≠
        MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom (rhsOp f) := by
  intro Δ f rhsOp
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have hcard : (Δ.parts.card : ℤ) = 1 := by
    dsimp only [Δ]; rw [Nat.Partition.indiscrete_parts h2]; simp
  have hlhs : normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ
        (normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ f) =
      2 • MvPolynomial.X 2 ^ 2 + 2 • zPow (LaurentPolynomial ℂ) (-2) • MvPolynomial.X 1 ^ 4 := by
    rw [normalizedCutAndJoinOp_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      smul_smul, ← zPow_add, hcard,
      show (-((2 : ℕ) : ℤ) + 1) + (-((2 : ℕ) : ℤ) + 1) = -2 by norm_num]
    dsimp only [Δ, f]
    rw [cutAndJoinOp_two_indiscrete_comp_X2_sq, smul_add, smul_comm _ (2 : ℕ),
      smul_smul (zPow _ (-2)), ← zPow_add, show (-2 : ℤ) + 2 = 0 by norm_num, zPow_zero,
      one_smul, smul_comm _ (2 : ℕ)]
  have hrhs : rhsOp f = 2 • MvPolynomial.X 2 ^ 2 := by
    dsimp only [rhsOp, Δ, f]
    rw [LinearMap.sum_apply, univ_partition_two, Finset.sum_pair indiscrete_two_ne_ones_two,
      centerStructureConst_two_indiscrete_self, centerStructureConst_two_indiscrete_ones,
      map_zero, zero_smul, LinearMap.zero_apply, zero_add, map_one, one_smul,
      normalizedCutAndJoinOp_def, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate,
      show -((2 : ℕ) : ℤ) + (2 : ℕ) = 0 by norm_num, zPow_zero, one_smul,
      cutAndJoinOp_ones_two_X2_sq]
  have heval_ne : MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom
        (normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ
          (normalizedCutAndJoinOp (LaurentPolynomial ℂ) Δ f)) ≠
      MvPolynomial.map (laurentEvalAlgHom one_ne_zero).toRingHom (rhsOp f) := by
    rw [hlhs, hrhs]; simpa only [zPow_zero, one_smul] using eval_one_X2_sq_add_X1_pow4_ne 0 (-2)
  exact ⟨hlhs, hrhs, fun hop ↦ heval_ne (congrArg _ (congrArg (fun T : Module.End _ _ ↦ T f) hop)),
    heval_ne⟩

end ProductFormulaAndCounterexample

/-! ### Section 6: Normalized cut-and-join algebra and center isomorphism -/

section CenterIsomorphism

variable (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [Algebra (LaurentPolynomial ℂ) R]

/-- On `WeightedTimePoly R d`, `cutAndJoinDegOp R (ones d)` is the identity endomorphism. -/
@[simp, grind =]
theorem cutAndJoinDegOp_ones (d : ℕ) : cutAndJoinDegOp R (TauCeti.Nat.Partition.ones d) = 1 := by
  refine (timeMonomialBasis R d).ext fun Γ' ↦ Subtype.ext ?_
  rw [coe_cutAndJoinDegOp_apply, one_apply_eq_self, coe_timeMonomialBasis_apply,
    cutAndJoinOp_ones, LinearMap.sum_apply, Finset.sum_eq_single Γ']
  · change timeMonomial R Γ' * timePDeriv R Γ' (timeMonomial R Γ') = timeMonomial R Γ'
    rw [timePDeriv_timeMonomial, ite_eq_left rfl, mul_one]
  · exact fun Γ _ hne ↦ by
      change timeMonomial R Γ * timePDeriv R Γ (timeMonomial R Γ') = 0
      rw [timePDeriv_timeMonomial, ite_eq_right hne, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ Γ') h

/-- On `WeightedTimePoly R d`, `normalizedCutAndJoinDegOp R (ones d)` is the identity
endomorphism. -/
@[simp, grind =]
theorem normalizedCutAndJoinDegOp_ones (d : ℕ) :
    normalizedCutAndJoinDegOp R (TauCeti.Nat.Partition.ones d) = 1 := by
  rw [normalizedCutAndJoinDegOp_eq_smul, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_replicate, show -(d : ℤ) + (d : ℤ) = 0 by ring, zPow_zero, one_smul,
    cutAndJoinDegOp_ones]

/-- **Normalized cut-and-join product formula in `Module.End R (WeightedTimePoly R d)`**:
$\hat{W}(\Delta_1, z)|_d \cdot \hat{W}(\Delta_2, z)|_d = \sum_{\Delta_3 \vdash d}
C_{\Delta_1 \Delta_2}^{\Delta_3} \hat{W}(\Delta_3, z)|_d$. -/
theorem normalizedCutAndJoinDegOp_mul {d : ℕ} (Δ₁ Δ₂ : d.Partition) :
    normalizedCutAndJoinDegOp R Δ₁ * normalizedCutAndJoinDegOp R Δ₂ =
      ∑ Δ₃ : d.Partition,
        algebraMap ℂ R (centerStructureConst Δ₁ Δ₂ Δ₃) • normalizedCutAndJoinDegOp R Δ₃ := by
  rw [normalizedCutAndJoinDegOp_eq_smul R Δ₁, normalizedCutAndJoinDegOp_eq_smul R Δ₂,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, cutAndJoinDegOp_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Δ₃ _ ↦ ?_
  rw [normalizedCutAndJoinDegOp_eq_smul R Δ₃, smul_smul, smul_smul]; congr 1
  have hz : zPow R (-(d : ℤ) + (Δ₁.parts.card : ℤ)) * zPow R (-(d : ℤ) + (Δ₂.parts.card : ℤ)) *
      zPow R ((d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) + (Δ₃.parts.card : ℤ)) =
      zPow R (-(d : ℤ) + (Δ₃.parts.card : ℤ)) := by rw [← zPow_add, ← zPow_add]; congr 1; ring
  calc zPow R (-(d : ℤ) + (Δ₁.parts.card : ℤ)) * zPow R (-(d : ℤ) + (Δ₂.parts.card : ℤ)) *
        (algebraMap ℂ R (centerStructureConst Δ₁ Δ₂ Δ₃) *
          zPow R ((d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) + (Δ₃.parts.card : ℤ)))
      = algebraMap ℂ R (centerStructureConst Δ₁ Δ₂ Δ₃) *
          (zPow R (-(d : ℤ) + (Δ₁.parts.card : ℤ)) * zPow R (-(d : ℤ) + (Δ₂.parts.card : ℤ)) *
            zPow R ((d : ℤ) - (Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) +
              (Δ₃.parts.card : ℤ))) := by ring
    _ = algebraMap ℂ R (centerStructureConst Δ₁ Δ₂ Δ₃) *
          zPow R (-(d : ℤ) + (Δ₃.parts.card : ℤ)) := by rw [hz]

/-- Normalized degree-$d$ cut-and-join operators commute pairwise. -/
theorem commute_normalizedCutAndJoinDegOp {d : ℕ} (Δ₁ Δ₂ : d.Partition) :
    Commute (normalizedCutAndJoinDegOp R Δ₁) (normalizedCutAndJoinDegOp R Δ₂) := by
  change normalizedCutAndJoinDegOp R Δ₁ * normalizedCutAndJoinDegOp R Δ₂ =
    normalizedCutAndJoinDegOp R Δ₂ * normalizedCutAndJoinDegOp R Δ₁
  rw [normalizedCutAndJoinDegOp_mul, normalizedCutAndJoinDegOp_mul]
  exact Finset.sum_congr rfl fun Δ₃ _ ↦ by rw [centerStructureConst_comm Δ₁ Δ₂ Δ₃]

private noncomputable def centerToDegEndAlgHom (d : ℕ) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) →ₐ[ℂ]
      Module.End R (WeightedTimePoly R d) :=
  let φ := (centralClassSumBasis ℂ d).constr ℂ (normalizedCutAndJoinDegOp R (d := d))
  AlgHom.ofLinearMap φ
    (by
      dsimp only [φ]
      rw [← centralClassSum_ones ℂ d, ← centralClassSumBasis_apply,
        Module.Basis.constr_basis, normalizedCutAndJoinDegOp_ones])
    (fun x y ↦ by
      have hbasis : ∀ Δ : d.Partition,
          φ (centralClassSumBasis ℂ d Δ) = normalizedCutAndJoinDegOp R Δ :=
        Module.Basis.constr_basis (centralClassSumBasis ℂ d) ℂ _
      conv_lhs => rw [← (centralClassSumBasis ℂ d).sum_repr x,
        ← (centralClassSumBasis ℂ d).sum_repr y]
      conv_rhs => rw [← (centralClassSumBasis ℂ d).sum_repr x,
        ← (centralClassSumBasis ℂ d).sum_repr y]
      rw [Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun Δ₁ _ ↦ ?_
      rw [Finset.mul_sum, map_sum, map_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Δ₂ _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul, map_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hbasis, hbasis,
        centralClassSumBasis_apply, centralClassSumBasis_apply,
        centralClassSum_mul_eq_sum_centerStructureConst, map_sum, normalizedCutAndJoinDegOp_mul]
      congr 1
      exact Finset.sum_congr rfl fun Δ₃ _ ↦ by
        rw [map_smul, ← centralClassSumBasis_apply, hbasis, IsScalarTower.algebraMap_smul])

private theorem centerToDegEndAlgHom_centralClassSum {d : ℕ} (Δ : d.Partition) :
    centerToDegEndAlgHom R d (centralClassSum ℂ Δ) = normalizedCutAndJoinDegOp R Δ := by
  change (centralClassSumBasis ℂ d).constr ℂ (normalizedCutAndJoinDegOp R (d := d))
      (centralClassSum ℂ Δ) = _
  rw [← centralClassSumBasis_apply, Module.Basis.constr_basis]

private theorem centerToDegEndAlgHom_range (d : ℕ) :
    (centerToDegEndAlgHom R d).range =
      Algebra.adjoin ℂ (Set.range (normalizedCutAndJoinDegOp R (d := d))) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · intro a ha
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range (centerToDegEndAlgHom R d)).mp ha
    change (centerToDegEndAlgHom R d).toLinearMap z ∈ _
    rw [← (centralClassSumBasis ℂ d).sum_repr z, map_sum]
    refine Subalgebra.sum_mem _ fun Δ _ ↦ ?_
    rw [LinearMap.map_smul]
    change _ • centerToDegEndAlgHom R d (centralClassSumBasis ℂ d Δ) ∈ _
    rw [centralClassSumBasis_apply, centerToDegEndAlgHom_centralClassSum]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self Δ)) _
  · intro _ hmem
    obtain ⟨Δ, rfl⟩ := hmem
    exact (AlgHom.mem_range (centerToDegEndAlgHom R d)).mpr
      ⟨centralClassSum ℂ Δ, centerToDegEndAlgHom_centralClassSum R Δ⟩

private theorem adjoin_normalizedCutAndJoinDegOp_mul_comm (d : ℕ)
    (a b : Algebra.adjoin ℂ (Set.range (normalizedCutAndJoinDegOp R (d := d)))) :
    a * b = b * a := by
  have ha : a.1 ∈ (centerToDegEndAlgHom R d).range := by rw [centerToDegEndAlgHom_range]; exact a.2
  have hb : b.1 ∈ (centerToDegEndAlgHom R d).range := by rw [centerToDegEndAlgHom_range]; exact b.2
  obtain ⟨x, hx⟩ := (AlgHom.mem_range (centerToDegEndAlgHom R d)).mp ha
  obtain ⟨y, hy⟩ := (AlgHom.mem_range (centerToDegEndAlgHom R d)).mp hb
  refine Subtype.ext ?_
  change a.1 * b.1 = b.1 * a.1
  rw [← hx, ← hy, ← map_mul, mul_comm x y, map_mul]

private theorem centerToDegEndAlgHom_injective_of_injective {S : Type*} [CommRing S] [Algebra ℚ S]
    [Algebra ℂ S] [Algebra (LaurentPolynomial ℂ) S] (hinj : Function.Injective (algebraMap ℂ S))
    (d : ℕ) : Function.Injective (centerToDegEndAlgHom S d) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  let c := (centralClassSumBasis ℂ d).repr z
  have hscalar : ∀ lam : d.Partition, ∑ Δ : d.Partition, c Δ * normalizedChar lam Δ = 0 :=
    fun lam ↦ by
      let P : WeightedTimePoly S d :=
        ⟨genusExpandedSchur S lam, genusExpandedSchur_mem_weightedTimePoly S lam⟩
      have heval := congrArg (fun T : Module.End S (WeightedTimePoly S d) ↦ (T P).1) hz
      change ((((centerToDegEndAlgHom S d).toLinearMap z) P) : MvPolynomial ℕ+ S) = 0 at heval
      rw [← (centralClassSumBasis ℂ d).sum_repr z, map_sum, LinearMap.sum_apply,
        Submodule.coe_sum] at heval
      have hterm : ∀ Δ : d.Partition,
          ((((centerToDegEndAlgHom S d).toLinearMap (c Δ • centralClassSumBasis ℂ d Δ)) P) :
            MvPolynomial ℕ+ S) =
            (c Δ * normalizedChar lam Δ) • genusExpandedSchur S lam := fun Δ ↦ by
        rw [LinearMap.map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower]
        change _ • ((centerToDegEndAlgHom S d (centralClassSumBasis ℂ d Δ) P) :
          MvPolynomial ℕ+ S) = _
        rw [centralClassSumBasis_apply, centerToDegEndAlgHom_centralClassSum,
          coe_normalizedCutAndJoinDegOp_apply]
        dsimp only [P]
        rw [normalizedCutAndJoinOp_genusExpandedSchur, IsScalarTower.algebraMap_smul, smul_smul]
      dsimp only [c] at hterm
      simp_rw [hterm, ← Finset.sum_smul] at heval
      exact (smul_genusExpandedSchur_eq_zero_iff_of_injective hinj lam _).mp heval
  refine (centralClassSumBasis ℂ d).repr.injective ?_
  rw [map_zero]; ext Δ₀; rw [Finsupp.zero_apply]
  have horth : (∑ lam : d.Partition, ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
      (∑ Δ : d.Partition, c Δ * normalizedChar lam Δ) * normalizedChar lam Δ₀) = 0 := by
    simp_rw [hscalar, mul_zero, zero_mul, Finset.sum_const_zero]
  have hswap : (∑ lam : d.Partition, ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
        (∑ Δ : d.Partition, c Δ * normalizedChar lam Δ) * normalizedChar lam Δ₀) =
      ∑ Δ : d.Partition, c Δ * (∑ lam : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
          normalizedChar lam Δ * normalizedChar lam Δ₀) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap] at horth
  simp only [sum_irrepDim_sq_div_mul_normalizedChar, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at horth
  exact (mul_eq_zero.mp horth).resolve_right (div_ne_zero
    (Nat.cast_ne_zero.mpr (conjClassCard_ne_zero Δ₀)) (Nat.cast_ne_zero.mpr d.factorial_ne_zero))

private noncomputable def adjoinCenterAlgEquivOfInjective {S : Type*} [CommRing S] [Algebra ℚ S]
    [Algebra ℂ S] [Algebra (LaurentPolynomial ℂ) S] (hinj : Function.Injective (algebraMap ℂ S))
    (d : ℕ) :
    Algebra.adjoin ℂ (Set.range (normalizedCutAndJoinDegOp S (d := d))) ≃ₐ[ℂ]
      Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :=
  ((AlgEquiv.ofInjective (centerToDegEndAlgHom S d)
      (centerToDegEndAlgHom_injective_of_injective hinj d)).trans
    (Subalgebra.equivOfEq _ _ (centerToDegEndAlgHom_range S d))).symm

/-- The $\mathbb{C}$-subalgebra $\mathcal{W}_d$ of
`Module.End (LaurentPolynomial ℂ) (WeightedTimePoly (LaurentPolynomial ℂ) d)` generated by the
normalized degree-$d$ cut-and-join operators $\hat{W}(\Delta, z)|_d$ ($\Delta \vdash d$). -/
noncomputable def cutAndJoinSubalgebra (d : ℕ) :
    Subalgebra ℂ (Module.End (LaurentPolynomial ℂ) (WeightedTimePoly (LaurentPolynomial ℂ) d)) :=
  Algebra.adjoin ℂ (Set.range (normalizedCutAndJoinDegOp (LaurentPolynomial ℂ) (d := d)))

/-- Definitional expansion of `cutAndJoinSubalgebra`. -/
theorem cutAndJoinSubalgebra_def (d : ℕ) :
    cutAndJoinSubalgebra d =
      Algebra.adjoin ℂ (Set.range (normalizedCutAndJoinDegOp (LaurentPolynomial ℂ) (d := d))) := by
  rfl

/-- Every normalized degree-$d$ cut-and-join operator belongs to `cutAndJoinSubalgebra d`. -/
theorem normalizedCutAndJoinDegOp_mem_cutAndJoinSubalgebra (d : ℕ) (Δ : d.Partition) :
    normalizedCutAndJoinDegOp (LaurentPolynomial ℂ) Δ ∈ cutAndJoinSubalgebra d :=
  Algebra.subset_adjoin (Set.mem_range_self Δ)

/-- Multiplication in `cutAndJoinSubalgebra d` is commutative. -/
theorem cutAndJoinSubalgebra_mul_comm (d : ℕ) (a b : cutAndJoinSubalgebra d) : a * b = b * a :=
  adjoin_normalizedCutAndJoinDegOp_mul_comm (LaurentPolynomial ℂ) d a b

/-- Commutative ring structure on `cutAndJoinSubalgebra d`. -/
noncomputable instance instCommRingCutAndJoinSubalgebra (d : ℕ) :
    CommRing (cutAndJoinSubalgebra d) :=
  { (inferInstance : Ring (cutAndJoinSubalgebra d)) with
    mul_comm := cutAndJoinSubalgebra_mul_comm d }

/-- **Center algebra isomorphism over $\mathbb{C}[z, z^{-1}]$**: the $\mathbb{C}$-subalgebra
$\mathcal{W}_d$ generated by normalized degree-$d$ cut-and-join operators is isomorphic as a
$\mathbb{C}$-algebra to the center $Z(\mathbb{C}[S_d])$, mapping $\hat{W}(\Delta, z)|_d \mapsto
C_\Delta$. -/
noncomputable def cutAndJoinCenterAlgEquiv (d : ℕ) :
    cutAndJoinSubalgebra d ≃ₐ[ℂ] Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :=
  adjoinCenterAlgEquivOfInjective
    (fun _ _ hxy ↦ by
      simpa [← LaurentPolynomial.C_eq_algebraMap] using
        congrArg (laurentEvalAlgHom one_ne_zero) hxy) d

@[simp, grind =]
theorem cutAndJoinCenterAlgEquiv_symm_centralClassSum {d : ℕ} (Δ : d.Partition) :
    (cutAndJoinCenterAlgEquiv d).symm (centralClassSum ℂ Δ) =
      ⟨normalizedCutAndJoinDegOp (LaurentPolynomial ℂ) Δ,
        normalizedCutAndJoinDegOp_mem_cutAndJoinSubalgebra d Δ⟩ :=
  Subtype.ext (centerToDegEndAlgHom_centralClassSum (LaurentPolynomial ℂ) Δ)

@[simp, grind =]
theorem cutAndJoinCenterAlgEquiv_normalizedCutAndJoinDegOp {d : ℕ} (Δ : d.Partition) :
    cutAndJoinCenterAlgEquiv d
        ⟨normalizedCutAndJoinDegOp (LaurentPolynomial ℂ) Δ,
          normalizedCutAndJoinDegOp_mem_cutAndJoinSubalgebra d Δ⟩ =
      centralClassSum ℂ Δ := by
  rw [← cutAndJoinCenterAlgEquiv_symm_centralClassSum, AlgEquiv.apply_symm_apply]

/-! ### Complex-scalar specialization (`z ∈ ℂ`, `z ≠ 0`) -/

/-- Complex-specialized genus-expanded cut-and-join operator $W(\Delta, z) \in
\mathrm{End}_{\mathbb{C}}(\mathbb{C}[p_1, p_2, \dots])$ for any fixed nonzero $z \in \mathbb{C}$. -/
noncomputable def cutAndJoinScalarOp {z : ℂ} (hz : z ≠ 0) {d : ℕ} (Δ : d.Partition) :
    Module.End ℂ (MvPolynomial ℕ+ ℂ) :=
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  cutAndJoinOp ℂ Δ

/-- Explicit expansion of `cutAndJoinScalarOp hz Δ` with complex powers $z^m$. -/
theorem cutAndJoinScalarOp_def {z : ℂ} (hz : z ≠ 0) {d : ℕ} (Δ : d.Partition) :
    cutAndJoinScalarOp hz Δ =
      ∑ Γ : d.Partition, ∑ Γ' : d.Partition,
        ((((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
            hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ, Γ]) ![Γ', Δ, Γ]) *
          z ^ ((d : ℤ) + (Γ'.parts.card : ℤ) - (Δ.parts.card : ℤ) - (Γ.parts.card : ℤ))) •
          (Algebra.lsmul ℂ ℂ (MvPolynomial ℕ+ ℂ) (timeMonomial ℂ Γ) * timePDeriv ℂ Γ') := by
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  change cutAndJoinOp ℂ Δ = _; rw [cutAndJoinOp_def]
  refine Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Γ' _ ↦ ?_
  congr 1; change _ * laurentEvalAlgHom hz (LaurentPolynomial.T _) = _
  rw [laurentEvalAlgHom_T]; rfl

/-- Complex-specialized normalized cut-and-join operator $\hat{W}(\Delta, z) =
z^{-d + \ell(\Delta)} W(\Delta, z)$ on $\mathbb{C}[p_1, p_2, \dots]$ for $z \ne 0$. -/
noncomputable def normalizedCutAndJoinScalarOp {z : ℂ} (hz : z ≠ 0) {d : ℕ} (Δ : d.Partition) :
    Module.End ℂ (MvPolynomial ℕ+ ℂ) :=
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  normalizedCutAndJoinOp ℂ Δ

/-- Scaling expansion of `normalizedCutAndJoinScalarOp`. -/
theorem normalizedCutAndJoinScalarOp_def {z : ℂ} (hz : z ≠ 0) {d : ℕ} (Δ : d.Partition) :
    normalizedCutAndJoinScalarOp hz Δ =
      z ^ (-(d : ℤ) + (Δ.parts.card : ℤ)) • cutAndJoinScalarOp hz Δ := by
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  change (laurentEvalAlgHom hz (LaurentPolynomial.T _)) • cutAndJoinOp ℂ Δ = _
  rw [laurentEvalAlgHom_T]; rfl

/-- Degree-$d$ restriction of `cutAndJoinScalarOp hz Δ` on `WeightedTimePoly ℂ d`. -/
noncomputable def cutAndJoinScalarDegOp {z : ℂ} (hz : z ≠ 0) {d : ℕ} (Δ : d.Partition) :
    Module.End ℂ (WeightedTimePoly ℂ d) :=
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  cutAndJoinDegOp ℂ Δ

/-- Degree-$d$ restriction of `normalizedCutAndJoinScalarOp hz Δ` on `WeightedTimePoly ℂ d`. -/
noncomputable def normalizedCutAndJoinScalarDegOp {z : ℂ} (hz : z ≠ 0) {d : ℕ} (Δ : d.Partition) :
    Module.End ℂ (WeightedTimePoly ℂ d) :=
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  normalizedCutAndJoinDegOp ℂ Δ

@[simp, grind =]
theorem coe_normalizedCutAndJoinScalarDegOp_apply {z : ℂ} (hz : z ≠ 0) {d : ℕ} (Δ : d.Partition)
    (f : WeightedTimePoly ℂ d) :
    (normalizedCutAndJoinScalarDegOp hz Δ f : MvPolynomial ℕ+ ℂ) =
      normalizedCutAndJoinScalarOp hz Δ f.1 := by rfl

/-- The $\mathbb{C}$-subalgebra $\mathcal{W}_d(z) \subseteq
\mathrm{End}_{\mathbb{C}}(\mathrm{WeightedTimePoly}(\mathbb{C}, d))$ generated by the complex
normalized cut-and-join operators at any fixed $z \in \mathbb{C}^\times$. -/
noncomputable def cutAndJoinScalarSubalgebra (d : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Subalgebra ℂ (Module.End ℂ (WeightedTimePoly ℂ d)) :=
  Algebra.adjoin ℂ (Set.range (normalizedCutAndJoinScalarDegOp hz (d := d)))

/-- Definitional expansion of `cutAndJoinScalarSubalgebra`. -/
theorem cutAndJoinScalarSubalgebra_def (d : ℕ) {z : ℂ} (hz : z ≠ 0) :
    cutAndJoinScalarSubalgebra d hz =
      Algebra.adjoin ℂ (Set.range (normalizedCutAndJoinScalarDegOp hz (d := d))) := by rfl

/-- Every normalized scalar cut-and-join operator belongs to `cutAndJoinScalarSubalgebra d hz`. -/
theorem normalizedCutAndJoinScalarDegOp_mem_cutAndJoinScalarSubalgebra (d : ℕ) {z : ℂ}
    (hz : z ≠ 0) (Δ : d.Partition) :
    normalizedCutAndJoinScalarDegOp hz Δ ∈ cutAndJoinScalarSubalgebra d hz :=
  Algebra.subset_adjoin (Set.mem_range_self Δ)

/-- Multiplication in `cutAndJoinScalarSubalgebra d hz` is commutative. -/
theorem cutAndJoinScalarSubalgebra_mul_comm (d : ℕ) {z : ℂ} (hz : z ≠ 0)
    (a b : cutAndJoinScalarSubalgebra d hz) : a * b = b * a := by
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  exact adjoin_normalizedCutAndJoinDegOp_mul_comm ℂ d a b

/-- Commutative ring structure on `cutAndJoinScalarSubalgebra d hz`. -/
noncomputable instance instCommRingCutAndJoinScalarSubalgebra (d : ℕ) {z : ℂ} (hz : z ≠ 0) :
    CommRing (cutAndJoinScalarSubalgebra d hz) :=
  { (inferInstance : Ring (cutAndJoinScalarSubalgebra d hz)) with
    mul_comm := cutAndJoinScalarSubalgebra_mul_comm d hz }

/-- **Center algebra isomorphism at any nonzero complex specialization $z \in \mathbb{C}^\times$**:
`cutAndJoinScalarSubalgebra d hz` is isomorphic as a $\mathbb{C}$-algebra to $Z(\mathbb{C}[S_d])$,
sending $\hat{W}(\Delta, z)|_d \mapsto C_\Delta$. -/
noncomputable def cutAndJoinScalarCenterAlgEquiv (d : ℕ) {z : ℂ} (hz : z ≠ 0) :
    cutAndJoinScalarSubalgebra d hz ≃ₐ[ℂ]
      Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :=
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  adjoinCenterAlgEquivOfInjective Function.injective_id d

@[simp, grind =]
theorem cutAndJoinScalarCenterAlgEquiv_symm_centralClassSum {d : ℕ} {z : ℂ} (hz : z ≠ 0)
    (Δ : d.Partition) :
    (cutAndJoinScalarCenterAlgEquiv d hz).symm (centralClassSum ℂ Δ) =
      ⟨normalizedCutAndJoinScalarDegOp hz Δ,
        normalizedCutAndJoinScalarDegOp_mem_cutAndJoinScalarSubalgebra d hz Δ⟩ := by
  let _ : Algebra (LaurentPolynomial ℂ) ℂ := (laurentEvalAlgHom hz).toRingHom.toAlgebra
  exact Subtype.ext (centerToDegEndAlgHom_centralClassSum ℂ Δ)

@[simp, grind =]
theorem cutAndJoinScalarCenterAlgEquiv_normalizedCutAndJoinScalarDegOp {d : ℕ} {z : ℂ}
    (hz : z ≠ 0) (Δ : d.Partition) :
    cutAndJoinScalarCenterAlgEquiv d hz
        ⟨normalizedCutAndJoinScalarDegOp hz Δ,
          normalizedCutAndJoinScalarDegOp_mem_cutAndJoinScalarSubalgebra d hz Δ⟩ =
      centralClassSum ℂ Δ := by
  rw [← cutAndJoinScalarCenterAlgEquiv_symm_centralClassSum, AlgEquiv.apply_symm_apply]

end CenterIsomorphism

end Papers.arxiv_1511_00823
