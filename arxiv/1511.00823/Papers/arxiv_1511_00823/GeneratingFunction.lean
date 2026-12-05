module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Zheng, "Genus Expanded Cut-and-Join
   operators and generalized Hurwtiz numbers", arXiv:1511.00823 (v5),
   https://arxiv.org/abs/1511.00823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Papers.arxiv_1511_00823.CutAndJoin

import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Hurwitz Generating Functions, Differential Equations, and Exponential Formulas

This module formalizes the generating functions of generalized Hurwitz numbers, their character
expansions, special initial values, differential equations with respect to genus-expanded
cut-and-join operators, exponential solution formulas, and the low-degree explicit expansion under
standard Lean axioms, corresponding to Theorem B and Section 4 of Quan Zheng's paper
(`arXiv:1511.00823v5`).

For target genus $g \ge 0$, degree $d \ge 0$, primary branch profiles $\Delta_1, \dots, \Delta_n
\vdash d$, and $k$ auxiliary families of time variables $p^{(1)}, \dots, p^{(k)}$, we construct the
generating series $\Phi_g\{z | (u_1, \Delta_1), \dots, (u_n, \Delta_n) | p^{(1)}, \dots, p^{(k)},
p\}$ as a formal multivariate power series in $u_1, \dots, u_n$ over `GenCoeff k`. We establish the
Burnside--Frobenius--Mednykh character expansion, the hook and Cauchy--Littlewood initial values at
$g = 0$ ($k = 0, 1$), the lost-genus gluing identities, the evolutionary differential system
$\partial_{u_i} \Phi_g = W(\Delta_i, z) \Phi_g$, the exponential operator representation, the
classical simple and double Hurwitz generating functions, and the degree-$3$ explicit expansion at
$\Delta = (2, 1)$.

## Main declarations

* `Papers.arxiv_1511_00823.AuxTimeCoeff`, `Papers.arxiv_1511_00823.GenCoeff`,
  `Papers.arxiv_1511_00823.auxZeroEquiv`, `Papers.arxiv_1511_00823.genCoeffZeroAlgEquiv`,
  `Papers.arxiv_1511_00823.auxTimeMonomial`,
  `Papers.arxiv_1511_00823.auxGenusExpandedSchur`:
  auxiliary time-variable coefficient rings, canonical $k = 0$ equivalences, auxiliary monomials
  $p_{\Gamma_i}^{(i)}$, and auxiliary genus-expanded Schur functions $S_\lambda\{p^{(i)}, z\}$.
* `Papers.arxiv_1511_00823.genBranchTuple`,
  `Papers.arxiv_1511_00823.hurwitzEulerDefect_genBranchTuple`,
  `Papers.arxiv_1511_00823.hurwitzGenus_genBranchTuple_formula`,
  `Papers.arxiv_1511_00823.hurwitzGenFun`,
  `Papers.arxiv_1511_00823.coeff_hurwitzGenFun`,
  `Papers.arxiv_1511_00823.coeff_hurwitzGenFun_eq_sum_normalizedChar`,
  `Papers.arxiv_1511_00823.hurwitzInitialVal`,
  `Papers.arxiv_1511_00823.constantCoeff_hurwitzGenFun`,
  `Papers.arxiv_1511_00823.hurwitzInitialVal_mem_weightedTimePoly`:
  branch-profile tuples, Riemann--Hurwitz exponent formula, generating series $\Phi_g$, its
  character expansion, and initial value $\Phi_g\{z || p^{(1)}, \dots, p^{(k)}, p\}$.
* `Papers.arxiv_1511_00823.hurwitzInitialVal_zero_zero_eq_sum_normalizedChar`,
  `Papers.arxiv_1511_00823.hurwitzInitialVal_zero_zero_eq_sum_genusExpandedSchur`,
  `Papers.arxiv_1511_00823.hurwitzInitialVal_zero_zero_eq_monomial`,
  `Papers.arxiv_1511_00823.hurwitzInitialVal_zero_one_eq_sum_normalizedChar`,
  `Papers.arxiv_1511_00823.hurwitzInitialVal_zero_one_eq_sum_genusExpandedSchur_mul`,
  `Papers.arxiv_1511_00823.hurwitzInitialVal_zero_one_eq_cauchyLittlewood`:
  genus-expanded hook and Cauchy--Littlewood initial-value identities.
* `Papers.arxiv_1511_00823.hurwitzGenus_step_eq`,
  `Papers.arxiv_1511_00823.hurwitzEulerDefect_step_sub`,
  `Papers.arxiv_1511_00823.pderiv_hurwitzGenFun`:
  symplectic-cutting genus-loss formulas and the differential equation
  $\partial_{u_i} \Phi_g = W(\Delta_i, z) \Phi_g$.
* `Papers.arxiv_1511_00823.hurwitzGenFun_eq_prod_expSeriesOp`,
  `Papers.arxiv_1511_00823.hurwitzGenFun_zero_zero_eq_prod_expSeriesOp`,
  `Papers.arxiv_1511_00823.hurwitzGenFun_zero_one_eq_prod_expSeriesOp`,
  `Papers.arxiv_1511_00823.simpleBranchPartition`,
  `Papers.arxiv_1511_00823.hurwitzGenFun_simple_single`,
  `Papers.arxiv_1511_00823.hurwitzGenFun_simple_double`:
  exponential operator solution formulas and simple / double Hurwitz generating functions.
* `Papers.arxiv_1511_00823.coeff_zero_hurwitzGenFun_three_singletonSecondRow`,
  `Papers.arxiv_1511_00823.coeff_one_hurwitzGenFun_three_singletonSecondRow`,
  `Papers.arxiv_1511_00823.coeff_two_hurwitzGenFun_three_singletonSecondRow`,
  `Papers.arxiv_1511_00823.coeff_three_hurwitzGenFun_three_singletonSecondRow`,
  `Papers.arxiv_1511_00823.trunc_four_hurwitzGenFun_three_singletonSecondRow`:
  degree-$3$, $\Delta = (2, 1)$ Taylor coefficients and degree-$< 4$ truncation expansion.

## Source correspondence

Source file: `main.tex` (`arXiv:1511.00823v5`, lines 142--160 and Section 4, lines 413--543):

* Eq. (4) and Eq. (28) (lines 144--151, 416--423): `AuxTimeCoeff`, `GenCoeff`, `auxTimeMonomial`,
  `genBranchTuple`, `hurwitzGenFun`, `coeff_hurwitzGenFun`,
  `coeff_hurwitzGenFun_eq_sum_normalizedChar` (restoring the explicit $\sum_{\lambda \vdash d}$).
* Eq. (29) (lines 426--428): `hurwitzEulerDefect_genBranchTuple`,
  `two_mul_hurwitzGenus_genBranchTuple_sub_two`, `hurwitzGenus_genBranchTuple_formula`.
* Eq. (30)--Eq. (31) and Remark 4.1 (lines 431--442): `hurwitzInitialVal`,
  `hurwitzInitialVal_zero_zero_eq_*`, `hurwitzInitialVal_zero_one_eq_*`.
* Theorem B (Eq. (5)), Theorem 4.2 (Eq. (32)--Eq. (34)), Fact (3), and Remark 4.3 (Eq. (35))
  (lines 153--157, 445--503): `hurwitzGenus_step_eq`, `hurwitzEulerDefect_step_sub`,
  `two_mul_hurwitzGenus_step_sub`, `pderiv_hurwitzGenFun`.
* Corollary 4.4, Eq. (36)--Eq. (38) (lines 507--528): `hurwitzGenFun_eq_prod_expSeriesOp`,
  `hurwitzGenFun_zero_zero_eq_prod_expSeriesOp`, `hurwitzGenFun_zero_one_eq_prod_expSeriesOp`,
  `simpleBranchPartition`, `hurwitzGenFun_simple_single`, `hurwitzGenFun_simple_double`.
* Example 4.5 (lines 530--543): `coeff_*_hurwitzGenFun_three_singletonSecondRow`,
  `trunc_four_hurwitzGenFun_three_singletonSecondRow`, and their `genCoeffZeroAlgEquiv` images.

## Formalization notes

* **Omitted outer summation $\sum_{\lambda \vdash d}$ in Eq. (4) and Eq. (28)
  (`main.tex:144--151, 416--423`)**: Both character-expansion displays omit $\sum_{\lambda}$, which
  is restored explicitly in `coeff_hurwitzGenFun_eq_sum_normalizedChar`.
* **Simple-branching convention $d \ge 2$ in Corollary 4.4, Eq. (37)--Eq. (38)
  (`main.tex:519--528`)**: The transposition partition $(2, 1^{d - 2}) \vdash d$ requires $d \ge 2$,
  recorded explicitly via `simpleBranchPartition` in `hurwitzGenFun_simple_single` and
  `hurwitzGenFun_simple_double`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1511_00823

/-! ### Section 1: Auxiliary time-variable coefficient rings and monomials -/

section AuxTimeCoeffAndSchur

/-- The auxiliary time-variable coefficient ring
$\mathbb{C}[z, z^{-1}][p^{(1)}, \dots, p^{(k)}]$ carrying $k$ auxiliary families of time
variables $p_r^{(i)}$ ($i \in \mathrm{Fin}\, k$, $r \in \mathbb{N}_+$). -/
abbrev AuxTimeCoeff (k : ℕ) : Type :=
  MvPolynomial (Fin k × ℕ+) (LaurentPolynomial ℂ)

/-- The polynomial ring $\mathbb{C}[z, z^{-1}][p^{(1)}, \dots, p^{(k)}][p_1, p_2, \dots]$
serving as the coefficient ring of the Hurwitz generating function $\Phi_g$. -/
abbrev GenCoeff (k : ℕ) : Type :=
  MvPolynomial ℕ+ (AuxTimeCoeff k)

private theorem algebraMap_rat_eq_complex (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    (q : ℚ) : algebraMap ℚ R q = algebraMap ℂ R (q : ℂ) :=
  DFunLike.congr_fun
    ((inferInstance : Subsingleton (ℚ →+* R)).elim (algebraMap ℚ R)
      ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))) q

private theorem algebraMap_laurent_complex (k : ℕ) (c : ℂ) :
    algebraMap (LaurentPolynomial ℂ) (AuxTimeCoeff k) (algebraMap ℂ (LaurentPolynomial ℂ) c) =
      algebraMap ℂ (AuxTimeCoeff k) c := rfl

private theorem algebraMap_laurent_zPow (k : ℕ) (m : ℤ) :
    algebraMap (LaurentPolynomial ℂ) (AuxTimeCoeff k) (zPow (LaurentPolynomial ℂ) m) =
      zPow (AuxTimeCoeff k) m := rfl

private theorem algebraMap_aux_smul (k : ℕ) (a : AuxTimeCoeff k) (p : GenCoeff k) :
    MvPolynomial.C a * p = a • p :=
  (Algebra.smul_def a p).symm

/-- Canonical $\mathbb{C}[z, z^{-1}]$-algebra equivalence identifying `AuxTimeCoeff 0` with
`LaurentPolynomial ℂ`. -/
noncomputable def auxZeroEquiv :
    AuxTimeCoeff 0 ≃ₐ[LaurentPolynomial ℂ] LaurentPolynomial ℂ :=
  MvPolynomial.isEmptyAlgEquiv (LaurentPolynomial ℂ) (Fin 0 × ℕ+)

/-- Canonical $\mathbb{C}[z, z^{-1}]$-algebra equivalence identifying `GenCoeff 0` (no auxiliary
time variables) with `MvPolynomial ℕ+ (LaurentPolynomial ℂ)`. -/
noncomputable def genCoeffZeroAlgEquiv :
    GenCoeff 0 ≃ₐ[LaurentPolynomial ℂ] MvPolynomial ℕ+ (LaurentPolynomial ℂ) :=
  MvPolynomial.mapAlgEquiv ℕ+ auxZeroEquiv

@[simp]
theorem auxZeroEquiv_zPow (m : ℤ) :
    auxZeroEquiv (zPow (AuxTimeCoeff 0) m) = zPow (LaurentPolynomial ℂ) m := by
  rw [zPow_def, zPow_def, auxZeroEquiv.commutes]

/-- `auxZeroEquiv` preserves embedded complex scalars. -/
theorem auxZeroEquiv_algebraMap_complex (c : ℂ) :
    auxZeroEquiv (algebraMap ℂ (AuxTimeCoeff 0) c) = algebraMap ℂ (LaurentPolynomial ℂ) c := by
  rw [← algebraMap_laurent_complex 0 c, auxZeroEquiv.commutes]; rfl

@[simp]
theorem genCoeffZeroAlgEquiv_X (r : ℕ+) :
    genCoeffZeroAlgEquiv (MvPolynomial.X r) = MvPolynomial.X r := by
  rw [genCoeffZeroAlgEquiv, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_X]

@[simp]
theorem genCoeffZeroAlgEquiv_timeMonomial {d : ℕ} (Γ : d.Partition) :
    genCoeffZeroAlgEquiv (timeMonomial (AuxTimeCoeff 0) Γ) =
      timeMonomial (LaurentPolynomial ℂ) Γ := by
  rw [genCoeffZeroAlgEquiv, MvPolynomial.mapAlgEquiv_apply, map_timeMonomial]

theorem genCoeffZeroAlgEquiv_smul_aux (a : AuxTimeCoeff 0) (p : GenCoeff 0) :
    genCoeffZeroAlgEquiv (a • p) = auxZeroEquiv a • genCoeffZeroAlgEquiv p := by
  rw [genCoeffZeroAlgEquiv, MvPolynomial.mapAlgEquiv_apply, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  rfl

private theorem genCoeffZeroAlgEquiv_smul_zPow (c : ℂ) (m : ℤ) (p : GenCoeff 0) :
    genCoeffZeroAlgEquiv ((algebraMap ℂ (AuxTimeCoeff 0) c * zPow (AuxTimeCoeff 0) m) • p) =
      (algebraMap ℂ (LaurentPolynomial ℂ) c * zPow (LaurentPolynomial ℂ) m) •
        genCoeffZeroAlgEquiv p := by
  rw [genCoeffZeroAlgEquiv_smul_aux, map_mul, auxZeroEquiv_algebraMap_complex, auxZeroEquiv_zPow]

@[simp]
theorem genCoeffZeroAlgEquiv_genusExpandedSchur {d : ℕ} (lam : d.Partition) :
    genCoeffZeroAlgEquiv (genusExpandedSchur (AuxTimeCoeff 0) lam) =
      genusExpandedSchur (LaurentPolynomial ℂ) lam := by
  rw [genusExpandedSchur_def, genusExpandedSchur_def, map_sum]
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  rw [genCoeffZeroAlgEquiv_smul_aux, genCoeffZeroAlgEquiv_timeMonomial, map_mul,
    auxZeroEquiv_zPow, auxZeroEquiv_algebraMap_complex]

private theorem pmap_pnat_map_val (u : List ℕ) (hu : ∀ r ∈ u, 0 < r) :
    (u.pmap (fun r hr ↦ (⟨r, hr⟩ : ℕ+)) hu).map PNat.val = u := by
  induction u with
  | nil => rfl
  | cons r rs ih => exact congrArg (r :: ·) (ih _)

theorem genCoeffZeroAlgEquiv_cutAndJoinOp {d : ℕ} (Δ : d.Partition) (f : GenCoeff 0) :
    genCoeffZeroAlgEquiv (cutAndJoinOp (AuxTimeCoeff 0) Δ f) =
      cutAndJoinOp (LaurentPolynomial ℂ) Δ (genCoeffZeroAlgEquiv f) := by
  have hbasis : ∀ s : ℕ+ →₀ ℕ, ∀ a : AuxTimeCoeff 0,
      genCoeffZeroAlgEquiv (cutAndJoinOp (AuxTimeCoeff 0) Δ (MvPolynomial.monomial s a)) =
        cutAndJoinOp (LaurentPolynomial ℂ) Δ
          (genCoeffZeroAlgEquiv (MvPolynomial.monomial s a)) := fun s a ↦ by
    rw [cutAndJoinOp_apply, cutAndJoinOp_apply]; simp_rw [map_sum]
    refine Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Γ' _ ↦ ?_
    rw [genCoeffZeroAlgEquiv_smul_aux]
    simp only [map_mul, auxZeroEquiv_algebraMap_complex, auxZeroEquiv_zPow,
      genCoeffZeroAlgEquiv_timeMonomial]
    congr 2
    set l : List ℕ+ := (Γ'.parts.sort (· ≥ ·)).pmap
      (fun r hr ↦ (⟨r, hr⟩ : ℕ+)) (fun _ hr ↦ Γ'.parts_pos (by simpa using hr))
    have hl : (l.map PNat.val : Multiset ℕ) = Γ'.parts :=
      (congrArg ((↑) : List ℕ → Multiset ℕ) (pmap_pnat_map_val _ _)).trans (Multiset.sort_eq _ _)
    rw [timePDeriv_eq_of_map_val_eq (AuxTimeCoeff 0) Γ' l hl,
      timePDeriv_eq_of_map_val_eq (LaurentPolynomial ℂ) Γ' l hl,
      LinearMap.smul_apply, LinearMap.smul_apply, genCoeffZeroAlgEquiv_smul_aux,
      algebraMap_rat_eq_complex (AuxTimeCoeff 0),
      algebraMap_rat_eq_complex (LaurentPolynomial ℂ), auxZeroEquiv_algebraMap_complex]
    congr 1
    have hp : ∀ (u : List ℕ+) (p : GenCoeff 0),
        genCoeffZeroAlgEquiv
            ((u.map fun k ↦ (MvPolynomial.pderiv (R := AuxTimeCoeff 0) k).toLinearMap).prod p) =
          (u.map fun k ↦ (MvPolynomial.pderiv (R := LaurentPolynomial ℂ) k).toLinearMap).prod
            (genCoeffZeroAlgEquiv p) := fun u ↦ by
      induction u with
      | nil => intro p; rfl
      | cons k u ih =>
        intro p
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        change genCoeffZeroAlgEquiv (MvPolynomial.pderiv k _) = MvPolynomial.pderiv k _
        rw [genCoeffZeroAlgEquiv, MvPolynomial.mapAlgEquiv_apply, ← MvPolynomial.pderiv_map]
        exact congrArg (MvPolynomial.pderiv k) (ih p)
    exact hp l (MvPolynomial.monomial s a)
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial s a => exact hbasis s a

/-- The $i$-th auxiliary time-variable monomial $p_\Gamma^{(i)} \in \mathrm{AuxTimeCoeff}\, k$
associated to $\Gamma \vdash d$ and $i \in \mathrm{Fin}\, k$. -/
@[expose]
noncomputable def auxTimeMonomial {k d : ℕ} (i : Fin k) (Γ : d.Partition) : AuxTimeCoeff k :=
  MvPolynomial.rename (Prod.mk i) (timeMonomial (LaurentPolynomial ℂ) Γ)

/-- Definitional unfolding of `auxTimeMonomial`. -/
theorem auxTimeMonomial_def {k d : ℕ} (i : Fin k) (Γ : d.Partition) :
    auxTimeMonomial i Γ =
      MvPolynomial.rename (Prod.mk i) (timeMonomial (LaurentPolynomial ℂ) Γ) := rfl

/-- The $i$-th auxiliary genus-expanded Schur polynomial $S_\lambda\{p^{(i)}, z\}$ embedded into
`GenCoeff k` via `MvPolynomial.C`. -/
@[expose]
noncomputable def auxGenusExpandedSchur {k d : ℕ} (i : Fin k) (lam : d.Partition) : GenCoeff k :=
  MvPolynomial.C (MvPolynomial.rename (Prod.mk i) (genusExpandedSchur (LaurentPolynomial ℂ) lam))

/-- Definitional unfolding of `auxGenusExpandedSchur`. -/
theorem auxGenusExpandedSchur_def {k d : ℕ} (i : Fin k) (lam : d.Partition) :
    auxGenusExpandedSchur i lam =
      MvPolynomial.C
        (MvPolynomial.rename (Prod.mk i) (genusExpandedSchur (LaurentPolynomial ℂ) lam)) := rfl

/-- Expansion of `auxGenusExpandedSchur i lam` in the auxiliary time monomials
`auxTimeMonomial i Γ'`. -/
theorem auxGenusExpandedSchur_eq_sum {k d : ℕ} (i : Fin k) (lam : d.Partition) :
    auxGenusExpandedSchur i lam =
      MvPolynomial.C (∑ Γ' : d.Partition,
        zPow (AuxTimeCoeff k) (-(d : ℤ) - (Γ'.parts.card : ℤ)) *
          algebraMap ℂ (AuxTimeCoeff k)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Γ') *
          auxTimeMonomial i Γ') := by
  rw [auxGenusExpandedSchur_def, genusExpandedSchur_def, map_sum]; congr 1
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.rename_C,
    ← MvPolynomial.algebraMap_eq, ← auxTimeMonomial_def, map_mul, algebraMap_laurent_zPow,
    algebraMap_laurent_complex]

end AuxTimeCoeffAndSchur

/-! ### Section 2: Hurwitz generating function, character expansion, and initial value -/

section GeneratingFunctionDef

private def repeatBranchList {d n : ℕ} (Δ : Fin n → d.Partition) (l : Fin n →₀ ℕ) :
    List d.Partition :=
  (List.finRange n).flatMap fun j ↦ List.replicate (l j) (Δ j)

private theorem length_repeatBranchList {d n : ℕ} (Δ : Fin n → d.Partition) (l : Fin n →₀ ℕ) :
    (repeatBranchList Δ l).length = ((List.finRange n).map fun j ↦ l j).sum := by
  rw [repeatBranchList, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun j _ ↦ List.length_replicate)

/-- The concatenated branch-profile tuple
$(\Delta_1, \dots, \Delta_1, \dots, \Delta_n, \dots, \Delta_n, \Gamma_1, \dots, \Gamma_k, \Gamma)$
with multiplicity $l_j$ for each primary profile $\Delta_j$, auxiliary profiles $\Gamma_s$, and
final profile $\Gamma$. -/
def genBranchTuple {d n k : ℕ} (Δ : Fin n → d.Partition) (l : Fin n →₀ ℕ)
    (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    Fin (((List.finRange n).map fun j ↦ l j).sum + k + 1) → d.Partition :=
  Fin.snoc (Fin.append
    (fun i : Fin ((List.finRange n).map fun j ↦ l j).sum ↦
      (repeatBranchList Δ l)[i.1]'(by rw [length_repeatBranchList]; exact i.2))
    Γs) Γ

private theorem prod_repeatBranchList {M : Type*} [CommMonoid M] {d n : ℕ}
    (f : d.Partition → M) (Δ : Fin n → d.Partition) (l : Fin n →₀ ℕ) :
    (∏ i : Fin ((List.finRange n).map fun j ↦ l j).sum,
        f ((repeatBranchList Δ l)[i.1]'(by rw [length_repeatBranchList]; exact i.2))) =
      ∏ j : Fin n, f (Δ j) ^ l j := by
  have h1 : (∏ i : Fin ((List.finRange n).map fun j ↦ l j).sum,
        f ((repeatBranchList Δ l)[i.1]'(by rw [length_repeatBranchList]; exact i.2))) =
      ((repeatBranchList Δ l).map f).prod := by
    have hmap : ((repeatBranchList Δ l).map f) =
        ((List.finRange ((List.finRange n).map fun j ↦ l j).sum).map fun i ↦
          f ((repeatBranchList Δ l)[i.1]'(by rw [length_repeatBranchList]; exact i.2))) :=
      List.ext_getElem (by simp [length_repeatBranchList]) (fun m _ _ ↦ by simp)
    rw [hmap, ← Fin.prod_univ_def]
  rw [h1, repeatBranchList, List.map_flatMap]
  have hflat : ∀ u : List (Fin n),
      (u.flatMap fun j ↦ (List.replicate (l j) (Δ j)).map f).prod =
        (u.map fun j ↦ f (Δ j) ^ l j).prod := fun u ↦ by
    induction u with
    | nil => simp
    | cons j u ih =>
      rw [List.flatMap_cons, List.prod_append, List.map_replicate, List.prod_replicate,
        List.map_cons, List.prod_cons, ih]
  rw [hflat, ← Fin.prod_univ_def]

/-- Product of any commutative-monoid valued function over all entries of `genBranchTuple`. -/
theorem prod_genBranchTuple {M : Type*} [CommMonoid M] {d n k : ℕ} (f : d.Partition → M)
    (Δ : Fin n → d.Partition) (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    (∏ r, f (genBranchTuple Δ l Γs Γ r)) =
      (∏ j : Fin n, f (Δ j) ^ l j) * (∏ i : Fin k, f (Γs i)) * f Γ := by
  rw [genBranchTuple, Fin.prod_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    prod_repeatBranchList]

/-- Sum of any additive-commutative-monoid valued function over all entries of
`genBranchTuple`. -/
theorem sum_genBranchTuple {A : Type*} [AddCommMonoid A] {d n k : ℕ} (f : d.Partition → A)
    (Δ : Fin n → d.Partition) (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    (∑ r, f (genBranchTuple Δ l Γs Γ r)) =
      (∑ j : Fin n, l j • f (Δ j)) + (∑ i : Fin k, f (Γs i)) + f Γ := by
  have hp := prod_genBranchTuple (fun P ↦ Multiplicative.ofAdd (f P)) Δ l Γs Γ
  simpa only [← ofAdd_sum, ← ofAdd_nsmul, ← ofAdd_add, toAdd_ofAdd] using
    congrArg Multiplicative.toAdd hp

/-- Integer Euler-defect formula for `genBranchTuple`:
$2h - 2 = (2g - 2)d + \sum_{j=1}^n l_j (d - \ell(\Delta_j)) + \sum_{j=1}^k (d - \ell(\Gamma_j))
+ (d - \ell(\Gamma))$. -/
theorem hurwitzEulerDefect_genBranchTuple (g : ℕ) {d n k : ℕ} (Δ : Fin n → d.Partition)
    (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ) =
      (2 * (g : ℤ) - 2) * (d : ℤ) +
        (∑ j : Fin n, (l j : ℤ) * ((d : ℤ) - ((Δ j).parts.card : ℤ))) +
        (∑ j : Fin k, ((d : ℤ) - ((Γs j).parts.card : ℤ))) +
        ((d : ℤ) - (Γ.parts.card : ℤ)) := by
  rw [hurwitzEulerDefect_def,
    sum_genBranchTuple (fun P : d.Partition ↦ (d : ℤ) - (P.parts.card : ℤ))]
  simp only [nsmul_eq_mul, add_assoc]

/-- Rational form of $2h - 2$ for `genBranchTuple`. -/
theorem two_mul_hurwitzGenus_genBranchTuple_sub_two (g : ℕ) {d n k : ℕ}
    (Δ : Fin n → d.Partition) (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    2 * hurwitzGenus g d (genBranchTuple Δ l Γs Γ) - 2 =
      (2 * (g : ℚ) - 2) * (d : ℚ) +
        (∑ j : Fin n, (l j : ℚ) * ((d : ℚ) - ((Δ j).parts.card : ℚ))) +
        (∑ j : Fin k, ((d : ℚ) - ((Γs j).parts.card : ℚ))) +
        ((d : ℚ) - (Γ.parts.card : ℚ)) := by
  rw [two_mul_hurwitzGenus_sub_two, hurwitzEulerDefect_genBranchTuple]; push_cast; ring

/-- Riemann--Hurwitz relation for `genBranchTuple`:
$(2 - 2g)d - (2 - 2h) = \sum_{j=1}^n l_j (d - \ell(\Delta_j)) +
\sum_{j=1}^k (d - \ell(\Gamma_j)) + (d - \ell(\Gamma))$. -/
theorem hurwitzGenus_genBranchTuple_formula (g : ℕ) {d n k : ℕ} (Δ : Fin n → d.Partition)
    (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    (2 - 2 * (g : ℚ)) * (d : ℚ) - (2 - 2 * hurwitzGenus g d (genBranchTuple Δ l Γs Γ)) =
      (∑ j : Fin n, (l j : ℚ) * ((d : ℚ) - ((Δ j).parts.card : ℚ))) +
        (∑ j : Fin k, ((d : ℚ) - ((Γs j).parts.card : ℚ))) +
        ((d : ℚ) - (Γ.parts.card : ℚ)) := by
  have h2 := two_mul_hurwitzGenus_genBranchTuple_sub_two g Δ l Γs Γ; linarith

/-- The generating function
$\Phi_g\{z | (u_1, \Delta_1), \dots, (u_n, \Delta_n) | p^{(1)}, \dots, p^{(k)}, p\}$
as a formal multivariate power series in `u : Fin n` over `GenCoeff k`. -/
@[expose]
noncomputable def hurwitzGenFun (g : ℕ) {d n : ℕ} (Δ : Fin n → d.Partition) (k : ℕ) :
    MvPowerSeries (Fin n) (GenCoeff k) :=
  fun l ↦
    (∏ j : Fin n, algebraMap ℂ (AuxTimeCoeff k) (((l j).factorial : ℂ)⁻¹)) •
      ∑ Γs : Fin k → d.Partition, ∑ Γ : d.Partition,
        (zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ)) *
          algebraMap ℂ (AuxTimeCoeff k)
            (hurwitzNumber g (hurwitzGenus g d (genBranchTuple Δ l Γs Γ))
              (genBranchTuple Δ l Γs Γ)) *
          ∏ i : Fin k, auxTimeMonomial i (Γs i)) •
        timeMonomial (AuxTimeCoeff k) Γ

/-- Coefficient formula for `hurwitzGenFun g Δ k` at multi-index `l : Fin n →₀ ℕ`. -/
theorem coeff_hurwitzGenFun (g : ℕ) {d n : ℕ} (Δ : Fin n → d.Partition) (k : ℕ)
    (l : Fin n →₀ ℕ) :
    MvPowerSeries.coeff l (hurwitzGenFun g Δ k) =
      (∏ j : Fin n, algebraMap ℂ (AuxTimeCoeff k) (((l j).factorial : ℂ)⁻¹)) •
        ∑ Γs : Fin k → d.Partition, ∑ Γ : d.Partition,
          (zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ)) *
            algebraMap ℂ (AuxTimeCoeff k)
              (hurwitzNumber g (hurwitzGenus g d (genBranchTuple Δ l Γs Γ))
                (genBranchTuple Δ l Γs Γ)) *
            ∏ i : Fin k, auxTimeMonomial i (Γs i)) •
          timeMonomial (AuxTimeCoeff k) Γ := rfl

/-- Every coefficient of `hurwitzGenFun g Δ k` has weighted degree $d$ in the primary time
variables $p$. -/
theorem coeff_hurwitzGenFun_mem_weightedTimePoly (g : ℕ) {d n : ℕ} (Δ : Fin n → d.Partition)
    (k : ℕ) (l : Fin n →₀ ℕ) :
    MvPowerSeries.coeff l (hurwitzGenFun g Δ k) ∈ WeightedTimePoly (AuxTimeCoeff k) d := by
  rw [coeff_hurwitzGenFun]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun _ _ ↦
    Submodule.sum_mem _ fun Γ _ ↦ Submodule.smul_mem _ _ (timeMonomial_mem_weightedTimePoly _ Γ)

/-- Burnside--Frobenius--Mednykh character expansion of the $l$-th coefficient of
`hurwitzGenFun g Δ k`. -/
theorem coeff_hurwitzGenFun_eq_sum_normalizedChar (g : ℕ) {d n : ℕ} (Δ : Fin n → d.Partition)
    (k : ℕ) (l : Fin n →₀ ℕ) :
    MvPowerSeries.coeff l (hurwitzGenFun g Δ k) =
      ∑ Γs : Fin k → d.Partition, ∑ Γ : d.Partition, ∑ lam : d.Partition,
        (zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ)) *
          algebraMap ℂ (AuxTimeCoeff k)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g : ℤ)) *
              (∏ j : Fin n, normalizedChar lam (Δ j) ^ l j / ((l j).factorial : ℂ)) *
              normalizedChar lam Γ) *
          ∏ i : Fin k, algebraMap ℂ (AuxTimeCoeff k) (normalizedChar lam (Γs i)) *
            auxTimeMonomial i (Γs i)) •
        timeMonomial (AuxTimeCoeff k) Γ := by
  rw [coeff_hurwitzGenFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Γs _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [hurwitzNumber_hurwitzGenus, genHurwitzNumber_eq_sum_normalizedChar, map_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [prod_genBranchTuple (normalizedChar lam) Δ l Γs Γ, smul_smul]; congr 1
  have hfac : (∏ j : Fin n, algebraMap ℂ (AuxTimeCoeff k) (((l j).factorial : ℂ)⁻¹)) *
      algebraMap ℂ (AuxTimeCoeff k)
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g : ℤ)) *
          ((∏ j : Fin n, normalizedChar lam (Δ j) ^ l j) *
            (∏ i : Fin k, normalizedChar lam (Γs i)) * normalizedChar lam Γ)) =
      algebraMap ℂ (AuxTimeCoeff k)
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g : ℤ)) *
          (∏ j : Fin n, normalizedChar lam (Δ j) ^ l j / ((l j).factorial : ℂ)) *
          normalizedChar lam Γ) *
        ∏ i : Fin k, algebraMap ℂ (AuxTimeCoeff k) (normalizedChar lam (Γs i)) := by
    simp_rw [← map_prod (algebraMap ℂ (AuxTimeCoeff k)), ← map_mul]; congr 1
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]; ring
  calc _ = zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ)) *
        ((∏ j : Fin n, algebraMap ℂ (AuxTimeCoeff k) (((l j).factorial : ℂ)⁻¹)) *
          algebraMap ℂ (AuxTimeCoeff k)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g : ℤ)) *
              ((∏ j : Fin n, normalizedChar lam (Δ j) ^ l j) *
                (∏ i : Fin k, normalizedChar lam (Γs i)) * normalizedChar lam Γ))) *
        ∏ i : Fin k, auxTimeMonomial i (Γs i) := by ring
    _ = _ := by rw [hfac, Finset.prod_mul_distrib]; ring

private theorem genHurwitzNumber_eq_of_prod_eq (g : ℕ) {d k₁ k₂ : ℕ}
    {σ₁ : Fin k₁ → d.Partition} {σ₂ : Fin k₂ → d.Partition}
    (hprod : ∀ f : d.Partition → ℂ, ∏ i, f (σ₁ i) = ∏ j, f (σ₂ j)) :
    genHurwitzNumber g σ₁ = genHurwitzNumber g σ₂ := by
  rw [genHurwitzNumber_eq_sum_normalizedChar, genHurwitzNumber_eq_sum_normalizedChar]
  exact Finset.sum_congr rfl fun lam _ ↦ congrArg _ (hprod (normalizedChar lam))

private theorem hurwitzEulerDefect_genBranchTuple_zero (g : ℕ) {d n k : ℕ}
    (Δ : Fin n → d.Partition) (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    hurwitzEulerDefect g d (genBranchTuple Δ 0 Γs Γ) = hurwitzEulerDefect g d (Fin.snoc Γs Γ) := by
  rw [hurwitzEulerDefect_genBranchTuple, hurwitzEulerDefect_def, Fin.sum_univ_castSucc,
    Fin.snoc_last (α := fun _ ↦ d.Partition)]
  have hsnoc : (∑ i : Fin k, ((d : ℤ) -
        ((Fin.snoc (α := fun _ ↦ d.Partition) Γs Γ i.castSucc).parts.card : ℤ))) =
      ∑ i : Fin k, ((d : ℤ) - ((Γs i).parts.card : ℤ)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc (α := fun _ ↦ d.Partition)]
  rw [hsnoc]; simp [add_assoc]

private theorem genHurwitzNumber_genBranchTuple_zero (g : ℕ) {d n k : ℕ}
    (Δ : Fin n → d.Partition) (Γs : Fin k → d.Partition) (Γ : d.Partition) :
    genHurwitzNumber g (genBranchTuple Δ 0 Γs Γ) = genHurwitzNumber g (Fin.snoc Γs Γ) := by
  refine genHurwitzNumber_eq_of_prod_eq g fun f ↦ ?_
  rw [prod_genBranchTuple, Fin.prod_univ_castSucc, Fin.snoc_last (α := fun _ ↦ d.Partition)]
  have hsnoc : (∏ i : Fin k, f (Fin.snoc (α := fun _ ↦ d.Partition) Γs Γ i.castSucc)) =
      ∏ i : Fin k, f (Γs i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc (α := fun _ ↦ d.Partition)]
  rw [hsnoc]; simp

/-- The initial value $\Phi_g\{z || p^{(1)}, \dots, p^{(k)}, p\}$ obtained by setting all
$u$-variables to $0$. -/
@[expose]
noncomputable def hurwitzInitialVal (g d k : ℕ) : GenCoeff k :=
  MvPowerSeries.constantCoeff (hurwitzGenFun g (![] : Fin 0 → d.Partition) k)

/-- Definitional unfolding of `hurwitzInitialVal`. -/
theorem hurwitzInitialVal_def (g d k : ℕ) :
    hurwitzInitialVal g d k =
      MvPowerSeries.constantCoeff (hurwitzGenFun g (![] : Fin 0 → d.Partition) k) := rfl

/-- Explicit sum formula for `hurwitzInitialVal g d k`. -/
theorem hurwitzInitialVal_eq_sum (g d k : ℕ) :
    hurwitzInitialVal g d k =
      ∑ Γs : Fin k → d.Partition, ∑ Γ : d.Partition,
        (zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (Fin.snoc Γs Γ)) *
          algebraMap ℂ (AuxTimeCoeff k)
            (hurwitzNumber g (hurwitzGenus g d (Fin.snoc Γs Γ)) (Fin.snoc Γs Γ)) *
          ∏ i : Fin k, auxTimeMonomial i (Γs i)) •
        timeMonomial (AuxTimeCoeff k) Γ := by
  rw [hurwitzInitialVal_def, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_hurwitzGenFun, Fin.prod_univ_zero, one_smul]
  refine Finset.sum_congr rfl fun Γs _ ↦ Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [hurwitzNumber_hurwitzGenus, hurwitzNumber_hurwitzGenus,
    hurwitzEulerDefect_genBranchTuple_zero, genHurwitzNumber_genBranchTuple_zero]

/-- Setting $u = 0$ in `hurwitzGenFun g Δ k` yields `hurwitzInitialVal g d k`, independently of
$n$ and $\Delta$. -/
@[simp]
theorem constantCoeff_hurwitzGenFun (g : ℕ) {d n : ℕ} (Δ : Fin n → d.Partition) (k : ℕ) :
    MvPowerSeries.constantCoeff (hurwitzGenFun g Δ k) = hurwitzInitialVal g d k := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hurwitzGenFun,
    hurwitzInitialVal_eq_sum]
  have hfac0 : (∏ j : Fin n, algebraMap ℂ (AuxTimeCoeff k)
      ((((0 : Fin n →₀ ℕ) j).factorial : ℂ)⁻¹)) = 1 := by simp
  rw [hfac0, one_smul]
  refine Finset.sum_congr rfl fun Γs _ ↦ Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [hurwitzNumber_hurwitzGenus, hurwitzNumber_hurwitzGenus,
    hurwitzEulerDefect_genBranchTuple_zero, genHurwitzNumber_genBranchTuple_zero]

/-- The initial value `hurwitzInitialVal g d k` lies in `WeightedTimePoly (AuxTimeCoeff k) d`. -/
theorem hurwitzInitialVal_mem_weightedTimePoly (g d k : ℕ) :
    hurwitzInitialVal g d k ∈ WeightedTimePoly (AuxTimeCoeff k) d := by
  rw [hurwitzInitialVal_def, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_hurwitzGenFun_mem_weightedTimePoly g ![] k 0

end GeneratingFunctionDef

/-! ### Section 3: Special initial values (`g = 0, k = 0` and `g = 0, k = 1`) -/

section SpecialInitialValues

/-- Character expansion of the genus-$0$ single initial value $\Phi_0\{z || p\}$:
$\Phi_0\{z || p\} = \sum_{\lambda \vdash d} \sum_{\Delta \vdash d}
z^{-d - \ell(\Delta)} \left(\frac{\dim \lambda}{d!}\right)^2 \phi_\lambda(\Delta) p_\Delta$. -/
theorem hurwitzInitialVal_zero_zero_eq_sum_normalizedChar (d : ℕ) :
    hurwitzInitialVal 0 d 0 =
      ∑ lam : d.Partition, ∑ Δ : d.Partition,
        (zPow (AuxTimeCoeff 0) (-(d : ℤ) - (Δ.parts.card : ℤ)) *
          algebraMap ℂ (AuxTimeCoeff 0)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 * normalizedChar lam Δ)) •
          timeMonomial (AuxTimeCoeff 0) Δ := by
  rw [hurwitzInitialVal_eq_sum, Fintype.sum_unique]
  simp only [hurwitzNumber_hurwitzGenus, genHurwitzNumber_eq_sum_normalizedChar]
  have heuler : ∀ (Γ₀ : Fin 0 → d.Partition) (Δ : d.Partition),
      hurwitzEulerDefect 0 d (Fin.snoc (α := fun _ ↦ d.Partition) Γ₀ Δ) =
        -(d : ℤ) - (Δ.parts.card : ℤ) := fun Γ₀ Δ ↦ by
    rw [hurwitzEulerDefect_def, Fin.sum_univ_castSucc, Fin.snoc_last (α := fun _ ↦ d.Partition)]
    simp only [Fin.sum_univ_zero, zero_add, Nat.cast_zero, mul_zero, zero_sub]; ring
  have hsnoc0 : ∀ (Γ₀ : Fin 0 → d.Partition) (Δ : d.Partition),
      Fin.snoc (α := fun _ ↦ d.Partition) Γ₀ Δ 0 = Δ := fun Γ₀ Δ ↦
    Fin.snoc_last (α := fun _ ↦ d.Partition) Δ Γ₀
  simp only [Fin.prod_univ_zero, mul_one, map_sum, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun Δ _ ↦ ?_
  rw [Fin.prod_univ_one, heuler, hsnoc0, Nat.cast_zero, mul_zero, sub_zero,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

/-- Genus-expanded Schur expansion of $\Phi_0\{z || p\}$:
$\Phi_0\{z || p\} = \sum_{\lambda \vdash d} \frac{\dim \lambda}{d!} S_\lambda\{p, z\}$. -/
theorem hurwitzInitialVal_zero_zero_eq_sum_genusExpandedSchur (d : ℕ) :
    hurwitzInitialVal 0 d 0 =
      ∑ lam : d.Partition,
        algebraMap ℂ (AuxTimeCoeff 0) ((irrepDim lam : ℂ) / (d.factorial : ℂ)) •
          genusExpandedSchur (AuxTimeCoeff 0) lam := by
  rw [hurwitzInitialVal_zero_zero_eq_sum_normalizedChar]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [genusExpandedSchur_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Δ _ ↦ ?_
  rw [smul_smul]; congr 1; rw [sq, mul_assoc, map_mul]; ring

/-- Hook monomial evaluation of $\Phi_0\{z || p\}$:
$\Phi_0\{z || p\} = z^{-2d} \frac{p_1^d}{d!}$. -/
theorem hurwitzInitialVal_zero_zero_eq_monomial (d : ℕ) :
    hurwitzInitialVal 0 d 0 =
      (algebraMap ℂ (AuxTimeCoeff 0) ((d.factorial : ℂ)⁻¹) * zPow (AuxTimeCoeff 0) (-2 * (d : ℤ))) •
        (MvPolynomial.X (1 : ℕ+) ^ d) := by
  classical
  rw [hurwitzInitialVal_zero_zero_eq_sum_normalizedChar, Finset.sum_comm]
  have hterm : ∀ Δ : d.Partition,
      (∑ lam : d.Partition,
        (zPow (AuxTimeCoeff 0) (-(d : ℤ) - (Δ.parts.card : ℤ)) *
          algebraMap ℂ (AuxTimeCoeff 0)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 * normalizedChar lam Δ)) •
          timeMonomial (AuxTimeCoeff 0) Δ) =
        (if Δ = TauCeti.Nat.Partition.ones d then
          (algebraMap ℂ (AuxTimeCoeff 0) ((d.factorial : ℂ)⁻¹) *
            zPow (AuxTimeCoeff 0) (-2 * (d : ℤ))) • (MvPolynomial.X (1 : ℕ+) ^ d)
        else 0) := fun Δ ↦ by
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← map_sum,
      sum_irrepDim_sq_div_mul_normalizedChar_single]
    split_ifs with hΔ
    · subst hΔ
      rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate, timeMonomial_ones,
        show -(d : ℤ) - (d : ℤ) = -2 * (d : ℤ) by ring, mul_comm]
    · rw [map_zero, mul_zero, zero_smul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Image of $\Phi_0\{z || p\}$ in `MvPolynomial ℕ+ (LaurentPolynomial ℂ)` as a sum of
genus-expanded Schur functions. -/
theorem genCoeffZeroAlgEquiv_hurwitzInitialVal_zero_zero_eq_sum_genusExpandedSchur (d : ℕ) :
    genCoeffZeroAlgEquiv (hurwitzInitialVal 0 d 0) =
      ∑ lam : d.Partition,
        algebraMap ℂ (LaurentPolynomial ℂ) ((irrepDim lam : ℂ) / (d.factorial : ℂ)) •
          genusExpandedSchur (LaurentPolynomial ℂ) lam := by
  rw [hurwitzInitialVal_zero_zero_eq_sum_genusExpandedSchur, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [genCoeffZeroAlgEquiv_smul_aux, auxZeroEquiv_algebraMap_complex,
    genCoeffZeroAlgEquiv_genusExpandedSchur]

/-- Image of $\Phi_0\{z || p\}$ in `MvPolynomial ℕ+ (LaurentPolynomial ℂ)` as
$z^{-2d} \frac{p_1^d}{d!}$. -/
theorem genCoeffZeroAlgEquiv_hurwitzInitialVal_zero_zero_eq_monomial (d : ℕ) :
    genCoeffZeroAlgEquiv (hurwitzInitialVal 0 d 0) =
      (algebraMap ℂ (LaurentPolynomial ℂ) ((d.factorial : ℂ)⁻¹) *
        zPow (LaurentPolynomial ℂ) (-2 * (d : ℤ))) •
        (MvPolynomial.X (1 : ℕ+) ^ d) := by
  rw [hurwitzInitialVal_zero_zero_eq_monomial, genCoeffZeroAlgEquiv_smul_zPow, map_pow,
    genCoeffZeroAlgEquiv_X]

/-- Character expansion of the genus-$0$ two-family initial value $\Phi_0\{z || p^{(1)}, p\}$:
$\Phi_0\{z || p^{(1)}, p\} = \sum_{\lambda \vdash d} \sum_{\Delta_1, \Delta_2 \vdash d}
z^{-\ell(\Delta_1) - \ell(\Delta_2)} \left(\frac{\dim \lambda}{d!}\right)^2
\phi_\lambda(\Delta_1) \phi_\lambda(\Delta_2) p_{\Delta_1}^{(1)} p_{\Delta_2}$. -/
theorem hurwitzInitialVal_zero_one_eq_sum_normalizedChar (d : ℕ) :
    hurwitzInitialVal 0 d 1 =
      ∑ lam : d.Partition, ∑ Δ₁ : d.Partition, ∑ Δ₂ : d.Partition,
        (zPow (AuxTimeCoeff 1) (-(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ)) *
          algebraMap ℂ (AuxTimeCoeff 1)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
              normalizedChar lam Δ₁ * normalizedChar lam Δ₂) *
          auxTimeMonomial 0 Δ₁) •
        timeMonomial (AuxTimeCoeff 1) Δ₂ := by
  rw [hurwitzInitialVal_eq_sum]
  have hsum1 : ∀ f : (Fin 1 → d.Partition) → GenCoeff 1,
      (∑ Γs : Fin 1 → d.Partition, f Γs) = ∑ Δ₁ : d.Partition, f (fun _ ↦ Δ₁) := fun f ↦
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) d.Partition) f (fun Δ₁ ↦ f (fun _ ↦ Δ₁))
      fun Γs ↦ congrArg f (funext fun i ↦ congrArg Γs (Subsingleton.elim i 0))
  rw [hsum1]
  have hexp : ∀ Δ₁ Δ₂ : d.Partition,
      (zPow (AuxTimeCoeff 1)
          (hurwitzEulerDefect 0 d (Fin.snoc (α := fun _ ↦ d.Partition) (fun _ : Fin 1 ↦ Δ₁) Δ₂)) *
        algebraMap ℂ (AuxTimeCoeff 1)
          (hurwitzNumber 0
            (hurwitzGenus 0 d (Fin.snoc (α := fun _ ↦ d.Partition) (fun _ : Fin 1 ↦ Δ₁) Δ₂))
            (Fin.snoc (α := fun _ ↦ d.Partition) (fun _ : Fin 1 ↦ Δ₁) Δ₂)) *
        ∏ i : Fin 1, auxTimeMonomial i ((fun _ : Fin 1 ↦ Δ₁) i)) •
      timeMonomial (AuxTimeCoeff 1) Δ₂ =
      ∑ lam : d.Partition,
        (zPow (AuxTimeCoeff 1) (-(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ)) *
          algebraMap ℂ (AuxTimeCoeff 1)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
              normalizedChar lam Δ₁ * normalizedChar lam Δ₂) *
          auxTimeMonomial 0 Δ₁) •
        timeMonomial (AuxTimeCoeff 1) Δ₂ := fun Δ₁ Δ₂ ↦ by
    have hs0 : Fin.snoc (α := fun _ ↦ d.Partition) (fun _ : Fin 1 ↦ Δ₁) Δ₂ 0 = Δ₁ :=
      Fin.snoc_castSucc (α := fun _ ↦ d.Partition) Δ₂ (fun _ : Fin 1 ↦ Δ₁) 0
    have hs1 : Fin.snoc (α := fun _ ↦ d.Partition) (fun _ : Fin 1 ↦ Δ₁) Δ₂ 1 = Δ₂ :=
      Fin.snoc_last (α := fun _ ↦ d.Partition) Δ₂ (fun _ : Fin 1 ↦ Δ₁)
    have heuler : hurwitzEulerDefect 0 d
          (Fin.snoc (α := fun _ ↦ d.Partition) (fun _ : Fin 1 ↦ Δ₁) Δ₂) =
        -(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ) := by
      rw [hurwitzEulerDefect_def, Fin.sum_univ_two, hs0, hs1]
      simp only [Nat.cast_zero, mul_zero, zero_sub]; ring
    have hprod : ∀ lam : d.Partition,
        (∏ r : Fin 2, normalizedChar lam
          (Fin.snoc (α := fun _ ↦ d.Partition) (fun _ : Fin 1 ↦ Δ₁) Δ₂ r)) =
          normalizedChar lam Δ₁ * normalizedChar lam Δ₂ := fun lam ↦ by
      rw [Fin.prod_univ_two, hs0, hs1]
    rw [heuler, hurwitzNumber_hurwitzGenus, genHurwitzNumber_eq_sum_normalizedChar,
      Fin.prod_univ_one, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [hprod lam, Nat.cast_zero, mul_zero, sub_zero, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast]; congr 1; dsimp only; simp only [map_mul]; ring
  simp_rw [hexp]; conv_lhs => arg 2; ext Δ₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Genus-expanded Schur product identity for $\Phi_0\{z || p^{(1)}, p\}$:
$\Phi_0\{z || p^{(1)}, p\} = \sum_{\lambda \vdash d} z^{2d} S_\lambda\{p^{(1)}, z\}
S_\lambda\{p, z\}$. -/
theorem hurwitzInitialVal_zero_one_eq_sum_genusExpandedSchur_mul (d : ℕ) :
    hurwitzInitialVal 0 d 1 =
      ∑ lam : d.Partition,
        zPow (AuxTimeCoeff 1) (2 * (d : ℤ)) •
          (auxGenusExpandedSchur (0 : Fin 1) lam * genusExpandedSchur (AuxTimeCoeff 1) lam) := by
  rw [hurwitzInitialVal_zero_one_eq_sum_normalizedChar]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [auxGenusExpandedSchur_eq_sum, genusExpandedSchur_def, algebraMap_aux_smul, Finset.sum_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun Δ₁ _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Δ₂ _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1
  have hz : zPow (AuxTimeCoeff 1) (2 * (d : ℤ)) *
      (zPow (AuxTimeCoeff 1) (-(d : ℤ) - (Δ₁.parts.card : ℤ)) *
        zPow (AuxTimeCoeff 1) (-(d : ℤ) - (Δ₂.parts.card : ℤ))) =
      zPow (AuxTimeCoeff 1) (-(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ)) := by
    rw [← zPow_add, ← zPow_add]; congr 1; ring
  have hchar : algebraMap ℂ (AuxTimeCoeff 1)
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Δ₁) *
      algebraMap ℂ (AuxTimeCoeff 1)
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) * normalizedChar lam Δ₂) =
      algebraMap ℂ (AuxTimeCoeff 1)
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
          normalizedChar lam Δ₁ * normalizedChar lam Δ₂) := by
    rw [← map_mul]; congr 1; ring
  rw [← hz, ← hchar]; ring

/-- Cauchy--Littlewood evaluation of $\Phi_0\{z || p^{(1)}, p\}$:
$\Phi_0\{z || p^{(1)}, p\} = \sum_{\Delta \vdash d} z^{-2\ell(\Delta)} \frac{|C_\Delta|}{d!}
p_\Delta^{(1)} p_\Delta$. -/
theorem hurwitzInitialVal_zero_one_eq_cauchyLittlewood (d : ℕ) :
    hurwitzInitialVal 0 d 1 =
      ∑ Δ : d.Partition,
        (algebraMap ℂ (AuxTimeCoeff 1) ((conjClassCard Δ : ℂ) / (d.factorial : ℂ)) *
          zPow (AuxTimeCoeff 1) (-2 * (Δ.parts.card : ℤ)) *
          auxTimeMonomial 0 Δ) •
        timeMonomial (AuxTimeCoeff 1) Δ := by
  classical
  rw [hurwitzInitialVal_zero_one_eq_sum_normalizedChar, Finset.sum_comm]
  conv_lhs => arg 2; ext Δ₁; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Δ₁ _ ↦ ?_
  have hterm : ∀ Δ₂ : d.Partition,
      (∑ lam : d.Partition,
        (zPow (AuxTimeCoeff 1) (-(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ)) *
          algebraMap ℂ (AuxTimeCoeff 1)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
              normalizedChar lam Δ₁ * normalizedChar lam Δ₂) *
          auxTimeMonomial 0 Δ₁) •
        timeMonomial (AuxTimeCoeff 1) Δ₂) =
      if Δ₁ = Δ₂ then
        (algebraMap ℂ (AuxTimeCoeff 1) ((conjClassCard Δ₁ : ℂ) / (d.factorial : ℂ)) *
          zPow (AuxTimeCoeff 1) (-2 * (Δ₁.parts.card : ℤ)) *
          auxTimeMonomial 0 Δ₁) •
        timeMonomial (AuxTimeCoeff 1) Δ₁
      else 0 := fun Δ₂ ↦ by
    rw [← Finset.sum_smul]
    have hcoeff : (∑ lam : d.Partition,
        zPow (AuxTimeCoeff 1) (-(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ)) *
          algebraMap ℂ (AuxTimeCoeff 1)
            (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
              normalizedChar lam Δ₁ * normalizedChar lam Δ₂) *
          auxTimeMonomial 0 Δ₁) =
        zPow (AuxTimeCoeff 1) (-(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ)) *
          auxTimeMonomial 0 Δ₁ *
          algebraMap ℂ (AuxTimeCoeff 1)
            (if Δ₁ = Δ₂ then (conjClassCard Δ₁ : ℂ) / (d.factorial : ℂ) else 0) := by
      calc _ = zPow (AuxTimeCoeff 1) (-(Δ₁.parts.card : ℤ) - (Δ₂.parts.card : ℤ)) *
              auxTimeMonomial 0 Δ₁ *
              ∑ lam : d.Partition, algebraMap ℂ (AuxTimeCoeff 1)
                (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
                  normalizedChar lam Δ₁ * normalizedChar lam Δ₂) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [← map_sum, sum_irrepDim_sq_div_mul_normalizedChar]
    rw [hcoeff]
    split_ifs with hΔ
    · subst hΔ; congr 1
      rw [show -(Δ₁.parts.card : ℤ) - (Δ₁.parts.card : ℤ) = -2 * (Δ₁.parts.card : ℤ) by ring]
      ring
    · rw [map_zero, mul_zero, zero_smul]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end SpecialInitialValues

/-! ### Section 4: Lost-genus identities and the cut-and-join differential equation -/

section DifferentialEquation

/-- Integer Euler-defect lost-genus identity for inserting a single branch point $\Delta_i$:
$(2h - 2) - (2h_-^i - 2) = (2h_+^i - 2) + 2 \ell(\Gamma') =
d + \ell(\Gamma') - \ell(\Delta_i) - \ell(\Gamma)$. -/
theorem hurwitzEulerDefect_step_sub (g : ℕ) {d n k : ℕ} (Δ : Fin n → d.Partition)
    (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (i : Fin n) (Γ' Γ : d.Partition) :
    hurwitzEulerDefect g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) -
        hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ') =
      hurwitzEulerDefect 0 d ![Γ', Δ i, Γ] + 2 * (Γ'.parts.card : ℤ) ∧
    hurwitzEulerDefect g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) -
        hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ') =
      (d : ℤ) + (Γ'.parts.card : ℤ) - ((Δ i).parts.card : ℤ) - (Γ.parts.card : ℤ) := by
  have hsum : (∑ j : Fin n, (((l + Finsupp.single i (1 : ℕ)) j : ℤ)) *
        ((d : ℤ) - ((Δ j).parts.card : ℤ))) =
      (∑ j : Fin n, (l j : ℤ) * ((d : ℤ) - ((Δ j).parts.card : ℤ))) +
        ((d : ℤ) - ((Δ i).parts.card : ℤ)) := by
    have hsplit : ∀ j : Fin n,
        (((l + Finsupp.single i (1 : ℕ)) j : ℤ)) * ((d : ℤ) - ((Δ j).parts.card : ℤ)) =
          (l j : ℤ) * ((d : ℤ) - ((Δ j).parts.card : ℤ)) +
            (if j = i then (d : ℤ) - ((Δ i).parts.card : ℤ) else 0) := fun j ↦ by
      rw [Finsupp.add_apply]
      by_cases hj : j = i
      · subst hj; simp [add_mul]
      · simp [Finsupp.single_eq_of_ne hj, hj]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiff : hurwitzEulerDefect g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) -
      hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ') =
      (d : ℤ) + (Γ'.parts.card : ℤ) - ((Δ i).parts.card : ℤ) - (Γ.parts.card : ℤ) := by
    rw [hurwitzEulerDefect_genBranchTuple, hurwitzEulerDefect_genBranchTuple, hsum]; ring
  exact ⟨hdiff.trans (hurwitzEulerDefect_zero_three_add_two_mul_card Γ' (Δ i) Γ).symm, hdiff⟩

/-- Rational lost-genus identity:
$(2h - 2) - (2h_-^i - 2) = (2h_+^i - 2) + 2 \ell(\Gamma') =
d + \ell(\Gamma') - \ell(\Delta_i) - \ell(\Gamma)$. -/
theorem two_mul_hurwitzGenus_step_sub (g : ℕ) {d n k : ℕ} (Δ : Fin n → d.Partition)
    (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (i : Fin n) (Γ' Γ : d.Partition) :
    (2 * hurwitzGenus g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) - 2) -
        (2 * hurwitzGenus g d (genBranchTuple Δ l Γs Γ') - 2) =
      (2 * hurwitzGenus 0 d ![Γ', Δ i, Γ] - 2) + 2 * (Γ'.parts.card : ℚ) ∧
    (2 * hurwitzGenus g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) - 2) -
        (2 * hurwitzGenus g d (genBranchTuple Δ l Γs Γ') - 2) =
      (d : ℚ) + (Γ'.parts.card : ℚ) - ((Δ i).parts.card : ℚ) - (Γ.parts.card : ℚ) := by
  have ⟨h1, h2⟩ := hurwitzEulerDefect_step_sub g Δ l Γs i Γ' Γ
  simp only [two_mul_hurwitzGenus_sub_two]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Source-genus gluing identity for a single branch insertion:
$h = h_+^i + h_-^i + \ell(\Gamma') - 1$. -/
theorem hurwitzGenus_step_eq (g : ℕ) {d n k : ℕ} (Δ : Fin n → d.Partition)
    (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (i : Fin n) (Γ' Γ : d.Partition) :
    hurwitzGenus g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) =
      hurwitzGenus 0 d ![Γ', Δ i, Γ] +
        hurwitzGenus g d (genBranchTuple Δ l Γs Γ') + (Γ'.parts.card : ℚ) - 1 := by
  have h1 := (two_mul_hurwitzGenus_step_sub g Δ l Γs i Γ' Γ).1; linarith

private theorem hurwitzNumber_step_gluing (g : ℕ) {d n k : ℕ} (Δ : Fin n → d.Partition)
    (l : Fin n →₀ ℕ) (Γs : Fin k → d.Partition) (i : Fin n) (Γ : d.Partition) :
    hurwitzNumber g
        (hurwitzGenus g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ))
        (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) =
      ∑ Γ' : d.Partition,
        hurwitzNumber g (hurwitzGenus g d (genBranchTuple Δ l Γs Γ'))
          (genBranchTuple Δ l Γs Γ') *
          (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
            hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ i, Γ]) ![Γ', Δ i, Γ]) := by
  simp only [hurwitzNumber_hurwitzGenus]
  let Δ₁ : Fin (((List.finRange n).map fun j ↦ l j).sum + k) → d.Partition :=
    Fin.append (fun r : Fin ((List.finRange n).map fun j ↦ l j).sum ↦
      (repeatBranchList Δ l)[r.1]'(by rw [length_repeatBranchList]; exact r.2)) Γs
  have hstep : genHurwitzNumber g (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ) =
      genHurwitzNumber (g + 0) (Fin.append Δ₁ ![Δ i, Γ]) := by
    refine genHurwitzNumber_eq_of_prod_eq g fun f ↦ ?_
    rw [prod_genBranchTuple, Fin.prod_univ_add]
    have hleft : (∏ r : Fin (((List.finRange n).map fun j ↦ l j).sum + k),
          f (Fin.append Δ₁ ![Δ i, Γ] (Fin.castAdd 2 r))) =
        (∏ j : Fin n, f (Δ j) ^ l j) * (∏ m : Fin k, f (Γs m)) := by
      have happ1 : ∀ r : Fin (((List.finRange n).map fun j ↦ l j).sum + k),
          Fin.append Δ₁ ![Δ i, Γ] (Fin.castAdd 2 r) = Δ₁ r := fun r ↦ Fin.append_left _ _ r
      simp_rw [happ1, Δ₁, Fin.prod_univ_add]; congr 1
      · rw [← prod_repeatBranchList f Δ l]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [Fin.append_left]
      · exact Finset.prod_congr rfl fun m _ ↦ by rw [Fin.append_right]
    have hright : (∏ r : Fin 2,
          f (Fin.append Δ₁ ![Δ i, Γ]
            (Fin.natAdd (((List.finRange n).map fun j ↦ l j).sum + k) r))) =
        f (Δ i) * f Γ := by
      have happ2 : ∀ r : Fin 2,
          Fin.append Δ₁ ![Δ i, Γ]
            (Fin.natAdd (((List.finRange n).map fun j ↦ l j).sum + k) r) =
          ![Δ i, Γ] r := fun r ↦ Fin.append_right _ _ r
      simp_rw [happ2, Fin.prod_univ_two]; rfl
    have hpow : (∏ j : Fin n, f (Δ j) ^ ((l + Finsupp.single i (1 : ℕ)) j)) =
        (∏ j : Fin n, f (Δ j) ^ l j) * f (Δ i) := by
      have hterm : ∀ j : Fin n,
          f (Δ j) ^ ((l + Finsupp.single i (1 : ℕ)) j) =
            f (Δ j) ^ l j * (if j = i then f (Δ i) else 1) := fun j ↦ by
        rw [Finsupp.add_apply]
        by_cases hj : j = i
        · subst hj; simp [pow_add]
        · simp [Finsupp.single_eq_of_ne hj, hj]
      simp only [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hleft, hright, hpow]; ring
  rw [hstep, genHurwitzNumber_gluing_finAdd g 0 Δ₁ ![Δ i, Γ]]
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  have hcons : Fin.cons Γ' ![Δ i, Γ] = ![Γ', Δ i, Γ] := by ext r; fin_cases r <;> rfl
  rw [hcons, mul_assoc]; rfl

/-- **Main differential equation**: for all `g, d, n, k : ℕ`, `Δ : Fin n → d.Partition`, and
`i : Fin n`, $\frac{\partial \Phi_g}{\partial u_i} = W(\Delta_i, z) \Phi_g$. -/
theorem pderiv_hurwitzGenFun (g : ℕ) {d n : ℕ} (Δ : Fin n → d.Partition) (k : ℕ) (i : Fin n) :
    MvPowerSeries.pderiv i (hurwitzGenFun g Δ k) =
      liftSeriesOp (cutAndJoinOp (AuxTimeCoeff k) (Δ i)) (hurwitzGenFun g Δ k) := by
  refine MvPowerSeries.ext fun l ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, coeff_liftSeriesOp, coeff_hurwitzGenFun, coeff_hurwitzGenFun,
    map_smul, ← Nat.cast_succ, Nat.succ_eq_add_one]
  have hfac : (∏ j : Fin n, algebraMap ℂ (AuxTimeCoeff k)
        ((((l + Finsupp.single i (1 : ℕ)) j).factorial : ℂ)⁻¹)) *
      ((l i + 1 : ℕ) : AuxTimeCoeff k) =
      ∏ j : Fin n, algebraMap ℂ (AuxTimeCoeff k) (((l j).factorial : ℂ)⁻¹) := by
    have hterm : ∀ j : Fin n,
        algebraMap ℂ (AuxTimeCoeff k) ((((l + Finsupp.single i (1 : ℕ)) j).factorial : ℂ)⁻¹) =
          algebraMap ℂ (AuxTimeCoeff k) (((l j).factorial : ℂ)⁻¹) *
            if j = i then algebraMap ℂ (AuxTimeCoeff k) (((l i + 1 : ℕ) : ℂ)⁻¹) else 1 := fun j ↦ by
      rw [Finsupp.add_apply]
      by_cases hj : j = i
      · subst hj; rw [Finsupp.single_eq_same, ite_eq_left rfl, ← map_mul]; congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]
      · rw [Finsupp.single_eq_of_ne hj, add_zero, ite_eq_right hj, mul_one]
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_natCast (algebraMap ℂ (AuxTimeCoeff k)), mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (l i))), map_one, mul_one]
  rw [mul_comm, ← nsmul_eq_mul, smul_comm, ← Nat.cast_smul_eq_nsmul (AuxTimeCoeff k), smul_smul,
    hfac]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun Γs _ ↦ ?_
  rw [map_sum]; simp_rw [map_smul]
  have hinner : ∀ Γ' : d.Partition,
      (zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ')) *
        algebraMap ℂ (AuxTimeCoeff k)
          (hurwitzNumber g (hurwitzGenus g d (genBranchTuple Δ l Γs Γ'))
            (genBranchTuple Δ l Γs Γ')) *
        ∏ m : Fin k, auxTimeMonomial m (Γs m)) •
      cutAndJoinOp (AuxTimeCoeff k) (Δ i) (timeMonomial (AuxTimeCoeff k) Γ') =
      ∑ Γ : d.Partition,
        (zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ')) *
          algebraMap ℂ (AuxTimeCoeff k)
            (hurwitzNumber g (hurwitzGenus g d (genBranchTuple Δ l Γs Γ'))
              (genBranchTuple Δ l Γs Γ')) *
          (algebraMap ℂ (AuxTimeCoeff k) (((d.factorial : ℂ) / (conjClassCard Γ' : ℂ)) *
              hurwitzNumber 0 (hurwitzGenus 0 d ![Γ', Δ i, Γ]) ![Γ', Δ i, Γ]) *
            zPow (AuxTimeCoeff k) ((d : ℤ) + (Γ'.parts.card : ℤ) - ((Δ i).parts.card : ℤ) -
              (Γ.parts.card : ℤ))) *
          ∏ m : Fin k, auxTimeMonomial m (Γs m)) •
        timeMonomial (AuxTimeCoeff k) Γ := fun Γ' ↦ by
    rw [cutAndJoinOp_timeMonomial, Finset.smul_sum]
    exact Finset.sum_congr rfl fun Γ _ ↦ by rw [smul_smul]; congr 1; ring
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  rw [hurwitzNumber_step_gluing g Δ l Γs i Γ, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  have hz : zPow (AuxTimeCoeff k) (hurwitzEulerDefect g d (genBranchTuple Δ l Γs Γ')) *
      zPow (AuxTimeCoeff k) ((d : ℤ) + (Γ'.parts.card : ℤ) - ((Δ i).parts.card : ℤ) -
        (Γ.parts.card : ℤ)) =
      zPow (AuxTimeCoeff k)
        (hurwitzEulerDefect g d (genBranchTuple Δ (l + Finsupp.single i 1) Γs Γ)) := by
    rw [← zPow_add, ← (hurwitzEulerDefect_step_sub g Δ l Γs i Γ' Γ).2]; congr 1; ring
  rw [map_mul, ← hz]; ring

end DifferentialEquation

/-! ### Section 5: Exponential operator representation and simple Hurwitz series -/

section ExponentialFormula

/-- General exponential operator representation of `hurwitzGenFun g Δ k`:
$\Phi_g = \bigl(\prod_{i=1}^n \exp(u_i W(\Delta_i, z))\bigr) \Phi_g\{z || p^{(1)}, \dots, p^{(k)},
p\}$. -/
theorem hurwitzGenFun_eq_prod_expSeriesOp (g : ℕ) {d n : ℕ} (Δ : Fin n → d.Partition) (k : ℕ) :
    hurwitzGenFun g Δ k =
      (((List.finRange n).map fun i ↦
        expSeriesOp i (cutAndJoinOp (AuxTimeCoeff k) (Δ i))).prod)
        (MvPowerSeries.C (hurwitzInitialVal g d k)) := by
  rw [← constantCoeff_hurwitzGenFun g Δ k]
  exact eq_prod_expSeriesOp_of_pderiv_eq (fun i ↦ cutAndJoinOp (AuxTimeCoeff k) (Δ i))
    (hurwitzGenFun g Δ k) (pderiv_hurwitzGenFun g Δ k)

/-- Genus-$0$, $k = 0$ exponential representation:
$\Phi_0\{z | (u_1, \Delta_1), \dots, (u_n, \Delta_n) | p\} =
\bigl(\prod_{i=1}^n \exp(u_i W(\Delta_i, z))\bigr)\bigl(z^{-2d} \frac{p_1^d}{d!}\bigr)$. -/
theorem hurwitzGenFun_zero_zero_eq_prod_expSeriesOp {d n : ℕ} (Δ : Fin n → d.Partition) :
    hurwitzGenFun 0 Δ 0 =
      (((List.finRange n).map fun i ↦
        expSeriesOp i (cutAndJoinOp (AuxTimeCoeff 0) (Δ i))).prod)
        (MvPowerSeries.C ((algebraMap ℂ (AuxTimeCoeff 0) ((d.factorial : ℂ)⁻¹) *
          zPow (AuxTimeCoeff 0) (-2 * (d : ℤ))) • (MvPolynomial.X (1 : ℕ+) ^ d))) := by
  rw [hurwitzGenFun_eq_prod_expSeriesOp, hurwitzInitialVal_zero_zero_eq_monomial]

/-- Genus-$0$, $k = 1$ exponential representation:
$\Phi_0\{z | (u_1, \Delta_1), \dots, (u_n, \Delta_n) | p^{(1)}, p\} =
\bigl(\prod_{i=1}^n \exp(u_i W(\Delta_i, z))\bigr)
\bigl(\sum_{\Gamma \vdash d} z^{-2\ell(\Gamma)} \frac{|C_\Gamma|}{d!}
p_\Gamma^{(1)} p_\Gamma\bigr)$. -/
theorem hurwitzGenFun_zero_one_eq_prod_expSeriesOp {d n : ℕ} (Δ : Fin n → d.Partition) :
    hurwitzGenFun 0 Δ 1 =
      (((List.finRange n).map fun i ↦
        expSeriesOp i (cutAndJoinOp (AuxTimeCoeff 1) (Δ i))).prod)
        (MvPowerSeries.C (∑ Γ : d.Partition,
          (algebraMap ℂ (AuxTimeCoeff 1) ((conjClassCard Γ : ℂ) / (d.factorial : ℂ)) *
            zPow (AuxTimeCoeff 1) (-2 * (Γ.parts.card : ℤ)) * auxTimeMonomial 0 Γ) •
          timeMonomial (AuxTimeCoeff 1) Γ)) := by
  rw [hurwitzGenFun_eq_prod_expSeriesOp, hurwitzInitialVal_zero_one_eq_cauchyLittlewood]

/-- The simple ramification partition $(2, 1, \dots, 1) \vdash d$ for $d \ge 2$. -/
@[expose]
def simpleBranchPartition {d : ℕ} (hd : 2 ≤ d) : d.Partition where
  parts := 2 ::ₘ Multiset.replicate (d - 2) 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · decide
    · rw [Multiset.eq_of_mem_replicate hx']; decide
  parts_sum := by rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

/-- Part multiset of `simpleBranchPartition hd`. -/
@[simp]
theorem simpleBranchPartition_parts {d : ℕ} (hd : 2 ≤ d) :
    (simpleBranchPartition hd).parts = 2 ::ₘ Multiset.replicate (d - 2) 1 := rfl

/-- Number of parts $\ell((2, 1^{d-2})) = d - 1$ for $d \ge 2$. -/
theorem simpleBranchPartition_parts_card {d : ℕ} (hd : 2 ≤ d) :
    (simpleBranchPartition hd).parts.card = d - 1 := by
  rw [simpleBranchPartition_parts, Multiset.card_cons, Multiset.card_replicate]; omega

/-- At $d = 2$, `simpleBranchPartition` coincides with `(2)`. -/
@[simp]
theorem simpleBranchPartition_two :
    simpleBranchPartition (by decide : 2 ≤ 2) = Nat.Partition.indiscrete 2 := by
  apply Nat.Partition.ext
  rw [simpleBranchPartition_parts, Nat.Partition.indiscrete_parts (by decide)]; rfl

/-- At $d = 3$, `simpleBranchPartition` coincides with `(2, 1)`. -/
@[simp]
theorem simpleBranchPartition_three :
    simpleBranchPartition (by decide : 2 ≤ 3) = TauCeti.Nat.Partition.singletonSecondRow 1 := by
  apply Nat.Partition.ext
  rw [simpleBranchPartition_parts, TauCeti.Nat.Partition.singletonSecondRow_parts]; rfl

/-- Single simple Hurwitz generating function:
$\Phi_0\{z | (u, (2, 1, \dots, 1)) | p\} = \exp(u W((2, 1, \dots, 1), z))
\bigl(z^{-2d} \frac{p_1^d}{d!}\bigr)$. -/
theorem hurwitzGenFun_simple_single {d : ℕ} (hd : 2 ≤ d) :
    hurwitzGenFun 0 ![simpleBranchPartition hd] 0 =
      expSeriesOp 0 (cutAndJoinOp (AuxTimeCoeff 0) (simpleBranchPartition hd))
        (MvPowerSeries.C ((algebraMap ℂ (AuxTimeCoeff 0) ((d.factorial : ℂ)⁻¹) *
          zPow (AuxTimeCoeff 0) (-2 * (d : ℤ))) • (MvPolynomial.X (1 : ℕ+) ^ d))) := by
  rw [hurwitzGenFun_zero_zero_eq_prod_expSeriesOp]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]; rfl

/-- Double simple Hurwitz generating function:
$\Phi_0\{z | (u, (2, 1, \dots, 1)) | q, p\} = \exp(u W((2, 1, \dots, 1), z))
\bigl(\sum_{\Gamma \vdash d} z^{-2\ell(\Gamma)} \frac{|C_\Gamma|}{d!}
q_\Gamma p_\Gamma\bigr)$. -/
theorem hurwitzGenFun_simple_double {d : ℕ} (hd : 2 ≤ d) :
    hurwitzGenFun 0 ![simpleBranchPartition hd] 1 =
      expSeriesOp 0 (cutAndJoinOp (AuxTimeCoeff 1) (simpleBranchPartition hd))
        (MvPowerSeries.C (∑ Γ : d.Partition,
          (algebraMap ℂ (AuxTimeCoeff 1) ((conjClassCard Γ : ℂ) / (d.factorial : ℂ)) *
            zPow (AuxTimeCoeff 1) (-2 * (Γ.parts.card : ℤ)) * auxTimeMonomial 0 Γ) •
          timeMonomial (AuxTimeCoeff 1) Γ)) := by
  rw [hurwitzGenFun_zero_one_eq_prod_expSeriesOp]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]; rfl

end ExponentialFormula

/-! ### Section 6: Low-degree explicit expansion (`d = 3`, `Delta = (2, 1)`) -/

section ExampleThree

private theorem coeff_single_expSeriesOp_C {R : Type*} [CommRing R] [Algebra ℚ R]
    (L : Module.End R (MvPolynomial ℕ+ R)) (p : MvPolynomial ℕ+ R) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) m)
        (expSeriesOp (n := 1) 0 L (MvPowerSeries.C p)) =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (L ^ m) p := by
  classical
  rw [coeff_expSeriesOp, Finsupp.single_eq_same, Finset.sum_eq_single m]
  · simp [MvPowerSeries.coeff_C]
  · intro k hk hne
    have hk_lt : k < m := by have := Finset.mem_range.mp hk; omega
    have hsub : Finsupp.single (0 : Fin 1) m - Finsupp.single (0 : Fin 1) k ≠ 0 := fun h0 ↦ by
      have := DFunLike.congr_fun h0 0
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at this; omega
    rw [MvPowerSeries.coeff_C, ite_eq_right hsub, map_zero, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

private theorem cutAndJoinOp_three_X1_cube (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    [Algebra (LaurentPolynomial ℂ) R] :
    cutAndJoinOp R (TauCeti.Nat.Partition.singletonSecondRow 1)
        ((MvPolynomial.X (1 : ℕ+) : MvPolynomial ℕ+ R) ^ 3) =
      ((3 : ℕ) • zPow R 2) • (MvPolynomial.X 1 * MvPolynomial.X 2) := by
  have h12 : (1 : ℕ+) ≠ (2 : ℕ+) := by decide
  have h13 : (1 : ℕ+) ≠ (3 : ℕ+) := by decide
  have hp2 :
      MvPolynomial.pderiv (2 : ℕ+) ((MvPolynomial.X (1 : ℕ+) : MvPolynomial ℕ+ R) ^ 3) = 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne h12, mul_zero]
  have hp3 :
      MvPolynomial.pderiv (3 : ℕ+) ((MvPolynomial.X (1 : ℕ+) : MvPolynomial ℕ+ R) ^ 3) = 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne h13, mul_zero]
  have hp1_3 : MvPolynomial.pderiv (1 : ℕ+) (MvPolynomial.pderiv 1
      (MvPolynomial.pderiv 1 ((MvPolynomial.X (1 : ℕ+) : MvPolynomial ℕ+ R) ^ 3))) = 6 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
      show (3 : ℕ) - 1 = 2 by rfl, ← map_natCast (MvPolynomial.C (R := R)) 3,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one, MvPolynomial.pderiv_C_mul,
      ← map_natCast (MvPolynomial.C (R := R)) 2, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X_self, mul_one]
    simp only [map_natCast]; ring
  rw [cutAndJoinOp_three_singletonSecondRow_apply, hp2, hp3, hp1_3]
  simp only [map_zero, mul_zero, smul_zero, zero_add, add_zero]
  rw [show (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial ℕ+ R) * 6 =
      6 • (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial ℕ+ R) by
      rw [nsmul_eq_mul, mul_comm]; norm_num,
    smul_smul, ← Nat.cast_smul_eq_nsmul R 6, smul_smul, ← map_natCast (algebraMap ℂ R) 6]
  congr 1
  rw [mul_assoc (zPow R 2), ← map_mul,
    show (1 / 2 : ℂ) * (6 : ℕ) = (3 : ℕ) by norm_num, map_natCast, mul_comm, ← nsmul_eq_mul]

private theorem cutAndJoinOp_three_X1_mul_X2 (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    [Algebra (LaurentPolynomial ℂ) R] :
    cutAndJoinOp R (TauCeti.Nat.Partition.singletonSecondRow 1)
        (MvPolynomial.X (1 : ℕ+) * MvPolynomial.X 2 : MvPolynomial ℕ+ R) =
      ((2 : ℕ) • zPow R 2) • MvPolynomial.X 3 + MvPolynomial.X 1 ^ 3 := by
  have h12 : (1 : ℕ+) ≠ (2 : ℕ+) := by decide
  have h13 : (1 : ℕ+) ≠ (3 : ℕ+) := by decide
  have h23 : (2 : ℕ+) ≠ (3 : ℕ+) := by decide
  have hp2 : MvPolynomial.pderiv (2 : ℕ+)
      (MvPolynomial.X (1 : ℕ+) * MvPolynomial.X 2 : MvPolynomial ℕ+ R) = MvPolynomial.X 1 := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne h12, MvPolynomial.pderiv_X_self,
      zero_mul, mul_one, zero_add]
  have hp1 : MvPolynomial.pderiv (1 : ℕ+)
      (MvPolynomial.X (1 : ℕ+) * MvPolynomial.X 2 : MvPolynomial ℕ+ R) = MvPolynomial.X 2 := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h12.symm,
      one_mul, mul_zero, add_zero]
  have hp3 : MvPolynomial.pderiv (3 : ℕ+)
      (MvPolynomial.X (1 : ℕ+) * MvPolynomial.X 2 : MvPolynomial ℕ+ R) = 0 := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne h13,
      MvPolynomial.pderiv_X_of_ne h23, zero_mul, mul_zero, add_zero]
  rw [cutAndJoinOp_three_singletonSecondRow_apply, hp2, MvPolynomial.pderiv_X_self, hp1,
    MvPolynomial.pderiv_X_of_ne h12.symm, hp3]
  simp only [map_zero, mul_one, mul_zero, smul_zero, add_zero]
  rw [smul_comm (zPow R 2) (2 : ℕ), ← smul_assoc]

private theorem cutAndJoinOp_three_X3 (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    [Algebra (LaurentPolynomial ℂ) R] :
    cutAndJoinOp R (TauCeti.Nat.Partition.singletonSecondRow 1)
        (MvPolynomial.X (3 : ℕ+) : MvPolynomial ℕ+ R) =
      (3 : ℕ) • (MvPolynomial.X 1 * MvPolynomial.X 2) := by
  have h13 : (1 : ℕ+) ≠ (3 : ℕ+) := by decide
  have h23 : (2 : ℕ+) ≠ (3 : ℕ+) := by decide
  rw [cutAndJoinOp_three_singletonSecondRow_apply, MvPolynomial.pderiv_X_of_ne h23.symm,
    MvPolynomial.pderiv_X_of_ne h13.symm, MvPolynomial.pderiv_X_self]
  simp

private theorem coeff_hurwitzGenFun_three_singletonSecondRow_iter (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) m)
        (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0) =
      algebraMap ℚ (AuxTimeCoeff 0) (m.factorial : ℚ)⁻¹ •
        ((cutAndJoinOp (AuxTimeCoeff 0) (TauCeti.Nat.Partition.singletonSecondRow 1) ^ m)
          ((algebraMap ℂ (AuxTimeCoeff 0) ((3 : ℕ).factorial : ℂ)⁻¹ *
            zPow (AuxTimeCoeff 0) (-2 * ((3 : ℕ) : ℤ))) • (MvPolynomial.X (1 : ℕ+) ^ 3))) := by
  have h := hurwitzGenFun_simple_single (by decide : 2 ≤ 3)
  rw [simpleBranchPartition_three] at h
  rw [h, coeff_single_expSeriesOp_C]

/-- Degree-$0$ ($u^0$) Taylor coefficient of
$\Phi_0\{z | (u, (2, 1)) | p\}$: $\frac{1}{6} z^{-6} p_1^3$. -/
theorem coeff_zero_hurwitzGenFun_three_singletonSecondRow :
    MvPowerSeries.coeff 0 (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0) =
      (algebraMap ℂ (AuxTimeCoeff 0) (1 / 6 : ℂ) * zPow (AuxTimeCoeff 0) (-6)) •
        (MvPolynomial.X (1 : ℕ+) ^ 3) := by
  rw [← Finsupp.single_zero (0 : Fin 1), coeff_hurwitzGenFun_three_singletonSecondRow_iter 0]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul, pow_zero,
    one_apply_eq_self]
  congr 1; rw [show ((3 : ℕ).factorial : ℂ)⁻¹ = (1 / 6 : ℂ) by norm_num]; rfl

/-- Degree-$1$ ($u^1$) Taylor coefficient of
$\Phi_0\{z | (u, (2, 1)) | p\}$: $\frac{1}{2} z^{-4} p_1 p_2$. -/
theorem coeff_one_hurwitzGenFun_three_singletonSecondRow :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)
        (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0) =
      (algebraMap ℂ (AuxTimeCoeff 0) (1 / 2 : ℂ) * zPow (AuxTimeCoeff 0) (-4)) •
        (MvPolynomial.X 1 * MvPolynomial.X 2) := by
  rw [coeff_hurwitzGenFun_three_singletonSecondRow_iter 1]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, pow_one, map_smul,
    cutAndJoinOp_three_X1_cube, smul_smul]
  congr 1
  rw [nsmul_eq_mul, ← map_natCast (algebraMap ℂ (AuxTimeCoeff 0)) 3]
  calc _ = algebraMap ℂ (AuxTimeCoeff 0) ((((3 : ℕ).factorial : ℂ)⁻¹) * (3 : ℕ)) *
          (zPow (AuxTimeCoeff 0) (-2 * ((3 : ℕ) : ℤ)) * zPow (AuxTimeCoeff 0) 2) := by
          rw [map_mul]; ring
    _ = _ := by
          rw [← zPow_add, show (((3 : ℕ).factorial : ℂ)⁻¹ * (3 : ℕ)) = (1 / 2 : ℂ) by norm_num,
            show (-2 * ((3 : ℕ) : ℤ) + 2 : ℤ) = -4 by norm_num]

/-- Degree-$2$ ($u^2$) Taylor coefficient of
$\Phi_0\{z | (u, (2, 1)) | p\}$:
$\frac{1}{2} z^{-2} p_3 + \frac{1}{4} z^{-4} p_1^3$. -/
theorem coeff_two_hurwitzGenFun_three_singletonSecondRow :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)
        (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0) =
      (algebraMap ℂ (AuxTimeCoeff 0) (1 / 2 : ℂ) * zPow (AuxTimeCoeff 0) (-2)) •
          MvPolynomial.X 3 +
        (algebraMap ℂ (AuxTimeCoeff 0) (1 / 4 : ℂ) * zPow (AuxTimeCoeff 0) (-4)) •
          (MvPolynomial.X (1 : ℕ+) ^ 3) := by
  have h1 : cutAndJoinOp (AuxTimeCoeff 0) (TauCeti.Nat.Partition.singletonSecondRow 1)
      ((algebraMap ℂ (AuxTimeCoeff 0) (((3 : ℕ).factorial : ℂ)⁻¹) *
        zPow (AuxTimeCoeff 0) (-2 * ((3 : ℕ) : ℤ))) • (MvPolynomial.X (1 : ℕ+) ^ 3)) =
      (algebraMap ℂ (AuxTimeCoeff 0) (1 / 2 : ℂ) * zPow (AuxTimeCoeff 0) (-4)) •
        (MvPolynomial.X 1 * MvPolynomial.X 2) := by
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, pow_one] using
      (coeff_hurwitzGenFun_three_singletonSecondRow_iter 1).symm.trans
        coeff_one_hurwitzGenFun_three_singletonSecondRow
  rw [coeff_hurwitzGenFun_three_singletonSecondRow_iter 2, pow_two]
  change algebraMap ℚ (AuxTimeCoeff 0) ((2 : ℕ).factorial : ℚ)⁻¹ •
      cutAndJoinOp (AuxTimeCoeff 0) (TauCeti.Nat.Partition.singletonSecondRow 1)
        (cutAndJoinOp (AuxTimeCoeff 0) (TauCeti.Nat.Partition.singletonSecondRow 1) _) = _
  rw [h1, map_smul, cutAndJoinOp_three_X1_mul_X2, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, algebraMap_rat_eq_complex]
  simp only [Nat.factorial_two, Nat.cast_ofNat, Rat.cast_inv, Rat.cast_ofNat, nsmul_eq_mul]
  congr 1
  · congr 1
    rw [← map_ofNat (algebraMap ℂ (AuxTimeCoeff 0)) 2]
    calc _ = algebraMap ℂ (AuxTimeCoeff 0) ((2 : ℂ)⁻¹ * (1 / 2 : ℂ) * 2) *
            (zPow (AuxTimeCoeff 0) (-4) * zPow (AuxTimeCoeff 0) 2) := by
            simp only [map_mul]; ring
      _ = _ := by rw [← zPow_add]; norm_num
  · congr 1; rw [← mul_assoc, ← map_mul]; norm_num

/-- Degree-$3$ ($u^3$) Taylor coefficient of
$\Phi_0\{z | (u, (2, 1)) | p\}$: $\frac{3}{4} z^{-2} p_1 p_2$. -/
theorem coeff_three_hurwitzGenFun_three_singletonSecondRow :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 3)
        (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0) =
      (algebraMap ℂ (AuxTimeCoeff 0) (3 / 4 : ℂ) * zPow (AuxTimeCoeff 0) (-2)) •
        (MvPolynomial.X 1 * MvPolynomial.X 2) := by
  have h2 : (cutAndJoinOp (AuxTimeCoeff 0) (TauCeti.Nat.Partition.singletonSecondRow 1) ^ 2)
      ((algebraMap ℂ (AuxTimeCoeff 0) (((3 : ℕ).factorial : ℂ)⁻¹) *
        zPow (AuxTimeCoeff 0) (-2 * ((3 : ℕ) : ℤ))) • (MvPolynomial.X (1 : ℕ+) ^ 3)) =
      (algebraMap ℂ (AuxTimeCoeff 0) 1 * zPow (AuxTimeCoeff 0) (-2)) • MvPolynomial.X 3 +
        (algebraMap ℂ (AuxTimeCoeff 0) (1 / 2 : ℂ) * zPow (AuxTimeCoeff 0) (-4)) •
          (MvPolynomial.X (1 : ℕ+) ^ 3) := by
    have heq := (coeff_hurwitzGenFun_three_singletonSecondRow_iter 2).symm.trans
      coeff_two_hurwitzGenFun_three_singletonSecondRow
    have hmul2 := congrArg (fun p : GenCoeff 0 ↦ algebraMap ℚ (AuxTimeCoeff 0) 2 • p) heq
    rw [smul_smul, ← map_mul, show (2 : ℚ) * ((2 : ℕ).factorial : ℚ)⁻¹ = 1 by norm_num,
      map_one, one_smul] at hmul2
    rw [hmul2, smul_add, smul_smul, smul_smul, algebraMap_rat_eq_complex]
    congr 2
    · rw [← mul_assoc, ← map_mul, show ((2 : ℚ) : ℂ) * (1 / 2 : ℂ) = 1 by norm_num]
    · rw [← mul_assoc, ← map_mul, show ((2 : ℚ) : ℂ) * (1 / 4 : ℂ) = (1 / 2 : ℂ) by norm_num]
  conv_lhs => rw [coeff_hurwitzGenFun_three_singletonSecondRow_iter 3, pow_succ _ 2]
  change algebraMap ℚ (AuxTimeCoeff 0) ((3 : ℕ).factorial : ℚ)⁻¹ •
      cutAndJoinOp (AuxTimeCoeff 0) (TauCeti.Nat.Partition.singletonSecondRow 1)
        ((cutAndJoinOp (AuxTimeCoeff 0) (TauCeti.Nat.Partition.singletonSecondRow 1) ^ 2) _) = _
  rw [h2, map_add, map_smul, map_smul, cutAndJoinOp_three_X3, cutAndJoinOp_three_X1_cube,
    ← Nat.cast_smul_eq_nsmul (AuxTimeCoeff 0) 3, smul_smul, smul_smul, ← add_smul, smul_smul]
  congr 1
  have hq : algebraMap ℚ (AuxTimeCoeff 0) ((3 : ℕ).factorial : ℚ)⁻¹ =
      algebraMap ℂ (AuxTimeCoeff 0) (1 / 6 : ℂ) := by
    rw [algebraMap_rat_eq_complex]; norm_num
  have hz : zPow (AuxTimeCoeff 0) (-4) * zPow (AuxTimeCoeff 0) 2 = zPow (AuxTimeCoeff 0) (-2) := by
    rw [← zPow_add]; congr 1
  have h3c : (3 : AuxTimeCoeff 0) = algebraMap ℂ (AuxTimeCoeff 0) 3 :=
    (map_ofNat (algebraMap ℂ (AuxTimeCoeff 0)) 3).symm
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [hq, h3c]
  calc _ = algebraMap ℂ (AuxTimeCoeff 0) ((1 / 6 : ℂ) * (3 + (1 / 2 : ℂ) * 3)) *
          zPow (AuxTimeCoeff 0) (-2) := by
          simp only [map_mul, map_add, map_one]; rw [← hz]; ring
    _ = _ := by norm_num

private theorem lt_single_zero_four_iff (m : Fin 1 →₀ ℕ) :
    m < Finsupp.single (0 : Fin 1) 4 ↔
      m = 0 ∨ m = Finsupp.single (0 : Fin 1) 1 ∨ m = Finsupp.single (0 : Fin 1) 2 ∨
        m = Finsupp.single (0 : Fin 1) 3 := by
  constructor
  · intro hm
    obtain ⟨_, ⟨i, hi⟩⟩ := Finsupp.lt_def.mp hm
    have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    have hm0 : m 0 < 4 := by simpa using hi
    have heq : m = Finsupp.single (0 : Fin 1) (m 0) :=
      Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
    interval_cases hval : m 0
    · left; exact Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0, Finsupp.zero_apply, hval]
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (Or.inl heq))
    · exact Or.inr (Or.inr (Or.inr heq))
  · intro hm; rw [Finsupp.lt_def]
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ by simp, ⟨0, by simp⟩⟩
    · exact ⟨fun j ↦ by rw [Subsingleton.elim j 0]; simp, ⟨0, by simp⟩⟩
    · exact ⟨fun j ↦ by rw [Subsingleton.elim j 0]; simp, ⟨0, by simp⟩⟩
    · exact ⟨fun j ↦ by rw [Subsingleton.elim j 0]; simp, ⟨0, by simp⟩⟩

private theorem single_zero_ne_single {a b : ℕ} (hab : a ≠ b) :
    Finsupp.single (0 : Fin 1) a ≠ Finsupp.single (0 : Fin 1) b := fun h ↦
  hab (by simpa using DFunLike.congr_fun h 0)

private theorem single_zero_ne_zero {a : ℕ} (ha : a ≠ 0) :
    Finsupp.single (0 : Fin 1) a ≠ 0 := fun h ↦
  ha (by simpa using DFunLike.congr_fun h 0)

private theorem single_zero_eq_X_pow (R : Type*) [CommSemiring R] (k : ℕ) :
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ k =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) k) 1 :=
  MvPolynomial.X_pow_eq_monomial

/-- Degree-$< 4$ truncation of $\Phi_0\{z | (u, (2, 1)) | p\}$ over `GenCoeff 0`:
$\frac{1}{6} p_1^3 z^{-6} + \frac{1}{2} u p_1 p_2 z^{-4} + \frac{1}{2} u^2 p_3 z^{-2} +
\frac{1}{4} u^2 p_1^3 z^{-4} + \frac{3}{4} u^3 p_1 p_2 z^{-2}$. -/
theorem trunc_four_hurwitzGenFun_three_singletonSecondRow :
    MvPowerSeries.trunc (GenCoeff 0) (Finsupp.single (0 : Fin 1) 4)
        (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0) =
      MvPolynomial.C ((algebraMap ℂ (AuxTimeCoeff 0) (1 / 6 : ℂ) *
          zPow (AuxTimeCoeff 0) (-6)) • (MvPolynomial.X (1 : ℕ+) ^ 3)) +
        MvPolynomial.C ((algebraMap ℂ (AuxTimeCoeff 0) (1 / 2 : ℂ) *
          zPow (AuxTimeCoeff 0) (-4)) • (MvPolynomial.X 1 * MvPolynomial.X 2)) *
          MvPolynomial.X 0 +
        MvPolynomial.C ((algebraMap ℂ (AuxTimeCoeff 0) (1 / 2 : ℂ) *
          zPow (AuxTimeCoeff 0) (-2)) • MvPolynomial.X 3) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C ((algebraMap ℂ (AuxTimeCoeff 0) (1 / 4 : ℂ) *
          zPow (AuxTimeCoeff 0) (-4)) • (MvPolynomial.X (1 : ℕ+) ^ 3)) *
          MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C ((algebraMap ℂ (AuxTimeCoeff 0) (3 / 4 : ℂ) *
          zPow (AuxTimeCoeff 0) (-2)) • (MvPolynomial.X 1 * MvPolynomial.X 2)) *
          MvPolynomial.X 0 ^ 3 := by
  classical
  apply MvPolynomial.ext; intro m
  rw [MvPowerSeries.coeff_trunc]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.C_mul',
    MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_C, single_zero_eq_X_pow,
    MvPolynomial.coeff_X, MvPolynomial.coeff_monomial]
  by_cases hm : m < Finsupp.single (0 : Fin 1) 4
  · rw [ite_eq_left hm]
    rcases (lt_single_zero_four_iff m).mp hm with rfl | rfl | rfl | rfl
    · simp [coeff_zero_hurwitzGenFun_three_singletonSecondRow,
        single_zero_ne_zero (by decide : 1 ≠ 0), single_zero_ne_zero (by decide : 2 ≠ 0),
        single_zero_ne_zero (by decide : 3 ≠ 0)]
    · simp [coeff_one_hurwitzGenFun_three_singletonSecondRow,
        (single_zero_ne_zero (by decide : 1 ≠ 0)).symm,
        single_zero_ne_single (by decide : 2 ≠ 1), single_zero_ne_single (by decide : 3 ≠ 1)]
    · simp [coeff_two_hurwitzGenFun_three_singletonSecondRow,
        (single_zero_ne_zero (by decide : 2 ≠ 0)).symm,
        single_zero_ne_single (by decide : 1 ≠ 2), single_zero_ne_single (by decide : 3 ≠ 2)]
    · simp [coeff_three_hurwitzGenFun_three_singletonSecondRow,
        (single_zero_ne_zero (by decide : 3 ≠ 0)).symm,
        single_zero_ne_single (by decide : 1 ≠ 3), single_zero_ne_single (by decide : 2 ≠ 3)]
  · rw [ite_eq_right hm]
    have h0 : (0 : Fin 1 →₀ ℕ) ≠ m := fun h ↦
      hm ((lt_single_zero_four_iff m).mpr (Or.inl h.symm))
    have h1 : Finsupp.single (0 : Fin 1) 1 ≠ m := fun h ↦
      hm ((lt_single_zero_four_iff m).mpr (Or.inr (Or.inl h.symm)))
    have h2 : Finsupp.single (0 : Fin 1) 2 ≠ m := fun h ↦
      hm ((lt_single_zero_four_iff m).mpr (Or.inr (Or.inr (Or.inl h.symm))))
    have h3 : Finsupp.single (0 : Fin 1) 3 ≠ m := fun h ↦
      hm ((lt_single_zero_four_iff m).mpr (Or.inr (Or.inr (Or.inr h.symm))))
    simp [h0, h1, h2, h3]

/-- Degree-$0$ ($u^0$) Taylor coefficient of the `genCoeffZeroAlgEquiv` image of
$\Phi_0\{z | (u, (2, 1)) | p\}$ in `MvPolynomial ℕ+ (LaurentPolynomial ℂ)`. -/
theorem coeff_zero_map_genCoeffZeroAlgEquiv_three_singletonSecondRow :
    MvPowerSeries.coeff 0 (MvPowerSeries.map genCoeffZeroAlgEquiv.toRingHom
        (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0)) =
      (algebraMap ℂ (LaurentPolynomial ℂ) (1 / 6 : ℂ) * zPow (LaurentPolynomial ℂ) (-6)) •
        (MvPolynomial.X (1 : ℕ+) ^ 3) := by
  rw [MvPowerSeries.coeff_map]
  change genCoeffZeroAlgEquiv (MvPowerSeries.coeff 0 _) = _
  rw [coeff_zero_hurwitzGenFun_three_singletonSecondRow, genCoeffZeroAlgEquiv_smul_zPow, map_pow,
    genCoeffZeroAlgEquiv_X]

/-- Degree-$1$ ($u^1$) Taylor coefficient of the `genCoeffZeroAlgEquiv` image of
$\Phi_0\{z | (u, (2, 1)) | p\}$ in `MvPolynomial ℕ+ (LaurentPolynomial ℂ)`. -/
theorem coeff_one_map_genCoeffZeroAlgEquiv_three_singletonSecondRow :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)
        (MvPowerSeries.map genCoeffZeroAlgEquiv.toRingHom
          (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0)) =
      (algebraMap ℂ (LaurentPolynomial ℂ) (1 / 2 : ℂ) * zPow (LaurentPolynomial ℂ) (-4)) •
        (MvPolynomial.X 1 * MvPolynomial.X 2) := by
  rw [MvPowerSeries.coeff_map]
  change genCoeffZeroAlgEquiv (MvPowerSeries.coeff (Finsupp.single 0 1) _) = _
  rw [coeff_one_hurwitzGenFun_three_singletonSecondRow, genCoeffZeroAlgEquiv_smul_zPow, map_mul,
    genCoeffZeroAlgEquiv_X, genCoeffZeroAlgEquiv_X]

/-- Degree-$2$ ($u^2$) Taylor coefficient of the `genCoeffZeroAlgEquiv` image of
$\Phi_0\{z | (u, (2, 1)) | p\}$ in `MvPolynomial ℕ+ (LaurentPolynomial ℂ)`. -/
theorem coeff_two_map_genCoeffZeroAlgEquiv_three_singletonSecondRow :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)
        (MvPowerSeries.map genCoeffZeroAlgEquiv.toRingHom
          (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0)) =
      (algebraMap ℂ (LaurentPolynomial ℂ) (1 / 2 : ℂ) * zPow (LaurentPolynomial ℂ) (-2)) •
          MvPolynomial.X 3 +
        (algebraMap ℂ (LaurentPolynomial ℂ) (1 / 4 : ℂ) * zPow (LaurentPolynomial ℂ) (-4)) •
          (MvPolynomial.X (1 : ℕ+) ^ 3) := by
  rw [MvPowerSeries.coeff_map]
  change genCoeffZeroAlgEquiv (MvPowerSeries.coeff (Finsupp.single 0 2) _) = _
  rw [coeff_two_hurwitzGenFun_three_singletonSecondRow, map_add, genCoeffZeroAlgEquiv_smul_zPow,
    genCoeffZeroAlgEquiv_smul_zPow, map_pow, genCoeffZeroAlgEquiv_X, genCoeffZeroAlgEquiv_X]

/-- Degree-$3$ ($u^3$) Taylor coefficient of the `genCoeffZeroAlgEquiv` image of
$\Phi_0\{z | (u, (2, 1)) | p\}$ in `MvPolynomial ℕ+ (LaurentPolynomial ℂ)`. -/
theorem coeff_three_map_genCoeffZeroAlgEquiv_three_singletonSecondRow :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 3)
        (MvPowerSeries.map genCoeffZeroAlgEquiv.toRingHom
          (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0)) =
      (algebraMap ℂ (LaurentPolynomial ℂ) (3 / 4 : ℂ) * zPow (LaurentPolynomial ℂ) (-2)) •
        (MvPolynomial.X 1 * MvPolynomial.X 2) := by
  rw [MvPowerSeries.coeff_map]
  change genCoeffZeroAlgEquiv (MvPowerSeries.coeff (Finsupp.single 0 3) _) = _
  rw [coeff_three_hurwitzGenFun_three_singletonSecondRow, genCoeffZeroAlgEquiv_smul_zPow, map_mul,
    genCoeffZeroAlgEquiv_X, genCoeffZeroAlgEquiv_X]

/-- Degree-$< 4$ truncation of the `genCoeffZeroAlgEquiv` image of
$\Phi_0\{z | (u, (2, 1)) | p\}$ in `MvPolynomial (Fin 1) (MvPolynomial ℕ+ (LaurentPolynomial ℂ))`.
-/
theorem trunc_four_map_genCoeffZeroAlgEquiv_hurwitzGenFun_three_singletonSecondRow :
    MvPowerSeries.trunc (MvPolynomial ℕ+ (LaurentPolynomial ℂ)) (Finsupp.single (0 : Fin 1) 4)
        (MvPowerSeries.map genCoeffZeroAlgEquiv.toRingHom
          (hurwitzGenFun 0 ![TauCeti.Nat.Partition.singletonSecondRow 1] 0)) =
      MvPolynomial.C ((algebraMap ℂ (LaurentPolynomial ℂ) (1 / 6 : ℂ) *
          zPow (LaurentPolynomial ℂ) (-6)) • (MvPolynomial.X (1 : ℕ+) ^ 3)) +
        MvPolynomial.C ((algebraMap ℂ (LaurentPolynomial ℂ) (1 / 2 : ℂ) *
          zPow (LaurentPolynomial ℂ) (-4)) • (MvPolynomial.X 1 * MvPolynomial.X 2)) *
          MvPolynomial.X 0 +
        MvPolynomial.C ((algebraMap ℂ (LaurentPolynomial ℂ) (1 / 2 : ℂ) *
          zPow (LaurentPolynomial ℂ) (-2)) • MvPolynomial.X 3) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C ((algebraMap ℂ (LaurentPolynomial ℂ) (1 / 4 : ℂ) *
          zPow (LaurentPolynomial ℂ) (-4)) • (MvPolynomial.X (1 : ℕ+) ^ 3)) *
          MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C ((algebraMap ℂ (LaurentPolynomial ℂ) (3 / 4 : ℂ) *
          zPow (LaurentPolynomial ℂ) (-2)) • (MvPolynomial.X 1 * MvPolynomial.X 2)) *
          MvPolynomial.X 0 ^ 3 := by
  rw [MvPowerSeries.trunc_map, trunc_four_hurwitzGenFun_three_singletonSecondRow]
  simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
  change MvPolynomial.C (genCoeffZeroAlgEquiv _) + MvPolynomial.C (genCoeffZeroAlgEquiv _) * _ +
      MvPolynomial.C (genCoeffZeroAlgEquiv _) * _ +
      MvPolynomial.C (genCoeffZeroAlgEquiv _) * _ +
      MvPolynomial.C (genCoeffZeroAlgEquiv _) * _ = _
  simp only [genCoeffZeroAlgEquiv_smul_zPow, map_mul, map_pow, genCoeffZeroAlgEquiv_X]

end ExampleThree

end Papers.arxiv_1511_00823
