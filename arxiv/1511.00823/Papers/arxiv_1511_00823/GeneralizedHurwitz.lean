module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Zheng, "Genus Expanded Cut-and-Join
   operators and generalized Hurwtiz numbers", arXiv:1511.00823 (v5),
   https://arxiv.org/abs/1511.00823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent
public import Mathlib.Data.Finset.NatAntidiagonal
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.StructureConstants
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

import PaperLib.RepresentationTheory.SymmetricGroup.ThreeIrreducibles
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent

/-!
# Generalized Hurwitz Numbers, Normalized Characters, and Gluing Relations

This module formalizes the representation-theoretic and combinatorial foundations of generalized
Hurwitz numbers under standard Lean axioms, corresponding to Section 2 of Quan Zheng's paper
on genus-expanded cut-and-join operators (`arXiv:1511.00823v5`).

For a target surface genus $g \ge 0$, covering degree $d \ge 0$, and $k$ ramification partitions
$\Delta_1, \dots, \Delta_k \vdash d$, we construct the central class sums
$C_\Delta \in Z(\mathbb{C}[S_d])$, the central commutator sum
$\Omega_d = \sum_{a, b \in S_d} [a, b] \in Z(\mathbb{C}[S_d])$, the normalized irreducible
symmetric-group characters $\phi_\lambda(\Delta) = |C_\Delta| \chi_\lambda(\Delta) / \dim \lambda$,
and the generalized Hurwitz numbers $\mu_g^{h, d}(\Delta_1, \dots, \Delta_k)$. We prove the
monodromy-tuple counting identity, the Burnside--Frobenius--Mednykh character expansion, the
parity-integrality of the source genus $h$ determined by the Riemann--Hurwitz relation, the
power-sum expansion of Schur functions via normalized characters, the gluing/associativity
relation, and explicit low-degree ($d = 2, 3$) character and Hurwitz evaluations.

## Main declarations

* `Papers.arxiv_1511_00823.conjClassCard`,
  `Papers.arxiv_1511_00823.centralClassSum`, `Papers.arxiv_1511_00823.centralClassSumBasis`,
  `Papers.arxiv_1511_00823.irrepDim`, `Papers.arxiv_1511_00823.normalizedChar`:
  conjugacy class cardinalities $|C_\Delta|$, central class-sum basis of $Z(R[S_d])$, complex
  Specht dimensions $\dim \lambda$, normalized characters $\phi_\lambda(\Delta)$, central action on
  Specht block idempotents, and row/column orthogonality.
* `Papers.arxiv_1511_00823.commutatorSum`, `Papers.arxiv_1511_00823.genHurwitzNumber`,
  `Papers.arxiv_1511_00823.genHurwitzNumber_eq_card_monodromyTuples`,
  `Papers.arxiv_1511_00823.genHurwitzNumber_eq_sum_normalizedChar`,
  `Papers.arxiv_1511_00823.genHurwitzNumber_comp_equiv`:
  central commutator sum $\sum_{a, b \in S_d} [a, b]$, monodromy Hurwitz numbers, equivalence with
  surface-group monodromy tuple counts, the Burnside--Frobenius--Mednykh character formula, and
  branch-permutation symmetry.
* `Papers.arxiv_1511_00823.hurwitzFormula`, `Papers.arxiv_1511_00823.hurwitzEulerDefect`,
  `Papers.arxiv_1511_00823.hurwitzGenus`, `Papers.arxiv_1511_00823.hurwitzNumber`,
  `Papers.arxiv_1511_00823.exists_int_eq_of_hurwitzNumber_ne_zero`:
  Riemann--Hurwitz relation, source genus $h$, genus-indexed Hurwitz numbers, and integrality of
  $h$ whenever $\mu_g^{h, d}(\Delta) \ne 0$.
* `Papers.arxiv_1511_00823.sum_normalizedChar_stablePsumPart_eq_stableSchur`,
  `Papers.arxiv_1511_00823.sum_normalizedChar_of_stablePsumPart_eq_of_stableSchur`:
  expansion of stable Schur functions $s_\lambda$ in power sums $p_{\Gamma'}$ via $\phi_\lambda$.
* `Papers.arxiv_1511_00823.genHurwitzNumber_gluing_finAdd`,
  `Papers.arxiv_1511_00823.hurwitzGenus_gluing`,
  `Papers.arxiv_1511_00823.hurwitzNumber_gluing`,
  `Papers.arxiv_1511_00823.hurwitzNumber_gluing_sum_antidiagonal`:
  associativity/gluing formulas for fixed target-genus splittings $g_1 + g_2 = g$ (Lemma 2.1,
  Eq. (11)) and summed over `Finset.antidiagonal g`.
* `Papers.arxiv_1511_00823.commutatorProd_discrepancy_d2_g1`,
  `Papers.arxiv_1511_00823.hurwitzNumber_gluing_sum_discrepancy_d2_g1`:
  small-degree evaluations, the Eq. (7) commutator-product witness, and the antidiagonal
  target-genus summation witness.

## Source correspondence

Source file: `main.tex` (`arXiv:1511.00823v5`, Section 2, lines 164--283):

* Eq. (6) (lines 183--185): `hurwitzFormula`, `hurwitzEulerDefect`, `hurwitzGenus`,
  `hurwitzFormula_iff_eq_hurwitzGenus`, `hurwitzNumber`, `exists_int_eq_of_hurwitzNumber_ne_zero`.
* Eq. (7)--Eq. (9) (lines 196--211): `conjClassCard`, `centralClassSum`, `irrepDim`,
  `normalizedChar`, `commutatorSum`, `genHurwitzNumber`, `genHurwitzNumber_eq_card_monodromyTuples`,
  `genHurwitzNumber_eq_sum_normalizedChar`.
* Eq. (10) (lines 228--231): `sum_normalizedChar_stablePsumPart_eq_stableSchur`,
  `sum_normalizedChar_of_stablePsumPart_eq_of_stableSchur`.
* Lemma 2.1, Eq. (11), Eq. (12), and Eq. (13)--Eq. (14) (lines 238--277):
  `genHurwitzNumber_gluing_finAdd`, `hurwitzGenus_gluing`, `hurwitzNumber_gluing`,
  `hurwitzNumber_gluing_sum_antidiagonal`.

## Formalization notes

* **Commutator sum vs. commutator product in Eq. (7) (`main.tex:196--199`)**: Eq. (7) prints
  $\frac{1}{d!}[1]\prod_{j=1}^g \prod_{a_j, b_j \in S_d} [a_j, b_j] C_{\Delta_1} \cdots
  C_{\Delta_k}$ with a product $\prod_{a_j, b_j \in S_d}$ in place of the sum
  $\sum_{a_j, b_j \in S_d} [a_j, b_j]$ (`commutatorSum`). For $d = 2, g = 1, k = 0$, every
  commutator in $S_2$ is $1$, so the literal product yields $1 / 2$ for every ordering of
  $S_2 \times S_2$, whereas the Burnside--Frobenius--Mednykh character sum (Eq. (8),
  `main.tex:204--207`) and monodromy count yield $2$ (`commutatorProd_discrepancy_d2_g1`).
* **Fixed target-genus split in Lemma 2.1, Eq. (11) (`main.tex:238--242`)**: Lemma 2.1 states the
  gluing identity for a fixed split $g = g_1 + g_2$ (`hurwitzNumber_gluing`). For completeness,
  `hurwitzNumber_gluing_sum_antidiagonal` and `hurwitzNumber_gluing_sum_discrepancy_d2_g1` record
  that summing over all $g + 1$ pairs $(g_1, g_2) \in \mathrm{antidiagonal}(g)$ multiplies the
  right-hand side by $g + 1$ (giving $4 \ne 2$ at $d = 2, g = 1$).
-/

public section

open scoped BigOperators DirectSum MonoidAlgebra

namespace Papers.arxiv_1511_00823

/-! ### Section 1: Conjugacy class sizes, central class sums, Specht dimensions, and characters -/

section ClassAndCharacters

/-- The cardinality $|C_\Delta|$ of the conjugacy class of $S_d = \mathrm{Perm}(\mathrm{Fin}\, d)$
consisting of permutations with cycle partition $\Delta \vdash d$. -/
noncomputable def conjClassCard {d : ℕ} (Δ : d.Partition) : ℕ :=
  Nat.card (TauCeti.partitionEquivConjClasses d Δ).carrier

/-- Definitional unfolding of `conjClassCard`. -/
theorem conjClassCard_def {d : ℕ} (Δ : d.Partition) :
    conjClassCard Δ = Nat.card (TauCeti.partitionEquivConjClasses d Δ).carrier := (rfl)

/-- Orbit-stabilizer identity $|C_\Delta| \cdot z_\Delta = d!$ for conjugacy classes in $S_d$. -/
theorem conjClassCard_mul_zPart {d : ℕ} (Δ : d.Partition) :
    conjClassCard Δ * TauCeti.zPart Δ = d.factorial :=
  TauCeti.card_carrier_partitionEquivConjClasses_mul_zPart Δ

/-- Quotient formula $|C_\Delta| = d! / z_\Delta$ for conjugacy class sizes in $S_d$. -/
theorem conjClassCard_eq_div_zPart {d : ℕ} (Δ : d.Partition) :
    conjClassCard Δ = d.factorial / TauCeti.zPart Δ :=
  TauCeti.card_carrier_partitionEquivConjClasses Δ

/-- Every conjugacy class in $S_d$ has strictly positive cardinality. -/
theorem conjClassCard_pos {d : ℕ} (Δ : d.Partition) : 0 < conjClassCard Δ :=
  Nat.pos_of_ne_zero fun h0 ↦
    d.factorial_ne_zero (by simpa [h0] using (conjClassCard_mul_zPart Δ).symm)

/-- Every conjugacy class cardinality $|C_\Delta|$ is nonzero. -/
theorem conjClassCard_ne_zero {d : ℕ} (Δ : d.Partition) : conjClassCard Δ ≠ 0 :=
  (conjClassCard_pos Δ).ne'

/-- The conjugacy class attached to $(1^d)$ is the singleton class of the identity permutation. -/
@[simp, grind =]
theorem partitionEquivConjClasses_ones (d : ℕ) :
    TauCeti.partitionEquivConjClasses d (TauCeti.Nat.Partition.ones d) =
      ConjClasses.mk (1 : Equiv.Perm (Fin d)) := by
  apply (TauCeti.partitionEquivConjClasses d).symm.injective; rw [Equiv.symm_apply_apply]
  apply Nat.Partition.ext
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition]
  simp [TauCeti.Nat.Partition.ones_parts]

@[simp, grind =]
theorem conjClassCard_ones (d : ℕ) : conjClassCard (TauCeti.Nat.Partition.ones d) = 1 := by
  have hcar : (ConjClasses.mk (1 : Equiv.Perm (Fin d))).carrier = {1} := by ext x; simp
  rw [conjClassCard_def, partitionEquivConjClasses_ones, hcar]; simp

/-- The centralizer weight of $(1^d)$ equals $d!$. -/
@[simp, grind =]
theorem zPart_ones (d : ℕ) : TauCeti.zPart (TauCeti.Nat.Partition.ones d) = d.factorial := by
  simpa using conjClassCard_mul_zPart (TauCeti.Nat.Partition.ones d)

/-- The conjugacy class of $d$-cycles (partition $(d)$) has cardinality $(d - 1)!$. -/
theorem conjClassCard_indiscrete (d : ℕ) :
    conjClassCard (Nat.Partition.indiscrete d) = (d - 1).factorial := by
  rw [conjClassCard_eq_div_zPart]
  rcases eq_or_ne d 0 with rfl | hd
  · rw [Subsingleton.elim (Nat.Partition.indiscrete 0) (TauCeti.Nat.Partition.ones 0), zPart_ones]
    simp
  · rw [TauCeti.zPart_indiscrete hd]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd)
      (by rw [mul_comm, Nat.mul_factorial_pred hd])

/-- The central conjugacy-class sum $C_\Delta \in Z(R[S_d])$ associated with $\Delta \vdash d$. -/
noncomputable def centralClassSum (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin d))) :=
  TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses d Δ)

/-- Definitional unfolding of `centralClassSum`. -/
theorem centralClassSum_def (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    centralClassSum R Δ = TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses d Δ) := (rfl)

@[simp, grind =]
theorem centralClassSum_coe (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    (centralClassSum R Δ : MonoidAlgebra R (Equiv.Perm (Fin d))) =
      TauCeti.classSum R (TauCeti.partitionEquivConjClasses d Δ) := by
  rw [centralClassSum_def, TauCeti.classSumCenter_coe]

@[simp, grind =]
theorem centralClassSum_ones (R : Type*) [CommSemiring R] (d : ℕ) :
    centralClassSum R (TauCeti.Nat.Partition.ones d) = 1 := by
  rw [centralClassSum_def, partitionEquivConjClasses_ones, TauCeti.classSumCenter_mk_one]

/-- The partition-indexed basis $(C_\Delta)_{\Delta \vdash d}$ of the center $Z(R[S_d])$. -/
noncomputable def centralClassSumBasis (R : Type*) [CommSemiring R] (d : ℕ) :
    Module.Basis d.Partition R (Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin d)))) :=
  (TauCeti.classSumBasis (G := Equiv.Perm (Fin d)) (k := R)).reindex
    (TauCeti.partitionEquivConjClasses d).symm

/-- Definitional unfolding of `centralClassSumBasis`. -/
theorem centralClassSumBasis_def (R : Type*) [CommSemiring R] (d : ℕ) :
    centralClassSumBasis R d =
      (TauCeti.classSumBasis (G := Equiv.Perm (Fin d)) (k := R)).reindex
        (TauCeti.partitionEquivConjClasses d).symm := (rfl)

@[simp, grind =]
theorem centralClassSumBasis_apply (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    centralClassSumBasis R d Δ = centralClassSum R Δ := by
  rw [centralClassSumBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm,
    TauCeti.classSumBasis_apply, centralClassSum_def]

/-- Structure-constant multiplication expansion for central class sums in $Z(R[S_d])$. -/
theorem centralClassSum_mul (R : Type*) [CommSemiring R] {d : ℕ} (Δ₁ Δ₂ : d.Partition) :
    centralClassSum R Δ₁ * centralClassSum R Δ₂ =
      ∑ Δ₃ : d.Partition,
        (TauCeti.structureConstant (TauCeti.partitionEquivConjClasses d Δ₁)
          (TauCeti.partitionEquivConjClasses d Δ₂)
          (TauCeti.partitionEquivConjClasses d Δ₃) : R) • centralClassSum R Δ₃ := by
  rw [centralClassSum_def, centralClassSum_def, TauCeti.classSumCenter_mul,
    ← Equiv.sum_comp (TauCeti.partitionEquivConjClasses d)]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The complex dimension $\dim \lambda = \dim_{\mathbb{C}} S_{\mathbb{C}}^\lambda$ of the
irreducible symmetric-group representation indexed by $\lambda \vdash d$. -/
noncomputable def irrepDim {d : ℕ} (lam : d.Partition) : ℕ :=
  Module.finrank ℂ (TauCeti.spechtModuleℂ lam)

/-- Definitional unfolding of `irrepDim`. -/
theorem irrepDim_def {d : ℕ} (lam : d.Partition) :
    irrepDim lam = Module.finrank ℂ (TauCeti.spechtModuleℂ lam) := (rfl)

/-- The complex Specht dimension equals the rational Specht dimension. -/
theorem irrepDim_eq_finrank_rat {d : ℕ} (lam : d.Partition) :
    irrepDim lam = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) :=
  TauCeti.finrank_spechtModuleℂ lam

/-- Every irreducible Specht dimension $\dim \lambda$ is strictly positive. -/
theorem irrepDim_pos {d : ℕ} (lam : d.Partition) : 0 < irrepDim lam := by
  rw [irrepDim_eq_finrank_rat]; exact TauCeti.finrank_spechtModule_pos lam

/-- Every irreducible Specht dimension $\dim \lambda$ is nonzero. -/
theorem irrepDim_ne_zero {d : ℕ} (lam : d.Partition) : irrepDim lam ≠ 0 :=
  (irrepDim_pos lam).ne'

@[simp, grind =]
theorem irrepDim_indiscrete (d : ℕ) : irrepDim (Nat.Partition.indiscrete d) = 1 := by
  rw [irrepDim_eq_finrank_rat, TauCeti.finrank_spechtModule_indiscrete]

@[simp, grind =]
theorem irrepDim_ones (d : ℕ) : irrepDim (TauCeti.Nat.Partition.ones d) = 1 := by
  rw [irrepDim_eq_finrank_rat, TauCeti.finrank_spechtModule_ones]

@[simp, grind =]
theorem irrepDim_singletonSecondRow (n : ℕ) :
    irrepDim (TauCeti.Nat.Partition.singletonSecondRow n) = n + 1 := by
  rw [irrepDim_eq_finrank_rat, TauCeti.finrank_spechtModule_singletonSecondRow]

/-- Burnside--Wedderburn sum of squares $\sum_{\lambda \vdash d} (\dim \lambda)^2 = d!$. -/
theorem sum_irrepDim_sq (d : ℕ) : ∑ lam : d.Partition, irrepDim lam ^ 2 = d.factorial := by
  simp_rw [irrepDim_eq_finrank_rat]; exact TauCeti.sum_finrank_spechtModule_sq d

/-- The Specht character evaluated at the identity partition $(1^d)$ equals $\dim \lambda$. -/
@[simp, grind =]
theorem spechtCharValue_ones_right {d : ℕ} (lam : d.Partition) :
    TauCeti.spechtCharValue lam (TauCeti.Nat.Partition.ones d) = (irrepDim lam : ℤ) := by
  rw [TauCeti.spechtCharValue_eq_spechtChar lam (TauCeti.Nat.Partition.ones d)
    (partitionEquivConjClasses_ones d).symm, TauCeti.spechtChar_one, irrepDim_eq_finrank_rat]

/-- The normalized irreducible character
$\phi_\lambda(\Delta) = |C_\Delta| \chi_\lambda(\Delta) / \dim \lambda \in \mathbb{C}$ of $S_d$. -/
noncomputable def normalizedChar {d : ℕ} (lam Δ : d.Partition) : ℂ :=
  ((conjClassCard Δ : ℂ) * (TauCeti.spechtCharValue lam Δ : ℂ)) / (irrepDim lam : ℂ)

/-- Definitional unfolding of `normalizedChar`. -/
theorem normalizedChar_def {d : ℕ} (lam Δ : d.Partition) :
    normalizedChar lam Δ =
      ((conjClassCard Δ : ℂ) * (TauCeti.spechtCharValue lam Δ : ℂ)) / (irrepDim lam : ℂ) := (rfl)

@[simp, grind =]
theorem normalizedChar_ones {d : ℕ} (lam : d.Partition) :
    normalizedChar lam (TauCeti.Nat.Partition.ones d) = 1 := by
  have hdim : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  rw [normalizedChar_def, conjClassCard_ones, spechtCharValue_ones_right, Nat.cast_one, one_mul,
    Int.cast_natCast, div_self hdim]

@[simp, grind =]
theorem normalizedChar_indiscrete_left {d : ℕ} (Δ : d.Partition) :
    normalizedChar (Nat.Partition.indiscrete d) Δ = (conjClassCard Δ : ℂ) := by
  rw [normalizedChar_def, TauCeti.spechtCharValue_indiscrete, irrepDim_indiscrete]; simp

@[simp, grind =]
theorem normalizedChar_ones_left {d : ℕ} (Δ : d.Partition) :
    normalizedChar (TauCeti.Nat.Partition.ones d) Δ =
      (conjClassCard Δ : ℂ) * (-1 : ℂ) ^ (d + Δ.parts.card) := by
  rw [normalizedChar_def, TauCeti.spechtCharValue_ones, irrepDim_ones]; simp

private noncomputable instance instInvertibleCardPermℂ (d : ℕ) :
    Invertible (Nat.card (Equiv.Perm (Fin d)) : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private instance instNeZeroFactorialℂ (d : ℕ) : NeZero (d.factorial : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr d.factorial_ne_zero⟩

private noncomputable abbrev spechtRepℂ {d : ℕ} (lam : d.Partition) :
    Representation ℂ (Equiv.Perm (Fin d)) (TauCeti.spechtModuleℂ lam) :=
  (TauCeti.spechtModuleℂ lam).ρ

private instance instIsIrreducibleSpechtModuleℂ {d : ℕ} (lam : d.Partition) :
    (spechtRepℂ lam).IsIrreducible :=
  FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)

private theorem coeff_of_mul {G : Type*} [Group G] (g : G) (b : MonoidAlgebra ℂ G) (x : G) :
    (MonoidAlgebra.of ℂ G g * b).coeff x = b.coeff (g⁻¹ * x) := by
  classical
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv =>
    rw [mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hu, hv]
  | single h r =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_inv_mul_iff_mul_eq]

private theorem spechtBlockIdempotent_eq_primitiveCentralIdempotent {d : ℕ} (lam : d.Partition) :
    TauCeti.spechtBlockIdempotent ℂ lam =
      TauCeti.Representation.primitiveCentralIdempotent (spechtRepℂ lam) := by
  ext g
  rw [TauCeti.spechtBlockIdempotent_coeff,
    TauCeti.Representation.primitiveCentralIdempotent_coeff, Nat.card_perm, Nat.card_fin]
  have h1 : (spechtRepℂ lam).character 1 =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) := by
    change (TauCeti.spechtModuleℂ lam).character 1 = _
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_one, Int.cast_natCast]
  have hg : (spechtRepℂ lam).character g⁻¹ = (TauCeti.spechtChar lam g : ℂ) := by
    change (TauCeti.spechtModuleℂ lam).character g⁻¹ = _
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_inv]
  rw [h1, hg]

private theorem mul_characterSum_coeff {G V : Type*} [Group G] [Fintype G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (a : MonoidAlgebra ℂ G) (x : G) :
    (a * TauCeti.Representation.characterSum ρ).coeff x =
      LinearMap.trace ℂ V (ρ x⁻¹ * ρ.asAlgebraHom a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [coeff_of_mul, TauCeti.Representation.characterSum_coeff, mul_inv_rev, inv_inv,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one, ← map_mul ρ]; rfl
  | add _ _ hu hv =>
    rw [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hv, map_add, mul_add, map_add]
  | smul _ _ hu =>
    rw [Algebra.smul_mul_assoc, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, hu, map_smul,
      mul_smul_comm, map_smul, smul_eq_mul]

private theorem center_mul_spechtBlockIdempotent {d : ℕ}
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) (lam : d.Partition) :
    (z : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) * TauCeti.spechtBlockIdempotent ℂ lam =
      TauCeti.Representation.centralCharacter (spechtRepℂ lam) z •
        TauCeti.spechtBlockIdempotent ℂ lam := by
  have hchar : (z : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) *
      TauCeti.Representation.characterSum (spechtRepℂ lam) =
      TauCeti.Representation.centralCharacter (spechtRepℂ lam) z •
        TauCeti.Representation.characterSum (spechtRepℂ lam) := by
    ext x
    rw [mul_characterSum_coeff, TauCeti.Representation.asAlgebraHom_center,
      ← Module.End.one_eq_id, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
      MonoidAlgebra.coeff_smul_apply, TauCeti.Representation.characterSum_coeff, smul_eq_mul]; rfl
  have hpci : TauCeti.Representation.primitiveCentralIdempotent (spechtRepℂ lam) =
      ((Nat.card (Equiv.Perm (Fin d)) : ℂ)⁻¹ * (spechtRepℂ lam).character 1) •
        TauCeti.Representation.characterSum (spechtRepℂ lam) := by
    rw [← TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
      TauCeti.Representation.primitiveCentralIdempotentCenter_eq_smul, SetLike.val_smul,
      TauCeti.Representation.characterSumCenter_coe]
  rw [spechtBlockIdempotent_eq_primitiveCentralIdempotent, hpci, mul_smul_comm, hchar, smul_comm]

/-- Multiplying the Specht block idempotent $e_\lambda$ by the central class sum $C_\Delta$
scales $e_\lambda$ by the normalized character $\phi_\lambda(\Delta)$. -/
theorem centralClassSum_mul_spechtBlockIdempotent {d : ℕ} (lam Δ : d.Partition) :
    (centralClassSum ℂ Δ : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) *
        TauCeti.spechtBlockIdempotent ℂ lam =
      normalizedChar lam Δ • TauCeti.spechtBlockIdempotent ℂ lam := by
  rw [center_mul_spechtBlockIdempotent (centralClassSum ℂ Δ) lam]
  congr 1
  obtain ⟨g, hg⟩ := (TauCeti.partitionEquivConjClasses d Δ).exists_rep
  have h1 : (spechtRepℂ lam).character 1 = (irrepDim lam : ℂ) := by
    change (TauCeti.spechtModuleℂ lam).character 1 = _
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_one, irrepDim_eq_finrank_rat,
      Int.cast_natCast]
  have hne : (spechtRepℂ lam).character 1 ≠ 0 := h1 ▸ Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  rw [centralClassSum_def, TauCeti.Representation.centralCharacter_classSumCenter _ hg hne, h1,
    normalizedChar_def, conjClassCard_def]
  congr 2
  change (TauCeti.spechtModuleℂ lam).character g = _
  rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtCharValue_eq_spechtChar lam Δ hg]

private theorem sum_cast_symmetricCharacterTable_row {d : ℕ} (lam kap : d.Partition) :
    (∑ Δ : d.Partition, ((d.factorial / TauCeti.zPart Δ : ℕ) : ℂ) *
        (TauCeti.symmetricCharacterTable d lam Δ : ℂ) *
        (TauCeti.symmetricCharacterTable d kap Δ : ℂ)) =
      if lam = kap then (d.factorial : ℂ) else 0 := by
  have hcast : (∑ Δ : d.Partition, ((d.factorial / TauCeti.zPart Δ : ℕ) : ℂ) *
        (TauCeti.symmetricCharacterTable d lam Δ : ℂ) *
        (TauCeti.symmetricCharacterTable d kap Δ : ℂ)) =
      ((∑ Δ : d.Partition, ((d.factorial / TauCeti.zPart Δ : ℕ) : ℤ) *
        TauCeti.symmetricCharacterTable d lam Δ *
        TauCeti.symmetricCharacterTable d kap Δ : ℤ) : ℂ) := by
    push_cast; rfl
  rw [hcast, TauCeti.symmetricCharacterTable_row_orthogonality]
  split_ifs <;> simp

/-- Row orthogonality for normalized symmetric-group characters:
$\sum_{\Delta \vdash d} \phi_\lambda(\Delta) \frac{d!}{|C_\Delta|} \phi_\kappa(\Delta) =
(d! / \dim \lambda)^2 \delta_{\lambda, \kappa}$. -/
theorem sum_normalizedChar_mul_div_conjClassCard {d : ℕ} (lam kap : d.Partition) :
    ∑ Δ : d.Partition,
        normalizedChar lam Δ * ((d.factorial : ℂ) / (conjClassCard Δ : ℂ)) *
          normalizedChar kap Δ =
      if lam = kap then ((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ 2 else 0 := by
  have hl : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  have hk : (irrepDim kap : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero kap)
  have hterm : ∀ Δ : d.Partition,
      normalizedChar lam Δ * ((d.factorial : ℂ) / (conjClassCard Δ : ℂ)) * normalizedChar kap Δ =
        ((d.factorial : ℂ) / ((irrepDim lam : ℂ) * (irrepDim kap : ℂ))) *
          (((d.factorial / TauCeti.zPart Δ : ℕ) : ℂ) *
            (TauCeti.symmetricCharacterTable d lam Δ : ℂ) *
            (TauCeti.symmetricCharacterTable d kap Δ : ℂ)) := fun Δ ↦ by
    have hc : (conjClassCard Δ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (conjClassCard_ne_zero Δ)
    rw [normalizedChar_def, normalizedChar_def, TauCeti.symmetricCharacterTable_apply,
      TauCeti.symmetricCharacterTable_apply, ← conjClassCard_eq_div_zPart]
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, sum_cast_symmetricCharacterTable_row]
  rcases eq_or_ne lam kap with rfl | hne
  · rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp
  · rw [ite_eq_right hne, ite_eq_right hne, mul_zero]

/-- Column orthogonality for normalized symmetric-group characters:
$\sum_{\lambda \vdash d} (\dim \lambda / d!)^2 \phi_\lambda(\Delta_1) \phi_\lambda(\Delta_2) =
(|C_{\Delta_1}| / d!) \delta_{\Delta_1, \Delta_2}$. -/
theorem sum_irrepDim_sq_div_mul_normalizedChar {d : ℕ} (Δ₁ Δ₂ : d.Partition) :
    ∑ lam : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
          normalizedChar lam Δ₁ * normalizedChar lam Δ₂ =
      if Δ₁ = Δ₂ then (conjClassCard Δ₁ : ℂ) / (d.factorial : ℂ) else 0 := by
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hterm : ∀ lam : d.Partition,
      ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 *
          normalizedChar lam Δ₁ * normalizedChar lam Δ₂ =
        (((conjClassCard Δ₁ : ℂ) * (conjClassCard Δ₂ : ℂ)) / (d.factorial : ℂ) ^ 2) *
          ((TauCeti.symmetricCharacterTable d lam Δ₁ : ℂ) *
            (TauCeti.symmetricCharacterTable d lam Δ₂ : ℂ)) := fun lam ↦ by
    have hl : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
    rw [normalizedChar_def, normalizedChar_def, TauCeti.symmetricCharacterTable_apply,
      TauCeti.symmetricCharacterTable_apply]
    field_simp
  simp_rw [hterm, ← Finset.mul_sum]
  have hcol : (∑ lam : d.Partition, (TauCeti.symmetricCharacterTable d lam Δ₁ : ℂ) *
        (TauCeti.symmetricCharacterTable d lam Δ₂ : ℂ)) =
      if Δ₁ = Δ₂ then (TauCeti.zPart Δ₁ : ℂ) else 0 := by
    have hc : (∑ lam : d.Partition, (TauCeti.symmetricCharacterTable d lam Δ₁ : ℂ) *
          (TauCeti.symmetricCharacterTable d lam Δ₂ : ℂ)) =
        ((∑ lam : d.Partition, TauCeti.symmetricCharacterTable d lam Δ₁ *
          TauCeti.symmetricCharacterTable d lam Δ₂ : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hc, TauCeti.symmetricCharacterTable_column_orthogonality]
    split_ifs <;> simp
  rw [hcol]
  rcases eq_or_ne Δ₁ Δ₂ with rfl | hne
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    have hcz : (conjClassCard Δ₁ : ℂ) * (TauCeti.zPart Δ₁ : ℂ) = (d.factorial : ℂ) := by
      exact_mod_cast conjClassCard_mul_zPart Δ₁
    calc (((conjClassCard Δ₁ : ℂ) * (conjClassCard Δ₁ : ℂ)) / (d.factorial : ℂ) ^ 2) *
          (TauCeti.zPart Δ₁ : ℂ)
        = (conjClassCard Δ₁ : ℂ) * ((conjClassCard Δ₁ : ℂ) * (TauCeti.zPart Δ₁ : ℂ)) /
            (d.factorial : ℂ) ^ 2 := by ring
      _ = (conjClassCard Δ₁ : ℂ) / (d.factorial : ℂ) := by rw [hcz]; field_simp
  · rw [ite_eq_right hne, ite_eq_right hne, mul_zero]

/-- Single-factor normalized character orthogonality against the identity partition $(1^d)$. -/
theorem sum_irrepDim_sq_div_mul_normalizedChar_single {d : ℕ} (Δ : d.Partition) :
    ∑ lam : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ 2 * normalizedChar lam Δ =
      if Δ = TauCeti.Nat.Partition.ones d then ((d.factorial : ℂ))⁻¹ else 0 := by
  have h := sum_irrepDim_sq_div_mul_normalizedChar Δ (TauCeti.Nat.Partition.ones d)
  simp only [normalizedChar_ones, mul_one] at h
  rw [h]
  split_ifs with h1
  · subst h1; rw [conjClassCard_ones, Nat.cast_one, one_div]
  · rfl

end ClassAndCharacters

/-! ### Section 2: Commutator sum, monodromy Hurwitz numbers, and character formula -/

section MonodromyAndMednykh

/-- The central commutator sum
$\Omega_d = \sum_{a, b \in S_d} a b a^{-1} b^{-1} \in R[S_d]$. -/
noncomputable def commutatorSum (R : Type*) [CommSemiring R] (d : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin d)) :=
  ∑ a : Equiv.Perm (Fin d), ∑ b : Equiv.Perm (Fin d),
    MonoidAlgebra.of R _ (a * b * a⁻¹ * b⁻¹)

/-- Definitional unfolding of `commutatorSum`. -/
theorem commutatorSum_def (R : Type*) [CommSemiring R] (d : ℕ) :
    commutatorSum R d =
      ∑ a : Equiv.Perm (Fin d), ∑ b : Equiv.Perm (Fin d),
        MonoidAlgebra.of R _ (a * b * a⁻¹ * b⁻¹) := (rfl)

/-- For every commutative semiring $R$, `commutatorSum R d` lies in the center of $R[S_d]$. -/
theorem commutatorSum_mem_center (R : Type*) [CommSemiring R] (d : ℕ) :
    commutatorSum R d ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin d))) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [commutatorSum_def, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← (MonoidAlgebra.of R (Equiv.Perm (Fin d))).map_mul]
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv
      (fun a ↦ ∑ b : Equiv.Perm (Fin d), MonoidAlgebra.of R _ (g * (a * b * a⁻¹ * b⁻¹)))
      (fun a ↦ ∑ b : Equiv.Perm (Fin d), MonoidAlgebra.of R _ (a * b * a⁻¹ * b⁻¹ * g)) fun a ↦
      Fintype.sum_equiv (MulAut.conj g).toEquiv
        (fun b ↦ MonoidAlgebra.of R _ (g * (a * b * a⁻¹ * b⁻¹)))
        (fun b ↦ MonoidAlgebra.of R _
          ((MulAut.conj g a) * b * (MulAut.conj g a)⁻¹ * b⁻¹ * g)) fun b ↦
        congrArg (MonoidAlgebra.of R _) ?_
    simp [mul_assoc]
  | add _ _ hu hv => rw [add_mul, mul_add, hu, hv]
  | smul _ _ hu => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu]

private noncomputable def conjGroupSum {d : ℕ} (g : Equiv.Perm (Fin d)) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :=
  ⟨∑ b : Equiv.Perm (Fin d), MonoidAlgebra.of ℂ _ (b * g * b⁻¹), by
    rw [Subalgebra.mem_center_iff]
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of h =>
      rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [← (MonoidAlgebra.of ℂ (Equiv.Perm (Fin d))).map_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft h)
        (fun b ↦ MonoidAlgebra.of ℂ _ (h * (b * g * b⁻¹)))
        (fun b ↦ MonoidAlgebra.of ℂ _ (b * g * b⁻¹ * h)) fun b ↦
        congrArg (MonoidAlgebra.of ℂ _) (by simp [mul_assoc])
    | add _ _ hu hv => rw [add_mul, mul_add, hu, hv]
    | smul _ _ hu => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu]⟩

private theorem centralCharacter_conjGroupSum_mul_irrepDim {d : ℕ} (lam : d.Partition)
    (g : Equiv.Perm (Fin d)) :
    TauCeti.Representation.centralCharacter (spechtRepℂ lam) (conjGroupSum g) *
        (irrepDim lam : ℂ) =
      (d.factorial : ℂ) * (TauCeti.spechtChar lam g : ℂ) := by
  rw [irrepDim_def,
    ← TauCeti.Representation.trace_asAlgebraHom_center (spechtRepℂ lam) (conjGroupSum g)]
  change LinearMap.trace ℂ _
      ((spechtRepℂ lam).asAlgebraHom
        (∑ b : Equiv.Perm (Fin d), MonoidAlgebra.of ℂ _ (b * g * b⁻¹))) = _
  rw [map_sum, map_sum]
  have htr : ∀ b : Equiv.Perm (Fin d),
      LinearMap.trace ℂ _ ((spechtRepℂ lam).asAlgebraHom (MonoidAlgebra.of ℂ _ (b * g * b⁻¹))) =
        (TauCeti.spechtChar lam g : ℂ) := fun b ↦ by
    rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
    change (TauCeti.spechtModuleℂ lam).character (b * g * b⁻¹) = _
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_conj]
  simp_rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Multiplying the Specht block idempotent $e_\lambda$ by `commutatorSum ℂ d` scales $e_\lambda$
by $(d! / \dim \lambda)^2$. -/
theorem commutatorSum_mul_spechtBlockIdempotent {d : ℕ} (lam : d.Partition) :
    commutatorSum ℂ d * TauCeti.spechtBlockIdempotent ℂ lam =
      (((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ 2) • TauCeti.spechtBlockIdempotent ℂ lam := by
  let Ω : Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :=
    ⟨commutatorSum ℂ d, commutatorSum_mem_center ℂ d⟩
  change (Ω : MonoidAlgebra ℂ _) * TauCeti.spechtBlockIdempotent ℂ lam = _
  rw [center_mul_spechtBlockIdempotent Ω lam]
  congr 1
  have hdim : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  have hΩ_eq : (Ω : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) =
      ∑ a : Equiv.Perm (Fin d),
        MonoidAlgebra.of ℂ _ a * (conjGroupSum a⁻¹ : MonoidAlgebra ℂ _) := by
    change commutatorSum ℂ d = _
    rw [commutatorSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change _ =
      MonoidAlgebra.of ℂ _ a * ∑ b : Equiv.Perm (Fin d), MonoidAlgebra.of ℂ _ (b * a⁻¹ * b⁻¹)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [← (MonoidAlgebra.of ℂ (Equiv.Perm (Fin d))).map_mul]; simp [mul_assoc]
  have htrace := TauCeti.Representation.trace_asAlgebraHom_center (spechtRepℂ lam) Ω
  rw [← irrepDim_def, hΩ_eq, map_sum, map_sum] at htrace
  have hterm : ∀ a : Equiv.Perm (Fin d),
      LinearMap.trace ℂ _
          ((spechtRepℂ lam).asAlgebraHom
            (MonoidAlgebra.of ℂ _ a * (conjGroupSum a⁻¹ : MonoidAlgebra ℂ _))) =
        TauCeti.Representation.centralCharacter (spechtRepℂ lam) (conjGroupSum a⁻¹) *
          (TauCeti.spechtChar lam a : ℂ) := fun a ↦ by
    rw [map_mul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one,
      TauCeti.Representation.asAlgebraHom_center, ← Module.End.one_eq_id, mul_smul_comm, mul_one,
      map_smul, smul_eq_mul]
    congr 1
    change (TauCeti.spechtModuleℂ lam).character a = _
    rw [TauCeti.character_spechtModuleℂ_intCast]
  simp_rw [hterm] at htrace
  have hmul_sq :
      TauCeti.Representation.centralCharacter (spechtRepℂ lam) Ω * (irrepDim lam : ℂ) ^ 2 =
        (d.factorial : ℂ) ^ 2 := by
    calc TauCeti.Representation.centralCharacter (spechtRepℂ lam) Ω * (irrepDim lam : ℂ) ^ 2
        = (TauCeti.Representation.centralCharacter (spechtRepℂ lam) Ω * (irrepDim lam : ℂ)) *
            (irrepDim lam : ℂ) := by ring
      _ = ∑ a : Equiv.Perm (Fin d),
            (TauCeti.Representation.centralCharacter (spechtRepℂ lam) (conjGroupSum a⁻¹) *
              (irrepDim lam : ℂ)) * (TauCeti.spechtChar lam a : ℂ) := by
          rw [← htrace, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (d.factorial : ℂ) * ∑ a : Equiv.Perm (Fin d),
            (TauCeti.spechtChar lam a : ℂ) * (TauCeti.spechtChar lam a : ℂ) := by
          simp_rw [centralCharacter_conjGroupSum_mul_irrepDim, TauCeti.spechtChar_inv, mul_assoc,
            ← Finset.mul_sum]
      _ = (d.factorial : ℂ) ^ 2 := by
          have horth : (∑ a : Equiv.Perm (Fin d),
                (TauCeti.spechtChar lam a : ℂ) * (TauCeti.spechtChar lam a : ℂ)) =
              ((∑ a : Equiv.Perm (Fin d),
                TauCeti.spechtChar lam a * TauCeti.spechtChar lam a : ℤ) : ℂ) := by
            push_cast; rfl
          rw [horth, TauCeti.sum_mul_spechtChar, ite_eq_left rfl, Int.cast_natCast, sq]
  exact mul_right_cancel₀ (pow_ne_zero 2 hdim) (by rw [hmul_sq]; field_simp)

private theorem commutatorSum_pow_mul_spechtBlockIdempotent (g : ℕ) {d : ℕ} (lam : d.Partition) :
    commutatorSum ℂ d ^ g * TauCeti.spechtBlockIdempotent ℂ lam =
      (((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ (2 * g)) •
        TauCeti.spechtBlockIdempotent ℂ lam := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [pow_succ, mul_assoc, commutatorSum_mul_spechtBlockIdempotent, mul_smul_comm, ih,
      smul_smul, ← pow_add, Nat.mul_succ, Nat.add_comm]

private theorem list_prod_centralClassSum_mul_spechtBlockIdempotent {d : ℕ} (lam : d.Partition)
    (L : List d.Partition) :
    (L.map fun Δ ↦ (centralClassSum ℂ Δ : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))).prod *
        TauCeti.spechtBlockIdempotent ℂ lam =
      (L.map fun Δ ↦ normalizedChar lam Δ).prod • TauCeti.spechtBlockIdempotent ℂ lam := by
  induction L with
  | nil => simp
  | cons Δ L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih,
      mul_smul_comm, centralClassSum_mul_spechtBlockIdempotent, smul_smul, mul_comm]

private theorem coe_list_prod_center {R : Type*} [CommSemiring R] {d : ℕ}
    (L : List (Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin d))))) :
    (L.prod : MonoidAlgebra R (Equiv.Perm (Fin d))) = (L.map Subtype.val).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; rfl

/-- Coercing the commutative center product $\prod_{i : \mathrm{Fin}\, k} C_{\Delta_i}$ to
$R[S_d]$ agrees with the ordered list product over `List.finRange k`. -/
theorem coe_prod_centralClassSum (R : Type*) [CommSemiring R] {d k : ℕ}
    (Δ : Fin k → d.Partition) :
    ((∏ i : Fin k, centralClassSum R (Δ i) :
        Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin d)))) :
        MonoidAlgebra R (Equiv.Perm (Fin d))) =
      ((List.finRange k).map fun i ↦
        (centralClassSum R (Δ i) : MonoidAlgebra R (Equiv.Perm (Fin d)))).prod := by
  rw [Fin.prod_univ_def, coe_list_prod_center, List.map_map]; rfl

/-- The generalized Hurwitz number
$\mu_g^d(\Delta_1, \dots, \Delta_k) = \frac{1}{d!}[1]\bigl(\Omega_d^g C_{\Delta_1} \cdots
C_{\Delta_k}\bigr) \in \mathbb{C}$, defined unconditionally via monodromy in $\mathbb{C}[S_d]$. -/
noncomputable def genHurwitzNumber (g : ℕ) {d k : ℕ} (Δ : Fin k → d.Partition) : ℂ :=
  ((d.factorial : ℂ))⁻¹ *
    (commutatorSum ℂ d ^ g *
      ((List.finRange k).map fun i ↦
        (centralClassSum ℂ (Δ i) : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))).prod).coeff 1

/-- Definitional unfolding of `genHurwitzNumber`. -/
theorem genHurwitzNumber_def (g : ℕ) {d k : ℕ} (Δ : Fin k → d.Partition) :
    genHurwitzNumber g Δ =
      ((d.factorial : ℂ))⁻¹ *
        (commutatorSum ℂ d ^ g *
          ((List.finRange k).map fun i ↦
            (centralClassSum ℂ (Δ i) : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))).prod).coeff 1 :=
  (rfl)

/-- Center-product expression for `genHurwitzNumber` using $\prod_{i : \mathrm{Fin}\, k}$ in
$Z(\mathbb{C}[S_d])$. -/
theorem genHurwitzNumber_eq_prod_centralClassSum (g : ℕ) {d k : ℕ} (Δ : Fin k → d.Partition) :
    genHurwitzNumber g Δ =
      ((d.factorial : ℂ))⁻¹ *
        (commutatorSum ℂ d ^ g *
          ((∏ i : Fin k, centralClassSum ℂ (Δ i) :
              Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) :
            MonoidAlgebra ℂ (Equiv.Perm (Fin d)))).coeff 1 := by
  rw [genHurwitzNumber_def, coe_prod_centralClassSum]

private theorem coeff_listProd_sum_of {G : Type*} [Group G] :
    ∀ {m : ℕ} (α : Fin m → Type*) [∀ j, Fintype (α j)] (w : ∀ j, α j → G) (x : G),
      (((List.finRange m).map fun j ↦ ∑ a : α j, MonoidAlgebra.of ℂ G (w j a)).prod).coeff x =
        (Nat.card {t : ∀ j : Fin m, α j //
          ((List.finRange m).map fun j ↦ w j (t j)).prod = x} : ℂ)
  | 0, α, _, w, x => by
    classical
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hx : (1 : G) = x
    · rw [ite_eq_left hx]
      have _ : Unique {t : ∀ j : Fin 0, α j // (1 : G) = x} :=
        { default := ⟨fun j ↦ Fin.elim0 j, hx⟩
          uniq := fun y ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j) }
      rw [Nat.card_unique, Nat.cast_one]
    · rw [ite_eq_right hx]
      have _ : IsEmpty {t : ∀ j : Fin 0, α j // (1 : G) = x} := ⟨fun t ↦ hx t.2⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
  | m + 1, α, _, w, x => by
    classical
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Finset.sum_mul,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    dsimp only [Function.comp_def]
    have hstep : ∀ a₀ : α 0,
        (MonoidAlgebra.of ℂ G (w 0 a₀) *
            ((List.finRange m).map fun j : Fin m ↦
              ∑ a : α j.succ, MonoidAlgebra.of ℂ G (w j.succ a)).prod).coeff x =
          (Nat.card {t' : ∀ j : Fin m, α j.succ //
            w 0 a₀ * ((List.finRange m).map fun j ↦ w j.succ (t' j)).prod = x} : ℂ) := fun a₀ ↦ by
      rw [coeff_of_mul,
        coeff_listProd_sum_of (fun j : Fin m ↦ α j.succ) (fun j ↦ w j.succ) ((w 0 a₀)⁻¹ * x)]
      exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
        ⟨fun h ↦ by rw [h, mul_inv_cancel_left], fun h ↦ by rw [← h, inv_mul_cancel_left]⟩))
    rw [Finset.sum_congr rfl fun a₀ _ ↦ hstep a₀, ← Nat.cast_sum]
    congr 1
    let S := Σ a₀ : α 0, {t' : ∀ j : Fin m, α j.succ //
      w 0 a₀ * ((List.finRange m).map fun j ↦ w j.succ (t' j)).prod = x}
    have hsig : (∑ a₀ : α 0, Nat.card {t' : ∀ j : Fin m, α j.succ //
        w 0 a₀ * ((List.finRange m).map fun j ↦ w j.succ (t' j)).prod = x}) = Nat.card S := by
      simp_rw [S, Nat.card_eq_fintype_card]; exact (@Fintype.card_sigma _ _ _ _).symm
    rw [hsig]
    exact Nat.card_congr
      { toFun := fun ⟨a₀, ⟨t', ht'⟩⟩ ↦ ⟨Fin.cons a₀ t', by
          rw [List.map_cons, List.prod_cons, Fin.cons_zero, List.map_map]
          simpa [Function.comp_def, Fin.cons_succ] using ht'⟩
        invFun := fun ⟨t, ht⟩ ↦ ⟨t 0, ⟨fun j ↦ t j.succ, by
          rw [List.map_cons, List.prod_cons, List.map_map] at ht
          simpa [Function.comp_def] using ht⟩⟩
        left_inv := fun ⟨a₀, ⟨t', _⟩⟩ ↦ Sigma.ext (Fin.cons_zero a₀ t') <| heq_of_eq <|
          Subtype.ext <| funext fun j ↦ Fin.cons_succ a₀ t' j
        right_inv := fun ⟨t, _⟩ ↦ Subtype.ext <| Fin.cons_self_tail t }

/-- Combinatorial monodromy-tuple counting identity: `genHurwitzNumber g Δ` equals $1 / d!$ times
the cardinality of tuples $(a_1, b_1, \dots, a_g, b_g; \sigma_1, \dots, \sigma_k)$ with
$\sigma_i \in C_{\Delta_i}$ satisfying $\prod_{j=1}^g [a_j, b_j] \prod_{i=1}^k \sigma_i = 1$. -/
theorem genHurwitzNumber_eq_card_monodromyTuples (g : ℕ) {d k : ℕ} (Δ : Fin k → d.Partition) :
    genHurwitzNumber g Δ =
      (Nat.card {t : (Fin g → Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) ×
          (Π i : Fin k, (TauCeti.partitionEquivConjClasses d (Δ i)).carrier) //
        ((List.finRange g).map fun j ↦ (t.1 j).1 * (t.1 j).2 * (t.1 j).1⁻¹ * (t.1 j).2⁻¹).prod *
          ((List.finRange k).map fun i ↦ ((t.2 i) : Equiv.Perm (Fin d))).prod = 1} : ℂ) /
        (d.factorial : ℂ) := by
  classical
  rw [genHurwitzNumber_def, div_eq_inv_mul]
  congr 1
  have hcomm_pow : commutatorSum ℂ d ^ g =
      ((List.finRange g).map fun _ : Fin g ↦
        ∑ p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d),
          MonoidAlgebra.of ℂ _ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹)).prod := by
    have h1 : commutatorSum ℂ d =
        ∑ p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d),
          MonoidAlgebra.of ℂ _ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) :=
      (Fintype.sum_prod_type fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
        MonoidAlgebra.of ℂ _ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹)).symm
    rw [← h1, List.map_const', List.length_finRange, List.prod_replicate]
  have hclass_prod : ((List.finRange k).map fun i ↦
        (centralClassSum ℂ (Δ i) : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))).prod =
      ((List.finRange k).map fun i : Fin k ↦
        ∑ s : (TauCeti.partitionEquivConjClasses d (Δ i)).carrier,
          MonoidAlgebra.of ℂ _ (s : Equiv.Perm (Fin d))).prod := by
    simp_rw [centralClassSum_coe, TauCeti.classSum_eq_sum]
  rw [hcomm_pow, hclass_prod, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hmul : ∀ y : Equiv.Perm (Fin d),
      (((List.finRange g).map fun _ : Fin g ↦
          ∑ p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d),
            MonoidAlgebra.of ℂ _ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹)).prod).coeff y *
        (((List.finRange k).map fun i : Fin k ↦
          ∑ s : (TauCeti.partitionEquivConjClasses d (Δ i)).carrier,
            MonoidAlgebra.of ℂ _ (s : Equiv.Perm (Fin d))).prod).coeff (y⁻¹ * 1) =
        (Nat.card {t : (Fin g → Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) ×
            (Π i : Fin k, (TauCeti.partitionEquivConjClasses d (Δ i)).carrier) //
          ((List.finRange g).map fun j ↦
              (t.1 j).1 * (t.1 j).2 * (t.1 j).1⁻¹ * (t.1 j).2⁻¹).prod = y ∧
            ((List.finRange k).map fun i ↦ ((t.2 i) : Equiv.Perm (Fin d))).prod = y⁻¹} : ℂ) :=
    fun y ↦ by
      rw [mul_one,
        coeff_listProd_sum_of (fun _ : Fin g ↦ Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
          (fun _ p ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹) y,
        coeff_listProd_sum_of (fun i : Fin k ↦ (TauCeti.partitionEquivConjClasses d (Δ i)).carrier)
          (fun _ s ↦ (s : Equiv.Perm (Fin d))) y⁻¹,
        ← Nat.cast_mul, ← Nat.card_prod]
      exact congrArg Nat.cast (Nat.card_congr
        { toFun := fun ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ ↦ ⟨(t₁, t₂), h₁, h₂⟩
          invFun := fun ⟨⟨t₁, t₂⟩, h₁, h₂⟩ ↦ (⟨t₁, h₁⟩, ⟨t₂, h₂⟩)
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl })
  rw [Finset.sum_congr rfl fun y _ ↦ hmul y, ← Nat.cast_sum]
  congr 1
  let F := fun y : Equiv.Perm (Fin d) ↦
    {t : (Fin g → Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) ×
        (Π i : Fin k, (TauCeti.partitionEquivConjClasses d (Δ i)).carrier) //
      ((List.finRange g).map fun j ↦
          (t.1 j).1 * (t.1 j).2 * (t.1 j).1⁻¹ * (t.1 j).2⁻¹).prod = y ∧
        ((List.finRange k).map fun i ↦ ((t.2 i) : Equiv.Perm (Fin d))).prod = y⁻¹}
  have _ : ∀ y, Fintype (F y) := fun _ ↦ inferInstanceAs (Fintype {t : _ // _})
  have hsig : (∑ y : Equiv.Perm (Fin d), Nat.card (F y)) = Nat.card (Σ y, F y) := by
    simp_rw [Nat.card_eq_fintype_card]; exact (@Fintype.card_sigma _ F _ _).symm
  rw [hsig]
  exact Nat.card_congr
    { toFun := fun ⟨_, ⟨t, h₁, h₂⟩⟩ ↦ ⟨t, by rw [h₁, h₂, mul_inv_cancel]⟩
      invFun := fun ⟨t, ht⟩ ↦ ⟨_, ⟨t, rfl, eq_inv_of_mul_eq_one_right ht⟩⟩
      left_inv := fun ⟨_, ⟨_, h₁, _⟩⟩ ↦ by subst h₁; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- **Burnside--Frobenius--Mednykh character formula**: the generalized Hurwitz number expands over
partitions $\lambda \vdash d$ as
$\mu_g^d(\Delta_1, \dots, \Delta_k) = \sum_{\lambda \vdash d} (\dim \lambda / d!)^{2 - 2g}
\prod_{i=1}^k \phi_\lambda(\Delta_i)$. -/
theorem genHurwitzNumber_eq_sum_normalizedChar (g : ℕ) {d k : ℕ} (Δ : Fin k → d.Partition) :
    genHurwitzNumber g Δ =
      ∑ lam : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g : ℤ)) *
          ∏ i : Fin k, normalizedChar lam (Δ i) := by
  let P := commutatorSum ℂ d ^ g *
    ((List.finRange k).map fun i ↦
      (centralClassSum ℂ (Δ i) : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))).prod
  have hP : P = ∑ lam : d.Partition, P * TauCeti.spechtBlockIdempotent ℂ lam := by
    rw [← Finset.mul_sum, TauCeti.sum_spechtBlockIdempotent_eq_one ℂ d, mul_one]
  rw [genHurwitzNumber_def]
  change ((d.factorial : ℂ))⁻¹ * P.coeff 1 = _
  rw [hP, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hmap : ((List.finRange k).map fun i ↦
        (centralClassSum ℂ (Δ i) : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) =
      ((List.finRange k).map Δ).map
        (fun x ↦ (centralClassSum ℂ x : MonoidAlgebra ℂ (Equiv.Perm (Fin d)))) := by
    rw [List.map_map]; rfl
  have hblock : P * TauCeti.spechtBlockIdempotent ℂ lam =
      ((((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ (2 * g)) *
        ∏ i : Fin k, normalizedChar lam (Δ i)) • TauCeti.spechtBlockIdempotent ℂ lam := by
    dsimp only [P]
    rw [mul_assoc, hmap, list_prod_centralClassSum_mul_spechtBlockIdempotent, List.map_map,
      mul_smul_comm, commutatorSum_pow_mul_spechtBlockIdempotent, smul_smul, mul_comm,
      Fin.prod_univ_def]
    rfl
  rw [hblock, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    TauCeti.spechtBlockIdempotent_coeff_one, ← irrepDim_eq_finrank_rat]
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hdim : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  let q : ℂ := (irrepDim lam : ℂ) / (d.factorial : ℂ)
  have hq : q ≠ 0 := div_ne_zero hdim hfac
  have hzpow : q ^ ((2 : ℤ) - 2 * (g : ℤ)) =
      q ^ 2 * (((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ (2 * g)) := by
    rw [zpow_sub₀ hq, zpow_ofNat, show (2 : ℤ) * (g : ℤ) = ((2 * g : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, div_eq_mul_inv, ← inv_pow, inv_div]
  calc ((d.factorial : ℂ))⁻¹ *
        ((((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ (2 * g) *
            ∏ i : Fin k, normalizedChar lam (Δ i)) *
          ((d.factorial : ℂ)⁻¹ * (irrepDim lam : ℂ) ^ 2))
      = (q ^ 2 * (((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ (2 * g))) *
          ∏ i : Fin k, normalizedChar lam (Δ i) := by dsimp only [q]; field_simp
    _ = q ^ ((2 : ℤ) - 2 * (g : ℤ)) * ∏ i : Fin k, normalizedChar lam (Δ i) := by rw [hzpow]

/-- Generalized Hurwitz numbers are invariant under arbitrary permutations of branch partitions. -/
theorem genHurwitzNumber_comp_equiv (g : ℕ) {d k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    (Δ : Fin k₂ → d.Partition) :
    genHurwitzNumber g (Δ ∘ e) = genHurwitzNumber g Δ := by
  rw [genHurwitzNumber_eq_sum_normalizedChar, genHurwitzNumber_eq_sum_normalizedChar]
  exact Finset.sum_congr rfl fun lam _ ↦
    congrArg _ (Equiv.prod_comp e fun i ↦ normalizedChar lam (Δ i))

end MonodromyAndMednykh

/-! ### Section 3: Riemann--Hurwitz relation, parity integrality of `h`, and `hurwitzNumber` -/

section RiemannHurwitz

/-- The Riemann--Hurwitz relation
$(2 - 2g) d - (2 - 2h) = \sum_{i=1}^k (d - \ell(\Delta_i))$ for degree-$d$ coverings of a
genus-$g$ Riemann surface with ramification profile $\Delta_1, \dots, \Delta_k$. -/
def hurwitzFormula (g : ℕ) (h : ℚ) (d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) : Prop :=
  (2 - 2 * (g : ℚ)) * (d : ℚ) - (2 - 2 * h) = ∑ i : Fin k, ((d : ℚ) - ((Δ i).parts.card : ℚ))

/-- Definitional unfolding of `hurwitzFormula`. -/
theorem hurwitzFormula_def (g : ℕ) (h : ℚ) (d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) :
    hurwitzFormula g h d Δ ↔
      (2 - 2 * (g : ℚ)) * (d : ℚ) - (2 - 2 * h) =
        ∑ i : Fin k, ((d : ℚ) - ((Δ i).parts.card : ℚ)) :=
  Iff.rfl

/-- Constructive decidability of `hurwitzFormula` as an equality in $\mathbb{Q}$. -/
instance instDecidableHurwitzFormula (g : ℕ) (h : ℚ) (d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) :
    Decidable (hurwitzFormula g h d Δ) :=
  decidable_of_iff' _ (hurwitzFormula_def g h d Δ)

/-- The integer Euler-characteristic defect
$2h - 2 = (2g - 2) d + \sum_{i=1}^k (d - \ell(\Delta_i)) \in \mathbb{Z}$. -/
def hurwitzEulerDefect (g d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) : ℤ :=
  (2 * (g : ℤ) - 2) * (d : ℤ) + ∑ i : Fin k, ((d : ℤ) - ((Δ i).parts.card : ℤ))

/-- Definitional unfolding of `hurwitzEulerDefect`. -/
theorem hurwitzEulerDefect_def (g d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) :
    hurwitzEulerDefect g d Δ =
      (2 * (g : ℤ) - 2) * (d : ℤ) + ∑ i : Fin k, ((d : ℤ) - ((Δ i).parts.card : ℤ)) := (rfl)

/-- The rational source arithmetic genus $h = 1 + \frac{1}{2} \mathrm{hurwitzEulerDefect}(g, d,
\Delta) \in \mathbb{Q}$ solving the Riemann--Hurwitz relation. -/
def hurwitzGenus (g d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) : ℚ :=
  1 + (hurwitzEulerDefect g d Δ : ℚ) / 2

/-- Definitional unfolding of `hurwitzGenus`. -/
theorem hurwitzGenus_def (g d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) :
    hurwitzGenus g d Δ = 1 + (hurwitzEulerDefect g d Δ : ℚ) / 2 := (rfl)

/-- Identity $2 h - 2 = \mathrm{hurwitzEulerDefect}(g, d, \Delta)$ for `hurwitzGenus`. -/
theorem two_mul_hurwitzGenus_sub_two (g d : ℕ) {k : ℕ} (Δ : Fin k → d.Partition) :
    2 * hurwitzGenus g d Δ - 2 = (hurwitzEulerDefect g d Δ : ℚ) := by
  rw [hurwitzGenus_def]; ring

/-- `hurwitzFormula g h d Δ` holds if and only if $h = \mathrm{hurwitzGenus}(g, d, \Delta)$. -/
theorem hurwitzFormula_iff_eq_hurwitzGenus (g : ℕ) (h : ℚ) (d : ℕ) {k : ℕ}
    (Δ : Fin k → d.Partition) :
    hurwitzFormula g h d Δ ↔ h = hurwitzGenus g d Δ := by
  rw [hurwitzFormula_def, hurwitzGenus_def, hurwitzEulerDefect_def]
  push_cast
  constructor <;> intro H <;> linarith

/-- The genus-indexed generalized Hurwitz number $\mu_g^{h, d}(\Delta_1, \dots, \Delta_k)$, equal
to `genHurwitzNumber g Δ` when the Riemann--Hurwitz relation holds for $h$ and $0$ otherwise. -/
noncomputable def hurwitzNumber (g : ℕ) (h : ℚ) {d k : ℕ} (Δ : Fin k → d.Partition) : ℂ :=
  if hurwitzFormula g h d Δ then genHurwitzNumber g Δ else 0

/-- Definitional unfolding of `hurwitzNumber`. -/
theorem hurwitzNumber_def (g : ℕ) (h : ℚ) {d k : ℕ} (Δ : Fin k → d.Partition) :
    hurwitzNumber g h Δ = if hurwitzFormula g h d Δ then genHurwitzNumber g Δ else 0 := (rfl)

@[simp, grind =]
theorem hurwitzNumber_hurwitzGenus (g : ℕ) {d k : ℕ} (Δ : Fin k → d.Partition) :
    hurwitzNumber g (hurwitzGenus g d Δ) Δ = genHurwitzNumber g Δ := by
  rw [hurwitzNumber_def, ite_eq_left ((hurwitzFormula_iff_eq_hurwitzGenus _ _ _ _).mpr rfl)]

/-- Nonvanishing of `hurwitzNumber g h Δ` forces the Riemann--Hurwitz relation to hold. -/
theorem hurwitzFormula_of_hurwitzNumber_ne_zero {g : ℕ} {h : ℚ} {d k : ℕ}
    {Δ : Fin k → d.Partition} (hne : hurwitzNumber g h Δ ≠ 0) :
    hurwitzFormula g h d Δ := by
  by_contra hf
  exact hne (by rw [hurwitzNumber_def, ite_eq_right hf])

private theorem sign_int_list_prod_commutators {d : ℕ}
    (L : List (Equiv.Perm (Fin d) × Equiv.Perm (Fin d))) :
    ((Equiv.Perm.sign (L.map fun p ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod : ℤˣ) : ℤ) = 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ih, mul_one, map_mul, map_mul,
      map_mul, map_inv, map_inv, Int.units_inv_eq_self, Int.units_inv_eq_self]
    have hcomm : Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 * Equiv.Perm.sign p.1 *
        Equiv.Perm.sign p.2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign p.2) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    rw [hcomm, Units.val_one]

private theorem sign_int_list_prod_conjClasses :
    ∀ {d m : ℕ} (Δ : Fin m → d.Partition)
      (s : Π i : Fin m, (TauCeti.partitionEquivConjClasses d (Δ i)).carrier),
      ((Equiv.Perm.sign
        ((List.finRange m).map fun i ↦ ((s i) : Equiv.Perm (Fin d))).prod : ℤˣ) : ℤ) =
        ∏ i : Fin m, (-1 : ℤ) ^ (d + (Δ i).parts.card)
  | d, 0, _, _ => by simp
  | d, m + 1, Δ, s => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, map_mul, Units.val_mul, List.map_map,
      Fin.prod_univ_succ]
    congr 1
    · have hmk : ConjClasses.mk ((s 0) : Equiv.Perm (Fin d)) =
          TauCeti.partitionEquivConjClasses d (Δ 0) :=
        ConjClasses.mem_carrier_iff_mk_eq.mp (s 0).2
      rw [← TauCeti.spechtChar_ones d (s 0), ← TauCeti.spechtCharValue_eq_spechtChar _ _ hmk,
        TauCeti.spechtCharValue_ones]
    · exact sign_int_list_prod_conjClasses (fun j ↦ Δ j.succ) (fun j ↦ s j.succ)

/-- Whenever `genHurwitzNumber g Δ ≠ 0`, `hurwitzEulerDefect g d Δ` is an even integer. -/
theorem even_hurwitzEulerDefect_of_genHurwitzNumber_ne_zero {g d k : ℕ}
    {Δ : Fin k → d.Partition} (hne : genHurwitzNumber g Δ ≠ 0) :
    Even (hurwitzEulerDefect g d Δ) := by
  classical
  let M := {t : (Fin g → Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) ×
      (Π i : Fin k, (TauCeti.partitionEquivConjClasses d (Δ i)).carrier) //
    ((List.finRange g).map fun j ↦ (t.1 j).1 * (t.1 j).2 * (t.1 j).1⁻¹ * (t.1 j).2⁻¹).prod *
      ((List.finRange k).map fun i ↦ ((t.2 i) : Equiv.Perm (Fin d))).prod = 1}
  have hcard : Nat.card M ≠ 0 := fun h0 ↦
    hne (by rw [genHurwitzNumber_eq_card_monodromyTuples, h0, Nat.cast_zero, zero_div])
  have hne_type : Nonempty M := by_contra fun he ↦ hcard <| by
    have _ : IsEmpty M := not_nonempty_iff.mp he
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  obtain ⟨⟨⟨t₁, t₂⟩, hprod⟩⟩ := hne_type
  dsimp only at hprod
  have hmap_comm : ((List.finRange g).map fun j ↦
        (t₁ j).1 * (t₁ j).2 * (t₁ j).1⁻¹ * (t₁ j).2⁻¹) =
      ((List.finRange g).map t₁).map (fun p ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹) := by
    rw [List.map_map]; rfl
  have hsign := congrArg (fun σ : Equiv.Perm (Fin d) ↦ ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) hprod
  rw [map_mul, Units.val_mul, Equiv.Perm.sign_one, Units.val_one, hmap_comm,
    sign_int_list_prod_commutators, one_mul, sign_int_list_prod_conjClasses Δ t₂,
    Finset.prod_pow_eq_pow_sum] at hsign
  have heven_nat : Even (∑ i : Fin k, (d + (Δ i).parts.card)) := by
    rcases Nat.even_or_odd (∑ i : Fin k, (d + (Δ i).parts.card)) with hev | hodd
    · exact hev
    · rw [Odd.neg_one_pow hodd] at hsign; omega
  obtain ⟨m, hm⟩ := heven_nat
  have hmZ : (∑ i : Fin k, ((d : ℤ) + ((Δ i).parts.card : ℤ))) = 2 * (m : ℤ) := by
    exact_mod_cast hm.trans (two_mul m).symm
  have hsplit : (∑ i : Fin k, ((d : ℤ) - ((Δ i).parts.card : ℤ))) +
      2 * ∑ i : Fin k, ((Δ i).parts.card : ℤ) =
      ∑ i : Fin k, ((d : ℤ) + ((Δ i).parts.card : ℤ)) := by
    rw [two_mul, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨(g : ℤ) * (d : ℤ) - (d : ℤ) + (m : ℤ) - ∑ i : Fin k, ((Δ i).parts.card : ℤ), ?_⟩
  rw [hurwitzEulerDefect_def]; linarith

/-- **Parity integrality of the source genus**: whenever $\mu_g^{h, d}(\Delta) \ne 0$, the rational
genus $h$ satisfying the Riemann--Hurwitz relation is an integer. -/
theorem exists_int_eq_of_hurwitzNumber_ne_zero {g : ℕ} {h : ℚ} {d k : ℕ}
    {Δ : Fin k → d.Partition} (hne : hurwitzNumber g h Δ ≠ 0) :
    ∃ h_int : ℤ, h = (h_int : ℚ) := by
  have hf := hurwitzFormula_of_hurwitzNumber_ne_zero hne
  have hh := (hurwitzFormula_iff_eq_hurwitzGenus g h d Δ).mp hf
  have hgen : genHurwitzNumber g Δ ≠ 0 := by rwa [hurwitzNumber_def, ite_eq_left hf] at hne
  obtain ⟨m, hm⟩ := even_hurwitzEulerDefect_of_genHurwitzNumber_ne_zero hgen
  exact ⟨1 + m, by rw [hh, hurwitzGenus_def, hm]; push_cast; ring⟩

end RiemannHurwitz

/-! ### Section 4: Schur function expansion via normalized characters -/

section SchurExpansion

/-- Expansion of the degree-$d$ stable Schur function $s_\lambda$ in the power-sum products
$p_{\Gamma'}$ via normalized characters:
$s_\lambda = \sum_{\Gamma' \vdash d} \frac{\dim \lambda}{d!} \phi_\lambda(\Gamma') p_{\Gamma'}$. -/
theorem sum_normalizedChar_stablePsumPart_eq_stableSchur {d : ℕ} (lam : d.Partition) :
    ∑ Γ' : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ) * normalizedChar lam Γ') •
          TauCeti.stablePsumPartBases ℂ Γ' =
      TauCeti.stableSchur ℂ lam := by
  refine (TauCeti.stableSchurBasis ℂ d).ext_elem fun μ ↦ ?_
  rw [map_sum, Finsupp.finsetSum_apply, ← TauCeti.stableSchurBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hl : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  have hterm : ∀ Γ' : d.Partition,
      ((TauCeti.stableSchurBasis ℂ d).repr
        (((irrepDim lam : ℂ) / (d.factorial : ℂ) * normalizedChar lam Γ') •
          TauCeti.stablePsumPartBases ℂ Γ')) μ =
        (d.factorial : ℂ)⁻¹ *
          (((d.factorial / TauCeti.zPart Γ' : ℕ) : ℂ) *
            (TauCeti.symmetricCharacterTable d lam Γ' : ℂ) *
            (TauCeti.symmetricCharacterTable d μ Γ' : ℂ)) := fun Γ' ↦ by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, TauCeti.stableSchurBasis_repr_stablePsumPart,
      normalizedChar_def, TauCeti.symmetricCharacterTable_apply,
      TauCeti.symmetricCharacterTable_apply, ← conjClassCard_eq_div_zPart]
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, sum_cast_symmetricCharacterTable_row]
  rcases eq_or_ne lam μ with rfl | hne
  · rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ hfac]
  · rw [ite_eq_right hne, ite_eq_right hne, mul_zero]

/-- Graded symmetric-function (`TauCeti.SymmetricFunction ℂ`) version of
`sum_normalizedChar_stablePsumPart_eq_stableSchur` via `DirectSum.of`. -/
theorem sum_normalizedChar_of_stablePsumPart_eq_of_stableSchur {d : ℕ} (lam : d.Partition) :
    ∑ Γ' : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ) * normalizedChar lam Γ') •
          (DirectSum.of _ d (TauCeti.stablePsumPartBases ℂ Γ') : TauCeti.SymmetricFunction ℂ) =
      DirectSum.of _ d (TauCeti.stableSchur ℂ lam) := by
  let ι := DirectSum.lof ℂ ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule ℂ m) d
  have hof : ∀ x, DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℂ m) d x = ι x :=
    fun _ ↦ rfl
  simp_rw [hof, ← ι.map_smul, ← map_sum, sum_normalizedChar_stablePsumPart_eq_stableSchur]

end SchurExpansion

/-! ### Section 5: Gluing and associativity of generalized Hurwitz numbers -/

section Gluing

/-- **Gluing / associativity formula for `genHurwitzNumber`** along `Fin.append`: for any fixed
genera $g_1, g_2 \in \mathbb{N}$ and ramification tuples $\Delta_1, \Delta_2$,
$\mu_{g_1 + g_2}^d(\Delta_1, \Delta_2) = \sum_{\Delta' \vdash d} \mu_{g_1}^d(\Delta_1, \Delta')
\frac{d!}{|C_{\Delta'}|} \mu_{g_2}^d(\Delta', \Delta_2)$. -/
theorem genHurwitzNumber_gluing_finAdd (g₁ g₂ : ℕ) {d l m : ℕ}
    (Δ₁ : Fin l → d.Partition) (Δ₂ : Fin m → d.Partition) :
    genHurwitzNumber (g₁ + g₂) (Fin.append Δ₁ Δ₂) =
      ∑ Δ' : d.Partition,
        genHurwitzNumber g₁ (Fin.snoc Δ₁ Δ') *
          ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
          genHurwitzNumber g₂ (Fin.cons Δ' Δ₂) := by
  simp_rw [genHurwitzNumber_eq_sum_normalizedChar]
  have hsnoc : ∀ (lam Δ' : d.Partition),
      (∏ i : Fin (l + 1), normalizedChar lam (Fin.snoc (α := fun _ ↦ d.Partition) Δ₁ Δ' i)) =
        (∏ i : Fin l, normalizedChar lam (Δ₁ i)) * normalizedChar lam Δ' := fun lam Δ' ↦ by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last (α := fun _ ↦ d.Partition)]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.snoc_castSucc (α := fun _ ↦ d.Partition)])
  have hcons : ∀ (kap Δ' : d.Partition),
      (∏ j : Fin (m + 1), normalizedChar kap (Fin.cons (α := fun _ ↦ d.Partition) Δ' Δ₂ j)) =
        normalizedChar kap Δ' * (∏ j : Fin m, normalizedChar kap (Δ₂ j)) := fun kap Δ' ↦ by
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [Fin.cons_succ])
  have happ : ∀ lam : d.Partition,
      (∏ r : Fin (l + m), normalizedChar lam (Fin.append Δ₁ Δ₂ r)) =
        (∏ i : Fin l, normalizedChar lam (Δ₁ i)) * (∏ j : Fin m, normalizedChar lam (Δ₂ j)) :=
    fun lam ↦ by
      rw [Fin.prod_univ_add]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i _ ↦ by rw [Fin.append_left])
        (Finset.prod_congr rfl fun j _ ↦ by rw [Fin.append_right])
  simp_rw [hsnoc, hcons, happ]
  have hexp : ∑ Δ' : d.Partition,
      (∑ lam : d.Partition,
        ((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g₁ : ℤ)) *
          ((∏ i : Fin l, normalizedChar lam (Δ₁ i)) * normalizedChar lam Δ')) *
        ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
      (∑ kap : d.Partition,
        ((irrepDim kap : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g₂ : ℤ)) *
          (normalizedChar kap Δ' * ∏ j : Fin m, normalizedChar kap (Δ₂ j))) =
      ∑ lam : d.Partition, ∑ kap : d.Partition,
        (((irrepDim lam : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g₁ : ℤ)) *
          (∏ i : Fin l, normalizedChar lam (Δ₁ i)) *
          (((irrepDim kap : ℂ) / (d.factorial : ℂ)) ^ ((2 : ℤ) - 2 * (g₂ : ℤ)) *
            (∏ j : Fin m, normalizedChar kap (Δ₂ j)))) *
        (∑ Δ' : d.Partition,
          normalizedChar lam Δ' * ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
            normalizedChar kap Δ') := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun kap _ ↦ Finset.sum_congr rfl fun Δ' _ ↦ by ring
  rw [hexp]
  simp only [sum_normalizedChar_mul_div_conjClassCard, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hdim : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero lam)
  let q : ℂ := (irrepDim lam : ℂ) / (d.factorial : ℂ)
  have hq : q ≠ 0 := div_ne_zero hdim hfac
  have hzpow : q ^ ((2 : ℤ) - 2 * ((g₁ + g₂ : ℕ) : ℤ)) =
      q ^ ((2 : ℤ) - 2 * (g₁ : ℤ)) * q ^ ((2 : ℤ) - 2 * (g₂ : ℤ)) *
        ((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ 2 := by
    have hinv : ((d.factorial : ℂ) / (irrepDim lam : ℂ)) ^ 2 = q ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    rw [hinv, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  change q ^ ((2 : ℤ) - 2 * ((g₁ + g₂ : ℕ) : ℤ)) * _ =
    (q ^ ((2 : ℤ) - 2 * (g₁ : ℤ)) * _ * (q ^ ((2 : ℤ) - 2 * (g₂ : ℤ)) * _)) * _
  rw [hzpow]; ring

/-- Source-genus gluing law: gluing surfaces of genera $h_1, h_2$ along $\ell(\Delta')$ boundary
circles yields total arithmetic genus $h = h_1 + h_2 + \ell(\Delta') - 1$. -/
theorem hurwitzGenus_gluing (g₁ g₂ d : ℕ) {l m : ℕ}
    (Δ₁ : Fin l → d.Partition) (Δ₂ : Fin m → d.Partition) (Δ' : d.Partition) :
    hurwitzGenus (g₁ + g₂) d (Fin.append Δ₁ Δ₂) =
      hurwitzGenus g₁ d (Fin.snoc Δ₁ Δ') + hurwitzGenus g₂ d (Fin.cons Δ' Δ₂) +
        (Δ'.parts.card : ℚ) - 1 := by
  have hsnoc : (∑ i : Fin (l + 1),
        ((d : ℤ) - ((Fin.snoc (α := fun _ ↦ d.Partition) Δ₁ Δ' i).parts.card : ℤ))) =
      (∑ i : Fin l, ((d : ℤ) - ((Δ₁ i).parts.card : ℤ))) + ((d : ℤ) - (Δ'.parts.card : ℤ)) := by
    rw [Fin.sum_univ_castSucc, Fin.snoc_last (α := fun _ ↦ d.Partition)]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.snoc_castSucc (α := fun _ ↦ d.Partition)])
  have hcons : (∑ j : Fin (m + 1),
        ((d : ℤ) - ((Fin.cons (α := fun _ ↦ d.Partition) Δ' Δ₂ j).parts.card : ℤ))) =
      ((d : ℤ) - (Δ'.parts.card : ℤ)) + (∑ j : Fin m, ((d : ℤ) - ((Δ₂ j).parts.card : ℤ))) := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.cons_succ])
  have happ : (∑ r : Fin (l + m), ((d : ℤ) - ((Fin.append Δ₁ Δ₂ r).parts.card : ℤ))) =
      (∑ i : Fin l, ((d : ℤ) - ((Δ₁ i).parts.card : ℤ))) +
        (∑ j : Fin m, ((d : ℤ) - ((Δ₂ j).parts.card : ℤ))) := by
    rw [Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.append_left])
      (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.append_right])
  rw [hurwitzGenus_def, hurwitzGenus_def, hurwitzGenus_def, hurwitzEulerDefect_def,
    hurwitzEulerDefect_def, hurwitzEulerDefect_def, hsnoc, hcons, happ]
  push_cast; ring

/-- Slice-form gluing identity for `hurwitzNumber` for any fixed splitting $g_1 + g_2 = g$ and
cut index $l \le k$ (including every $1 \le l < k$). -/
theorem hurwitzNumber_gluing {g g₁ g₂ d k l : ℕ} (hg : g₁ + g₂ = g) (hl : l ≤ k)
    (Δ : Fin k → d.Partition) :
    hurwitzNumber g (hurwitzGenus g d Δ) Δ =
      ∑ Δ' : d.Partition,
        hurwitzNumber g₁
          (hurwitzGenus g₁ d (Fin.snoc (fun i : Fin l ↦ Δ (Fin.castLE hl i)) Δ'))
          (Fin.snoc (fun i : Fin l ↦ Δ (Fin.castLE hl i)) Δ') *
          ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
          hurwitzNumber g₂
            (hurwitzGenus g₂ d (Fin.cons Δ' (fun j : Fin (k - l) ↦ Δ ⟨l + j.1, by omega⟩)))
            (Fin.cons Δ' (fun j : Fin (k - l) ↦ Δ ⟨l + j.1, by omega⟩)) := by
  subst hg
  simp only [hurwitzNumber_hurwitzGenus]
  let e : Fin (l + (k - l)) ≃ Fin k := finCongr (Nat.add_sub_of_le hl)
  have happ : Fin.append (fun i : Fin l ↦ Δ (Fin.castLE hl i))
      (fun j : Fin (k - l) ↦ Δ ⟨l + j.1, by omega⟩) = Δ ∘ e := by
    ext x; refine Fin.addCases (fun _ ↦ by rw [Fin.append_left]; rfl)
      (fun _ ↦ by rw [Fin.append_right]; rfl) x
  rw [← genHurwitzNumber_comp_equiv (g₁ + g₂) e Δ, ← happ, genHurwitzNumber_gluing_finAdd]

/-- Summing the gluing right-hand side over all $(g_1, g_2) \in \mathrm{antidiagonal}(g)$ yields
$(g + 1) \cdot \mu_g^{h, d}(\Delta)$. -/
theorem hurwitzNumber_gluing_sum_antidiagonal (g : ℕ) {d k l : ℕ} (hl : l ≤ k)
    (Δ : Fin k → d.Partition) :
    (∑ p ∈ Finset.antidiagonal g, ∑ Δ' : d.Partition,
      hurwitzNumber p.1
        (hurwitzGenus p.1 d (Fin.snoc (fun i : Fin l ↦ Δ (Fin.castLE hl i)) Δ'))
        (Fin.snoc (fun i : Fin l ↦ Δ (Fin.castLE hl i)) Δ') *
        ((d.factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
        hurwitzNumber p.2
          (hurwitzGenus p.2 d (Fin.cons Δ' (fun j : Fin (k - l) ↦ Δ ⟨l + j.1, by omega⟩)))
          (Fin.cons Δ' (fun j : Fin (k - l) ↦ Δ ⟨l + j.1, by omega⟩))) =
      ((g + 1 : ℕ) : ℂ) * hurwitzNumber g (hurwitzGenus g d Δ) Δ := by
  rw [Finset.sum_congr rfl fun p hp ↦
      (hurwitzNumber_gluing (Finset.mem_antidiagonal.mp hp) hl Δ).symm,
    Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]

end Gluing

/-! ### Section 6: Small-degree evaluations (`d = 2, 3`) and discrepancy witnesses -/

section SmallDegreesAndCounterexamples

/-- Exhaustive classification of partitions of $2$: every $\mu \vdash 2$ is $(2)$ or $(1, 1)$. -/
theorem partition_two_eq_indiscrete_or_ones (μ : (2 : ℕ).Partition) :
    μ = Nat.Partition.indiscrete 2 ∨ μ = TauCeti.Nat.Partition.ones 2 := by
  by_cases h2 : 2 ∈ μ.parts
  · left; apply Nat.Partition.ext; rw [Nat.Partition.indiscrete_parts (by decide)]
    have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
    rw [Multiset.sum_cons, μ.parts_sum] at hs
    have h0 : μ.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := μ.parts_pos (Multiset.erase_subset 2 _ hx)
      have := Multiset.le_sum_of_mem hx; omega
    simpa [h0] using (Multiset.cons_erase h2).symm
  · right; apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
    have hrep : μ.parts = Multiset.replicate μ.parts.card 1 :=
      Multiset.eq_replicate_card.mpr fun a ha ↦ by
        have := μ.parts_pos ha; have := μ.le_of_mem_parts ha
        have : a ≠ 2 := fun h ↦ h2 (h ▸ ha); omega
    have hcard := congrArg Multiset.sum hrep
    rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hcard
    rwa [← hcard] at hrep

/-- The two partitions $(2)$ and $(1, 1)$ of $2$ are distinct. -/
theorem indiscrete_two_ne_ones_two :
    Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := fun h ↦ by
  have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
  rw [Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0), TauCeti.Nat.Partition.ones_parts] at hc
  simp at hc

/-- Enumeration of `Finset.univ` on `(2 : ℕ).Partition`. -/
theorem univ_partition_two :
    (Finset.univ : Finset (2 : ℕ).Partition) =
      {Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} :=
  (Finset.eq_univ_iff_forall.mpr fun μ ↦ by
    rcases partition_two_eq_indiscrete_or_ones μ with rfl | rfl <;> simp).symm

@[simp, grind =]
theorem conjClassCard_indiscrete_two : conjClassCard (Nat.Partition.indiscrete 2) = 1 := by
  rw [conjClassCard_indiscrete]; rfl

/-- On $S_2$, the normalized sign character $\phi_{(1, 1)}((2))$ equals $-1$. -/
@[grind =]
theorem normalizedChar_ones_two_indiscrete_two :
    normalizedChar (TauCeti.Nat.Partition.ones 2) (Nat.Partition.indiscrete 2) = -1 := by
  rw [normalizedChar_ones_left, conjClassCard_indiscrete_two,
    Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0)]; norm_num

/-- Explicit evaluation of genus-$0$ degree-$2$ three-point Hurwitz numbers with middle profile
$(2)$. -/
theorem genHurwitzNumber_zero_two_indiscrete (Γ' Γ : (2 : ℕ).Partition) :
    genHurwitzNumber 0 ![Γ', Nat.Partition.indiscrete 2, Γ] =
      if Γ' = Γ then 0 else (1 / 2 : ℂ) := by
  rw [genHurwitzNumber_eq_sum_normalizedChar, univ_partition_two,
    Finset.sum_pair indiscrete_two_ne_ones_two]
  rcases partition_two_eq_indiscrete_or_ones Γ' with rfl | rfl <;>
    rcases partition_two_eq_indiscrete_or_ones Γ with rfl | rfl <;>
    simp [Fin.prod_univ_three, indiscrete_two_ne_ones_two, indiscrete_two_ne_ones_two.symm] <;>
    norm_num

/-- Enumeration of `Finset.univ` on `(3 : ℕ).Partition`. -/
theorem univ_partition_three :
    (Finset.univ : Finset (3 : ℕ).Partition) =
      {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} :=
  (Finset.eq_univ_iff_forall.mpr fun μ ↦ by
    rcases Nat.Partition.eq_three_cases μ with rfl | rfl | rfl <;> simp).symm

@[simp, grind =]
theorem conjClassCard_indiscrete_three : conjClassCard (Nat.Partition.indiscrete 3) = 2 := by
  rw [conjClassCard_indiscrete]; rfl

@[simp, grind =]
theorem conjClassCard_singletonSecondRow_one :
    conjClassCard (TauCeti.Nat.Partition.singletonSecondRow 1) = 3 := by
  have hsum : ∑ Δ : (3 : ℕ).Partition, conjClassCard Δ = 6 := by
    simp_rw [conjClassCard_eq_div_zPart]; exact TauCeti.sum_factorial_div_zPart 3
  have hne := TauCeti.partition_three_pairwise_ne
  rw [univ_partition_three, Finset.sum_insert (by simp [hne.1, hne.2.1]),
    Finset.sum_pair hne.2.2, conjClassCard_indiscrete_three, conjClassCard_ones] at hsum; omega

@[simp, grind =]
theorem spechtCharValue_singletonSecondRow_one_indiscrete :
    TauCeti.spechtCharValue (TauCeti.Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.indiscrete 3) = -1 := by
  have hne := TauCeti.partition_three_pairwise_ne
  have hcol := TauCeti.symmetricCharacterTable_column_orthogonality
    (TauCeti.Nat.Partition.ones 3) (Nat.Partition.indiscrete 3)
  rw [ite_eq_right hne.2.1.symm, univ_partition_three,
    Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_pair hne.2.2] at hcol
  simp only [TauCeti.symmetricCharacterTable_apply, spechtCharValue_ones_right,
    irrepDim_indiscrete, irrepDim_singletonSecondRow, irrepDim_ones,
    TauCeti.spechtCharValue_indiscrete, TauCeti.spechtCharValue_ones,
    Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)] at hcol
  norm_num at hcol; omega

@[simp, grind =]
theorem spechtCharValue_singletonSecondRow_one_self :
    TauCeti.spechtCharValue (TauCeti.Nat.Partition.singletonSecondRow 1)
      (TauCeti.Nat.Partition.singletonSecondRow 1) = 0 := by
  have hne := TauCeti.partition_three_pairwise_ne
  have hcol := TauCeti.symmetricCharacterTable_column_orthogonality
    (TauCeti.Nat.Partition.ones 3) (TauCeti.Nat.Partition.singletonSecondRow 1)
  rw [ite_eq_right hne.2.2.symm, univ_partition_three,
    Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_pair hne.2.2] at hcol
  simp only [TauCeti.symmetricCharacterTable_apply, spechtCharValue_ones_right,
    irrepDim_indiscrete, irrepDim_singletonSecondRow, irrepDim_ones,
    TauCeti.spechtCharValue_indiscrete, TauCeti.spechtCharValue_ones,
    TauCeti.Nat.Partition.singletonSecondRow_parts] at hcol
  norm_num at hcol; omega

@[simp, grind =]
theorem normalizedChar_singletonSecondRow_one_indiscrete :
    normalizedChar (TauCeti.Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.indiscrete 3) = -1 := by
  rw [normalizedChar_def, conjClassCard_indiscrete_three,
    spechtCharValue_singletonSecondRow_one_indiscrete, irrepDim_singletonSecondRow]; norm_num

@[simp, grind =]
theorem normalizedChar_singletonSecondRow_one_self :
    normalizedChar (TauCeti.Nat.Partition.singletonSecondRow 1)
      (TauCeti.Nat.Partition.singletonSecondRow 1) = 0 := by
  rw [normalizedChar_def, spechtCharValue_singletonSecondRow_one_self]; simp

/-- Explicit evaluation of genus-$0$ degree-$3$ three-point Hurwitz numbers with middle profile
$(2, 1)$. -/
theorem genHurwitzNumber_zero_three_singletonSecondRow (Γ' Γ : (3 : ℕ).Partition) :
    genHurwitzNumber 0 ![Γ', TauCeti.Nat.Partition.singletonSecondRow 1, Γ] =
      if (Γ' = TauCeti.Nat.Partition.singletonSecondRow 1 ∧ Γ = Nat.Partition.indiscrete 3) ∨
          (Γ' = Nat.Partition.indiscrete 3 ∧ Γ = TauCeti.Nat.Partition.singletonSecondRow 1) then 1
      else if (Γ' = TauCeti.Nat.Partition.singletonSecondRow 1 ∧ Γ = TauCeti.Nat.Partition.ones 3) ∨
          (Γ' = TauCeti.Nat.Partition.ones 3 ∧ Γ = TauCeti.Nat.Partition.singletonSecondRow 1) then
        (1 / 2 : ℂ)
      else 0 := by
  have hne := TauCeti.partition_three_pairwise_ne
  rw [genHurwitzNumber_eq_sum_normalizedChar, univ_partition_three,
    Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_pair hne.2.2]
  rcases Nat.Partition.eq_three_cases Γ' with rfl | rfl | rfl <;>
    rcases Nat.Partition.eq_three_cases Γ with rfl | rfl | rfl <;>
    simp [Fin.prod_univ_three, hne.1, hne.1.symm, hne.2.1, hne.2.1.symm, hne.2.2, hne.2.2.symm,
      TauCeti.Nat.Partition.singletonSecondRow_parts] <;> norm_num

private theorem commutator_perm_fin_two_eq_one (a b : Equiv.Perm (Fin 2)) :
    a * b * a⁻¹ * b⁻¹ = 1 := by fin_cases a <;> fin_cases b <;> decide

/-- **Eq. (7) commutator-product discrepancy witness (`d = 2, g = 1, k = 0`)**: For every ordering
`L` of pairs in $S_2 \times S_2$, the literal commutator product
$\frac{1}{2!}[1] \prod_{(a, b) \in L} [a, b]$ equals $1 / 2$, whereas
`genHurwitzNumber 1 ![]` (defined via `commutatorSum`) equals $2$. -/
theorem commutatorProd_discrepancy_d2_g1
    (L : List (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))) :
    (((2 : ℕ).factorial : ℂ))⁻¹ *
        ((L.map fun x ↦
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin 2)) (x.1 * x.2 * x.1⁻¹ * x.2⁻¹)).prod).coeff 1 =
      (1 / 2 : ℂ) ∧
    genHurwitzNumber 1 (![] : Fin 0 → (2 : ℕ).Partition) = 2 ∧
    (((2 : ℕ).factorial : ℂ))⁻¹ *
        ((L.map fun x ↦
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin 2)) (x.1 * x.2 * x.1⁻¹ * x.2⁻¹)).prod).coeff 1 ≠
      genHurwitzNumber 1 (![] : Fin 0 → (2 : ℕ).Partition) := by
  have hprod : (L.map fun x ↦
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin 2)) (x.1 * x.2 * x.1⁻¹ * x.2⁻¹)).prod = 1 := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons, List.prod_cons, commutator_perm_fin_two_eq_one, map_one, one_mul, ih]
  have hval1 : (((2 : ℕ).factorial : ℂ))⁻¹ *
      ((L.map fun x ↦
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin 2)) (x.1 * x.2 * x.1⁻¹ * x.2⁻¹)).prod).coeff 1 =
      (1 / 2 : ℂ) := by rw [hprod]; norm_num
  have hval2 : genHurwitzNumber 1 (![] : Fin 0 → (2 : ℕ).Partition) = 2 := by
    rw [genHurwitzNumber_eq_sum_normalizedChar, univ_partition_two,
      Finset.sum_pair indiscrete_two_ne_ones_two]; norm_num
  exact ⟨hval1, hval2, by rw [hval1, hval2]; norm_num⟩

/-- **Antidiagonal target-genus summation witness (`d = 2, g = 1, k = 2, l = 1`)**: For
$\Delta = ((2), (2))$ at $g = 1, d = 2, k = 2, l = 1$ ($1 \le l < k$), the source genus is $h = 2$
and $\mu_1^{2, 2}((2), (2)) = 2$ (matching each fixed split $g_1 + g_2 = 1$ in Lemma 2.1, Eq. (11)),
whereas summing the gluing right-hand side over all $(g_1, g_2) \in \mathrm{antidiagonal}(1)$ yields
$4 \ne \mu_1^{2, 2}((2), (2))$. -/
theorem hurwitzNumber_gluing_sum_discrepancy_d2_g1 :
    let Δ : Fin 2 → (2 : ℕ).Partition := ![Nat.Partition.indiscrete 2, Nat.Partition.indiscrete 2]
    let hl : 1 ≤ 2 := by decide
    let S := ∑ p ∈ Finset.antidiagonal 1, ∑ Δ' : (2 : ℕ).Partition,
      hurwitzNumber p.1
        (hurwitzGenus p.1 2 (Fin.snoc (fun i : Fin 1 ↦ Δ (Fin.castLE hl i)) Δ'))
        (Fin.snoc (fun i : Fin 1 ↦ Δ (Fin.castLE hl i)) Δ') *
        (((2 : ℕ).factorial : ℂ) / (conjClassCard Δ' : ℂ)) *
        hurwitzNumber p.2
          (hurwitzGenus p.2 2 (Fin.cons Δ' (fun j : Fin (2 - 1) ↦ Δ ⟨1 + j.1, by omega⟩)))
          (Fin.cons Δ' (fun j : Fin (2 - 1) ↦ Δ ⟨1 + j.1, by omega⟩))
    hurwitzGenus 1 2 Δ = 2 ∧ hurwitzNumber 1 2 Δ = 2 ∧ S = 4 ∧ S ≠ hurwitzNumber 1 2 Δ := by
  intro Δ hl S
  have hgen : hurwitzGenus 1 2 Δ = 2 := by
    rw [hurwitzGenus_def, hurwitzEulerDefect_def, Fin.sum_univ_two]; simp [Δ]; norm_num
  have hnum : hurwitzNumber 1 2 Δ = 2 := by
    rw [← hgen, hurwitzNumber_hurwitzGenus, genHurwitzNumber_eq_sum_normalizedChar,
      univ_partition_two, Finset.sum_pair indiscrete_two_ne_ones_two]
    simp [Δ, Fin.prod_univ_two]; norm_num
  have hsum : S = 4 := by
    dsimp only [S]; rw [hurwitzNumber_gluing_sum_antidiagonal 1 hl Δ, hgen, hnum]; norm_num
  exact ⟨hgen, hnum, hsum, by rw [hsum, hnum]; norm_num⟩

end SmallDegreesAndCounterexamples

end Papers.arxiv_1511_00823
