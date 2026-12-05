module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Zheng, "Genus Expanded Cut-and-Join
   operators and generalized Hurwtiz numbers", arXiv:1511.00823 (v5),
   https://arxiv.org/abs/1511.00823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.PlethysmHeisenberg
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

/-!
# Time-Variable Polynomials, Partition Differential Operators, and Series Exponentials

This module develops, under standard Lean axioms, the algebraic and differential infrastructure on
time-variable polynomials $R[p_1, p_2, \dots]$ (`MvPolynomial ℕ+ R`), Laurent genus parameters, and
formal multivariate power series (`MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)`) underlying
genus-expanded cut-and-join operators and Hurwitz generating functions.

## Main declarations

- `Papers.arxiv_1511_00823.partMultFactorial`,
  `Papers.arxiv_1511_00823.zPart_eq_prod_pow_mul_partMultFactorial`:
  partition multiplicity factorial $\Delta! = \prod_{r \ge 1} m_r(\Delta)!$ and its factorization
  identity for centralizer weights $z_\Delta$.
- `Papers.arxiv_1511_00823.zPow`, `Papers.arxiv_1511_00823.laurentEvalAlgHom`:
  integer powers of the Laurent genus parameter $z$ in any $\mathbb{C}[z, z^{-1}]$-algebra and
  evaluation at any nonzero complex scalar $z \in \mathbb{C}^\times$.
- `Papers.arxiv_1511_00823.timeMonomial`, `Papers.arxiv_1511_00823.WeightedTimePoly`,
  `Papers.arxiv_1511_00823.timeMonomialBasis`:
  partition monomials $p_\Delta = p_{\delta_1} \cdots p_{\delta_n}$, the weighted-degree-$d$
  submodule of time-variable polynomials, and its $R$-basis indexed by `d.Partition`.
- `Papers.arxiv_1511_00823.commute_pderiv_toLinearMap`,
  `Papers.arxiv_1511_00823.timePDeriv`,
  `Papers.arxiv_1511_00823.timePDeriv_timeMonomial`:
  normalized higher partial differential operators
  $\frac{\partial}{\partial p_\Delta} =
    \frac{1}{\Delta!} \frac{\partial}{\partial p_{\delta_1}} \cdots
    \frac{\partial}{\partial p_{\delta_n}}$,
  their order-independence, and the duality relation
  $\frac{\partial}{\partial p_\Delta} p_{\Delta'} = \delta_{\Delta, \Delta'}$ on partitions of the
  same degree $d$.
- `Papers.arxiv_1511_00823.liftSeriesOp`, `Papers.arxiv_1511_00823.expSeriesOp`,
  `Papers.arxiv_1511_00823.pderiv_expSeriesOp_self`,
  `Papers.arxiv_1511_00823.pderiv_expSeriesOp_of_ne`,
  `Papers.arxiv_1511_00823.eq_prod_expSeriesOp_of_pderiv_eq`:
  coefficient-wise lifting of time-variable operators to formal power series, the genuine `tsum`
  exponential operator $\exp(u_i L)$, its partial derivative identities, and uniqueness of formal
  power series solutions to $\frac{\partial F}{\partial u_i} = T_i F$.

## Source correspondence

Source paper: Quan Zheng, *Genus expanded cut-and-join operators and generalized Hurwtiz numbers*,
`arXiv:1511.00823v5` (`main.tex`):

- Section 2 (`main.tex:214--221`): time-variable indeterminates $p = (p_1, p_2, \dots)$, partition
  multiplicity factorial $\Delta!$ (`partMultFactorial`), time monomials $p_\Delta$
  (`timeMonomial`), and normalized partial differential operators $\partial / \partial p_\Delta$
  (`timePDeriv`).
- Section 3, Eq. (18) (`main.tex:322--325`): orthogonality
  $\frac{\partial}{\partial p_\Delta} p_{\Delta'} = \delta_{\Delta, \Delta'}$ for
  $\Delta, \Delta' \vdash d$ (`timePDeriv_timeMonomial`).
- Section 4, Corollary 4.4 / Eq. (36) (`main.tex:507--528`): formal exponential representation
  $\prod_{i=1}^n \exp(u_i W(\Delta_i, z))$ for solutions of the evolutionary differential system
  $\frac{\partial \Phi}{\partial u_i} = W(\Delta_i, z) \Phi$ (`expSeriesOp`,
  `eq_prod_expSeriesOp_of_pderiv_eq`).
-/

public section

namespace Papers.arxiv_1511_00823

open Finset

/-! ### Partition multiplicity factorials -/

section PartMultFactorial

/-- The partition multiplicity factorial $\Delta! = \prod_{r \in \Delta} m_r(\Delta)!$, where
$m_r(\Delta)$ is the multiplicity of part $r$ in $\Delta$. -/
@[expose]
def partMultFactorial {d : ℕ} (Δ : d.Partition) : ℕ :=
  ∏ r ∈ Δ.parts.toFinset, (TauCeti.partMultiplicity Δ r).factorial

/-- Definitional expansion of `partMultFactorial`. -/
theorem partMultFactorial_def {d : ℕ} (Δ : d.Partition) :
    partMultFactorial Δ = ∏ r ∈ Δ.parts.toFinset, (TauCeti.partMultiplicity Δ r).factorial := rfl

/-- The multiplicity factorial $\Delta!$ is strictly positive for every partition $\Delta$. -/
theorem partMultFactorial_pos {d : ℕ} (Δ : d.Partition) : 0 < partMultFactorial Δ :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- The multiplicity factorial $\Delta!$ is nonzero for every partition $\Delta$. -/
theorem partMultFactorial_ne_zero {d : ℕ} (Δ : d.Partition) : partMultFactorial Δ ≠ 0 :=
  (partMultFactorial_pos Δ).ne'

/-- The centralizer weight $z_\Delta$ factors into the product of prime-part powers
$\prod_r r^{m_r(\Delta)}$ times the multiplicity factorial $\Delta!$. -/
theorem zPart_eq_prod_pow_mul_partMultFactorial {d : ℕ} (Δ : d.Partition) :
    TauCeti.zPart Δ =
      (∏ r ∈ Δ.parts.toFinset, r ^ TauCeti.partMultiplicity Δ r) * partMultFactorial Δ := by
  rw [TauCeti.zPart_def, partMultFactorial_def, Finset.prod_mul_distrib]

@[simp, grind =]
theorem partMultFactorial_ones (d : ℕ) :
    partMultFactorial (TauCeti.Nat.Partition.ones d) = d.factorial := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [partMultFactorial]
  · simp [partMultFactorial, TauCeti.Nat.Partition.ones_parts, Multiset.toFinset_replicate, hd]

@[simp, grind =]
theorem partMultFactorial_indiscrete {d : ℕ} (hd : d ≠ 0) :
    partMultFactorial (Nat.Partition.indiscrete d) = 1 := by
  simp [partMultFactorial, Nat.Partition.indiscrete_parts hd]

/-- For $n \ne 0$, the two-row partition $(n + 1, 1) \vdash n + 2$ has distinct parts $n + 1$ and
$1$, so its multiplicity factorial is $1$. -/
@[simp, grind =]
theorem partMultFactorial_singletonSecondRow {n : ℕ} (hn : n ≠ 0) :
    partMultFactorial (TauCeti.Nat.Partition.singletonSecondRow n) = 1 := by
  have h1 : 1 ∉ ({n + 1} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have hfin : (TauCeti.Nat.Partition.singletonSecondRow n).parts.toFinset = {1, n + 1} := by
    ext x; simp [TauCeti.Nat.Partition.singletonSecondRow_parts, or_comm]
  have hc1 : ((TauCeti.Nat.Partition.singletonSecondRow n).parts).count 1 = 1 := by
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons,
      Multiset.count_cons_of_ne (by omega), Multiset.count_singleton_self]
  have hcn : ((TauCeti.Nat.Partition.singletonSecondRow n).parts).count (n + 1) = 1 := by
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons,
      Multiset.count_cons_self, Multiset.count_eq_zero.mpr (by simp; omega)]
  rw [partMultFactorial_def, hfin, Finset.prod_insert h1, Finset.prod_singleton,
    TauCeti.partMultiplicity_eq_count, TauCeti.partMultiplicity_eq_count, hc1, hcn]
  rfl

@[simp, grind =]
theorem partMultFactorial_singletonSecondRow_zero :
    partMultFactorial (TauCeti.Nat.Partition.singletonSecondRow 0) = 2 := by
  simp [partMultFactorial, TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons]

/-- Complete value of `partMultFactorial` on `TauCeti.Nat.Partition.singletonSecondRow n` for all
$n \in \mathbb{N}$: at $n = 0$ the partition is $(1, 1)$ with $\Delta! = 2$, and for $n \ne 0$ the
parts $n + 1$ and $1$ are distinct with $\Delta! = 1$. -/
theorem partMultFactorial_singletonSecondRow_eq (n : ℕ) :
    partMultFactorial (TauCeti.Nat.Partition.singletonSecondRow n) = if n = 0 then 2 else 1 := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

end PartMultFactorial

/-! ### Laurent genus parameter powers and complex evaluation -/

section LaurentGenus

/-- Integer power $z^m$ of the formal genus parameter inside any $\mathbb{C}[z, z^{-1}]$-algebra
$R$. -/
@[expose]
noncomputable def zPow (R : Type*) [CommSemiring R] [Algebra (LaurentPolynomial ℂ) R] (m : ℤ) : R :=
  algebraMap (LaurentPolynomial ℂ) R (LaurentPolynomial.T m)

/-- Definitional expansion of `zPow`. -/
theorem zPow_def (R : Type*) [CommSemiring R] [Algebra (LaurentPolynomial ℂ) R] (m : ℤ) :
    zPow R m = algebraMap (LaurentPolynomial ℂ) R (LaurentPolynomial.T m) := rfl

@[simp, grind =]
theorem zPow_zero (R : Type*) [CommSemiring R] [Algebra (LaurentPolynomial ℂ) R] : zPow R 0 = 1 :=
  by rw [zPow_def, LaurentPolynomial.T_zero, map_one]

/-- Addition law $z^{m + n} = z^m z^n$ for `zPow`. -/
theorem zPow_add (R : Type*) [CommSemiring R] [Algebra (LaurentPolynomial ℂ) R] (m n : ℤ) :
    zPow R (m + n) = zPow R m * zPow R n := by
  rw [zPow_def, LaurentPolynomial.T_add, map_mul, ← zPow_def, ← zPow_def]

/-- Subtraction law $z^{m - n} = z^m z^{-n}$ for `zPow`. -/
theorem zPow_sub (R : Type*) [CommSemiring R] [Algebra (LaurentPolynomial ℂ) R] (m n : ℤ) :
    zPow R (m - n) = zPow R m * zPow R (-n) := by rw [sub_eq_add_neg, zPow_add]

/-- Inverse cancellation $z^{-m} z^m = 1$ for `zPow`. -/
theorem zPow_neg_mul_self (R : Type*) [CommSemiring R] [Algebra (LaurentPolynomial ℂ) R] (m : ℤ) :
    zPow R (-m) * zPow R m = 1 := by rw [← zPow_add, neg_add_cancel, zPow_zero]

/-- Right inverse cancellation $z^m z^{-m} = 1$ for `zPow`. -/
theorem zPow_mul_neg_self (R : Type*) [CommSemiring R] [Algebra (LaurentPolynomial ℂ) R] (m : ℤ) :
    zPow R m * zPow R (-m) = 1 := by rw [← zPow_add, add_neg_cancel, zPow_zero]

@[simp, grind =]
theorem zPow_laurent (m : ℤ) : zPow (LaurentPolynomial ℂ) m = LaurentPolynomial.T m := rfl

/-- Every integer power $z^m$ in `LaurentPolynomial ℂ` is nonzero. -/
theorem zPow_ne_zero (m : ℤ) : zPow (LaurentPolynomial ℂ) m ≠ 0 :=
  (LaurentPolynomial.isUnit_T m).ne_zero

/-- Evaluation $\mathbb{C}$-algebra homomorphism $\mathbb{C}[z, z^{-1}] \to \mathbb{C}$ specializing
$T^m \mapsto z^m$ for any nonzero complex number $z \ne 0$. -/
noncomputable def laurentEvalAlgHom {z : ℂ} (hz : z ≠ 0) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ where
  toRingHom := LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz)
  commutes' r := by simp [← LaurentPolynomial.C_eq_algebraMap]

@[simp, grind =]
theorem laurentEvalAlgHom_T {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    laurentEvalAlgHom hz (LaurentPolynomial.T m) = z ^ m := by
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz) (LaurentPolynomial.T m) = z ^ m
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

@[simp, grind =]
theorem laurentEvalAlgHom_C {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    laurentEvalAlgHom hz (LaurentPolynomial.C c) = c := by
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz) (LaurentPolynomial.C c) = c
  simp

end LaurentGenus

/-! ### Time-variable monomials and weighted-degree-$d$ basis -/

section TimeMonomial

/-- The time-variable monomial $p_\Delta = \prod_{r \ge 1} p_r^{m_r(\Delta)}$ in
`MvPolynomial ℕ+ R` associated to a partition $\Delta \vdash d$. -/
@[expose]
noncomputable def timeMonomial (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    MvPolynomial ℕ+ R :=
  MvPolynomial.monomial (TauCeti.SymmetricFunction.partitionToFinsupp Δ) 1

/-- Definitional expansion of `timeMonomial`. -/
theorem timeMonomial_def (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    timeMonomial R Δ = MvPolynomial.monomial (TauCeti.SymmetricFunction.partitionToFinsupp Δ) 1 :=
  rfl

private theorem monomial_eq_multiset_pmap_prod (R : Type*) [CommSemiring R] (M : Multiset ℕ)
    (hM : ∀ r ∈ M, 0 < r) (s : ℕ+ →₀ ℕ) (hs : ∀ k : ℕ+, s k = M.count (k : ℕ)) :
    MvPolynomial.monomial s (1 : R) =
      (M.pmap (fun r hr ↦ (MvPolynomial.X ⟨r, hr⟩ : MvPolynomial ℕ+ R)) hM).prod := by
  induction M using Multiset.induction_on generalizing s with
  | empty =>
    have hs0 : s = 0 := by ext k; simpa using hs k
    simp [hs0]
  | cons a M ih =>
    have ha : 0 < a := hM a (Multiset.mem_cons_self a M)
    have hM' : ∀ r ∈ M, 0 < r := fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr)
    let k₀ : ℕ+ := ⟨a, ha⟩
    let s' : ℕ+ →₀ ℕ := s - Finsupp.single k₀ 1
    have hs'_apply : ∀ k : ℕ+, s' k = M.count (k : ℕ) := fun k ↦ by
      rw [Finsupp.tsub_apply, hs k]
      by_cases hk : k = k₀
      · subst hk
        change Multiset.count a (a ::ₘ M) - (Finsupp.single k₀ 1) k₀ = Multiset.count a M
        rw [Finsupp.single_eq_same, Multiset.count_cons_self]; omega
      · have hval : (k : ℕ) ≠ a := fun h ↦ hk (PNat.coe_injective h)
        rw [Finsupp.single_eq_of_ne hk, Multiset.count_cons_of_ne hval, Nat.sub_zero]
    have hs_eq : s = Finsupp.single k₀ 1 + s' := by
      ext k; rw [Finsupp.add_apply, hs k, hs'_apply k]
      by_cases hk : k = k₀
      · subst hk
        change Multiset.count a (a ::ₘ M) = (Finsupp.single k₀ 1) k₀ + Multiset.count a M
        rw [Finsupp.single_eq_same, Multiset.count_cons_self]; omega
      · have hval : (k : ℕ) ≠ a := fun h ↦ hk (PNat.coe_injective h)
        rw [Finsupp.single_eq_of_ne hk, Multiset.count_cons_of_ne hval, zero_add]
    have hX : (MvPolynomial.monomial (Finsupp.single k₀ 1) (1 : R)) = MvPolynomial.X k₀ := rfl
    rw [hs_eq, ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial, hX,
      ih hM' s' hs'_apply, Multiset.pmap_cons, Multiset.prod_cons]

/-- The time-variable monomial $p_\Delta$ equals the product $\prod_{\delta \in \Delta} p_\delta$
over the parts of $\Delta$ counted with multiplicity. -/
theorem timeMonomial_eq_prod_parts (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    timeMonomial R Δ =
      (Δ.parts.pmap (fun r hr ↦ (MvPolynomial.X ⟨r, hr⟩ : MvPolynomial ℕ+ R))
        (fun _ hr ↦ Δ.parts_pos hr)).prod :=
  monomial_eq_multiset_pmap_prod R Δ.parts (fun _ hr ↦ Δ.parts_pos hr)
    (TauCeti.SymmetricFunction.partitionToFinsupp Δ) fun _ ↦ rfl

@[simp, grind =]
theorem timeMonomial_ones (R : Type*) [CommSemiring R] (d : ℕ) :
    timeMonomial R (TauCeti.Nat.Partition.ones d) = MvPolynomial.X 1 ^ d := by
  rw [timeMonomial_def]
  have hs : TauCeti.SymmetricFunction.partitionToFinsupp (TauCeti.Nat.Partition.ones d) =
      Finsupp.single (1 : ℕ+) d := by
    ext k; rw [TauCeti.SymmetricFunction.partitionToFinsupp_apply, TauCeti.Nat.Partition.ones_parts]
    by_cases hk : k = 1
    · subst hk; simp
    · have hval : (1 : ℕ) ≠ (k : ℕ) := fun h ↦ hk (PNat.coe_injective h.symm)
      rw [Finsupp.single_eq_of_ne hk, Multiset.count_replicate, ite_eq_right hval]
  rw [hs, MvPolynomial.X_pow_eq_monomial]

/-- For $d \ne 0$, the time monomial of the one-part partition $(d) \vdash d$ is $p_d$. -/
@[simp, grind =]
theorem timeMonomial_indiscrete (R : Type*) [CommSemiring R] {d : ℕ} (hd : d ≠ 0) :
    timeMonomial R (Nat.Partition.indiscrete d) = MvPolynomial.X ⟨d, Nat.pos_of_ne_zero hd⟩ := by
  rw [timeMonomial_def]
  let kd : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd⟩
  have hs : TauCeti.SymmetricFunction.partitionToFinsupp (Nat.Partition.indiscrete d) =
      Finsupp.single kd 1 := by
    ext k
    rw [TauCeti.SymmetricFunction.partitionToFinsupp_apply, Nat.Partition.indiscrete_parts hd]
    by_cases hk : k = kd
    · subst hk; rw [Finsupp.single_eq_same]; exact Multiset.count_singleton_self d
    · have hval : (k : ℕ) ≠ d := fun h ↦ hk (PNat.coe_injective h)
      rw [Finsupp.single_eq_of_ne hk, Multiset.count_singleton, ite_eq_right hval]
  rw [hs]; rfl

/-- The time monomial of the two-part partition $(n + 1, 1) \vdash n + 2$ is $p_{n + 1} p_1$. -/
@[simp, grind =]
theorem timeMonomial_singletonSecondRow (R : Type*) [CommSemiring R] (n : ℕ) :
    timeMonomial R (TauCeti.Nat.Partition.singletonSecondRow n) =
      MvPolynomial.X ⟨n + 1, Nat.succ_pos n⟩ * MvPolynomial.X 1 := by
  rw [timeMonomial_def]
  let kn : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hs : TauCeti.SymmetricFunction.partitionToFinsupp
      (TauCeti.Nat.Partition.singletonSecondRow n) =
      Finsupp.single kn 1 + Finsupp.single (1 : ℕ+) 1 := by
    ext k
    rw [TauCeti.SymmetricFunction.partitionToFinsupp_apply,
      TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons, Finsupp.add_apply]
    by_cases hkn : k = kn <;> by_cases hk1 : k = 1
    · subst hk1
      have hval : (1 : ℕ) = n + 1 := congrArg PNat.val hkn
      obtain rfl : n = 0 := by omega
      simp [kn]
    · subst hkn
      have hval : n + 1 ≠ 1 := fun h ↦ hk1 (PNat.coe_injective h)
      change Multiset.count (n + 1) ((n + 1) ::ₘ {1}) =
        Finsupp.single kn 1 kn + Finsupp.single (1 : ℕ+) 1 kn
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk1, Multiset.count_cons_self,
        Multiset.count_singleton, ite_eq_right hval, add_zero, zero_add]
    · subst hk1
      have hval : (1 : ℕ) ≠ n + 1 := fun h ↦ hkn (PNat.coe_injective h)
      change Multiset.count 1 ((n + 1) ::ₘ {1}) =
        Finsupp.single kn 1 1 + Finsupp.single (1 : ℕ+) 1 1
      rw [Finsupp.single_eq_of_ne hkn, Finsupp.single_eq_same, Multiset.count_cons_of_ne hval,
        Multiset.count_singleton_self]
    · have hvaln : (k : ℕ) ≠ n + 1 := fun h ↦ hkn (PNat.coe_injective h)
      have hval1 : (k : ℕ) ≠ 1 := fun h ↦ hk1 (PNat.coe_injective h)
      rw [Finsupp.single_eq_of_ne hkn, Finsupp.single_eq_of_ne hk1,
        Multiset.count_cons_of_ne hvaln, Multiset.count_singleton, ite_eq_right hval1, add_zero]
  rw [hs, ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial]; rfl

@[simp, grind =]
theorem map_timeMonomial {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {d : ℕ}
    (Δ : d.Partition) :
    MvPolynomial.map f (timeMonomial R Δ) = timeMonomial S Δ := by
  rw [timeMonomial_def, timeMonomial_def, MvPolynomial.map_monomial, map_one]

/-- Evaluating `timeMonomial R Δ` at a family $f : \mathbb{N}_+ \to A$ produces the product of
$f(\delta)$ over the parts $\delta$ of $\Delta$. -/
theorem aeval_timeMonomial {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (f : ℕ+ → A) {d : ℕ} (Δ : d.Partition) :
    MvPolynomial.aeval f (timeMonomial R Δ) =
      (Δ.parts.pmap (fun r hr ↦ f ⟨r, hr⟩) (fun _ hr ↦ Δ.parts_pos hr)).prod := by
  rw [timeMonomial_eq_prod_parts, map_multiset_prod, Multiset.map_pmap]
  congr 1
  refine Multiset.pmap_congr (s := Δ.parts) fun r _ hr₁ hr₂ ↦ ?_
  let k₁ : ℕ+ := ⟨r, hr₁⟩
  let k₂ : ℕ+ := ⟨r, hr₂⟩
  have hk : k₁ = k₂ := rfl
  change MvPolynomial.aeval f (MvPolynomial.X k₁) = f k₂
  rw [hk, MvPolynomial.aeval_X]

@[simp, grind =]
theorem psumAlgHom_timeMonomial (R : Type*) [CommSemiring R] {d : ℕ} (Δ : d.Partition) :
    TauCeti.SymmetricFunction.psumAlgHom R (timeMonomial R Δ) =
      DirectSum.of _ d (TauCeti.stablePsumPartBases R Δ) :=
  TauCeti.SymmetricFunction.psumAlgHom_monomial_partitionToFinsupp R Δ

/-- The $R$-submodule of weighted-homogeneous polynomials of weighted degree $d$ in the time
variables $p_1, p_2, \dots$, where $p_k$ has weight $k$. -/
@[expose]
noncomputable def WeightedTimePoly (R : Type*) [CommSemiring R] (d : ℕ) :
    Submodule R (MvPolynomial ℕ+ R) :=
  MvPolynomial.weightedHomogeneousSubmodule R PNat.val d

/-- Definitional expansion of `WeightedTimePoly`. -/
theorem WeightedTimePoly_def (R : Type*) [CommSemiring R] (d : ℕ) :
    WeightedTimePoly R d = MvPolynomial.weightedHomogeneousSubmodule R PNat.val d := rfl

/-- For every $\Delta \vdash d$, the time monomial $p_\Delta$ is weighted-homogeneous of degree
$d$. -/
theorem isWeightedHomogeneous_timeMonomial (R : Type*) [CommSemiring R] {d : ℕ}
    (Δ : d.Partition) :
    MvPolynomial.IsWeightedHomogeneous PNat.val (timeMonomial R Δ) d :=
  MvPolynomial.isWeightedHomogeneous_monomial PNat.val _ 1
    (TauCeti.SymmetricFunction.weight_partitionToFinsupp Δ)

/-- Every time monomial $p_\Delta$ with $\Delta \vdash d$ belongs to `WeightedTimePoly R d`. -/
theorem timeMonomial_mem_weightedTimePoly (R : Type*) [CommSemiring R] {d : ℕ}
    (Δ : d.Partition) :
    timeMonomial R Δ ∈ WeightedTimePoly R d :=
  isWeightedHomogeneous_timeMonomial R Δ

private def weightFinsuppToPartition {d : ℕ} (s : ℕ+ →₀ ℕ)
    (hs : Finsupp.weight PNat.val s = d) : d.Partition where
  parts := s.sum fun k m ↦ Multiset.replicate m (k : ℕ)
  parts_pos := by
    intro i hi
    rw [Finsupp.sum, Multiset.mem_sum] at hi
    obtain ⟨k, _, hk⟩ := hi; exact Multiset.eq_of_mem_replicate hk ▸ k.pos
  parts_sum := by
    rw [Finsupp.sum, Multiset.sum_sum]
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using hs

private theorem partitionToFinsupp_weightFinsuppToPartition {d : ℕ} (s : ℕ+ →₀ ℕ)
    (hs : Finsupp.weight PNat.val s = d) :
    TauCeti.SymmetricFunction.partitionToFinsupp (weightFinsuppToPartition s hs) = s := by
  classical
  ext k
  change Multiset.count (k : ℕ) (∑ j ∈ s.support, Multiset.replicate (s j) (j : ℕ)) = s k
  rw [Multiset.count_sum', Finset.sum_eq_single k]
  · simp
  · exact fun j _ hjk ↦ by
      rw [Multiset.count_replicate, ite_eq_right fun h ↦ hjk (PNat.coe_injective h)]
  · exact fun hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, Multiset.replicate_zero, Multiset.count_zero]

private theorem partitionToFinsupp_injective {d : ℕ} :
    Function.Injective (TauCeti.SymmetricFunction.partitionToFinsupp (n := d)) := fun _ _ h ↦
  Nat.Partition.ext <| Multiset.ext.mpr fun r ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact DFunLike.congr_fun h ⟨r, hr⟩

private theorem weightFinsuppToPartition_partitionToFinsupp {d : ℕ} (Δ : d.Partition) :
    weightFinsuppToPartition (TauCeti.SymmetricFunction.partitionToFinsupp Δ)
      (TauCeti.SymmetricFunction.weight_partitionToFinsupp Δ) = Δ :=
  partitionToFinsupp_injective (partitionToFinsupp_weightFinsuppToPartition _ _)

private noncomputable def weightedTimePolyEquiv (R : Type*) [CommSemiring R] (d : ℕ) :
    WeightedTimePoly R d ≃ₗ[R] (d.Partition →₀ R) where
  toFun p := Finsupp.equivFunOnFinite.symm fun Δ ↦
    p.1.coeff (TauCeti.SymmetricFunction.partitionToFinsupp Δ)
  map_add' _ _ := by ext; simp [Finsupp.coe_equivFunOnFinite_symm]
  map_smul' _ _ := by ext; simp [Finsupp.coe_equivFunOnFinite_symm]
  invFun c := ⟨∑ Δ : d.Partition, c Δ • timeMonomial R Δ,
    Submodule.sum_mem _ fun Δ _ ↦ Submodule.smul_mem _ _ (timeMonomial_mem_weightedTimePoly R Δ)⟩
  left_inv p := by
    ext s
    change (∑ Δ : d.Partition,
        p.1.coeff (TauCeti.SymmetricFunction.partitionToFinsupp Δ) • timeMonomial R Δ).coeff s =
      p.1.coeff s
    classical
    rw [MvPolynomial.coeff_sum]
    simp only [timeMonomial_def, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hs : Finsupp.weight PNat.val s = d
    · rw [Finset.sum_eq_single (weightFinsuppToPartition s hs)]
      · rw [partitionToFinsupp_weightFinsuppToPartition, ite_eq_left rfl]
      · intro Δ _ hΔ; refine ite_eq_right fun h ↦ hΔ ?_
        subst h; exact (weightFinsuppToPartition_partitionToFinsupp Δ).symm
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact (p.2.coeff_eq_zero s hs).symm
      · exact fun Δ _ ↦ ite_eq_right fun (h : TauCeti.SymmetricFunction.partitionToFinsupp Δ = s) ↦
          hs (h ▸ TauCeti.SymmetricFunction.weight_partitionToFinsupp Δ)
  right_inv c := by
    classical
    ext Δ
    change (∑ Δ' : d.Partition, c Δ' • timeMonomial R Δ').coeff
        (TauCeti.SymmetricFunction.partitionToFinsupp Δ) = c Δ
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single Δ]
    · simp [timeMonomial_def]
    · exact fun Δ' _ hne ↦ by
        rw [MvPolynomial.coeff_smul, timeMonomial_def, MvPolynomial.coeff_monomial,
          ite_eq_right (fun h ↦ hne (partitionToFinsupp_injective h)), smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The canonical $R$-basis of `WeightedTimePoly R d` indexed by partitions $\Delta \vdash d$,
given by the time monomials $p_\Delta$. -/
noncomputable def timeMonomialBasis (R : Type*) [CommSemiring R] (d : ℕ) :
    Module.Basis d.Partition R (WeightedTimePoly R d) :=
  Module.Basis.ofRepr (weightedTimePolyEquiv R d)

@[simp, grind =]
theorem coe_timeMonomialBasis_apply (R : Type*) [CommSemiring R] (d : ℕ) (Δ : d.Partition) :
    ((timeMonomialBasis R d Δ : WeightedTimePoly R d) : MvPolynomial ℕ+ R) =
      timeMonomial R Δ := by
  classical
  have h1 : timeMonomialBasis R d Δ = (weightedTimePolyEquiv R d).symm (Finsupp.single Δ 1) :=
    (timeMonomialBasis R d).repr.injective <|
      (Module.Basis.repr_self _ _).trans ((weightedTimePolyEquiv R d).apply_symm_apply _).symm
  rw [h1]
  change (∑ Δ' : d.Partition, (Finsupp.single Δ (1 : R) Δ') • timeMonomial R Δ') =
    timeMonomial R Δ
  rw [Finset.sum_eq_single Δ]
  · simp
  · exact fun _ _ hne ↦ by rw [Finsupp.single_eq_of_ne hne, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

@[simp, grind =]
theorem timeMonomialBasis_repr_timeMonomial (R : Type*) [CommSemiring R] {d : ℕ}
    (Δ : d.Partition) (hΔ : timeMonomial R Δ ∈ WeightedTimePoly R d) :
    (timeMonomialBasis R d).repr ⟨timeMonomial R Δ, hΔ⟩ = Finsupp.single Δ 1 := by
  have heq : (⟨timeMonomial R Δ, hΔ⟩ : WeightedTimePoly R d) = timeMonomialBasis R d Δ :=
    Subtype.ext (coe_timeMonomialBasis_apply R d Δ).symm
  rw [heq, Module.Basis.repr_self]

end TimeMonomial

/-! ### Time-variable partial differential operators and monomial orthogonality -/

section TimePDeriv

/-- Partial derivatives with respect to time variables commute pairwise as $R$-linear
endomorphisms of `MvPolynomial ℕ+ R`. -/
theorem commute_pderiv_toLinearMap (R : Type*) [CommSemiring R] (i j : ℕ+) :
    Commute ((MvPolynomial.pderiv (R := R) i).toLinearMap)
      ((MvPolynomial.pderiv (R := R) j).toLinearMap) :=
  LinearMap.ext fun p ↦ MvPolynomial.pderiv_comm i j p

/-- The normalized higher partial differential operator
$\frac{\partial}{\partial p_\Delta} =
  \frac{1}{\Delta!} \frac{\partial}{\partial p_{\delta_1}} \cdots
  \frac{\partial}{\partial p_{\delta_n}}$
associated to a partition $\Delta \vdash d$ over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
noncomputable def timePDeriv (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ} (Δ : d.Partition) :
    Module.End R (MvPolynomial ℕ+ R) :=
  algebraMap ℚ R (partMultFactorial Δ : ℚ)⁻¹ •
    (((Δ.parts.sort (· ≥ ·)).pmap
      (fun r hr ↦ (MvPolynomial.pderiv (R := R) (⟨r, hr⟩ : ℕ+)).toLinearMap)
      (fun _ hr ↦ Δ.parts_pos (by simpa using hr))).prod)

/-- Definitional expansion of `timePDeriv`. -/
theorem timePDeriv_def (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ} (Δ : d.Partition) :
    timePDeriv R Δ =
      algebraMap ℚ R (partMultFactorial Δ : ℚ)⁻¹ •
        (((Δ.parts.sort (· ≥ ·)).pmap
          (fun r hr ↦ (MvPolynomial.pderiv (R := R) (⟨r, hr⟩ : ℕ+)).toLinearMap)
          (fun _ hr ↦ Δ.parts_pos (by simpa using hr))).prod) := rfl

private theorem list_prod_map_eq_of_perm {α M : Type*} [Monoid M] {f : α → M}
    (hcomm : ∀ x y, Commute (f x) (f y)) {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [List.prod_cons, ih]
  | swap x y l => simp only [List.map_cons, List.prod_cons, ← mul_assoc, (hcomm y x).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_perm_of_map_injective {α β : Type*} {g : α → β} (hg : Function.Injective g)
    {l₁ l₂ : List α} (h : (l₁.map g).Perm (l₂.map g)) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons b l₂ => simpa using h.length_eq
  | cons a l₁ ih =>
    obtain ⟨a', ha'mem, ha'eq⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
    cases hg ha'eq
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha'mem
    have hperm2 : (a :: (s ++ t)).Perm (s ++ a :: t) := List.perm_middle.symm
    have hmap2 : ((a :: (s ++ t)).map g).Perm ((s ++ a :: t).map g) := by
      simpa [List.map_append] using hperm2.map g
    exact (List.Perm.cons a (ih (List.Perm.cons_inv (h.trans hmap2.symm)))).trans hperm2

private theorem list_map_pmap_pnat (u : List ℕ) (hu : ∀ r ∈ u, 0 < r) :
    (u.pmap (fun r hr ↦ (⟨r, hr⟩ : ℕ+)) hu).map PNat.val = u := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (a :: ·) (ih _)

private theorem list_map_pmap_apply {α : Type*} (u : List ℕ) (hu : ∀ r ∈ u, 0 < r) (f : ℕ+ → α) :
    (u.pmap (fun r hr ↦ (⟨r, hr⟩ : ℕ+)) hu).map f = u.pmap (fun r hr ↦ f ⟨r, hr⟩) hu := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (f ⟨a, _⟩ :: ·) (ih _)

/-- Order-independence of `timePDeriv`: any ordering $l = (k_1, \dots, k_n)$ of the positive parts
of $\Delta$ yields the same differential operator $\frac{\partial}{\partial p_\Delta}$. -/
theorem timePDeriv_eq_of_map_val_eq (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ}
    (Δ : d.Partition) (l : List ℕ+) (hl : (l.map PNat.val : Multiset ℕ) = Δ.parts) :
    timePDeriv R Δ =
      algebraMap ℚ R (partMultFactorial Δ : ℚ)⁻¹ •
        (l.map fun k ↦ (MvPolynomial.pderiv (R := R) k).toLinearMap).prod := by
  let l₀ : List ℕ+ :=
    (Δ.parts.sort (· ≥ ·)).pmap (fun r hr ↦ (⟨r, hr⟩ : ℕ+))
      (fun _ hr ↦ Δ.parts_pos (by simpa using hr))
  have hl₀_val : l₀.map PNat.val = Δ.parts.sort (· ≥ ·) := list_map_pmap_pnat _ _
  have hcoe : (l.map PNat.val : Multiset ℕ) = (l₀.map PNat.val : Multiset ℕ) := by
    rw [hl, hl₀_val, Multiset.sort_eq]
  have hp := list_prod_map_eq_of_perm (commute_pderiv_toLinearMap R)
    (list_perm_of_map_injective PNat.coe_injective (Multiset.coe_eq_coe.mp hcoe))
  rw [timePDeriv_def, hp]
  congr 2
  exact (list_map_pmap_apply _ _ (fun k ↦ (MvPolynomial.pderiv (R := R) k).toLinearMap)).symm

/-- Explicit formula for `timePDeriv` on the finest partition $(1^d) \vdash d$. -/
theorem timePDeriv_ones (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    timePDeriv R (TauCeti.Nat.Partition.ones d) =
      algebraMap ℚ R (d.factorial : ℚ)⁻¹ • ((MvPolynomial.pderiv (R := R) 1).toLinearMap ^ d) := by
  have hl : ((List.replicate d (1 : ℕ+)).map PNat.val : Multiset ℕ) =
      (TauCeti.Nat.Partition.ones d).parts := by
    rw [List.map_replicate, TauCeti.Nat.Partition.ones_parts]; rfl
  rw [timePDeriv_eq_of_map_val_eq R _ (List.replicate d (1 : ℕ+)) hl, partMultFactorial_ones,
    List.map_replicate, List.prod_replicate]

/-- Explicit formula for `timePDeriv` on the one-part partition $(d) \vdash d$ for $d \ne 0$. -/
@[simp, grind =]
theorem timePDeriv_indiscrete (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ} (hd : d ≠ 0) :
    timePDeriv R (Nat.Partition.indiscrete d) =
      (MvPolynomial.pderiv (R := R) ⟨d, Nat.pos_of_ne_zero hd⟩).toLinearMap := by
  let k : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd⟩
  have hl : (([k].map PNat.val : List ℕ) : Multiset ℕ) = (Nat.Partition.indiscrete d).parts := by
    rw [Nat.Partition.indiscrete_parts hd]; rfl
  rw [timePDeriv_eq_of_map_val_eq R _ [k] hl, partMultFactorial_indiscrete hd]
  change algebraMap ℚ R (1 : ℕ)⁻¹ • ((MvPolynomial.pderiv (R := R) k).toLinearMap * 1) = _
  rw [Nat.cast_one, inv_one, map_one, one_smul, mul_one]

/-- Explicit formula for `timePDeriv` on the two-row partition $(n + 1, 1) \vdash n + 2$ for
$n \ne 0$. -/
@[simp, grind =]
theorem timePDeriv_singletonSecondRow (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}
    (hn : n ≠ 0) :
    timePDeriv R (TauCeti.Nat.Partition.singletonSecondRow n) =
      (MvPolynomial.pderiv (R := R) ⟨n + 1, Nat.succ_pos n⟩).toLinearMap *
        (MvPolynomial.pderiv (R := R) 1).toLinearMap := by
  let kn : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hl : (([kn, 1].map PNat.val : List ℕ) : Multiset ℕ) =
      (TauCeti.Nat.Partition.singletonSecondRow n).parts := by
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons]; rfl
  rw [timePDeriv_eq_of_map_val_eq R _ [kn, 1] hl, partMultFactorial_singletonSecondRow hn]
  change algebraMap ℚ R (1 : ℕ)⁻¹ •
      ((MvPolynomial.pderiv (R := R) kn).toLinearMap *
        ((MvPolynomial.pderiv (R := R) 1).toLinearMap * 1)) = _
  rw [Nat.cast_one, inv_one, map_one, one_smul, mul_one]

/-- General formula for `timePDeriv` on `TauCeti.Nat.Partition.singletonSecondRow n` valid for all
$n \in \mathbb{N}$ (including $n = 0$, where $(1, 1)$ acquires the factor $1/2$). -/
theorem timePDeriv_singletonSecondRow_eq (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    timePDeriv R (TauCeti.Nat.Partition.singletonSecondRow n) =
      algebraMap ℚ R (partMultFactorial (TauCeti.Nat.Partition.singletonSecondRow n) : ℚ)⁻¹ •
        ((MvPolynomial.pderiv (R := R) ⟨n + 1, Nat.succ_pos n⟩).toLinearMap *
          (MvPolynomial.pderiv (R := R) 1).toLinearMap) := by
  let kn : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hl : (([kn, 1].map PNat.val : List ℕ) : Multiset ℕ) =
      (TauCeti.Nat.Partition.singletonSecondRow n).parts := by
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons]; rfl
  rw [timePDeriv_eq_of_map_val_eq R _ [kn, 1] hl]
  change algebraMap ℚ R _ •
      ((MvPolynomial.pderiv (R := R) kn).toLinearMap *
        ((MvPolynomial.pderiv (R := R) 1).toLinearMap * 1)) = _
  rw [mul_one]

private theorem end_mul_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f g : Module.End R M) (x : M) : (f * g) x = f (g x) := rfl

private theorem pderiv_pow_monomial (R : Type*) [CommSemiring R] (k : ℕ+) (m : ℕ) (s : ℕ+ →₀ ℕ)
    (a : R) :
    ((MvPolynomial.pderiv (R := R) k).toLinearMap ^ m) (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - Finsupp.single k m) (a * ((s k).descFactorial m : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', end_mul_apply, ih]
    change MvPolynomial.pderiv k
        (MvPolynomial.monomial (s - Finsupp.single k m) (a * ((s k).descFactorial m : R))) = _
    rw [MvPolynomial.pderiv_monomial, tsub_tsub, ← Finsupp.single_add]
    congr 1
    simp [Finsupp.tsub_apply, Nat.descFactorial_succ, mul_assoc, mul_comm ((s k - m : ℕ) : R)]

private theorem prod_pderiv_pow_monomial (R : Type*) [CommSemiring R] (u : List ℕ+)
    (hu : u.Nodup) (f s : ℕ+ →₀ ℕ) (a : R) :
    ((u.map fun k ↦ (MvPolynomial.pderiv (R := R) k).toLinearMap ^ (f k)).prod)
        (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - ∑ k ∈ u.toFinset, Finsupp.single k (f k))
        (a * ∏ k ∈ u.toFinset, ((s k).descFactorial (f k) : R)) := by
  classical
  induction u with
  | nil => simp
  | cons k u ih =>
    obtain ⟨hk, hu'⟩ := List.nodup_cons.mp hu
    have hk_fin : k ∉ u.toFinset := by simpa using hk
    rw [List.map_cons, List.prod_cons, end_mul_apply, ih hu', pderiv_pow_monomial]
    have hsum_apply : (∑ j ∈ u.toFinset, Finsupp.single j (f j)) k = 0 :=
      (Finset.sum_apply' ..).trans <|
        Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne fun h ↦ hk_fin (h ▸ hj)
    have hsk : (s - ∑ j ∈ u.toFinset, Finsupp.single j (f j)) k = s k := by
      rw [Finsupp.tsub_apply, hsum_apply, Nat.sub_zero]
    rw [List.toFinset_cons, Finset.sum_insert hk_fin, Finset.prod_insert hk_fin, hsk, tsub_tsub,
      add_comm (Finsupp.single k (f k))]
    congr 1; ring

private theorem list_prod_flatMap_replicate {α M : Type*} [Monoid M] (u : List α) (g : α → ℕ)
    (h : α → M) :
    ((u.flatMap fun k ↦ List.replicate (g k) k).map h).prod =
      (u.map fun k ↦ h k ^ g k).prod := by
  induction u with
  | nil => simp
  | cons k u ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

private theorem list_count_flatMap_replicate (u : List ℕ+) (hu : u.Nodup) (g : ℕ+ → ℕ)
    (k₀ : ℕ+) :
    List.count k₀ (u.flatMap fun k ↦ List.replicate (g k) k) =
      if k₀ ∈ u then g k₀ else 0 := by
  induction u with
  | nil => simp
  | cons k u ih =>
    obtain ⟨hk, hu'⟩ := List.nodup_cons.mp hu
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hu']
    by_cases heq : k₀ = k
    · subst heq; simp [hk]
    · simp [heq, beq_false_of_ne (Ne.symm heq)]

private theorem flatMap_replicate_parts {d : ℕ} (Δ : d.Partition) :
    ((((TauCeti.SymmetricFunction.partitionToFinsupp Δ).support.toList.flatMap fun k ↦
      List.replicate (TauCeti.SymmetricFunction.partitionToFinsupp Δ k) k).map PNat.val : List ℕ) :
        Multiset ℕ) = Δ.parts := by
  classical
  set f := TauCeti.SymmetricFunction.partitionToFinsupp Δ
  refine Multiset.ext.mpr fun r ↦ ?_
  rw [← Multiset.map_coe]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.Partition.count_parts_zero, Multiset.count_eq_zero]
    intro hmem; obtain ⟨k, _, hk0⟩ := Multiset.mem_map.mp hmem; exact k.ne_zero hk0
  · let k₀ : ℕ+ := ⟨r, hr⟩
    change Multiset.count (k₀ : ℕ) _ = _
    rw [Multiset.count_map_eq_count' PNat.val _ PNat.coe_injective, Multiset.coe_count,
      list_count_flatMap_replicate f.support.toList (Finset.nodup_toList _) (fun k ↦ f k) k₀]
    by_cases hk₀ : k₀ ∈ f.support
    · rw [ite_eq_left (Finset.mem_toList.mpr hk₀)]
      exact TauCeti.SymmetricFunction.partitionToFinsupp_apply Δ k₀
    · rw [ite_eq_right (fun h ↦ hk₀ (Finset.mem_toList.mp h))]
      exact ((TauCeti.SymmetricFunction.partitionToFinsupp_apply Δ k₀).symm.trans
        (Finsupp.notMem_support_iff.mp hk₀)).symm

/-- Orthogonality of time-variable differential operators and time monomials of the same degree:
$\frac{\partial}{\partial p_\Delta} p_{\Delta'} = \delta_{\Delta, \Delta'}$ for all
$\Delta, \Delta' \vdash d$. -/
@[simp, grind =]
theorem timePDeriv_timeMonomial (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ}
    (Δ Δ' : d.Partition) :
    timePDeriv R Δ (timeMonomial R Δ') = if Δ = Δ' then 1 else 0 := by
  classical
  let f := TauCeti.SymmetricFunction.partitionToFinsupp Δ
  let s := TauCeti.SymmetricFunction.partitionToFinsupp Δ'
  let u := f.support.toList
  let l := u.flatMap fun k ↦ List.replicate (f k) k
  have hprod_eq := list_prod_flatMap_replicate u (fun k ↦ f k)
    (fun k ↦ (MvPolynomial.pderiv (R := R) k).toLinearMap)
  rw [timePDeriv_eq_of_map_val_eq R Δ l (flatMap_replicate_parts Δ), LinearMap.smul_apply,
    hprod_eq, timeMonomial_def, prod_pderiv_pow_monomial R u (Finset.nodup_toList _) f s 1]
  have hsum_f : ∑ k ∈ f.support, Finsupp.single k (f k) = f := by
    ext k; rw [Finset.sum_apply']
    by_cases hk : k ∈ f.support
    · rw [Finset.sum_eq_single k (fun j _ hj ↦ Finsupp.single_eq_of_ne (Ne.symm hj))
        (fun h ↦ absurd hk h), Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun h : k = j ↦ hk (h ▸ hj)),
        Finsupp.notMem_support_iff.mp hk]
  rw [Finset.toList_toFinset, hsum_f, one_mul]
  by_cases hΔ : Δ = Δ'
  · subst hΔ
    have hs_eq : s = f := rfl
    rw [hs_eq, tsub_self, ite_eq_left rfl]
    have hfac : (∏ k ∈ f.support, ((f k).descFactorial (f k) : R)) = (partMultFactorial Δ : R) := by
      have hbij : (∏ k ∈ f.support, (f k).factorial) = partMultFactorial Δ :=
        Finset.prod_bij (fun k _ ↦ (k : ℕ))
          (fun k hk ↦ Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))))
          (fun _ _ _ _ h ↦ PNat.coe_injective h)
          (fun r hr ↦ ⟨⟨r, Δ.parts_pos (Multiset.mem_toFinset.mp hr)⟩,
            Finsupp.mem_support_iff.mpr
              (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)).ne', rfl⟩)
          (fun k _ ↦ by rw [TauCeti.partMultiplicity_eq_count]; rfl)
      rw [← hbij, Nat.cast_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [Nat.descFactorial_self]
    have hsc : algebraMap ℚ R (partMultFactorial Δ : ℚ)⁻¹ * (partMultFactorial Δ : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (partMultFactorial_ne_zero Δ)), map_one]
    rw [hfac, MvPolynomial.smul_monomial, smul_eq_mul, hsc, MvPolynomial.one_def]
  · rw [ite_eq_right hΔ]
    have h_exists_lt : ∃ k ∈ f.support, s k < f k := by
      by_contra hle; push Not at hle
      have hle_all : ∀ k : ℕ+, f k ≤ s k := fun k ↦
        if hk : k ∈ f.support then hle k hk else by rw [Finsupp.notMem_support_iff.mp hk]; omega
      have hfs_ne : f ≠ s := fun h ↦ hΔ (partitionToFinsupp_injective h)
      obtain ⟨k₀, hk₀_ne⟩ : ∃ k₀, f k₀ ≠ s k₀ := by
        by_contra hall; push Not at hall; exact hfs_ne (Finsupp.ext hall)
      let U : Finset ℕ+ := f.support ∪ s.support ∪ {k₀}
      have hwf : Finsupp.weight PNat.val f = ∑ k ∈ U, f k * (k : ℕ) :=
        (Finsupp.weight_apply ..).trans <| Finsupp.sum_of_support_subset f
          (Finset.subset_union_left.trans Finset.subset_union_left) _ fun _ _ ↦ zero_mul _
      have hws : Finsupp.weight PNat.val s = ∑ k ∈ U, s k * (k : ℕ) :=
        (Finsupp.weight_apply ..).trans <| Finsupp.sum_of_support_subset s
          (Finset.subset_union_right.trans Finset.subset_union_left) _ fun _ _ ↦ zero_mul _
      have hstrict : ∑ k ∈ U, f k * (k : ℕ) < ∑ k ∈ U, s k * (k : ℕ) :=
        Finset.sum_lt_sum (fun k _ ↦ Nat.mul_le_mul_right _ (hle_all k))
          ⟨k₀, Finset.mem_union_right _ (Finset.mem_singleton_self k₀),
            Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle_all k₀) hk₀_ne) k₀.pos⟩
      have hdf : Finsupp.weight PNat.val f = d :=
        TauCeti.SymmetricFunction.weight_partitionToFinsupp Δ
      have hds : Finsupp.weight PNat.val s = d :=
        TauCeti.SymmetricFunction.weight_partitionToFinsupp Δ'
      omega
    obtain ⟨k₀, hk₀, hlt⟩ := h_exists_lt
    have hprod0 : (∏ k ∈ f.support, ((s k).descFactorial (f k) : R)) = 0 :=
      Finset.prod_eq_zero hk₀ (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt])
    rw [hprod0, MvPolynomial.monomial_zero, smul_zero]

end TimePDeriv

/-! ### Lifted formal power series operators and exponential PDE uniqueness -/

section SeriesOperators

/-- Coefficient-wise lift of an $R$-linear operator $L$ on `MvPolynomial ℕ+ R` to an $R$-linear
endomorphism of `MvPowerSeries σ (MvPolynomial ℕ+ R)`. -/
@[expose]
noncomputable def liftSeriesOp {R : Type*} [CommRing R] {σ : Type*}
    (L : Module.End R (MvPolynomial ℕ+ R)) :
    Module.End R (MvPowerSeries σ (MvPolynomial ℕ+ R)) where
  toFun F l := L (MvPowerSeries.coeff l F)
  map_add' F G := MvPowerSeries.ext fun l ↦ map_add L (MvPowerSeries.coeff l F)
    (MvPowerSeries.coeff l G)
  map_smul' r F := MvPowerSeries.ext fun l ↦ by
    have hc : MvPowerSeries.coeff l (r • F) = r • MvPowerSeries.coeff l F := rfl
    change L (MvPowerSeries.coeff l (r • F)) = r • L (MvPowerSeries.coeff l F)
    rw [hc, map_smul]

/-- Definitional expansion of `liftSeriesOp` on coefficients. -/
theorem liftSeriesOp_def {R : Type*} [CommRing R] {σ : Type*}
    (L : Module.End R (MvPolynomial ℕ+ R)) (F : MvPowerSeries σ (MvPolynomial ℕ+ R)) :
    liftSeriesOp L F = fun l ↦ L (MvPowerSeries.coeff l F) := rfl

@[simp, grind =]
theorem coeff_liftSeriesOp {R : Type*} [CommRing R] {σ : Type*}
    (L : Module.End R (MvPolynomial ℕ+ R)) (F : MvPowerSeries σ (MvPolynomial ℕ+ R))
    (l : σ →₀ ℕ) :
    MvPowerSeries.coeff l (liftSeriesOp L F) = L (MvPowerSeries.coeff l F) := rfl

@[simp, grind =]
theorem liftSeriesOp_C {R : Type*} [CommRing R] {σ : Type*}
    (L : Module.End R (MvPolynomial ℕ+ R)) (p : MvPolynomial ℕ+ R) :
    liftSeriesOp (σ := σ) L (MvPowerSeries.C p) = MvPowerSeries.C (L p) := by
  classical
  exact MvPowerSeries.ext fun l ↦ by simp [MvPowerSeries.coeff_C, apply_ite L]

@[simp, grind =]
theorem liftSeriesOp_one {R : Type*} [CommRing R] {σ : Type*} :
    liftSeriesOp (σ := σ) (1 : Module.End R (MvPolynomial ℕ+ R)) = 1 :=
  LinearMap.ext fun _ ↦ MvPowerSeries.ext fun _ ↦ rfl

/-- Lifting time-variable endomorphisms respects operator composition (`*` in `Module.End`). -/
theorem liftSeriesOp_mul {R : Type*} [CommRing R] {σ : Type*}
    (L₁ L₂ : Module.End R (MvPolynomial ℕ+ R)) :
    liftSeriesOp (σ := σ) (L₁ * L₂) = liftSeriesOp L₁ * liftSeriesOp L₂ :=
  LinearMap.ext fun _ ↦ MvPowerSeries.ext fun _ ↦ rfl

private theorem mul_nat_add_one_eq_nsmul {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ+ R)
    (k : ℕ) :
    p * (k + 1 : MvPolynomial ℕ+ R) = (k + 1) • p := by
  rw [nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]

/-- Partial differentiation in the formal power series variable $i$ commutes with any
coefficient-wise lifted time-variable operator `liftSeriesOp L`. -/
theorem pderiv_liftSeriesOp {R : Type*} [CommRing R] {σ : Type*} (i : σ)
    (L : Module.End R (MvPolynomial ℕ+ R)) (F : MvPowerSeries σ (MvPolynomial ℕ+ R)) :
    MvPowerSeries.pderiv i (liftSeriesOp L F) = liftSeriesOp L (MvPowerSeries.pderiv i F) :=
  MvPowerSeries.ext fun l ↦ by
    rw [MvPowerSeries.coeff_pderiv, coeff_liftSeriesOp, coeff_liftSeriesOp,
      MvPowerSeries.coeff_pderiv, mul_nat_add_one_eq_nsmul, mul_nat_add_one_eq_nsmul, map_nsmul]

private noncomputable def expSeriesSummand {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (i : Fin n) (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (m : ℕ) :
    MvPowerSeries (Fin n) (MvPolynomial ℕ+ R) :=
  algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (MvPowerSeries.X i ^ m * liftSeriesOp (L ^ m) F)

private theorem coeff_expSeriesSummand {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (i : Fin n) (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (l : Fin n →₀ ℕ) (m : ℕ) :
    MvPowerSeries.coeff l (expSeriesSummand i L F m) =
      if m ≤ l i then
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
          (L ^ m) (MvPowerSeries.coeff (l - Finsupp.single i m) F)
      else 0 := by
  change algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
      MvPowerSeries.coeff l (MvPowerSeries.X i ^ m * liftSeriesOp (L ^ m) F) = _
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h₁ h₂ h₂
  · rw [one_mul, coeff_liftSeriesOp]
  · exact absurd (Finsupp.single_le_iff.mp h₁) h₂
  · exact absurd (Finsupp.single_le_iff.mpr h₂) h₁
  · rw [smul_zero]

private theorem coeff_expSeriesSummand_eq_zero_of_gt {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (i : Fin n) (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (l : Fin n →₀ ℕ) (m : ℕ)
    (hm : m ∉ Finset.range (l i + 1)) :
    MvPowerSeries.coeff l (expSeriesSummand i L F m) = 0 := by
  rw [coeff_expSeriesSummand, ite_eq_right fun hle ↦ hm (Finset.mem_range.mpr (by omega))]

private theorem tsum_coeff_expSeriesSummand {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (i : Fin n) (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (l : Fin n →₀ ℕ) :
    (@tsum (MvPolynomial ℕ+ R) ℕ _ ⊥ (fun m : ℕ ↦
        MvPowerSeries.coeff l
          (algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
            (MvPowerSeries.X i ^ m * liftSeriesOp (L ^ m) F)))
        (SummationFilter.unconditional ℕ)) =
      ∑ m ∈ Finset.range (l i + 1),
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
          (L ^ m) (MvPowerSeries.coeff (l - Finsupp.single i m) F) := by
  let _ : TopologicalSpace (MvPolynomial ℕ+ R) := ⊥
  change (∑' m : ℕ, MvPowerSeries.coeff l (expSeriesSummand i L F m)) = _
  rw [tsum_eq_sum (s := Finset.range (l i + 1)) (coeff_expSeriesSummand_eq_zero_of_gt i L F l)]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [coeff_expSeriesSummand, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]

/-- The formal exponential operator
$\exp(u_i L) F = \sum_{m=0}^\infty \frac{u_i^m}{m!} L^m F$ on
`MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)`, defined coefficient-wise as a genuine `tsum` over
`m : ℕ` with the discrete topology on `MvPolynomial ℕ+ R`. -/
@[expose]
noncomputable def expSeriesOp {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (i : Fin n)
    (L : Module.End R (MvPolynomial ℕ+ R)) :
    Module.End R (MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) where
  toFun F :=
    let _ : TopologicalSpace (MvPolynomial ℕ+ R) := ⊥
    fun l ↦ ∑' m : ℕ, MvPowerSeries.coeff l
      (algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (MvPowerSeries.X i ^ m * liftSeriesOp (L ^ m) F))
  map_add' F G := MvPowerSeries.ext fun l ↦ by
    change (@tsum (MvPolynomial ℕ+ R) ℕ _ ⊥ _ _) =
      (@tsum (MvPolynomial ℕ+ R) ℕ _ ⊥ _ _) + (@tsum (MvPolynomial ℕ+ R) ℕ _ ⊥ _ _)
    rw [tsum_coeff_expSeriesSummand, tsum_coeff_expSeriesSummand, tsum_coeff_expSeriesSummand,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_add, map_add, smul_add]
  map_smul' r F := MvPowerSeries.ext fun l ↦ by
    rw [RingHom.id_apply]
    change (@tsum (MvPolynomial ℕ+ R) ℕ _ ⊥ _ _) = r • (@tsum (MvPolynomial ℕ+ R) ℕ _ ⊥ _ _)
    rw [tsum_coeff_expSeriesSummand, tsum_coeff_expSeriesSummand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc : MvPowerSeries.coeff (l - Finsupp.single i m) (r • F) =
        r • MvPowerSeries.coeff (l - Finsupp.single i m) F := rfl
    rw [hc, map_smul, smul_comm]

/-- Definitional `tsum` characterization of the coefficients of `expSeriesOp`. -/
theorem coeff_expSeriesOp_tsum {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (i : Fin n)
    (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (l : Fin n →₀ ℕ) :
    MvPowerSeries.coeff l (expSeriesOp i L F) =
      @tsum (MvPolynomial ℕ+ R) ℕ _ ⊥ (fun m : ℕ ↦
        MvPowerSeries.coeff l
          (algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
            (MvPowerSeries.X i ^ m * liftSeriesOp (L ^ m) F)))
        (SummationFilter.unconditional ℕ) := rfl

/-- Finite-sum formula for the $l$-th coefficient of `expSeriesOp i L F`. -/
theorem coeff_expSeriesOp {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (i : Fin n)
    (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (l : Fin n →₀ ℕ) :
    MvPowerSeries.coeff l (expSeriesOp i L F) =
      ∑ m ∈ Finset.range (l i + 1),
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
          (L ^ m) (MvPowerSeries.coeff (l - Finsupp.single i m) F) :=
  tsum_coeff_expSeriesSummand i L F l

@[simp, grind =]
theorem constantCoeff_expSeriesOp {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (i : Fin n)
    (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) :
    MvPowerSeries.constantCoeff (expSeriesOp i L F) = MvPowerSeries.constantCoeff F := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expSeriesOp]; simp

/-- Differentiating `expSeriesOp i L F` with respect to its own formal variable $u_i$ yields
$L(\exp(u_i L) F) + \exp(u_i L)(\partial_{u_i} F)$. -/
theorem pderiv_expSeriesOp_self {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (i : Fin n)
    (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) :
    MvPowerSeries.pderiv i (expSeriesOp i L F) =
      liftSeriesOp L (expSeriesOp i L F) + expSeriesOp i L (MvPowerSeries.pderiv i F) := by
  refine MvPowerSeries.ext fun l ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, mul_nat_add_one_eq_nsmul, coeff_expSeriesOp, map_add,
    coeff_liftSeriesOp, coeff_expSeriesOp, coeff_expSeriesOp]
  have hli : (l + Finsupp.single i (1 : ℕ)) i = l i + 1 := by simp
  rw [hli, Finset.smul_sum]
  have hsplit : ∀ m ∈ Finset.range (l i + 1 + 1),
      (l i + 1) • (algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
        (L ^ m) (MvPowerSeries.coeff (l + Finsupp.single i 1 - Finsupp.single i m) F)) =
      m • (algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
        (L ^ m) (MvPowerSeries.coeff (l + Finsupp.single i 1 - Finsupp.single i m) F)) +
      (l i + 1 - m) • (algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
        (L ^ m) (MvPowerSeries.coeff (l + Finsupp.single i 1 - Finsupp.single i m) F)) :=
    fun m hm ↦ by
      rw [← add_nsmul, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ', zero_nsmul, add_zero, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsub : l + Finsupp.single i 1 - Finsupp.single i (m + 1) = l - Finsupp.single i m := by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [Finsupp.single_eq_of_ne hji]
    have hfac : ((m + 1 : ℕ) : ℚ) * ((m + 1).factorial : ℚ)⁻¹ = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm ((m.factorial : ℚ)⁻¹),
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
    have hsc : ∀ p : MvPolynomial ℕ+ R,
        (m + 1) • (algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ • p) =
          algebraMap ℚ R (m.factorial : ℚ)⁻¹ • p := fun p ↦ by
      rw [← Nat.cast_smul_eq_nsmul R (m + 1), ← map_natCast (algebraMap ℚ R),
        smul_smul, ← map_mul, hfac]
    rw [hsub, pow_succ', end_mul_apply, hsc, map_smul]
  · rw [Finset.sum_range_succ, tsub_self, zero_nsmul, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ l i := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hsub : l + Finsupp.single i 1 - Finsupp.single i m =
        (l - Finsupp.single i m) + Finsupp.single i 1 := by
      ext j; by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Finsupp.single_eq_of_ne hji]
    have hrem : l i + 1 - m = (l - Finsupp.single i m) i + 1 := by simp; omega
    rw [hsub, hrem, smul_comm, ← map_nsmul, MvPowerSeries.coeff_pderiv, mul_nat_add_one_eq_nsmul]

/-- Differentiating `expSeriesOp i L F` with respect to any variable $u_j$ with $j \ne i$
commutes directly with `expSeriesOp i L`. -/
theorem pderiv_expSeriesOp_of_ne {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {i j : Fin n}
    (hji : j ≠ i) (L : Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) :
    MvPowerSeries.pderiv j (expSeriesOp i L F) = expSeriesOp i L (MvPowerSeries.pderiv j F) := by
  refine MvPowerSeries.ext fun l ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, mul_nat_add_one_eq_nsmul, coeff_expSeriesOp, coeff_expSeriesOp]
  have hli : (l + Finsupp.single j (1 : ℕ)) i = l i := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji.symm, add_zero]
  rw [hli, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsub : l + Finsupp.single j 1 - Finsupp.single i m =
      (l - Finsupp.single i m) + Finsupp.single j 1 := by
    ext k; by_cases hki : k = i
    · subst hki
      rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne hji.symm, add_zero, add_zero]
    · simp [Finsupp.single_eq_of_ne hki]
  have hlj : (l - Finsupp.single i m) j = l j := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero]
  rw [hsub, smul_comm, ← map_nsmul, MvPowerSeries.coeff_pderiv, mul_nat_add_one_eq_nsmul, hlj]

private noncomputable def evalZeroAt {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) :
    MvPowerSeries (Fin n) (MvPolynomial ℕ+ R) :=
  fun l ↦ if l i = 0 then MvPowerSeries.coeff l F else 0

private theorem coeff_evalZeroAt {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (l : Fin n →₀ ℕ) :
    MvPowerSeries.coeff l (evalZeroAt i F) = if l i = 0 then MvPowerSeries.coeff l F else 0 := rfl

private theorem coeff_add_single_of_pderiv_eq {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {i : Fin n} {L : Module.End R (MvPolynomial ℕ+ R)}
    {F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)}
    (hF : MvPowerSeries.pderiv i F = liftSeriesOp L F)
    {l : Fin n →₀ ℕ} (hli : l i = 0) (m : ℕ) :
    MvPowerSeries.coeff (l + Finsupp.single i m) F =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (L ^ m) (MvPowerSeries.coeff l F) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := congrArg (MvPowerSeries.coeff (l + Finsupp.single i m)) hF
    rw [MvPowerSeries.coeff_pderiv, mul_nat_add_one_eq_nsmul, coeff_liftSeriesOp] at hstep
    have hlm : (l + Finsupp.single i m) i = m := by simp [hli]
    rw [hlm, add_assoc, ← Finsupp.single_add, ih] at hstep
    have hinv : algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ •
        ((m + 1) • MvPowerSeries.coeff (l + Finsupp.single i (m + 1)) F) =
        algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ •
          L (algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (L ^ m) (MvPowerSeries.coeff l F)) :=
      congrArg (fun p ↦ algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ • p) hstep
    have hlhs : algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ •
        ((m + 1) • MvPowerSeries.coeff (l + Finsupp.single i (m + 1)) F) =
        MvPowerSeries.coeff (l + Finsupp.single i (m + 1)) F := by
      rw [← Nat.cast_smul_eq_nsmul R (m + 1), ← map_natCast (algebraMap ℚ R),
        smul_smul, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
        map_one, one_smul]
    have hfac : (((m + 1 : ℕ) : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) = ((m + 1).factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]
    rw [hlhs, map_smul, smul_smul, ← map_mul, hfac, ← end_mul_apply L (L ^ m), ← pow_succ'] at hinv
    exact hinv

private theorem eq_expSeriesOp_evalZeroAt {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {i : Fin n} {L : Module.End R (MvPolynomial ℕ+ R)}
    {F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)}
    (hF : MvPowerSeries.pderiv i F = liftSeriesOp L F) :
    F = expSeriesOp i L (evalZeroAt i F) := by
  refine MvPowerSeries.ext fun l ↦ ?_
  rw [coeff_expSeriesOp, Finset.sum_eq_single (l i)]
  · have hli0 : (l - Finsupp.single i (l i)) i = 0 := by simp
    have hl_decomp : (l - Finsupp.single i (l i)) + Finsupp.single i (l i) = l :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
    rw [coeff_evalZeroAt, ite_eq_left hli0,
      ← coeff_add_single_of_pderiv_eq hF hli0 (l i), hl_decomp]
  · intro m hm hne
    have hm_le : m ≤ l i := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hne0 : (l - Finsupp.single i m) i ≠ 0 := by simp; omega
    rw [coeff_evalZeroAt, ite_eq_right hne0, map_zero, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self (l i))) h

private theorem pderiv_evalZeroAt_of_ne {R : Type*} [CommRing R] {n : ℕ}
    {i j : Fin n} (hji : j ≠ i) {L : Module.End R (MvPolynomial ℕ+ R)}
    {F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)}
    (hF : MvPowerSeries.pderiv j F = liftSeriesOp L F) :
    MvPowerSeries.pderiv j (evalZeroAt i F) = liftSeriesOp L (evalZeroAt i F) := by
  refine MvPowerSeries.ext fun l ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, coeff_liftSeriesOp, coeff_evalZeroAt, coeff_evalZeroAt]
  have hli : (l + Finsupp.single j (1 : ℕ)) i = l i := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji.symm, add_zero]
  rw [hli]
  split_ifs with h0
  · rw [← MvPowerSeries.coeff_pderiv, hF, coeff_liftSeriesOp]
  · rw [zero_mul, map_zero]

private theorem foldr_evalZeroAt_comm {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (u : List (Fin n)) (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) :
    u.foldr evalZeroAt (evalZeroAt i F) = evalZeroAt i (u.foldr evalZeroAt F) := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    simp only [List.foldr_cons, ih]
    exact MvPowerSeries.ext fun l ↦ by
      simp only [coeff_evalZeroAt]
      by_cases hk : l k = 0 <;> by_cases hi : l i = 0 <;> simp [hk, hi]

private theorem eq_prod_expSeriesOp_foldr_evalZeroAt {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (T : Fin n → Module.End R (MvPolynomial ℕ+ R)) (u : List (Fin n)) (hu : u.Nodup)
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R))
    (hF : ∀ i ∈ u, MvPowerSeries.pderiv i F = liftSeriesOp (T i) F) :
    F = ((u.map fun i ↦ expSeriesOp i (T i)).prod) (u.foldr evalZeroAt F) := by
  induction u generalizing F with
  | nil => simp
  | cons i u ih =>
    obtain ⟨hi, hu'⟩ := List.nodup_cons.mp hu
    have hFi : MvPowerSeries.pderiv i F = liftSeriesOp (T i) F := hF i List.mem_cons_self
    have h_rest : ∀ j ∈ u,
        MvPowerSeries.pderiv j (evalZeroAt i F) = liftSeriesOp (T j) (evalZeroAt i F) :=
      fun j hj ↦ pderiv_evalZeroAt_of_ne (fun h : j = i ↦ hi (h ▸ hj))
        (hF j (List.mem_cons_of_mem i hj))
    rw [List.map_cons, List.prod_cons, end_mul_apply, List.foldr_cons,
      ← foldr_evalZeroAt_comm i u F, ← ih hu' (evalZeroAt i F) h_rest]
    exact eq_expSeriesOp_evalZeroAt hFi

private theorem coeff_foldr_evalZeroAt {R : Type*} [CommRing R] {n : ℕ}
    (u : List (Fin n)) (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R)) (l : Fin n →₀ ℕ) :
    MvPowerSeries.coeff l (u.foldr evalZeroAt F) =
      if ∀ i ∈ u, l i = 0 then MvPowerSeries.coeff l F else 0 := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.foldr_cons, coeff_evalZeroAt, ih]
    by_cases hi : l i = 0 <;> simp [hi]

/-- **PDE uniqueness for exponential time-variable operators**: if a multivariate formal power
series $F \in R[p_1, p_2, \dots][[u_0, \dots, u_{n-1}]]$ satisfies
$\frac{\partial F}{\partial u_i} = T_i F$ for all $i \in \mathrm{Fin}\, n$, then
$F = \bigl(\prod_{i=0}^{n-1} \exp(u_i T_i)\bigr)(F(0))$. -/
theorem eq_prod_expSeriesOp_of_pderiv_eq {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (T : Fin n → Module.End R (MvPolynomial ℕ+ R))
    (F : MvPowerSeries (Fin n) (MvPolynomial ℕ+ R))
    (hF : ∀ i : Fin n, MvPowerSeries.pderiv i F = liftSeriesOp (T i) F) :
    F = (((List.finRange n).map fun i ↦ expSeriesOp i (T i)).prod)
      (MvPowerSeries.C (MvPowerSeries.constantCoeff F)) := by
  have hinit : (List.finRange n).foldr evalZeroAt F =
      MvPowerSeries.C (MvPowerSeries.constantCoeff F) :=
    MvPowerSeries.ext fun l ↦ by
      rw [coeff_foldr_evalZeroAt, MvPowerSeries.coeff_C]
      by_cases hl : l = 0
      · subst hl; simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      · have hnot : ¬(∀ i ∈ List.finRange n, l i = 0) := fun hall ↦
          hl (Finsupp.ext fun i ↦ hall i (List.mem_finRange i))
        rw [ite_eq_right hnot, ite_eq_right hl]
  rw [← hinit]
  exact eq_prod_expSeriesOp_foldr_evalZeroAt T (List.finRange n) (List.nodup_finRange n) F
    (fun i _ ↦ hF i)

end SeriesOperators

end Papers.arxiv_1511_00823
