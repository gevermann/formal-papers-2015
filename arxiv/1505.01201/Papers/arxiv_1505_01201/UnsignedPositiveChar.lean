module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.Algebra.Lie.AdjointAction.Frobenius
public import Papers.arxiv_1505_01201.UnsignedLie

/-!
# Kernel of the Unsigned Random-to-Top Operator in Prime Characteristic

Given a prime `p`, a commutative `ZMod p`-algebra `k`, and a `k`-module `L`, this module formalizes
Section 8 of Darij Grinberg, *The signed random-to-top operator on tensor space*
(`arXiv:1505.01201v2`), determining $\mathrm{Ker}(\mathbf{t}')$ in characteristic `p` under standard
Lean axioms:

1. **Prime-power submodule (Proposition 8.2, Definition 8.3)**: $(\iota x)^p \in
   \mathrm{Ker}(\mathbf{t}')$, $P_p$ (`unsignedPrimePowerSubmodule p k L`), and
   $\mathfrak{h}'_p = \overline{\mathfrak{g}}' + P_p$ (`unsignedPrimeTotalLieSubmodule p k L`).
2. **Frobenius adjoint identity and Lie invariance (Propositions 8.5–8.6)**:
   $\mathrm{ad}_{a^p} = (\mathrm{ad}_a)^p$ (Eq. (22)), commutator inclusions into
   $\overline{\mathfrak{g}}'$, and `LieSubalgebra` bundles for $\mathfrak{h}'_p$ and
   $\mathfrak{h}'_p + L$.
3. **Truncated power-sum subalgebra and Theorem 8.10 (Proposition 8.7, Lemmas 8.8–8.9)**:
   $(\mathfrak{h}'_p)^\star \subseteq \mathrm{Ker}(\mathbf{t}')$, subalgebra structure on
   $\sum_{j=0}^{p-1} S^\star u^j$, unit cancellation of $1, \dots, p - 1$ in `k`, and
   $(\mathfrak{h}'_p)^\star = \mathrm{Ker}(\mathbf{t}')$ for free `L`.
4. **Intended-domain (`ZMod p`) and mixed-characteristic (`ZMod 6`) witnesses**.

## Main declarations

- `Papers.arxiv_1505_01201.ι_pow_prime_mem_ker_unsignedRandomToTop`,
  `Papers.arxiv_1505_01201.unsignedPrimePowerSubmodule`,
  `Papers.arxiv_1505_01201.unsignedPrimePowerSubmodule_two_eq`,
  `Papers.arxiv_1505_01201.unsignedPrimeTotalLieSubmodule`: Proposition 8.2 and Definitions 8.3–8.4.
- `Papers.arxiv_1505_01201.ad_pow_prime`,
  `Papers.arxiv_1505_01201.submoduleComm_range_ι_unsignedPrimePowerSubmodule_le`,
  `Papers.arxiv_1505_01201.submoduleComm_range_ι_unsignedPrimeTotalLieSubmodule_le`,
  `Papers.arxiv_1505_01201.submoduleComm_unsignedPrimeTotalLieSubmodule_self_le`,
  `Papers.arxiv_1505_01201.unsignedPrimeTotalLieSubalgebra`,
  `Papers.arxiv_1505_01201.unsignedPrimeGeneratedLieSubalgebra`: Propositions 8.5 and 8.6.
- `Papers.arxiv_1505_01201.adjoin_unsignedPrimeTotalLieSubmodule_le_ker`,
  `Papers.arxiv_1505_01201.unsignedTruncatedPowerSumSubmodule`,
  `Papers.arxiv_1505_01201.unsignedTruncatedPowerSumSubmodule_eq_unsignedPowerSumSubmodule`,
  `Papers.arxiv_1505_01201.unsignedPrimeStepSubalgebra`,
  `Papers.arxiv_1505_01201.unsignedInteriorDeriv_adjoin_sup_unsignedPrimeTotal_eq_zero`,
  `Papers.arxiv_1505_01201.eq_zero_of_unsignedInteriorDeriv_sum_range_prime_eq_zero`,
  `Papers.arxiv_1505_01201.adjoin_unsignedPrimeTotalLieSubmodule_toSubmodule_eq_ker`,
  `Papers.arxiv_1505_01201.adjoin_unsignedPrimeTotalLieSubmodule_eq_unsignedKernelSubalgebra`:
  Proposition 8.7, Lemmas 8.8–8.9, and Theorem 8.10.
- `Papers.arxiv_1505_01201.zmod_prime_generators_mem_adjoin_and_ne_zero`,
  `Papers.arxiv_1505_01201.zmod6_two_smul_cube_mem_ker_not_mem_adjoin_unsignedDerived`.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`):
  - Proposition 8.2 (lines 2344–2356), Definitions 8.3–8.4 (lines 2358–2370):
    `ι_pow_prime_mem_ker_unsignedRandomToTop`, `unsignedPrimePowerSubmodule`,
    `unsignedPrimePowerSubmodule_le_pow_range_ι`, `unsignedPrimePowerSubmodule_two_eq`,
    `unsignedPrimeTotalLieSubmodule`.
  - Proposition 8.5, Eq. (22), and Proposition 8.6 (lines 2377–2762): `ad_pow_prime`,
    `submoduleComm_range_ι_unsignedPrimePowerSubmodule_le`,
    `submoduleComm_range_ι_unsignedPrimeTotalLieSubmodule_le`,
    `submoduleComm_unsignedPrimeTotalLieSubmodule_self_le`, `unsignedPrimeTotalLieSubalgebra`,
    `submoduleComm_unsignedPrimeTotal_sup_range_ι_le`, `unsignedPrimeGeneratedLieSubalgebra`.
  - Proposition 8.7, Lemmas 8.8–8.9, and Theorem 8.10 (lines 2768–2940):
    `unsignedPrimePowerSubmodule_le_ker_unsignedRandomToTop`,
    `unsignedPrimeTotalLieSubmodule_le_ker_unsignedRandomToTop`,
    `adjoin_unsignedPrimeTotalLieSubmodule_le_ker`, `unsignedTruncatedPowerSumSubmodule`,
    `unsignedTruncatedPowerSumSubmodule_eq_unsignedPowerSumSubmodule`,
    `unsignedPrimeStepSubalgebra`, `unsignedInteriorDeriv_adjoin_sup_unsignedPrimeTotal_eq_zero`,
    `map_adjoin_sup_unsignedPrimeTotal_unsignedInteriorDeriv_eq_bot`,
    `eq_zero_of_unsignedInteriorDeriv_sum_range_prime_eq_zero`,
    `adjoin_unsignedPrimeTotalLieSubmodule_toSubmodule_eq_ker`,
    `adjoin_unsignedPrimeTotalLieSubmodule_eq_unsignedKernelSubalgebra`.
-/

@[expose] public section

namespace Papers.arxiv_1505_01201

/-! ### 1. Prime-power submodule $P_p$ and $\mathfrak{h}'_p$ -/

/-- The `k`-submodule $P_p \subseteq \mathrm{T}(L)$ spanned by all `p`-th powers
`(TensorAlgebra.ι k x) ^ p` for `x : L`. -/
def unsignedPrimePowerSubmodule (p : ℕ) (k L : Type*) [CommRing k] [AddCommGroup L]
    [Module k L] : Submodule k (TensorAlgebra k L) :=
  Submodule.span k (Set.range fun x : L ↦ (TensorAlgebra.ι k x) ^ p)

/-- The combined `k`-submodule $\mathfrak{h}'_p = \overline{\mathfrak{g}}' + P_p$ of
`TensorAlgebra k L`. -/
def unsignedPrimeTotalLieSubmodule (p : ℕ) (k L : Type*) [CommRing k] [AddCommGroup L]
    [Module k L] : Submodule k (TensorAlgebra k L) :=
  unsignedDerivedLieSubmodule k L ⊔ unsignedPrimePowerSubmodule p k L

section PrimePowerBasic

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

private theorem natCast_zmod_algebra_eq_zero (p : ℕ) [Algebra (ZMod p) k] : (p : k) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) k) p, ZMod.natCast_self, map_zero]

/-- Over any commutative `ZMod p`-algebra `k`, every `p`-th power
`(TensorAlgebra.ι k x) ^ p` (`x : L`) lies in `LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem ι_pow_prime_mem_ker_unsignedRandomToTop (p : ℕ) [Algebra (ZMod p) k] (x : L) :
    (TensorAlgebra.ι k x) ^ p ∈ LinearMap.ker (unsignedRandomToTop k L) := by
  rw [LinearMap.mem_ker, unsignedRandomToTop_ι_pow, ← Nat.cast_smul_eq_nsmul k,
    natCast_zmod_algebra_eq_zero p, zero_smul]

/-- Every `(TensorAlgebra.ι k x) ^ p` belongs to `unsignedPrimePowerSubmodule p k L`. -/
theorem ι_pow_mem_unsignedPrimePowerSubmodule (p : ℕ) (x : L) :
    (TensorAlgebra.ι k x) ^ p ∈ unsignedPrimePowerSubmodule p k L :=
  Submodule.subset_span ⟨x, rfl⟩

/-- `unsignedPrimePowerSubmodule p k L` is contained in `LinearMap.range (TensorAlgebra.ι k) ^ p`.
-/
theorem unsignedPrimePowerSubmodule_le_pow_range_ι (p : ℕ) :
    unsignedPrimePowerSubmodule p k L ≤
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ p :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ ι_pow_mem_pow_range_ι p x)

/-- At `p = 2`, `unsignedPrimePowerSubmodule 2 k L` coincides with the `k`-linear span of all
squares `TensorAlgebra.ι k x * TensorAlgebra.ι k x` (`x : L`). -/
theorem unsignedPrimePowerSubmodule_two_eq :
    unsignedPrimePowerSubmodule 2 k L =
      Submodule.span k (Set.range fun x : L ↦ TensorAlgebra.ι k x * TensorAlgebra.ι k x) := by
  simp only [unsignedPrimePowerSubmodule, sq]

/-- `unsignedDerivedLieSubmodule k L` is contained in `unsignedPrimeTotalLieSubmodule p k L`. -/
theorem unsignedDerivedLieSubmodule_le_unsignedPrimeTotal (p : ℕ) :
    unsignedDerivedLieSubmodule k L ≤ unsignedPrimeTotalLieSubmodule p k L :=
  le_sup_left

/-- `unsignedPrimePowerSubmodule p k L` is contained in `unsignedPrimeTotalLieSubmodule p k L`. -/
theorem unsignedPrimePowerSubmodule_le_unsignedPrimeTotal (p : ℕ) :
    unsignedPrimePowerSubmodule p k L ≤ unsignedPrimeTotalLieSubmodule p k L :=
  le_sup_right

end PrimePowerBasic

/-! ### 2. Frobenius adjoint identity and Lie-subalgebra invariance -/

section PrimeLieInvariance

attribute [local instance] LieRing.ofAssociativeRing

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

private theorem submoduleComm_sup_right_le {P Q₁ Q₂ R : Submodule k (TensorAlgebra k L)}
    (h₁ : submoduleComm P Q₁ ≤ R) (h₂ : submoduleComm P Q₂ ≤ R) :
    submoduleComm P (Q₁ ⊔ Q₂) ≤ R := by
  refine Submodule.map₂_le.mpr fun p hp q hq ↦ ?_
  rcases Submodule.mem_sup.mp hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
  rw [commutatorLinearMap_apply, lie_add]
  exact add_mem (h₁ (mem_submoduleComm_of_mem hp hq₁)) (h₂ (mem_submoduleComm_of_mem hp hq₂))

private theorem ad_pow_prime_of_algebra {A : Type*} [Ring A] [Algebra k A] (p : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) k] (a : A) :
    (LieAlgebra.ad k A (a ^ p) : Module.End k A) = (LieAlgebra.ad k A a) ^ p := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · have hp : p.Prime := Fact.out
    have : NoZeroDivisors (ZMod p) := ⟨fun {x y} hxy ↦ by
      obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hxy
      exact (hp.dvd_mul.mp hxy).imp (ZMod.natCast_eq_zero_iff m p).mpr
        (ZMod.natCast_eq_zero_iff n p).mpr⟩
    let φ : ZMod p →+* A := (algebraMap k A).comp (algebraMap (ZMod p) k)
    have hchar : CharP A p := CharP.of_ringHom_of_ne_zero φ p hp.ne_zero
    have hexp : ExpChar A p := (expChar_prime_iff A hp).mpr hchar
    simpa [pow_one] using TauCeti.LieAlgebra.ad_pow_expChar_pow (R := k) (A := A) p a 1

/-- Frobenius identity for the associative adjoint representation on `TensorAlgebra k L` over a
commutative `ZMod p`-algebra `k`: $\mathrm{ad}_{a^p} = (\mathrm{ad}_a)^p$. -/
theorem ad_pow_prime (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (a : TensorAlgebra k L) :
    (LieAlgebra.ad k (TensorAlgebra k L) (a ^ p) : Module.End k (TensorAlgebra k L)) =
      (LieAlgebra.ad k (TensorAlgebra k L) a) ^ p :=
  ad_pow_prime_of_algebra p a

private theorem ad_ι_pow_mem_unsignedDerived (x : L) :
    ∀ (n : ℕ) {U : TensorAlgebra k L},
      U ∈ unsignedDerivedLieSubmodule k L →
      ((LieAlgebra.ad k (TensorAlgebra k L) (TensorAlgebra.ι k x)) ^ n) U ∈
        unsignedDerivedLieSubmodule k L
  | 0, _, hU => by simpa using hU
  | m + 1, _, hU => by
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    exact submoduleComm_range_ι_unsignedDerivedLieSubmodule_le
      (mem_submoduleComm_of_mem (LinearMap.mem_range_self _ x)
        (ad_ι_pow_mem_unsignedDerived x m hU))

private theorem comm_ι_pow_prime_mem_of_comm_mem (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    (x : L) {U : TensorAlgebra k L}
    (hU : ⁅TensorAlgebra.ι k x, U⁆ ∈ unsignedDerivedLieSubmodule k L) :
    ⁅(TensorAlgebra.ι k x) ^ p, U⁆ ∈ unsignedDerivedLieSubmodule k L := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have had :
      ⁅(TensorAlgebra.ι k x) ^ p, U⁆ =
        ((LieAlgebra.ad k (TensorAlgebra k L) (TensorAlgebra.ι k x)) ^ (p - 1))
          ⁅TensorAlgebra.ι k x, U⁆ := by
    change LieAlgebra.ad k (TensorAlgebra k L) ((TensorAlgebra.ι k x) ^ p) U = _
    rw [ad_pow_prime p (TensorAlgebra.ι k x)]
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply]
  rw [had]
  exact ad_ι_pow_mem_unsignedDerived x (p - 1) hU

private theorem submoduleComm_unsignedPrimePower_right_le (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] {S : Submodule k (TensorAlgebra k L)}
    (hS : ∀ (x : L), ∀ u ∈ S, ⁅TensorAlgebra.ι k x, u⁆ ∈ unsignedDerivedLieSubmodule k L) :
    submoduleComm S (unsignedPrimePowerSubmodule p k L) ≤ unsignedDerivedLieSubmodule k L := by
  refine Submodule.map₂_le.mpr fun u hu w hw ↦ ?_
  change w ∈ (unsignedDerivedLieSubmodule k L).comap (commutatorLinearMap u)
  refine Submodule.span_le.mpr ?_ hw
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, Submodule.mem_comap, commutatorLinearMap_apply, ← lie_skew]
  exact neg_mem (comm_ι_pow_prime_mem_of_comm_mem p x (hS x u hu))

/-- Commutator inclusion $[L, P_p] \subseteq \overline{\mathfrak{g}}'$ over any commutative
`ZMod p`-algebra `k`. -/
theorem submoduleComm_range_ι_unsignedPrimePowerSubmodule_le (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] :
    submoduleComm (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L))
      (unsignedPrimePowerSubmodule p k L) ≤ unsignedDerivedLieSubmodule k L :=
  submoduleComm_unsignedPrimePower_right_le p fun x _ hu ↦
    unsignedLieComponent_le_unsignedDerivedLieSubmodule (le_refl 2)
      (mem_submoduleComm_of_mem (LinearMap.mem_range_self _ x) hu)

/-- Commutator inclusion $[L, \mathfrak{h}'_p] \subseteq \overline{\mathfrak{g}}'$ over any
commutative `ZMod p`-algebra `k`. -/
theorem submoduleComm_range_ι_unsignedPrimeTotalLieSubmodule_le (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] :
    submoduleComm (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L))
      (unsignedPrimeTotalLieSubmodule p k L) ≤ unsignedDerivedLieSubmodule k L :=
  submoduleComm_sup_right_le submoduleComm_range_ι_unsignedDerivedLieSubmodule_le
    (submoduleComm_range_ι_unsignedPrimePowerSubmodule_le p)

/-- Commutator closure $[\mathfrak{h}'_p, \mathfrak{h}'_p] \subseteq \overline{\mathfrak{g}}'$ (and
hence $\subseteq \mathfrak{h}'_p$) over any commutative `ZMod p`-algebra `k`. -/
theorem submoduleComm_unsignedPrimeTotalLieSubmodule_self_le (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] :
    submoduleComm (unsignedPrimeTotalLieSubmodule p k L)
      (unsignedPrimeTotalLieSubmodule p k L) ≤ unsignedDerivedLieSubmodule k L := by
  refine submoduleComm_sup_right_le ?_
    (submoduleComm_unsignedPrimePower_right_le p fun x _ hu ↦
      submoduleComm_range_ι_unsignedPrimeTotalLieSubmodule_le p
        (mem_submoduleComm_of_mem (LinearMap.mem_range_self _ x) hu))
  rw [submoduleComm_comm]
  refine submoduleComm_sup_right_le submoduleComm_unsignedDerivedLieSubmodule_self_le
    (submoduleComm_unsignedPrimePower_right_le p fun x _ hu ↦
      submoduleComm_range_ι_unsignedDerivedLieSubmodule_le
        (mem_submoduleComm_of_mem (LinearMap.mem_range_self _ x) hu))

/-- Commutators of elements in $\mathfrak{h}'_p + L$ land inside $\overline{\mathfrak{g}}'$. -/
theorem submoduleComm_unsignedPrimeTotal_sup_range_ι_le (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] :
    submoduleComm (unsignedPrimeTotalLieSubmodule p k L ⊔ LinearMap.range (TensorAlgebra.ι k))
      (unsignedPrimeTotalLieSubmodule p k L ⊔ LinearMap.range (TensorAlgebra.ι k)) ≤
      unsignedDerivedLieSubmodule k L := by
  refine submoduleComm_sup_right_le ?_ ?_
  · rw [submoduleComm_comm]
    refine submoduleComm_sup_right_le (submoduleComm_unsignedPrimeTotalLieSubmodule_self_le p) ?_
    rw [submoduleComm_comm]
    exact submoduleComm_range_ι_unsignedPrimeTotalLieSubmodule_le p
  · rw [submoduleComm_comm]
    exact submoduleComm_sup_right_le (submoduleComm_range_ι_unsignedPrimeTotalLieSubmodule_le p)
      (unsignedLieComponent_le_unsignedDerivedLieSubmodule (le_refl 2))

end PrimeLieInvariance

section PrimeLieSubalgebras

attribute [local instance] LieRing.ofAssociativeRing

/-- $\mathfrak{h}'_p$ bundled as a `LieSubalgebra` of `TensorAlgebra k L` over a commutative
`ZMod p`-algebra `k`. -/
def unsignedPrimeTotalLieSubalgebra (p : ℕ) [Fact p.Prime] (k L : Type*) [CommRing k]
    [Algebra (ZMod p) k] [AddCommGroup L] [Module k L] :
    LieSubalgebra k (TensorAlgebra k L) where
  toSubmodule := unsignedPrimeTotalLieSubmodule p k L
  lie_mem' hx hy := unsignedDerivedLieSubmodule_le_unsignedPrimeTotal p <|
    submoduleComm_unsignedPrimeTotalLieSubmodule_self_le p (mem_submoduleComm_of_mem hx hy)

/-- $\mathfrak{h}'_p + L$ bundled as a `LieSubalgebra` of `TensorAlgebra k L` over a commutative
`ZMod p`-algebra `k`. -/
def unsignedPrimeGeneratedLieSubalgebra (p : ℕ) [Fact p.Prime] (k L : Type*) [CommRing k]
    [Algebra (ZMod p) k] [AddCommGroup L] [Module k L] :
    LieSubalgebra k (TensorAlgebra k L) where
  toSubmodule := unsignedPrimeTotalLieSubmodule p k L ⊔ LinearMap.range (TensorAlgebra.ι k)
  lie_mem' hx hy := Submodule.mem_sup_left <|
    unsignedDerivedLieSubmodule_le_unsignedPrimeTotal p <|
      submoduleComm_unsignedPrimeTotal_sup_range_ι_le p (mem_submoduleComm_of_mem hx hy)

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

@[simp]
theorem unsignedPrimeTotalLieSubalgebra_toSubmodule (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] :
    (unsignedPrimeTotalLieSubalgebra p k L).toSubmodule = unsignedPrimeTotalLieSubmodule p k L :=
  rfl

@[simp]
theorem unsignedPrimeGeneratedLieSubalgebra_toSubmodule (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] :
    (unsignedPrimeGeneratedLieSubalgebra p k L).toSubmodule =
      unsignedPrimeTotalLieSubmodule p k L ⊔ LinearMap.range (TensorAlgebra.ι k) :=
  rfl

end PrimeLieSubalgebras

/-! ### 3. Truncated power-sum subalgebra, derivation cancellation, and Theorem 8.10 -/

section PrimeKernelTheorem

attribute [local instance] LieRing.ofAssociativeRing

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

/-- Over any commutative `ZMod p`-algebra `k`, `unsignedPrimePowerSubmodule p k L` is contained in
`LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem unsignedPrimePowerSubmodule_le_ker_unsignedRandomToTop (p : ℕ) [Algebra (ZMod p) k] :
    unsignedPrimePowerSubmodule p k L ≤ LinearMap.ker (unsignedRandomToTop k L) :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr (ι_pow_prime_mem_ker_unsignedRandomToTop p))

/-- Over any commutative `ZMod p`-algebra `k`, `unsignedPrimeTotalLieSubmodule p k L` is contained
in `LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem unsignedPrimeTotalLieSubmodule_le_ker_unsignedRandomToTop (p : ℕ) [Algebra (ZMod p) k] :
    unsignedPrimeTotalLieSubmodule p k L ≤ LinearMap.ker (unsignedRandomToTop k L) :=
  sup_le unsignedDerivedLieSubmodule_le_ker_unsignedRandomToTop
    (unsignedPrimePowerSubmodule_le_ker_unsignedRandomToTop p)

/-- Over any commutative `ZMod p`-algebra `k`, the subalgebra $(\mathfrak{h}'_p)^\star$ generated by
`unsignedPrimeTotalLieSubmodule p k L` is contained in `LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem adjoin_unsignedPrimeTotalLieSubmodule_le_ker (p : ℕ) [Algebra (ZMod p) k] :
    (Algebra.adjoin k
      (unsignedPrimeTotalLieSubmodule p k L : Set (TensorAlgebra k L))).toSubmodule ≤
      LinearMap.ker (unsignedRandomToTop k L) := by
  change Algebra.adjoin k (unsignedPrimeTotalLieSubmodule p k L : Set (TensorAlgebra k L)) ≤
    unsignedKernelSubalgebra k L
  exact Algebra.adjoin_le (unsignedPrimeTotalLieSubmodule_le_ker_unsignedRandomToTop p)

/-- The truncated polynomial-power `k`-submodule $\sum_{j=0}^{p-1} S^\star u^j$ of
`TensorAlgebra k L` associated to `p : ℕ`, `u : L`, and `S : Submodule k (TensorAlgebra k L)`. -/
def unsignedTruncatedPowerSumSubmodule (p : ℕ) (u : L)
    (S : Submodule k (TensorAlgebra k L)) : Submodule k (TensorAlgebra k L) :=
  ⨆ j ∈ Finset.range p,
    (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
      (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ j))

private theorem mem_unsignedTruncatedPowerSum_of_lt {p j : ℕ} (hj : j < p) (u : L)
    (S : Submodule k (TensorAlgebra k L)) {a : TensorAlgebra k L}
    (ha : a ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    a * (TensorAlgebra.ι k u) ^ j ∈ unsignedTruncatedPowerSumSubmodule p u S := by
  let F : ℕ → Submodule k (TensorAlgebra k L) := fun m ↦
    (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
      (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ m))
  exact le_iSup₂ (f := fun m (_ : m ∈ Finset.range p) ↦ F m) j (Finset.mem_range.mpr hj)
    ⟨a, ha, rfl⟩

/-- When `0 < p` and `(TensorAlgebra.ι k u) ^ p ∈ Algebra.adjoin k (S : Set _)`, the truncated sum
$\sum_{j=0}^{p-1} S^\star u^j$ coincides with the full power sum $\sum_{j \in \mathbb{N}} S^\star
u^j$. -/
theorem unsignedTruncatedPowerSumSubmodule_eq_unsignedPowerSumSubmodule {p : ℕ} (hp : 0 < p)
    (u : L) (S : Submodule k (TensorAlgebra k L))
    (hup : (TensorAlgebra.ι k u) ^ p ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    unsignedTruncatedPowerSumSubmodule p u S = unsignedPowerSumSubmodule u S := by
  let F : ℕ → Submodule k (TensorAlgebra k L) := fun m ↦
    (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
      (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ m))
  refine le_antisymm (iSup₂_le fun j _ ↦ le_iSup F j) (iSup_le fun m ↦ ?_)
  rintro _ ⟨a, ha, rfl⟩
  change a * (TensorAlgebra.ι k u) ^ m ∈ _
  have hdiv : a * (TensorAlgebra.ι k u) ^ m =
      (a * ((TensorAlgebra.ι k u) ^ p) ^ (m / p)) * (TensorAlgebra.ι k u) ^ (m % p) := by
    conv_lhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, pow_mul, mul_assoc]
  rw [hdiv]
  exact mem_unsignedTruncatedPowerSum_of_lt (Nat.mod_lt m hp) u S
    (mul_mem ha (pow_mem hup (m / p)))

/-- If `0 < p`, `(TensorAlgebra.ι k u) ^ p ∈ S^★`, and `[u, S] ⊆ S^★`, then
$\sum_{j=0}^{p-1} S^\star u^j$ is a `k`-subalgebra of `TensorAlgebra k L`. -/
noncomputable def unsignedPrimeStepSubalgebra {p : ℕ} (hp : 0 < p) (u : L)
    (S : Submodule k (TensorAlgebra k L))
    (hup : (TensorAlgebra.ι k u) ^ p ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)))
    (hcomm : ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    Subalgebra k (TensorAlgebra k L) :=
  Submodule.toSubalgebra (unsignedTruncatedPowerSumSubmodule p u S)
    (by rw [unsignedTruncatedPowerSumSubmodule_eq_unsignedPowerSumSubmodule hp u S hup]
        exact one_mem_unsignedPowerSumSubmodule u S)
    (fun _ _ hx hy ↦ by
      rw [unsignedTruncatedPowerSumSubmodule_eq_unsignedPowerSumSubmodule hp u S hup] at hx hy ⊢
      exact mul_mem_unsignedPowerSumSubmodule u S hcomm hx hy)

@[simp]
theorem unsignedPrimeStepSubalgebra_toSubmodule {p : ℕ} (hp : 0 < p) (u : L)
    (S : Submodule k (TensorAlgebra k L))
    (hup : (TensorAlgebra.ι k u) ^ p ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)))
    (hcomm : ∀ s ∈ S, ⁅TensorAlgebra.ι k u, s⁆ ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) :
    (unsignedPrimeStepSubalgebra hp u S hup hcomm).toSubmodule =
      unsignedTruncatedPowerSumSubmodule p u S :=
  rfl

private theorem exists_sum_range_eq_of_mem_unsignedTruncatedPowerSum :
    ∀ (n : ℕ) (u : L) (S : Submodule k (TensorAlgebra k L)) {x : TensorAlgebra k L},
      x ∈ unsignedTruncatedPowerSumSubmodule n u S →
      ∃ U : ℕ → TensorAlgebra k L,
        (∀ i < n, U i ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L))) ∧
        x = ∑ i ∈ Finset.range n, U i * (TensorAlgebra.ι k u) ^ i
  | 0, u, S, x, hx => by
    have hbot : unsignedTruncatedPowerSumSubmodule 0 u S = ⊥ := by
      simp [unsignedTruncatedPowerSumSubmodule]
    rw [hbot, Submodule.mem_bot] at hx
    exact ⟨fun _ ↦ 0, fun _ hi ↦ by omega, by simp [hx]⟩
  | m + 1, u, S, x, hx => by
    classical
    let F : ℕ → Submodule k (TensorAlgebra k L) := fun j ↦
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
        (LinearMap.mulRight k ((TensorAlgebra.ι k u) ^ j))
    have hsplit : unsignedTruncatedPowerSumSubmodule (m + 1) u S ≤
        F m ⊔ unsignedTruncatedPowerSumSubmodule m u S :=
      iSup₂_le fun j hj ↦ by
        rcases Finset.mem_insert.mp (by rwa [Finset.range_add_one] at hj) with rfl | hjm
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂ (f := fun i (_ : i ∈ Finset.range m) ↦ F i) j hjm)
    rcases Submodule.mem_sup.mp (hsplit hx) with ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩
    obtain ⟨Uz, hUz, rfl⟩ := exists_sum_range_eq_of_mem_unsignedTruncatedPowerSum m u S hz
    refine ⟨fun i ↦ if i = m then a else Uz i, fun i hi ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with him
      · exact ha
      · exact hUz i (by omega)
    · change a * (TensorAlgebra.ι k u) ^ m + ∑ i ∈ Finset.range m, Uz i * (TensorAlgebra.ι k u) ^ i
        = _
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hcongr :
          ∑ i ∈ Finset.range m, (if i = m then a else Uz i) * (TensorAlgebra.ι k u) ^ i =
            ∑ i ∈ Finset.range m, Uz i * (TensorAlgebra.ι k u) ^ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Nat.ne_of_lt (Finset.mem_range.mp hi)]
      rw [hcongr, add_comm]

/-- Over any commutative `ZMod p`-algebra `k`, if `g : Module.Dual k L` vanishes on a submodule `M`
of `L`, then `unsignedInteriorDeriv g` vanishes on $(M + \mathfrak{h}'_p)^\star$. -/
theorem unsignedInteriorDeriv_adjoin_sup_unsignedPrimeTotal_eq_zero (p : ℕ) [Algebra (ZMod p) k]
    (M : Submodule k L) {g : Module.Dual k L} (hg : ∀ v ∈ M, g v = 0)
    {x : TensorAlgebra k L}
    (hx : x ∈ Algebra.adjoin k (((M.map (TensorAlgebra.ι k) ⊔ unsignedPrimeTotalLieSubmodule p k L :
      Submodule k (TensorAlgebra k L)) : Set (TensorAlgebra k L)))) :
    unsignedInteriorDeriv g x = 0 := by
  refine unsignedInteriorDeriv_adjoin_eq_zero (fun y hy ↦ ?_) hx
  rcases Submodule.mem_sup.mp hy with ⟨_, ⟨v, hv, rfl⟩, z, hz, rfl⟩
  rw [map_add, unsignedInteriorDeriv_ι, hg v hv, map_zero, zero_add]
  exact unsignedInteriorDeriv_eq_zero_of_mem_ker g
    (unsignedPrimeTotalLieSubmodule_le_ker_unsignedRandomToTop p hz)

/-- Submodule-image formulation of vanishing of `unsignedInteriorDeriv g` on
$(M + \mathfrak{h}'_p)^\star$ when `g` vanishes on `M`. -/
theorem map_adjoin_sup_unsignedPrimeTotal_unsignedInteriorDeriv_eq_bot (p : ℕ) [Algebra (ZMod p) k]
    (M : Submodule k L) {g : Module.Dual k L} (hg : ∀ v ∈ M, g v = 0) :
    (Algebra.adjoin k (((M.map (TensorAlgebra.ι k) ⊔ unsignedPrimeTotalLieSubmodule p k L :
      Submodule k (TensorAlgebra k L)) : Set (TensorAlgebra k L)))).toSubmodule.map
      (unsignedInteriorDeriv g) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr fun _ hx ↦
    unsignedInteriorDeriv_adjoin_sup_unsignedPrimeTotal_eq_zero p M hg hx)

private theorem eq_zero_of_nsmul_eq_zero_of_lt_prime (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    {m : ℕ} (hm1 : 1 ≤ m) (hmp : m < p) {x : TensorAlgebra k L} (hx : m • x = 0) : x = 0 := by
  have hp : p.Prime := Fact.out
  have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm1 hmp)).symm
  have hbez : (1 : k) = (m.gcdA p : k) * (m : k) := by
    simpa [hcop.gcd_eq_one, natCast_zmod_algebra_eq_zero p, mul_comm] using
      congrArg (Int.cast (R := k)) (Nat.gcd_eq_gcd_ab m p)
  have hkx : (m : k) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  rw [← one_smul k x, hbez, mul_smul, hkx, smul_zero]

private theorem eq_zero_of_unsignedInteriorDeriv_sum_range_le_prime (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] (M : Submodule k L) {g : Module.Dual k L} (hg : ∀ v ∈ M, g v = 0)
    {q : L} (hq : g q = 1) :
    ∀ (N : ℕ), N ≤ p → ∀ {U : ℕ → TensorAlgebra k L},
      (∀ i < N, U i ∈ Algebra.adjoin k (((M.map (TensorAlgebra.ι k) ⊔
        unsignedPrimeTotalLieSubmodule p k L : Submodule k _) : Set _))) →
      unsignedInteriorDeriv g (∑ i ∈ Finset.range N, U i * (TensorAlgebra.ι k q) ^ i) = 0 →
      ∀ i : ℕ, 1 ≤ i → i < N → U i = 0
  | 0, _, _, _, _ => fun _ _ hi0 ↦ by omega
  | n + 1, hnp, U, hU, hderiv => by
    have hterm : ∀ i ∈ Finset.range (n + 1),
        unsignedInteriorDeriv g (U i * (TensorAlgebra.ι k q) ^ i) =
          (i • U i) * (TensorAlgebra.ι k q) ^ (i - 1) := fun i hi ↦ by
      rw [unsignedInteriorDeriv_mul, unsignedInteriorDeriv_adjoin_sup_unsignedPrimeTotal_eq_zero
        p M hg (hU i (Finset.mem_range.mp hi)), zero_mul, zero_add,
        unsignedInteriorDeriv_pow_ι g q hq, mul_smul_comm, smul_mul_assoc]
    have hsum : ∑ j ∈ Finset.range n, ((j + 1) • U (j + 1)) * (TensorAlgebra.ι k q) ^ j = 0 := by
      rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_range_succ'] at hderiv
      simpa using hderiv
    have hge2 : ∀ j : ℕ, 1 ≤ j → j < n → U (j + 1) = 0 := fun j hj1 hjn ↦
      eq_zero_of_nsmul_eq_zero_of_lt_prime p (by omega) (by omega)
        (eq_zero_of_unsignedInteriorDeriv_sum_range_le_prime p M hg hq n (by omega)
          (fun j hj ↦ nsmul_mem (hU (j + 1) (by omega)) (j + 1)) (by rw [hsum, map_zero]) j hj1 hjn)
    intro i hi1 hin
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · cases n with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ'] at hsum
        have htail : ∑ j ∈ Finset.range m,
            ((j + 1 + 1) • U (j + 1 + 1)) * (TensorAlgebra.ι k q) ^ (j + 1) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hge2 (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ (Finset.mem_range.mp hj)),
              smul_zero, zero_mul]
        rw [htail, zero_add, zero_add, one_smul, pow_zero, mul_one] at hsum
        exact hsum
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hge2 j (by omega) (by omega)

/-- Truncated polynomial-power cancellation in characteristic `p`: if `g` vanishes on `M`,
`g q = 1`, each `U i` (`i < p`) belongs to $(M + \mathfrak{h}'_p)^\star$, and
`unsignedInteriorDeriv g (∑ i ∈ Finset.range p, U i * (ι q) ^ i) = 0`, then `U i = 0` for every
`1 ≤ i < p`. -/
theorem eq_zero_of_unsignedInteriorDeriv_sum_range_prime_eq_zero (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] (M : Submodule k L) {g : Module.Dual k L} (hg : ∀ v ∈ M, g v = 0)
    {q : L} (hq : g q = 1) {U : ℕ → TensorAlgebra k L}
    (hU : ∀ i < p, U i ∈ Algebra.adjoin k (((M.map (TensorAlgebra.ι k) ⊔
      unsignedPrimeTotalLieSubmodule p k L : Submodule k (TensorAlgebra k L)) : Set _)))
    (hderiv : unsignedInteriorDeriv g
      (∑ i ∈ Finset.range p, U i * (TensorAlgebra.ι k q) ^ i) = 0) :
    ∀ i : ℕ, 1 ≤ i → i < p → U i = 0 :=
  eq_zero_of_unsignedInteriorDeriv_sum_range_le_prime p M hg hq p (le_refl p) hU hderiv

/-- Over a commutative `ZMod p`-algebra `k` (`p` prime) and a free `k`-module `L`, the underlying
`k`-submodule of the subalgebra generated by `unsignedPrimeTotalLieSubmodule p k L`
($\mathfrak{h}'_p$) equals `LinearMap.ker (unsignedRandomToTop k L)`. -/
theorem adjoin_unsignedPrimeTotalLieSubmodule_toSubmodule_eq_ker (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] [Module.Free k L] :
    (Algebra.adjoin k
      (unsignedPrimeTotalLieSubmodule p k L : Set (TensorAlgebra k L))).toSubmodule =
      LinearMap.ker (unsignedRandomToTop k L) := by
  classical
  have hp_prime : p.Prime := Fact.out
  refine le_antisymm (adjoin_unsignedPrimeTotalLieSubmodule_le_ker p) fun U hUker ↦ ?_
  let b := Module.Free.chooseBasis k L
  let M : Finset (Module.Free.ChooseBasisIndex k L) → Submodule k L :=
    fun s ↦ Submodule.span k (b '' (s : Set _))
  let 𝔥 : Finset (Module.Free.ChooseBasisIndex k L) → Submodule k (TensorAlgebra k L) :=
    fun s ↦ (M s).map (TensorAlgebra.ι k) ⊔ unsignedPrimeTotalLieSubmodule p k L
  obtain ⟨s, hs⟩ := exists_finset_mem_adjoin_basis b (unsignedPrimeTotalLieSubmodule p k L) U
  change U ∈ Algebra.adjoin k (𝔥 s : Set (TensorAlgebra k L)) at hs
  induction s using Finset.induction_on with
  | empty =>
    have h0 : 𝔥 ∅ = unsignedPrimeTotalLieSubmodule p k L := by simp [𝔥, M]
    rwa [h0] at hs
  | insert a s ha ih =>
    apply ih
    have hup : (TensorAlgebra.ι k (b a)) ^ p ∈ Algebra.adjoin k (𝔥 s : Set _) :=
      Algebra.subset_adjoin <| Submodule.mem_sup_right <|
        unsignedPrimePowerSubmodule_le_unsignedPrimeTotal p
          (ι_pow_mem_unsignedPrimePowerSubmodule p (b a))
    have hcomm : ∀ x ∈ 𝔥 s, ⁅TensorAlgebra.ι k (b a), x⁆ ∈ Algebra.adjoin k (𝔥 s : Set _) := by
      intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨_, ⟨v, _, rfl⟩, z, hz, rfl⟩
      have hsub : ∀ {w}, w ∈ unsignedDerivedLieSubmodule k L →
          w ∈ Algebra.adjoin k (𝔥 s : Set (TensorAlgebra k L)) := fun hw ↦
        Algebra.subset_adjoin (Submodule.mem_sup_right
          (unsignedDerivedLieSubmodule_le_unsignedPrimeTotal p hw))
      rw [lie_add]
      exact add_mem
        (hsub (unsignedLieComponent_le_unsignedDerivedLieSubmodule (le_refl 2)
          (mem_submoduleComm_of_mem (LinearMap.mem_range_self _ (b a))
            (LinearMap.mem_range_self _ v))))
        (hsub (submoduleComm_range_ι_unsignedPrimeTotalLieSubmodule_le p
          (mem_submoduleComm_of_mem (LinearMap.mem_range_self _ (b a)) hz)))
    have hle : Algebra.adjoin k (𝔥 (insert a s) : Set (TensorAlgebra k L)) ≤
        unsignedPrimeStepSubalgebra hp_prime.pos (b a) (𝔥 s) hup hcomm := by
      refine Algebra.adjoin_le ?_
      change 𝔥 (insert a s) ≤ unsignedTruncatedPowerSumSubmodule p (b a) (𝔥 s)
      have h0 : ∀ {w}, w ∈ 𝔥 s → w ∈ unsignedTruncatedPowerSumSubmodule p (b a) (𝔥 s) := fun hw ↦ by
        simpa using mem_unsignedTruncatedPowerSum_of_lt hp_prime.pos (b a) (𝔥 s)
          (Algebra.subset_adjoin hw)
      have hMs : M (insert a s) = Submodule.span k {b a} ⊔ M s := by
        simp [M, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
      refine sup_le ?_ fun z hz ↦ h0 (Submodule.mem_sup_right hz)
      rw [hMs, Submodule.map_sup]
      refine sup_le ?_ fun y hy ↦ h0 (Submodule.mem_sup_left hy)
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      simpa using mem_unsignedTruncatedPowerSum_of_lt hp_prime.one_lt (b a) (𝔥 s)
        (one_mem (Algebra.adjoin k (𝔥 s : Set (TensorAlgebra k L))))
    obtain ⟨V, hV, hUV⟩ :=
      exists_sum_range_eq_of_mem_unsignedTruncatedPowerSum p (b a) (𝔥 s) (hle hs)
    let g : Module.Dual k L := (Finsupp.lapply a).comp b.repr.toLinearMap
    have hgM : ∀ v ∈ M s, g v = 0 := fun v hv ↦ (Submodule.span_le.mpr (by
      rintro _ ⟨j, hj, rfl⟩
      simp [g, show j ≠ a from fun h ↦ ha (h ▸ hj)]) : M s ≤ LinearMap.ker g) hv
    have hVpos := eq_zero_of_unsignedInteriorDeriv_sum_range_prime_eq_zero p (M s) hgM (q := b a)
      (by simp [g]) hV (by rw [← hUV]; exact unsignedInteriorDeriv_eq_zero_of_mem_ker g hUker)
    have hU0 : U = V 0 := by
      rw [hUV, Finset.sum_eq_single 0 (fun i hip hi0 ↦ by
          rw [hVpos i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hip), zero_mul])
        (fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr hp_prime.pos)))]; simp
    exact hU0 ▸ hV 0 hp_prime.pos

/-- Over a commutative `ZMod p`-algebra `k` (`p` prime) and a free `k`-module `L`, the
`k`-subalgebra generated by `unsignedPrimeTotalLieSubmodule p k L` ($\mathfrak{h}'_p$) equals
`unsignedKernelSubalgebra k L` ($\mathrm{Ker}(\mathbf{t}')$). -/
theorem adjoin_unsignedPrimeTotalLieSubmodule_eq_unsignedKernelSubalgebra (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) k] [Module.Free k L] :
    Algebra.adjoin k (unsignedPrimeTotalLieSubmodule p k L : Set (TensorAlgebra k L)) =
      unsignedKernelSubalgebra k L :=
  Subalgebra.toSubmodule_injective (adjoin_unsignedPrimeTotalLieSubmodule_toSubmodule_eq_ker p)

end PrimeKernelTheorem

/-! ### 4. Intended-domain (`ZMod p`) and mixed-characteristic (`ZMod 6`) witnesses -/

section Witnesses

attribute [local instance] LieRing.ofAssociativeRing

private theorem iterate_firstFactorContract_pow_ι {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (g : Module.Dual R M) (q : M) (hq : g q = 1) :
    ∀ n : ℕ, (firstFactorContract g)^[n] ((TensorAlgebra.ι R q) ^ n) = 1
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply, pow_succ', firstFactorContract_ι_mul, hq, one_smul,
      iterate_firstFactorContract_pow_ι g q hq n]

private theorem iterate_firstFactorContract_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (g : Module.Dual R M) :
    ∀ n : ℕ, (firstFactorContract g)^[n] (0 : TensorAlgebra R M) = 0
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, map_zero, iterate_firstFactorContract_zero g n]

/-- Intended-domain witness over `k = ZMod p` (`p` prime) and `L = Fin 2 → ZMod p`: both the
`p`-th power `(ι e₀) ^ p` and the commutator `⁅ι e₀, ι e₁⁆` are nonzero and belong to
`LinearMap.ker (unsignedRandomToTop (ZMod p) (Fin 2 → ZMod p))` and to
`Algebra.adjoin (ZMod p) (unsignedPrimeTotalLieSubmodule p (ZMod p) (Fin 2 → ZMod p) : Set _)`. -/
theorem zmod_prime_generators_mem_adjoin_and_ne_zero (p : ℕ) [Fact p.Prime] :
    let e₀ : Fin 2 → ZMod p := Pi.single 0 1
    let e₁ : Fin 2 → ZMod p := Pi.single 1 1
    let u : TensorAlgebra (ZMod p) (Fin 2 → ZMod p) := (TensorAlgebra.ι (ZMod p) e₀) ^ p
    let w : TensorAlgebra (ZMod p) (Fin 2 → ZMod p) :=
      ⁅TensorAlgebra.ι (ZMod p) e₀, TensorAlgebra.ι (ZMod p) e₁⁆
    u ≠ 0 ∧ u ∈ LinearMap.ker (unsignedRandomToTop (ZMod p) (Fin 2 → ZMod p)) ∧
      u ∈ Algebra.adjoin (ZMod p)
        (unsignedPrimeTotalLieSubmodule p (ZMod p) (Fin 2 → ZMod p) : Set _) ∧
      w ≠ 0 ∧ w ∈ LinearMap.ker (unsignedRandomToTop (ZMod p) (Fin 2 → ZMod p)) ∧
      w ∈ Algebra.adjoin (ZMod p)
        (unsignedPrimeTotalLieSubmodule p (ZMod p) (Fin 2 → ZMod p) : Set _) := by
  intro e₀ e₁ u w
  have hu_mem : u ∈ Algebra.adjoin (ZMod p)
      (unsignedPrimeTotalLieSubmodule p (ZMod p) (Fin 2 → ZMod p) : Set _) :=
    Algebra.subset_adjoin <| unsignedPrimePowerSubmodule_le_unsignedPrimeTotal p
      (ι_pow_mem_unsignedPrimePowerSubmodule p e₀)
  have hw_mem : w ∈ Algebra.adjoin (ZMod p)
      (unsignedPrimeTotalLieSubmodule p (ZMod p) (Fin 2 → ZMod p) : Set _) :=
    Algebra.subset_adjoin <| unsignedDerivedLieSubmodule_le_unsignedPrimeTotal p <|
      unsignedLieComponent_le_unsignedDerivedLieSubmodule (le_refl 2) <|
        mem_submoduleComm_of_mem (LinearMap.mem_range_self _ e₀) (LinearMap.mem_range_self _ e₁)
  let g₀ : Module.Dual (ZMod p) (Fin 2 → ZMod p) := LinearMap.proj 0
  let g₁ : Module.Dual (ZMod p) (Fin 2 → ZMod p) := LinearMap.proj 1
  let ε : TensorAlgebra (ZMod p) (Fin 2 → ZMod p) →ₐ[ZMod p] ZMod p := TensorAlgebra.lift (ZMod p) 0
  refine ⟨fun hu0 ↦ ?_, adjoin_unsignedPrimeTotalLieSubmodule_le_ker p hu_mem, hu_mem,
    fun hw0 ↦ ?_, adjoin_unsignedPrimeTotalLieSubmodule_le_ker p hw_mem, hw_mem⟩
  · have hval : ε ((firstFactorContract g₀)^[p] u) = 1 := by
      rw [iterate_firstFactorContract_pow_ι g₀ e₀ (by simp [g₀, e₀]), map_one]
    rw [hu0, iterate_firstFactorContract_zero g₀ p, map_zero] at hval; exact zero_ne_one hval
  · have hval : ε (firstFactorContract g₁ (firstFactorContract g₀ w)) = 1 := by
      simp [w, e₀, e₁, g₀, g₁, ε, Ring.lie_def]
    rw [hw0, map_zero, map_zero, map_zero] at hval; exact zero_ne_one hval

private theorem unsignedDerived_self_eq_bot (R : Type*) [CommRing R] :
    unsignedDerivedLieSubmodule R R = ⊥ := by
  have h2 : unsignedLieComponent R R 2 = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.map₂_le.mpr ?_)
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
    have h1 (t : R) : TensorAlgebra.ι R t = t • TensorAlgebra.ι R (1 : R) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [Submodule.mem_bot, commutatorLinearMap_apply, Ring.lie_def, h1 r, h1 s, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm r s, sub_self]
  have hall : ∀ i : ℕ, unsignedLieComponent R R (i + 2) = ⊥ := fun i ↦ by
    induction i with
    | zero => exact h2
    | succ m ihm =>
      rw [show m + 1 + 2 = (m + 2) + 1 from rfl, unsignedLieComponent_succ_of_pos (by omega), ihm]
      exact eq_bot_iff.mpr (Submodule.map₂_le.mpr fun _ _ _ hv ↦ by
        rcases (Submodule.mem_bot (R := R)).mp hv with rfl; simp)
  exact eq_bot_iff.mpr (iSup_le fun i ↦ by rw [hall i])

/-- Mixed-characteristic sharpness witness over `k = ZMod 6` and `L = ZMod 6` (neither additively
torsionfree nor a prime-characteristic `ZMod p`-algebra): `2 • (TensorAlgebra.ι (ZMod 6) 1) ^ 3`
belongs to `LinearMap.ker (unsignedRandomToTop (ZMod 6) (ZMod 6))`, whereas
`unsignedDerivedLieSubmodule (ZMod 6) (ZMod 6) = ⊥`, so `2 • (TensorAlgebra.ι (ZMod 6) 1) ^ 3`
does not belong to `Algebra.adjoin (ZMod 6) (unsignedDerivedLieSubmodule (ZMod 6) (ZMod 6) : _)`.
-/
theorem zmod6_two_smul_cube_mem_ker_not_mem_adjoin_unsignedDerived :
    unsignedDerivedLieSubmodule (ZMod 6) (ZMod 6) = ⊥ ∧
      2 • (TensorAlgebra.ι (ZMod 6) (1 : ZMod 6)) ^ 3 ∈
        LinearMap.ker (unsignedRandomToTop (ZMod 6) (ZMod 6)) ∧
      2 • (TensorAlgebra.ι (ZMod 6) (1 : ZMod 6)) ^ 3 ∉
        Algebra.adjoin (ZMod 6) (unsignedDerivedLieSubmodule (ZMod 6) (ZMod 6) :
          Set (TensorAlgebra (ZMod 6) (ZMod 6))) := by
  have hbot := unsignedDerived_self_eq_bot (ZMod 6)
  refine ⟨hbot, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_nsmul, unsignedRandomToTop_ι_pow, ← mul_nsmul',
      ← Nat.cast_smul_eq_nsmul (ZMod 6)]
    exact zero_smul (ZMod 6) _
  · rw [hbot]; intro hmem
    have hadj : Algebra.adjoin (ZMod 6)
        ((⊥ : Submodule (ZMod 6) (TensorAlgebra (ZMod 6) (ZMod 6))) :
          Set (TensorAlgebra (ZMod 6) (ZMod 6))) ≤ ⊥ :=
      Algebra.adjoin_le fun x hx ↦ by
        rw [SetLike.mem_coe, Submodule.mem_bot] at hx; rw [hx]; exact zero_mem _
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hadj hmem)
    let g : Module.Dual (ZMod 6) (ZMod 6) := LinearMap.id
    let ε : TensorAlgebra (ZMod 6) (ZMod 6) →ₐ[ZMod 6] ZMod 6 := TensorAlgebra.lift (ZMod 6) 0
    have hlhs : ε ((firstFactorContract g)^[3]
        (algebraMap (ZMod 6) (TensorAlgebra (ZMod 6) (ZMod 6)) c)) = 0 := by simp
    have hrhs : ε ((firstFactorContract g)^[3]
        (2 • (TensorAlgebra.ι (ZMod 6) (1 : ZMod 6)) ^ 3)) = 2 := by
      have h3 := iterate_firstFactorContract_pow_ι g (1 : ZMod 6) rfl 3
      change ε (firstFactorContract g (firstFactorContract g (firstFactorContract g _))) = 2
      rw [map_nsmul, map_nsmul, map_nsmul, map_nsmul]
      change 2 • ε ((firstFactorContract g)^[3] ((TensorAlgebra.ι (ZMod 6) (1 : ZMod 6)) ^ 3)) = 2
      rw [h3, map_one]; rfl
    rw [hc] at hlhs
    exact (by decide : (0 : ZMod 6) ≠ (2 : ZMod 6)) (hlhs.symm.trans hrhs)

end Witnesses

end Papers.arxiv_1505_01201
