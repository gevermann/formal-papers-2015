module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Savin, "About split quaternion
   algebras over quadratic fields and symbol algebras of degree $n$", arXiv:1511.07509,
   https://arxiv.org/abs/1511.07509. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.CentralSimple.SymbolSplitting
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
public import PaperLib.NumberTheory.NumberField.KummerDiscriminant
public import TauCeti.Algebra.Quaternion.BrauerClass
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Sequence
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.MatrixAlgebra
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

/-!
# Preliminaries on Quaternion Algebras, Symbol Algebras, and Kummer Extensions

Formalizes the foundational definitions and background results from Sections 1 and 2 of
Diana Savin, *"About split quaternion algebras over quadratic fields and symbol algebras of
degree $n$"* (`arXiv:1511.07509`), under standard Lean axioms.

## Source correspondence

* Section 1: `quat_isCentralSimple`, `symbol_isCentralSimple`.
* Section 2, Lemma 2.1: `lemma_2_1_kummer_extension`, `kummer_splittingField_numberField`,
  `lemma_2_1_discriminant_and_unramified`.
* Section 2 (Brauer group & ABHN): `csa_isDivision_iff_noZeroDivisors`,
  `brauer_eq_iff_tensor_matrix`, `abhn_exact_sequence`.
* Section 2, Remark 2.1: `remark_2_1_prime_symbol_dichotomy`.
* Section 2, Proposition 2.1: `quat_isSplittingField_iff_nonempty_algEquiv_matrix`,
  `prop_2_1_quadratic_splits_iff_nonempty_algHom`, `prop_2_1_numberField`.
* Section 2, Theorem 2.1 & formalization note: `QuatRamifiesAtFinite`, `QuatRamifiesAtInfinite`,
  `FinitePlaceSplitsIn`, `finitePlaceSplitsIn_iff_ncard_primesOver_eq_two`,
  `InfinitePlaceSplitsIn`, `thm_2_1_quadratic_embedding_iff_no_ramified_place_splits`,
  `erratum_thm_2_1_infinite_place_necessary`.
-/

public section

namespace Papers.arxiv_1511_07509

open Polynomial NumberField IsDedekindDomain
open scoped TensorProduct Matrix NumberField Quaternion AdicCompletionExtension ValuativeRel

/-! ### Standing properties of quaternion algebras, symbol algebras, and Brauer classes -/

/-- Over a field $K$ in which $2$ is invertible, the quaternion algebra $\mathbb{H}_K(a, b)$ with
$a, b \in K^\times$ has dimension $4$, degree $2$, is central and simple over $K$, and is
isomorphic as a $K$-algebra to the degree-$2$ symbol algebra $(a, b)_{K, -1}$. -/
theorem quat_isCentralSimple {K : Type*} [Field K] [Invertible (2 : K)] (a b : Kˣ) :
    Module.finrank K ℍ[K, (a : K), (b : K)] = 4 ∧
      Algebra.IsCentral K ℍ[K, (a : K), (b : K)] ∧ IsSimpleRing ℍ[K, (a : K), (b : K)] ∧
      TauCeti.Algebra.deg K ℍ[K, (a : K), (b : K)] = 2 ∧
      Nonempty (ℍ[K, (a : K), (b : K)] ≃ₐ[K] Algebra.CyclicSymbolAlgebra 2 a b (-1)) := by
  have hfin : Module.finrank K ℍ[K, (a : K), (b : K)] = 4 :=
    QuaternionAlgebra.finrank_eq_four (a : K) 0 (b : K)
  exact ⟨hfin, inferInstance, inferInstance,
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq (by simpa using hfin),
    ⟨(Algebra.cyclicTwoAlgEquivQuaternion a b).symm⟩⟩

/-- Over a field $K$ in which $m \ge 1$ is invertible and $\zeta \in K$ is a primitive $m$-th root
of unity, the symbol algebra $(a, b)_{K, \zeta}$ with $a, b \in K^\times$ has dimension $m^2$,
is central and simple over $K$, and has central simple degree $m$. -/
theorem symbol_isCentralSimple {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m) (a b : Kˣ) :
    Module.finrank K (Algebra.CyclicSymbolAlgebra m a b ζ) = m ^ 2 ∧
      Algebra.IsCentral K (Algebra.CyclicSymbolAlgebra m a b ζ) ∧
      IsSimpleRing (Algebra.CyclicSymbolAlgebra m a b ζ) ∧
      TauCeti.Algebra.deg K (Algebra.CyclicSymbolAlgebra m a b ζ) = m :=
  ⟨Algebra.CyclicSymbolAlgebra.finrank_eq hm hunit a b hζ,
    Algebra.CyclicSymbolAlgebra.isCentral hm hunit a b hζ,
    Algebra.CyclicSymbolAlgebra.isSimpleRing hm hunit a b hζ,
    Algebra.deg_cyclicSymbolAlgebra hm hunit a b hζ⟩

/-- A nontrivial finite-dimensional associative algebra $A$ over a field $K$ is a division algebra
(every nonzero element is a unit) if and only if $A$ has no zero divisors. -/
theorem csa_isDivision_iff_noZeroDivisors {K A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] [FiniteDimensional K A] :
    (∀ x : A, x ≠ 0 → IsUnit x) ↔ NoZeroDivisors A := by
  refine ⟨fun hunit ↦ ⟨fun {x y} hxy ↦ ?_⟩, fun hno x hx ↦ ?_⟩
  · by_contra! hne; exact hne.2 ((hunit x hne.1).mul_right_eq_zero.mp hxy)
  · have hinj : Function.Injective (LinearMap.mulLeft K x) := fun u v huv ↦ by
      have hsub : x * (u - v) = 0 := by simpa [mul_sub, sub_eq_zero] using huv
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hx)
    obtain ⟨y, hxy⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
    have hy0 : y ≠ 0 := by rintro rfl; simp at hxy
    have hyx_sub : (y * x - 1) * y = 0 := by
      calc (y * x - 1) * y = y * (x * y) - y := by noncomm_ring
        _ = y * 1 - y := by rw [show x * y = 1 from hxy]
        _ = 0 := by simp
    exact isUnit_iff_exists.mpr
      ⟨y, hxy, sub_eq_zero.mp ((mul_eq_zero.mp hyx_sub).resolve_right hy0)⟩

/-- Two central simple $K$-algebras $A$ and $B$ represent the same class in the Brauer group
$\mathrm{Br}(K)$ if and only if there exist positive integers $r$ and $s$ such that
$A \otimes_K M_r(K) \simeq_K B \otimes_K M_s(K)$. -/
theorem brauer_eq_iff_tensor_matrix {K : Type*} [Field K] (A B : CSA K) :
    TauCeti.BrauerGroup.mk A = TauCeti.BrauerGroup.mk B ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
        Nonempty (A ⊗[K] Matrix (Fin r) (Fin r) K ≃ₐ[K] B ⊗[K] Matrix (Fin s) (Fin s) K) := by
  rw [TauCeti.BrauerGroup.mk_eq_mk_iff]
  exact ⟨fun ⟨r, s, hr, hs, ⟨e⟩⟩ ↦ ⟨r, s, Nat.pos_of_ne_zero hr, Nat.pos_of_ne_zero hs,
      ⟨(matrixEquivTensor (Fin r) K A).symm.trans (e.trans (matrixEquivTensor (Fin s) K B))⟩⟩,
    fun ⟨r, s, hr, hs, ⟨e⟩⟩ ↦ ⟨r, s, hr.ne', hs.ne',
      ⟨(matrixEquivTensor (Fin r) K A).trans (e.trans (matrixEquivTensor (Fin s) K B).symm)⟩⟩⟩

/-! ### Kummer extensions, Galois generators, relative discriminants, and unramified primes -/

/-- Let $K$ be a field in which $n \ge 3$ is invertible and $\zeta \in K$ is a primitive $n$-th
root of unity, and let $a \in K^\times$. The splitting field $L$ of $X^n - a$ over $K$ is a finite
normal Galois extension containing a root of $\alpha^n = a$; for any such root $\alpha$,
$L = K(\alpha)$ and the Kummer ratio homomorphism $\mathrm{Gal}(L / K) \to K^\times$ sending
$\sigma \mapsto \sigma(\alpha)/\alpha$ is injective; when $[a] \in K^\times / (K^\times)^n$ has
order $n$, $[L : K] = n$ and $\mathrm{Gal}(L / K)$ is cyclic generated by $\sigma$ with
$\sigma(\alpha) = \zeta \alpha$. -/
theorem lemma_2_1_kummer_extension {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (hunit : IsUnit (n : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a : Kˣ) :
    let L := Polynomial.SplittingField (X ^ n - C (a : K))
    Normal K L ∧ FiniteDimensional K L ∧ IsGalois K L ∧
      (∃ α : L, α ^ n = algebraMap K L (a : K)) ∧
      ∀ (α : L) (hα : α ^ n = algebraMap K L (a : K)),
        IntermediateField.adjoin K {α} = ⊤ ∧
        Function.Injective (NumberField.kummerRatioHom (by omega : 1 ≤ n) hζ hα) ∧
        (∀ σ : L ≃ₐ[K] L,
          algebraMap K L ((NumberField.kummerRatioHom (by omega : 1 ≤ n) hζ hα σ : Kˣ) : K) =
            σ α / α) ∧
        (orderOf (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = n →
          Module.finrank K L = n ∧ IsCyclic (L ≃ₐ[K] L) ∧
            ∃ σ : L ≃ₐ[K] L, Subgroup.zpowers σ = ⊤ ∧ σ α = algebraMap K L ζ * α) := by
  intro L
  have hfin := Polynomial.IsSplittingField.finiteDimensional L (X ^ n - C (a : K))
  have hgal : IsGalois K L := IsGalois.of_separable_splitting_field
    (Polynomial.separable_X_pow_sub_C (a : K) hunit.ne_zero a.ne_zero)
  let _ : NeZero n := ⟨by omega⟩
  let α₀ : L := _root_.rootOfSplitsXPowSubC (by omega : 0 < n) (a : K) L
  have hα₀ : α₀ ^ n = algebraMap K L (a : K) := _root_.rootOfSplitsXPowSubC_pow (a : K) L
  refine ⟨inferInstance, hfin, hgal, ⟨α₀, hα₀⟩, fun α hα ↦ ?_⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : n ≠ 0), eq_comm, map_eq_zero] at hα; exact a.ne_zero hα
  have hgen : IntermediateField.adjoin K {α} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α),
      ← Polynomial.IsSplittingField.adjoin_rootSet L (X ^ n - C (a : K))]
    have hα_mem := (Polynomial.mem_rootSet_X_pow_sub_C (by omega : n ≠ 0)).mpr hα
    refine le_antisymm (Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (Algebra.subset_adjoin hα_mem))) ?_
    rw [Algebra.adjoin_le_iff]; intro x hx
    have hx_pow : x ^ n = algebraMap K L (a : K) :=
      (Polynomial.mem_rootSet_X_pow_sub_C (by omega : n ≠ 0)).mp hx
    have hdiv_pow : (x / α) ^ n = 1 := by
      rw [div_pow, hx_pow, hα,
        div_self ((map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr a.ne_zero)]
    obtain ⟨i, -, hi⟩ :=
      (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hdiv_pow
    rw [show x = algebraMap K L (ζ ^ i) * α by rw [map_pow, hi, div_mul_cancel₀ _ hα_ne]]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.self_mem_adjoin_singleton K α)
  refine ⟨hgen, NumberField.kummerRatioHom_injective (by omega : 1 ≤ n) hζ hα hgen,
    NumberField.algebraMap_kummerRatioHom (by omega : 1 ≤ n) hζ hα, fun hord ↦ ?_⟩
  obtain ⟨σ, hσ_gen, hσα, -⟩ :=
    NumberField.exists_generator_of_orderOf_quot_pow_eq (by omega : 1 ≤ n) hζ hα hgen hord
  exact ⟨NumberField.finrank_eq_of_orderOf_quot_pow_eq (by omega : 1 ≤ n) hζ hα hgen hord,
    ⟨⟨σ, hσ_gen⟩⟩, σ, eq_top_iff.mpr (fun τ _ ↦ hσ_gen τ), hσα⟩

/-- For any number field $K$ and $a \in \mathcal{O}_K$, the splitting field of $X^n - a$ over $K$
is a number field. -/
theorem kummer_splittingField_numberField {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (a : 𝓞 K) : NumberField (Polynomial.SplittingField (X ^ n - C (a : K))) :=
  let L := Polynomial.SplittingField (X ^ n - C (a : K))
  have _ := Polynomial.IsSplittingField.finiteDimensional L (X ^ n - C (a : K))
  NumberField.of_module_finite K L

/-- Let $K$ be a number field containing a primitive $n$-th root of unity $\zeta$ with $n \ge 3$,
and let $a \in \mathcal{O}_K$ be nonzero. For $L := \mathrm{SplittingField}(X^n - a)$, the
relative discriminant $\mathfrak{d}(\mathcal{O}_L / \mathcal{O}_K)$ divides $(n^n a^{n - 1})$, and
every prime ideal $\mathfrak{p} \subset \mathcal{O}_K$ with $n a \notin \mathfrak{p}$ is
unramified in $\mathcal{O}_L$ (with ramification index $1$ at every prime over $\mathfrak{p}$). -/
theorem lemma_2_1_discriminant_and_unramified {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) {a : 𝓞 K} (ha : a ≠ 0) :
    let L := Polynomial.SplittingField (X ^ n - C (a : K))
    NumberField L ∧ ∀ [NumberField L],
      TauCeti.relDiscr (𝓞 K) (𝓞 L) ∣ Ideal.span {(n : 𝓞 K) ^ n * a ^ (n - 1)} ∧
        ∀ 𝔭 : Ideal (𝓞 K), [𝔭.IsPrime] → (n : 𝓞 K) * a ∉ 𝔭 →
          Algebra.IsUnramifiedIn (𝓞 L) 𝔭 ∧
            ∀ 𝔓 : Ideal (𝓞 L), [𝔓.IsPrime] → 𝔓.LiesOver 𝔭 → 𝔓.ramificationIdx (𝓞 K) = 1 := by
  intro L
  refine ⟨kummer_splittingField_numberField n a, fun [NumberField L] ↦ ?_⟩
  have hprops :=
    NumberField.isSplittingField_pow_sub_C_properties (K := K) (L := L) (by omega : 1 ≤ n) hζ ha
  obtain ⟨α, hαa, hgen⟩ := hprops.2.2.2.1
  exact ⟨hprops.2.2.2.2, fun 𝔭 _ hna ↦
    NumberField.isUnramifiedIn_and_ramificationIdx_eq_one_of_notMem_natCast_mul
      (by omega : 1 ≤ n) hαa hgen hna⟩

/-! ### Albert--Brauer--Hasse--Noether sequence and prime-degree symbol dichotomy -/

/-- **Albert--Brauer--Hasse--Noether exact sequence**: for every number field $K$, the
global-to-local Brauer restriction map $\mathrm{Br}(K) \to \bigoplus_v \mathrm{Br}(K_v)$ is
injective, its image equals the kernel of the sum-of-local-invariants map to
$\mathbb{Q}/\mathbb{Z}$, and the sum-of-local-invariants map is surjective. -/
theorem abhn_exact_sequence (K : Type) [Field K] [NumberField K] :
    Function.Injective (TauCeti.ClassFieldTheory.brLocalization K) ∧
      (TauCeti.ClassFieldTheory.brLocalization K).range =
        (TauCeti.ClassFieldTheory.sumLocalInv K).ker ∧
      Function.Surjective (TauCeti.ClassFieldTheory.sumLocalInv K) :=
  ⟨TauCeti.ClassFieldTheory.brLocalization_injective K,
    TauCeti.ClassFieldTheory.range_brLocalization K,
    TauCeti.ClassFieldTheory.sumLocalInv_surjective K⟩

/-- For prime degree $n$, if $n$ is invertible in the field $K$ and $\zeta \in K$ is a primitive
$n$-th root of unity, then for any $a, b \in K^\times$ the symbol algebra $(a, b)_{K, \zeta}$ is
either split ($M_n(K)$) or a division algebra. -/
theorem remark_2_1_prime_symbol_dichotomy {K : Type*} [Field K] {n : ℕ} (hn : n.Prime)
    (hunit : IsUnit (n : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ) :
    Nonempty (Algebra.CyclicSymbolAlgebra n a b ζ ≃ₐ[K] Matrix (Fin n) (Fin n) K) ∨
      ∀ z : Algebra.CyclicSymbolAlgebra n a b ζ, z ≠ 0 → IsUnit z :=
  Algebra.nonempty_algEquiv_matrix_or_forall_isUnit_cyclicSymbolAlgebra hn hunit a b hζ

/-! ### Quadratic splitting fields and embeddings into quaternion algebras -/

/-- Over any field $F$, a field extension $K / F$ splits $\mathbb{H}_F(a, b)$ in the sense of
`TauCeti.Algebra.IsSplittingField` if and only if $\mathbb{H}_K(a, b) \simeq_K M_2(K)$. -/
theorem quat_isSplittingField_iff_nonempty_algEquiv_matrix {F K : Type*} [Field F]
    [Field K] [Algebra F K] (a b : Fˣ) :
    TauCeti.Algebra.IsSplittingField F ℍ[F, (a : F), (b : F)] K ↔
      Nonempty (ℍ[K, algebraMap F K (a : F), algebraMap F K (b : F)] ≃ₐ[K]
        Matrix (Fin 2) (Fin 2) K) := by
  have hdeg : TauCeti.Algebra.deg F ℍ[F, (a : F), (b : F)] = 2 :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq
      (by simpa using QuaternionAlgebra.finrank_eq_four (a : F) 0 (b : F))
  rw [TauCeti.Algebra.isSplittingField_iff_deg, hdeg]
  let eBase := TauCeti.QuaternionAlgebra.baseChangeTwoParams F K (a : F) (b : F)
  exact ⟨fun ⟨e⟩ ↦ ⟨eBase.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eBase.trans e⟩⟩

/-- Let $F$ be a field in which $2$ is invertible, let $K / F$ be a quadratic field extension
($[K : F] = 2$), and let $a, b \in F^\times$. Then $K$ splits $\mathbb{H}_F(a, b)$ if and only if
there exists an $F$-algebra embedding $K \hookrightarrow \mathbb{H}_F(a, b)$. -/
theorem prop_2_1_quadratic_splits_iff_nonempty_algHom {F K : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] (hK : Module.finrank F K = 2) (a b : Fˣ) :
    TauCeti.Algebra.IsSplittingField F ℍ[F, (a : F), (b : F)] K ↔
      Nonempty (K →ₐ[F] ℍ[F, (a : F), (b : F)]) := by
  have hdeg : TauCeti.Algebra.deg F ℍ[F, (a : F), (b : F)] = 2 :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq
      (by simpa using QuaternionAlgebra.finrank_eq_four (a : F) 0 (b : F))
  refine ⟨fun hsplit ↦ ?_, fun ⟨f⟩ ↦
    TauCeti.Algebra.isSplittingField_of_finrank_eq_deg f (hK.trans hdeg.symm)⟩
  let _ : Algebra.IsQuadraticExtension F K := { finrank_eq_two' := hK }
  obtain ⟨c₁, c₂, ⟨e₀⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := F) (A := K)
  let c : F := QuadraticAlgebra.discr c₁ c₂
  let e : K ≃ₐ[F] QuadraticAlgebra F c 0 := e₀.trans (QuadraticAlgebra.algEquivDiscrZero c₁ c₂)
  suffices hq : ∃ q : ℍ[F, (a : F), (b : F)], q * q = c • 1 + (0 : F) • q by
    obtain ⟨q, hq⟩ := hq; exact ⟨(QuadraticAlgebra.lift ⟨q, hq⟩).comp e.toAlgHom⟩
  by_cases hFsplit : Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)
  · obtain ⟨φ⟩ := hFsplit
    let M : Matrix (Fin 2) (Fin 2) F := !![0, c; 1, 0]
    have hM : M * M = algebraMap F (Matrix (Fin 2) (Fin 2) F) c := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal]
    refine ⟨φ.symm M, ?_⟩
    rw [← map_mul, hM, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
  · have hno : ∀ x y : F, (b : F) ≠ x ^ 2 - (a : F) * y ^ 2 := fun x y hxy ↦
      hFsplit ((TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
        (a := a) (b := b)).mpr ⟨x, y, hxy⟩)
    have hKmat := (quat_isSplittingField_iff_nonempty_algEquiv_matrix a b).mp hsplit
    have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
    let _ : Invertible (2 : K) := invertibleOfNonzero ((map_ofNat (algebraMap F K) 2) ▸
      (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr h2ne)
    let aK : Kˣ := Units.map (algebraMap F K).toMonoidHom a
    let bK : Kˣ := Units.map (algebraMap F K).toMonoidHom b
    obtain ⟨u, v, huv⟩ :=
      (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
        (a := aK) (b := bK)).mp hKmat
    let u' : QuadraticAlgebra F c 0 := e u; let v' : QuadraticAlgebra F c 0 := e v
    have huv' : algebraMap F (QuadraticAlgebra F c 0) (b : F) =
        u' ^ 2 - algebraMap F (QuadraticAlgebra F c 0) (a : F) * v' ^ 2 := by
      simpa [u', v', aK, bK] using congrArg e huv
    let r₀ : F := u'.re; let r₁ : F := u'.im; let s₀ : F := v'.re; let s₁ : F := v'.im
    have hre : (r₀ ^ 2 + c * r₁ ^ 2) - (a : F) * (s₀ ^ 2 + c * s₁ ^ 2) = (b : F) := by
      have h := congrArg QuadraticAlgebra.re huv'.symm; simp [pow_two] at h; linear_combination h
    have him : r₀ * r₁ - (a : F) * s₀ * s₁ = 0 := by
      have h' : (u' ^ 2 - algebraMap F (QuadraticAlgebra F c 0) (a : F) * v' ^ 2).im = 0 :=
        congrArg QuadraticAlgebra.im huv'.symm
      have hexp : (u' ^ 2 - algebraMap F (QuadraticAlgebra F c 0) (a : F) * v' ^ 2).im =
          2 * (r₀ * r₁ - (a : F) * (s₀ * s₁)) := by simp [r₀, r₁, s₀, s₁, pow_two]; ring
      linear_combination (mul_eq_zero.mp (hexp ▸ h')).resolve_left h2ne
    let D : F := r₁ ^ 2 - (a : F) * s₁ ^ 2
    have hD : D ≠ 0 := fun hD0 ↦ by
      by_cases hs₁ : s₁ = 0
      · have hr₁ : r₁ = 0 := by
          have : r₁ ^ 2 = 0 := by simpa [D, hs₁] using hD0
          exact eq_zero_of_pow_eq_zero this
        exact hno r₀ s₀ (by rw [hr₁, hs₁] at hre; linear_combination -hre)
      · have ht_sq : (r₁ / s₁) ^ 2 = (a : F) := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hs₁)]; linear_combination hD0
        have hr₁ : r₁ ≠ 0 := fun h0 ↦
          a.ne_zero (by rw [h0, zero_div, zero_pow two_ne_zero] at ht_sq; exact ht_sq.symm)
        exact hno (((b : F) + 1) / 2) (((b : F) - 1) / (2 * (r₁ / s₁)))
          (by rw [← ht_sq]; field_simp [h2ne, hs₁, hr₁]; ring)
    refine ⟨⟨0, (r₀ * s₁ - s₀ * r₁) / D, r₁ / D, s₁ / D⟩, ?_⟩
    have hxyz : (a : F) * ((r₀ * s₁ - s₀ * r₁) / D) ^ 2 + (b : F) * (r₁ / D) ^ 2 -
        (a : F) * (b : F) * (s₁ / D) ^ 2 = c := by
      field_simp [hD]; dsimp only [D]
      linear_combination (r₀ * r₁ - (a : F) * s₀ * s₁) * him -
        (r₁ ^ 2 - (a : F) * s₁ ^ 2) * hre
    ext <;> first | simpa [pow_two, mul_assoc] using hxyz | (simp; ring)

/-- Number-field specialization of quadratic splitting: for a number field $F$, a field extension
$K / F$ with $[K : F] = 2$, and $a, b \in F^\times$, $K$ splits $\mathbb{H}_F(a, b)$ (equivalently
$\mathbb{H}_K(a, b) \simeq_K M_2(K)$) if and only if there exists an $F$-embedding
$K \hookrightarrow \mathbb{H}_F(a, b)$. -/
theorem prop_2_1_numberField {F K : Type*} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : Module.finrank F K = 2) (a b : Fˣ) :
    (TauCeti.Algebra.IsSplittingField F ℍ[F, (a : F), (b : F)] K ↔
      Nonempty (K →ₐ[F] ℍ[F, (a : F), (b : F)])) ∧
    (Nonempty (ℍ[K, algebraMap F K (a : F), algebraMap F K (b : F)] ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) K) ↔
      Nonempty (K →ₐ[F] ℍ[F, (a : F), (b : F)])) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  have h1 := prop_2_1_quadratic_splits_iff_nonempty_algHom hK a b
  exact ⟨h1, (quat_isSplittingField_iff_nonempty_algEquiv_matrix a b).symm.trans h1⟩

/-! ### Local ramification, place splitting, and local-global quadratic embedding criterion -/

/-- A finite prime $v$ of a number field $F$ ramifies in $\mathbb{H}_F(a, b)$ when the local
Brauer class of $\mathbb{H}_F(a, b)$ over $F_v$ is nontrivial. -/
def QuatRamifiesAtFinite (F : Type) [Field F] [NumberField F] (a b : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  TauCeti.BrauerGroup.baseChange F (v.adicCompletion F)
    (TauCeti.BrauerGroup.quaternionClass a b) ≠ 1

/-- Unfolding equivalence for `QuatRamifiesAtFinite`. -/
@[simp] theorem quatRamifiesAtFinite_iff (F : Type) [Field F] [NumberField F] (a b : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    QuatRamifiesAtFinite F a b v ↔
      TauCeti.BrauerGroup.baseChange F (v.adicCompletion F)
        (TauCeti.BrauerGroup.quaternionClass a b) ≠ 1 := Iff.rfl

/-- An archimedean place $v$ of a field $F$ (with $2$ invertible) ramifies in $\mathbb{H}_F(a, b)$
when the local Brauer class of $\mathbb{H}_F(a, b)$ over $F_v$ is nontrivial. -/
def QuatRamifiesAtInfinite (F : Type) [Field F] [Invertible (2 : F)] (a b : Fˣ)
    (v : InfinitePlace F) : Prop :=
  TauCeti.BrauerGroup.baseChange F v.Completion
    (TauCeti.BrauerGroup.quaternionClass a b) ≠ 1

/-- Unfolding equivalence for `QuatRamifiesAtInfinite`. -/
@[simp] theorem quatRamifiesAtInfinite_iff (F : Type) [Field F] [Invertible (2 : F)] (a b : Fˣ)
    (v : InfinitePlace F) :
    QuatRamifiesAtInfinite F a b v ↔
      TauCeti.BrauerGroup.baseChange F v.Completion
        (TauCeti.BrauerGroup.quaternionClass a b) ≠ 1 := Iff.rfl

/-- A finite place $v$ of $F$ splits in $K / F$ if there exists a finite place $w$ of $K$ lying
over $v$ with local degree $[K_w : F_v] = 1$. -/
def FinitePlaceSplitsIn (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (w : HeightOneSpectrum (𝓞 K)) (_ : w.asIdeal.LiesOver v.asIdeal),
    Module.finrank (v.adicCompletion F) (w.adicCompletion K) = 1

/-- Unfolding equivalence for `FinitePlaceSplitsIn`. -/
@[simp] theorem finitePlaceSplitsIn_iff (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] (v : HeightOneSpectrum (𝓞 F)) :
    FinitePlaceSplitsIn F K v ↔
      ∃ (w : HeightOneSpectrum (𝓞 K)) (_ : w.asIdeal.LiesOver v.asIdeal),
        Module.finrank (v.adicCompletion F) (w.adicCompletion K) = 1 := Iff.rfl

/-- An archimedean place $v$ of $F$ splits in $K / F$ if $v$ is real and admits a real place $w$
of $K$ lying over $v$. -/
def InfinitePlaceSplitsIn (F K : Type) [Field F] [Field K] [Algebra F K]
    (v : InfinitePlace F) : Prop :=
  v.IsReal ∧ ∃ w : InfinitePlace K, w.LiesOver v ∧ w.IsReal

/-- Unfolding equivalence for `InfinitePlaceSplitsIn`. -/
@[simp] theorem infinitePlaceSplitsIn_iff (F K : Type) [Field F] [Field K] [Algebra F K]
    (v : InfinitePlace F) :
    InfinitePlaceSplitsIn F K v ↔
      v.IsReal ∧ ∃ w : InfinitePlace K, w.LiesOver v ∧ w.IsReal := Iff.rfl

/-- For a quadratic extension $K / F$ of number fields ($[K : F] = 2$), a finite prime $v$ of $F$
has a prime above it of local degree $1$ if and only if there are exactly $2$ prime ideals of
$\mathcal{O}_K$ lying over $v$. -/
theorem finitePlaceSplitsIn_iff_ncard_primesOver_eq_two {F K : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (hK : Module.finrank F K = 2)
    (v : HeightOneSpectrum (𝓞 F)) :
    FinitePlaceSplitsIn F K v ↔ (v.asIdeal.primesOver (𝓞 K)).ncard = 2 := by
  classical
  let ι := {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : ∑ w : ι, Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) = 2 :=
    (v.sum_finrank_adicCompletion_of_finite (K := F) (B := 𝓞 K) (L := K)).trans hK
  have hpos : ∀ w : ι, 1 ≤ Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) :=
    fun _ ↦ Module.finrank_pos
  have hcard_eq : (v.asIdeal.primesOver (𝓞 K)).ncard = Fintype.card ι := by
    rw [← Nat.card_coe_set_eq,
      ← Nat.card_congr (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v),
      Nat.card_eq_fintype_card]
  rw [hcard_eq]
  refine ⟨fun ⟨w₀, hw₀, hd₀⟩ ↦ ?_, fun hcard2 ↦ ?_⟩
  · let u₀ : ι := ⟨w₀, hw₀⟩
    have hcard_le : Fintype.card ι ≤ 2 := by
      calc Fintype.card ι = ∑ _w : ι, 1 := by simp
        _ ≤ ∑ w : ι, Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) :=
          Finset.sum_le_sum fun w _ ↦ hpos w
        _ = 2 := hsum
    have hcard_ne_one : Fintype.card ι ≠ 1 := fun h1 ↦ by
      have huniq : ∀ w : ι, w = u₀ := fun w ↦ Fintype.card_le_one_iff.mp h1.le w u₀
      have hsum1 : ∑ w : ι, Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) = 1 := by
        rw [Finset.sum_eq_single u₀ (fun w _ hw ↦ absurd (huniq w) hw) (by simp)]; exact hd₀
      omega
    have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨u₀⟩
    omega
  · by_contra hnot
    have hge2 : ∀ w : ι, 2 ≤ Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) :=
      fun w ↦ by
        have : Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) ≠ 1 :=
          fun h1 ↦ hnot ⟨w.1, w.2, h1⟩
        have := hpos w; omega
    have h4 : 4 ≤ ∑ w : ι, Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) := by
      calc 4 = Fintype.card ι * 2 := by omega
        _ = ∑ _w : ι, 2 := by simp
        _ ≤ ∑ w : ι, Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) :=
          Finset.sum_le_sum fun w _ ↦ hge2 w
    omega

private theorem forall_two_dvd_finrank_iff_not_finitePlaceSplitsIn {F K : Type} [Field F]
    [NumberField F] [Field K] [NumberField K] [Algebra F K] (hK : Module.finrank F K = 2)
    (v : HeightOneSpectrum (𝓞 F)) :
    (∀ (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal],
      2 ∣ Module.finrank (v.adicCompletion F) (w.adicCompletion K)) ↔
      ¬ FinitePlaceSplitsIn F K v := by
  classical
  let ι := {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : ∑ w : ι, Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) = 2 :=
    (v.sum_finrank_adicCompletion_of_finite (K := F) (B := 𝓞 K) (L := K)).trans hK
  refine ⟨fun hdvd ⟨w, hw, h1⟩ ↦ by have h2 : 2 ∣ 1 := h1 ▸ @hdvd w hw; omega, fun hnot w hw ↦ ?_⟩
  have hpos : 1 ≤ Module.finrank (v.adicCompletion F) (w.adicCompletion K) := Module.finrank_pos
  have hle2 : Module.finrank (v.adicCompletion F) (w.adicCompletion K) ≤ 2 :=
    (Finset.single_le_sum
      (f := fun z : ι ↦ Module.finrank (v.adicCompletion F) (z.1.adicCompletion K))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨w, hw⟩ : ι))).trans hsum.le
  have hne1 : Module.finrank (v.adicCompletion F) (w.adicCompletion K) ≠ 1 :=
    fun h1 ↦ hnot ⟨w, hw, h1⟩
  rw [show Module.finrank (v.adicCompletion F) (w.adicCompletion K) = 2 by omega]

/-- **Local-global quadratic embedding theorem**: for an extension $K / F$ of number fields with
$[K : F] = 2$ and $a, b \in F^\times$, there exists an $F$-embedding
$K \hookrightarrow \mathbb{H}_F(a, b)$ if and only if neither any finite prime of $F$ nor any
archimedean place of $F$ that ramifies in $\mathbb{H}_F(a, b)$ splits in $K$. -/
theorem thm_2_1_quadratic_embedding_iff_no_ramified_place_splits {F K : Type} [Field F]
    [NumberField F] [Field K] [NumberField K] [Algebra F K] (hK : Module.finrank F K = 2)
    (a b : Fˣ) :
    Nonempty (K →ₐ[F] ℍ[F, (a : F), (b : F)]) ↔
      (∀ v : HeightOneSpectrum (𝓞 F),
        QuatRamifiesAtFinite F a b v → ¬ FinitePlaceSplitsIn F K v) ∧
      (∀ v : InfinitePlace F,
        QuatRamifiesAtInfinite F a b v → ¬ InfinitePlaceSplitsIn F K v) := by
  rw [← (prop_2_1_numberField hK a b).2]
  have hbc : TauCeti.BrauerGroup.baseChange F K (TauCeti.BrauerGroup.quaternionClass a b) = 1 ↔
      Nonempty (ℍ[K, algebraMap F K (a : F), algebraMap F K (b : F)] ≃ₐ[K]
        Matrix (Fin 2) (Fin 2) K) := by
    rw [TauCeti.BrauerGroup.baseChange_quaternionClass,
      TauCeti.BrauerGroup.quaternionClass_eq_one_iff]; rfl
  rw [← hbc, TauCeti.BrauerGroup.baseChange_eq_one_iff_forall_places F K]
  refine and_congr (forall_congr' fun v ↦ ?_) ?_
  · let xv := TauCeti.BrauerGroup.baseChange F (v.adicCompletion F)
      (TauCeti.BrauerGroup.quaternionClass a b)
    have hxv_sq : xv ^ 2 = 1 := by
      rw [← map_pow, TauCeti.BrauerGroup.quaternionClass_sq, map_one]
    by_cases hram : xv = 1
    · simp only [quatRamifiesAtFinite_iff, xv, hram, ne_eq, not_true_eq_false, false_implies,
        iff_true]
      intro w _
      rw [TauCeti.BrauerGroup.index_eq_orderOf_of_isNonarchimedeanLocalField, orderOf_one]
      exact one_dvd _
    · have hind2 : PaperLib.BrauerGroup.index xv = 2 :=
        (TauCeti.BrauerGroup.index_eq_orderOf_of_isNonarchimedeanLocalField _ xv).trans
          (orderOf_eq_prime hxv_sq hram)
      simp only [quatRamifiesAtFinite_iff, xv, hram, ne_eq, not_false_eq_true, true_implies,
        hind2]
      exact forall_two_dvd_finrank_iff_not_finitePlaceSplitsIn hK v
  · refine ⟨fun hinf v hram ⟨hv_real, w, hw_over, hw_real⟩ ↦ ?_,
      fun hinf v w _ hv_real hne0 ↦ ?_⟩
    · let _ : w.LiesOver v := hw_over
      have hne0 : TauCeti.BrauerGroup.infiniteInvAt F v
          (Additive.ofMul (TauCeti.BrauerGroup.quaternionClass a b)) ≠ 0 := by
        rwa [ne_eq, TauCeti.BrauerGroup.infiniteInvAt_ofMul_eq_zero_iff]
      exact InfinitePlace.not_isReal_iff_isComplex.mpr (hinf v w hv_real hne0) hw_real
    · have hram : QuatRamifiesAtInfinite F a b v := by
        rwa [quatRamifiesAtInfinite_iff, ne_eq,
          ← TauCeti.BrauerGroup.infiniteInvAt_ofMul_eq_zero_iff]
      exact InfinitePlace.not_isReal_iff_isComplex.mp
        (fun hw_real ↦ hinf v hram ⟨hv_real, w, inferInstance, hw_real⟩)

/-! ### Counterexample to omitting archimedean places in the quadratic embedding criterion -/

/-- The rational number $2$ is not a square in $\mathbb{Q}$. -/
local instance instFactNotIsSquareTwoRat : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨by
    have h2 := Rat.isSquare_intCast_iff.not.mpr
      (Prime.not_isSquare (Nat.prime_iff_prime_int.mp Nat.prime_two))
    simpa using h2⟩

/-- Restricting the local-global quadratic embedding criterion to finite primes alone is false:
for $F = \mathbb{Q}$, $K = \mathbb{Q}(\sqrt{2})$ (`QuadraticAlgebra ℚ 2 0`), and Hamilton's
quaternions $\mathbb{H}_{\mathbb{Q}}(-1, -1)$, every finite prime of $\mathbb{Q}$ that ramifies in
$\mathbb{H}_{\mathbb{Q}}(-1, -1)$ fails to split in $\mathbb{Q}(\sqrt{2})$, yet
$\mathbb{Q}(\sqrt{2})$ admits no $\mathbb{Q}$-algebra embedding into
$\mathbb{H}_{\mathbb{Q}}(-1, -1)$ (because the real place of $\mathbb{Q}$ ramifies in
$\mathbb{H}_{\mathbb{Q}}(-1, -1)$ and splits in $\mathbb{Q}(\sqrt{2})$). -/
theorem erratum_thm_2_1_infinite_place_necessary :
    Module.finrank ℚ (QuadraticAlgebra ℚ (2 : ℚ) 0) = 2 ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        QuatRamifiesAtFinite ℚ (-1 : ℚˣ) (-1 : ℚˣ) v →
          ¬ FinitePlaceSplitsIn ℚ (QuadraticAlgebra ℚ (2 : ℚ) 0) v) ∧
      ¬ Nonempty (QuadraticAlgebra ℚ (2 : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)]) ∧
      ∃ v : InfinitePlace ℚ,
        QuatRamifiesAtInfinite ℚ (-1 : ℚˣ) (-1 : ℚˣ) v ∧
          InfinitePlaceSplitsIn ℚ (QuadraticAlgebra ℚ (2 : ℚ) 0) v := by
  let K := QuadraticAlgebra ℚ (2 : ℚ) 0
  have hfin : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (2 : ℚ) 0
  have hω2 : (QuadraticAlgebra.omega : K) * QuadraticAlgebra.omega = algebraMap ℚ K 2 := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hno_emb : ¬ Nonempty (K →ₐ[ℚ] ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)]) := by
    rintro ⟨f⟩
    let q : ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)] := f QuadraticAlgebra.omega
    have hq_sq : q * q = algebraMap ℚ ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)] 2 := by
      dsimp only [q]; rw [← map_mul, hω2, AlgHom.commutes]
    have hre : q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 = 2 := by
      simpa [pow_two] using congrArg QuaternionAlgebra.re hq_sq
    have him : q.re * q.imI = 0 ∧ q.re * q.imJ = 0 ∧ q.re * q.imK = 0 :=
      ⟨by have h := congrArg QuaternionAlgebra.imI hq_sq; simp at h; linarith,
       by have h := congrArg QuaternionAlgebra.imJ hq_sq; simp at h; linarith,
       by have h := congrArg QuaternionAlgebra.imK hq_sq; simp at h; linarith⟩
    by_cases hre0 : q.re = 0
    · nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    · exact (Fact.out : ¬ IsSquare (2 : ℚ)) ⟨q.re, by
        nlinarith [(mul_eq_zero.mp him.1).resolve_left hre0,
          (mul_eq_zero.mp him.2.1).resolve_left hre0,
          (mul_eq_zero.mp him.2.2).resolve_left hre0]⟩
  have hfin_places : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      QuatRamifiesAtFinite ℚ (-1 : ℚˣ) (-1 : ℚˣ) v → ¬ FinitePlaceSplitsIn ℚ K v := by
    intro v hram
    let _ : Algebra ℚ (v.adicCompletion ℚ) :=
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
    obtain ⟨p, hp_def⟩ : ∃ p : Nat.Primes, Rat.HeightOneSpectrum.primesEquiv v = p := ⟨_, rfl⟩
    let _ : Fact (p : ℕ).Prime := ⟨p.prop⟩
    let ePadic : v.adicCompletion ℚ ≃+* ℚ_[p] :=
      hp_def ▸ (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
    by_cases hp2 : (p : ℕ) = 2
    · rintro ⟨w, hw, hd1⟩
      let _ : w.asIdeal.LiesOver v.asIdeal := hw
      have hinj :
          Function.Injective (Algebra.linearMap (v.adicCompletion ℚ) (w.adicCompletion K)) :=
        RingHom.injective (algebraMap (v.adicCompletion ℚ) (w.adicCompletion K))
      have hsurj :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd1])).mp hinj
      obtain ⟨β, hβ⟩ := hsurj (algebraMap K (w.adicCompletion K) QuadraticAlgebra.omega)
      rw [Algebra.linearMap_apply] at hβ
      have hβ_sq : β ^ 2 = (2 : v.adicCompletion ℚ) := hinj <| by
        rw [Algebra.linearMap_apply, Algebra.linearMap_apply, map_pow, hβ, pow_two, ← map_mul,
          hω2, map_ofNat, map_ofNat, map_ofNat]
      have hp_sq : IsSquare (2 : ℚ_[p]) :=
        ⟨ePadic β, by rw [← pow_two, ← map_pow, hβ_sq, map_ofNat]⟩
      have hnot_sq2 : ¬ IsSquare (2 : ℚ_[2]) :=
        Padic.not_isSquare_intCast_of_not_isSquare_zmod (p := 2) (a := 2) (k := 2) (by decide)
      rcases p with ⟨pval, hp_prime⟩; dsimp at hp2; subst hp2; exact hnot_sq2 hp_sq
    · intro _; apply hram
      have hhilb_comp : TauCeti.hilbertSymbol (-1 : (v.adicCompletion ℚ)ˣ)
          (-1 : (v.adicCompletion ℚ)ˣ) = 1 := by
        rw [← TauCeti.hilbertSymbol_units_map_ringEquiv ePadic]
        simpa using TauCeti.hilbertSymbol_units_map_eq_one
          (R := 𝒪[ℚ_[p]]) (K := ℚ_[p]) (Padic.isUnit_two_integerRing hp2) (-1) (-1)
      have hmat := (TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix
        (-1 : (v.adicCompletion ℚ)ˣ) (-1 : (v.adicCompletion ℚ)ˣ)).mp hhilb_comp
      rw [TauCeti.BrauerGroup.baseChange_quaternionClass,
        show Units.map _ (-1 : ℚˣ) = (-1 : (v.adicCompletion ℚ)ˣ) by ext; simp]
      exact (TauCeti.BrauerGroup.quaternionClass_eq_one_iff _ _).mpr hmat
  refine ⟨hfin, hfin_places, hno_emb, ?_⟩
  by_contra! hno_inf
  exact hno_emb ((thm_2_1_quadratic_embedding_iff_no_ramified_place_splits hfin (-1) (-1)).mpr
    ⟨hfin_places, hno_inf⟩)

end Papers.arxiv_1511_07509
