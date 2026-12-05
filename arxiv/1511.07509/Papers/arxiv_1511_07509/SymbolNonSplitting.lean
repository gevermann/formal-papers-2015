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
public import PaperLib.NumberTheory.NumberField.KummerDiscriminant
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Teichmuller

/-!
# Non-Split Symbol Algebras of Degree $n$ over $p$-adic and Cyclotomic Fields

This module formalizes Section 4 of Diana Savin, *"About split quaternion algebras over quadratic
fields and symbol algebras of degree $n$"*, `arXiv:1511.07509`, constructing non-split cyclic
symbol algebras of degree $n \ge 3$ over $\mathbb{Q}_p$ and over $K = \mathbb{Q}(\xi)$ when
$p \equiv 1 \pmod n$, together with the counterexamples of Remark 4.1. All declarations are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsNonPowerResidue`, `isNonPowerResidue_iff`, `isNonPowerResidue_iff_forall_prime`,
  `erratum_thm_4_1_literal_vacuous`: non-power-residue predicate for divisors $l > 1$ of $n$ and
  refutation of unguarded $l = 1$ quantification.
* `zmod_pow_not_surjective`, `thm_4_1_exists_alpha`, `zmod_X_pow_sub_C_irreducible`:
  non-surjectivity of $x \mapsto x^n$ on $\mathbb{F}_p^\times$, existence of $\alpha$, and
  irreducibility and degree-$n$ cyclicity of $X^n - \overline{\alpha}$ over $\mathbb{F}_p$.
* `exists_isPrimitiveRoot_padic`, `exists_algHom_cyclotomicField_padic`: primitive $n$-th roots
  of unity in $\mathbb{Q}_p$ for $n \mid p - 1$ and embeddings $K \hookrightarrow \mathbb{Q}_p$.
* `padic_kummer_unramified_and_not_mem_normGroup`: unramifiedness, inertia degree $f = n$, and
  $p^d \notin N_{L/\mathbb{Q}_p}(L^\times)$ for $1 \le d < n$ in
  $L = \mathbb{Q}_p(\sqrt[n]{\alpha})$.
* `thm_4_1_i`, `thm_4_1_ii`, `thm_4_1`, `thm_4_1_witness_three_seven`,
  `thm_4_1_witness_four_five`: non-splitting of $(\alpha, p)_{K, \xi}$ over $\mathbb{Q}_p$ and
  over $K = \mathbb{Q}(\xi)$, with concrete degree-$3$ and degree-$4$ witnesses.
* `remark_4_1_mod7_example`, `remark_4_1_four_dichotomy_fails`,
  `remark_4_1_composite_dichotomy_fails`, `remark_4_1_dichotomy_iff_prime`: worked $(7, 6, 2)$
  factorization over $\mathbb{F}_7$ and composite-degree dichotomy failure.

## Source correspondence

* Section 4, Theorem 4.1 (`main.tex`, lines 211--243):
  `IsNonPowerResidue`, `erratum_thm_4_1_literal_vacuous`, `zmod_pow_not_surjective`,
  `thm_4_1_exists_alpha`, `zmod_X_pow_sub_C_irreducible`, `exists_isPrimitiveRoot_padic`,
  `exists_algHom_cyclotomicField_padic`, `padic_kummer_unramified_and_not_mem_normGroup`,
  `thm_4_1_i`, `thm_4_1_ii`, `thm_4_1`, `thm_4_1_witness_three_seven`,
  `thm_4_1_witness_four_five`.
* Section 4, Remark 4.1 (`main.tex`, lines 246--258):
  `remark_4_1_mod7_example`, `remark_4_1_four_dichotomy_fails`,
  `remark_4_1_composite_dichotomy_fails`, `remark_4_1_dichotomy_iff_prime`.

## Formalization notes

* In Theorem 4.1 (lines 215--216, 230) and Remark 4.1 (lines 251--252), the source omits $l > 1$
  in $\forall l \mid n$. For $l = 1$ we have $1 \mid n$ and $x^1 = x$, refuted in
  `erratum_thm_4_1_literal_vacuous`. `IsNonPowerResidue` includes $1 < l$.
-/

public section

namespace Papers.arxiv_1511_07509

open Polynomial IntermediateField ValuativeRel IsNonarchimedeanLocalField
open scoped TensorProduct

/-! ### 1. Non-power-residue predicate and literal-quantifier discrepancy -/

/-- An integer $\alpha$ is a **non-power-residue** modulo $p$ for nontrivial divisors of $n$ if
$p \nmid \alpha$ and $\overline{\alpha} \in \mathbb{Z}/p\mathbb{Z}$ is not an $l$-th power in
$\mathbb{Z}/p\mathbb{Z}$ for any divisor $l \mid n$ with $1 < l$. -/
def IsNonPowerResidue (p n : ℕ) (α : ℤ) : Prop :=
  ¬ (p : ℤ) ∣ α ∧ ∀ l : ℕ, 1 < l → l ∣ n → ∀ x : ZMod p, x ^ l ≠ (α : ZMod p)

/-- Unfolding equivalence for `IsNonPowerResidue`. -/
@[simp, grind =]
theorem isNonPowerResidue_iff (p n : ℕ) (α : ℤ) :
    IsNonPowerResidue p n α ↔
      ¬ (p : ℤ) ∣ α ∧ ∀ l : ℕ, 1 < l → l ∣ n → ∀ x : ZMod p, x ^ l ≠ (α : ZMod p) := Iff.rfl

/-- Characterization of `IsNonPowerResidue p n α` in terms of prime divisors $q \mid n$. -/
theorem isNonPowerResidue_iff_forall_prime (p n : ℕ) (α : ℤ) :
    IsNonPowerResidue p n α ↔
      ¬ (p : ℤ) ∣ α ∧ ∀ q : ℕ, q.Prime → q ∣ n → ∀ x : ZMod p, x ^ q ≠ (α : ZMod p) := by
  rw [isNonPowerResidue_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq hqn ↦ h q hq.one_lt hqn, fun h l hl hln x hx ↦ ?_⟩
  have hql : l.minFac ∣ l := Nat.minFac_dvd l
  refine h l.minFac (Nat.minFac_prime (by omega)) (hql.trans hln) (x ^ (l / l.minFac)) ?_
  rw [← pow_mul, Nat.div_mul_cancel hql, hx]

/-- Any integer satisfying `IsNonPowerResidue p n α` casts to a nonzero element in any
$\mathbb{Q}$-algebra field $K$. -/
theorem intCast_ne_zero_of_isNonPowerResidue {p n : ℕ} {α : ℤ} (hα : IsNonPowerResidue p n α)
    (K : Type*) [Field K] [Algebra ℚ K] : (α : K) ≠ 0 := by
  rw [← map_intCast (algebraMap ℚ K) α]
  exact (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr
    (Int.cast_ne_zero.mpr fun h0 ↦ hα.1 (h0 ▸ dvd_zero _))

private lemma natPrime_cast_ne_zero {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ K] :
    (p : K) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ K) p]
  exact (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Without the guard $1 < l$, the condition
$\forall l \mid n,\ \forall x \in \mathbb{Z}/p\mathbb{Z},\ x^l \ne \overline{\alpha}$ is false
for every $p, n \in \mathbb{N}$ and $\alpha \in \mathbb{Z}$, witnessed at $l = 1$. -/
theorem erratum_thm_4_1_literal_vacuous (p n : ℕ) (α : ℤ) :
    ¬ (∀ l : ℕ, l ∣ n → ∀ x : ZMod p, x ^ l ≠ (α : ZMod p)) := fun h ↦
  h 1 (one_dvd n) (α : ZMod p) (pow_one _)

/-! ### 2. Finite-field power map, existence of $\alpha$, and irreducibility mod $p$ -/

private lemma dvd_pred_of_modEq_one {p n : ℕ} [Fact p.Prime] (hmod : p ≡ 1 [MOD n]) :
    n ∣ p - 1 := (Nat.modEq_iff_dvd' (Fact.out : p.Prime).pos).mp hmod.symm

private lemma exists_generator_zmod_units (p : ℕ) [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime)] at hg
  exact ⟨g, hg⟩

private lemma exists_isPrimitiveRoot_zmod {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hdvd : n ∣ p - 1) : ∃ ζ₀ : ZMod p, IsPrimitiveRoot ζ₀ n := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨g, hg⟩ := exists_generator_zmod_units p
  have hη : IsPrimitiveRoot g (p - 1) := (IsPrimitiveRoot.iff_def g (p - 1)).mpr
    ⟨hg ▸ pow_orderOf_eq_one g, fun l hl ↦ hg ▸ orderOf_dvd_of_pow_eq_one hl⟩
  have hk0 : (p - 1) / n ≠ 0 :=
    Nat.ne_zero_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega))
  have hζu := hη.pow_of_dvd hk0 (Nat.div_dvd_of_dvd hdvd)
  rw [Nat.div_div_self hdvd (by omega)] at hζu
  exact ⟨((g ^ ((p - 1) / n) : (ZMod p)ˣ) : ZMod p), IsPrimitiveRoot.coe_units_iff.mpr hζu⟩

/-- For $n \ge 3$ and a prime $p \equiv 1 \pmod n$, the $n$-th power map $x \mapsto x^n$ on
$(\mathbb{Z}/p\mathbb{Z})^\times$ has nontrivial kernel and hence is not surjective. -/
theorem zmod_pow_not_surjective {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hmod : p ≡ 1 [MOD n]) :
    ¬ Function.Surjective (fun x : (ZMod p)ˣ ↦ x ^ n) := by
  have hdvd : n ∣ p - 1 := dvd_pred_of_modEq_one hmod
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨g, hg⟩ := exists_generator_zmod_units p
  let k : ℕ := (p - 1) / n
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hk_lt : k < p - 1 := Nat.div_lt_self (by omega) (by omega)
  have hgk_ne : g ^ k ≠ 1 := fun h1 ↦
    absurd (Nat.le_of_dvd hk_pos (hg ▸ orderOf_dvd_of_pow_eq_one h1)) hk_lt.not_ge
  have hgk_pow : (g ^ k) ^ n = 1 ^ n := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, ← hg, pow_orderOf_eq_one, one_pow]
  exact fun hsurj ↦ hgk_ne (Finite.injective_iff_surjective.mpr hsurj hgk_pow)

/-- For any prime $p \equiv 1 \pmod n$, there exists an integer $\alpha$ satisfying
`IsNonPowerResidue p n α`. -/
theorem thm_4_1_exists_alpha {p n : ℕ} [Fact p.Prime] (hmod : p ≡ 1 [MOD n]) :
    ∃ α : ℤ, IsNonPowerResidue p n α := by
  have hdvd : n ∣ p - 1 := dvd_pred_of_modEq_one hmod
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨g, hg⟩ := exists_generator_zmod_units p
  let α : ℤ := ((g : ZMod p).val : ℤ)
  have hcast : (α : ZMod p) = (g : ZMod p) := by simp [α]
  refine ⟨α, by rw [← CharP.intCast_eq_zero_iff (ZMod p) p, hcast]; exact Units.ne_zero g,
    fun l hl hln x hx ↦ ?_⟩
  have hlp : l ∣ p - 1 := hln.trans hdvd
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), hcast] at hx; exact Units.ne_zero g hx.symm
  let u : (ZMod p)ˣ := Units.mk0 x hx0
  have hu : u ^ l = g := Units.ext (by simpa [u, hcast] using hx)
  let m : ℕ := (p - 1) / l
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hlp) (by omega)
  have hm_lt : m < p - 1 := Nat.div_lt_self (by omega) hl
  have hgm : g ^ m = 1 := by
    rw [← hu, ← pow_mul, Nat.mul_div_cancel' hlp,
      ← Nat.totient_prime (Fact.out : p.Prime), ← ZMod.card_units_eq_totient, pow_card_eq_one]
  exact absurd (Nat.le_of_dvd hm_pos (hg ▸ orderOf_dvd_of_pow_eq_one hgm)) hm_lt.not_ge

private lemma splittingField_X_pow_sub_C_kummer {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (hunit : IsUnit (n : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ n) {a : Fˣ}
    (hnopow : ∀ q : ℕ, q.Prime → q ∣ n → ∀ c : F, c ^ q ≠ (a : F)) :
    let E := Polynomial.SplittingField (X ^ n - C (a : F))
    Irreducible (X ^ n - C (a : F)) ∧ IsGalois F E ∧ IsCyclic (E ≃ₐ[F] E) ∧
      Module.finrank F E = n ∧ ∃ s : E, s ^ n = algebraMap F E (a : F) ∧ F⟮s⟯ = ⊤ := by
  intro E; have _ : NeZero n := ⟨by omega⟩
  have hord := (NumberField.orderOf_quot_pow_eq_iff_forall_prime_pow_ne hn hζ a).mpr hnopow
  have hirr := NumberField.X_pow_sub_C_irreducible_of_orderOf_quot_pow_eq hn hζ hord
  have hgal : IsGalois F E := IsGalois.of_separable_splitting_field
    (Polynomial.separable_X_pow_sub_C (a : F) hunit.ne_zero a.ne_zero)
  let s : E := rootOfSplitsXPowSubC (by omega : 0 < n) (a : F) E
  have hs : s ^ n = algebraMap F E (a : F) := rootOfSplitsXPowSubC_pow (a : F) E
  have hs0 : s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega), eq_comm, map_eq_zero] at hs; exact a.ne_zero hs
  have hpoly_ne : (X ^ n - C (a : F)) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) (a : F)
  have hgen : F⟮s⟯ = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic s),
      ← Polynomial.IsSplittingField.adjoin_rootSet E (X ^ n - C (a : F))]
    refine le_antisymm (Algebra.adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
      Algebra.subset_adjoin ((Polynomial.mem_rootSet_of_ne hpoly_ne).mpr (by simp [hs]))) ?_
    rw [Algebra.adjoin_le_iff]; intro x hx
    have hx_pow : x ^ n = algebraMap F E (a : F) := by
      simpa [sub_eq_zero] using (Polynomial.mem_rootSet_of_ne hpoly_ne).mp hx
    have hdiv_pow : (x / s) ^ n = 1 := by
      rw [div_pow, hx_pow, hs,
        div_self ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr a.ne_zero)]
    obtain ⟨i, -, hi⟩ :=
      (hζ.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one hdiv_pow
    rw [show x = algebraMap F E (ζ ^ i) * s by rw [map_pow, hi, div_mul_cancel₀ _ hs0]]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.self_mem_adjoin_singleton F s)
  have hfin := NumberField.finrank_eq_of_orderOf_quot_pow_eq hn hζ hs hgen hord
  have hcyc : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_surjective _
    (NumberField.kummerRatioMulEquivRootsOfUnity hn hζ hs hgen hord).symm.surjective
  exact ⟨hirr, hgal, hcyc, hfin, ⟨s, hs, hgen⟩⟩

/-- When $p \equiv 1 \pmod n$, $n \ge 1$, and `IsNonPowerResidue p n α`, the polynomial
$X^n - \overline{\alpha} \in (\mathbb{Z}/p\mathbb{Z})[X]$ is irreducible and its splitting field
is a cyclic Galois extension of $\mathbb{Z}/p\mathbb{Z}$ of degree $n$. -/
theorem zmod_X_pow_sub_C_irreducible {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hmod : p ≡ 1 [MOD n]) {α : ℤ} (hα : IsNonPowerResidue p n α) :
    let E := Polynomial.SplittingField (X ^ n - C (α : ZMod p))
    Irreducible (X ^ n - C (α : ZMod p)) ∧ IsGalois (ZMod p) E ∧
      IsCyclic (E ≃ₐ[ZMod p] E) ∧ Module.finrank (ZMod p) E = n ∧
      ∃ β : E, β ^ n = algebraMap (ZMod p) E (α : ZMod p) ∧ (ZMod p)⟮β⟯ = ⊤ := by
  have hdvd : n ∣ p - 1 := dvd_pred_of_modEq_one hmod
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_zmod hn hdvd
  have hn_ne : (n : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]; intro hpn
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact absurd (Nat.le_of_dvd (by omega) (hpn.trans hdvd)) (by omega)
  have hα_ne : (α : ZMod p) ≠ 0 := by rw [Ne, CharP.intCast_eq_zero_iff (ZMod p) p]; exact hα.1
  exact splittingField_X_pow_sub_C_kummer hn hn_ne.isUnit hζ₀
    (a := Units.mk0 (α : ZMod p) hα_ne) ((isNonPowerResidue_iff_forall_prime p n α).mp hα).2

/-! ### 3. Primitive $n$-th roots in $\mathbb{Q}_p$ and cyclotomic embeddings -/

/-- For $n \ge 1$ and any prime $p$ with $n \mid p - 1$, $\mathbb{Q}_p$ contains a primitive
$n$-th root of unity. -/
theorem exists_isPrimitiveRoot_padic {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hdvd : n ∣ p - 1) :
    ∃ ζ_p : ℚ_[p], IsPrimitiveRoot ζ_p n := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨η, hη⟩ := TauCeti.exists_isPrimitiveRoot_natCard_residueField_sub_one (K := ℚ_[p])
  rw [Padic.natCard_residueField p] at hη
  have hk0 : (p - 1) / n ≠ 0 :=
    Nat.ne_zero_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega))
  have hζ := hη.pow_of_dvd hk0 (Nat.div_dvd_of_dvd hdvd)
  rw [Nat.div_div_self hdvd (by omega)] at hζ
  exact ⟨η ^ ((p - 1) / n), hζ⟩

/-- For $n \ge 1$, any prime $p$ with $n \mid p - 1$, any $n$-th cyclotomic field extension $K$
of $\mathbb{Q}$, and any primitive $n$-th root of unity $\xi \in K$, there exists a
$\mathbb{Q}$-algebra embedding $\iota : K \to_{\mathbb{Q}} \mathbb{Q}_p$, and $\iota(\xi)$ is a
primitive $n$-th root of unity in $\mathbb{Q}_p$. -/
theorem exists_algHom_cyclotomicField_padic {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hdvd : n ∣ p - 1) (K : Type*) [Field K] [Algebra ℚ K] [IsCyclotomicExtension {n} ℚ K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ n) :
    ∃ ι : K →ₐ[ℚ] ℚ_[p], IsPrimitiveRoot (ι ξ) n := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨ζ_p, hζp⟩ := exists_isPrimitiveRoot_padic hn hdvd
  let pb : PowerBasis ℚ K := hξ.powerBasis ℚ
  have hmin : minpoly ℚ pb.gen = Polynomial.cyclotomic n ℚ := by
    rw [IsPrimitiveRoot.powerBasis_gen ℚ hξ]
    exact (hξ.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by omega))).symm
  have haeval : Polynomial.aeval ζ_p (minpoly ℚ pb.gen) = 0 := by
    rw [hmin, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζp.isRoot_cyclotomic (by omega)
  exact ⟨pb.lift ζ_p haeval, hξ.map_of_injective (pb.lift ζ_p haeval).injective⟩

/-! ### 4. Local unramified Kummer extension and non-norm criterion over $\mathbb{Q}_p$ -/

private lemma padic_forall_prime_pow_ne {p n : ℕ} [Fact p.Prime] {α : ℤ}
    (hα : IsNonPowerResidue p n α) :
    ∀ q : ℕ, q.Prime → q ∣ n → ∀ c : ℚ_[p], c ^ q ≠ (α : ℚ_[p]) := by
  intro q hq hqn c hc
  have hc_le : ‖c‖ ≤ 1 := by
    by_contra! hgt
    have hpow_le : ‖c‖ ^ q ≤ 1 := by
      rw [← norm_pow, hc, show (α : ℚ_[p]) = ((α : ℤ_[p]) : ℚ_[p]) by simp]
      exact PadicInt.norm_le_one (α : ℤ_[p])
    linarith [one_lt_pow₀ hgt hq.ne_zero]
  let c₀ : ℤ_[p] := ⟨c, hc_le⟩
  have hc₀ : c₀ ^ q = (α : ℤ_[p]) := Subtype.ext (by push_cast; exact hc)
  exact hα.2 q hq.one_lt hqn (PadicInt.toZMod c₀) (by simpa using congrArg PadicInt.toZMod hc₀)

/-- For $n \ge 3$, prime $p$ with $n \mid p - 1$, and `IsNonPowerResidue p n α`, the $p$-adic
Kummer splitting field $L = \mathbb{Q}_p(\sqrt[n]{\alpha})$ of $X^n - \alpha$ is cyclic Galois of
degree $n$, unramified over $\mathbb{Q}_p$ of inertia degree $f(L/\mathbb{Q}_p) = n$, and no power
$p^d$ with $1 \le d < n$ (in particular $p$) lies in $N_{L/\mathbb{Q}_p}(L^\times)$; consequently
$(\alpha, p^d)_{\mathbb{Q}_p, \zeta_p}$ is not split over $\mathbb{Q}_p$. -/
theorem padic_kummer_unramified_and_not_mem_normGroup {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (hdvd : n ∣ p - 1) {α : ℤ} (hα : IsNonPowerResidue p n α) :
    let a_p : ℚ_[p]ˣ := Units.mk0 (α : ℚ_[p]) (intCast_ne_zero_of_isNonPowerResidue hα ℚ_[p])
    let p_u : ℚ_[p]ˣ :=
      Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let L := Polynomial.SplittingField (X ^ n - C (a_p : ℚ_[p]))
    let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L
    let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] L
    let _ : ValuativeExtension ℚ_[p] L := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] L
    let _ : IsNonarchimedeanLocalField L :=
      TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
    IsGalois ℚ_[p] L ∧ IsCyclic (L ≃ₐ[ℚ_[p]] L) ∧ Module.finrank ℚ_[p] L = n ∧
      TauCeti.inertiaDegree ℚ_[p] L = n ∧ TauCeti.IsUnramified ℚ_[p] L ∧
      p_u ∉ TauCeti.normGroup ℚ_[p] L ∧
      (∀ d : ℕ, 1 ≤ d → d < n → p_u ^ d ∉ TauCeti.normGroup ℚ_[p] L) ∧
      ∀ ζ_p : ℚ_[p], IsPrimitiveRoot ζ_p n → ∀ d : ℕ, 1 ≤ d → d < n →
        ¬ Nonempty (Algebra.CyclicSymbolAlgebra n a_p (p_u ^ d) ζ_p ≃ₐ[ℚ_[p]]
          Matrix (Fin n) (Fin n) ℚ_[p]) := by
  intro a_p p_u L _ _ _ _
  have hn1 : 1 ≤ n := by omega
  have hunit_n : IsUnit (n : ℚ_[p]) := (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)).isUnit
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_padic hn1 hdvd
  obtain ⟨_, hgal, hcyc, hfin, ⟨s, hs, hgen⟩⟩ :=
    splittingField_X_pow_sub_C_kummer hn1 hunit_n hζ₀ (a := a_p) (padic_forall_prime_pow_ne hα)
  have hs_mem : s ∈ 𝒪[L] := by
    rw [Valuation.mem_integer_iff]; by_contra! hgt
    have hpow_le : valuation L s ^ n ≤ 1 := by
      rw [← map_pow, hs, show algebraMap ℚ_[p] L (a_p : ℚ_[p]) = ((α : 𝒪[L]) : L) by simp [a_p]]
      exact (Valuation.mem_integer_iff _ _).mp (α : 𝒪[L]).2
    exact not_lt_of_ge hpow_le (one_lt_pow' hgt (by omega : n ≠ 0))
  let s₀ : 𝒪[L] := ⟨s, hs_mem⟩
  have hs₀ : s₀ ^ n = (α : 𝒪[L]) :=
    Subtype.ext (by push_cast; exact hs.trans (map_intCast (algebraMap ℚ_[p] L) α))
  let sbar : 𝓀[L] := IsLocalRing.residue 𝒪[L] s₀
  have hsbar : sbar ^ n = algebraMap 𝓀[ℚ_[p]] 𝓀[L] (α : 𝓀[ℚ_[p]]) := by
    have h1 : sbar ^ n = (α : 𝓀[L]) := by simpa [sbar] using congrArg (IsLocalRing.residue 𝒪[L]) hs₀
    simpa using h1
  let e_res : 𝓀[ℚ_[p]] ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField
  have hmod : p ≡ 1 [MOD n] := (Nat.modEq_iff_dvd' (Fact.out : p.Prime).pos).mpr hdvd |>.symm
  have hP_irr : Irreducible (X ^ n - C (α : 𝓀[ℚ_[p]])) :=
    Irreducible.of_map (f := Polynomial.mapEquiv e_res)
      (by simpa using (zmod_X_pow_sub_C_irreducible hn1 hmod hα).1)
  have hmin_sbar : minpoly 𝓀[ℚ_[p]] sbar = X ^ n - C (α : 𝓀[ℚ_[p]]) :=
    (minpoly.eq_of_irreducible_of_monic hP_irr (by simp [hsbar])
      (Polynomial.monic_X_pow_sub_C _ (by omega))).symm
  have hle_f : n ≤ TauCeti.inertiaDegree ℚ_[p] L := by
    rw [TauCeti.inertiaDegree_def]
    have hadj : Module.finrank 𝓀[ℚ_[p]] 𝓀[ℚ_[p]]⟮sbar⟯ = n := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral sbar), hmin_sbar]
      exact Polynomial.natDegree_X_pow_sub_C (α : 𝓀[ℚ_[p]])
    have hmul := Module.finrank_mul_finrank 𝓀[ℚ_[p]] 𝓀[ℚ_[p]]⟮sbar⟯ 𝓀[L]
    rw [hadj] at hmul
    have hq_pos : 0 < Module.finrank 𝓀[ℚ_[p]]⟮sbar⟯ 𝓀[L] := by
      by_contra! h0; have _ : 0 < Module.finrank 𝓀[ℚ_[p]] 𝓀[L] := Module.finrank_pos
      rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hmul; omega
    nlinarith
  have he_mul_f : TauCeti.ramificationIndex ℚ_[p] L * TauCeti.inertiaDegree ℚ_[p] L = n := by
    rw [TauCeti.ramificationIndex_mul_inertiaDegree, hfin]
  have hf_eq : TauCeti.inertiaDegree ℚ_[p] L = n := by
    have he_pos : 0 < TauCeti.ramificationIndex ℚ_[p] L := by
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at he_mul_f; omega
    nlinarith
  have hunram : TauCeti.IsUnramified ℚ_[p] L :=
    (TauCeti.isUnramified_iff_inertiaDegree_eq_finrank ℚ_[p] L).mpr (hf_eq.trans hfin.symm)
  have hnot_norm : ∀ d : ℕ, 1 ≤ d → d < n → p_u ^ d ∉ TauCeti.normGroup ℚ_[p] L := by
    intro d _ hdn hmem
    have hdvd_val := TauCeti.inertiaDegree_dvd_of_mem_normGroup L hmem
    have hval : (TauCeti.normalizedValuation ℚ_[p] (p_u ^ d)).toAdd = (d : ℤ) := by
      rw [map_pow, toAdd_pow, Padic.toAdd_normalizedValuation_eq_valuation,
        show (p_u : ℚ_[p]) = (p : ℚ_[p]) from rfl, Padic.valuation_p, nsmul_eq_mul, mul_one]
    rw [hf_eq, hval, Int.natCast_dvd_natCast] at hdvd_val
    exact absurd (Nat.le_of_dvd (by omega) hdvd_val) (by omega)
  refine ⟨hgal, hcyc, hfin, hf_eq, hunram, pow_one p_u ▸ hnot_norm 1 le_rfl (by omega),
    hnot_norm, fun ζ_p hζ_p d hd1 hdn hsplit ↦ hnot_norm d hd1 hdn <|
      (Algebra.nonempty_algEquiv_matrix_iff_mem_normGroup_left hn1 hunit_n hζ_p a_p (p_u ^ d) hs
        hgen).mp hsplit⟩

/-! ### 5. Main non-splitting theorems over $\mathbb{Q}_p$ and $K = \mathbb{Q}(\xi)$ -/

private lemma isUnit_natCast_of_rat_algebra {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K]
    [Algebra ℚ K] : IsUnit (n : K) := by
  rw [← map_natCast (algebraMap ℚ K) n]
  exact ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
    (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))).isUnit

private lemma not_isSplittingField_padic_pow {p n d : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (hmod : p ≡ 1 [MOD n]) (hd1 : 1 ≤ d) (hdn : d < n) (K : Type*) [Field K] [Algebra ℚ K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ n) {α : ℤ} (hα : IsNonPowerResidue p n α)
    (ι : K →ₐ[ℚ] ℚ_[p]) :
    let _ : Algebra K ℚ_[p] := ι.toAlgebra
    let a_K : Kˣ := Units.mk0 (α : K) (intCast_ne_zero_of_isNonPowerResidue hα K)
    let p_K : Kˣ := Units.mk0 (p : K) (by
      rw [← map_natCast (algebraMap ℚ K) p]
      exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra n a_K (p_K ^ d) ξ) ℚ_[p] ∧
      ¬ Nonempty (ℚ_[p] ⊗[K] Algebra.CyclicSymbolAlgebra n a_K (p_K ^ d) ξ ≃ₐ[ℚ_[p]]
          Matrix (Fin n) (Fin n) ℚ_[p]) ∧
      ¬ Nonempty (Algebra.CyclicSymbolAlgebra n (Units.map ι.toMonoidHom a_K)
          (Units.map ι.toMonoidHom (p_K ^ d)) (ι ξ) ≃ₐ[ℚ_[p]] Matrix (Fin n) (Fin n) ℚ_[p]) := by
  intro _ a_K p_K
  let a_p : ℚ_[p]ˣ := Units.mk0 (α : ℚ_[p]) (intCast_ne_zero_of_isNonPowerResidue hα ℚ_[p])
  let p_u : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (natPrime_cast_ne_zero ℚ_[p])
  have ha_eq : Units.map ι.toMonoidHom a_K = a_p := Units.ext (by simp [a_K, a_p])
  have hp_eq : Units.map ι.toMonoidHom (p_K ^ d) = p_u ^ d := by
    rw [map_pow]; congr 1; exact Units.ext (by simp [p_K, p_u])
  have hnot_mat : ¬ Nonempty (Algebra.CyclicSymbolAlgebra n
      (Units.map ι.toMonoidHom a_K) (Units.map ι.toMonoidHom (p_K ^ d)) (ι ξ) ≃ₐ[ℚ_[p]]
        Matrix (Fin n) (Fin n) ℚ_[p]) := by
    rw [ha_eq, hp_eq]
    exact (padic_kummer_unramified_and_not_mem_normGroup hn (dvd_pred_of_modEq_one hmod)
      hα).2.2.2.2.2.2.2 (ι ξ) (hξ.map_of_injective ι.injective) d hd1 hdn
  have hnot_tensor : ¬ Nonempty (ℚ_[p] ⊗[K] Algebra.CyclicSymbolAlgebra n a_K (p_K ^ d) ξ ≃ₐ[ℚ_[p]]
      Matrix (Fin n) (Fin n) ℚ_[p]) := fun ⟨e⟩ ↦
    hnot_mat ⟨(Algebra.cyclicSymbolBaseChangeEquiv (F := K) (K := ℚ_[p]) n a_K (p_K ^ d)
      ξ).symm.trans e⟩
  refine ⟨fun hsplit ↦ hnot_tensor ?_, hnot_tensor, hnot_mat⟩
  rwa [TauCeti.Algebra.isSplittingField_iff_deg,
    Algebra.deg_cyclicSymbolAlgebra (by omega) (isUnit_natCast_of_rat_algebra (by omega) K)
      a_K (p_K ^ d) hξ] at hsplit

/-- Scalar extension of the degree-$n$ symbol algebra $(\alpha, p)_{K, \xi}$ from a
$\mathbb{Q}$-algebra field $K$ containing a primitive $n$-th root of unity $\xi$ along any
embedding $\iota : K \to_{\mathbb{Q}} \mathbb{Q}_p$ yields a non-split symbol algebra over
$\mathbb{Q}_p$ whenever $n \ge 3$, $p \equiv 1 \pmod n$, and `IsNonPowerResidue p n α`. -/
theorem thm_4_1_i {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hmod : p ≡ 1 [MOD n])
    (K : Type*) [Field K] [Algebra ℚ K] {ξ : K} (hξ : IsPrimitiveRoot ξ n)
    {α : ℤ} (hα : IsNonPowerResidue p n α) (ι : K →ₐ[ℚ] ℚ_[p]) :
    let _ : Algebra K ℚ_[p] := ι.toAlgebra
    let a_K : Kˣ := Units.mk0 (α : K) (intCast_ne_zero_of_isNonPowerResidue hα K)
    let p_K : Kˣ := Units.mk0 (p : K) (by
      rw [← map_natCast (algebraMap ℚ K) p]
      exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra n a_K p_K ξ) ℚ_[p] ∧
      ¬ Nonempty (ℚ_[p] ⊗[K] Algebra.CyclicSymbolAlgebra n a_K p_K ξ ≃ₐ[ℚ_[p]]
          Matrix (Fin n) (Fin n) ℚ_[p]) ∧
      ¬ Nonempty (Algebra.CyclicSymbolAlgebra n (Units.map ι.toMonoidHom a_K)
          (Units.map ι.toMonoidHom p_K) (ι ξ) ≃ₐ[ℚ_[p]] Matrix (Fin n) (Fin n) ℚ_[p]) := by
  intro _ a_K p_K; rw [← pow_one p_K]
  exact not_isSplittingField_padic_pow hn hmod le_rfl (by omega : 1 < n) K hξ hα ι

/-- For $n \ge 3$, a prime $p \equiv 1 \pmod n$, an $n$-th cyclotomic extension $K / \mathbb{Q}$
with primitive $n$-th root of unity $\xi \in K$, and any integer $\alpha$ satisfying
`IsNonPowerResidue p n α`, the symbol algebra $(\alpha, p)_{K, \xi}$ is not split over $K$. -/
theorem thm_4_1_ii {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hmod : p ≡ 1 [MOD n])
    (K : Type*) [Field K] [Algebra ℚ K] [IsCyclotomicExtension {n} ℚ K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ n) {α : ℤ} (hα : IsNonPowerResidue p n α) :
    let a_K : Kˣ := Units.mk0 (α : K) (intCast_ne_zero_of_isNonPowerResidue hα K)
    let p_K : Kˣ := Units.mk0 (p : K) (by
      rw [← map_natCast (algebraMap ℚ K) p]
      exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra n a_K p_K ξ) K ∧
      ¬ Nonempty (Algebra.CyclicSymbolAlgebra n a_K p_K ξ ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  intro a_K p_K
  obtain ⟨ι, _⟩ := exists_algHom_cyclotomicField_padic (by omega) (dvd_pred_of_modEq_one hmod) K hξ
  let _ : Algebra K ℚ_[p] := ι.toAlgebra
  have hnot_K :
      ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra n a_K p_K ξ) K :=
    fun hsplit ↦ (thm_4_1_i hn hmod K hξ hα ι).1
      (TauCeti.Algebra.IsSplittingField.of_isScalarTower K _ K hsplit ℚ_[p])
  exact ⟨hnot_K, fun hmat ↦ hnot_K <|
    (Algebra.isSplittingField_self_iff_algEquiv_matrix (by omega)
      (isUnit_natCast_of_rat_algebra (by omega) K) a_K p_K hξ).mpr hmat⟩

/-- Bundled statement over $K = \mathrm{CyclotomicField}\ n\ \mathbb{Q}$: for $n \ge 3$ and prime
$p \equiv 1 \pmod n$, there exist $\alpha$ satisfying `IsNonPowerResidue p n α` and
$\iota : K \to_{\mathbb{Q}} \mathbb{Q}_p$, and for every such $\alpha$ and primitive $n$-th root
$\xi \in K$, $(\alpha, p)_{K, \xi}$ is non-split over $\mathbb{Q}_p$ and over $K$. -/
theorem thm_4_1 {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hmod : p ≡ 1 [MOD n])
    {ξ : CyclotomicField n ℚ} (hξ : IsPrimitiveRoot ξ n) :
    (∃ α : ℤ, IsNonPowerResidue p n α) ∧ Nonempty (CyclotomicField n ℚ →ₐ[ℚ] ℚ_[p]) ∧
      ∀ (α : ℤ) (hα : IsNonPowerResidue p n α),
        let a_K : (CyclotomicField n ℚ)ˣ := Units.mk0 (α : CyclotomicField n ℚ)
          (intCast_ne_zero_of_isNonPowerResidue hα (CyclotomicField n ℚ))
        let p_K : (CyclotomicField n ℚ)ˣ := Units.mk0 (p : CyclotomicField n ℚ) (by
          rw [← map_natCast (algebraMap ℚ (CyclotomicField n ℚ)) p]
          exact (map_ne_zero_iff _ (algebraMap ℚ (CyclotomicField n ℚ)).injective).mpr
            (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
        (∀ ι : CyclotomicField n ℚ →ₐ[ℚ] ℚ_[p],
          let _ : Algebra (CyclotomicField n ℚ) ℚ_[p] := ι.toAlgebra
          ¬ TauCeti.Algebra.IsSplittingField (CyclotomicField n ℚ)
              (Algebra.CyclicSymbolAlgebra n a_K p_K ξ) ℚ_[p]) ∧
        ¬ TauCeti.Algebra.IsSplittingField (CyclotomicField n ℚ)
            (Algebra.CyclicSymbolAlgebra n a_K p_K ξ) (CyclotomicField n ℚ) ∧
        ¬ Nonempty (Algebra.CyclicSymbolAlgebra n a_K p_K ξ ≃ₐ[CyclotomicField n ℚ]
            Matrix (Fin n) (Fin n) (CyclotomicField n ℚ)) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨ι₀, _⟩ := exists_algHom_cyclotomicField_padic (by omega) (dvd_pred_of_modEq_one hmod)
    (CyclotomicField n ℚ) hξ
  exact ⟨thm_4_1_exists_alpha hmod, ⟨ι₀⟩, fun α hα ↦
    ⟨fun ι ↦ (thm_4_1_i hn hmod (CyclotomicField n ℚ) hξ hα ι).1,
      thm_4_1_ii hn hmod (CyclotomicField n ℚ) hξ hα⟩⟩

/-- Concrete prime-degree witness of Theorem 4.1 (`n = 3`, `p = 7`, `α = 3`): `3` is not a cubic
residue modulo `7`, so the degree-`3` symbol algebra `(3, 7)_{ℚ(ζ₃), ζ₃}` is non-split over
`ℚ_[7]` and over `ℚ(ζ₃)`. -/
theorem thm_4_1_witness_three_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : NeZero 3 := ⟨by decide⟩
    let _ : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
      CyclotomicField.isCyclotomicExtension 3 ℚ
    let K := CyclotomicField 3 ℚ
    let ξ := IsCyclotomicExtension.zeta 3 ℚ K
    IsNonPowerResidue 7 3 3 ∧
      ∀ hα : IsNonPowerResidue 7 3 3,
        let a_K : Kˣ := Units.mk0 (3 : K) (intCast_ne_zero_of_isNonPowerResidue hα K)
        let p_K : Kˣ := Units.mk0 (7 : K) (by norm_num)
        (∀ ι : K →ₐ[ℚ] ℚ_[7],
          let _ : Algebra K ℚ_[7] := ι.toAlgebra
          ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra 3 a_K p_K ξ) ℚ_[7]) ∧
        ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra 3 a_K p_K ξ) K ∧
        ¬ Nonempty (Algebra.CyclicSymbolAlgebra 3 a_K p_K ξ ≃ₐ[K] Matrix (Fin 3) (Fin 3) K) := by
  intro _ _ _ K ξ
  have hα : IsNonPowerResidue 7 3 3 := by
    refine ⟨by decide, fun l hl hln x ↦ ?_⟩
    have hle : l ≤ 3 := Nat.le_of_dvd (by decide) hln
    interval_cases l
    · exact absurd hln (by decide)
    · revert x; decide
  have hξ : IsPrimitiveRoot ξ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K
  refine ⟨hα, fun hα' ↦ ?_⟩
  exact (thm_4_1 (by decide : 3 ≤ 3) (by decide : 7 ≡ 1 [MOD 3]) hξ).2.2 3 hα'

/-- Concrete composite-degree witness of Theorem 4.1 (`n = 4`, `p = 5`, `α = 2`): `2` is neither
a quadratic nor a quartic residue modulo `5`, so `(2, 5)_{ℚ(ζ₄), ζ₄}` is non-split over `ℚ_[5]`
and over `ℚ(ζ₄)`. -/
theorem thm_4_1_witness_four_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : NeZero 4 := ⟨by decide⟩
    let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    let K := CyclotomicField 4 ℚ
    let ξ := IsCyclotomicExtension.zeta 4 ℚ K
    IsNonPowerResidue 5 4 2 ∧
      ∀ hα : IsNonPowerResidue 5 4 2,
        let a_K : Kˣ := Units.mk0 (2 : K) (intCast_ne_zero_of_isNonPowerResidue hα K)
        let p_K : Kˣ := Units.mk0 (5 : K) (by norm_num)
        (∀ ι : K →ₐ[ℚ] ℚ_[5],
          let _ : Algebra K ℚ_[5] := ι.toAlgebra
          ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra 4 a_K p_K ξ) ℚ_[5]) ∧
        ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra 4 a_K p_K ξ) K ∧
        ¬ Nonempty (Algebra.CyclicSymbolAlgebra 4 a_K p_K ξ ≃ₐ[K] Matrix (Fin 4) (Fin 4) K) := by
  intro _ _ _ K ξ
  have hα : IsNonPowerResidue 5 4 2 := by
    refine ⟨by decide, fun l hl hln x ↦ ?_⟩
    have hle : l ≤ 4 := Nat.le_of_dvd (by decide) hln
    interval_cases l
    · revert x; decide
    · exact absurd hln (by decide)
    · revert x; decide
  have hξ : IsPrimitiveRoot ξ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  refine ⟨hα, fun hα' ↦ ?_⟩
  exact (thm_4_1 (by decide : 3 ≤ 4) (by decide : 5 ≡ 1 [MOD 4]) hξ).2.2 2 hα'

/-! ### 6. Counterexamples to the $n$-th-power residue condition and composite-degree dichotomy -/

/-- For $(p, n, \alpha) = (7, 6, 2)$, $2$ is not a $6$-th power residue modulo $7$, yet $2 = 3^2$
is a quadratic residue modulo $7$, $X^6 - 2 = (X^3 - 3)(X^3 + 3)$ is reducible in
$(\mathbb{Z}/7\mathbb{Z})[X]$, and adjoining any root $\beta$ of $\beta^6 = 2$ over
$\mathbb{Z}/7\mathbb{Z}$ produces an extension of degree at most $3$ (hence $\ne 6$). -/
theorem remark_4_1_mod7_example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∀ x : ZMod 7, x ^ 6 ≠ (2 : ZMod 7)) ∧ (∃ x : ZMod 7, x ^ 2 = (2 : ZMod 7)) ∧
      (X ^ 6 - C (2 : ZMod 7) : (ZMod 7)[X]) = (X ^ 3 - C 3) * (X ^ 3 + C 3) ∧
      ¬ Irreducible (X ^ 6 - C (2 : ZMod 7) : (ZMod 7)[X]) ∧
      ∀ (E : Type*) [Field E] [Algebra (ZMod 7) E] (β : E), β ^ 6 = (2 : E) →
        Module.finrank (ZMod 7) (ZMod 7)⟮β⟯ ≤ 3 ∧ Module.finrank (ZMod 7) (ZMod 7)⟮β⟯ ≠ 6 := by
  have h1 : ∀ x : ZMod 7, x ^ 6 ≠ (2 : ZMod 7) := by decide
  have h2 : ∃ x : ZMod 7, x ^ 2 = (2 : ZMod 7) := ⟨3, by decide⟩
  have h23 : (2 : ZMod 7) = 3 ^ 2 := by decide
  intro _
  have hfac : (X ^ 6 - C (2 : ZMod 7) : (ZMod 7)[X]) = (X ^ 3 - C 3) * (X ^ 3 + C 3) := by
    rw [h23, map_pow]; ring
  have hsub : (X ^ 3 + C (3 : ZMod 7) : (ZMod 7)[X]) = X ^ 3 - C (-3) := by
    rw [map_neg, sub_neg_eq_add]
  have hnot_irr : ¬ Irreducible (X ^ 6 - C (2 : ZMod 7) : (ZMod 7)[X]) := by
    intro hirr; rw [hfac] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_pow_sub_C (3 : ZMod 7)] at hdeg; omega
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hsub, Polynomial.natDegree_X_pow_sub_C (-3 : ZMod 7)] at hdeg; omega
  refine ⟨h1, h2, hfac, hnot_irr, fun E _ _ β hβ ↦ ?_⟩
  have haeval : Polynomial.aeval β (X ^ 6 - C (2 : ZMod 7) : (ZMod 7)[X]) = 0 := by
    simp [hβ, map_ofNat]
  rw [hfac, map_mul, mul_eq_zero] at haeval
  have hle3 : Module.finrank (ZMod 7) (ZMod 7)⟮β⟯ ≤ 3 := by
    rcases haeval with hr1 | hr2
    · have hmon : (X ^ 3 - C (3 : ZMod 7) : (ZMod 7)[X]).Monic :=
        Polynomial.monic_X_pow_sub_C _ (by decide)
      rw [IntermediateField.adjoin.finrank ⟨_, hmon, hr1⟩]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod 7) β hr1) hmon.ne_zero).trans_eq
        (Polynomial.natDegree_X_pow_sub_C (3 : ZMod 7))
    · have hmon : (X ^ 3 + C (3 : ZMod 7) : (ZMod 7)[X]).Monic :=
        hsub ▸ Polynomial.monic_X_pow_sub_C _ (by decide)
      rw [IntermediateField.adjoin.finrank ⟨_, hmon, hr2⟩]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod 7) β hr2) hmon.ne_zero).trans_eq
        (hsub ▸ Polynomial.natDegree_X_pow_sub_C (-3 : ZMod 7))
  exact ⟨hle3, by omega⟩

/-- In composite degree $n = 4$, there exist a field $K$ of characteristic $\ne 2$, a primitive
$4$-th root of unity $\zeta \in K$, and units $a, b \in K^\times$ such that $(a, b)_{K, \zeta}$ is
neither split over $K$ nor a division ring. -/
theorem remark_4_1_four_dichotomy_fails :
    ∃ (K : Type) (_ : Field K) (_ : IsUnit ((4 : ℕ) : K)) (a b : Kˣ) (ζ : K)
      (_ : IsPrimitiveRoot ζ 4),
      ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra 4 a b ζ) K ∧
        ¬ (∀ z : Algebra.CyclicSymbolAlgebra 4 a b ζ, z ≠ 0 → IsUnit z) :=
  Algebra.exists_not_isSplittingField_and_not_forall_isUnit_cyclicSymbolAlgebra_four

/-- For every composite integer $n \ge 3$, there exist units $a, b$ in the $n$-th cyclotomic field
$K = \mathrm{CyclotomicField}\ n\ \mathbb{Q}$ such that $(a, b)_{K, \xi}$ is neither split over $K$
nor a division ring. -/
theorem remark_4_1_composite_dichotomy_fails {n : ℕ} (hn : 3 ≤ n) (hcomp : ¬ n.Prime) :
    let _ : NeZero n := ⟨by omega⟩
    let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    let K := CyclotomicField n ℚ; let ξ := IsCyclotomicExtension.zeta n ℚ K
    ∃ a b : Kˣ,
      ¬ TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra n a b ξ) K ∧
        ¬ (∀ z : Algebra.CyclicSymbolAlgebra n a b ξ, z ≠ 0 → IsUnit z) := by
  intro _ _ K ξ
  have hξ : IsPrimitiveRoot ξ n := IsCyclotomicExtension.zeta_spec n ℚ K
  let d : ℕ := n.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hdn : d ∣ n := Nat.minFac_dvd n
  have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn) fun heq ↦
    hcomp (heq ▸ hd_prime)
  let k : ℕ := n / d
  have hdk : k * d = n := Nat.div_mul_cancel hdn
  have hk_pos : 0 < k := by
    by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hdk; omega
  have hk_lt : k < n := Nat.div_lt_self (by omega) hd_prime.one_lt
  obtain ⟨p, hp, _, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := n) n (by omega)
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, hα⟩ := thm_4_1_exists_alpha hmod
  let a_K : Kˣ := Units.mk0 (α : K) (intCast_ne_zero_of_isNonPowerResidue hα K)
  let p_K : Kˣ := Units.mk0 (p : K) (natPrime_cast_ne_zero K)
  have hn1 : 1 ≤ n := by omega
  have hunit_K : IsUnit (n : K) := (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)).isUnit
  refine ⟨a_K, p_K ^ d, fun hsplit ↦ ?_, fun hdiv ↦ ?_⟩
  · obtain ⟨ι, _⟩ := exists_algHom_cyclotomicField_padic hn1 (dvd_pred_of_modEq_one hmod) K hξ
    let _ : Algebra K ℚ_[p] := ι.toAlgebra
    exact (not_isSplittingField_padic_pow hn hmod hd_prime.one_lt.le hd_lt K hξ hα ι).1
      (TauCeti.Algebra.IsSplittingField.of_isScalarTower K _ K hsplit ℚ_[p])
  · let A := Algebra.CyclicSymbolAlgebra n a_K (p_K ^ d) ξ
    let B := Algebra.CyclicSymbolAlgebra.cyclicBasis hn1 hunit_K a_K (p_K ^ d) hξ
    let idx0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let φ : A →ₗ[K] K := B.coord idx0
    let Y : A := Algebra.CyclicSymbolAlgebra.genY n a_K (p_K ^ d) ξ
    let u : A := ((p_K⁻¹ : Kˣ) : K) • Y ^ k
    have hjk_lt (j : ℕ) (hj : j < d) : j * k < n :=
      (Nat.mul_lt_mul_of_pos_right hj hk_pos).trans_eq (by rw [mul_comm, hdk])
    have hu_pow_eq (j : ℕ) (hj : j < d) :
        u ^ j = (((p_K⁻¹ : Kˣ) : K) ^ j) • B (⟨0, by omega⟩, ⟨j * k, hjk_lt j hj⟩) := by
      rw [Algebra.CyclicSymbolAlgebra.cyclicBasis_apply,
        Algebra.CyclicSymbolAlgebra.cyclicMonomial_def, pow_zero, one_mul]
      dsimp only [u, Y]; rw [smul_pow, ← pow_mul, mul_comm k j]
    have hu_d : u ^ d = 1 := by
      dsimp only [u, Y]; rw [smul_pow, ← pow_mul, hdk, Algebra.CyclicSymbolAlgebra.genY_pow,
        Algebra.smul_def, ← map_mul]
      have hmul : ((p_K⁻¹ : Kˣ) : K) ^ d * ((p_K ^ d : Kˣ) : K) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
      rw [hmul, map_one]
    have hB00 : B idx0 = 1 := by
      rw [Algebra.CyclicSymbolAlgebra.cyclicBasis_apply,
        Algebra.CyclicSymbolAlgebra.cyclicMonomial_def, pow_zero, pow_zero, one_mul]
    have hφ_B (ij : Fin n × Fin n) : φ (B ij) = if ij = idx0 then 1 else 0 := by
      change B.repr (B ij) idx0 = _; rw [B.repr_self, Finsupp.single_apply]
    have hu_sub_ne : u - 1 ≠ 0 := by
      intro h0; have h1 : φ u = φ 1 := congrArg φ (sub_eq_zero.mp h0)
      have hu1 : u = ((p_K⁻¹ : Kˣ) : K) • B (⟨0, by omega⟩, ⟨k, hk_lt⟩) := by
        simpa using hu_pow_eq 1 hd_prime.one_lt
      have hne_idx : ((⟨0, by omega⟩, ⟨k, hk_lt⟩) : Fin n × Fin n) ≠ idx0 := fun heq ↦ by
        have hk0 : k = 0 := congrArg (fun q : Fin n × Fin n ↦ q.2.1) heq; omega
      simp only [hu1, ← hB00, map_smul, hφ_B, hne_idx, ↓reduceIte, smul_zero] at h1
      exact zero_ne_one h1
    let w : A := ∑ j ∈ Finset.range d, u ^ j
    have hw_ne : w ≠ 0 := by
      intro hw0; have hφw : φ w = 0 := by rw [hw0, map_zero]
      have hsum : φ w = 1 := by
        rw [show φ w = ∑ j ∈ Finset.range d, φ (u ^ j) from map_sum φ _ _,
          Finset.sum_eq_single 0]
        · simp [← hB00, hφ_B]
        · intro j hj hj0
          have hjd : j < d := Finset.mem_range.mp hj
          have hne_j : ((⟨0, by omega⟩, ⟨j * k, hjk_lt j hjd⟩) : Fin n × Fin n) ≠ idx0 :=
            fun heq ↦ by
              rcases mul_eq_zero.mp (congrArg (fun q : Fin n × Fin n ↦ q.2.1) heq) with rfl | hk0
              · exact hj0 rfl
              · omega
          simp only [hu_pow_eq j hjd, map_smul, hφ_B, hne_j, ↓reduceIte, smul_zero]
        · exact fun h0_not ↦ absurd (Finset.mem_range.mpr hd_prime.pos) h0_not
      exact one_ne_zero (hsum.symm.trans hφw)
    have hprod : w * (u - 1) = 0 := by rw [geom_sum_mul, hu_d, sub_self]
    exact hw_ne ((hdiv (u - 1) hu_sub_ne).mul_left_eq_zero.mp hprod)

/-- For $n \ge 3$, every degree-$n$ symbol algebra over a field of characteristic coprime to $n$
containing a primitive $n$-th root of unity is either split or a division ring **if and only if**
$n$ is prime. -/
theorem remark_4_1_dichotomy_iff_prime {n : ℕ} (hn : 3 ≤ n) :
    (∀ (K : Type) [Field K], IsUnit (n : K) → ∀ (a b : Kˣ) (ζ : K), IsPrimitiveRoot ζ n →
      TauCeti.Algebra.IsSplittingField K (Algebra.CyclicSymbolAlgebra n a b ζ) K ∨
        ∀ z : Algebra.CyclicSymbolAlgebra n a b ζ, z ≠ 0 → IsUnit z) ↔ n.Prime := by
  refine ⟨fun hall ↦ ?_, fun hprime K _ hunit a b ζ hζ ↦
    Algebra.isSplittingField_or_forall_isUnit_cyclicSymbolAlgebra hprime hunit a b hζ⟩
  by_contra hcomp; have _ : NeZero n := ⟨by omega⟩
  have _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨a, b, hnsplit, hndiv⟩ := remark_4_1_composite_dichotomy_fails hn hcomp
  have hunit : IsUnit (n : CyclotomicField n ℚ) :=
    (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)).isUnit
  have hξ := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  exact (hall (CyclotomicField n ℚ) hunit a b _ hξ).elim hnsplit hndiv

end Papers.arxiv_1511_07509
