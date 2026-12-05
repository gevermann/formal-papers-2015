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

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Algebra.Quaternion.BaseChange
public import TauCeti.Algebra.Quaternion.BrauerClass
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol

/-!
# Split Quaternion Algebras over Quadratic Fields

Formalizes Section 3 of Diana Savin, *About split quaternion algebras over quadratic fields and
symbol algebras of degree $n$* (`arXiv:1511.07509`), establishing sufficient arithmetic conditions
in terms of field discriminants and Legendre symbols for rational quaternion algebras to split over
quadratic number fields $\mathbb{Q}(\sqrt{d})$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_07509.quat_splits_over_extension_of_splits_rat`,
  `Papers.arxiv_1511_07509.quat_splits_iff_of_odd_degree`: scalar-extension splitting of
  rational quaternion algebras and odd-degree splitting invariance.
* `Papers.arxiv_1511_07509.brauer_local_invariant_scaling_quadratic`,
  `Papers.arxiv_1511_07509.infiniteInvAt_eq_zero_of_neg_radicand`: local Hasse invariant
  restriction laws for $\mathrm{Br}(\mathbb{Q}) \to \mathrm{Br}(K)$ over a quadratic field $K$.
* `Papers.arxiv_1511_07509.quat_rat_splits_over_quadratic_of_primes_not_split`,
  `Papers.arxiv_1511_07509.ramified_prime_eq_two_or_dvd`,
  `Papers.arxiv_1511_07509.not_splits_rat_of_legendreSym_eq_neg_one`: local-global quadratic
  splitting bridge, finite ramification support, and $p$-adic non-splitting criterion.
* `Papers.arxiv_1511_07509.ncard_primesOver_two_eq_one_of_mod_eight_ne_one`,
  `Papers.arxiv_1511_07509.ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one`: non-splitting
  of $2$ (when $d \not\equiv 1 \pmod{8}$) and odd primes $p$ (when $(\Delta_K / p) \neq 1$) in
  $\mathbb{Q}(\sqrt{d})$.
* `Papers.arxiv_1511_07509.thm_3_1_i`, `Papers.arxiv_1511_07509.thm_3_1_i_model`,
  `Papers.arxiv_1511_07509.thm_3_1_ii`, `Papers.arxiv_1511_07509.thm_3_1_ii_model`,
  `Papers.arxiv_1511_07509.example_thm_3_1_ii_Qsqrt3_2_7`:
  sufficient conditions for $H_{\mathbb{Q}(\sqrt{d})}(p, q)$ and $H_{\mathbb{Q}(\sqrt{d})}(2, q)$
  to split, with concrete witnesses.
* `Papers.arxiv_1511_07509.cor_3_1`, `Papers.arxiv_1511_07509.cor_3_1_model`,
  `Papers.arxiv_1511_07509.example_cor_3_1_Qi_21_11`: sufficient conditions for
  $H_{\mathbb{Q}(\sqrt{d})}(\alpha, p)$ to split for a nonzero integer $\alpha$ and odd prime $p$.
* `Papers.arxiv_1511_07509.example_sec_3_quat_11_47`,
  `Papers.arxiv_1511_07509.remark_3_1_neg_one_iff`,
  `Papers.arxiv_1511_07509.remark_3_1_neg_one_pair_iff`,
  `Papers.arxiv_1511_07509.remark_3_1_quat_5_29_Qi`,
  `Papers.arxiv_1511_07509.remark_3_1_quat_5_19_Qi`,
  `Papers.arxiv_1511_07509.remark_3_1_quat_7_47_Qsqrt3`,
  `Papers.arxiv_1511_07509.erratum_sec_3_real_quadratic_archimedean_nonzero`: concrete
  splitting examples, converse counterexamples, and Section 3 diagram counterexample for $d > 0$.

## Source correspondence

* Section 3 introductory remarks (`main.tex`, L145–149):
  `quat_splits_over_extension_of_splits_rat`, `quat_splits_iff_of_odd_degree`,
  `example_sec_3_quat_11_47`.
* Section 3 Brauer restriction diagram (`main.tex`, L163–171):
  `finiteInvAt_baseChange_rat`, `brauer_local_invariant_scaling_quadratic`,
  `infiniteInvAt_eq_zero_of_neg_radicand`, `erratum_sec_3_real_quadratic_archimedean_nonzero`.
* Theorem 3.1 and proof (`main.tex`, L155–184):
  `not_isSquare_of_squarefree_ne_one`, `legendreSym_discr_eq_legendreSym`,
  `ncard_primesOver_two_eq_one_of_mod_eight_ne_one`,
  `ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one`,
  `quat_rat_splits_over_quadratic_of_primes_not_split`, `ramified_prime_eq_two_or_dvd`,
  `thm_3_1_i`, `thm_3_1_i_model`, `thm_3_1_ii`, `thm_3_1_ii_model`,
  `example_thm_3_1_ii_Qsqrt3_2_7` (note that `Squarefree d` in Mathlib already implies `d ≠ 0`,
  and the local-global proof of part (i) holds without needing `p ≠ q`, though distinct primes
  instantiate it directly).
* Remark 3.1 (`main.tex`, L188):
  `not_splits_rat_of_legendreSym_eq_neg_one`, `remark_3_1_neg_one_iff`,
  `remark_3_1_neg_one_pair_iff`, `remark_3_1_quat_5_29_Qi`, `remark_3_1_quat_5_19_Qi`,
  `remark_3_1_quat_7_47_Qsqrt3`.
* Corollary 3.1 (`main.tex`, L196–200):
  `cor_3_1`, `cor_3_1_model`, `example_cor_3_1_Qi_21_11`.

## Formalization notes

* In Corollary 3.1 (`main.tex`, L196), $\alpha$ is stated to be an integer under the standing
  Section 1 convention (`main.tex`, L78) $a, b \in K^{\ast} = K \setminus \{0\}$, so `hα : α ≠ 0`
  is included explicitly in `cor_3_1` and `cor_3_1_model`.
* In the commutative diagram of the proof of Theorem 3.1 (`main.tex`, L163–168), the bottom local
  direct sum omits archimedean summands and labels the archimedean restriction map $0$; this holds
  at complex places (in particular whenever $d < 0$), whereas for $d > 0$ the real places of
  $\mathbb{Q}(\sqrt{d})$ have nontrivial $2$-torsion Brauer groups on which the restriction map can
  be nonzero (`erratum_sec_3_real_quadratic_archimedean_nonzero`), while vanishing for
  $H_{\mathbb{Q}}(a, b)$ whenever $a > 0$ or $b > 0$. Likewise, the prose at L178–179, L183, L200
  refers to rational ramification of $H_{\mathbb{Q}}(p, q)$ rather than $H_{\mathbb{Q}(\sqrt{d})}$.
-/

public section

namespace Papers.arxiv_1511_07509

open scoped Quaternion TensorProduct AdicCompletionExtension
open IsDedekindDomain NumberField Polynomial QuadraticAlgebra

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-! ### Scalar extension and odd-degree splitting invariance -/

/-- If a rational quaternion algebra $H_{\mathbb{Q}}(a, b)$ splits over $\mathbb{Q}$, then its
scalar extension $H_K(a, b)$ splits over every field extension $K$ of $\mathbb{Q}$. -/
theorem quat_splits_over_extension_of_splits_rat (K : Type*) [Field K] [Algebra ℚ K] {a b : ℚ}
    (h : Nonempty (ℍ[ℚ,a,b] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) :
    Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨e⟩ := h
  rw [← eq_ratCast (algebraMap ℚ K) a, ← eq_ratCast (algebraMap ℚ K) b]
  exact ⟨(TauCeti.QuaternionAlgebra.baseChangeTwoParams ℚ K a b).symm.trans
    (((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
      (TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv ℚ K (Fin 2) ℚ)).trans
      (Algebra.TensorProduct.rid ℚ K K).mapMatrix)⟩

/-- Over any algebraic number field $K$ of odd degree $[K : \mathbb{Q}]$, a quaternion algebra
$H_K(a, b)$ with nonzero rational parameters $a, b \in \mathbb{Q}^{\ast}$ splits over $K$ if and
only if $H_{\mathbb{Q}}(a, b)$ splits over $\mathbb{Q}$. -/
theorem quat_splits_iff_of_odd_degree (K : Type) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) ↔
      Nonempty (ℍ[ℚ,a,b] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨fun hK ↦ ?_, quat_splits_over_extension_of_splits_rat K⟩
  let ua : ℚˣ := Units.mk0 a ha
  let ub : ℚˣ := Units.mk0 b hb
  let uKa : Kˣ := Units.map (algebraMap ℚ K).toMonoidHom ua
  let uKb : Kˣ := Units.map (algebraMap ℚ K).toMonoidHom ub
  have hK' : Nonempty (ℍ[K,(uKa : K),(uKb : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
    change Nonempty (ℍ[K,algebraMap ℚ K a,algebraMap ℚ K b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)
    rwa [eq_ratCast (algebraMap ℚ K) a, eq_ratCast (algebraMap ℚ K) b]
  have hbc :
      TauCeti.BrauerGroup.baseChange ℚ K (TauCeti.BrauerGroup.quaternionClass ua ub) = 1 := by
    rw [TauCeti.BrauerGroup.baseChange_quaternionClass]
    exact (TauCeti.BrauerGroup.quaternionClass_eq_one_iff uKa uKb).mpr hK'
  have hpow : TauCeti.BrauerGroup.quaternionClass ua ub ^ Module.finrank ℚ K = 1 :=
    TauCeti.BrauerGroup.pow_finrank_eq_one_of_isSeparable_of_baseChange_eq_one hbc
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_add, pow_one, pow_mul, TauCeti.BrauerGroup.quaternionClass_sq, one_pow,
    one_mul] at hpow
  exact (TauCeti.BrauerGroup.quaternionClass_eq_one_iff ua ub).mp hpow

/-! ### Local Hasse invariant scaling over quadratic extensions -/

/-- Under scalar extension from $\mathbb{Q}$ to a number field $K$, the finite Hasse invariant at a
prime $w \mid v$ scales by the local completion degree $[K_w : \mathbb{Q}_v]$. -/
theorem finiteInvAt_baseChange_rat (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (x : BrauerGroup ℚ) :
    TauCeti.BrauerGroup.finiteInvAt K w (Additive.ofMul (TauCeti.BrauerGroup.baseChange ℚ K x)) =
      Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K) •
        TauCeti.BrauerGroup.finiteInvAt ℚ v (Additive.ofMul x) := by
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have htower : TauCeti.BrauerGroup.baseChange K (w.adicCompletion K)
      (TauCeti.BrauerGroup.baseChange ℚ K x) =
      TauCeti.BrauerGroup.baseChange (v.adicCompletion ℚ) (w.adicCompletion K)
        (TauCeti.BrauerGroup.baseChange ℚ (v.adicCompletion ℚ) x) := by
    rw [← MonoidHom.comp_apply, TauCeti.BrauerGroup.baseChange_comp ℚ K (w.adicCompletion K),
      ← MonoidHom.comp_apply,
      TauCeti.BrauerGroup.baseChange_comp ℚ (v.adicCompletion ℚ) (w.adicCompletion K)]
  rw [TauCeti.BrauerGroup.finiteInvAt_ofMul_eq_localInv_baseChange,
    TauCeti.BrauerGroup.finiteInvAt_ofMul_eq_localInv_baseChange, htower,
    TauCeti.BrauerGroup.localInv_baseChange (v.adicCompletion ℚ) (w.adicCompletion K)]

private theorem natCard_liesOver_rat_prime {K : Type} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).asIdeal] :
    Nat.card {u : HeightOneSpectrum (𝓞 K) //
      u.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).asIdeal} =
        ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  set v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  have hnorm : Ideal.absNorm v.asIdeal = p := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [← hnorm]; exact Rat.HeightOneSpectrum.liesOver_span_absNorm v w.asIdeal
  have hset : v.asIdeal.primesOver (𝓞 K) = (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
    rw [← (w.asIdeal.over_def v.asIdeal).symm]
    exact Ideal.primesOver_under_ringOfIntegers_rat_eq w.asIdeal
  rw [Nat.card_congr (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v), Nat.card_coe_set_eq,
    hset]

private theorem finrank_adicCompletion_of_ncard_primesOver {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).asIdeal] :
    (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 →
      Module.finrank
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletion ℚ)
        (w.adicCompletion K) = 2) ∧
    (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 →
      Module.finrank
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).adicCompletion ℚ)
        (w.adicCompletion K) = 1) := by
  classical
  let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  change (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 →
      Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K) = 2) ∧
    (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 →
      Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K) = 1)
  let _ : Finite (v.asIdeal.primesOver (𝓞 K)) := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  let _ : Finite {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal} :=
    Finite.of_equiv _ (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v).symm
  let _ : Fintype {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  have hcard : Fintype.card {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal} =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_liesOver_rat_prime hp w
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hsub : Subsingleton {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal} :=
      Fintype.card_le_one_iff_subsingleton.mp (hcard.trans h1).le
    have hsum := v.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 K) (L := K)
    rwa [Fintype.sum_subsingleton _ ⟨w, inferInstance⟩, hK] at hsum
  · let w₀ : {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal} := ⟨w, inferInstance⟩
    obtain ⟨u', hu'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) w₀
    have hle : Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K) +
        Module.finrank (v.adicCompletion ℚ) (u'.1.adicCompletion K) ≤
        ∑ u : {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal},
          Module.finrank (v.adicCompletion ℚ) (u.1.adicCompletion K) := by
      simpa [w₀, Finset.sum_pair hu'.symm] using
        Finset.sum_le_sum_of_subset (f := fun u :
            {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal} ↦
          Module.finrank (v.adicCompletion ℚ) (u.1.adicCompletion K))
          (Finset.subset_univ ({w₀, u'} : Finset _))
    rw [v.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 K) (L := K), hK] at hle
    have hpos₁ : 0 < Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K) := Module.finrank_pos
    have hpos₂ : 0 < Module.finrank (v.adicCompletion ℚ) (u'.1.adicCompletion K) :=
      Module.finrank_pos
    omega

/-- Local Hasse invariant restriction laws for $\mathrm{Br}(\mathbb{Q}) \to \mathrm{Br}(K)$ over a
quadratic number field $K$: at a rational prime $p$, the restriction map multiplies the local
invariant by $2$ when $p\mathbb{Z}$ is inert or ramified in $\mathcal{O}_K$ (`ncard = 1`), acts as
the identity at each prime above $p$ when $p\mathbb{Z}$ splits completely in $\mathcal{O}_K$
(`ncard = 2`), and vanishes at every complex infinite place of $K$. -/
theorem brauer_local_invariant_scaling_quadratic (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (x : BrauerGroup ℚ) :
    (∀ (p : ℕ) (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
      [w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).asIdeal],
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 →
      TauCeti.BrauerGroup.finiteInvAt K w
          (Additive.ofMul (TauCeti.BrauerGroup.baseChange ℚ K x)) =
        2 • TauCeti.BrauerGroup.finiteInvAt ℚ
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩) (Additive.ofMul x)) ∧
    (∀ (p : ℕ) (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
      [w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).asIdeal],
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 →
      TauCeti.BrauerGroup.finiteInvAt K w
          (Additive.ofMul (TauCeti.BrauerGroup.baseChange ℚ K x)) =
        TauCeti.BrauerGroup.finiteInvAt ℚ
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩) (Additive.ofMul x)) ∧
    (∀ (w : InfinitePlace K), w.IsComplex →
      TauCeti.BrauerGroup.infiniteInvAt K w
        (Additive.ofMul (TauCeti.BrauerGroup.baseChange ℚ K x)) = 0) := by
  refine ⟨?_, ?_, fun w hw ↦ TauCeti.BrauerGroup.infiniteInvAt_eq_zero_of_isComplex K w hw _⟩
  · intro p hp w _ h1
    rw [finiteInvAt_baseChange_rat K ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩)
        w x, (finrank_adicCompletion_of_ncard_primesOver hK hp w).1 h1]
  · intro p hp w _ h2
    rw [finiteInvAt_baseChange_rat K ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩)
        w x, (finrank_adicCompletion_of_ncard_primesOver hK hp w).2 h2, one_nsmul]

/-- Over an imaginary quadratic field $\mathbb{Q}(\sqrt{d})$ with $d < 0$, every infinite place $w$
is complex and annihilates the archimedean Brauer invariant of every restricted rational class. -/
theorem infiniteInvAt_eq_zero_of_neg_radicand {d : ℤ} [Fact (¬ IsSquare d)] (hd : d < 0)
    (w : InfinitePlace (QuadraticAlgebra ℚ (d : ℚ) 0)) (x : BrauerGroup ℚ) :
    w.IsComplex ∧
      TauCeti.BrauerGroup.infiniteInvAt (QuadraticAlgebra ℚ (d : ℚ) 0) w
        (Additive.ofMul (TauCeti.BrauerGroup.baseChange ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) x)) =
          0 := by
  have hdQ : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd
  have hw : w.IsComplex := by
    rw [QuadraticAlgebra.eq_mk_complexEmbedding hdQ.le w, InfinitePlace.isComplex_mk_iff]
    exact QuadraticAlgebra.not_isReal_complexEmbedding hdQ
  exact ⟨hw, TauCeti.BrauerGroup.infiniteInvAt_eq_zero_of_isComplex _ w hw _⟩

/-! ### Local-global quadratic splitting bridge and ramification support -/

private theorem baseChange_rat_infiniteCompletion_eq_one {a b : ℚˣ}
    (hinf : 0 < (a : ℚ) ∨ 0 < (b : ℚ)) (v : InfinitePlace ℚ) :
    TauCeti.BrauerGroup.baseChange ℚ v.Completion (TauCeti.BrauerGroup.quaternionClass a b) =
      1 := by
  rcases v.isReal_or_isComplex with hv | hv
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
    let _ : Invertible (2 : v.Completion) :=
      ⟨e.symm (2⁻¹ : ℝ),
        by rw [← map_ofNat e.symm 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one],
        by rw [← map_ofNat e.symm 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]⟩
    have hpos : 0 < InfinitePlace.embedding_of_isReal hv (a : ℚ) ∨
        0 < InfinitePlace.embedding_of_isReal hv (b : ℚ) := by
      rw [eq_ratCast (InfinitePlace.embedding_of_isReal hv) a,
        eq_ratCast (InfinitePlace.embedding_of_isReal hv) b]
      exact hinf.imp Rat.cast_pos.mpr Rat.cast_pos.mpr
    have hu (u : ℚˣ) :
        Units.map (e : v.Completion →* ℝ) (Units.map (algebraMap ℚ v.Completion).toMonoidHom u) =
          TauCeti.unitAtRealPlace ⟨v, hv⟩ u :=
      Units.ext (by simp [e, eq_ratCast])
    have hsym : TauCeti.hilbertSymbol (Units.map (algebraMap ℚ v.Completion).toMonoidHom a)
        (Units.map (algebraMap ℚ v.Completion).toMonoidHom b) = 1 := by
      rw [← TauCeti.hilbertSymbol_units_map_ringEquiv e, hu a, hu b,
        TauCeti.hilbertSymbol_unitAtRealPlace_eq_one_iff]
      exact hpos
    rwa [TauCeti.BrauerGroup.baseChange_quaternionClass,
      TauCeti.BrauerGroup.quaternionClass_eq_one_iff,
      ← TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix]
  · rw [← TauCeti.BrauerGroup.infiniteInvAt_ofMul_eq_zero_iff]
    exact TauCeti.BrauerGroup.infiniteInvAt_eq_zero_of_isComplex ℚ v hv _

/-- If $a, b \in \mathbb{Q}^{\ast}$ satisfy $a > 0$ or $b > 0$ and every rational prime $\ell$ at
which $H_{\mathbb{Q}}(a, b)$ ramifies (has $\mathbb{Q}_{\ell}$-Hilbert symbol $-1$) does not split
in a quadratic number field $K$, then $H_K(a, b)$ splits over $K$. -/
theorem quat_rat_splits_over_quadratic_of_primes_not_split (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (a b : ℚˣ) (hinf : 0 < (a : ℚ) ∨ 0 < (b : ℚ))
    (hfin : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b) ≠ 1 →
      ((Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 K)).ncard = 1) :
    Nonempty (ℍ[K,algebraMap ℚ K a,algebraMap ℚ K b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  let x : BrauerGroup ℚ := TauCeti.BrauerGroup.quaternionClass a b
  suffices hbc : TauCeti.BrauerGroup.baseChange ℚ K x = 1 by
    rw [TauCeti.BrauerGroup.baseChange_quaternionClass] at hbc
    exact (TauCeti.BrauerGroup.quaternionClass_eq_one_iff _ _).mp hbc
  rw [TauCeti.BrauerGroup.eq_one_iff_forall_finiteInvAt_and_infiniteInvAt]
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
    let P : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
    let ℓ : ℕ := P.1
    have hℓp : ℓ.Prime := P.2
    let _ : Fact ℓ.Prime := ⟨hℓp⟩
    have hv_eq : v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓp⟩ :=
      (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v).symm
    by_cases hsym : TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b) = 1
    · have hv1 : TauCeti.BrauerGroup.baseChange ℚ (v.adicCompletion ℚ) x = 1 := by
        rw [TauCeti.BrauerGroup.baseChange_quaternionClass,
          TauCeti.BrauerGroup.quaternionClass_eq_one_iff,
          ← TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix]
        have hu (u : ℚˣ) : Units.map (algebraMap ℚ (v.adicCompletion ℚ)).toMonoidHom u =
            v.unitAtFinitePlace u := Units.ext (by simp [eq_ratCast])
        rwa [hu a, hu b, hv_eq, TauCeti.hilbertSymbol_unitAtFinitePlace_rat ⟨ℓ, hℓp⟩ a b]
      rw [finiteInvAt_baseChange_rat K v w x,
        (TauCeti.BrauerGroup.finiteInvAt_ofMul_eq_zero_iff ℚ v x).mpr hv1, smul_zero]
    · have _ : w.asIdeal.LiesOver
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓp⟩).asIdeal := by
        rw [← hv_eq]; infer_instance
      have hscale := (brauer_local_invariant_scaling_quadratic K hK x).1 ℓ hℓp w (hfin ℓ hsym)
      rw [← hv_eq] at hscale
      rw [hscale, ← map_nsmul, ← ofMul_pow, TauCeti.BrauerGroup.quaternionClass_sq, ofMul_one,
        map_zero]
  · let v : InfinitePlace ℚ := w.comap (algebraMap ℚ K)
    have _ : w.LiesOver v := InfinitePlace.liesOver_comap w
    rw [TauCeti.BrauerGroup.infiniteInvAt_ofMul_eq_zero_iff,
      ← MonoidHom.comp_apply, TauCeti.BrauerGroup.baseChange_comp ℚ K w.Completion,
      ← TauCeti.BrauerGroup.baseChange_comp ℚ v.Completion w.Completion, MonoidHom.comp_apply,
      baseChange_rat_infiniteCompletion_eq_one hinf v, map_one]

/-- For global rational units $a = m, b = n$ coming from nonzero integers $m, n \in \mathbb{Z}$ and
any odd prime $\ell \neq 2$ dividing neither $m$ nor $n$, the $\mathbb{Q}_{\ell}$-Hilbert symbol
$(m, n)_{\ell}$ equals $1$. -/
theorem hilbertSymbol_rat_intCast_eq_one_of_odd_not_dvd {a b : ℚˣ} {m n : ℤ}
    (ha : (a : ℚ) = m) (hb : (b : ℚ) = n) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hℓm : ¬ (ℓ : ℤ) ∣ m) (hℓn : ¬ (ℓ : ℤ) ∣ n) :
    TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b) = 1 := by
  have hm : m ≠ 0 := fun h0 ↦ hℓm (h0 ▸ dvd_zero _)
  have hn : n ≠ 0 := fun h0 ↦ hℓn (h0 ▸ dvd_zero _)
  have hu : Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a =
      Units.mk0 (m : ℚ_[ℓ]) (Int.cast_ne_zero.mpr hm) := Units.ext (by simp [ha])
  have hv : Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b =
      Units.mk0 (n : ℚ_[ℓ]) (Int.cast_ne_zero.mpr hn) := Units.ext (by simp [hb])
  rw [hu, hv]
  exact TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hℓ2 hℓm hℓn

/-- Any rational prime $\ell$ at which the integral quaternion algebra $H_{\mathbb{Q}}(m, n)$
ramifies must satisfy $\ell = 2$, $\ell \mid m$, or $\ell \mid n$ (equivalently $\ell \mid 2mn$). -/
theorem ramified_prime_eq_two_or_dvd {a b : ℚˣ} {m n : ℤ} (ha : (a : ℚ) = m) (hb : (b : ℚ) = n)
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hram : TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b) ≠ 1) :
    ℓ = 2 ∨ (ℓ : ℤ) ∣ m ∨ (ℓ : ℤ) ∣ n := by
  by_contra hnot
  push Not at hnot
  exact hram (hilbertSymbol_rat_intCast_eq_one_of_odd_not_dvd ha hb hnot.1 hnot.2.1 hnot.2.2)

/-- If $p$ is an odd prime and $m \in \mathbb{Z}$ is coprime to $p$ with $(m / p) = -1$, then the
rational quaternion algebra $H_{\mathbb{Q}}(m, p)$ ramifies at $p$ and hence does not split over
$\mathbb{Q}$. -/
theorem not_splits_rat_of_legendreSym_eq_neg_one {m : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hpm : ¬ (p : ℤ) ∣ m) (hleg : legendreSym p m = -1) :
    ¬ Nonempty (ℍ[ℚ,(m : ℚ),(p : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hsplit
  have hm0 : m ≠ 0 := fun h0 ↦ hpm (h0 ▸ dvd_zero _)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨x, y, hxy⟩ :=
    (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
      (Units.mk0 (m : ℚ) (Int.cast_ne_zero.mpr hm0)) (Units.mk0 (p : ℚ) hp0)).mp hsplit
  let um : ℚ_[p]ˣ := Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.mpr hm0)
  let up : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpadic :
      Nonempty (ℍ[ℚ_[p],(um : ℚ_[p]),(up : ℚ_[p])] ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq um up).mpr
      ⟨(x : ℚ_[p]), (y : ℚ_[p]), by simpa [um, up] using congrArg (algebraMap ℚ ℚ_[p]) hxy⟩
  have hsym1 : TauCeti.hilbertSymbol um up = 1 :=
    (TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix um up).mpr hpadic
  have hval : ((TauCeti.hilbertSymbol um up : ℤˣ) : ℤ) = legendreSym p m :=
    TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym hp2 hpm
  rw [hsym1, Units.val_one, hleg] at hval
  omega

/-! ### Prime non-splitting criteria in quadratic number fields -/

/-- A squarefree integer $d \neq 1$ is neither $0$ nor a square in $\mathbb{Z}$. -/
theorem not_isSquare_of_squarefree_ne_one {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    ¬ IsSquare d := by
  rintro ⟨k, rfl⟩
  exact not_isSquare_intCast_of_squarefree_of_ne_one hsf hd1 ⟨(k : ℚ), by push_cast; ring⟩

/-- For a quadratic number field $K = \mathbb{Q}(\sqrt{d})$ with squarefree radicand $d$ and any
odd prime $p \neq 2$, the Legendre symbol of the field discriminant $\Delta_K$ modulo $p$ agrees
with the Legendre symbol $(d / p)$. -/
theorem legendreSym_discr_eq_legendreSym {K : Type} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (NumberField.discr K) = legendreSym p d := by
  by_cases hd4 : d % 4 = 1
  · rw [NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4]
  · rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4]
    have h4 : (4 * d : ℤ) = 2 * 2 * d := by ring
    have h20 : ((2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hp_dvd : p ∣ 2 := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hp_dvd)
    rw [h4, legendreSym.mul, legendreSym.mul, ← sq, legendreSym.sq_one p h20, one_mul]

/-- If $d$ is squarefree and $d \not\equiv 1 \pmod{8}$, then $2$ does not split in
$K = \mathbb{Q}(\sqrt{d})$: a unique prime ideal of $\mathcal{O}_K$ lies over $2\mathbb{Z}$. -/
theorem ncard_primesOver_two_eq_one_of_mod_eight_ne_one {K : Type} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd8 : d % 8 ≠ 1) :
    ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
  by_cases hd4 : d % 4 = 1
  · rw [NumberField.ncard_primesOver_two_of_mod_four_eq_one hmin hgen hd4,
      ite_eq_right_iff.mpr fun h ↦ (hd8 h).elim]
  · have hK : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
    have hdiscr : NumberField.discr K = 4 * d :=
      NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4
    have hram : 2 ∈ NumberField.ramifiedPrimes K :=
      (NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two).mpr ⟨2 * d, by omega⟩
    exact NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK hram

/-- If $d$ is squarefree and $p$ is an odd prime with $(\Delta_K / p) \neq 1$, then $p$ is either
ramified or inert in $K = \mathbb{Q}(\sqrt{d})$, so a unique prime ideal of $\mathcal{O}_K$ lies
over $p\mathbb{Z}$. -/
theorem ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one {K : Type} [Field K]
    [NumberField K] {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hleg : legendreSym p (NumberField.discr K) ≠ 1) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
  have hK : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  by_cases hpd : (p : ℤ) ∣ d
  · have hdvd_discr : (p : ℤ) ∣ NumberField.discr K := by
      by_cases hd4 : d % 4 = 1
      · rwa [NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4]
      · rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4]
        exact dvd_mul_of_dvd_right hpd 4
    have hram : p ∈ NumberField.ramifiedPrimes K :=
      (NumberField.mem_ramifiedPrimes_iff_dvd_discr Fact.out).mpr hdvd_discr
    exact NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK hram
  · have hleg_d : legendreSym p d ≠ 1 := by
      rwa [← legendreSym_discr_eq_legendreSym hmin hgen hsf hp2]
    have hne2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≠ 2 := by
      rw [← hK]
      exact mt (NumberField.ncard_primesOver_quadratic_iff hmin hgen hp2 hpd).mp hleg_d
    exact (NumberField.ncard_primesOver_eq_one_or_eq_two hK p).resolve_right hne2

/-! ### Main splitting theorems and corollary over quadratic fields -/

/-- Let $K = \mathbb{Q}(\sqrt{d})$ be a quadratic number field with squarefree $d \neq 1$ and
$d \not\equiv 1 \pmod{8}$, and let $p, q \geq 3$ be odd primes. If $(\Delta_K / p) \neq 1$ and
$(\Delta_K / q) \neq 1$, then the quaternion algebra $H_K(p, q)$ splits over $K$. -/
theorem thm_3_1_i (K : Type) [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd8 : d % 8 ≠ 1) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p ≥ 3) (hq3 : q ≥ 3) (hleg_p : legendreSym p (NumberField.discr K) ≠ 1)
    (hleg_q : legendreSym q (NumberField.discr K) ≠ 1) :
    Nonempty (ℍ[K,(p : K),(q : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hK : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  let up : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
  let uq : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hsplit := quat_rat_splits_over_quadratic_of_primes_not_split K hK up uq
    (Or.inl (Nat.cast_pos.mpr hp.pos)) fun ℓ _ hram ↦ by
      rcases ramified_prime_eq_two_or_dvd (m := p) (n := q) (by simp [up]) (by simp [uq]) hram
        with rfl | hℓp | hℓq
      · exact ncard_primesOver_two_eq_one_of_mod_eight_ne_one hmin hgen hsf hd8
      · obtain rfl : ℓ = p := (Nat.prime_dvd_prime_iff_eq Fact.out hp).mp (Int.ofNat_dvd.mp hℓp)
        exact ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one hmin hgen hsf
          (by omega) hleg_p
      · obtain rfl : ℓ = q := (Nat.prime_dvd_prime_iff_eq Fact.out hq).mp (Int.ofNat_dvd.mp hℓq)
        exact ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one hmin hgen hsf
          (by omega) hleg_q
  have hp_cast : (p : K) = algebraMap ℚ K (up : ℚ) := by simp [up]
  have hq_cast : (q : K) = algebraMap ℚ K (uq : ℚ) := by simp [uq]
  rwa [hp_cast, hq_cast]

/-- Model formulation of odd-prime quaternion splitting over `QuadraticAlgebra ℚ (d : ℚ) 0`: for
squarefree $d \neq 1$ with $d \not\equiv 1 \pmod{8}$ and odd primes $p, q \geq 3$ whose Legendre
symbols on $\Delta_{\mathbb{Q}(\sqrt{d})}$ are not $1$, $H_{\mathbb{Q}(\sqrt{d})}(p, q)$ splits. -/
theorem thm_3_1_i_model {d : ℤ} (hd1 : d ≠ 1) (hsf : Squarefree d) (hd8 : d % 8 ≠ 1)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp3 : p ≥ 3) (hq3 : q ≥ 3) :
    let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hsf hd1⟩
    legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) ≠ 1 →
      legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) ≠ 1 →
        Nonempty (ℍ[QuadraticAlgebra ℚ (d : ℚ) 0,(p : QuadraticAlgebra ℚ (d : ℚ) 0),
            (q : QuadraticAlgebra ℚ (d : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (d : ℚ) 0]
          Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hsf hd1⟩
  exact thm_3_1_i (QuadraticAlgebra ℚ (d : ℚ) 0)
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d))
    hsf hd8 hp3 hq3

/-- Let $K = \mathbb{Q}(\sqrt{d})$ be a quadratic number field with squarefree $d \neq 1$ and
$d \not\equiv 1 \pmod{8}$, and let $q \geq 3$ be an odd prime. If $(\Delta_K / q) \neq 1$, then the
quaternion algebra $H_K(2, q)$ splits over $K$. -/
theorem thm_3_1_ii (K : Type) [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd8 : d % 8 ≠ 1) {q : ℕ} [Fact q.Prime] (hq3 : q ≥ 3)
    (hleg_q : legendreSym q (NumberField.discr K) ≠ 1) :
    Nonempty (ℍ[K,(2 : K),(q : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  have hq : q.Prime := Fact.out
  have hK : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero
  let uq : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hsplit := quat_rat_splits_over_quadratic_of_primes_not_split K hK u2 uq
    (Or.inl two_pos) fun ℓ _ hram ↦ by
      rcases ramified_prime_eq_two_or_dvd (m := 2) (n := q) (by simp [u2]) (by simp [uq]) hram
        with rfl | hℓ2 | hℓq
      · exact ncard_primesOver_two_eq_one_of_mod_eight_ne_one hmin hgen hsf hd8
      · obtain rfl : ℓ = 2 :=
          (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp (Int.ofNat_dvd.mp hℓ2)
        exact ncard_primesOver_two_eq_one_of_mod_eight_ne_one hmin hgen hsf hd8
      · obtain rfl : ℓ = q := (Nat.prime_dvd_prime_iff_eq Fact.out hq).mp (Int.ofNat_dvd.mp hℓq)
        exact ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one hmin hgen hsf
          (by omega) hleg_q
  have h2_cast : (2 : K) = algebraMap ℚ K (u2 : ℚ) := by simp [u2]
  have hq_cast : (q : K) = algebraMap ℚ K (uq : ℚ) := by simp [uq]
  rwa [h2_cast, hq_cast]

/-- Model formulation of dyadic-prime quaternion splitting over `QuadraticAlgebra ℚ (d : ℚ) 0`: for
squarefree $d \neq 1$ with $d \not\equiv 1 \pmod{8}$ and an odd prime $q \geq 3$ with
$(\Delta_{\mathbb{Q}(\sqrt{d})} / q) \neq 1$, $H_{\mathbb{Q}(\sqrt{d})}(2, q)$ splits. -/
theorem thm_3_1_ii_model {d : ℤ} (hd1 : d ≠ 1) (hsf : Squarefree d) (hd8 : d % 8 ≠ 1)
    {q : ℕ} [Fact q.Prime] (hq3 : q ≥ 3) :
    let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hsf hd1⟩
    legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) ≠ 1 →
      Nonempty (ℍ[QuadraticAlgebra ℚ (d : ℚ) 0,(2 : QuadraticAlgebra ℚ (d : ℚ) 0),
          (q : QuadraticAlgebra ℚ (d : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (d : ℚ) 0]
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hsf hd1⟩
  exact thm_3_1_ii (QuadraticAlgebra ℚ (d : ℚ) 0)
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d))
    hsf hd8 hq3

/-- Let $K = \mathbb{Q}(\sqrt{d})$ be a quadratic number field with squarefree $d \neq 1$ and
$d \not\equiv 1 \pmod{8}$, let $\alpha$ be a nonzero integer, and let $p$ be an odd prime. If
$(\Delta_K / p) \neq 1$ and $(\Delta_K / q) \neq 1$ for every odd prime divisor $q$ of $\alpha$,
then the quaternion algebra $H_K(\alpha, p)$ splits over $K$. -/
theorem cor_3_1 (K : Type) [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd8 : d % 8 ≠ 1) {α : ℤ} (hα : α ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hleg_p : legendreSym p (NumberField.discr K) ≠ 1)
    (hleg_α : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → (q : ℤ) ∣ α →
      legendreSym q (NumberField.discr K) ≠ 1) :
    Nonempty (ℍ[K,(α : K),(p : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  have hp : p.Prime := Fact.out
  have hK : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  let uα : ℚˣ := Units.mk0 (α : ℚ) (Int.cast_ne_zero.mpr hα)
  let up : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hsplit := quat_rat_splits_over_quadratic_of_primes_not_split K hK uα up
    (Or.inr (Nat.cast_pos.mpr hp.pos)) fun ℓ _ hram ↦ by
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        exact ncard_primesOver_two_eq_one_of_mod_eight_ne_one hmin hgen hsf hd8
      · rcases ramified_prime_eq_two_or_dvd (m := α) (n := p) (by simp [uα]) (by simp [up]) hram
          with h2 | hℓα | hℓp
        · exact (hℓ2 h2).elim
        · exact ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one hmin hgen hsf hℓ2
            (hleg_α ℓ hℓ2 hℓα)
        · obtain rfl : ℓ = p := (Nat.prime_dvd_prime_iff_eq Fact.out hp).mp (Int.ofNat_dvd.mp hℓp)
          exact ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one hmin hgen hsf hp2 hleg_p
  have hα_cast : (α : K) = algebraMap ℚ K (uα : ℚ) := by simp [uα]
  have hp_cast : (p : K) = algebraMap ℚ K (up : ℚ) := by simp [up]
  rwa [hα_cast, hp_cast]

/-- Model formulation of integral-parameter quaternion splitting over
`QuadraticAlgebra ℚ (d : ℚ) 0` for a nonzero integer $\alpha$ and odd prime $p$. -/
theorem cor_3_1_model {d : ℤ} (hd1 : d ≠ 1) (hsf : Squarefree d) (hd8 : d % 8 ≠ 1)
    {α : ℤ} (hα : α ≠ 0) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hsf hd1⟩
    legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) ≠ 1 →
      (∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → (q : ℤ) ∣ α →
        legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) ≠ 1) →
        Nonempty (ℍ[QuadraticAlgebra ℚ (d : ℚ) 0,(α : QuadraticAlgebra ℚ (d : ℚ) 0),
            (p : QuadraticAlgebra ℚ (d : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (d : ℚ) 0]
          Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hsf hd1⟩
  exact cor_3_1 (QuadraticAlgebra ℚ (d : ℚ) 0)
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d))
    hsf hd8 hα hp2

/-! ### Concrete splitting examples and converse counterexamples -/

private theorem squarefree_neg_one : Squarefree (-1 : ℤ) :=
  fun x hx ↦ isUnit_of_dvd_unit (dvd_trans (dvd_mul_left x x) hx) isUnit_one.neg

private theorem squarefree_three : Squarefree (3 : ℤ) :=
  Int.prime_three.squarefree

/-- Scoped nonsquare witness for `-1 : ℤ`. -/
scoped instance instFactNotIsSquareNegOneInt : Fact (¬ IsSquare (-1 : ℤ)) :=
  ⟨not_isSquare_of_squarefree_ne_one squarefree_neg_one (by decide)⟩

/-- Scoped nonsquare witness for `-1 : ℚ`, equipping `QuadraticAlgebra ℚ (-1) 0` with `Field`. -/
scoped instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by linarith [mul_self_nonneg r]⟩

/-- Scoped nonsquare witness for `3 : ℤ`. -/
scoped instance instFactNotIsSquareThreeInt : Fact (¬ IsSquare (3 : ℤ)) :=
  ⟨not_isSquare_of_squarefree_ne_one squarefree_three (by decide)⟩

/-- Scoped nonsquare witness for `3 : ℚ`, equipping `QuadraticAlgebra ℚ 3 0` with `Field`. -/
scoped instance instFactNotIsSquareThreeRat : Fact (¬ IsSquare (3 : ℚ)) :=
  ⟨by simpa using (inferInstance : Fact (¬ IsSquare ((3 : ℤ) : ℚ))).out⟩

/-- Scoped primality witness for `5`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality witness for `7`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Scoped primality witness for `11`. -/
scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Scoped primality witness for `19`. -/
scoped instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Scoped primality witness for `29`. -/
scoped instance instFactPrimeTwentyNine : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Scoped primality witness for `47`. -/
scoped instance instFactPrimeFortySeven : Fact (Nat.Prime 47) := ⟨by decide⟩

private theorem discr_gaussian : NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0) = -4 := by
  simpa using QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -1)
    squarefree_neg_one (by decide)

private theorem discr_sqrt_three : NumberField.discr (QuadraticAlgebra ℚ (3 : ℚ) 0) = 12 := by
  simpa using QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := 3)
    squarefree_three (by decide)

/-- The quaternion algebra $H_{\mathbb{Q}}(11, 47)$ does not split over $\mathbb{Q}$, whereas its
scalar extension $H_{\mathbb{Q}(i)}(11, 47)$ splits over $\mathbb{Q}(i)$. -/
theorem example_sec_3_quat_11_47 :
    ¬ Nonempty (ℍ[ℚ,(11 : ℚ),(47 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      Nonempty (ℍ[QuadraticAlgebra ℚ (-1 : ℚ) 0,(11 : QuadraticAlgebra ℚ (-1 : ℚ) 0),
          (47 : QuadraticAlgebra ℚ (-1 : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (-1 : ℚ) 0]
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1 : ℚ) 0)) := by
  refine ⟨?_, ?_⟩
  · exact not_splits_rat_of_legendreSym_eq_neg_one (m := 11) (p := 47) (by decide) (by decide)
      (by decide)
  · have h11 : legendreSym 11 (-4) ≠ 1 := by decide
    have h47 : legendreSym 47 (-4) ≠ 1 := by decide
    exact thm_3_1_i_model (d := -1) (by decide) squarefree_neg_one (by decide)
      (p := 11) (q := 47) (by decide) (by decide)
      (by simpa [discr_gaussian] using h11) (by simpa [discr_gaussian] using h47)

/-- For the Gaussian field $K = \mathbb{Q}(i)$ (`d = -1`), the field discriminant is
$\Delta_K = -4$, and for any odd prime $p$ the condition $(\Delta_K / p) \neq 1$ is equivalent to
$p \equiv 3 \pmod{4}$. -/
theorem remark_3_1_neg_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0) = -4 ∧
      (legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0)) ≠ 1 ↔ p % 4 = 3) := by
  have hp : p.Prime := Fact.out
  refine ⟨discr_gaussian, ?_⟩
  rw [discr_gaussian]
  have h4 : (-4 : ℤ) = 2 * 2 * (-1) := by ring
  have h20 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hp_dvd : p ∣ 2 := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd)
  rw [h4, legendreSym.mul, legendreSym.mul, ← sq, legendreSym.sq_one p h20, one_mul,
    legendreSym.at_neg_one hp2]
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
  · rw [ZMod.χ₄_nat_mod_four, h1]; decide
  · rw [ZMod.χ₄_nat_mod_four, h3]; decide

/-- Over $K = \mathbb{Q}(i)$, for any two odd primes $p, q \neq 2$, the pair of conditions
$(\Delta_K / p) \neq 1$ and $(\Delta_K / q) \neq 1$ is equivalent to
$p \equiv 3 \pmod{4}$ and $q \equiv 3 \pmod{4}$. -/
theorem remark_3_1_neg_one_pair_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    (legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0)) ≠ 1 ∧
      legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0)) ≠ 1) ↔
      p % 4 = 3 ∧ q % 4 = 3 :=
  and_congr (remark_3_1_neg_one_iff hp2).2 (remark_3_1_neg_one_iff hq2).2

/-- Counterexample to converse necessity over $\mathbb{Q}(i)$ with both primes congruent to
$1 \pmod{4}$: $5 \equiv 1 \pmod{4}$ and $29 \equiv 1 \pmod{4}$ both have Legendre symbol $+1$ on
$\Delta_{\mathbb{Q}(i)} = -4$, yet $H_{\mathbb{Q}(i)}(5, 29)$ splits. -/
theorem remark_3_1_quat_5_29_Qi :
    5 % 4 = 1 ∧ 29 % 4 = 1 ∧
      legendreSym 5 (NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0)) = 1 ∧
      legendreSym 29 (NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0)) = 1 ∧
      Nonempty (ℍ[QuadraticAlgebra ℚ (-1 : ℚ) 0,(5 : QuadraticAlgebra ℚ (-1 : ℚ) 0),
          (29 : QuadraticAlgebra ℚ (-1 : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (-1 : ℚ) 0]
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1 : ℚ) 0)) := by
  have h5 : legendreSym 5 (-4) = 1 := by decide
  have h29 : legendreSym 29 (-4) = 1 := by decide
  refine ⟨by decide, by decide, by rw [discr_gaussian]; exact h5,
    by rw [discr_gaussian]; exact h29, ?_⟩
  let u5 : (QuadraticAlgebra ℚ (-1 : ℚ) 0)ˣ :=
    Units.mk0 (5 : QuadraticAlgebra ℚ (-1 : ℚ) 0) (by norm_num)
  let u29 : (QuadraticAlgebra ℚ (-1 : ℚ) 0)ˣ :=
    Units.mk0 (29 : QuadraticAlgebra ℚ (-1 : ℚ) 0) (by norm_num)
  exact (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
    u5 u29).mpr ⟨7, 2, by norm_num [u5, u29]⟩

/-- Counterexample to converse necessity over $\mathbb{Q}(i)$ with mixed residue classes modulo $4$:
$5 \equiv 1 \pmod{4}$ and $19 \equiv 3 \pmod{4}$, yet $H_{\mathbb{Q}(i)}(5, 19)$ splits. -/
theorem remark_3_1_quat_5_19_Qi :
    5 % 4 = 1 ∧ 19 % 4 = 3 ∧
      legendreSym 5 (NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0)) = 1 ∧
      legendreSym 19 (NumberField.discr (QuadraticAlgebra ℚ (-1 : ℚ) 0)) = -1 ∧
      Nonempty (ℍ[QuadraticAlgebra ℚ (-1 : ℚ) 0,(5 : QuadraticAlgebra ℚ (-1 : ℚ) 0),
          (19 : QuadraticAlgebra ℚ (-1 : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (-1 : ℚ) 0]
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1 : ℚ) 0)) := by
  have h5 : legendreSym 5 (-4) = 1 := by decide
  have h19 : legendreSym 19 (-4) = -1 := by decide
  refine ⟨by decide, by decide, by rw [discr_gaussian]; exact h5,
    by rw [discr_gaussian]; exact h19, ?_⟩
  let u5 : (QuadraticAlgebra ℚ (-1 : ℚ) 0)ˣ :=
    Units.mk0 (5 : QuadraticAlgebra ℚ (-1 : ℚ) 0) (by norm_num)
  let u19 : (QuadraticAlgebra ℚ (-1 : ℚ) 0)ˣ :=
    Units.mk0 (19 : QuadraticAlgebra ℚ (-1 : ℚ) 0) (by norm_num)
  exact (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
    u5 u19).mpr ⟨8, 3, by norm_num [u5, u19]⟩

/-- Over $K = \mathbb{Q}(\sqrt{3})$, $(\Delta_K / 7) \neq 1$ while $(\Delta_K / 47) = 1$;
nonetheless $H_{\mathbb{Q}(\sqrt{3})}(7, 47)$ splits over $\mathbb{Q}(\sqrt{3})$, whereas
$H_{\mathbb{Q}}(7, 47)$ does not split over $\mathbb{Q}$. -/
theorem remark_3_1_quat_7_47_Qsqrt3 :
    legendreSym 7 (NumberField.discr (QuadraticAlgebra ℚ (3 : ℚ) 0)) ≠ 1 ∧
      legendreSym 47 (NumberField.discr (QuadraticAlgebra ℚ (3 : ℚ) 0)) = 1 ∧
      Nonempty (ℍ[QuadraticAlgebra ℚ (3 : ℚ) 0,(7 : QuadraticAlgebra ℚ (3 : ℚ) 0),
          (47 : QuadraticAlgebra ℚ (3 : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (3 : ℚ) 0]
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (3 : ℚ) 0)) ∧
      ¬ Nonempty (ℍ[ℚ,(7 : ℚ),(47 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  have h7 : legendreSym 7 12 ≠ 1 := by decide
  have h47 : legendreSym 47 12 = 1 := by decide
  have hleg47_7 : legendreSym 47 7 = 1 := by decide
  have hleg7 : legendreSym 7 (NumberField.discr (QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0)) ≠ 1 := by
    simpa [discr_sqrt_three] using h7
  refine ⟨by rw [discr_sqrt_three]; exact h7, by rw [discr_sqrt_three]; exact h47, ?_, ?_⟩
  · let K := QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0
    have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (R := ℚ) ((3 : ℤ) : ℚ) 0
    let u7 : ℚˣ := Units.mk0 (7 : ℚ) (by norm_num)
    let u47 : ℚˣ := Units.mk0 (47 : ℚ) (by norm_num)
    have hmin := QuadraticAlgebra.minpoly_integralSqrt_omega (d := 3)
    have hgen := QuadraticAlgebra.adjoin_integralSqrt_omega (d := 3)
    have hpos7 : (0 : ℚ) < (u7 : ℚ) := by simp [u7]
    exact quat_rat_splits_over_quadratic_of_primes_not_split K hK u7 u47
      (Or.inl hpos7) fun ℓ _ hram ↦ by
        rcases ramified_prime_eq_two_or_dvd (m := 7) (n := 47) (by simp [u7]) (by simp [u47]) hram
          with rfl | hℓ7 | hℓ47
        · exact ncard_primesOver_two_eq_one_of_mod_eight_ne_one hmin hgen squarefree_three
            (by decide)
        · obtain rfl : ℓ = 7 :=
            (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp (Int.ofNat_dvd.mp hℓ7)
          exact ncard_primesOver_odd_eq_one_of_legendreSym_discr_ne_one hmin hgen
            squarefree_three (by decide) hleg7
        · exfalso
          obtain rfl : ℓ = 47 :=
            (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp (Int.ofNat_dvd.mp hℓ47)
          have hv7 : Units.map (algebraMap ℚ ℚ_[47]).toMonoidHom u7 =
              Units.mk0 ((7 : ℤ) : ℚ_[47]) (by norm_num) := Units.ext (by simp [u7])
          have hv47 : Units.map (algebraMap ℚ ℚ_[47]).toMonoidHom u47 =
              Units.mk0 ((47 : ℤ) : ℚ_[47]) (by norm_num) := Units.ext (by simp [u47])
          have h47_val : ((TauCeti.hilbertSymbol
              (Units.map (algebraMap ℚ ℚ_[47]).toMonoidHom u7)
              (Units.map (algebraMap ℚ ℚ_[47]).toMonoidHom u47) : ℤˣ) : ℤ) =
              legendreSym 47 7 := by
            rw [hv7, hv47]
            exact TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym (p := 47) (by decide)
              (n := 7) (by decide)
          rw [hleg47_7] at h47_val
          exact hram (Units.ext h47_val)
  · rintro ⟨e⟩
    exact not_splits_rat_of_legendreSym_eq_neg_one (m := 47) (p := 7) (by decide) (by decide)
      (by decide) ⟨(_root_.QuaternionAlgebra.swapEquiv (47 : ℚ) (7 : ℚ)).trans e⟩

/-- Concrete witness for Theorem 3.1(ii) over $K = \mathbb{Q}(\sqrt{3})$ ($d = 3 > 0$,
$3 \not\equiv 1 \pmod 8$, $q = 7$): since $(12 / 7) = -1 \ne 1$, $H_{\mathbb{Q}(\sqrt{3})}(2, 7)$
splits over $\mathbb{Q}(\sqrt{3})$. -/
theorem example_thm_3_1_ii_Qsqrt3_2_7 :
    legendreSym 7 (NumberField.discr (QuadraticAlgebra ℚ (3 : ℚ) 0)) ≠ 1 ∧
      Nonempty (ℍ[QuadraticAlgebra ℚ (3 : ℚ) 0, (2 : QuadraticAlgebra ℚ (3 : ℚ) 0),
          (7 : QuadraticAlgebra ℚ (3 : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (3 : ℚ) 0]
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (3 : ℚ) 0)) := by
  have h7 : legendreSym 7 12 ≠ 1 := by decide
  have hleg7 : legendreSym 7 (NumberField.discr (QuadraticAlgebra ℚ (3 : ℚ) 0)) ≠ 1 := by
    simpa [discr_sqrt_three] using h7
  exact ⟨hleg7, thm_3_1_ii_model (d := 3) (by decide) squarefree_three (by decide) (q := 7)
    (by decide) hleg7⟩

/-- Concrete witness for Corollary 3.1 over $K = \mathbb{Q}(i)$ ($d = -1$,
$\alpha = 21 = 3 \cdot 7$, $p = 11$): every odd prime divisor $q \in \{3, 7\}$ of $21$ as well as
$p = 11$ satisfies $(\Delta_K / \cdot) \ne 1$, so $H_{\mathbb{Q}(i)}(21, 11)$ splits over
$\mathbb{Q}(i)$. -/
theorem example_cor_3_1_Qi_21_11 :
    Nonempty (ℍ[QuadraticAlgebra ℚ (-1 : ℚ) 0, (21 : QuadraticAlgebra ℚ (-1 : ℚ) 0),
        (11 : QuadraticAlgebra ℚ (-1 : ℚ) 0)] ≃ₐ[QuadraticAlgebra ℚ (-1 : ℚ) 0]
      Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1 : ℚ) 0)) := by
  have h3 : legendreSym 3 (-4) ≠ 1 := by decide
  have h7 : legendreSym 7 (-4) ≠ 1 := by decide
  have h11 : legendreSym 11 (-4) ≠ 1 := by decide
  refine cor_3_1_model (d := -1) (by decide) squarefree_neg_one (by decide) (α := 21) (by decide)
    (p := 11) (by decide) (by simpa [discr_gaussian] using h11) fun q hq_inst _ hq21 ↦ ?_
  have hq : q.Prime := hq_inst.out
  have hq_nat : q ∣ 3 * 7 := Int.ofNat_dvd.mp hq21
  have hdiscr : NumberField.discr (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = -4 := by
    simpa using discr_gaussian
  rw [hdiscr]
  rcases hq.dvd_mul.mp hq_nat with hq3 | hq7
  · obtain rfl : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    exact h3
  · obtain rfl : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hq7
    exact h7

/-- Counterexample to the archimedean column of the Section 3 restriction diagram when $d > 0$:
for the real quadratic field $K = \mathbb{Q}(\sqrt{3})$ ($d = 3$, squarefree, $3 \ne 1$,
$3 \not\equiv 1 \pmod 8$), there exists a real infinite place $w$ of $K$ where the restriction of
$[H_{\mathbb{Q}}(-1, -1)] \in \mathrm{Br}(\mathbb{Q})$ has nonzero archimedean invariant
(refuting a zero archimedean restriction map for $d > 0$). Moreover,
$H_{\mathbb{Q}(\sqrt{3})}(7, 47)$ is unramified everywhere over $K$ while $H_{\mathbb{Q}}(7, 47)$
ramifies at $2$ and $7$ (and is unramified at $47$, since $(7/47) = +1$; the theorem verifies
ramification at $7$ explicitly). -/
theorem erratum_sec_3_real_quadratic_archimedean_nonzero :
    let K := QuadraticAlgebra ℚ (3 : ℚ) 0
    (∃ w : InfinitePlace K, w.IsReal ∧
      TauCeti.BrauerGroup.infiniteInvAt K w
        (Additive.ofMul (TauCeti.BrauerGroup.baseChange ℚ K
          (TauCeti.BrauerGroup.quaternionClass (-1 : ℚˣ) (-1 : ℚˣ)))) ≠ 0) ∧
      TauCeti.BrauerGroup.baseChange ℚ K
        (TauCeti.BrauerGroup.quaternionClass
          (Units.mk0 (7 : ℚ) (by norm_num)) (Units.mk0 (47 : ℚ) (by norm_num))) = 1 ∧
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[7]).toMonoidHom (Units.mk0 (7 : ℚ) (by norm_num)))
        (Units.map (algebraMap ℚ ℚ_[7]).toMonoidHom (Units.mk0 (47 : ℚ) (by norm_num))) ≠ 1 := by
  intro K
  have hnot_tc : ¬ IsTotallyComplex K := fun htc ↦
    absurd (QuadraticAlgebra.isTotallyComplex_iff.mp htc) (by norm_num)
  have hreal : ∃ w : InfinitePlace K, w.IsReal := by
    by_contra! hall
    exact hnot_tc ⟨fun w ↦ InfinitePlace.not_isReal_iff_isComplex.mp (hall w)⟩
  obtain ⟨w, hw⟩ := hreal
  refine ⟨⟨w, hw, fun hzero ↦ ?_⟩, ?_, ?_⟩
  · rw [TauCeti.BrauerGroup.infiniteInvAt_ofMul_eq_zero_iff] at hzero
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let _ : Invertible (2 : w.Completion) :=
      ⟨e.symm (2⁻¹ : ℝ),
        by rw [← map_ofNat e.symm 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one],
        by rw [← map_ofNat e.symm 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]⟩
    have hq :
        TauCeti.BrauerGroup.quaternionClass (-1 : w.Completionˣ) (-1 : w.Completionˣ) = 1 := by
      simpa [TauCeti.BrauerGroup.baseChange_quaternionClass] using hzero
    rw [TauCeti.BrauerGroup.quaternionClass_eq_one_iff,
      TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq] at hq
    obtain ⟨x, y, hxy⟩ := hq
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add] at hxy
    have hreal_eq : (-1 : ℝ) = (e x) ^ 2 + (e y) ^ 2 := by
      have := congrArg e hxy
      rwa [map_neg, map_one, map_add, map_pow, map_pow] at this
    nlinarith [sq_nonneg (e x), sq_nonneg (e y)]
  · rw [TauCeti.BrauerGroup.baseChange_quaternionClass,
      TauCeti.BrauerGroup.quaternionClass_eq_one_iff]
    exact remark_3_1_quat_7_47_Qsqrt3.2.2.1
  · let u7 : ℚˣ := Units.mk0 (7 : ℚ) (by norm_num)
    let u47 : ℚˣ := Units.mk0 (47 : ℚ) (by norm_num)
    have hv7 : Units.map (algebraMap ℚ ℚ_[7]).toMonoidHom u7 =
        Units.mk0 ((7 : ℤ) : ℚ_[7]) (by norm_num) := Units.ext (by simp [u7])
    have hv47 : Units.map (algebraMap ℚ ℚ_[7]).toMonoidHom u47 =
        Units.mk0 ((47 : ℤ) : ℚ_[7]) (by norm_num) := Units.ext (by simp [u47])
    have hval : ((TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[7]).toMonoidHom u7)
        (Units.map (algebraMap ℚ ℚ_[7]).toMonoidHom u47) : ℤˣ) : ℤ) =
        legendreSym 7 47 := by
      rw [hv7, hv47, TauCeti.hilbertSymbol_comm]
      exact TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym (p := 7) (by decide)
        (n := 47) (by decide)
    have hleg : legendreSym 7 47 = -1 := by decide
    rw [hleg] at hval
    intro h1
    rw [h1, Units.val_one] at hval
    omega

end Papers.arxiv_1511_07509
