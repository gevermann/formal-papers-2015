module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah El Farissi, Zinelâabidine
   Latreuch, Benharrat Belaïdi, Asim Asiri, "On The Problem Of Entire Functions That Share a
   Small Function With Their Difference Operators", arXiv:1507.08337 (v1),
   https://arxiv.org/abs/1507.08337. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.ZeroExponent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Complex.TumuraClunie.Basic
import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.RationalFunction
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Theorem A of `arXiv:1507.08337v1` (Li–Yang 2001)

Self-contained formalization under standard Lean axioms of `Theorem A` (`[14]`, P. Li and
C. C. Yang, *J. Math. Anal. Appl.* 253 (2001), 50–57) as stated in Section 1 of *On The Problem
Of Entire Functions That Share a Small Function With Their Difference Operators*
(`arXiv:1507.08337v1`):

* `Papers.arxiv_1507_08337.theorem_A` — if `f` is a nonconstant entire function, `a ≠ 0` is a
  finite complex constant, `1 ≤ n`, and `f`, `iteratedDeriv n f`, `iteratedDeriv (n + 1) f`
  share `a` CM, then `f = deriv f`.

## Proof architecture

1. **Polynomial exclusion**: a nonconstant polynomial `f` has `deg(f⁽ⁿ⁾ - a) < deg(f - a)`,
   contradicting CM sharing of `a` with `iteratedDeriv n f`; hence `f` is transcendental.
2. **Zero-free quotients**: since `f - a`, `f⁽ⁿ⁾ - a`, and `f⁽ⁿ⁺¹⁾ - a` share `0` CM, the
   quotients `E₁ := (f⁽ⁿ⁾ - a)/(f - a)` and `E₂ := (f⁽ⁿ⁺¹⁾ - a)/(f - a)` extend to nowhere-zero
   entire functions with small difference `φ := E₂ - E₁` and small logarithmic derivatives
   `α₁ = E₁'/E₁`, `α₂ = E₂'/E₂`.
3. **Vanishing of `φ` ⇒ `f = f'`**: when `φ = 0`, `f⁽ⁿ⁾(z) = c₀ e^z` and `f(z) = c₀ e^z + P(z)`
   with `deg P < n`; CM sharing of `a` forces `c₀ ≠ 0` and `P = 0`, hence `f = deriv f`.
4. **Nonvanishing of `φ` ⇒ contradiction**: solving the linear system `E₂ - E₁ = φ`,
   `α₂ E₂ - α₁ E₁ = φ'` yields `T(r, E₁) = S(r, f)` and `T(r, E₂) = S(r, f)`. Differentiating
   `f⁽ⁿ⁾ - a = E₁ (f - a)` produces a first-order linear ODE `(f - a)' = u (f - a) + v` with
   small entire coefficients `u = (E₂ - E₁')/E₁`, `v = a/E₁`. Taking an entire primitive `U` of
   `u`, iterated differentiation gives `f⁽ⁿ⁾ = diffBell n U * (f - a) + Q_n`, whence
   `diffBell n U = E₁` (nowhere zero) and `Q_n = a`. For `n = 1` this directly forces `E₁ = 1`
   and `φ = 0`; for `n ≥ 2` the Tumura–Clunie theorem applied to `exp ∘ U` forces `u = c₁`
   constant, and `Q_n = a` then forces `c₁ = 1` and `φ = 0`.

## Source correspondence

`main.tex` (`arXiv:1507.08337v1`), Section 1 (`Theorem A [14]`, lines 147–151).
-/

@[expose] public section

open Filter Function MeromorphicOn Polynomial Real Set Topology ValueDistribution
open PaperLib.ValueDistribution

namespace Papers.arxiv_1507_08337

/-! ### Private Complex-Analytic and Nevanlinna Helpers for Theorem A -/

private lemma meromorphic_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma diff_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    Differentiable ℂ (iteratedDeriv k f) :=
  hf.iteratedDeriv k

private lemma meromorphicOrderAt_ne_top_of_ne_zero_entire {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦ by
  have hcod : f =ᶠ[codiscrete ℂ] 0 :=
    (meromorphic_of_diff hf).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
  apply hf0; ext w
  have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod w
  exact ((hf.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).mp hnhds).eq_of_nhds

private lemma eq_zero_of_mul_eq_zero_diff {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hg0 : g ≠ 0)
    (h : ∀ z : ℂ, f z * g z = 0) : f = 0 := by
  have hg_nz : ∀ᶠ z in codiscrete ℂ, g z ≠ 0 :=
    (meromorphic_of_diff hg).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
      fun z _ ↦ meromorphicOrderAt_ne_top_of_ne_zero_entire hg hg0 z
  have hf_cod : f =ᶠ[codiscrete ℂ] 0 :=
    hg_nz.mono fun z hz ↦ (mul_eq_zero.mp (h z)).resolve_right hz
  ext w
  have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hf_cod w
  exact ((hf.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).mp hnhds).eq_of_nhds

private lemma exists_entire_div_of_order_le {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (hh0 : h ≠ 0)
    (hle : ∀ z : ℂ, meromorphicOrderAt h z ≤ meromorphicOrderAt g z) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z : ℂ, g z = q z * h z := by
  let q : ℂ → ℂ := toMeromorphicNFOn (g / h) univ
  have hm_gh : Meromorphic (g / h) := (meromorphic_of_diff hg).div (meromorphic_of_diff hh)
  have hord_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt (g / h) z := fun z ↦ by
    rw [meromorphicOrderAt_div (meromorphic_of_diff hg z) (meromorphic_of_diff hh z)]
    have hntop : meromorphicOrderAt h z ≠ ⊤ := meromorphicOrderAt_ne_top_of_ne_zero_entire hh hh0 z
    lift meromorphicOrderAt h z to ℤ using hntop with k hk
    have hle' := hle z
    rw [← hk] at hle'
    cases hg_ord : meromorphicOrderAt g z with
    | top => simp
    | coe m =>
      rw [hg_ord] at hle'
      have hkm : k ≤ m := WithTop.coe_le_coe.mp hle'
      change (0 : WithTop ℤ) ≤ ((m - k : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (by omega)
  have hq_diff : Differentiable ℂ q := fun z ↦ by
    have hnf : MeromorphicNFAt q z :=
      (meromorphicNFOn_toMeromorphicNFOn (f := g / h) (U := univ)) (mem_univ z)
    have hord : 0 ≤ meromorphicOrderAt q z := by
      rw [meromorphicOrderAt_toMeromorphicNFOn hm_gh.meromorphicOn (mem_univ z)]
      exact hord_nn z
    exact (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hord).differentiableAt
  refine ⟨q, hq_diff, fun z ↦ ?_⟩
  have hcod_q : g / h =ᶠ[codiscrete ℂ] q := toMeromorphicNFOn_eqOn_codiscrete hm_gh.meromorphicOn
  have hh_nz : ∀ᶠ w in codiscrete ℂ, h w ≠ 0 :=
    (meromorphic_of_diff hh).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
      fun w _ ↦ meromorphicOrderAt_ne_top_of_ne_zero_entire hh hh0 w
  have heq_cod : g =ᶠ[codiscrete ℂ] fun w ↦ q w * h w := by
    filter_upwards [hcod_q, hh_nz] with w hwq hwh
    have : g w / h w = q w := hwq
    rw [← this, div_mul_cancel₀ _ hwh]
  have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp heq_cod z
  exact ((hg.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hq_diff.continuous.mul hh.continuous).continuousAt).mp hnhds).eq_of_nhds

private lemma eq_const_mul_exp_of_deriv_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (heq : deriv g = g) : ∀ z : ℂ, g z = g 0 * Complex.exp z := by
  let h : ℂ → ℂ := fun z ↦ g z * Complex.exp (-z)
  have hh_diff : Differentiable ℂ h :=
    hg.mul (Complex.differentiable_exp.comp differentiable_neg)
  have hh_deriv : ∀ z : ℂ, deriv h z = 0 := fun z ↦ by
    have h1 : HasDerivAt g (g z) z := by
      have := (hg z).hasDerivAt; rwa [heq] at this
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
      have hc := (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
      simpa [Function.comp_def] using hc
    have h3 : HasDerivAt h (g z * Complex.exp (-z) + g z * (-Complex.exp (-z))) z := h1.mul h2
    rw [h3.deriv]; ring
  intro z
  have hc : h z = h 0 := is_const_of_deriv_eq_zero hh_diff hh_deriv z 0
  simp only [h, neg_zero, Complex.exp_zero, mul_one] at hc
  calc g z = (g z * Complex.exp (-z)) * Complex.exp z := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = g 0 * Complex.exp z := by rw [hc]

private lemma exists_poly_add_cexp_of_iteratedDeriv_eq {f : ℂ → ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (heq : iteratedDeriv (n + 1) f = iteratedDeriv n f) :
    ∃ (c₀ : ℂ) (P : ℂ[X]), P.degree < (n : WithBot ℕ) ∧
      ∀ z : ℂ, f z = c₀ * Complex.exp z + P.eval z := by
  have hgn : deriv (iteratedDeriv n f) = iteratedDeriv n f := by
    rw [← iteratedDeriv_succ]; exact heq
  have hgn_eq : ∀ z : ℂ, iteratedDeriv n f z = iteratedDeriv n f 0 * Complex.exp z :=
    eq_const_mul_exp_of_deriv_eq (diff_iteratedDeriv hf n) hgn
  set c₀ : ℂ := iteratedDeriv n f 0
  let r : ℂ → ℂ := fun z ↦ f z - c₀ * Complex.exp z
  have hr_diff : Differentiable ℂ r := hf.sub (Complex.differentiable_exp.const_mul c₀)
  have hiter_exp : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ c₀ * Complex.exp z) =
      fun z ↦ c₀ * Complex.exp z := by
    intro k
    induction k with
    | zero => ext z; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]; ext z
      exact ((Complex.hasDerivAt_exp z).const_mul c₀).deriv
  have hr_iter : ∀ z : ℂ, iteratedDeriv n r z = 0 := by
    have hsub : ∀ k : ℕ, iteratedDeriv k r =
        iteratedDeriv k f - iteratedDeriv k (fun z ↦ c₀ * Complex.exp z) := by
      intro k
      induction k with
      | zero => ext z; simp [r]
      | succ k ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, ih]
        ext z
        exact deriv_fun_sub ((diff_iteratedDeriv hf k) z)
          ((diff_iteratedDeriv (Complex.differentiable_exp.const_mul c₀) k) z)
    intro z
    rw [hsub n, Pi.sub_apply, hiter_exp n, hgn_eq z, sub_self]
  have hpoly : ∀ (k : ℕ) {g : ℂ → ℂ}, Differentiable ℂ g →
      (∀ z : ℂ, iteratedDeriv k g z = 0) →
      ∃ P : ℂ[X], P.degree < (k : WithBot ℕ) ∧ ∀ z : ℂ, g z = P.eval z := by
    intro k
    induction k with
    | zero =>
      intro g _ h0
      refine ⟨0, by simp, fun z ↦ by simpa [iteratedDeriv_zero] using h0 z⟩
    | succ k ih =>
      intro g hg h0
      have hdg : Differentiable ℂ (deriv g) := hg.deriv
      have h0' : ∀ z : ℂ, iteratedDeriv k (deriv g) z = 0 := fun z ↦ by
        simpa [iteratedDeriv_succ'] using h0 z
      obtain ⟨q, hq_deg, hq_eq⟩ := ih hdg h0'
      let Q : ℂ[X] :=
        ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1)
      have hQ_der : Q.derivative = q := by
        conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
        dsimp only [Q]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
        rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
        push_cast; rw [div_mul_cancel₀ _ hi1]
      have hsub0 : ∀ z : ℂ, deriv (fun w ↦ g w - Q.eval w) z = 0 := fun z ↦ by
        rw [deriv_fun_sub (hg z) (Q.differentiable z), hq_eq z, Q.deriv, hQ_der, sub_self]
      have hconst : ∀ z : ℂ, g z - Q.eval z = g 0 - Q.eval 0 := fun z ↦
        is_const_of_deriv_eq_zero (hg.sub Q.differentiable) hsub0 z 0
      refine ⟨Q + Polynomial.C (g 0 - Q.eval 0), ?_, fun z ↦ ?_⟩
      · have hQ_deg : Q.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
          rcases eq_or_ne q 0 with rfl | hq0
          · have hQ0 : Q = 0 := by simp [Q]
            rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe (k + 1)
          · have hQ_le : Q.degree ≤ ((q.natDegree + 1 : ℕ) : WithBot ℕ) := by
              refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
              have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact (Polynomial.degree_C_mul_X_pow_le (i + 1) _).trans
                (WithBot.coe_le_coe.mpr (Nat.add_le_add_right hi_le 1))
            have hq_nat : q.natDegree < k := by
              rw [Polynomial.degree_eq_natDegree hq0] at hq_deg
              exact WithBot.coe_lt_coe.mp hq_deg
            exact hQ_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right hq_nat 1))
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt hQ_deg ?_)
        exact (Polynomial.degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos k))
      · simp only [eval_add, eval_C]; linear_combination hconst z
  obtain ⟨P, hP_deg, hP_eq⟩ := hpoly n hr_diff hr_iter
  refine ⟨c₀, P, hP_deg, fun z ↦ ?_⟩
  have hz := hP_eq z; dsimp only [r] at hz; linear_combination hz

private lemma eq_zero_of_cexp_add_poly_shareCM_const {c₀ a : ℂ} {P : ℂ[X]}
    (hc₀ : c₀ ≠ 0) (ha : a ≠ 0)
    (hsh : ShareCM (fun z : ℂ ↦ c₀ * Complex.exp z + P.eval z)
      (fun z : ℂ ↦ c₀ * Complex.exp z) (fun _ ↦ a)) :
    P = 0 := by
  by_contra hP0
  set w₀ : ℂ := Complex.log (a / c₀)
  have hroot : ∀ k : ℤ, P.eval (w₀ + 2 * (k : ℂ) * Real.pi * Complex.I) = 0 := by
    intro k
    set z : ℂ := w₀ + 2 * (k : ℂ) * Real.pi * Complex.I
    have hexp_z : c₀ * Complex.exp z = a := by
      dsimp only [z, w₀]
      rw [Complex.exp_add, show 2 * (k : ℂ) * Real.pi * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_log (div_ne_zero ha hc₀), mul_div_cancel₀ _ hc₀]
    have hdiff_l : Differentiable ℂ (fun w : ℂ ↦ c₀ * Complex.exp w + P.eval w - a) :=
      ((Complex.differentiable_exp.const_mul c₀).add P.differentiable).sub_const a
    have hdiff_r : Differentiable ℂ (fun w : ℂ ↦ c₀ * Complex.exp w - a) :=
      (Complex.differentiable_exp.const_mul c₀).sub_const a
    have hord_eq : analyticOrderNatAt (fun w : ℂ ↦ c₀ * Complex.exp w + P.eval w - a) z =
        analyticOrderNatAt (fun w : ℂ ↦ c₀ * Complex.exp w - a) z :=
      hsh.analyticOrderNatAt_eq hdiff_l hdiff_r z
    have hr_zero : (fun w : ℂ ↦ c₀ * Complex.exp w - a) z = 0 := by simp [hexp_z]
    have hr_ne : (fun w : ℂ ↦ c₀ * Complex.exp w - a) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 (z + Real.pi * Complex.I)
      simp only [Pi.zero_apply] at h1
      rw [Complex.exp_add, Complex.exp_pi_mul_I] at h1
      have : -a - a = 0 := by linear_combination h1 + hexp_z
      exact ha (by linear_combination -this / 2)
    have hr_ntop : analyticOrderAt (fun w : ℂ ↦ c₀ * Complex.exp w - a) z ≠ ⊤ := by
      intro htop
      have hmt : meromorphicOrderAt (fun w : ℂ ↦ c₀ * Complex.exp w - a) z = ⊤ := by
        rw [(hdiff_r.analyticAt z).meromorphicOrderAt_eq, htop]; rfl
      exact meromorphicOrderAt_ne_top_of_ne_zero_entire hdiff_r hr_ne z hmt
    have hr_pos : 0 < analyticOrderNatAt (fun w : ℂ ↦ c₀ * Complex.exp w - a) z := by
      have hne0 : analyticOrderAt (fun w : ℂ ↦ c₀ * Complex.exp w - a) z ≠ 0 :=
        (hdiff_r.analyticAt z).analyticOrderAt_ne_zero.mpr hr_zero
      rw [← ENat.natCast_toNat hr_ntop] at hne0
      exact Nat.pos_of_ne_zero (by simpa [analyticOrderNatAt] using hne0)
    have hl_pos : 0 < analyticOrderNatAt (fun w : ℂ ↦ c₀ * Complex.exp w + P.eval w - a) z := by
      rwa [hord_eq]
    have hl_ne0 : analyticOrderAt (fun w : ℂ ↦ c₀ * Complex.exp w + P.eval w - a) z ≠ 0 := by
      intro h0; simp [analyticOrderNatAt, h0] at hl_pos
    have hl_zero : c₀ * Complex.exp z + P.eval z - a = 0 :=
      (hdiff_l.analyticAt z).analyticOrderAt_ne_zero.mp hl_ne0
    linear_combination hl_zero - hexp_z
  have hinf : Set.Infinite {z : ℂ | P.eval z = 0} := by
    have hinj : Function.Injective (fun k : ℤ ↦ w₀ + 2 * (k : ℂ) * Real.pi * Complex.I) := by
      intro k₁ k₂ hk
      have h1 : (2 : ℂ) * (k₁ : ℂ) * Real.pi * Complex.I =
          2 * (k₂ : ℂ) * Real.pi * Complex.I := add_left_cancel hk
      have h2 : ((2 : ℂ) * Real.pi * Complex.I) * (k₁ : ℂ) =
          ((2 : ℂ) * Real.pi * Complex.I) * (k₂ : ℂ) := by linear_combination h1
      have hnz : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      exact Int.cast_injective (mul_left_cancel₀ hnz h2)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro z ⟨k, rfl⟩
    exact hroot k
  have hfin : {z : ℂ | P.eval z = 0}.Finite :=
    P.roots.toFinset.finite_toSet.subset fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]; exact hz
  exact hinf hfin

private lemma analyticOrderAt_deriv_eq_sub_one {f : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hf : Differentiable ℂ f) (hm : 1 ≤ m) (hord : analyticOrderAt f z = (m : ℕ∞)) :
    analyticOrderAt (deriv f) z = ((m - 1 : ℕ) : ℕ∞) := by
  have hm_eq : meromorphicOrderAt f z = ((m : ℤ) : WithTop ℤ) := by
    rw [(hf.analyticAt z).meromorphicOrderAt_eq, hord]; rfl
  have hm_ne : ((m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hd_m : meromorphicOrderAt (deriv f) z = (((m : ℤ) - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one hm_ne hm_eq
  rw [(hf.deriv.analyticAt z).meromorphicOrderAt_eq] at hd_m
  cases h : analyticOrderAt (deriv f) z with
  | top =>
    rw [h] at hd_m
    have : (⊤ : WithTop ℤ) = (((m : ℤ) - 1 : ℤ) : WithTop ℤ) := by simpa using hd_m
    exact absurd this WithTop.top_ne_coe
  | coe k =>
    rw [h] at hd_m
    have hk : (k : ℤ) = (m : ℤ) - 1 := WithTop.coe_injective (by simpa using hd_m)
    have hkn : k = m - 1 := by omega
    rw [hkn]

/-! ### Public Helper: Reduction When `f⁽ⁿ⁺¹⁾ = f⁽ⁿ⁾` -/

/-- If `f` is nonconstant entire, `a ≠ 0`, `f` shares `a` CM with `iteratedDeriv n f`,
and `iteratedDeriv (n + 1) f = iteratedDeriv n f`, then `f = deriv f`. -/
private theorem eq_deriv_of_iteratedDeriv_succ_eq {f : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w) (ha : a ≠ 0)
    (hsh_n : ShareCM f (iteratedDeriv n f) (fun _ ↦ a))
    (heq : iteratedDeriv (n + 1) f = iteratedDeriv n f) :
    f = deriv f := by
  obtain ⟨c₀, P, hP_deg, hf_eq⟩ := exists_poly_add_cexp_of_iteratedDeriv_eq hf heq
  have hgn_eq : iteratedDeriv n f = fun z : ℂ ↦ c₀ * Complex.exp z := by
    ext z
    have h1 : f = (fun w ↦ c₀ * Complex.exp w) + P.eval := funext hf_eq
    have hiter_add : ∀ k : ℕ, iteratedDeriv k f =
        iteratedDeriv k (fun w ↦ c₀ * Complex.exp w) + iteratedDeriv k P.eval := by
      intro k
      induction k with
      | zero => exact h1
      | succ k ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, ih]
        ext w
        exact deriv_fun_add
          ((diff_iteratedDeriv (Complex.differentiable_exp.const_mul c₀) k) w)
          ((diff_iteratedDeriv P.differentiable k) w)
    have hiter_exp : ∀ k : ℕ, iteratedDeriv k (fun w : ℂ ↦ c₀ * Complex.exp w) =
        fun w ↦ c₀ * Complex.exp w := by
      intro k
      induction k with
      | zero => ext w; simp
      | succ k ih =>
        rw [iteratedDeriv_succ, ih]; ext w
        exact ((Complex.hasDerivAt_exp w).const_mul c₀).deriv
    have hiter_poly : iteratedDeriv n P.eval = 0 := by
      have hP_iter : ∀ (k : ℕ) (Q : ℂ[X]), iteratedDeriv k Q.eval =
          (Polynomial.derivative^[k] Q).eval := by
        intro k
        induction k with
        | zero => intro Q; ext w; simp
        | succ k ih =>
          intro Q; rw [iteratedDeriv_succ', Function.iterate_succ_apply]
          have hd : deriv Q.eval = Q.derivative.eval := funext fun w ↦ Q.deriv
          rw [hd, ih]
      have hdeg_zero : Polynomial.derivative^[n] P = 0 := by
        rcases eq_or_ne P 0 with rfl | hP0
        · have h0 : ∀ k : ℕ, Polynomial.derivative^[k] (0 : ℂ[X]) = 0 := fun k ↦ by
            induction k with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, derivative_zero]
          exact h0 n
        · have hnat : P.natDegree < n := by
            rw [Polynomial.degree_eq_natDegree hP0] at hP_deg
            exact WithBot.coe_lt_coe.mp hP_deg
          exact Polynomial.iterate_derivative_eq_zero hnat
      rw [hP_iter n P, hdeg_zero]; ext w; simp
    rw [hiter_add n, Pi.add_apply, hiter_exp n, hiter_poly, Pi.zero_apply, add_zero]
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have hfn0 : iteratedDeriv n f = 0 := by rw [hgn_eq, h0]; ext z; simp
    have hf_poly : f = P.eval := by ext z; rw [hf_eq z, h0]; simp
    have hdeg_pos : 0 < P.degree := by
      by_contra hle; push Not at hle
      rw [Polynomial.degree_le_zero_iff] at hle
      obtain ⟨z, w, hzw⟩ := hnc
      rw [hf_poly, hle] at hzw; simp at hzw
    have hdeg_sub : 0 < (P - Polynomial.C a).degree := by rwa [Polynomial.degree_sub_C hdeg_pos]
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_sub
    let fa : ℂ → ℂ := fun w ↦ f w - a
    have hfa_eq : f - (fun _ ↦ a) = fa := rfl
    have hfa_diff : Differentiable ℂ fa := hf.sub_const a
    have hf_z₀ : fa z₀ = 0 := by
      dsimp only [fa]; rw [hf_poly]
      simpa [Polynomial.IsRoot.def] using hz₀
    have hfa_ne : fa ≠ 0 := by
      intro h0'
      have hPa : P = Polynomial.C a := by
        apply Polynomial.funext; intro w
        have := congrFun h0' w
        simp only [fa, Pi.zero_apply, hf_poly] at this
        simpa using sub_eq_zero.mp this
      rw [hPa, Polynomial.degree_C ha] at hdeg_pos; exact lt_irrefl _ hdeg_pos
    have hord_l : 0 < meromorphicOrderAt fa z₀ := by
      have han := hfa_diff.analyticAt z₀
      have hne0 : analyticOrderAt fa z₀ ≠ 0 := han.analyticOrderAt_ne_zero.mpr hf_z₀
      have hntop : analyticOrderAt fa z₀ ≠ ⊤ := fun htop ↦
        meromorphicOrderAt_ne_top_of_ne_zero_entire hfa_diff hfa_ne z₀
          (by rw [han.meromorphicOrderAt_eq, htop]; rfl)
      rw [han.meromorphicOrderAt_eq]
      cases h : analyticOrderAt fa z₀ with
      | top => exact absurd h hntop
      | coe m =>
        rw [h] at hne0
        have hm : 0 < m := Nat.pos_of_ne_zero (by simpa using hne0)
        exact WithTop.coe_lt_coe.mpr (by exact_mod_cast hm)
    have hord_r : meromorphicOrderAt (iteratedDeriv n f - fun _ ↦ a) z₀ = 0 := by
      have hr_eq : (iteratedDeriv n f - fun _ ↦ a) = fun _ : ℂ ↦ -a := by
        ext w; rw [hfn0]; simp
      rw [hr_eq, meromorphicOrderAt_const]
      simp [ha]
    have hsh0 := hsh_n z₀
    rw [hfa_eq, hord_r, max_self, max_eq_left hord_l.le] at hsh0
    exact hord_l.ne' hsh0
  have hP0 : P = 0 := by
    have hsh' : ShareCM (fun z : ℂ ↦ c₀ * Complex.exp z + P.eval z)
        (fun z : ℂ ↦ c₀ * Complex.exp z) (fun _ ↦ a) := by
      have h1 : f = fun z : ℂ ↦ c₀ * Complex.exp z + P.eval z := funext hf_eq
      rwa [← h1, ← hgn_eq]
    exact eq_zero_of_cexp_add_poly_shareCM_const hc₀ ha hsh'
  have hf_exp : f = fun z : ℂ ↦ c₀ * Complex.exp z := by
    ext z; rw [hf_eq z, hP0]; simp
  rw [hf_exp]
  ext z
  exact (((Complex.hasDerivAt_exp z).const_mul c₀).deriv).symm

/-! ### Private Nevanlinna Estimates for the Li–Yang Proof -/

private lemma isTranscendental_of_shareCM_iteratedDeriv {f : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w) (hn : 1 ≤ n)
    (hsh_n : ShareCM f (iteratedDeriv n f) (fun _ ↦ a)) :
    IsTranscendental f := by
  rcases exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, rfl⟩ | ht
  · exfalso
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra hlt
      have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)
      obtain ⟨z, w, hzw⟩ := hnc
      rw [hc] at hzw; simp at hzw
    have hp_iter : ∀ (k : ℕ) (q : ℂ[X]), iteratedDeriv k q.eval =
        (Polynomial.derivative^[k] q).eval := fun k ↦ by
      induction k with
      | zero => intro q; ext w; simp
      | succ k ih =>
        intro q; rw [iteratedDeriv_succ', Function.iterate_succ_apply]
        have hd : deriv q.eval = q.derivative.eval := funext fun w ↦ q.deriv
        rw [hd, ih]
    let q : ℂ[X] := Polynomial.derivative^[n] p
    have hq_deg : q.natDegree < p.natDegree := by
      have hstep : ∀ (k : ℕ) (r : ℂ[X]), 1 ≤ k → 1 ≤ r.natDegree →
          (Polynomial.derivative^[k] r).natDegree < r.natDegree := fun k ↦ by
        induction k with
        | zero => intro _ hk _; omega
        | succ k ih =>
          intro r _ hr
          rw [Function.iterate_succ_apply]
          rcases eq_or_ne k 0 with rfl | hk0
          · simpa using Polynomial.natDegree_derivative_lt (by omega : r.natDegree ≠ 0)
          · by_cases hder0 : r.derivative.natDegree = 0
            · have hC := Polynomial.eq_C_of_natDegree_eq_zero hder0
              have h0 : Polynomial.derivative^[k] r.derivative = 0 := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
                rw [Function.iterate_succ_apply, hC, derivative_C]
                have hzero : ∀ j : ℕ, Polynomial.derivative^[j] (0 : ℂ[X]) = 0 := fun j ↦ by
                  induction j with
                  | zero => rfl
                  | succ j ihj => rw [Function.iterate_succ_apply', ihj, derivative_zero]
                exact hzero m
              rw [h0, natDegree_zero]; omega
            · exact (ih r.derivative (by omega) (by omega)).trans
                (Polynomial.natDegree_derivative_lt (by omega : r.natDegree ≠ 0))
      exact hstep n p hn hp_deg
    -- Equal root multiplicities of `p - C a` and `q - C a` force equal degrees.
    let p₁ : ℂ[X] := p - Polynomial.C a
    let q₁ : ℂ[X] := q - Polynomial.C a
    have hp₁_deg : p₁.natDegree = p.natDegree := by
      dsimp only [p₁]; rw [sub_eq_add_neg, ← map_neg, natDegree_add_C]
    have hq₁_deg : q₁.natDegree ≤ q.natDegree := by
      dsimp only [q₁]; rw [sub_eq_add_neg, ← map_neg, natDegree_add_C]
    have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp₁_deg; omega
    have hq₁_ne : q₁ ≠ 0 := by
      intro h0
      have hdeg_pos : 0 < p₁.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_pos
      have h1 : meromorphicOrderAt (p.eval - fun _ ↦ a) z₀ =
          meromorphicOrderAt p₁.eval z₀ := by
        congr 1; ext w; simp [p₁]
      have h2 : meromorphicOrderAt (iteratedDeriv n p.eval - fun _ ↦ a) z₀ = ⊤ := by
        have hzero : (iteratedDeriv n p.eval - fun _ ↦ a) = 0 := by
          ext w; simp only [Pi.sub_apply, Pi.zero_apply, hp_iter n p]
          have : q₁.eval w = 0 := by rw [h0]; simp
          simpa [q₁, q] using this
        rw [hzero]; exact meromorphicOrderAt_const z₀ (0 : ℂ) |>.trans (by simp)
      have hsh0 := hsh_n z₀
      rw [h1, h2, max_eq_left le_top] at hsh0
      have hntop : meromorphicOrderAt p₁.eval z₀ ≠ ⊤ :=
        meromorphicOrderAt_ne_top_of_ne_zero_entire p₁.differentiable
          (fun h ↦ hp₁_ne (Polynomial.funext fun w ↦ by simpa using congrFun h w)) z₀
      have hord_nn : 0 ≤ meromorphicOrderAt p₁.eval z₀ :=
        (p₁.differentiable.analyticAt z₀).meromorphicOrderAt_nonneg
      rw [max_eq_left hord_nn] at hsh0
      exact hntop hsh0
    have hmult_eq : ∀ z : ℂ, p₁.rootMultiplicity z = q₁.rootMultiplicity z := fun z ↦ by
      have h1 : p₁.eval = p.eval - fun _ ↦ a := funext fun w ↦ by simp [p₁]
      have h2 : q₁.eval = iteratedDeriv n p.eval - fun _ ↦ a :=
        funext fun w ↦ by rw [hp_iter n p]; simp [q₁, q]
      have hsh' : ShareZeroCM p₁.eval q₁.eval := by rw [h1, h2]; exact hsh_n
      have hnat := hsh'.analyticOrderNatAt_eq p₁.differentiable q₁.differentiable z
      have hrm : ∀ (r : ℂ[X]), r ≠ 0 → analyticOrderNatAt r.eval z = r.rootMultiplicity z := by
        intro r hr
        set k : ℕ := r.rootMultiplicity z
        obtain ⟨s, hs⟩ := Polynomial.pow_rootMultiplicity_dvd r z
        have hs_eq : r = (X - Polynomial.C z) ^ k * s := hs
        have hs_ne : s.eval z ≠ 0 := by
          intro hs0
          obtain ⟨t, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hs0
          have hdv1 : (X - Polynomial.C z) ^ (k + 1) ∣ r :=
            ⟨t, by rw [hs_eq, pow_succ]; ring⟩
          have hle := (Polynomial.le_rootMultiplicity_iff hr).mpr hdv1
          omega
        have heq_f : r.eval = fun w ↦ (w - z) ^ k * s.eval w := by
          ext w; conv_lhs => rw [hs_eq]
          simp
        have han_lin : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z :=
          (differentiable_id.sub_const z).analyticAt z
        have han_l : AnalyticAt ℂ (fun w : ℂ ↦ (w - z) ^ k) z :=
          ((differentiable_id.sub_const z).pow k).analyticAt z
        have han_s : AnalyticAt ℂ s.eval z := s.differentiable.analyticAt z
        have hord_l : analyticOrderAt (fun w : ℂ ↦ (w - z) ^ k) z = (k : ℕ∞) := by
          have hpow : (fun w : ℂ ↦ (w - z) ^ k) = (fun w : ℂ ↦ w - z) ^ k := rfl
          rw [hpow, analyticOrderAt_pow han_lin]
          have hlin : analyticOrderAt (fun w : ℂ ↦ w - z) z = 1 := by
            have hd : HasDerivAt (fun w : ℂ ↦ w - z) 1 z := by
              simpa using (hasDerivAt_id z).sub_const z
            have hne0 : analyticOrderAt (fun w : ℂ ↦ w - z) z ≠ 0 :=
              han_lin.analyticOrderAt_ne_zero.mpr (sub_self z)
            have hntop : analyticOrderAt (fun w : ℂ ↦ w - z) z ≠ ⊤ := fun htop ↦ by
              have h0 := (analyticOrderAt_eq_top.mp htop)
              have h1 := Filter.EventuallyEq.deriv h0
              have := h1.self_of_nhds
              rw [hd.deriv, deriv_const] at this; exact one_ne_zero this
            cases h : analyticOrderAt (fun w : ℂ ↦ w - z) z with
            | top => exact absurd h hntop
            | coe m =>
              have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by simpa [h] using hne0)
              have hder : analyticOrderAt (deriv (fun w : ℂ ↦ w - z)) z = ((m - 1 : ℕ) : ℕ∞) :=
                analyticOrderAt_deriv_eq_sub_one (fun w ↦ (differentiable_id.sub_const z) w) hm1 h
              have hder0 : analyticOrderAt (deriv (fun w : ℂ ↦ w - z)) z = 0 := by
                have hdeq : deriv (fun w : ℂ ↦ w - z) = fun _ ↦ 1 :=
                  funext fun w ↦ by simp
                rw [hdeq]
                exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
              rw [hder0] at hder
              have hm_eq : m - 1 = 0 := Nat.cast_injective (R := ℕ∞) hder.symm
              have hm_one : m = 1 := by omega
              rw [hm_one]; rfl
          rw [hlin]; simp
        have hord_s : analyticOrderAt s.eval z = 0 := han_s.analyticOrderAt_eq_zero.mpr hs_ne
        have hord_r : analyticOrderAt r.eval z = (k : ℕ∞) := by
          rw [heq_f, show (fun w ↦ (w - z) ^ k * s.eval w) =
            (fun w ↦ (w - z) ^ k) * s.eval from rfl,
            analyticOrderAt_mul han_l han_s, hord_l, hord_s, add_zero]
        simp [analyticOrderNatAt, hord_r]
      rw [hrm p₁ hp₁_ne, hrm q₁ hq₁_ne] at hnat
      exact hnat
    have hroots_eq : p₁.roots = q₁.roots := by
      ext z
      rw [Polynomial.count_roots, Polynomial.count_roots, hmult_eq z]
    have hdeg_eq : p₁.natDegree = q₁.natDegree := by
      rw [← IsAlgClosed.card_roots_eq_natDegree (p := p₁),
        ← IsAlgClosed.card_roots_eq_natDegree (p := q₁), hroots_eq]
    omega
  · exact ht

/-- For any transcendental entire `f`, any `a : ℂ`, and any `k ≥ 1`,
`m(r, f⁽ᵏ⁾ / (f - a)) = S(r, f)`. -/
private lemma proximity_iteratedDeriv_div_sub_const_isSmallError {f : ℂ → ℂ} {a : ℂ} {k : ℕ}
    (hf : Differentiable ℂ f) (ht : IsTranscendental f) (hk : 1 ≤ k) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / (f z - a)) ⊤ r) := by
  let g : ℂ → ℂ := fun z ↦ f z - a
  have hg_diff : Differentiable ℂ g := hf.sub_const a
  have hg_tr : IsTranscendental g := by
    rcases exists_eq_polynomial_eval_or_isTranscendental hg_diff with ⟨p, hp⟩ | htr
    · exfalso
      have hf_p : f = (p + Polynomial.C a).eval := by
        ext z; have := congrFun hp z; simp only [g] at this; simp [← this]
      exact not_isTranscendental_polynomial_eval (p + Polynomial.C a) (hf_p ▸ ht)
    · exact htr
  have hiter_g : iteratedDeriv k g = iteratedDeriv k f := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hdg : deriv g = deriv f := funext fun z ↦ deriv_sub_const (f := f) a
    rw [hdg]
  have hS_g := proximity_iteratedDeriv_div_isSmallError hg_tr k
  rw [hiter_g] at hS_g
  obtain ⟨E, hE, hbd⟩ := (isSmallError_def g _).mp hS_g
  refine (isSmallError_def f _).mpr ⟨E, hE, fun ε hε ↦ ?_⟩
  set C₀ : ℝ := posLog ‖a‖ + Real.log 2
  have hlim : Tendsto (fun r : ℝ ↦ C₀ / characteristic f ⊤ r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht.tendsto_characteristic_top_atTop
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  filter_upwards [hbd (ε / 2) (half_pos hε), eventually_ge_atTop (max R₁ 1), ht.2.1] with
    r hr_g hrR hT_pos hrE
  have hr1 : 1 ≤ r := (le_max_right R₁ 1).trans hrR
  have hsh : characteristic g ⊤ r ≤ characteristic f ⊤ r + C₀ := by
    linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r)
      (meromorphic_of_diff hf))).1]
  have hC₀_le : C₀ ≤ characteristic f ⊤ r := by
    have hd := hR₁ r ((le_max_left R₁ 1).trans hrR)
    rw [Real.dist_eq, sub_zero] at hd
    have h1 : C₀ / characteristic f ⊤ r ≤ 1 := (le_abs_self _).trans hd.le
    exact (div_le_one hT_pos).mp h1
  have hg_le : characteristic g ⊤ r ≤ 2 * characteristic f ⊤ r := by linarith
  have h1 := hr_g hrE
  have h2 : (ε / 2) * characteristic g ⊤ r ≤ ε * characteristic f ⊤ r := by
    nlinarith [characteristic_nonneg (f := g) (a := ⊤) hr1]
  exact h1.trans h2

/-- If `f` is transcendental entire and `k : ℕ`, then `iteratedDeriv k f` is transcendental. -/
private lemma isTranscendental_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_tr : IsTranscendental f) (k : ℕ) : IsTranscendental (iteratedDeriv k f) := by
  rcases exists_eq_polynomial_eval_or_isTranscendental (diff_iteratedDeriv hf k) with
    ⟨p, hp⟩ | htr
  · exfalso
    have hiter_add : ∀ i j : ℕ,
        iteratedDeriv (i + j) f = iteratedDeriv i (iteratedDeriv j f) := fun i j ↦ by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        Function.iterate_add_apply]
    have hP_iter : ∀ (i : ℕ) (Q : ℂ[X]), iteratedDeriv i Q.eval =
        (Polynomial.derivative^[i] Q).eval := fun i ↦ by
      induction i with
      | zero => intro Q; ext w; simp
      | succ i ih =>
        intro Q; rw [iteratedDeriv_succ', Function.iterate_succ_apply]
        have hd : deriv Q.eval = Q.derivative.eval := funext fun w ↦ Q.deriv
        rw [hd, ih]
    have hzero : ∀ z : ℂ, iteratedDeriv (p.natDegree + 1 + k) f z = 0 := by
      rw [hiter_add (p.natDegree + 1) k, hp, hP_iter (p.natDegree + 1) p,
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)]
      intro z; simp
    have hpoly : ∀ (m : ℕ) {g : ℂ → ℂ}, Differentiable ℂ g →
        (∀ z : ℂ, iteratedDeriv m g z = 0) → ∃ Q : ℂ[X], g = Q.eval := fun m ↦ by
      induction m with
      | zero => intro g _ h0; exact ⟨0, funext fun z ↦ by simpa [iteratedDeriv_zero] using h0 z⟩
      | succ m ih =>
        intro g hg h0
        obtain ⟨q, hq⟩ := ih hg.deriv fun z ↦ by simpa [iteratedDeriv_succ'] using h0 z
        let Q : ℂ[X] := ∑ i ∈ Finset.range (q.natDegree + 1),
          Polynomial.C (q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1)
        have hQ_der : Q.derivative = q := by
          conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
          dsimp only [Q]; rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
          rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]; push_cast; rw [div_mul_cancel₀ _ hi1]
        have hsub0 : ∀ z : ℂ, deriv (fun w ↦ g w - Q.eval w) z = 0 := fun z ↦ by
          rw [deriv_fun_sub (hg z) (Q.differentiable z), congrFun hq z, Q.deriv, hQ_der, sub_self]
        have hconst : ∀ z : ℂ, g z - Q.eval z = g 0 - Q.eval 0 := fun z ↦
          is_const_of_deriv_eq_zero (hg.sub Q.differentiable) hsub0 z 0
        exact ⟨Q + Polynomial.C (g 0 - Q.eval 0), funext fun z ↦ by
          simp only [eval_add, eval_C]; linear_combination hconst z⟩
    obtain ⟨Q, hQ⟩ := hpoly _ hf hzero
    exact not_isTranscendental_polynomial_eval Q (hQ ▸ hf_tr)
  · exact htr

/-- For transcendental entire `f` and `k : ℕ`, `T(r, f⁽ᵏ⁾) ≤ T(r, f) + S(r, f)`. -/
private lemma exists_characteristic_iteratedDeriv_le_add_small {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_tr : IsTranscendental f) (k : ℕ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ r : ℝ, 1 ≤ r →
      characteristic (iteratedDeriv k f) ⊤ r ≤ characteristic f ⊤ r + S r := by
  refine ⟨fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r,
    proximity_iteratedDeriv_div_isSmallError hf_tr k, fun r hr1 ↦ ?_⟩
  rw [characteristic_top_eq_proximity_of_differentiable (diff_iteratedDeriv hf k) r,
    characteristic_top_eq_proximity_of_differentiable hf r]
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_tr.not_eventuallyEq_codiscrete_const
    ⟨0, Eventually.of_forall fun w ↦ by rw [h0]; rfl⟩
  have hcod : iteratedDeriv k f =ᶠ[codiscrete ℂ]
      (fun z ↦ iteratedDeriv k f z / f z) * f := by
    have hf_nz : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
      (meromorphic_of_diff hf).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
        fun z _ ↦ meromorphicOrderAt_ne_top_of_ne_zero_entire hf hf_ne z
    filter_upwards [hf_nz] with z hz
    simp only [Pi.mul_apply, div_mul_cancel₀ _ hz]
  rw [proximity_congr_codiscrete hcod (zero_lt_one.trans_le hr1).ne']
  have hmul := proximity_mul_top_le
    ((meromorphic_of_diff (diff_iteratedDeriv hf k)).div (meromorphic_of_diff hf))
    (meromorphic_of_diff hf) r
  simp only [Pi.add_apply] at hmul
  exact (hmul.trans_eq (add_comm _ _))

/-- For transcendental entire `f`, `a : ℂ`, and `k : ℕ`, `m(r, f⁽ᵏ⁺¹⁾ / (f⁽ᵏ⁾ - a)) = S(r, f)`. -/
private lemma proximity_iteratedDeriv_succ_div_sub_const_isSmallError {f : ℂ → ℂ} {a : ℂ}
    (hf : Differentiable ℂ f) (hf_tr : IsTranscendental f) (k : ℕ) :
    IsSmallError f
      (fun r ↦ proximity (fun z ↦ iteratedDeriv (k + 1) f z / (iteratedDeriv k f z - a)) ⊤ r) := by
  have hfk_diff : Differentiable ℂ (iteratedDeriv k f) := diff_iteratedDeriv hf k
  have hfk_tr : IsTranscendental (iteratedDeriv k f) := isTranscendental_iteratedDeriv hf hf_tr k
  have hfk_sm := proximity_iteratedDeriv_div_sub_const_isSmallError (a := a) hfk_diff hfk_tr
    (le_refl 1)
  have hrew : (fun z ↦ iteratedDeriv 1 (iteratedDeriv k f) z / (iteratedDeriv k f z - a)) =
      fun z ↦ iteratedDeriv (k + 1) f z / (iteratedDeriv k f z - a) := by
    ext z; rw [iteratedDeriv_one, ← iteratedDeriv_succ]
  rw [hrew] at hfk_sm
  obtain ⟨Sk, hSk, hTk⟩ := exists_characteristic_iteratedDeriv_le_add_small hf hf_tr k
  obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def (iteratedDeriv k f) _).mp hfk_sm
  obtain ⟨E₂, hE₂, hbd₂⟩ := (isSmallError_def f Sk).mp hSk
  refine (isSmallError_def f _).mpr
    ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [hbd₁ (ε / 2) (half_pos hε), hbd₂ 1 zero_lt_one,
    eventually_ge_atTop (1 : ℝ)] with r hr₁ hr₂ hr1 hrE
  have hr1' := hr₁ fun hm ↦ hrE (Or.inl hm)
  have hr2' := hr₂ fun hm ↦ hrE (Or.inr hm)
  rw [one_mul] at hr2'
  have hTfk_le : characteristic (iteratedDeriv k f) ⊤ r ≤ 2 * characteristic f ⊤ r := by
    have h1' := hTk r hr1
    have h2' := (le_abs_self (Sk r)).trans hr2'
    linarith
  exact hr1'.trans (by nlinarith [characteristic_nonneg (f := iteratedDeriv k f) (a := ⊤) hr1])

/-- For any complex polynomial `p : ℂ[X]` and transcendental `f`, `T(r, p.eval) = S(r, f)`. -/
private lemma isSmallError_characteristic_polynomial_eval {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (p : ℂ[X]) :
    IsSmallError f (characteristic p.eval ⊤) := by
  have hrat : IsRationalFunction p.eval := by
    rw [isRationalFunction_def]
    refine ⟨algebraMap ℂ[X] (RatFunc ℂ) p, Eventually.of_forall fun z ↦ ?_⟩
    exact (evalRatFunc_algebraMap p z).symm
  obtain ⟨C, hC⟩ := hrat.isBigO_characteristic_log.bound
  refine (isSmallError_def f (characteristic p.eval ⊤)).mpr
    ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦ (max C 0 * Real.log r) / characteristic f ⊤ r) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hf_tr.2.2.const_mul (max C 0)
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  filter_upwards [hC, eventually_ge_atTop (max R₀ 2), hf_tr.2.1] with r hCr hrR hTpos _
  have hr2 : 2 ≤ r := (le_max_right R₀ 2).trans hrR
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hdist := hR₀ r ((le_max_left R₀ 2).trans hrR)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg (le_max_right C 0) hlog_nn)
    hTpos.le), div_lt_iff₀ hTpos] at hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn] at hCr
  have hC_le : C * Real.log r ≤ max C 0 * Real.log r :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nn
  exact hCr.trans (hC_le.trans hdist.le)

/-- If `g` is entire and `T(r, g) = S(r, f)`, then `T(r, deriv g) = S(r, f)`. -/
private lemma isSmallError_characteristic_deriv_of_small {f g : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hg : Differentiable ℂ g)
    (hg_sm : IsSmallError f (characteristic g ⊤)) :
    IsSmallError f (characteristic (deriv g) ⊤) := by
  rcases exists_eq_polynomial_eval_or_isTranscendental hg with ⟨p, rfl⟩ | hg_tr
  · have hd : deriv p.eval = p.derivative.eval := funext fun w ↦ p.deriv
    rw [hd]
    exact isSmallError_characteristic_polynomial_eval hf_tr p.derivative
  · have hld := proximity_deriv_div_isSmallError hg_tr
    obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def f (characteristic g ⊤)).mp hg_sm
    obtain ⟨E₂, hE₂, hbd₂⟩ :=
      (isSmallError_def g (fun r ↦ proximity (fun z ↦ deriv g z / g z) ⊤ r)).mp hld
    have hprox_f : IsSmallError f (fun r ↦ proximity (fun z ↦ deriv g z / g z) ⊤ r) := by
      refine (isSmallError_def f _).mpr
        ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
      filter_upwards [hbd₁ ε hε, hbd₂ 1 zero_lt_one, eventually_ge_atTop (1 : ℝ)] with
        r hr₁ hr₂ hr1 hrE
      have h1 := hr₁ fun hm ↦ hrE (Or.inl hm)
      have h2 := hr₂ fun hm ↦ hrE (Or.inr hm)
      rw [one_mul, abs_of_nonneg (proximity_nonneg r)] at h2
      rw [abs_of_nonneg (characteristic_nonneg hr1)] at h1
      rw [abs_of_nonneg (proximity_nonneg r)]
      exact h2.trans h1
    refine IsSmallError.of_abs_le ?_ (hg_sm.add hprox_f)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    exact (characteristic_deriv_le_add_proximity_of_differentiable hg hr1).trans (le_abs_self _)

/-- If `g, h` are entire, `h ≠ 0`, `q` is entire with `q * h = g`, and both `g` and `h` are small
relative to transcendental `f`, then `q` is small relative to `f`. -/
private lemma isSmallError_characteristic_of_mul_eq_small {f g h q : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hh : Differentiable ℂ h) (hq : Differentiable ℂ q)
    (hh0 : h ≠ 0) (hmul : ∀ z : ℂ, q z * h z = g z)
    (hg_sm : IsSmallError f (characteristic g ⊤))
    (hh_sm : IsSmallError f (characteristic h ⊤)) :
    IsSmallError f (characteristic q ⊤) := by
  have hg_diff : Differentiable ℂ g := funext hmul ▸ hq.mul hh
  have hh_nz : ∀ᶠ z in codiscrete ℂ, h z ≠ 0 :=
    (meromorphic_of_diff hh).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
      fun z _ ↦ meromorphicOrderAt_ne_top_of_ne_zero_entire hh hh0 z
  have hcod : q =ᶠ[codiscrete ℂ] g * h⁻¹ := by
    filter_upwards [hh_nz] with z hz
    simp only [Pi.mul_apply, Pi.inv_apply, ← hmul z, mul_inv_cancel_right₀ hz]
  set Ch : ℝ := max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
  refine IsSmallError.of_abs_le ?_ ((hg_sm.add hh_sm).add (IsSmallError.of_const hf_tr Ch))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  rw [abs_of_nonneg (characteristic_nonneg hr1),
    characteristic_congr_codiscrete hcod (zero_lt_one.trans_le hr1).ne']
  have h1 := characteristic_mul_top_le_add (meromorphic_of_diff hg_diff)
    (meromorphic_of_diff hh).inv hr1
  have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le (meromorphic_of_diff hh)
    (R := r))).1
  exact (by linarith : characteristic (g * h⁻¹) ⊤ r ≤
    characteristic g ⊤ r + characteristic h ⊤ r + Ch).trans (le_abs_self _)

/-- If `f` is transcendental entire, `a : ℂ`, `p, q` are entire small functions of `f`, and
`p z * (f z - a) = q z` for all `z`, then `p = 0` and `q = 0`. -/
private lemma eq_zero_of_small_mul_sub_const_eq_small {f p q : ℂ → ℂ} {a : ℂ}
    (hf : Differentiable ℂ f) (hf_tr : IsTranscendental f)
    (hp : Differentiable ℂ p) (_hq : Differentiable ℂ q)
    (hp_sm : IsSmallError f (characteristic p ⊤))
    (hq_sm : IsSmallError f (characteristic q ⊤))
    (heq : ∀ z : ℂ, p z * (f z - a) = q z) : p = 0 ∧ q = 0 := by
  have hp0 : p = 0 := by
    by_contra hp_ne
    have hfa_sm : IsSmallError f (characteristic (fun z ↦ f z - a) ⊤) :=
      isSmallError_characteristic_of_mul_eq_small hf_tr hp (hf.sub_const a) hp_ne
        (fun z ↦ by rw [mul_comm]; exact heq z) hq_sm hp_sm
    set Ca : ℝ := posLog ‖a‖ + Real.log 2
    have hf_sm : IsSmallError f (characteristic f ⊤) := by
      refine IsSmallError.of_abs_le ?_ (hfa_sm.add (IsSmallError.of_const hf_tr Ca))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [abs_of_nonneg (characteristic_nonneg hr1)]
      have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r)
        (meromorphic_of_diff hf))).2
      exact (by linarith : characteristic f ⊤ r ≤
        characteristic (fun z ↦ f z - a) ⊤ r + Ca).trans (le_abs_self _)
    exact hf_tr.not_isSmallError_characteristic hf_sm
  refine ⟨hp0, funext fun z ↦ ?_⟩
  have hz := heq z; rw [hp0] at hz; simpa using hz.symm

/-- Given entire `g, h` with `h ≠ 0` and `ShareZeroCM h g`, the quotient `g / h` extends to a
nowhere-vanishing entire function `E` with `g = E * h` and `E' / E = g'/g - h'/h` codiscretely. -/
private lemma exists_entire_ne_zero_mul_of_shareZeroCM {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (hh0 : h ≠ 0)
    (hsh : ShareZeroCM h g) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ z : ℂ, E z ≠ 0) ∧ (∀ z : ℂ, g z = E z * h z) := by
  have hord_eq : ∀ z : ℂ, meromorphicOrderAt h z = meromorphicOrderAt g z := fun z ↦ by
    have h1 := hsh z
    rw [max_eq_left (hh.analyticAt z).meromorphicOrderAt_nonneg,
      max_eq_left (hg.analyticAt z).meromorphicOrderAt_nonneg] at h1
    exact h1
  obtain ⟨E, hE_diff, hE_eq⟩ :=
    exists_entire_div_of_order_le hg hh hh0 fun z ↦ (hord_eq z).le
  refine ⟨E, hE_diff, fun z hz ↦ ?_, hE_eq⟩
  have hntop : meromorphicOrderAt h z ≠ ⊤ := meromorphicOrderAt_ne_top_of_ne_zero_entire hh hh0 z
  have hpos_E : 0 < meromorphicOrderAt E z := by
    have han := hE_diff.analyticAt z
    have hne0 : analyticOrderAt E z ≠ 0 := han.analyticOrderAt_ne_zero.mpr hz
    rw [han.meromorphicOrderAt_eq]
    cases h : analyticOrderAt E z with
    | top => exact WithTop.coe_lt_top 0
    | coe m =>
      rw [h] at hne0
      exact WithTop.coe_lt_coe.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hne0))
  have hmul_ord : meromorphicOrderAt g z = meromorphicOrderAt E z + meromorphicOrderAt h z := by
    rw [show g = E * h from funext hE_eq]
    exact meromorphicOrderAt_mul (meromorphic_of_diff hE_diff z) (meromorphic_of_diff hh z)
  rw [← hord_eq z] at hmul_ord
  lift meromorphicOrderAt h z to ℤ using hntop with k hk
  cases hE_ord : meromorphicOrderAt E z with
  | top =>
    rw [hE_ord, WithTop.top_add] at hmul_ord
    exact WithTop.coe_ne_top hmul_ord
  | coe m =>
    rw [hE_ord] at hmul_ord hpos_E
    have hm_pos : 0 < m := WithTop.coe_lt_coe.mp hpos_E
    have heq_z : (k : ℤ) = m + k := WithTop.coe_injective (by simpa using hmul_ord)
    omega

/-- Iterated differentiation of the linear ODE `h' = u * h + v`: for entire `h, u, v` with
`deriv h = u * h + v` and an entire primitive `U` (`deriv U = u`), we have
`iteratedDeriv k h = diffBell k U * h + Q_k` where `Q_0 = 0` and
`Q_{k+1} = deriv Q_k + diffBell k U * v`. -/
private noncomputable def linearODERemainder (U v : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ ↦ 0
  | k + 1 => fun z ↦ deriv (linearODERemainder U v k) z + Complex.diffBell k U z * v z

private lemma differentiable_linearODERemainder {U v : ℂ → ℂ}
    (hU : Differentiable ℂ U) (hv : Differentiable ℂ v) :
    ∀ k : ℕ, Differentiable ℂ (linearODERemainder U v k)
  | 0 => differentiable_const 0
  | k + 1 =>
    (differentiable_linearODERemainder hU hv k).deriv.add
      ((Complex.differentiable_diffBell hU k).mul hv)

private lemma iteratedDeriv_eq_diffBell_mul_add_remainder {h U v : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hU : Differentiable ℂ U) (hv : Differentiable ℂ v)
    (hode : ∀ z : ℂ, deriv h z = deriv U z * h z + v z) :
    ∀ k : ℕ, ∀ z : ℂ,
      iteratedDeriv k h z = Complex.diffBell k U z * h z + linearODERemainder U v k z
  | 0, z => by simp [linearODERemainder]
  | k + 1, z => by
    have ih := iteratedDeriv_eq_diffBell_mul_add_remainder hh hU hv hode k
    have hB_diff := Complex.differentiable_diffBell hU k
    have hQ_diff := differentiable_linearODERemainder hU hv k
    rw [iteratedDeriv_succ, show iteratedDeriv k h =
        (fun w ↦ Complex.diffBell k U w * h w + linearODERemainder U v k w) from funext ih]
    have hd1 : HasDerivAt (fun w ↦ Complex.diffBell k U w * h w)
        (deriv (Complex.diffBell k U) z * h z + Complex.diffBell k U z * deriv h z) z :=
      (hB_diff z).hasDerivAt.mul (hh z).hasDerivAt
    have hd2 : HasDerivAt (linearODERemainder U v k) (deriv (linearODERemainder U v k) z) z :=
      (hQ_diff z).hasDerivAt
    have hadd_der :
        deriv (fun w ↦ Complex.diffBell k U w * h w + linearODERemainder U v k w) z =
          (deriv (Complex.diffBell k U) z * h z + Complex.diffBell k U z * deriv h z) +
            deriv (linearODERemainder U v k) z :=
      (hd1.add hd2).deriv
    rw [hadd_der, hode z, Complex.diffBell_succ, linearODERemainder]
    ring

/-- Smallness of `diffBell k U` and `linearODERemainder U v k` when `u = deriv U` and `v` are
entire small functions of transcendental entire `f`. -/
private lemma isSmallError_diffBell_and_remainder {f U v : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hU : Differentiable ℂ U) (hv : Differentiable ℂ v)
    (hu_sm : IsSmallError f (characteristic (deriv U) ⊤))
    (hv_sm : IsSmallError f (characteristic v ⊤)) :
    ∀ k : ℕ,
      IsSmallError f (characteristic (Complex.diffBell k U) ⊤) ∧
        IsSmallError f (characteristic (linearODERemainder U v k) ⊤)
  | 0 =>
    ⟨(IsSmallFunction.const hf_tr 1).isSmallError,
      (IsSmallFunction.const hf_tr 0).isSmallError⟩
  | k + 1 => by
    obtain ⟨hBk_sm, hQk_sm⟩ := isSmallError_diffBell_and_remainder hf_tr hU hv hu_sm hv_sm k
    have hBk_diff := Complex.differentiable_diffBell hU k
    have hQk_diff := differentiable_linearODERemainder hU hv k
    have hdB_sm := isSmallError_characteristic_deriv_of_small hf_tr hBk_diff hBk_sm
    have hdQ_sm := isSmallError_characteristic_deriv_of_small hf_tr hQk_diff hQk_sm
    have hB_next : IsSmallFunction f (Complex.diffBell (k + 1) U) := by
      have h1 : IsSmallFunction f (deriv (Complex.diffBell k U)) :=
        ⟨meromorphic_of_diff hBk_diff.deriv, hdB_sm⟩
      have h2 : IsSmallFunction f (deriv U * Complex.diffBell k U) :=
        IsSmallFunction.mul ⟨meromorphic_of_diff hU.deriv, hu_sm⟩
          ⟨meromorphic_of_diff hBk_diff, hBk_sm⟩
      exact h1.add hf_tr h2
    have hQ_next : IsSmallFunction f (linearODERemainder U v (k + 1)) := by
      have h1 : IsSmallFunction f (deriv (linearODERemainder U v k)) :=
        ⟨meromorphic_of_diff hQk_diff.deriv, hdQ_sm⟩
      have h2 : IsSmallFunction f (Complex.diffBell k U * v) :=
        IsSmallFunction.mul ⟨meromorphic_of_diff hBk_diff, hBk_sm⟩
          ⟨meromorphic_of_diff hv, hv_sm⟩
      exact h1.add hf_tr h2
    exact ⟨hB_next.isSmallError, hQ_next.isSmallError⟩

/-- Exact formula for `diffBell k` and `linearODERemainder` when `deriv U = c₁` and `v = c₂`
are constants. -/
private lemma diffBell_and_remainder_of_const {U v : ℂ → ℂ} {c₁ c₂ : ℂ}
    (hU : Differentiable ℂ U) (hU' : ∀ z : ℂ, deriv U z = c₁) (hv : ∀ z : ℂ, v z = c₂) :
    ∀ k : ℕ, (∀ z : ℂ, Complex.diffBell k U z = c₁ ^ k) ∧
      (∀ z : ℂ, linearODERemainder U v (k + 1) z = c₁ ^ k * c₂)
  | 0 => ⟨fun _ ↦ by simp, fun z ↦ by
      simp [linearODERemainder, show deriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0 from deriv_const z 0, hv z]⟩
  | k + 1 => by
    obtain ⟨hBk, hQk1⟩ := diffBell_and_remainder_of_const hU hU' hv k
    have hBk_const : Complex.diffBell k U = fun _ ↦ c₁ ^ k := funext hBk
    have hBk1 : ∀ z : ℂ, Complex.diffBell (k + 1) U z = c₁ ^ (k + 1) := fun z ↦ by
      rw [Complex.diffBell_succ, hBk_const, deriv_const, zero_add, hU' z, pow_succ']
    have hQk1_const : linearODERemainder U v (k + 1) = fun _ ↦ c₁ ^ k * c₂ := funext hQk1
    refine ⟨hBk1, fun z ↦ ?_⟩
    change deriv (linearODERemainder U v (k + 1)) z + Complex.diffBell (k + 1) U z * v z =
      c₁ ^ (k + 1) * c₂
    rw [hQk1_const, deriv_const, zero_add, hBk1 z, hv z]

/-- **Theorem A (`[14]`, Li–Yang 2001; `main.tex:147-151`)**: Let `f` be a nonconstant entire
function, `a ≠ 0` a finite constant, and `1 ≤ n`. If `f`, `iteratedDeriv n f`, and
`iteratedDeriv (n + 1) f` share `a` CM, then `f = deriv f`. -/
theorem theorem_A {f : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w)
    (ha : a ≠ 0) (hn : 1 ≤ n)
    (hsh_n : ShareCM f (iteratedDeriv n f) (fun _ ↦ a))
    (hsh_n1 : ShareCM f (iteratedDeriv (n + 1) f) (fun _ ↦ a)) :
    f = deriv f := by
  -- Step 1: `f` is transcendental entire and `f - a ≠ 0`.
  have hf_tr : IsTranscendental f := isTranscendental_of_shareCM_iteratedDeriv hf hnc hn hsh_n
  let h : ℂ → ℂ := fun z ↦ f z - a
  have hh_diff : Differentiable ℂ h := hf.sub_const a
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    obtain ⟨z, w, hzw⟩ := hnc
    exact hzw ((sub_eq_zero.mp (congrFun h0 z)).trans (sub_eq_zero.mp (congrFun h0 w)).symm)
  -- Step 2: Construct zero-free entire quotients `E₁ = (f⁽ⁿ⁾ - a)/(f - a)` and
  -- `E₂ = (f⁽ⁿ⁺¹⁾ - a)/(f - a)`.
  obtain ⟨E₁, hE₁_diff, hE₁_nz, hE₁_eq⟩ := exists_entire_ne_zero_mul_of_shareZeroCM
    ((diff_iteratedDeriv hf n).sub_const a) hh_diff hh_ne hsh_n
  obtain ⟨E₂, hE₂_diff, hE₂_nz, hE₂_eq⟩ := exists_entire_ne_zero_mul_of_shareZeroCM
    ((diff_iteratedDeriv hf (n + 1)).sub_const a) hh_diff hh_ne hsh_n1
  -- Step 3: Set `φ := E₂ - E₁ = (f⁽ⁿ⁺¹⁾ - f⁽ⁿ⁾) / (f - a)`. If `φ = 0`, we conclude `f = f'`.
  let φ : ℂ → ℂ := fun z ↦ E₂ z - E₁ z
  have hφ_diff : Differentiable ℂ φ := hE₂_diff.sub hE₁_diff
  have hφ_eq : ∀ z : ℂ, iteratedDeriv (n + 1) f z - iteratedDeriv n f z = φ z * h z := fun z ↦ by
    have h1 := hE₁_eq z; have h2 := hE₂_eq z
    dsimp only [φ, h] at h1 h2 ⊢
    linear_combination h2 - h1
  by_cases hφ0 : φ = 0
  · apply eq_deriv_of_iteratedDeriv_succ_eq hf hnc ha hsh_n
    ext z
    have hz := hφ_eq z; rw [hφ0] at hz; simp only [Pi.zero_apply, zero_mul] at hz
    exact sub_eq_zero.mp hz
  -- Step 4: Assume `φ ≠ 0` and derive a contradiction.
  · exfalso
    -- Step 4a: `φ` is small relative to `f`: `T(r, φ) = m(r, φ) = S(r, f)`.
    have hφ_sm : IsSmallError f (characteristic φ ⊤) := by
      have hprox_n := proximity_iteratedDeriv_div_sub_const_isSmallError (a := a) hf hf_tr hn
      have hprox_n1 := proximity_iteratedDeriv_div_sub_const_isSmallError (a := a) hf hf_tr
        (by omega : 1 ≤ n + 1)
      refine IsSmallError.of_abs_le ?_
        ((hprox_n1.add hprox_n).add (IsSmallError.of_const hf_tr (Real.log 2)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [abs_of_nonneg (characteristic_nonneg hr1),
        characteristic_top_eq_proximity_of_differentiable hφ_diff r]
      have hcod : φ =ᶠ[codiscrete ℂ]
          (fun w ↦ iteratedDeriv (n + 1) f w / (f w - a)) -
            (fun w ↦ iteratedDeriv n f w / (f w - a)) := by
        have hnz : ∀ᶠ w in codiscrete ℂ, h w ≠ 0 :=
          (meromorphic_of_diff hh_diff).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
            fun w _ ↦ meromorphicOrderAt_ne_top_of_ne_zero_entire hh_diff hh_ne w
        filter_upwards [hnz] with w hw
        simp only [Pi.sub_apply]
        rw [← sub_div, hφ_eq w, mul_div_cancel_right₀ _ hw]
      rw [proximity_congr_codiscrete hcod (zero_lt_one.trans_le hr1).ne']
      have hsub := proximity_add_top_le
        ((meromorphic_of_diff (diff_iteratedDeriv hf (n + 1))).div (meromorphic_of_diff hh_diff))
        ((meromorphic_of_diff (diff_iteratedDeriv hf n)).div (meromorphic_of_diff hh_diff)).neg r
      simp only [Pi.add_apply, proximity_neg] at hsub
      have hrew : (fun w ↦ iteratedDeriv (n + 1) f w / (f w - a)) -
          (fun w ↦ iteratedDeriv n f w / (f w - a)) =
          (fun w ↦ iteratedDeriv (n + 1) f w / (f w - a)) +
            -(fun w ↦ iteratedDeriv n f w / (f w - a)) := sub_eq_add_neg _ _
      rw [hrew]
      exact hsub.trans (le_abs_self _)
    -- Step 4b: Logarithmic derivatives `α₁ = E₁'/E₁` and `α₂ = E₂'/E₂` are entire and small.
    let α₁ : ℂ → ℂ := fun z ↦ deriv E₁ z / E₁ z
    let α₂ : ℂ → ℂ := fun z ↦ deriv E₂ z / E₂ z
    have hα₁_diff : Differentiable ℂ α₁ := hE₁_diff.deriv.div hE₁_diff hE₁_nz
    have hα₂_diff : Differentiable ℂ α₂ := hE₂_diff.deriv.div hE₂_diff hE₂_nz
    have hα_sm_aux : ∀ (E : ℂ → ℂ) (k : ℕ), Differentiable ℂ E → (∀ z, E z ≠ 0) →
        (∀ z, iteratedDeriv k f z - a = E z * h z) →
        IsSmallError f (characteristic (fun z ↦ deriv E z / E z) ⊤) := by
      intro E k hE_d hE_nz hE_e
      have hfk_a_diff : Differentiable ℂ (fun z ↦ iteratedDeriv k f z - a) :=
        (diff_iteratedDeriv hf k).sub_const a
      have hfk_a_ne : (fun z ↦ iteratedDeriv k f z - a) ≠ 0 := fun h0 ↦ by
        obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, h z₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hh_ne (funext hall)
        have := hE_e z₀; rw [congrFun h0 z₀] at this
        exact mul_ne_zero (hE_nz z₀) hz₀ this.symm
      have hprox_k := proximity_iteratedDeriv_succ_div_sub_const_isSmallError (a := a) hf hf_tr k
      have hprox_0 :=
        proximity_iteratedDeriv_div_sub_const_isSmallError (a := a) hf hf_tr (le_refl 1)
      refine IsSmallError.of_abs_le ?_
        ((hprox_k.add hprox_0).add (IsSmallError.of_const hf_tr (Real.log 2)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      have hEd_div : Differentiable ℂ (fun z ↦ deriv E z / E z) := hE_d.deriv.div hE_d hE_nz
      rw [abs_of_nonneg (characteristic_nonneg hr1),
        characteristic_top_eq_proximity_of_differentiable hEd_div r]
      have hcod : (fun z ↦ deriv E z / E z) =ᶠ[codiscrete ℂ]
          (fun w ↦ iteratedDeriv (k + 1) f w / (iteratedDeriv k f w - a)) -
            (fun w ↦ iteratedDeriv 1 f w / (f w - a)) := by
        have hnz1 : ∀ᶠ w in codiscrete ℂ, h w ≠ 0 :=
          (meromorphic_of_diff hh_diff).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
            fun w _ ↦ meromorphicOrderAt_ne_top_of_ne_zero_entire hh_diff hh_ne w
        have hnz2 : ∀ᶠ w in codiscrete ℂ, iteratedDeriv k f w - a ≠ 0 :=
          (meromorphic_of_diff hfk_a_diff).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
            fun w _ ↦ meromorphicOrderAt_ne_top_of_ne_zero_entire hfk_a_diff hfk_a_ne w
        filter_upwards [hnz1, hnz2] with w hw1 hw2
        have hder : iteratedDeriv (k + 1) f w = deriv E w * h w + E w * deriv f w := by
          have hd_l : deriv (fun z ↦ iteratedDeriv k f z - a) w = iteratedDeriv (k + 1) f w := by
            rw [iteratedDeriv_succ]; exact deriv_sub_const (f := iteratedDeriv k f) a
          have hd_r : deriv (fun z ↦ E z * h z) w = deriv E w * h w + E w * deriv f w := by
            have hd_h : HasDerivAt h (deriv f w) w := by
              simpa [h] using (hf w).hasDerivAt.sub_const a
            exact ((hE_d w).hasDerivAt.mul hd_h).deriv
          rw [← hd_l, show (fun z ↦ iteratedDeriv k f z - a) = fun z ↦ E z * h z from funext hE_e]
          exact hd_r
        have hiter1 : iteratedDeriv 1 f w = deriv f w := by rw [iteratedDeriv_one]
        simp only [Pi.sub_apply, hiter1]
        have hEw := hE_nz w
        rw [hE_e w, hder, add_div, mul_div_mul_right _ _ hw1, mul_div_mul_left _ _ hEw]
        dsimp only [h]; ring
      rw [proximity_congr_codiscrete hcod (zero_lt_one.trans_le hr1).ne']
      have hm1 : Meromorphic (fun w ↦ iteratedDeriv (k + 1) f w / (iteratedDeriv k f w - a)) :=
        (meromorphic_of_diff (diff_iteratedDeriv hf (k + 1))).div (meromorphic_of_diff hfk_a_diff)
      have hm2 : Meromorphic (fun w ↦ iteratedDeriv 1 f w / (f w - a)) :=
        (meromorphic_of_diff (diff_iteratedDeriv hf 1)).div (meromorphic_of_diff hh_diff)
      have hsub := proximity_add_top_le hm1 hm2.neg r
      simp only [Pi.add_apply, proximity_neg] at hsub
      have hrew : (fun w ↦ iteratedDeriv (k + 1) f w / (iteratedDeriv k f w - a)) -
          (fun w ↦ iteratedDeriv 1 f w / (f w - a)) =
          (fun w ↦ iteratedDeriv (k + 1) f w / (iteratedDeriv k f w - a)) +
            -(fun w ↦ iteratedDeriv 1 f w / (f w - a)) := sub_eq_add_neg _ _
      rw [hrew]
      exact hsub.trans (le_abs_self _)
    have hα₁_sm : IsSmallError f (characteristic α₁ ⊤) := hα_sm_aux E₁ n hE₁_diff hE₁_nz hE₁_eq
    have hα₂_sm : IsSmallError f (characteristic α₂ ⊤) :=
      hα_sm_aux E₂ (n + 1) hE₂_diff hE₂_nz hE₂_eq
    -- Step 4c: Solve the 2×2 system `E₂ - E₁ = φ`, `α₂ E₂ - α₁ E₁ = φ'` to prove
    -- `T(r, E₁) = S(r, f)` and `T(r, E₂) = S(r, f)`.
    have hφ'_eq : ∀ z : ℂ, deriv φ z = α₂ z * E₂ z - α₁ z * E₁ z := fun z ↦ by
      have hd : deriv φ z = deriv E₂ z - deriv E₁ z :=
        deriv_fun_sub (hE₂_diff z) (hE₁_diff z)
      rw [hd]
      simp only [α₁, α₂, div_mul_cancel₀ _ (hE₁_nz z), div_mul_cancel₀ _ (hE₂_nz z)]
    have hE₁_sm : IsSmallError f (characteristic E₁ ⊤) := by
      by_cases hα_eq : α₂ = α₁
      · -- `E₂ / E₁` has derivative `0`, hence `E₂ = c * E₁` (`c ≠ 1`), so `E₁ = (c - 1)⁻¹ * φ`.
        have hq_diff : Differentiable ℂ (fun z ↦ E₂ z / E₁ z) := hE₂_diff.div hE₁_diff hE₁_nz
        have hq_der : ∀ z : ℂ, deriv (fun w ↦ E₂ w / E₁ w) z = 0 := fun z ↦ by
          rw [deriv_fun_div (hE₂_diff z) (hE₁_diff z) (hE₁_nz z)]
          have h1 : α₂ z = α₁ z := congrFun hα_eq z
          dsimp only [α₁, α₂] at h1
          have h2 : deriv E₂ z * E₁ z = E₂ z * deriv E₁ z := by
            have := (div_eq_div_iff (hE₂_nz z) (hE₁_nz z)).mp h1
            linear_combination this
          rw [h2, sub_self, zero_div]
        set c : ℂ := E₂ 0 / E₁ 0
        have hE₂_c : ∀ z : ℂ, E₂ z = c * E₁ z := fun z ↦ by
          have hc := is_const_of_deriv_eq_zero hq_diff hq_der z 0
          exact (div_eq_iff (hE₁_nz z)).mp hc
        have hc_ne1 : c - 1 ≠ 0 := by
          intro h1
          have hc1 : c = 1 := sub_eq_zero.mp h1
          apply hφ0; ext z; simp only [φ, hE₂_c z, hc1, one_mul, sub_self, Pi.zero_apply]
        have hmul : ∀ z : ℂ, E₁ z * (fun _ : ℂ ↦ c - 1) z = φ z := fun z ↦ by
          simp only [φ, hE₂_c z]; ring
        exact isSmallError_characteristic_of_mul_eq_small hf_tr (differentiable_const (c - 1))
          hE₁_diff (fun h0 ↦ hc_ne1 (congrFun h0 0)) hmul hφ_sm
          (IsSmallFunction.const hf_tr (c - 1)).isSmallError
      · -- `(α₂ - α₁) * E₁ = φ' - α₂ * φ`, so `E₁` is small.
        have hφ'_sm := isSmallError_characteristic_deriv_of_small hf_tr hφ_diff hφ_sm
        have hdiff_sm : IsSmallFunction f (α₂ - α₁) :=
          IsSmallFunction.sub hf_tr ⟨meromorphic_of_diff hα₂_diff, hα₂_sm⟩
            ⟨meromorphic_of_diff hα₁_diff, hα₁_sm⟩
        have hrhs_sm : IsSmallFunction f (deriv φ - α₂ * φ) :=
          IsSmallFunction.sub hf_tr ⟨meromorphic_of_diff hφ_diff.deriv, hφ'_sm⟩
            (IsSmallFunction.mul ⟨meromorphic_of_diff hα₂_diff, hα₂_sm⟩
              ⟨meromorphic_of_diff hφ_diff, hφ_sm⟩)
        have hmul : ∀ z : ℂ, E₁ z * (α₂ - α₁) z = (deriv φ - α₂ * φ) z := fun z ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply, hφ'_eq z, φ]; ring
        exact isSmallError_characteristic_of_mul_eq_small hf_tr (hα₂_diff.sub hα₁_diff) hE₁_diff
          (sub_ne_zero.mpr hα_eq) hmul hrhs_sm.isSmallError hdiff_sm.isSmallError
    have hE₂_sm : IsSmallError f (characteristic E₂ ⊤) := by
      have hsum : E₂ = φ + E₁ := funext fun z ↦ by simp [φ]
      rw [hsum]
      exact (IsSmallFunction.add hf_tr ⟨meromorphic_of_diff hφ_diff, hφ_sm⟩
        ⟨meromorphic_of_diff hE₁_diff, hE₁_sm⟩).isSmallError
    -- Step 4d: Differentiate `f⁽ⁿ⁾ - a = E₁ * h` and combine with `f⁽ⁿ⁺¹⁾ - a = E₂ * h`
    -- to obtain the first-order linear ODE `h' = u * h + v` with entire small `u, v`.
    let u : ℂ → ℂ := fun z ↦ (E₂ z - deriv E₁ z) / E₁ z
    let v : ℂ → ℂ := fun z ↦ a / E₁ z
    have hu_diff : Differentiable ℂ u := (hE₂_diff.sub hE₁_diff.deriv).div hE₁_diff hE₁_nz
    have hv_diff : Differentiable ℂ v := (differentiable_const a).div hE₁_diff hE₁_nz
    have hE₁_ne : E₁ ≠ 0 := fun h0 ↦ hE₁_nz 0 (congrFun h0 0)
    have hE₁'_sm := isSmallError_characteristic_deriv_of_small hf_tr hE₁_diff hE₁_sm
    have hu_sm : IsSmallError f (characteristic u ⊤) := by
      have hnum_sm : IsSmallFunction f (E₂ - deriv E₁) :=
        IsSmallFunction.sub hf_tr ⟨meromorphic_of_diff hE₂_diff, hE₂_sm⟩
          ⟨meromorphic_of_diff hE₁_diff.deriv, hE₁'_sm⟩
      exact isSmallError_characteristic_of_mul_eq_small hf_tr hE₁_diff hu_diff hE₁_ne
        (fun z ↦ by simp only [u, Pi.sub_apply, div_mul_cancel₀ _ (hE₁_nz z)])
        hnum_sm.isSmallError hE₁_sm
    have hv_sm : IsSmallError f (characteristic v ⊤) :=
      isSmallError_characteristic_of_mul_eq_small hf_tr hE₁_diff hv_diff hE₁_ne
        (fun z ↦ by simp only [v, div_mul_cancel₀ _ (hE₁_nz z)])
        (IsSmallFunction.const hf_tr a).isSmallError hE₁_sm
    have hode : ∀ z : ℂ, deriv h z = u z * h z + v z := fun z ↦ by
      have hd_l : deriv (fun w ↦ iteratedDeriv n f w - a) z = iteratedDeriv (n + 1) f z := by
        rw [iteratedDeriv_succ]; exact deriv_sub_const (f := iteratedDeriv n f) a
      have hd_r : deriv (fun w ↦ E₁ w * h w) z = deriv E₁ z * h z + E₁ z * deriv h z :=
        ((hE₁_diff z).hasDerivAt.mul (hh_diff z).hasDerivAt).deriv
      have heq_der : iteratedDeriv (n + 1) f z = deriv E₁ z * h z + E₁ z * deriv h z := by
        rw [← hd_l, show (fun w ↦ iteratedDeriv n f w - a) = fun w ↦ E₁ w * h w from funext hE₁_eq]
        exact hd_r
      have h2 := hE₂_eq z
      have hlin : E₁ z * deriv h z = (E₂ z - deriv E₁ z) * h z + a := by
        linear_combination h2 - heq_der
      have hE₁z := hE₁_nz z
      dsimp only [u, v]
      field_simp [hE₁z]
      linear_combination hlin
    -- Step 4e: Take an entire primitive `U` of `u` (`deriv U = u`) and expand `h⁽ⁿ⁾` and `h⁽ⁿ⁺¹⁾`.
    obtain ⟨U, hU_deriv⟩ := hu_diff.isExactOn_univ
    have hU_diff : Differentiable ℂ U := fun z ↦ (hU_deriv z (mem_univ z)).differentiableAt
    have hU'_eq : ∀ z : ℂ, deriv U z = u z := fun z ↦ (hU_deriv z (mem_univ z)).deriv
    have hode_U : ∀ z : ℂ, deriv h z = deriv U z * h z + v z := fun z ↦ by
      rw [hU'_eq z]; exact hode z
    have hiter_h : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k h = iteratedDeriv k f := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hdh : deriv h = deriv f := funext fun z ↦ deriv_sub_const (f := f) a
      rw [hdh]
    have hsmall_n := isSmallError_diffBell_and_remainder hf_tr hU_diff hv_diff
      (by rwa [show deriv U = u from funext hU'_eq]) hv_sm n
    have hsmall_n1 := isSmallError_diffBell_and_remainder hf_tr hU_diff hv_diff
      (by rwa [show deriv U = u from funext hU'_eq]) hv_sm (n + 1)
    -- Comparing `h⁽ⁿ⁾ = B_n(U) h + Q_n` with `h⁽ⁿ⁾ = E₁ h + a` gives `B_n(U) = E₁` and `Q_n = a`.
    have hPn_Qn : (Complex.diffBell n U - E₁) = 0 ∧
        ((fun _ : ℂ ↦ a) - linearODERemainder U v n) = 0 := by
      refine eq_zero_of_small_mul_sub_const_eq_small (a := a) hf hf_tr
        ((Complex.differentiable_diffBell hU_diff n).sub hE₁_diff)
        ((differentiable_const a).sub (differentiable_linearODERemainder hU_diff hv_diff n))
        (IsSmallFunction.sub hf_tr
          ⟨meromorphic_of_diff (Complex.differentiable_diffBell hU_diff n), hsmall_n.1⟩
          ⟨meromorphic_of_diff hE₁_diff, hE₁_sm⟩).isSmallError
        (IsSmallFunction.sub hf_tr (IsSmallFunction.const hf_tr a)
          ⟨meromorphic_of_diff (differentiable_linearODERemainder hU_diff hv_diff n),
            hsmall_n.2⟩).isSmallError
        fun z ↦ ?_
      have h1 := iteratedDeriv_eq_diffBell_mul_add_remainder hh_diff hU_diff hv_diff hode_U n z
      rw [hiter_h n hn] at h1
      have h2 := hE₁_eq z
      simp only [Pi.sub_apply]
      dsimp only [h] at h1 h2
      linear_combination h2 - h1
    have hBn_eq_E₁ : ∀ z : ℂ, Complex.diffBell n U z = E₁ z := fun z ↦
      sub_eq_zero.mp (congrFun hPn_Qn.1 z)
    have hQn_eq_a : ∀ z : ℂ, linearODERemainder U v n z = a := fun z ↦
      (sub_eq_zero.mp (congrFun hPn_Qn.2 z)).symm
    have hPn1 : Complex.diffBell (n + 1) U = E₂ := by
      have hpair := eq_zero_of_small_mul_sub_const_eq_small (a := a) hf hf_tr
        ((Complex.differentiable_diffBell hU_diff (n + 1)).sub hE₂_diff)
        ((differentiable_const a).sub (differentiable_linearODERemainder hU_diff hv_diff (n + 1)))
        (IsSmallFunction.sub hf_tr
          ⟨meromorphic_of_diff (Complex.differentiable_diffBell hU_diff (n + 1)), hsmall_n1.1⟩
          ⟨meromorphic_of_diff hE₂_diff, hE₂_sm⟩).isSmallError
        (IsSmallFunction.sub hf_tr (IsSmallFunction.const hf_tr a)
          ⟨meromorphic_of_diff (differentiable_linearODERemainder hU_diff hv_diff (n + 1)),
            hsmall_n1.2⟩).isSmallError
        fun z ↦ ?_
      · exact sub_eq_zero.mp hpair.1
      · have h1 :=
          iteratedDeriv_eq_diffBell_mul_add_remainder hh_diff hU_diff hv_diff hode_U (n + 1) z
        rw [hiter_h (n + 1) (by omega)] at h1
        have h2 := hE₂_eq z
        simp only [Pi.sub_apply]
        dsimp only [h] at h1 h2
        linear_combination h2 - h1
    -- Step 4f: Deduce `u` is a constant `c₁` (directly for `n = 1`, via Tumura–Clunie for `n ≥ 2`).
    have hu_const : ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ z : ℂ, deriv U z = c₁ := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · -- `n = 1`: `Q_1 = v = a / E₁` and `Q_1 = a` give `E₁ = 1`, hence `u = B_1(U) = E₁ = 1`.
        have hE₁_one : ∀ z : ℂ, E₁ z = 1 := fun z ↦ by
          have hq := hQn_eq_a z
          simp only [linearODERemainder, Complex.diffBell_zero, one_mul,
            show deriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0 from deriv_const z 0, zero_add, v] at hq
          have h1 : a = a * E₁ z := (div_eq_iff (hE₁_nz z)).mp hq
          exact mul_left_cancel₀ ha (by linear_combination -h1)
        refine ⟨1, one_ne_zero, fun z ↦ ?_⟩
        have hb1 := hBn_eq_E₁ z
        rw [Complex.diffBell_succ, Complex.diffBell_zero, mul_one,
          show deriv (Complex.diffBell 0 U) z = 0 from deriv_const z 1, zero_add, hE₁_one z] at hb1
        exact hb1
      · -- `n ≥ 2`: apply Tumura–Clunie to `F(z) = exp(U(z))`, whose `n`-th derivative is
        -- `exp(U(z)) * B_n(U)(z) = exp(U(z)) * E₁(z) ≠ 0`.
        let F : ℂ → ℂ := fun z ↦ Complex.exp (U z)
        have hF_diff : Differentiable ℂ F := Complex.differentiable_exp.comp hU_diff
        have hFn_nz : ∀ z : ℂ, iteratedDeriv n F z ≠ 0 := fun z ↦ by
          rw [Complex.iteratedDeriv_cexp_comp hU_diff n z, hBn_eq_E₁ z]
          exact mul_ne_zero (Complex.exp_ne_zero _) (hE₁_nz z)
        obtain ⟨α, β, hα0, hF_eq⟩ := Complex.exists_eq_exp_affine_of_iteratedDeriv_ne_zero
          hF_diff (by omega : 2 ≤ n) (fun z ↦ Complex.exp_ne_zero _) hFn_nz
        refine ⟨α, hα0, fun z ↦ ?_⟩
        have hd_l : deriv F z = Complex.exp (U z) * deriv U z :=
          ((Complex.hasDerivAt_exp (U z)).comp z (hU_diff z).hasDerivAt).deriv
        have hd_r : deriv (fun w ↦ Complex.exp (α * w + β)) z =
            Complex.exp (α * z + β) * α := by
          have hlin : HasDerivAt (fun w : ℂ ↦ α * w + β) α z := by
            simpa using ((hasDerivAt_id z).const_mul α).add_const β
          exact ((Complex.hasDerivAt_exp (α * z + β)).comp z hlin).deriv
        have hEq := congrArg (fun g : ℂ → ℂ ↦ deriv g z) (funext hF_eq)
        rw [hd_l, hd_r, ← hF_eq z] at hEq
        exact mul_left_cancel₀ (Complex.exp_ne_zero (U z)) hEq
    -- Step 4g: With `deriv U = c₁` constant, `E₁ = c₁ ^ n`, `v = a / c₁ ^ n`, and
    -- `Q_n = c₁ ^ (n - 1) * v = a / c₁`, so `Q_n = a` forces `c₁ = 1`, hence `E₁ = 1 = E₂`
    -- and `φ = 0`, contradiction.
    obtain ⟨c₁, hc₁0, hU'_c₁⟩ := hu_const
    have hE₁_val : ∀ z : ℂ, E₁ z = c₁ ^ n := fun z ↦ by
      rw [← hBn_eq_E₁ z]
      exact (diffBell_and_remainder_of_const hU_diff hU'_c₁
        (fun w ↦ rfl : ∀ w, (fun _ : ℂ ↦ (0 : ℂ)) w = 0) n).1 z
    have hv_const : ∀ z : ℂ, v z = a / c₁ ^ n := fun z ↦ by simp only [v, hE₁_val z]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hQm : linearODERemainder U v (m + 1) 0 = c₁ ^ m * (a / c₁ ^ (m + 1)) :=
      (diffBell_and_remainder_of_const hU_diff hU'_c₁ hv_const m).2 0
    rw [hQn_eq_a 0] at hQm
    have hc₁_eq1 : c₁ = 1 := by
      have hpow_ne : c₁ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hc₁0
      have h1 : a * c₁ ^ (m + 1) = c₁ ^ m * a := by
        have := congrArg (· * c₁ ^ (m + 1)) hQm
        rw [mul_assoc, div_mul_cancel₀ _ hpow_ne] at this
        exact this
      rw [pow_succ] at h1
      have h2 : (a * c₁ ^ m) * c₁ = (a * c₁ ^ m) * 1 := by linear_combination h1
      exact mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero m hc₁0)) h2
    have hE₁_1 : ∀ z : ℂ, E₁ z = 1 := fun z ↦ by rw [hE₁_val z, hc₁_eq1, one_pow]
    have hE₂_1 : ∀ z : ℂ, E₂ z = 1 := fun z ↦ by
      rw [← congrFun hPn1 z]
      have hB := (diffBell_and_remainder_of_const hU_diff hU'_c₁ hv_const (m + 1 + 1)).1 z
      rw [hB, hc₁_eq1, one_pow]
    apply hφ0; ext z; simp only [φ, hE₁_1 z, hE₂_1 z, sub_self, Pi.zero_apply]

end Papers.arxiv_1507_08337
