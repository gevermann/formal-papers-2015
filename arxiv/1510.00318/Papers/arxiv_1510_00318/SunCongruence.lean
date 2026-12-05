module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Savin, "About special elements in
   quaternion algebras over finite fields", arXiv:1510.00318 (submitted 2015-10-01, updated
   2016-03-30), https://arxiv.org/abs/1510.00318. Original paper copyright (c) 2015 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Sun–Sun Fibonacci Congruence (`arXiv:1510.00318`)

Formalization of the Sun–Sun Fibonacci congruence modulo primes `p ∉ {2, 5}`, together with the
specializations for primes `p ≡ 13, 17 (mod 20)` used in Diana Savin, *About special elements in
quaternion algebras over finite fields* (`arXiv:1510.00318`, `main.tex`).

## Main declarations

- `Papers.arxiv_1510_00318.sunFibIndex`: index `|p - (p | 5)| / 2` in Sun–Sun's congruence.
- `Papers.arxiv_1510_00318.sunFibIndex_def`,
  `Papers.arxiv_1510_00318.sunFibIndex_eq_sub_one_div_two`,
  `Papers.arxiv_1510_00318.sunFibIndex_eq_add_one_div_two`,
  `Papers.arxiv_1510_00318.two_mul_sunFibIndex`.
- `Papers.arxiv_1510_00318.legendreSym_five_eq_legendreSym`,
  `Papers.arxiv_1510_00318.legendreSym_five_eq_one_iff`,
  `Papers.arxiv_1510_00318.legendreSym_five_eq_neg_one_iff`,
  `Papers.arxiv_1510_00318.legendreSym_five_of_mod_twenty`,
  `Papers.arxiv_1510_00318.odd_add_one_div_two_of_mod_twenty`.
- `Papers.arxiv_1510_00318.fib_sunFibIndex_mod_four_eq_one`,
  `Papers.arxiv_1510_00318.fib_sunFibIndex_mod_four_eq_three`,
  `Papers.arxiv_1510_00318.fib_sunFibIndex_zmod`: Sun–Sun's congruence for
  `Nat.fib (sunFibIndex p) : ZMod p`.
- `Papers.arxiv_1510_00318.dvd_fib_add_one_div_two_of_mod_twenty`: `p ∣ Nat.fib ((p + 1) / 2)`
  for primes `p ≡ 13, 17 (mod 20)`.

## Source correspondence

- **Theorem 1.1** (`main.tex`, lines 129–139; citing Sun–Sun 1992):
  `Papers.arxiv_1510_00318.fib_sunFibIndex_mod_four_eq_one`,
  `Papers.arxiv_1510_00318.fib_sunFibIndex_mod_four_eq_three`, and
  `Papers.arxiv_1510_00318.fib_sunFibIndex_zmod`.
- **Theorem 2.1 proof step** (`main.tex`, lines 253–258):
  `Papers.arxiv_1510_00318.legendreSym_five_of_mod_twenty`,
  `Papers.arxiv_1510_00318.odd_add_one_div_two_of_mod_twenty`, and
  `Papers.arxiv_1510_00318.dvd_fib_add_one_div_two_of_mod_twenty`.
-/

public section

namespace Papers.arxiv_1510_00318

/-- Local primality witness `Fact (Nat.Prime 5)` used for `legendreSym 5`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Index `sunFibIndex` and Legendre symbol modulo `5` -/

/-- Index `(p - (p | 5)) / 2` appearing in Sun–Sun's Fibonacci congruence, defined without integer
truncation via `((p : ℤ) - legendreSym 5 p).natAbs / 2`. -/
@[expose] def sunFibIndex (p : ℕ) : ℕ :=
  ((p : ℤ) - legendreSym 5 p).natAbs / 2

/-- Definitional formula for `Papers.arxiv_1510_00318.sunFibIndex`. -/
theorem sunFibIndex_def (p : ℕ) :
    sunFibIndex p = ((p : ℤ) - legendreSym 5 p).natAbs / 2 :=
  rfl

/-- Evaluation of `sunFibIndex p` when `1 ≤ p` and `legendreSym 5 p = 1`. -/
theorem sunFibIndex_eq_sub_one_div_two {p : ℕ} (hp : 1 ≤ p) (h : legendreSym 5 p = 1) :
    sunFibIndex p = (p - 1) / 2 := by
  rw [sunFibIndex_def, h]
  omega

/-- Evaluation of `sunFibIndex p` when `legendreSym 5 p = -1`. -/
theorem sunFibIndex_eq_add_one_div_two {p : ℕ} (h : legendreSym 5 p = -1) :
    sunFibIndex p = (p + 1) / 2 := by
  rw [sunFibIndex_def, h]
  omega

/-- Quadratic reciprocity symmetry `(p | 5) = (5 | p)` for an odd prime `p`. -/
theorem legendreSym_five_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym 5 p = legendreSym p 5 :=
  (legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2).symm

/-- Characterization `legendreSym 5 p = 1 ↔ p % 5 = 1 ∨ p % 5 = 4` for all `p : ℕ`. -/
theorem legendreSym_five_eq_one_iff (p : ℕ) :
    legendreSym 5 p = 1 ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have h2 : legendreSym 5 ((2 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' 5).mpr (by decide)
  have h3 : legendreSym 5 ((3 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' 5).mpr (by decide)
  have h4 : legendreSym 5 ((4 : ℕ) : ℤ) = 1 :=
    (legendreSym.eq_one_iff' 5 (by decide)).mpr ⟨2, by decide⟩
  rw [legendreSym.mod 5 p, ← Int.natCast_mod]
  have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
  interval_cases hr : p % 5
  · simp
  · simp
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide

/-- Characterization `legendreSym 5 p = -1 ↔ p % 5 = 2 ∨ p % 5 = 3` for all `p : ℕ`. -/
theorem legendreSym_five_eq_neg_one_iff (p : ℕ) :
    legendreSym 5 p = -1 ↔ p % 5 = 2 ∨ p % 5 = 3 := by
  have h2 : legendreSym 5 ((2 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' 5).mpr (by decide)
  have h3 : legendreSym 5 ((3 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' 5).mpr (by decide)
  have h4 : legendreSym 5 ((4 : ℕ) : ℤ) = 1 :=
    (legendreSym.eq_one_iff' 5 (by decide)).mpr ⟨2, by decide⟩
  rw [legendreSym.mod 5 p, ← Int.natCast_mod]
  have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
  interval_cases hr : p % 5
  · simp
  · simp
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide

/-- For any `p : ℕ` with `p ≡ 13` or `17 (mod 20)`, `legendreSym 5 p = -1`. -/
theorem legendreSym_five_of_mod_twenty {p : ℕ} (hp20 : p % 20 = 13 ∨ p % 20 = 17) :
    legendreSym 5 p = -1 := by
  rw [legendreSym_five_eq_neg_one_iff]
  omega

/-- For any `p : ℕ` with `p ≡ 13` or `17 (mod 20)`, `(p + 1) / 2` is odd. -/
theorem odd_add_one_div_two_of_mod_twenty {p : ℕ} (hp20 : p % 20 = 13 ∨ p % 20 = 17) :
    Odd ((p + 1) / 2) :=
  Nat.odd_iff.mpr (by omega)

/-- Exact identity `(2 * sunFibIndex p : ℤ) = (p : ℤ) - legendreSym 5 p` for primes
`p ∉ {2, 5}`. -/
theorem two_mul_sunFibIndex {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (2 * sunFibIndex p : ℤ) = (p : ℤ) - legendreSym 5 p := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp5_mod : p % 5 ≠ 0 := by
    intro h0
    exact hp5 ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) |>.resolve_left (by decide)).symm
  rcases (by omega : p % 5 = 1 ∨ p % 5 = 4 ∨ p % 5 = 2 ∨ p % 5 = 3) with
      h1 | h4 | h2 | h3
  · have hleg : legendreSym 5 p = 1 := (legendreSym_five_eq_one_iff p).mpr (Or.inl h1)
    rw [sunFibIndex_eq_sub_one_div_two hp.one_lt.le hleg, hleg]
    omega
  · have hleg : legendreSym 5 p = 1 := (legendreSym_five_eq_one_iff p).mpr (Or.inr h4)
    rw [sunFibIndex_eq_sub_one_div_two hp.one_lt.le hleg, hleg]
    omega
  · have hleg : legendreSym 5 p = -1 := (legendreSym_five_eq_neg_one_iff p).mpr (Or.inl h2)
    rw [sunFibIndex_eq_add_one_div_two hleg, hleg]
    omega
  · have hleg : legendreSym 5 p = -1 := (legendreSym_five_eq_neg_one_iff p).mpr (Or.inr h3)
    rw [sunFibIndex_eq_add_one_div_two hleg, hleg]
    omega

/-! ### 2. Proof of Sun–Sun's congruence via `cyclotomic 5 (ZMod p)` -/

private def sunSqrtFive {L : Type*} [Ring L] (ζ : L) : L := ζ + ζ ^ 4 - ζ ^ 2 - ζ ^ 3

private def sunAlpha {L : Type*} [Ring L] (ζ : L) : L := -(ζ ^ 2 + ζ ^ 3)

private def sunBeta {L : Type*} [Ring L] (ζ : L) : L := -(ζ + ζ ^ 4)

private lemma sun_primRoot_sum {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ 5)
    (h5 : (5 : L) ≠ 0) :
    ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have hNe5 : NeZero (5 : L) := ⟨h5⟩
  have hcyc := Polynomial.cyclotomic_prime L 5
  have hroot : Polynomial.IsRoot (Polynomial.cyclotomic 5 L) ζ :=
    (@Polynomial.isRoot_cyclotomic_iff L _ 5 _ hNe5 ζ).mpr hζ
  have hev : Polynomial.eval ζ (∑ i ∈ Finset.range 5, Polynomial.X ^ i) = 0 := by
    rw [← hcyc]
    exact hroot
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at hev
  linear_combination hev

private lemma sun_zeta_sub_ne_zero {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ 5) :
    ζ ^ 2 - ζ ^ 3 ≠ 0 := by
  intro h0
  have hζ5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hζ_ne0 : ζ ≠ 0 := fun hz0 ↦ by rw [hz0, zero_pow (by decide)] at hζ5; exact zero_ne_one hζ5
  have hmul : ζ ^ 2 * (1 - ζ) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp hmul with hz2 | h1z
  · exact absurd hz2 (pow_ne_zero 2 hζ_ne0)
  · exact hζ.ne_one (by decide) (sub_eq_zero.mp h1z).symm

private lemma sun_zeta_relations {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ 5)
    (h5 : (5 : L) ≠ 0) :
    sunAlpha ζ + sunBeta ζ = 1 ∧
      sunAlpha ζ * sunBeta ζ = -1 ∧
      sunSqrtFive ζ ^ 2 = 5 ∧
      sunSqrtFive ζ ≠ 0 ∧
      sunAlpha ζ ≠ 0 ∧
      2 * sunAlpha ζ = 1 + sunSqrtFive ζ ∧
      2 * sunBeta ζ = 1 - sunSqrtFive ζ ∧
      sunSqrtFive ζ = -sunAlpha ζ * (ζ ^ 2 - ζ ^ 3) ^ 2 ∧
      (ζ ^ 2 - ζ ^ 3) * sunAlpha ζ = ζ - ζ ^ 4 := by
  have hζ5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hζ6 : ζ ^ 6 = ζ := by rw [show (6 : ℕ) = 5 + 1 by rfl, pow_add, hζ5, one_mul, pow_one]
  have hζ7 : ζ ^ 7 = ζ ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, hζ5, one_mul]
  have hsum := sun_primRoot_sum hζ h5
  have hadd : sunAlpha ζ + sunBeta ζ = 1 := by
    dsimp [sunAlpha, sunBeta]; linear_combination -hsum
  have hmul : sunAlpha ζ * sunBeta ζ = -1 := by
    have hexp : sunAlpha ζ * sunBeta ζ = ζ ^ 3 + ζ ^ 6 + ζ ^ 4 + ζ ^ 7 := by
      dsimp [sunAlpha, sunBeta]; ring
    rw [hexp, hζ6, hζ7]
    linear_combination hsum
  have hsub : sunAlpha ζ - sunBeta ζ = sunSqrtFive ζ := by
    dsimp [sunAlpha, sunBeta, sunSqrtFive]; ring
  have hsq : sunSqrtFive ζ ^ 2 = 5 := by
    calc
      sunSqrtFive ζ ^ 2 = (sunAlpha ζ - sunBeta ζ) ^ 2 := by rw [hsub]
      _ = (sunAlpha ζ + sunBeta ζ) ^ 2 - 4 * (sunAlpha ζ * sunBeta ζ) := by ring
      _ = 1 ^ 2 - 4 * (-1) := by rw [hadd, hmul]
      _ = 5 := by norm_num
  have hs_ne : sunSqrtFive ζ ≠ 0 := fun hs0 ↦ by
    rw [hs0, zero_pow (by decide)] at hsq; exact h5 hsq.symm
  have hα_ne : sunAlpha ζ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmul; exact zero_ne_one (by linear_combination -hmul)
  have h2α : 2 * sunAlpha ζ = 1 + sunSqrtFive ζ := by linear_combination hadd + hsub
  have h2β : 2 * sunBeta ζ = 1 - sunSqrtFive ζ := by linear_combination hadd - hsub
  have hs_zeta : sunSqrtFive ζ = -sunAlpha ζ * (ζ ^ 2 - ζ ^ 3) ^ 2 := by
    have hexp : -sunAlpha ζ * (ζ ^ 2 - ζ ^ 3) ^ 2 =
        (ζ ^ 2 + ζ ^ 3) * (ζ ^ 4 - 2 * ζ ^ 5 + ζ ^ 6) := by dsimp [sunAlpha]; ring
    rw [hexp, hζ5, hζ6]
    have hexp2 : (ζ ^ 2 + ζ ^ 3) * (ζ ^ 4 - 2 * 1 + ζ) =
        ζ ^ 6 + ζ ^ 7 - 2 * ζ ^ 2 - ζ ^ 3 + ζ ^ 4 := by ring
    rw [hexp2, hζ6, hζ7]
    dsimp [sunSqrtFive]; ring
  have hzeta_alpha : (ζ ^ 2 - ζ ^ 3) * sunAlpha ζ = ζ - ζ ^ 4 := by
    have hexp : (ζ ^ 2 - ζ ^ 3) * sunAlpha ζ = -(ζ ^ 4 - ζ ^ 6) := by dsimp [sunAlpha]; ring
    rw [hexp, hζ6]; ring
  exact ⟨hadd, hmul, hsq, hs_ne, hα_ne, h2α, h2β, hs_zeta, hzeta_alpha⟩

private lemma sun_binet {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ 5)
    (h5 : (5 : L) ≠ 0) (n : ℕ) :
    sunSqrtFive ζ * (Nat.fib n : L) = sunAlpha ζ ^ n - sunBeta ζ ^ n := by
  obtain ⟨hadd, hmul, _, _, _, _, _, _, _⟩ := sun_zeta_relations hζ h5
  have hsub : sunAlpha ζ - sunBeta ζ = sunSqrtFive ζ := by
    dsimp [sunAlpha, sunBeta, sunSqrtFive]; ring
  have hα_sq : sunAlpha ζ ^ 2 = sunAlpha ζ + 1 := by
    have h0 : sunAlpha ζ ^ 2 - (sunAlpha ζ + sunBeta ζ) * sunAlpha ζ +
        sunAlpha ζ * sunBeta ζ = 0 := by ring
    rw [hadd, hmul] at h0; linear_combination h0
  have hβ_sq : sunBeta ζ ^ 2 = sunBeta ζ + 1 := by
    have h0 : sunBeta ζ ^ 2 - (sunAlpha ζ + sunBeta ζ) * sunBeta ζ +
        sunAlpha ζ * sunBeta ζ = 0 := by ring
    rw [hadd, hmul] at h0; linear_combination h0
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hsub]
  | more n ih0 ih1 =>
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih0, ih1]
    calc
      sunAlpha ζ ^ n - sunBeta ζ ^ n + (sunAlpha ζ ^ (n + 1) - sunBeta ζ ^ (n + 1))
        = sunAlpha ζ ^ n * (sunAlpha ζ + 1) - sunBeta ζ ^ n * (sunBeta ζ + 1) := by ring
      _ = sunAlpha ζ ^ n * sunAlpha ζ ^ 2 - sunBeta ζ ^ n * sunBeta ζ ^ 2 := by
          rw [← hα_sq, ← hβ_sq]
      _ = sunAlpha ζ ^ (n + 2) - sunBeta ζ ^ (n + 2) := by ring

private lemma legendreSym_five_cases {p : ℕ} [Fact p.Prime] (hp5 : p ≠ 5) :
    legendreSym 5 p = 1 ∨ legendreSym 5 p = -1 := by
  have hp : p.Prime := Fact.out
  have hp5_mod : p % 5 ≠ 0 := by
    intro h0
    exact hp5 ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) |>.resolve_left (by decide)).symm
  have hlt1 := (legendreSym_five_eq_one_iff p).mpr
  have hlt2 := (legendreSym_five_eq_neg_one_iff p).mpr
  omega

private lemma sunAlpha_pow_sunFibIndex_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {L : Type*} [Field L] [Algebra (ZMod p) L] [CharP L p] {ζ : L} (hζ : IsPrimitiveRoot ζ 5)
    (h2_ne : (2 : L) ≠ 0) (h5_ne : (5 : L) ≠ 0) :
    (sunAlpha ζ ^ sunFibIndex p) ^ 2 = (legendreSym 5 p : L) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨_, hmul, hsq, _, hα_ne, h2α, h2β, _, _⟩ := sun_zeta_relations hζ h5_ne
  have hs_pow : sunSqrtFive ζ ^ (p - 1) = (legendreSym 5 p : L) := by
    have hp1_even : p - 1 = 2 * ((p - 1) / 2) := by omega
    have hdiv : p / 2 = (p - 1) / 2 := by omega
    have hpow_zmod : (5 : ZMod p) ^ ((p - 1) / 2) = (legendreSym 5 p : ZMod p) := by
      rw [legendreSym_five_eq_legendreSym hp2, ← hdiv]
      simpa using (legendreSym.eq_pow p 5).symm
    have hpow_L : (5 : L) ^ ((p - 1) / 2) = (legendreSym 5 p : L) := by
      have hm := congrArg (algebraMap (ZMod p) L) hpow_zmod
      simpa only [map_pow, map_ofNat, map_intCast] using hm
    calc
      sunSqrtFive ζ ^ (p - 1) = (sunSqrtFive ζ ^ 2) ^ ((p - 1) / 2) := by
          rw [← pow_mul, ← hp1_even]
      _ = (5 : L) ^ ((p - 1) / 2) := by rw [hsq]
      _ = (legendreSym 5 p : L) := hpow_L
  have hsp : sunSqrtFive ζ ^ p = (legendreSym 5 p : L) * sunSqrtFive ζ := by
    calc
      sunSqrtFive ζ ^ p = sunSqrtFive ζ ^ ((p - 1) + 1) := by
          rw [Nat.sub_add_cancel hp.one_lt.le]
      _ = sunSqrtFive ζ ^ (p - 1) * sunSqrtFive ζ := by rw [pow_succ]
      _ = (legendreSym 5 p : L) * sunSqrtFive ζ := by rw [hs_pow]
  have h2p : (2 : L) ^ p = 2 := by
    have hm := congrArg (algebraMap (ZMod p) L) (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using hm
  have h2αp : (2 : L) * sunAlpha ζ ^ p = 1 + (legendreSym 5 p : L) * sunSqrtFive ζ := by
    calc
      (2 : L) * sunAlpha ζ ^ p = (2 : L) ^ p * sunAlpha ζ ^ p := by rw [h2p]
      _ = (2 * sunAlpha ζ) ^ p := by rw [← mul_pow]
      _ = (1 + sunSqrtFive ζ) ^ p := by rw [h2α]
      _ = 1 ^ p + sunSqrtFive ζ ^ p := add_pow_char (1 : L) (sunSqrtFive ζ) p
      _ = 1 + (legendreSym 5 p : L) * sunSqrtFive ζ := by rw [one_pow, hsp]
  set m := sunFibIndex p
  rcases legendreSym_five_cases hp5 with hleg | hleg
  · have hm2 : 2 * m = p - 1 := by
      have h := two_mul_sunFibIndex hp2 hp5; rw [hleg] at h; omega
    have hαp : sunAlpha ζ ^ p = sunAlpha ζ := by
      have h1 : (2 : L) * sunAlpha ζ ^ p = (2 : L) * sunAlpha ζ := by
        rw [h2αp, hleg, Int.cast_one, one_mul, h2α]
      exact mul_left_cancel₀ h2_ne h1
    have hα_2m : sunAlpha ζ ^ (2 * m) = 1 := by
      have h1 : sunAlpha ζ * sunAlpha ζ ^ (p - 1) = sunAlpha ζ * 1 := by
        calc
          sunAlpha ζ * sunAlpha ζ ^ (p - 1) = sunAlpha ζ ^ (p - 1 + 1) := by rw [pow_succ']
          _ = sunAlpha ζ ^ p := by rw [Nat.sub_add_cancel hp.one_lt.le]
          _ = sunAlpha ζ * 1 := by rw [hαp, mul_one]
      have hres := mul_left_cancel₀ hα_ne h1
      rwa [hm2]
    rw [← pow_mul, mul_comm, hα_2m, hleg, Int.cast_one]
  · have hm2 : 2 * m = p + 1 := by
      have h := two_mul_sunFibIndex hp2 hp5; rw [hleg] at h; omega
    have hαp : sunAlpha ζ ^ p = sunBeta ζ := by
      have h1 : (2 : L) * sunAlpha ζ ^ p = (2 : L) * sunBeta ζ := by
        rw [h2αp, hleg, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, h2β]
      exact mul_left_cancel₀ h2_ne h1
    have hα_2m : sunAlpha ζ ^ (2 * m) = -1 := by
      calc
        sunAlpha ζ ^ (2 * m) = sunAlpha ζ ^ (p + 1) := by rw [hm2]
        _ = sunAlpha ζ ^ p * sunAlpha ζ := by rw [pow_succ]
        _ = sunBeta ζ * sunAlpha ζ := by rw [hαp]
        _ = sunAlpha ζ * sunBeta ζ := by rw [mul_comm]
        _ = -1 := hmul
    rw [← pow_mul, mul_comm, hα_2m, hleg, Int.cast_neg, Int.cast_one]

private lemma sun_congr_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp4 : p % 4 = 1) {L : Type*} [Field L] [Algebra (ZMod p) L] [CharP L p] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 5) (h2_ne : (2 : L) ≠ 0) (h5_ne : (5 : L) ≠ 0) :
    (Nat.fib (sunFibIndex p) : ZMod p) = 0 := by
  obtain ⟨_, hmul, _, hs_ne, hα_ne, _, _, _, _⟩ := sun_zeta_relations hζ h5_ne
  set m := sunFibIndex p
  have hm_sq : (sunAlpha ζ ^ m) ^ 2 = (legendreSym 5 p : L) :=
    sunAlpha_pow_sunFibIndex_sq hp2 hp5 hζ h2_ne h5_ne
  have hαm_ne : sunAlpha ζ ^ m ≠ 0 := pow_ne_zero _ hα_ne
  have hαβm : sunAlpha ζ ^ m * sunBeta ζ ^ m = (-1 : L) ^ m := by rw [← mul_pow, hmul]
  have hnegm : (-1 : L) ^ m = (legendreSym 5 p : L) := by
    rcases legendreSym_five_cases hp5 with hleg | hleg
    · have hm_even : Even m := by
        have h := two_mul_sunFibIndex hp2 hp5; rw [hleg] at h; rw [Nat.even_iff]; omega
      rw [hm_even.neg_one_pow, hleg, Int.cast_one]
    · have hm_odd : Odd m := by
        have h := two_mul_sunFibIndex hp2 hp5; rw [hleg] at h; rw [Nat.odd_iff]; omega
      rw [hm_odd.neg_one_pow, hleg, Int.cast_neg, Int.cast_one]
  have hpow_eq : sunAlpha ζ ^ m = sunBeta ζ ^ m := by
    have hdiff : sunAlpha ζ ^ m * (sunAlpha ζ ^ m - sunBeta ζ ^ m) = 0 := by
      linear_combination hm_sq - hαβm - hnegm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hαm_ne)
  have hfibL : sunSqrtFive ζ * (Nat.fib m : L) = 0 := by
    rw [sun_binet hζ h5_ne, hpow_eq, sub_self]
  have hfibL0 : (Nat.fib m : L) = 0 := (mul_eq_zero.mp hfibL).resolve_left hs_ne
  exact (RingHom.injective (algebraMap (ZMod p) L))
    (by simpa only [map_natCast, map_zero] using hfibL0)

private lemma sun_zeta_key_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {L : Type*} [Field L] [CharP L p] {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (h5_ne : (5 : L) ≠ 0) :
    sunSqrtFive ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3) =
      -(sunAlpha ζ ^ ((p - 1) / 2)) * (ζ ^ (2 * p) - ζ ^ (3 * p)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, _, _, _, _, hs_zeta, _⟩ := sun_zeta_relations hζ h5_ne
  have hp12_odd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have hsubp : (ζ ^ 2 - ζ ^ 3) ^ p = ζ ^ (2 * p) - ζ ^ (3 * p) := by
    rw [sub_pow_char (ζ ^ 2) (ζ ^ 3), ← pow_mul, ← pow_mul]
  calc
    sunSqrtFive ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3)
      = (-sunAlpha ζ * (ζ ^ 2 - ζ ^ 3) ^ 2) ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3) := by rw [hs_zeta]
    _ = (-1 : L) ^ ((p - 1) / 2) * sunAlpha ζ ^ ((p - 1) / 2) *
          ((ζ ^ 2 - ζ ^ 3) ^ (2 * ((p - 1) / 2)) * (ζ ^ 2 - ζ ^ 3)) := by
        rw [mul_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring
    _ = -(sunAlpha ζ ^ ((p - 1) / 2)) * (ζ ^ 2 - ζ ^ 3) ^ p := by
        rw [hp12_odd.neg_one_pow, show 2 * ((p - 1) / 2) = p - 1 by omega,
          ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
        ring
    _ = -(sunAlpha ζ ^ ((p - 1) / 2)) * (ζ ^ (2 * p) - ζ ^ (3 * p)) := by rw [hsubp]

private lemma sunAlpha_pow_sunFibIndex_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp5 : p ≠ 5) (hp4 : p % 4 = 3) {L : Type*} [Field L] [CharP L p] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 5) (h5_ne : (5 : L) ≠ 0) :
    sunAlpha ζ ^ sunFibIndex p =
      (-1 : L) ^ ((p + 5) / 10) * (legendreSym 5 p : L) * sunSqrtFive ζ *
        (5 : L) ^ ((p - 3) / 4) := by
  have hp : p.Prime := Fact.out
  have hp5_mod : p % 5 ≠ 0 := by
    intro h0
    exact hp5 ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) |>.resolve_left (by decide)).symm
  obtain ⟨_, _, hsq, _, _, _, _, _, hzeta_alpha⟩ := sun_zeta_relations hζ h5_ne
  have hζ5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hζ23_ne : ζ ^ 2 - ζ ^ 3 ≠ 0 := sun_zeta_sub_ne_zero hζ
  have hkey := sun_zeta_key_mod_four_eq_three hp4 hζ h5_ne
  have hzpow : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 5) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 5]
    rw [pow_add, pow_mul, hζ5, one_pow, one_mul]
  have hs_half : sunSqrtFive ζ ^ ((p - 1) / 2) = sunSqrtFive ζ * (5 : L) ^ ((p - 3) / 4) := by
    have hexp : (p - 1) / 2 = 2 * ((p - 3) / 4) + 1 := by omega
    rw [hexp, pow_succ', pow_mul, hsq]
  set m := sunFibIndex p
  rcases (by omega : p % 5 = 1 ∨ p % 5 = 4 ∨ p % 5 = 2 ∨ p % 5 = 3) with
      hp5_1 | hp5_4 | hp5_2 | hp5_3
  · have hleg : legendreSym 5 p = 1 := (legendreSym_five_eq_one_iff p).mpr (Or.inl hp5_1)
    have hm_val : m = (p - 1) / 2 := sunFibIndex_eq_sub_one_div_two hp.one_lt.le hleg
    have h10_odd : Odd ((p + 5) / 10) := Nat.odd_iff.mpr (by omega)
    rw [hzpow (2 * p), hzpow (3 * p), show (2 * p) % 5 = 2 by omega,
      show (3 * p) % 5 = 3 by omega] at hkey
    have hcancel : sunSqrtFive ζ ^ ((p - 1) / 2) = -(sunAlpha ζ ^ ((p - 1) / 2)) :=
      mul_right_cancel₀ hζ23_ne (by linear_combination hkey)
    have hα_eq : sunAlpha ζ ^ m = -(sunSqrtFive ζ ^ ((p - 1) / 2)) := by
      rw [hm_val]; exact neg_eq_iff_eq_neg.mp hcancel.symm
    rw [hα_eq, hs_half, h10_odd.neg_one_pow, hleg, Int.cast_one]; ring
  · have hleg : legendreSym 5 p = 1 := (legendreSym_five_eq_one_iff p).mpr (Or.inr hp5_4)
    have hm_val : m = (p - 1) / 2 := sunFibIndex_eq_sub_one_div_two hp.one_lt.le hleg
    have h10_even : Even ((p + 5) / 10) := Nat.even_iff.mpr (by omega)
    rw [hzpow (2 * p), hzpow (3 * p), show (2 * p) % 5 = 3 by omega,
      show (3 * p) % 5 = 2 by omega] at hkey
    have hkey' : sunSqrtFive ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3) =
        sunAlpha ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3) := by linear_combination hkey
    have hα_eq : sunAlpha ζ ^ m = sunSqrtFive ζ ^ ((p - 1) / 2) := by
      rw [hm_val]; exact (mul_right_cancel₀ hζ23_ne hkey').symm
    rw [hα_eq, hs_half, h10_even.neg_one_pow, hleg, Int.cast_one]; ring
  · have hleg : legendreSym 5 p = -1 := (legendreSym_five_eq_neg_one_iff p).mpr (Or.inl hp5_2)
    have hm_val : m = (p - 1) / 2 + 1 := by
      dsimp only [m]; rw [sunFibIndex_eq_add_one_div_two hleg]; omega
    have h10_odd : Odd ((p + 5) / 10) := Nat.odd_iff.mpr (by omega)
    rw [hzpow (2 * p), hzpow (3 * p), show (2 * p) % 5 = 4 by omega,
      show (3 * p) % 5 = 1 by omega] at hkey
    have hkey' : sunSqrtFive ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3) =
        sunAlpha ζ ^ ((p - 1) / 2 + 1) * (ζ ^ 2 - ζ ^ 3) := by
      calc
        sunSqrtFive ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3)
          = -(sunAlpha ζ ^ ((p - 1) / 2)) * (ζ ^ 4 - ζ ^ 1) := hkey
        _ = sunAlpha ζ ^ ((p - 1) / 2) * (ζ - ζ ^ 4) := by ring
        _ = sunAlpha ζ ^ ((p - 1) / 2) * ((ζ ^ 2 - ζ ^ 3) * sunAlpha ζ) := by rw [hzeta_alpha]
        _ = sunAlpha ζ ^ ((p - 1) / 2 + 1) * (ζ ^ 2 - ζ ^ 3) := by rw [pow_succ]; ring
    have hα_eq : sunAlpha ζ ^ m = sunSqrtFive ζ ^ ((p - 1) / 2) := by
      rw [hm_val]; exact (mul_right_cancel₀ hζ23_ne hkey').symm
    rw [hα_eq, hs_half, h10_odd.neg_one_pow, hleg, Int.cast_neg, Int.cast_one]; ring
  · have hleg : legendreSym 5 p = -1 := (legendreSym_five_eq_neg_one_iff p).mpr (Or.inr hp5_3)
    have hm_val : m = (p - 1) / 2 + 1 := by
      dsimp only [m]; rw [sunFibIndex_eq_add_one_div_two hleg]; omega
    have h10_even : Even ((p + 5) / 10) := Nat.even_iff.mpr (by omega)
    rw [hzpow (2 * p), hzpow (3 * p), show (2 * p) % 5 = 1 by omega,
      show (3 * p) % 5 = 4 by omega] at hkey
    have hkey' : sunSqrtFive ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3) =
        -(sunAlpha ζ ^ ((p - 1) / 2 + 1)) * (ζ ^ 2 - ζ ^ 3) := by
      calc
        sunSqrtFive ζ ^ ((p - 1) / 2) * (ζ ^ 2 - ζ ^ 3)
          = -(sunAlpha ζ ^ ((p - 1) / 2)) * (ζ ^ 1 - ζ ^ 4) := hkey
        _ = -(sunAlpha ζ ^ ((p - 1) / 2)) * (ζ - ζ ^ 4) := by ring
        _ = -(sunAlpha ζ ^ ((p - 1) / 2)) * ((ζ ^ 2 - ζ ^ 3) * sunAlpha ζ) := by rw [hzeta_alpha]
        _ = -(sunAlpha ζ ^ ((p - 1) / 2 + 1)) * (ζ ^ 2 - ζ ^ 3) := by rw [pow_succ]; ring
    have hcancel : sunSqrtFive ζ ^ ((p - 1) / 2) = -(sunAlpha ζ ^ ((p - 1) / 2 + 1)) :=
      mul_right_cancel₀ hζ23_ne hkey'
    have hα_eq : sunAlpha ζ ^ m = -(sunSqrtFive ζ ^ ((p - 1) / 2)) := by
      rw [hm_val]; exact neg_eq_iff_eq_neg.mp hcancel.symm
    rw [hα_eq, hs_half, h10_even.neg_one_pow, hleg, Int.cast_neg, Int.cast_one]; ring

private lemma sun_congr_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp4 : p % 4 = 3) {L : Type*} [Field L] [Algebra (ZMod p) L] [CharP L p] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 5) (h2_ne : (2 : L) ≠ 0) (h5_ne : (5 : L) ≠ 0) :
    (Nat.fib (sunFibIndex p) : ZMod p) =
      2 * (-1 : ZMod p) ^ ((p + 5) / 10) * (legendreSym 5 p : ZMod p) *
        (5 : ZMod p) ^ ((p - 3) / 4) := by
  obtain ⟨_, hmul, _, hs_ne, hα_ne, _, _, _, _⟩ := sun_zeta_relations hζ h5_ne
  set m := sunFibIndex p
  have hm_sq : (sunAlpha ζ ^ m) ^ 2 = (legendreSym 5 p : L) :=
    sunAlpha_pow_sunFibIndex_sq hp2 hp5 hζ h2_ne h5_ne
  have hαm_ne : sunAlpha ζ ^ m ≠ 0 := pow_ne_zero _ hα_ne
  have hαβm : sunAlpha ζ ^ m * sunBeta ζ ^ m = (-1 : L) ^ m := by rw [← mul_pow, hmul]
  have hnegm : (-1 : L) ^ m = -(legendreSym 5 p : L) := by
    rcases legendreSym_five_cases hp5 with hleg | hleg
    · have hm_odd : Odd m := by
        have h := two_mul_sunFibIndex hp2 hp5; rw [hleg] at h; rw [Nat.odd_iff]; omega
      rw [hm_odd.neg_one_pow, hleg, Int.cast_one]
    · have hm_even : Even m := by
        have h := two_mul_sunFibIndex hp2 hp5; rw [hleg] at h; rw [Nat.even_iff]; omega
      rw [hm_even.neg_one_pow, hleg, Int.cast_neg, Int.cast_one, neg_neg]
  have hpow_eq : sunBeta ζ ^ m = -(sunAlpha ζ ^ m) := by
    have hsum : sunAlpha ζ ^ m * (sunAlpha ζ ^ m + sunBeta ζ ^ m) = 0 := by
      linear_combination hm_sq + hαβm + hnegm
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hsum).resolve_left hαm_ne)
  have hfib_s : sunSqrtFive ζ * (Nat.fib m : L) = 2 * sunAlpha ζ ^ m := by
    rw [sun_binet hζ h5_ne, hpow_eq, sub_neg_eq_add, ← two_mul]
  have hα_val := sunAlpha_pow_sunFibIndex_mod_four_eq_three hp5 hp4 hζ h5_ne
  have hfibL : (Nat.fib m : L) =
      2 * (-1 : L) ^ ((p + 5) / 10) * (legendreSym 5 p : L) * (5 : L) ^ ((p - 3) / 4) := by
    apply mul_left_cancel₀ hs_ne
    rw [hfib_s, hα_val]
    ring
  apply RingHom.injective (algebraMap (ZMod p) L)
  simpa only [map_natCast, map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast]
    using hfibL

private lemma sun_congr_splitting {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (p % 4 = 1 → (Nat.fib (sunFibIndex p) : ZMod p) = 0) ∧
    (p % 4 = 3 → (Nat.fib (sunFibIndex p) : ZMod p) =
      2 * (-1 : ZMod p) ^ ((p + 5) / 10) * (legendreSym 5 p : ZMod p) *
        (5 : ZMod p) ^ ((p - 3) / 4)) := by
  have hp : p.Prime := Fact.out
  let L := (Polynomial.cyclotomic 5 (ZMod p)).SplittingField
  have h5_ne : (5 : L) ≠ 0 := by
    intro h0
    have hd : p ∣ 5 := (CharP.cast_eq_zero_iff L p 5).mp (by simpa using h0)
    exact hp5 ((Nat.dvd_prime Nat.prime_five).mp hd |>.resolve_left hp.ne_one)
  have h2_ne : (2 : L) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hNe5 : NeZero (5 : L) := ⟨h5_ne⟩
  have hsplits : (Polynomial.cyclotomic 5 L).Splits := by
    rw [← Polynomial.map_cyclotomic 5 (algebraMap (ZMod p) L)]
    exact Polynomial.SplittingField.splits _
  have hdeg : (Polynomial.cyclotomic 5 L).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    norm_num
  obtain ⟨ζ, hζ_eval⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits hdeg
  have hζ : IsPrimitiveRoot ζ 5 :=
    (@Polynomial.isRoot_cyclotomic_iff L _ 5 _ hNe5 ζ).mp hζ_eval
  exact ⟨fun hp4 ↦ sun_congr_mod_four_eq_one hp2 hp5 hp4 hζ h2_ne h5_ne,
    fun hp4 ↦ sun_congr_mod_four_eq_three hp2 hp5 hp4 hζ h2_ne h5_ne⟩

/-! ### 3. Sun–Sun congruence and mod-`20` specialization -/

/-- Sun–Sun Fibonacci congruence for primes `p ∉ {2, 5}` with `p ≡ 1 (mod 4)`:
`(Nat.fib (sunFibIndex p) : ZMod p) = 0`. -/
theorem fib_sunFibIndex_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp4 : p % 4 = 1) :
    (Nat.fib (sunFibIndex p) : ZMod p) = 0 :=
  (sun_congr_splitting hp2 hp5).1 hp4

/-- Sun–Sun Fibonacci congruence for primes `p ∉ {2, 5}` with `p ≡ 3 (mod 4)`:
`(Nat.fib (sunFibIndex p) : ZMod p) = 2 * (-1)^((p + 5)/10) * (p | 5) * 5^((p - 3)/4)`. -/
theorem fib_sunFibIndex_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp4 : p % 4 = 3) :
    (Nat.fib (sunFibIndex p) : ZMod p) =
      2 * (-1 : ZMod p) ^ ((p + 5) / 10) * (legendreSym 5 p : ZMod p) *
        (5 : ZMod p) ^ ((p - 3) / 4) :=
  (sun_congr_splitting hp2 hp5).2 hp4

/-- Combined Sun–Sun Fibonacci congruence in `ZMod p` for every prime `p ∉ {2, 5}`. -/
theorem fib_sunFibIndex_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (Nat.fib (sunFibIndex p) : ZMod p) =
      if p % 4 = 1 then 0
      else 2 * (-1 : ZMod p) ^ ((p + 5) / 10) * (legendreSym 5 p : ZMod p) *
        (5 : ZMod p) ^ ((p - 3) / 4) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  split_ifs with hp4
  · exact fib_sunFibIndex_mod_four_eq_one hp2 hp5 hp4
  · have hp4_3 : p % 4 = 3 := by omega
    exact fib_sunFibIndex_mod_four_eq_three hp2 hp5 hp4_3

/-- For any prime `p` with `p ≡ 13` or `17 (mod 20)`, `p ∣ Nat.fib ((p + 1) / 2)`. -/
theorem dvd_fib_add_one_div_two_of_mod_twenty {p : ℕ} [Fact p.Prime]
    (hp20 : p % 20 = 13 ∨ p % 20 = 17) :
    p ∣ Nat.fib ((p + 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hleg : legendreSym 5 p = -1 := legendreSym_five_of_mod_twenty hp20
  have hidx : sunFibIndex p = (p + 1) / 2 := sunFibIndex_eq_add_one_div_two hleg
  have hz : (Nat.fib ((p + 1) / 2) : ZMod p) = 0 := by
    rw [← hidx]
    exact fib_sunFibIndex_mod_four_eq_one hp2 hp5 hp4
  exact (ZMod.natCast_eq_zero_iff (Nat.fib ((p + 1) / 2)) p).mp hz

end Papers.arxiv_1510_00318
