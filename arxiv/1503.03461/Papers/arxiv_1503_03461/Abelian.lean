module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Louzari, "Skew polynomial rings
   over idempotent reflexive and abelian rings", arXiv:1503.03461v3,
   https://arxiv.org/abs/1503.03461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_03461.Defs

/-!
# Abelian Property for Skew Polynomial and Skew Power Series Rings

Formalization of the main transfer results in Section 3 (*Abelian property*, lines 163–298) of
M. Louzari, *Skew polynomial rings over idempotent reflexive and abelian rings*,
`arXiv:1503.03461v3` (2017).

Given an associative unital ring `R` and a ring endomorphism `σ : R →+* R`:

1. **Idempotent constant-term absorption (`lemma_3_2`)**:
   when `R` is abelian (`Ring.IsIdempotentCentral R`) and `σ(R f) ⊆ R f` for every idempotent
   `f ∈ Id(R)`, any idempotent `e` in `SkewPoly σ` (`R[x; σ]`) or
   `UnivariateSkewPowerSeries σ` (`R⟦x; σ⟧`) satisfies `C (e.coeff 0) * e = e` and
   `e * C (e.coeff 0) = C (e.coeff 0)`.
2. **Invariance of idempotents under `(C_σ)` (`lemma_3_3`)**:
   if `R` satisfies condition `(C_σ)` (`IsConditionC σ`), then `σ f = f` for every idempotent
   `f ∈ Id(R)`.
3. **Abelian transfer under `(C_σ)` (`proposition_3_4`)**:
   if `R` satisfies condition `(C_σ)`, then `R` is abelian if and only if `R[x; σ]` is abelian if
   and only if `R⟦x; σ⟧` is abelian.
4. **Corollaries (`corollary_3_7`, `corollary_3_8`, `corollary_3_9`)**:
   * **Corollary 3.7**: if `R` is `σ`-compatible (`IsSigmaCompatible σ`), then `R` is abelian iff
     `R[x; σ]` is abelian iff `R⟦x; σ⟧` is abelian.
   * **Corollary 3.8** (Kanwar–Leroy–Matczuk, Corollary 6): for any ring `R`, `R` is abelian iff
     `Polynomial R` is abelian iff `PowerSeries R` is abelian.
   * **Corollary 3.9** (Agayev–Harmanci–Halicioglu, Theorem 2.21): if `R` is `σ`-abelian
     (`IsSigmaAbelian σ`), then `R[x; σ]` and `R⟦x; σ⟧` are abelian.
5. **Trivial-idempotent rings (`remark_3_10`,
   `isIdempotentCentral_skewPoly_of_idempotent_eq_zero_or_one`)**:
   for any ring `R` and any endomorphism `σ : R →+* R`, if `Id(R) ⊆ {0, 1}`, then
   `Id(R[x; σ]) ⊆ {0, 1}` and hence `R[x; σ]` is abelian.

## Main declarations

* `skewPoly_C_coeff_zero_mul_idempotent`, `skewPoly_idempotent_mul_C_coeff_zero`,
  `skewPowerSeries_C_coeff_zero_mul_idempotent`, `skewPowerSeries_idempotent_mul_C_coeff_zero`,
  `lemma_3_2` (Lemma 3.2).
* `lemma_3_3` (Lemma 3.3).
* `skewPoly_idempotent_eq_C_of_isConditionC`, `skewPowerSeries_idempotent_eq_C_of_isConditionC`,
  `isIdempotentCentral_iff_skewPoly_of_isConditionC`,
  `isIdempotentCentral_iff_skewPowerSeries_of_isConditionC`, `proposition_3_4` (Proposition 3.4).
* `corollary_3_7` (Corollary 3.7), `corollary_3_8` (Corollary 3.8), `corollary_3_9`
  (Corollary 3.9).
* `remark_3_10`, `isIdempotentCentral_skewPoly_of_idempotent_eq_zero_or_one` (Remark 3.10).

## Source correspondence

* `main.tex` (`arXiv:1503.03461v3`), Section 3:
  * Lemma 3.2 (lines 187–198): `skewPoly_C_coeff_zero_mul_idempotent`,
    `skewPoly_idempotent_mul_C_coeff_zero`, `skewPowerSeries_C_coeff_zero_mul_idempotent`,
    `skewPowerSeries_idempotent_mul_C_coeff_zero`, `lemma_3_2`.
  * Lemma 3.3 (lines 200–204): `lemma_3_3`.
  * Proposition 3.4 (lines 206–210):
    `skewPoly_idempotent_eq_C_of_isConditionC`, `skewPowerSeries_idempotent_eq_C_of_isConditionC`,
    `isIdempotentCentral_iff_skewPoly_of_isConditionC`,
    `isIdempotentCentral_iff_skewPowerSeries_of_isConditionC`, `proposition_3_4`.
  * Corollary 3.7 (lines 270–274): `corollary_3_7`.
  * Corollary 3.8 (lines 276–281): `corollary_3_8`.
  * Corollary 3.9 (lines 283–287): `corollary_3_9`.
  * Remark 3.10 (lines 289–290): `remark_3_10`,
    `isIdempotentCentral_skewPoly_of_idempotent_eq_zero_or_one`.
-/

public section

namespace Papers.arxiv_1503_03461

/-! ### 1. Sequence-Level Helpers for Lemma 3.2 -/

section SequenceHelpers

variable {R : Type*} [Ring R]

private theorem isIdempotentElem_iterate (σ : R →+* R) {e : R} (he : IsIdempotentElem e) :
    ∀ n : ℕ, IsIdempotentElem ((σ^[n]) e)
  | 0 => he
  | k + 1 => by
    rw [Function.iterate_succ_apply', IsIdempotentElem, ← map_mul,
      (isIdempotentElem_iterate σ he k).eq]

private theorem iterate_map_mul (σ : R →+* R) (n : ℕ) (a b : R) :
    (σ^[n]) (a * b) = (σ^[n]) a * (σ^[n]) b := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_mul]

private theorem iterate_map_zero {F : Type*} [FunLike F R R] [RingHomClass F R R]
    (f : F) (n : ℕ) : (f^[n]) (0 : R) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem isIdempotentElem_zero_of_twisted_sq (σ : R →+* R) (c : ℕ → R)
    (hc : ∀ n : ℕ, (∑ ij ∈ Finset.antidiagonal n, c ij.1 * (σ^[ij.1]) (c ij.2)) = c n) :
    IsIdempotentElem (c 0) := by
  have h0 := hc 0
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ c i * (σ^[i]) (c j)) 0] at h0
  simpa only [IsIdempotentElem, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    Function.iterate_zero, id_eq] using h0

private theorem coeff_zero_mul_eq_self_of_twisted_sq [Ring.IsIdempotentCentral R] (σ : R →+* R)
    (c : ℕ → R)
    (hc : ∀ n : ℕ, (∑ ij ∈ Finset.antidiagonal n, c ij.1 * (σ^[ij.1]) (c ij.2)) = c n)
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R))
    (n : ℕ) : c 0 * c n = c n := by
  have hc0 : IsIdempotentElem (c 0) := isIdempotentElem_zero_of_twisted_sq σ c hc
  have hcent : ∀ x : R, c 0 * x = x * c 0 := fun x ↦
    (Ring.IsIdempotentCentral.commute_of_isIdempotentElem hc0 x).eq
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {w : R | c 0 * w = w}
    (mul_zero (c 0))
    (fun hw₁ hw₂ ↦ by
      change c 0 * (_ + _) = _ + _
      rw [mul_add, hw₁, hw₂])
    (fun hw ↦ by
      change c 0 * -_ = -_
      rw [mul_neg, hw])
    (fun {a w} hw ↦ by
      change c 0 * (a * w) = a * w
      rw [← mul_assoc, hcent a, mul_assoc, hw])
    (fun {w b} hw ↦ by
      change c 0 * (w * b) = w * b
      rw [← mul_assoc, hw])
  have hle : TwoSidedIdeal.span ({c 0} : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff] at hw
      subst hw
      dsimp only [I]
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      exact hc0.eq
  have hmem := hle (mem_twoSidedIdeal_span_zero_of_twisted_sq σ c hc (hσ (c 0) hc0) n)
  dsimp only [I] at hmem
  rw [TwoSidedIdeal.mem_mk'] at hmem
  exact hmem

private theorem mul_iterate_coeff_zero_eq_zero_of_twisted_sq [Ring.IsIdempotentCentral R]
    (σ : R →+* R) (c : ℕ → R)
    (hc : ∀ n : ℕ, (∑ ij ∈ Finset.antidiagonal n, c ij.1 * (σ^[ij.1]) (c ij.2)) = c n)
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R)) :
    ∀ m : ℕ, c (m + 1) * (σ^[m + 1]) (c 0) = 0 := by
  have hc0 : IsIdempotentElem (c 0) := isIdempotentElem_zero_of_twisted_sq σ c hc
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hsum : (∑ k ∈ Finset.range m, c (k + 1) * (σ^[k + 1]) (c (m - k))) +
        c (m + 1) * (σ^[m + 1]) (c 0) = 0 := by
      have h1 := hc (m + 1)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ c i * (σ^[i]) (c j)) (m + 1),
        Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero,
        Function.iterate_zero, id_eq,
        coeff_zero_mul_eq_self_of_twisted_sq σ c hc hσ (m + 1)] at h1
      have hcongr : ∑ k ∈ Finset.range m, c (k + 1) * (σ^[k + 1]) (c (m + 1 - (k + 1))) =
          ∑ k ∈ Finset.range m, c (k + 1) * (σ^[k + 1]) (c (m - k)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hsub : m + 1 - (k + 1) = m - k := by omega
          rw [hsub]
      rw [hcongr, add_right_comm] at h1
      exact add_right_cancel (h1.trans (zero_add (c (m + 1))).symm)
    have hmul := congrArg (· * (σ^[m + 1]) (c 0)) hsum
    rw [add_mul, zero_mul, Finset.sum_mul] at hmul
    have hzero_sum : ∑ k ∈ Finset.range m,
        (c (k + 1) * (σ^[k + 1]) (c (m - k))) * (σ^[m + 1]) (c 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hiter : (σ^[m + 1]) (c 0) = (σ^[k + 1]) ((σ^[m - k]) (c 0)) := by
        have hsplit : m + 1 = (k + 1) + (m - k) := by omega
        rw [hsplit, Function.iterate_add_apply]
      have hm_sub : m - k = (m - k - 1) + 1 := by omega
      rw [hiter, mul_assoc, ← iterate_map_mul, hm_sub, ih (m - k - 1) (by omega),
        iterate_map_zero, mul_zero]
    rw [hzero_sum, zero_add, mul_assoc,
      (isIdempotentElem_iterate σ hc0 (m + 1)).eq] at hmul
    exact hmul

end SequenceHelpers

/-! ### 2. Lemma 3.2, Lemma 3.3, and Proposition 3.4 -/

section MainResults

variable {R : Type*} [Ring R]

/-- **Lemma 3.2** (`arXiv:1503.03461v3`, lines 187–198), first identity for skew
polynomials: if `R` is abelian and `σ(R f) ⊆ R f` for all `f ∈ Id(R)`, then `C e₀ * e = e` for
every idempotent `e ∈ Id(R[x; σ])`. -/
theorem skewPoly_C_coeff_zero_mul_idempotent [Ring.IsIdempotentCentral R] {σ : R →+* R}
    (hσ : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R))
    {e : SkewPoly σ} (he : IsIdempotentElem e) :
    TauCeti.OreExtension.C (e.coeff 0) * e = e := by
  have hc : ∀ n : ℕ,
      (∑ ij ∈ Finset.antidiagonal n, e.coeff ij.1 * (σ^[ij.1]) (e.coeff ij.2)) = e.coeff n := by
    intro n
    have hn := congrArg (fun p ↦ p.coeff n) he.eq
    rw [TauCeti.OreExtension.coeff_mul_zero_derivation] at hn
    exact hn
  ext n
  rw [TauCeti.OreExtension.coeff_mul_zero_derivation,
    Finset.sum_eq_single (0, n)
      (fun ij hij hne ↦ by
        have hij0 : ij.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by
          have := Finset.mem_antidiagonal.mp hij; omega))
        rw [TauCeti.OreExtension.coeff_C, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij0 h)),
          zero_mul])
      (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add n)))),
    TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    Function.iterate_zero, id_eq]
  exact coeff_zero_mul_eq_self_of_twisted_sq σ e.coeff hc hσ n

/-- **Lemma 3.2** (`arXiv:1503.03461v3`, lines 187–198), second identity for skew
polynomials: if `R` is abelian and `σ(R f) ⊆ R f` for all `f ∈ Id(R)`, then `e * C e₀ = C e₀` for
every idempotent `e ∈ Id(R[x; σ])`. -/
theorem skewPoly_idempotent_mul_C_coeff_zero [Ring.IsIdempotentCentral R] {σ : R →+* R}
    (hσ : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R))
    {e : SkewPoly σ} (he : IsIdempotentElem e) :
    e * TauCeti.OreExtension.C (e.coeff 0) = TauCeti.OreExtension.C (e.coeff 0) := by
  have hc : ∀ n : ℕ,
      (∑ ij ∈ Finset.antidiagonal n, e.coeff ij.1 * (σ^[ij.1]) (e.coeff ij.2)) = e.coeff n := by
    intro n
    have hn := congrArg (fun p ↦ p.coeff n) he.eq
    rw [TauCeti.OreExtension.coeff_mul_zero_derivation] at hn
    exact hn
  ext n
  rw [TauCeti.OreExtension.coeff_mul_zero_derivation,
    Finset.sum_eq_single (n, 0)
      (fun ij hij hne ↦ by
        have hij2 : ij.2 ≠ 0 := fun h2 ↦ hne (Prod.ext (by
          have := Finset.mem_antidiagonal.mp hij; omega) h2)
        rw [TauCeti.OreExtension.coeff_C, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij2 h)),
          iterate_map_zero, mul_zero])
      (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero n)))),
    TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    TauCeti.OreExtension.coeff_C]
  cases n with
  | zero =>
    rw [Function.iterate_zero, id_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    exact (isIdempotentElem_zero_of_twisted_sq σ e.coeff hc).eq
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero m h))]
    exact mul_iterate_coeff_zero_eq_zero_of_twisted_sq σ e.coeff hc hσ m

/-- **Lemma 3.2** (`arXiv:1503.03461v3`, lines 187–198), first identity for skew
power series: if `R` is abelian and `σ(R f) ⊆ R f` for all `f ∈ Id(R)`, then `C e₀ * e = e` for
every idempotent `e ∈ Id(R⟦x; σ⟧)`. -/
theorem skewPowerSeries_C_coeff_zero_mul_idempotent [Ring.IsIdempotentCentral R] {σ : R →+* R}
    (hσ : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R))
    {e : UnivariateSkewPowerSeries σ} (he : IsIdempotentElem e) :
    UnivariateSkewPowerSeries.C (e.coeff 0) * e = e := by
  have hc : ∀ n : ℕ,
      (∑ ij ∈ Finset.antidiagonal n, e.coeff ij.1 * (σ^[ij.1]) (e.coeff ij.2)) = e.coeff n := by
    intro n
    have hn := congrArg (fun p ↦ p.coeff n) he.eq
    rw [UnivariateSkewPowerSeries.coeff_mul] at hn
    exact hn
  ext n
  rw [UnivariateSkewPowerSeries.coeff_C_mul]
  exact coeff_zero_mul_eq_self_of_twisted_sq σ e.coeff hc hσ n

/-- **Lemma 3.2** (`arXiv:1503.03461v3`, lines 187–198), second identity for skew
power series: if `R` is abelian and `σ(R f) ⊆ R f` for all `f ∈ Id(R)`, then `e * C e₀ = C e₀`
for every idempotent `e ∈ Id(R⟦x; σ⟧)`. -/
theorem skewPowerSeries_idempotent_mul_C_coeff_zero [Ring.IsIdempotentCentral R] {σ : R →+* R}
    (hσ : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R))
    {e : UnivariateSkewPowerSeries σ} (he : IsIdempotentElem e) :
    e * UnivariateSkewPowerSeries.C (e.coeff 0) = UnivariateSkewPowerSeries.C (e.coeff 0) := by
  have hc : ∀ n : ℕ,
      (∑ ij ∈ Finset.antidiagonal n, e.coeff ij.1 * (σ^[ij.1]) (e.coeff ij.2)) = e.coeff n := by
    intro n
    have hn := congrArg (fun p ↦ p.coeff n) he.eq
    rw [UnivariateSkewPowerSeries.coeff_mul] at hn
    exact hn
  ext n
  rw [UnivariateSkewPowerSeries.coeff_mul_C, UnivariateSkewPowerSeries.coeff_C]
  cases n with
  | zero =>
    rw [Function.iterate_zero, id_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    exact (isIdempotentElem_zero_of_twisted_sq σ e.coeff hc).eq
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero m h))]
    exact mul_iterate_coeff_zero_eq_zero_of_twisted_sq σ e.coeff hc hσ m

/-- **Lemma 3.2** (`arXiv:1503.03461v3`, lines 187–198): if `R` is abelian and
`σ(R f) ⊆ R f` for every `f ∈ Id(R)`, then every idempotent `e` in `R[x; σ]` or `R⟦x; σ⟧`
satisfies `C e₀ * e = e` and `e * C e₀ = C e₀`. -/
theorem lemma_3_2 [Ring.IsIdempotentCentral R] {σ : R →+* R}
    (hσ : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R)) :
    (∀ e : SkewPoly σ, IsIdempotentElem e →
      TauCeti.OreExtension.C (e.coeff 0) * e = e ∧
        e * TauCeti.OreExtension.C (e.coeff 0) = TauCeti.OreExtension.C (e.coeff 0)) ∧
    (∀ e : UnivariateSkewPowerSeries σ, IsIdempotentElem e →
      UnivariateSkewPowerSeries.C (e.coeff 0) * e = e ∧
        e * UnivariateSkewPowerSeries.C (e.coeff 0) = UnivariateSkewPowerSeries.C (e.coeff 0)) :=
  ⟨fun _ he ↦ ⟨skewPoly_C_coeff_zero_mul_idempotent hσ he,
      skewPoly_idempotent_mul_C_coeff_zero hσ he⟩,
   fun _ he ↦ ⟨skewPowerSeries_C_coeff_zero_mul_idempotent hσ he,
      skewPowerSeries_idempotent_mul_C_coeff_zero hσ he⟩⟩

/-- **Lemma 3.3** (`arXiv:1503.03461v3`, lines 200–204): if `R` satisfies
condition `(C_σ)`, then `σ e = e` for every idempotent `e ∈ Id(R)`. -/
theorem lemma_3_3 {σ : R →+* R} (hσ : IsConditionC σ) {e : R} (he : IsIdempotentElem e) :
    σ e = e :=
  hσ.map_idempotent he

/-- In the proof of Proposition 3.4 (`arXiv:1503.03461v3`, lines 209–210), if `R` is abelian and
satisfies `(C_σ)`, then every idempotent `e ∈ Id(R[x; σ])` has constant coefficients `e = C e₀`. -/
theorem skewPoly_idempotent_eq_C_of_isConditionC [Ring.IsIdempotentCentral R] {σ : R →+* R}
    (hσ : IsConditionC σ) {e : SkewPoly σ} (he : IsIdempotentElem e) :
    e = TauCeti.OreExtension.C (e.coeff 0) := by
  have hspan : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R) :=
    fun _ hf ↦ hσ.image_span_singleton_subset hf
  have h1 := skewPoly_C_coeff_zero_mul_idempotent hspan he
  have h2 := skewPoly_idempotent_mul_C_coeff_zero hspan he
  have he0 : IsIdempotentElem (e.coeff 0) := by
    have h0 := congrArg (fun p ↦ p.coeff 0) he.eq
    rw [PaperLib.OreExtension.coeff_mul_zero_derivation_zero] at h0
    exact h0
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [TauCeti.OreExtension.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero m h))]
    have hleft : e.coeff 0 * e.coeff (m + 1) = e.coeff (m + 1) := by
      have hm := congrArg (fun p ↦ p.coeff (m + 1)) h1
      rw [TauCeti.OreExtension.coeff_mul_zero_derivation,
        Finset.sum_eq_single (0, m + 1)
          (fun ij hij hne ↦ by
            have hij0 : ij.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by
              have := Finset.mem_antidiagonal.mp hij; omega))
            rw [TauCeti.OreExtension.coeff_C,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hij0 h)), zero_mul])
          (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add (m + 1))))),
        TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        Function.iterate_zero, id_eq] at hm
      exact hm
    have hright : e.coeff (m + 1) * (σ^[m + 1]) (e.coeff 0) = 0 := by
      have hm := congrArg (fun p ↦ p.coeff (m + 1)) h2
      rw [TauCeti.OreExtension.coeff_mul_zero_derivation,
        Finset.sum_eq_single (m + 1, 0)
          (fun ij hij hne ↦ by
            have hij2 : ij.2 ≠ 0 := fun h2 ↦ hne (Prod.ext (by
              have := Finset.mem_antidiagonal.mp hij; omega) h2)
            rw [TauCeti.OreExtension.coeff_C,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hij2 h)), iterate_map_zero, mul_zero])
          (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero (m + 1))))),
        TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        TauCeti.OreExtension.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero m h))] at hm
      exact hm
    have hzero : e.coeff (m + 1) * e.coeff 0 = 0 :=
      hσ.mul_eq_zero_of_mul_iterate_eq_zero (m + 1) hright
    rw [← hleft, (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he0 (e.coeff (m + 1))).eq,
      hzero]

/-- In the proof of Proposition 3.4 (`arXiv:1503.03461v3`, lines 209–210), if `R` is abelian and
satisfies `(C_σ)`, then every idempotent `e ∈ Id(R⟦x; σ⟧)` has constant coefficients `e = C e₀`. -/
theorem skewPowerSeries_idempotent_eq_C_of_isConditionC [Ring.IsIdempotentCentral R] {σ : R →+* R}
    (hσ : IsConditionC σ) {e : UnivariateSkewPowerSeries σ} (he : IsIdempotentElem e) :
    e = UnivariateSkewPowerSeries.C (e.coeff 0) := by
  have hspan : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R) :=
    fun _ hf ↦ hσ.image_span_singleton_subset hf
  have h1 := skewPowerSeries_C_coeff_zero_mul_idempotent hspan he
  have h2 := skewPowerSeries_idempotent_mul_C_coeff_zero hspan he
  have he0 : IsIdempotentElem (e.coeff 0) :=
    UnivariateSkewPowerSeries.isIdempotentElem_coeff_zero he
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [UnivariateSkewPowerSeries.coeff_C_succ]
    have hleft : e.coeff 0 * e.coeff (m + 1) = e.coeff (m + 1) := by
      simpa only [UnivariateSkewPowerSeries.coeff_C_mul] using
        congrArg (fun p ↦ p.coeff (m + 1)) h1
    have hright : e.coeff (m + 1) * (σ^[m + 1]) (e.coeff 0) = 0 := by
      simpa only [UnivariateSkewPowerSeries.coeff_mul_C, UnivariateSkewPowerSeries.coeff_C_succ]
        using
        congrArg (fun p ↦ p.coeff (m + 1)) h2
    have hzero : e.coeff (m + 1) * e.coeff 0 = 0 :=
      hσ.mul_eq_zero_of_mul_iterate_eq_zero (m + 1) hright
    rw [← hleft, (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he0 (e.coeff (m + 1))).eq,
      hzero]

/-- **Proposition 3.4** (`arXiv:1503.03461v3`, lines 206–210), skew polynomial
equivalence: under condition `(C_σ)`, `R` is abelian if and only if `R[x; σ]` is abelian. -/
theorem isIdempotentCentral_iff_skewPoly_of_isConditionC {σ : R →+* R} (hσ : IsConditionC σ) :
    Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (SkewPoly σ) := by
  refine ⟨fun hR ↦ ⟨fun {e} he ↦ ?_⟩, fun hP ↦ ⟨fun {a} ha ↦ ?_⟩⟩
  · have he0 : IsIdempotentElem (e.coeff 0) := by
      have h0 := congrArg (fun p ↦ p.coeff 0) he.eq
      rw [PaperLib.OreExtension.coeff_mul_zero_derivation_zero] at h0
      exact h0
    rw [skewPoly_idempotent_eq_C_of_isConditionC hσ he]
    refine Subsemiring.mem_center_iff.mpr fun p ↦ ?_
    ext n
    rw [TauCeti.OreExtension.coeff_mul_zero_derivation,
      TauCeti.OreExtension.coeff_mul_zero_derivation,
      Finset.sum_eq_single (n, 0)
        (fun ij hij hne ↦ by
          have hij2 : ij.2 ≠ 0 := fun h2 ↦ hne (Prod.ext (by
            have := Finset.mem_antidiagonal.mp hij; omega) h2)
          rw [TauCeti.OreExtension.coeff_C,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hij2 h)), iterate_map_zero, mul_zero])
        (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero n)))),
      Finset.sum_eq_single (0, n)
        (fun ij hij hne ↦ by
          have hij0 : ij.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by
            have := Finset.mem_antidiagonal.mp hij; omega))
          rw [TauCeti.OreExtension.coeff_C,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hij0 h)), zero_mul])
        (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add n)))),
      TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      Function.iterate_zero, id_eq]
    dsimp only
    rw [Function.iterate_fixed (f := σ.toIntAlgHom) (lemma_3_3 hσ he0) n]
    exact (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he0 (p.coeff n)).symm.eq
  · have hCa : IsIdempotentElem (TauCeti.OreExtension.CRingHom (σ := σ.toIntAlgHom)
        (δ := (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)) a) := by
      rw [IsIdempotentElem, ← map_mul, ha.eq]
    refine Subsemiring.mem_center_iff.mpr fun r ↦
      TauCeti.OreExtension.C_injective (σ := σ.toIntAlgHom)
        (δ := (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)) ?_
    simp only [← TauCeti.OreExtension.CRingHom_eq_C, map_mul]
    exact Subsemiring.mem_center_iff.mp (hP.mem_center_of_isIdempotentElem hCa)
      (TauCeti.OreExtension.CRingHom r)

/-- **Proposition 3.4** (`arXiv:1503.03461v3`, lines 206–210), skew power series
equivalence: under condition `(C_σ)`, `R` is abelian if and only if `R⟦x; σ⟧` is abelian. -/
theorem isIdempotentCentral_iff_skewPowerSeries_of_isConditionC {σ : R →+* R}
    (hσ : IsConditionC σ) :
    Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (UnivariateSkewPowerSeries σ) := by
  refine ⟨fun hR ↦ ⟨fun {e} he ↦ ?_⟩, fun hS ↦ ⟨fun {a} ha ↦ ?_⟩⟩
  · have he0 : IsIdempotentElem (e.coeff 0) :=
    UnivariateSkewPowerSeries.isIdempotentElem_coeff_zero he
    rw [skewPowerSeries_idempotent_eq_C_of_isConditionC hσ he]
    exact Subsemiring.mem_center_iff.mpr fun q ↦
      (UnivariateSkewPowerSeries.commute_C_of_commute_of_fixed
        (fun r ↦ Ring.IsIdempotentCentral.commute_of_isIdempotentElem he0 r)
        (lemma_3_3 hσ he0) q).symm.eq
  · have hCa : IsIdempotentElem (UnivariateSkewPowerSeries.C (σ := σ) a) :=
      UnivariateSkewPowerSeries.isIdempotentElem_C_iff.mpr ha
    refine Subsemiring.mem_center_iff.mpr fun r ↦ UnivariateSkewPowerSeries.C_injective (σ := σ) ?_
    rw [map_mul, map_mul]
    exact Subsemiring.mem_center_iff.mp (hS.mem_center_of_isIdempotentElem hCa)
      (UnivariateSkewPowerSeries.C r)

/-- **Proposition 3.4** (`arXiv:1503.03461v3`, lines 206–210): if `R` satisfies
condition `(C_σ)`, then `R` is abelian if and only if `R[x; σ]` is abelian if and only if
`R⟦x; σ⟧` is abelian. -/
theorem proposition_3_4 {σ : R →+* R} (hσ : IsConditionC σ) :
    (Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (SkewPoly σ)) ∧
    (Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (UnivariateSkewPowerSeries σ)) :=
  ⟨isIdempotentCentral_iff_skewPoly_of_isConditionC hσ,
   isIdempotentCentral_iff_skewPowerSeries_of_isConditionC hσ⟩

/-! ### 3. Corollaries 3.7–3.9 and Remark 3.10 -/

/-- **Corollary 3.7** (`arXiv:1503.03461v3`, lines 270–274): if `R` is
`σ`-compatible, then `R` is abelian if and only if `R[x; σ]` is abelian if and only if `R⟦x; σ⟧`
is abelian. -/
theorem corollary_3_7 {σ : R →+* R} (hσ : IsSigmaCompatible σ) :
    (Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (SkewPoly σ)) ∧
    (Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (UnivariateSkewPowerSeries σ)) :=
  proposition_3_4 hσ.isConditionC

variable (R) in
/-- **Corollary 3.8** (Kanwar, Leroy, and Matczuk, Corollary 6; `arXiv:1503.03461v3`,
lines 276–281): for any ring `R`, `R` is abelian if and only if `Polynomial R` is abelian if and
only if `PowerSeries R` is abelian. -/
theorem corollary_3_8 :
    (Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (Polynomial R)) ∧
    (Ring.IsIdempotentCentral R ↔ Ring.IsIdempotentCentral (PowerSeries R)) := by
  have h := proposition_3_4 (isConditionC_id (R := R))
  exact ⟨h.1.trans (PaperLib.OreExtension.ringEquivPolynomial (R := R)).isIdempotentCentral_iff,
    h.2.trans (UnivariateSkewPowerSeries.ringEquivPowerSeries R).isIdempotentCentral_iff⟩

/-- **Corollary 3.9** (Agayev et al., Theorem 2.21; `arXiv:1503.03461v3`,
lines 283–287): if `R` is `σ`-abelian, then `R[x; σ]` and `R⟦x; σ⟧` are abelian. -/
theorem corollary_3_9 {σ : R →+* R} (hσ : IsSigmaAbelian σ) :
    Ring.IsIdempotentCentral (SkewPoly σ) ∧
      Ring.IsIdempotentCentral (UnivariateSkewPowerSeries σ) := by
  obtain ⟨hAb, hCompat⟩ := isSigmaAbelian_iff.mp hσ
  exact ⟨(corollary_3_7 hCompat).1.mp hAb, (corollary_3_7 hCompat).2.mp hAb⟩

/-- **Remark 3.10** (`arXiv:1503.03461v3`, lines 289–290): for any ring `R` and any endomorphism
`σ : R →+* R`, if `Id(R) ⊆ {0, 1}`, then `Id(R[x; σ]) ⊆ {0, 1}`. -/
theorem remark_3_10 {σ : R →+* R} (hid : ∀ f : R, IsIdempotentElem f → f = 0 ∨ f = 1) :
    ∀ e : SkewPoly σ, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  have hR : Ring.IsIdempotentCentral R :=
    ⟨fun {f} hf ↦ (hid f hf).elim (fun h ↦ h ▸ Subsemiring.zero_mem _)
      (fun h ↦ h ▸ Subsemiring.one_mem _)⟩
  have hspan : ∀ f : R, IsIdempotentElem f →
      σ '' (Ideal.span ({f} : Set R) : Set R) ⊆ Ideal.span ({f} : Set R) := by
    intro f hf
    rcases hid f hf with rfl | rfl
    · exact image_span_singleton_subset_of_fixed σ (map_zero σ)
    · exact image_span_singleton_subset_of_fixed σ (map_one σ)
  intro e he
  have he0 : IsIdempotentElem (e.coeff 0) := by
    have h0 := congrArg (fun p ↦ p.coeff 0) he.eq
    rw [PaperLib.OreExtension.coeff_mul_zero_derivation_zero] at h0
    exact h0
  rcases hid (e.coeff 0) he0 with h0 | h1
  · left
    have hmul := skewPoly_C_coeff_zero_mul_idempotent hspan he
    rw [h0, map_zero, zero_mul] at hmul
    exact hmul.symm
  · right
    have hmul := skewPoly_idempotent_mul_C_coeff_zero hspan he
    rw [h1, ← TauCeti.OreExtension.CRingHom_eq_C, map_one, mul_one] at hmul
    exact hmul

/-- Consequence of **Remark 3.10** (`arXiv:1503.03461v3`, lines 289–290): if `Id(R) ⊆ {0, 1}`, then
`R[x; σ]` is abelian for every endomorphism `σ : R →+* R`. -/
theorem isIdempotentCentral_skewPoly_of_idempotent_eq_zero_or_one {σ : R →+* R}
    (hid : ∀ f : R, IsIdempotentElem f → f = 0 ∨ f = 1) :
    Ring.IsIdempotentCentral (SkewPoly σ) :=
  ⟨fun {e} he ↦ (remark_3_10 hid e he).elim (fun h ↦ h ▸ Subsemiring.zero_mem _)
    (fun h ↦ h ▸ Subsemiring.one_mem _)⟩

end MainResults

end Papers.arxiv_1503_03461
