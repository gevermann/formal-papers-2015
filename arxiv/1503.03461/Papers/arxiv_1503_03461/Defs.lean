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

public import PaperLib.Algebra.OreExtension.SkewPolynomial.Armendariz
public import PaperLib.RingTheory.Idempotents.Reflexive
public import PaperLib.RingTheory.PowerSeries.Skew
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Endomorphism Compatibility, `σ`-Idempotent Reflexivity, and Condition `(C_σ)`

Foundational definitions and basic structural properties for M. Louzari,
*Skew polynomial rings over idempotent reflexive and abelian rings*, `arXiv:1503.03461v3` (2017).

Given an associative unital semiring or ring `R` and a ring endomorphism `σ : R →+* R`, this module
develops the endomorphism-twisted ring-theoretic predicates and coefficient-containment tools used
across Sections 1–3 of `arXiv:1503.03461v3`, built on top of `Ring.IsIdempotentCentral`,
`Ring.IsReflexive`, `Ring.IsLeftIdempotentReflexive`, `Ring.IsRightIdempotentReflexive`,
`Ring.IsIdempotentReflexive`, `SkewPoly σ` (the pure-twist Ore extension `R[x; σ]`), and
`UnivariateSkewPowerSeries σ` (`R⟦x; σ⟧`):

1. **`σ`-compatible endomorphisms and `(C_σ)`** (`IsSigmaCompatible`, `IsConditionC`):
   Hashemi–Moussavi compatibility `∀ a b, a * b = 0 ↔ a * σ b = 0` and Ben Yakoub–Louzari condition
   `(C_σ)` (`∀ a b, a * σ b = 0 → a * b = 0`), their iterated forms, Lemma 3.3
   (condition `(C_σ)` fixes every idempotent `σ e = e`), and the Section 2 observation (line 95)
   that `σ`-compatibility fixes idempotents and therefore satisfies `σ(R e) ⊆ R e` for every
   idempotent `e ∈ Id(R)`.
2. **`σ`-abelian and left/right/two-sided `σ`-idempotent reflexive endomorphisms**
   (`IsSigmaAbelian`, `IsRightSigmaIdempotentReflexive`, `IsLeftSigmaIdempotentReflexive`,
   `IsSigmaIdempotentReflexive`): Agayev–Harmanci–Halicioglu `σ`-abelian rings (Section 1, line 60;
   Section 2, line 121), Definition 2.4 (`main.tex`, lines 123–126), specialization at
   `σ = RingHom.id R` (line 128), and `IsSigmaAbelian.isSigmaIdempotentReflexive` (line 128).
3. **Two-sided ideal containment and annihilator lifting**:
   when `σ(R e₀) ⊆ R e₀` holds for the constant coefficient `e₀` of an idempotent skew polynomial
   or skew formal power series `e`, every coefficient `eₙ` lies in `TwoSidedIdeal.span {e₀}`
   (`skewPoly_coeff_mem_twoSidedIdeal_span_coeff_zero`,
   `skewPowerSeries_coeff_mem_twoSidedIdeal_span_coeff_zero`), and two-sided annihilator ideals
   lift `u * R[x; σ] * e₀ = 0` to `u * R[x; σ] * e = 0`.

## Main declarations

* `SkewPoly`: carrier `R[x; σ]` realized as `TauCeti.OreExtension σ.toIntAlgHom 0`.
* `IsSigmaCompatible`, `isSigmaCompatible_def`, `isSigmaCompatible_iff`, `isSigmaCompatible_id`,
  `IsSigmaCompatible.mul_iterate_eq_zero_iff`, `IsSigmaCompatible.map_idempotent`,
  `IsSigmaCompatible.image_span_singleton_subset`.
* `IsConditionC`, `isConditionC_def`, `isConditionC_iff`, `isConditionC_id`,
  `IsSigmaCompatible.isConditionC`, `IsConditionC.mul_eq_zero_of_mul_iterate_eq_zero`,
  `IsConditionC.map_idempotent` (Lemma 3.3), `IsConditionC.image_span_singleton_subset`.
* `IsSigmaAbelian`, `isSigmaAbelian_def`, `isSigmaAbelian_iff`, `isSigmaAbelian_id_iff`,
  `IsRightSigmaIdempotentReflexive`, `IsLeftSigmaIdempotentReflexive`, `IsSigmaIdempotentReflexive`
  (Definition 2.4), `isRightSigmaIdempotentReflexive_id_iff`,
  `isLeftSigmaIdempotentReflexive_id_iff`, `isSigmaIdempotentReflexive_id_iff`,
  `IsSigmaAbelian.isSigmaIdempotentReflexive`.
* `skewPoly_coeff_mem_twoSidedIdeal_span_coeff_zero`,
  `skewPowerSeries_coeff_mem_twoSidedIdeal_span_coeff_zero`,
  `forall_mul_right_of_mem_twoSidedIdeal_span_singleton`,
  `forall_mul_left_of_mem_twoSidedIdeal_span_singleton`.

## Source correspondence

* `main.tex` (`arXiv:1503.03461v3`):
  * Section 1, lines 60–61: `SkewPoly`, `IsSigmaCompatible`, `IsConditionC`, `IsSigmaAbelian`
    (together with `Ring.IsIdempotentCentral`, `Ideal.IsReflexive`, `Ring.IsReflexive`,
    `Ideal.IsIdempotentReflexive`, `Ring.IsLeftIdempotentReflexive`,
    `Ring.IsRightIdempotentReflexive`, `Ring.IsIdempotentReflexive`, `Ring.leftAnnihilator`,
    `Ring.rightAnnihilator`, and `UnivariateSkewPowerSeries`).
  * Section 2, line 95: `IsSigmaCompatible.map_idempotent`,
    `IsSigmaCompatible.image_span_singleton_subset`.
  * Section 2, Definition 2.4 & line 128 (lines 121–128):
    `IsRightSigmaIdempotentReflexive`, `IsLeftSigmaIdempotentReflexive`,
    `IsSigmaIdempotentReflexive`, `isRightSigmaIdempotentReflexive_id_iff`,
    `isLeftSigmaIdempotentReflexive_id_iff`, `isSigmaIdempotentReflexive_id_iff`,
    `IsSigmaAbelian.isSigmaIdempotentReflexive`.
  * Section 3, Lemma 3.3 (lines 200–204):
    `IsSigmaCompatible.isConditionC`, `IsConditionC.map_idempotent`.
-/

public section

namespace Papers.arxiv_1503_03461

/-- The skew polynomial ring (Ore extension of endomorphism type) `R[x; σ]` with commutation rule
`x * C a = C (σ a) * x` (`arXiv:1503.03461v3`, Section 1, line 61). -/
abbrev SkewPoly {R : Type*} [Ring R] (σ : R →+* R) :=
  TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)

/-! ### 1. `σ`-Compatibility and Condition `(C_σ)` -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Following Hashemi and Moussavi (2005), a semiring `R` is **`σ`-compatible** with respect to an
endomorphism `σ : R →+* R` if `a * b = 0 ↔ a * σ b = 0` for all `a, b : R`
(`arXiv:1503.03461v3`, Section 1, line 60). -/
def IsSigmaCompatible (σ : R →+* R) : Prop :=
  ∀ ⦃a b : R⦄, a * b = 0 ↔ a * σ b = 0

/-- Definitional unfolding of `IsSigmaCompatible`. -/
theorem isSigmaCompatible_def (σ : R →+* R) :
    IsSigmaCompatible σ = ∀ ⦃a b : R⦄, a * b = 0 ↔ a * σ b = 0 :=
  propext (Iff.rfl : IsSigmaCompatible σ ↔ ∀ ⦃a b : R⦄, a * b = 0 ↔ a * σ b = 0)

/-- Explicit quantifier characterization of `IsSigmaCompatible`. -/
@[grind =]
theorem isSigmaCompatible_iff {σ : R →+* R} :
    IsSigmaCompatible σ ↔ ∀ a b : R, a * b = 0 ↔ a * σ b = 0 :=
  ⟨fun h a b ↦ @h a b, fun h a b ↦ h a b⟩

/-- Every semiring is compatible with its identity endomorphism `RingHom.id R`. -/
@[simp]
theorem isSigmaCompatible_id : IsSigmaCompatible (RingHom.id R) :=
  fun _ _ ↦ Iff.rfl

/-- Under `σ`-compatibility, `a * b = 0 ↔ a * σ^[n] b = 0` for every iterate `n : ℕ`. -/
theorem IsSigmaCompatible.mul_iterate_eq_zero_iff {σ : R →+* R} (hσ : IsSigmaCompatible σ) (n : ℕ)
    (a b : R) : a * b = 0 ↔ a * (σ^[n] b) = 0 := by
  induction n generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← ih (σ b), ← @hσ a b]

/-- Following Ben Yakoub and Louzari (2009), a semiring `R` satisfies **condition `(C_σ)`** with
respect to `σ : R →+* R` if `a * σ b = 0 → a * b = 0` for all `a, b : R`
(`arXiv:1503.03461v3`, Section 1, line 60). -/
def IsConditionC (σ : R →+* R) : Prop :=
  ∀ ⦃a b : R⦄, a * σ b = 0 → a * b = 0

/-- Definitional unfolding of `IsConditionC`. -/
theorem isConditionC_def (σ : R →+* R) :
    IsConditionC σ = ∀ ⦃a b : R⦄, a * σ b = 0 → a * b = 0 :=
  propext (Iff.rfl : IsConditionC σ ↔ ∀ ⦃a b : R⦄, a * σ b = 0 → a * b = 0)

/-- Explicit quantifier characterization of `IsConditionC`. -/
@[grind =]
theorem isConditionC_iff {σ : R →+* R} :
    IsConditionC σ ↔ ∀ a b : R, a * σ b = 0 → a * b = 0 :=
  ⟨fun h a b ↦ @h a b, fun h a b ↦ h a b⟩

/-- Every semiring satisfies condition `(C_σ)` for `σ = RingHom.id R`. -/
@[simp]
theorem isConditionC_id : IsConditionC (RingHom.id R) :=
  fun _ _ h ↦ h

/-- Every `σ`-compatible ring satisfies condition `(C_σ)`
(`arXiv:1503.03461v3`, Section 1, line 60). -/
theorem IsSigmaCompatible.isConditionC {σ : R →+* R} (hσ : IsSigmaCompatible σ) :
    IsConditionC σ :=
  fun _ _ h ↦ hσ.mpr h

/-- Under condition `(C_σ)`, `a * (σ^[n] b) = 0 → a * b = 0` for every iterate `n : ℕ`. -/
theorem IsConditionC.mul_eq_zero_of_mul_iterate_eq_zero {σ : R →+* R} (hσ : IsConditionC σ) :
    ∀ (n : ℕ) {a b : R}, a * (σ^[n] b) = 0 → a * b = 0
  | 0, _, _, h => h
  | k + 1, _, _, h =>
    hσ (hσ.mul_eq_zero_of_mul_iterate_eq_zero k (Function.iterate_succ_apply σ k _ ▸ h))

/-- If `σ` maps the principal left ideal `R e = Ideal.span {e}` into itself, then so does every
iterate `σ^[n]`. -/
theorem iterate_image_span_singleton_subset (σ : R →+* R) {e : R}
    (he : σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R)) :
    ∀ n : ℕ, (σ^[n]) '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R)
  | 0 => by simp
  | k + 1 => by
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.iterate_succ_apply']
    exact he ⟨(σ^[k]) x, iterate_image_span_singleton_subset σ he k ⟨x, hx, rfl⟩, rfl⟩

/-- If `σ(R e) ⊆ R e`, then `σ^[n] e ∈ R e` for every `n : ℕ`. -/
theorem iterate_mem_span_singleton_of_image_subset (σ : R →+* R) {e : R}
    (he : σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R)) (n : ℕ) :
    (σ^[n]) e ∈ Ideal.span ({e} : Set R) :=
  iterate_image_span_singleton_subset σ he n ⟨e, Ideal.mem_span_singleton_self e, rfl⟩

/-- If `σ e = e`, then `σ(R e) ⊆ R e`. -/
theorem image_span_singleton_subset_of_fixed (σ : R →+* R) {e : R} (he : σ e = e) :
    σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [map_mul, he]
  exact Ideal.mem_span_singleton'.mpr ⟨σ r, rfl⟩

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- **Lemma 3.3** (`arXiv:1503.03461v3`, lines 200–204): if a ring `R` satisfies
condition `(C_σ)` with respect to `σ : R →+* R`, then `σ e = e` for every idempotent `e ∈ Id(R)`. -/
theorem IsConditionC.map_idempotent {σ : R →+* R} (hσ : IsConditionC σ) {e : R}
    (he : IsIdempotentElem e) : σ e = e := by
  have h1 : σ e * (1 - e) = 0 := by
    apply hσ
    rw [map_sub, map_one, mul_sub, mul_one, ← map_mul, he.eq, sub_self]
  have h2 : (1 - σ e) * e = 0 := by
    apply hσ
    rw [sub_mul, one_mul, ← map_mul, he.eq, sub_self]
  have h1' : σ e = σ e * e := sub_eq_zero.mp (by rwa [mul_sub, mul_one] at h1)
  have h2' : σ e * e = e := by
    rw [sub_mul, one_mul, sub_eq_zero] at h2
    exact h2.symm
  exact h1'.trans h2'

/-- Under condition `(C_σ)`, `σ(R e) ⊆ R e` for every idempotent `e ∈ Id(R)`. -/
theorem IsConditionC.image_span_singleton_subset {σ : R →+* R} (hσ : IsConditionC σ) {e : R}
    (he : IsIdempotentElem e) :
    σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R) :=
  image_span_singleton_subset_of_fixed σ (hσ.map_idempotent he)

/-- Section 2 inline observation (`arXiv:1503.03461v3`, line 95): if `R` is `σ`-compatible, then
`σ e = e` for every idempotent `e ∈ Id(R)`. -/
theorem IsSigmaCompatible.map_idempotent {σ : R →+* R} (hσ : IsSigmaCompatible σ) {e : R}
    (he : IsIdempotentElem e) : σ e = e :=
  hσ.isConditionC.map_idempotent he

/-- Section 2 inline observation (`arXiv:1503.03461v3`, line 95): if `R` is `σ`-compatible, then
`σ(R e) ⊆ R e` holds for every idempotent `e ∈ Id(R)`. -/
theorem IsSigmaCompatible.image_span_singleton_subset {σ : R →+* R} (hσ : IsSigmaCompatible σ)
    {e : R} (he : IsIdempotentElem e) :
    σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R) :=
  hσ.isConditionC.image_span_singleton_subset he

end Ring

/-! ### 2. `σ`-Abelian and `σ`-Idempotent Reflexive Rings (Definition 2.4) -/

section SigmaClasses

variable {R : Type*} [Semiring R]

/-- Following Agayev, Harmanci, and Halicioglu (2009), a semiring `R` is **`σ`-abelian** if `R` is
abelian (`Ring.IsIdempotentCentral R`) and `σ`-compatible
(`arXiv:1503.03461v3`, Section 1, line 60; Section 2, line 121). -/
def IsSigmaAbelian (σ : R →+* R) : Prop :=
  Ring.IsIdempotentCentral R ∧ IsSigmaCompatible σ

/-- Definitional unfolding of `IsSigmaAbelian`. -/
theorem isSigmaAbelian_def (σ : R →+* R) :
    IsSigmaAbelian σ = (Ring.IsIdempotentCentral R ∧ IsSigmaCompatible σ) :=
  propext (Iff.rfl : IsSigmaAbelian σ ↔ Ring.IsIdempotentCentral R ∧ IsSigmaCompatible σ)

/-- Explicit conjunction characterization of `IsSigmaAbelian`. -/
@[grind =]
theorem isSigmaAbelian_iff {σ : R →+* R} :
    IsSigmaAbelian σ ↔ Ring.IsIdempotentCentral R ∧ IsSigmaCompatible σ := Iff.rfl

/-- At `σ = RingHom.id R`, `σ`-abelianity coincides with `Ring.IsIdempotentCentral R`. -/
@[simp]
theorem isSigmaAbelian_id_iff :
    IsSigmaAbelian (RingHom.id R) ↔ Ring.IsIdempotentCentral R := by
  simp [isSigmaAbelian_iff]

/-- **Definition 2.4(1)** (`arXiv:1503.03461v3`, line 124): `R` is **right `σ`-idempotent
reflexive** if `R` is right idempotent reflexive and `σ`-compatible. -/
def IsRightSigmaIdempotentReflexive (σ : R →+* R) : Prop :=
  Ring.IsRightIdempotentReflexive R ∧ IsSigmaCompatible σ

/-- Definitional unfolding of `IsRightSigmaIdempotentReflexive`. -/
theorem isRightSigmaIdempotentReflexive_def (σ : R →+* R) :
    IsRightSigmaIdempotentReflexive σ =
      (Ring.IsRightIdempotentReflexive R ∧ IsSigmaCompatible σ) :=
  propext (Iff.rfl : IsRightSigmaIdempotentReflexive σ ↔
    Ring.IsRightIdempotentReflexive R ∧ IsSigmaCompatible σ)

/-- Explicit conjunction characterization of `IsRightSigmaIdempotentReflexive`. -/
@[grind =]
theorem isRightSigmaIdempotentReflexive_iff {σ : R →+* R} :
    IsRightSigmaIdempotentReflexive σ ↔
      Ring.IsRightIdempotentReflexive R ∧ IsSigmaCompatible σ := Iff.rfl

/-- **Definition 2.4(1)** (`arXiv:1503.03461v3`, line 124): `R` is **left `σ`-idempotent
reflexive** if `R` is left idempotent reflexive and `σ`-compatible. -/
def IsLeftSigmaIdempotentReflexive (σ : R →+* R) : Prop :=
  Ring.IsLeftIdempotentReflexive R ∧ IsSigmaCompatible σ

/-- Definitional unfolding of `IsLeftSigmaIdempotentReflexive`. -/
theorem isLeftSigmaIdempotentReflexive_def (σ : R →+* R) :
    IsLeftSigmaIdempotentReflexive σ =
      (Ring.IsLeftIdempotentReflexive R ∧ IsSigmaCompatible σ) :=
  propext (Iff.rfl : IsLeftSigmaIdempotentReflexive σ ↔
    Ring.IsLeftIdempotentReflexive R ∧ IsSigmaCompatible σ)

/-- Explicit conjunction characterization of `IsLeftSigmaIdempotentReflexive`. -/
@[grind =]
theorem isLeftSigmaIdempotentReflexive_iff {σ : R →+* R} :
    IsLeftSigmaIdempotentReflexive σ ↔
      Ring.IsLeftIdempotentReflexive R ∧ IsSigmaCompatible σ := Iff.rfl

/-- **Definition 2.4(2)** (`arXiv:1503.03461v3`, line 125): `R` is **`σ`-idempotent reflexive** if
it is both right and left `σ`-idempotent reflexive. -/
def IsSigmaIdempotentReflexive (σ : R →+* R) : Prop :=
  IsRightSigmaIdempotentReflexive σ ∧ IsLeftSigmaIdempotentReflexive σ

/-- Definitional unfolding of `IsSigmaIdempotentReflexive`. -/
theorem isSigmaIdempotentReflexive_def (σ : R →+* R) :
    IsSigmaIdempotentReflexive σ =
      (IsRightSigmaIdempotentReflexive σ ∧ IsLeftSigmaIdempotentReflexive σ) :=
  propext (Iff.rfl : IsSigmaIdempotentReflexive σ ↔
    IsRightSigmaIdempotentReflexive σ ∧ IsLeftSigmaIdempotentReflexive σ)

/-- Characterization of `IsSigmaIdempotentReflexive` as `Ring.IsIdempotentReflexive R` together
with `IsSigmaCompatible σ`. -/
@[grind =]
theorem isSigmaIdempotentReflexive_iff {σ : R →+* R} :
    IsSigmaIdempotentReflexive σ ↔ Ring.IsIdempotentReflexive R ∧ IsSigmaCompatible σ := by
  rw [isSigmaIdempotentReflexive_def, isRightSigmaIdempotentReflexive_iff,
    isLeftSigmaIdempotentReflexive_iff, Ring.isIdempotentReflexive_iff]
  tauto

/-- Section 2 inline observation (`arXiv:1503.03461v3`, line 128): `R` is right idempotent
reflexive iff `R` is right `id_R`-idempotent reflexive. -/
@[simp]
theorem isRightSigmaIdempotentReflexive_id_iff :
    IsRightSigmaIdempotentReflexive (RingHom.id R) ↔ Ring.IsRightIdempotentReflexive R := by
  simp [isRightSigmaIdempotentReflexive_iff]

/-- Section 2 inline observation (`arXiv:1503.03461v3`, line 128): `R` is left idempotent
reflexive iff `R` is left `id_R`-idempotent reflexive. -/
@[simp]
theorem isLeftSigmaIdempotentReflexive_id_iff :
    IsLeftSigmaIdempotentReflexive (RingHom.id R) ↔ Ring.IsLeftIdempotentReflexive R := by
  simp [isLeftSigmaIdempotentReflexive_iff]

/-- Section 2 inline observation (`arXiv:1503.03461v3`, line 128): `R` is idempotent reflexive iff
`R` is `id_R`-idempotent reflexive. -/
@[simp]
theorem isSigmaIdempotentReflexive_id_iff :
    IsSigmaIdempotentReflexive (RingHom.id R) ↔ Ring.IsIdempotentReflexive R := by
  simp [isSigmaIdempotentReflexive_iff]

/-- Section 2 inline observation (`arXiv:1503.03461v3`, line 128): every `σ`-abelian ring is
`σ`-idempotent reflexive. -/
theorem IsSigmaAbelian.isSigmaIdempotentReflexive {σ : R →+* R} (h : IsSigmaAbelian σ) :
    IsSigmaIdempotentReflexive σ := by
  obtain ⟨hAb, hCompat⟩ := h
  exact isSigmaIdempotentReflexive_iff.mpr ⟨inferInstance, hCompat⟩

/-- Every `σ`-abelian ring is right `σ`-idempotent reflexive. -/
theorem IsSigmaAbelian.isRightSigmaIdempotentReflexive {σ : R →+* R} (h : IsSigmaAbelian σ) :
    IsRightSigmaIdempotentReflexive σ :=
  h.isSigmaIdempotentReflexive.1

/-- Every `σ`-abelian ring is left `σ`-idempotent reflexive. -/
theorem IsSigmaAbelian.isLeftSigmaIdempotentReflexive {σ : R →+* R} (h : IsSigmaAbelian σ) :
    IsLeftSigmaIdempotentReflexive σ :=
  h.isSigmaIdempotentReflexive.2

end SigmaClasses

/-! ### 3. Two-Sided Ideal Containment and Annihilator Lifting -/

/-- Common inductive step for Propositions 2.1, 2.2, and Lemma 3.2: if a sequence `c : ℕ → R` over
a ring `R` satisfies the twisted idempotent equations
`∑_{i + j = n} c_i * σ^[i](c_j) = c_n` for all `n : ℕ` and `σ(R c_0) ⊆ R c_0`, then every term
`c_n` belongs to the two-sided ideal `TwoSidedIdeal.span {c 0}`. -/
theorem mem_twoSidedIdeal_span_zero_of_twisted_sq {R : Type*} [Ring R] (σ : R →+* R) (c : ℕ → R)
    (hc : ∀ n : ℕ, (∑ ij ∈ Finset.antidiagonal n, c ij.1 * (σ^[ij.1]) (c ij.2)) = c n)
    (hσ : σ '' (Ideal.span ({c 0} : Set R) : Set R) ⊆ Ideal.span ({c 0} : Set R)) :
    ∀ n : ℕ, c n ∈ TwoSidedIdeal.span ({c 0} : Set R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      exact TwoSidedIdeal.mem_span_iff.mpr fun I hI ↦ hI (Set.mem_singleton (c 0))
    · rw [← hc n]
      refine sum_mem fun ij hij ↦ ?_
      have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 < n
      · exact TwoSidedIdeal.mul_mem_right _ _ _ (ih ij.1 h1)
      · have h1_eq : ij.1 = n := Nat.le_antisymm (hij_eq ▸ Nat.le_add_right _ _) (not_lt.mp h1)
        have h2_eq : ij.2 = 0 := by omega
        rw [h1_eq, h2_eq]
        have hmem : (σ^[n]) (c 0) ∈ Ideal.span ({c 0} : Set R) :=
          iterate_mem_span_singleton_of_image_subset σ hσ n
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
        rw [← hr, ← mul_assoc]
        exact TwoSidedIdeal.mul_mem_left _ (c n * r) (c 0)
          (TwoSidedIdeal.mem_span_iff.mpr fun I hI ↦ hI (Set.mem_singleton (c 0)))

/-- For any idempotent skew polynomial `e` in `SkewPoly σ` satisfying `σ(R e₀) ⊆ R e₀`, every
coefficient `e.coeff n` belongs to `TwoSidedIdeal.span {e.coeff 0}`
(`arXiv:1503.03461v3`, proof of Proposition 2.1, line 91). -/
theorem skewPoly_coeff_mem_twoSidedIdeal_span_coeff_zero {R : Type*} [Ring R] {σ : R →+* R}
    {e : SkewPoly σ} (he : IsIdempotentElem e)
    (hσ : σ '' (Ideal.span ({e.coeff 0} : Set R) : Set R) ⊆ Ideal.span ({e.coeff 0} : Set R))
    (n : ℕ) : e.coeff n ∈ TwoSidedIdeal.span ({e.coeff 0} : Set R) := by
  refine mem_twoSidedIdeal_span_zero_of_twisted_sq σ e.coeff (fun m ↦ ?_) hσ n
  have hm := congrArg (fun p ↦ p.coeff m) he.eq
  rw [TauCeti.OreExtension.coeff_mul_zero_derivation] at hm
  exact hm

/-- For any idempotent skew formal power series `e` in `UnivariateSkewPowerSeries σ` satisfying
`σ(R e₀) ⊆ R e₀`, every coefficient `e.coeff n` belongs to `TwoSidedIdeal.span {e.coeff 0}`
(`arXiv:1503.03461v3`, proof of Proposition 2.1, line 91). -/
theorem skewPowerSeries_coeff_mem_twoSidedIdeal_span_coeff_zero {R : Type*} [Ring R] {σ : R →+* R}
    {e : UnivariateSkewPowerSeries σ} (he : IsIdempotentElem e)
    (hσ : σ '' (Ideal.span ({e.coeff 0} : Set R) : Set R) ⊆ Ideal.span ({e.coeff 0} : Set R))
    (n : ℕ) : e.coeff n ∈ TwoSidedIdeal.span ({e.coeff 0} : Set R) := by
  refine mem_twoSidedIdeal_span_zero_of_twisted_sq σ e.coeff (fun m ↦ ?_) hσ n
  have hm := congrArg (fun p ↦ p.coeff m) he.eq
  rw [UnivariateSkewPowerSeries.coeff_mul] at hm
  exact hm

/-- In any ring `A`, the set `{v : A | ∀ p : A, u * p * v = 0}` is a two-sided ideal; hence
`u * A * v₀ = 0` implies `u * A * v = 0` for every `v ∈ TwoSidedIdeal.span {v₀}`. -/
theorem forall_mul_right_of_mem_twoSidedIdeal_span_singleton {A : Type*} [Ring A] {u v₀ v : A}
    (hv₀ : ∀ p : A, u * p * v₀ = 0) (hv : v ∈ TwoSidedIdeal.span ({v₀} : Set A)) :
    ∀ p : A, u * p * v = 0 := by
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {w : A | ∀ p : A, u * p * w = 0}
    (fun _ ↦ by simp)
    (fun hw₁ hw₂ p ↦ by simp [mul_add, hw₁ p, hw₂ p])
    (fun hw p ↦ by simp [mul_neg, hw p])
    (fun {a w} hw p ↦ by
      have : u * p * (a * w) = u * (p * a) * w := by simp only [mul_assoc]
      rw [this, hw (p * a)])
    (fun {w b} hw p ↦ by rw [← mul_assoc, hw p, zero_mul])
  have hle : TwoSidedIdeal.span ({v₀} : Set A) ≤ I :=
    TwoSidedIdeal.span_le.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff] at hw
      subst hw
      dsimp only [I]
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      exact hv₀
  have hmem : v ∈ I := hle hv
  dsimp only [I] at hmem
  rw [TwoSidedIdeal.mem_mk'] at hmem
  exact hmem

/-- In any ring `A`, the set `{v : A | ∀ p : A, v * p * u = 0}` is a two-sided ideal; hence
`v₀ * A * u = 0` implies `v * A * u = 0` for every `v ∈ TwoSidedIdeal.span {v₀}`. -/
theorem forall_mul_left_of_mem_twoSidedIdeal_span_singleton {A : Type*} [Ring A] {u v₀ v : A}
    (hv₀ : ∀ p : A, v₀ * p * u = 0) (hv : v ∈ TwoSidedIdeal.span ({v₀} : Set A)) :
    ∀ p : A, v * p * u = 0 := by
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {w : A | ∀ p : A, w * p * u = 0}
    (fun _ ↦ by simp)
    (fun hw₁ hw₂ p ↦ by simp [add_mul, hw₁ p, hw₂ p])
    (fun hw p ↦ by simp [neg_mul, hw p])
    (fun {a w} hw p ↦ by
      have : (a * w) * p * u = a * (w * p * u) := by simp only [mul_assoc]
      rw [this, hw p, mul_zero])
    (fun {w b} hw p ↦ by
      have : (w * b) * p * u = w * (b * p) * u := by simp only [mul_assoc]
      rw [this, hw (b * p)])
  have hle : TwoSidedIdeal.span ({v₀} : Set A) ≤ I :=
    TwoSidedIdeal.span_le.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff] at hw
      subst hw
      dsimp only [I]
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      exact hv₀
  have hmem : v ∈ I := hle hv
  dsimp only [I] at hmem
  rw [TwoSidedIdeal.mem_mk'] at hmem
  exact hmem

end Papers.arxiv_1503_03461
