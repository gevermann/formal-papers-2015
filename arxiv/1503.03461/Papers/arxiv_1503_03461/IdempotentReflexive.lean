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
# Idempotent Reflexivity of Skew Polynomial and Skew Power Series Rings

Formalization of Section 2 (`main.tex`, lines 74–161) of M. Louzari,
*Skew polynomial rings over idempotent reflexive and abelian rings*, `arXiv:1503.03461v3` (2017),
establishing ascent and descent of left, right, and two-sided idempotent reflexivity between a
unital ring `R`, `SkewPoly σ` (`R[x; σ]`), and `UnivariateSkewPowerSeries σ` (`R⟦x; σ⟧`).

## Main declarations

* **Proposition 2.1 (lines 79–93)**:
  `isLeftIdempotentReflexive_skewPoly_of_image_span_singleton_subset`,
  `isLeftIdempotentReflexive_skewPowerSeries_of_image_span_singleton_subset`,
  `isRightIdempotentReflexive_of_skewPoly`, `isRightIdempotentReflexive_of_skewPowerSeries`,
  `proposition_2_1`.
* **Proposition 2.2 (lines 96–110)**:
  `isRightIdempotentReflexive_skewPoly_of_isSigmaCompatible`,
  `isRightIdempotentReflexive_skewPowerSeries_of_isSigmaCompatible`,
  `isLeftIdempotentReflexive_of_skewPoly_of_isSigmaCompatible`,
  `isLeftIdempotentReflexive_of_skewPowerSeries_of_isSigmaCompatible`,
  `proposition_2_2`.
* **Theorem 2.3 (lines 112–119)** & **Kwak–Lee (2013, Theorem 3.1)** (line 77):
  `isRightIdempotentReflexive_skewPoly_iff`, `isRightIdempotentReflexive_skewPowerSeries_iff`,
  `isLeftIdempotentReflexive_skewPoly_iff`, `isLeftIdempotentReflexive_skewPowerSeries_iff`,
  `isIdempotentReflexive_skewPoly_iff`, `isIdempotentReflexive_skewPowerSeries_iff`,
  `theorem_2_3`, `isIdempotentReflexive_iff_polynomial_and_powerSeries`.
* **Corollary 2.6 (lines 154–161)**:
  `IsLeftSigmaIdempotentReflexive.isLeftIdempotentReflexive_skew`,
  `IsRightSigmaIdempotentReflexive.isRightIdempotentReflexive_skew`,
  `IsSigmaIdempotentReflexive.isIdempotentReflexive_skew`, `corollary_2_6`.

## Source correspondence

* `main.tex` (`arXiv:1503.03461v3`), Section 2:
  line 77 (`isIdempotentReflexive_iff_polynomial_and_powerSeries`), lines 79–93 (`proposition_2_1`),
  lines 96–110 (`proposition_2_2`), lines 112–119 (`theorem_2_3`), and lines 154–161
  (`corollary_2_6`).
-/

public section

namespace Papers.arxiv_1503_03461

/-! ### 1. Private Coefficient-Level Helpers -/

section Helpers

variable {R : Type*} [Ring R] {σ : R →+* R}

private theorem iterate_map_zero (σ : R →+* R) (n : ℕ) : (σ^[n]) 0 = 0 :=
  Function.iterate_fixed (map_zero σ) n

private theorem iterate_map_mul (σ : R →+* R) :
    ∀ (n : ℕ) (a b : R), (σ^[n]) (a * b) = (σ^[n]) a * (σ^[n]) b
  | 0, _, _ => rfl
  | k + 1, a, b => by simp only [Function.iterate_succ_apply', map_mul, iterate_map_mul σ k]

private theorem coeff_skewPoly_mul_C (p : SkewPoly σ) (r : R) (n : ℕ) :
    (p * TauCeti.OreExtension.C r).coeff n = p.coeff n * (σ^[n]) r := by
  rw [TauCeti.OreExtension.coeff_mul_zero_derivation]
  refine (Finset.sum_eq_single (n, 0) ?_ ?_).trans ?_
  · intro ij hij hne
    have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have h2 : ij.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
    rw [TauCeti.OreExtension.coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h2]
    exact mul_eq_zero_of_right _ (Function.iterate_fixed (map_zero σ.toIntAlgHom) ij.1)
  · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero n)))
  · rw [TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rfl

private theorem isIdempotentElem_skewPoly_C {e : R} (he : IsIdempotentElem e) :
    IsIdempotentElem (TauCeti.OreExtension.C (σ := σ.toIntAlgHom)
      (δ := (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)) e) := by
  rw [IsIdempotentElem, ← TauCeti.OreExtension.C_mul, he.eq]

private theorem isIdempotentElem_skewPowerSeries_C {e : R} (he : IsIdempotentElem e) :
    IsIdempotentElem (UnivariateSkewPowerSeries.C (σ := σ) e) :=
  he.map (UnivariateSkewPowerSeries.C (σ := σ))

private theorem skewPoly_C_sandwich_eq_zero {u v : R}
    (h : ∀ (k : ℕ) (x : R), u * x * (σ^[k]) v = 0) (p : SkewPoly σ) :
    TauCeti.OreExtension.C u * p * TauCeti.OreExtension.C v = 0 :=
  TauCeti.OreExtension.ext fun k ↦ by
    rw [coeff_skewPoly_mul_C, TauCeti.OreExtension.coeff_C_mul, TauCeti.OreExtension.coeff_zero]
    exact h k (p.coeff k)

private theorem skewPowerSeries_C_sandwich_eq_zero {u v : R}
    (h : ∀ (k : ℕ) (x : R), u * x * (σ^[k]) v = 0) (p : UnivariateSkewPowerSeries σ) :
    UnivariateSkewPowerSeries.C u * p * UnivariateSkewPowerSeries.C v = 0 :=
  UnivariateSkewPowerSeries.ext fun k ↦ by
    rw [UnivariateSkewPowerSeries.coeff_mul_C,
      UnivariateSkewPowerSeries.coeff_C_mul,
      UnivariateSkewPowerSeries.coeff_zero]
    exact h k (p.coeff k)

private theorem leftIdempotentReflexive_coeff_step
    (hR : Ring.IsLeftIdempotentReflexive R) {e f : ℕ → R} (he0 : IsIdempotentElem (e 0))
    (hef : ∀ b : R, ∀ k : ℕ,
      (∑ ij ∈ Finset.antidiagonal k, e ij.1 * (σ^[ij.1]) (b * f ij.2)) = 0) :
    ∀ j : ℕ, ∀ s : R, f j * s * e 0 = 0 := by
  have h1 : ∀ j : ℕ, ∀ s : R, e 0 * s * f j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro s
      have hsum := hef (e 0 * s) j
      have hsingle :
          (∑ ij ∈ Finset.antidiagonal j, e ij.1 * (σ^[ij.1]) ((e 0 * s) * f ij.2)) =
            e 0 * (σ^[0]) ((e 0 * s) * f j) := by
        refine Finset.sum_eq_single (0, j) ?_ ?_
        · intro ij hij hne
          have hij_eq : ij.1 + ij.2 = j := Finset.mem_antidiagonal.mp hij
          have h1_ne : ij.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
          rw [ih ij.2 (by omega) s, iterate_map_zero, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add j)))
      rw [hsingle, Function.iterate_zero_apply, ← mul_assoc, ← mul_assoc, he0.eq] at hsum
      exact hsum
  exact fun j s ↦ hR.mul_idempotent_eq_zero_of_forall_mul_eq_zero he0 (h1 j) s

private theorem rightIdempotentReflexive_coeff_step
    (hσ : IsSigmaCompatible σ) (hR : Ring.IsRightIdempotentReflexive R)
    {e f : ℕ → R} (he0 : IsIdempotentElem (e 0))
    (hfe : ∀ b : R, ∀ k : ℕ,
      (∑ ij ∈ Finset.antidiagonal k, f ij.1 * (σ^[ij.1]) (b * e ij.2)) = 0) :
    ∀ i : ℕ, ∀ s : R, e 0 * s * f i = 0 := by
  have h1 : ∀ i : ℕ, ∀ s : R, f i * s * e 0 = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro s
      have hsum := hfe (s * e 0) i
      have hsingle :
          (∑ ij ∈ Finset.antidiagonal i, f ij.1 * (σ^[ij.1]) ((s * e 0) * e ij.2)) =
            f i * (σ^[i]) ((s * e 0) * e 0) := by
        refine Finset.sum_eq_single (i, 0) ?_ ?_
        · intro ij hij hne
          have hij_eq : ij.1 + ij.2 = i := Finset.mem_antidiagonal.mp hij
          have h1_ne : ij.1 ≠ i := fun hi ↦ hne (Prod.ext hi (by omega))
          refine (hσ.mul_iterate_eq_zero_iff ij.1 (f ij.1) ((s * e 0) * e ij.2)).mp ?_
          rw [← mul_assoc, ← mul_assoc, ih ij.1 (by omega) s, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero i)))
      rw [hsingle, mul_assoc s (e 0) (e 0), he0.eq] at hsum
      rw [mul_assoc]
      exact (hσ.mul_iterate_eq_zero_iff i (f i) (s * e 0)).mpr hsum
  exact fun i s ↦ hR.mul_eq_zero_of_forall_mul_idempotent_eq_zero he0 (h1 i) s

private theorem mem_of_twoSidedIdeal_span_singleton {e₀ w : R} (P : R → Prop)
    (hzero : P 0) (hadd : ∀ {a b}, P a → P b → P (a + b)) (hneg : ∀ {a}, P a → P (-a))
    (hmulL : ∀ {a b}, P b → P (a * b)) (hmulR : ∀ {a b}, P a → P (a * b))
    (he₀ : P e₀) (hw : w ∈ TwoSidedIdeal.span ({e₀} : Set R)) : P w := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {z : R | P z} hzero
    (fun ha hb ↦ hadd ha hb) (fun ha ↦ hneg ha) (fun hb ↦ hmulL hb) (fun ha ↦ hmulR ha)
  have hle : TwoSidedIdeal.span ({e₀} : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz
      subst z
      dsimp only [I]
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      exact he₀
  have hmem : w ∈ I := hle hw
  dsimp only [I] at hmem
  simpa only [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using hmem

private theorem iterate_mem_twoSidedIdeal_span_of_image_subset {e₀ : R}
    (hσ : σ '' (Ideal.span ({e₀} : Set R) : Set R) ⊆ Ideal.span ({e₀} : Set R))
    {w : R} (hw : w ∈ TwoSidedIdeal.span ({e₀} : Set R)) :
    ∀ m : ℕ, (σ^[m]) w ∈ TwoSidedIdeal.span ({e₀} : Set R)
  | 0 => hw
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    refine mem_of_twoSidedIdeal_span_singleton (fun z ↦ σ z ∈ TwoSidedIdeal.span ({e₀} : Set R))
      (by rw [map_zero]; exact zero_mem _)
      (fun ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun ha ↦ by rw [map_neg]; exact neg_mem ha)
      (fun hb ↦ by rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hb)
      (fun ha ↦ by rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ ha) ?_
      (iterate_mem_twoSidedIdeal_span_of_image_subset hσ hw k)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (hσ ⟨e₀, Ideal.mem_span_singleton_self e₀, rfl⟩)
    rw [← hr]
    exact TwoSidedIdeal.mul_mem_left _ r e₀
      (TwoSidedIdeal.mem_span_iff.mpr fun K hK ↦ hK (Set.mem_singleton e₀))

private theorem forall_mul_right_of_twoSidedIdeal_span_zero {e₀ : R}
    {f : ℕ → R} (h0 : ∀ j : ℕ, ∀ s : R, f j * s * e₀ = 0)
    {w : R} (hw : w ∈ TwoSidedIdeal.span ({e₀} : Set R)) :
    ∀ j : ℕ, ∀ s : R, f j * s * w = 0 :=
  mem_of_twoSidedIdeal_span_singleton (fun z ↦ ∀ j : ℕ, ∀ s : R, f j * s * z = 0)
    (fun _ _ ↦ by simp)
    (fun ha hb j s ↦ by simp [mul_add, ha j s, hb j s])
    (fun ha j s ↦ by simp [mul_neg, ha j s])
    (fun {a z} hz j s ↦ by
      have : f j * s * (a * z) = f j * (s * a) * z := by simp only [mul_assoc]
      rw [this, hz j (s * a)])
    (fun hz j s ↦ by rw [← mul_assoc, hz j s, zero_mul])
    h0 hw

private theorem forall_mul_left_of_twoSidedIdeal_span_zero {e₀ : R}
    {f : ℕ → R} (h0 : ∀ i : ℕ, ∀ s : R, e₀ * s * f i = 0)
    {w : R} (hw : w ∈ TwoSidedIdeal.span ({e₀} : Set R)) :
    ∀ i : ℕ, ∀ s : R, w * s * f i = 0 :=
  mem_of_twoSidedIdeal_span_singleton (fun z ↦ ∀ i : ℕ, ∀ s : R, z * s * f i = 0)
    (fun _ _ ↦ by simp)
    (fun ha hb i s ↦ by simp [add_mul, ha i s, hb i s])
    (fun ha i s ↦ by simp [neg_mul, ha i s])
    (fun {a z} hz i s ↦ by
      have : (a * z) * s * f i = a * (z * s * f i) := by simp only [mul_assoc]
      rw [this, hz i s, mul_zero])
    (fun {z b} hz i s ↦ by
      have : (z * b) * s * f i = z * (b * s) * f i := by simp only [mul_assoc]
      rw [this, hz i (b * s)])
    h0 hw

private theorem leftIdempotentReflexive_twisted_vanish
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R))
    (hR : Ring.IsLeftIdempotentReflexive R) {e f p : ℕ → R} (he0 : IsIdempotentElem (e 0))
    (he_mem : ∀ n : ℕ, e n ∈ TwoSidedIdeal.span ({e 0} : Set R))
    (hef : ∀ b : R, ∀ m : ℕ,
      (∑ ij ∈ Finset.antidiagonal m, e ij.1 * (σ^[ij.1]) (b * f ij.2)) = 0)
    (k : ℕ) :
    (∑ ij ∈ Finset.antidiagonal k,
      (∑ ab ∈ Finset.antidiagonal ij.1, f ab.1 * (σ^[ab.1]) (p ab.2)) *
        (σ^[ij.1]) (e ij.2)) = 0 := by
  have hf_e0 : ∀ j : ℕ, ∀ s : R, f j * s * e 0 = 0 :=
    leftIdempotentReflexive_coeff_step hR he0 hef
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun ab _ ↦ ?_
  exact forall_mul_right_of_twoSidedIdeal_span_zero hf_e0
    (iterate_mem_twoSidedIdeal_span_of_image_subset (hσ (e 0) he0) (he_mem ij.2) ij.1)
    ab.1 ((σ^[ab.1]) (p ab.2))

private theorem rightIdempotentReflexive_twisted_vanish
    (hσ : IsSigmaCompatible σ) (hR : Ring.IsRightIdempotentReflexive R)
    {e f p : ℕ → R} (he0 : IsIdempotentElem (e 0))
    (he_mem : ∀ n : ℕ, e n ∈ TwoSidedIdeal.span ({e 0} : Set R))
    (hfe : ∀ b : R, ∀ m : ℕ,
      (∑ ij ∈ Finset.antidiagonal m, f ij.1 * (σ^[ij.1]) (b * e ij.2)) = 0)
    (k : ℕ) :
    (∑ ij ∈ Finset.antidiagonal k,
      (∑ ab ∈ Finset.antidiagonal ij.1, e ab.1 * (σ^[ab.1]) (p ab.2)) *
        (σ^[ij.1]) (f ij.2)) = 0 := by
  have he0_f : ∀ i : ℕ, ∀ s : R, e 0 * s * f i = 0 :=
    rightIdempotentReflexive_coeff_step hσ hR he0 hfe
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  refine (hσ.mul_iterate_eq_zero_iff ij.1 _ (f ij.2)).mp ?_
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun ab _ ↦
    forall_mul_left_of_twoSidedIdeal_span_zero he0_f (he_mem ab.1) ij.2 ((σ^[ab.1]) (p ab.2))

private theorem skewPoly_coeff_mul_C_mul_eq_zero {u v : SkewPoly σ}
    (h : ∀ p : SkewPoly σ, u * p * v = 0) (b : R) (m : ℕ) :
    (∑ ij ∈ Finset.antidiagonal m, u.coeff ij.1 * (σ^[ij.1]) (b * v.coeff ij.2)) = 0 := by
  have hm := congrArg (fun q : SkewPoly σ ↦ q.coeff m) (h (TauCeti.OreExtension.C b))
  rw [TauCeti.OreExtension.coeff_mul_zero_derivation, TauCeti.OreExtension.coeff_zero] at hm
  refine (Finset.sum_congr rfl fun ij _ ↦ ?_).symm.trans hm
  rw [coeff_skewPoly_mul_C, mul_assoc, iterate_map_mul]
  rfl

private theorem skewPowerSeries_coeff_mul_C_mul_eq_zero {u v : UnivariateSkewPowerSeries σ}
    (h : ∀ p : UnivariateSkewPowerSeries σ, u * p * v = 0) (b : R) (m : ℕ) :
    (∑ ij ∈ Finset.antidiagonal m, u.coeff ij.1 * (σ^[ij.1]) (b * v.coeff ij.2)) = 0 := by
  have hm :=
    congrArg (fun q : UnivariateSkewPowerSeries σ ↦ q.coeff m) (h (UnivariateSkewPowerSeries.C b))
  rw [UnivariateSkewPowerSeries.coeff_mul, UnivariateSkewPowerSeries.coeff_zero] at hm
  refine (Finset.sum_congr rfl fun ij _ ↦ ?_).symm.trans hm
  rw [UnivariateSkewPowerSeries.coeff_mul_C, mul_assoc, iterate_map_mul]

end Helpers

/-! ### 2. Proposition 2.1 (lines 79–93) -/

section Proposition21

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- **Proposition 2.1(1) for `SkewPoly σ`** (`arXiv:1503.03461v3`, lines 79–91):
if `σ(R e) ⊆ R e` for every idempotent `e ∈ Id(R)` and `R` is left idempotent reflexive, then
`R[x; σ]` is left idempotent reflexive. -/
theorem isLeftIdempotentReflexive_skewPoly_of_image_span_singleton_subset
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R))
    (hR : Ring.IsLeftIdempotentReflexive R) :
    Ring.IsLeftIdempotentReflexive (SkewPoly σ) := by
  refine ⟨fun {f e} he hef p ↦ TauCeti.OreExtension.ext fun k ↦ ?_⟩
  have he0 : IsIdempotentElem (e.coeff 0) := by
    have h0 := congrArg (fun q : SkewPoly σ ↦ q.coeff 0) he.eq
    rwa [PaperLib.OreExtension.coeff_mul_zero_derivation_zero] at h0
  rw [TauCeti.OreExtension.coeff_mul_zero_derivation, TauCeti.OreExtension.coeff_zero]
  simp only [TauCeti.OreExtension.coeff_mul_zero_derivation]
  exact leftIdempotentReflexive_twisted_vanish hσ hR he0
    (skewPoly_coeff_mem_twoSidedIdeal_span_coeff_zero he (hσ (e.coeff 0) he0))
    (skewPoly_coeff_mul_C_mul_eq_zero hef) k

/-- **Proposition 2.1(1) for `UnivariateSkewPowerSeries σ`** (`arXiv:1503.03461v3`,
lines 79–91): if `σ(R e) ⊆ R e` for every idempotent `e ∈ Id(R)` and `R` is left idempotent
reflexive, then `R⟦x; σ⟧` is left idempotent reflexive. -/
theorem isLeftIdempotentReflexive_skewPowerSeries_of_image_span_singleton_subset
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R))
    (hR : Ring.IsLeftIdempotentReflexive R) :
    Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ) := by
  refine ⟨fun {f e} he hef p ↦ UnivariateSkewPowerSeries.ext fun k ↦ ?_⟩
  have he0 : IsIdempotentElem (e.coeff 0) := by
    have h0 := congrArg (fun q : UnivariateSkewPowerSeries σ ↦ q.coeff 0) he.eq
    rwa [UnivariateSkewPowerSeries.coeff_mul_zero] at h0
  rw [UnivariateSkewPowerSeries.coeff_mul, UnivariateSkewPowerSeries.coeff_zero]
  simp only [UnivariateSkewPowerSeries.coeff_mul]
  exact leftIdempotentReflexive_twisted_vanish hσ hR he0
    (skewPowerSeries_coeff_mem_twoSidedIdeal_span_coeff_zero he (hσ (e.coeff 0) he0))
    (skewPowerSeries_coeff_mul_C_mul_eq_zero hef) k

/-- **Proposition 2.1(2) for `SkewPoly σ`** (`arXiv:1503.03461v3`,
lines 81 & 92): if `σ(R e) ⊆ R e` for every idempotent `e ∈ Id(R)` and `R[x; σ]` is right
idempotent reflexive, then `R` is right idempotent reflexive. -/
theorem isRightIdempotentReflexive_of_skewPoly
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R))
    (hPoly : Ring.IsRightIdempotentReflexive (SkewPoly σ)) :
    Ring.IsRightIdempotentReflexive R := by
  refine ⟨fun {a e} he hae y ↦ ?_⟩
  have hlift := skewPoly_C_sandwich_eq_zero (σ := σ) fun k x ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (iterate_mem_span_singleton_of_image_subset σ (hσ e he) k)
    rw [← hr, ← mul_assoc, mul_assoc a]
    exact hae (x * r)
  have h0 := congrArg (fun q : SkewPoly σ ↦ q.coeff 0)
    (hPoly.mul_eq_zero_of_forall_mul_idempotent_eq_zero
      (isIdempotentElem_skewPoly_C he) hlift (TauCeti.OreExtension.C y))
  simpa only [PaperLib.OreExtension.coeff_mul_zero_derivation_zero, TauCeti.OreExtension.coeff_C,
    ↓reduceIte, TauCeti.OreExtension.coeff_zero] using h0

/-- **Proposition 2.1(2) for `UnivariateSkewPowerSeries σ`** (`arXiv:1503.03461v3`,
lines 81 & 92): if `σ(R e) ⊆ R e` for every idempotent `e ∈ Id(R)` and `R⟦x; σ⟧` is right
idempotent reflexive, then `R` is right idempotent reflexive. -/
theorem isRightIdempotentReflexive_of_skewPowerSeries
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R))
    (hPS : Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ)) :
    Ring.IsRightIdempotentReflexive R := by
  refine ⟨fun {a e} he hae y ↦ ?_⟩
  have hlift := skewPowerSeries_C_sandwich_eq_zero (σ := σ) fun k x ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (iterate_mem_span_singleton_of_image_subset σ (hσ e he) k)
    rw [← hr, ← mul_assoc, mul_assoc a]
    exact hae (x * r)
  have h0 := congrArg (fun q : UnivariateSkewPowerSeries σ ↦ q.coeff 0)
    (hPS.mul_eq_zero_of_forall_mul_idempotent_eq_zero
      (isIdempotentElem_skewPowerSeries_C he) hlift (UnivariateSkewPowerSeries.C y))
  simpa only [UnivariateSkewPowerSeries.coeff_mul_zero, UnivariateSkewPowerSeries.coeff_C_zero,
    UnivariateSkewPowerSeries.coeff_zero] using h0

/-- **Proposition 2.1** (`arXiv:1503.03461v3`, lines 79–93):
combined statement of parts `(1)` and `(2)` for a ring endomorphism `σ : R →+* R` satisfying
`σ(R e) ⊆ R e` for every idempotent `e ∈ Id(R)`. -/
theorem proposition_2_1
    (hσ : ∀ e : R, IsIdempotentElem e →
      σ '' (Ideal.span ({e} : Set R) : Set R) ⊆ Ideal.span ({e} : Set R)) :
    (Ring.IsLeftIdempotentReflexive R →
      Ring.IsLeftIdempotentReflexive (SkewPoly σ) ∧
        Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ)) ∧
    ((Ring.IsRightIdempotentReflexive (SkewPoly σ) ∨
      Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ)) →
        Ring.IsRightIdempotentReflexive R) :=
  ⟨fun hL ↦ ⟨isLeftIdempotentReflexive_skewPoly_of_image_span_singleton_subset hσ hL,
      isLeftIdempotentReflexive_skewPowerSeries_of_image_span_singleton_subset hσ hL⟩,
   fun hR ↦ hR.elim (isRightIdempotentReflexive_of_skewPoly hσ)
      (isRightIdempotentReflexive_of_skewPowerSeries hσ)⟩

end Proposition21

/-! ### 3. Proposition 2.2 (lines 96–110) -/

section Proposition22

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- **Proposition 2.2(1) for `SkewPoly σ`** (`arXiv:1503.03461v3`, lines 96–108):
if `R` is `σ`-compatible and right idempotent reflexive, then `R[x; σ]` is right idempotent
reflexive. -/
theorem isRightIdempotentReflexive_skewPoly_of_isSigmaCompatible
    (hσ : IsSigmaCompatible σ) (hR : Ring.IsRightIdempotentReflexive R) :
    Ring.IsRightIdempotentReflexive (SkewPoly σ) := by
  refine ⟨fun {f e} he hfe p ↦ TauCeti.OreExtension.ext fun k ↦ ?_⟩
  have he0 : IsIdempotentElem (e.coeff 0) := by
    have h0 := congrArg (fun q : SkewPoly σ ↦ q.coeff 0) he.eq
    rwa [PaperLib.OreExtension.coeff_mul_zero_derivation_zero] at h0
  rw [TauCeti.OreExtension.coeff_mul_zero_derivation, TauCeti.OreExtension.coeff_zero]
  simp only [TauCeti.OreExtension.coeff_mul_zero_derivation]
  exact rightIdempotentReflexive_twisted_vanish hσ hR he0
    (skewPoly_coeff_mem_twoSidedIdeal_span_coeff_zero he (hσ.image_span_singleton_subset he0))
    (skewPoly_coeff_mul_C_mul_eq_zero hfe) k

/-- **Proposition 2.2(1) for `UnivariateSkewPowerSeries σ`** (`arXiv:1503.03461v3`,
lines 96–108): if `R` is `σ`-compatible and right idempotent reflexive, then `R⟦x; σ⟧` is right
idempotent reflexive. -/
theorem isRightIdempotentReflexive_skewPowerSeries_of_isSigmaCompatible
    (hσ : IsSigmaCompatible σ) (hR : Ring.IsRightIdempotentReflexive R) :
    Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ) := by
  refine ⟨fun {f e} he hfe p ↦ UnivariateSkewPowerSeries.ext fun k ↦ ?_⟩
  have he0 : IsIdempotentElem (e.coeff 0) := by
    have h0 := congrArg (fun q : UnivariateSkewPowerSeries σ ↦ q.coeff 0) he.eq
    rwa [UnivariateSkewPowerSeries.coeff_mul_zero] at h0
  rw [UnivariateSkewPowerSeries.coeff_mul, UnivariateSkewPowerSeries.coeff_zero]
  simp only [UnivariateSkewPowerSeries.coeff_mul]
  exact rightIdempotentReflexive_twisted_vanish hσ hR he0
    (skewPowerSeries_coeff_mem_twoSidedIdeal_span_coeff_zero he
      (hσ.image_span_singleton_subset he0))
    (skewPowerSeries_coeff_mul_C_mul_eq_zero hfe) k

/-- **Proposition 2.2(2) for `SkewPoly σ`** (`arXiv:1503.03461v3`,
lines 98 & 109): if `R` is `σ`-compatible and `R[x; σ]` is left idempotent reflexive, then `R` is
left idempotent reflexive. -/
theorem isLeftIdempotentReflexive_of_skewPoly_of_isSigmaCompatible
    (hσ : IsSigmaCompatible σ) (hPoly : Ring.IsLeftIdempotentReflexive (SkewPoly σ)) :
    Ring.IsLeftIdempotentReflexive R := by
  refine ⟨fun {a e} he hea y ↦ ?_⟩
  have hlift := skewPoly_C_sandwich_eq_zero (σ := σ) fun k x ↦
    (hσ.mul_iterate_eq_zero_iff k (e * x) a).mp (hea x)
  have h0 := congrArg (fun q : SkewPoly σ ↦ q.coeff 0)
    (hPoly.mul_idempotent_eq_zero_of_forall_mul_eq_zero
      (isIdempotentElem_skewPoly_C he) hlift (TauCeti.OreExtension.C y))
  simpa only [PaperLib.OreExtension.coeff_mul_zero_derivation_zero, TauCeti.OreExtension.coeff_C,
    ↓reduceIte, TauCeti.OreExtension.coeff_zero] using h0

/-- **Proposition 2.2(2) for `UnivariateSkewPowerSeries σ`** (`arXiv:1503.03461v3`,
lines 98 & 109): if `R` is `σ`-compatible and `R⟦x; σ⟧` is left idempotent reflexive, then `R` is
left idempotent reflexive. -/
theorem isLeftIdempotentReflexive_of_skewPowerSeries_of_isSigmaCompatible
    (hσ :
        IsSigmaCompatible σ) (hPS : Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ)) :
    Ring.IsLeftIdempotentReflexive R := by
  refine ⟨fun {a e} he hea y ↦ ?_⟩
  have hlift := skewPowerSeries_C_sandwich_eq_zero (σ := σ) fun k x ↦
    (hσ.mul_iterate_eq_zero_iff k (e * x) a).mp (hea x)
  have h0 := congrArg (fun q : UnivariateSkewPowerSeries σ ↦ q.coeff 0)
    (hPS.mul_idempotent_eq_zero_of_forall_mul_eq_zero
      (isIdempotentElem_skewPowerSeries_C he) hlift (UnivariateSkewPowerSeries.C y))
  simpa only [UnivariateSkewPowerSeries.coeff_mul_zero, UnivariateSkewPowerSeries.coeff_C_zero,
    UnivariateSkewPowerSeries.coeff_zero] using h0

/-- **Proposition 2.2** (`arXiv:1503.03461v3`, lines 96–110):
combined statement of parts `(1)` and `(2)` for a `σ`-compatible endomorphism `σ : R →+* R`. -/
theorem proposition_2_2 (hσ : IsSigmaCompatible σ) :
    (Ring.IsRightIdempotentReflexive R →
      Ring.IsRightIdempotentReflexive (SkewPoly σ) ∧
        Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ)) ∧
    ((Ring.IsLeftIdempotentReflexive (SkewPoly σ) ∨
      Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ)) →
        Ring.IsLeftIdempotentReflexive R) :=
  ⟨fun hR ↦ ⟨isRightIdempotentReflexive_skewPoly_of_isSigmaCompatible hσ hR,
      isRightIdempotentReflexive_skewPowerSeries_of_isSigmaCompatible hσ hR⟩,
   fun hL ↦ hL.elim (isLeftIdempotentReflexive_of_skewPoly_of_isSigmaCompatible hσ)
      (isLeftIdempotentReflexive_of_skewPowerSeries_of_isSigmaCompatible hσ)⟩

end Proposition22

/-! ### 4. Theorem 2.3 (lines 112–119) and Kwak–Lee (2013, Theorem 3.1) -/

section Theorem23

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- **Theorem 2.3(1)** (line 113): right idempotent reflexivity for `R[x; σ]`. -/
theorem isRightIdempotentReflexive_skewPoly_iff (hσ : IsSigmaCompatible σ) :
    Ring.IsRightIdempotentReflexive R ↔ Ring.IsRightIdempotentReflexive (SkewPoly σ) :=
  ⟨isRightIdempotentReflexive_skewPoly_of_isSigmaCompatible hσ,
   isRightIdempotentReflexive_of_skewPoly fun _ he ↦ hσ.image_span_singleton_subset he⟩

/-- **Theorem 2.3(1)** (line 113): right idempotent reflexivity for `R⟦x; σ⟧`. -/
theorem isRightIdempotentReflexive_skewPowerSeries_iff (hσ : IsSigmaCompatible σ) :
    Ring.IsRightIdempotentReflexive R ↔
        Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ) :=
  ⟨isRightIdempotentReflexive_skewPowerSeries_of_isSigmaCompatible hσ,
   isRightIdempotentReflexive_of_skewPowerSeries fun _ he ↦ hσ.image_span_singleton_subset he⟩

/-- **Theorem 2.3(2)** (line 114): left idempotent reflexivity for `R[x; σ]`. -/
theorem isLeftIdempotentReflexive_skewPoly_iff (hσ : IsSigmaCompatible σ) :
    Ring.IsLeftIdempotentReflexive R ↔ Ring.IsLeftIdempotentReflexive (SkewPoly σ) :=
  ⟨isLeftIdempotentReflexive_skewPoly_of_image_span_singleton_subset
     fun _ he ↦ hσ.image_span_singleton_subset he,
   isLeftIdempotentReflexive_of_skewPoly_of_isSigmaCompatible hσ⟩

/-- **Theorem 2.3(2)** (line 114): left idempotent reflexivity for `R⟦x; σ⟧`. -/
theorem isLeftIdempotentReflexive_skewPowerSeries_iff (hσ : IsSigmaCompatible σ) :
    Ring.IsLeftIdempotentReflexive R ↔
        Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ) :=
  ⟨isLeftIdempotentReflexive_skewPowerSeries_of_image_span_singleton_subset
     fun _ he ↦ hσ.image_span_singleton_subset he,
   isLeftIdempotentReflexive_of_skewPowerSeries_of_isSigmaCompatible hσ⟩

/-- **Theorem 2.3(3)** (line 115): idempotent reflexivity for `R[x; σ]`. -/
theorem isIdempotentReflexive_skewPoly_iff (hσ : IsSigmaCompatible σ) :
    Ring.IsIdempotentReflexive R ↔ Ring.IsIdempotentReflexive (SkewPoly σ) := by
  rw [Ring.isIdempotentReflexive_iff, Ring.isIdempotentReflexive_iff,
    isLeftIdempotentReflexive_skewPoly_iff hσ, isRightIdempotentReflexive_skewPoly_iff hσ]

/-- **Theorem 2.3(3)** (line 115): idempotent reflexivity for `R⟦x; σ⟧`. -/
theorem isIdempotentReflexive_skewPowerSeries_iff (hσ : IsSigmaCompatible σ) :
    Ring.IsIdempotentReflexive R ↔ Ring.IsIdempotentReflexive (UnivariateSkewPowerSeries σ) := by
  rw [Ring.isIdempotentReflexive_iff, Ring.isIdempotentReflexive_iff,
    isLeftIdempotentReflexive_skewPowerSeries_iff hσ,
    isRightIdempotentReflexive_skewPowerSeries_iff hσ]

/-- **Theorem 2.3** (`arXiv:1503.03461v3`, lines 112–119):
if `R` is `σ`-compatible, then right, left, and two-sided idempotent reflexivity each transfer
equivalently between `R`, `R[x; σ]`, and `R⟦x; σ⟧`. -/
theorem theorem_2_3 (hσ : IsSigmaCompatible σ) :
    ((Ring.IsRightIdempotentReflexive R ↔ Ring.IsRightIdempotentReflexive (SkewPoly σ)) ∧
      (Ring.IsRightIdempotentReflexive R ↔
        Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ))) ∧
    ((Ring.IsLeftIdempotentReflexive R ↔ Ring.IsLeftIdempotentReflexive (SkewPoly σ)) ∧
      (Ring.IsLeftIdempotentReflexive R ↔
        Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ))) ∧
    ((Ring.IsIdempotentReflexive R ↔ Ring.IsIdempotentReflexive (SkewPoly σ)) ∧
      (Ring.IsIdempotentReflexive R ↔ Ring.IsIdempotentReflexive (UnivariateSkewPowerSeries σ))) :=
  ⟨⟨isRightIdempotentReflexive_skewPoly_iff hσ, isRightIdempotentReflexive_skewPowerSeries_iff hσ⟩,
   ⟨isLeftIdempotentReflexive_skewPoly_iff hσ, isLeftIdempotentReflexive_skewPowerSeries_iff hσ⟩,
   ⟨isIdempotentReflexive_skewPoly_iff hσ, isIdempotentReflexive_skewPowerSeries_iff hσ⟩⟩

end Theorem23

/-- **Kwak–Lee (2013, Theorem 3.1)** (`arXiv:1503.03461v3`, Section 2, line 77):
specializing Theorem 2.3(3) to `σ = RingHom.id R` yields that a ring `R` is idempotent reflexive
iff `Polynomial R` is idempotent reflexive iff `PowerSeries R` is idempotent reflexive. -/
theorem isIdempotentReflexive_iff_polynomial_and_powerSeries (R : Type*) [Ring R] :
    (Ring.IsIdempotentReflexive R ↔ Ring.IsIdempotentReflexive (Polynomial R)) ∧
      (Ring.IsIdempotentReflexive R ↔ Ring.IsIdempotentReflexive (PowerSeries R)) :=
  ⟨(isIdempotentReflexive_skewPoly_iff (isSigmaCompatible_id (R := R))).trans
     (PaperLib.OreExtension.ringEquivPolynomial (R := R)).isIdempotentReflexive_iff,
   (isIdempotentReflexive_skewPowerSeries_iff (isSigmaCompatible_id (R := R))).trans
     (UnivariateSkewPowerSeries.ringEquivPowerSeries R).isIdempotentReflexive_iff⟩

/-! ### 5. Corollary 2.6 (lines 154–161) -/

section Corollary26

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- **Corollary 2.6(1)** (line 155): left `σ`-idempotent reflexivity lift. -/
theorem IsLeftSigmaIdempotentReflexive.isLeftIdempotentReflexive_skew
    (h : IsLeftSigmaIdempotentReflexive σ) :
    Ring.IsLeftIdempotentReflexive (SkewPoly σ) ∧
      Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ) := by
  obtain ⟨hL, hCompat⟩ := isLeftSigmaIdempotentReflexive_iff.mp h
  exact ⟨isLeftIdempotentReflexive_skewPoly_of_image_span_singleton_subset
      (fun _ he ↦ hCompat.image_span_singleton_subset he) hL,
    isLeftIdempotentReflexive_skewPowerSeries_of_image_span_singleton_subset
      (fun _ he ↦ hCompat.image_span_singleton_subset he) hL⟩

/-- **Corollary 2.6(2)** (line 156): right `σ`-idempotent reflexivity lift. -/
theorem IsRightSigmaIdempotentReflexive.isRightIdempotentReflexive_skew
    (h : IsRightSigmaIdempotentReflexive σ) :
    Ring.IsRightIdempotentReflexive (SkewPoly σ) ∧
      Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ) := by
  obtain ⟨hR, hCompat⟩ := isRightSigmaIdempotentReflexive_iff.mp h
  exact ⟨isRightIdempotentReflexive_skewPoly_of_isSigmaCompatible hCompat hR,
    isRightIdempotentReflexive_skewPowerSeries_of_isSigmaCompatible hCompat hR⟩

/-- **Corollary 2.6(3)** (line 157): `σ`-idempotent reflexivity lift. -/
theorem IsSigmaIdempotentReflexive.isIdempotentReflexive_skew
    (h : IsSigmaIdempotentReflexive σ) :
    Ring.IsIdempotentReflexive (SkewPoly σ) ∧
      Ring.IsIdempotentReflexive (UnivariateSkewPowerSeries σ) := by
  obtain ⟨hR, hL⟩ := (isSigmaIdempotentReflexive_def σ).mp h
  obtain ⟨hLP, hLPS⟩ := hL.isLeftIdempotentReflexive_skew
  obtain ⟨hRP, hRPS⟩ := hR.isRightIdempotentReflexive_skew
  exact ⟨Ring.isIdempotentReflexive_iff.mpr ⟨hLP, hRP⟩,
    Ring.isIdempotentReflexive_iff.mpr ⟨hLPS, hRPS⟩⟩

/-- **Corollary 2.6** (lines 154–161): combined parts `(1)`, `(2)`, `(3)`. -/
theorem corollary_2_6 :
    (IsLeftSigmaIdempotentReflexive σ →
      Ring.IsLeftIdempotentReflexive (SkewPoly σ) ∧
        Ring.IsLeftIdempotentReflexive (UnivariateSkewPowerSeries σ)) ∧
    (IsRightSigmaIdempotentReflexive σ →
      Ring.IsRightIdempotentReflexive (SkewPoly σ) ∧
        Ring.IsRightIdempotentReflexive (UnivariateSkewPowerSeries σ)) ∧
    (IsSigmaIdempotentReflexive σ →
      Ring.IsIdempotentReflexive (SkewPoly σ) ∧
        Ring.IsIdempotentReflexive (UnivariateSkewPowerSeries σ)) :=
  ⟨fun h ↦ h.isLeftIdempotentReflexive_skew,
   fun h ↦ h.isRightIdempotentReflexive_skew,
   fun h ↦ h.isIdempotentReflexive_skew⟩

end Corollary26

end Papers.arxiv_1503_03461
