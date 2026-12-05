module

public import Papers.arxiv_1512_05694.ClosedIdeals

/-!
# Quotient Classification of Compact Metric Rings Containing `ℕ+` Densely

Formalization of the quotient theorem (`Ω_A ≃+* Ω / αΩ`) and the classification of compact metric
topological commutative rings and semirings containing `ℕ+` densely as quotients of the polyadic
integers, together with precision bridges for `ℕ`/`ℕ+` norms and completions and concrete
instantiations on `PolyadicIntegers` and `ℤ_[p]`.

## Main declarations

* `Papers.arxiv_1512_05694.IsNatArithNorm`, `Papers.arxiv_1512_05694.isNatArithNorm_def`,
  `Papers.arxiv_1512_05694.isNatArithNorm_generalizedPolyadicNorm`,
  `Papers.arxiv_1512_05694.isArithNorm_iff_four_axioms`: arithmetic norms on `ℕ` and negation
  invariance on `ℤ`.
* `Papers.arxiv_1512_05694.PolyadicPrePNat`, `Papers.arxiv_1512_05694.PolyadicPrePNat.toPreInt`,
  `Papers.arxiv_1512_05694.polyadicPrePNatCompletionIsometryEquiv`: `ℕ+` metric space and
  completion isometry.
* `Papers.arxiv_1512_05694.RingCongr`, `Papers.arxiv_1512_05694.ringCongr_iff`,
  `Papers.arxiv_1512_05694.tendsto_iff_forall_ringCongr`,
  `Papers.arxiv_1512_05694.compactRingMetricSpace`,
  `Papers.arxiv_1512_05694.compactRingMetricSpace_toUniformSpace_eq`,
  `Papers.arxiv_1512_05694.compactRingMetricSpace_toTopologicalSpace_eq`: congruence and
  `compactRingDist` metric.
* `Papers.arxiv_1512_05694.polyadicInterIdeal`,
  `Papers.arxiv_1512_05694.isClosed_polyadicInterIdeal`,
  `Papers.arxiv_1512_05694.polyadicIdealGen`, `Papers.arxiv_1512_05694.span_polyadicIdealGen`,
  `Papers.arxiv_1512_05694.isPrincipal_polyadicInterIdeal`: principality of
  `⋂ a ∈ A, a * PolyadicIntegers`.
* `Papers.arxiv_1512_05694.tendsto_generalizedPolyadicNorm_zero_of_factorial`,
  `Papers.arxiv_1512_05694.cauchySeq_preInt_of_factorial`,
  `Papers.arxiv_1512_05694.polyadicToGeneralizedHom`,
  `Papers.arxiv_1512_05694.tendsto_pnat_generalized_of_tendsto_polyadic`,
  `Papers.arxiv_1512_05694.surjective_polyadicToGeneralizedHom`,
  `Papers.arxiv_1512_05694.ker_polyadicToGeneralizedHom`: Cauchy/limit transfer and canonical
  projection `PolyadicIntegers →+* Ω_A`.
* `Papers.arxiv_1512_05694.generalizedPolyadicIntRingEquivQuotient`,
  `Papers.arxiv_1512_05694.isHomeomorph_generalizedPolyadicIntRingEquivQuotient`,
  `Papers.arxiv_1512_05694.generalizedPolyadicIntRingEquivOfCofinal`,
  `Papers.arxiv_1512_05694.isHomeomorph_generalizedPolyadicIntRingEquivOfCofinal`: quotient
  isomorphism `Ω_A ≃+* PolyadicIntegers ⧸ Ideal.span {polyadicIdealGen A}` and `B`-independence.
* `Papers.arxiv_1512_05694.compactRingEquivGeneralizedPolyadicInt`,
  `Papers.arxiv_1512_05694.isHomeomorph_compactRingEquivGeneralizedPolyadicInt`,
  `Papers.arxiv_1512_05694.compactRingEquivPolyadicQuotient`,
  `Papers.arxiv_1512_05694.isHomeomorph_compactRingEquivPolyadicQuotient`,
  `Papers.arxiv_1512_05694.exists_polyadicQuotient_ringEquiv_of_commSemiring`: compact
  ring/semiring classification.
* `Papers.arxiv_1512_05694.minIdealGenSet_polyadicIntegers`,
  `Papers.arxiv_1512_05694.polyadicIdealGen_univ`,
  `Papers.arxiv_1512_05694.injective_pnatCast_padicInt`,
  `Papers.arxiv_1512_05694.denseRange_pnatCast_padicInt`,
  `Papers.arxiv_1512_05694.minIdealGenSet_padicInt`,
  `Papers.arxiv_1512_05694.padicIntRingEquivPolyadicQuotient`,
  `Papers.arxiv_1512_05694.isHomeomorph_padicIntRingEquivPolyadicQuotient`: `PolyadicIntegers` and
  `ℤ_[p]`.

## Source correspondence

`arXiv:1512.05694v1` (`main.tex`, lines 100–259):

* Lines 100–101: `Papers.arxiv_1512_05694.compactRingEquivPolyadicQuotient`,
  `Papers.arxiv_1512_05694.exists_polyadicQuotient_ringEquiv_of_commSemiring`.
* Lines 103–107: `Papers.arxiv_1512_05694.IsNatArithNorm`,
  `Papers.arxiv_1512_05694.isArithNorm_iff_four_axioms`.
* Lines 118–123: `Papers.arxiv_1512_05694.PolyadicPrePNat`,
  `Papers.arxiv_1512_05694.polyadicPrePNatCompletionIsometryEquiv`.
* Lines 183–196: `Papers.arxiv_1512_05694.RingCongr`,
  `Papers.arxiv_1512_05694.tendsto_iff_forall_ringCongr`,
  `Papers.arxiv_1512_05694.compactRingMetricSpace`,
  `Papers.arxiv_1512_05694.compactRingMetricSpace_toUniformSpace_eq`.
* Line 249: `Papers.arxiv_1512_05694.polyadicInterIdeal`,
  `Papers.arxiv_1512_05694.polyadicIdealGen`.
* Lines 251–258: `Papers.arxiv_1512_05694.tendsto_generalizedPolyadicNorm_zero_of_factorial`,
  `Papers.arxiv_1512_05694.cauchySeq_preInt_of_factorial`,
  `Papers.arxiv_1512_05694.polyadicToGeneralizedHom`,
  `Papers.arxiv_1512_05694.ker_polyadicToGeneralizedHom`,
  `Papers.arxiv_1512_05694.generalizedPolyadicIntRingEquivQuotient`,
  `Papers.arxiv_1512_05694.isHomeomorph_generalizedPolyadicIntRingEquivQuotient`.
-/

public section

namespace Papers.arxiv_1512_05694

private lemma coe_polyadicPreInt_eq_intCast {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B}
    (c : PolyadicPreInt A B hA hAinf hB) :
    (c : GeneralizedPolyadicInt A B hA hAinf hB) =
      (c.toInt : GeneralizedPolyadicInt A B hA hAinf hB) := by
  rw [← map_intCast (UniformSpace.Completion.coeRingHom :
    PolyadicPreInt A B hA hAinf hB →+* GeneralizedPolyadicInt A B hA hAinf hB) c.toInt]
  rfl

private lemma intCast_generalizedPolyadicInt_eq_coe {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B} (k : ℤ) :
    (k : GeneralizedPolyadicInt A B hA hAinf hB) =
      ((⟨k⟩ : PolyadicPreInt A B hA hAinf hB) : GeneralizedPolyadicInt A B hA hAinf hB) :=
  (coe_polyadicPreInt_eq_intCast ⟨k⟩).symm

private lemma natCast_generalizedPolyadicInt_eq_coe {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B} (n : ℕ) :
    (n : GeneralizedPolyadicInt A B hA hAinf hB) =
      ((⟨(n : ℤ)⟩ : PolyadicPreInt A B hA hAinf hB) : GeneralizedPolyadicInt A B hA hAinf hB) := by
  simpa only [Int.cast_natCast] using intCast_generalizedPolyadicInt_eq_coe (n : ℤ)

private lemma natCast_mul_coe_preInt {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B}
    (m : ℕ+) (c : PolyadicPreInt A B hA hAinf hB) :
    ((m : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) *
        (c : GeneralizedPolyadicInt A B hA hAinf hB) =
      ((⟨(m : ℤ) * c.toInt⟩ : PolyadicPreInt A B hA hAinf hB) :
        GeneralizedPolyadicInt A B hA hAinf hB) := by
  rw [coe_polyadicPreInt_eq_intCast, ← Int.cast_natCast, ← Int.cast_mul,
    intCast_generalizedPolyadicInt_eq_coe]

private lemma dist_coe_preInt_intCast {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B} (a b : ℤ) :
    dist ((⟨a⟩ : PolyadicPreInt A B hA hAinf hB) : GeneralizedPolyadicInt A B hA hAinf hB)
      (b : GeneralizedPolyadicInt A B hA hAinf hB) = generalizedPolyadicNorm B (a - b) := by
  rw [intCast_generalizedPolyadicInt_eq_coe b, UniformSpace.Completion.dist_eq,
    PolyadicPreInt.dist_eq]

private lemma isHomeomorph_ringEquiv_symm {R S : Type*} [Ring R] [Ring S]
    [TopologicalSpace R] [TopologicalSpace S] (e : R ≃+* S) (he : IsHomeomorph e) :
    IsHomeomorph e.symm := by
  let h : R ≃ₜ S := he.homeomorph e
  rw [show (e.symm : S → R) = h.symm from funext fun y ↦
    e.injective ((e.apply_symm_apply y).trans (h.apply_symm_apply y).symm)]
  exact h.symm.isHomeomorph

private lemma isHomeomorph_ringEquiv_of_continuous_symm {R S : Type*} [Ring R] [Ring S]
    [TopologicalSpace R] [TopologicalSpace S] [T2Space R] [CompactSpace S]
    (e : R ≃+* S) (hcont : Continuous e.symm) : IsHomeomorph e := by
  let h : S ≃ₜ R := @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ e.symm.toEquiv hcont
  rw [show (e : R → S) = h.symm from funext fun x ↦
    e.symm.injective ((e.symm.apply_symm_apply x).trans (h.apply_symm_apply x).symm)]
  exact h.symm.isHomeomorph

/-! ### Precision bridges for arithmetic norms, `ℕ+` completion, congruence, and metric topology -/

/-- An arithmetic norm on `ℕ` is a nonnegative subadditive function `f : ℕ → ℝ` vanishing only at
`0` and satisfying `f (a * b) ≤ f b`. -/
@[expose] def IsNatArithNorm (f : ℕ → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧ (∀ a, f a = 0 ↔ a = 0) ∧
    (∀ a b, f (a + b) ≤ f a + f b) ∧ (∀ a b, f (a * b) ≤ f b)

/-- Unfolding lemma for `IsNatArithNorm`. -/
theorem isNatArithNorm_def {f : ℕ → ℝ} :
    IsNatArithNorm f ↔
      (∀ a, 0 ≤ f a) ∧ (∀ a, f a = 0 ↔ a = 0) ∧
        (∀ a b, f (a + b) ≤ f a + f b) ∧ (∀ a b, f (a * b) ≤ f b) := Iff.rfl

/-- Restriction of a generalized polyadic norm to `ℕ` is an arithmetic norm on `ℕ`. -/
theorem isNatArithNorm_generalizedPolyadicNorm {A : Set ℕ+} {B : ℕ → ℕ+}
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    IsNatArithNorm (fun a : ℕ ↦ generalizedPolyadicNorm B (a : ℤ)) :=
  ⟨fun a ↦ generalizedPolyadicNorm_nonneg B (a : ℤ),
   fun a ↦ (generalizedPolyadicNorm_eq_zero_iff hAinf hB (a : ℤ)).trans Int.natCast_eq_zero,
   fun a b ↦ by simpa only [Nat.cast_add] using generalizedPolyadicNorm_add_le B (a : ℤ) (b : ℤ),
   fun a b ↦ by simpa only [Nat.cast_mul] using generalizedPolyadicNorm_mul_le B (a : ℤ) (b : ℤ)⟩

/-- Negation invariance in `IsArithNorm` follows automatically from `f (a * b) ≤ f b`. -/
theorem isArithNorm_iff_four_axioms {f : ℤ → ℝ} :
    IsArithNorm f ↔
      (∀ a, 0 ≤ f a) ∧ (∀ a, f a = 0 ↔ a = 0) ∧
        (∀ a b, f (a + b) ≤ f a + f b) ∧ (∀ a b, f (a * b) ≤ f b) :=
  ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩, fun ⟨h1, h2, h4, h5⟩ ↦
    ⟨h1, h2, fun a ↦ le_antisymm (by simpa only [neg_one_mul] using h5 (-1) a)
      (by simpa only [neg_one_mul, neg_neg] using h5 (-1) (-a)), h4, h5⟩⟩

/-- Wrapper around `ℕ+` carrying the `(A, B)`-adic metric induced by `generalizedPolyadicNorm`. -/
@[ext]
structure PolyadicPrePNat (A : Set ℕ+) (B : ℕ → ℕ+) (hA : IsCDSet A)
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) : Type where
  /-- The underlying positive integer. -/
  toPNat : ℕ+

namespace PolyadicPrePNat

variable {A : Set ℕ+} {B : ℕ → ℕ+} {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B}

/-- Metric space structure on `PolyadicPrePNat` with distance
`dist x y = generalizedPolyadicNorm B ((x.toPNat : ℤ) - (y.toPNat : ℤ))`. -/
noncomputable instance : MetricSpace (PolyadicPrePNat A B hA hAinf hB) where
  dist x y := generalizedPolyadicNorm B ((x.toPNat : ℤ) - (y.toPNat : ℤ))
  dist_self x := by simp [generalizedPolyadicNorm_zero]
  dist_comm x y := by rw [← neg_sub (x.toPNat : ℤ) (y.toPNat : ℤ), generalizedPolyadicNorm_neg]
  dist_triangle x y z := by
    rw [show (x.toPNat : ℤ) - (z.toPNat : ℤ) =
      ((x.toPNat : ℤ) - (y.toPNat : ℤ)) + ((y.toPNat : ℤ) - (z.toPNat : ℤ)) by ring]
    exact generalizedPolyadicNorm_add_le B _ _
  eq_of_dist_eq_zero {x y} h := by
    have h0 : (x.toPNat : ℤ) - (y.toPNat : ℤ) = 0 :=
      (generalizedPolyadicNorm_eq_zero_iff hAinf hB ((x.toPNat : ℤ) - (y.toPNat : ℤ))).mp h
    exact PolyadicPrePNat.ext (PNat.coe_inj.mp (Int.ofNat.inj (sub_eq_zero.mp h0)))

/-- Distance on `PolyadicPrePNat` equals the generalized polyadic norm of the difference. -/
@[simp] theorem dist_eq (x y : PolyadicPrePNat A B hA hAinf hB) :
    dist x y = generalizedPolyadicNorm B ((x.toPNat : ℤ) - (y.toPNat : ℤ)) := rfl

/-- Canonical embedding of `PolyadicPrePNat` into `PolyadicPreInt`. -/
@[expose] def toPreInt (x : PolyadicPrePNat A B hA hAinf hB) :
    PolyadicPreInt A B hA hAinf hB := ⟨(x.toPNat : ℤ)⟩

/-- Underlying integer of `toPreInt x` is `(x.toPNat : ℤ)`. -/
@[simp] theorem toInt_toPreInt (x : PolyadicPrePNat A B hA hAinf hB) :
    (toPreInt x).toInt = (x.toPNat : ℤ) := rfl

/-- The canonical embedding `toPreInt : PolyadicPrePNat → PolyadicPreInt` is an isometry. -/
theorem isometry_toPreInt :
    Isometry (toPreInt : PolyadicPrePNat A B hA hAinf hB → PolyadicPreInt A B hA hAinf hB) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [PolyadicPreInt.dist_eq, toInt_toPreInt, toInt_toPreInt, dist_eq]

/-- The image of `toPreInt` is dense in `PolyadicPreInt`. -/
theorem denseRange_toPreInt :
    DenseRange (toPreInt : PolyadicPrePNat A B hA hAinf hB → PolyadicPreInt A B hA hAinf hB) := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp
    (denseRange_pnatCast_generalizedPolyadicInt A B hA hAinf hB)
    (y : GeneralizedPolyadicInt A B hA hAinf hB) ε hε
  refine ⟨⟨n⟩, ?_⟩
  rw [natCast_generalizedPolyadicInt_eq_coe, UniformSpace.Completion.dist_eq] at hn
  simpa [dist_comm, toPreInt] using hn

end PolyadicPrePNat

section PNatCompletion

variable (A : Set ℕ+) (B : ℕ → ℕ+) (hA : IsCDSet A) (hAinf : A.Infinite) (hB : IsCofinalSeq A B)

private noncomputable def prePNatToGeneralized
    (x : PolyadicPrePNat A B hA hAinf hB) : GeneralizedPolyadicInt A B hA hAinf hB :=
  (PolyadicPrePNat.toPreInt x : GeneralizedPolyadicInt A B hA hAinf hB)

private theorem isometry_prePNatToGeneralized :
    Isometry (prePNatToGeneralized A B hA hAinf hB) :=
  UniformSpace.Completion.coe_isometry.comp PolyadicPrePNat.isometry_toPreInt

/-- Completing `ℕ+` under the generalized polyadic norm produces a metric space canonically
isometric to `GeneralizedPolyadicInt`. -/
noncomputable def polyadicPrePNatCompletionIsometryEquiv :
    UniformSpace.Completion (PolyadicPrePNat A B hA hAinf hB) ≃ᵢ
      GeneralizedPolyadicInt A B hA hAinf hB :=
  have hf_iso := isometry_prePNatToGeneralized A B hA hAinf hB
  have hF_iso :
      Isometry (UniformSpace.Completion.extension (prePNatToGeneralized A B hA hAinf hB)) :=
    hf_iso.completion_extension
  have hF_surj : Function.Surjective
      (UniformSpace.Completion.extension (prePNatToGeneralized A B hA hAinf hB)) := by
    have hclosed := hF_iso.isClosedEmbedding.isClosed_range
    have hsub : Set.range (fun n : ℕ+ ↦ ((n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB)) ⊆
        Set.range (UniformSpace.Completion.extension (prePNatToGeneralized A B hA hAinf hB)) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨((⟨n⟩ : PolyadicPrePNat A B hA hAinf hB) :
          UniformSpace.Completion (PolyadicPrePNat A B hA hAinf hB)), by
        rw [UniformSpace.Completion.extension_coe hf_iso.uniformContinuous]
        exact (natCast_generalizedPolyadicInt_eq_coe (n : ℕ)).symm⟩
    refine Set.range_eq_univ.mp (Set.eq_univ_iff_forall.mpr fun y ↦ hclosed.closure_eq ▸
      closure_mono hsub ((denseRange_pnatCast_generalizedPolyadicInt A B hA hAinf hB).closure_range
        ▸ Set.mem_univ y))
  { toEquiv := Equiv.ofBijective
      (UniformSpace.Completion.extension (prePNatToGeneralized A B hA hAinf hB))
      ⟨hF_iso.injective, hF_surj⟩
    isometry_toFun := hF_iso }

/-- Evaluation of `polyadicPrePNatCompletionIsometryEquiv` on embedded elements. -/
@[simp] theorem polyadicPrePNatCompletionIsometryEquiv_coe (x : PolyadicPrePNat A B hA hAinf hB) :
    polyadicPrePNatCompletionIsometryEquiv A B hA hAinf hB
      (x : UniformSpace.Completion (PolyadicPrePNat A B hA hAinf hB)) =
        ((x.toPNat : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) := by
  change UniformSpace.Completion.extension (prePNatToGeneralized A B hA hAinf hB)
    (x : UniformSpace.Completion (PolyadicPrePNat A B hA hAinf hB)) = _
  rw [UniformSpace.Completion.extension_coe
    (isometry_prePNatToGeneralized A B hA hAinf hB).uniformContinuous]
  exact (natCast_generalizedPolyadicInt_eq_coe (x.toPNat : ℕ)).symm

/-- Evaluation of `polyadicPrePNatCompletionIsometryEquiv` on positive integers `⟨n⟩`. -/
theorem polyadicPrePNatCompletionIsometryEquiv_pnat (n : ℕ+) :
    polyadicPrePNatCompletionIsometryEquiv A B hA hAinf hB
      (((⟨n⟩ : PolyadicPrePNat A B hA hAinf hB) :
        UniformSpace.Completion (PolyadicPrePNat A B hA hAinf hB))) =
      ((n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) := by simp

/-- Inverse of `polyadicPrePNatCompletionIsometryEquiv` sends `(n : GeneralizedPolyadicInt ...)`
for `n : ℕ+` to `⟨n⟩`. -/
@[simp] theorem polyadicPrePNatCompletionIsometryEquiv_symm_pnat (n : ℕ+) :
    (polyadicPrePNatCompletionIsometryEquiv A B hA hAinf hB).symm
      ((n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) =
      ((⟨n⟩ : PolyadicPrePNat A B hA hAinf hB) :
        UniformSpace.Completion (PolyadicPrePNat A B hA hAinf hB)) :=
  (polyadicPrePNatCompletionIsometryEquiv A B hA hAinf hB).injective (by simp)

end PNatCompletion

/-- Congruence modulo `γ` in a commutative ring `Ω`: `γ ∣ α - β`. -/
@[expose] def RingCongr (Ω : Type*) [CommRing Ω] (γ α β : Ω) : Prop := γ ∣ α - β

/-- Characterization of `RingCongr Ω γ α β` as divisibility `γ ∣ α - β`. -/
@[simp, grind =] theorem ringCongr_iff {Ω : Type*} [CommRing Ω] {γ α β : Ω} :
    RingCongr Ω γ α β ↔ γ ∣ α - β := Iff.rfl

/-- A sequence `α : ℕ → Ω` converges to `β` in a compact metric topological ring containing `ℕ+`
densely if and only if `α n` is eventually congruent to `β` modulo every `m ∈ minIdealGenSet Ω`. -/
theorem tendsto_iff_forall_ringCongr {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (α : ℕ → Ω) (β : Ω) :
    Filter.Tendsto α Filter.atTop (nhds β) ↔
      ∀ m ∈ minIdealGenSet Ω, ∀ᶠ n in Filter.atTop, RingCongr Ω ((m : ℕ) : Ω) (α n) β := by
  simp only [ringCongr_iff]; exact tendsto_iff_forall_sub_dvd h_dense α β

section CompactRingMetric

variable (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω] [IsTopologicalRing Ω]
  (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))

/-- The `MetricSpace` structure on `Ω` whose distance function is `compactRingDist Ω`. -/
@[instance_reducible, expose] noncomputable def compactRingMetricSpace : MetricSpace Ω where
  dist := compactRingDist Ω
  dist_self := compactRingDist_self Ω
  dist_comm := compactRingDist_comm Ω
  dist_triangle := compactRingDist_triangle Ω
  eq_of_dist_eq_zero := eq_of_compactRingDist_eq_zero h_inj

/-- The distance of `compactRingMetricSpace Ω h_inj` is `compactRingDist Ω`. -/
@[simp] theorem compactRingMetricSpace_dist (α β : Ω) :
    @dist Ω (compactRingMetricSpace Ω h_inj).toDist α β = compactRingDist Ω α β := rfl

/-- The uniform space induced by `compactRingMetricSpace Ω h_inj` equals the given uniform space
on `Ω` when `ℕ+` embeds injectively and densely. -/
theorem compactRingMetricSpace_toUniformSpace_eq
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    (compactRingMetricSpace Ω h_inj).toUniformSpace = ‹MetricSpace Ω›.toUniformSpace := by
  obtain ⟨h1, h2⟩ := compactRingDist_uniformEquiv_dist h_inj h_dense
  apply UniformSpace.ext
  ext s
  rw [@Metric.mem_uniformity_dist Ω (compactRingMetricSpace Ω h_inj).toPseudoMetricSpace,
    Metric.mem_uniformity_dist]
  constructor
  · rintro ⟨ε, hε, hs⟩; obtain ⟨δ, hδ, hle⟩ := h1 ε hε
    exact ⟨δ, hδ, fun {a b} hab ↦ hs (hle a b hab)⟩
  · rintro ⟨ε, hε, hs⟩; obtain ⟨δ, hδ, hle⟩ := h2 ε hε
    exact ⟨δ, hδ, fun {a b} hab ↦ hs (hle a b hab)⟩

/-- The topology induced by `compactRingMetricSpace Ω h_inj` equals the given topology on `Ω`
when `ℕ+` embeds injectively and densely. -/
theorem compactRingMetricSpace_toTopologicalSpace_eq
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    (compactRingMetricSpace Ω h_inj).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace Ω›.toUniformSpace.toTopologicalSpace := by
  rw [compactRingMetricSpace_toUniformSpace_eq Ω h_inj h_dense]

end CompactRingMetric

/-! ### Principal generator of `⋂_{a ∈ A} aΩ` in `PolyadicIntegers` -/

/-- The intersection ideal `⋂ a ∈ A, a * PolyadicIntegers` for a set `A ⊆ ℕ+`. -/
@[expose] noncomputable def polyadicInterIdeal (A : Set ℕ+) : Ideal PolyadicIntegers :=
  ⨅ a ∈ A, Ideal.span {((a : ℕ) : PolyadicIntegers)}

/-- Membership in `polyadicInterIdeal A` is divisibility by every `a ∈ A` in `PolyadicIntegers`. -/
theorem mem_polyadicInterIdeal_iff {A : Set ℕ+} {x : PolyadicIntegers} :
    x ∈ polyadicInterIdeal A ↔ ∀ a ∈ A, ((a : ℕ) : PolyadicIntegers) ∣ x := by
  simp only [polyadicInterIdeal, Ideal.mem_iInf, Ideal.mem_span_singleton]

/-- Carrier set of `polyadicInterIdeal A` as an intersection of principal ideals. -/
theorem coe_polyadicInterIdeal (A : Set ℕ+) :
    (polyadicInterIdeal A : Set PolyadicIntegers) =
      ⋂ a ∈ A, (Ideal.span {((a : ℕ) : PolyadicIntegers)} : Set PolyadicIntegers) := by
  ext x; simp only [SetLike.mem_coe, mem_polyadicInterIdeal_iff, Set.mem_iInter,
    Ideal.mem_span_singleton]

/-- For every `A ⊆ ℕ+`, `polyadicInterIdeal A` is a closed ideal of `PolyadicIntegers`. -/
theorem isClosed_polyadicInterIdeal (A : Set ℕ+) :
    IsClosed (polyadicInterIdeal A : Set PolyadicIntegers) := by
  rw [coe_polyadicInterIdeal]
  refine isClosed_biInter fun a _ ↦ ?_
  rw [← idealMulSet_zero_eq PolyadicIntegers a]
  exact isClosed_idealMulSet 0 a

/-- A principal generator `α ∈ PolyadicIntegers` for the closed ideal `polyadicInterIdeal A`. -/
noncomputable def polyadicIdealGen (A : Set ℕ+) : PolyadicIntegers :=
  Classical.choose
    (exists_eq_span_singleton_of_isClosed_ideal
      (denseRange_pnatCast_generalizedPolyadicInt Set.univ factorialSeq
        isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial)
      (polyadicInterIdeal A) (isClosed_polyadicInterIdeal A))

/-- The ideal generated by `polyadicIdealGen A` equals `polyadicInterIdeal A`. -/
theorem span_polyadicIdealGen (A : Set ℕ+) :
    Ideal.span {polyadicIdealGen A} = polyadicInterIdeal A :=
  (Classical.choose_spec
    (exists_eq_span_singleton_of_isClosed_ideal
      (denseRange_pnatCast_generalizedPolyadicInt Set.univ factorialSeq
        isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial)
      (polyadicInterIdeal A) (isClosed_polyadicInterIdeal A))).symm

/-- `polyadicInterIdeal A` is a principal ideal of `PolyadicIntegers`. -/
theorem isPrincipal_polyadicInterIdeal (A : Set ℕ+) : (polyadicInterIdeal A).IsPrincipal :=
  ⟨⟨polyadicIdealGen A, (span_polyadicIdealGen A).symm⟩⟩

/-- Set-level equality `⋂ a ∈ A, a * PolyadicIntegers = polyadicIdealGen A * PolyadicIntegers`. -/
theorem iInter_span_eq_span_polyadicIdealGen (A : Set ℕ+) :
    (⋂ a ∈ A, (Ideal.span {((a : ℕ) : PolyadicIntegers)} : Set PolyadicIntegers)) =
      (Ideal.span {polyadicIdealGen A} : Set PolyadicIntegers) := by
  rw [← coe_polyadicInterIdeal, span_polyadicIdealGen]

/-! ### Cauchy transfer, canonical projection `F : Ω → Ω_A`, and quotient isomorphism -/

private theorem exists_norm_lt_of_factorial_lt (B : ℕ → ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : ℤ,
      generalizedPolyadicNorm factorialSeq a < δ → generalizedPolyadicNorm B a < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  let M : ℕ := ∏ k ∈ Finset.range N, (B k : ℕ)
  have hM : 0 < M := Finset.prod_pos fun k _ ↦ (B k).pos
  refine ⟨(1 / 2 : ℝ) ^ M, by positivity, fun a ha ↦ ?_⟩
  have hlt : generalizedPolyadicNorm factorialSeq a < (1 / 2 : ℝ) ^ ((M - 1) + 1) := by
    rwa [Nat.sub_add_cancel hM]
  have hfac := dvd_of_generalizedPolyadicNorm_lt factorialSeq hlt
  have hM_dvd_fac : M ∣ (factorialSeq (M - 1) : ℕ) := by
    rw [coe_factorialSeq, Nat.sub_add_cancel hM]; exact Nat.dvd_factorial hM le_rfl
  refine (generalizedPolyadicNorm_le_pow_of_forall_dvd B fun k hk ↦ ?_).trans_lt hN
  have hk_dvd_M := Finset.dvd_prod_of_mem (fun i ↦ (B i : ℕ)) (Finset.mem_range.mpr hk)
  exact (Int.natCast_dvd_natCast.mpr (hk_dvd_M.trans hM_dvd_fac)).trans hfac

/-- If `generalizedPolyadicNorm factorialSeq (c n) → 0`, then `generalizedPolyadicNorm B (c n) → 0`
for any sequence `B : ℕ → ℕ+`. -/
theorem tendsto_generalizedPolyadicNorm_zero_of_factorial (B : ℕ → ℕ+) {c : ℕ → ℤ}
    (hc : Filter.Tendsto (fun n ↦ generalizedPolyadicNorm factorialSeq (c n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ generalizedPolyadicNorm B (c n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_norm_lt_of_factorial_lt B hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (generalizedPolyadicNorm_nonneg factorialSeq (c n))] at hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (generalizedPolyadicNorm_nonneg B (c n))]
  exact hbound (c n) hn'

/-- Specialization of `tendsto_generalizedPolyadicNorm_zero_of_factorial` to differences in `ℕ+`. -/
theorem tendsto_generalizedPolyadicNorm_sub_pnat_of_factorial (B : ℕ → ℕ+) {a b : ℕ → ℕ+}
    (hab : Filter.Tendsto (fun n ↦ generalizedPolyadicNorm factorialSeq ((a n : ℤ) - (b n : ℤ)))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ generalizedPolyadicNorm B ((a n : ℤ) - (b n : ℤ)))
      Filter.atTop (nhds 0) :=
  tendsto_generalizedPolyadicNorm_zero_of_factorial B hab

/-- Any integer sequence that is Cauchy for the polyadic norm is Cauchy for every generalized
polyadic norm. -/
theorem cauchySeq_preInt_of_factorial {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B} {u : ℕ → ℤ}
    (hu : CauchySeq (fun n ↦ (⟨u n⟩ : PolyadicPreInt Set.univ factorialSeq
      isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial))) :
    CauchySeq (fun n ↦ (⟨u n⟩ : PolyadicPreInt A B hA hAinf hB)) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_norm_lt_of_factorial_lt B hε
  obtain ⟨N, hN⟩ := hu δ hδ
  exact ⟨N, fun m hm n hn ↦ hbound (u m - u n) (hN m hm n hn)⟩

/-- Any `ℕ+` sequence that is Cauchy for the polyadic norm is Cauchy for every generalized
polyadic norm. -/
theorem cauchySeq_preInt_pnat_of_factorial {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B} {u : ℕ → ℕ+}
    (hu : CauchySeq (fun n ↦ (⟨(u n : ℤ)⟩ : PolyadicPreInt Set.univ factorialSeq
      isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial))) :
    CauchySeq (fun n ↦ (⟨(u n : ℤ)⟩ : PolyadicPreInt A B hA hAinf hB)) :=
  cauchySeq_preInt_of_factorial hu

private theorem surjective_of_continuous_intCast_aux
    {R S : Type*} [Ring R] [Ring S] [TopologicalSpace R] [TopologicalSpace S]
    [CompactSpace R] [T2Space S] (f : R →+* S) (hf : Continuous f)
    (hdense : DenseRange (Int.cast : ℤ → S)) : Function.Surjective f := by
  have hsub : Set.range (Int.cast : ℤ → S) ⊆ Set.range f := by
    rintro _ ⟨k, rfl⟩; exact ⟨(k : R), map_intCast f k⟩
  refine Set.range_eq_univ.mp (Set.eq_univ_iff_forall.mpr fun y ↦ ?_)
  rw [← (isCompact_range hf).isClosed.closure_eq]
  exact closure_mono hsub (hdense.closure_range ▸ Set.mem_univ y)

section GeneralizedQuotient

variable (A : Set ℕ+) (B : ℕ → ℕ+) (hA : IsCDSet A) (hAinf : A.Infinite) (hB : IsCofinalSeq A B)

/-- Canonical ring homomorphism from the pre-completion polyadic ring to `PolyadicPreInt A B`. -/
@[expose] def prePolyadicToGeneralized :
    PolyadicPreInt Set.univ factorialSeq
      isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial →+*
        PolyadicPreInt A B hA hAinf hB where
  toFun x := ⟨x.toInt⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Underlying integer of `prePolyadicToGeneralized` is unchanged. -/
@[simp] theorem toInt_prePolyadicToGeneralized
    (x : PolyadicPreInt Set.univ factorialSeq
      isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial) :
    (prePolyadicToGeneralized A B hA hAinf hB x).toInt = x.toInt := rfl

/-- `prePolyadicToGeneralized` is uniformly continuous. -/
theorem uniformContinuous_prePolyadicToGeneralized :
    UniformContinuous (prePolyadicToGeneralized A B hA hAinf hB) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_norm_lt_of_factorial_lt B hε
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  rw [PolyadicPreInt.dist_eq, toInt_prePolyadicToGeneralized, toInt_prePolyadicToGeneralized]
  exact hbound (x.toInt - y.toInt) hxy

/-- `prePolyadicToGeneralized` is continuous. -/
theorem continuous_prePolyadicToGeneralized :
    Continuous (prePolyadicToGeneralized A B hA hAinf hB) :=
  (uniformContinuous_prePolyadicToGeneralized A B hA hAinf hB).continuous

/-- Canonical continuous ring homomorphism `F : PolyadicIntegers →+* GeneralizedPolyadicInt A B`
extending the identity on `ℤ`. -/
noncomputable def polyadicToGeneralizedHom :
    PolyadicIntegers →+* GeneralizedPolyadicInt A B hA hAinf hB :=
  UniformSpace.Completion.extensionHom
    (UniformSpace.Completion.coeRingHom.comp (prePolyadicToGeneralized A B hA hAinf hB))
    ((UniformSpace.Completion.continuous_coe _).comp
      (continuous_prePolyadicToGeneralized A B hA hAinf hB))

/-- `polyadicToGeneralizedHom` is continuous. -/
theorem continuous_polyadicToGeneralizedHom :
    Continuous (polyadicToGeneralizedHom A B hA hAinf hB) := by
  change Continuous (UniformSpace.Completion.extension _)
  exact UniformSpace.Completion.continuous_extension

/-- `polyadicToGeneralizedHom` preserves integer casts. -/
theorem polyadicToGeneralizedHom_intCast (k : ℤ) :
    polyadicToGeneralizedHom A B hA hAinf hB (k : PolyadicIntegers) =
      (k : GeneralizedPolyadicInt A B hA hAinf hB) := map_intCast _ k

/-- `polyadicToGeneralizedHom` preserves natural number casts. -/
theorem polyadicToGeneralizedHom_natCast (n : ℕ) :
    polyadicToGeneralizedHom A B hA hAinf hB (n : PolyadicIntegers) =
      (n : GeneralizedPolyadicInt A B hA hAinf hB) := map_natCast _ n

/-- Limit transfer along `polyadicToGeneralizedHom`. -/
theorem tendsto_pnat_generalized_of_tendsto_polyadic {b : ℕ → ℕ+} {β : PolyadicIntegers}
    (hb : Filter.Tendsto (fun n ↦ ((b n : ℕ) : PolyadicIntegers)) Filter.atTop (nhds β)) :
    Filter.Tendsto (fun n ↦ ((b n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB))
      Filter.atTop (nhds (polyadicToGeneralizedHom A B hA hAinf hB β)) := by
  simpa only [Function.comp_def, polyadicToGeneralizedHom_natCast] using
    (continuous_polyadicToGeneralizedHom A B hA hAinf hB).continuousAt.tendsto.comp hb

/-- `polyadicToGeneralizedHom` is surjective. -/
theorem surjective_polyadicToGeneralizedHom :
    Function.Surjective (polyadicToGeneralizedHom A B hA hAinf hB) :=
  surjective_of_continuous_intCast_aux (polyadicToGeneralizedHom A B hA hAinf hB)
    (continuous_polyadicToGeneralizedHom A B hA hAinf hB)
    (denseRange_intCast_generalizedPolyadicInt A B hA hAinf hB)

/-- The kernel of `polyadicToGeneralizedHom A B hA hAinf hB` equals `polyadicInterIdeal A`. -/
theorem ker_polyadicToGeneralizedHom :
    RingHom.ker (polyadicToGeneralizedHom A B hA hAinf hB) = polyadicInterIdeal A := by
  let F := polyadicToGeneralizedHom A B hA hAinf hB
  apply le_antisymm
  · intro β hβ
    rw [RingHom.mem_ker] at hβ; rw [mem_polyadicInterIdeal_iff]
    intro a ha
    obtain ⟨n, hn⟩ := hB.exists_index_dvd ha
    let U : Set PolyadicIntegers :=
      F ⁻¹' Metric.ball (0 : GeneralizedPolyadicInt A B hA hAinf hB) ((1 / 2 : ℝ) ^ (n + 1))
    have hβU : β ∈ U := by
      simp only [U, Set.mem_preimage, Metric.mem_ball]
      change dist (polyadicToGeneralizedHom A B hA hAinf hB β) 0 < (1 / 2 : ℝ) ^ (n + 1)
      rw [hβ, dist_self]; positivity
    have hβ_cl : β ∈ closure (idealMulSet PolyadicIntegers 0 a) := by
      rw [mem_closure_iff]
      intro V hV hβV
      obtain ⟨b, hbVU⟩ := (UniformSpace.Completion.denseRange_coe (α := PolyadicPreInt
        Set.univ factorialSeq isCDSet_univ infinite_univ_pnat
        isCofinalSeq_factorial)).exists_mem_open (hV.inter (Metric.isOpen_ball.preimage
          (continuous_polyadicToGeneralizedHom A B hA hAinf hB))) ⟨β, hβV, hβU⟩
      have hcoe_b := coe_polyadicPreInt_eq_intCast b
      have hb_ball : dist (F (b : PolyadicIntegers)) 0 < (1 / 2 : ℝ) ^ (n + 1) := hbVU.2
      rw [show F (b : PolyadicIntegers) = ((⟨b.toInt⟩ : PolyadicPreInt A B hA hAinf hB) :
          GeneralizedPolyadicInt A B hA hAinf hB) by
        rw [hcoe_b, map_intCast, intCast_generalizedPolyadicInt_eq_coe],
        ← Int.cast_zero, dist_coe_preInt_intCast, sub_zero] at hb_ball
      obtain ⟨q, hq⟩ := (Int.natCast_dvd_natCast.mpr (PNat.dvd_iff.mp hn)).trans
        (dvd_of_generalizedPolyadicNorm_lt B hb_ball)
      refine ⟨(b : PolyadicIntegers), hbVU.1, ?_⟩
      rw [mem_idealMulSet_iff, sub_zero, hcoe_b, hq, Int.cast_mul, Int.cast_natCast]
      exact ⟨(q : PolyadicIntegers), rfl⟩
    rwa [(isClosed_idealMulSet (Ω := PolyadicIntegers) 0 a).closure_eq,
      mem_idealMulSet_iff, sub_zero] at hβ_cl
  · intro β hβ
    rw [RingHom.mem_ker]
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine le_trans ?_ hN.le
    let s : Finset ℕ+ := (Finset.range N).image B
    have hsA : ∀ m ∈ s, m ∈ A := fun m hm ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm; exact hB.mem k
    let L : ℕ+ := ⟨s.lcm (fun m : ℕ+ ↦ (m : ℕ)),
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun m _ ↦ m.ne_zero)⟩
    obtain ⟨γ, rfl⟩ := (mem_polyadicInterIdeal_iff.mp hβ) L (hA.finset_lcm_mem s hsA)
    rw [map_mul, map_natCast]
    let mulL : GeneralizedPolyadicInt A B hA hAinf hB → GeneralizedPolyadicInt A B hA hAinf hB :=
      fun y ↦ ((L : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) * y
    let ballN : Set (GeneralizedPolyadicInt A B hA hAinf hB) :=
      Metric.closedBall 0 ((1 / 2 : ℝ) ^ N)
    have hsub_pre : Set.range ((↑) : PolyadicPreInt A B hA hAinf hB →
        GeneralizedPolyadicInt A B hA hAinf hB) ⊆ mulL ⁻¹' ballN := by
      rintro _ ⟨c, rfl⟩
      rw [Set.mem_preimage, Metric.mem_closedBall]; dsimp only [mulL]
      rw [natCast_mul_coe_preInt, ← Int.cast_zero, dist_coe_preInt_intCast, sub_zero]
      exact generalizedPolyadicNorm_le_pow_of_forall_dvd B fun k hk ↦ dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm
          (Finset.mem_image_of_mem B (Finset.mem_range.mpr hk)))) c.toInt
    exact Metric.mem_closedBall.mp (closure_minimal hsub_pre
      (Metric.isClosed_closedBall.preimage (continuous_const.mul continuous_id))
      ((UniformSpace.Completion.denseRange_coe
        (α := PolyadicPreInt A B hA hAinf hB)).closure_range ▸ Set.mem_univ (F γ)))

/-- The kernel of `polyadicToGeneralizedHom A B hA hAinf hB` is generated by
`polyadicIdealGen A`. -/
theorem ker_polyadicToGeneralizedHom_eq_span :
    RingHom.ker (polyadicToGeneralizedHom A B hA hAinf hB) = Ideal.span {polyadicIdealGen A} :=
  (ker_polyadicToGeneralizedHom A B hA hAinf hB).trans (span_polyadicIdealGen A).symm

/-- Quotient isomorphism: `GeneralizedPolyadicInt A B` is isomorphic as a commutative ring to
`PolyadicIntegers ⧸ Ideal.span {polyadicIdealGen A}`. -/
noncomputable def generalizedPolyadicIntRingEquivQuotient :
    GeneralizedPolyadicInt A B hA hAinf hB ≃+*
      (PolyadicIntegers ⧸ Ideal.span {polyadicIdealGen A}) :=
  ((RingHom.quotientKerEquivOfSurjective
      (surjective_polyadicToGeneralizedHom A B hA hAinf hB)).symm).trans
    (Ideal.quotEquivOfEq (ker_polyadicToGeneralizedHom_eq_span A B hA hAinf hB))

/-- `generalizedPolyadicIntRingEquivQuotient` maps `polyadicToGeneralizedHom ... x` to the
quotient class of `x`. -/
@[simp] theorem generalizedPolyadicIntRingEquivQuotient_apply_hom (x : PolyadicIntegers) :
    generalizedPolyadicIntRingEquivQuotient A B hA hAinf hB
      (polyadicToGeneralizedHom A B hA hAinf hB x) =
        Ideal.Quotient.mk (Ideal.span {polyadicIdealGen A}) x := by
  simp [generalizedPolyadicIntRingEquivQuotient]

/-- Inverse of `generalizedPolyadicIntRingEquivQuotient` maps the quotient class of `x` to
`polyadicToGeneralizedHom ... x`. -/
@[simp] theorem generalizedPolyadicIntRingEquivQuotient_symm_mk (x : PolyadicIntegers) :
    (generalizedPolyadicIntRingEquivQuotient A B hA hAinf hB).symm
      (Ideal.Quotient.mk (Ideal.span {polyadicIdealGen A}) x) =
        polyadicToGeneralizedHom A B hA hAinf hB x := by
  simp [generalizedPolyadicIntRingEquivQuotient]

/-- `generalizedPolyadicIntRingEquivQuotient` is a homeomorphism. -/
theorem isHomeomorph_generalizedPolyadicIntRingEquivQuotient :
    IsHomeomorph (generalizedPolyadicIntRingEquivQuotient A B hA hAinf hB) := by
  let e := generalizedPolyadicIntRingEquivQuotient A B hA hAinf hB
  refine isHomeomorph_ringEquiv_of_continuous_symm e
    ((QuotientRing.isOpenQuotientMap_mk _).isQuotientMap.continuous_iff.mpr ?_)
  rw [show (⇑e.symm ∘ ⇑(Ideal.Quotient.mk (Ideal.span {polyadicIdealGen A}))) =
      polyadicToGeneralizedHom A B hA hAinf hB from
    funext (generalizedPolyadicIntRingEquivQuotient_symm_mk A B hA hAinf hB)]
  exact continuous_polyadicToGeneralizedHom A B hA hAinf hB

end GeneralizedQuotient

/-- Ring isomorphism between `GeneralizedPolyadicInt A B₁` and `GeneralizedPolyadicInt A B₂` for
two cofinal sequences in the same infinite CD-set `A`. -/
noncomputable def generalizedPolyadicIntRingEquivOfCofinal (A : Set ℕ+) (B₁ B₂ : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite) (hB₁ : IsCofinalSeq A B₁) (hB₂ : IsCofinalSeq A B₂) :
    GeneralizedPolyadicInt A B₁ hA hAinf hB₁ ≃+* GeneralizedPolyadicInt A B₂ hA hAinf hB₂ :=
  (generalizedPolyadicIntRingEquivQuotient A B₁ hA hAinf hB₁).trans
    (generalizedPolyadicIntRingEquivQuotient A B₂ hA hAinf hB₂).symm

/-- Self-composition identity for `generalizedPolyadicIntRingEquivOfCofinal`. -/
@[simp] theorem generalizedPolyadicIntRingEquivOfCofinal_self (A : Set ℕ+) (B : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    generalizedPolyadicIntRingEquivOfCofinal A B B hA hAinf hB hB = RingEquiv.refl _ := by
  ext x; simp [generalizedPolyadicIntRingEquivOfCofinal]

/-- Symmetry of `generalizedPolyadicIntRingEquivOfCofinal`. -/
@[simp] theorem generalizedPolyadicIntRingEquivOfCofinal_symm (A : Set ℕ+) (B₁ B₂ : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite) (hB₁ : IsCofinalSeq A B₁) (hB₂ : IsCofinalSeq A B₂) :
    (generalizedPolyadicIntRingEquivOfCofinal A B₁ B₂ hA hAinf hB₁ hB₂).symm =
      generalizedPolyadicIntRingEquivOfCofinal A B₂ B₁ hA hAinf hB₂ hB₁ := by ext x; rfl

/-- Transitivity of `generalizedPolyadicIntRingEquivOfCofinal`. -/
@[simp] theorem generalizedPolyadicIntRingEquivOfCofinal_trans (A : Set ℕ+) (B₁ B₂ B₃ : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite)
    (hB₁ : IsCofinalSeq A B₁) (hB₂ : IsCofinalSeq A B₂) (hB₃ : IsCofinalSeq A B₃) :
    (generalizedPolyadicIntRingEquivOfCofinal A B₁ B₂ hA hAinf hB₁ hB₂).trans
        (generalizedPolyadicIntRingEquivOfCofinal A B₂ B₃ hA hAinf hB₂ hB₃) =
      generalizedPolyadicIntRingEquivOfCofinal A B₁ B₃ hA hAinf hB₁ hB₃ := by
  ext x; simp [generalizedPolyadicIntRingEquivOfCofinal]

/-- `generalizedPolyadicIntRingEquivOfCofinal` is a homeomorphism. -/
theorem isHomeomorph_generalizedPolyadicIntRingEquivOfCofinal (A : Set ℕ+) (B₁ B₂ : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite) (hB₁ : IsCofinalSeq A B₁) (hB₂ : IsCofinalSeq A B₂) :
    IsHomeomorph (generalizedPolyadicIntRingEquivOfCofinal A B₁ B₂ hA hAinf hB₁ hB₂) :=
  (isHomeomorph_ringEquiv_symm (generalizedPolyadicIntRingEquivQuotient A B₂ hA hAinf hB₂)
      (isHomeomorph_generalizedPolyadicIntRingEquivQuotient A B₂ hA hAinf hB₂)).comp
    (isHomeomorph_generalizedPolyadicIntRingEquivQuotient A B₁ hA hAinf hB₁)

/-! ### Classification of compact metric rings and semirings containing `ℕ+` densely -/

/-- For `m ∈ minIdealGenSet R` and `k : ℤ`, divisibility `(m : R) ∣ (k : R)` in `R` is
equivalent to `(m : ℤ) ∣ k` in `ℤ`. -/
theorem dvd_intCast_iff_of_minimal {R : Type*} [CommRing R] {m : ℕ+}
    (hm : m ∈ minIdealGenSet R) (k : ℤ) : ((m : ℕ) : R) ∣ (k : R) ↔ (m : ℤ) ∣ k := by
  constructor
  · intro hkR
    by_cases hk0 : k = 0
    · simp [hk0]
    · let b : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk0⟩
      have hbR : ((m : ℕ) : R) ∣ ((b : ℕ) : R) := by
        have hbn : ((b : ℕ) : R) = ((k.natAbs : ℤ) : R) := by change ((k.natAbs : ℕ) : R) = _; simp
        rcases Int.natAbs_eq k with hpos | hneg
        · rwa [hbn, ← hpos]
        · rwa [hbn, show (k.natAbs : ℤ) = -k by omega, Int.cast_neg, dvd_neg]
      exact Int.natCast_dvd.mpr (PNat.dvd_iff.mp
        ((dvd_iff_dvd_in_ring_of_minimal (mem_minIdealGenSet_iff_minimal.mp hm) b).mpr hbR))
  · rintro ⟨q, rfl⟩; exact ⟨(q : R), by simp⟩

private noncomputable def preGeneralizedToRing (R : Type*) [MetricSpace R] [CompactSpace R]
    [CommRing R] [IsTopologicalRing R]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : R))) :
    PolyadicPreInt (minIdealGenSet R) (minIdealGenLcm R)
      isCDSet_minIdealGenSet (infinite_minIdealGenSet h_inj)
      (isCofinalSeq_minIdealGenLcm h_inj) →+* R where
  toFun x := (x.toInt : R)
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp

section Classification

variable (R : Type*) [MetricSpace R] [CompactSpace R] [CommRing R] [IsTopologicalRing R]
  (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : R)))
  (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : R)))

include h_inj h_dense

private theorem continuous_preGeneralizedToRing :
    Continuous (preGeneralizedToRing R h_inj) := by
  rw [continuous_iff_seqContinuous]
  intro u x hu
  rw [tendsto_iff_forall_sub_dvd h_dense]
  intro m hm
  obtain ⟨n, hn⟩ := (isCofinalSeq_minIdealGenLcm h_inj).exists_index_dvd hm
  have hev : ∀ᶠ k in Filter.atTop, dist (u k) x < (1 / 2 : ℝ) ^ (n + 1) :=
    Filter.eventually_atTop.mpr
      ((Metric.tendsto_atTop.mp hu) ((1 / 2 : ℝ) ^ (n + 1)) (by positivity))
  filter_upwards [hev] with k hk
  rw [PolyadicPreInt.dist_eq] at hk
  obtain ⟨q, hq⟩ := (Int.natCast_dvd_natCast.mpr (PNat.dvd_iff.mp hn)).trans
    (dvd_of_generalizedPolyadicNorm_lt (minIdealGenLcm R) hk)
  change ((m : ℕ) : R) ∣ ((u k).toInt : R) - (x.toInt : R)
  exact ⟨(q : R), by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → R) hq⟩

private noncomputable def generalizedToRing :
    GeneralizedPolyadicInt (minIdealGenSet R) (minIdealGenLcm R)
      isCDSet_minIdealGenSet (infinite_minIdealGenSet h_inj)
      (isCofinalSeq_minIdealGenLcm h_inj) →+* R :=
  have _ : CompleteSpace R := complete_of_compact
  have _ : IsUniformAddGroup R :=
    ⟨CompactSpace.uniformContinuous_of_continuous (continuous_fst.sub continuous_snd)⟩
  UniformSpace.Completion.extensionHom (preGeneralizedToRing R h_inj)
    (continuous_preGeneralizedToRing R h_inj h_dense)

private theorem continuous_generalizedToRing :
    Continuous (generalizedToRing R h_inj h_dense) := by
  change Continuous (UniformSpace.Completion.extension _)
  exact UniformSpace.Completion.continuous_extension

private theorem surjective_generalizedToRing :
    Function.Surjective (generalizedToRing R h_inj h_dense) := by
  refine surjective_of_continuous_intCast_aux (generalizedToRing R h_inj h_dense)
    (continuous_generalizedToRing R h_inj h_dense) ?_
  have hsub : Set.range (fun n : ℕ+ ↦ ((n : ℕ) : R)) ⊆ Set.range (Int.cast : ℤ → R) := by
    rintro _ ⟨n, rfl⟩; exact ⟨(n : ℤ), by simp⟩
  rw [denseRange_iff_closure_range]
  exact Set.univ_subset_iff.mp (h_dense.closure_range ▸ closure_mono hsub)

private theorem injective_generalizedToRing :
    Function.Injective (generalizedToRing R h_inj h_dense) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine le_trans (le_of_lt ?_) hn.le
  let P := PolyadicPreInt (minIdealGenSet R) (minIdealGenLcm R)
    isCDSet_minIdealGenSet (infinite_minIdealGenSet h_inj) (isCofinalSeq_minIdealGenLcm h_inj)
  let m : ℕ+ := minIdealGenLcm R n
  let U : Set R := idealMulSet R 0 m
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    ((isClopen_idealMulSet h_dense 0 m).isOpen.preimage
      (continuous_generalizedToRing R h_inj h_dense))
    x (by simp only [Set.mem_preimage, hx, mem_idealMulSet_iff, sub_zero, dvd_zero])
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe (α := P)) x
    (min δ ((1 / 2 : ℝ) ^ (n + 1))) (lt_min hδ (by positivity))
  have ha_dvdR : ((m : ℕ) : R) ∣ (a.toInt : R) := by
    have ha_mem := Set.mem_preimage.mp (hball (Metric.mem_ball.mpr (by
      rw [dist_comm]; exact lt_of_lt_of_le ha (min_le_left _ _))))
    rw [coe_polyadicPreInt_eq_intCast, map_intCast] at ha_mem
    simpa [U, mem_idealMulSet_iff] using ha_mem
  have ha_dvdZ := (dvd_intCast_iff_of_minimal (minIdealGenLcm_mem h_inj n) a.toInt).mp ha_dvdR
  have ha_dist : dist (a : UniformSpace.Completion P) 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [coe_polyadicPreInt_eq_intCast, intCast_generalizedPolyadicInt_eq_coe, ← Int.cast_zero,
      dist_coe_preInt_intCast, sub_zero]
    exact generalizedPolyadicNorm_le_pow_of_forall_dvd (minIdealGenLcm R) fun k hk ↦
      (Int.natCast_dvd_natCast.mpr
        (PNat.dvd_iff.mp (minIdealGenLcm_dvd_of_le (Nat.lt_succ_iff.mp hk)))).trans ha_dvdZ
  calc
    dist x 0 ≤ dist x (a : UniformSpace.Completion P) + dist (a : UniformSpace.Completion P) 0 :=
      dist_triangle _ _ _
    _ < (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) :=
      add_lt_add_of_lt_of_le (lt_of_lt_of_le ha (min_le_right _ _)) ha_dist
    _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring

/-- Every compact metric topological commutative ring `R` containing `ℕ+` injectively and densely
is isomorphic as a commutative ring to `GeneralizedPolyadicInt (minIdealGenSet R) ...`. -/
noncomputable def compactRingEquivGeneralizedPolyadicInt :
    R ≃+* GeneralizedPolyadicInt (minIdealGenSet R) (minIdealGenLcm R)
      isCDSet_minIdealGenSet (infinite_minIdealGenSet h_inj)
      (isCofinalSeq_minIdealGenLcm h_inj) :=
  (RingEquiv.ofBijective (generalizedToRing R h_inj h_dense)
    ⟨injective_generalizedToRing R h_inj h_dense,
     surjective_generalizedToRing R h_inj h_dense⟩).symm

/-- `compactRingEquivGeneralizedPolyadicInt` is a homeomorphism. -/
theorem isHomeomorph_compactRingEquivGeneralizedPolyadicInt :
    IsHomeomorph (compactRingEquivGeneralizedPolyadicInt R h_inj h_dense) :=
  isHomeomorph_ringEquiv_of_continuous_symm (compactRingEquivGeneralizedPolyadicInt R h_inj h_dense)
    (by change Continuous (generalizedToRing R h_inj h_dense)
        exact continuous_generalizedToRing R h_inj h_dense)

/-- Classification of compact metric topological commutative rings containing `ℕ+` injectively and
densely as quotients of `PolyadicIntegers`. -/
noncomputable def compactRingEquivPolyadicQuotient :
    R ≃+* (PolyadicIntegers ⧸ Ideal.span {polyadicIdealGen (minIdealGenSet R)}) :=
  (compactRingEquivGeneralizedPolyadicInt R h_inj h_dense).trans
    (generalizedPolyadicIntRingEquivQuotient (minIdealGenSet R) (minIdealGenLcm R)
      isCDSet_minIdealGenSet (infinite_minIdealGenSet h_inj) (isCofinalSeq_minIdealGenLcm h_inj))

/-- `compactRingEquivPolyadicQuotient` is a homeomorphism. -/
theorem isHomeomorph_compactRingEquivPolyadicQuotient :
    IsHomeomorph (compactRingEquivPolyadicQuotient R h_inj h_dense) :=
  (isHomeomorph_generalizedPolyadicIntRingEquivQuotient (minIdealGenSet R) (minIdealGenLcm R)
    isCDSet_minIdealGenSet (infinite_minIdealGenSet h_inj) (isCofinalSeq_minIdealGenLcm h_inj)).comp
    (isHomeomorph_compactRingEquivGeneralizedPolyadicInt R h_inj h_dense)

end Classification

/-- Classification of compact metric topological commutative semirings containing `ℕ+` injectively
and densely: every such semiring is homeomorphically ring-isomorphic to a principal quotient of
`PolyadicIntegers`. -/
theorem exists_polyadicQuotient_ringEquiv_of_commSemiring (R : Type*) [MetricSpace R]
    [CompactSpace R] [CommSemiring R] [IsTopologicalSemiring R]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : R)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : R))) :
    ∃ α : PolyadicIntegers,
      ∃ e : R ≃+* (PolyadicIntegers ⧸ Ideal.span {α}), IsHomeomorph e := by
  let _ : CommRing R := toCommRing R h_inj h_dense
  have _ : IsTopologicalRing R := isTopologicalRing_toCommRing R h_inj h_dense
  exact ⟨polyadicIdealGen (minIdealGenSet R),
    compactRingEquivPolyadicQuotient R h_inj h_dense,
    isHomeomorph_compactRingEquivPolyadicQuotient R h_inj h_dense⟩

/-! ### Concrete intended-domain instantiations: `PolyadicIntegers` and `ℤ_[p]` -/

private theorem dvd_of_dvd_in_generalizedPolyadicInt {A : Set ℕ+} {B : ℕ → ℕ+}
    {hA : IsCDSet A} {hAinf : A.Infinite} {hB : IsCofinalSeq A B}
    {m : ℕ+} (hm : m ∈ A) (j : ℤ)
    (hdvd : ((m : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) ∣
      (j : GeneralizedPolyadicInt A B hA hAinf hB)) : (m : ℤ) ∣ j := by
  obtain ⟨n, hn⟩ := hB.exists_index_dvd hm
  obtain ⟨γ, hγ⟩ := hdvd
  let mulm : GeneralizedPolyadicInt A B hA hAinf hB →
      GeneralizedPolyadicInt A B hA hAinf hB :=
    fun y ↦ ((m : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) * y
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    ((@Metric.isOpen_ball _ _ (j : GeneralizedPolyadicInt A B hA hAinf hB)
      ((1 / 2 : ℝ) ^ (n + 1))).preimage (continuous_const.mul continuous_id : Continuous mulm)) γ
    (by
      change dist (((m : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) * γ) _ < _
      rw [← hγ, dist_self]; positivity)
  obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := PolyadicPreInt A B hA hAinf hB)) γ δ hδ
  have hdist_lt :
      generalizedPolyadicNorm B ((m : ℤ) * c.toInt - j) < (1 / 2 : ℝ) ^ (n + 1) := by
    rw [← dist_coe_preInt_intCast ((m : ℤ) * c.toInt) j, ← natCast_mul_coe_preInt]
    exact hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hc))
  have hm_dvd_sub : (m : ℤ) ∣ ((m : ℤ) * c.toInt - j) :=
    (Int.natCast_dvd_natCast.mpr (PNat.dvd_iff.mp hn)).trans
      (dvd_of_generalizedPolyadicNorm_lt B hdist_lt)
  exact dvd_neg.mp (by
    rw [show -j = ((m : ℤ) * c.toInt - j) - (m : ℤ) * c.toInt by ring]
    exact dvd_sub hm_dvd_sub (dvd_mul_right (m : ℤ) c.toInt))

/-- Every positive integer is a minimal ideal generator in `PolyadicIntegers`:
`minIdealGenSet PolyadicIntegers = Set.univ`. -/
theorem minIdealGenSet_polyadicIntegers : minIdealGenSet PolyadicIntegers = Set.univ := by
  ext m
  simp only [Set.mem_univ, iff_true, mem_minIdealGenSet_iff_minimal]
  intro k hk
  have hm_dvd_k : ((m : ℕ) : PolyadicIntegers) ∣ ((k : ℕ) : PolyadicIntegers) := by
    rw [← Ideal.mem_span_singleton, ← hk]; exact Ideal.subset_span rfl
  exact PNat.le_of_dvd (PNat.dvd_iff.mpr (Int.natCast_dvd.mp
    (dvd_of_dvd_in_generalizedPolyadicInt (A := Set.univ) (B := factorialSeq) trivial (k : ℤ)
      (by simpa using hm_dvd_k))))

/-- For `A = Set.univ`, the intersection ideal vanishes and `polyadicIdealGen Set.univ = 0`. -/
theorem polyadicIdealGen_univ : polyadicIdealGen Set.univ = 0 := by
  have hinter : polyadicInterIdeal Set.univ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]
    have hx_mem : x ∈ ⋂ m ∈ minIdealGenSet PolyadicIntegers,
        (Ideal.span {((m : ℕ) : PolyadicIntegers)} : Set PolyadicIntegers) :=
      Set.mem_iInter₂.mpr fun m _ ↦ (SetLike.mem_coe.trans Ideal.mem_span_singleton).mpr
        ((mem_polyadicInterIdeal_iff.mp hx) m trivial)
    rwa [iInter_minIdealGenSet_eq_zero, Set.mem_singleton_iff] at hx_mem
  exact Ideal.span_singleton_eq_bot.mp ((span_polyadicIdealGen Set.univ).trans hinter)

section ConcretePadic

variable (p : ℕ) [Fact p.Prime]

/-- The canonical cast from `ℕ+` into `ℤ_[p]` is injective. -/
theorem injective_pnatCast_padicInt : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : ℤ_[p])) :=
  fun _ _ h ↦ PNat.coe_inj.mp (Nat.cast_injective h)

/-- The positive integers form a dense subset of `ℤ_[p]`. -/
theorem denseRange_pnatCast_padicInt : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : ℤ_[p])) := by
  have hdense := denseRange_pnatCast_generalizedPolyadicInt (padicCDSet p) (primePowSeq p)
    (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p)
  have hhomeo := isHomeomorph_padicCompletionRingEquivPadicInt p
  rw [show (fun n : ℕ+ ↦ ((n : ℕ) : ℤ_[p])) = (padicCompletionRingEquivPadicInt p) ∘
      (fun n : ℕ+ ↦ ((n : ℕ) : GeneralizedPolyadicInt (padicCDSet p) (primePowSeq p)
        (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p))) from
    funext fun n ↦ by simp]
  exact hhomeo.surjective.denseRange.comp hdense hhomeo.continuous

/-- The minimal ideal generators of `ℤ_[p]` are precisely the powers of `p`:
`minIdealGenSet ℤ_[p] = padicCDSet p`. -/
theorem minIdealGenSet_padicInt : minIdealGenSet ℤ_[p] = padicCDSet p := by
  have hp : p.Prime := Fact.out
  ext m
  constructor
  · intro hm
    have hind : ∀ n : ℕ, ∀ a : ℕ+, (a : ℕ) = n → a ∈ minIdealGenSet ℤ_[p] → a ∈ padicCDSet p := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a ha ha_min
        rcases lt_trichotomy n 1 with hn0 | hn1 | hngt
        · exact absurd a.pos (by omega)
        · exact mem_padicCDSet_iff.mpr ⟨0, by simp [ha, hn1]⟩
        · by_cases hpdvd : p ∣ n
          · obtain ⟨q, hq⟩ := hpdvd
            have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hq; omega
            let a' : ℕ+ := ⟨q, hq_pos⟩
            have hdvd : a' ∣ a := PNat.dvd_iff.mpr ⟨p, by simp [a', ha, hq, mul_comm]⟩
            obtain ⟨k, hk⟩ := mem_padicCDSet_iff.mp (ih q (by have := hp.two_le; nlinarith) a' rfl
              (isCDSet_minIdealGenSet.mem_of_dvd ha_min hdvd))
            exact mem_padicCDSet_iff.mpr
              ⟨k + 1, by rw [ha, hq, show q = ↑a' from rfl, hk, pow_succ']⟩
          · have hunit : IsUnit ((a : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.mpr
              (PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr (ha ▸ hpdvd)))
            have hspan :
                Ideal.span {(((1 : ℕ+) : ℕ) : ℤ_[p])} = Ideal.span {((a : ℕ) : ℤ_[p])} := by
              rw [PNat.val_ofNat, Nat.cast_one, Ideal.span_singleton_one,
                Ideal.span_singleton_eq_top.mpr hunit]
            exact absurd ((mem_minIdealGenSet_iff_minimal.mp ha_min) 1 hspan)
              (not_le_of_gt (by rw [← PNat.coe_lt_coe, ha]; exact hngt))
    exact hind (m : ℕ) m rfl hm
  · intro hm; rw [mem_minIdealGenSet_iff_minimal]; intro k hk
    have hm_dvd_k : ((m : ℕ) : ℤ_[p]) ∣ ((k : ℕ) : ℤ_[p]) := by
      rw [← Ideal.mem_span_singleton, ← hk]; exact Ideal.subset_span rfl
    let e := padicCompletionRingEquivPadicInt p
    have hm_dvd_k_gen :
        ((m : ℕ) : GeneralizedPolyadicInt (padicCDSet p) (primePowSeq p)
          (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p)) ∣
        ((k : ℕ) : GeneralizedPolyadicInt (padicCDSet p) (primePowSeq p)
          (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p)) := by
      obtain ⟨c, hc⟩ := hm_dvd_k
      exact ⟨e.symm c, e.injective (by simpa [map_mul, map_natCast] using hc)⟩
    exact PNat.le_of_dvd (PNat.dvd_iff.mpr (Int.natCast_dvd.mp
      (dvd_of_dvd_in_generalizedPolyadicInt (A := padicCDSet p) (B := primePowSeq p) hm (k : ℤ)
        (by simpa using hm_dvd_k_gen))))

/-- The `p`-adic integers `ℤ_[p]` are isomorphic as a commutative ring to the quotient of
`PolyadicIntegers` by the principal ideal generated by `polyadicIdealGen (padicCDSet p)`. -/
noncomputable def padicIntRingEquivPolyadicQuotient :
    ℤ_[p] ≃+* (PolyadicIntegers ⧸ Ideal.span {polyadicIdealGen (padicCDSet p)}) :=
  (padicCompletionRingEquivPadicInt p).symm.trans
    (generalizedPolyadicIntRingEquivQuotient (padicCDSet p) (primePowSeq p)
      (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p))

/-- `padicIntRingEquivPolyadicQuotient p` is a homeomorphism. -/
theorem isHomeomorph_padicIntRingEquivPolyadicQuotient :
    IsHomeomorph (padicIntRingEquivPolyadicQuotient p) :=
  (isHomeomorph_generalizedPolyadicIntRingEquivQuotient (padicCDSet p) (primePowSeq p)
    (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p)).comp
    (isHomeomorph_ringEquiv_symm (padicCompletionRingEquivPadicInt p)
      (isHomeomorph_padicCompletionRingEquivPadicInt p))

end ConcretePadic

end Papers.arxiv_1512_05694

end
