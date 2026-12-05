module

public import Papers.arxiv_1512_05694.CompactRing

/-!
# Closed Ideals and Divisibility in Compact Metric Rings Containing `ℕ+` Densely

Formalization of the divisibility and ideal-theoretic structure of a compact metric topological
commutative ring `Ω` containing the positive integers `ℕ+` densely: Bézout common divisors for
pairs of elements, the Bézout ring property for finitely generated ideals, the greatest common
divisor relation `IsRingGCD Ω δ α β` (`δ ~ (α, β)`), the prime dichotomy for primes in
`minIdealGenSet Ω` (and arbitrary integer primes), the unit criterion via coprimality to all primes
in `minIdealGenSet Ω`, and the principality of every closed ideal in `Ω`.

## Main declarations

* `Papers.arxiv_1512_05694.exists_bezout_common_divisor`,
  `Papers.arxiv_1512_05694.isPrincipal_span_pair`, `Papers.arxiv_1512_05694.isBezout`,
  `Papers.arxiv_1512_05694.isPrincipal_fg`: existence of Bézout common divisors for pairs in `Ω`,
  principality of 2-generated and finitely generated ideals, and the Bézout ring property.
* `Papers.arxiv_1512_05694.IsRingGCD`, `Papers.arxiv_1512_05694.isRingGCD_def`,
  `Papers.arxiv_1512_05694.IsRingGCD.dvd_left`, `Papers.arxiv_1512_05694.IsRingGCD.dvd_right`,
  `Papers.arxiv_1512_05694.IsRingGCD.dvd_of_dvd`, `Papers.arxiv_1512_05694.isRingGCD_comm`,
  `Papers.arxiv_1512_05694.isRingGCD_self`, `Papers.arxiv_1512_05694.isRingGCD_iff_span_eq`,
  `Papers.arxiv_1512_05694.exists_isRingGCD`, `Papers.arxiv_1512_05694.isRingGCD_iff_universal`,
  `Papers.arxiv_1512_05694.isRingGCD_one_iff`,
  `Papers.arxiv_1512_05694.isRingGCD_one_iff_exists`: the ring GCD relation `δ ~ (α, β)` and its
  characterization via principal ideals, universal common divisors, and coprimality.
* `Papers.arxiv_1512_05694.dvd_or_isRingGCD_one_of_nat_prime`,
  `Papers.arxiv_1512_05694.dvd_or_isRingGCD_one_of_prime`,
  `Papers.arxiv_1512_05694.not_dvd_and_isRingGCD_one_of_prime`: prime dichotomy
  `((p : ℕ) : Ω) ∣ α ∨ IsRingGCD Ω 1 α ((p : ℕ) : Ω)` and mutual exclusivity when
  `p ∈ minIdealGenSet Ω`.
* `Papers.arxiv_1512_05694.isUnit_iff_forall_prime_isRingGCD_one`,
  `Papers.arxiv_1512_05694.isUnit_iff_forall_prime_not_dvd`: characterizations of units in `Ω` via
  primes in `minIdealGenSet Ω`.
* `Papers.arxiv_1512_05694.isClosed_dvdSet`,
  `Papers.arxiv_1512_05694.isPrincipal_of_isClosed_ideal`,
  `Papers.arxiv_1512_05694.exists_eq_span_singleton_of_isClosed_ideal`: closedness of divisor sets
  and principality of every closed ideal in `Ω`.

## Source correspondence

`arXiv:1512.05694v1` (`main.tex`, lines 212–244):

* Lines 212–220 (Theorem 2: Bézout common divisors):
  `Papers.arxiv_1512_05694.exists_bezout_common_divisor`,
  `Papers.arxiv_1512_05694.isPrincipal_span_pair`, `Papers.arxiv_1512_05694.isBezout`,
  `Papers.arxiv_1512_05694.isPrincipal_fg`.
* Lines 222–223 (GCD relation `δ ~ (α, β)`): `Papers.arxiv_1512_05694.IsRingGCD`,
  `Papers.arxiv_1512_05694.isRingGCD_def`, `Papers.arxiv_1512_05694.IsRingGCD.dvd_left`,
  `Papers.arxiv_1512_05694.IsRingGCD.dvd_right`, `Papers.arxiv_1512_05694.IsRingGCD.dvd_of_dvd`,
  `Papers.arxiv_1512_05694.isRingGCD_comm`, `Papers.arxiv_1512_05694.isRingGCD_self`,
  `Papers.arxiv_1512_05694.isRingGCD_iff_span_eq`, `Papers.arxiv_1512_05694.exists_isRingGCD`,
  `Papers.arxiv_1512_05694.isRingGCD_iff_universal`, `Papers.arxiv_1512_05694.isRingGCD_one_iff`,
  `Papers.arxiv_1512_05694.isRingGCD_one_iff_exists`.
* Lines 225–231 (Corollary 1: prime dichotomy):
  `Papers.arxiv_1512_05694.dvd_or_isRingGCD_one_of_nat_prime`,
  `Papers.arxiv_1512_05694.dvd_or_isRingGCD_one_of_prime`,
  `Papers.arxiv_1512_05694.not_dvd_and_isRingGCD_one_of_prime`.
* Line 237 (Corollary 2: invertibility criterion):
  `Papers.arxiv_1512_05694.isUnit_iff_forall_prime_isRingGCD_one`,
  `Papers.arxiv_1512_05694.isUnit_iff_forall_prime_not_dvd`.
* Lines 240–244 (Lemma 2: closed ideals are principal): `Papers.arxiv_1512_05694.isClosed_dvdSet`,
  `Papers.arxiv_1512_05694.isPrincipal_of_isClosed_ideal`,
  `Papers.arxiv_1512_05694.exists_eq_span_singleton_of_isClosed_ideal`.
-/

public section

namespace Papers.arxiv_1512_05694

private theorem exists_pnat_tendsto {Ω : Type*} [MetricSpace Ω] [Semiring Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) (α : Ω) :
    ∃ a : ℕ → ℕ+, Filter.Tendsto (fun n ↦ ((a n : ℕ) : Ω)) Filter.atTop (nhds α) := by
  have hmem : α ∈ closure (Set.range (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) := by
    rw [h_dense.closure_range]
    trivial
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose a ha_eq using hu_mem
  refine ⟨a, ?_⟩
  simpa only [ha_eq] using hu_lim

/-! ### Bézout common divisors and finitely generated ideals -/

/-- Any two elements `α, β` of a compact metric topological commutative ring `Ω` containing `ℕ+`
densely admit a common divisor of the form `α₁ * α + β₁ * β`. -/
theorem exists_bezout_common_divisor {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (α β : Ω) :
    ∃ α₁ β₁ : Ω, (α₁ * α + β₁ * β) ∣ α ∧ (α₁ * α + β₁ * β) ∣ β := by
  obtain ⟨a, ha⟩ := exists_pnat_tendsto h_dense α
  obtain ⟨b, hb⟩ := exists_pnat_tendsto h_dense β
  let d : ℕ → ℕ := fun n ↦ Nat.gcd (a n : ℕ) (b n : ℕ)
  let u : ℕ → ℤ := fun n ↦ Nat.gcdA (a n : ℕ) (b n : ℕ)
  let v : ℕ → ℤ := fun n ↦ Nat.gcdB (a n : ℕ) (b n : ℕ)
  let c : ℕ → ℕ := fun n ↦ (a n : ℕ) / d n
  let e : ℕ → ℕ := fun n ↦ (b n : ℕ) / d n
  let p : ℕ → Ω × Ω × Ω × Ω :=
    fun n ↦ ((u n : Ω), (v n : Ω), ((c n : ℕ) : Ω), ((e n : ℕ) : Ω))
  obtain ⟨⟨α₁, β₁, γ₁, γ₂⟩, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (p n))
  have hu : Filter.Tendsto (fun k ↦ (u (φ k) : Ω)) Filter.atTop (nhds α₁) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hv : Filter.Tendsto (fun k ↦ (v (φ k) : Ω)) Filter.atTop (nhds β₁) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hc : Filter.Tendsto (fun k ↦ ((c (φ k) : ℕ) : Ω)) Filter.atTop (nhds γ₁) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
  have he : Filter.Tendsto (fun k ↦ ((e (φ k) : ℕ) : Ω)) Filter.atTop (nhds γ₂) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
  have haφ : Filter.Tendsto (fun k ↦ ((a (φ k) : ℕ) : Ω)) Filter.atTop (nhds α) :=
    ha.comp hφ.tendsto_atTop
  have hbφ : Filter.Tendsto (fun k ↦ ((b (φ k) : ℕ) : Ω)) Filter.atTop (nhds β) :=
    hb.comp hφ.tendsto_atTop
  let δ : Ω := α₁ * α + β₁ * β
  have hd_eq : ∀ n : ℕ,
      (u n : Ω) * ((a n : ℕ) : Ω) + (v n : Ω) * ((b n : ℕ) : Ω) = ((d n : ℕ) : Ω) := by
    intro n
    have hbez : (d n : ℤ) = (a n : ℕ) * u n + (b n : ℕ) * v n :=
      Nat.gcd_eq_gcd_ab (a n : ℕ) (b n : ℕ)
    have hbezΩ := congrArg (Int.cast : ℤ → Ω) hbez
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hbezΩ
    rw [hbezΩ]
    ring
  have hd : Filter.Tendsto (fun k ↦ ((d (φ k) : ℕ) : Ω)) Filter.atTop (nhds δ) := by
    have hsum := (hu.mul haφ).add (hv.mul hbφ)
    have hfun :
        (fun k ↦ (u (φ k) : Ω) * ((a (φ k) : ℕ) : Ω) + (v (φ k) : Ω) * ((b (φ k) : ℕ) : Ω)) =
          fun k ↦ ((d (φ k) : ℕ) : Ω) := by
      ext k
      exact hd_eq (φ k)
    rwa [hfun] at hsum
  have hdc_eq : ∀ n : ℕ, ((d n : ℕ) : Ω) * ((c n : ℕ) : Ω) = ((a n : ℕ) : Ω) := by
    intro n
    have hnat : d n * c n = (a n : ℕ) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hnat
  have hde_eq : ∀ n : ℕ, ((d n : ℕ) : Ω) * ((e n : ℕ) : Ω) = ((b n : ℕ) : Ω) := by
    intro n
    have hnat : d n * e n = (b n : ℕ) := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hnat
  have hα : α = δ * γ₁ := by
    have hmul : Filter.Tendsto (fun k ↦ ((d (φ k) : ℕ) : Ω) * ((c (φ k) : ℕ) : Ω))
        Filter.atTop (nhds (δ * γ₁)) := hd.mul hc
    have hfun :
        (fun k ↦ ((d (φ k) : ℕ) : Ω) * ((c (φ k) : ℕ) : Ω)) =
          fun k ↦ ((a (φ k) : ℕ) : Ω) := by
      ext k
      exact hdc_eq (φ k)
    rw [hfun] at hmul
    exact tendsto_nhds_unique haφ hmul
  have hβ : β = δ * γ₂ := by
    have hmul : Filter.Tendsto (fun k ↦ ((d (φ k) : ℕ) : Ω) * ((e (φ k) : ℕ) : Ω))
        Filter.atTop (nhds (δ * γ₂)) := hd.mul he
    have hfun :
        (fun k ↦ ((d (φ k) : ℕ) : Ω) * ((e (φ k) : ℕ) : Ω)) =
          fun k ↦ ((b (φ k) : ℕ) : Ω) := by
      ext k
      exact hde_eq (φ k)
    rw [hfun] at hmul
    exact tendsto_nhds_unique hbφ hmul
  exact ⟨α₁, β₁, ⟨γ₁, hα⟩, ⟨γ₂, hβ⟩⟩

/-- In a compact metric topological commutative ring containing `ℕ+` densely, every two-generated
ideal `Ideal.span {α, β}` is principal. -/
theorem isPrincipal_span_pair {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (α β : Ω) :
    (Ideal.span ({α, β} : Set Ω)).IsPrincipal := by
  obtain ⟨α₁, β₁, hα, hβ⟩ := exists_bezout_common_divisor h_dense α β
  refine ⟨⟨α₁ * α + β₁ * β, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl
    · exact hα
    · exact hβ
  · rw [Ideal.span_singleton_le_iff_mem]
    have hα_mem : α ∈ Ideal.span ({α, β} : Set Ω) :=
      Ideal.subset_span (Set.mem_insert α {β})
    have hβ_mem : β ∈ Ideal.span ({α, β} : Set Ω) :=
      Ideal.subset_span (Set.mem_insert_of_mem α rfl)
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ α₁ hα_mem) (Ideal.mul_mem_left _ β₁ hβ_mem)

/-- A compact metric topological commutative ring containing `ℕ+` densely is a Bézout ring. -/
theorem isBezout {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    IsBezout Ω :=
  IsBezout.iff_span_pair_isPrincipal.mpr (isPrincipal_span_pair h_dense)

/-- Every finitely generated ideal in a compact metric topological commutative ring containing `ℕ+`
densely is principal. -/
theorem isPrincipal_fg {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (I : Ideal Ω) (hI : I.FG) :
    I.IsPrincipal :=
  (isBezout h_dense).isPrincipal_of_FG I hI

/-! ### The GCD relation `δ ~ (α, β)` -/

/-- The greatest common divisor relation `δ ~ (α, β)` in a commutative ring `Ω`: `δ` divides both
`α` and `β` and equals a linear combination `α₁ * α + β₁ * β`. -/
@[expose] def IsRingGCD (Ω : Type*) [CommRing Ω] (δ α β : Ω) : Prop :=
  δ ∣ α ∧ δ ∣ β ∧ ∃ α₁ β₁ : Ω, δ = α₁ * α + β₁ * β

/-- Unfolding lemma for `IsRingGCD`. -/
theorem isRingGCD_def {Ω : Type*} [CommRing Ω] {δ α β : Ω} :
    IsRingGCD Ω δ α β ↔ δ ∣ α ∧ δ ∣ β ∧ ∃ α₁ β₁ : Ω, δ = α₁ * α + β₁ * β :=
  Iff.rfl

/-- If `IsRingGCD Ω δ α β`, then `δ ∣ α`. -/
theorem IsRingGCD.dvd_left {Ω : Type*} [CommRing Ω] {δ α β : Ω}
    (h : IsRingGCD Ω δ α β) : δ ∣ α :=
  h.1

/-- If `IsRingGCD Ω δ α β`, then `δ ∣ β`. -/
theorem IsRingGCD.dvd_right {Ω : Type*} [CommRing Ω] {δ α β : Ω}
    (h : IsRingGCD Ω δ α β) : δ ∣ β :=
  h.2.1

/-- Any common divisor of `α` and `β` divides any `δ` satisfying `IsRingGCD Ω δ α β`. -/
theorem IsRingGCD.dvd_of_dvd {Ω : Type*} [CommRing Ω] {δ α β γ : Ω}
    (h : IsRingGCD Ω δ α β) (hα : γ ∣ α) (hβ : γ ∣ β) : γ ∣ δ := by
  obtain ⟨_, _, α₁, β₁, rfl⟩ := h
  exact dvd_add (dvd_mul_of_dvd_right hα α₁) (dvd_mul_of_dvd_right hβ β₁)

/-- Symmetry of `IsRingGCD Ω δ` in its two arguments `(α, β)`. -/
theorem isRingGCD_comm {Ω : Type*} [CommRing Ω] {δ α β : Ω} :
    IsRingGCD Ω δ α β ↔ IsRingGCD Ω δ β α := by
  constructor <;> rintro ⟨h1, h2, α₁, β₁, h3⟩
  · exact ⟨h2, h1, β₁, α₁, by rw [add_comm, ← h3]⟩
  · exact ⟨h2, h1, β₁, α₁, by rw [add_comm, ← h3]⟩

/-- Reflexivity of `IsRingGCD`: every element `α` is a GCD of `(α, α)`. -/
theorem isRingGCD_self {Ω : Type*} [CommRing Ω] (α : Ω) :
    IsRingGCD Ω α α α :=
  ⟨dvd_rfl, dvd_rfl, 1, 0, by ring⟩

/-- `IsRingGCD Ω δ α β` holds if and only if `δ` generates the ideal `Ideal.span {α, β}`. -/
theorem isRingGCD_iff_span_eq {Ω : Type*} [CommRing Ω] {δ α β : Ω} :
    IsRingGCD Ω δ α β ↔ Ideal.span {δ} = Ideal.span {α, β} := by
  constructor
  · rintro ⟨hα, hβ, α₁, β₁, rfl⟩
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have hα_mem : α ∈ Ideal.span ({α, β} : Set Ω) :=
        Ideal.subset_span (Set.mem_insert α {β})
      have hβ_mem : β ∈ Ideal.span ({α, β} : Set Ω) :=
        Ideal.subset_span (Set.mem_insert_of_mem α rfl)
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ α₁ hα_mem) (Ideal.mul_mem_left _ β₁ hβ_mem)
    · rw [Ideal.span_le]
      intro x hx
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases hx with rfl | rfl
      · exact hα
      · exact hβ
  · intro hspan
    have hα : δ ∣ α := by
      rw [← Ideal.mem_span_singleton, hspan]
      exact Ideal.subset_span (Set.mem_insert α {β})
    have hβ : δ ∣ β := by
      rw [← Ideal.mem_span_singleton, hspan]
      exact Ideal.subset_span (Set.mem_insert_of_mem α rfl)
    have hδ : δ ∈ Ideal.span (insert α ({β} : Set Ω)) := by
      rw [← hspan]
      exact Ideal.subset_span rfl
    obtain ⟨α₁, z, hz, hcomb⟩ := Ideal.mem_span_insert.mp hδ
    obtain ⟨β₁, hβ₁⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨hα, hβ, α₁, β₁, by rw [hcomb, hβ₁]⟩

/-- Every pair of elements in a compact metric topological commutative ring containing `ℕ+`
densely admits a ring GCD `δ`. -/
theorem exists_isRingGCD {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (α β : Ω) :
    ∃ δ : Ω, IsRingGCD Ω δ α β := by
  obtain ⟨α₁, β₁, hα, hβ⟩ := exists_bezout_common_divisor h_dense α β
  exact ⟨α₁ * α + β₁ * β, hα, hβ, α₁, β₁, rfl⟩

/-- In a compact metric topological commutative ring containing `ℕ+` densely, `IsRingGCD Ω δ α β`
is equivalent to the universal property of a greatest common divisor. -/
theorem isRingGCD_iff_universal {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {δ α β : Ω} :
    IsRingGCD Ω δ α β ↔ δ ∣ α ∧ δ ∣ β ∧ ∀ γ : Ω, γ ∣ α → γ ∣ β → γ ∣ δ := by
  constructor
  · intro h
    exact ⟨h.dvd_left, h.dvd_right, fun _ hα hβ ↦ h.dvd_of_dvd hα hβ⟩
  · rintro ⟨hα, hβ, huniv⟩
    obtain ⟨α₁, β₁, hγα, hγβ⟩ := exists_bezout_common_divisor h_dense α β
    obtain ⟨c, hc⟩ := huniv (α₁ * α + β₁ * β) hγα hγβ
    refine ⟨hα, hβ, c * α₁, c * β₁, ?_⟩
    rw [hc]
    ring

/-- `IsRingGCD Ω 1 α β` is equivalent to `IsCoprime α β`. -/
@[simp]
theorem isRingGCD_one_iff {Ω : Type*} [CommRing Ω] {α β : Ω} :
    IsRingGCD Ω 1 α β ↔ IsCoprime α β := by
  constructor
  · rintro ⟨_, _, lam, sig, h⟩
    exact ⟨lam, sig, h.symm⟩
  · rintro ⟨lam, sig, h⟩
    exact ⟨one_dvd α, one_dvd β, lam, sig, h.symm⟩

/-- `IsRingGCD Ω 1 α β` holds if and only if `lam * α + sig * β = 1` for some `lam, sig : Ω`. -/
theorem isRingGCD_one_iff_exists {Ω : Type*} [CommRing Ω] {α β : Ω} :
    IsRingGCD Ω 1 α β ↔ ∃ lam sig : Ω, lam * α + sig * β = 1 :=
  isRingGCD_one_iff

/-! ### Prime dichotomy and invertibility criterion -/

private theorem exists_pnat_tendsto_not_dvd {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {p : ℕ+} {α : Ω} (hndvd : ¬ ((p : ℕ) : Ω) ∣ α) :
    ∃ b : ℕ → ℕ+,
      Filter.Tendsto (fun n ↦ ((b n : ℕ) : Ω)) Filter.atTop (nhds α) ∧
        ∀ n : ℕ, ¬ ((p : ℕ) : Ω) ∣ ((b n : ℕ) : Ω) := by
  obtain ⟨a, ha⟩ := exists_pnat_tendsto h_dense α
  have hopen : IsOpen (idealMulSet Ω 0 p)ᶜ := (isClosed_idealMulSet (Ω := Ω) 0 p).isOpen_compl
  have hmem : α ∈ (idealMulSet Ω 0 p)ᶜ := by
    intro h
    rw [mem_idealMulSet_iff, sub_zero] at h
    exact hndvd h
  have hev : ∀ᶠ n in Filter.atTop, ((a n : ℕ) : Ω) ∈ (idealMulSet Ω 0 p)ᶜ :=
    ha (hopen.mem_nhds hmem)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨fun n ↦ a (n + N), ha.comp (Filter.tendsto_add_atTop_nat N), fun n hdvd ↦ ?_⟩
  apply hN (n + N) (Nat.le_add_left N n)
  rw [mem_idealMulSet_iff, sub_zero]
  exact hdvd

private theorem isRingGCD_one_of_tendsto_coprime {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] {p : ℕ+} {α : Ω} {b : ℕ → ℕ+}
    (hb : Filter.Tendsto (fun n ↦ ((b n : ℕ) : Ω)) Filter.atTop (nhds α))
    (hcop : ∀ n : ℕ, Nat.Coprime (b n : ℕ) (p : ℕ)) :
    IsRingGCD Ω 1 α ((p : ℕ) : Ω) := by
  let l : ℕ → ℤ := fun n ↦ Nat.gcdA (b n : ℕ) (p : ℕ)
  let s : ℕ → ℤ := fun n ↦ Nat.gcdB (b n : ℕ) (p : ℕ)
  obtain ⟨⟨lam, sig⟩, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ ((l n : Ω), (s n : Ω)))
  have hlam : Filter.Tendsto (fun k ↦ (l (φ k) : Ω)) Filter.atTop (nhds lam) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hsig : Filter.Tendsto (fun k ↦ (s (φ k) : Ω)) Filter.atTop (nhds sig) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hbφ : Filter.Tendsto (fun k ↦ ((b (φ k) : ℕ) : Ω)) Filter.atTop (nhds α) :=
    hb.comp hφ.tendsto_atTop
  have hsum :
      Filter.Tendsto
        (fun k ↦ (l (φ k) : Ω) * ((b (φ k) : ℕ) : Ω) + (s (φ k) : Ω) * ((p : ℕ) : Ω))
        Filter.atTop (nhds (lam * α + sig * ((p : ℕ) : Ω))) :=
    (hlam.mul hbφ).add (hsig.mul tendsto_const_nhds)
  have hconst :
      (fun k ↦ (l (φ k) : Ω) * ((b (φ k) : ℕ) : Ω) + (s (φ k) : Ω) * ((p : ℕ) : Ω)) =
        fun _ ↦ (1 : Ω) := by
    ext k
    have hbez : (1 : ℤ) = (b (φ k) : ℕ) * l (φ k) + (p : ℕ) * s (φ k) := by
      have hg := Nat.gcd_eq_gcd_ab (b (φ k) : ℕ) (p : ℕ)
      rwa [(hcop (φ k)).gcd_eq_one, Nat.cast_one] at hg
    have hbezΩ := congrArg (Int.cast : ℤ → Ω) hbez
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hbezΩ
    rw [hbezΩ]
    ring
  rw [hconst] at hsum
  refine isRingGCD_one_iff_exists.mpr ⟨lam, sig, ?_⟩
  exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- For any positive integer prime `p` and any `α : Ω`, either `(p : Ω)` divides `α` or
`IsRingGCD Ω 1 α (p : Ω)`. -/
theorem dvd_or_isRingGCD_one_of_nat_prime {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {p : ℕ+} (hp : (p : ℕ).Prime) (α : Ω) :
    ((p : ℕ) : Ω) ∣ α ∨ IsRingGCD Ω 1 α ((p : ℕ) : Ω) := by
  by_cases hdvd : ((p : ℕ) : Ω) ∣ α
  · exact Or.inl hdvd
  · right
    obtain ⟨b, hb, hndvd⟩ := exists_pnat_tendsto_not_dvd h_dense hdvd
    refine isRingGCD_one_of_tendsto_coprime hb fun n ↦ ?_
    refine (hp.coprime_iff_not_dvd.mpr fun hpn ↦ hndvd n ?_).symm
    obtain ⟨c, hc⟩ := hpn
    exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩

/-- Prime dichotomy: for any prime `p ∈ minIdealGenSet Ω` and any `α : Ω`, either `(p : Ω)` divides
`α` or `IsRingGCD Ω 1 α (p : Ω)`. -/
theorem dvd_or_isRingGCD_one_of_prime {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {p : ℕ+} (hpA : p ∈ minIdealGenSet Ω) (hp : (p : ℕ).Prime) (α : Ω) :
    ((p : ℕ) : Ω) ∣ α ∨ IsRingGCD Ω 1 α ((p : ℕ) : Ω) := by
  by_cases hdvd : ((p : ℕ) : Ω) ∣ α
  · exact Or.inl hdvd
  · right
    obtain ⟨b, hb, hndvd⟩ := exists_pnat_tendsto_not_dvd h_dense hdvd
    have hmin := mem_minIdealGenSet_iff_minimal.mp hpA
    refine isRingGCD_one_of_tendsto_coprime hb fun n ↦ ?_
    have hndvd_pnat : ¬ p ∣ b n := mt (dvd_iff_dvd_in_ring_of_minimal hmin (b n)).mp (hndvd n)
    exact (hp.coprime_iff_not_dvd.mpr (mt PNat.dvd_iff.mpr hndvd_pnat)).symm

/-- Mutual exclusivity in the prime dichotomy: for any prime `p ∈ minIdealGenSet Ω`, `(p : Ω)`
cannot simultaneously divide `α` and satisfy `IsRingGCD Ω 1 α (p : Ω)`. -/
theorem not_dvd_and_isRingGCD_one_of_prime {Ω : Type*} [CommRing Ω]
    {p : ℕ+} (hpA : p ∈ minIdealGenSet Ω) (hp : (p : ℕ).Prime) (α : Ω) :
    ¬ (((p : ℕ) : Ω) ∣ α ∧ IsRingGCD Ω 1 α ((p : ℕ) : Ω)) := by
  rintro ⟨hdvd, hgcd⟩
  obtain ⟨lam, sig, hcomb⟩ := isRingGCD_one_iff_exists.mp hgcd
  have hp_dvd_oneΩ : ((p : ℕ) : Ω) ∣ (((1 : ℕ+) : ℕ) : Ω) := by
    rw [PNat.val_ofNat, Nat.cast_one, ← hcomb]
    exact dvd_add (dvd_mul_of_dvd_right hdvd lam) (dvd_mul_left _ sig)
  have hmin := mem_minIdealGenSet_iff_minimal.mp hpA
  have hp_dvd_one : p ∣ (1 : ℕ+) := (dvd_iff_dvd_in_ring_of_minimal hmin 1).mpr hp_dvd_oneΩ
  exact hp.not_dvd_one (PNat.dvd_iff.mp hp_dvd_one)

/-- An element `α : Ω` of a compact metric topological commutative ring is a unit if and only if
`IsRingGCD Ω 1 α (p : Ω)` holds for every prime `p ∈ minIdealGenSet Ω`. -/
theorem isUnit_iff_forall_prime_isRingGCD_one {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω] (α : Ω) :
    IsUnit α ↔ ∀ p ∈ minIdealGenSet Ω, (p : ℕ).Prime → IsRingGCD Ω 1 α ((p : ℕ) : Ω) := by
  constructor
  · intro hα p _ _
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp hα
    exact isRingGCD_one_iff_exists.mpr ⟨u, 0, by rw [zero_mul, add_zero, hu]⟩
  · intro hprimes
    have hcop_nat :
        ∀ k : ℕ, ∀ m : ℕ+, (m : ℕ) = k → m ∈ minIdealGenSet Ω → IsCoprime α ((m : ℕ) : Ω) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro m hmk hmA
        rcases lt_trichotomy (m : ℕ) 1 with hm0 | hm1 | hmgt
        · exact absurd m.pos (by omega)
        · have hm_eq : ((m : ℕ) : Ω) = 1 := by
            rw [hm1, Nat.cast_one]
          rw [hm_eq]
          exact isCoprime_one_right
        · let q : ℕ := (m : ℕ).minFac
          have hq_prime : q.Prime := Nat.minFac_prime (Nat.ne_of_gt hmgt)
          have hq_dvd : q ∣ (m : ℕ) := Nat.minFac_dvd (m : ℕ)
          let p : ℕ+ := ⟨q, hq_prime.pos⟩
          have hp_dvd : p ∣ m := PNat.dvd_iff.mpr hq_dvd
          have hpA : p ∈ minIdealGenSet Ω := isCDSet_minIdealGenSet.mem_of_dvd hmA hp_dvd
          have hp_cop : IsCoprime α ((p : ℕ) : Ω) :=
            isRingGCD_one_iff.mp (hprimes p hpA hq_prime)
          let r_nat : ℕ := (m : ℕ) / q
          have hr_pos : 0 < r_nat := Nat.div_pos (Nat.le_of_dvd m.pos hq_dvd) hq_prime.pos
          have hr_lt : r_nat < k := by
            rw [← hmk]
            exact Nat.div_lt_self m.pos hq_prime.one_lt
          let r : ℕ+ := ⟨r_nat, hr_pos⟩
          have hr_mul : r_nat * q = (m : ℕ) := Nat.div_mul_cancel hq_dvd
          have hr_dvd : r ∣ m := PNat.dvd_iff.mpr ⟨q, hr_mul.symm⟩
          have hrA : r ∈ minIdealGenSet Ω := isCDSet_minIdealGenSet.mem_of_dvd hmA hr_dvd
          have hr_cop : IsCoprime α ((r : ℕ) : Ω) := ih r_nat hr_lt r rfl hrA
          have hm_cast : ((m : ℕ) : Ω) = ((p : ℕ) : Ω) * ((r : ℕ) : Ω) := by
            have hnat : (m : ℕ) = (p : ℕ) * (r : ℕ) := (Nat.mul_div_cancel' hq_dvd).symm
            simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hnat
          rw [hm_cast]
          exact hp_cop.mul_right hr_cop
    have hcop_all : ∀ m ∈ minIdealGenSet Ω, IsCoprime α ((m : ℕ) : Ω) :=
      fun m hmA ↦ hcop_nat (m : ℕ) m rfl hmA
    obtain ⟨xseq, hxseq, γ, hlim⟩ := exists_strictMono_tendsto (Ω := Ω)
    let a : ℕ → ℕ+ := fun n ↦ diffSeq xseq hxseq ⟨n + 1, Nat.succ_pos n⟩
    have h_to_pnat : Filter.Tendsto (fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨(b : ℕ), fun n hn ↦ Nat.le_succ_of_le hn⟩
    have ha : Filter.Tendsto (fun n ↦ ((a n : ℕ) : Ω)) Filter.atTop (nhds 0) :=
      (tendsto_diffSeq_zero hxseq hlim).comp h_to_pnat
    have hex_comb : ∀ n : ℕ, ∃ lam sig : Ω, lam * α + sig * ((a n : ℕ) : Ω) = 1 := by
      intro n
      let m : ℕ+ := minIdealGen Ω (a n)
      obtain ⟨lam, σ, hcomb⟩ := hcop_all m (minIdealGen_mem_minIdealGenSet Ω (a n))
      have hm_dvd : ((a n : ℕ) : Ω) ∣ ((m : ℕ) : Ω) := by
        rw [← Ideal.mem_span_singleton, ← span_minIdealGen Ω (a n)]
        exact Ideal.subset_span rfl
      obtain ⟨τ, hτ⟩ := hm_dvd
      refine ⟨lam, σ * τ, ?_⟩
      rw [← hcomb, hτ]
      ring
    choose l s hls using hex_comb
    obtain ⟨⟨lam, sig⟩, -, φ, hφ, hlim_ls⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (l n, s n))
    have hl : Filter.Tendsto (fun k ↦ l (φ k)) Filter.atTop (nhds lam) :=
      continuous_fst.continuousAt.tendsto.comp hlim_ls
    have hs : Filter.Tendsto (fun k ↦ s (φ k)) Filter.atTop (nhds sig) :=
      continuous_snd.continuousAt.tendsto.comp hlim_ls
    have haφ : Filter.Tendsto (fun k ↦ ((a (φ k) : ℕ) : Ω)) Filter.atTop (nhds 0) :=
      ha.comp hφ.tendsto_atTop
    have hsum : Filter.Tendsto (fun k ↦ l (φ k) * α + s (φ k) * ((a (φ k) : ℕ) : Ω))
        Filter.atTop (nhds (lam * α + sig * 0)) :=
      (hl.mul tendsto_const_nhds).add (hs.mul haφ)
    have hconst :
        (fun k ↦ l (φ k) * α + s (φ k) * ((a (φ k) : ℕ) : Ω)) = fun _ ↦ (1 : Ω) := by
      ext k
      exact hls (φ k)
    rw [hconst, mul_zero, add_zero] at hsum
    have hunit_eq : lam * α = 1 := tendsto_nhds_unique hsum tendsto_const_nhds
    exact isUnit_iff_exists_inv'.mpr ⟨lam, hunit_eq⟩

/-- In a compact metric topological commutative ring containing `ℕ+` densely, an element `α : Ω`
is a unit if and only if no prime `p ∈ minIdealGenSet Ω` divides `α` in `Ω`. -/
theorem isUnit_iff_forall_prime_not_dvd {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) (α : Ω) :
    IsUnit α ↔ ∀ p ∈ minIdealGenSet Ω, (p : ℕ).Prime → ¬ (((p : ℕ) : Ω) ∣ α) := by
  rw [isUnit_iff_forall_prime_isRingGCD_one]
  refine ⟨fun h p hpA hp hdvd ↦ ?_, fun h p hpA hp ↦ ?_⟩
  · exact not_dvd_and_isRingGCD_one_of_prime hpA hp α ⟨hdvd, h p hpA hp⟩
  · exact (dvd_or_isRingGCD_one_of_prime h_dense hpA hp α).resolve_left (h p hpA hp)

/-! ### Principality of closed ideals -/

/-- For every `α : Ω` in a compact metric topological commutative ring, the set of divisors
`{γ : Ω | γ ∣ α}` is closed. -/
theorem isClosed_dvdSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (α : Ω) :
    IsClosed {γ : Ω | γ ∣ α} := by
  let S : Set (Ω × Ω) := {q : Ω × Ω | q.1 * q.2 = α}
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage (continuous_fst.mul continuous_snd)
  have hS_compact : IsCompact S := hS_closed.isCompact
  have himg : Prod.fst '' S = {γ : Ω | γ ∣ α} := by
    ext γ
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨b, hab.symm⟩
    · rintro ⟨b, hb⟩
      exact ⟨(γ, b), hb.symm, rfl⟩
  rw [← himg]
  exact (hS_compact.image continuous_fst).isClosed

/-- Every closed ideal in a compact metric topological commutative ring containing `ℕ+` densely
is generated by a single element. -/
theorem exists_eq_span_singleton_of_isClosed_ideal {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (I : Ideal Ω) (hI : IsClosed (I : Set Ω)) :
    ∃ γ : Ω, I = Ideal.span {γ} := by
  let I_sub : I → Set Ω := fun α ↦ (I : Set Ω) ∩ {γ : Ω | γ ∣ (α : Ω)}
  have hclosed : ∀ α : I, IsClosed (I_sub α) := fun α ↦ hI.inter (isClosed_dvdSet (α : Ω))
  have hfin : ∀ t : Finset I, ∃ δ ∈ I, ∀ α ∈ t, δ ∣ (α : Ω) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨0, I.zero_mem, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert a s ha ih =>
      obtain ⟨δ₁, hδ₁_mem, hδ₁_dvd⟩ := ih
      obtain ⟨u, v, hda, hd₁⟩ := exists_bezout_common_divisor h_dense (a : Ω) δ₁
      refine ⟨u * (a : Ω) + v * δ₁,
        I.add_mem (I.mul_mem_left u a.2) (I.mul_mem_left v hδ₁_mem), fun α hα ↦ ?_⟩
      rcases Finset.mem_insert.mp hα with rfl | hαs
      · exact hda
      · exact hd₁.trans (hδ₁_dvd α hαs)
  have hnonempty : ∀ t : Finset I, (Set.univ ∩ ⋂ α ∈ t, I_sub α).Nonempty := by
    intro t
    obtain ⟨δ, hδ_mem, hδ_dvd⟩ := hfin t
    refine ⟨δ, Set.mem_univ δ, Set.mem_iInter₂.mpr fun α hα ↦ ⟨hδ_mem, hδ_dvd α hα⟩⟩
  obtain ⟨γ, -, hγ_inter⟩ := isCompact_univ.inter_iInter_nonempty I_sub hclosed hnonempty
  have hγ_mem : γ ∈ I := (Set.mem_iInter.mp hγ_inter ⟨0, I.zero_mem⟩).1
  refine ⟨γ, le_antisymm ?_ (by rw [Ideal.span_singleton_le_iff_mem]; exact hγ_mem)⟩
  intro x hx
  rw [Ideal.mem_span_singleton]
  exact (Set.mem_iInter.mp hγ_inter ⟨x, hx⟩).2

/-- Every closed ideal in a compact metric topological commutative ring containing `ℕ+` densely
is principal. -/
theorem isPrincipal_of_isClosed_ideal {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (I : Ideal Ω) (hI : IsClosed (I : Set Ω)) :
    I.IsPrincipal :=
  ⟨exists_eq_span_singleton_of_isClosed_ideal h_dense I hI⟩

end Papers.arxiv_1512_05694

end
