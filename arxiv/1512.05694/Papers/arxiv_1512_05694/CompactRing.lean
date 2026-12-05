module

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_1512_05694.PolyadicNorm

/-!
# Compact Metric Topological Semirings Containing `ℕ+` Densely

Formalization of the structure theory of a compact metric topological commutative semiring `Ω`
containing the positive integers `ℕ+` densely: constructing additive inverses so `Ω` becomes a
compact topological commutative ring, establishing convergence of `diffSeq` (`a_n = x_{2n} - x_n`),
proving closure and clopenness of arithmetic progressions `r + mΩ`, the minimal ideal-generator
criterion (Lemma 1), the CD-set `minIdealGenSet Ω` of minimal generators, triviality of the
intersection of principal ideals `⋂ m ∈ minIdealGenSet Ω, mΩ = {0}`, infinitude of
`minIdealGenSet Ω`, the divisibility convergence criterion, and metrization of the topology by
the generalized polyadic norm `compactRingNorm` (Theorem 1).

## Main declarations

* `Papers.arxiv_1512_05694.pnatCast_ne_zero`, `Papers.arxiv_1512_05694.exists_add_inv_one`,
  `Papers.arxiv_1512_05694.exists_add_inv`, `Papers.arxiv_1512_05694.toCommRing`,
  `Papers.arxiv_1512_05694.isTopologicalRing_toCommRing`: additive inverses and the induced
  compact topological commutative ring structure on `Ω`.
* `Papers.arxiv_1512_05694.diffSeq`, `Papers.arxiv_1512_05694.le_diffSeq`,
  `Papers.arxiv_1512_05694.tendsto_diffSeq_zero`,
  `Papers.arxiv_1512_05694.tendsto_diffSeq_zero_of_commSemiring`,
  `Papers.arxiv_1512_05694.exists_strictMono_tendsto`: divergent difference sequences
  `a_n = x_{2n} - x_n` tending to `0`.
* `Papers.arxiv_1512_05694.idealMulSet`, `Papers.arxiv_1512_05694.closure_arithProg`,
  `Papers.arxiv_1512_05694.iUnion_fin_idealMulSet`: principal ideal cosets `r + mΩ`, closures of
  arithmetic progressions, and finite coset covers.
* `Papers.arxiv_1512_05694.dvd_iff_dvd_in_ring_of_minimal`, `Papers.arxiv_1512_05694.minIdealGen`,
  `Papers.arxiv_1512_05694.span_minIdealGen`, `Papers.arxiv_1512_05694.minIdealGen_le_of_span_eq`,
  `Papers.arxiv_1512_05694.minIdealGen_dvd`, `Papers.arxiv_1512_05694.minIdealGenSet`,
  `Papers.arxiv_1512_05694.pairwiseDisjoint_idealMulSet_of_mem`,
  `Papers.arxiv_1512_05694.isClopen_idealMulSet`, `Papers.arxiv_1512_05694.isCDSet_minIdealGenSet`:
  minimal ideal generators, disjointness, clopenness, and the CD-set property.
* `Papers.arxiv_1512_05694.iInter_span_eq_zero_of_tendsto`,
  `Papers.arxiv_1512_05694.iInter_minIdealGenSet_eq_zero`,
  `Papers.arxiv_1512_05694.infinite_minIdealGenSet`,
  `Papers.arxiv_1512_05694.tendsto_zero_iff_forall_dvd`,
  `Papers.arxiv_1512_05694.tendsto_iff_forall_sub_dvd`: triviality of `⋂ m ∈ 𝒜, mΩ`, infinitude of
  `𝒜`, and convergence via congruences.
* `Papers.arxiv_1512_05694.minIdealGenEnum`, `Papers.arxiv_1512_05694.minIdealGenLcm`,
  `Papers.arxiv_1512_05694.isCofinalSeq_minIdealGenLcm`, `Papers.arxiv_1512_05694.compactRingNorm`,
  `Papers.arxiv_1512_05694.compactRingDist`, `Papers.arxiv_1512_05694.compactRingDist_equiv_dist`,
  `Papers.arxiv_1512_05694.compactRingDist_uniformEquiv_dist`: enumeration, LCM sequence,
  generalized polyadic metric on `Ω`, and metric equivalence with the given metric.
* `Papers.arxiv_1512_05694.literalLine190Term`,
  `Papers.arxiv_1512_05694.not_summable_literalLine190Term_one`,
  `Papers.arxiv_1512_05694.polyadicIntegers_not_summable_literalLine190Term`: formal disproof of
  summability for the literal `2^{-n}` denominator on line 190 of the source, and its instantiation
  on `PolyadicIntegers`.

## Source correspondence

`arXiv:1512.05694v1` (`main.tex`, lines 129–196):

* Lines 129–144 (Equation (1) and additive inverses): `Papers.arxiv_1512_05694.pnatCast_ne_zero`,
  `Papers.arxiv_1512_05694.exists_add_inv_one`, `Papers.arxiv_1512_05694.exists_add_inv`,
  `Papers.arxiv_1512_05694.toCommRing`, `Papers.arxiv_1512_05694.isTopologicalRing_toCommRing`,
  `Papers.arxiv_1512_05694.diffSeq`, `Papers.arxiv_1512_05694.le_diffSeq`,
  `Papers.arxiv_1512_05694.tendsto_diffSeq_zero`,
  `Papers.arxiv_1512_05694.exists_strictMono_tendsto`.
* Lines 146–153 (closures of progressions and Equation (2)): `Papers.arxiv_1512_05694.idealMulSet`,
  `Papers.arxiv_1512_05694.closure_arithProg`, `Papers.arxiv_1512_05694.iUnion_fin_idealMulSet`.
* Lines 155–162 (Lemma 1): `Papers.arxiv_1512_05694.dvd_iff_dvd_in_ring_of_minimal`.
* Lines 164–170 (`g(n)`, `𝒜`, clopenness, and `𝒜` is a CD-set):
  `Papers.arxiv_1512_05694.minIdealGen`, `Papers.arxiv_1512_05694.minIdealGenSet`,
  `Papers.arxiv_1512_05694.pairwiseDisjoint_idealMulSet_of_mem`,
  `Papers.arxiv_1512_05694.isClopen_idealMulSet`, `Papers.arxiv_1512_05694.isCDSet_minIdealGenSet`.
* Lines 171–186 (Equation (3), `𝒜` infinite, convergence criteria):
  `Papers.arxiv_1512_05694.iInter_span_eq_zero_of_tendsto`,
  `Papers.arxiv_1512_05694.iInter_minIdealGenSet_eq_zero`,
  `Papers.arxiv_1512_05694.infinite_minIdealGenSet`,
  `Papers.arxiv_1512_05694.tendsto_zero_iff_forall_dvd`,
  `Papers.arxiv_1512_05694.tendsto_iff_forall_sub_dvd`.
* Lines 188–196 (enumeration, LCM sequence, norm, and Theorem 1):
  `Papers.arxiv_1512_05694.minIdealGenEnum`, `Papers.arxiv_1512_05694.minIdealGenLcm`,
  `Papers.arxiv_1512_05694.isCofinalSeq_minIdealGenLcm`, `Papers.arxiv_1512_05694.compactRingNorm`,
  `Papers.arxiv_1512_05694.compactRingDist`, `Papers.arxiv_1512_05694.compactRingDist_equiv_dist`,
  `Papers.arxiv_1512_05694.compactRingDist_uniformEquiv_dist`.

## Formalization notes

* Line 190 of `main.tex` (`arXiv:1512.05694v1`) prints `2^{-n}` in the denominator of the series
  defining `‖α‖_𝒜` instead of `2^n` (compare line 120, which prints `2^n`). With the literal
  `2^{-n}` denominator, the series diverges at `α = 1`:
  `Papers.arxiv_1512_05694.literalLine190Term`,
  `Papers.arxiv_1512_05694.not_summable_literalLine190Term_one`, and
  `Papers.arxiv_1512_05694.polyadicIntegers_not_summable_literalLine190Term`. Theorem 1 is
  formalized with the amended `2^n` denominator in `Papers.arxiv_1512_05694.compactRingNorm`.
-/

public section

namespace Papers.arxiv_1512_05694

/-! ### Part A: Compact metric semiring to topological ring and difference sequences -/

section Semiring

/-- If `ℕ+ → Ω` is injective into a semiring `Ω`, then no positive integer casts to `0`. -/
theorem pnatCast_ne_zero {Ω : Type*} [Semiring Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) (n : ℕ+) :
    ((n : ℕ) : Ω) ≠ 0 := by
  intro h0
  have h2 : (((2 * n : ℕ+) : ℕ) : Ω) = ((n : ℕ) : Ω) := by
    rw [PNat.mul_coe, Nat.cast_mul, h0, mul_zero]
  have heq : 2 * n = n := h_inj h2
  have hlt : n < 2 * n := by
    rw [← PNat.coe_lt_coe, PNat.mul_coe, PNat.val_ofNat]
    have := n.pos
    omega
  exact hlt.ne' heq

private theorem tendsto_pnat_cast_atTop :
    Filter.Tendsto (fun n : ℕ+ ↦ (n : ℕ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨⟨b + 1, Nat.succ_pos b⟩, fun a ha ↦ ?_⟩
  have hle : b + 1 ≤ (a : ℕ) := ha
  exact Nat.le_of_succ_le hle

/-- In a compact metric topological semiring containing `ℕ+` injectively and densely, `-1` exists
as an element `β` with `β + 1 = 0`. -/
theorem exists_add_inv_one {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommSemiring Ω]
    [IsTopologicalSemiring Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    ∃ β : Ω, β + 1 = 0 := by
  have h0_mem : (0 : Ω) ∈ closure (Set.range (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) := by
    rw [h_dense.closure_range]
    trivial
  obtain ⟨u, hu_mem, hc_lim⟩ := mem_closure_iff_seq_limit.mp h0_mem
  choose c hc_eq using hu_mem
  have hc : Filter.Tendsto (fun k ↦ ((c k : ℕ) : Ω)) Filter.atTop (nhds 0) := by
    simpa only [hc_eq] using hc_lim
  have h1_ne : (0 : Ω) ≠ ((1 : ℕ+) : ℕ) := (pnatCast_ne_zero h_inj 1).symm
  have hev_ne : ∀ᶠ k in Filter.atTop, ((c k : ℕ) : Ω) ≠ (((1 : ℕ+) : ℕ) : Ω) :=
    hc.eventually_ne h1_ne
  rw [Filter.eventually_atTop] at hev_ne
  obtain ⟨k₀, hk₀⟩ := hev_ne
  have hge2 : ∀ k : ℕ, 2 ≤ (c (k + k₀) : ℕ) := by
    intro k
    have hne : c (k + k₀) ≠ 1 := fun heq ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k) (by rw [heq])
    have h1 : 1 ≤ (c (k + k₀) : ℕ) := (c (k + k₀)).pos
    have hne_nat : (c (k + k₀) : ℕ) ≠ 1 := fun h ↦ hne (PNat.eq h)
    omega
  let d : ℕ → ℕ+ := fun k ↦ ⟨(c (k + k₀) : ℕ) - 1, Nat.sub_pos_of_lt (hge2 k)⟩
  obtain ⟨β, -, φ, hφ, hβ⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ ((d k : ℕ) : Ω))
  refine ⟨β, ?_⟩
  have h_add :
      Filter.Tendsto (fun k ↦ ((d (φ k) : ℕ) : Ω) + 1) Filter.atTop (nhds (β + 1)) :=
    hβ.add tendsto_const_nhds
  have h_eq : (fun k ↦ ((d (φ k) : ℕ) : Ω) + 1) = fun k ↦ ((c (φ k + k₀) : ℕ) : Ω) := by
    ext k
    have h1 : 1 ≤ (c (φ k + k₀) : ℕ) := (c (φ k + k₀)).pos
    have hnat : ((c (φ k + k₀) : ℕ) - 1) + 1 = (c (φ k + k₀) : ℕ) := Nat.sub_add_cancel h1
    change (((c (φ k + k₀) : ℕ) - 1 : ℕ) : Ω) + 1 = ((c (φ k + k₀) : ℕ) : Ω)
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → Ω) hnat
  have h_subseq : Filter.Tendsto (fun k ↦ φ k + k₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun k hk ↦ le_trans hk (le_trans (hφ.id_le k) (Nat.le_add_right _ _))⟩
  have h_zero : Filter.Tendsto (fun k ↦ ((c (φ k + k₀) : ℕ) : Ω)) Filter.atTop (nhds 0) :=
    hc.comp h_subseq
  rw [h_eq] at h_add
  exact tendsto_nhds_unique h_add h_zero

/-- Every element of a compact metric topological semiring containing `ℕ+` injectively and densely
admits an additive inverse. -/
theorem exists_add_inv {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommSemiring Ω]
    [IsTopologicalSemiring Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (x : Ω) : ∃ y : Ω, x + y = 0 := by
  obtain ⟨β, hβ⟩ := exists_add_inv_one h_inj h_dense
  refine ⟨β * x, ?_⟩
  calc
    x + β * x = 1 * x + β * x := by rw [one_mul]
    _ = (1 + β) * x := (add_mul 1 β x).symm
    _ = (β + 1) * x := by rw [add_comm]
    _ = 0 * x := by rw [hβ]
    _ = 0 := zero_mul x

/-- Commutative ring structure on a compact metric topological commutative semiring `Ω` containing
`ℕ+` injectively and densely, extending the existing `CommSemiring Ω` instance. -/
@[instance_reducible, expose] noncomputable def toCommRing (Ω : Type*) [MetricSpace Ω]
    [CompactSpace Ω] [CommSemiring Ω] [IsTopologicalSemiring Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) : CommRing Ω :=
  let β : Ω := Classical.choose (exists_add_inv_one h_inj h_dense)
  have hβ : β + 1 = 0 := Classical.choose_spec (exists_add_inv_one h_inj h_dense)
  { ‹CommSemiring Ω› with
    neg := fun x ↦ β * x
    sub := fun x y ↦ x + β * y
    zsmul := @zsmulRec Ω ⟨0⟩ ⟨(· + ·)⟩ ⟨fun x ↦ β * x⟩ ‹CommSemiring Ω›.nsmul
    zsmul_zero' := fun x ↦ ‹CommSemiring Ω›.nsmul_zero x
    zsmul_succ' := fun n x ↦ ‹CommSemiring Ω›.nsmul_succ n x
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := fun x ↦ by
      calc
        β * x + x = β * x + 1 * x := by rw [one_mul]
        _ = (β + 1) * x := (add_mul β 1 x).symm
        _ = 0 * x := by rw [hβ]
        _ = 0 := zero_mul x
    sub_eq_add_neg := fun _ _ ↦ rfl }

/-- The `CommRing` instance `toCommRing Ω h_inj h_dense` is a topological ring. -/
theorem isTopologicalRing_toCommRing (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [CommSemiring Ω] [IsTopologicalSemiring Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    @IsTopologicalRing Ω _ (toCommRing Ω h_inj h_dense).toNonAssocRing.toNonUnitalNonAssocRing :=
  let _ : CommRing Ω := toCommRing Ω h_inj h_dense
  IsTopologicalSemiring.toIsTopologicalRing ‹IsTopologicalSemiring Ω›

end Semiring

/-! ### Difference sequences and Equation (1) -/

section DiffSeq

private theorem strictMono_pnat_add_le {x : ℕ → ℕ+} (hx : StrictMono x) (m k : ℕ) :
    (x m : ℕ) + k ≤ (x (m + k) : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : (x (m + k) : ℕ) < (x (m + (k + 1)) : ℕ) :=
      hx (show m + k < m + (k + 1) by omega)
    omega

/-- The positive difference sequence `n ↦ x (2n) - x n` associated with a strictly increasing
sequence `x : ℕ → ℕ+`. -/
@[expose] def diffSeq (x : ℕ → ℕ+) (hx : StrictMono x) (n : ℕ+) : ℕ+ :=
  ⟨(x (2 * (n : ℕ)) : ℕ) - (x (n : ℕ) : ℕ),
    Nat.sub_pos_of_lt (hx (show (n : ℕ) < 2 * (n : ℕ) by have := n.pos; omega))⟩

/-- Coercion of `diffSeq x hx n` to `ℕ`. -/
@[simp]
theorem coe_diffSeq (x : ℕ → ℕ+) (hx : StrictMono x) (n : ℕ+) :
    (diffSeq x hx n : ℕ) = (x (2 * (n : ℕ)) : ℕ) - (x (n : ℕ) : ℕ) :=
  rfl

/-- Each term `diffSeq x hx n` is at least `n`. -/
theorem le_diffSeq (x : ℕ → ℕ+) (hx : StrictMono x) (n : ℕ+) :
    (n : ℕ) ≤ (diffSeq x hx n : ℕ) := by
  rw [coe_diffSeq]
  have h := strictMono_pnat_add_le hx (n : ℕ) (n : ℕ)
  rw [show (n : ℕ) + (n : ℕ) = 2 * (n : ℕ) by omega] at h
  omega

/-- If `((x n : ℕ) : Ω)` converges in a topological ring `Ω`, then
`((diffSeq x hx n : ℕ) : Ω)` converges to `0`. -/
theorem tendsto_diffSeq_zero {Ω : Type*} [TopologicalSpace Ω] [Ring Ω] [IsTopologicalRing Ω]
    {x : ℕ → ℕ+} (hx : StrictMono x) {α : Ω}
    (hlim : Filter.Tendsto (fun n ↦ ((x n : ℕ) : Ω)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((diffSeq x hx n : ℕ) : Ω)) Filter.atTop (nhds 0) := by
  have h2n : Filter.Tendsto (fun n : ℕ+ ↦ 2 * (n : ℕ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⟨b + 1, Nat.succ_pos b⟩, fun a ha ↦ ?_⟩
    have hle : b + 1 ≤ (a : ℕ) := ha
    omega
  have h1 : Filter.Tendsto (fun n : ℕ+ ↦ ((x (2 * (n : ℕ)) : ℕ) : Ω)) Filter.atTop (nhds α) :=
    hlim.comp h2n
  have h2 : Filter.Tendsto (fun n : ℕ+ ↦ ((x (n : ℕ) : ℕ) : Ω)) Filter.atTop (nhds α) :=
    hlim.comp tendsto_pnat_cast_atTop
  have hsub :
      Filter.Tendsto (fun n : ℕ+ ↦ ((x (2 * (n : ℕ)) : ℕ) : Ω) - ((x (n : ℕ) : ℕ) : Ω))
        Filter.atTop (nhds (α - α)) :=
    h1.sub h2
  rw [sub_self] at hsub
  have heq :
      (fun n : ℕ+ ↦ ((diffSeq x hx n : ℕ) : Ω)) =
        fun n : ℕ+ ↦ ((x (2 * (n : ℕ)) : ℕ) : Ω) - ((x (n : ℕ) : ℕ) : Ω) := by
    ext n
    have hle : (x (n : ℕ) : ℕ) ≤ (x (2 * (n : ℕ)) : ℕ) :=
      hx (show (n : ℕ) < 2 * (n : ℕ) by have := n.pos; omega) |>.le
    rw [coe_diffSeq, Nat.cast_sub hle]
  rwa [heq]

/-- In a compact metric topological commutative semiring containing `ℕ+` injectively and densely,
convergence of `((x n : ℕ) : Ω)` implies convergence of `((diffSeq x hx n : ℕ) : Ω)` to `0`. -/
theorem tendsto_diffSeq_zero_of_commSemiring {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommSemiring Ω] [IsTopologicalSemiring Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {x : ℕ → ℕ+} (hx : StrictMono x) {α : Ω}
    (hlim : Filter.Tendsto (fun n ↦ ((x n : ℕ) : Ω)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((diffSeq x hx n : ℕ) : Ω)) Filter.atTop (nhds 0) :=
  let _ : CommRing Ω := toCommRing Ω h_inj h_dense
  have _ : IsTopologicalRing Ω := isTopologicalRing_toCommRing Ω h_inj h_dense
  tendsto_diffSeq_zero hx hlim

/-- In any compact metric semiring `Ω`, there exists a strictly increasing sequence `x : ℕ → ℕ+`
whose image in `Ω` converges. -/
theorem exists_strictMono_tendsto {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [Semiring Ω] :
    ∃ x : ℕ → ℕ+, StrictMono x ∧
      ∃ α : Ω, Filter.Tendsto (fun n ↦ ((x n : ℕ) : Ω)) Filter.atTop (nhds α) := by
  let seq : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  obtain ⟨α, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ ((seq k : ℕ) : Ω))
  refine ⟨fun k ↦ seq (φ k), ?_, α, hlim⟩
  intro a b hab
  rw [← PNat.coe_lt_coe]
  change φ a + 1 < φ b + 1
  exact Nat.succ_lt_succ (hφ hab)

end DiffSeq

/-! ### Part B: Progressions, Equation (2), Lemma 1, minimal generators, and clopenness -/

section IdealMulSet

/-- The principal ideal coset `r + mΩ = {x ∈ Ω | x - r ∈ mΩ}`. -/
@[expose] def idealMulSet (Ω : Type*) [CommRing Ω] (r : Ω) (m : ℕ+) : Set Ω :=
  {x : Ω | x - r ∈ (Ideal.span {((m : ℕ) : Ω)} : Set Ω)}

/-- Membership in `idealMulSet Ω r m` is divisibility of `x - r` by `(m : Ω)`. -/
@[simp]
theorem mem_idealMulSet_iff {Ω : Type*} [CommRing Ω] {r x : Ω} {m : ℕ+} :
    x ∈ idealMulSet Ω r m ↔ ((m : ℕ) : Ω) ∣ x - r :=
  Ideal.mem_span_singleton

/-- At `r = 0`, `idealMulSet Ω 0 m` coincides with the principal ideal generated by `(m : Ω)`. -/
theorem idealMulSet_zero_eq (Ω : Type*) [CommRing Ω] (m : ℕ+) :
    idealMulSet Ω 0 m = (Ideal.span {((m : ℕ) : Ω)} : Set Ω) := by
  ext x
  simp [Ideal.mem_span_singleton]

private theorem idealMulSet_eq_range (Ω : Type*) [CommRing Ω] (r : Ω) (m : ℕ+) :
    idealMulSet Ω r m = Set.range (fun y : Ω ↦ r + y * ((m : ℕ) : Ω)) := by
  ext x
  rw [mem_idealMulSet_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    dsimp only
    rw [mul_comm, ← hy]
    ring
  · rintro ⟨y, rfl⟩
    exact ⟨y, by ring⟩

/-- Every principal ideal coset `idealMulSet Ω r m` in a compact metric topological ring is
closed. -/
theorem isClosed_idealMulSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] (r : Ω) (m : ℕ+) :
    IsClosed (idealMulSet Ω r m) := by
  rw [idealMulSet_eq_range]
  exact (isCompact_range (continuous_const.add (continuous_id.mul continuous_const))).isClosed

/-- In a compact metric topological ring containing `ℕ+` densely, the closure of the arithmetic
progression `r + mℕ+` is `idealMulSet Ω r m`. -/
theorem closure_arithProg {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (r : Ω) (m : ℕ+) :
    closure {x : Ω | ∃ k : ℕ+, x = r + ((k : ℕ) : Ω) * ((m : ℕ) : Ω)} = idealMulSet Ω r m := by
  let S : Set Ω := {x : Ω | ∃ k : ℕ+, x = r + ((k : ℕ) : Ω) * ((m : ℕ) : Ω)}
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_idealMulSet r m)
    rintro _ ⟨k, rfl⟩
    rw [mem_idealMulSet_iff]
    exact ⟨((k : ℕ) : Ω), by ring⟩
  · intro x hx
    rw [idealMulSet_eq_range] at hx
    obtain ⟨y, rfl⟩ := hx
    let f : Ω → Ω := fun z ↦ r + z * ((m : ℕ) : Ω)
    have hf : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
    have hy : y ∈ closure (Set.range (fun k : ℕ+ ↦ ((k : ℕ) : Ω))) := by
      rw [h_dense.closure_range]
      trivial
    have himg : f '' Set.range (fun k : ℕ+ ↦ ((k : ℕ) : Ω)) = S := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, S, Set.mem_ofPred_eq, f]
      exact exists_congr fun k ↦ eq_comm
    have hmem : f y ∈ closure (f '' Set.range (fun k : ℕ+ ↦ ((k : ℕ) : Ω))) :=
      image_closure_subset_closure_image hf (Set.mem_image_of_mem f hy)
    rw [himg] at hmem
    exact hmem

/-- In a compact metric topological commutative ring containing `ℕ+` densely, the principal ideal
cosets `r + mΩ` for `0 ≤ r < m` cover `Ω`. -/
theorem iUnion_fin_idealMulSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (m : ℕ+) :
    ⋃ r : Fin m, idealMulSet Ω ((r : ℕ) : Ω) m = Set.univ := by
  let U : Set Ω := ⋃ r : Fin m, idealMulSet Ω ((r : ℕ) : Ω) m
  have hclosed : IsClosed U := isClosed_iUnion_of_finite fun r ↦ isClosed_idealMulSet _ m
  have hsub : Set.range (fun n : ℕ+ ↦ ((n : ℕ) : Ω)) ⊆ U := by
    rintro _ ⟨n, rfl⟩
    let r : Fin m := ⟨(n : ℕ) % (m : ℕ), Nat.mod_lt (n : ℕ) m.pos⟩
    refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    rw [mem_idealMulSet_iff]
    refine ⟨(((n : ℕ) / (m : ℕ) : ℕ) : Ω), ?_⟩
    have hdiv : (m : ℕ) * ((n : ℕ) / (m : ℕ)) + (r : ℕ) = (n : ℕ) :=
      Nat.div_add_mod (n : ℕ) (m : ℕ)
    have hdivΩ : ((m : ℕ) : Ω) * (((n : ℕ) / (m : ℕ) : ℕ) : Ω) + ((r : ℕ) : Ω) =
        ((n : ℕ) : Ω) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hdiv
    dsimp only
    rw [← hdivΩ]
    ring
  rw [← Set.univ_subset_iff, ← h_dense.closure_range]
  exact closure_minimal hsub hclosed

/-- If `m` is minimal among positive generators of the principal ideal `mΩ` in a commutative ring
`Ω`, then `m ∣ a` in `ℕ+` if and only if `(m : Ω) ∣ (a : Ω)` in `Ω`. -/
theorem dvd_iff_dvd_in_ring_of_minimal {Ω : Type*} [CommRing Ω] {m : ℕ+}
    (hm : ∀ k : ℕ+, Ideal.span {((k : ℕ) : Ω)} = Ideal.span {((m : ℕ) : Ω)} → m ≤ k)
    (a : ℕ+) :
    m ∣ a ↔ ((m : ℕ) : Ω) ∣ ((a : ℕ) : Ω) := by
  constructor
  · intro hma
    obtain ⟨c, hc⟩ := PNat.dvd_iff.mp hma
    exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩
  · intro hmaΩ
    let d : ℕ+ := ⟨Nat.gcd (a : ℕ) (m : ℕ), Nat.gcd_pos_of_pos_right (a : ℕ) m.pos⟩
    have hd_dvd_a : d ∣ a := PNat.dvd_iff.mpr (Nat.gcd_dvd_left (a : ℕ) (m : ℕ))
    have hd_dvd_m : d ∣ m := PNat.dvd_iff.mpr (Nat.gcd_dvd_right (a : ℕ) (m : ℕ))
    have hm_dvd_dΩ : ((m : ℕ) : Ω) ∣ ((d : ℕ) : Ω) := by
      have hbez : ((d : ℕ) : ℤ) =
          (a : ℤ) * Nat.gcdA (a : ℕ) (m : ℕ) + (m : ℤ) * Nat.gcdB (a : ℕ) (m : ℕ) := by
        simpa [d] using Nat.gcd_eq_gcd_ab (a : ℕ) (m : ℕ)
      have hbezΩ : ((d : ℕ) : Ω) =
          ((a : ℕ) : Ω) * (Nat.gcdA (a : ℕ) (m : ℕ) : Ω) +
            ((m : ℕ) : Ω) * (Nat.gcdB (a : ℕ) (m : ℕ) : Ω) := by
        have h := congrArg (Int.cast : ℤ → Ω) hbez
        simpa using h
      rw [hbezΩ]
      exact dvd_add (dvd_mul_of_dvd_left hmaΩ _) (dvd_mul_right _ _)
    have hd_dvd_mΩ : ((d : ℕ) : Ω) ∣ ((m : ℕ) : Ω) := by
      obtain ⟨c, hc⟩ := PNat.dvd_iff.mp hd_dvd_m
      exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩
    have hspan : Ideal.span {((d : ℕ) : Ω)} = Ideal.span {((m : ℕ) : Ω)} :=
      le_antisymm (Ideal.span_singleton_le_span_singleton.mpr hm_dvd_dΩ)
        (Ideal.span_singleton_le_span_singleton.mpr hd_dvd_mΩ)
    have hmd : m ≤ d := hm d hspan
    have hdm : d ≤ m := PNat.le_of_dvd hd_dvd_m
    have heq : m = d := le_antisymm hmd hdm
    rwa [heq]

/-- The least positive integer `g(n)` generating the same principal ideal `nΩ` in `Ω`. -/
@[expose] noncomputable def minIdealGen (Ω : Type*) [CommRing Ω] (n : ℕ+) : ℕ+ :=
  let p : ℕ → Prop := fun k ↦ 0 < k ∧ Ideal.span {((k : ℕ) : Ω)} = Ideal.span {((n : ℕ) : Ω)}
  have h : ∃ k : ℕ, p k := ⟨(n : ℕ), n.pos, rfl⟩
  ⟨@Nat.find p (Classical.decPred p) h, (@Nat.find_spec p (Classical.decPred p) h).1⟩

/-- The principal ideal generated by `minIdealGen Ω n` equals that generated by `n`. -/
theorem span_minIdealGen (Ω : Type*) [CommRing Ω] (n : ℕ+) :
    Ideal.span {((minIdealGen Ω n : ℕ) : Ω)} = Ideal.span {((n : ℕ) : Ω)} :=
  let p : ℕ → Prop := fun j ↦ 0 < j ∧ Ideal.span {((j : ℕ) : Ω)} = Ideal.span {((n : ℕ) : Ω)}
  (@Nat.find_spec p (Classical.decPred p) ⟨(n : ℕ), n.pos, rfl⟩).2

/-- Minimality of `minIdealGen Ω n`: any positive integer `k` generating `nΩ` satisfies
`minIdealGen Ω n ≤ k`. -/
theorem minIdealGen_le_of_span_eq {Ω : Type*} [CommRing Ω] {n k : ℕ+}
    (hk : Ideal.span {((k : ℕ) : Ω)} = Ideal.span {((n : ℕ) : Ω)}) :
    minIdealGen Ω n ≤ k := by
  rw [← PNat.coe_le_coe]
  let p : ℕ → Prop := fun j ↦ 0 < j ∧ Ideal.span {((j : ℕ) : Ω)} = Ideal.span {((n : ℕ) : Ω)}
  have h : ∃ j : ℕ, p j := ⟨(n : ℕ), n.pos, rfl⟩
  exact @Nat.find_min' p (Classical.decPred p) h (k : ℕ) ⟨k.pos, hk⟩

/-- `minIdealGen Ω n ≤ n` for every `n : ℕ+`. -/
theorem minIdealGen_le (Ω : Type*) [CommRing Ω] (n : ℕ+) : minIdealGen Ω n ≤ n :=
  minIdealGen_le_of_span_eq rfl

/-- `minIdealGen Ω n` divides `n` in `ℕ+`. -/
theorem minIdealGen_dvd (Ω : Type*) [CommRing Ω] (n : ℕ+) : minIdealGen Ω n ∣ n := by
  refine (dvd_iff_dvd_in_ring_of_minimal (Ω := Ω) (m := minIdealGen Ω n) ?_ n).mpr ?_
  · intro k hk
    exact minIdealGen_le_of_span_eq (hk.trans (span_minIdealGen Ω n))
  · rw [← Ideal.mem_span_singleton, span_minIdealGen Ω n]
    exact Ideal.subset_span rfl

/-- `minIdealGen Ω` is idempotent. -/
@[simp]
theorem minIdealGen_idem (Ω : Type*) [CommRing Ω] (n : ℕ+) :
    minIdealGen Ω (minIdealGen Ω n) = minIdealGen Ω n :=
  le_antisymm (minIdealGen_le Ω (minIdealGen Ω n))
    (minIdealGen_le_of_span_eq ((span_minIdealGen Ω (minIdealGen Ω n)).trans
      (span_minIdealGen Ω n)))

/-- Replacing `m` by `minIdealGen Ω m` leaves `idealMulSet Ω r m` unchanged. -/
theorem idealMulSet_minIdealGen (Ω : Type*) [CommRing Ω] (r : Ω) (m : ℕ+) :
    idealMulSet Ω r (minIdealGen Ω m) = idealMulSet Ω r m := by
  ext x
  simp only [idealMulSet, Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [span_minIdealGen]

/-- The set `𝒜 = {g(n) | n ∈ ℕ+}` of minimal positive generators of principal ideals `nΩ`. -/
@[expose] noncomputable def minIdealGenSet (Ω : Type*) [CommRing Ω] : Set ℕ+ :=
  Set.range (minIdealGen Ω)

/-- Characterization of `m ∈ minIdealGenSet Ω` as fixed points of `minIdealGen Ω`. -/
theorem mem_minIdealGenSet_iff {Ω : Type*} [CommRing Ω] {m : ℕ+} :
    m ∈ minIdealGenSet Ω ↔ minIdealGen Ω m = m := by
  constructor
  · rintro ⟨n, rfl⟩
    exact minIdealGen_idem Ω n
  · intro h
    exact ⟨m, h⟩

/-- Characterization of `m ∈ minIdealGenSet Ω` by minimality among generators of `mΩ`. -/
theorem mem_minIdealGenSet_iff_minimal {Ω : Type*} [CommRing Ω] {m : ℕ+} :
    m ∈ minIdealGenSet Ω ↔
      ∀ k : ℕ+, Ideal.span {((k : ℕ) : Ω)} = Ideal.span {((m : ℕ) : Ω)} → m ≤ k := by
  rw [mem_minIdealGenSet_iff]
  constructor
  · intro h k hk
    rw [← h]
    exact minIdealGen_le_of_span_eq hk
  · intro hm
    exact le_antisymm (minIdealGen_le Ω m) (hm (minIdealGen Ω m) (span_minIdealGen Ω m))

/-- Every value `minIdealGen Ω n` belongs to `minIdealGenSet Ω`. -/
theorem minIdealGen_mem_minIdealGenSet (Ω : Type*) [CommRing Ω] (n : ℕ+) :
    minIdealGen Ω n ∈ minIdealGenSet Ω :=
  ⟨n, rfl⟩

/-- For `m ∈ minIdealGenSet Ω`, the cosets `r + mΩ` for `0 ≤ r < m` are pairwise disjoint. -/
theorem pairwiseDisjoint_idealMulSet_of_mem {Ω : Type*} [CommRing Ω] {m : ℕ+}
    (hm : m ∈ minIdealGenSet Ω) :
    Pairwise fun r₁ r₂ : Fin m ↦
      Disjoint (idealMulSet Ω ((r₁ : ℕ) : Ω) m) (idealMulSet Ω ((r₂ : ℕ) : Ω) m) := by
  have hmin := (mem_minIdealGenSet_iff_minimal.mp hm)
  intro r₁ r₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_idealMulSet_iff] at hx₁ hx₂
  have hsub : ((m : ℕ) : Ω) ∣ ((r₁ : ℕ) : Ω) - ((r₂ : ℕ) : Ω) := by
    have heq : ((r₁ : ℕ) : Ω) - ((r₂ : ℕ) : Ω) = (x - ((r₂ : ℕ) : Ω)) - (x - ((r₁ : ℕ) : Ω)) :=
      by ring
    rw [heq]
    exact dvd_sub hx₂ hx₁
  have hlt_absurd : ∀ {u v : Fin m}, (u : ℕ) < (v : ℕ) →
      ((m : ℕ) : Ω) ∣ ((v : ℕ) : Ω) - ((u : ℕ) : Ω) → False := by
    intro u v huv hdvd
    let a : ℕ+ := ⟨(v : ℕ) - (u : ℕ), Nat.sub_pos_of_lt huv⟩
    have haΩ : ((a : ℕ) : Ω) = ((v : ℕ) : Ω) - ((u : ℕ) : Ω) := Nat.cast_sub huv.le
    have hma : ((m : ℕ) : Ω) ∣ ((a : ℕ) : Ω) := by rwa [haΩ]
    have hm_dvd_a : m ∣ a := (dvd_iff_dvd_in_ring_of_minimal hmin a).mpr hma
    have hle : (m : ℕ) ≤ (a : ℕ) := Nat.le_of_dvd a.pos (PNat.dvd_iff.mp hm_dvd_a)
    have ha_lt : (a : ℕ) < (m : ℕ) := by
      have : (v : ℕ) < (m : ℕ) := v.isLt
      change (v : ℕ) - (u : ℕ) < (m : ℕ)
      omega
    exact absurd hle (not_le_of_gt ha_lt)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · refine hlt_absurd hlt ?_
    rw [← neg_sub ((r₁ : ℕ) : Ω) ((r₂ : ℕ) : Ω)]
    exact dvd_neg.mpr hsub
  · exact hlt_absurd hlt hsub

/-- Every principal ideal coset `idealMulSet Ω r m` is clopen when `ℕ+` is dense in `Ω`. -/
theorem isClopen_idealMulSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (r : Ω) (m : ℕ+) :
    IsClopen (idealMulSet Ω r m) := by
  have h0 : IsClopen (idealMulSet Ω 0 m) := by
    let m' : ℕ+ := minIdealGen Ω m
    have hm' : m' ∈ minIdealGenSet Ω := minIdealGen_mem_minIdealGenSet Ω m
    have heq : idealMulSet Ω 0 m = idealMulSet Ω 0 m' := (idealMulSet_minIdealGen Ω 0 m).symm
    rw [heq]
    refine ⟨isClosed_idealMulSet 0 m', ?_⟩
    rw [← isClosed_compl_iff]
    let r0 : Fin m' := ⟨0, m'.pos⟩
    have hdisj : Pairwise fun r₁ r₂ : Fin m' ↦
        Disjoint (idealMulSet Ω ((r₁ : ℕ) : Ω) m') (idealMulSet Ω ((r₂ : ℕ) : Ω) m') :=
      pairwiseDisjoint_idealMulSet_of_mem hm'
    have huniv : ⋃ k : Fin m', idealMulSet Ω ((k : ℕ) : Ω) m' = Set.univ :=
      iUnion_fin_idealMulSet h_dense m'
    have hcompl :
        (idealMulSet Ω 0 m')ᶜ = ⋃ k : {k : Fin m' // k ≠ r0}, idealMulSet Ω ((k.1 : ℕ) : Ω) m' := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ ⋃ k : Fin m', idealMulSet Ω ((k : ℕ) : Ω) m' := by
          rw [huniv]
          trivial
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
        have hne : k ≠ r0 := by
          intro hkr0
          rw [hkr0] at hk
          change x ∈ idealMulSet Ω ((0 : ℕ) : Ω) m' at hk
          rw [Nat.cast_zero] at hk
          exact hx hk
        exact Set.mem_iUnion.mpr ⟨⟨k, hne⟩, hk⟩
      · intro hx h0x
        obtain ⟨⟨k, hne⟩, hk⟩ := Set.mem_iUnion.mp hx
        have h0x' : x ∈ idealMulSet Ω ((r0 : ℕ) : Ω) m' := by
          change x ∈ idealMulSet Ω ((0 : ℕ) : Ω) m'
          rwa [Nat.cast_zero]
        exact Set.disjoint_left.mp (hdisj hne) hk h0x'
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun k ↦ isClosed_idealMulSet _ m'
  have hpre : idealMulSet Ω r m = (fun x : Ω ↦ x - r) ⁻¹' idealMulSet Ω 0 m := by
    ext x
    simp only [Set.mem_preimage, mem_idealMulSet_iff, sub_zero]
  rw [hpre]
  exact h0.preimage (continuous_id.sub continuous_const)

/-- `minIdealGenSet Ω` is closed to divisibility (a CD-set). -/
theorem isCDSet_minIdealGenSet {Ω : Type*} [CommRing Ω] :
    IsCDSet (minIdealGenSet Ω) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_minIdealGenSet_iff_minimal]
    intro k _
    exact k.pos
  · intro m d hm hd
    rw [mem_minIdealGenSet_iff_minimal] at hm ⊢
    intro k hk
    obtain ⟨q, hq⟩ := PNat.dvd_iff.mp hd
    let q' : ℕ+ := ⟨q, Nat.pos_of_ne_zero fun hq0 ↦ by
      rw [hq0, mul_zero] at hq
      exact m.ne_zero hq⟩
    have hk_dvd_d : ((k : ℕ) : Ω) ∣ ((d : ℕ) : Ω) := by
      rw [← Ideal.mem_span_singleton, hk]
      exact Ideal.subset_span rfl
    have hd_dvd_k : ((d : ℕ) : Ω) ∣ ((k : ℕ) : Ω) := by
      rw [← Ideal.mem_span_singleton, ← hk]
      exact Ideal.subset_span rfl
    have hm_eq : (m : ℕ) = (d : ℕ) * (q' : ℕ) := hq
    have hm_eqΩ : ((m : ℕ) : Ω) = ((d : ℕ) : Ω) * ((q' : ℕ) : Ω) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hm_eq
    have hspan :
        Ideal.span {(((k * q' : ℕ+) : ℕ) : Ω)} = Ideal.span {((m : ℕ) : Ω)} := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_span_singleton, hm_eqΩ, PNat.mul_coe, Nat.cast_mul]
        exact mul_dvd_mul hd_dvd_k dvd_rfl
      · rw [Ideal.span_singleton_le_span_singleton, hm_eqΩ, PNat.mul_coe, Nat.cast_mul]
        exact mul_dvd_mul hk_dvd_d dvd_rfl
    have hle : m ≤ k * q' := hm (k * q') hspan
    rw [← PNat.coe_le_coe, hm_eq, PNat.mul_coe] at hle
    rw [← PNat.coe_le_coe]
    exact Nat.le_of_mul_le_mul_right hle q'.pos
  · intro m₁ m₂ hm₁ hm₂
    rw [mem_minIdealGenSet_iff_minimal] at hm₁ hm₂ ⊢
    intro k hk
    have hL_dvd_k : ((PNat.lcm m₁ m₂ : ℕ) : Ω) ∣ ((k : ℕ) : Ω) := by
      rw [← Ideal.mem_span_singleton, ← hk]
      exact Ideal.subset_span rfl
    have hm₁_dvd_L : ((m₁ : ℕ) : Ω) ∣ ((PNat.lcm m₁ m₂ : ℕ) : Ω) := by
      obtain ⟨c, hc⟩ := PNat.dvd_iff.mp (PNat.dvd_lcm_left m₁ m₂)
      exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩
    have hm₂_dvd_L : ((m₂ : ℕ) : Ω) ∣ ((PNat.lcm m₁ m₂ : ℕ) : Ω) := by
      obtain ⟨c, hc⟩ := PNat.dvd_iff.mp (PNat.dvd_lcm_right m₁ m₂)
      exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩
    have hm₁_dvd_k : m₁ ∣ k :=
      (dvd_iff_dvd_in_ring_of_minimal hm₁ k).mpr (hm₁_dvd_L.trans hL_dvd_k)
    have hm₂_dvd_k : m₂ ∣ k :=
      (dvd_iff_dvd_in_ring_of_minimal hm₂ k).mpr (hm₂_dvd_L.trans hL_dvd_k)
    exact PNat.le_of_dvd (PNat.lcm_dvd hm₁_dvd_k hm₂_dvd_k)

end IdealMulSet

/-! ### Part C: Equation (3), infinitude of `𝒜`, convergence criteria, and Theorem 1 -/

section ConvergenceAndMetric

/-- If `a : ℕ → ℕ+` satisfies `(a n : Ω) → 0` in a compact metric topological ring `Ω`, then the
intersection of the principal ideals `(a n)Ω` is `{0}`. -/
theorem iInter_span_eq_zero_of_tendsto {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] {a : ℕ → ℕ+}
    (ha : Filter.Tendsto (fun n ↦ ((a n : ℕ) : Ω)) Filter.atTop (nhds 0)) :
    ⋂ n : ℕ, (Ideal.span {((a n : ℕ) : Ω)} : Set Ω) = {0} := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [Set.mem_singleton_iff]
    choose b hb using fun n : ℕ ↦
      Ideal.mem_span_singleton.mp (SetLike.mem_coe.mp (Set.mem_iInter.mp hx n))
    obtain ⟨β, -, φ, hφ, hβ⟩ := isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (b n))
    have haφ : Filter.Tendsto (fun k ↦ ((a (φ k) : ℕ) : Ω)) Filter.atTop (nhds 0) :=
      ha.comp hφ.tendsto_atTop
    have hmul : Filter.Tendsto (fun k ↦ ((a (φ k) : ℕ) : Ω) * b (φ k)) Filter.atTop
        (nhds (0 * β)) :=
      haφ.mul hβ
    rw [zero_mul] at hmul
    have hconst : (fun k ↦ ((a (φ k) : ℕ) : Ω) * b (φ k)) = fun _ ↦ x := by
      ext k
      exact (hb (φ k)).symm
    rw [hconst] at hmul
    exact tendsto_nhds_unique tendsto_const_nhds hmul
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Set.mem_iInter.mpr fun n ↦ (Ideal.span {((a n : ℕ) : Ω)}).zero_mem

/-- In any compact metric topological commutative ring `Ω`, the intersection of the principal ideals
`mΩ` over `m ∈ minIdealGenSet Ω` equals `{0}`. -/
theorem iInter_minIdealGenSet_eq_zero {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω] :
    ⋂ m ∈ minIdealGenSet Ω, (Ideal.span {((m : ℕ) : Ω)} : Set Ω) = {0} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨xseq, hxseq, α, hlim⟩ := exists_strictMono_tendsto (Ω := Ω)
    let a : ℕ → ℕ+ := fun n ↦ diffSeq xseq hxseq ⟨n + 1, Nat.succ_pos n⟩
    have h_to_pnat : Filter.Tendsto (fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨(b : ℕ), fun n hn ↦ ?_⟩
      exact Nat.le_succ_of_le hn
    have ha : Filter.Tendsto (fun n ↦ ((a n : ℕ) : Ω)) Filter.atTop (nhds 0) :=
      (tendsto_diffSeq_zero hxseq hlim).comp h_to_pnat
    have hx_a : x ∈ ⋂ n : ℕ, (Ideal.span {((a n : ℕ) : Ω)} : Set Ω) := by
      refine Set.mem_iInter.mpr fun n ↦ ?_
      have hmem :=
        Set.mem_iInter₂.mp hx (minIdealGen Ω (a n)) (minIdealGen_mem_minIdealGenSet Ω (a n))
      rwa [SetLike.mem_coe, span_minIdealGen] at hmem
    rw [iInter_span_eq_zero_of_tendsto ha] at hx_a
    exact hx_a
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Set.mem_iInter₂.mpr fun m _ ↦ (Ideal.span {((m : ℕ) : Ω)}).zero_mem

/-- The set `minIdealGenSet Ω` is infinite whenever `ℕ+ → Ω` is injective. -/
theorem infinite_minIdealGenSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    (minIdealGenSet Ω).Infinite := by
  intro hfin
  let s : Finset ℕ+ := hfin.toFinset
  let M : ℕ+ :=
    ⟨s.lcm (fun m : ℕ+ ↦ (m : ℕ)),
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun m _ ↦ m.ne_zero)⟩
  have hM_mem : M ∈ minIdealGenSet Ω :=
    isCDSet_minIdealGenSet.finset_lcm_mem s fun m hm ↦ hfin.mem_toFinset.mp hm
  have hM_zero :
      ((M : ℕ) : Ω) ∈ ⋂ m ∈ minIdealGenSet Ω, (Ideal.span {((m : ℕ) : Ω)} : Set Ω) := by
    refine Set.mem_iInter₂.mpr fun m hm ↦ ?_
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    have hm_s : m ∈ s := hfin.mem_toFinset.mpr hm
    have hm_dvd : (m : ℕ) ∣ (M : ℕ) := Finset.dvd_lcm hm_s
    obtain ⟨c, hc⟩ := hm_dvd
    exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩
  rw [iInter_minIdealGenSet_eq_zero, Set.mem_singleton_iff] at hM_zero
  exact pnatCast_ne_zero h_inj M hM_zero

/-- A sequence `α : ℕ → Ω` converges to `0` if and only if every `m ∈ minIdealGenSet Ω`
eventually divides `α n`. -/
theorem tendsto_zero_iff_forall_dvd {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (α : ℕ → Ω) :
    Filter.Tendsto α Filter.atTop (nhds 0) ↔
      ∀ m ∈ minIdealGenSet Ω, ∀ᶠ n in Filter.atTop, ((m : ℕ) : Ω) ∣ α n := by
  constructor
  · intro hα m _
    have hopen : IsOpen (idealMulSet Ω 0 m) := (isClopen_idealMulSet h_dense 0 m).isOpen
    have hmem : (0 : Ω) ∈ idealMulSet Ω 0 m := by simp
    have hnhds : idealMulSet Ω 0 m ∈ nhds (0 : Ω) := hopen.mem_nhds hmem
    filter_upwards [hα hnhds] with n hn
    simpa [mem_idealMulSet_iff] using hn
  · intro hdvd
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in Filter.atTop, ε ≤ dist (α n) 0 :=
      Filter.frequently_atTop.mpr hfreq
    obtain ⟨seq, hseq_strict, hseq_dist⟩ := Filter.extraction_of_frequently_atTop hfreq'
    obtain ⟨γ, -, φ, hφ, hγ⟩ :=
      isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (α (seq k)))
    have hγ_mem : γ ∈ ⋂ m ∈ minIdealGenSet Ω, (Ideal.span {((m : ℕ) : Ω)} : Set Ω) := by
      refine Set.mem_iInter₂.mpr fun m hm ↦ ?_
      rw [← idealMulSet_zero_eq]
      have hclosed := isClosed_idealMulSet (Ω := Ω) 0 m
      have hev : ∀ᶠ k in Filter.atTop, α (seq (φ k)) ∈ idealMulSet Ω 0 m := by
        have hcomp : Filter.Tendsto (fun k ↦ seq (φ k)) Filter.atTop Filter.atTop :=
          hseq_strict.tendsto_atTop.comp hφ.tendsto_atTop
        filter_upwards [hcomp (hdvd m hm)] with k hk
        simpa [mem_idealMulSet_iff] using hk
      exact hclosed.mem_of_tendsto hγ hev
    rw [iInter_minIdealGenSet_eq_zero, Set.mem_singleton_iff] at hγ_mem
    have hdist_lim :
        Filter.Tendsto (fun k ↦ dist (α (seq (φ k))) 0) Filter.atTop (nhds (dist γ 0)) :=
      hγ.dist tendsto_const_nhds
    have hle : ε ≤ dist γ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdist_lim
      (Filter.Eventually.of_forall fun k ↦ hseq_dist (φ k))
    rw [hγ_mem, dist_self] at hle
    exact hε.not_ge hle

/-- A sequence `α : ℕ → Ω` converges to `β` if and only if `((m : ℕ) : Ω) ∣ α n - β` eventually
for every `m ∈ minIdealGenSet Ω`. -/
theorem tendsto_iff_forall_sub_dvd {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (α : ℕ → Ω) (β : Ω) :
    Filter.Tendsto α Filter.atTop (nhds β) ↔
      ∀ m ∈ minIdealGenSet Ω, ∀ᶠ n in Filter.atTop, ((m : ℕ) : Ω) ∣ (α n - β) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_zero_iff_forall_dvd h_dense (fun n ↦ α n - β)

/-- Increasing enumeration of `minIdealGenSet Ω` as a sequence `ℕ → ℕ+`. -/
@[expose] noncomputable def minIdealGenEnum (Ω : Type*) [CommRing Ω] (n : ℕ) : ℕ+ :=
  let k := Nat.nth (fun k : ℕ ↦ ∃ m ∈ minIdealGenSet Ω, (m : ℕ) = k) n
  if h : 0 < k then ⟨k, h⟩ else 1

private theorem infinite_coe_minIdealGenSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    (Set.ofPred (fun k : ℕ ↦ ∃ m ∈ minIdealGenSet Ω, (m : ℕ) = k)).Infinite := by
  have himg :
      Set.ofPred (fun k : ℕ ↦ ∃ m ∈ minIdealGenSet Ω, (m : ℕ) = k) =
        (fun m : ℕ+ ↦ (m : ℕ)) '' minIdealGenSet Ω := rfl
  rw [himg]
  exact (infinite_minIdealGenSet h_inj).image (fun _ _ _ _ h ↦ PNat.eq h)

private theorem coe_minIdealGenEnum {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) (n : ℕ) :
    (minIdealGenEnum Ω n : ℕ) =
      Nat.nth (fun k : ℕ ↦ ∃ m ∈ minIdealGenSet Ω, (m : ℕ) = k) n := by
  have hinf := infinite_coe_minIdealGenSet h_inj
  obtain ⟨m, -, hm_eq⟩ := Nat.nth_mem_of_infinite hinf n
  have hpos : 0 < Nat.nth (fun k : ℕ ↦ ∃ m ∈ minIdealGenSet Ω, (m : ℕ) = k) n := by
    rw [← hm_eq]
    exact m.pos
  simp only [minIdealGenEnum, hpos, ↓reduceDIte]
  rfl

/-- Every term of `minIdealGenEnum Ω` lies in `minIdealGenSet Ω`. -/
theorem minIdealGenEnum_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) (n : ℕ) :
    minIdealGenEnum Ω n ∈ minIdealGenSet Ω := by
  have hinf := infinite_coe_minIdealGenSet h_inj
  obtain ⟨m, hm, hm_eq⟩ := Nat.nth_mem_of_infinite hinf n
  have hcoe : (minIdealGenEnum Ω n : ℕ) = (m : ℕ) := (coe_minIdealGenEnum h_inj n).trans hm_eq.symm
  rwa [PNat.eq hcoe]

/-- `minIdealGenEnum Ω` is strictly increasing when `ℕ+ → Ω` is injective. -/
theorem strictMono_minIdealGenEnum {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    StrictMono (minIdealGenEnum Ω) := by
  intro a b hab
  rw [← PNat.coe_lt_coe, coe_minIdealGenEnum h_inj a, coe_minIdealGenEnum h_inj b]
  exact Nat.nth_strictMono (infinite_coe_minIdealGenSet h_inj) hab

/-- The range of `minIdealGenEnum Ω` equals `minIdealGenSet Ω`. -/
theorem range_minIdealGenEnum {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    Set.range (minIdealGenEnum Ω) = minIdealGenSet Ω := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    exact minIdealGenEnum_mem h_inj n
  · intro hm
    have hmem :
        (m : ℕ) ∈ Set.range (Nat.nth (fun k : ℕ ↦ ∃ a ∈ minIdealGenSet Ω, (a : ℕ) = k)) := by
      rw [Nat.range_nth_of_infinite (infinite_coe_minIdealGenSet h_inj)]
      exact ⟨m, hm, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, PNat.eq ?_⟩
    rw [coe_minIdealGenEnum h_inj n, hn]

/-- The initial element `minIdealGenEnum Ω 0` equals `1`. -/
theorem minIdealGenEnum_zero {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    minIdealGenEnum Ω 0 = 1 := by
  apply PNat.eq
  rw [coe_minIdealGenEnum h_inj 0, Nat.nth_zero]
  have h1 : (1 : ℕ) ∈ Set.ofPred (fun k : ℕ ↦ ∃ m ∈ minIdealGenSet Ω, (m : ℕ) = k) :=
    ⟨1, isCDSet_minIdealGenSet.one_mem, rfl⟩
  refine le_antisymm (Nat.sInf_le h1) ?_
  refine le_csInf ⟨1, h1⟩ fun k hk ↦ ?_
  obtain ⟨m, -, rfl⟩ := hk
  exact m.pos

/-- The cumulative LCM sequence `M_n = [m_0, ..., m_n]` of the minimal ideal generators. -/
@[expose] noncomputable def minIdealGenLcm (Ω : Type*) [CommRing Ω] : ℕ → ℕ+
  | 0 => minIdealGenEnum Ω 0
  | n + 1 => PNat.lcm (minIdealGenLcm Ω n) (minIdealGenEnum Ω (n + 1))

/-- Every term `minIdealGenLcm Ω n` belongs to `minIdealGenSet Ω`. -/
theorem minIdealGenLcm_mem {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) (n : ℕ) :
    minIdealGenLcm Ω n ∈ minIdealGenSet Ω := by
  induction n with
  | zero => exact minIdealGenEnum_mem h_inj 0
  | succ n ih =>
    exact isCDSet_minIdealGenSet.lcm_mem ih (minIdealGenEnum_mem h_inj (n + 1))

/-- For `k ≤ n`, `minIdealGenEnum Ω k` divides `minIdealGenLcm Ω n`. -/
theorem minIdealGenEnum_dvd_minIdealGenLcm {Ω : Type*} [CommRing Ω] {k n : ℕ} (hk : k ≤ n) :
    minIdealGenEnum Ω k ∣ minIdealGenLcm Ω n := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [hk0]
    exact dvd_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact PNat.dvd_lcm_right _ _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (PNat.dvd_lcm_left _ _)

/-- `minIdealGenLcm Ω` is divisibility-monotone:
`m ≤ n → minIdealGenLcm Ω m ∣ minIdealGenLcm Ω n`. -/
theorem minIdealGenLcm_dvd_of_le {Ω : Type*} [CommRing Ω] {m n : ℕ} (hmn : m ≤ n) :
    minIdealGenLcm Ω m ∣ minIdealGenLcm Ω n := by
  induction hmn with
  | refl => exact dvd_rfl
  | step _ ih => exact ih.trans (PNat.dvd_lcm_left _ _)

/-- `minIdealGenLcm Ω` is a cofinal sequence in `minIdealGenSet Ω`. -/
theorem isCofinalSeq_minIdealGenLcm {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    IsCofinalSeq (minIdealGenSet Ω) (minIdealGenLcm Ω) := by
  refine ⟨minIdealGenLcm_mem h_inj, fun d hd ↦ ?_⟩
  rw [← range_minIdealGenEnum h_inj] at hd
  obtain ⟨k, rfl⟩ := hd
  exact ⟨k, fun n hn ↦ minIdealGenEnum_dvd_minIdealGenLcm hn.le⟩

/-- The generalized polyadic norm on `Ω`:
`compactRingNorm Ω α = ∑' n, (if (minIdealGenLcm Ω n : Ω) ∣ α then 0 else 1) / 2 ^ (n + 1)`. -/
@[expose] noncomputable def compactRingNorm (Ω : Type*) [CommRing Ω] (α : Ω) : ℝ :=
  ∑' n : ℕ,
    (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
      (2 : ℝ) ^ (n + 1)

/-- Unfolding lemma for `compactRingNorm`. -/
theorem compactRingNorm_def (Ω : Type*) [CommRing Ω] (α : Ω) :
    compactRingNorm Ω α =
      ∑' n : ℕ,
        (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
          (2 : ℝ) ^ (n + 1) :=
  rfl

private theorem compactRingNorm_term_nonneg (Ω : Type*) [CommRing Ω] (α : Ω) (n : ℕ) :
    0 ≤ (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
      (2 : ℝ) ^ (n + 1) := by
  refine div_nonneg ?_ (by positivity)
  split_ifs <;> norm_num

private theorem compactRingNorm_term_le (Ω : Type*) [CommRing Ω] (α : Ω) (n : ℕ) :
    (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
        (2 : ℝ) ^ (n + 1) ≤
      (1 : ℝ) / 2 / (2 : ℝ) ^ n := by
  have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 1) = (1 : ℝ) / 2 / (2 : ℝ) ^ n := by
    rw [pow_succ, div_div, mul_comm]
  rw [← hpow]
  split_ifs
  · rw [zero_div]
    positivity
  · exact le_rfl

/-- The series defining `compactRingNorm Ω α` is summable. -/
theorem summable_compactRingNorm (Ω : Type*) [CommRing Ω] (α : Ω) :
    Summable fun n : ℕ ↦
      (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
        (2 : ℝ) ^ (n + 1) :=
  Summable.of_nonneg_of_le (compactRingNorm_term_nonneg Ω α)
    (compactRingNorm_term_le Ω α) (summable_geometric_two' 1)

/-- `compactRingNorm Ω 0 = 0`. -/
@[simp]
theorem compactRingNorm_zero (Ω : Type*) [CommRing Ω] : compactRingNorm Ω 0 = 0 := by
  simp [compactRingNorm]

/-- `compactRingNorm Ω` is nonnegative. -/
theorem compactRingNorm_nonneg (Ω : Type*) [CommRing Ω] (α : Ω) : 0 ≤ compactRingNorm Ω α :=
  tsum_nonneg (compactRingNorm_term_nonneg Ω α)

/-- `compactRingNorm Ω` is bounded above by `1`. -/
theorem compactRingNorm_le_one (Ω : Type*) [CommRing Ω] (α : Ω) :
    compactRingNorm Ω α ≤ 1 := by
  have hle := Summable.tsum_le_tsum (compactRingNorm_term_le Ω α)
    (summable_compactRingNorm Ω α) (summable_geometric_two' 1)
  rw [tsum_geometric_two' 1] at hle
  exact hle

/-- `compactRingNorm Ω` is invariant under negation. -/
@[simp]
theorem compactRingNorm_neg (Ω : Type*) [CommRing Ω] (α : Ω) :
    compactRingNorm Ω (-α) = compactRingNorm Ω α := by
  simp only [compactRingNorm]
  congr 1
  ext n
  by_cases h : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α
  · have hneg : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ -α := dvd_neg.mpr h
    simp [h, hneg]
  · have hneg : ¬ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ -α) := mt dvd_neg.mp h
    simp [h, hneg]

/-- `compactRingNorm Ω` satisfies the triangle inequality. -/
theorem compactRingNorm_add_le (Ω : Type*) [CommRing Ω] (α β : Ω) :
    compactRingNorm Ω (α + β) ≤ compactRingNorm Ω α + compactRingNorm Ω β := by
  have hpt : ∀ n : ℕ,
      (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α + β) (Classical.propDecidable _) 0 1) /
          (2 : ℝ) ^ (n + 1) ≤
        (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
            (2 : ℝ) ^ (n + 1) +
          (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ β) (Classical.propDecidable _) 0 1) /
            (2 : ℝ) ^ (n + 1) := by
    intro n
    by_cases hα : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α <;>
      by_cases hβ : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ β
    · simp [hα, hβ, dvd_add hα hβ]
    · simp only [hα, ↓reduceIte, hβ, zero_div, zero_add]
      split_ifs <;> [exact div_le_div_of_nonneg_right zero_le_one (by positivity); exact le_rfl]
    · simp only [hα, ↓reduceIte, hβ, zero_div, add_zero]
      split_ifs <;> [exact div_le_div_of_nonneg_right zero_le_one (by positivity); exact le_rfl]
    · simp only [hα, ↓reduceIte, hβ]
      split_ifs
      · rw [zero_div]
        positivity
      · linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (n + 1) by positivity]
  have hsum := Summable.tsum_le_tsum hpt (summable_compactRingNorm Ω (α + β))
    ((summable_compactRingNorm Ω α).add (summable_compactRingNorm Ω β))
  rwa [Summable.tsum_add (summable_compactRingNorm Ω α) (summable_compactRingNorm Ω β)] at hsum

/-- Left multiplication does not increase `compactRingNorm Ω`. -/
theorem compactRingNorm_mul_le (Ω : Type*) [CommRing Ω] (α β : Ω) :
    compactRingNorm Ω (α * β) ≤ compactRingNorm Ω β := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_compactRingNorm Ω (α * β)) (summable_compactRingNorm Ω β)
  by_cases hβ : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ β
  · have hαβ : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α * β := dvd_mul_of_dvd_right hβ α
    simp [hβ, hαβ]
  · simp only [hβ, ↓reduceIte]
    split_ifs
    · rw [zero_div]
      positivity
    · exact le_rfl

/-- If `minIdealGenLcm Ω k` divides `α` in `Ω` for all `k < N`, then
`compactRingNorm Ω α ≤ (1 / 2 : ℝ) ^ N`. -/
theorem compactRingNorm_le_pow_of_forall_dvd (Ω : Type*) [CommRing Ω] {α : Ω} {N : ℕ}
    (h : ∀ k < N, ((minIdealGenLcm Ω k : ℕ) : Ω) ∣ α) :
    compactRingNorm Ω α ≤ (1 / 2 : ℝ) ^ N := by
  have hsplit := Summable.sum_add_tsum_nat_add N (summable_compactRingNorm Ω α)
  have hhead :
      (∑ k ∈ Finset.range N,
        (@ite ℝ (((minIdealGenLcm Ω k : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
          (2 : ℝ) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      split_ifs with hd
      · exact zero_div _
      · exact absurd (h k (Finset.mem_range.mp hk)) hd
  have htail_summable :
      Summable fun n : ℕ ↦
        (@ite ℝ (((minIdealGenLcm Ω (n + N) : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
          (2 : ℝ) ^ (n + N + 1) :=
    (summable_nat_add_iff N).mpr (summable_compactRingNorm Ω α)
  have hbound_summable : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 / (2 : ℝ) ^ n) :=
    (summable_geometric_two' 1).mul_left ((1 / 2 : ℝ) ^ N)
  have hpt : ∀ n : ℕ,
      (@ite ℝ (((minIdealGenLcm Ω (n + N) : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
          (2 : ℝ) ^ (n + N + 1) ≤
        (1 / 2 : ℝ) ^ N * (1 / 2 / (2 : ℝ) ^ n) := by
    intro n
    have heq : (1 / 2 : ℝ) ^ N * (1 / 2 / (2 : ℝ) ^ n) = (1 : ℝ) / (2 : ℝ) ^ (n + N + 1) := by
      simp only [inv_pow, div_eq_mul_inv, one_mul, ← mul_inv, pow_add, pow_one]
      ring
    rw [heq]
    split_ifs
    · rw [zero_div]
      positivity
    · exact le_rfl
  have hle := Summable.tsum_le_tsum hpt htail_summable hbound_summable
  rw [tsum_mul_left, tsum_geometric_two' 1, mul_one] at hle
  rw [compactRingNorm, ← hsplit, hhead, zero_add]
  exact hle

/-- If `compactRingNorm Ω α < (1 / 2 : ℝ) ^ (n + 1)`, then `((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α`. -/
theorem dvd_of_compactRingNorm_lt (Ω : Type*) [CommRing Ω] {α : Ω} {n : ℕ}
    (h : compactRingNorm Ω α < (1 / 2 : ℝ) ^ (n + 1)) :
    ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α := by
  by_contra hndvd
  have hterm :
      (1 / 2 : ℝ) ^ (n + 1) =
        (@ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 0 1) /
          (2 : ℝ) ^ (n + 1) := by
    simp only [hndvd, ↓reduceIte, one_div, inv_pow]
  have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ compactRingNorm Ω α := by
    rw [hterm]
    exact (summable_compactRingNorm Ω α).le_tsum n fun k _ ↦
      compactRingNorm_term_nonneg Ω α k
  exact not_le_of_gt h hle

/-- Vanishing of `compactRingNorm Ω α` implies `α = 0`. -/
theorem compactRingNorm_eq_zero_iff {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) (α : Ω) :
    compactRingNorm Ω α = 0 ↔ α = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ compactRingNorm_zero Ω⟩
  have hmem : α ∈ ⋂ m ∈ minIdealGenSet Ω, (Ideal.span {((m : ℕ) : Ω)} : Set Ω) := by
    refine Set.mem_iInter₂.mpr fun m hm ↦ ?_
    rw [← range_minIdealGenEnum h_inj] at hm
    obtain ⟨n, rfl⟩ := hm
    have hlt : compactRingNorm Ω α < (1 / 2 : ℝ) ^ (n + 1) := by
      rw [h0]
      positivity
    have hM_dvd : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α := dvd_of_compactRingNorm_lt Ω hlt
    have hm_dvd_M : ((minIdealGenEnum Ω n : ℕ) : Ω) ∣ ((minIdealGenLcm Ω n : ℕ) : Ω) := by
      obtain ⟨c, hc⟩ := PNat.dvd_iff.mp (minIdealGenEnum_dvd_minIdealGenLcm (Ω := Ω) le_rfl)
      exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact hm_dvd_M.trans hM_dvd
  rw [iInter_minIdealGenSet_eq_zero, Set.mem_singleton_iff] at hmem
  exact hmem

/-- The generalized polyadic metric `ρ_𝒜(α, β) = ‖α - β‖_𝒜` on `Ω`. -/
@[expose] noncomputable def compactRingDist (Ω : Type*) [CommRing Ω] (α β : Ω) : ℝ :=
  compactRingNorm Ω (α - β)

/-- Unfolding lemma for `compactRingDist`. -/
theorem compactRingDist_def (Ω : Type*) [CommRing Ω] (α β : Ω) :
    compactRingDist Ω α β = compactRingNorm Ω (α - β) :=
  rfl

/-- `compactRingDist Ω α α = 0`. -/
@[simp]
theorem compactRingDist_self (Ω : Type*) [CommRing Ω] (α : Ω) :
    compactRingDist Ω α α = 0 := by
  simp [compactRingDist]

/-- Symmetry of `compactRingDist Ω`. -/
theorem compactRingDist_comm (Ω : Type*) [CommRing Ω] (α β : Ω) :
    compactRingDist Ω α β = compactRingDist Ω β α := by
  simp only [compactRingDist]
  rw [← neg_sub α β, compactRingNorm_neg]

/-- Triangle inequality for `compactRingDist Ω`. -/
theorem compactRingDist_triangle (Ω : Type*) [CommRing Ω] (α β γ : Ω) :
    compactRingDist Ω α γ ≤ compactRingDist Ω α β + compactRingDist Ω β γ := by
  simp only [compactRingDist]
  rw [show α - γ = (α - β) + (β - γ) by ring]
  exact compactRingNorm_add_le Ω _ _

/-- Definiteness of `compactRingDist Ω`: `compactRingDist Ω α β = 0` implies `α = β`. -/
theorem eq_of_compactRingDist_eq_zero {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    {α β : Ω} (h : compactRingDist Ω α β = 0) : α = β :=
  sub_eq_zero.mp ((compactRingNorm_eq_zero_iff h_inj (α - β)).mp h)

/-- Uniform metric equivalence between `dist` and `compactRingDist Ω` on `Ω`. -/
theorem compactRingDist_uniformEquiv_dist {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    (∀ ε > 0, ∃ δ > 0, ∀ α β : Ω, dist α β < δ → compactRingDist Ω α β < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ α β : Ω, compactRingDist Ω α β < δ → dist α β < ε) := by
  constructor
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    let U : Set Ω := ⋂ k ∈ Finset.range N, idealMulSet Ω 0 (minIdealGenLcm Ω k)
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun k _ ↦ (isClopen_idealMulSet h_dense 0 (minIdealGenLcm Ω k)).isOpen
    have h0_mem : (0 : Ω) ∈ U := by
      refine Set.mem_iInter₂.mpr fun k _ ↦ ?_
      simp
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
    have hsub_uc : UniformContinuous fun p : Ω × Ω ↦ p.1 - p.2 :=
      CompactSpace.uniformContinuous_of_continuous (continuous_fst.sub continuous_snd)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hsub_uc δ₁ hδ₁
    refine ⟨δ, hδ, fun α β hαβ ↦ ?_⟩
    have hpq : dist (α, β) (α, α) < δ := by
      rw [Prod.dist_eq, dist_self, dist_comm β α, max_eq_right dist_nonneg]
      exact hαβ
    have hdiff_dist : dist (α - β) 0 < δ₁ := by
      simpa [sub_self] using huc hpq
    have hdiff_mem : α - β ∈ U := hball (Metric.mem_ball.mpr hdiff_dist)
    have hdvd : ∀ k < N, ((minIdealGenLcm Ω k : ℕ) : Ω) ∣ α - β := by
      intro k hk
      have hk_mem := Set.mem_iInter₂.mp hdiff_mem k (Finset.mem_range.mpr hk)
      rw [mem_idealMulSet_iff, sub_zero] at hk_mem
      exact hk_mem
    exact (compactRingNorm_le_pow_of_forall_dvd Ω hdvd).trans_lt hN
  · intro ε hε
    by_contra! hnot
    have hseq : ∀ n : ℕ, ∃ p : Ω × Ω,
        compactRingDist Ω p.1 p.2 < (1 / 2 : ℝ) ^ (n + 1) ∧ ε ≤ dist p.1 p.2 := by
      intro n
      obtain ⟨α, β, h1, h2⟩ := hnot ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
      exact ⟨(α, β), h1, h2⟩
    choose p hp_dist hp_rho using hseq
    obtain ⟨⟨α, β⟩, -, φ, hφ, hlim⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (p n))
    have hα : Filter.Tendsto (fun k ↦ (p (φ k)).1) Filter.atTop (nhds α) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hβ : Filter.Tendsto (fun k ↦ (p (φ k)).2) Filter.atTop (nhds β) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have h_diff_lim : Filter.Tendsto (fun k ↦ (p (φ k)).1 - (p (φ k)).2) Filter.atTop
        (nhds (α - β)) :=
      hα.sub hβ
    have h_mem_inter :
        α - β ∈ ⋂ m ∈ minIdealGenSet Ω, (Ideal.span {((m : ℕ) : Ω)} : Set Ω) := by
      refine Set.mem_iInter₂.mpr fun m hm ↦ ?_
      rw [← range_minIdealGenEnum h_inj] at hm
      obtain ⟨n, rfl⟩ := hm
      have hev_M : ∀ᶠ k in Filter.atTop, (p (φ k)).1 - (p (φ k)).2 ∈
          idealMulSet Ω 0 (minIdealGenLcm Ω n) := by
        rw [Filter.eventually_atTop]
        refine ⟨n, fun k hk ↦ ?_⟩
        have hkn : n ≤ φ k := hk.trans (hφ.id_le k)
        have hpow_le : (1 / 2 : ℝ) ^ (φ k + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hkn)
        have hlt : compactRingNorm Ω ((p (φ k)).1 - (p (φ k)).2) < (1 / 2 : ℝ) ^ (n + 1) :=
          (hp_dist (φ k)).trans_le hpow_le
        rw [mem_idealMulSet_iff, sub_zero]
        exact dvd_of_compactRingNorm_lt Ω hlt
      have hclosed := isClosed_idealMulSet (Ω := Ω) 0 (minIdealGenLcm Ω n)
      have hαβ_M : α - β ∈ idealMulSet Ω 0 (minIdealGenLcm Ω n) :=
        hclosed.mem_of_tendsto h_diff_lim hev_M
      rw [mem_idealMulSet_iff, sub_zero] at hαβ_M
      have hm_dvd_M : ((minIdealGenEnum Ω n : ℕ) : Ω) ∣ ((minIdealGenLcm Ω n : ℕ) : Ω) := by
        obtain ⟨c, hc⟩ := PNat.dvd_iff.mp (minIdealGenEnum_dvd_minIdealGenLcm (Ω := Ω) le_rfl)
        exact ⟨(c : Ω), by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → Ω) hc⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact hm_dvd_M.trans hαβ_M
    rw [iInter_minIdealGenSet_eq_zero, Set.mem_singleton_iff] at h_mem_inter
    have hdist_lim :
        Filter.Tendsto (fun k ↦ dist (p (φ k)).1 (p (φ k)).2) Filter.atTop (nhds (dist α β)) :=
      hα.dist hβ
    have hle : ε ≤ dist α β := le_of_tendsto_of_tendsto tendsto_const_nhds hdist_lim
      (Filter.Eventually.of_forall fun k ↦ hp_rho (φ k))
    have hαβ : α = β := sub_eq_zero.mp h_mem_inter
    rw [hαβ, dist_self] at hle
    exact hε.not_ge hle

/-- In a compact metric topological commutative ring containing `ℕ+` injectively and densely, the
given metric `dist` is topologically equivalent to `compactRingDist Ω`. -/
theorem compactRingDist_equiv_dist {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [CommRing Ω]
    [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω)))
    (h_dense : DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    (∀ α : Ω, ∀ ε > 0, ∃ δ > 0, ∀ β : Ω, dist α β < δ → compactRingDist Ω α β < ε) ∧
      (∀ α : Ω, ∀ ε > 0, ∃ δ > 0, ∀ β : Ω, compactRingDist Ω α β < δ → dist α β < ε) :=
  let ⟨h1, h2⟩ := compactRingDist_uniformEquiv_dist h_inj h_dense
  ⟨fun α ε hε ↦ let ⟨δ, hδ, h⟩ := h1 ε hε; ⟨δ, hδ, fun β hlt ↦ h α β hlt⟩,
   fun α ε hε ↦ let ⟨δ, hδ, h⟩ := h2 ε hε; ⟨δ, hδ, fun β hlt ↦ h α β hlt⟩⟩

/-! ### Source erratum: divergence of the literal `2^{-n}` denominator on line 190 -/

/-- The series term `(1 - χ_{M_n Ω}(α)) / 2 ^ (-(n + 1))` formed with negative-exponent
denominator `2 ^ (-(n + 1))`. -/
@[expose] noncomputable def literalLine190Term (Ω : Type*) [CommRing Ω] (α : Ω) (n : ℕ) : ℝ :=
  (1 - @ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 1 0) /
    (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))

/-- Unfolding lemma for `literalLine190Term`. -/
theorem literalLine190Term_def (Ω : Type*) [CommRing Ω] (α : Ω) (n : ℕ) :
    literalLine190Term Ω α n =
      (1 - @ite ℝ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ α) (Classical.propDecidable _) 1 0) /
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
  rfl

/-- In any compact metric topological commutative ring `Ω` into which `ℕ+` embeds injectively, the
series `literalLine190Term Ω 1` is not summable. -/
theorem not_summable_literalLine190Term_one {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [CommRing Ω] [IsTopologicalRing Ω]
    (h_inj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : Ω))) :
    ¬ Summable (literalLine190Term Ω (1 : Ω)) := by
  intro hsum
  have hlim : Filter.Tendsto (literalLine190Term Ω (1 : Ω)) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have hge2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ≤ literalLine190Term Ω (1 : Ω) n := by
    intro n hn
    have hM_gt1 : 1 < minIdealGenLcm Ω n := by
      have hlt : minIdealGenEnum Ω 0 < minIdealGenEnum Ω n :=
        strictMono_minIdealGenEnum h_inj (Nat.pos_of_ne_zero (by omega))
      have hdvd : minIdealGenEnum Ω n ∣ minIdealGenLcm Ω n :=
        minIdealGenEnum_dvd_minIdealGenLcm le_rfl
      have hle : minIdealGenEnum Ω n ≤ minIdealGenLcm Ω n := PNat.le_of_dvd hdvd
      rw [← minIdealGenEnum_zero h_inj]
      exact hlt.trans_le hle
    have hndvd_pnat : ¬ (minIdealGenLcm Ω n ∣ (1 : ℕ+)) := by
      intro hdvd
      have hle : (minIdealGenLcm Ω n : ℕ) ≤ 1 := Nat.le_of_dvd Nat.one_pos (PNat.dvd_iff.mp hdvd)
      exact not_le_of_gt hM_gt1 hle
    have hmin_mem := minIdealGenLcm_mem h_inj n
    have hmin := (mem_minIdealGenSet_iff_minimal.mp hmin_mem)
    have hndvdΩ : ¬ (((minIdealGenLcm Ω n : ℕ) : Ω) ∣ (1 : Ω)) := by
      intro hdvd
      have hdvd' : ((minIdealGenLcm Ω n : ℕ) : Ω) ∣ (((1 : ℕ+) : ℕ) : Ω) := by simpa using hdvd
      exact hndvd_pnat ((dvd_iff_dvd_in_ring_of_minimal hmin 1).mpr hdvd')
    simp only [literalLine190Term, hndvdΩ, ↓reduceIte, sub_zero, zpow_neg, zpow_natCast,
      div_inv_eq_mul, one_mul]
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 1 n)
    simpa using hpow
  have hle0 : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.eventually_atTop.mpr ⟨1, hge2⟩)
  norm_num at hle0

/-- The series `literalLine190Term PolyadicIntegers 1` on `PolyadicIntegers` is not summable. -/
theorem polyadicIntegers_not_summable_literalLine190Term :
    ¬ Summable (literalLine190Term PolyadicIntegers (1 : PolyadicIntegers)) :=
  not_summable_literalLine190Term_one
    (injective_pnatCast_generalizedPolyadicInt Set.univ factorialSeq
      isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial)

end ConvergenceAndMetric

end Papers.arxiv_1512_05694

end
