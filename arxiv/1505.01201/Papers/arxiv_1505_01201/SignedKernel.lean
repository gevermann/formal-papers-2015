module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1505_01201.SignedLie

/-!
# The Kernel of the Signed Random-to-Top Operator $\mathbf{t}$

Given a commutative ring `k` and a `k`-module `L`, this module formalizes Section 6 of Darij
Grinberg, *The signed random-to-top operator on tensor space* (`arXiv:1505.01201v2`, lines
1264–1691), proved under standard Lean axioms:

1. **General inclusion $\mathfrak{h}^\star \subseteq \mathrm{Ker}(\mathbf{t})$ (Proposition 6.2)**:
   `signedTotalLieSubmodule_le_ker_signedRandomToTop`,
   `adjoin_signedTotalLieSubmodule_le_signedKernelSubalgebra`, and
   `adjoin_signedTotalLieSubmodule_le_ker`.
2. **PBW step and superderivation lemmas (Lemmas 6.3–6.5)**: `signedStepSubmodule`,
   `signedStepSubalgebra`, `signedInteriorDeriv_adjoin_eq_zero`, and
   `eq_zero_of_signedInteriorDeriv_add_mul_eq_zero`.
3. **Main theorem $\mathfrak{h}^\star = \mathrm{Ker}(\mathbf{t})$ (Theorem 6.6)**: when
   `[Module.Free k L]`, `adjoin_signedTotalLieSubmodule_eq_signedKernelSubalgebra` and
   `adjoin_signedTotalLieSubmodule_toSubmodule_eq_ker`.
4. **Witness and non-free counterexample (Remark 6.7)**: intended-domain witness over `ℤ`
   (`scomm_ι_single_ne_zero_and_mem_adjoin_int`) and Lundkvist's [Example 4.6] non-free module
   `LundkvistModule` (`exists_pow_two_inf_ker_not_le_adjoin_signedTotalLieSubmodule`).

## Main declarations

- `Papers.arxiv_1505_01201.signedTotalLieSubmodule_le_ker_signedRandomToTop`,
  `Papers.arxiv_1505_01201.adjoin_signedTotalLieSubmodule_le_signedKernelSubalgebra`,
  `Papers.arxiv_1505_01201.adjoin_signedTotalLieSubmodule_le_ker`: Proposition 6.2.
- `Papers.arxiv_1505_01201.signedStepSubmodule`,
  `Papers.arxiv_1505_01201.signedStepSubalgebra`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_adjoin_eq_zero`,
  `Papers.arxiv_1505_01201.map_adjoin_signedInteriorDeriv_eq_bot`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_adjoin_sup_signedTotal_eq_zero`,
  `Papers.arxiv_1505_01201.eq_zero_of_signedInteriorDeriv_add_mul_eq_zero`:
  Lemmas 6.3, 6.4, and 6.5.
- `Papers.arxiv_1505_01201.adjoin_signedTotalLieSubmodule_toSubmodule_eq_ker`,
  `Papers.arxiv_1505_01201.adjoin_signedTotalLieSubmodule_eq_signedKernelSubalgebra`:
  Theorem 6.6.
- `Papers.arxiv_1505_01201.scomm_ι_single_ne_zero_and_mem_adjoin_int`,
  `Papers.arxiv_1505_01201.LundkvistRing`, `Papers.arxiv_1505_01201.LundkvistModule`,
  `Papers.arxiv_1505_01201.lundkvistTensor`,
  `Papers.arxiv_1505_01201.not_module_free_lundkvistModule`,
  `Papers.arxiv_1505_01201.exists_pow_two_inf_ker_not_le_adjoin_signedTotalLieSubmodule`:
  intended-domain witness and Remark 6.7.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`):
  - Proposition 6.2 (lines 1282–1301):
    `signedLieComponent_le_ker_signedRandomToTop`,
    `signedDerivedLieSubmodule_le_ker_signedRandomToTop`,
    `signedSquareSubmodule_le_ker_signedRandomToTop`,
    `signedTotalLieSubmodule_le_ker_signedRandomToTop`,
    `adjoin_signedTotalLieSubmodule_le_signedKernelSubalgebra`,
    `adjoin_signedTotalLieSubmodule_le_ker`.
  - Lemma 6.3 (lines 1307–1408): `signedStepSubmodule`,
    `one_mem_signedStepSubmodule`, `mul_mem_signedStepSubmodule`, `signedStepSubalgebra`.
  - Lemma 6.4 (lines 1410–1463):
    `signedInteriorDeriv_adjoin_eq_zero`, `map_adjoin_signedInteriorDeriv_eq_bot`.
  - Lemma 6.5 (lines 1465–1538):
    `signedInteriorDeriv_adjoin_sup_signedTotal_eq_zero` (part (a)),
    `eq_zero_of_signedInteriorDeriv_add_mul_eq_zero` (part (b)).
  - Theorem 6.6 (lines 1542–1669):
    `adjoin_signedTotalLieSubmodule_toSubmodule_eq_ker`,
    `adjoin_signedTotalLieSubmodule_eq_signedKernelSubalgebra`.
  - Remark 6.7 (lines 1677–1691): `LundkvistRing`, `LundkvistModule`,
    `lundkvistTensor`, `lundkvistTensor_mem_pow_two_inf_ker`,
    `lundkvistTensor_notMem_adjoin_signedTotalLieSubmodule`, `not_module_free_lundkvistModule`,
    `exists_pow_two_inf_ker_not_le_adjoin_signedTotalLieSubmodule`.
-/

@[expose] public section

namespace Papers.arxiv_1505_01201

open scoped DirectSum

/-! ### 1. Inclusion $\mathfrak{h}^\star \subseteq \mathrm{Ker}(\mathbf{t})$ and step lemmas -/

section SignedKernelGeneral

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

private theorem signedLieComponent_add_two_le_ker :
    ∀ n : ℕ, signedLieComponent k L (n + 2) ≤ LinearMap.ker (signedRandomToTop k L)
  | 0 => submoduleScomm_range_ι_self_le_ker_signedRandomToTop
  | n + 1 => (Submodule.map₂_le_map₂_right (signedLieComponent_add_two_le_ker n)).trans
      submoduleScomm_range_ι_ker_signedRandomToTop_le

/-- Every component $L_i$ (`2 ≤ i`) lies in `ker (signedRandomToTop k L)`. -/
theorem signedLieComponent_le_ker_signedRandomToTop {i : ℕ} (hi : 2 ≤ i) :
    signedLieComponent k L i ≤ LinearMap.ker (signedRandomToTop k L) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact signedLieComponent_add_two_le_ker n

/-- $\overline{\mathfrak{g}} \subseteq \mathrm{Ker}(\mathbf{t})$. -/
theorem signedDerivedLieSubmodule_le_ker_signedRandomToTop :
    signedDerivedLieSubmodule k L ≤ LinearMap.ker (signedRandomToTop k L) :=
  iSup₂_le fun _ hi ↦ signedLieComponent_le_ker_signedRandomToTop hi

/-- $P \subseteq \mathrm{Ker}(\mathbf{t})$. -/
theorem signedSquareSubmodule_le_ker_signedRandomToTop :
    signedSquareSubmodule k L ≤ LinearMap.ker (signedRandomToTop k L) :=
  Submodule.span_le.mpr <| by rintro _ ⟨x, rfl⟩; exact ι_mul_self_mem_ker_signedRandomToTop x

/-- $\mathfrak{h} = \overline{\mathfrak{g}} + P \subseteq \mathrm{Ker}(\mathbf{t})$. -/
theorem signedTotalLieSubmodule_le_ker_signedRandomToTop :
    signedTotalLieSubmodule k L ≤ LinearMap.ker (signedRandomToTop k L) :=
  sup_le signedDerivedLieSubmodule_le_ker_signedRandomToTop
    signedSquareSubmodule_le_ker_signedRandomToTop

/-- Subalgebra inclusion $\mathfrak{h}^\star \subseteq \mathrm{Ker}(\mathbf{t})$. -/
theorem adjoin_signedTotalLieSubmodule_le_signedKernelSubalgebra :
    Algebra.adjoin k (signedTotalLieSubmodule k L : Set (TensorAlgebra k L)) ≤
      signedKernelSubalgebra k L :=
  Algebra.adjoin_le signedTotalLieSubmodule_le_ker_signedRandomToTop

/-- Submodule form of $\mathfrak{h}^\star \subseteq \mathrm{Ker}(\mathbf{t})$. -/
theorem adjoin_signedTotalLieSubmodule_le_ker :
    (Algebra.adjoin k (signedTotalLieSubmodule k L : Set (TensorAlgebra k L))).toSubmodule ≤
      LinearMap.ker (signedRandomToTop k L) :=
  adjoin_signedTotalLieSubmodule_le_signedKernelSubalgebra

/-- The `k`-submodule $S^\star + S^\star u$ of `TensorAlgebra k L`. -/
def signedStepSubmodule (u : L) (S : Submodule k (TensorAlgebra k L)) :
    Submodule k (TensorAlgebra k L) :=
  (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule ⊔
    (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule.map
      (LinearMap.mulRight k (TensorAlgebra.ι k u))

/-- The multiplicative identity `1` belongs to `signedStepSubmodule u S`. -/
theorem one_mem_signedStepSubmodule (u : L) (S : Submodule k (TensorAlgebra k L)) :
    (1 : TensorAlgebra k L) ∈ signedStepSubmodule u S :=
  Submodule.mem_sup_left (one_mem (Algebra.adjoin k (S : Set (TensorAlgebra k L))))

private theorem mulLeft_mem_adjoin_sup_mulRight_of_mem (u : L)
    (S : Submodule k (TensorAlgebra k L))
    (hS : S.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (hcomm : submoduleScomm (Submodule.span k {TensorAlgebra.ι k u}) S ≤
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule)
    {s : TensorAlgebra k L} (hs : s ∈ S) :
    TensorAlgebra.ι k u * s ∈ (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule ⊔
      S.map (LinearMap.mulRight k (TensorAlgebra.ι k u)) := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) := (LinearMap.range (TensorAlgebra.ι k) ^ ·)
  have hu1 : TensorAlgebra.ι k u ∈ 𝒜 1 := by
    change _ ∈ LinearMap.range _ ^ 1; rw [pow_one]; exact LinearMap.mem_range_self _ u
  rw [← DirectSum.sum_support_decompose 𝒜 s, Finset.mul_sum]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  let sn : TensorAlgebra k L := DirectSum.decompose 𝒜 s n
  have hrel : TensorAlgebra.ι k u * sn =
      scomm (TensorAlgebra.ι k u) sn + ((-1 : k) ^ (1 * n) • sn) * TensorAlgebra.ι k u := by
    rw [scomm_of_mem hu1 (DirectSum.decompose 𝒜 s n).2, smul_mul_assoc, sub_add_cancel]
  change TensorAlgebra.ι k u * sn ∈ _; rw [hrel]
  exact Submodule.add_mem_sup
    (hcomm (mem_submoduleScomm_of_mem (Submodule.subset_span (Set.mem_singleton _)) (hS n hs)))
    ⟨(-1 : k) ^ (1 * n) • sn, Submodule.smul_mem S _ (hS n hs), rfl⟩

private theorem mulLeft_adjoin_le_signedStepSubmodule (u : L)
    (S : Submodule k (TensorAlgebra k L))
    (hS : S.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (hcomm : submoduleScomm (Submodule.span k {TensorAlgebra.ι k u}) S ≤
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule) :
    ∀ x ∈ Algebra.adjoin k (S : Set (TensorAlgebra k L)),
      TensorAlgebra.ι k u * x ∈ signedStepSubmodule u S := by
  let A := Algebra.adjoin k (S : Set (TensorAlgebra k L))
  have hpow : ∀ i : ℕ, (S ^ i).map (LinearMap.mulLeft k (TensorAlgebra.ι k u)) ≤
      A.toSubmodule ⊔ (S ^ i).map (LinearMap.mulRight k (TensorAlgebra.ι k u)) := by
    intro i; induction i with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span, Submodule.map_span, Submodule.map_span,
        Submodule.span_le]
      rintro _ ⟨_, rfl, rfl⟩
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨1, Set.mem_singleton 1, by simp⟩)
    | succ m ihm =>
      rw [pow_succ, Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro y hy s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
      rcases Submodule.mem_sup.mp (ihm ⟨y, hy, rfl⟩) with ⟨a, ha, _, ⟨z, hz, rfl⟩, hab⟩
      simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hab; rw [← hab, add_mul]
      refine add_mem
        (Submodule.mem_sup_left (Subalgebra.mul_mem A ha (Algebra.subset_adjoin hs))) ?_
      change z * TensorAlgebra.ι k u * s ∈ _; rw [mul_assoc]
      rcases Submodule.mem_sup.mp (mulLeft_mem_adjoin_sup_mulRight_of_mem u S hS hcomm hs) with
        ⟨c, hc, _, ⟨w, hw, rfl⟩, hcw⟩
      rw [← hcw, mul_add]
      have hzA : z ∈ A := by
        change z ∈ A.toSubmodule; rw [adjoin_toSubmodule_eq_iSup_pow]
        exact Submodule.mem_iSup_of_mem m hz
      exact add_mem (Submodule.mem_sup_left (Subalgebra.mul_mem A hzA hc))
        (Submodule.mem_sup_right ⟨z * w, Submodule.mul_mem_mul hz hw, by simp [mul_assoc]⟩)
  intro x hx
  have hx' : x ∈ A.toSubmodule := hx; rw [adjoin_toSubmodule_eq_iSup_pow] at hx'
  refine Submodule.iSup_induction (fun i : ℕ ↦ S ^ i)
    (motive := fun y ↦ TensorAlgebra.ι k u * y ∈ signedStepSubmodule u S) hx'
    (fun i y hyi ↦ ?_) (by simp) fun a b ha hb ↦ by rw [mul_add]; exact add_mem ha hb
  have hle : A.toSubmodule ⊔ (S ^ i).map (LinearMap.mulRight k (TensorAlgebra.ι k u)) ≤
      signedStepSubmodule u S := sup_le le_sup_left <| le_sup_of_le_right <| Submodule.map_mono <|
    by change S ^ i ≤ A.toSubmodule; rw [adjoin_toSubmodule_eq_iSup_pow]
       exact le_iSup (fun j : ℕ ↦ S ^ j) i
  exact hle (hpow i ⟨y, hyi, rfl⟩)

/-- If `S` is `ℕ`-homogeneous with `u^2 ∈ S^★` and `[u, S]_s ⊆ S^★`, then `signedStepSubmodule u S`
($S^\star + S^\star u$) is closed under multiplication. -/
theorem mul_mem_signedStepSubmodule (u : L) (S : Submodule k (TensorAlgebra k L))
    (hS : S.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (huu : TensorAlgebra.ι k u * TensorAlgebra.ι k u ∈
      Algebra.adjoin k (S : Set (TensorAlgebra k L)))
    (hcomm : submoduleScomm (Submodule.span k {TensorAlgebra.ι k u}) S ≤
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule)
    {x y : TensorAlgebra k L} (hx : x ∈ signedStepSubmodule u S)
    (hy : y ∈ signedStepSubmodule u S) : x * y ∈ signedStepSubmodule u S := by
  let A := Algebra.adjoin k (S : Set (TensorAlgebra k L))
  have hu_step : ∀ z ∈ signedStepSubmodule u S,
      TensorAlgebra.ι k u * z ∈ signedStepSubmodule u S := fun z hz ↦ by
    rcases Submodule.mem_sup.mp hz with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    change TensorAlgebra.ι k u * (a + b * TensorAlgebra.ι k u) ∈ _; rw [mul_add, ← mul_assoc]
    refine add_mem (mulLeft_adjoin_le_signedStepSubmodule u S hS hcomm a ha) ?_
    rcases Submodule.mem_sup.mp (mulLeft_adjoin_le_signedStepSubmodule u S hS hcomm b hb) with
      ⟨c, hc, _, ⟨d, hd, rfl⟩, hcd⟩
    rw [← hcd, add_mul]; refine add_mem (Submodule.mem_sup_right ⟨c, hc, rfl⟩) ?_
    change d * TensorAlgebra.ι k u * TensorAlgebra.ι k u ∈ _; rw [mul_assoc]
    exact Submodule.mem_sup_left (Subalgebra.mul_mem A hd huu)
  have hleftA : ∀ {a z : TensorAlgebra k L}, a ∈ A → z ∈ signedStepSubmodule u S →
      a * z ∈ signedStepSubmodule u S := fun {a _} ha hz ↦ by
    rcases Submodule.mem_sup.mp hz with ⟨c, hc, _, ⟨d, hd, rfl⟩, rfl⟩
    change a * (c + d * TensorAlgebra.ι k u) ∈ _; rw [mul_add, ← mul_assoc]
    exact add_mem (Submodule.mem_sup_left (Subalgebra.mul_mem A ha hc))
      (Submodule.mem_sup_right ⟨a * d, Subalgebra.mul_mem A ha hd, rfl⟩)
  rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
  change (a₁ + b₁ * TensorAlgebra.ι k u) * y ∈ _; rw [add_mul]
  refine add_mem (hleftA ha₁ hy) ?_; rw [mul_assoc]; exact hleftA hb₁ (hu_step y hy)

/-- If `S` is `ℕ`-homogeneous with `u^2 ∈ S^★` and `[u, S]_s ⊆ S^★`, then $S^\star + S^\star u$
forms a `k`-subalgebra. -/
noncomputable def signedStepSubalgebra (u : L) (S : Submodule k (TensorAlgebra k L))
    (hS : S.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (huu : TensorAlgebra.ι k u * TensorAlgebra.ι k u ∈
      Algebra.adjoin k (S : Set (TensorAlgebra k L)))
    (hcomm : submoduleScomm (Submodule.span k {TensorAlgebra.ι k u}) S ≤
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule) :
    Subalgebra k (TensorAlgebra k L) :=
  Submodule.toSubalgebra (signedStepSubmodule u S) (one_mem_signedStepSubmodule u S)
    fun _ _ hx hy ↦ mul_mem_signedStepSubmodule u S hS huu hcomm hx hy

/-- The underlying `k`-submodule of `signedStepSubalgebra` is `signedStepSubmodule u S`. -/
theorem signedStepSubalgebra_toSubmodule (u : L) (S : Submodule k (TensorAlgebra k L))
    (hS : S.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (huu : TensorAlgebra.ι k u * TensorAlgebra.ι k u ∈
      Algebra.adjoin k (S : Set (TensorAlgebra k L)))
    (hcomm : submoduleScomm (Submodule.span k {TensorAlgebra.ι k u}) S ≤
      (Algebra.adjoin k (S : Set (TensorAlgebra k L))).toSubmodule) :
    (signedStepSubalgebra u S hS huu hcomm).toSubmodule = signedStepSubmodule u S := rfl

/-- If `signedInteriorDeriv g` vanishes on `N`, then it vanishes on `Algebra.adjoin k (N : Set _)`
(note `N` need not be graded since `ker (signedInteriorDeriv g)` is a `k`-subalgebra). -/
theorem signedInteriorDeriv_adjoin_eq_zero {N : Submodule k (TensorAlgebra k L)}
    {g : Module.Dual k L} (hN : ∀ x ∈ N, signedInteriorDeriv g x = 0)
    {x : TensorAlgebra k L} (hx : x ∈ Algebra.adjoin k (N : Set (TensorAlgebra k L))) :
    signedInteriorDeriv g x = 0 := by
  let K : Subalgebra k (TensorAlgebra k L) :=
    Submodule.toSubalgebra (LinearMap.ker (signedInteriorDeriv g)) (signedInteriorDeriv_one g)
      fun a b ha hb ↦ by
        rw [LinearMap.mem_ker] at ha hb ⊢
        rw [signedInteriorDeriv_mul, ha, hb, zero_mul, mul_zero, add_zero]
  have hNK : (N : Set (TensorAlgebra k L)) ⊆ K := fun y hy ↦ hN y hy
  exact LinearMap.mem_ker.mp (Algebra.adjoin_le hNK hx)

/-- Submodule-image vanishing of `signedInteriorDeriv g` on $N^\star$: if
`N.map (signedInteriorDeriv g) = ⊥`, then
`(Algebra.adjoin k (N : Set _)).toSubmodule.map (signedInteriorDeriv g) = ⊥`. -/
theorem map_adjoin_signedInteriorDeriv_eq_bot {N : Submodule k (TensorAlgebra k L)}
    {g : Module.Dual k L} (hN : N.map (signedInteriorDeriv g) = ⊥) :
    (Algebra.adjoin k (N : Set (TensorAlgebra k L))).toSubmodule.map (signedInteriorDeriv g) = ⊥ :=
  eq_bot_iff.mpr <| Submodule.map_le_iff_le_comap.mpr fun _ hx ↦
    signedInteriorDeriv_adjoin_eq_zero
      (fun _ hy ↦ (Submodule.mem_bot (R := k)).mp (hN ▸ Submodule.mem_map_of_mem hy)) hx

/-- If `g : Module.Dual k L` vanishes on `M ≤ L`, then `signedInteriorDeriv g` vanishes on
`(M + \mathfrak{h})^\star`. -/
theorem signedInteriorDeriv_adjoin_sup_signedTotal_eq_zero {M : Submodule k L}
    {g : Module.Dual k L} (hg : ∀ v ∈ M, g v = 0) {x : TensorAlgebra k L}
    (hx : x ∈ Algebra.adjoin k
      ((M.map (TensorAlgebra.ι k) ⊔ signedTotalLieSubmodule k L :
        Submodule k (TensorAlgebra k L)) : Set (TensorAlgebra k L))) :
    signedInteriorDeriv g x = 0 := by
  refine signedInteriorDeriv_adjoin_eq_zero (fun y hy ↦ ?_) hx
  rcases Submodule.mem_sup.mp hy with ⟨_, ⟨v, hv, rfl⟩, z, hz, rfl⟩
  rw [map_add, signedInteriorDeriv_ι, hg v hv, map_zero, zero_add]
  exact signedInteriorDeriv_eq_zero_of_mem_ker g
    (signedTotalLieSubmodule_le_ker_signedRandomToTop hz)

/-- If `g` vanishes on `M`, `g q = 1`, and `U₀, U₁ ∈ (M + \mathfrak{h})^\star` satisfy
`signedInteriorDeriv g (U₀ + U₁ * ι k q) = 0`, then `U₁ = 0`. -/
theorem eq_zero_of_signedInteriorDeriv_add_mul_eq_zero {M : Submodule k L}
    {g : Module.Dual k L} (hg : ∀ v ∈ M, g v = 0) {q : L} (hq : g q = 1)
    {U₀ U₁ : TensorAlgebra k L}
    (hU₀ : U₀ ∈ Algebra.adjoin k ((M.map (TensorAlgebra.ι k) ⊔ signedTotalLieSubmodule k L :
      Submodule k (TensorAlgebra k L)) : Set (TensorAlgebra k L)))
    (hU₁ : U₁ ∈ Algebra.adjoin k ((M.map (TensorAlgebra.ι k) ⊔ signedTotalLieSubmodule k L :
      Submodule k (TensorAlgebra k L)) : Set (TensorAlgebra k L)))
    (hderiv : signedInteriorDeriv g (U₀ + U₁ * TensorAlgebra.ι k q) = 0) : U₁ = 0 := by
  have h0 := signedInteriorDeriv_adjoin_sup_signedTotal_eq_zero hg hU₀
  have h1 := signedInteriorDeriv_adjoin_sup_signedTotal_eq_zero hg hU₁
  rw [map_add, h0, zero_add, signedInteriorDeriv_mul, h1, zero_mul, zero_add,
    signedInteriorDeriv_ι, hq, map_one, mul_one] at hderiv
  rw [← TensorAlgebra.involute_involute U₁, hderiv, map_zero]

private theorem isHomogeneous_map_ι_sup_signedTotal (M : Submodule k L) :
    (M.map (TensorAlgebra.ι k) ⊔ signedTotalLieSubmodule k L).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) := (LinearMap.range (TensorAlgebra.ι k) ^ ·)
  intro i x hx; rcases Submodule.mem_sup.mp hx with ⟨_, ⟨v, hv, rfl⟩, z, hz, rfl⟩
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  refine Submodule.add_mem_sup ?_ (isHomogeneous_signedTotalLieSubmodule i hz)
  have hv1 : TensorAlgebra.ι k v ∈ 𝒜 1 := by
    change _ ∈ LinearMap.range _ ^ 1; rw [pow_one]; exact LinearMap.mem_range_self _ v
  by_cases hi : i = 1
  · subst hi; rw [DirectSum.decompose_of_mem_same 𝒜 hv1]; exact ⟨v, hv, rfl⟩
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hv1 (Ne.symm hi)]; exact zero_mem _

end SignedKernelGeneral

/-! ### 2. Main theorem $\mathfrak{h}^\star = \mathrm{Ker}(\mathbf{t})$ over free modules -/

section FreeModuleMainTheorem

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L] [Module.Free k L]

/-- Submodule form of $\mathfrak{h}^\star = \mathrm{Ker}(\mathbf{t})$: when `L` is a free
`k`-module, the
underlying submodule of $\mathfrak{h}^\star$ equals `LinearMap.ker (signedRandomToTop k L)`. -/
theorem adjoin_signedTotalLieSubmodule_toSubmodule_eq_ker :
    (Algebra.adjoin k (signedTotalLieSubmodule k L : Set (TensorAlgebra k L))).toSubmodule =
      LinearMap.ker (signedRandomToTop k L) := by
  classical
  refine le_antisymm adjoin_signedTotalLieSubmodule_le_ker fun U hU ↦ ?_
  let b := Module.Free.chooseBasis k L
  let S_of : Finset (Module.Free.ChooseBasisIndex k L) → Submodule k (TensorAlgebra k L) :=
    fun s ↦ (Submodule.span k (b '' (s : Set _))).map (TensorAlgebra.ι k) ⊔
      signedTotalLieSubmodule k L
  obtain ⟨s₀, hs₀⟩ := exists_finset_mem_adjoin_basis b (signedTotalLieSubmodule k L) U
  have hdec : ∀ s : Finset (Module.Free.ChooseBasisIndex k L),
      U ∈ Algebra.adjoin k (S_of s : Set (TensorAlgebra k L)) →
      U ∈ Algebra.adjoin k (signedTotalLieSubmodule k L : Set (TensorAlgebra k L)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro hmem; have hemp : S_of ∅ = signedTotalLieSubmodule k L := by simp [S_of]
      rwa [hemp] at hmem
    | insert a s ha ih =>
      intro hmem
      let Ms : Submodule k L := Submodule.span k (b '' (s : Set _))
      have hS_hom := isHomogeneous_map_ι_sup_signedTotal Ms
      have huu : TensorAlgebra.ι k (b a) * TensorAlgebra.ι k (b a) ∈
          Algebra.adjoin k (S_of s : Set (TensorAlgebra k L)) :=
        Algebra.subset_adjoin (Submodule.mem_sup_right
          (Submodule.mem_sup_right (ι_mul_self_mem_signedSquareSubmodule (b a))))
      have hcomm : submoduleScomm (Submodule.span k {TensorAlgebra.ι k (b a)}) (S_of s) ≤
          (Algebra.adjoin k (S_of s : Set (TensorAlgebra k L))).toSubmodule := by
        refine Submodule.map₂_le.mpr fun x hx y hy ↦ ?_
        have hxL : x ∈ LinearMap.range (TensorAlgebra.ι k) :=
          (Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (LinearMap.mem_range_self _ (b a)))) hx
        rcases Submodule.mem_sup.mp hy with ⟨_, ⟨v, _, rfl⟩, z, hz, rfl⟩; rw [map_add]
        have hgm : signedDerivedLieSubmodule k L ≤
            (Algebra.adjoin k (S_of s : Set (TensorAlgebra k L))).toSubmodule :=
          (le_sup_left.trans le_sup_right).trans fun _ hw ↦ Algebra.subset_adjoin hw
        exact add_mem
          (hgm (signedLieComponent_le_signedDerivedLieSubmodule (le_refl 2)
            (mem_submoduleScomm_of_mem hxL (LinearMap.mem_range_self _ v))))
          (hgm (submoduleScomm_range_ι_signedTotalLieSubmodule_le
            (mem_submoduleScomm_of_mem hxL hz)))
      have hle_step : Algebra.adjoin k (S_of (insert a s) : Set (TensorAlgebra k L)) ≤
          signedStepSubalgebra (b a) (S_of s) hS_hom huu hcomm := by
        refine Algebra.adjoin_le fun z hz ↦ ?_
        change z ∈ signedStepSubmodule (b a) (S_of s)
        rcases Submodule.mem_sup.mp hz with ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩
        refine add_mem ?_
          (Submodule.mem_sup_left (Algebra.subset_adjoin (Submodule.mem_sup_right hw)))
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert] at hv
        rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩; rw [map_add]
        refine add_mem ?_
          (Submodule.mem_sup_left (Algebra.subset_adjoin (Submodule.mem_sup_left ⟨v₂, hv₂, rfl⟩)))
        rcases Submodule.mem_span_singleton.mp hv₁ with ⟨r, rfl⟩
        rw [map_smul, Algebra.smul_def]
        exact Submodule.mem_sup_right
          ⟨algebraMap k (TensorAlgebra k L) r, Subalgebra.algebraMap_mem _ r, rfl⟩
      rcases Submodule.mem_sup.mp (hle_step hmem) with ⟨U₀, hU₀, _, ⟨U₁, hU₁, rfl⟩, hU_eq⟩
      simp only [LinearMap.mulRight_apply] at hU_eq
      have hgM : ∀ v ∈ Ms, b.coord a v = 0 := by
        change Ms ≤ LinearMap.ker (b.coord a); rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
        have hja : a ≠ j := fun h ↦ ha (h ▸ hj)
        simp [Module.Basis.coord_apply, Module.Basis.repr_self, hja.symm]
      have hqa : b.coord a (b a) = 1 := by simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      have hderiv : signedInteriorDeriv (b.coord a) (U₀ + U₁ * TensorAlgebra.ι k (b a)) = 0 := by
        rw [hU_eq]; exact signedInteriorDeriv_eq_zero_of_mem_ker (b.coord a) hU
      have hU₁0 := eq_zero_of_signedInteriorDeriv_add_mul_eq_zero hgM hqa
        (show U₀ ∈ Algebra.adjoin k _ from hU₀) (show U₁ ∈ Algebra.adjoin k _ from hU₁) hderiv
      have hUU₀ : U = U₀ := by rw [← hU_eq, hU₁0, zero_mul, add_zero]
      exact ih (hUU₀.symm ▸ (show U₀ ∈ Algebra.adjoin k _ from hU₀))
  exact hdec s₀ hs₀

/-- When `L` is a free `k`-module, the `k`-subalgebra
generated by `signedTotalLieSubmodule k L` ($\mathfrak{h}$) equals
`signedKernelSubalgebra k L` ($\mathrm{Ker}(\mathbf{t})$). -/
theorem adjoin_signedTotalLieSubmodule_eq_signedKernelSubalgebra :
    Algebra.adjoin k (signedTotalLieSubmodule k L : Set (TensorAlgebra k L)) =
      signedKernelSubalgebra k L :=
  Subalgebra.toSubmodule_injective adjoin_signedTotalLieSubmodule_toSubmodule_eq_ker

end FreeModuleMainTheorem

/-! ### 3. Intended-domain witness & Lundkvist non-free counterexample (Remark 6.7) -/

section WitnessesAndCounterexample

/-- Intended-domain non-vacuity witness over `k = ℤ` and `L = Fin 2 → ℤ`. -/
theorem scomm_ι_single_ne_zero_and_mem_adjoin_int :
    let e₀ : Fin 2 → ℤ := Pi.single 0 1
    let e₁ : Fin 2 → ℤ := Pi.single 1 1
    scomm (TensorAlgebra.ι ℤ e₀) (TensorAlgebra.ι ℤ e₁) ≠ 0 ∧
      scomm (TensorAlgebra.ι ℤ e₀) (TensorAlgebra.ι ℤ e₁) ∈
        Algebra.adjoin ℤ (signedTotalLieSubmodule ℤ (Fin 2 → ℤ) : Set _) ∧
      scomm (TensorAlgebra.ι ℤ e₀) (TensorAlgebra.ι ℤ e₁) ∈
        LinearMap.ker (signedRandomToTop ℤ (Fin 2 → ℤ)) := by
  intro e₀ e₁
  have hmem : scomm (TensorAlgebra.ι ℤ e₀) (TensorAlgebra.ι ℤ e₁) ∈
      Algebra.adjoin ℤ (signedTotalLieSubmodule ℤ (Fin 2 → ℤ) : Set _) :=
    Algebra.subset_adjoin <| Submodule.mem_sup_left <|
      signedLieComponent_le_signedDerivedLieSubmodule (le_refl 2)
        (mem_submoduleScomm_of_mem (LinearMap.mem_range_self _ e₀) (LinearMap.mem_range_self _ e₁))
  refine ⟨fun hzero ↦ ?_, hmem, adjoin_signedTotalLieSubmodule_le_ker hmem⟩
  have hc : firstFactorContract (LinearMap.proj 1)
      (firstFactorContract (LinearMap.proj 0)
        (scomm (TensorAlgebra.ι ℤ e₀) (TensorAlgebra.ι ℤ e₁))) = 1 := by
    rw [scomm_ι_ι, map_add, firstFactorContract_ι_mul, firstFactorContract_ι_mul]
    simp [e₀, e₁, firstFactorContract_ι]
  rw [hzero, map_zero, map_zero] at hc
  have h10 : (TensorAlgebra.lift ℤ (0 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ)) 1 = 0 := by rw [← hc, map_zero]
  simp at h10

/-- Commutative characteristic-`2` dual-numbers base ring $\mathbb{F}_2 \oplus \mathbb{F}_2^3$. -/
abbrev LundkvistRing : Type := TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)

/-- Alternating cyclic wedge action of `Fin 3 → ZMod 2` on `Fin 3 → ZMod 2` defining scalar
multiplication on `LundkvistModule`. -/
def lundkvistWedge (x u : Fin 3 → ZMod 2) (i : Fin 3) : ZMod 2 :=
  if i = 0 then x 0 * u 1 + x 1 * u 0
  else if i = 1 then x 1 * u 2 + x 2 * u 1
  else x 2 * u 0 + x 0 * u 2

/-- Non-free module $L = \mathbb{F}_2^3 \oplus \mathbb{F}_2^3$ over `LundkvistRing`. -/
@[ext]
structure LundkvistModule where
  /-- Generator-quotient coordinates in $\mathbb{F}_2^3$. -/
  u : Fin 3 → ZMod 2
  /-- Socle coordinates in $\mathbb{F}_2^3$. -/
  m : Fin 3 → ZMod 2

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide

/-- Componentwise additive commutative group structure on `LundkvistModule`. -/
instance instAddCommGroupLundkvistModule : AddCommGroup LundkvistModule where
  zero := ⟨0, 0⟩; add v w := ⟨v.u + w.u, v.m + w.m⟩
  neg v := ⟨-v.u, -v.m⟩; sub v w := ⟨v.u - w.u, v.m - w.m⟩
  nsmul n v := ⟨n • v.u, n • v.m⟩; zsmul n v := ⟨n • v.u, n • v.m⟩
  nsmul_zero _ := LundkvistModule.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n _ := LundkvistModule.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := LundkvistModule.ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n _ := LundkvistModule.ext (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := LundkvistModule.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  add_assoc _ _ _ := LundkvistModule.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := LundkvistModule.ext (zero_add _) (zero_add _)
  add_zero _ := LundkvistModule.ext (add_zero _) (add_zero _)
  add_comm _ _ := LundkvistModule.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := LundkvistModule.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := LundkvistModule.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Scalar action of `LundkvistRing` on `LundkvistModule` via `lundkvistWedge`. -/
instance instSMulLundkvistModule : SMul LundkvistRing LundkvistModule where
  smul r v := ⟨r.fst • v.u, r.fst • v.m + lundkvistWedge r.snd v.u⟩

@[simp] private theorem LundkvistModule.zero_u : (0 : LundkvistModule).u = 0 := rfl
@[simp] private theorem LundkvistModule.zero_m : (0 : LundkvistModule).m = 0 := rfl
@[simp] private theorem LundkvistModule.add_u (v w : LundkvistModule) : (v + w).u = v.u + w.u := rfl
@[simp] private theorem LundkvistModule.add_m (v w : LundkvistModule) : (v + w).m = v.m + w.m := rfl
@[simp] private theorem LundkvistModule.smul_u (r : LundkvistRing) (v : LundkvistModule) :
    (r • v).u = r.fst • v.u := rfl
@[simp] private theorem LundkvistModule.smul_m (r : LundkvistRing) (v : LundkvistModule) :
    (r • v).m = r.fst • v.m + lundkvistWedge r.snd v.u := rfl

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i :=
  Fin.forall_fin_succ.mpr
    ⟨h0, Fin.forall_fin_succ.mpr ⟨h1, Fin.forall_fin_succ.mpr ⟨h2, fun i ↦ i.elim0⟩⟩⟩
private theorem fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem fin3_two_ne_one : (2 : Fin 3) ≠ 1 := by decide

/-- `LundkvistRing`-module structure on `LundkvistModule`. -/
instance instModuleLundkvistModule : Module LundkvistRing LundkvistModule where
  one_smul v := by
    refine LundkvistModule.ext (by simp) (funext (fin3_forall ?_ ?_ ?_)) <;>
      simp [lundkvistWedge, fin3_two_ne_zero, fin3_two_ne_one]
  mul_smul r s v := by
    refine LundkvistModule.ext (by simp [mul_smul]) (funext (fin3_forall ?_ ?_ ?_)) <;>
      · simp only [LundkvistModule.smul_u, LundkvistModule.smul_m, TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, lundkvistWedge, one_ne_zero,
          fin3_two_ne_zero, fin3_two_ne_one, ↓reduceIte]; ring
  smul_zero r := by
    refine LundkvistModule.ext (by simp) (funext (fin3_forall ?_ ?_ ?_)) <;>
      simp [lundkvistWedge, fin3_two_ne_zero, fin3_two_ne_one]
  smul_add r v w := by
    refine LundkvistModule.ext (by simp [smul_add]) (funext (fin3_forall ?_ ?_ ?_)) <;>
      · simp only [LundkvistModule.smul_m, LundkvistModule.add_u, LundkvistModule.add_m,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, lundkvistWedge, one_ne_zero,
          fin3_two_ne_zero, fin3_two_ne_one, ↓reduceIte]; ring
  add_smul r s v := by
    refine LundkvistModule.ext (by simp [add_smul]) (funext (fin3_forall ?_ ?_ ?_)) <;>
      · simp only [LundkvistModule.smul_m, LundkvistModule.add_m, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lundkvistWedge,
          one_ne_zero, fin3_two_ne_zero, fin3_two_ne_one, ↓reduceIte]; ring
  zero_smul v := by
    refine LundkvistModule.ext (by simp) (funext (fin3_forall ?_ ?_ ?_)) <;>
      simp [lundkvistWedge, fin3_two_ne_zero, fin3_two_ne_one]

/-- Generator elements $f_0, f_1, f_2$ of `LundkvistModule`. -/
def lundkvistF (i : Fin 3) : LundkvistModule := ⟨Pi.single i 1, 0⟩
/-- Socle elements $e_0, e_1, e_2$ of `LundkvistModule`. -/
def lundkvistE (i : Fin 3) : LundkvistModule := ⟨0, Pi.single i 1⟩
private def lundkvistXi (i : Fin 3) : LundkvistRing := TrivSqZeroExt.inr (Pi.single i 1)

/-- The degree-`2` tensor `ι f₀ * ι e₁ + ι f₁ * ι e₂ + ι f₂ * ι e₀` separating
$(L^{\otimes 2} \cap \mathrm{Ker}(\mathbf{t}))$ from $\mathfrak{h}^\star$. -/
noncomputable def lundkvistTensor : TensorAlgebra LundkvistRing LundkvistModule :=
  TensorAlgebra.ι LundkvistRing (lundkvistF 0) * TensorAlgebra.ι LundkvistRing (lundkvistE 1) +
    TensorAlgebra.ι LundkvistRing (lundkvistF 1) * TensorAlgebra.ι LundkvistRing (lundkvistE 2) +
    TensorAlgebra.ι LundkvistRing (lundkvistF 2) * TensorAlgebra.ι LundkvistRing (lundkvistE 0)

private theorem lundkvistRing_add_self (r : LundkvistRing) : r + r = 0 :=
  TrivSqZeroExt.ext (zmod2_add_self r.fst) (funext fun i ↦ zmod2_add_self (r.snd i))
private theorem lundkvistRing_neg_one : (-1 : LundkvistRing) = 1 :=
  TrivSqZeroExt.ext (zmod2_neg_eq 1) (funext fun _ ↦ zmod2_neg_eq 0)
private theorem tensor_lundkvist_add_self (z : TensorAlgebra LundkvistRing LundkvistModule) :
    z + z = 0 := by rw [← one_smul LundkvistRing z, ← add_smul, lundkvistRing_add_self, zero_smul]

/-- `lundkvistTensor` lies in `range (ι _) ^ 2 ⊓ ker (signedRandomToTop _ _)`. -/
theorem lundkvistTensor_mem_pow_two_inf_ker :
    lundkvistTensor ∈
      LinearMap.range (TensorAlgebra.ι LundkvistRing :
        LundkvistModule →ₗ[LundkvistRing] TensorAlgebra LundkvistRing LundkvistModule) ^ 2 ⊓
        LinearMap.ker (signedRandomToTop LundkvistRing LundkvistModule) := by
  refine ⟨?_, ?_⟩
  · rw [lundkvistTensor, sq]
    refine add_mem (add_mem ?_ ?_) ?_ <;>
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  · let f := fun i : Fin 3 ↦ TensorAlgebra.ι LundkvistRing (lundkvistF i)
    let e := fun i : Fin 3 ↦ TensorAlgebra.ι LundkvistRing (lundkvistE i)
    have ht2 : ∀ x y : LundkvistModule, signedRandomToTop LundkvistRing LundkvistModule
        (TensorAlgebra.ι LundkvistRing x * TensorAlgebra.ι LundkvistRing y) =
        TensorAlgebra.ι LundkvistRing x * TensorAlgebra.ι LundkvistRing y +
          TensorAlgebra.ι LundkvistRing y * TensorAlgebra.ι LundkvistRing x := fun x y ↦ by
      have hx1 : TensorAlgebra.ι LundkvistRing x ∈ LinearMap.range (TensorAlgebra.ι _) ^ 1 := by
        rw [pow_one]; exact LinearMap.mem_range_self _ x
      rw [signedRandomToTop_mul_of_mem hx1, signedRandomToTop_ι, signedRandomToTop_ι,
        secondSlotInsert_ι, pow_one, lundkvistRing_neg_one, one_smul]
    have he_mk : ∀ {v w : LundkvistModule},
        v.u 0 = w.u 0 → v.u 1 = w.u 1 → v.u 2 = w.u 2 →
        v.m 0 = w.m 0 → v.m 1 = w.m 1 → v.m 2 = w.m 2 → v = w := fun h0 h1 h2 m0 m1 m2 ↦
      LundkvistModule.ext (funext (fin3_forall h0 h1 h2)) (funext (fin3_forall m0 m1 m2))
    have hpair_zero : ∀ (i j m : Fin 3),
        lundkvistE j = lundkvistXi m • lundkvistF j →
        lundkvistE m = lundkvistXi m • lundkvistF i →
        f i * e j + e m * f j = 0 := fun i j m h1 h2 ↦ by
      dsimp only [f, e]; rw [h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc]
      exact tensor_lundkvist_add_self _
    have hc1 : f 0 * e 1 + e 2 * f 1 = 0 := hpair_zero 0 1 2
      (by refine he_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> decide) (by refine he_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    have hc2 : f 1 * e 2 + e 0 * f 2 = 0 := hpair_zero 1 2 0
      (by refine he_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> decide) (by refine he_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    have hc3 : f 2 * e 0 + e 1 * f 0 = 0 := hpair_zero 2 0 1
      (by refine he_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> decide) (by refine he_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
    change signedRandomToTop LundkvistRing LundkvistModule lundkvistTensor = 0
    rw [lundkvistTensor, map_add, map_add, ht2, ht2, ht2]
    calc (f 0 * e 1 + e 1 * f 0) + (f 1 * e 2 + e 2 * f 1) + (f 2 * e 0 + e 0 * f 2)
      _ = (f 0 * e 1 + e 2 * f 1) + (f 1 * e 2 + e 0 * f 2) + (f 2 * e 0 + e 1 * f 0) := by abel
      _ = 0 := by rw [hc1, hc2, hc3, add_zero, add_zero]

private def lundkvistBeta (v w : LundkvistModule) : ZMod 2 :=
  v.m 0 * w.u 2 + v.m 1 * w.u 0 + v.m 2 * w.u 1 + w.m 0 * v.u 2 + w.m 1 * v.u 0 + w.m 2 * v.u 1
private theorem lundkvistBeta_comm (v w : LundkvistModule) :
    lundkvistBeta v w = lundkvistBeta w v := by simp only [lundkvistBeta]; ring
private theorem lundkvistBeta_add_left (v₁ v₂ w : LundkvistModule) :
    lundkvistBeta (v₁ + v₂) w = lundkvistBeta v₁ w + lundkvistBeta v₂ w := by
  simp only [lundkvistBeta, LundkvistModule.add_u, LundkvistModule.add_m, Pi.add_apply]; ring
private theorem lundkvistBeta_add_right (v w₁ w₂ : LundkvistModule) :
    lundkvistBeta v (w₁ + w₂) = lundkvistBeta v w₁ + lundkvistBeta v w₂ := by
  rw [lundkvistBeta_comm, lundkvistBeta_add_left, lundkvistBeta_comm w₁, lundkvistBeta_comm w₂]
private theorem lundkvistBeta_smul_self (s : LundkvistRing) (v : LundkvistModule) :
    lundkvistBeta (s • v) v = 0 := by
  simp only [lundkvistBeta, LundkvistModule.smul_u, LundkvistModule.smul_m, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, lundkvistWedge, ↓reduceIte, one_ne_zero, fin3_two_ne_zero,
    fin3_two_ne_one]
  trans 2 * (s.fst * (v.m 0 * v.u 2 + v.m 1 * v.u 0 + v.m 2 * v.u 1) +
    s.snd 0 * v.u 1 * v.u 2 + s.snd 1 * v.u 0 * v.u 2 + s.snd 2 * v.u 0 * v.u 1)
  · ring
  · rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
private theorem lundkvistBeta_smul_comm (s : LundkvistRing) (v w : LundkvistModule) :
    lundkvistBeta (s • v) w = lundkvistBeta v (s • w) := by
  have hsum := lundkvistBeta_smul_self s (v + w)
  rw [smul_add, lundkvistBeta_add_left, lundkvistBeta_add_right, lundkvistBeta_add_right,
    lundkvistBeta_smul_self, lundkvistBeta_smul_self, zero_add, add_zero,
    lundkvistBeta_comm (s • w) v] at hsum
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hsum

@[ext] private structure LundkvistDual where
  toFun : LundkvistRing →+ ZMod 2
private noncomputable instance : AddCommGroup LundkvistDual where
  zero := ⟨0⟩; add a b := ⟨a.toFun + b.toFun⟩; neg a := ⟨-a.toFun⟩; sub a b := ⟨a.toFun - b.toFun⟩
  nsmul n a := ⟨n • a.toFun⟩; zsmul n a := ⟨n • a.toFun⟩
  nsmul_zero _ := LundkvistDual.ext (zero_smul ℕ _); add_zero _ := LundkvistDual.ext (add_zero _)
  nsmul_succ n a := LundkvistDual.ext (succ_nsmul a.toFun n)
  zsmul_zero' a := LundkvistDual.ext (zero_smul ℤ a.toFun)
  zsmul_succ' n a := LundkvistDual.ext (SubNegMonoid.zsmul_succ' n a.toFun)
  zsmul_neg' n a := LundkvistDual.ext (SubNegMonoid.zsmul_neg' n a.toFun)
  add_assoc _ _ _ := LundkvistDual.ext (add_assoc _ _ _)
  zero_add _ := LundkvistDual.ext (zero_add _); add_comm _ _ := LundkvistDual.ext (add_comm _ _)
  neg_add_cancel _ := LundkvistDual.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := LundkvistDual.ext (sub_eq_add_neg _ _)
private noncomputable instance : Module LundkvistRing LundkvistDual where
  smul r φ := ⟨{ toFun := fun s ↦ φ.toFun (r * s), map_zero' := by simp,
                 map_add' := fun s₁ s₂ ↦ by rw [mul_add, map_add] }⟩
  one_smul φ := LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ congrArg φ.toFun (one_mul s)
  mul_smul r₁ r₂ φ := LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ by
    change φ.toFun ((r₁ * r₂) * s) = φ.toFun (r₂ * (r₁ * s)); rw [mul_comm r₁ r₂, mul_assoc]
  smul_zero _ := LundkvistDual.ext <| AddMonoidHom.ext fun _ ↦ rfl
  smul_add _ _ _ := LundkvistDual.ext <| AddMonoidHom.ext fun _ ↦ rfl
  add_smul r₁ r₂ φ := LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ by
    change φ.toFun ((r₁ + r₂) * s) = φ.toFun (r₁ * s) + φ.toFun (r₂ * s); rw [add_mul, map_add]
  zero_smul φ := LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ by
    change φ.toFun (0 * s) = 0; rw [zero_mul, map_zero]
private noncomputable def lundkvistPairing (v w : LundkvistModule) : LundkvistDual :=
  ⟨{ toFun := fun s ↦ lundkvistBeta (s • v) w
     map_zero' := by simp [lundkvistBeta]
     map_add' := fun s₁ s₂ ↦ by rw [add_smul, lundkvistBeta_add_left] }⟩
private theorem lundkvistPairing_comm (v w : LundkvistModule) :
    lundkvistPairing v w = lundkvistPairing w v :=
  LundkvistDual.ext <| AddMonoidHom.ext fun s ↦
    (lundkvistBeta_smul_comm s v w).trans (lundkvistBeta_comm v (s • w))
private theorem lundkvistPairing_self (v : LundkvistModule) : lundkvistPairing v v = 0 :=
  LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ lundkvistBeta_smul_self s v
private theorem lundkvistPairing_smul_left (r : LundkvistRing) (v w : LundkvistModule) :
    lundkvistPairing (r • v) w = r • lundkvistPairing v w :=
  LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ by
    change lundkvistBeta (s • (r • v)) w = lundkvistBeta ((r * s) • v) w
    rw [← mul_smul, mul_comm s r]
private theorem lundkvistPairing_smul_right (r : LundkvistRing) (v w : LundkvistModule) :
    lundkvistPairing v (r • w) = r • lundkvistPairing v w := by
  rw [lundkvistPairing_comm, lundkvistPairing_smul_left, lundkvistPairing_comm]

private abbrev LundkvistRep : Type := LundkvistRing × LundkvistModule × LundkvistDual
private noncomputable def lundkvistEnd :
    LundkvistModule →ₗ[LundkvistRing] Module.End LundkvistRing LundkvistRep where
  toFun x :=
    { toFun := fun p ↦ (0, p.1 • x, lundkvistPairing x p.2.1)
      map_add' := fun p q ↦ Prod.ext (zero_add 0).symm <| Prod.ext (add_smul p.1 q.1 x) <|
        LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ lundkvistBeta_add_right (s • x) p.2.1 q.2.1
      map_smul' := fun r p ↦ Prod.ext (smul_zero r).symm <| Prod.ext (mul_smul r p.1 x)
        (lundkvistPairing_smul_right r x p.2.1) }
  map_add' x y := LinearMap.ext fun p ↦ Prod.ext (zero_add 0).symm <| Prod.ext (smul_add p.1 x y) <|
    LundkvistDual.ext <| AddMonoidHom.ext fun s ↦ by
      change lundkvistBeta (s • (x + y)) p.2.1 =
        lundkvistBeta (s • x) p.2.1 + lundkvistBeta (s • y) p.2.1
      rw [smul_add, lundkvistBeta_add_left]
  map_smul' r x := LinearMap.ext fun p ↦ Prod.ext (smul_zero r).symm <|
    Prod.ext (by dsimp; exact smul_comm p.1 r x) (lundkvistPairing_smul_left r x p.2.1)

private theorem lundkvistEnd_mul_apply (x y : LundkvistModule) (p : LundkvistRep) :
    (lundkvistEnd x * lundkvistEnd y) p = (0, 0, p.1 • lundkvistPairing x y) := by
  change (0, (0 : LundkvistRing) • x, lundkvistPairing x (p.1 • y)) = _
  rw [zero_smul, lundkvistPairing_smul_right]
private theorem lundkvistEnd_mul_comm (x y : LundkvistModule) :
    lundkvistEnd x * lundkvistEnd y = lundkvistEnd y * lundkvistEnd x :=
  LinearMap.ext fun p ↦ by
    rw [lundkvistEnd_mul_apply, lundkvistEnd_mul_apply, lundkvistPairing_comm]
private theorem lundkvistEnd_mul_self (x : LundkvistModule) : lundkvistEnd x * lundkvistEnd x = 0 :=
  LinearMap.ext fun p ↦ by rw [lundkvistEnd_mul_apply, lundkvistPairing_self, smul_zero]; rfl

/-- Despite lying in $L^{\otimes 2} \cap \mathrm{Ker}(\mathbf{t})$, `lundkvistTensor` does NOT lie
in $\mathfrak{h}^\star$. -/
theorem lundkvistTensor_notMem_adjoin_signedTotalLieSubmodule :
    lundkvistTensor ∉ Algebra.adjoin LundkvistRing
      (signedTotalLieSubmodule LundkvistRing LundkvistModule : Set _) := by
  let Φ : TensorAlgebra LundkvistRing LundkvistModule →ₐ[LundkvistRing]
      Module.End LundkvistRing LundkvistRep := TensorAlgebra.lift LundkvistRing lundkvistEnd
  have hcomm_gen : ∀ (x : LundkvistModule) (U : TensorAlgebra LundkvistRing LundkvistModule),
      lundkvistEnd x * Φ U = Φ U * lundkvistEnd x := fun x U ↦ by
    induction U using TensorAlgebra.induction with
    | algebraMap r => rw [Φ.commutes]; exact (Algebra.commutes r (lundkvistEnd x)).symm
    | ι y => simpa [Φ] using lundkvistEnd_mul_comm x y
    | mul U₁ U₂ ih₁ ih₂ => rw [map_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
    | add U₁ U₂ ih₁ ih₂ => rw [map_add, mul_add, add_mul, ih₁, ih₂]
  have hΦ_comm : ∀ U V : TensorAlgebra LundkvistRing LundkvistModule,
      Φ U * Φ V = Φ V * Φ U := fun U V ↦ by
    induction U using TensorAlgebra.induction with
    | algebraMap r => rw [Φ.commutes]; exact Algebra.commutes r (Φ V)
    | ι x => simpa [Φ] using hcomm_gen x V
    | mul U₁ U₂ ih₁ ih₂ => rw [map_mul, mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    | add U₁ U₂ ih₁ ih₂ => rw [map_add, add_mul, mul_add, ih₁, ih₂]
  have hscomm_zero : ∀ U V : TensorAlgebra LundkvistRing LundkvistModule, Φ (scomm U V) = 0 := by
    have hmap : scomm.compr₂ Φ.toLinearMap = 0 := by
      refine linearMap_ext_tprod fun n u ↦ linearMap_ext_tprod fun m v ↦ ?_
      change Φ (scomm _ _) = 0
      rw [scomm_of_mem (tprod_mem_pow_range_ι n u) (tprod_mem_pow_range_ι m v),
        lundkvistRing_neg_one, one_pow, one_smul, map_sub, map_mul, map_mul, hΦ_comm, sub_self]
    exact fun U V ↦ LinearMap.congr_fun (LinearMap.congr_fun hmap U) V
  have htotal_ker : signedTotalLieSubmodule LundkvistRing LundkvistModule ≤
      LinearMap.ker Φ.toLinearMap := by
    refine sup_le (iSup₂_le fun i hi ↦ ?_) ?_
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [show n + 2 = (n + 1) + 1 from rfl, signedLieComponent_succ_of_pos (Nat.succ_pos n)]
      exact Submodule.map₂_le.mpr fun u _ v _ ↦ hscomm_zero u v
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨x, rfl⟩
      simpa [Φ] using lundkvistEnd_mul_self x
  have hadj_le : Algebra.adjoin LundkvistRing
      (signedTotalLieSubmodule LundkvistRing LundkvistModule : Set _) ≤
      (⊥ : Subalgebra LundkvistRing (Module.End LundkvistRing LundkvistRep)).comap Φ :=
    Algebra.adjoin_le fun z hz ↦ by
      change Φ z ∈ (⊥ : Subalgebra _ _); rw [show Φ z = 0 from htotal_ker hz]; exact zero_mem _
  intro hmem
  rcases Algebra.mem_bot.mp (hadj_le hmem) with ⟨r, hr⟩
  let p₀ : LundkvistRep := (1, 0, 0)
  have hf_zero : ((Φ lundkvistTensor p₀).2.2).toFun 1 = 0 := by
    rw [show Φ lundkvistTensor = algebraMap LundkvistRing _ r from hr.symm]
    change ((r • (0 : LundkvistDual)).toFun) 1 = 0; rw [smul_zero]; rfl
  have hf_one : ((Φ lundkvistTensor p₀).2.2).toFun 1 = 1 := by
    have hpair : ∀ x y : LundkvistModule,
        (((lundkvistEnd x * lundkvistEnd y) p₀).2.2).toFun 1 = lundkvistBeta x y := fun x y ↦ by
      rw [lundkvistEnd_mul_apply]
      change ((1 : LundkvistRing) • lundkvistPairing x y).toFun 1 = lundkvistBeta x y
      rw [one_smul]; change lundkvistBeta ((1 : LundkvistRing) • x) y = _; rw [one_smul]
    simp only [Φ, lundkvistTensor, map_add, map_mul, TensorAlgebra.lift_ι_apply,
      LinearMap.add_apply, Prod.snd_add]
    change (((lundkvistEnd (lundkvistF 0) * lundkvistEnd (lundkvistE 1)) p₀).2.2.toFun 1 +
        ((lundkvistEnd (lundkvistF 1) * lundkvistEnd (lundkvistE 2)) p₀).2.2.toFun 1) +
      ((lundkvistEnd (lundkvistF 2) * lundkvistEnd (lundkvistE 0)) p₀).2.2.toFun 1 = 1
    rw [hpair, hpair, hpair]; decide
  exact one_ne_zero (hf_one.symm.trans hf_zero)

/-- `LundkvistModule` is not a free module over `LundkvistRing`. -/
theorem not_module_free_lundkvistModule : ¬ Module.Free LundkvistRing LundkvistModule := by
  intro hfree; have hker := lundkvistTensor_mem_pow_two_inf_ker.2
  rw [← adjoin_signedTotalLieSubmodule_toSubmodule_eq_ker] at hker
  exact lundkvistTensor_notMem_adjoin_signedTotalLieSubmodule hker

/-- Explicit counterexample showing $\mathfrak{h}^\star = \mathrm{Ker}(\mathbf{t})$ fails without
`[Module.Free k L]`, witnessing
$L^{\otimes 2} \cap \mathrm{Ker}(\mathbf{t}) \not\subseteq \mathfrak{h}^\star$. -/
theorem exists_pow_two_inf_ker_not_le_adjoin_signedTotalLieSubmodule :
    ∃ (k L : Type) (_ : CommRing k) (_ : AddCommGroup L) (_ : Module k L),
      ¬ (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 2 ⊓
          LinearMap.ker (signedRandomToTop k L) ≤
        (Algebra.adjoin k (signedTotalLieSubmodule k L : Set _)).toSubmodule) :=
  ⟨LundkvistRing, LundkvistModule, inferInstance, inferInstance, inferInstance, fun hle ↦
    lundkvistTensor_notMem_adjoin_signedTotalLieSubmodule (hle lundkvistTensor_mem_pow_two_inf_ker)⟩

end WitnessesAndCounterexample

end Papers.arxiv_1505_01201
