module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Bialgebra.Subbialgebra.Hopf
public import Papers.arxiv_1505_01201.HigherShuffle.Symmetric
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.Dynkin

/-!
# Higher Unsigned Random-to-Top Operators $\mathbf{t}'_N$ and Joint Hopf Kernels $K_N$

Given a commutative ring `k` and a `k`-module `L`, this module completes Section 9 (TODO 9.2 and
TODO 9.3, including Eq. (30)) of Darij Grinberg, *The signed random-to-top operator on tensor
space* (`arXiv:1505.01201v2`), re-exporting `Papers.arxiv_1505_01201.HigherShuffle.Symmetric` and
proving all claims of TODO 9.3 under standard Lean axioms:
higher operators `higherUnsignedRandomToTop k L N` ($\mathbf{t}'_N$), subword action and
$\mathbf{t}'_1 = \mathbf{t}'$, kernel equivalence $\mathrm{Ker}(\mathbf{t}'_N) = \mathrm{Ker}(
(\pi_N \otimes \mathrm{id}) \circ \Delta)$, homogeneous subalgebra $K_N$
(`higherJointKernelSubalgebra k L N`), primitive inclusion $(\sum_{u > N} L'_u)^\star \subseteq
K_N$, Hopf subbialgebra structure over any field (`higherJointKernelSubbialgebra k L N`), and
equality $K_N = (\sum_{u > N} L'_u)^\star$ over any characteristic-`0` field
(`higherJointKernelSubalgebra_eq_adjoin_unsignedLieComponent_gt`), with a `ℚ` non-vacuity witness.

## Main declarations

- `Papers.arxiv_1505_01201.higherUnsignedRandomToTop`,
  `Papers.arxiv_1505_01201.higherUnsignedRandomToTop_tprod`,
  `Papers.arxiv_1505_01201.higherUnsignedRandomToTop_one_eq`,
  `Papers.arxiv_1505_01201.ker_higherUnsignedRandomToTop_eq_ker_rTensor_gradeProj_comul`.
- `Papers.arxiv_1505_01201.higherJointKernelSubmodule`,
  `Papers.arxiv_1505_01201.higherJointKernelSubalgebra`,
  `Papers.arxiv_1505_01201.isPrimitiveElem_of_mem_unsignedLieComponent`,
  `Papers.arxiv_1505_01201.unsignedLieComponent_le_higherJointKernelSubmodule`,
  `Papers.arxiv_1505_01201.adjoin_iSup_unsignedLieComponent_gt_le_higherJointKernel`.
- `Papers.arxiv_1505_01201.isSubbialgebra_higherJointKernelSubalgebra`,
  `Papers.arxiv_1505_01201.higherJointKernelSubbialgebra`,
  `Papers.arxiv_1505_01201.isHopfSubbialgebra_higherJointKernelSubbialgebra`,
  `Papers.arxiv_1505_01201.eulerDerivation`,
  `Papers.arxiv_1505_01201.mem_unsignedLieComponent_of_isPrimitiveElem`,
  `Papers.arxiv_1505_01201.higherJointKernelSubalgebra_eq_adjoin_unsignedLieComponent_gt`,
  `Papers.arxiv_1505_01201.exists_mem_higherJointKernelSubmodule_rat`.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`): TODO 9.2 (lines 2959–2986, re-exported from
  `HigherShuffle/Symmetric.lean`) and TODO 9.3 / Eq. (30) (lines 2988–3119).
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_1505_01201

/-! ### 1. Higher operators $\mathbf{t}'_N$, Hopf comultiplication, and joint kernel $K_N$ -/

section HigherOperators

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

variable (k L) in
/-- The `N`-th higher unsigned random-to-top `k`-linear operator
$\mathbf{t}'_N = \mu \circ (\pi_N \otimes \mathrm{id}) \circ \Delta$ on `TensorAlgebra k L`. -/
noncomputable def higherUnsignedRandomToTop (N : ℕ) : TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  LinearMap.mul' k (TensorAlgebra k L) ∘ₗ
    TensorProduct.map (gradeProj k L N) (LinearMap.id : TensorAlgebra k L →ₗ[k] _) ∘ₗ
    Coalgebra.comul (R := k)

/-- Explicit increasing-`N`-subword formula for `higherUnsignedRandomToTop k L N` on a pure word. -/
theorem higherUnsignedRandomToTop_tprod (m N : ℕ) (u : Fin m → L) :
    higherUnsignedRandomToTop k L N (TensorAlgebra.tprod k L m u) =
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun s ↦ s.card = N),
        subwordProd k L u s * subwordProd k L u sᶜ := by
  change LinearMap.mul' k (TensorAlgebra k L)
    (TensorProduct.map (gradeProj k L N) (LinearMap.id : TensorAlgebra k L →ₗ[k] _)
      (Coalgebra.comul (R := k) (TensorAlgebra.tprod k L m u))) = _
  rw [rTensor_gradeProj_comul_tprod, map_sum]; rfl

/-- The first higher operator `higherUnsignedRandomToTop k L 1` coincides with
`unsignedRandomToTop k L` ($\mathbf{t}'_1 = \mathbf{t}'$). -/
@[simp]
theorem higherUnsignedRandomToTop_one_eq :
    higherUnsignedRandomToTop k L 1 = unsignedRandomToTop k L := by
  have h1_deg : (1 : TensorAlgebra k L) ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 0 := by
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  have h10 : gradeProj k L 1 (1 : TensorAlgebra k L) = 0 := gradeProj_of_mem_ne h1_deg (by omega)
  have hmul_right : ∀ (z : TensorAlgebra k L ⊗[k] TensorAlgebra k L) (b : TensorAlgebra k L),
      LinearMap.mul' k (TensorAlgebra k L) (z * (1 ⊗ₜ[k] b)) =
        LinearMap.mul' k (TensorAlgebra k L) z * b := by
    intro z b
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [mul_assoc]
    | add u v hu hv => simp [add_mul, hu, hv]
  have hstep : ∀ (y : TensorAlgebra k L) (v : L),
      higherUnsignedRandomToTop k L 1 (y * TensorAlgebra.ι k v) =
        higherUnsignedRandomToTop k L 1 y * TensorAlgebra.ι k v + TensorAlgebra.ι k v * y := by
    intro y v
    have hv : TensorAlgebra.ι k v ∈
        LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 1 := by
      rw [pow_one]; exact LinearMap.mem_range_self _ v
    have hv0 : gradeProj k L 0 (TensorAlgebra.ι k v) = 0 := gradeProj_of_mem_ne hv (by omega)
    have hc1 : TensorProduct.map (gradeProj k L 1) LinearMap.id
        (Coalgebra.comul (R := k) (TensorAlgebra.ι k v)) = TensorAlgebra.ι k v ⊗ₜ[k] 1 := by
      rw [TensorAlgebra.comul_ι, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.id_apply, gradeProj_of_mem_same hv, h10,
        TensorProduct.zero_tmul, add_zero]
    have hc0 : TensorProduct.map (gradeProj k L 0) LinearMap.id
        (Coalgebra.comul (R := k) (TensorAlgebra.ι k v)) = 1 ⊗ₜ[k] TensorAlgebra.ι k v := by
      rw [TensorAlgebra.comul_ι, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.id_apply, hv0, gradeProj_of_mem_same h1_deg,
        TensorProduct.zero_tmul, zero_add]
    change LinearMap.mul' k (TensorAlgebra k L)
      (TensorProduct.map (gradeProj k L 1) LinearMap.id
        (Coalgebra.comul (R := k) (y * TensorAlgebra.ι k v))) = _
    rw [Bialgebra.comul_mul, rTensor_gradeProj_mul 1, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.sub_zero, Nat.sub_self, rTensor_gradeProj_comul_zero, hc1, hc0, map_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.mul'_apply, hmul_right]
    exact add_comm _ _
  have hind : ∀ z y : TensorAlgebra k L,
      higherUnsignedRandomToTop k L 1 y = unsignedRandomToTop k L y →
        higherUnsignedRandomToTop k L 1 (y * z) = unsignedRandomToTop k L (y * z) := by
    intro z
    induction z using TensorAlgebra.induction with
    | algebraMap r =>
      intro y hy
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, map_smul, hy]
    | ι v =>
      intro y hy
      rw [hstep, unsignedRandomToTop_mul, unsignedRandomToTop_ι, secondSlotInsert_ι, hy]
    | mul z₁ z₂ ih₁ ih₂ => intro y hy; rw [← mul_assoc]; exact ih₂ _ (ih₁ _ hy)
    | add z₁ z₂ ih₁ ih₂ => intro y hy; rw [mul_add, map_add, map_add, ih₁ y hy, ih₂ y hy]
  have h1 : higherUnsignedRandomToTop k L 1 1 = unsignedRandomToTop k L 1 := by
    rw [unsignedRandomToTop_one]
    change LinearMap.mul' k (TensorAlgebra k L)
      (TensorProduct.map (gradeProj k L 1) LinearMap.id (Coalgebra.comul (R := k) 1)) = 0
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, h10,
      TensorProduct.zero_tmul, map_zero]
  ext x; simpa only [one_mul] using hind x 1 h1

/-- Kernel equality $\mathrm{Ker}(\mathbf{t}'_N) = \mathrm{Ker}((\pi_N \otimes \mathrm{id}) \circ
\Delta)$. -/
theorem ker_higherUnsignedRandomToTop_eq_ker_rTensor_gradeProj_comul (N : ℕ) :
    LinearMap.ker (higherUnsignedRandomToTop k L N) =
      LinearMap.ker (TensorProduct.map (gradeProj k L N) (LinearMap.id : TensorAlgebra k L →ₗ[k] _)
        ∘ₗ Coalgebra.comul (R := k)) := by
  ext x; simp only [LinearMap.mem_ker, higherUnsignedRandomToTop, LinearMap.comp_apply]
  exact ⟨eq_zero_of_mul_map_gradeProj_eq_zero, fun h ↦ by rw [h, map_zero]⟩

/-- `higherUnsignedRandomToTop k L N` preserves `LinearMap.range (TensorAlgebra.ι k) ^ m`. -/
theorem higherUnsignedRandomToTop_mem_pow_range_ι (N : ℕ) {m : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    higherUnsignedRandomToTop k L N x ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m := by
  change LinearMap.mul' k (TensorAlgebra k L)
    (TensorProduct.map (gradeProj k L N) LinearMap.id (Coalgebra.comul (R := k) x)) ∈ _
  by_cases hNm : N ≤ m
  · rw [rTensor_gradeProj_comul_eq_map_of_mem_pow_range_ι N hx]
    induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
      have hprod := Submodule.mul_mem_mul
        (gradeProj_mem_pow_range_ι N a) (gradeProj_mem_pow_range_ι (m - N) b)
      rwa [← pow_add, Nat.add_sub_of_le hNm] at hprod
    | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
  · rw [rTensor_gradeProj_comul_of_lt (Nat.lt_of_not_ge hNm) hx, map_zero]; exact zero_mem _

/-- The kernel `LinearMap.ker (higherUnsignedRandomToTop k L N)` is `ℕ`-homogeneous. -/
theorem isHomogeneous_ker_higherUnsignedRandomToTop (N : ℕ) :
    (LinearMap.ker (higherUnsignedRandomToTop k L N)).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) :=
  isHomogeneous_ker_of_mem_pow_range_ι (higherUnsignedRandomToTop k L N) fun _ _ hx ↦
    higherUnsignedRandomToTop_mem_pow_range_ι N hx

variable (k L) in
/-- The joint kernel submodule $K_N = \bigcap_{p = 1}^N \mathrm{Ker}(\mathbf{t}'_p)$. -/
noncomputable def higherJointKernelSubmodule (N : ℕ) : Submodule k (TensorAlgebra k L) :=
  ⨅ p ∈ Finset.Icc 1 N, LinearMap.ker (higherUnsignedRandomToTop k L p)

/-- Membership in `higherJointKernelSubmodule k L N` by vanishing for `1 ≤ p ≤ N`. -/
theorem mem_higherJointKernelSubmodule_iff {N : ℕ} {x : TensorAlgebra k L} :
    x ∈ higherJointKernelSubmodule k L N ↔
      ∀ p : ℕ, 1 ≤ p → p ≤ N → higherUnsignedRandomToTop k L p x = 0 := by
  simp [higherJointKernelSubmodule, Finset.mem_Icc]

/-- Comultiplication characterization of `higherJointKernelSubmodule k L N`. -/
theorem mem_higherJointKernelSubmodule_iff_comul {N : ℕ} {x : TensorAlgebra k L} :
    x ∈ higherJointKernelSubmodule k L N ↔
      ∀ p : ℕ, 1 ≤ p → p ≤ N →
        TensorProduct.map (gradeProj k L p) (LinearMap.id : TensorAlgebra k L →ₗ[k] _)
          (Coalgebra.comul (R := k) x) = 0 := by
  rw [mem_higherJointKernelSubmodule_iff]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  change x ∈ LinearMap.ker (higherUnsignedRandomToTop k L p) ↔
    x ∈ LinearMap.ker (TensorProduct.map (gradeProj k L p) LinearMap.id ∘ₗ Coalgebra.comul (R := k))
  rw [ker_higherUnsignedRandomToTop_eq_ker_rTensor_gradeProj_comul]

/-- For `N = 1`, `higherJointKernelSubmodule k L 1` recovers `ker (unsignedRandomToTop k L)`. -/
@[simp]
theorem higherJointKernelSubmodule_one :
    higherJointKernelSubmodule k L 1 = LinearMap.ker (unsignedRandomToTop k L) := by
  ext x; simp only [mem_higherJointKernelSubmodule_iff, LinearMap.mem_ker]
  refine ⟨fun h ↦ by simpa using h 1 le_rfl le_rfl, fun h p hp₁ hp₂ ↦ ?_⟩
  obtain rfl : p = 1 := by omega
  simpa using h

/-- The joint kernel `higherJointKernelSubmodule k L N` is `ℕ`-homogeneous. -/
theorem isHomogeneous_higherJointKernelSubmodule (N : ℕ) :
    (higherJointKernelSubmodule k L N).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) := by
  intro d x hx; rw [mem_higherJointKernelSubmodule_iff] at hx ⊢; intro p hp₁ hp₂
  exact LinearMap.mem_ker.mp
    (isHomogeneous_ker_higherUnsignedRandomToTop p d (LinearMap.mem_ker.mpr (hx p hp₁ hp₂)))

/-- The multiplicative identity `1` belongs to `higherJointKernelSubmodule k L N`. -/
theorem one_mem_higherJointKernelSubmodule (N : ℕ) :
    (1 : TensorAlgebra k L) ∈ higherJointKernelSubmodule k L N := by
  rw [mem_higherJointKernelSubmodule_iff_comul]; intro p hp₁ _
  have h1 : (1 : TensorAlgebra k L) ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 0 := by
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    gradeProj_of_mem_ne h1 (by omega), TensorProduct.zero_tmul]

/-- `higherJointKernelSubmodule k L N` is closed under multiplication over any commutative ring. -/
theorem mul_mem_higherJointKernelSubmodule (N : ℕ) {x y : TensorAlgebra k L}
    (hx : x ∈ higherJointKernelSubmodule k L N) (hy : y ∈ higherJointKernelSubmodule k L N) :
    x * y ∈ higherJointKernelSubmodule k L N := by
  rw [mem_higherJointKernelSubmodule_iff_comul] at hx hy ⊢; intro p hp₁ hp₂
  rw [Bialgebra.comul_mul, rTensor_gradeProj_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases eq_zero_or_pos i with rfl | hipos
  · rw [Nat.sub_zero, hy p hp₁ hp₂, mul_zero]
  · rw [hx i hipos (hip.trans hp₂), zero_mul]

variable (k L) in
/-- The joint kernel $K_N$ bundled as a `k`-subalgebra of `TensorAlgebra k L`. -/
noncomputable def higherJointKernelSubalgebra (N : ℕ) : Subalgebra k (TensorAlgebra k L) :=
  Submodule.toSubalgebra (higherJointKernelSubmodule k L N) (one_mem_higherJointKernelSubmodule N)
    fun _ _ hx hy ↦ mul_mem_higherJointKernelSubmodule N hx hy

@[simp]
theorem higherJointKernelSubalgebra_toSubmodule (N : ℕ) :
    (higherJointKernelSubalgebra k L N).toSubmodule = higherJointKernelSubmodule k L N := rfl

@[simp, grind =]
theorem mem_higherJointKernelSubalgebra_iff {N : ℕ} {x : TensorAlgebra k L} :
    x ∈ higherJointKernelSubalgebra k L N ↔ x ∈ higherJointKernelSubmodule k L N := Iff.rfl

private theorem unsignedLieComponent_le_skewPrimitive :
    ∀ u : ℕ, unsignedLieComponent k L u ≤ Coalgebra.skewPrimitive k (1 : TensorAlgebra k L) 1
  | 0 => bot_le
  | 1 => by rintro _ ⟨v, rfl⟩; exact TensorAlgebra.isPrimitiveElem_ι v
  | n + 2 => by
    rw [unsignedLieComponent_succ_of_pos (Nat.succ_pos n)]
    refine Submodule.map₂_le.mpr fun a ha b hb ↦ ?_
    have ha_prim : Bialgebra.IsPrimitiveElem k a := unsignedLieComponent_le_skewPrimitive 1 ha
    have hb_prim : Bialgebra.IsPrimitiveElem k b :=
      unsignedLieComponent_le_skewPrimitive (n + 1) hb
    rw [Coalgebra.mem_skewPrimitive, commutatorLinearMap_apply]
    exact ha_prim.commutator hb_prim

/-- Every element of `unsignedLieComponent k L u` ($L'_u$) is a primitive element of
`TensorAlgebra k L`. -/
theorem isPrimitiveElem_of_mem_unsignedLieComponent {u : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ unsignedLieComponent k L u) :
    Bialgebra.IsPrimitiveElem k x :=
  unsignedLieComponent_le_skewPrimitive u hx

/-- For every `u > N`, the iterated commutator component $L'_u$ (`unsignedLieComponent k L u`) is
contained in `higherJointKernelSubmodule k L N` ($K_N$). -/
theorem unsignedLieComponent_le_higherJointKernelSubmodule {N u : ℕ} (hu : N < u) :
    unsignedLieComponent k L u ≤ higherJointKernelSubmodule k L N := by
  intro x hx
  rw [mem_higherJointKernelSubmodule_iff_comul]
  intro p hp₁ hp₂
  have hprim := isPrimitiveElem_of_mem_unsignedLieComponent hx
  have hdeg := unsignedLieComponent_le_pow_range_ι u hx
  have h1 : (1 : TensorAlgebra k L) ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 0 := by
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  rw [hprim.comul_eq_tmul_add_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    gradeProj_of_mem_ne h1 (by omega), gradeProj_of_mem_ne hdeg (by omega),
    TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]

/-- The `k`-subalgebra generated by $\sum_{u > N} L'_u$ is contained in
`higherJointKernelSubalgebra k L N` ($(\sum_{u > N} L'_u)^\star \subseteq K_N$). -/
theorem adjoin_iSup_unsignedLieComponent_gt_le_higherJointKernel (N : ℕ) :
    Algebra.adjoin k
        ((⨆ u > N, unsignedLieComponent k L u : Submodule k (TensorAlgebra k L)) :
          Set (TensorAlgebra k L)) ≤
      higherJointKernelSubalgebra k L N := by
  rw [Algebra.adjoin_le_iff, ← Subalgebra.coe_toSubmodule,
    higherJointKernelSubalgebra_toSubmodule, SetLike.coe_subset_coe]
  exact iSup₂_le fun _ hu ↦ unsignedLieComponent_le_higherJointKernelSubmodule hu

end HigherOperators

/-! ### 2. Hopf subbialgebra structure and characteristic-`0` field theorem -/

section HopfAndCharZero

attribute [local instance] LieRing.ofAssociativeRing

section GeneralCommRing

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

private theorem tensorComponent_rTensor_map_assoc_symm (p : ℕ)
    (φ : Module.Dual k (TensorAlgebra k L))
    (u : TensorAlgebra k L ⊗[k] (TensorAlgebra k L ⊗[k] TensorAlgebra k L)) :
    LinearMap.tensorComponent φ
        ((TensorProduct.map (gradeProj k L p)
            (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L)).rTensor
          (TensorAlgebra k L)
          ((TensorProduct.assoc k (TensorAlgebra k L) (TensorAlgebra k L)
            (TensorAlgebra k L)).symm u)) =
      (LinearMap.tensorComponent φ).lTensor (TensorAlgebra k L)
        (TensorProduct.map (gradeProj k L p) LinearMap.id u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b c => simp [TensorProduct.tmul_smul]

private theorem tensorComponent_comul_mem_higherJointKernelSubmodule {N : ℕ}
    {x : TensorAlgebra k L} (hx : x ∈ higherJointKernelSubmodule k L N)
    (φ : Module.Dual k (TensorAlgebra k L)) :
    LinearMap.tensorComponent φ (Coalgebra.comul (R := k) x) ∈
      higherJointKernelSubmodule k L N := by
  rw [mem_higherJointKernelSubmodule_iff_comul] at hx ⊢
  intro p hp₁ hp₂
  rw [← LinearMap.comp_apply, ← LinearMap.tensorComponent_rTensor, LinearMap.rTensor_comp_apply,
    ← Coalgebra.coassoc_symm_apply, tensorComponent_rTensor_map_assoc_symm p φ,
    map_gradeProj_lTensor_comul p, hx p hp₁ hp₂, map_zero, map_zero]

/-- `higherJointKernelSubmodule k L N` is invariant under `HopfAlgebra.antipode k` over any
commutative ring `k`. -/
theorem antipode_mem_higherJointKernelSubmodule {N : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ higherJointKernelSubmodule k L N) :
    HopfAlgebra.antipode k x ∈ higherJointKernelSubmodule k L N := by
  rw [mem_higherJointKernelSubmodule_iff_comul] at hx ⊢
  intro p hp₁ hp₂
  rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, Coalgebra.comm_comul,
    TensorAlgebra.hopfAlgebraAntipode_eq, TensorProduct.map_map, LinearMap.id_comp,
    gradeProj_comp_antipode p, ← LinearMap.comp_id (TensorAlgebra.antipode (R := k) (M := L)),
    ← TensorProduct.map_map, hx p hp₁ hp₂, map_zero]

variable (k L) in
/-- Underlying `k`-linear degree operator of `eulerDerivation k L`, acting as `m • x` on
`LinearMap.range (TensorAlgebra.ι k) ^ m`. -/
noncomputable def eulerLinearMap : TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  (DirectSum.toModule k ℕ (TensorAlgebra k L) fun m ↦
      m • (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·)).toLinearMap

private theorem eulerLinearMap_of_mem_pow_range_ι {m : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    eulerLinearMap k L x = m • x := by
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) :=
    (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·)
  have hcoe : x = ((⟨x, hx⟩ : 𝒜 m) : TensorAlgebra k L) := rfl
  conv_lhs => rw [hcoe]
  change (DirectSum.toModule k ℕ (TensorAlgebra k L) fun n ↦ n • (𝒜 n).subtype)
    (DirectSum.decomposeLinearEquiv 𝒜 ((⟨x, hx⟩ : 𝒜 m) : TensorAlgebra k L)) = m • x
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, LinearMap.smul_apply]; rfl

variable (k L) in
/-- The Euler degree derivation on `TensorAlgebra k L`, acting as `m • x` on homogeneous elements
of degree `m`. -/
noncomputable def eulerDerivation : TauCeti.derivationLieAlgebra k (TensorAlgebra k L) :=
  ⟨eulerLinearMap k L, TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by
    have htprod : ∀ (d₁ : ℕ) (u₁ : Fin d₁ → L),
        eulerLinearMap k L (TensorAlgebra.tprod k L d₁ u₁ * y) =
          eulerLinearMap k L (TensorAlgebra.tprod k L d₁ u₁) * y +
            TensorAlgebra.tprod k L d₁ u₁ * eulerLinearMap k L y := by
      intro d₁ u₁
      refine LinearMap.congr_fun
        (linearMap_ext_tprod
          (F := eulerLinearMap k L ∘ₗ LinearMap.mulLeft k (TensorAlgebra.tprod k L d₁ u₁))
          (G := LinearMap.mulLeft k (eulerLinearMap k L (TensorAlgebra.tprod k L d₁ u₁)) +
            LinearMap.mulLeft k (TensorAlgebra.tprod k L d₁ u₁) ∘ₗ eulerLinearMap k L)
          fun d₂ u₂ ↦ ?_) y
      have hx₁ := tprod_mem_pow_range_ι (k := k) d₁ u₁
      have hx₂ := tprod_mem_pow_range_ι (k := k) d₂ u₂
      have hxy : TensorAlgebra.tprod k L d₁ u₁ * TensorAlgebra.tprod k L d₂ u₂ ∈
          LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ (d₁ + d₂) := by
        rw [pow_add]; exact Submodule.mul_mem_mul hx₁ hx₂
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
        eulerLinearMap_of_mem_pow_range_ι hxy, eulerLinearMap_of_mem_pow_range_ι hx₁,
        eulerLinearMap_of_mem_pow_range_ι hx₂, add_smul, smul_mul_assoc, mul_smul_comm]
    exact LinearMap.congr_fun
      (linearMap_ext_tprod (F := eulerLinearMap k L ∘ₗ LinearMap.mulRight k y)
        (G := LinearMap.mulRight k y ∘ₗ eulerLinearMap k L +
          LinearMap.mulRight k (eulerLinearMap k L y)) htprod) x⟩

@[simp]
theorem coe_eulerDerivation :
    (eulerDerivation k L : Module.End k (TensorAlgebra k L)) = eulerLinearMap k L := rfl

/-- `eulerDerivation k L` scales every homogeneous element of degree `m` by `m`. -/
theorem eulerDerivation_eq_nsmul_of_mem_pow_range_ι {m : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    (eulerDerivation k L : Module.End k (TensorAlgebra k L)) x = m • x :=
  eulerLinearMap_of_mem_pow_range_ι hx

/-- `eulerLinearMap k L` fixes every degree-`1` generator `TensorAlgebra.ι k v`. -/
@[simp, grind =]
theorem eulerLinearMap_ι (v : L) :
    eulerLinearMap k L (TensorAlgebra.ι k v) = TensorAlgebra.ι k v := by
  have hv : TensorAlgebra.ι k v ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 1 := by
    rw [pow_one]; exact LinearMap.mem_range_self _ v
  rw [eulerLinearMap_of_mem_pow_range_ι hv, one_smul]

/-- `eulerDerivation k L` fixes every degree-`1` generator `TensorAlgebra.ι k v`. -/
@[grind =]
theorem eulerDerivation_ι (v : L) :
    (eulerDerivation k L : Module.End k (TensorAlgebra k L)) (TensorAlgebra.ι k v) =
      TensorAlgebra.ι k v :=
  eulerLinearMap_ι v

private theorem counit_list_prod_map_ι_of_ne_nil :
    ∀ {l : List L}, l ≠ [] → Coalgebra.counit (R := k) (l.map (TensorAlgebra.ι k)).prod = 0
  | [], h => (h rfl).elim
  | v :: vs, _ => by
    rw [List.map_cons, List.prod_cons, TensorAlgebra.counit_eq_algebraMapInv, map_mul,
      TensorAlgebra.algebraMapInv_ι, zero_mul]

private theorem dynkinOperator_eulerDerivation_list_prod :
    ∀ l : List L,
      TauCeti.HopfAlgebra.dynkinOperator (eulerDerivation k L)
          (l.map (TensorAlgebra.ι k)).prod ∈
        unsignedLieComponent k L l.length := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil, TauCeti.HopfAlgebra.dynkinOperator_one,
      unsignedLieComponent_zero]
    exact Submodule.zero_mem ⊥
  | append_singleton xs v ih =>
    by_cases hxs : xs = []
    · subst hxs
      rw [List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.length_singleton,
        TauCeti.HopfAlgebra.dynkinOperator_of_isPrimitiveElem _ (TensorAlgebra.isPrimitiveElem_ι v),
        eulerDerivation_ι, unsignedLieComponent_one]
      exact LinearMap.mem_range_self _ v
    · have hlen : 1 ≤ xs.length := List.length_pos_iff.mpr hxs
      let p := (xs.map (TensorAlgebra.ι k)).prod
      let d := TauCeti.HopfAlgebra.dynkinOperator (eulerDerivation k L) p
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        List.length_append, List.length_singleton,
        TauCeti.HopfAlgebra.dynkinOperator_mul_primitive _ p (TensorAlgebra.isPrimitiveElem_ι v),
        counit_list_prod_map_ι_of_ne_nil hxs, zero_smul, add_zero,
        unsignedLieComponent_succ_of_pos hlen]
      have hcomm : d * TensorAlgebra.ι k v - TensorAlgebra.ι k v * d =
          -⁅TensorAlgebra.ι k v, d⁆ := by simp [Ring.lie_def]
      rw [hcomm]
      exact neg_mem (mem_submoduleComm_of_mem (LinearMap.mem_range_self _ v) ih)

/-- The Dynkin operator associated to `eulerDerivation k L` maps every homogeneous component
`LinearMap.range (TensorAlgebra.ι k) ^ m` into `unsignedLieComponent k L m` ($L'_m$). -/
theorem dynkinOperator_eulerDerivation_mem_unsignedLieComponent {m : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    TauCeti.HopfAlgebra.dynkinOperator (eulerDerivation k L) x ∈
      unsignedLieComponent k L m := by
  refine pow_range_ι_induction_tprod
    (fun y ↦ TauCeti.HopfAlgebra.dynkinOperator (eulerDerivation k L) y ∈
      unsignedLieComponent k L m)
    (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb) (fun r u ↦ ?_) hx
  rw [map_smul, TensorAlgebra.tprod_apply, List.ofFn_comp' u (TensorAlgebra.ι k)]
  have hmem := dynkinOperator_eulerDerivation_list_prod (k := k) (List.ofFn u)
  rw [List.length_ofFn] at hmem; exact Submodule.smul_mem _ r hmem

/-- Dynkin–Specht–Wever characterization on `TensorAlgebra k L`: if `(m : k)` is a unit in `k`,
every primitive element `x ∈ LinearMap.range (TensorAlgebra.ι k) ^ m` belongs to
`unsignedLieComponent k L m` ($L'_m$). -/
theorem mem_unsignedLieComponent_of_isPrimitiveElem {m : ℕ} (hm : IsUnit (m : k))
    {x : TensorAlgebra k L}
    (hx_deg : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m)
    (hx_prim : Bialgebra.IsPrimitiveElem k x) :
    x ∈ unsignedLieComponent k L m := by
  apply (Submodule.smul_mem_iff_of_isUnit _ hm).mp
  rw [Nat.cast_smul_eq_nsmul, ← eulerDerivation_eq_nsmul_of_mem_pow_range_ι hx_deg,
    ← TauCeti.HopfAlgebra.dynkinOperator_of_isPrimitiveElem _ hx_prim]
  exact dynkinOperator_eulerDerivation_mem_unsignedLieComponent hx_deg

private noncomputable abbrev adjoinLieGt (N : ℕ) : Subalgebra k (TensorAlgebra k L) :=
  Algebra.adjoin k
    ((⨆ u > N, unsignedLieComponent k L u : Submodule k (TensorAlgebra k L)) :
      Set (TensorAlgebra k L))

private theorem mem_iSup_unsignedLieComponent_gt {N u : ℕ} (hu : N < u) {x : TensorAlgebra k L}
    (hx : x ∈ unsignedLieComponent k L u) :
    x ∈ (⨆ v > N, unsignedLieComponent k L v : Submodule k (TensorAlgebra k L)) :=
  (le_iSup₂_of_le (f := fun v (_ : v > N) ↦ unsignedLieComponent k L v) u hu le_rfl) hx

private theorem antipode_mem_adjoinLieGt (N : ℕ) {x : TensorAlgebra k L}
    (hx : x ∈ adjoinLieGt (k := k) (L := L) N) :
    HopfAlgebra.antipode k x ∈ adjoinLieGt (k := k) (L := L) N := by
  let A_N := adjoinLieGt (k := k) (L := L) N
  let P : Subalgebra k (TensorAlgebra k L) :=
    { carrier := {y | HopfAlgebra.antipode k y ∈ A_N}
      mul_mem' {a b} ha hb := by
        change HopfAlgebra.antipode k (a * b) ∈ A_N
        rw [TensorAlgebra.hopfAlgebraAntipode_eq, TensorAlgebra.antipode_mul]; exact mul_mem hb ha
      one_mem' := by
        change HopfAlgebra.antipode k 1 ∈ A_N; rw [HopfAlgebra.antipode_one]; exact one_mem A_N
      add_mem' {a b} ha hb := by
        change HopfAlgebra.antipode k (a + b) ∈ A_N; rw [map_add]; exact add_mem ha hb
      zero_mem' := by change HopfAlgebra.antipode k 0 ∈ A_N; rw [map_zero]; exact zero_mem A_N
      algebraMap_mem' r := by
        change HopfAlgebra.antipode k (algebraMap k (TensorAlgebra k L) r) ∈ A_N
        rw [TensorAlgebra.hopfAlgebraAntipode_eq, TensorAlgebra.antipode_algebraMap]
        exact Subalgebra.algebraMap_mem A_N r }
  have hle : A_N ≤ P := by
    rw [Algebra.adjoin_le_iff]; intro y hy
    have hprim : Bialgebra.IsPrimitiveElem k y :=
      (iSup₂_le fun u _ ↦ unsignedLieComponent_le_skewPrimitive (k := k) (L := L) u) hy
    change HopfAlgebra.antipode k y ∈ A_N
    rw [hprim.antipode_eq_neg]; exact neg_mem (Algebra.subset_adjoin hy)
  exact hle hx

private theorem eulerDerivation_mem_adjoinLieGt (N : ℕ) {x : TensorAlgebra k L}
    (hx : x ∈ adjoinLieGt (k := k) (L := L) N) :
    (eulerDerivation k L : Module.End k (TensorAlgebra k L)) x ∈
      adjoinLieGt (k := k) (L := L) N := by
  let G : ℕ → Submodule k (TensorAlgebra k L) := fun u ↦
    if N < u then unsignedLieComponent k L u else ⊥
  have hG : (⨆ u > N, unsignedLieComponent k L u) = ⨆ u, G u := by
    refine le_antisymm (iSup₂_le fun u hu ↦ le_iSup_of_le u (by simp [G, hu])) (iSup_le fun u ↦ ?_)
    dsimp only [G]; split_ifs with hu
    · exact le_iSup₂_of_le u hu le_rfl
    · exact bot_le
  let A_N := adjoinLieGt (k := k) (L := L) N
  let Q : Subalgebra k (TensorAlgebra k L) :=
    { carrier := {y | y ∈ A_N ∧ (eulerDerivation k L : Module.End k _) y ∈ A_N}
      mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
        rw [TauCeti.derivationLieAlgebra.leibniz]
        exact add_mem (mul_mem ha.2 hb.1) (mul_mem ha.1 hb.2)⟩
      one_mem' := ⟨one_mem A_N, by
        rw [TauCeti.derivationLieAlgebra.apply_one_eq_zero]; exact zero_mem A_N⟩
      add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem A_N, by rw [map_zero]; exact zero_mem A_N⟩
      algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem A_N r, by
        rw [TauCeti.derivationLieAlgebra.map_algebraMap]; exact zero_mem A_N⟩ }
  have hle : A_N ≤ Q := by
    rw [Algebra.adjoin_le_iff]; intro y hy
    refine ⟨Algebra.subset_adjoin hy, ?_⟩
    refine Submodule.iSup_induction G
      (motive := fun y ↦ (eulerDerivation k L : Module.End k _) y ∈ A_N) (hG ▸ hy)
      (fun u y hyu ↦ ?_) (by rw [map_zero]; exact zero_mem A_N)
      (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    dsimp only [G] at hyu; split_ifs at hyu with hu
    · rw [eulerDerivation_eq_nsmul_of_mem_pow_range_ι (unsignedLieComponent_le_pow_range_ι u hyu)]
      exact Algebra.subset_adjoin (mem_iSup_unsignedLieComponent_gt hu (nsmul_mem hyu u))
    · rw [(Submodule.mem_bot (R := k)).mp hyu, map_zero]; exact zero_mem A_N
  exact (hle hx).2

end GeneralCommRing

section OverField

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L]

/-- Over a field `k`, `higherJointKernelSubalgebra k L N` is a subbialgebra of
`TensorAlgebra k L`. -/
theorem isSubbialgebra_higherJointKernelSubalgebra (N : ℕ) :
    (higherJointKernelSubalgebra k L N).IsSubbialgebra := by
  rw [Subalgebra.isSubbialgebra_iff]; intro x hx
  change Coalgebra.comul (R := k) x ∈
    LinearMap.range
      (TensorProduct.mapIncl (higherJointKernelSubmodule k L N)
        (higherJointKernelSubmodule k L N))
  rw [Submodule.mem_range_mapIncl_iff_forall_dual]
  refine ⟨fun f ↦ tensorComponent_comul_mem_higherJointKernelSubmodule hx f, fun g ↦ ?_⟩
  rw [Coalgebra.comm_comul]; exact tensorComponent_comul_mem_higherJointKernelSubmodule hx g

/-- Over a field `k`, `higherJointKernelSubalgebra k L N` is a Hopf subalgebra of
`TensorAlgebra k L`. -/
theorem isHopfSubalgebra_higherJointKernelSubalgebra (N : ℕ) :
    (higherJointKernelSubalgebra k L N).IsHopfSubalgebra where
  comul_mem := (Subalgebra.isSubbialgebra_iff _).mp (isSubbialgebra_higherJointKernelSubalgebra N)
  antipode_mem _ hx := antipode_mem_higherJointKernelSubmodule hx

variable (k L) in
/-- Bundled `TauCeti.Subbialgebra` structure on the joint kernel $K_N$ over a field `k`. -/
noncomputable def higherJointKernelSubbialgebra (N : ℕ) :
    TauCeti.Subbialgebra k (TensorAlgebra k L) where
  toSubalgebra := higherJointKernelSubalgebra k L N
  isSubbialgebra' := isSubbialgebra_higherJointKernelSubalgebra N

@[simp]
theorem higherJointKernelSubbialgebra_toSubalgebra (N : ℕ) :
    (higherJointKernelSubbialgebra k L N).toSubalgebra = higherJointKernelSubalgebra k L N :=
  rfl

/-- Over a field `k`, `higherJointKernelSubbialgebra k L N` is a Hopf subbialgebra of
`TensorAlgebra k L`. -/
theorem isHopfSubbialgebra_higherJointKernelSubbialgebra (N : ℕ) :
    (higherJointKernelSubbialgebra k L N).IsHopfSubbialgebra :=
  (TauCeti.Subbialgebra.isHopfSubbialgebra_iff_isHopfSubalgebra _).mpr
    (isHopfSubalgebra_higherJointKernelSubalgebra N)

end OverField

section CharZeroField

variable {k L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]

private theorem mem_adjoin_of_mem_higherJointKernel_and_pow_range_ι (N : ℕ) :
    ∀ (m : ℕ) {x : TensorAlgebra k L},
      x ∈ higherJointKernelSubmodule k L N →
      x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m →
      x ∈ adjoinLieGt (k := k) (L := L) N := by
  let A_N := adjoinLieGt (k := k) (L := L) N
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hxK hx_deg
    rcases eq_zero_or_pos m with rfl | hm_pos
    · rw [pow_zero, Submodule.one_eq_span] at hx_deg
      refine Submodule.span_induction (fun y hy ↦ ?_) (zero_mem A_N)
        (fun _ _ _ _ ha hb ↦ add_mem ha hb)
        (fun r _ _ ha ↦ A_N.toSubmodule.smul_mem r ha) hx_deg
      rcases Set.mem_singleton_iff.mp hy with rfl; exact one_mem A_N
    · by_cases hmN : m ≤ N
      · have h0 := (mem_higherJointKernelSubmodule_iff_comul.mp hxK) m hm_pos hmN
        rw [rTensor_gradeProj_comul_self hx_deg] at h0
        have hx0 := congrArg (LinearMap.tensorComponent (Coalgebra.counit (R := k))) h0
        simp only [LinearMap.tensorComponent_tmul, Bialgebra.counit_one, one_smul,
          map_zero] at hx0
        rw [hx0]; exact zero_mem A_N
      · have hNm : N < m := Nat.lt_of_not_ge hmN
        let K := (higherJointKernelSubalgebra k L N).toSubmodule
        obtain ⟨w, hw⟩ := (Subalgebra.isSubbialgebra_iff _).mp
          (isSubbialgebra_higherJointKernelSubalgebra N) hxK
        change TensorProduct.map K.subtype K.subtype w = Coalgebra.comul (R := k) x at hw
        let dynkinTerm : TensorAlgebra k L ⊗[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
          LinearMap.mul' k (TensorAlgebra k L) ∘ₗ
            TensorProduct.map (HopfAlgebra.antipode k)
              (eulerDerivation k L : Module.End k (TensorAlgebra k L))
        have hdecomp : Coalgebra.comul (R := k) x =
            1 ⊗ₜ[k] x + x ⊗ₜ[k] 1 +
              ∑ p ∈ Finset.Ioo 0 m,
                TensorProduct.map (gradeProj k L p) (gradeProj k L (m - p))
                  (Coalgebra.comul (R := k) x) := by
          have hsum := comul_eq_sum_gradeProj_of_mem_pow_range_ι hx_deg
          have hrange : Finset.range (m + 1) = insert 0 (insert m (Finset.Ioo 0 m)) := by
            ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
          rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)] at hsum
          conv_lhs => rw [hsum]
          rw [rTensor_gradeProj_comul_zero, rTensor_gradeProj_comul_self hx_deg, add_assoc]
          congr 2
          exact Finset.sum_congr rfl fun p _ ↦
            rTensor_gradeProj_comul_eq_map_of_mem_pow_range_ι p hx_deg
        have hmid_mem : ∑ p ∈ Finset.Ioo 0 m,
            dynkinTerm (TensorProduct.map (gradeProj k L p) (gradeProj k L (m - p))
              (Coalgebra.comul (R := k) x)) ∈ A_N := by
          refine sum_mem fun p hp ↦ ?_
          have hpm : p < m := (Finset.mem_Ioo.mp hp).2
          have hsub_lt : m - p < m := by have hp0 := (Finset.mem_Ioo.mp hp).1; omega
          rw [← hw, TensorProduct.map_map]; clear hw
          have hleft : ∀ u : K, (gradeProj k L p ∘ₗ K.subtype) u ∈ A_N := fun u ↦
            ih p hpm (gradeProj_mem_of_isHomogeneous
              (isHomogeneous_higherJointKernelSubmodule N) p u.2) (gradeProj_mem_pow_range_ι p u.1)
          have hright : ∀ v : K, (gradeProj k L (m - p) ∘ₗ K.subtype) v ∈ A_N := fun v ↦
            ih (m - p) hsub_lt (gradeProj_mem_of_isHomogeneous
              (isHomogeneous_higherJointKernelSubmodule N) (m - p) v.2)
              (gradeProj_mem_pow_range_ι (m - p) v.1)
          induction w using TensorProduct.inductionOn with
          | tmul u v =>
            simp only [dynkinTerm, LinearMap.comp_apply, TensorProduct.map_tmul,
              LinearMap.mul'_apply]
            exact mul_mem (antipode_mem_adjoinLieGt N (hleft u))
              (eulerDerivation_mem_adjoinLieGt N (hright v))
          | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add]; exact add_mem hw₁ hw₂
        have hdynkin_eq : TauCeti.HopfAlgebra.dynkinOperator (eulerDerivation k L) x =
            m • x + ∑ p ∈ Finset.Ioo 0 m,
              dynkinTerm (TensorProduct.map (gradeProj k L p) (gradeProj k L (m - p))
                (Coalgebra.comul (R := k) x)) := by
          rw [TauCeti.HopfAlgebra.dynkinOperator_apply]
          change dynkinTerm (Coalgebra.comul (R := k) x) = _
          conv_lhs => rw [hdecomp]
          rw [map_add, map_add, map_sum]
          have ht1 : dynkinTerm (1 ⊗ₜ[k] x) = m • x := by
            simp [dynkinTerm, eulerLinearMap_of_mem_pow_range_ι hx_deg]
          have ht2 : dynkinTerm (x ⊗ₜ[k] 1) = 0 := by
            have h1_zero : eulerLinearMap k L 1 = 0 :=
              TauCeti.derivationLieAlgebra.apply_one_eq_zero (eulerDerivation k L)
            simp [dynkinTerm, h1_zero]
          rw [ht1, ht2, add_zero]
        have hdynkin_mem : TauCeti.HopfAlgebra.dynkinOperator (eulerDerivation k L) x ∈ A_N :=
          Algebra.subset_adjoin <| mem_iSup_unsignedLieComponent_gt hNm
            (dynkinOperator_eulerDerivation_mem_unsignedLieComponent hx_deg)
        have hmx_mem : (m : k) • x ∈ A_N := by
          rw [Nat.cast_smul_eq_nsmul]
          have hsub := sub_mem hdynkin_mem hmid_mem
          rwa [hdynkin_eq, add_sub_cancel_right] at hsub
        have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (Submodule.smul_mem_iff_of_isUnit A_N.toSubmodule (Ne.isUnit hm_ne)).mp hmx_mem

/-- Over a field `k` of characteristic `0`, the joint kernel subalgebra
`higherJointKernelSubalgebra k L N` ($K_N = \bigcap_{p = 1}^N \mathrm{Ker}(\mathbf{t}'_p)$) equals
the `k`-subalgebra of `TensorAlgebra k L` generated by $\sum_{u > N} L'_u$. -/
theorem higherJointKernelSubalgebra_eq_adjoin_unsignedLieComponent_gt (N : ℕ) :
    higherJointKernelSubalgebra k L N =
      Algebra.adjoin k
        ((⨆ u > N, unsignedLieComponent k L u : Submodule k (TensorAlgebra k L)) :
          Set (TensorAlgebra k L)) := by
  refine le_antisymm (fun x hx ↦ ?_) (adjoin_iSup_unsignedLieComponent_gt_le_higherJointKernel N)
  obtain ⟨s, hsx⟩ := exists_finset_sum_gradeProj x
  rw [← hsx]
  exact sum_mem fun m _ ↦ mem_adjoin_of_mem_higherJointKernel_and_pow_range_ι N m
    (gradeProj_mem_of_isHomogeneous (isHomogeneous_higherJointKernelSubmodule N) m hx)
    (gradeProj_mem_pow_range_ι m x)

/-- Submodule-level formulation of `higherJointKernelSubalgebra_eq_adjoin_unsignedLieComponent_gt`
over a field `k` of characteristic `0`. -/
theorem higherJointKernelSubmodule_eq_adjoin_toSubmodule (N : ℕ) :
    higherJointKernelSubmodule k L N =
      (Algebra.adjoin k
        ((⨆ u > N, unsignedLieComponent k L u : Submodule k (TensorAlgebra k L)) :
          Set (TensorAlgebra k L))).toSubmodule :=
  congrArg Subalgebra.toSubmodule (higherJointKernelSubalgebra_eq_adjoin_unsignedLieComponent_gt N)

/-- Concrete non-vacuity witness on `k = ℚ` and `L = Fin 2 → ℚ`: the iterated degree-`3`
commutator `⁅ι e₀, ⁅ι e₀, ι e₁⁆⁆` is nonzero and belongs to both
`higherJointKernelSubmodule ℚ (Fin 2 → ℚ) 1` and `higherJointKernelSubmodule ℚ (Fin 2 → ℚ) 2`. -/
theorem exists_mem_higherJointKernelSubmodule_rat :
    let e₀ : Fin 2 → ℚ := Pi.single 0 1
    let e₁ : Fin 2 → ℚ := Pi.single 1 1
    let w : TensorAlgebra ℚ (Fin 2 → ℚ) :=
      ⁅TensorAlgebra.ι ℚ e₀, ⁅TensorAlgebra.ι ℚ e₀, TensorAlgebra.ι ℚ e₁⁆⁆
    w ∈ higherJointKernelSubmodule ℚ (Fin 2 → ℚ) 1 ∧
      w ∈ higherJointKernelSubmodule ℚ (Fin 2 → ℚ) 2 ∧
      w ≠ 0 := by
  dsimp only
  let e₀ : Fin 2 → ℚ := Pi.single 0 1
  let e₁ : Fin 2 → ℚ := Pi.single 1 1
  have hw2 : ⁅TensorAlgebra.ι ℚ e₀, TensorAlgebra.ι ℚ e₁⁆ ∈
      unsignedLieComponent ℚ (Fin 2 → ℚ) 2 :=
    mem_submoduleComm_of_mem (LinearMap.mem_range_self _ e₀) (LinearMap.mem_range_self _ e₁)
  have hw3 : ⁅TensorAlgebra.ι ℚ e₀, ⁅TensorAlgebra.ι ℚ e₀, TensorAlgebra.ι ℚ e₁⁆⁆ ∈
      unsignedLieComponent ℚ (Fin 2 → ℚ) 3 := by
    rw [unsignedLieComponent_succ_of_pos (by omega : 1 ≤ 2)]
    exact mem_submoduleComm_of_mem (LinearMap.mem_range_self _ e₀) hw2
  refine ⟨unsignedLieComponent_le_higherJointKernelSubmodule (by omega) hw3,
    unsignedLieComponent_le_higherJointKernelSubmodule (by omega) hw3, ?_⟩
  let φ : TensorAlgebra ℚ (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
    TensorAlgebra.algebraMapInv.toLinearMap ∘ₗ
      firstFactorContract (LinearMap.proj (1 : Fin 2)) ∘ₗ
      firstFactorContract (LinearMap.proj (0 : Fin 2)) ∘ₗ
      firstFactorContract (LinearMap.proj (0 : Fin 2))
  intro h0
  have heval := congrArg φ h0
  simp [φ, Ring.lie_def, mul_sub, sub_mul, mul_assoc] at heval

end CharZeroField

end HopfAndCharZero

end Papers.arxiv_1505_01201
