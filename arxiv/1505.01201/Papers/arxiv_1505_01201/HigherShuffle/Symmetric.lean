module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorCoalgebra.PrimitiveHopf.Bialgebra
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Papers.arxiv_1505_01201.UnsignedLie
public import TauCeti.LinearAlgebra.TensorPower.Basic
public import TauCeti.LinearAlgebra.TensorPower.Symmetric

/-!
# Symmetric-Tensor Eigenvalues, Integer Counterexample, and Graded Comultiplication

Given a commutative ring `k` and a `k`-module `L`, this module formalizes Question 9.2 and the
homogeneous projection and graded-comultiplication foundations for Question 9.3 of Darij Grinberg,
*The signed random-to-top operator on tensor space* (`arXiv:1505.01201v2`), under standard Lean
axioms:

1. **Homogeneous degree projections**: `gradeProj k L n` onto `LinearMap.range (TensorAlgebra.ι k)
   ^ n`, Cauchy convolution `gradeProj_mul`, antipode equivariance `gradeProj_comp_antipode`, and
   pure-word induction/extensionality on homogeneous components.
2. **Symmetric tensors, eigenvalue action of $\mathbf{t}'$, and failure over $\mathbb{Z}$**:
   `symmetricTensorComponent k L n` ($(L^{\otimes n})^{\mathrm{sym}}$), `symmetricTensorSubmodule
   k L` ($\mathrm{T}(L)^{\mathrm{sym}}$), eigenvalue action `unsignedRandomToTop k L x = n • x` on
   $(L^{\otimes n})^{\mathrm{sym}}$ and $(L^{\otimes n})^{\mathrm{sym}} \cdot \mathrm{Ker}(
   \mathbf{t}')$, and failure of $\mathrm{T}(L) = \mathrm{T}(L)^{\mathrm{sym}} \cdot
   \mathrm{Ker}(\mathbf{t}')$ over `k = ℤ`.
3. **Subword unshuffle comultiplication and graded splitting**: `subwordProd k L u s`,
   `comul_tprod`, graded projections of `Coalgebra.comul`, and left-inverse splitting of
   multiplication on `(LinearMap.range (TensorAlgebra.ι k) ^ N) ⊗[k] TensorAlgebra k L`.

## Main declarations

- `Papers.arxiv_1505_01201.gradeProj`, `Papers.arxiv_1505_01201.symmetricTensorComponent`,
  `Papers.arxiv_1505_01201.symmetricTensorSubmodule`,
  `Papers.arxiv_1505_01201.unsignedRandomToTop_eq_nsmul_of_mem_symmetricTensorComponent`,
  `Papers.arxiv_1505_01201.unsignedRandomToTop_eq_nsmul_of_mem_symmetric_mul_ker`,
  `Papers.arxiv_1505_01201.not_mem_symmetricTensorSubmodule_mul_ker_int`,
  `Papers.arxiv_1505_01201.symmetricTensorSubmodule_mul_ker_ne_top_int`.
- `Papers.arxiv_1505_01201.subwordProd`, `Papers.arxiv_1505_01201.comul_tprod`.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`), TODO 9.2 (lines 2959–2986) and TODO 9.3
  comultiplication setup (lines 2988–3042).
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_1505_01201

/-! ### 1. Homogeneous projections, symmetric tensors, and failure over `ℤ` -/

section SymmetricTensors

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

variable (k L) in
/-- The `k`-linear projection $\pi_n : \mathrm{T}(L) \to \mathrm{T}(L)$ onto the degree-`n`
homogeneous component `LinearMap.range (TensorAlgebra.ι k) ^ n`. -/
noncomputable def gradeProj (n : ℕ) : TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  ((LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n).subtype).comp
    ((DFinsupp.lapply n).comp
      (DirectSum.decomposeLinearEquiv
        (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·)).toLinearMap)

/-- Every value `gradeProj k L n x` lies in `LinearMap.range (TensorAlgebra.ι k) ^ n`. -/
theorem gradeProj_mem_pow_range_ι (n : ℕ) (x : TensorAlgebra k L) :
    gradeProj k L n x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n :=
  (DirectSum.decomposeLinearEquiv
    (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) x n).2

/-- `gradeProj k L n` acts as the identity on `LinearMap.range (TensorAlgebra.ι k) ^ n`. -/
theorem gradeProj_of_mem_same {n : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n) :
    gradeProj k L n x = x :=
  DirectSum.decompose_of_mem_same
    (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) hx

/-- `gradeProj k L n` vanishes on `LinearMap.range (TensorAlgebra.ι k) ^ m` whenever `m ≠ n`. -/
theorem gradeProj_of_mem_ne {m n : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) (hmn : m ≠ n) :
    gradeProj k L n x = 0 :=
  DirectSum.decompose_of_mem_ne
    (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) hx hmn

/-- `gradeProj k L n` preserves every `ℕ`-homogeneous `k`-submodule of `TensorAlgebra k L`. -/
theorem gradeProj_mem_of_isHomogeneous {S : Submodule k (TensorAlgebra k L)}
    (hS : S.IsHomogeneous (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·))
    (n : ℕ) {x : TensorAlgebra k L} (hx : x ∈ S) :
    gradeProj k L n x ∈ S :=
  hS n hx

/-- Every tensor `x : TensorAlgebra k L` is a finite sum of its homogeneous projections. -/
theorem exists_finset_sum_gradeProj (x : TensorAlgebra k L) :
    ∃ s : Finset ℕ, ∑ n ∈ s, gradeProj k L n x = x := by
  classical
  let 𝒜 : ℕ → Submodule k (TensorAlgebra k L) :=
    (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·)
  exact ⟨(DirectSum.decompose 𝒜 x).support, DirectSum.sum_support_decompose 𝒜 x⟩

/-- `gradeProj k L n` factors as `TensorPower.toTensorAlgebra` after
`TensorAlgebra.tensorPowerProjection n`. -/
theorem gradeProj_eq_toTensorAlgebra_comp_tensorPowerProjection (n : ℕ) :
    gradeProj k L n =
      TensorPower.toTensorAlgebra ∘ₗ TensorAlgebra.tensorPowerProjection (R := k) (M := L) n := by
  refine linearMap_ext_tprod fun d u ↦ ?_
  rw [LinearMap.comp_apply, TensorAlgebra.tensorPowerProjection_tprod]
  by_cases hdn : d = n
  · subst hdn
    rw [gradeProj_of_mem_same (tprod_mem_pow_range_ι d u), dite_eq_left rfl,
      TensorPower.cast_refl, LinearEquiv.refl_apply, TensorPower.toTensorAlgebra_tprod]
  · rw [gradeProj_of_mem_ne (tprod_mem_pow_range_ι d u) hdn, dite_eq_right hdn, map_zero]

/-- Induction principle on `LinearMap.range (TensorAlgebra.ι k) ^ d` via pure tensor words. -/
theorem pow_range_ι_induction_tprod {d : ℕ} (motive : TensorAlgebra k L → Prop)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hsmul : ∀ (r : k) (u : Fin d → L), motive (r • TensorAlgebra.tprod k L d u))
    {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ d) :
    motive x := by
  rw [← gradeProj_of_mem_same hx, gradeProj_eq_toTensorAlgebra_comp_tensorPowerProjection,
    LinearMap.comp_apply]
  induction TensorAlgebra.tensorPowerProjection (R := k) (M := L) d x using
      PiTensorProduct.induction_on with
  | smul_tprod r u => rw [map_smul, TensorPower.toTensorAlgebra_tprod]; exact hsmul r u
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

/-- Two `k`-linear maps agree on `LinearMap.range (TensorAlgebra.ι k) ^ d` when they agree on pure
tensor words of length `d`. -/
theorem linearMap_eq_on_pow_range_ι {E : Type*} [AddCommGroup E] [Module k E]
    (F G : TensorAlgebra k L →ₗ[k] E) {d : ℕ}
    (h : ∀ u : Fin d → L, F (TensorAlgebra.tprod k L d u) = G (TensorAlgebra.tprod k L d u))
    {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ d) :
    F x = G x :=
  pow_range_ι_induction_tprod (fun y ↦ F y = G y)
    (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun r u ↦ by rw [map_smul, map_smul, h u]) hx

/-- Cauchy convolution formula for `gradeProj k L p` on a product `a₁ * a₂` in
`TensorAlgebra k L`. -/
theorem gradeProj_mul (p : ℕ) (a₁ a₂ : TensorAlgebra k L) :
    gradeProj k L p (a₁ * a₂) =
      ∑ i ∈ Finset.range (p + 1), gradeProj k L i a₁ * gradeProj k L (p - i) a₂ := by
  have htprod : ∀ (d₁ : ℕ) (u₁ : Fin d₁ → L),
      gradeProj k L p (TensorAlgebra.tprod k L d₁ u₁ * a₂) =
        ∑ i ∈ Finset.range (p + 1),
          gradeProj k L i (TensorAlgebra.tprod k L d₁ u₁) * gradeProj k L (p - i) a₂ := by
    intro d₁ u₁
    let x₁ := TensorAlgebra.tprod k L d₁ u₁
    have h := LinearMap.congr_fun
      (linearMap_ext_tprod (F := gradeProj k L p ∘ₗ LinearMap.mulLeft k x₁)
        (G := ∑ i ∈ Finset.range (p + 1),
          LinearMap.mulLeft k (gradeProj k L i x₁) ∘ₗ gradeProj k L (p - i))
        fun d₂ u₂ ↦ ?_) a₂
    · simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.mulLeft_apply] using h
    · let x₂ := TensorAlgebra.tprod k L d₂ u₂
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.mulLeft_apply]
      have hx₁ := tprod_mem_pow_range_ι (k := k) d₁ u₁
      have hx₂ := tprod_mem_pow_range_ι (k := k) d₂ u₂
      have hprod : x₁ * x₂ ∈
          LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ (d₁ + d₂) := by
        rw [pow_add]; exact Submodule.mul_mem_mul hx₁ hx₂
      by_cases hsum : d₁ + d₂ = p
      · rw [gradeProj_of_mem_same (hsum ▸ hprod), Finset.sum_eq_single d₁]
        · have hsub : p - d₁ = d₂ := by omega
          rw [gradeProj_of_mem_same hx₁, hsub, gradeProj_of_mem_same hx₂]
        · intro i _ hi; rw [gradeProj_of_mem_ne hx₁ hi.symm, zero_mul]
        · intro hd₁; exact (hd₁ (Finset.mem_range.mpr (by omega))).elim
      · rw [gradeProj_of_mem_ne hprod hsum]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        by_cases hd₁i : d₁ = i
        · subst hd₁i
          have hle : d₁ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [gradeProj_of_mem_ne hx₂ (by omega), mul_zero]
        · rw [gradeProj_of_mem_ne hx₁ hd₁i, zero_mul]
  have h := LinearMap.congr_fun
    (linearMap_ext_tprod (F := gradeProj k L p ∘ₗ LinearMap.mulRight k a₂)
      (G := ∑ i ∈ Finset.range (p + 1),
        LinearMap.mulRight k (gradeProj k L (p - i) a₂) ∘ₗ gradeProj k L i)
      fun d₁ u₁ ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.mulRight_apply] using
          htprod d₁ u₁) a₁
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.mulRight_apply] using h

/-- `gradeProj k L p` commutes with `TensorAlgebra.antipode`. -/
theorem gradeProj_comp_antipode (p : ℕ) :
    gradeProj k L p ∘ₗ TensorAlgebra.antipode (R := k) (M := L) =
      TensorAlgebra.antipode ∘ₗ gradeProj k L p := by
  have hdeg : ∀ {d : ℕ} {x : TensorAlgebra k L},
      x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ d →
      TensorAlgebra.antipode x ∈
        LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ d := by
    intro d x hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [TensorAlgebra.antipode_algebraMap, pow_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩
    | add a b i _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mem_mul m hm i a _ ha =>
      rcases hm with ⟨v, rfl⟩
      rw [TensorAlgebra.antipode_mul, TensorAlgebra.antipode_ι, mul_neg, pow_succ]
      exact neg_mem (Submodule.mul_mem_mul ha (LinearMap.mem_range_self _ v))
  refine linearMap_ext_tprod fun d u ↦ ?_
  simp only [LinearMap.comp_apply]
  have hd := tprod_mem_pow_range_ι (k := k) d u
  by_cases hdp : d = p
  · subst hdp; rw [gradeProj_of_mem_same (hdeg hd), gradeProj_of_mem_same hd]
  · rw [gradeProj_of_mem_ne (hdeg hd) hdp, gradeProj_of_mem_ne hd hdp, map_zero]

private theorem equivDirectSum_symm_comp_lof (n : ℕ) :
    (TensorAlgebra.equivDirectSum (R := k) (M := L)).symm.toLinearMap ∘ₗ
      DirectSum.lof k ℕ (fun m ↦ ⨂[k]^m L) n = TensorPower.toTensorAlgebra := by
  ext u; simp [TensorAlgebra.equivDirectSum, DirectSum.lof_eq_of]

private theorem toTensorAlgebra_mem_pow_range_ι (n : ℕ) (t : ⨂[k]^n L) :
    TensorPower.toTensorAlgebra t ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    rw [map_smul, TensorPower.toTensorAlgebra_tprod]
    exact Submodule.smul_mem _ r (tprod_mem_pow_range_ι n u)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable (k L) in
/-- The `k`-submodule $(L^{\otimes n})^{\mathrm{sym}} \subseteq \mathrm{T}(L)$ of symmetric
homogeneous tensors of degree `n`. -/
noncomputable def symmetricTensorComponent (n : ℕ) : Submodule k (TensorAlgebra k L) :=
  (TensorPower.symmetricTensors k L n).map
    ((TensorAlgebra.equivDirectSum (R := k) (M := L)).symm.toLinearMap ∘ₗ
      DirectSum.lof k ℕ (fun m ↦ ⨂[k]^m L) n)

variable (k L) in
/-- The `k`-submodule $\mathrm{T}(L)^{\mathrm{sym}} = \bigoplus_{n \in \mathbb{N}}
(L^{\otimes n})^{\mathrm{sym}}$ of symmetric tensors inside `TensorAlgebra k L`. -/
noncomputable def symmetricTensorSubmodule : Submodule k (TensorAlgebra k L) :=
  ⨆ n : ℕ, symmetricTensorComponent k L n

/-- Membership in `symmetricTensorComponent k L n` via `TensorPower.toTensorAlgebra`. -/
theorem mem_symmetricTensorComponent_iff {n : ℕ} {U : TensorAlgebra k L} :
    U ∈ symmetricTensorComponent k L n ↔
      ∃ t ∈ TensorPower.symmetricTensors k L n, TensorPower.toTensorAlgebra t = U := by
  rw [symmetricTensorComponent, equivDirectSum_symm_comp_lof, Submodule.mem_map]

/-- Every symmetric-tensor component $(L^{\otimes n})^{\mathrm{sym}}$ is contained in
`LinearMap.range (TensorAlgebra.ι k) ^ n`. -/
theorem symmetricTensorComponent_le_pow_range_ι (n : ℕ) :
    symmetricTensorComponent k L n ≤
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n := by
  rintro _ ⟨t, -, rfl⟩
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply, equivDirectSum_symm_comp_lof]
  exact toTensorAlgebra_mem_pow_range_ι n t

private theorem unsignedRandomToTop_comp_toTensorAlgebra_succ (m : ℕ) :
    unsignedRandomToTop k L ∘ₗ (TensorPower.toTensorAlgebra : ⨂[k]^(m + 1) L →ₗ[k] _) =
      ∑ i : Fin (m + 1),
        TensorPower.toTensorAlgebra ∘ₗ
          (PiTensorProduct.reindex k (fun _ ↦ L) i.cycleRange).toLinearMap := by
  ext u
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearEquiv.coe_coe, TensorPower.toTensorAlgebra_tprod, unsignedRandomToTop_tprod_succ,
    PiTensorProduct.reindex_tprod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change TensorAlgebra.ι k (u i) * TensorAlgebra.tprod k L m (i.removeNth u) =
    TensorAlgebra.tprod k L (m + 1) (u ∘ i.cycleRange.symm)
  rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm u i, tprod_succ_eq_ι_mul,
    Fin.cons_zero, Fin.tail_cons]

/-- `unsignedRandomToTop k L` acts on `symmetricTensorComponent k L n` as multiplication by `n`. -/
theorem unsignedRandomToTop_eq_nsmul_of_mem_symmetricTensorComponent {n : ℕ}
    {U : TensorAlgebra k L} (hU : U ∈ symmetricTensorComponent k L n) :
    unsignedRandomToTop k L U = n • U := by
  obtain ⟨t, ht, rfl⟩ := mem_symmetricTensorComponent_iff.mp hU
  cases n with
  | zero =>
    rw [zero_smul]
    exact LinearMap.mem_ker.mp
      (pow_zero_range_ι_le_ker_unsignedRandomToTop (toTensorAlgebra_mem_pow_range_ι 0 t))
  | succ m =>
    have hact := LinearMap.congr_fun
      (unsignedRandomToTop_comp_toTensorAlgebra_succ (k := k) (L := L) m) t
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_coe] at hact
    have hfix : ∀ i : Fin (m + 1),
        TensorPower.toTensorAlgebra (PiTensorProduct.reindex k (fun _ ↦ L) i.cycleRange t) =
          TensorPower.toTensorAlgebra t := fun i ↦
      congrArg TensorPower.toTensorAlgebra (TensorPower.mem_symmetricTensors.mp ht i.cycleRange)
    rw [hact]; simp [hfix]

/-- `unsignedRandomToTop k L` acts on
`symmetricTensorComponent k L n * LinearMap.ker (unsignedRandomToTop k L)` as multiplication by
`n`. -/
theorem unsignedRandomToTop_eq_nsmul_of_mem_symmetric_mul_ker {n : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ symmetricTensorComponent k L n * LinearMap.ker (unsignedRandomToTop k L)) :
    unsignedRandomToTop k L x = n • x := by
  let E : Submodule k (TensorAlgebra k L) :=
    LinearMap.ker (unsignedRandomToTop k L - n • LinearMap.id)
  suffices hle : symmetricTensorComponent k L n * LinearMap.ker (unsignedRandomToTop k L) ≤ E by
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hx))
  rw [Submodule.mul_le]
  intro u hu v hv
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    unsignedRandomToTop_mul, unsignedRandomToTop_eq_nsmul_of_mem_symmetricTensorComponent hu,
    LinearMap.mem_ker.mp hv, map_zero, add_zero, smul_mul_assoc, sub_self]

private noncomputable def coord01Functional : TensorAlgebra ℤ (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  TensorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    firstFactorContract (LinearMap.proj (1 : Fin 2)) ∘ₗ
    firstFactorContract (LinearMap.proj (0 : Fin 2))

private theorem coord01Functional_eq_zero_of_ne_two {d : ℕ} (hd : d ≠ 2)
    {x : TensorAlgebra ℤ (Fin 2 → ℤ)}
    (hx : x ∈ LinearMap.range
      (TensorAlgebra.ι ℤ : (Fin 2 → ℤ) →ₗ[ℤ] TensorAlgebra ℤ (Fin 2 → ℤ)) ^ d) :
    coord01Functional x = 0 := by
  refine pow_range_ι_induction_tprod (fun y ↦ coord01Functional y = 0)
    (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero]) (fun r u ↦ ?_) hx
  rw [map_smul]
  suffices h0 : coord01Functional (TensorAlgebra.tprod ℤ (Fin 2 → ℤ) d u) = 0 by
    rw [h0, smul_zero]
  rcases d with _ | _ | _ | m
  · rw [tprod_zero_eq_one, coord01Functional, LinearMap.comp_apply, LinearMap.comp_apply,
      firstFactorContract_one, map_zero, map_zero]
  · rw [tprod_succ_eq_ι_mul, tprod_zero_eq_one, mul_one, coord01Functional, LinearMap.comp_apply,
      LinearMap.comp_apply, firstFactorContract_ι, firstFactorContract_algebraMap, map_zero]
  · exact (hd rfl).elim
  · rw [tprod_succ_eq_ι_mul, tprod_succ_eq_ι_mul, tprod_succ_eq_ι_mul, coord01Functional,
      LinearMap.comp_apply, LinearMap.comp_apply, firstFactorContract_ι_mul, map_smul,
      firstFactorContract_ι_mul, map_smul, AlgHom.toLinearMap_apply, map_smul, map_mul,
      TensorAlgebra.algebraMapInv_ι, zero_mul, smul_zero, smul_zero]

/-- Over `k = ℤ` and `L = Fin 2 → ℤ`, the pure degree-`2` tensor
`TensorAlgebra.ι ℤ (Pi.single 0 1) * TensorAlgebra.ι ℤ (Pi.single 1 1)` does not belong to
`symmetricTensorSubmodule ℤ (Fin 2 → ℤ) * LinearMap.ker (unsignedRandomToTop ℤ (Fin 2 → ℤ))`. -/
theorem not_mem_symmetricTensorSubmodule_mul_ker_int :
    TensorAlgebra.ι ℤ (Pi.single (0 : Fin 2) (1 : ℤ)) *
        TensorAlgebra.ι ℤ (Pi.single (1 : Fin 2) (1 : ℤ)) ∉
      symmetricTensorSubmodule ℤ (Fin 2 → ℤ) *
        LinearMap.ker (unsignedRandomToTop ℤ (Fin 2 → ℤ)) := by
  let L₀ := Fin 2 → ℤ
  let t' := unsignedRandomToTop ℤ L₀
  let I : Submodule ℤ (TensorAlgebra ℤ L₀) :=
    (Submodule.span ℤ {(2 : ℤ)}).comap (coord01Functional ∘ₗ t')
  have hle : symmetricTensorSubmodule ℤ L₀ * LinearMap.ker t' ≤ I := by
    rw [Submodule.mul_le]
    intro u hu v hv
    refine Submodule.iSup_induction (symmetricTensorComponent ℤ L₀)
      (motive := fun u ↦ u * v ∈ I) hu (fun n u hun ↦ ?_)
      (by rw [zero_mul]; exact zero_mem I)
      (fun a b ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    rcases n with _ | _ | _ | m
    · have h0 := unsignedRandomToTop_eq_nsmul_of_mem_symmetric_mul_ker
        (Submodule.mul_mem_mul hun hv)
      change coord01Functional (t' (u * v)) ∈ Submodule.span ℤ {(2 : ℤ)}
      rw [h0, zero_smul, map_zero]; exact zero_mem _
    · obtain ⟨s, hsv⟩ := exists_finset_sum_gradeProj v
      rw [← hsv, Finset.mul_sum]
      refine Submodule.sum_mem I fun j _ ↦ ?_
      have hvj_ker := gradeProj_mem_of_isHomogeneous isHomogeneous_ker_unsignedRandomToTop j hv
      have hvj_deg := gradeProj_mem_pow_range_ι j v
      rcases eq_or_ne j 1 with rfl | hj1
      · rw [pow_one] at hvj_deg
        rcases hvj_deg with ⟨w, hw⟩
        have hw0 : gradeProj ℤ L₀ 1 v = 0 := by
          have ht0 : t' (gradeProj ℤ L₀ 1 v) = 0 := LinearMap.mem_ker.mp hvj_ker
          rw [← hw, unsignedRandomToTop_ι] at ht0
          exact hw.symm.trans ht0
        rw [hw0, mul_zero]; exact zero_mem I
      · have huv_deg : u * gradeProj ℤ L₀ j v ∈
            LinearMap.range (TensorAlgebra.ι ℤ : L₀ →ₗ[ℤ] TensorAlgebra ℤ L₀) ^ (1 + j) := by
          rw [pow_add]
          exact Submodule.mul_mem_mul (symmetricTensorComponent_le_pow_range_ι 1 hun) hvj_deg
        have hzero := coord01Functional_eq_zero_of_ne_two (by omega)
          (unsignedRandomToTop_mem_pow_range_ι huv_deg)
        change coord01Functional (t' (u * gradeProj ℤ L₀ j v)) ∈ Submodule.span ℤ {(2 : ℤ)}
        rw [hzero]; exact zero_mem _
    · have h2 := unsignedRandomToTop_eq_nsmul_of_mem_symmetric_mul_ker
        (Submodule.mul_mem_mul hun hv)
      change coord01Functional (t' (u * v)) ∈ Submodule.span ℤ {(2 : ℤ)}
      rw [h2, map_nsmul, nsmul_eq_mul, mul_comm]
      exact Submodule.smul_mem _ (coord01Functional (u * v))
        (Submodule.subset_span (Set.mem_singleton (2 : ℤ)))
    · obtain ⟨s, hsv⟩ := exists_finset_sum_gradeProj v
      rw [← hsv, Finset.mul_sum]
      refine Submodule.sum_mem I fun j _ ↦ ?_
      have huv_deg : u * gradeProj ℤ L₀ j v ∈
          LinearMap.range (TensorAlgebra.ι ℤ : L₀ →ₗ[ℤ] TensorAlgebra ℤ L₀) ^ (m + 3 + j) := by
        rw [pow_add]
        exact Submodule.mul_mem_mul
          (symmetricTensorComponent_le_pow_range_ι (m + 3) hun) (gradeProj_mem_pow_range_ι j v)
      have hzero := coord01Functional_eq_zero_of_ne_two (by omega)
        (unsignedRandomToTop_mem_pow_range_ι huv_deg)
      change coord01Functional (t' (u * gradeProj ℤ L₀ j v)) ∈ Submodule.span ℤ {(2 : ℤ)}
      rw [hzero]; exact zero_mem _
  intro hmem
  have hI : TensorAlgebra.ι ℤ (Pi.single (0 : Fin 2) (1 : ℤ)) *
      TensorAlgebra.ι ℤ (Pi.single (1 : Fin 2) (1 : ℤ)) ∈ I := hle hmem
  change coord01Functional (t' (TensorAlgebra.ι ℤ (Pi.single (0 : Fin 2) (1 : ℤ)) *
      TensorAlgebra.ι ℤ (Pi.single (1 : Fin 2) (1 : ℤ)))) ∈ Submodule.span ℤ {(2 : ℤ)} at hI
  have heval : coord01Functional (t' (TensorAlgebra.ι ℤ (Pi.single (0 : Fin 2) (1 : ℤ)) *
      TensorAlgebra.ι ℤ (Pi.single (1 : Fin 2) (1 : ℤ)))) = 1 := by
    rw [unsignedRandomToTop_mul, unsignedRandomToTop_ι, unsignedRandomToTop_ι, secondSlotInsert_ι]
    simp [coord01Functional]
  rw [heval, Submodule.mem_span_singleton] at hI
  rcases hI with ⟨c, hc⟩
  rw [smul_eq_mul] at hc; omega

/-- Over `k = ℤ` and `L = Fin 2 → ℤ`, the product submodule
`symmetricTensorSubmodule ℤ (Fin 2 → ℤ) * LinearMap.ker (unsignedRandomToTop ℤ (Fin 2 → ℤ))` is a
proper submodule of `TensorAlgebra ℤ (Fin 2 → ℤ)`. -/
theorem symmetricTensorSubmodule_mul_ker_ne_top_int :
    symmetricTensorSubmodule ℤ (Fin 2 → ℤ) *
        LinearMap.ker (unsignedRandomToTop ℤ (Fin 2 → ℤ)) ≠ ⊤ := by
  intro htop
  exact not_mem_symmetricTensorSubmodule_mul_ker_int (htop ▸ Submodule.mem_top)

end SymmetricTensors

/-! ### 2. Subword unshuffle comultiplication and graded splitting -/

section SubwordAndGradedComul

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

variable (k L) in
/-- Ordered product of the factors `TensorAlgebra.ι k (u i)` along an index subset
`s : Finset (Fin m)` in increasing order of `Fin m`. -/
def subwordProd {m : ℕ} (u : Fin m → L) (s : Finset (Fin m)) : TensorAlgebra k L :=
  (((List.finRange m).filter (· ∈ s)).map (fun i ↦ TensorAlgebra.ι k (u i))).prod

/-- The empty subword product `subwordProd k L u ∅` equals `1`. -/
@[simp]
theorem subwordProd_empty {m : ℕ} (u : Fin m → L) :
    subwordProd k L u ∅ = 1 := by simp [subwordProd]

/-- The full subword product `subwordProd k L u Finset.univ` recovers
`TensorAlgebra.tprod k L m u`. -/
@[simp]
theorem subwordProd_univ (m : ℕ) (u : Fin m → L) :
    subwordProd k L u Finset.univ = TensorAlgebra.tprod k L m u := by
  have hfilt :
      (List.finRange m).filter (· ∈ (Finset.univ : Finset (Fin m))) = List.finRange m := by simp
  rw [subwordProd, hfilt, TensorAlgebra.tprod_apply, List.ofFn_eq_map]

private theorem list_prod_ι_mem_pow_range_ι :
    ∀ l : List L,
      (l.map (TensorAlgebra.ι k)).prod ∈
        LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ l.length
  | [] => by rw [List.length_nil, pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | x :: xs => by
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ x) (list_prod_ι_mem_pow_range_ι xs)

/-- `subwordProd k L u s` belongs to `LinearMap.range (TensorAlgebra.ι k) ^ s.card`. -/
theorem subwordProd_mem_pow_range_ι {m : ℕ} (u : Fin m → L) (s : Finset (Fin m)) :
    subwordProd k L u s ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ s.card := by
  have hlen : ((List.finRange m).filter (· ∈ s)).length = s.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1; ext i; simp
  have h := list_prod_ι_mem_pow_range_ι (k := k) (((List.finRange m).filter (· ∈ s)).map u)
  rwa [List.length_map, hlen, List.map_map] at h

private noncomputable def finsetSuccEquiv (n : ℕ) :
    Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun p :=
    if p.1 then insert 0 (p.2.map ⟨Fin.succ, Fin.succ_injective n⟩)
    else p.2.map ⟨Fin.succ, Fin.succ_injective n⟩
  invFun s := (decide (0 ∈ s), s.preimage Fin.succ (Fin.succ_injective n).injOn)
  left_inv := by rintro ⟨b, t⟩; cases b <;> { ext j <;> simp [Fin.succ_ne_zero] }
  right_inv s := by
    ext i
    by_cases h0 : (0 : Fin (n + 1)) ∈ s <;>
      { simp only [h0, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [h0, Fin.succ_ne_zero] }

private theorem finsetSuccEquiv_compl_false {n : ℕ} (t : Finset (Fin n)) :
    (finsetSuccEquiv n (false, t))ᶜ = finsetSuccEquiv n (true, tᶜ) := by
  ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [finsetSuccEquiv, Fin.succ_ne_zero]

private theorem finsetSuccEquiv_compl_true {n : ℕ} (t : Finset (Fin n)) :
    (finsetSuccEquiv n (true, t))ᶜ = finsetSuccEquiv n (false, tᶜ) := by
  ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [finsetSuccEquiv, Fin.succ_ne_zero]

private theorem subwordProd_finsetSuccEquiv_false {n : ℕ} (u : Fin (n + 1) → L)
    (t : Finset (Fin n)) :
    subwordProd k L u (finsetSuccEquiv n (false, t)) = subwordProd k L (Fin.tail u) t := by
  have h0 : ¬ (0 : Fin (n + 1)) ∈ finsetSuccEquiv n (false, t) := by
    simp [finsetSuccEquiv, Fin.succ_ne_zero]
  have hfun : ((fun i : Fin (n + 1) ↦ decide (i ∈ finsetSuccEquiv n (false, t))) ∘ Fin.succ) =
      fun j : Fin n ↦ decide (j ∈ t) := funext fun j ↦ by simp [finsetSuccEquiv]
  rw [subwordProd, List.finRange_succ, List.filter_cons_of_neg (by simpa using h0),
    List.filter_map, hfun, List.map_map]; rfl

private theorem subwordProd_finsetSuccEquiv_true {n : ℕ} (u : Fin (n + 1) → L)
    (t : Finset (Fin n)) :
    subwordProd k L u (finsetSuccEquiv n (true, t)) =
      TensorAlgebra.ι k (u 0) * subwordProd k L (Fin.tail u) t := by
  have h0 : (0 : Fin (n + 1)) ∈ finsetSuccEquiv n (true, t) := by simp [finsetSuccEquiv]
  have hfun : ((fun i : Fin (n + 1) ↦ decide (i ∈ finsetSuccEquiv n (true, t))) ∘ Fin.succ) =
      fun j : Fin n ↦ decide (j ∈ t) := funext fun j ↦ by simp [finsetSuccEquiv, Fin.succ_ne_zero]
  rw [subwordProd, List.finRange_succ, List.filter_cons_of_pos (by simpa using h0),
    List.map_cons, List.prod_cons, List.filter_map, hfun, List.map_map]; rfl

/-- Unshuffle comultiplication formula on a pure tensor word `TensorAlgebra.tprod k L m u`. -/
theorem comul_tprod :
    ∀ (m : ℕ) (u : Fin m → L),
      Coalgebra.comul (R := k) (TensorAlgebra.tprod k L m u) =
        ∑ s : Finset (Fin m), subwordProd k L u s ⊗ₜ[k] subwordProd k L u sᶜ
  | 0, u => by
    rw [tprod_zero_eq_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    have hc : (∅ : Finset (Fin 0))ᶜ = ∅ := by ext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton, hc, subwordProd_empty]
  | n + 1, u => by
    rw [tprod_succ_eq_ι_mul, Bialgebra.comul_mul, TensorAlgebra.comul_ι,
      comul_tprod n (Fin.tail u), add_mul, Finset.mul_sum, Finset.mul_sum,
      ← Equiv.sum_comp (finsetSuccEquiv n), Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, finsetSuccEquiv_compl_true,
        subwordProd_finsetSuccEquiv_true, subwordProd_finsetSuccEquiv_false]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, finsetSuccEquiv_compl_false,
        subwordProd_finsetSuccEquiv_false, subwordProd_finsetSuccEquiv_true]

/-- `(gradeProj k L N ⊗ id)` applied to `comul (tprod k L m u)` sums over `N`-element subsets. -/
theorem rTensor_gradeProj_comul_tprod (m N : ℕ) (u : Fin m → L) :
    TensorProduct.map (gradeProj k L N)
        (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L)
        (Coalgebra.comul (R := k) (TensorAlgebra.tprod k L m u)) =
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun s ↦ s.card = N),
        subwordProd k L u s ⊗ₜ[k] subwordProd k L u sᶜ := by
  rw [comul_tprod, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  split_ifs with hs
  · subst hs; rw [gradeProj_of_mem_same (subwordProd_mem_pow_range_ι u s)]
  · rw [gradeProj_of_mem_ne (subwordProd_mem_pow_range_ι u s) hs, TensorProduct.zero_tmul]

/-- Cauchy convolution of `gradeProj k L p ⊗ id` on a product in `T(L) ⊗ T(L)`. -/
theorem rTensor_gradeProj_mul (p : ℕ) (z w : TensorAlgebra k L ⊗[k] TensorAlgebra k L) :
    TensorProduct.map (gradeProj k L p)
        (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L) (z * w) =
      ∑ i ∈ Finset.range (p + 1),
        TensorProduct.map (gradeProj k L i) LinearMap.id z *
          TensorProduct.map (gradeProj k L (p - i)) LinearMap.id w := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ => simp only [add_mul, map_add, hz₁, hz₂, Finset.sum_add_distrib]
  | tmul a₁ b₁ =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => simp only [mul_add, map_add, hw₁, hw₂, Finset.sum_add_distrib]
    | tmul a₂ b₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        gradeProj_mul p a₁ a₂, TensorProduct.sum_tmul]

/-- `(gradeProj k L 0 ⊗ id) (comul x) = 1 ⊗ₜ x` for every `x : TensorAlgebra k L`. -/
theorem rTensor_gradeProj_comul_zero (x : TensorAlgebra k L) :
    TensorProduct.map (gradeProj k L 0)
        (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L)
        (Coalgebra.comul (R := k) x) = 1 ⊗ₜ[k] x := by
  let F := TensorProduct.map (gradeProj k L 0)
    (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L) ∘ₗ Coalgebra.comul (R := k)
  let G := TensorProduct.mk k (TensorAlgebra k L) (TensorAlgebra k L) 1
  refine LinearMap.congr_fun (linearMap_ext_tprod (F := F) (G := G) fun m u ↦ ?_) x
  simp only [F, G, LinearMap.comp_apply, TensorProduct.mk_apply, rTensor_gradeProj_comul_tprod]
  have h0 : (Finset.univ : Finset (Finset (Fin m))).filter (fun s ↦ s.card = 0) = {∅} := by
    ext s; simp
  rw [h0, Finset.sum_singleton, Finset.compl_empty, subwordProd_empty, subwordProd_univ]

/-- For `x ∈ range (ι k) ^ m`, `(gradeProj p ⊗ id) (comul x)` lands in bidegree `(p, m - p)`. -/
theorem rTensor_gradeProj_comul_eq_map_of_mem_pow_range_ι {m : ℕ} (p : ℕ) {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    TensorProduct.map (gradeProj k L p)
        (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L) (Coalgebra.comul (R := k) x) =
      TensorProduct.map (gradeProj k L p) (gradeProj k L (m - p)) (Coalgebra.comul (R := k) x) := by
  refine linearMap_eq_on_pow_range_ι
    (TensorProduct.map (gradeProj k L p) LinearMap.id ∘ₗ Coalgebra.comul (R := k))
    (TensorProduct.map (gradeProj k L p) (gradeProj k L (m - p)) ∘ₗ Coalgebra.comul (R := k))
    (fun u ↦ ?_) hx
  simp only [LinearMap.comp_apply, comul_tprod, map_sum, TensorProduct.map_tmul,
    LinearMap.id_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s.card = p
  · have hsc : sᶜ.card = m - p := by rw [Finset.card_compl, Fintype.card_fin, hs]
    rw [← hsc, gradeProj_of_mem_same (subwordProd_mem_pow_range_ι u sᶜ)]
  · rw [gradeProj_of_mem_ne (subwordProd_mem_pow_range_ι u s) hs, TensorProduct.zero_tmul,
      TensorProduct.zero_tmul]

/-- For `x ∈ range (ι k) ^ m` and `m < p`, `(gradeProj p ⊗ id) (comul x) = 0`. -/
theorem rTensor_gradeProj_comul_of_lt {m p : ℕ} (hmp : m < p) {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    TensorProduct.map (gradeProj k L p)
        (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L)
        (Coalgebra.comul (R := k) x) = 0 := by
  refine linearMap_eq_on_pow_range_ι
    (TensorProduct.map (gradeProj k L p)
      (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L) ∘ₗ Coalgebra.comul (R := k)) 0
    (fun u ↦ ?_) hx
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, rTensor_gradeProj_comul_tprod]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hle : s.card ≤ m := by simpa using s.card_le_univ
  have hcard : s.card = p := (Finset.mem_filter.mp hs).2
  omega

/-- For `x ∈ range (ι k) ^ m`, `(gradeProj m ⊗ id) (comul x) = x ⊗ₜ 1`. -/
theorem rTensor_gradeProj_comul_self {m : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    TensorProduct.map (gradeProj k L m)
        (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L)
        (Coalgebra.comul (R := k) x) = x ⊗ₜ[k] 1 := by
  refine linearMap_eq_on_pow_range_ι
    (TensorProduct.map (gradeProj k L m)
      (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L) ∘ₗ Coalgebra.comul (R := k))
    ((TensorProduct.mk k _ _).flip 1) (fun u ↦ ?_) hx
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    rTensor_gradeProj_comul_tprod]
  have hm :
      (Finset.univ : Finset (Finset (Fin m))).filter (fun s ↦ s.card = m) = {Finset.univ} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card s (h.trans (Fintype.card_fin m).symm),
      fun h ↦ by subst h; exact Fintype.card_fin m⟩
  rw [hm, Finset.sum_singleton, Finset.compl_univ, subwordProd_univ, subwordProd_empty]

/-- Graded decomposition of `comul x` for `x ∈ range (ι k) ^ m`. -/
theorem comul_eq_sum_gradeProj_of_mem_pow_range_ι {m : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    Coalgebra.comul (R := k) x =
      ∑ p ∈ Finset.range (m + 1),
        TensorProduct.map (gradeProj k L p)
          (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L)
          (Coalgebra.comul (R := k) x) := by
  classical
  have h := linearMap_eq_on_pow_range_ι (Coalgebra.comul (R := k))
    (∑ p ∈ Finset.range (m + 1),
      TensorProduct.map (gradeProj k L p)
        (LinearMap.id : TensorAlgebra k L →ₗ[k] TensorAlgebra k L) ∘ₗ Coalgebra.comul (R := k))
    (fun u ↦ ?_) hx
  · simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using h
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    conv_lhs => rw [comul_tprod]
    rw [Finset.sum_congr rfl fun p _ ↦ rTensor_gradeProj_comul_tprod m p u]
    exact (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin m))))
      (t := Finset.range (m + 1)) (g := Finset.card)
      (fun s _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin m)))) _).symm

private noncomputable def splitAtTensorAlgebra (N : ℕ) :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L ⊗[k] TensorAlgebra k L :=
  (DirectSum.toModule k ℕ (TensorAlgebra k L ⊗[k] TensorAlgebra k L) fun m ↦
      if h : N ≤ m then
        TensorProduct.map TensorPower.toTensorAlgebra TensorPower.toTensorAlgebra ∘ₗ
          TensorPower.splitAt k L m N h
      else 0) ∘ₗ
    (TensorAlgebra.toDirectSum (R := k) (M := L)).toLinearMap

private theorem splitAtTensorAlgebra_tprod_mul_tprod (N d : ℕ) (u : Fin N → L) (v : Fin d → L) :
    splitAtTensorAlgebra (k := k) (L := L) N
        (TensorAlgebra.tprod k L N u * TensorAlgebra.tprod k L d v) =
      TensorAlgebra.tprod k L N u ⊗ₜ[k] TensorAlgebra.tprod k L d v := by
  have happ : TensorAlgebra.tprod k L N u * TensorAlgebra.tprod k L d v =
      TensorAlgebra.tprod k L (N + d) (Fin.append u v) := by
    rw [TensorAlgebra.tprod_apply, TensorAlgebra.tprod_apply, TensorAlgebra.tprod_apply,
      List.ofFn_comp' _ (TensorAlgebra.ι k), List.ofFn_comp' _ (TensorAlgebra.ι k),
      List.ofFn_comp' _ (TensorAlgebra.ι k), List.ofFn_fin_append, List.map_append,
      List.prod_append]
  rw [happ, splitAtTensorAlgebra, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    TensorAlgebra.toDirectSum_tensorPower_tprod, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  simp only [Nat.le_add_right N d, ↓reduceDIte, LinearMap.comp_apply, TensorPower.splitAt_tprod,
    TensorProduct.map_tmul, TensorPower.toTensorAlgebra_tprod]
  congr 1
  · congr 1; ext i; exact Fin.append_left u v i
  · rw [TensorAlgebra.tprod_apply, TensorAlgebra.tprod_apply]
    congr 1
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hrd : r < d := by simpa using hr₂
    change TensorAlgebra.ι k (Fin.append u v (Fin.natAdd N ⟨r, hrd⟩)) =
      TensorAlgebra.ι k (v ⟨r, hrd⟩)
    rw [Fin.append_right]

private theorem splitAtTensorAlgebra_mul_map_gradeProj (N : ℕ)
    (z : TensorAlgebra k L ⊗[k] TensorAlgebra k L) :
    splitAtTensorAlgebra N
        (LinearMap.mul' k (TensorAlgebra k L)
          (TensorProduct.map (gradeProj k L N) LinearMap.id z)) =
      TensorProduct.map (gradeProj k L N) LinearMap.id z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
    have htprod : ∀ u : Fin N → L,
        splitAtTensorAlgebra N (TensorAlgebra.tprod k L N u * b) =
          TensorAlgebra.tprod k L N u ⊗ₜ[k] b := fun u ↦
      LinearMap.congr_fun
        (linearMap_ext_tprod
          (F := splitAtTensorAlgebra N ∘ₗ LinearMap.mulLeft k (TensorAlgebra.tprod k L N u))
          (G := TensorProduct.mk k _ _ (TensorAlgebra.tprod k L N u))
          fun d v ↦ splitAtTensorAlgebra_tprod_mul_tprod N d u v) b
    exact linearMap_eq_on_pow_range_ι
      (splitAtTensorAlgebra N ∘ₗ LinearMap.mulRight k b) ((TensorProduct.mk k _ _).flip b)
      htprod (gradeProj_mem_pow_range_ι N a)

/-- Multiplication `LinearMap.mul'` is injective on images of `gradeProj k L N ⊗ id`. -/
theorem eq_zero_of_mul_map_gradeProj_eq_zero {N : ℕ}
    {z : TensorAlgebra k L ⊗[k] TensorAlgebra k L}
    (hz : LinearMap.mul' k (TensorAlgebra k L)
      (TensorProduct.map (gradeProj k L N) LinearMap.id z) = 0) :
    TensorProduct.map (gradeProj k L N) LinearMap.id z = 0 := by
  rw [← splitAtTensorAlgebra_mul_map_gradeProj N z, hz, map_zero]

/-- `gradeProj k L p ⊗ id` commutes with `(Coalgebra.comul).lTensor`. -/
theorem map_gradeProj_lTensor_comul (p : ℕ) (z : TensorAlgebra k L ⊗[k] TensorAlgebra k L) :
    TensorProduct.map (gradeProj k L p) LinearMap.id
        ((Coalgebra.comul (R := k)).lTensor (TensorAlgebra k L) z) =
      (Coalgebra.comul (R := k)).lTensor (TensorAlgebra k L)
        (TensorProduct.map (gradeProj k L p) LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul _ _ => rfl

end SubwordAndGradedComul

end Papers.arxiv_1505_01201
