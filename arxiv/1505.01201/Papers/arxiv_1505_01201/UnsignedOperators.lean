module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1505_01201.HeadOperators
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# Unsigned Random-to-Top Operator $\mathbf{t}'$ and Interior Derivations $\partial'_g$

Given a commutative ring `k` and a `k`-module `L`, this module formalizes the operator and
derivation foundations of Section 7 of Darij Grinberg, *The signed random-to-top operator on tensor
space* (`arXiv:1505.01201v2`), proved under standard Lean axioms:

1. **Unsigned random-to-top operator (Definition 7.1)**: `unsignedRandomToTop k L`
   ($\mathbf{t}'$), its pure-tensor formula, uniqueness, product rule, action on generator powers
   `(ι k x) ^ n`, degree preservation, and homogeneous kernel.
2. **Unsigned interior derivations (Definition 7.2, Propositions 7.3–7.4)**:
   `unsignedInteriorDeriv g` ($\partial'_g$) and bundled `TauCeti.BimoduleDerivation`
   `unsignedInteriorDerivation g`, generator-power derivative `unsignedInteriorDeriv_pow_ι`
   (Eq. (19)), and the joint-kernel theorem over any free `k`-module `L`.

## Main declarations

- `Papers.arxiv_1505_01201.unsignedRandomToTop`,
  `Papers.arxiv_1505_01201.unsignedRandomToTop_tprod`,
  `Papers.arxiv_1505_01201.unsignedRandomToTop_unique`,
  `Papers.arxiv_1505_01201.unsignedRandomToTop_ι_pow`,
  `Papers.arxiv_1505_01201.isHomogeneous_ker_unsignedRandomToTop`: Definition 7.1.
- `Papers.arxiv_1505_01201.unsignedInteriorDeriv`,
  `Papers.arxiv_1505_01201.unsignedInteriorDerivation`,
  `Papers.arxiv_1505_01201.unsignedInteriorDeriv_pow_ι`: Definition 7.2, Proposition 7.3, and
  Eq. (19).
- `Papers.arxiv_1505_01201.unsignedInteriorDeriv_eq_comp`,
  `Papers.arxiv_1505_01201.map_ker_unsignedRandomToTop_unsignedInteriorDeriv`,
  `Papers.arxiv_1505_01201.mem_ker_unsignedRandomToTop_iff`,
  `Papers.arxiv_1505_01201.ker_unsignedRandomToTop_eq_iInf_ker`: Proposition 7.4.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`):
  - Definition 7.1 (lines 1702–1714): `unsignedRandomToTop`, `unsignedRandomToTop_tprod_succ`,
    `unsignedRandomToTop_tprod`, `unsignedRandomToTop_unique`, `unsignedRandomToTop_mul`,
    `unsignedRandomToTop_ι_pow`, `unsignedRandomToTop_mem_pow_range_ι`,
    `isHomogeneous_ker_unsignedRandomToTop`.
  - Definition 7.2 (lines 1738–1750): `unsignedInteriorDeriv`, `unsignedInteriorDeriv_tprod_succ`,
    `unsignedInteriorDeriv_tprod`, `unsignedInteriorDeriv_unique`.
  - Proposition 7.3 (lines 1756–1764): `unsignedInteriorDeriv_one` (part (a)),
    `unsignedInteriorDeriv_mul` and `unsignedInteriorDerivation` (part (b)).
  - Proposition 7.4 (lines 1772–1784): `unsignedInteriorDeriv_eq_comp`,
    `unsignedInteriorDeriv_eq_zero_of_mem_ker`,
    `map_ker_unsignedRandomToTop_unsignedInteriorDeriv` (part (a)),
    `mem_ker_unsignedRandomToTop_iff` and `ker_unsignedRandomToTop_eq_iInf_ker` (part (b)).
  - Eq. (19) (lines 2090–2094): `unsignedInteriorDeriv_ι_pow`, `unsignedInteriorDeriv_pow_ι`.
-/

@[expose] public section

namespace Papers.arxiv_1505_01201

section GeneralModule

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

variable (k L) in
/-- The unsigned random-to-top `k`-linear operator $\mathbf{t}'$ on `TensorAlgebra k L`, moving
each tensor factor of a pure tensor word to the front without alternating signs. -/
noncomputable def unsignedRandomToTop :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  mulHead ∘ₗ tensorHeadLift (AlgHom.id k (TensorAlgebra k L))

/-- `unsignedRandomToTop k L` sends `1` to `0`. -/
@[simp]
theorem unsignedRandomToTop_one :
    unsignedRandomToTop k L 1 = 0 := by
  simp [unsignedRandomToTop]

/-- `unsignedRandomToTop k L` vanishes on embedded scalars `algebraMap k (TensorAlgebra k L) r`. -/
@[simp]
theorem unsignedRandomToTop_algebraMap (r : k) :
    unsignedRandomToTop k L (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [unsignedRandomToTop]

/-- `unsignedRandomToTop k L` fixes every degree-`1` generator `TensorAlgebra.ι k x`. -/
@[simp, grind =]
theorem unsignedRandomToTop_ι (x : L) :
    unsignedRandomToTop k L (TensorAlgebra.ι k x) = TensorAlgebra.ι k x := by
  simp [unsignedRandomToTop]

/-- Action of `unsignedRandomToTop k L` on a nonempty pure tensor word
`TensorAlgebra.tprod k L (n + 1) u` via `Fin.removeNth`. -/
theorem unsignedRandomToTop_tprod_succ (n : ℕ) (u : Fin (n + 1) → L) :
    unsignedRandomToTop k L (TensorAlgebra.tprod k L (n + 1) u) =
      ∑ i : Fin (n + 1),
        TensorAlgebra.ι k (u i) * TensorAlgebra.tprod k L n (i.removeNth u) := by
  have h := tensorHeadLift_tprod_succ (AlgHom.id k (TensorAlgebra k L)) (1 : k)
    (fun v ↦ by simp) n u
  simpa [unsignedRandomToTop, map_sum] using congrArg mulHead h

/-- Action of `unsignedRandomToTop k L` on an arbitrary pure tensor word
`TensorAlgebra.tprod k L n u` via `List.eraseIdx`. -/
theorem unsignedRandomToTop_tprod (n : ℕ) (u : Fin n → L) :
    unsignedRandomToTop k L (TensorAlgebra.tprod k L n u) =
      ∑ i : Fin n,
        TensorAlgebra.ι k (u i) *
          (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod := by
  cases n with
  | zero =>
    rw [tprod_zero_eq_one, unsignedRandomToTop_one, Fin.sum_univ_zero]
  | succ m =>
    rw [unsignedRandomToTop_tprod_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tprod_removeNth_eq_prod_eraseIdx]

/-- Any `k`-linear endomorphism of `TensorAlgebra k L` satisfying the pure-tensor formula of
`unsignedRandomToTop k L` coincides with `unsignedRandomToTop k L`. -/
theorem unsignedRandomToTop_unique {F : TensorAlgebra k L →ₗ[k] TensorAlgebra k L}
    (hF : ∀ (n : ℕ) (u : Fin n → L),
      F (TensorAlgebra.tprod k L n u) =
        ∑ i : Fin n,
          TensorAlgebra.ι k (u i) *
            (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod) :
    F = unsignedRandomToTop k L :=
  linearMap_ext_tprod fun n u ↦ (hF n u).trans (unsignedRandomToTop_tprod n u).symm

/-- Product formula for `unsignedRandomToTop k L`: for all `U, V : TensorAlgebra k L`,
`unsignedRandomToTop k L (U * V)` equals
`unsignedRandomToTop k L U * V + secondSlotInsert U (unsignedRandomToTop k L V)`. -/
theorem unsignedRandomToTop_mul (U V : TensorAlgebra k L) :
    unsignedRandomToTop k L (U * V) =
      unsignedRandomToTop k L U * V +
        secondSlotInsert U (unsignedRandomToTop k L V) := by
  simp only [unsignedRandomToTop, LinearMap.comp_apply]
  rw [tensorHeadLift_mul, map_add, mulHead_rightMulTensor, mulHead_leftActTensor, AlgHom.id_apply]

/-- `unsignedRandomToTop k L` scales every `n`-th power `(TensorAlgebra.ι k x) ^ n` of a generator
by `n`. -/
theorem unsignedRandomToTop_ι_pow (x : L) :
    ∀ n : ℕ,
      unsignedRandomToTop k L ((TensorAlgebra.ι k x) ^ n) =
        n • (TensorAlgebra.ι k x) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', unsignedRandomToTop_mul, unsignedRandomToTop_ι,
      unsignedRandomToTop_ι_pow x n, map_nsmul]
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [pow_succ', secondSlotInsert_ι_mul, mul_assoc, ← pow_succ', ← pow_succ', ← succ_nsmul']

/-- `unsignedRandomToTop k L` preserves every homogeneous component
`LinearMap.range (TensorAlgebra.ι k) ^ n` of `TensorAlgebra k L`. -/
theorem unsignedRandomToTop_mem_pow_range_ι {n : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n) :
    unsignedRandomToTop k L x ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp
  | add a b i _ _ iha ihb =>
    rw [map_add]
    exact add_mem iha ihb
  | mem_mul m hm i a ha iha =>
    obtain ⟨v, rfl⟩ := hm
    have hv1 :
        TensorAlgebra.ι k v ∈
          LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ 1 := by
      rw [pow_one]
      exact LinearMap.mem_range_self _ v
    rw [unsignedRandomToTop_mul, unsignedRandomToTop_ι]
    refine add_mem ?_ ?_
    · rw [pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) ha
    · have hexp : i.succ = 1 + i := Nat.add_comm i 1
      rw [hexp]
      exact secondSlotInsert_mem_pow_range_ι hv1 iha

/-- The kernel `LinearMap.ker (unsignedRandomToTop k L)` is a homogeneous `k`-submodule of
`TensorAlgebra k L` with respect to its canonical `ℕ`-grading. -/
theorem isHomogeneous_ker_unsignedRandomToTop :
    (LinearMap.ker (unsignedRandomToTop k L)).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) :=
  isHomogeneous_ker_of_mem_pow_range_ι (unsignedRandomToTop k L) fun _ _ hx ↦
    unsignedRandomToTop_mem_pow_range_ι hx

/-- The unsigned interior derivation $\partial'_g : \mathrm{T}(L) \to \mathrm{T}(L)$ associated to
a linear functional `g : Module.Dual k L`. -/
noncomputable def unsignedInteriorDeriv (g : Module.Dual k L) :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  contractTensor g ∘ₗ tensorHeadLift (AlgHom.id k (TensorAlgebra k L))

/-- `unsignedInteriorDeriv g` factors as `firstFactorContract g ∘ₗ unsignedRandomToTop k L`. -/
theorem unsignedInteriorDeriv_eq_comp (g : Module.Dual k L) :
    unsignedInteriorDeriv g = firstFactorContract g ∘ₗ unsignedRandomToTop k L := by
  rw [unsignedRandomToTop, ← LinearMap.comp_assoc, firstFactorContract_comp_mulHead]
  rfl

/-- Pointwise factorization of `unsignedInteriorDeriv g` through `firstFactorContract g` and
`unsignedRandomToTop k L`. -/
theorem unsignedInteriorDeriv_apply_eq_firstFactorContract (g : Module.Dual k L)
    (x : TensorAlgebra k L) :
    unsignedInteriorDeriv g x = firstFactorContract g (unsignedRandomToTop k L x) :=
  LinearMap.congr_fun (unsignedInteriorDeriv_eq_comp g) x

/-- `unsignedInteriorDeriv g` sends the multiplicative identity `1` to `0`. -/
@[simp]
theorem unsignedInteriorDeriv_one (g : Module.Dual k L) :
    unsignedInteriorDeriv g 1 = 0 := by
  simp [unsignedInteriorDeriv]

/-- `unsignedInteriorDeriv g` vanishes on embedded scalars `algebraMap k (TensorAlgebra k L) r`. -/
@[simp]
theorem unsignedInteriorDeriv_algebraMap (g : Module.Dual k L) (r : k) :
    unsignedInteriorDeriv g (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [unsignedInteriorDeriv]

/-- `unsignedInteriorDeriv g` sends every generator `TensorAlgebra.ι k x` to the embedded scalar
`algebraMap k (TensorAlgebra k L) (g x)`. -/
@[simp, grind =]
theorem unsignedInteriorDeriv_ι (g : Module.Dual k L) (x : L) :
    unsignedInteriorDeriv g (TensorAlgebra.ι k x) = algebraMap k (TensorAlgebra k L) (g x) := by
  rw [unsignedInteriorDeriv_apply_eq_firstFactorContract, unsignedRandomToTop_ι,
    firstFactorContract_ι]

/-- Action of `unsignedInteriorDeriv g` on a nonempty pure tensor word
`TensorAlgebra.tprod k L (n + 1) u` via `Fin.removeNth`. -/
theorem unsignedInteriorDeriv_tprod_succ (g : Module.Dual k L) (n : ℕ) (u : Fin (n + 1) → L) :
    unsignedInteriorDeriv g (TensorAlgebra.tprod k L (n + 1) u) =
      ∑ i : Fin (n + 1),
        g (u i) • TensorAlgebra.tprod k L n (i.removeNth u) := by
  have h := tensorHeadLift_tprod_succ (AlgHom.id k (TensorAlgebra k L)) (1 : k)
    (fun v ↦ by simp) n u
  simpa [unsignedInteriorDeriv, map_sum] using congrArg (contractTensor g) h

/-- Action of `unsignedInteriorDeriv g` on an arbitrary pure tensor word
`TensorAlgebra.tprod k L n u` via `List.eraseIdx`. -/
theorem unsignedInteriorDeriv_tprod (g : Module.Dual k L) (n : ℕ) (u : Fin n → L) :
    unsignedInteriorDeriv g (TensorAlgebra.tprod k L n u) =
      ∑ i : Fin n,
        g (u i) • (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod := by
  cases n with
  | zero =>
    rw [tprod_zero_eq_one, unsignedInteriorDeriv_one, Fin.sum_univ_zero]
  | succ m =>
    rw [unsignedInteriorDeriv_tprod_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tprod_removeNth_eq_prod_eraseIdx]

/-- Any `k`-linear endomorphism of `TensorAlgebra k L` satisfying the pure-tensor formula of
`unsignedInteriorDeriv g` coincides with `unsignedInteriorDeriv g`. -/
theorem unsignedInteriorDeriv_unique (g : Module.Dual k L)
    {F : TensorAlgebra k L →ₗ[k] TensorAlgebra k L}
    (hF : ∀ (n : ℕ) (u : Fin n → L),
      F (TensorAlgebra.tprod k L n u) =
        ∑ i : Fin n,
          g (u i) • (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod) :
    F = unsignedInteriorDeriv g :=
  linearMap_ext_tprod fun n u ↦ (hF n u).trans (unsignedInteriorDeriv_tprod g n u).symm

/-- Associative Leibniz rule for `unsignedInteriorDeriv g`: for all `a, b : TensorAlgebra k L`,
`unsignedInteriorDeriv g (a * b)` equals
`unsignedInteriorDeriv g a * b + a * unsignedInteriorDeriv g b`. -/
theorem unsignedInteriorDeriv_mul (g : Module.Dual k L) (a b : TensorAlgebra k L) :
    unsignedInteriorDeriv g (a * b) =
      unsignedInteriorDeriv g a * b + a * unsignedInteriorDeriv g b := by
  simp only [unsignedInteriorDeriv, LinearMap.comp_apply]
  rw [tensorHeadLift_mul, map_add, contractTensor_rightMulTensor, contractTensor_leftActTensor,
    AlgHom.id_apply]

/-- `unsignedInteriorDeriv g` bundled as a `TauCeti.BimoduleDerivation` of the noncommutative
`k`-algebra `TensorAlgebra k L`. -/
noncomputable def unsignedInteriorDerivation (g : Module.Dual k L) :
    TauCeti.BimoduleDerivation k (TensorAlgebra k L) (TensorAlgebra k L) where
  toLinearMap := unsignedInteriorDeriv g
  map_one_eq_zero' := unsignedInteriorDeriv_one g
  leibniz' a b := by
    change unsignedInteriorDeriv g (a * b) =
      a * unsignedInteriorDeriv g b + unsignedInteriorDeriv g a * b
    rw [unsignedInteriorDeriv_mul, add_comm]

/-- Applying `unsignedInteriorDerivation g` to `x` evaluates `unsignedInteriorDeriv g x`. -/
@[simp, grind =]
theorem unsignedInteriorDerivation_apply (g : Module.Dual k L) (x : TensorAlgebra k L) :
    unsignedInteriorDerivation g x = unsignedInteriorDeriv g x :=
  rfl

/-- The underlying `k`-linear map of `unsignedInteriorDerivation g` is `unsignedInteriorDeriv g`. -/
@[simp]
theorem unsignedInteriorDerivation_toLinearMap (g : Module.Dual k L) :
    (unsignedInteriorDerivation g).toLinearMap = unsignedInteriorDeriv g :=
  rfl

/-- Action of `unsignedInteriorDeriv g` on arbitrary powers `(TensorAlgebra.ι k q) ^ i` of a
generator `q : L`. -/
theorem unsignedInteriorDeriv_ι_pow (g : Module.Dual k L) (q : L) :
    ∀ i : ℕ,
      unsignedInteriorDeriv g ((TensorAlgebra.ι k q) ^ i) =
        i • g q • (TensorAlgebra.ι k q) ^ (i - 1)
  | 0 => by simp
  | 1 => by simp [Algebra.algebraMap_eq_smul_one]
  | m + 2 => by
    rw [pow_succ (TensorAlgebra.ι k q) (m + 1), unsignedInteriorDeriv_mul,
      unsignedInteriorDeriv_ι_pow g q (m + 1), unsignedInteriorDeriv_ι,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
      Nat.add_sub_cancel, ← pow_succ, show m + 2 - 1 = m + 1 from rfl, ← succ_nsmul]

/-- If `g q = 1`, then `unsignedInteriorDeriv g ((TensorAlgebra.ι k q) ^ i)` equals
`i • (TensorAlgebra.ι k q) ^ (i - 1)` for all `i : ℕ` (vanishing when `i = 0`). -/
theorem unsignedInteriorDeriv_pow_ι (g : Module.Dual k L) (q : L) (hq : g q = 1) (i : ℕ) :
    unsignedInteriorDeriv g ((TensorAlgebra.ι k q) ^ i) =
      i • (TensorAlgebra.ι k q) ^ (i - 1) := by
  rw [unsignedInteriorDeriv_ι_pow, hq, one_smul]

/-- Every element in `LinearMap.ker (unsignedRandomToTop k L)` is annihilated by
`unsignedInteriorDeriv g` for every `g : Module.Dual k L`. -/
theorem unsignedInteriorDeriv_eq_zero_of_mem_ker (g : Module.Dual k L) {U : TensorAlgebra k L}
    (hU : U ∈ LinearMap.ker (unsignedRandomToTop k L)) :
    unsignedInteriorDeriv g U = 0 := by
  rw [unsignedInteriorDeriv_apply_eq_firstFactorContract, LinearMap.mem_ker.mp hU, map_zero]

/-- `LinearMap.ker (unsignedRandomToTop k L)` is contained in
`LinearMap.ker (unsignedInteriorDeriv g)` for every `g : Module.Dual k L`. -/
theorem ker_unsignedRandomToTop_le_ker_unsignedInteriorDeriv (g : Module.Dual k L) :
    LinearMap.ker (unsignedRandomToTop k L) ≤ LinearMap.ker (unsignedInteriorDeriv g) :=
  fun _ hU ↦ unsignedInteriorDeriv_eq_zero_of_mem_ker g hU

/-- The image of `LinearMap.ker (unsignedRandomToTop k L)` under `unsignedInteriorDeriv g` is
`⊥`. -/
theorem map_ker_unsignedRandomToTop_unsignedInteriorDeriv (g : Module.Dual k L) :
    (LinearMap.ker (unsignedRandomToTop k L)).map (unsignedInteriorDeriv g) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr
    (ker_unsignedRandomToTop_le_ker_unsignedInteriorDeriv g))

end GeneralModule

section FreeModule

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L] [Module.Free k L]

/-- Over a free `k`-module `L`, an element `U : TensorAlgebra k L` lies in
`LinearMap.ker (unsignedRandomToTop k L)` if and only if `unsignedInteriorDeriv g U = 0` for every
`g : Module.Dual k L`. -/
theorem mem_ker_unsignedRandomToTop_iff {U : TensorAlgebra k L} :
    U ∈ LinearMap.ker (unsignedRandomToTop k L) ↔
      ∀ g : Module.Dual k L, unsignedInteriorDeriv g U = 0 := by
  refine ⟨fun hU g ↦ unsignedInteriorDeriv_eq_zero_of_mem_ker g hU, fun h ↦ ?_⟩
  rw [LinearMap.mem_ker, unsignedRandomToTop, LinearMap.comp_apply]
  have hz : tensorHeadLift (AlgHom.id k (TensorAlgebra k L)) U = 0 :=
    eq_zero_of_forall_contractTensor_eq_zero h
  rw [hz, map_zero]

/-- Over a free `k`-module `L`, `LinearMap.ker (unsignedRandomToTop k L)` equals the intersection
of `LinearMap.ker (unsignedInteriorDeriv g)` over all `g : Module.Dual k L`. -/
theorem ker_unsignedRandomToTop_eq_iInf_ker :
    LinearMap.ker (unsignedRandomToTop k L) =
      ⨅ g : Module.Dual k L, LinearMap.ker (unsignedInteriorDeriv g) := by
  ext U
  rw [mem_ker_unsignedRandomToTop_iff, Submodule.mem_iInf]
  rfl

end FreeModule

end Papers.arxiv_1505_01201
