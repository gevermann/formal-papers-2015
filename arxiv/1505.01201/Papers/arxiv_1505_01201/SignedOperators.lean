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

/-!
# Signed Random-to-Top Operator $\mathbf{t}$ and Interior Superderivations $\partial_g$

Given a commutative ring `k` and a `k`-module `L`, this module formalizes Sections 2 and 3 of
Darij Grinberg, *The signed random-to-top operator on tensor space* (`arXiv:1505.01201v2`), together
with the graded product identity Eq. (3) from Section 4, proved under standard Lean axioms:

1. **Signed random-to-top operator (Definition 2.3)**: `signedRandomToTop k L` ($\mathbf{t}$) acts
   on pure tensor words `TensorAlgebra.tprod k L n u` by moving each `i`-th factor to the front
   with Koszul sign `(-1) ^ i`, preserves every homogeneous degree `LinearMap.range (ι k) ^ n`, has
   a homogeneous kernel, and satisfies the graded product rule `signedRandomToTop_mul_of_mem`
   (Eq. (3)).
2. **Interior superderivations (Definition 3.1, Proposition 3.2)**: for any dual functional
   `g : Module.Dual k L`, `signedInteriorDeriv g` ($\partial_g$) acts on pure tensor words by
   contracting the `i`-th factor with `(-1) ^ i * g (u i)`, sends `1` to `0` (Proposition 3.2(a)),
   satisfies the graded superderivation Leibniz rule (Proposition 3.2(b)) as well as the general
   `TensorAlgebra.involute`-twisted product rule (`signedInteriorDeriv_mul`), and is an odd
   `Superalgebra.IsSuperderivation` on `(TensorAlgebra k L, tensorParityGrading k L)`.
3. **Joint-kernel characterization (Proposition 3.3)**: `signedInteriorDeriv g` factors as
   `firstFactorContract g ∘ₗ signedRandomToTop k L`, annihilates
   `LinearMap.ker (signedRandomToTop k L)` for any `L` (Proposition 3.3(a)), and over any free
   `k`-module `L` cuts out `LinearMap.ker (signedRandomToTop k L)` as the intersection of
   `LinearMap.ker (signedInteriorDeriv g)` over all `g : Module.Dual k L` (Proposition 3.3(b)).

## Main declarations

- `Papers.arxiv_1505_01201.signedRandomToTop`,
  `Papers.arxiv_1505_01201.signedRandomToTop_tprod`,
  `Papers.arxiv_1505_01201.signedRandomToTop_unique`,
  `Papers.arxiv_1505_01201.signedRandomToTop_mul_of_mem`,
  `Papers.arxiv_1505_01201.signedRandomToTop_mem_pow_range_ι`,
  `Papers.arxiv_1505_01201.isHomogeneous_ker_signedRandomToTop`: Definition 2.3 and Eq. (3).
- `Papers.arxiv_1505_01201.signedInteriorDeriv`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_tprod`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_unique`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_one`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_mul`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_mul_of_mem`,
  `Papers.arxiv_1505_01201.isSuperderivation_signedInteriorDeriv`: Definition 3.1 and
  Proposition 3.2.
- `Papers.arxiv_1505_01201.signedInteriorDeriv_eq_comp`,
  `Papers.arxiv_1505_01201.signedInteriorDeriv_eq_zero_of_mem_ker`,
  `Papers.arxiv_1505_01201.map_ker_signedRandomToTop_signedInteriorDeriv`,
  `Papers.arxiv_1505_01201.mem_ker_signedRandomToTop_iff`,
  `Papers.arxiv_1505_01201.ker_signedRandomToTop_eq_iInf_ker`: Proposition 3.3.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`):
  - Definition 2.3 (lines 325–339): `signedRandomToTop`, `signedRandomToTop_tprod_succ`,
    `signedRandomToTop_tprod`, `signedRandomToTop_unique`, `signedRandomToTop_mem_pow_range_ι`,
    `isHomogeneous_ker_signedRandomToTop`.
  - Definition 3.1 (lines 344–357): `signedInteriorDeriv`, `signedInteriorDeriv_tprod_succ`,
    `signedInteriorDeriv_tprod`, `signedInteriorDeriv_unique`.
  - Proposition 3.2 and superderivation remark (lines 364–377): `signedInteriorDeriv_one`
    (part (a)), `signedInteriorDeriv_mul_of_mem` and `signedInteriorDeriv_mul` (part (b)),
    `isSuperderivation_signedInteriorDeriv`.
  - Proposition 3.3 (lines 499–509): `signedInteriorDeriv_eq_comp`,
    `signedInteriorDeriv_eq_zero_of_mem_ker`,
    `map_ker_signedRandomToTop_signedInteriorDeriv` (part (a)),
    `mem_ker_signedRandomToTop_iff`, `ker_signedRandomToTop_eq_iInf_ker` (part (b)).
  - Eq. (3) (lines 725–730): `signedRandomToTop_mul`, `signedRandomToTop_mul_of_mem`.
-/

@[expose] public section

namespace Papers.arxiv_1505_01201

section GeneralModule

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

variable (k L) in
/-- The signed random-to-top `k`-linear operator $\mathbf{t}$ on `TensorAlgebra k L`, moving each
tensor factor of a pure tensor word to the front with Koszul sign `(-1) ^ i`. -/
noncomputable def signedRandomToTop :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  mulHead ∘ₗ tensorHeadLift (TensorAlgebra.involute (R := k) (M := L))

/-- `signedRandomToTop k L` sends `1` to `0`. -/
@[simp]
theorem signedRandomToTop_one :
    signedRandomToTop k L 1 = 0 := by
  simp [signedRandomToTop]

/-- `signedRandomToTop k L` vanishes on embedded scalars `algebraMap k (TensorAlgebra k L) r`. -/
@[simp]
theorem signedRandomToTop_algebraMap (r : k) :
    signedRandomToTop k L (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [signedRandomToTop]

/-- `signedRandomToTop k L` fixes every degree-`1` generator `TensorAlgebra.ι k x`. -/
@[simp, grind =]
theorem signedRandomToTop_ι (x : L) :
    signedRandomToTop k L (TensorAlgebra.ι k x) = TensorAlgebra.ι k x := by
  simp [signedRandomToTop]

/-- Action of `signedRandomToTop k L` on a nonempty pure tensor word
`TensorAlgebra.tprod k L (n + 1) u` via `Fin.removeNth`. -/
theorem signedRandomToTop_tprod_succ (n : ℕ) (u : Fin (n + 1) → L) :
    signedRandomToTop k L (TensorAlgebra.tprod k L (n + 1) u) =
      ∑ i : Fin (n + 1),
        (-1 : k) ^ (i : ℕ) •
          (TensorAlgebra.ι k (u i) * TensorAlgebra.tprod k L n (i.removeNth u)) := by
  have h := tensorHeadLift_tprod_succ (TensorAlgebra.involute (R := k) (M := L)) (-1 : k)
    (fun v ↦ by simp) n u
  simpa [signedRandomToTop, map_sum] using congrArg mulHead h

/-- Action of `signedRandomToTop k L` on an arbitrary pure tensor word
`TensorAlgebra.tprod k L n u` via `List.eraseIdx`. -/
theorem signedRandomToTop_tprod (n : ℕ) (u : Fin n → L) :
    signedRandomToTop k L (TensorAlgebra.tprod k L n u) =
      ∑ i : Fin n,
        (-1 : k) ^ (i : ℕ) •
          (TensorAlgebra.ι k (u i) *
            (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod) := by
  cases n with
  | zero =>
    rw [tprod_zero_eq_one, signedRandomToTop_one, Fin.sum_univ_zero]
  | succ m =>
    rw [signedRandomToTop_tprod_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tprod_removeNth_eq_prod_eraseIdx]

/-- Any `k`-linear endomorphism of `TensorAlgebra k L` satisfying the defining pure-tensor formula
of `signedRandomToTop k L` coincides with `signedRandomToTop k L`. -/
theorem signedRandomToTop_unique {F : TensorAlgebra k L →ₗ[k] TensorAlgebra k L}
    (hF : ∀ (n : ℕ) (u : Fin n → L),
      F (TensorAlgebra.tprod k L n u) =
        ∑ i : Fin n,
          (-1 : k) ^ (i : ℕ) •
            (TensorAlgebra.ι k (u i) *
              (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod)) :
    F = signedRandomToTop k L :=
  linearMap_ext_tprod fun n u ↦ (hF n u).trans (signedRandomToTop_tprod n u).symm

/-- General product formula for `signedRandomToTop k L`: for all `U, V : TensorAlgebra k L`,
`signedRandomToTop k L (U * V)` equals `signedRandomToTop k L U * V` plus
`secondSlotInsert (TensorAlgebra.involute U) (signedRandomToTop k L V)`. -/
theorem signedRandomToTop_mul (U V : TensorAlgebra k L) :
    signedRandomToTop k L (U * V) =
      signedRandomToTop k L U * V +
        secondSlotInsert (TensorAlgebra.involute U) (signedRandomToTop k L V) := by
  simp only [signedRandomToTop, LinearMap.comp_apply]
  rw [tensorHeadLift_mul, map_add, mulHead_rightMulTensor, mulHead_leftActTensor]

/-- Graded product formula for `signedRandomToTop k L` when the left factor `U` is homogeneous of
degree `n`. -/
theorem signedRandomToTop_mul_of_mem {n : ℕ} {U : TensorAlgebra k L}
    (hU : U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (V : TensorAlgebra k L) :
    signedRandomToTop k L (U * V) =
      signedRandomToTop k L U * V +
        (-1 : k) ^ n • secondSlotInsert U (signedRandomToTop k L V) := by
  rw [signedRandomToTop_mul, involute_apply_of_mem_pow_range_ι hU, map_smul,
    LinearMap.smul_apply]

/-- `signedRandomToTop k L` preserves every homogeneous component
`LinearMap.range (TensorAlgebra.ι k) ^ n` of `TensorAlgebra k L`. -/
theorem signedRandomToTop_mem_pow_range_ι {n : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n) :
    signedRandomToTop k L x ∈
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
    rw [signedRandomToTop_mul_of_mem hv1, signedRandomToTop_ι]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rw [pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) ha
    · have hexp : i.succ = 1 + i := Nat.add_comm i 1
      rw [hexp]
      exact secondSlotInsert_mem_pow_range_ι hv1 iha

/-- The kernel `LinearMap.ker (signedRandomToTop k L)` is a homogeneous `k`-submodule of
`TensorAlgebra k L` with respect to its canonical `ℕ`-grading. -/
theorem isHomogeneous_ker_signedRandomToTop :
    (LinearMap.ker (signedRandomToTop k L)).IsHomogeneous
      (LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ ·) :=
  isHomogeneous_ker_of_mem_pow_range_ι (signedRandomToTop k L) fun _ _ hx ↦
    signedRandomToTop_mem_pow_range_ι hx

/-- The signed interior superderivation $\partial_g : \mathrm{T}(L) \to \mathrm{T}(L)$ associated
to a linear functional `g : Module.Dual k L`. -/
noncomputable def signedInteriorDeriv (g : Module.Dual k L) :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  contractTensor g ∘ₗ tensorHeadLift (TensorAlgebra.involute (R := k) (M := L))

/-- `signedInteriorDeriv g` factors as `firstFactorContract g ∘ₗ signedRandomToTop k L`. -/
theorem signedInteriorDeriv_eq_comp (g : Module.Dual k L) :
    signedInteriorDeriv g = firstFactorContract g ∘ₗ signedRandomToTop k L := by
  rw [signedRandomToTop, ← LinearMap.comp_assoc, firstFactorContract_comp_mulHead]
  rfl

/-- Pointwise factorization of `signedInteriorDeriv g` through `firstFactorContract g` and
`signedRandomToTop k L`. -/
theorem signedInteriorDeriv_apply_eq_firstFactorContract (g : Module.Dual k L)
    (x : TensorAlgebra k L) :
    signedInteriorDeriv g x = firstFactorContract g (signedRandomToTop k L x) :=
  LinearMap.congr_fun (signedInteriorDeriv_eq_comp g) x

/-- `signedInteriorDeriv g` sends the multiplicative identity `1` to `0`. -/
@[simp]
theorem signedInteriorDeriv_one (g : Module.Dual k L) :
    signedInteriorDeriv g 1 = 0 := by
  simp [signedInteriorDeriv]

/-- `signedInteriorDeriv g` vanishes on embedded scalars `algebraMap k (TensorAlgebra k L) r`. -/
@[simp]
theorem signedInteriorDeriv_algebraMap (g : Module.Dual k L) (r : k) :
    signedInteriorDeriv g (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [signedInteriorDeriv]

/-- `signedInteriorDeriv g` sends every generator `TensorAlgebra.ι k x` to the embedded scalar
`algebraMap k (TensorAlgebra k L) (g x)`. -/
@[simp, grind =]
theorem signedInteriorDeriv_ι (g : Module.Dual k L) (x : L) :
    signedInteriorDeriv g (TensorAlgebra.ι k x) = algebraMap k (TensorAlgebra k L) (g x) := by
  rw [signedInteriorDeriv_apply_eq_firstFactorContract, signedRandomToTop_ι,
    firstFactorContract_ι]

/-- Action of `signedInteriorDeriv g` on a nonempty pure tensor word
`TensorAlgebra.tprod k L (n + 1) u` via `Fin.removeNth`. -/
theorem signedInteriorDeriv_tprod_succ (g : Module.Dual k L) (n : ℕ) (u : Fin (n + 1) → L) :
    signedInteriorDeriv g (TensorAlgebra.tprod k L (n + 1) u) =
      ∑ i : Fin (n + 1),
        ((-1 : k) ^ (i : ℕ) * g (u i)) • TensorAlgebra.tprod k L n (i.removeNth u) := by
  have h := tensorHeadLift_tprod_succ (TensorAlgebra.involute (R := k) (M := L)) (-1 : k)
    (fun v ↦ by simp) n u
  simpa [signedInteriorDeriv, map_sum, mul_smul] using congrArg (contractTensor g) h

/-- Action of `signedInteriorDeriv g` on an arbitrary pure tensor word
`TensorAlgebra.tprod k L n u` via `List.eraseIdx`. -/
theorem signedInteriorDeriv_tprod (g : Module.Dual k L) (n : ℕ) (u : Fin n → L) :
    signedInteriorDeriv g (TensorAlgebra.tprod k L n u) =
      ∑ i : Fin n,
        ((-1 : k) ^ (i : ℕ) * g (u i)) •
          (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod := by
  cases n with
  | zero =>
    rw [tprod_zero_eq_one, signedInteriorDeriv_one, Fin.sum_univ_zero]
  | succ m =>
    rw [signedInteriorDeriv_tprod_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tprod_removeNth_eq_prod_eraseIdx]

/-- Any `k`-linear endomorphism of `TensorAlgebra k L` satisfying the pure-tensor formula of
`signedInteriorDeriv g` coincides with `signedInteriorDeriv g`. -/
theorem signedInteriorDeriv_unique (g : Module.Dual k L)
    {F : TensorAlgebra k L →ₗ[k] TensorAlgebra k L}
    (hF : ∀ (n : ℕ) (u : Fin n → L),
      F (TensorAlgebra.tprod k L n u) =
        ∑ i : Fin n,
          ((-1 : k) ^ (i : ℕ) * g (u i)) •
            (((List.ofFn u).eraseIdx (i : ℕ)).map (TensorAlgebra.ι k)).prod) :
    F = signedInteriorDeriv g :=
  linearMap_ext_tprod fun n u ↦ (hF n u).trans (signedInteriorDeriv_tprod g n u).symm

/-- Skew-derivation Leibniz rule for `signedInteriorDeriv g` twisted by `TensorAlgebra.involute`
for arbitrary elements `a, b : TensorAlgebra k L`. -/
theorem signedInteriorDeriv_mul (g : Module.Dual k L) (a b : TensorAlgebra k L) :
    signedInteriorDeriv g (a * b) =
      signedInteriorDeriv g a * b + TensorAlgebra.involute a * signedInteriorDeriv g b := by
  simp only [signedInteriorDeriv, LinearMap.comp_apply]
  rw [tensorHeadLift_mul, map_add, contractTensor_rightMulTensor, contractTensor_leftActTensor]

/-- Homogeneous superderivation Leibniz rule for `signedInteriorDeriv g`: if `a` belongs to
`LinearMap.range (TensorAlgebra.ι k) ^ n`, then `signedInteriorDeriv g (a * b)` equals
`signedInteriorDeriv g a * b + (-1) ^ n • (a * signedInteriorDeriv g b)`. -/
theorem signedInteriorDeriv_mul_of_mem (g : Module.Dual k L) {n : ℕ} {a : TensorAlgebra k L}
    (ha : a ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (b : TensorAlgebra k L) :
    signedInteriorDeriv g (a * b) =
      signedInteriorDeriv g a * b + (-1 : k) ^ n • (a * signedInteriorDeriv g b) := by
  rw [signedInteriorDeriv_mul, involute_apply_of_mem_pow_range_ι ha, smul_mul_assoc]

/-- `signedInteriorDeriv g` lowers homogeneous degree by `1`: it maps
`LinearMap.range (TensorAlgebra.ι k) ^ (n + 1)` into `LinearMap.range (TensorAlgebra.ι k) ^ n`. -/
theorem signedInteriorDeriv_mem_pow_range_ι (g : Module.Dual k L) {n : ℕ} {x : TensorAlgebra k L}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ (n + 1)) :
    signedInteriorDeriv g x ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n := by
  have htx := signedRandomToTop_mem_pow_range_ι hx
  rw [signedInteriorDeriv_apply_eq_firstFactorContract]
  have hfc : ∀ {m : ℕ} {y : TensorAlgebra k L},
      y ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m →
      firstFactorContract g y ∈
        LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ (m - 1) := by
    intro m y hy
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      simp
    | add a b i _ _ iha ihb =>
      rw [map_add]
      exact add_mem iha ihb
    | mem_mul w hw i a ha _ =>
      obtain ⟨v, rfl⟩ := hw
      rw [firstFactorContract_ι_mul, Nat.succ_sub_one]
      exact Submodule.smul_mem _ _ ha
  exact hfc htx

/-- For every `g : Module.Dual k L`, `signedInteriorDeriv g` is an odd (`d = 1`) superderivation
on `(TensorAlgebra k L, tensorParityGrading k L)` in the sense of
`Superalgebra.IsSuperderivation`. -/
theorem isSuperderivation_signedInteriorDeriv (g : Module.Dual k L) :
    Superalgebra.IsSuperderivation (tensorParityGrading k L) 1 (signedInteriorDeriv g) := by
  rw [Superalgebra.isSuperderivation_iff, TauCeti.LinearMap.isHomogeneous_def]
  refine ⟨fun i x hx ↦ ?_, fun i a ha b ↦ ?_⟩
  · refine TauCeti.coarsenGrading_induction
      (motive := fun x ↦ signedInteriorDeriv g x ∈ tensorParityGrading k L (i + 1)) hx
      (fun n hn y hy ↦ ?_) (by simp) (fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz)
    cases n with
    | zero =>
      rw [pow_zero, Submodule.mem_one] at hy
      obtain ⟨r, rfl⟩ := hy
      simp
    | succ m =>
      have hm :=
        mem_tensorParityGrading_of_mem_pow_range_ι (signedInteriorDeriv_mem_pow_range_ι g hy)
      have hpar : (m : ZMod 2) = i + 1 := by
        have hn' : (m : ZMod 2) + 1 = i := by simpa [Nat.cast_add] using hn
        rw [← hn', add_assoc]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, add_zero]
      rwa [hpar] at hm
  · refine TauCeti.coarsenGrading_induction
      (motive := fun a ↦
        signedInteriorDeriv g (a * b) =
          signedInteriorDeriv g a * b + Superalgebra.koszulSign 1 i • (a * signedInteriorDeriv g b))
      ha (fun n hn a ha_n ↦ ?_)
      (by simp)
      (fun x y hx hy ↦ by
        rw [add_mul, map_add, map_add, add_mul, add_mul, smul_add, hx, hy]
        abel)
    rw [signedInteriorDeriv_mul_of_mem g ha_n]
    have hpar : i = (n : ZMod 2) := hn.symm
    rw [hpar]
    have hsign := koszulSign_natCast_smul (k := k) 1 n (a * signedInteriorDeriv g b)
    simpa using hsign.symm

/-- Every element in `LinearMap.ker (signedRandomToTop k L)` is annihilated by
`signedInteriorDeriv g` for every `g : Module.Dual k L`. -/
theorem signedInteriorDeriv_eq_zero_of_mem_ker (g : Module.Dual k L) {U : TensorAlgebra k L}
    (hU : U ∈ LinearMap.ker (signedRandomToTop k L)) :
    signedInteriorDeriv g U = 0 := by
  rw [signedInteriorDeriv_apply_eq_firstFactorContract, LinearMap.mem_ker.mp hU, map_zero]

/-- `LinearMap.ker (signedRandomToTop k L)` is contained in `LinearMap.ker (signedInteriorDeriv g)`
for every `g : Module.Dual k L`. -/
theorem ker_signedRandomToTop_le_ker_signedInteriorDeriv (g : Module.Dual k L) :
    LinearMap.ker (signedRandomToTop k L) ≤ LinearMap.ker (signedInteriorDeriv g) :=
  fun _ hU ↦ signedInteriorDeriv_eq_zero_of_mem_ker g hU

/-- The image of `LinearMap.ker (signedRandomToTop k L)` under `signedInteriorDeriv g` is `⊥`. -/
theorem map_ker_signedRandomToTop_signedInteriorDeriv (g : Module.Dual k L) :
    (LinearMap.ker (signedRandomToTop k L)).map (signedInteriorDeriv g) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr
    (ker_signedRandomToTop_le_ker_signedInteriorDeriv g))

end GeneralModule

section FreeModule

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L] [Module.Free k L]

/-- Over a free `k`-module `L`, an element `U : TensorAlgebra k L` lies in
`LinearMap.ker (signedRandomToTop k L)` if and only if `signedInteriorDeriv g U = 0` for every
`g : Module.Dual k L`. -/
theorem mem_ker_signedRandomToTop_iff {U : TensorAlgebra k L} :
    U ∈ LinearMap.ker (signedRandomToTop k L) ↔
      ∀ g : Module.Dual k L, signedInteriorDeriv g U = 0 := by
  refine ⟨fun hU g ↦ signedInteriorDeriv_eq_zero_of_mem_ker g hU, fun h ↦ ?_⟩
  rw [LinearMap.mem_ker, signedRandomToTop, LinearMap.comp_apply]
  have hz : tensorHeadLift (TensorAlgebra.involute (R := k) (M := L)) U = 0 :=
    eq_zero_of_forall_contractTensor_eq_zero h
  rw [hz, map_zero]

/-- Over a free `k`-module `L`, `LinearMap.ker (signedRandomToTop k L)` equals the intersection of
`LinearMap.ker (signedInteriorDeriv g)` over all `g : Module.Dual k L`. -/
theorem ker_signedRandomToTop_eq_iInf_ker :
    LinearMap.ker (signedRandomToTop k L) =
      ⨅ g : Module.Dual k L, LinearMap.ker (signedInteriorDeriv g) := by
  ext U
  rw [mem_ker_signedRandomToTop_iff, Submodule.mem_iInf]
  rfl

end FreeModule

end Papers.arxiv_1505_01201
