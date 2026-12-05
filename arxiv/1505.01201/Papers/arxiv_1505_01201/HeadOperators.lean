module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The signed random-to-top
   operator on tensor space (draft)", arXiv:1505.01201v2, https://arxiv.org/abs/1505.01201v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_1505_01201.Grading

/-!
# Twisted Tensor-Head Operators, First-Factor Contraction, and Second-Slot Insertion

Given a commutative ring `k` and a `k`-module `L`, this module constructs the twisted tensor-head
operator primitives on `TensorAlgebra k L` underlying both the signed and unsigned random-to-top
operators and interior (super)derivations of Darij Grinberg (`arXiv:1505.01201v2`), proved under
standard Lean axioms:

1. **Head multiplication, head decomposition, and dual contraction**: `mulHead`, `contractTensor`,
   and the `k`-linear first-factor contraction operator `firstFactorContract g` ($\mathbf{c}_g$)
   sending `TensorAlgebra.ι k v * U` to `g v • U` and vanishing on scalars.
2. **Second-slot insertion**: the `k`-bilinear operator `secondSlotInsert` ($\mathbf{i}_U$) sending
   `TensorAlgebra.ι k v * Y` to `TensorAlgebra.ι k v * U * Y` and vanishing on scalars, together
   with its degree-addition property on homogeneous components.
3. **`σ`-twisted tensor-head derivation and free-module dual separation**: `tensorHeadLift σ` from
   `TensorAlgebra k L` to `L ⊗[k] TensorAlgebra k L`, its twisted product rule and pure-tensor
   expansion, and `eq_zero_of_forall_contractTensor_eq_zero` over any free `k`-module `L`.

## Main declarations

- `Papers.arxiv_1505_01201.mulHead`, `Papers.arxiv_1505_01201.contractTensor`,
  `Papers.arxiv_1505_01201.firstFactorContract`: head multiplication, tensor contraction, and
  $\mathbf{c}_g$.
- `Papers.arxiv_1505_01201.secondSlotInsert`,
  `Papers.arxiv_1505_01201.secondSlotInsert_mem_pow_range_ι`: second-slot insertion $\mathbf{i}_U$
  and degree additivity.
- `Papers.arxiv_1505_01201.rightMulTensor`, `Papers.arxiv_1505_01201.leftActTensor`,
  `Papers.arxiv_1505_01201.tensorHeadLift`,
  `Papers.arxiv_1505_01201.eq_zero_of_forall_contractTensor_eq_zero`: `σ`-twisted tensor-head
  derivation and free-module dual separation.

## Source correspondence

- `arXiv:1505.01201v2` (`main.tex`):
  - Proof of Proposition 3.3 and Eq. (2) (lines 512–597):
    `firstFactorContract`, `firstFactorContract_ι_mul`,
    `eq_zero_of_forall_contractTensor_eq_zero`.
  - Proof of Proposition 4.4(b) and Eq. (3) (lines 709–730):
    `secondSlotInsert`, `secondSlotInsert_ι_mul`, `secondSlotInsert_mem_pow_range_ι`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1505_01201

section HeadEngine

variable {k L : Type*} [CommRing k] [AddCommGroup L] [Module k L]

/-- Left multiplication of `L` onto `TensorAlgebra k L`, sending `v ⊗ₜ y` to `ι k v * y`. -/
def mulHead : L ⊗[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  TensorProduct.lift
    { toFun v := LinearMap.mulLeft k (TensorAlgebra.ι k v)
      map_add' u v := by ext y; simp [add_mul]
      map_smul' r v := by ext y; simp }

@[simp, grind =]
theorem mulHead_tmul (v : L) (y : TensorAlgebra k L) :
    mulHead (v ⊗ₜ[k] y) = TensorAlgebra.ι k v * y := by
  simp [mulHead]

private def reconstructHead : k × (L ⊗[k] TensorAlgebra k L) →ₗ[k] TensorAlgebra k L :=
  (Algebra.linearMap k (TensorAlgebra k L)).comp (LinearMap.fst k k _) +
    mulHead.comp (LinearMap.snd k k _)

@[simp]
private theorem reconstructHead_apply (r : k) (z : L ⊗[k] TensorAlgebra k L) :
    reconstructHead (r, z) = algebraMap k (TensorAlgebra k L) r + mulHead z :=
  rfl

private def headStep : L →ₗ[k] Module.End k (k × (L ⊗[k] TensorAlgebra k L)) where
  toFun v :=
    (LinearMap.inr k k (L ⊗[k] TensorAlgebra k L)).comp
      ((TensorProduct.mk k L (TensorAlgebra k L) v).comp reconstructHead)
  map_add' u v := by
    apply LinearMap.ext
    rintro ⟨r, z⟩
    ext <;> simp
  map_smul' c v := by
    apply LinearMap.ext
    rintro ⟨r, z⟩
    ext <;> simp [TensorProduct.smul_tmul']

private noncomputable def headLift :
    TensorAlgebra k L →ₐ[k] Module.End k (k × (L ⊗[k] TensorAlgebra k L)) :=
  TensorAlgebra.lift k headStep

private theorem reconstructHead_headLift (x : TensorAlgebra k L) :
    ∀ p : k × (L ⊗[k] TensorAlgebra k L),
      reconstructHead (headLift x p) = x * reconstructHead p := by
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
    intro p
    simp [headLift, AlgHom.commutes, Module.algebraMap_end_apply, Algebra.smul_def]
  | ι v =>
    rintro ⟨r, z⟩
    simp [headLift, headStep]
  | mul a b iha ihb =>
    intro p
    rw [map_mul, mul_apply_eq_comp, iha, ihb, mul_assoc]
  | add a b iha ihb =>
    intro p
    rw [map_add, LinearMap.add_apply, map_add, iha, ihb, add_mul]

private noncomputable def decompHead : TensorAlgebra k L →ₗ[k] L ⊗[k] TensorAlgebra k L where
  toFun x := (headLift x (1, 0)).2
  map_add' x y := by simp
  map_smul' r x := by simp

@[simp]
private theorem decompHead_one :
    decompHead (1 : TensorAlgebra k L) = 0 := by
  simp [decompHead]

@[simp]
private theorem decompHead_algebraMap (r : k) :
    decompHead (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [decompHead, headLift, AlgHom.commutes, Module.algebraMap_end_apply]

@[simp]
private theorem decompHead_ι_mul (v : L) (y : TensorAlgebra k L) :
    decompHead (TensorAlgebra.ι k v * y) = v ⊗ₜ[k] y := by
  have hy := reconstructHead_headLift y (1, 0)
  simp only [reconstructHead_apply, map_one, map_zero, add_zero, mul_one] at hy
  change (headLift (TensorAlgebra.ι k v * y) (1, 0)).2 = v ⊗ₜ[k] y
  rw [map_mul, mul_apply_eq_comp]
  have hstep : headLift (TensorAlgebra.ι k v) = headStep v := by
    simp [headLift]
  rw [hstep]
  change v ⊗ₜ[k] reconstructHead (headLift y (1, 0)) = v ⊗ₜ[k] y
  rw [hy]

private theorem decompHead_comp_mulHead :
    decompHead ∘ₗ (mulHead : L ⊗[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro v y
  simp

/-- Contraction of the first tensor factor in `L ⊗[k] TensorAlgebra k L` by
`g : Module.Dual k L`. -/
def contractTensor (g : Module.Dual k L) :
    L ⊗[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  TensorProduct.lift
    { toFun v := LinearMap.lsmul k (TensorAlgebra k L) (g v)
      map_add' u v := by ext y; simp
      map_smul' r v := by ext y; simp [mul_smul] }

@[simp, grind =]
theorem contractTensor_tmul (g : Module.Dual k L) (v : L) (y : TensorAlgebra k L) :
    contractTensor g (v ⊗ₜ[k] y) = g v • y := by
  simp [contractTensor]

/-- The `k`-linear first-factor contraction operator $\mathbf{c}_g$ associated to a linear form
`g : Module.Dual k L`, vanishing on scalars and sending `TensorAlgebra.ι k v * U` to `g v • U`. -/
noncomputable def firstFactorContract (g : Module.Dual k L) :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  contractTensor g ∘ₗ decompHead

/-- `firstFactorContract g` sends the multiplicative identity `1` to `0`. -/
@[simp]
theorem firstFactorContract_one (g : Module.Dual k L) :
    firstFactorContract g 1 = 0 := by
  simp [firstFactorContract]

/-- `firstFactorContract g` vanishes on embedded scalars `algebraMap k (TensorAlgebra k L) r`. -/
@[simp]
theorem firstFactorContract_algebraMap (g : Module.Dual k L) (r : k) :
    firstFactorContract g (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [firstFactorContract]

/-- `firstFactorContract g` contracts the leading generator factor `TensorAlgebra.ι k v` of
`TensorAlgebra.ι k v * U` via `g v`. -/
@[simp, grind =]
theorem firstFactorContract_ι_mul (g : Module.Dual k L) (v : L) (U : TensorAlgebra k L) :
    firstFactorContract g (TensorAlgebra.ι k v * U) = g v • U := by
  simp [firstFactorContract]

/-- `firstFactorContract g` sends a single generator `TensorAlgebra.ι k v` to the embedded scalar
`algebraMap k (TensorAlgebra k L) (g v)`. -/
@[simp, grind =]
theorem firstFactorContract_ι (g : Module.Dual k L) (v : L) :
    firstFactorContract g (TensorAlgebra.ι k v) = algebraMap k (TensorAlgebra k L) (g v) := by
  simpa [Algebra.algebraMap_eq_smul_one] using firstFactorContract_ι_mul g v 1

/-- On a nonempty pure tensor word `TensorAlgebra.tprod k L (n + 1) u`, `firstFactorContract g`
evaluates `g` on the initial factor `u 0` and retains the tail word. -/
theorem firstFactorContract_tprod_succ (g : Module.Dual k L) (n : ℕ) (u : Fin (n + 1) → L) :
    firstFactorContract g (TensorAlgebra.tprod k L (n + 1) u) =
      g (u 0) • TensorAlgebra.tprod k L n (Fin.tail u) := by
  rw [tprod_succ_eq_ι_mul, firstFactorContract_ι_mul]

/-- Composing `firstFactorContract g` with `mulHead` recovers `contractTensor g`. -/
theorem firstFactorContract_comp_mulHead (g : Module.Dual k L) :
    firstFactorContract g ∘ₗ mulHead = contractTensor g := by
  rw [firstFactorContract, LinearMap.comp_assoc, decompHead_comp_mulHead, LinearMap.comp_id]

private def insertHeadMap (U : TensorAlgebra k L) :
    L ⊗[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L :=
  TensorProduct.lift
    { toFun v := LinearMap.mulLeft k (TensorAlgebra.ι k v * U)
      map_add' v₁ v₂ := by ext y; simp [add_mul, mul_assoc]
      map_smul' r v := by ext y; simp [mul_assoc] }

@[simp]
private theorem insertHeadMap_tmul (U : TensorAlgebra k L) (v : L) (y : TensorAlgebra k L) :
    insertHeadMap U (v ⊗ₜ[k] y) = TensorAlgebra.ι k v * U * y := by
  simp [insertHeadMap, mul_assoc]

/-- The `k`-bilinear second-slot insertion operator $\mathbf{i}_U$: for each `U`,
`secondSlotInsert U` vanishes on scalars and sends `TensorAlgebra.ι k v * Y` to
`TensorAlgebra.ι k v * U * Y`. -/
noncomputable def secondSlotInsert :
    TensorAlgebra k L →ₗ[k] TensorAlgebra k L →ₗ[k] TensorAlgebra k L where
  toFun U := insertHeadMap U ∘ₗ decompHead
  map_add' U₁ U₂ := by
    have hl : (insertHeadMap (U₁ + U₂) : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        insertHeadMap U₁ + insertHeadMap U₂ := by
      apply TensorProduct.ext'
      intro v y
      simp [mul_add, add_mul]
    rw [hl, LinearMap.add_comp]
  map_smul' r U := by
    have hl : (insertHeadMap (r • U) : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        r • insertHeadMap U := by
      apply TensorProduct.ext'
      intro v y
      rw [insertHeadMap_tmul, LinearMap.smul_apply, insertHeadMap_tmul, mul_smul_comm,
        smul_mul_assoc]
    simp only [RingHom.id_apply, hl, LinearMap.smul_comp]

/-- `secondSlotInsert U` sends `1` to `0`. -/
@[simp]
theorem secondSlotInsert_one (U : TensorAlgebra k L) :
    secondSlotInsert U 1 = 0 := by
  simp [secondSlotInsert]

/-- `secondSlotInsert U` vanishes on embedded scalars `algebraMap k (TensorAlgebra k L) r`. -/
@[simp]
theorem secondSlotInsert_algebraMap (U : TensorAlgebra k L) (r : k) :
    secondSlotInsert U (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [secondSlotInsert]

/-- `secondSlotInsert U` inserts `U` immediately after the first generator factor of
`TensorAlgebra.ι k v * Y`. -/
@[simp, grind =]
theorem secondSlotInsert_ι_mul (U : TensorAlgebra k L) (v : L) (Y : TensorAlgebra k L) :
    secondSlotInsert U (TensorAlgebra.ι k v * Y) = TensorAlgebra.ι k v * U * Y := by
  simp [secondSlotInsert]

/-- `secondSlotInsert U` sends a single generator `TensorAlgebra.ι k v` to
`TensorAlgebra.ι k v * U`. -/
@[simp, grind =]
theorem secondSlotInsert_ι (U : TensorAlgebra k L) (v : L) :
    secondSlotInsert U (TensorAlgebra.ι k v) = TensorAlgebra.ι k v * U := by
  simpa using secondSlotInsert_ι_mul U v 1

/-- On a nonempty pure tensor word `TensorAlgebra.tprod k L (n + 1) v`, `secondSlotInsert U`
places `U` between `v 0` and the tail word. -/
theorem secondSlotInsert_tprod_succ (U : TensorAlgebra k L) (n : ℕ) (v : Fin (n + 1) → L) :
    secondSlotInsert U (TensorAlgebra.tprod k L (n + 1) v) =
      TensorAlgebra.ι k (v 0) * U * TensorAlgebra.tprod k L n (Fin.tail v) := by
  rw [tprod_succ_eq_ι_mul, secondSlotInsert_ι_mul]

/-- `secondSlotInsert` adds homogeneous degrees: if `U` has degree `n` and `Y` has degree `m`,
then `secondSlotInsert U Y` belongs to `LinearMap.range (TensorAlgebra.ι k) ^ (n + m)`. -/
theorem secondSlotInsert_mem_pow_range_ι {n m : ℕ} {U Y : TensorAlgebra k L}
    (hU : U ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ n)
    (hY : Y ∈ LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ m) :
    secondSlotInsert U Y ∈
      LinearMap.range (TensorAlgebra.ι k : L →ₗ[k] TensorAlgebra k L) ^ (n + m) := by
  induction hY using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp
  | add a b i _ _ iha ihb =>
    rw [map_add]
    exact add_mem iha ihb
  | mem_mul w hw i y hy _ =>
    obtain ⟨v, rfl⟩ := hw
    rw [secondSlotInsert_ι_mul, mul_assoc]
    have hexp : n + (i + 1) = (n + i) + 1 := by omega
    rw [hexp, pow_succ', pow_add]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) (Submodule.mul_mem_mul hU hy)

/-- Right multiplication on the second factor of `L ⊗[k] TensorAlgebra k L`. -/
def rightMulTensor (b : TensorAlgebra k L) :
    L ⊗[k] TensorAlgebra k L →ₗ[k] L ⊗[k] TensorAlgebra k L :=
  LinearMap.lTensor L (LinearMap.mulRight k b)

@[simp]
theorem rightMulTensor_tmul (b : TensorAlgebra k L) (v : L) (y : TensorAlgebra k L) :
    rightMulTensor b (v ⊗ₜ[k] y) = v ⊗ₜ[k] (y * b) := by
  simp [rightMulTensor]

@[simp]
private theorem rightMulTensor_one (z : L ⊗[k] TensorAlgebra k L) :
    rightMulTensor 1 z = z := by
  have h : (rightMulTensor 1 : L ⊗[k] TensorAlgebra k L →ₗ[k] _) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v y
    simp
  exact LinearMap.congr_fun h z

private theorem rightMulTensor_mul (a b : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    rightMulTensor (a * b) z = rightMulTensor b (rightMulTensor a z) := by
  have h :
      (rightMulTensor (a * b) : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        rightMulTensor b ∘ₗ rightMulTensor a := by
    apply TensorProduct.ext'
    intro v y
    simp [mul_assoc]
  exact LinearMap.congr_fun h z

/-- Left `σ`-twisted multiplication on the second factor of `L ⊗[k] TensorAlgebra k L`. -/
def leftActTensor (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) (a : TensorAlgebra k L) :
    L ⊗[k] TensorAlgebra k L →ₗ[k] L ⊗[k] TensorAlgebra k L :=
  LinearMap.lTensor L (LinearMap.mulLeft k (σ a))

@[simp]
theorem leftActTensor_tmul (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (a : TensorAlgebra k L) (v : L) (y : TensorAlgebra k L) :
    leftActTensor σ a (v ⊗ₜ[k] y) = v ⊗ₜ[k] (σ a * y) := by
  simp [leftActTensor]

private theorem leftActTensor_algebraMap (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (r : k) (z : L ⊗[k] TensorAlgebra k L) :
    leftActTensor σ (algebraMap k (TensorAlgebra k L) r) z = r • z := by
  have h :
      (leftActTensor σ (algebraMap k (TensorAlgebra k L) r) :
        L ⊗[k] TensorAlgebra k L →ₗ[k] _) = r • LinearMap.id := by
    apply TensorProduct.ext'
    intro v y
    simp only [leftActTensor_tmul, AlgHom.commutes, ← Algebra.smul_def,
      TensorProduct.tmul_smul, LinearMap.smul_apply, LinearMap.id_apply]
  exact LinearMap.congr_fun h z

private theorem leftActTensor_add (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (a b : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    leftActTensor σ (a + b) z = leftActTensor σ a z + leftActTensor σ b z := by
  have h :
      (leftActTensor σ (a + b) : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        leftActTensor σ a + leftActTensor σ b := by
    apply TensorProduct.ext'
    intro v y
    simp [add_mul, TensorProduct.tmul_add]
  exact LinearMap.congr_fun h z

private theorem leftActTensor_smul (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (r : k) (a : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    leftActTensor σ (r • a) z = r • leftActTensor σ a z := by
  have h :
      (leftActTensor σ (r • a) : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        r • leftActTensor σ a := by
    apply TensorProduct.ext'
    intro v y
    simp [TensorProduct.tmul_smul]
  exact LinearMap.congr_fun h z

private theorem leftActTensor_mul (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (a b : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    leftActTensor σ (a * b) z = leftActTensor σ a (leftActTensor σ b z) := by
  have h :
      (leftActTensor σ (a * b) : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        leftActTensor σ a ∘ₗ leftActTensor σ b := by
    apply TensorProduct.ext'
    intro v y
    simp [mul_assoc]
  exact LinearMap.congr_fun h z

private theorem leftActTensor_rightMulTensor (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (a b : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    leftActTensor σ a (rightMulTensor b z) = rightMulTensor b (leftActTensor σ a z) := by
  have h :
      (leftActTensor σ a ∘ₗ rightMulTensor b : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        rightMulTensor b ∘ₗ leftActTensor σ a := by
    apply TensorProduct.ext'
    intro v y
    simp [mul_assoc]
  exact LinearMap.congr_fun h z

private def stepToTensor (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) :
    L →ₗ[k] Module.End k (TensorAlgebra k L × (L ⊗[k] TensorAlgebra k L)) where
  toFun v :=
    { toFun p := (TensorAlgebra.ι k v * p.1,
        v ⊗ₜ[k] p.1 + leftActTensor σ (TensorAlgebra.ι k v) p.2)
      map_add' p q := by
        ext <;> simp [mul_add, TensorProduct.tmul_add]
        abel
      map_smul' r p := by
        ext <;> simp [TensorProduct.tmul_smul, smul_add] }
  map_add' u v := by
    apply LinearMap.ext
    rintro ⟨a, z⟩
    ext
    · simp [add_mul]
    · change (u + v) ⊗ₜ[k] a + leftActTensor σ (TensorAlgebra.ι k (u + v)) z =
        (u ⊗ₜ[k] a + leftActTensor σ (TensorAlgebra.ι k u) z) +
          (v ⊗ₜ[k] a + leftActTensor σ (TensorAlgebra.ι k v) z)
      rw [map_add, TensorProduct.add_tmul, leftActTensor_add]
      abel
  map_smul' r v := by
    apply LinearMap.ext
    rintro ⟨a, z⟩
    ext
    · simp
    · change (r • v) ⊗ₜ[k] a + leftActTensor σ (TensorAlgebra.ι k (r • v)) z =
        r • (v ⊗ₜ[k] a + leftActTensor σ (TensorAlgebra.ι k v) z)
      rw [map_smul, leftActTensor_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        smul_add]

private noncomputable def liftToTensorEnd (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) :
    TensorAlgebra k L →ₐ[k] Module.End k (TensorAlgebra k L × (L ⊗[k] TensorAlgebra k L)) :=
  TensorAlgebra.lift k (stepToTensor σ)

/-- The `σ`-twisted tensor-head derivation `tensorHeadLift σ` from `TensorAlgebra k L` to
`L ⊗[k] TensorAlgebra k L`, extracting each tensor factor into the leading `L`-slot with left
prefix twisted by `σ`. -/
noncomputable def tensorHeadLift (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) :
    TensorAlgebra k L →ₗ[k] L ⊗[k] TensorAlgebra k L where
  toFun x := (liftToTensorEnd σ x (1, 0)).2
  map_add' x y := by simp
  map_smul' r x := by simp

private theorem liftToTensorEnd_apply (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (x a : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    liftToTensorEnd σ x (a, z) =
      (x * a, rightMulTensor a (tensorHeadLift σ x) + leftActTensor σ x z) := by
  induction x using TensorAlgebra.induction generalizing a z with
  | algebraMap r =>
    have h0 : tensorHeadLift σ (algebraMap k (TensorAlgebra k L) r) = 0 := by
      simp [tensorHeadLift, liftToTensorEnd, AlgHom.commutes, Module.algebraMap_end_apply]
    rw [h0, map_zero, zero_add, leftActTensor_algebraMap]
    simp [liftToTensorEnd, AlgHom.commutes, Module.algebraMap_end_apply, Algebra.smul_def]
  | ι v =>
    have hv : tensorHeadLift σ (TensorAlgebra.ι k v) = v ⊗ₜ[k] 1 := by
      simp [tensorHeadLift, liftToTensorEnd, stepToTensor]
    rw [hv]
    simp [liftToTensorEnd, stepToTensor]
  | mul x₁ x₂ ih₁ ih₂ =>
    have hm :
        tensorHeadLift σ (x₁ * x₂) =
          rightMulTensor x₂ (tensorHeadLift σ x₁) +
            leftActTensor σ x₁ (tensorHeadLift σ x₂) := by
      change (liftToTensorEnd σ (x₁ * x₂) (1, 0)).2 = _
      rw [map_mul, mul_apply_eq_comp, ih₂, mul_one, map_zero, add_zero, rightMulTensor_one, ih₁]
    rw [map_mul, mul_apply_eq_comp, ih₂, ih₁, hm, mul_assoc, map_add, rightMulTensor_mul,
      map_add, leftActTensor_rightMulTensor, leftActTensor_mul, add_assoc]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, map_add, map_add, leftActTensor_add]
    ext
    · simp [add_mul]
    · simp only [Prod.snd_add]
      abel

@[simp]
theorem tensorHeadLift_one (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) :
    tensorHeadLift σ 1 = 0 := by
  simp [tensorHeadLift]

@[simp]
theorem tensorHeadLift_algebraMap (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) (r : k) :
    tensorHeadLift σ (algebraMap k (TensorAlgebra k L) r) = 0 := by
  simp [tensorHeadLift, liftToTensorEnd, AlgHom.commutes, Module.algebraMap_end_apply]

@[simp]
theorem tensorHeadLift_ι (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) (v : L) :
    tensorHeadLift σ (TensorAlgebra.ι k v) = v ⊗ₜ[k] 1 := by
  simp [tensorHeadLift, liftToTensorEnd, stepToTensor]

/-- Twisted derivation product rule for `tensorHeadLift σ`. -/
theorem tensorHeadLift_mul (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (x y : TensorAlgebra k L) :
    tensorHeadLift σ (x * y) =
      rightMulTensor y (tensorHeadLift σ x) + leftActTensor σ x (tensorHeadLift σ y) := by
  have h := congrArg Prod.snd (liftToTensorEnd_apply σ x y (tensorHeadLift σ y))
  have hy := liftToTensorEnd_apply σ y 1 0
  simp only [mul_one, map_zero, add_zero, rightMulTensor_one] at hy
  change (liftToTensorEnd σ (x * y) (1, 0)).2 = _
  rw [map_mul, mul_apply_eq_comp, hy]
  exact h

/-- Explicit pure-tensor formula for `tensorHeadLift σ` when `σ (ι k v) = ε • ι k v`. -/
theorem tensorHeadLift_tprod_succ (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) (ε : k)
    (hσ : ∀ v : L, σ (TensorAlgebra.ι k v) = ε • TensorAlgebra.ι k v) :
    ∀ (n : ℕ) (u : Fin (n + 1) → L),
      tensorHeadLift σ (TensorAlgebra.tprod k L (n + 1) u) =
        ∑ i : Fin (n + 1),
          ε ^ (i : ℕ) • (u i ⊗ₜ[k] TensorAlgebra.tprod k L n (i.removeNth u))
  | 0, u => by
    rw [tprod_succ_eq_ι_mul, tprod_zero_eq_one, mul_one, tensorHeadLift_ι, Fin.sum_univ_one]
    simp
  | n + 1, u => by
    rw [tprod_succ_eq_ι_mul, tensorHeadLift_mul, tensorHeadLift_ι, rightMulTensor_tmul, one_mul,
      tensorHeadLift_tprod_succ σ ε hσ n (Fin.tail u), map_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, leftActTensor_tmul, hσ, smul_mul_assoc, TensorProduct.tmul_smul, smul_smul,
        ← pow_succ, Fin.val_succ, removeNth_succ_eq_cons]
      have hcons :
          TensorAlgebra.tprod k L (n + 1) (Fin.cons (u 0) (j.removeNth (Fin.tail u))) =
            TensorAlgebra.ι k (u 0) * TensorAlgebra.tprod k L n (j.removeNth (Fin.tail u)) := by
        rw [tprod_succ_eq_ι_mul, Fin.cons_zero, Fin.tail_cons]
      rw [hcons]
      rfl

/-- Right-multiplication compatibility of `contractTensor g` with `rightMulTensor b`. -/
theorem contractTensor_rightMulTensor (g : Module.Dual k L) (b : TensorAlgebra k L)
    (z : L ⊗[k] TensorAlgebra k L) :
    contractTensor g (rightMulTensor b z) = contractTensor g z * b := by
  have h :
      (contractTensor g ∘ₗ rightMulTensor b : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        LinearMap.mulRight k b ∘ₗ contractTensor g := by
    apply TensorProduct.ext'
    intro v y
    simp
  exact LinearMap.congr_fun h z

/-- Left-action compatibility of `contractTensor g` with `leftActTensor σ a`. -/
theorem contractTensor_leftActTensor (g : Module.Dual k L)
    (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L) (a : TensorAlgebra k L)
    (z : L ⊗[k] TensorAlgebra k L) :
    contractTensor g (leftActTensor σ a z) = σ a * contractTensor g z := by
  have h :
      (contractTensor g ∘ₗ leftActTensor σ a : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        LinearMap.mulLeft k (σ a) ∘ₗ contractTensor g := by
    apply TensorProduct.ext'
    intro v y
    simp
  exact LinearMap.congr_fun h z

/-- Right-multiplication compatibility of `mulHead` with `rightMulTensor V`. -/
theorem mulHead_rightMulTensor (V : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    mulHead (rightMulTensor V z) = mulHead z * V := by
  have h :
      (mulHead ∘ₗ rightMulTensor V : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        LinearMap.mulRight k V ∘ₗ mulHead := by
    apply TensorProduct.ext'
    intro v y
    simp [mul_assoc]
  exact LinearMap.congr_fun h z

/-- Left-action compatibility of `mulHead` with `leftActTensor σ U` via `secondSlotInsert`. -/
theorem mulHead_leftActTensor (σ : TensorAlgebra k L →ₐ[k] TensorAlgebra k L)
    (U : TensorAlgebra k L) (z : L ⊗[k] TensorAlgebra k L) :
    mulHead (leftActTensor σ U z) = secondSlotInsert (σ U) (mulHead z) := by
  have h :
      (mulHead ∘ₗ leftActTensor σ U : L ⊗[k] TensorAlgebra k L →ₗ[k] _) =
        secondSlotInsert (σ U) ∘ₗ mulHead := by
    apply TensorProduct.ext'
    intro v y
    simp [mul_assoc]
  exact LinearMap.congr_fun h z

/-- Over a free `k`-module `L`, an element of `L ⊗[k] TensorAlgebra k L` vanishes whenever its
first-factor contraction by every `g : Module.Dual k L` vanishes. -/
theorem eq_zero_of_forall_contractTensor_eq_zero [Module.Free k L]
    {z : L ⊗[k] TensorAlgebra k L}
    (hz : ∀ g : Module.Dual k L, contractTensor g z = 0) :
    z = 0 := by
  classical
  let b := Module.Free.chooseBasis k L
  have hexp :
      ∃ (s : Finset (Module.Free.ChooseBasisIndex k L))
        (c : Module.Free.ChooseBasisIndex k L → TensorAlgebra k L),
        z = ∑ i ∈ s, b i ⊗ₜ[k] c i := by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro v y
      refine ⟨(b.repr v).support, fun i ↦ b.repr v i • y, ?_⟩
      have hv : ∑ i ∈ (b.repr v).support, b.repr v i • b i = v := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
      calc
        v ⊗ₜ[k] y = (∑ i ∈ (b.repr v).support, b.repr v i • b i) ⊗ₜ[k] y := by
          rw [hv]
        _ = ∑ i ∈ (b.repr v).support, b i ⊗ₜ[k] (b.repr v i • y) := by
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.smul_tmul]
    · rintro z₁ z₂ ⟨s₁, c₁, rfl⟩ ⟨s₂, c₂, rfl⟩
      refine ⟨s₁ ∪ s₂,
        fun i ↦ (if i ∈ s₁ then c₁ i else 0) + (if i ∈ s₂ then c₂ i else 0), ?_⟩
      simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib]
      congr 1
      · calc
          ∑ i ∈ s₁, b i ⊗ₜ[k] c₁ i =
              ∑ i ∈ s₁ ∪ s₂, if i ∈ s₁ then b i ⊗ₜ[k] c₁ i else 0 := by
            rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
          _ = ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[k] (if i ∈ s₁ then c₁ i else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
      · calc
          ∑ i ∈ s₂, b i ⊗ₜ[k] c₂ i =
              ∑ i ∈ s₁ ∪ s₂, if i ∈ s₂ then b i ⊗ₜ[k] c₂ i else 0 := by
            rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
          _ = ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[k] (if i ∈ s₂ then c₂ i else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
  obtain ⟨s, c, rfl⟩ := hexp
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hcj : c j = 0 := by
    have h0 := hz (b.coord j)
    rw [map_sum] at h0
    have hsum :
        ∑ i ∈ s, contractTensor (b.coord j) (b i ⊗ₜ[k] c i) = c j := by
      calc
        ∑ i ∈ s, contractTensor (b.coord j) (b i ⊗ₜ[k] c i) =
            ∑ i ∈ s, (b.coord j (b i)) • c i := by
          refine Finset.sum_congr rfl fun i _ ↦ contractTensor_tmul _ _ _
        _ = ∑ i ∈ s, if i = j then c i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
          split_ifs <;> simp
        _ = c j := by
          rw [Finset.sum_ite_eq' s j c, ite_eq_left_iff.mpr fun hnj ↦ (hnj hj).elim]
    exact hsum.symm.trans h0
  rw [hcj, TensorProduct.tmul_zero]

end HeadEngine

end Papers.arxiv_1505_01201
