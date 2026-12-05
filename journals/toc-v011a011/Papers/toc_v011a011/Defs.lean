module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Landsberg and Giorgio Ottaviani,
   "New Lower Bounds for the Border Rank of Matrix Multiplication", toc-v011a011, DOI:
   https://doi.org/10.4086/toc.2015.v011a011. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Core definitions for tensor rank, border rank, and Koszul flattenings

This module defines the fundamental objects used throughout the formalization of
J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the Border Rank of Matrix
Multiplication* (Theory of Computing, 2015, `doi:10.4086/toc.2015.v011a011`):

## Main definitions

* `Papers.toc_v011a011.pureTensor`: pure 3-tensors `(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c` in
  `A ⊗[ℂ] B ⊗[ℂ] C`.
* `Papers.toc_v011a011.HasTensorRankLe` and `Papers.toc_v011a011.tensorRank`:
  tensor rank $\mathbf{R}(T)$ of a 3-tensor over `ℂ`.
* `Papers.toc_v011a011.WeakTendsto`, `Papers.toc_v011a011.HasBorderRankLe`, and
  `Papers.toc_v011a011.borderRank`: coordinate-free border rank $\underline{\mathbf{R}}(T)$
  over `ℂ`, shown equivalent to sequential limits and topological closure in any Hausdorff
  topological vector space topology on `A ⊗[ℂ] B ⊗[ℂ] C`.
* `Papers.toc_v011a011.tensorToBilin`: identification of `A ⊗[ℂ] B ⊗[ℂ] C` with bilinear maps
  `A* × B* → C`.
* `Papers.toc_v011a011.flatteningA`, `flatteningB`, `flatteningC`: naive flattenings.
* `Papers.toc_v011a011.wedgeRight` and `Papers.toc_v011a011.koszulFlattening`:
  the Koszul flattening $T_A^{\wedge p} : B^* \otimes \Lambda^p A \to \Lambda^{p+1} A \otimes C$.
* `Papers.toc_v011a011.ofCslibTensor`, `toCslibTensor`, `cslibTensorEquiv`, and
  `Papers.toc_v011a011.matrixMulTensor`: bridges to `Cslib.Tensor ℂ X Y Z`,
  `Cslib.Tensor.Rank`, `Cslib.Tensor.IsDegen`, and `Cslib.Tensor.mm m n l`.
-/

public section

open scoped TensorProduct Topology
open Filter

namespace Papers.toc_v011a011

section BasicTensor

variable {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B']
  [AddCommGroup C'] [Module ℂ C']

/-- A pure (decomposable) 3-tensor `a ⊗ b ⊗ c` in `(A ⊗[ℂ] B) ⊗[ℂ] C`. -/
abbrev pureTensor (a : A) (b : B) (c : C) : A ⊗[ℂ] B ⊗[ℂ] C :=
  (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c

@[simp]
theorem pureTensor_zero_left (b : B) (c : C) : pureTensor (0 : A) b c = 0 := by
  simp [pureTensor]

@[simp]
theorem pureTensor_zero_mid (a : A) (c : C) : pureTensor a (0 : B) c = 0 := by
  simp [pureTensor]

theorem pureTensor_zero_right (a : A) (b : B) : pureTensor a b (0 : C) = 0 := by
  simp [pureTensor]

theorem pureTensor_smul_left (z : ℂ) (a : A) (b : B) (c : C) :
    pureTensor (z • a) b c = z • pureTensor a b c := by
  simp [pureTensor, TensorProduct.smul_tmul']

theorem pureTensor_smul_mid (z : ℂ) (a : A) (b : B) (c : C) :
    pureTensor a (z • b) c = z • pureTensor a b c := by
  simp [pureTensor, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem pureTensor_smul_right (z : ℂ) (a : A) (b : B) (c : C) :
    pureTensor a b (z • c) = z • pureTensor a b c := by
  simp [pureTensor]

theorem pureTensor_add_left (a₁ a₂ : A) (b : B) (c : C) :
    pureTensor (a₁ + a₂) b c = pureTensor a₁ b c + pureTensor a₂ b c := by
  simp [pureTensor, TensorProduct.add_tmul]

theorem pureTensor_add_mid (a : A) (b₁ b₂ : B) (c : C) :
    pureTensor a (b₁ + b₂) c = pureTensor a b₁ c + pureTensor a b₂ c := by
  simp [pureTensor, TensorProduct.tmul_add, TensorProduct.add_tmul]

theorem pureTensor_add_right (a : A) (b : B) (c₁ c₂ : C) :
    pureTensor a b (c₁ + c₂) = pureTensor a b c₁ + pureTensor a b c₂ := by
  simp [pureTensor, TensorProduct.tmul_add]

/-- Linear map on the first tensor factor `A → A'`. -/
noncomputable def mapA (f : A →ₗ[ℂ] A') : (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ] (A' ⊗[ℂ] B ⊗[ℂ] C) :=
  (f.rTensor B).rTensor C

/-- Linear map on the second tensor factor `B → B'`. -/
noncomputable def mapB (g : B →ₗ[ℂ] B') : (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ] (A ⊗[ℂ] B' ⊗[ℂ] C) :=
  (g.lTensor A).rTensor C

/-- Linear map on the third tensor factor `C → C'`. -/
noncomputable def mapC (h : C →ₗ[ℂ] C') : (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ] (A ⊗[ℂ] B ⊗[ℂ] C') :=
  h.lTensor (A ⊗[ℂ] B)

@[simp]
theorem mapA_pureTensor (f : A →ₗ[ℂ] A') (a : A) (b : B) (c : C) :
    mapA f (pureTensor a b c) = pureTensor (f a) b c := by
  simp [mapA, pureTensor]

@[simp]
theorem mapB_pureTensor (g : B →ₗ[ℂ] B') (a : A) (b : B) (c : C) :
    mapB g (pureTensor a b c) = pureTensor a (g b) c := by
  simp [mapB, pureTensor]

@[simp]
theorem mapC_pureTensor (h : C →ₗ[ℂ] C') (a : A) (b : B) (c : C) :
    mapC h (pureTensor a b c) = pureTensor a b (h c) := by
  simp [mapC, pureTensor]

/-- Tensor rank at most `r`: `T` is a sum of `r` pure tensors `a i ⊗ b i ⊗ c i`. -/
@[expose] def HasTensorRankLe (r : ℕ) (T : A ⊗[ℂ] B ⊗[ℂ] C) : Prop :=
  ∃ (a : Fin r → A) (b : Fin r → B) (c : Fin r → C), T = ∑ i, pureTensor (a i) (b i) (c i)

/-- The tensor rank $\mathbf{R}(T)$ of a 3-tensor over `ℂ`. -/
noncomputable def tensorRank (T : A ⊗[ℂ] B ⊗[ℂ] C) : ℕ :=
  sInf {r : ℕ | HasTensorRankLe r T}

/-- A 3-tensor has rank at most `0` if and only if it is zero. -/
@[simp]
theorem hasTensorRankLe_zero_iff {T : A ⊗[ℂ] B ⊗[ℂ] C} : HasTensorRankLe 0 T ↔ T = 0 := by
  constructor
  · rintro ⟨a, b, c, rfl⟩; simp
  · rintro rfl; exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩

/-- Monotonicity of `HasTensorRankLe` in the rank bound. -/
theorem HasTensorRankLe.mono {r r' : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasTensorRankLe r T) (hrr' : r ≤ r') : HasTensorRankLe r' T := by
  classical
  obtain ⟨a, b, c, rfl⟩ := h
  refine ⟨fun i ↦ if hi : i.val < r then a ⟨i.val, hi⟩ else 0,
    fun i ↦ if hi : i.val < r then b ⟨i.val, hi⟩ else 0,
    fun i ↦ if hi : i.val < r then c ⟨i.val, hi⟩ else 0, ?_⟩
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hrr')))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hrr' h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  · intro i _ hi
    have hlt : ¬ i.val < r := by
      intro hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hlt]

/-- Every pure tensor has tensor rank at most `1`. -/
theorem hasTensorRankLe_pureTensor (a : A) (b : B) (c : C) :
    HasTensorRankLe 1 (pureTensor a b c) :=
  ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ c, by simp⟩

/-- Subadditivity of `HasTensorRankLe`. -/
theorem HasTensorRankLe.add {r₁ r₂ : ℕ} {T₁ T₂ : A ⊗[ℂ] B ⊗[ℂ] C}
    (h₁ : HasTensorRankLe r₁ T₁) (h₂ : HasTensorRankLe r₂ T₂) :
    HasTensorRankLe (r₁ + r₂) (T₁ + T₂) := by
  obtain ⟨a₁, b₁, c₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, c₂, rfl⟩ := h₂
  refine ⟨Fin.append a₁ a₂, Fin.append b₁ b₂, Fin.append c₁ c₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Scaling preserves `HasTensorRankLe`. -/
theorem HasTensorRankLe.smul {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasTensorRankLe r T) (z : ℂ) : HasTensorRankLe r (z • T) := by
  obtain ⟨a, b, c, rfl⟩ := h
  refine ⟨fun i ↦ z • a i, b, c, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (pureTensor_smul_left z (a i) (b i) (c i)).symm

/-- Linear maps on the first factor do not increase tensor rank. -/
theorem HasTensorRankLe.mapA {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasTensorRankLe r T) (f : A →ₗ[ℂ] A') : HasTensorRankLe r (mapA f T) := by
  obtain ⟨a, b, c, rfl⟩ := h
  exact ⟨fun i ↦ f (a i), b, c, by simp [map_sum]⟩

/-- Linear maps on the second factor do not increase tensor rank. -/
theorem HasTensorRankLe.mapB {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasTensorRankLe r T) (g : B →ₗ[ℂ] B') : HasTensorRankLe r (mapB g T) := by
  obtain ⟨a, b, c, rfl⟩ := h
  exact ⟨a, fun i ↦ g (b i), c, by simp [map_sum]⟩

/-- Linear maps on the third factor do not increase tensor rank. -/
theorem HasTensorRankLe.mapC {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasTensorRankLe r T) (h' : C →ₗ[ℂ] C') : HasTensorRankLe r (mapC h' T) := by
  obtain ⟨a, b, c, rfl⟩ := h
  exact ⟨a, b, fun i ↦ h' (c i), by simp [map_sum]⟩

/-- Every element of `A ⊗[ℂ] B ⊗[ℂ] C` has finite tensor rank. -/
theorem exists_hasTensorRankLe (T : A ⊗[ℂ] B ⊗[ℂ] C) : ∃ r, HasTensorRankLe r T := by
  induction T using TensorProduct.inductionOn with
  | tmul ab c =>
    induction ab using TensorProduct.inductionOn with
    | tmul a b => exact ⟨1, hasTensorRankLe_pureTensor a b c⟩
    | add x y hx hy =>
      obtain ⟨rx, hx⟩ := hx
      obtain ⟨ry, hy⟩ := hy
      rw [TensorProduct.add_tmul]
      exact ⟨rx + ry, hx.add hy⟩
  | add x y hx hy =>
    obtain ⟨rx, hx⟩ := hx
    obtain ⟨ry, hy⟩ := hy
    exact ⟨rx + ry, hx.add hy⟩

/-- Characterization of `tensorRank T ≤ r`. -/
theorem tensorRank_le_iff {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C} :
    tensorRank T ≤ r ↔ HasTensorRankLe r T := by
  constructor
  · intro h
    have hne : {k : ℕ | HasTensorRankLe k T}.Nonempty := exists_hasTensorRankLe T
    exact (Nat.sInf_mem hne).mono h
  · intro h
    exact Nat.sInf_le h

/-- A tensor has rank `0` if and only if it is zero. -/
@[simp]
theorem tensorRank_eq_zero_iff {T : A ⊗[ℂ] B ⊗[ℂ] C} : tensorRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, tensorRank_le_iff, hasTensorRankLe_zero_iff]

/-- Every pure tensor has rank at most `1`. -/
theorem tensorRank_pureTensor_le_one (a : A) (b : B) (c : C) :
    tensorRank (pureTensor a b c) ≤ 1 :=
  tensorRank_le_iff.mpr (hasTensorRankLe_pureTensor a b c)

/-- Subadditivity of `tensorRank`. -/
theorem tensorRank_add_le (T₁ T₂ : A ⊗[ℂ] B ⊗[ℂ] C) :
    tensorRank (T₁ + T₂) ≤ tensorRank T₁ + tensorRank T₂ :=
  tensorRank_le_iff.mpr
    ((tensorRank_le_iff.mp le_rfl).add (tensorRank_le_iff.mp le_rfl))

/-- Linear maps on the first factor do not increase `tensorRank`. -/
theorem tensorRank_mapA_le (f : A →ₗ[ℂ] A') (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    tensorRank (mapA f T) ≤ tensorRank T :=
  tensorRank_le_iff.mpr ((tensorRank_le_iff.mp le_rfl).mapA f)

end BasicTensor

section BorderRank

variable {V W A B C A' : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup A'] [Module ℂ A']

/-- Helper: tensor product of three finite-dimensional complex spaces is finite-dimensional. -/
private theorem finiteDimensional_tensor3 [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] : FiniteDimensional ℂ (A ⊗[ℂ] B ⊗[ℂ] C) :=
  Module.Finite.of_basis
    (((Module.finBasis ℂ A).tensorProduct (Module.finBasis ℂ B)).tensorProduct
      (Module.finBasis ℂ C))

/-- Weak sequential convergence in a complex vector space: every linear functional converges.
On finite-dimensional spaces this coincides with convergence in the unique Hausdorff topological
vector space topology (`weakTendsto_iff_tendsto`). -/
@[expose] def WeakTendsto (f : ℕ → V) (v : V) : Prop :=
  ∀ φ : Module.Dual ℂ V, Tendsto (fun k ↦ φ (f k)) atTop (𝓝 (φ v))

/-- A constant sequence weakly converges to its value. -/
theorem weakTendsto_const (v : V) : WeakTendsto (fun _ ↦ v) v :=
  fun _ ↦ tendsto_const_nhds

/-- Linear maps preserve weak sequential convergence. -/
theorem WeakTendsto.map {f : ℕ → V} {v : V} (hf : WeakTendsto f v) (L : V →ₗ[ℂ] W) :
    WeakTendsto (fun k ↦ L (f k)) (L v) :=
  fun φ ↦ hf (φ.comp L)

/-- On any finite-dimensional complex Hausdorff topological vector space, weak sequential
convergence coincides with topological sequential convergence. -/
theorem weakTendsto_iff_tendsto [FiniteDimensional ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    {f : ℕ → V} {v : V} :
    WeakTendsto f v ↔ Tendsto f atTop (𝓝 v) := by
  constructor
  · intro hf
    let b := Module.finBasis ℂ V
    have hcoord : Tendsto (fun k ↦ b.equivFun (f k)) atTop (𝓝 (b.equivFun v)) := by
      rw [tendsto_pi_nhds]
      intro i
      simpa [Module.Basis.equivFun_apply] using hf (b.coord i)
    have hcont : Continuous (b.equivFun.symm.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    have hcomp := (hcont.tendsto (b.equivFun v)).comp hcoord
    have heq : ((b.equivFun.symm.toLinearMap) ∘ fun k ↦ b.equivFun (f k)) = f :=
      funext fun k ↦ b.equivFun.symm_apply_apply (f k)
    rwa [heq, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hcomp
  · intro hf φ
    exact ((LinearMap.continuous_of_finiteDimensional φ).tendsto v).comp hf

/-- Weak limits in a complex vector space are unique. -/
theorem WeakTendsto.eq_of_weakTendsto {f : ℕ → V} {v w : V}
    (hv : WeakTendsto f v) (hw : WeakTendsto f w) : v = w := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique (hv φ) (hw φ)

/-- Border rank at most `r`: `T` is a limit of a sequence of 3-tensors of rank at most `r`. -/
@[expose] def HasBorderRankLe (r : ℕ) (T : A ⊗[ℂ] B ⊗[ℂ] C) : Prop :=
  ∃ f : ℕ → A ⊗[ℂ] B ⊗[ℂ] C, (∀ k, HasTensorRankLe r (f k)) ∧ WeakTendsto f T

/-- The border rank $\underline{\mathbf{R}}(T)$ of a 3-tensor over `ℂ`. -/
noncomputable def borderRank (T : A ⊗[ℂ] B ⊗[ℂ] C) : ℕ :=
  sInf {r : ℕ | HasBorderRankLe r T}

/-- Every tensor of rank at most `r` has border rank at most `r`. -/
theorem HasTensorRankLe.toHasBorderRankLe {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasTensorRankLe r T) : HasBorderRankLe r T :=
  ⟨fun _ ↦ T, fun _ ↦ h, weakTendsto_const T⟩

/-- Monotonicity of `HasBorderRankLe` in the rank bound. -/
theorem HasBorderRankLe.mono {r r' : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasBorderRankLe r T) (hrr' : r ≤ r') : HasBorderRankLe r' T := by
  obtain ⟨f, hf, hlim⟩ := h
  exact ⟨f, fun k ↦ (hf k).mono hrr', hlim⟩

/-- Linear maps on the first factor do not increase border rank. -/
theorem HasBorderRankLe.mapA {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (h : HasBorderRankLe r T) (L : A →ₗ[ℂ] A') :
    HasBorderRankLe r (Papers.toc_v011a011.mapA L T) := by
  obtain ⟨f, hf, hlim⟩ := h
  exact ⟨fun k ↦ Papers.toc_v011a011.mapA L (f k), fun k ↦ (hf k).mapA L,
    hlim.map (Papers.toc_v011a011.mapA L)⟩

/-- A tensor has border rank at most `0` if and only if it is zero. -/
theorem hasBorderRankLe_zero_iff [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] {T : A ⊗[ℂ] B ⊗[ℂ] C} :
    HasBorderRankLe 0 T ↔ T = 0 := by
  have := finiteDimensional_tensor3 (A := A) (B := B) (C := C)
  constructor
  · rintro ⟨f, hf, hlim⟩
    have hf0 : f = fun _ ↦ 0 := funext fun k ↦ hasTensorRankLe_zero_iff.mp (hf k)
    rw [hf0] at hlim
    exact (weakTendsto_const (0 : A ⊗[ℂ] B ⊗[ℂ] C)).eq_of_weakTendsto hlim |>.symm
  · rintro rfl
    exact (hasTensorRankLe_zero_iff.mpr rfl).toHasBorderRankLe

/-- Characterization of `borderRank T ≤ r`. -/
theorem borderRank_le_iff {r : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C} :
    borderRank T ≤ r ↔ HasBorderRankLe r T := by
  constructor
  · intro h
    obtain ⟨r₀, hr₀⟩ := exists_hasTensorRankLe T
    have hne : {k : ℕ | HasBorderRankLe k T}.Nonempty := ⟨r₀, hr₀.toHasBorderRankLe⟩
    exact (Nat.sInf_mem hne).mono h
  · intro h
    exact Nat.sInf_le h

/-- Border rank is bounded above by tensor rank. -/
theorem borderRank_le_tensorRank (T : A ⊗[ℂ] B ⊗[ℂ] C) : borderRank T ≤ tensorRank T :=
  borderRank_le_iff.mpr (tensorRank_le_iff.mp le_rfl).toHasBorderRankLe

/-- A tensor has border rank `0` if and only if it is zero. -/
theorem borderRank_eq_zero_iff [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] {T : A ⊗[ℂ] B ⊗[ℂ] C} :
    borderRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, borderRank_le_iff, hasBorderRankLe_zero_iff]

/-- Linear maps on the first factor do not increase `borderRank`. -/
theorem borderRank_mapA_le (L : A →ₗ[ℂ] A') (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    borderRank (mapA L T) ≤ borderRank T :=
  borderRank_le_iff.mpr ((borderRank_le_iff.mp le_rfl).mapA L)

/-- Equivalence of `HasBorderRankLe` with topological closure in any Hausdorff topological vector
space topology on `A ⊗[ℂ] B ⊗[ℂ] C`. -/
theorem hasBorderRankLe_iff_mem_closure (r : ℕ) (T : A ⊗[ℂ] B ⊗[ℂ] C)
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    [TopologicalSpace (A ⊗[ℂ] B ⊗[ℂ] C)] [IsTopologicalAddGroup (A ⊗[ℂ] B ⊗[ℂ] C)]
    [ContinuousSMul ℂ (A ⊗[ℂ] B ⊗[ℂ] C)] [T2Space (A ⊗[ℂ] B ⊗[ℂ] C)] :
    HasBorderRankLe r T ↔ T ∈ closure {S : A ⊗[ℂ] B ⊗[ℂ] C | HasTensorRankLe r S} := by
  have := finiteDimensional_tensor3 (A := A) (B := B) (C := C)
  let b := Module.finBasis ℂ (A ⊗[ℂ] B ⊗[ℂ] C)
  let e : (A ⊗[ℂ] B ⊗[ℂ] C) ≃L[ℂ] (Fin (Module.finrank ℂ (A ⊗[ℂ] B ⊗[ℂ] C)) → ℂ) :=
    b.equivFun.toContinuousLinearEquiv
  have : FirstCountableTopology (A ⊗[ℂ] B ⊗[ℂ] C) :=
    e.toHomeomorph.isInducing.firstCountableTopology
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨f, hf, hlim⟩
    exact ⟨f, hf, weakTendsto_iff_tendsto.mp hlim⟩
  · rintro ⟨f, hf, hlim⟩
    exact ⟨f, hf, weakTendsto_iff_tendsto.mpr hlim⟩

end BorderRank

section Flattenings

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

/-- Canonical linear map interpreting a 3-tensor `T ∈ A ⊗ B ⊗ C` as a bilinear map
`A* × B* → C`. -/
noncomputable def tensorToBilin :
    (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ] (Module.Dual ℂ A →ₗ[ℂ] Module.Dual ℂ B →ₗ[ℂ] C) :=
  TensorProduct.lift <| TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun (a : A) (b : B) ↦
      ({ toFun := fun (c : C) ↦
          LinearMap.mk₂ ℂ (fun (α : Module.Dual ℂ A) (β : Module.Dual ℂ B) ↦ (α a * β b) • c)
            (fun _ _ _ ↦ by simp [add_mul, add_smul])
            (fun z α β ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; rw [mul_assoc, mul_smul])
            (fun _ _ _ ↦ by simp [mul_add, add_smul])
            (fun z α β ↦ by
              simp only [LinearMap.smul_apply, smul_eq_mul]
              rw [← mul_assoc, mul_comm (α a) z, mul_assoc, mul_smul])
         map_add' := fun _ _ ↦ by ext α β; simp [smul_add]
         map_smul' := fun _ _ ↦ by
           ext α β; simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply]
           rw [smul_comm] } :
        C →ₗ[ℂ] (Module.Dual ℂ A →ₗ[ℂ] Module.Dual ℂ B →ₗ[ℂ] C)))
    (fun _ _ _ ↦ by ext c α β; simp [add_mul, add_smul])
    (fun z a b ↦ by
      ext c α β
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, LinearMap.smul_apply,
        map_smul, smul_eq_mul]
      rw [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by ext c α β; simp [mul_add, add_smul])
    (fun z a b ↦ by
      ext c α β
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, LinearMap.smul_apply,
        map_smul, smul_eq_mul]
      rw [← mul_assoc, mul_comm (α a) z, mul_assoc, mul_smul])

@[simp]
theorem tensorToBilin_pureTensor (a : A) (b : B) (c : C)
    (α : Module.Dual ℂ A) (β : Module.Dual ℂ B) :
    tensorToBilin (pureTensor a b c) α β = (α a * β b) • c := by
  simp [tensorToBilin, pureTensor]

/-- A pure 3-tensor over `ℂ` is nonzero if and only if all three factors are nonzero. -/
theorem pureTensor_ne_zero_iff {a : A} {b : B} {c : C} :
    pureTensor a b c ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact h (by simp)
    · rintro rfl; exact h (by simp)
    · rintro rfl; exact h (by simp)
  · rintro ⟨ha, hb, hc⟩ hzero
    have hα : ∃ α : Module.Dual ℂ A, α a ≠ 0 := by
      by_contra! H; exact ha ((Module.forall_dual_apply_eq_zero_iff ℂ a).mp H)
    have hβ : ∃ β : Module.Dual ℂ B, β b ≠ 0 := by
      by_contra! H; exact hb ((Module.forall_dual_apply_eq_zero_iff ℂ b).mp H)
    obtain ⟨α, hα⟩ := hα
    obtain ⟨β, hβ⟩ := hβ
    have h := congrArg (fun T ↦ tensorToBilin T α β) hzero
    simp only [tensorToBilin_pureTensor, map_zero, LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h).elim (mul_ne_zero hα hβ) hc

/-- A nonzero pure tensor has exact tensor rank `1`. -/
theorem tensorRank_pureTensor_eq_one {a : A} {b : B} {c : C}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    tensorRank (pureTensor a b c) = 1 := by
  have hle := tensorRank_pureTensor_le_one a b c
  have hne : tensorRank (pureTensor a b c) ≠ 0 := by
    rw [ne_eq, tensorRank_eq_zero_iff]
    exact pureTensor_ne_zero_iff.mpr ⟨ha, hb, hc⟩
  omega

/-- Naive flattening `T_B : B* → A ⊗ C` associated to `T ∈ A ⊗ B ⊗ C`. -/
noncomputable def flatteningB :
    (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ] (Module.Dual ℂ B →ₗ[ℂ] A ⊗[ℂ] C) :=
  TensorProduct.lift <| TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun (a : A) (b : B) ↦
      LinearMap.mk₂ ℂ (fun (c : C) (β : Module.Dual ℂ B) ↦ β b • (a ⊗ₜ[ℂ] c))
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, smul_add])
        (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, smul_comm])
        (fun _ _ _ ↦ by simp [add_smul])
        (fun _ _ _ ↦ by simp [mul_smul]))
    (fun _ _ _ ↦ by ext c β; simp [TensorProduct.add_tmul, smul_add])
    (fun _ _ _ ↦ by
      ext c β
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, TensorProduct.smul_tmul']
      rw [smul_comm])
    (fun _ _ _ ↦ by ext c β; simp [add_smul])
    (fun _ _ _ ↦ by ext c β; simp [mul_smul])

@[simp]
theorem flatteningB_pureTensor (a : A) (b : B) (c : C) (β : Module.Dual ℂ B) :
    flatteningB (pureTensor a b c) β = β b • (a ⊗ₜ[ℂ] c) := by
  simp [flatteningB, pureTensor]

/-- Naive flattening `T_A : A* → B ⊗ C` associated to `T ∈ A ⊗ B ⊗ C`. -/
noncomputable def flatteningA :
    (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ] (Module.Dual ℂ A →ₗ[ℂ] B ⊗[ℂ] C) :=
  flatteningB.comp ((TensorProduct.comm ℂ A B).toLinearMap.rTensor C)

@[simp]
theorem flatteningA_pureTensor (a : A) (b : B) (c : C) (α : Module.Dual ℂ A) :
    flatteningA (pureTensor a b c) α = α a • (b ⊗ₜ[ℂ] c) := by
  simp [flatteningA, pureTensor]

/-- Naive flattening `T_C : C* → A ⊗ B` associated to `T ∈ A ⊗ B ⊗ C`. -/
noncomputable def flatteningC :
    (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ] (Module.Dual ℂ C →ₗ[ℂ] A ⊗[ℂ] B) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun (ab : A ⊗[ℂ] B) (c : C) ↦
      ({ toFun := fun (γ : Module.Dual ℂ C) ↦ γ c • ab
         map_add' := fun _ _ ↦ by simp [add_smul]
         map_smul' := fun _ _ ↦ by simp [mul_smul] } :
        Module.Dual ℂ C →ₗ[ℂ] A ⊗[ℂ] B))
    (fun _ _ _ ↦ by ext γ; simp [smul_add])
    (fun _ _ _ ↦ by
      ext γ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]; rw [smul_comm])
    (fun _ _ _ ↦ by ext γ; simp [add_smul])
    (fun _ _ _ ↦ by ext γ; simp [mul_smul])

@[simp]
theorem flatteningC_pureTensor (a : A) (b : B) (c : C) (γ : Module.Dual ℂ C) :
    flatteningC (pureTensor a b c) γ = γ c • (a ⊗ₜ[ℂ] b) := by
  simp [flatteningC, pureTensor]

/-- Right exterior multiplication `⋀^p A →ₗ[ℂ] A →ₗ[ℂ] ⋀^(p + 1) A`, sending `ω` and `a` to
`ω ∧ a`. -/
noncomputable def wedgeRight (p : ℕ) : ⋀[ℂ]^p A →ₗ[ℂ] A →ₗ[ℂ] ⋀[ℂ]^(p + 1) A :=
  LinearMap.compl₂ (exteriorPower.wedge ℂ A p 1) (exteriorPower.oneEquiv ℂ A).symm.toLinearMap

/-- Coercion of `wedgeRight p ω a` to `ExteriorAlgebra ℂ A` is `↑ω * ι ℂ a`. -/
theorem coe_wedgeRight (p : ℕ) (ω : ⋀[ℂ]^p A) (a : A) :
    ((wedgeRight p ω a : ⋀[ℂ]^(p + 1) A) : ExteriorAlgebra ℂ A) =
      (ω : ExteriorAlgebra ℂ A) * ExteriorAlgebra.ι ℂ a := by
  change ((exteriorPower.wedge ℂ A p 1 ω ((exteriorPower.oneEquiv ℂ A).symm a) :
    ⋀[ℂ]^(p + 1) A) : ExteriorAlgebra ℂ A) = _
  have h1 : (((exteriorPower.oneEquiv ℂ A).symm a : ⋀[ℂ]^1 A) : ExteriorAlgebra ℂ A) =
      ExteriorAlgebra.ι ℂ a := by
    have hsymm : (exteriorPower.oneEquiv ℂ A).symm a = exteriorPower.ιMulti ℂ 1 (fun _ ↦ a) := by
      apply (exteriorPower.oneEquiv ℂ A).injective
      simp
    rw [hsymm, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    simp
  rw [← h1]
  rfl

/-- Right wedging an exterior product `ιMulti v` with `a` appends `a` at the end. -/
theorem wedgeRight_ιMulti (p : ℕ) (v : Fin p → A) (a : A) :
    wedgeRight p (exteriorPower.ιMulti ℂ p v) a =
      exteriorPower.ιMulti ℂ (p + 1) (Fin.snoc v a) := by
  apply Subtype.ext
  rw [coe_wedgeRight, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
    List.ofFn_succ', List.prod_concat]
  congr 1
  · simp [Fin.snoc]
  · simp [Fin.snoc_last]

/-- Functoriality of `wedgeRight` under linear maps `f : A →ₗ[ℂ] A'`. -/
theorem map_wedgeRight {A' : Type*} [AddCommGroup A'] [Module ℂ A']
    (p : ℕ) (f : A →ₗ[ℂ] A') (ω : ⋀[ℂ]^p A) (a : A) :
    exteriorPower.map (p + 1) f (wedgeRight p ω a) =
      wedgeRight p (exteriorPower.map p f ω) (f a) := by
  apply Subtype.ext
  rw [exteriorPower.coe_map, coe_wedgeRight, coe_wedgeRight, exteriorPower.coe_map,
    map_mul, ExteriorAlgebra.map_apply_ι]

/-- The Koszul flattening $T_A^{\wedge p} : B^* \otimes \Lambda^p A \to \Lambda^{p+1} A \otimes C$
(equation (2.1)), obtained by tensoring $T_B : B^* \to A \otimes C$ with $\mathrm{Id}_{\Lambda^p A}$
and skew-symmetrizing the $\Lambda^p A \otimes A$ factor into $\Lambda^{p+1} A$. -/
noncomputable def koszulFlattening (p : ℕ) :
    (A ⊗[ℂ] B ⊗[ℂ] C) →ₗ[ℂ]
      ((Module.Dual ℂ B ⊗[ℂ] ⋀[ℂ]^p A) →ₗ[ℂ] (⋀[ℂ]^(p + 1) A ⊗[ℂ] C)) :=
  let skew : (⋀[ℂ]^p A ⊗[ℂ] (A ⊗[ℂ] C)) →ₗ[ℂ] (⋀[ℂ]^(p + 1) A ⊗[ℂ] C) :=
    ((TensorProduct.lift (wedgeRight (A := A) p)).rTensor C).comp
      (TensorProduct.assoc ℂ (⋀[ℂ]^p A) A C).symm.toLinearMap
  { toFun := fun T ↦
      skew.comp (((flatteningB T).lTensor (⋀[ℂ]^p A)).comp
        (TensorProduct.comm ℂ (Module.Dual ℂ B) (⋀[ℂ]^p A)).toLinearMap)
    map_add' := fun T₁ T₂ ↦ by
      ext β ω
      simp [skew, map_add]
    map_smul' := fun z T ↦ by
      ext β ω
      simp [skew, map_smul] }

@[simp]
theorem koszulFlattening_pureTensor (p : ℕ) (a : A) (b : B) (c : C)
    (β : Module.Dual ℂ B) (ω : ⋀[ℂ]^p A) :
    koszulFlattening p (pureTensor a b c) (β ⊗ₜ[ℂ] ω) =
      β b • (wedgeRight p ω a ⊗ₜ[ℂ] c) := by
  simp [koszulFlattening, TensorProduct.tmul_smul]

/-- Naturality of the Koszul flattening under a linear map `f : A →ₗ[ℂ] A'` on the first factor. -/
theorem koszulFlattening_mapA {A' : Type*} [AddCommGroup A'] [Module ℂ A']
    (p : ℕ) (f : A →ₗ[ℂ] A') (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    (koszulFlattening p (mapA f T)).comp
        ((exteriorPower.map p f).lTensor (Module.Dual ℂ B)) =
      ((exteriorPower.map (p + 1) f).rTensor C).comp (koszulFlattening p T) := by
  induction T using TensorProduct.inductionOn with
  | tmul ab c =>
    induction ab using TensorProduct.inductionOn with
    | tmul a b =>
      ext β ω
      simp [map_wedgeRight]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.add_comp,
        LinearMap.comp_add, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]

end Flattenings

section CslibBridge

/-- Extract coordinates `Cslib.Tensor ℂ X Y Z` from `(X → ℂ) ⊗[ℂ] (Y → ℂ) ⊗[ℂ] (Z → ℂ)`. -/
noncomputable def toCslibTensor {X Y Z : Type*} :
    ((X → ℂ) ⊗[ℂ] (Y → ℂ) ⊗[ℂ] (Z → ℂ)) →ₗ[ℂ] Cslib.Tensor ℂ X Y Z :=
  TensorProduct.lift <| TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun (u : X → ℂ) (v : Y → ℂ) ↦
      ({ toFun := fun (w : Z → ℂ) x y z ↦ u x * v y * w z
         map_add' := fun _ _ ↦ by funext x y z; simp only [Pi.add_apply]; ring
         map_smul' := fun _ _ ↦ by
           funext x y z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
        (Z → ℂ) →ₗ[ℂ] Cslib.Tensor ℂ X Y Z))
    (fun _ _ _ ↦ by ext w x y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Pi.add_apply]; ring)
    (fun _ _ _ ↦ by ext w x y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ext w x y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Pi.add_apply]; ring)
    (fun _ _ _ ↦ by ext w x y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
theorem toCslibTensor_pureTensor {X Y Z : Type*}
    (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) (x : X) (y : Y) (z : Z) :
    toCslibTensor (pureTensor u v w) x y z = u x * v y * w z := by
  simp [toCslibTensor, pureTensor]

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Embed a coordinate tensor `Cslib.Tensor ℂ X Y Z` into `(X → ℂ) ⊗[ℂ] (Y → ℂ) ⊗[ℂ] (Z → ℂ)`. -/
noncomputable def ofCslibTensor :
    Cslib.Tensor ℂ X Y Z →ₗ[ℂ] ((X → ℂ) ⊗[ℂ] (Y → ℂ) ⊗[ℂ] (Z → ℂ)) where
  toFun T := by
    classical
    exact ∑ x, ∑ y, ∑ z, T x y z • pureTensor (Pi.single x 1) (Pi.single y 1) (Pi.single z 1)
  map_add' T₁ T₂ := by
    classical
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c T := by
    classical
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- `toCslibTensor ∘ ofCslibTensor = id`. -/
@[simp]
theorem toCslibTensor_ofCslibTensor (T : Cslib.Tensor ℂ X Y Z) :
    toCslibTensor (ofCslibTensor T) = T := by
  classical
  funext x y z
  simp only [ofCslibTensor, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toCslibTensor_pureTensor, Pi.single_apply]
  rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · rw [Finset.sum_eq_single y _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [Finset.sum_eq_single z _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · simp
      · intro z' _ hz'; simp [Ne.symm hz']
    · intro y' _ hy'; simp [Ne.symm hy']
  · intro x' _ hx'; simp [Ne.symm hx']

private theorem linearMap_eq_of_pi_single {ι V : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (φ ψ : (ι → ℂ) →ₗ[ℂ] V)
    (h : ∀ i, φ (Pi.single i 1) = ψ (Pi.single i 1)) (u : ι → ℂ) : φ u = ψ u := by
  have := Fintype.ofFinite ι
  have hu : u = ∑ i, u i • Pi.single i (1 : ℂ) := by ext i; simp [Pi.single_apply]
  rw [hu, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h i]

/-- `ofCslibTensor ∘ toCslibTensor = id`. -/
@[simp]
theorem ofCslibTensor_toCslibTensor (T : (X → ℂ) ⊗[ℂ] (Y → ℂ) ⊗[ℂ] (Z → ℂ)) :
    ofCslibTensor (toCslibTensor T) = T := by
  classical
  have hbasis : ∀ (x : X) (y : Y) (z : Z),
      ofCslibTensor (toCslibTensor (pureTensor (Pi.single x (1 : ℂ)) (Pi.single y (1 : ℂ))
        (Pi.single z (1 : ℂ)))) =
      pureTensor (Pi.single x (1 : ℂ)) (Pi.single y (1 : ℂ)) (Pi.single z (1 : ℂ)) := by
    intro x y z
    simp only [ofCslibTensor, LinearMap.coe_mk, AddHom.coe_mk, toCslibTensor_pureTensor,
      Pi.single_apply]
    rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [Finset.sum_eq_single y _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · rw [Finset.sum_eq_single z _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · simp
        · intro z' _ hz'; simp [hz']
      · intro y' _ hy'; simp [hy']
    · intro x' _ hx'; simp [hx']
  have hpure : ∀ (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ),
      ofCslibTensor (toCslibTensor (pureTensor u v w)) = pureTensor u v w := by
    have h3 : ∀ (x : X) (y : Y) (w : Z → ℂ),
        ofCslibTensor (toCslibTensor (pureTensor (Pi.single x 1) (Pi.single y 1) w)) =
          pureTensor (Pi.single x 1) (Pi.single y 1) w := fun x y w ↦
      linearMap_eq_of_pi_single
        (ofCslibTensor.comp (toCslibTensor.comp
          (TensorProduct.mk ℂ ((X → ℂ) ⊗[ℂ] (Y → ℂ)) (Z → ℂ)
            (Pi.single x 1 ⊗ₜ[ℂ] Pi.single y 1))))
        (TensorProduct.mk ℂ ((X → ℂ) ⊗[ℂ] (Y → ℂ)) (Z → ℂ)
          (Pi.single x 1 ⊗ₜ[ℂ] Pi.single y 1))
        (hbasis x y) w
    have h2 : ∀ (x : X) (v : Y → ℂ) (w : Z → ℂ),
        ofCslibTensor (toCslibTensor (pureTensor (Pi.single x 1) v w)) =
          pureTensor (Pi.single x 1) v w := fun x v w ↦
      linearMap_eq_of_pi_single
        (ofCslibTensor.comp (toCslibTensor.comp
          (((TensorProduct.mk ℂ ((X → ℂ) ⊗[ℂ] (Y → ℂ)) (Z → ℂ)).flip w).comp
            (TensorProduct.mk ℂ (X → ℂ) (Y → ℂ) (Pi.single x 1)))))
        (((TensorProduct.mk ℂ ((X → ℂ) ⊗[ℂ] (Y → ℂ)) (Z → ℂ)).flip w).comp
          (TensorProduct.mk ℂ (X → ℂ) (Y → ℂ) (Pi.single x 1)))
        (fun y ↦ h3 x y w) v
    intro u v w
    exact linearMap_eq_of_pi_single
      (ofCslibTensor.comp (toCslibTensor.comp
        (((TensorProduct.mk ℂ ((X → ℂ) ⊗[ℂ] (Y → ℂ)) (Z → ℂ)).flip w).comp
          ((TensorProduct.mk ℂ (X → ℂ) (Y → ℂ)).flip v))))
      (((TensorProduct.mk ℂ ((X → ℂ) ⊗[ℂ] (Y → ℂ)) (Z → ℂ)).flip w).comp
        ((TensorProduct.mk ℂ (X → ℂ) (Y → ℂ)).flip v))
      (fun x ↦ h2 x v w) u
  induction T using TensorProduct.inductionOn with
  | tmul uv w =>
    induction uv using TensorProduct.inductionOn with
    | tmul u v => exact hpure u v w
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- Linear equivalence between `Cslib.Tensor ℂ X Y Z` and `(X → ℂ) ⊗[ℂ] (Y → ℂ) ⊗[ℂ] (Z → ℂ)`. -/
noncomputable def cslibTensorEquiv :
    Cslib.Tensor ℂ X Y Z ≃ₗ[ℂ] ((X → ℂ) ⊗[ℂ] (Y → ℂ) ⊗[ℂ] (Z → ℂ)) :=
  LinearEquiv.ofLinearMap ofCslibTensor toCslibTensor
    (LinearMap.ext ofCslibTensor_toCslibTensor)
    (LinearMap.ext toCslibTensor_ofCslibTensor)

/-- `Cslib.Tensor.Rank r T` agrees exactly with `HasTensorRankLe r (ofCslibTensor T)`. -/
theorem cslib_rank_iff {r : ℕ} {T : Cslib.Tensor ℂ X Y Z} :
    Cslib.Tensor.Rank r T ↔ HasTensorRankLe r (ofCslibTensor T) := by
  constructor
  · rintro ⟨α, β, γ, hT⟩
    refine ⟨fun k x ↦ α k x, fun k y ↦ β k y, fun k z ↦ γ z k, ?_⟩
    apply cslibTensorEquiv.symm.injective
    change toCslibTensor (ofCslibTensor T) = toCslibTensor _
    rw [toCslibTensor_ofCslibTensor, ← hT]
    funext x y z
    rw [Cslib.Tensor.restrict_unit, map_sum]
    simp [Finset.sum_apply]
  · rintro ⟨a, b, c, hT⟩
    refine ⟨Matrix.of fun k x ↦ a k x, Matrix.of fun k y ↦ b k y, Matrix.of fun z k ↦ c k z, ?_⟩
    funext x y z
    rw [Cslib.Tensor.restrict_unit]
    have h := congrArg (fun S ↦ toCslibTensor S x y z) hT
    rw [toCslibTensor_ofCslibTensor, map_sum] at h
    simpa [Finset.sum_apply] using h.symm

/-- Any polynomial degeneration `Cslib.Tensor.IsDegen h T (unit r)` over `ℂ` witnesses
`HasBorderRankLe r (ofCslibTensor T)`. -/
theorem hasBorderRankLe_of_cslib_isDegen {h r : ℕ} {T : Cslib.Tensor ℂ X Y Z}
    (hdeg : Cslib.Tensor.IsDegen h T (Cslib.Tensor.unit r)) :
    HasBorderRankLe r (ofCslibTensor T) := by
  obtain ⟨α, β, γ, E, hE⟩ := hdeg
  let epsR : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let eps : ℕ → ℂ := fun k ↦ (epsR k : ℂ)
  have heps_ne : ∀ k, eps k ≠ 0 := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hk.ne')
  have hepsR_lim : Tendsto epsR atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heps_lim : Tendsto eps atTop (𝓝 (0 : ℂ)) := by
    have h0 := (Complex.continuous_ofReal.tendsto 0).comp hepsR_lim
    simpa only [Function.comp_def, Complex.ofReal_zero] using h0
  let ev : ℕ → Polynomial ℂ →+* ℂ := fun k ↦ Polynomial.evalRingHom (eps k)
  let seq : ℕ → Cslib.Tensor ℂ X Y Z := fun k ↦
    Cslib.Tensor.restrict (α.map (ev k)) (β.map (ev k))
      (((eps k) ^ h)⁻¹ • γ.map (ev k)) (Cslib.Tensor.unit r)
  have hseq_eq : ∀ k x y z, seq k x y z = T x y z + eps k * (E x y z).eval (eps k) := by
    intro k x y z
    have h1 : Cslib.Tensor.restrict (α.map (ev k)) (β.map (ev k)) (γ.map (ev k))
        ((Cslib.Tensor.unit r : Cslib.Tensor ℂ _ _ _).map (Polynomial.C : ℂ →+* Polynomial ℂ)
          |>.map (ev k)) x y z =
        (eps k) ^ h * T x y z + (eps k) ^ (h + 1) * (E x y z).eval (eps k) := by
      rw [← Cslib.Tensor.map_restrict (ev k)]
      have hEval := congrArg (fun S ↦ S x y z) (congrArg (Cslib.Tensor.map (ev k)) hE)
      simp only [ev, Cslib.Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hEval ⊢
      exact hEval
    have hunit : ((Cslib.Tensor.unit r : Cslib.Tensor ℂ _ _ _).map Polynomial.C).map (ev k) =
        Cslib.Tensor.unit r := by
      funext i j l
      simp only [Cslib.Tensor.map_apply, Cslib.Tensor.unit_apply]
      split_ifs <;> simp [ev]
    rw [hunit] at h1
    have hscale : seq k x y z = ((eps k) ^ h)⁻¹ *
        Cslib.Tensor.restrict (α.map (ev k)) (β.map (ev k)) (γ.map (ev k))
          (Cslib.Tensor.unit r) x y z := by
      simp only [seq, Cslib.Tensor.restrict, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hscale, h1]
    have hpow : (eps k) ^ h ≠ 0 := pow_ne_zero h (heps_ne k)
    field_simp [hpow]
    ring
  refine ⟨fun k ↦ ofCslibTensor (seq k), fun k ↦ cslib_rank_iff.mp ⟨_, _, _, rfl⟩, ?_⟩
  have hlim_cslib : Tendsto seq atTop (𝓝 T) := by
    rw [tendsto_pi_nhds]; intro x
    rw [tendsto_pi_nhds]; intro y
    rw [tendsto_pi_nhds]; intro z
    have hpoly_cont : Continuous (fun w : ℂ ↦ (E x y z).eval w) := by
      have hev : (fun w : ℂ ↦ (E x y z).eval w) =
          fun w ↦ ∑ i ∈ Finset.range ((E x y z).natDegree + 1), (E x y z).coeff i * w ^ i :=
        funext fun w ↦ Polynomial.eval_eq_sum_range w
      rw [hev]
      induction Finset.range ((E x y z).natDegree + 1) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        have hfun : (fun w : ℂ ↦ ∑ i ∈ insert a s, (E x y z).coeff i * w ^ i) =
            fun w ↦ (E x y z).coeff a * w ^ a + ∑ i ∈ s, (E x y z).coeff i * w ^ i :=
          funext fun w ↦ Finset.sum_insert ha
        rw [hfun]
        exact (continuous_const.mul (continuous_pow a)).add ih
    have hcont : Continuous (fun w : ℂ ↦ T x y z + w * (E x y z).eval w) :=
      continuous_const.add (continuous_id.mul hpoly_cont)
    have h0 : Tendsto (fun k ↦ T x y z + eps k * (E x y z).eval (eps k)) atTop
        (𝓝 (T x y z + 0 * (E x y z).eval 0)) :=
      (hcont.tendsto 0).comp heps_lim
    simpa [hseq_eq] using h0
  exact (weakTendsto_iff_tendsto.mpr hlim_cslib).map ofCslibTensor

/-- The matrix multiplication tensor $M_{\langle m, n, l \rangle}$ in
`(Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n × Fin l → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)`. -/
noncomputable def matrixMulTensor (m n l : ℕ) :
    (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n × Fin l → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ) :=
  ofCslibTensor (Cslib.Tensor.mm m n l)

/-- `matrixMulTensor m n l` is the image of `Cslib.Tensor.mm m n l` under `ofCslibTensor`. -/
theorem matrixMulTensor_eq_ofCslibTensor_mm (m n l : ℕ) :
    matrixMulTensor m n l = ofCslibTensor (Cslib.Tensor.mm m n l) := by
  simp [matrixMulTensor]

/-- Explicit sum formula for `matrixMulTensor m n l`. -/
theorem matrixMulTensor_eq_sum (m n l : ℕ) :
    matrixMulTensor m n l =
      ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin l,
        pureTensor (Pi.single (i, j) 1) (Pi.single (j, k) 1) (Pi.single (i, k) 1) := by
  classical
  apply cslibTensorEquiv.symm.injective
  change toCslibTensor (ofCslibTensor (Cslib.Tensor.mm m n l)) = toCslibTensor _
  rw [toCslibTensor_ofCslibTensor]
  funext ⟨i, j⟩ ⟨j', k⟩ ⟨i', k'⟩
  simp only [Cslib.Tensor.mm_apply, map_sum, Finset.sum_apply, toCslibTensor_pureTensor,
    Pi.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
          simp [hi, hj, hk, Ne.symm]
      · intro k₁ _ hk₁; simp [Ne.symm hk₁]
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun k₁ _ ↦ by simp [Ne.symm hj₁]
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun k₁ _ ↦ by simp [Ne.symm hi₁]

/-- Under evaluation on coordinate matrices `X : Matrix (Fin m) (Fin n) ℂ` and
`Y : Matrix (Fin n) (Fin l) ℂ`, `tensorToBilin (matrixMulTensor m n l)` computes the matrix
product `X * Y`. -/
theorem tensorToBilin_matrixMulTensor (m n l : ℕ)
    (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin l) ℂ) (i : Fin m) (k : Fin l) :
    tensorToBilin (matrixMulTensor m n l)
      { toFun := fun v ↦ ∑ p : Fin m × Fin n, X p.1 p.2 * v p
        map_add' := fun v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring }
      { toFun := fun w ↦ ∑ q : Fin n × Fin l, Y q.1 q.2 * w q
        map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring }
      (i, k) = (X * Y) i k := by
  classical
  rw [matrixMulTensor_eq_sum]
  simp only [map_sum, LinearMap.sum_apply, tensorToBilin_pureTensor, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_apply]
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · simp
    · intro k' _ hk'; simp [Ne.symm hk']
  · intro i' _ hi'; simp [Ne.symm hi']

end CslibBridge

end Papers.toc_v011a011
