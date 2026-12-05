module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Glynn, "A Basis for Slicing Birkhoff
   Polytopes", arXiv:1509.07597 (v1), https://arxiv.org/abs/1509.07597. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.PolyhedralBanach.Skeleton
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Slicing Spaces, Integrality, General Position, and Example 1

Formalization of Section 1 (`introduction.tex`, lines 25–161) and Figure 1 of Trevor Glynn's
*A Basis for Slicing Birkhoff Polytopes* (`arXiv:1509.07597v1`):

- Coordinate-prefix projections `projPrefix` ($\pi^{(k)}$) and affine slicing spaces
  `slicingSpace` ($\pi_k(\vec{y})$) with `_def`, `@[simp, grind =] _apply`/`_iff` APIs.
- Affine-subspace and polytope integrality (`IsIntegralAffineSpace`, `IsAffinelyIntegral`,
  `IsKIntegral`) and general-position conditions (`IsGeneralPositionAffineSpace`,
  `IsAffinelyGeneralPosition`, `IsKGeneralPosition`), with $k$-face equivalences.
- Zero-integrality equivalence `isKIntegral_zero_iff_isLatticePolytope` for convex polytopes.
- Lemma 2 (`isKGeneralPosition_one_iff_no_edge_parallel` and edge-parallelism equivalences).
- Example 1 and Figure 1 (`example1Polytope`, `slice2D`, $1$-integrality, $1$-general position,
  integral projection points `{![0], ![1], ![2], ![3], ![4]}`, slice volumes `0, 1, 4, 3, 0`,
  and total volume `8`) under standard Lean axioms.
-/

public section

open Set Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1509_07597

/-! ### 1. Coordinate-prefix projections and slicing spaces -/

section SlicingSpace

/-- Coordinate-prefix projection $\pi^{(k)} \colon \mathbb{R}^D \to \mathbb{R}^k$. -/
def projPrefix {D k : ℕ} (hk : k ≤ D) : (Fin D → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun x i := x (Fin.castLE hk i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `projPrefix`. -/
theorem projPrefix_def {D k : ℕ} (hk : k ≤ D) :
    (projPrefix hk : (Fin D → ℝ) → (Fin k → ℝ)) = fun x i ↦ x (Fin.castLE hk i) := by rfl

/-- Coordinate evaluation of `projPrefix`. -/
@[simp, grind =] theorem projPrefix_apply {D k : ℕ} (hk : k ≤ D) (x : Fin D → ℝ) (i : Fin k) :
    projPrefix hk x i = x (Fin.castLE hk i) := by rfl

/-- `projPrefix` preserves integer lattice points via coordinate truncation. -/
@[simp, grind =] theorem projPrefix_intCast {D k : ℕ} (hk : k ≤ D) (z : Fin D → ℤ) :
    projPrefix hk (LatticePolytope.intCast z) =
      LatticePolytope.intCast (fun i ↦ z (Fin.castLE hk i)) := by
  ext i; simp [projPrefix_apply, LatticePolytope.intCast_apply]

/-- `projPrefix` is surjective whenever `k ≤ D`. -/
theorem projPrefix_surjective {D k : ℕ} (hk : k ≤ D) : Function.Surjective (projPrefix hk) :=
  fun y ↦ ⟨fun j ↦ if hj : (j : ℕ) < k then y ⟨j, hj⟩ else 0, by
    ext i; simp [projPrefix_apply, i.isLt]⟩

/-- Every integer point in `Fin k → ℝ` lifts to an integer point in `Fin D → ℝ`. -/
theorem exists_intCast_projPrefix_eq {D k : ℕ} (hk : k ≤ D) (w : Fin k → ℤ) :
    ∃ z : Fin D → ℤ, projPrefix hk (LatticePolytope.intCast z) = LatticePolytope.intCast w :=
  ⟨fun j ↦ if hj : (j : ℕ) < k then w ⟨j, hj⟩ else 0, by
    ext i; simp [projPrefix_apply, LatticePolytope.intCast_apply, i.isLt]⟩

/-- Slicing space $\pi_k(y) = (\pi^{(k)})^{-1}(\{y\})$ as an affine subspace of $\mathbb{R}^D$. -/
def slicingSpace {D k : ℕ} (hk : k ≤ D) (y : Fin k → ℝ) : AffineSubspace ℝ (Fin D → ℝ) :=
  AffineSubspace.comap (projPrefix hk).toAffineMap (AffineSubspace.mk' y ⊥)

/-- Definitional unfolding of `slicingSpace`. -/
theorem slicingSpace_def {D k : ℕ} (hk : k ≤ D) (y : Fin k → ℝ) :
    slicingSpace hk y =
      AffineSubspace.comap (projPrefix hk).toAffineMap (AffineSubspace.mk' y ⊥) := by rfl

/-- Carrier set of `slicingSpace hk y`. -/
theorem coe_slicingSpace {D k : ℕ} (hk : k ≤ D) (y : Fin k → ℝ) :
    (slicingSpace hk y : Set (Fin D → ℝ)) = {x | projPrefix hk x = y} := by
  ext x
  rw [slicingSpace_def, AffineSubspace.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq, Set.mem_ofPred_eq]; rfl

/-- Membership characterization for `slicingSpace`. -/
@[simp, grind =] theorem mem_slicingSpace_iff {D k : ℕ} {hk : k ≤ D} {y : Fin k → ℝ}
    {x : Fin D → ℝ} : x ∈ slicingSpace hk y ↔ projPrefix hk x = y := by
  rw [← SetLike.mem_coe, coe_slicingSpace, Set.mem_ofPred_eq]

/-- Every slicing space `slicingSpace hk y` is nonempty. -/
theorem slicingSpace_nonempty {D k : ℕ} (hk : k ≤ D) (y : Fin k → ℝ) :
    (slicingSpace hk y : Set (Fin D → ℝ)).Nonempty := by
  obtain ⟨x, hx⟩ := projPrefix_surjective hk y
  exact ⟨x, SetLike.mem_coe.mpr (mem_slicingSpace_iff.mpr hx)⟩

/-- The direction submodule of `slicingSpace hk y` is `LinearMap.ker (projPrefix hk)`. -/
theorem slicingSpace_direction {D k : ℕ} (hk : k ≤ D) (y : Fin k → ℝ) :
    (slicingSpace hk y).direction = LinearMap.ker (projPrefix hk) := by
  obtain ⟨x₀, hx₀⟩ := slicingSpace_nonempty hk y; ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v (SetLike.mem_coe.mp hx₀), vadd_eq_add,
    mem_slicingSpace_iff, map_add, mem_slicingSpace_iff.mp (SetLike.mem_coe.mp hx₀),
    LinearMap.mem_ker, add_eq_right]

end SlicingSpace

/-! ### 2. Integrality and general position -/

section IntegralityAndGeneralPosition

/-- The direction dimension of an affine subspace of `Fin D → ℝ` is at most `D`. -/
theorem affineSubspace_finrank_le {D : ℕ} (U : AffineSubspace ℝ (Fin D → ℝ)) :
    Module.finrank ℝ U.direction ≤ D := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    Submodule.finrank_le U.direction

/-- Affine subspace $U$ is **integral** iff $\pi^{(\dim U)}(U \cap \mathbb{Z}^D) =
\mathbb{Z}^{\dim U}$. -/
def IsIntegralAffineSpace {D : ℕ} (U : AffineSubspace ℝ (Fin D → ℝ)) : Prop :=
  projPrefix (affineSubspace_finrank_le U) ''
      ((U : Set (Fin D → ℝ)) ∩ Set.range LatticePolytope.intCast) =
    Set.range LatticePolytope.intCast

/-- Definitional unfolding of `IsIntegralAffineSpace`. -/
theorem isIntegralAffineSpace_def {D : ℕ} (U : AffineSubspace ℝ (Fin D → ℝ)) :
    IsIntegralAffineSpace U = (projPrefix (affineSubspace_finrank_le U) ''
      ((U : Set (Fin D → ℝ)) ∩ Set.range LatticePolytope.intCast) =
        Set.range LatticePolytope.intCast) := by rfl

/-- Characterization of `IsIntegralAffineSpace`. -/
@[simp, grind =] theorem isIntegralAffineSpace_iff {D : ℕ} {U : AffineSubspace ℝ (Fin D → ℝ)} :
    IsIntegralAffineSpace U ↔ projPrefix (affineSubspace_finrank_le U) ''
      ((U : Set (Fin D → ℝ)) ∩ Set.range LatticePolytope.intCast) =
        Set.range LatticePolytope.intCast := by rfl

/-- Affine subspace $U$ is **in general position** iff $\pi^{(\dim U)}(U) = \mathbb{R}^{\dim U}$.
-/
def IsGeneralPositionAffineSpace {D : ℕ} (U : AffineSubspace ℝ (Fin D → ℝ)) : Prop :=
  projPrefix (affineSubspace_finrank_le U) '' (U : Set (Fin D → ℝ)) = Set.univ

/-- Definitional unfolding of `IsGeneralPositionAffineSpace`. -/
theorem isGeneralPositionAffineSpace_def {D : ℕ} (U : AffineSubspace ℝ (Fin D → ℝ)) :
    IsGeneralPositionAffineSpace U =
      (projPrefix (affineSubspace_finrank_le U) '' (U : Set (Fin D → ℝ)) = Set.univ) := by rfl

/-- Characterization of `IsGeneralPositionAffineSpace`. -/
@[simp, grind =] theorem isGeneralPositionAffineSpace_iff {D : ℕ}
    {U : AffineSubspace ℝ (Fin D → ℝ)} : IsGeneralPositionAffineSpace U ↔
      projPrefix (affineSubspace_finrank_le U) '' (U : Set (Fin D → ℝ)) = Set.univ := by rfl

/-- A subset $P \subseteq \mathbb{R}^D$ is **affinely integral** if its affine hull is
integral. -/
def IsAffinelyIntegral {D : ℕ} (P : Set (Fin D → ℝ)) : Prop :=
  IsIntegralAffineSpace (affineSpan ℝ P)

/-- Definitional unfolding of `IsAffinelyIntegral`. -/
theorem isAffinelyIntegral_def {D : ℕ} (P : Set (Fin D → ℝ)) :
    IsAffinelyIntegral P = IsIntegralAffineSpace (affineSpan ℝ P) := by rfl

/-- Characterization of `IsAffinelyIntegral`. -/
@[simp, grind =] theorem isAffinelyIntegral_iff {D : ℕ} {P : Set (Fin D → ℝ)} :
    IsAffinelyIntegral P ↔ IsIntegralAffineSpace (affineSpan ℝ P) := by rfl

/-- A subset $P \subseteq \mathbb{R}^D$ is in **affinely general position** if its affine hull
is in general position. -/
def IsAffinelyGeneralPosition {D : ℕ} (P : Set (Fin D → ℝ)) : Prop :=
  IsGeneralPositionAffineSpace (affineSpan ℝ P)

/-- Definitional unfolding of `IsAffinelyGeneralPosition`. -/
theorem isAffinelyGeneralPosition_def {D : ℕ} (P : Set (Fin D → ℝ)) :
    IsAffinelyGeneralPosition P = IsGeneralPositionAffineSpace (affineSpan ℝ P) := by rfl

/-- Characterization of `IsAffinelyGeneralPosition`. -/
@[simp, grind =] theorem isAffinelyGeneralPosition_iff {D : ℕ} {P : Set (Fin D → ℝ)} :
    IsAffinelyGeneralPosition P ↔ IsGeneralPositionAffineSpace (affineSpan ℝ P) := by rfl

/-- A polytope $P \subseteq \mathbb{R}^D$ is **$k$-integral** if all nonempty faces of
dimension at most $k$ are affinely integral. -/
def IsKIntegral {D : ℕ} (k : ℕ) (P : Set (Fin D → ℝ)) : Prop :=
  ∀ F : Set (Fin D → ℝ), Convex.IsFace P F → F.Nonempty → Convex.affineDim F ≤ k →
    IsAffinelyIntegral F

/-- Definitional unfolding of `IsKIntegral`. -/
theorem isKIntegral_def {D : ℕ} (k : ℕ) (P : Set (Fin D → ℝ)) :
    IsKIntegral k P = (∀ F : Set (Fin D → ℝ), Convex.IsFace P F → F.Nonempty →
      Convex.affineDim F ≤ k → IsAffinelyIntegral F) := by rfl

/-- Characterization of `IsKIntegral`. -/
@[simp, grind =] theorem isKIntegral_iff {D : ℕ} {k : ℕ} {P : Set (Fin D → ℝ)} :
    IsKIntegral k P ↔ ∀ F : Set (Fin D → ℝ), Convex.IsFace P F → F.Nonempty →
      Convex.affineDim F ≤ k → IsAffinelyIntegral F := by rfl

/-- Equivalent $k$-face formulation of `IsKIntegral`. -/
theorem isKIntegral_iff_isKFace {D : ℕ} {k : ℕ} {P : Set (Fin D → ℝ)} :
    IsKIntegral k P ↔ ∀ i ≤ k, ∀ F, Convex.IsKFace P i F → IsAffinelyIntegral F := by
  rw [isKIntegral_iff]
  exact ⟨fun h i hi F hF ↦ h F hF.1 hF.2.1 (hF.2.2 ▸ hi),
    fun h F hF hFne hdim ↦ h (Convex.affineDim F) hdim F (Convex.isKFace_iff.mpr ⟨hF, hFne, rfl⟩)⟩

/-- A polytope $P \subseteq \mathbb{R}^D$ is in **$k$-general position** if all nonempty faces of
dimension at most $k$ are in affinely general position. -/
def IsKGeneralPosition {D : ℕ} (k : ℕ) (P : Set (Fin D → ℝ)) : Prop :=
  ∀ F : Set (Fin D → ℝ), Convex.IsFace P F → F.Nonempty → Convex.affineDim F ≤ k →
    IsAffinelyGeneralPosition F

/-- Definitional unfolding of `IsKGeneralPosition`. -/
theorem isKGeneralPosition_def {D : ℕ} (k : ℕ) (P : Set (Fin D → ℝ)) :
    IsKGeneralPosition k P = (∀ F : Set (Fin D → ℝ), Convex.IsFace P F → F.Nonempty →
      Convex.affineDim F ≤ k → IsAffinelyGeneralPosition F) := by rfl

/-- Characterization of `IsKGeneralPosition`. -/
@[simp, grind =] theorem isKGeneralPosition_iff {D : ℕ} {k : ℕ} {P : Set (Fin D → ℝ)} :
    IsKGeneralPosition k P ↔ ∀ F : Set (Fin D → ℝ), Convex.IsFace P F → F.Nonempty →
      Convex.affineDim F ≤ k → IsAffinelyGeneralPosition F := by rfl

/-- Equivalent $k$-face formulation of `IsKGeneralPosition`. -/
theorem isKGeneralPosition_iff_isKFace {D : ℕ} {k : ℕ} {P : Set (Fin D → ℝ)} :
    IsKGeneralPosition k P ↔
      ∀ i ≤ k, ∀ F, Convex.IsKFace P i F → IsAffinelyGeneralPosition F := by
  rw [isKGeneralPosition_iff]
  exact ⟨fun h i hi F hF ↦ h F hF.1 hF.2.1 (hF.2.2 ▸ hi),
    fun h F hF hFne hdim ↦ h (Convex.affineDim F) hdim F (Convex.isKFace_iff.mpr ⟨hF, hFne, rfl⟩)⟩

end IntegralityAndGeneralPosition

/-! ### 3. Zero-integrality equivalence -/

section ZeroIntegrality

private lemma subsingleton_fin_fun_of_eq_zero {k : ℕ} (hk : k = 0) :
    Subsingleton (Fin k → ℝ) :=
  ⟨fun _ _ ↦ funext fun i ↦ (Nat.not_lt_zero i.1 (hk ▸ i.2)).elim⟩

private lemma isAffinelyIntegral_singleton_iff {D : ℕ} (x : Fin D → ℝ) :
    IsAffinelyIntegral ({x} : Set (Fin D → ℝ)) ↔ x ∈ Set.range LatticePolytope.intCast := by
  rw [isAffinelyIntegral_iff, isIntegralAffineSpace_iff]
  have hcoe : (affineSpan ℝ ({x} : Set (Fin D → ℝ)) : Set (Fin D → ℝ)) = {x} := by
    simp [AffineSubspace.affineSpan_singleton]
  have hdim : Module.finrank ℝ (affineSpan ℝ ({x} : Set (Fin D → ℝ))).direction = 0 := by
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
  have hsub := subsingleton_fin_fun_of_eq_zero hdim
  rw [hcoe]; constructor
  · intro himg
    obtain ⟨y, ⟨hyx, hyint⟩, _⟩ := himg.symm.subset ⟨0, rfl⟩
    rw [mem_singleton_iff] at hyx; exact hyx ▸ hyint
  · intro hx; ext y
    simp only [Set.mem_image, Set.mem_inter_iff, mem_singleton_iff, Set.mem_range]
    exact ⟨fun _ ↦ ⟨0, hsub.elim _ _⟩, fun _ ↦ ⟨x, ⟨rfl, hx⟩, hsub.elim _ _⟩⟩

/-- A convex polytope is $0$-integral if and only if it is a lattice polytope. -/
theorem isKIntegral_zero_iff_isLatticePolytope {D : ℕ} {P : Set (Fin D → ℝ)}
    (hP : Convex.IsPolytope P) :
    IsKIntegral 0 P ↔ LatticePolytope.IsLatticePolytope P := by
  classical
  constructor
  · intro h0
    have hex_sub : P.extremePoints ℝ ⊆ Set.range LatticePolytope.intCast := fun v hv ↦ by
      have hvP : v ∈ P := extremePoints_subset hv
      have hmin : Convex.IsFace P ({v} : Set (Fin D → ℝ)) := by
        simpa [(Convex.minimalFace_eq_singleton_iff hP hvP).mpr hv] using
          Convex.isFace_minimalFace hP hvP
      exact (isAffinelyIntegral_singleton_iff v).mp
        (h0 {v} hmin ⟨v, rfl⟩ (by rw [Convex.affineDim_singleton]))
    have hfin : (LatticePolytope.intCast ⁻¹' P.extremePoints ℝ).Finite :=
      hP.extremePoints_finite.preimage LatticePolytope.intCast_injective.injOn
    refine LatticePolytope.isLatticePolytope_iff.mpr ⟨hfin.toFinset, ?_⟩
    have himg : LatticePolytope.intCast '' (hfin.toFinset : Set (Fin D → ℤ)) =
        P.extremePoints ℝ := by
      ext x; simp only [Set.mem_image, Finset.mem_coe, Finite.mem_toFinset, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz, fun hx ↦ by
        obtain ⟨z, rfl⟩ := hex_sub hx; exact ⟨z, hx, rfl⟩⟩
    rw [himg, ← hP.convexHull_extremePoints]
  · intro hL F hF hFne hFdim; obtain ⟨x, hx⟩ := hFne
    have hFx : F = {x} := (Convex.affineDim_eq_zero_iff_subsingleton.mp
      (Nat.eq_zero_of_le_zero hFdim)).eq_singleton_of_mem hx
    subst hFx
    exact (isAffinelyIntegral_singleton_iff x).mpr (hL.extremePoints_subset_range_intCast
      (exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr hF)))

end ZeroIntegrality

/-! ### 4. 1-general position and edge non-parallelism (`lem:gp`) -/

section Lemma2

/-- Every singleton `{x}` in `Fin D → ℝ` is in affinely general position. -/
theorem isAffinelyGeneralPosition_singleton {D : ℕ} (x : Fin D → ℝ) :
    IsAffinelyGeneralPosition ({x} : Set (Fin D → ℝ)) := by
  rw [isAffinelyGeneralPosition_iff, isGeneralPositionAffineSpace_iff]
  have hdim : Module.finrank ℝ (affineSpan ℝ ({x} : Set (Fin D → ℝ))).direction = 0 := by
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
  exact (subsingleton_fin_fun_of_eq_zero hdim).eq_univ_of_nonempty
    ⟨_, x, subset_affineSpan ℝ ({x} : Set (Fin D → ℝ)) rfl, rfl⟩

private lemma projPrefix_comp_cast {D k : ℕ} (hk : k ≤ D) (hk1 : k = 1) (hD : 1 ≤ D) :
    ∃ Φ : (Fin k → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ),
      ∀ x : Fin D → ℝ, Φ (projPrefix hk x) = projPrefix hD x := by
  let e : Fin k ≃ Fin 1 := finCongr hk1
  refine ⟨{
    toFun := fun f i ↦ f (e.symm i)
    invFun := fun g j ↦ g (e j)
    left_inv := fun f ↦ funext fun j ↦ by simp
    right_inv := fun g ↦ funext fun i ↦ by simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }, fun x ↦ ?_⟩
  ext i; exact congrArg x (Fin.ext (by simp [e]))

private lemma isGeneralPositionAffineSpace_iff_projPrefix_one {D : ℕ} (hD : 1 ≤ D)
    {U : AffineSubspace ℝ (Fin D → ℝ)} (hdim : Module.finrank ℝ U.direction = 1) :
    IsGeneralPositionAffineSpace U ↔ projPrefix hD '' (U : Set (Fin D → ℝ)) = Set.univ := by
  rw [isGeneralPositionAffineSpace_iff]
  obtain ⟨Φ, hΦ⟩ := projPrefix_comp_cast (affineSubspace_finrank_le U) hdim hD
  constructor
  · intro h; have h1 := congrArg (Φ '' ·) h
    rw [← Set.image_comp, Set.image_univ, Φ.surjective.range_eq] at h1
    simpa only [Function.comp_def, hΦ] using h1
  · intro h; have h1 := congrArg (Φ.symm '' ·) h
    rw [← Set.image_comp, Set.image_univ, Φ.symm.surjective.range_eq] at h1
    simpa only [Function.comp_def, ← hΦ, LinearEquiv.symm_apply_apply] using h1

/-- An edge `e` of `P` is in affinely general position iff its direction is not contained in the
direction of any slicing hyperplane (`slicingSpace hD y`). -/
theorem isGeneralPositionAffineSpace_span_edge_iff {D : ℕ} (hD : 1 ≤ D)
    {P e : Set (Fin D → ℝ)} (he : Convex.IsEdge P e) :
    IsAffinelyGeneralPosition e ↔
      ∀ y : Fin 1 → ℝ, ¬ (vectorSpan ℝ e ≤ (slicingSpace hD y).direction) := by
  have hdim : Module.finrank ℝ (affineSpan ℝ e).direction = 1 := by
    rw [direction_affineSpan, ← Convex.affineDim_def, he.2.2]
  rw [isAffinelyGeneralPosition_iff, isGeneralPositionAffineSpace_iff_projPrefix_one hD hdim]
  obtain ⟨x₀, hx₀⟩ := he.2.1; have hx₀A : x₀ ∈ affineSpan ℝ e := subset_affineSpan ℝ e hx₀
  constructor
  · intro huniv y hle
    rw [slicingSpace_direction hD y, ← direction_affineSpan ℝ e] at hle
    have hpt : (fun _ ↦ projPrefix hD x₀ 0 + 1 : Fin 1 → ℝ) ∈ Set.univ := trivial
    rw [← huniv] at hpt; obtain ⟨x, hxA, hxeq⟩ := hpt
    have hker := congrFun (LinearMap.mem_ker.mp
      (hle (AffineSubspace.vsub_mem_direction hxA hx₀A))) 0
    rw [vsub_eq_sub, map_sub, Pi.sub_apply, Pi.zero_apply, hxeq] at hker; linarith
  · intro hnot
    have hnot0 : ¬ (vectorSpan ℝ e ≤ LinearMap.ker (projPrefix hD)) := by
      simpa only [slicingSpace_direction hD 0] using hnot 0
    rw [IsConcreteLE.not_le_iff_exists] at hnot0; obtain ⟨v, hv_span, hv_nker⟩ := hnot0
    have hv_dir : v ∈ (affineSpan ℝ e).direction := direction_affineSpan ℝ e ▸ hv_span
    have hc_ne : projPrefix hD v 0 ≠ 0 := fun h0 ↦ hv_nker (LinearMap.mem_ker.mpr (by
      ext i; rw [Fin.eq_zero i]; exact h0))
    rw [Set.eq_univ_iff_forall]; intro y
    let t : ℝ := (y 0 - projPrefix hD x₀ 0) / projPrefix hD v 0
    refine ⟨t • v +ᵥ x₀, AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ e).direction.smul_mem t hv_dir) hx₀A, ?_⟩
    ext i; rw [Fin.eq_zero i]
    simp only [vadd_eq_add, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
    field_simp [hc_ne]; ring

/-- **One (equiv. any)** slicing-space formulation for edge parallelism. -/
theorem exists_not_vectorSpan_le_slicingSpace_iff {D : ℕ} (hD : 1 ≤ D) (e : Set (Fin D → ℝ)) :
    (∃ y : Fin 1 → ℝ, ¬ (vectorSpan ℝ e ≤ (slicingSpace hD y).direction)) ↔
      (∀ y : Fin 1 → ℝ, ¬ (vectorSpan ℝ e ≤ (slicingSpace hD y).direction)) := by
  simp only [slicingSpace_direction]; exact ⟨fun ⟨_, h⟩ _ ↦ h, fun h ↦ ⟨0, h 0⟩⟩

/-- Parallelism with `(slicingSpace hD 0).direction` holds iff `e` lies in some slicing space. -/
theorem not_vectorSpan_le_slicingSpace_iff_not_exists_subset {D : ℕ} (hD : 1 ≤ D)
    (e : Set (Fin D → ℝ)) :
    ¬ (vectorSpan ℝ e ≤ (slicingSpace hD 0).direction) ↔
      ¬ ∃ y : Fin 1 → ℝ, e ⊆ (slicingSpace hD y : Set (Fin D → ℝ)) := by
  refine not_congr ?_; rw [slicingSpace_direction]; constructor
  · intro hle; rcases e.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, Set.empty_subset _⟩
    · refine ⟨projPrefix hD x₀, fun x hx ↦ ?_⟩
      have hx_ker := LinearMap.mem_ker.mp (hle (vsub_mem_vectorSpan ℝ hx hx₀))
      rw [vsub_eq_sub, map_sub, sub_eq_zero] at hx_ker
      exact SetLike.mem_coe.mpr (mem_slicingSpace_iff.mpr hx_ker)
  · rintro ⟨y, hsub⟩; rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' : projPrefix hD a = y := mem_slicingSpace_iff.mp (SetLike.mem_coe.mp (hsub ha))
    have hb' : projPrefix hD b = y := mem_slicingSpace_iff.mp (SetLike.mem_coe.mp (hsub hb))
    change projPrefix hD (a - b) = 0; rw [map_sub, ha', hb', sub_self]

/-- A polytope `P` is in $1$-general position if and only if none of its edges are parallel to any
slicing space. -/
theorem isKGeneralPosition_one_iff_no_edge_parallel {D : ℕ} (hD : 1 ≤ D)
    {P : Set (Fin D → ℝ)} :
    IsKGeneralPosition 1 P ↔
      ∀ e : Set (Fin D → ℝ), Convex.IsEdge P e →
        ∀ y : Fin 1 → ℝ, ¬ (vectorSpan ℝ e ≤ (slicingSpace hD y).direction) := by
  rw [isKGeneralPosition_iff]; constructor
  · intro h1 e he y
    exact (isGeneralPositionAffineSpace_span_edge_iff hD he).mp
      (h1 e he.1 he.2.1 (by rw [he.2.2])) y
  · intro hno F hF hFne hFdim
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFdim with h0 | h1
    · obtain ⟨x, hx⟩ := hFne
      rw [(Convex.affineDim_eq_zero_iff_subsingleton.mp h0).eq_singleton_of_mem hx]
      exact isAffinelyGeneralPosition_singleton x
    · have he : Convex.IsEdge P F := Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr ⟨hF, hFne, h1⟩)
      exact (isGeneralPositionAffineSpace_span_edge_iff hD he).mpr (hno F he)

end Lemma2

/-! ### 5. Worked tetrahedron slice example (`fig:integral`) -/

section Example1

/-- The $3$-dimensional tetrahedron $\mathrm{conv}\{(0,0,0), (4,0,0), (3,6,0), (2,2,2)\}$. -/
def example1Polytope : Set (Fin 3 → ℝ) :=
  convexHull ℝ {![0, 0, 0], ![4, 0, 0], ![3, 6, 0], ![2, 2, 2]}

/-- Definitional unfolding of `example1Polytope`. -/
theorem example1Polytope_def :
    example1Polytope = convexHull ℝ {![0, 0, 0], ![4, 0, 0], ![3, 6, 0], ![2, 2, 2]} := by rfl

private def example1VertsInt : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![4, 0, 0], ![3, 6, 0], ![2, 2, 2]}

private lemma intCast_vec3 (a b c : ℤ) :
    LatticePolytope.intCast ![a, b, c] = ![(a : ℝ), b, c] := by ext i; fin_cases i <;> simp

private lemma mem_example1Verts_intCast {x : Fin 3 → ℝ}
    (hx : x ∈ ({![0, 0, 0], ![4, 0, 0], ![3, 6, 0], ![2, 2, 2]} : Set (Fin 3 → ℝ))) :
    ∃ z ∈ example1VertsInt, LatticePolytope.intCast z = x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨![0, 0, 0], by simp [example1VertsInt], by simpa using intCast_vec3 0 0 0⟩
  · exact ⟨![4, 0, 0], by simp [example1VertsInt], by simpa using intCast_vec3 4 0 0⟩
  · exact ⟨![3, 6, 0], by simp [example1VertsInt], by simpa using intCast_vec3 3 6 0⟩
  · exact ⟨![2, 2, 2], by simp [example1VertsInt], by simpa using intCast_vec3 2 2 2⟩

/-- `example1Polytope` is a convex polytope. -/
theorem example1Polytope_isPolytope : Convex.IsPolytope example1Polytope :=
  ⟨{![0, 0, 0], ![4, 0, 0], ![3, 6, 0], ![2, 2, 2]}, by simp [example1Polytope_def]⟩

/-- `example1Polytope` is a lattice polytope. -/
theorem example1Polytope_isLatticePolytope :
    LatticePolytope.IsLatticePolytope example1Polytope := by
  refine LatticePolytope.isLatticePolytope_iff.mpr ⟨example1VertsInt, ?_⟩
  rw [example1Polytope_def]; congr 1; ext x; constructor
  · intro hx; obtain ⟨z, hz, rfl⟩ := mem_example1Verts_intCast hx; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    simp only [example1VertsInt, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [intCast_vec3]

/-- Exact linear-inequality characterization of `example1Polytope`. -/
@[simp, grind =] theorem mem_example1Polytope_iff {x : Fin 3 → ℝ} :
    x ∈ example1Polytope ↔
      0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 + x 2 ≤ 2 * x 0 ∧ 6 * x 0 + x 1 + 5 * x 2 ≤ 24 := by
  let H : Set (Fin 3 → ℝ) :=
    {y | 0 ≤ y 2 ∧ y 2 ≤ y 1 ∧ y 1 + y 2 ≤ 2 * y 0 ∧ 6 * y 0 + y 1 + 5 * y 2 ≤ 24}
  have hH_conv : Convex ℝ H := fun a ha b hb s t hs ht hst ↦ by
    rcases ha with ⟨ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      nlinarith [show s + t = 1 from hst]
  constructor
  · intro hx; exact (convexHull_min (by
      rintro y (rfl | rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) hH_conv) hx
  · rintro ⟨hx1, hx2, hx3, hx4⟩
    let w : Fin 4 → ℝ := ![(24 - 6 * x 0 - x 1 - 5 * x 2) / 24,
      (2 * x 0 - x 1 - x 2) / 8, (x 1 - x 2) / 6, x 2 / 2]
    let v : Fin 4 → (Fin 3 → ℝ) := ![![0, 0, 0], ![4, 0, 0], ![3, 6, 0], ![2, 2, 2]]
    have hcomb : ∑ i : Fin 4, w i • v i = x := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_four, w, v]; ring
    rw [← hcomb, example1Polytope_def]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ by
        fin_cases i; all_goals (dsimp [w]; linarith))
      (by simp [Fin.sum_univ_four, w]; ring)
      (fun i _ ↦ subset_convexHull _ _ (by fin_cases i <;> simp [v]))

private lemma isIntegralAffineSpace_of_projPrefix_one {D : ℕ} (hD : 1 ≤ D)
    {U : AffineSubspace ℝ (Fin D → ℝ)} (hdim : Module.finrank ℝ U.direction = 1)
    (himg : projPrefix hD '' ((U : Set (Fin D → ℝ)) ∩ Set.range LatticePolytope.intCast) =
      Set.range LatticePolytope.intCast) : IsIntegralAffineSpace U := by
  rw [isIntegralAffineSpace_iff]
  obtain ⟨Φ, hΦ⟩ := projPrefix_comp_cast (affineSubspace_finrank_le U) hdim hD
  have hΦ_int : Φ.symm '' Set.range (LatticePolytope.intCast : (Fin 1 → ℤ) → Fin 1 → ℝ) =
      Set.range LatticePolytope.intCast := by
    ext y; constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      obtain ⟨z, hz⟩ := exists_intCast_projPrefix_eq hD m
      rw [← hz, ← hΦ, LinearEquiv.symm_apply_apply]; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := exists_intCast_projPrefix_eq hD
        (fun _ ↦ z ⟨0, hdim.symm ▸ Nat.zero_lt_one⟩)
      refine ⟨projPrefix hD (LatticePolytope.intCast x), ⟨_, rfl⟩, ?_⟩
      rw [← hΦ, LinearEquiv.symm_apply_apply]; ext j; have hj0 : (j : ℕ) = 0 := by omega
      have hx0 := congrFun hx 0
      rw [projPrefix_apply, LatticePolytope.intCast_apply, LatticePolytope.intCast_apply] at hx0
      rw [projPrefix_apply, LatticePolytope.intCast_apply, LatticePolytope.intCast_apply,
        show Fin.castLE (affineSubspace_finrank_le U) j = Fin.castLE hD 0 from
          Fin.ext (by simp [hj0]),
        show j = ⟨0, hdim.symm ▸ Nat.zero_lt_one⟩ from Fin.ext (by simp [hj0]), hx0]
  have h1 := congrArg (Φ.symm '' ·) himg; rw [← Set.image_comp] at h1
  simpa only [Function.comp_def, ← hΦ, LinearEquiv.symm_apply_apply, hΦ_int] using h1

private lemma isAffinelyIntegral_segment_of_int_step (u v w : Fin 3 → ℤ) (k : ℤ)
    (hcond : k ≠ 0 ∧ v - u = k • w ∧ (w 0 = 1 ∨ w 0 = -1)) :
    IsAffinelyIntegral (segment ℝ (LatticePolytope.intCast u) (LatticePolytope.intCast v)) ∧
      IsAffinelyGeneralPosition
        (segment ℝ (LatticePolytope.intCast u) (LatticePolytope.intCast v)) := by
  obtain ⟨hkz, hstepz, hw0⟩ := hcond
  have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkz
  let a : Fin 3 → ℝ := LatticePolytope.intCast u; let b : Fin 3 → ℝ := LatticePolytope.intCast v
  have hstep : b - a = (k : ℝ) • LatticePolytope.intCast w := by
    dsimp [a, b]; rw [← LatticePolytope.intCast_sub, hstepz, LatticePolytope.intCast_zsmul]
  have hw_ne : LatticePolytope.intCast w ≠ (0 : Fin 3 → ℝ) := fun h0 ↦ by
    have h0' := congrFun h0 0
    rw [LatticePolytope.intCast_apply, Pi.zero_apply, Int.cast_eq_zero] at h0'
    rcases hw0 with h | h <;> omega
  have hab : a ≠ b := fun heq ↦
    (smul_eq_zero.mp (by rw [← hstep, heq, sub_self])).elim hk hw_ne
  have hspan : affineSpan ℝ (segment ℝ a b) = affineSpan ℝ ({a, b} : Set (Fin 3 → ℝ)) := by
    rw [← convexHull_pair, affineSpan_convexHull]
  have hdim : Module.finrank ℝ (affineSpan ℝ (segment ℝ a b)).direction = 1 := by
    rw [hspan, direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
    exact finrank_span_singleton (sub_ne_zero.mpr hab)
  have hD : 1 ≤ 3 := by decide
  have hline (t : ℝ) : a + t • LatticePolytope.intCast w ∈ affineSpan ℝ (segment ℝ a b) := by
    rw [hspan]; have h1 : a + t • LatticePolytope.intCast w = AffineMap.lineMap a b (t / k) := by
      have h2 : a + t • LatticePolytope.intCast w = a + (t / k) • (b - a) := by
        rw [hstep, smul_smul, div_mul_cancel₀ _ hk]
      rw [h2, AffineMap.lineMap_apply_module]; ext i; simp; ring
    rw [h1]; exact AffineMap.lineMap_mem (t / k) (subset_affineSpan ℝ _ (by simp))
      (subset_affineSpan ℝ _ (by simp))
  refine ⟨?_, ?_⟩
  · rw [isAffinelyIntegral_iff]; refine isIntegralAffineSpace_of_projPrefix_one hD hdim ?_
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨_, z, rfl⟩, rfl⟩; rw [projPrefix_intCast]; exact ⟨_, rfl⟩
    · rintro ⟨m, rfl⟩; let t : ℤ := (m 0 - u 0) * w 0
      refine ⟨LatticePolytope.intCast (u + t • w), ⟨?_, u + t • w, rfl⟩, ?_⟩
      · rw [LatticePolytope.intCast_add, LatticePolytope.intCast_zsmul]; exact hline (t : ℝ)
      · rw [projPrefix_intCast]; congr 1; ext i; rw [Fin.eq_zero i]
        have hwt : u 0 + t * w 0 = m 0 := by
          dsimp [t]; rcases hw0 with h | h <;> rw [h] <;> ring
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hwt
  · rw [isAffinelyGeneralPosition_iff, isGeneralPositionAffineSpace_iff_projPrefix_one hD hdim,
      Set.eq_univ_iff_forall]; intro y
    refine ⟨a + ((y 0 - a 0) * (w 0 : ℝ)) • LatticePolytope.intCast w, hline _, ?_⟩
    ext i; rw [Fin.eq_zero i]
    have hwsq : (w 0 : ℝ) * (w 0 : ℝ) = 1 := by rcases hw0 with h | h <;> rw [h] <;> norm_num
    simp only [projPrefix_apply, Fin.castLE_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      LatticePolytope.intCast_apply]; rw [mul_assoc, hwsq, mul_one]; ring

private lemma example1_edge_integral_and_gp {F : Set (Fin 3 → ℝ)}
    (hF : Convex.IsEdge example1Polytope F) :
    IsAffinelyIntegral F ∧ IsAffinelyGeneralPosition F := by
  obtain ⟨u, v, huv, hu_ext, hv_ext, rfl, _⟩ :=
    Convex.IsEdge.extremePoints_eq_pair example1Polytope_isPolytope hF
  obtain ⟨u', hu', rfl⟩ := mem_example1Verts_intCast (extremePoints_convexHull_subset hu_ext)
  obtain ⟨v', hv', rfl⟩ := mem_example1Verts_intCast (extremePoints_convexHull_subset hv_ext)
  have huv' : u' ≠ v' := fun h ↦ huv (congrArg LatticePolytope.intCast h)
  simp only [example1VertsInt, Finset.mem_insert, Finset.mem_singleton] at hu' hv'
  rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl
  all_goals try exact (huv' rfl).elim
  · exact isAffinelyIntegral_segment_of_int_step _ _ ![1, 0, 0] 4 (by decide)
  · exact isAffinelyIntegral_segment_of_int_step _ _ ![1, 2, 0] 3 (by decide)
  · exact isAffinelyIntegral_segment_of_int_step _ _ ![1, 1, 1] 2 (by decide)
  · rw [segment_symm]; exact isAffinelyIntegral_segment_of_int_step _ _ ![1, 0, 0] 4 (by decide)
  · exact isAffinelyIntegral_segment_of_int_step _ _ ![-1, 6, 0] 1 (by decide)
  · exact isAffinelyIntegral_segment_of_int_step _ _ ![-1, 1, 1] 2 (by decide)
  · rw [segment_symm]; exact isAffinelyIntegral_segment_of_int_step _ _ ![1, 2, 0] 3 (by decide)
  · rw [segment_symm]; exact isAffinelyIntegral_segment_of_int_step _ _ ![-1, 6, 0] 1 (by decide)
  · exact isAffinelyIntegral_segment_of_int_step _ _ ![-1, -4, 2] 1 (by decide)
  · rw [segment_symm]; exact isAffinelyIntegral_segment_of_int_step _ _ ![1, 1, 1] 2 (by decide)
  · rw [segment_symm]; exact isAffinelyIntegral_segment_of_int_step _ _ ![-1, 1, 1] 2 (by decide)
  · rw [segment_symm]; exact isAffinelyIntegral_segment_of_int_step _ _ ![-1, -4, 2] 1 (by decide)

/-- `example1Polytope` is $1$-integral. -/
theorem example1Polytope_isKIntegral_one : IsKIntegral 1 example1Polytope := by
  intro F hF hFne hFdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFdim with h0 | h1
  · obtain ⟨x, hx⟩ := hFne
    rw [(Convex.affineDim_eq_zero_iff_subsingleton.mp h0).eq_singleton_of_mem hx] at hF ⊢
    obtain ⟨z, _, rfl⟩ := mem_example1Verts_intCast (extremePoints_convexHull_subset
      (exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr hF)))
    exact (isAffinelyIntegral_singleton_iff _).mpr ⟨z, rfl⟩
  · exact (example1_edge_integral_and_gp
      (Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr ⟨hF, hFne, h1⟩))).1

/-- `example1Polytope` is in $1$-general position. -/
theorem example1Polytope_isKGeneralPosition_one : IsKGeneralPosition 1 example1Polytope := by
  intro F hF hFne hFdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFdim with h0 | h1
  · obtain ⟨x, hx⟩ := hFne
    rw [(Convex.affineDim_eq_zero_iff_subsingleton.mp h0).eq_singleton_of_mem hx]
    exact isAffinelyGeneralPosition_singleton x
  · exact (example1_edge_integral_and_gp
      (Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr ⟨hF, hFne, h1⟩))).2

/-- Integral points of the $1$-dimensional coordinate projection of `example1Polytope`. -/
theorem example1Polytope_proj_inter_int :
    projPrefix (by decide : 1 ≤ 3) '' example1Polytope ∩ Set.range LatticePolytope.intCast =
      LatticePolytope.intCast '' ({![0], ![1], ![2], ![3], ![4]} : Set (Fin 1 → ℤ)) := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hxP, rfl⟩, ⟨m, hm⟩⟩; rw [mem_example1Polytope_iff] at hxP
    have hm0 : (m 0 : ℝ) = x 0 := by
      simpa [LatticePolytope.intCast_apply, projPrefix_apply] using congrFun hm 0
    have hm_lo : (0 : ℤ) ≤ m 0 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (m 0 : ℝ))
    have hm_hi : m 0 ≤ 4 := by exact_mod_cast (by linarith : (m 0 : ℝ) ≤ 4)
    refine ⟨m, ?_, hm⟩
    rw [show m = ![m 0] from funext fun i ↦ by rw [Fin.eq_zero i]; rfl]
    rcases (by omega : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 ∨ m 0 = 3 ∨ m 0 = 4) with
      h | h | h | h | h <;> simp [h]
  · rintro ⟨m, hm, rfl⟩
    have hm_bounds : (0 : ℝ) ≤ (m 0 : ℝ) ∧ (m 0 : ℝ) ≤ 4 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨⟨![(m 0 : ℝ), 0, 0], ?_, ?_⟩, ⟨m, rfl⟩⟩
    · rw [mem_example1Polytope_iff]
      refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> dsimp <;> linarith [hm_bounds.1, hm_bounds.2]
    · ext i; rw [Fin.eq_zero i]; simp [projPrefix_apply, LatticePolytope.intCast_apply]

/-- The $2$-dimensional slice of `example1Polytope` at first coordinate $y \in \mathbb{R}$. -/
def slice2D (y : ℝ) : Set (Fin 2 → ℝ) := {z | ![y, z 0, z 1] ∈ example1Polytope}

/-- Definitional unfolding of `slice2D`. -/
theorem slice2D_def (y : ℝ) : slice2D y = {z | ![y, z 0, z 1] ∈ example1Polytope} := by rfl

/-- Membership characterization for `slice2D`. -/
@[simp, grind =] theorem mem_slice2D_iff {y : ℝ} {z : Fin 2 → ℝ} :
    z ∈ slice2D y ↔ ![y, z 0, z 1] ∈ example1Polytope := by rfl

/-- Linear-inequality characterization of `slice2D y`. -/
theorem mem_slice2D_iff_ineq {y : ℝ} {z : Fin 2 → ℝ} :
    z ∈ slice2D y ↔
      0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 + z 1 ≤ 2 * y ∧ 6 * y + z 0 + 5 * z 1 ≤ 24 := by
  simp [mem_slice2D_iff, mem_example1Polytope_iff]

/-- Identification of `(slicingSpace _ ![y] : Set (Fin 3 → ℝ)) ∩ example1Polytope` with
`slice2D y`. -/
theorem mem_slicingSpace_inter_example1Polytope_iff (y : ℝ) (x : Fin 3 → ℝ) :
    x ∈ (slicingSpace (by decide : 1 ≤ 3) ![y] : Set (Fin 3 → ℝ)) ∩ example1Polytope ↔
      x 0 = y ∧ ![x 1, x 2] ∈ slice2D y := by
  have hx : ![x 0, ![x 1, x 2] 0, ![x 1, x 2] 1] = x := by ext i; fin_cases i <;> rfl
  rw [Set.mem_inter_iff, SetLike.mem_coe, mem_slicingSpace_iff, mem_slice2D_iff]
  refine ⟨fun ⟨hp, hxP⟩ ↦ ?_, fun ⟨hx0, hm⟩ ↦ ?_⟩
  · have hx0 : x 0 = y := by simpa [projPrefix_apply] using congrFun hp 0
    exact ⟨hx0, by rwa [← hx0, hx]⟩
  · exact ⟨by ext i; rw [Fin.eq_zero i]; simp [projPrefix_apply, hx0], by rwa [← hx0, hx] at hm⟩

/-- Exact description of `slice2D 0`. -/
theorem slice2D_zero : slice2D 0 = {0} := by
  ext z; rw [mem_slice2D_iff_ineq, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ by ext i; fin_cases i <;> simp <;> linarith, fun h ↦ by simp [h]⟩

/-- Exact description of `slice2D 1`. -/
theorem slice2D_one : slice2D 1 = {z | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 + z 1 ≤ 2} := by
  ext z; rw [mem_slice2D_iff_ineq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩

/-- Exact description of `slice2D 2`. -/
theorem slice2D_two : slice2D 2 = {z | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 + z 1 ≤ 4} := by
  ext z; rw [mem_slice2D_iff_ineq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩

/-- Exact description of `slice2D 3`. -/
theorem slice2D_three : slice2D 3 = {z | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 + 5 * z 1 ≤ 6} := by
  ext z; rw [mem_slice2D_iff_ineq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, by linarith⟩,
    fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩

/-- Exact description of `slice2D 4`. -/
theorem slice2D_four : slice2D 4 = {0} := by
  ext z; rw [mem_slice2D_iff_ineq, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ by ext i; fin_cases i <;> simp <;> linarith,
    fun h ↦ by rw [h]; norm_num⟩

private lemma volume_real_orderPolytope_fin (d : ℕ) :
    MeasureTheory.Measure.real MeasureTheory.volume (Order.orderPolytope (Fin d)) =
      1 / ((d.factorial : ℕ) : ℝ) := by
  have hnorm := LatticePolytope.normalizedVolume_orderPolytope_fin d
  rw [LatticePolytope.normalizedVolume_def, Fintype.card_fin] at hnorm
  have hfac : ((d.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp [hfac]; linarith

private lemma volume_real_image_toLin' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S : Set (Fin d → ℝ)) :
    MeasureTheory.Measure.real MeasureTheory.volume (M.toLin' '' S) =
      |M.det| * MeasureTheory.Measure.real MeasureTheory.volume S := by
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    MeasureTheory.Measure.real]

private lemma mem_orderPolytope_fin_two {a b : ℝ} (h0 : 0 ≤ a) (h01 : a ≤ b) (h1 : b ≤ 1) :
    ![a, b] ∈ Order.orderPolytope (Fin 2) := by
  rw [Order.mem_orderPolytope_iff_monotone]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith)

private lemma mem_orderPolytope_fin_three {a b c : ℝ}
    (h0 : 0 ≤ a) (h01 : a ≤ b) (h12 : b ≤ c) (h2 : c ≤ 1) :
    ![a, b, c] ∈ Order.orderPolytope (Fin 3) := by
  rw [Order.mem_orderPolytope_iff_monotone]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith)

private lemma volume_real_slice2D_triangle (b : ℝ) (hb : 0 < b + 1) (S : Set (Fin 2 → ℝ))
    (hS : S = {z : Fin 2 → ℝ | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 + b * z 1 ≤ b + 1}) :
    MeasureTheory.Measure.real MeasureTheory.volume S = (b + 1) / 2 := by
  have himg : !![-b, b + 1; 1, 0].toLin' '' Order.orderPolytope (Fin 2) = S := by
    ext z; rw [hS, Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨w, hw, rfl⟩; rw [Order.mem_orderPolytope_iff_monotone] at hw
      have h0 : 0 ≤ w 0 := (hw.1 0).1
      have h01 : w 0 ≤ w 1 := hw.2 (by decide : (0 : Fin 2) ≤ 1)
      have h1 : w 1 ≤ 1 := (hw.1 1).2
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨![z 1, (z 0 + b * z 1) / (b + 1)],
        mem_orderPolytope_fin_two h1 ((le_div_iff₀ hb).mpr (by nlinarith))
          ((div_le_one hb).mpr h3), ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hb.ne']; ring
  rw [← himg, volume_real_image_toLin', volume_real_orderPolytope_fin, Matrix.det_fin_two_of]
  rw [mul_zero, mul_one, zero_sub, abs_neg, abs_of_pos hb]; norm_num; ring

/-- The 2D Lebesgue volume of `slice2D 0` is `0`. -/
theorem slice2D_zero_volume :
    MeasureTheory.Measure.real MeasureTheory.volume (slice2D 0) = 0 := by
  rw [slice2D_zero, MeasureTheory.Measure.real, MeasureTheory.measure_singleton,
    ENNReal.toReal_zero]

/-- The 2D Lebesgue volume of `slice2D 1` is `1`. -/
theorem slice2D_one_volume :
    MeasureTheory.Measure.real MeasureTheory.volume (slice2D 1) = 1 := by
  have h := volume_real_slice2D_triangle 1 (by norm_num) (slice2D 1)
    (by rw [slice2D_one]; ext z; simp; norm_num)
  norm_num at h; exact h

/-- The 2D Lebesgue volume of `slice2D 2` is `4`. -/
theorem slice2D_two_volume :
    MeasureTheory.Measure.real MeasureTheory.volume (slice2D 2) = 4 := by
  have hsmul : slice2D 2 = (2 : ℝ) • slice2D 1 := by
    ext z; simp only [Set.mem_smul_set, slice2D_one, slice2D_two, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(1 / 2 : ℝ) • z, ⟨by dsimp; linarith, by dsimp; linarith,
      by dsimp; linarith⟩, by ext i; fin_cases i <;> simp⟩, ?_⟩
    rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  rw [hsmul, MeasureTheory.Measure.real, MeasureTheory.Measure.addHaar_smul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← MeasureTheory.Measure.real, slice2D_one_volume]
  norm_num

/-- The 2D Lebesgue volume of `slice2D 3` is `3`. -/
theorem slice2D_three_volume :
    MeasureTheory.Measure.real MeasureTheory.volume (slice2D 3) = 3 := by
  have h := volume_real_slice2D_triangle 5 (by norm_num) (slice2D 3)
    (by rw [slice2D_three]; ext z; norm_num)
  norm_num at h; exact h

/-- The 2D Lebesgue volume of `slice2D 4` is `0`. -/
theorem slice2D_four_volume :
    MeasureTheory.Measure.real MeasureTheory.volume (slice2D 4) = 0 := by
  rw [slice2D_four, MeasureTheory.Measure.real, MeasureTheory.measure_singleton,
    ENNReal.toReal_zero]

/-- The 3D Lebesgue volume of `example1Polytope` is `8`. -/
theorem example1Polytope_volume :
    MeasureTheory.Measure.real MeasureTheory.volume example1Polytope = 8 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![-1, -1, 4; -4, 6, 0; 2, 0, 0]
  have himg : M.toLin' '' Order.orderPolytope (Fin 3) = example1Polytope := by
    ext x; rw [Set.mem_image, mem_example1Polytope_iff]; constructor
    · rintro ⟨w, hw, rfl⟩; rw [Order.mem_orderPolytope_iff_monotone] at hw
      have h0 : 0 ≤ w 0 := (hw.1 0).1; have h01 : w 0 ≤ w 1 := hw.2 (by decide : (0 : Fin 3) ≤ 1)
      have h12 : w 1 ≤ w 2 := hw.2 (by decide : (1 : Fin 3) ≤ 2); have h2 : w 2 ≤ 1 := (hw.1 2).2
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨![x 2 / 2, (x 1 + 2 * x 2) / 6, (6 * x 0 + x 1 + 5 * x 2) / 24],
        mem_orderPolytope_fin_three (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
      ext i; fin_cases i <;>
        simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [← himg, volume_real_image_toLin', volume_real_orderPolytope_fin]
  rw [show M.det = -48 by simp [M, Matrix.det_fin_three]; norm_num]; norm_num

/-- Slice-volume sum identity for `example1Polytope`: the 2D Lebesgue volumes of `slice2D 0`
through `slice2D 4` equal `0, 1, 4, 3, 0` and sum to `8`. -/
theorem example1Polytope_slice_volume_sum :
    (∑ y ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
        MeasureTheory.Measure.real MeasureTheory.volume (slice2D (y : ℝ))) =
      MeasureTheory.Measure.real MeasureTheory.volume example1Polytope := by
  simp [slice2D_zero_volume, slice2D_one_volume, slice2D_two_volume, slice2D_three_volume,
    slice2D_four_volume, example1Polytope_volume]; norm_num

end Example1

end Papers.arxiv_1509_07597
