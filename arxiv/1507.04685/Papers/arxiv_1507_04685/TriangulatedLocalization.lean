module

public import PaperLib.CategoryTheory.Localization.LocalizingClass
public import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated

/-!
# Triangulated Categories and Categorical Localization via Regular Roofs

This module formalizes Section 3 ("Triangulated Categories") and Section 4 ("The Localization of A
Category") of Selcan Aksoy, *Composition of Roofs in Derived Category* (`arXiv:1507.04685v1`), over
Mathlib's canonical pretriangulated and triangulated category classes
(`CategoryTheory.Pretriangulated`, `CategoryTheory.IsTriangulated`) and `PaperLib`'s two-sided
localizing classes and right-fraction localization
(`PaperLib.CategoryTheory.MorphismProperty.IsLocalizingClass`,
`CategoryTheory.MorphismProperty.RightFraction`,
`PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_1507_04685.CategoryTheory`:

- **Krause's zero-identity triangle and equivalence with Verdier's contractible triangle**:
  - `Pretriangulated.zeroIdTriangle`, `Pretriangulated.zeroIdTriangle_def`,
    `Pretriangulated.zeroIdTriangle_obj₁`, `Pretriangulated.zeroIdTriangle_obj₂`,
    `Pretriangulated.zeroIdTriangle_obj₃`, `Pretriangulated.zeroIdTriangle_mor₁`,
    `Pretriangulated.zeroIdTriangle_mor₂`, `Pretriangulated.zeroIdTriangle_mor₃`.
  - `Pretriangulated.forall_contractibleTriangle_mem_iff`,
    `Pretriangulated.forall_contractibleTriangle_mem_iff_zeroIdTriangle`,
    `Pretriangulated.zeroIdTriangle_distinguished`,
    `Pretriangulated.mk_zero_id_zero_mem_distTriang`,
    `Pretriangulated.ofKrauseAxioms`, `Pretriangulated.ofKrauseAxioms_distinguishedTriangles`.
- **Krause's four-row octahedral axiom and characterization of `IsTriangulated`**:
  - `exists_octahedral_triangle`, `isTriangulated_iff_exists_octahedral_triangle`.
- **Opposite of an additive pretriangulated and triangulated category**:
  - `Pretriangulated.hasBinaryBiproducts_op`, `Pretriangulated.pretriangulatedOp`,
    `Pretriangulated.hasBinaryBiproducts_op_of_pretriangulated`,
    `Pretriangulated.isTriangulated_op`.
- **Krause's four-axiom characterization of localizing classes**:
  - `MorphismProperty.isLocalizingClass_iff_krause_axioms`.
- **Universal categorical localization and unconditional existence**:
  - `MorphismProperty.isInvertedBy_Q_and_isLocalization`,
    `MorphismProperty.existsUnique_factor_through_constructed_localization`,
    `MorphismProperty.exists_strict_localization`.
- **Regular roofs, fractions $g \circ f^{-1}$, functor action $f \mapsto (\mathrm{id}_A, f)$, and
  common-refinement equivalence**:
  - `MorphismProperty.RightFraction.map_eq_inv_map_s_comp_map_f`,
    `MorphismProperty.RightFraction.exists_rightFraction_eq_inv_comp`,
    `MorphismProperty.RightFraction.map_eq_iff_exists_common_roof`,
    `MorphismProperty.RightFraction.inv_map_s_comp_map_f_eq_iff_exists_common_roof`.
  - `MorphismProperty.RightFraction.Localization.Q_obj_bijective`,
    `MorphismProperty.RightFraction.Localization.Q_map_eq_homMk_ofHom`,
    `MorphismProperty.RightFraction.Localization.Q_map_eq_homMk_id`,
    `MorphismProperty.RightFraction.Localization.homMk_eq_inv_map_s_comp_map_f`,
    `MorphismProperty.RightFraction.Localization.exists_rightFraction_rep`,
    `MorphismProperty.RightFraction.Localization.homMk_eq_iff_exists_common_roof`,
    `MorphismProperty.RightFraction.Localization.inverts_Q_of_isLocalizingClass`,
    `MorphismProperty.RightFraction.Localization.isLocalization_Q`,
    `MorphismProperty.RightFraction.Localization.existsUnique_lift_Q`.

## Source correspondence

All declarations below live under `Papers.arxiv_1507_04685.CategoryTheory`.

- Definition 3.0.4, Clauses (1)–(5) (triangles, morphisms of triangles, Krause's zero-identity
  triangle $0 \to X \xrightarrow{\mathrm{id}} X \to 0$, equivalence with Verdier's contractible
  triangle $X \xrightarrow{\mathrm{id}} X \to 0 \to X[1]$, and pretriangulated axioms):
  `Pretriangulated.zeroIdTriangle`, `Pretriangulated.zeroIdTriangle_def`,
  `Pretriangulated.forall_contractibleTriangle_mem_iff`,
  `Pretriangulated.forall_contractibleTriangle_mem_iff_zeroIdTriangle`,
  `Pretriangulated.zeroIdTriangle_distinguished`,
  `Pretriangulated.mk_zero_id_zero_mem_distTriang`,
  `Pretriangulated.ofKrauseAxioms`, `Pretriangulated.ofKrauseAxioms_distinguishedTriangles`.
- Definition 3.0.4, Clause (6) (the octahedral axiom in four-row commutative diagram form):
  `exists_octahedral_triangle`, `isTriangulated_iff_exists_octahedral_triangle`.
- Remark 3.0.1 (additive, pretriangulated, and triangulated structure on the opposite category
  $\mathcal{A}^{\mathrm{op}}$):
  `Pretriangulated.hasBinaryBiproducts_op`, `Pretriangulated.pretriangulatedOp`,
  `Pretriangulated.hasBinaryBiproducts_op_of_pretriangulated`,
  `Pretriangulated.isTriangulated_op`.
- Definition 4.0.5 (Krause's four axioms for a localizing class $F$):
  `MorphismProperty.isLocalizingClass_iff_krause_axioms`.
- Definition 4.0.6 and Section 4, line 176 (categorical localization $\mathcal{A}[F^{-1}]$,
  strict universal factorization property, and unconditional existence for any class of maps $F$):
  `MorphismProperty.isInvertedBy_Q_and_isLocalization`,
  `MorphismProperty.existsUnique_factor_through_constructed_localization`,
  `MorphismProperty.exists_strict_localization`.
- Definition 4.0.7 and Section 4, line 181 (localization at a localizing class via equivalence
  classes of regular roofs $A \xleftarrow{f} B' \xrightarrow{g} B$ with $f \in F$, written as
  fractions $g \circ f^{-1}$, satisfying the universal property of localization):
  `MorphismProperty.RightFraction.map_eq_inv_map_s_comp_map_f`,
  `MorphismProperty.RightFraction.exists_rightFraction_eq_inv_comp`,
  `MorphismProperty.RightFraction.Localization.Q_obj_bijective`,
  `MorphismProperty.RightFraction.Localization.homMk_eq_inv_map_s_comp_map_f`,
  `MorphismProperty.RightFraction.Localization.exists_rightFraction_rep`,
  `MorphismProperty.RightFraction.Localization.inverts_Q_of_isLocalizingClass`,
  `MorphismProperty.RightFraction.Localization.isLocalization_Q`,
  `MorphismProperty.RightFraction.Localization.existsUnique_lift_Q`.
- Remark 4.0.2 (canonical functor $\mathcal{F} : \mathcal{A} \to \mathcal{A}[F^{-1}]$ sending
  $f : A \to B$ to the regular roof $(\mathrm{id}_A, f)$):
  `MorphismProperty.RightFraction.Localization.Q_map_eq_homMk_ofHom`,
  `MorphismProperty.RightFraction.Localization.Q_map_eq_homMk_id`.
- Definition 4.0.8 (equivalence of regular roofs $(f, g)$ and $(f', g')$ via a four-triangle
  commutative refinement diagram with $f'' \in F$):
  `MorphismProperty.RightFraction.Localization.homMk_eq_iff_exists_common_roof`,
  `MorphismProperty.RightFraction.map_eq_iff_exists_common_roof`,
  `MorphismProperty.RightFraction.inv_map_s_comp_map_f_eq_iff_exists_common_roof`.
-/

public section

namespace PaperLib.CategoryTheory.MorphismProperty
export _root_.CategoryTheory.MorphismProperty (IsLocalizingClass isLocalizingClass_iff)
namespace RightFraction
export _root_.CategoryTheory.MorphismProperty.RightFraction
  (rightFractionRel_iff_exists_roof Localization)
namespace Localization
export _root_.CategoryTheory.MorphismProperty.RightFraction.Localization
  (Q homMk Q_map homMk_eq homMk_eq_hom_mk homMk_eq_iff_rightFractionRel existsUnique_lift)
namespace Hom
export _root_.CategoryTheory.MorphismProperty.RightFraction.Localization.Hom (mk_surjective)
end Hom
namespace StrictUniversalPropertyFixedTarget
section
open _root_.CategoryTheory.MorphismProperty.RightFraction.Localization
export StrictUniversalPropertyFixedTarget (inverts)
end
end StrictUniversalPropertyFixedTarget
end Localization
end RightFraction
end PaperLib.CategoryTheory.MorphismProperty

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Preadditive ZeroObject

namespace Papers.arxiv_1507_04685.CategoryTheory

universe v₁ u₁ v₂ u₂

/-! ### Section 3: Pre-triangulated and triangulated categories -/

namespace Pretriangulated

open _root_.CategoryTheory.Pretriangulated

section ZeroIdTriangle

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [HasZeroMorphisms C]

/-- The zero-identity triangle `0 ⟶ X ⟶ X ⟶ 0⟦1⟧` with middle morphism `𝟙 X` and zero boundary
morphisms, whose fourth object `(0 : C)⟦1⟧` is canonically zero under any additive shift. -/
@[expose]
noncomputable def zeroIdTriangle (X : C) : Triangle C :=
  Triangle.mk (0 : (0 : C) ⟶ X) (𝟙 X) (0 : X ⟶ (0 : C)⟦(1 : ℤ)⟧)

/-- Definitional unfolding of `CategoryTheory.Pretriangulated.zeroIdTriangle`. -/
theorem zeroIdTriangle_def (X : C) :
    zeroIdTriangle X = Triangle.mk (0 : (0 : C) ⟶ X) (𝟙 X) (0 : X ⟶ (0 : C)⟦(1 : ℤ)⟧) :=
  rfl

@[simp, grind =]
theorem zeroIdTriangle_obj₁ (X : C) : (zeroIdTriangle X).obj₁ = (0 : C) :=
  rfl

@[simp, grind =]
theorem zeroIdTriangle_obj₂ (X : C) : (zeroIdTriangle X).obj₂ = X :=
  rfl

@[simp, grind =]
theorem zeroIdTriangle_obj₃ (X : C) : (zeroIdTriangle X).obj₃ = X :=
  rfl

@[simp, grind =]
theorem zeroIdTriangle_mor₁ (X : C) : (zeroIdTriangle X).mor₁ = (0 : (0 : C) ⟶ X) :=
  rfl

@[simp, grind =]
theorem zeroIdTriangle_mor₂ (X : C) : (zeroIdTriangle X).mor₂ = 𝟙 X :=
  rfl

@[simp, grind =]
theorem zeroIdTriangle_mor₃ (X : C) :
    (zeroIdTriangle X).mor₃ = (0 : X ⟶ (0 : C)⟦(1 : ℤ)⟧) :=
  rfl

end ZeroIdTriangle

section KrauseAxioms

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- In a preadditive category `C` with zero object and additive `ℤ`-shift, any isomorphism-closed
and rotation-closed class `S` of triangles contains Verdier's contractible triangles
`contractibleTriangle X` (`X ⟶ X ⟶ 0 ⟶ X⟦1⟧`) for all `X` if and only if it contains Krause's
zero-identity triangles `0 ⟶ X ⟶ X ⟶ 0⟦1⟧` for all `X`. -/
theorem forall_contractibleTriangle_mem_iff (S : Set (Triangle C))
    (hiso : ∀ T₁ ∈ S, ∀ T₂ (_ : T₂ ≅ T₁), T₂ ∈ S)
    (hrot : ∀ T, T ∈ S ↔ T.rotate ∈ S) :
    (∀ X : C, contractibleTriangle X ∈ S) ↔
      (∀ X : C, Triangle.mk (0 : (0 : C) ⟶ X) (𝟙 X) (0 : X ⟶ (0 : C)⟦(1 : ℤ)⟧) ∈ S) := by
  constructor
  · intro hS X
    have hrot_inv : (contractibleTriangle X).invRotate ∈ S :=
      (hrot (contractibleTriangle X).invRotate).mpr
        (hiso (contractibleTriangle X) (hS X) _ (invRotCompRot.app (contractibleTriangle X)))
    have hZ₁ : IsZero ((0 : C)⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧) :=
      Functor.map_isZero (shiftFunctor C (1 : ℤ))
        (Functor.map_isZero (shiftFunctor C (-1 : ℤ)) (isZero_zero C))
    refine hiso _ hrot_inv _
      (Triangle.isoMk _ _ ((shiftFunctor C (-1 : ℤ)).mapZeroObject).symm (Iso.refl X) (Iso.refl X)
        ((isZero_zero C).eq_of_src _ _) rfl (hZ₁.eq_of_tgt _ _))
  · intro hS X
    let Z₀ : Triangle C := Triangle.mk (0 : (0 : C) ⟶ X) (𝟙 X) (0 : X ⟶ (0 : C)⟦(1 : ℤ)⟧)
    have hZ₀_rot : Z₀.rotate ∈ S := (hrot Z₀).mp (hS X)
    have hZ₁ : IsZero ((0 : C)⟦(1 : ℤ)⟧) :=
      Functor.map_isZero (shiftFunctor C (1 : ℤ)) (isZero_zero C)
    exact hiso _ hZ₀_rot _
      (Triangle.isoMk _ _ (Iso.refl X) (Iso.refl X) ((shiftFunctor C (1 : ℤ)).mapZeroObject).symm
        rfl (hZ₁.eq_of_tgt _ _) ((isZero_zero C).eq_of_src _ _))

/-- Reformulation of `forall_contractibleTriangle_mem_iff` in terms of `zeroIdTriangle`. -/
theorem forall_contractibleTriangle_mem_iff_zeroIdTriangle (S : Set (Triangle C))
    (hiso : ∀ T₁ ∈ S, ∀ T₂ (_ : T₂ ≅ T₁), T₂ ∈ S)
    (hrot : ∀ T, T ∈ S ↔ T.rotate ∈ S) :
    (∀ X : C, contractibleTriangle X ∈ S) ↔ (∀ X : C, zeroIdTriangle X ∈ S) :=
  forall_contractibleTriangle_mem_iff S hiso hrot

/-- In any pretriangulated category `C`, the triangle `0 ⟶ X ⟶ X ⟶ 0⟦1⟧` with middle morphism
`𝟙 X` is distinguished. -/
theorem mk_zero_id_zero_mem_distTriang [Pretriangulated C] (X : C) :
    Triangle.mk (0 : (0 : C) ⟶ X) (𝟙 X) (0 : X ⟶ (0 : C)⟦(1 : ℤ)⟧) ∈ distTriang C :=
  contractible_distinguished₁ X

/-- In any pretriangulated category `C`, `zeroIdTriangle X` is a distinguished triangle for every
object `X : C`. -/
theorem zeroIdTriangle_distinguished [Pretriangulated C] (X : C) :
    zeroIdTriangle X ∈ distTriang C :=
  contractible_distinguished₁ X

/-- Constructs a `Pretriangulated` structure on a preadditive category `C` with zero object and
additive `ℤ`-shift from Krause's five axioms for a class `S` of exact triangles, using
`zeroIdTriangle X ∈ S` in place of `contractibleTriangle X ∈ S`. -/
@[expose, instance_reducible]
def ofKrauseAxioms (S : Set (Triangle C))
    (hiso : ∀ T₁ ∈ S, ∀ T₂ (_ : T₂ ≅ T₁), T₂ ∈ S)
    (hzero : ∀ X : C, zeroIdTriangle X ∈ S)
    (hcocone : ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ S)
    (hrot : ∀ T : Triangle C, T ∈ S ↔ T.rotate ∈ S)
    (hcomplete : ∀ (T₁ T₂ : Triangle C), T₁ ∈ S → T₂ ∈ S →
      ∀ (k₁ : T₁.obj₁ ⟶ T₂.obj₁) (k₂ : T₁.obj₂ ⟶ T₂.obj₂),
        T₁.mor₁ ≫ k₂ = k₁ ≫ T₂.mor₁ →
        ∃ k₃ : T₁.obj₃ ⟶ T₂.obj₃,
          T₁.mor₂ ≫ k₃ = k₂ ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ k₁⟦(1 : ℤ)⟧' = k₃ ≫ T₂.mor₃) :
    Pretriangulated C where
  distinguishedTriangles := S
  isomorphic_distinguished := hiso
  contractible_distinguished :=
    (forall_contractibleTriangle_mem_iff_zeroIdTriangle S hiso hrot).mpr hzero
  distinguished_cocone_triangle := hcocone
  rotate_distinguished_triangle := hrot
  complete_distinguished_triangle_morphism := hcomplete

theorem ofKrauseAxioms_distinguishedTriangles (S : Set (Triangle C))
    (hiso : ∀ T₁ ∈ S, ∀ T₂ (_ : T₂ ≅ T₁), T₂ ∈ S)
    (hzero : ∀ X : C, zeroIdTriangle X ∈ S)
    (hcocone : ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ S)
    (hrot : ∀ T : Triangle C, T ∈ S ↔ T.rotate ∈ S)
    (hcomplete : ∀ (T₁ T₂ : Triangle C), T₁ ∈ S → T₂ ∈ S →
      ∀ (k₁ : T₁.obj₁ ⟶ T₂.obj₁) (k₂ : T₁.obj₂ ⟶ T₂.obj₂),
        T₁.mor₁ ≫ k₂ = k₁ ≫ T₂.mor₁ →
        ∃ k₃ : T₁.obj₃ ⟶ T₂.obj₃,
          T₁.mor₂ ≫ k₃ = k₂ ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ k₁⟦(1 : ℤ)⟧' = k₃ ≫ T₂.mor₃) :
    (ofKrauseAxioms S hiso hzero hcocone hrot hcomplete).distinguishedTriangles = S :=
  rfl

end KrauseAxioms

end Pretriangulated

section OctahedralAxiom

open _root_.CategoryTheory.Pretriangulated _root_.CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Krause's four-row octahedral axiom in a triangulated category `C`: given distinguished
triangles `(f₁, f₂, f₃)` (`X ⟶ Y ⟶ U ⟶ X⟦1⟧`), `(g₁, g₂, g₃)` (`Y ⟶ Z ⟶ W ⟶ Y⟦1⟧`), and
`(h₁, h₂, h₃)` (`X ⟶ Z ⟶ V ⟶ X⟦1⟧`) with `h₁ = f₁ ≫ g₁`, there exists a distinguished triangle
`(k₁, k₂, k₃)` (`U ⟶ V ⟶ W ⟶ U⟦1⟧`) making all squares of the four-row octahedral diagram
commute. -/
theorem exists_octahedral_triangle [IsTriangulated C]
    {X Y Z U V W : C} {f₁ : X ⟶ Y} {f₂ : Y ⟶ U} {f₃ : U ⟶ X⟦(1 : ℤ)⟧}
    {g₁ : Y ⟶ Z} {g₂ : Z ⟶ W} {g₃ : W ⟶ Y⟦(1 : ℤ)⟧}
    {h₁ : X ⟶ Z} {h₂ : Z ⟶ V} {h₃ : V ⟶ X⟦(1 : ℤ)⟧}
    (hf : Triangle.mk f₁ f₂ f₃ ∈ distTriang C)
    (hg : Triangle.mk g₁ g₂ g₃ ∈ distTriang C)
    (hh : Triangle.mk h₁ h₂ h₃ ∈ distTriang C)
    (hh₁ : h₁ = f₁ ≫ g₁) :
    ∃ (k₁ : U ⟶ V) (k₂ : V ⟶ W) (k₃ : W ⟶ U⟦(1 : ℤ)⟧),
      Triangle.mk k₁ k₂ k₃ ∈ distTriang C ∧
      f₂ ≫ k₁ = g₁ ≫ h₂ ∧
      k₁ ≫ h₃ = f₃ ∧
      h₂ ≫ k₂ = g₂ ∧
      h₃ ≫ f₁⟦(1 : ℤ)⟧' = k₂ ≫ g₃ ∧
      k₃ = g₃ ≫ f₂⟦(1 : ℤ)⟧' := by
  let O := someOctahedron hh₁.symm hf hg hh
  exact ⟨O.m₁, O.m₃, g₃ ≫ f₂⟦(1 : ℤ)⟧', O.mem, O.comm₁, O.comm₂, O.comm₃, O.comm₄, rfl⟩

variable (C) in
/-- A pretriangulated category `C` is triangulated if and only if it satisfies Krause's four-row
octahedral diagram condition for every composable pair of morphisms equipped with distinguished
triangles. -/
theorem isTriangulated_iff_exists_octahedral_triangle :
    IsTriangulated C ↔
      ∀ ⦃X Y Z U V W : C⦄ {f₁ : X ⟶ Y} {f₂ : Y ⟶ U} {f₃ : U ⟶ X⟦(1 : ℤ)⟧}
        {g₁ : Y ⟶ Z} {g₂ : Z ⟶ W} {g₃ : W ⟶ Y⟦(1 : ℤ)⟧}
        {h₁ : X ⟶ Z} {h₂ : Z ⟶ V} {h₃ : V ⟶ X⟦(1 : ℤ)⟧},
        Triangle.mk f₁ f₂ f₃ ∈ distTriang C →
        Triangle.mk g₁ g₂ g₃ ∈ distTriang C →
        Triangle.mk h₁ h₂ h₃ ∈ distTriang C →
        h₁ = f₁ ≫ g₁ →
        ∃ (k₁ : U ⟶ V) (k₂ : V ⟶ W) (k₃ : W ⟶ U⟦(1 : ℤ)⟧),
          Triangle.mk k₁ k₂ k₃ ∈ distTriang C ∧
          f₂ ≫ k₁ = g₁ ≫ h₂ ∧
          k₁ ≫ h₃ = f₃ ∧
          h₂ ≫ k₂ = g₂ ∧
          h₃ ≫ f₁⟦(1 : ℤ)⟧' = k₂ ≫ g₃ ∧
          k₃ = g₃ ≫ f₂⟦(1 : ℤ)⟧' where
  mp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hg hh hh₁ :=
    exists_octahedral_triangle hf hg hh hh₁
  mpr H :=
    { octahedron_axiom := by
        intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
        obtain ⟨k₁, k₂, _, hmem, hc₁, hc₂, hc₃, hc₄, rfl⟩ := H h₁₂ h₂₃ h₁₃ comm.symm
        exact ⟨{ m₁ := k₁, m₃ := k₂, comm₁ := hc₁, comm₂ := hc₂,
                 comm₃ := hc₃, comm₄ := hc₄, mem := hmem }⟩ }

end OctahedralAxiom

namespace Pretriangulated

section OppositePretriangulated

open _root_.CategoryTheory.Pretriangulated
open _root_.CategoryTheory.Pretriangulated.Opposite

/-- If a category `C` with zero morphisms has binary biproducts, then its opposite category `Cᵒᵖ`
also has binary biproducts. -/
theorem hasBinaryBiproducts_op (C : Type*) [Category* C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] : HasBinaryBiproducts Cᵒᵖ :=
  inferInstance

variable (C : Type*) [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For any pretriangulated category `C`, its opposite category `Cᵒᵖ` carries a canonical
pretriangulated structure. -/
@[instance_reducible]
noncomputable def pretriangulatedOp : Pretriangulated Cᵒᵖ :=
  inferInstance

/-- For any pretriangulated category `C`, the opposite category `Cᵒᵖ` has binary biproducts (and is
therefore additive). -/
theorem hasBinaryBiproducts_op_of_pretriangulated : HasBinaryBiproducts Cᵒᵖ :=
  inferInstance

/-- If `C` is a triangulated category, then its opposite category `Cᵒᵖ` is also triangulated. -/
theorem isTriangulated_op [IsTriangulated C] : IsTriangulated Cᵒᵖ :=
  inferInstance

end OppositePretriangulated

end Pretriangulated

/-! ### Section 4: Localizing classes, universal localization, and regular roofs -/

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty
open PaperLib.CategoryTheory.MorphismProperty

section KrauseLocalizingClass

variable {C : Type u₁} [Category.{v₁} C]

/-- Equivalence between `PaperLib.CategoryTheory.MorphismProperty.IsLocalizingClass` and Krause's
four axioms for a localizing class `F` on a category `C`:
(1) closure under composition,
(2) containment of all identity morphisms,
(3) simultaneous right and left Ore square completion for every morphism `f : A ⟶ B` in `F` and
every pair of morphisms `B' ⟶ B` and `A ⟶ A''`, and
(4) equivalence between precomposition equalization and postcomposition equalization by arrows in
`F`. -/
theorem isLocalizingClass_iff_krause_axioms (F : _root_.CategoryTheory.MorphismProperty C) :
    IsLocalizingClass F ↔
      (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), F f → F g → F (f ≫ g)) ∧
      (∀ (A : C), F (𝟙 A)) ∧
      (∀ ⦃A B : C⦄ (f : A ⟶ B), F f → ∀ ⦃B' A'' : C⦄ (u : B' ⟶ B) (v : A ⟶ A''),
        (∃ (A' : C) (u' : A' ⟶ A) (f' : A' ⟶ B'), F f' ∧ f' ≫ u = u' ≫ f) ∧
        (∃ (B'' : C) (v'' : B ⟶ B'') (f'' : A'' ⟶ B''), F f'' ∧ v ≫ f'' = f ≫ v'')) ∧
      (∀ ⦃A B : C⦄ (f g : A ⟶ B),
        (∃ (A' : C) (h : A' ⟶ A), F h ∧ h ≫ f = h ≫ g) ↔
          (∃ (B'' : C) (k : B ⟶ B''), F k ∧ f ≫ k = g ≫ k)) := by
  rw [isLocalizingClass_iff]
  constructor
  · rintro ⟨hMult, hore_r, hore_l, hcan_l, hcan_r⟩
    have : F.IsMultiplicative := hMult
    exact
      ⟨fun _ _ _ f g hf hg ↦ F.comp_mem f g hf hg,
       fun A ↦ F.id_mem A,
       fun _ _ _ hf _ _ u v ↦ ⟨hore_r hf u, hore_l hf v⟩,
       fun _ _ f g ↦
         ⟨fun ⟨_, h, hh, heq⟩ ↦ hcan_l f g h hh heq,
          fun ⟨_, k, hk, heq⟩ ↦ hcan_r f g k hk heq⟩⟩
  · rintro ⟨hcomp, hid, hore, hcan⟩
    have hId : F.ContainsIdentities := ⟨hid⟩
    have hComp : F.IsStableUnderComposition := ⟨fun _ _ hf hg ↦ hcomp _ _ hf hg⟩
    exact
      ⟨{ toContainsIdentities := hId, toIsStableUnderComposition := hComp },
       fun {A _ _ f} hf u ↦ (hore f hf u (𝟙 A)).1,
       fun {_ B _ f} hf v ↦ (hore f hf (𝟙 B) v).2,
       fun {_ _ _} f₁ f₂ h hh heq ↦ (hcan f₁ f₂).mp ⟨_, h, hh, heq⟩,
       fun {_ _ _} f₁ f₂ k hk heq ↦ (hcan f₁ f₂).mpr ⟨_, k, hk, heq⟩⟩

end KrauseLocalizingClass

section ConstructedLocalization

variable {C : Type u₁} [Category.{v₁} C]

/-- For any category `C` and any morphism property `F : MorphismProperty C`, the canonical functor
`F.Q : C ⥤ F.Localization` inverts every morphism in `F` and is a categorical localization of `C`
with respect to `F`. -/
theorem isInvertedBy_Q_and_isLocalization (F : _root_.CategoryTheory.MorphismProperty C) :
    F.IsInvertedBy F.Q ∧ F.Q.IsLocalization F :=
  ⟨F.Q_inverts, inferInstance⟩

/-- Strict universal property of the constructed localization `F.Q : C ⥤ F.Localization`: for any
category `B` and any functor `G : C ⥤ B` that sends every morphism in `F` to an isomorphism, `G`
factors strictly and uniquely through `F.Q`. -/
theorem existsUnique_factor_through_constructed_localization
    (F : _root_.CategoryTheory.MorphismProperty C)
    {B : Type*} [Category* B] (G : C ⥤ B) (hG : F.IsInvertedBy G) :
    ∃! (G' : F.Localization ⥤ B), F.Q ⋙ G' = G :=
  ⟨_root_.CategoryTheory.Localization.Construction.lift G hG,
   _root_.CategoryTheory.Localization.Construction.fac G hG,
   fun G' hG' ↦ _root_.CategoryTheory.Localization.Construction.uniq G' _
     (hG'.trans (_root_.CategoryTheory.Localization.Construction.fac G hG).symm)⟩

/-- Unconditional existence of a strict universal localization: for every category `C` and every
morphism property `F : MorphismProperty C`, there exist a localized category `D` and a functor
`L : C ⥤ D` inverting `F` such that `L.IsLocalization F` holds and every `F`-inverting functor into
any category `B` factors strictly and uniquely through `L`. -/
theorem exists_strict_localization (F : _root_.CategoryTheory.MorphismProperty C) :
    ∃ (D : Type u₁) (_ : Category.{max u₁ v₁} D) (L : C ⥤ D),
      F.IsInvertedBy L ∧ L.IsLocalization F ∧
      ∀ {B : Type u₂} [Category.{v₂} B] (G : C ⥤ B),
        F.IsInvertedBy G → ∃! (G' : D ⥤ B), L ⋙ G' = G :=
  ⟨F.Localization, inferInstance, F.Q, F.Q_inverts, inferInstance,
    fun G hG ↦ existsUnique_factor_through_constructed_localization F G hG⟩

end ConstructedLocalization

namespace RightFraction

open _root_.CategoryTheory.MorphismProperty.RightFraction
open PaperLib.CategoryTheory.MorphismProperty.RightFraction

section GeneralLocalization

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : _root_.CategoryTheory.MorphismProperty C}

/-- Under any localization functor `L : C ⥤ D` for `F`, the morphism induced by a regular roof
`r : F.RightFraction A B` (`A ⟵ r.X' ⟶ B` with `r.s ∈ F`) is the fraction
`inv (L.map r.s) ≫ L.map r.f` ($g \circ f^{-1}$). -/
theorem map_eq_inv_map_s_comp_map_f (L : C ⥤ D) [L.IsLocalization F] {A B : C}
    (r : F.RightFraction A B) :
    r.map L (_root_.CategoryTheory.Localization.inverts L F) = inv (L.map r.s) ≫ L.map r.f := by
  rw [← cancel_epi (L.map r.s), map_s_comp_map, IsIso.hom_inv_id_assoc]

/-- When `F` admits a right calculus of fractions (in particular when `F` is a localizing class),
every morphism `u : L.obj A ⟶ L.obj B` in any localization `L : C ⥤ D` of `C` at `F` is represented
as a fraction `inv (L.map r.s) ≫ L.map r.f` by some regular roof `r : F.RightFraction A B`. -/
theorem exists_rightFraction_eq_inv_comp [F.HasRightCalculusOfFractions]
    (L : C ⥤ D) [L.IsLocalization F] {A B : C} (u : L.obj A ⟶ L.obj B) :
    ∃ r : F.RightFraction A B, u = inv (L.map r.s) ≫ L.map r.f := by
  obtain ⟨r, rfl⟩ := _root_.CategoryTheory.Localization.exists_rightFraction L F u
  exact ⟨r, map_eq_inv_map_s_comp_map_f L r⟩

/-- Under any localization functor `L : C ⥤ D` for `F` admitting a right calculus of fractions, two
regular roofs `r₁, r₂ : F.RightFraction A B` induce the same morphism in `D` if and only if they
admit a common four-triangle refinement with left leg `f''` in `F`. -/
theorem map_eq_iff_exists_common_roof [F.HasRightCalculusOfFractions]
    (L : C ⥤ D) [L.IsLocalization F] {A B : C} (r₁ r₂ : F.RightFraction A B) :
    r₁.map L (_root_.CategoryTheory.Localization.inverts L F) =
        r₂.map L (_root_.CategoryTheory.Localization.inverts L F) ↔
      ∃ (B''' : C) (u : B''' ⟶ r₁.X') (v : B''' ⟶ r₂.X') (f'' : B''' ⟶ A) (g'' : B''' ⟶ B),
        F f'' ∧ u ≫ r₁.s = f'' ∧ v ≫ r₂.s = f'' ∧ u ≫ r₁.f = g'' ∧ v ≫ r₂.f = g'' :=
  (_root_.CategoryTheory.MorphismProperty.RightFraction.map_eq_iff L F r₁ r₂).trans
    (rightFractionRel_iff_exists_roof r₁ r₂)

/-- Fraction-form equivalence under any localization functor `L : C ⥤ D` for `F` admitting a right
calculus of fractions: `inv (L.map r₁.s) ≫ L.map r₁.f = inv (L.map r₂.s) ≫ L.map r₂.f` holds if and
only if `r₁` and `r₂` admit a common four-triangle refinement with left leg `f''` in `F`. -/
theorem inv_map_s_comp_map_f_eq_iff_exists_common_roof [F.HasRightCalculusOfFractions]
    (L : C ⥤ D) [L.IsLocalization F] {A B : C} (r₁ r₂ : F.RightFraction A B) :
    inv (L.map r₁.s) ≫ L.map r₁.f = inv (L.map r₂.s) ≫ L.map r₂.f ↔
      ∃ (B''' : C) (u : B''' ⟶ r₁.X') (v : B''' ⟶ r₂.X') (f'' : B''' ⟶ A) (g'' : B''' ⟶ B),
        F f'' ∧ u ≫ r₁.s = f'' ∧ v ≫ r₂.s = f'' ∧ u ≫ r₁.f = g'' ∧ v ≫ r₂.f = g'' := by
  rw [← map_eq_inv_map_s_comp_map_f L r₁, ← map_eq_inv_map_s_comp_map_f L r₂]
  exact map_eq_iff_exists_common_roof L r₁ r₂

end GeneralLocalization

namespace Localization

open PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization

section RightCalculus

variable {C : Type u₁} [Category.{v₁} C] (F : _root_.CategoryTheory.MorphismProperty C)
  [F.HasRightCalculusOfFractions]

/-- The canonical localization functor `RightFraction.Localization.Q F` acts bijectively (as the
identity) on objects. -/
theorem Q_obj_bijective :
    Function.Bijective
      (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).obj :=
  ⟨fun _ _ h ↦ h, fun (Y : C) ↦ ⟨Y, rfl⟩⟩

variable {F}

/-- The canonical functor `RightFraction.Localization.Q F` sends each morphism `f : A ⟶ B` to the
equivalence class of the regular roof `RightFraction.ofHom F f` (`(𝟙 A, f)`). -/
theorem Q_map_eq_homMk_ofHom {A B : C} (f : A ⟶ B) :
    (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).map f =
      homMk (ofHom F f) :=
  Q_map F f

/-- Explicit pair form of `Q_map_eq_homMk_ofHom`: `RightFraction.Localization.Q F` sends `f : A ⟶ B`
to the equivalence class of `RightFraction.mk (𝟙 A) (F.id_mem A) f`. -/
theorem Q_map_eq_homMk_id {A B : C} (f : A ⟶ B) :
    (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).map f =
      homMk (_root_.CategoryTheory.MorphismProperty.RightFraction.mk
        (𝟙 A) (F.id_mem A) f) :=
  Q_map F f

/-- In `RightFraction.Localization F`, the equivalence class `homMk r` of a regular roof
`r : F.RightFraction A B` equals the fraction `inv ((Q F).map r.s) ≫ (Q F).map r.f`
($g \circ f^{-1}$). -/
theorem homMk_eq_inv_map_s_comp_map_f {A B : C} (r : F.RightFraction A B) :
    homMk r =
      inv ((PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).map r.s) ≫
        (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).map r.f := by
  rw [homMk_eq r,
    map_eq_inv_map_s_comp_map_f
      (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F) r]

/-- Every morphism `u : (Q F).obj A ⟶ (Q F).obj B` in `RightFraction.Localization F` is represented
by a regular roof `r : F.RightFraction A B` and decomposes as the fraction
`inv ((Q F).map r.s) ≫ (Q F).map r.f`. -/
theorem exists_rightFraction_rep {A B : C}
    (u : (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).obj A ⟶
      (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).obj B) :
    ∃ r : F.RightFraction A B,
      u = homMk r ∧
        u = inv ((PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).map r.s)
          ≫ (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).map r.f := by
  obtain ⟨r, rfl⟩ := Hom.mk_surjective u
  exact ⟨r, (homMk_eq_hom_mk r).symm, homMk_eq_inv_map_s_comp_map_f r⟩

/-- Two regular roofs `r₁, r₂ : F.RightFraction A B` induce the same morphism in
`RightFraction.Localization F` if and only if there exist an object `B'''` and morphisms
`u : B''' ⟶ r₁.X'`, `v : B''' ⟶ r₂.X'`, `f'' : B''' ⟶ A` in `F`, and `g'' : B''' ⟶ B` making all
four triangles commute. -/
theorem homMk_eq_iff_exists_common_roof {A B : C} (r₁ r₂ : F.RightFraction A B) :
    homMk r₁ = homMk r₂ ↔
      ∃ (B''' : C) (u : B''' ⟶ r₁.X') (v : B''' ⟶ r₂.X') (f'' : B''' ⟶ A) (g'' : B''' ⟶ B),
        F f'' ∧ u ≫ r₁.s = f'' ∧ v ≫ r₂.s = f'' ∧ u ≫ r₁.f = g'' ∧ v ≫ r₂.f = g'' :=
  (homMk_eq_iff_rightFractionRel r₁ r₂).trans (rightFractionRel_iff_exists_roof r₁ r₂)

end RightCalculus

section LocalizingClassSpecialization

variable {C : Type u₁} [Category.{v₁} C] (F : _root_.CategoryTheory.MorphismProperty C)
  [IsLocalizingClass F]

/-- When `F` is a localizing class, the regular-roof localization functor
`RightFraction.Localization.Q F` inverts every morphism in `F`. -/
theorem inverts_Q_of_isLocalizingClass :
    F.IsInvertedBy (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F) :=
  StrictUniversalPropertyFixedTarget.inverts F

/-- When `F` is a localizing class, `RightFraction.Localization.Q F` is a categorical localization
of `C` with respect to `F`. -/
theorem isLocalization_Q :
    (PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F).IsLocalization F :=
  inferInstance

/-- When `F` is a localizing class, every functor `G : C ⥤ B` that sends all morphisms in `F` to
isomorphisms factors strictly and uniquely through `RightFraction.Localization.Q F`. -/
theorem existsUnique_lift_Q {B : Type*} [Category* B]
    (G : C ⥤ B) (hG : F.IsInvertedBy G) :
    ∃! (G' : PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization F ⥤ B),
      PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.Q F ⋙ G' = G :=
  existsUnique_lift G hG

end LocalizingClassSpecialization

end Localization

end RightFraction

end MorphismProperty

end Papers.arxiv_1507_04685.CategoryTheory
