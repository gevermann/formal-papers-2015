module

public import PaperLib.CategoryTheory.Localization.LocalizingClass
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Papers.arxiv_1507_04685.MappingConeHomotopy

import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Composition of Two Roofs in the Localization of the Homotopy Category

This module formalizes Section 5 ("Composition of Two Roofs") of Selcan Aksoy,
*Composition of Roofs in Derived Category* (`arXiv:1507.04685v1`), over Mathlib's
canonical categories `CochainComplex A ℤ`, `HomotopyCategory A (ComplexShape.up ℤ)`,
and `DerivedCategory A`, together with the constructed right-fraction localization
`PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_1507_04685`:

- **Homotopy category structure, localization at homotopy equivalences, non-abelianness,
  and localizing class of quasi-isomorphisms**:
  - `HomotopyCategory.quotient_map_eq_iff_nonempty_homotopy`,
    `HomotopyCategory.quotient_map_comp_eq_id_of_nonempty_homotopy`,
    `HomotopyCategory.isIso_quotient_map_of_mem_homotopyEquivalences`,
    `HomotopyCategory.isLocalization_quotient_homotopyEquivalences`.
  - `HomotopyCategory.preadditiveHomotopyCategory`,
    `HomotopyCategory.hasFiniteBiproducts_homotopyCategory`,
    `HomotopyCategory.isTriangulated_homotopyCategory`,
    `HomotopyCategory.not_nonempty_abelian_homotopyCategory_addCommGrp`.
  - `HomotopyCategory.isLocalizingClass_quasiIso` (recording
    `PaperLib.CategoryTheory.MorphismProperty.instIsLocalizingClassHomotopyCategoryQuasiIso`).
- **Shifted iterated mapping-cone construction of a regular roof**:
  - `CochainComplex.roofConeMap`, `CochainComplex.roofConeMap_def`,
    `CochainComplex.roofConeMap_f_mappingConeXIsoBiprod'_hom`,
    `CochainComplex.roofConeMap_f_mappingConeXIsoBiprod_hom`,
    `CochainComplex.comp_roofConeMap_f_mappingConeXIsoBiprod_hom`.
  - `CochainComplex.mappingConeRoofConeMapXIso'`,
    `CochainComplex.mappingConeRoofConeMapXIso'_def`,
    `CochainComplex.biprod_lift_mappingCone_roofConeMap_d'`.
  - `CochainComplex.roofApex`, `CochainComplex.roofApex_def`,
    `CochainComplex.roofApex_eq_shift_mappingCone`,
    `CochainComplex.roofApexXIso'`, `CochainComplex.roofApexXIso'_def`,
    `CochainComplex.roofApexXIso`, `CochainComplex.roofApexXIso_def`,
    `CochainComplex.biprod_lift_roofApex_d'`,
    `CochainComplex.biprod_lift_roofApex_d`.
  - `CochainComplex.roofProjLeft`, `CochainComplex.roofProjLeft_def`,
    `CochainComplex.roofApexXIso'_inv_roofProjLeft_f`,
    `CochainComplex.roofApexXIso_inv_roofProjLeft_f`,
    `CochainComplex.biprod_lift_roofProjLeft_f'`,
    `CochainComplex.biprod_lift_roofProjLeft_f`.
  - `CochainComplex.roofProjRight`, `CochainComplex.roofProjRight_def`,
    `CochainComplex.roofApexXIso'_inv_roofProjRight_f`,
    `CochainComplex.roofApexXIso_inv_roofProjRight_f`,
    `CochainComplex.biprod_lift_roofProjRight_f'`,
    `CochainComplex.biprod_lift_roofProjRight_f`.
  - `CochainComplex.roofHomotopyCochain`, `CochainComplex.roofHomotopyCochain_def`,
    `CochainComplex.δ_roofHomotopyCochain`,
    `CochainComplex.roofHomotopy`, `CochainComplex.roofHomotopy_def`,
    `CochainComplex.roofApexXIso'_inv_roofHomotopy_hom`,
    `CochainComplex.roofApexXIso_inv_roofHomotopy_hom`,
    `CochainComplex.biprod_lift_roofHomotopy_hom'`,
    `CochainComplex.biprod_lift_roofHomotopy_hom`,
    `CochainComplex.roofHomotopy_comm_prev`,
    `CochainComplex.roof_comm_homotopyCategory`.
  - `CochainComplex.acyclic_mappingCone_iff_quasiIso`,
    `CochainComplex.acyclic_mappingCone_of_quasiIso`,
    `CochainComplex.isZero_homology_mappingCone_of_quasiIso`,
    `CochainComplex.quasiIso_roofProjLeft_iff`,
    `CochainComplex.instQuasiIsoRoofProjLeft`,
    `CochainComplex.quasiIso_roofProjLeft`.
- **Headline roof-replacement theorem and composition of two regular roofs**:
  - `HomotopyCategory.exists_regular_roof_of_cospan`,
    `HomotopyCategory.exists_regular_roof_comp_localization`,
    `DerivedCategory.exists_regular_roof_comp`.
- **Non-vacuity and non-triviality witness in `AddCommGrpCat.{0}`**:
  - `CochainComplex.quasiIso_quotient_map_zModTwoAugmentation`,
    `CochainComplex.not_isIso_quotient_map_zModTwoAugmentation`,
    `CochainComplex.hom_quotient_single_zModTwoResolution_eq_zero`,
    `CochainComplex.nonempty_homotopy_zero_of_single_to_zModTwoResolution`,
    `CochainComplex.not_exists_factorization_zModTwoAugmentation`,
    `CochainComplex.quotient_map_roofProjRight_zModTwoAugmentation_ne_zero`,
    `CochainComplex.zModTwoAugmentation_roof_nontrivial`.

## Source correspondence

- Definition 5.0.9 (homotopy category $K(\mathcal{A})$ with morphisms modulo chain homotopy):
  `Papers.arxiv_1507_04685.HomotopyCategory.quotient_map_eq_iff_nonempty_homotopy`.
- Section 5, opening prose ($f \circ g \sim \mathrm{id} \implies f \circ g = \mathrm{id}$ in
  $K(\mathcal{A})$, inversion of homotopy equivalences, additive and triangulated structure, and
  failure of abelianness in general):
  `Papers.arxiv_1507_04685.HomotopyCategory.quotient_map_comp_eq_id_of_nonempty_homotopy`,
  `Papers.arxiv_1507_04685.HomotopyCategory.isIso_quotient_map_of_mem_homotopyEquivalences`,
  `Papers.arxiv_1507_04685.HomotopyCategory.isLocalization_quotient_homotopyEquivalences`,
  `Papers.arxiv_1507_04685.HomotopyCategory.preadditiveHomotopyCategory`,
  `Papers.arxiv_1507_04685.HomotopyCategory.hasFiniteBiproducts_homotopyCategory`,
  `Papers.arxiv_1507_04685.HomotopyCategory.isTriangulated_homotopyCategory`,
  `Papers.arxiv_1507_04685.HomotopyCategory.not_nonempty_abelian_homotopyCategory_addCommGrp`.
- Remark 5.0.3 (quasi-isomorphisms in $K(\mathcal{A})$ form a localizing class):
  `Papers.arxiv_1507_04685.HomotopyCategory.isLocalizingClass_quasiIso`,
  `PaperLib.CategoryTheory.MorphismProperty.instIsLocalizingClassHomotopyCategoryQuasiIso`.
- Theorem 5.0.2 and proof (Diagram (1), upside-down roof $L \xrightarrow{\alpha} \underline{K}
  \xleftarrow{\beta} M$ with $\beta$ a quasi-isomorphism completed to a regular roof
  $L \xleftarrow{\gamma_2} K \xrightarrow{\gamma_1} M$ via $\gamma : L \to MC(\beta)$,
  $K = MC(\gamma)[-1]$, explicit triple-biproduct differential
  $d_K^i(l, m, \underline{k}) = (d_L^i(l), d_M^i(m), -\alpha^i(l) - \beta^i(m) -
  d_{\underline{K}}^{i-1}(\underline{k}))$, chain homotopy $h^i(l, m, \underline{k}) =
  -\underline{k}$, acyclicity $H^\bullet(MC(\beta)) = 0$, and quasi-isomorphism of $\gamma_2$):
  `Papers.arxiv_1507_04685.CochainComplex.roofConeMap`,
  `Papers.arxiv_1507_04685.CochainComplex.roofApex`,
  `Papers.arxiv_1507_04685.CochainComplex.roofApexXIso'`,
  `Papers.arxiv_1507_04685.CochainComplex.roofApexXIso`,
  `Papers.arxiv_1507_04685.CochainComplex.biprod_lift_roofApex_d'`,
  `Papers.arxiv_1507_04685.CochainComplex.roofProjLeft`,
  `Papers.arxiv_1507_04685.CochainComplex.roofProjRight`,
  `Papers.arxiv_1507_04685.CochainComplex.roofHomotopy`,
  `Papers.arxiv_1507_04685.CochainComplex.roofHomotopy_comm_prev`,
  `Papers.arxiv_1507_04685.CochainComplex.roof_comm_homotopyCategory`,
  `Papers.arxiv_1507_04685.CochainComplex.acyclic_mappingCone_of_quasiIso`,
  `Papers.arxiv_1507_04685.CochainComplex.isZero_homology_mappingCone_of_quasiIso`,
  `Papers.arxiv_1507_04685.CochainComplex.instQuasiIsoRoofProjLeft`,
  `Papers.arxiv_1507_04685.HomotopyCategory.exists_regular_roof_of_cospan`.
- Section 5, closing diagram (composition $(f \circ f'', g' \circ g'')$ of two regular roofs
  $(f, g)$ and $(f', g')$ via a completing regular roof $(f'', g'')$, together with concrete
  non-triviality over `AddCommGrpCat.{0}`):
  `Papers.arxiv_1507_04685.HomotopyCategory.exists_regular_roof_comp_localization`,
  `Papers.arxiv_1507_04685.DerivedCategory.exists_regular_roof_comp`,
  `Papers.arxiv_1507_04685.CochainComplex.zModTwoAugmentation_roof_nontrivial`.
-/

public section

namespace PaperLib.CategoryTheory.MorphismProperty
export _root_.CategoryTheory.MorphismProperty (IsLocalizingClass)
namespace RightFraction
export _root_.CategoryTheory.MorphismProperty.RightFraction (comp₀ map_comp_map_eq_map)
namespace Localization
export _root_.CategoryTheory.MorphismProperty.RightFraction.Localization (homMk homMk_comp_homMk)
end Localization
end RightFraction
end PaperLib.CategoryTheory.MorphismProperty

open CategoryTheory Category Limits Preadditive Pretriangulated

namespace Papers.arxiv_1507_04685

universe w v u

/-! ### Structure, non-abelianness, and localizing class on the homotopy category -/

namespace HomotopyCategory

open _root_.HomotopyCategory

section StructureAndLocalizingClass

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Two morphisms `f, g : K ⟶ L` of `ℤ`-indexed cochain complexes in an abelian category become
equal in `HomotopyCategory A (ComplexShape.up ℤ)` if and only if they are chain homotopic. -/
@[simp, grind =]
theorem quotient_map_eq_iff_nonempty_homotopy {K L : CochainComplex A ℤ} (f g : K ⟶ L) :
    (quotient A (ComplexShape.up ℤ)).map f = (quotient A (ComplexShape.up ℤ)).map g ↔
      Nonempty (Homotopy f g) :=
  ⟨fun h ↦ ⟨homotopyOfEq f g h⟩, fun ⟨h⟩ ↦ eq_of_homotopy f g h⟩

/-- If `g ≫ f` is chain homotopic to `𝟙 L` in `CochainComplex A ℤ`, then the images of `g` and `f`
compose to the identity in `HomotopyCategory A (ComplexShape.up ℤ)`. -/
theorem quotient_map_comp_eq_id_of_nonempty_homotopy {K L : CochainComplex A ℤ}
    {f : K ⟶ L} {g : L ⟶ K} (h : Nonempty (Homotopy (g ≫ f) (𝟙 L))) :
    (quotient A (ComplexShape.up ℤ)).map g ≫ (quotient A (ComplexShape.up ℤ)).map f =
      𝟙 ((quotient A (ComplexShape.up ℤ)).obj L) := by
  obtain ⟨ho⟩ := h
  rw [← (quotient A (ComplexShape.up ℤ)).map_comp, ← (quotient A (ComplexShape.up ℤ)).map_id]
  exact eq_of_homotopy _ _ ho

/-- Every homotopy equivalence in `CochainComplex A ℤ` becomes an isomorphism under the quotient
functor to `HomotopyCategory A (ComplexShape.up ℤ)`. -/
theorem isIso_quotient_map_of_mem_homotopyEquivalences {K L : CochainComplex A ℤ} {f : K ⟶ L}
    (hf : HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f) :
    IsIso ((quotient A (ComplexShape.up ℤ)).map f) :=
  quotient_inverts_homotopyEquivalences A (ComplexShape.up ℤ) f hf

variable (A) in
/-- For an abelian category `A`, the homotopy quotient functor
`HomotopyCategory.quotient A (ComplexShape.up ℤ)` is a categorical localization of
`CochainComplex A ℤ` with respect to homotopy equivalences. -/
theorem isLocalization_quotient_homotopyEquivalences :
    (quotient A (ComplexShape.up ℤ)).IsLocalization
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)) :=
  inferInstance

variable (A) in
/-- For an abelian category `A`, the homotopy category `HomotopyCategory A (ComplexShape.up ℤ)` is
preadditive. -/
@[instance_reducible]
noncomputable def preadditiveHomotopyCategory :
    Preadditive (HomotopyCategory A (ComplexShape.up ℤ)) :=
  inferInstance

variable (A) in
/-- For an abelian category `A`, the homotopy category `HomotopyCategory A (ComplexShape.up ℤ)` has
all finite biproducts, making it an additive category. -/
theorem hasFiniteBiproducts_homotopyCategory :
    HasFiniteBiproducts (HomotopyCategory A (ComplexShape.up ℤ)) :=
  inferInstance

variable (A) in
/-- For an abelian category `A`, the homotopy category `HomotopyCategory A (ComplexShape.up ℤ)` is
triangulated. -/
theorem isTriangulated_homotopyCategory :
    IsTriangulated (HomotopyCategory A (ComplexShape.up ℤ)) :=
  inferInstance

variable (A) in
/-- For an abelian category `A`, the class `HomotopyCategory.quasiIso A (ComplexShape.up ℤ)` of
quasi-isomorphisms in `HomotopyCategory A (ComplexShape.up ℤ)` is a two-sided localizing class. -/
theorem isLocalizingClass_quasiIso :
    PaperLib.CategoryTheory.MorphismProperty.IsLocalizingClass
      (quasiIso A (ComplexShape.up ℤ)) :=
  inferInstance

end StructureAndLocalizingClass

section NonAbelianness

private lemma exists_vonNeumann_regular_of_abelian {C : Type*} [Category* C]
    [SplitEpiCategory C] [SplitMonoCategory C] [Abelian C]
    {X Y : C} (φ : X ⟶ Y) :
    ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ := by
  let p := factorThruImage φ
  let m := image.ι φ
  have hfac : p ≫ m = φ := image.fac φ
  have hp : IsSplitEpi p := isSplitEpi_of_epi p
  have hm : IsSplitMono m := isSplitMono_of_mono m
  refine ⟨retraction m ≫ section_ p, ?_⟩
  calc φ ≫ (retraction m ≫ section_ p) ≫ φ
    _ = (p ≫ m) ≫ (retraction m ≫ section_ p) ≫ (p ≫ m) := by rw [hfac]
    _ = p ≫ m := by simp only [assoc, IsSplitMono.id_assoc, IsSplitEpi.id_assoc]
    _ = φ := hfac

/-- The homotopy category `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` of cochain
complexes of abelian groups does not admit an abelian category structure. -/
theorem not_nonempty_abelian_homotopyCategory_addCommGrp :
    ¬ Nonempty (Abelian (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ))) := by
  rintro ⟨hAb⟩
  let Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let τ : Z ⟶ Z := (2 : ℕ) • 𝟙 Z
  let S := _root_.CochainComplex.singleFunctor AddCommGrpCat.{0} 0
  let Q := quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)
  obtain ⟨ψ, hψ⟩ := @exists_vonNeumann_regular_of_abelian
    (_root_.HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) _
    inferInstance inferInstance hAb _ _ (Q.map (S.map τ))
  obtain ⟨α, rfl⟩ := Q.map_surjective ψ
  rw [← Q.map_comp, ← Q.map_comp] at hψ
  have ho : Homotopy (S.map τ ≫ α ≫ S.map τ) (S.map τ) := homotopyOfEq _ _ hψ
  have hc := ho.comm 0
  rw [dNext_eq _ (rfl : (ComplexShape.up ℤ).Rel 0 (0 + 1)),
    prevD_eq _ (sub_add_cancel 0 1 : (ComplexShape.up ℤ).Rel (0 - 1) 0),
    _root_.CochainComplex.singleFunctor_obj_d Z 0 0 (0 + 1),
    _root_.CochainComplex.singleFunctor_obj_d Z 0 (0 - 1) 0,
    zero_comp, comp_zero, zero_add, zero_add] at hc
  let e : (S.obj Z).X 0 ≅ Z :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z
  let β : Z ⟶ Z := e.inv ≫ α.f 0 ≫ e.hom
  have hτ0 : (S.map τ).f 0 = e.hom ≫ τ ≫ e.inv :=
    HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 τ
  have hβ : τ ≫ β ≫ τ = τ := by
    rw [← cancel_epi e.hom, ← cancel_mono e.inv]
    simpa [β, hτ0, assoc] using hc
  have hval := congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom hβ)) (1 : ℤ)
  have hτ_apply : ∀ x : ℤ, τ x = 2 * x := by
    intro x
    change ((2 : ℕ) • 𝟙 Z) x = 2 * x
    rw [two_nsmul]
    change x + x = 2 * x
    lia
  have hβ2 : β ((2 : ℤ) * 1) = 2 * β 1 := by
    change β.hom (1 + 1) = 2 * β.hom 1
    rw [map_add]
    lia
  change τ (β (τ 1)) = τ 1 at hval
  rw [hτ_apply 1, hτ_apply (β (2 * 1)), hβ2] at hval
  lia

end NonAbelianness

end HomotopyCategory

/-! ### Explicit shifted iterated mapping-cone construction of a regular roof -/

namespace CochainComplex

open _root_.CochainComplex

section ShiftConj

variable {A : Type u} [Category.{v} A] [Preadditive A]

private lemma shift_neg_one_d_conj (C : CochainComplex A ℤ) (prev i next : ℤ)
    (hprev : i + (-1) = prev) (hi : next + (-1) = i) :
    (C.XIsoOfEq hprev).inv ≫
        (C⟦(-1 : ℤ)⟧).d i next ≫
        (C.XIsoOfEq hi).hom =
      -C.d prev i := by
  subst hprev hi
  simp

end ShiftConj

section IteratedMappingCone

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {L M K_ : CochainComplex A ℤ}

/-- Given cochain morphisms `α : L ⟶ K_` and `β : M ⟶ K_`, the composite cochain map
`γ = α ≫ mappingCone.inr β : L ⟶ mappingCone β`. -/
@[expose]
noncomputable def roofConeMap (α : L ⟶ K_) (β : M ⟶ K_) : L ⟶ mappingCone β :=
  α ≫ mappingCone.inr β

theorem roofConeMap_def (α : L ⟶ K_) (β : M ⟶ K_) :
    roofConeMap α β = α ≫ mappingCone.inr β :=
  rfl

@[reassoc (attr := simp)]
theorem roofConeMap_f_mappingConeXIsoBiprod'_hom (α : L ⟶ K_) (β : M ⟶ K_)
    (i j : ℤ) (hij : i + 1 = j) :
    (roofConeMap α β).f i ≫ (mappingConeXIsoBiprod' β i j hij).hom = biprod.lift 0 (α.f i) := by
  subst hij
  rw [mappingConeXIsoBiprod'_eq, roofConeMap_def, HomologicalComplex.comp_f, assoc,
    inr_f_mappingConeXIsoBiprod_hom]
  apply biprod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem roofConeMap_f_mappingConeXIsoBiprod_hom (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ) :
    (roofConeMap α β).f i ≫ (mappingConeXIsoBiprod β i).hom = biprod.lift 0 (α.f i) := by
  rw [← mappingConeXIsoBiprod'_eq, roofConeMap_f_mappingConeXIsoBiprod'_hom]

/-- On a generalized element `l : T ⟶ L.X i`, `roofConeMap α β` acts in degree `i` under
`mappingConeXIsoBiprod β i` by `l ↦ (0, l ≫ α.f i)`. -/
theorem comp_roofConeMap_f_mappingConeXIsoBiprod_hom (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ)
    {T : A} (l : T ⟶ L.X i) :
    l ≫ (roofConeMap α β).f i ≫ (mappingConeXIsoBiprod β i).hom =
      biprod.lift 0 (l ≫ α.f i) := by
  rw [roofConeMap_f_mappingConeXIsoBiprod_hom]
  apply biprod.hom_ext <;> simp

/-- Degreewise triple-biproduct decomposition of the unshifted iterated mapping cone
`mappingCone (roofConeMap α β)` in degree `i` (with `i + 1 = j`) as
`L.X j ⊞ (M.X j ⊞ K_.X i)`. -/
@[expose]
noncomputable def mappingConeRoofConeMapXIso' (α : L ⟶ K_) (β : M ⟶ K_)
    (i j : ℤ) (hij : i + 1 = j) :
    (mappingCone (roofConeMap α β)).X i ≅ L.X j ⊞ (M.X j ⊞ K_.X i) :=
  mappingConeXIsoBiprod' (roofConeMap α β) i j hij ≪≫
    biprod.mapIso (Iso.refl (L.X j)) (mappingConeXIsoBiprod' β i j hij)

theorem mappingConeRoofConeMapXIso'_def (α : L ⟶ K_) (β : M ⟶ K_)
    (i j : ℤ) (hij : i + 1 = j) :
    mappingConeRoofConeMapXIso' α β i j hij =
      mappingConeXIsoBiprod' (roofConeMap α β) i j hij ≪≫
        biprod.mapIso (Iso.refl (L.X j)) (mappingConeXIsoBiprod' β i j hij) :=
  rfl

/-- On generalized elements `(l, (m, x)) : T ⟶ L.X j ⊞ (M.X j ⊞ K_.X i)`, the differential of
`mappingCone (roofConeMap α β)` from degree `i` to degree `j` (`i + 1 = j`, `j + 1 = k`) acts by
`(l, m, x) ↦ (-d_L^j(l), -d_M^j(m), α^j(l) + β^j(m) + d_{K_}^i(x))`. -/
theorem biprod_lift_mappingCone_roofConeMap_d' (α : L ⟶ K_) (β : M ⟶ K_)
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k)
    {T : A} (l : T ⟶ L.X j) (m : T ⟶ M.X j) (x : T ⟶ K_.X i) :
    biprod.lift l (biprod.lift m x) ≫
        (mappingConeRoofConeMapXIso' α β i j hij).inv ≫
        (mappingCone (roofConeMap α β)).d i j ≫
        (mappingConeRoofConeMapXIso' α β j k hjk).hom =
      biprod.lift (-(l ≫ L.d j k))
        (biprod.lift (-(m ≫ M.d j k)) (l ≫ α.f j + m ≫ β.f j + x ≫ K_.d i j)) := by
  simp only [mappingConeRoofConeMapXIso'_def, Iso.trans_inv, Iso.trans_hom, biprod.mapIso_inv,
    biprod.mapIso_hom, Iso.refl_inv, Iso.refl_hom, assoc]
  have hmap_inv :
      biprod.lift l (biprod.lift m x) ≫
          biprod.map (𝟙 (L.X j)) (mappingConeXIsoBiprod' β i j hij).inv =
        biprod.lift l (biprod.lift m x ≫ (mappingConeXIsoBiprod' β i j hij).inv) := by
    apply biprod.hom_ext <;> simp
  rw [reassoc_of% hmap_inv]
  have hd := biprod_lift_mappingCone_d_biprod' (roofConeMap α β) i j k hij hjk l
    (biprod.lift m x ≫ (mappingConeXIsoBiprod' β i j hij).inv)
  rw [reassoc_of% hd]
  apply biprod.hom_ext
  · simp
  · simp only [assoc, biprod.map_snd, biprod.lift_snd_assoc, add_comp,
      roofConeMap_f_mappingConeXIsoBiprod'_hom]
    rw [biprod_lift_mappingCone_d_biprod' β i j k hij hjk m x]
    apply biprod.hom_ext
    · simp
    · simp [add_assoc]

/-- Given cochain morphisms `α : L ⟶ K_` and `β : M ⟶ K_`, the apex complex of the regular roof
completing `(α, β)` is the mapping cocone
`mappingCocone (roofConeMap α β) = (mappingCone (roofConeMap α β))⟦(-1 : ℤ)⟧`. -/
@[expose, implicit_reducible]
noncomputable def roofApex (α : L ⟶ K_) (β : M ⟶ K_) : CochainComplex A ℤ :=
  mappingCocone (roofConeMap α β)

theorem roofApex_def (α : L ⟶ K_) (β : M ⟶ K_) :
    roofApex α β = mappingCocone (roofConeMap α β) :=
  rfl

theorem roofApex_eq_shift_mappingCone (α : L ⟶ K_) (β : M ⟶ K_) :
    roofApex α β = (mappingCone (roofConeMap α β))⟦(-1 : ℤ)⟧ :=
  rfl

/-- Two-index degreewise triple-biproduct isomorphism identifying `(roofApex α β).X i` with
`L.X i ⊞ (M.X i ⊞ K_.X prev)` whenever `prev + 1 = i`. -/
@[expose]
noncomputable def roofApexXIso' (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i) :
    (roofApex α β).X i ≅ L.X i ⊞ (M.X i ⊞ K_.X prev) :=
  ((mappingCone (roofConeMap α β)).XIsoOfEq (show i + (-1) = prev by lia)) ≪≫
    mappingConeRoofConeMapXIso' α β prev i hprev

theorem roofApexXIso'_def (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i) :
    roofApexXIso' α β prev i hprev =
      ((mappingCone (roofConeMap α β)).XIsoOfEq (show i + (-1) = prev by lia)) ≪≫
        mappingConeRoofConeMapXIso' α β prev i hprev :=
  rfl

/-- Degreewise triple-biproduct isomorphism identifying `(roofApex α β).X i` with
`L.X i ⊞ (M.X i ⊞ K_.X (i - 1))`. -/
@[expose]
noncomputable def roofApexXIso (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ) :
    (roofApex α β).X i ≅ L.X i ⊞ (M.X i ⊞ K_.X (i - 1)) :=
  roofApexXIso' α β (i - 1) i (sub_add_cancel i 1)

theorem roofApexXIso_def (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ) :
    roofApexXIso α β i = roofApexXIso' α β (i - 1) i (sub_add_cancel i 1) :=
  rfl

/-- On generalized elements `(l, (m, k)) : T ⟶ L.X i ⊞ (M.X i ⊞ K_.X prev)`, the differential
`(roofApex α β).d i next` (`prev + 1 = i`, `i + 1 = next`) acts under `roofApexXIso'` by
`(l, m, k) ↦ (d_L^i(l), d_M^i(m), -α^i(l) - β^i(m) - d_{K_}^{prev}(k))`. -/
theorem biprod_lift_roofApex_d' (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i next : ℤ) (hprev : prev + 1 = i) (hnext : i + 1 = next)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X prev) :
    biprod.lift l (biprod.lift m k) ≫
        (roofApexXIso' α β prev i hprev).inv ≫
        (roofApex α β).d i next ≫
        (roofApexXIso' α β i next hnext).hom =
      biprod.lift (l ≫ L.d i next)
        (biprod.lift (m ≫ M.d i next) (-(l ≫ α.f i) - (m ≫ β.f i) - (k ≫ K_.d prev i))) := by
  dsimp only [roofApexXIso', roofApex, mappingCocone, Iso.trans_inv, Iso.trans_hom]
  have hshift := shift_neg_one_d_conj (mappingCone (roofConeMap α β)) prev i next (by lia) (by lia)
  simp only [assoc]
  rw [reassoc_of% hshift]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg]
  rw [biprod_lift_mappingCone_roofConeMap_d' α β prev i next hprev hnext l m k]
  apply biprod.hom_ext
  · simp
  · simp only [neg_comp, biprod.lift_snd]
    apply biprod.hom_ext
    · simp
    · simp only [neg_comp, biprod.lift_snd]
      abel

private lemma roofApexXIso'_congr_prev (α : L ⟶ K_) (β : M ⟶ K_)
    (p₁ p₂ i : ℤ) (hp : p₁ = p₂) (h₁ : p₁ + 1 = i) (h₂ : p₂ + 1 = i) :
    roofApexXIso' α β p₁ i h₁ =
      roofApexXIso' α β p₂ i h₂ ≪≫
        biprod.mapIso (Iso.refl _) (biprod.mapIso (Iso.refl _) (K_.XIsoOfEq hp.symm)) := by
  subst hp
  ext : 1
  simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, HomologicalComplex.XIsoOfEq_rfl]
  apply biprod.hom_ext
  · simp
  · apply biprod.hom_ext <;> simp

/-- Specialization of `biprod_lift_roofApex_d'` to `(i - 1, i, i + 1)` under `roofApexXIso`. -/
theorem biprod_lift_roofApex_d (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X (i - 1)) :
    biprod.lift l (biprod.lift m k) ≫
        (roofApexXIso α β i).inv ≫
        (roofApex α β).d i (i + 1) ≫
        (roofApexXIso α β (i + 1)).hom =
      biprod.lift (l ≫ L.d i (i + 1))
        (biprod.lift (m ≫ M.d i (i + 1))
          (-(l ≫ α.f i) - (m ≫ β.f i) - (k ≫ K_.d (i - 1) i)) ≫
          biprod.map (𝟙 _) (K_.XIsoOfEq (add_sub_cancel_right i 1).symm).hom) := by
  rw [roofApexXIso_def α β (i + 1),
    roofApexXIso'_congr_prev α β (i + 1 - 1) i (i + 1) (add_sub_cancel_right i 1)
      (sub_add_cancel (i + 1) 1) rfl,
    Iso.trans_hom, roofApexXIso_def α β i]
  have hd := biprod_lift_roofApex_d' α β (i - 1) i (i + 1) (sub_add_cancel i 1) rfl l m k
  rw [reassoc_of% hd]
  apply biprod.hom_ext
  · simp
  · apply biprod.hom_ext <;> simp

/-- Left leg `γ₂ : roofApex α β ⟶ L` of the constructed regular roof, defined as the canonical
first projection `mappingCocone.fst (roofConeMap α β)`. -/
@[expose]
noncomputable def roofProjLeft (α : L ⟶ K_) (β : M ⟶ K_) : roofApex α β ⟶ L :=
  mappingCocone.fst (roofConeMap α β)

theorem roofProjLeft_def (α : L ⟶ K_) (β : M ⟶ K_) :
    roofProjLeft α β = mappingCocone.fst (roofConeMap α β) :=
  rfl

@[reassoc]
private lemma inl_mappingApex_eq (α : L ⟶ K_) (β : M ⟶ K_) (prev i : ℤ) (hprev : prev + 1 = i) :
    biprod.inl ≫ (roofApexXIso' α β prev i hprev).inv =
      (mappingCocone.inl (roofConeMap α β)).v i i (add_zero i) := by
  subst hprev
  simp only [roofApexXIso'_def, mappingConeRoofConeMapXIso'_def, Iso.trans_inv,
    biprod.mapIso_inv, Iso.refl_inv, mappingConeXIsoBiprod'_eq, assoc]
  change biprod.inl ≫
      biprod.map (𝟙 (L.X (prev + 1))) (mappingConeXIsoBiprod β prev).inv ≫
        (mappingConeXIsoBiprod (roofConeMap α β) prev).inv ≫
          ((mappingCone (roofConeMap α β)).XIsoOfEq (add_neg_cancel_right prev 1)).inv =
    ((mappingCone.inl (roofConeMap α β)).rightShift (-1) 0 (zero_add (-1))).v
      (prev + 1) (prev + 1) (add_zero (prev + 1))
  rw [(mappingCone.inl (roofConeMap α β)).rightShift_v (-1) 0 (zero_add (-1))
    (prev + 1) (prev + 1) (add_zero (prev + 1)) prev (add_neg_cancel_right prev 1)]
  simp [_root_.CochainComplex.shiftFunctorObjXIso]

@[reassoc]
private lemma inr_mappingApex_eq (α : L ⟶ K_) (β : M ⟶ K_) (prev i : ℤ) (hprev : prev + 1 = i) :
    biprod.inr ≫ (roofApexXIso' α β prev i hprev).inv =
      (mappingConeXIsoBiprod' β prev i hprev).inv ≫
        (mappingCocone.inr (roofConeMap α β)).1.v prev i hprev := by
  subst hprev
  simp only [roofApexXIso'_def, mappingConeRoofConeMapXIso'_def, Iso.trans_inv,
    biprod.mapIso_inv, Iso.refl_inv, mappingConeXIsoBiprod'_eq, assoc]
  change biprod.inr ≫
      biprod.map (𝟙 (L.X (prev + 1))) (mappingConeXIsoBiprod β prev).inv ≫
        (mappingConeXIsoBiprod (roofConeMap α β) prev).inv ≫
          ((mappingCone (roofConeMap α β)).XIsoOfEq (add_neg_cancel_right prev 1)).inv =
    (mappingConeXIsoBiprod β prev).inv ≫
      ((HomComplex.Cocycle.ofHom (mappingCone.inr (roofConeMap α β))).1.rightShift
        (-1) 1 (by lia)).v prev (prev + 1) rfl
  rw [(HomComplex.Cocycle.ofHom (mappingCone.inr (roofConeMap α β))).1.rightShift_v
    (-1) 1 (by lia) prev (prev + 1) rfl prev (add_zero prev)]
  simp [_root_.CochainComplex.shiftFunctorObjXIso]

@[reassoc (attr := simp)]
theorem roofApexXIso'_inv_roofProjLeft_f (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i) :
    (roofApexXIso' α β prev i hprev).inv ≫ (roofProjLeft α β).f i = biprod.fst := by
  apply biprod.hom_ext'
  · rw [inl_mappingApex_eq_assoc, roofProjLeft_def, mappingCocone.inl_v_fst_f, biprod.inl_fst]
  · rw [inr_mappingApex_eq_assoc, roofProjLeft_def, mappingCocone.inr_v_fst_f _ prev i hprev,
      comp_zero, biprod.inr_fst]

@[reassoc (attr := simp)]
theorem roofApexXIso_inv_roofProjLeft_f (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ) :
    (roofApexXIso α β i).inv ≫ (roofProjLeft α β).f i = biprod.fst :=
  roofApexXIso'_inv_roofProjLeft_f α β (i - 1) i (sub_add_cancel i 1)

/-- On generalized elements `(l, (m, k)) : T ⟶ L.X i ⊞ (M.X i ⊞ K_.X prev)`, the left roof
projection `roofProjLeft α β` acts in degree `i` (`prev + 1 = i`) by `(l, m, k) ↦ l`. -/
@[grind =]
theorem biprod_lift_roofProjLeft_f' (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X prev) :
    biprod.lift l (biprod.lift m k) ≫ (roofApexXIso' α β prev i hprev).inv ≫
        (roofProjLeft α β).f i = l := by
  simp

/-- Specialization of `biprod_lift_roofProjLeft_f'` to `prev = i - 1` under `roofApexXIso`. -/
@[grind =]
theorem biprod_lift_roofProjLeft_f (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X (i - 1)) :
    biprod.lift l (biprod.lift m k) ≫ (roofApexXIso α β i).inv ≫
        (roofProjLeft α β).f i = l := by
  simp

/-- Right leg `γ₁ : roofApex α β ⟶ M` of the constructed regular roof, sending `(l, m, k)` in
degree `i` to `-m`. -/
@[expose]
noncomputable def roofProjRight (α : L ⟶ K_) (β : M ⟶ K_) : roofApex α β ⟶ M :=
  mappingCocone.desc (roofConeMap α β) 0 (-mappingCone.fst β) (by
    simp [roofConeMap_def, HomComplex.Cocycle.coe_neg,
      HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain])

theorem roofProjRight_def (α : L ⟶ K_) (β : M ⟶ K_) :
    roofProjRight α β =
      mappingCocone.desc (roofConeMap α β) 0 (-mappingCone.fst β) (by
        simp [roofConeMap_def, HomComplex.Cocycle.coe_neg,
          HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]) :=
  rfl

@[reassoc (attr := simp)]
theorem roofApexXIso'_inv_roofProjRight_f (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i) :
    (roofApexXIso' α β prev i hprev).inv ≫ (roofProjRight α β).f i =
      -biprod.snd ≫ biprod.fst := by
  subst hprev
  apply biprod.hom_ext'
  · rw [inl_mappingApex_eq_assoc, roofProjRight_def, mappingCocone.inl_v_desc_f]
    simp
  · rw [inr_mappingApex_eq_assoc, roofProjRight_def,
      mappingCocone.inr_v_desc_f _ _ _ _ prev (prev + 1) rfl]
    simp [mappingConeXIsoBiprod'_eq]

@[reassoc (attr := simp)]
theorem roofApexXIso_inv_roofProjRight_f (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ) :
    (roofApexXIso α β i).inv ≫ (roofProjRight α β).f i = -biprod.snd ≫ biprod.fst :=
  roofApexXIso'_inv_roofProjRight_f α β (i - 1) i (sub_add_cancel i 1)

/-- On generalized elements `(l, (m, k)) : T ⟶ L.X i ⊞ (M.X i ⊞ K_.X prev)`, the right roof
projection `roofProjRight α β` acts in degree `i` (`prev + 1 = i`) by `(l, m, k) ↦ -m`. -/
@[grind =]
theorem biprod_lift_roofProjRight_f' (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X prev) :
    biprod.lift l (biprod.lift m k) ≫ (roofApexXIso' α β prev i hprev).inv ≫
        (roofProjRight α β).f i = -m := by
  simp

/-- Specialization of `biprod_lift_roofProjRight_f'` to `prev = i - 1` under `roofApexXIso`. -/
@[grind =]
theorem biprod_lift_roofProjRight_f (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X (i - 1)) :
    biprod.lift l (biprod.lift m k) ≫ (roofApexXIso α β i).inv ≫
        (roofProjRight α β).f i = -m := by
  simp

/-- Auxiliary `(-1)`-cochain from `roofApex α β` to `K_` sending `(l, m, k)` in degree `i` to
`-k`. -/
@[expose]
noncomputable def roofHomotopyCochain (α : L ⟶ K_) (β : M ⟶ K_) :
    HomComplex.Cochain (roofApex α β) K_ (-1) :=
  mappingCocone.descCochain (roofConeMap α β) 0 (-mappingCone.snd β) (neg_add_cancel 1)

theorem roofHomotopyCochain_def (α : L ⟶ K_) (β : M ⟶ K_) :
    roofHomotopyCochain α β =
      mappingCocone.descCochain (roofConeMap α β) 0 (-mappingCone.snd β) (neg_add_cancel 1) :=
  rfl

/-- Cochain coboundary identity showing that `roofHomotopyCochain α β` witnesses a chain homotopy
from `roofProjLeft α β ≫ α` to `roofProjRight α β ≫ β`. -/
theorem δ_roofHomotopyCochain (α : L ⟶ K_) (β : M ⟶ K_) :
    HomComplex.Cochain.ofHom (roofProjLeft α β ≫ α) =
      HomComplex.δ (-1) 0 (roofHomotopyCochain α β) +
        HomComplex.Cochain.ofHom (roofProjRight α β ≫ β) := by
  rw [roofHomotopyCochain_def,
    mappingCocone.δ_descCochain (roofConeMap α β) 0 (-mappingCone.snd β)
      (neg_add_cancel 1) 1 (zero_add 1)]
  ext i
  rw [← cancel_epi (roofApexXIso α β i).inv]
  apply biprod.hom_ext'
  · simp only [roofApexXIso_def, HomComplex.Cochain.add_v, HomComplex.Cochain.ofHom_v,
      HomologicalComplex.comp_f, comp_add]
    rw [inl_mappingApex_eq_assoc, inl_mappingApex_eq_assoc, inl_mappingApex_eq_assoc,
      inl_mappingApex_eq_assoc, roofProjLeft_def, roofProjRight_def,
      HomComplex.Cochain.comp_v (mappingCocone.snd (roofConeMap α β)) _
        (by lia : (-1 : ℤ) + 1 = 0) i (i - 1) i (sub_eq_add_neg i 1).symm (sub_add_cancel i 1)]
    simp only [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
      mappingCocone.inl_v_fst_f_assoc, mappingCocone.inl_v_snd_v_assoc,
      mappingCocone.inl_v_desc_f_assoc, HomComplex.Cochain.zero_v, zero_comp, add_zero]
    simp [roofConeMap_def]
  · simp only [roofApexXIso_def, HomComplex.Cochain.add_v, HomComplex.Cochain.ofHom_v,
      HomologicalComplex.comp_f, comp_add]
    rw [inr_mappingApex_eq_assoc, inr_mappingApex_eq_assoc, inr_mappingApex_eq_assoc,
      inr_mappingApex_eq_assoc, roofProjLeft_def, roofProjRight_def]
    simp only [mappingCocone.inr_v_fst_f_assoc _ (i - 1) i (sub_add_cancel i 1),
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
      HomComplex.Cochain.comp_v _ _ (by lia : (-1 : ℤ) + 1 = 0) i (i - 1) i
        (sub_eq_add_neg i 1).symm (sub_add_cancel i 1),
      mappingCocone.inr_v_snd_v_assoc _ (i - 1) i (sub_add_cancel i 1),
      mappingCocone.inr_v_desc_f_assoc _ _ _ _ (i - 1) i (sub_add_cancel i 1),
      HomComplex.δ_neg, mappingCone.δ_snd, neg_neg, HomComplex.Cocycle.coe_neg,
      HomComplex.Cochain.neg_v, HomComplex.Cochain.comp_zero_cochain_v,
      Preadditive.neg_comp, Preadditive.comp_neg,
      zero_comp, comp_zero, zero_add, add_neg_cancel]

/-- Chain homotopy `Homotopy (roofProjLeft α β ≫ α) (roofProjRight α β ≫ β)` whose degree-`i`
component `(roofApex α β).X i ⟶ K_.X prev` (`prev + 1 = i`) sends `(l, m, k)` to `-k`. -/
@[expose]
noncomputable def roofHomotopy (α : L ⟶ K_) (β : M ⟶ K_) :
    Homotopy (roofProjLeft α β ≫ α) (roofProjRight α β ≫ β) :=
  (HomComplex.Cochain.equivHomotopy _ _).symm
    ⟨roofHomotopyCochain α β, δ_roofHomotopyCochain α β⟩

theorem roofHomotopy_def (α : L ⟶ K_) (β : M ⟶ K_) :
    roofHomotopy α β =
      (HomComplex.Cochain.equivHomotopy _ _).symm
        ⟨roofHomotopyCochain α β, δ_roofHomotopyCochain α β⟩ :=
  rfl

@[reassoc (attr := simp)]
theorem roofApexXIso'_inv_roofHomotopy_hom (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i) :
    (roofApexXIso' α β prev i hprev).inv ≫ (roofHomotopy α β).hom i prev =
      -biprod.snd ≫ biprod.snd := by
  subst hprev
  have heq : (roofHomotopy α β).hom (prev + 1) prev =
      (roofHomotopyCochain α β).v (prev + 1) prev (add_neg_cancel_right prev 1) := by
    dsimp [roofHomotopy, HomComplex.Cochain.equivHomotopy]
    exact dite_eq_left (add_neg_cancel_right prev 1)
  rw [heq]
  apply biprod.hom_ext'
  · rw [inl_mappingApex_eq_assoc, roofHomotopyCochain_def,
      mappingCocone.inl_v_descCochain_v]
    simp
  · rw [inr_mappingApex_eq_assoc, roofHomotopyCochain_def,
      mappingCocone.inr_v_descCochain_v _ _ _ _ prev (prev + 1) rfl prev
        (add_neg_cancel_right prev 1)]
    simp [mappingConeXIsoBiprod'_eq]

@[reassoc (attr := simp)]
theorem roofApexXIso_inv_roofHomotopy_hom (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ) :
    (roofApexXIso α β i).inv ≫ (roofHomotopy α β).hom i (i - 1) =
      -biprod.snd ≫ biprod.snd :=
  roofApexXIso'_inv_roofHomotopy_hom α β (i - 1) i (sub_add_cancel i 1)

/-- On generalized elements `(l, (m, k)) : T ⟶ L.X i ⊞ (M.X i ⊞ K_.X prev)`, the chain homotopy
`roofHomotopy α β` acts in degree `i` (`prev + 1 = i`) by `(l, m, k) ↦ -k`. -/
@[grind =]
theorem biprod_lift_roofHomotopy_hom' (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i : ℤ) (hprev : prev + 1 = i)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X prev) :
    biprod.lift l (biprod.lift m k) ≫ (roofApexXIso' α β prev i hprev).inv ≫
        (roofHomotopy α β).hom i prev = -k := by
  simp

/-- Specialization of `biprod_lift_roofHomotopy_hom'` to `prev = i - 1` under `roofApexXIso`. -/
@[grind =]
theorem biprod_lift_roofHomotopy_hom (α : L ⟶ K_) (β : M ⟶ K_) (i : ℤ)
    {T : A} (l : T ⟶ L.X i) (m : T ⟶ M.X i) (k : T ⟶ K_.X (i - 1)) :
    biprod.lift l (biprod.lift m k) ≫ (roofApexXIso α β i).inv ≫
        (roofHomotopy α β).hom i (i - 1) = -k := by
  simp

/-- Explicit degreewise chain homotopy identity for `roofHomotopy α β`: in every degree `i : ℤ`
(with `prev + 1 = i` and `i + 1 = next`),
`(roofProjLeft α β ≫ α).f i - (roofProjRight α β ≫ β).f i =
  (roofHomotopy α β).hom i prev ≫ K_.d prev i +
    (roofApex α β).d i next ≫ (roofHomotopy α β).hom next i`. -/
theorem roofHomotopy_comm_prev (α : L ⟶ K_) (β : M ⟶ K_)
    (prev i next : ℤ) (hprev : prev + 1 = i) (hnext : i + 1 = next) :
    (roofProjLeft α β ≫ α).f i - (roofProjRight α β ≫ β).f i =
      (roofHomotopy α β).hom i prev ≫ K_.d prev i +
        (roofApex α β).d i next ≫ (roofHomotopy α β).hom next i := by
  have hc := (roofHomotopy α β).comm i
  rw [dNext_eq _ (hnext : (ComplexShape.up ℤ).Rel i next),
    prevD_eq _ (hprev : (ComplexShape.up ℤ).Rel prev i)] at hc
  rw [sub_eq_iff_eq_add, hc]
  abel

/-- In `HomotopyCategory A (ComplexShape.up ℤ)`, the roof projections `roofProjLeft α β` and
`roofProjRight α β` make the diamond with `α` and `β` commute. -/
@[reassoc]
theorem roof_comm_homotopyCategory (α : L ⟶ K_) (β : M ⟶ K_) :
    (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (roofProjLeft α β) ≫
        (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).map α =
      (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (roofProjRight α β) ≫
        (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).map β := by
  rw [← (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_comp,
    ← (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_comp]
  exact _root_.HomotopyCategory.eq_of_homotopy _ _ (roofHomotopy α β)

end IteratedMappingCone

section AcyclicityAndQuasiIso

variable {A : Type u} [Category.{v} A] [Abelian A] {L M K_ : CochainComplex A ℤ}

private lemma mappingCocone_triangle_distinguished_homotopyCategory {X Y : CochainComplex A ℤ}
    (φ : X ⟶ Y) :
    (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapTriangle.obj
        (mappingCocone.triangle φ) ∈
      distTriang (_root_.HomotopyCategory A (ComplexShape.up ℤ)) := by
  rw [Pretriangulated.rotate_distinguished_triangle]
  exact Pretriangulated.isomorphic_distinguished _
    (_root_.HomotopyCategory.mappingCone_triangleh_distinguished φ) _
    ((_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapTriangleRotateIso.app _ ≪≫
      (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapTriangle.mapIso
        (mappingCocone.rotateTriangleIso φ))

/-- For a morphism `β : M ⟶ K_` of `ℤ`-indexed cochain complexes in an abelian category `A`, the
mapping cone `mappingCone β` is acyclic if and only if `β` is a quasi-isomorphism. -/
@[simp, grind =]
theorem acyclic_mappingCone_iff_quasiIso (β : M ⟶ K_) :
    (mappingCone β).Acyclic ↔ QuasiIso β := by
  rw [← _root_.HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic,
    ← HomologicalComplex.mem_quasiIso_iff,
    ← _root_.HomotopyCategory.quotient_map_mem_quasiIso_iff,
    _root_.HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((_root_.HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished
    (mappingCone.triangleh β)
    (_root_.HomotopyCategory.mappingCone_triangleh_distinguished β)).symm

/-- If `β : M ⟶ K_` is a quasi-isomorphism of `ℤ`-indexed cochain complexes in an abelian
category `A`, then `mappingCone β` is acyclic (exact in every degree). -/
theorem acyclic_mappingCone_of_quasiIso (β : M ⟶ K_) [hβ : QuasiIso β] :
    (mappingCone β).Acyclic :=
  (acyclic_mappingCone_iff_quasiIso β).mpr hβ

/-- If `β : M ⟶ K_` is a quasi-isomorphism of `ℤ`-indexed cochain complexes in an abelian
category `A`, then the cohomology `(mappingCone β).homology i` is zero in every degree `i : ℤ`. -/
theorem isZero_homology_mappingCone_of_quasiIso (β : M ⟶ K_) [QuasiIso β] (i : ℤ) :
    IsZero ((mappingCone β).homology i) :=
  ((acyclic_mappingCone_of_quasiIso β) i).isZero_homology

/-- The left roof projection `roofProjLeft α β : roofApex α β ⟶ L` is a quasi-isomorphism if and
only if `β : M ⟶ K_` is a quasi-isomorphism. -/
@[grind =]
theorem quasiIso_roofProjLeft_iff (α : L ⟶ K_) (β : M ⟶ K_) :
    QuasiIso (roofProjLeft α β) ↔ QuasiIso β := by
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← _root_.HomotopyCategory.quotient_map_mem_quasiIso_iff,
    _root_.HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  have hT := mappingCocone_triangle_distinguished_homotopyCategory (roofConeMap α β)
  exact ((_root_.HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished _ hT).trans
    ((_root_.HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).trans
      (acyclic_mappingCone_iff_quasiIso β))

/-- When `β : M ⟶ K_` is a quasi-isomorphism of `ℤ`-indexed cochain complexes in an abelian
category, the left roof projection `roofProjLeft α β : roofApex α β ⟶ L` is a
quasi-isomorphism. -/
instance instQuasiIsoRoofProjLeft (α : L ⟶ K_) (β : M ⟶ K_) [hβ : QuasiIso β] :
    QuasiIso (roofProjLeft α β) :=
  (quasiIso_roofProjLeft_iff α β).mpr hβ

/-- Named theorem form of `instQuasiIsoRoofProjLeft`: if `β` is a quasi-isomorphism, then
`roofProjLeft α β` is a quasi-isomorphism. -/
theorem quasiIso_roofProjLeft (α : L ⟶ K_) (β : M ⟶ K_) [QuasiIso β] :
    QuasiIso (roofProjLeft α β) :=
  inferInstance

end AcyclicityAndQuasiIso

end CochainComplex

/-! ### Replacement of upside-down roofs and composition of two regular roofs -/

namespace HomotopyCategory

open _root_.HomotopyCategory

section RoofReplacementAndComposition

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Given an upside-down roof `L —α→ K_ ←β— M` in `HomotopyCategory A (ComplexShape.up ℤ)` with `β`
a quasi-isomorphism, the shifted iterated mapping cone `CochainComplex.roofApex` yields a cochain
complex `K` and morphisms `γ₂ : (quotient A (ComplexShape.up ℤ)).obj K ⟶ L` (a quasi-isomorphism)
and `γ₁ : (quotient A (ComplexShape.up ℤ)).obj K ⟶ M` such that `γ₂ ≫ α = γ₁ ≫ β`. -/
theorem exists_regular_roof_of_cospan
    {L M K_ : _root_.HomotopyCategory A (ComplexShape.up ℤ)}
    (α : L ⟶ K_) (β : M ⟶ K_)
    (hβ : _root_.HomotopyCategory.quasiIso A (ComplexShape.up ℤ) β) :
    ∃ (K : _root_.CochainComplex A ℤ)
      (γ₂ : (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K ⟶ L)
      (γ₁ : (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K ⟶ M),
      _root_.HomotopyCategory.quasiIso A (ComplexShape.up ℤ) γ₂ ∧ γ₂ ≫ α = γ₁ ≫ β := by
  obtain ⟨L₀, rfl⟩ := quotient_obj_surjective L
  obtain ⟨M₀, rfl⟩ := quotient_obj_surjective M
  obtain ⟨K₀, rfl⟩ := quotient_obj_surjective K_
  obtain ⟨α₀, rfl⟩ := (quotient A (ComplexShape.up ℤ)).map_surjective α
  obtain ⟨β₀, rfl⟩ := (quotient A (ComplexShape.up ℤ)).map_surjective β
  have hβ₀ : QuasiIso β₀ := (quotient_map_mem_quasiIso_iff β₀).mp hβ
  refine ⟨CochainComplex.roofApex α₀ β₀,
    (quotient A (ComplexShape.up ℤ)).map (CochainComplex.roofProjLeft α₀ β₀),
    (quotient A (ComplexShape.up ℤ)).map (CochainComplex.roofProjRight α₀ β₀), ?_,
    CochainComplex.roof_comm_homotopyCategory α₀ β₀⟩
  rw [quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
  exact @CochainComplex.instQuasiIsoRoofProjLeft _ _ _ _ _ _ α₀ β₀ hβ₀

/-- Given composable regular roofs `r₁ : (quasiIso A (ComplexShape.up ℤ)).RightFraction X Y` and
`r₂ : (quasiIso A (ComplexShape.up ℤ)).RightFraction Y Z`, `exists_regular_roof_of_cospan` produces
a cochain complex `C''` and morphisms `f'' : (quotient A (ComplexShape.up ℤ)).obj C'' ⟶ r₁.X'` (a
quasi-isomorphism) and `g'' : (quotient A (ComplexShape.up ℤ)).obj C'' ⟶ r₂.X'` with
`f'' ≫ r₁.f = g'' ≫ r₂.s` whose composite regular roof `(f'' ≫ r₁.s, g'' ≫ r₂.f)` represents
`homMk r₁ ≫ homMk r₂` in `RightFraction.Localization (quasiIso A (ComplexShape.up ℤ))`. -/
theorem exists_regular_roof_comp_localization
    {X Y Z : _root_.HomotopyCategory A (ComplexShape.up ℤ)}
    (r₁ : (quasiIso A (ComplexShape.up ℤ)).RightFraction X Y)
    (r₂ : (quasiIso A (ComplexShape.up ℤ)).RightFraction Y Z) :
    ∃ (C'' : _root_.CochainComplex A ℤ)
      (f'' : (quotient A (ComplexShape.up ℤ)).obj C'' ⟶ r₁.X')
      (hf'' : quasiIso A (ComplexShape.up ℤ) f'')
      (g'' : (quotient A (ComplexShape.up ℤ)).obj C'' ⟶ r₂.X'),
      f'' ≫ r₁.f = g'' ≫ r₂.s ∧
        PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk r₁ ≫
            PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk r₂ =
          PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk
            (PaperLib.CategoryTheory.MorphismProperty.RightFraction.comp₀ r₁ r₂
              (MorphismProperty.RightFraction.mk f'' hf'' g'')) := by
  obtain ⟨C'', f'', g'', hf'', hcomm⟩ := exists_regular_roof_of_cospan r₁.f r₂.s r₂.hs
  refine ⟨C'', f'', hf'', g'', hcomm, ?_⟩
  exact PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk_comp_homMk r₁ r₂
    (MorphismProperty.RightFraction.mk f'' hf'' g'') hcomm

end RoofReplacementAndComposition

end HomotopyCategory

namespace DerivedCategory

open _root_.DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Given composable regular roofs `r₁ : (quasiIso A (ComplexShape.up ℤ)).RightFraction X Y` and
`r₂ : (quasiIso A (ComplexShape.up ℤ)).RightFraction Y Z`, `exists_regular_roof_of_cospan` produces
a cochain complex `C''` and a completing regular roof `(f'', g'')` such that the composite regular
roof `(f'' ≫ r₁.s, g'' ≫ r₂.f) = comp₀ r₁ r₂ (mk f'' hf'' g'')` simultaneously represents the
composition `homMk r₁ ≫ homMk r₂` in
`RightFraction.Localization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))` and the composition
`r₁.map Qh _ ≫ r₂.map Qh _` in `DerivedCategory A`. -/
theorem exists_regular_roof_comp
    {X Y Z : _root_.HomotopyCategory A (ComplexShape.up ℤ)}
    (r₁ : (_root_.HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).RightFraction X Y)
    (r₂ : (_root_.HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).RightFraction Y Z)
    (hQh : (_root_.HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy (Qh (C := A)) :=
      Localization.inverts Qh (_root_.HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) :
    ∃ (C'' : _root_.CochainComplex A ℤ)
      (f'' : (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj C'' ⟶ r₁.X')
      (hf'' : _root_.HomotopyCategory.quasiIso A (ComplexShape.up ℤ) f'')
      (g'' : (_root_.HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj C'' ⟶ r₂.X'),
      f'' ≫ r₁.f = g'' ≫ r₂.s ∧
        PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk r₁ ≫
            PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk r₂ =
          PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk
            (PaperLib.CategoryTheory.MorphismProperty.RightFraction.comp₀ r₁ r₂
              (MorphismProperty.RightFraction.mk f'' hf'' g'')) ∧
        r₁.map Qh hQh ≫ r₂.map Qh hQh =
          (PaperLib.CategoryTheory.MorphismProperty.RightFraction.comp₀ r₁ r₂
            (MorphismProperty.RightFraction.mk f'' hf'' g'')).map Qh hQh := by
  obtain ⟨C'', f'', g'', hf'', hcomm⟩ :=
    HomotopyCategory.exists_regular_roof_of_cospan r₁.f r₂.s r₂.hs
  refine ⟨C'', f'', hf'', g'', hcomm, ?_, ?_⟩
  · exact PaperLib.CategoryTheory.MorphismProperty.RightFraction.Localization.homMk_comp_homMk r₁ r₂
      (MorphismProperty.RightFraction.mk f'' hf'' g'') hcomm
  · exact PaperLib.CategoryTheory.MorphismProperty.RightFraction.map_comp_map_eq_map r₁ r₂
      (MorphismProperty.RightFraction.mk f'' hf'' g'') hcomm Qh hQh

end DerivedCategory

/-! ### Joint non-vacuity and non-triviality witness in `AddCommGrpCat.{0}` -/

namespace CochainComplex

open _root_.CochainComplex

section ZModTwoRoofWitness

/-- In `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)`, the image of the free-resolution
augmentation `zModTwoAugmentation` onto `(ZMod 2)[0]` belongs to `HomotopyCategory.quasiIso`. -/
theorem quasiIso_quotient_map_zModTwoAugmentation :
    _root_.HomotopyCategory.quasiIso AddCommGrpCat.{0} (ComplexShape.up ℤ)
      ((_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).map
        zModTwoAugmentation) := by
  rw [_root_.HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
  exact quasiIso_zModTwoAugmentation

/-- Although `zModTwoAugmentation` maps into `HomotopyCategory.quasiIso`, its image in
`HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` is not an isomorphism. -/
theorem not_isIso_quotient_map_zModTwoAugmentation :
    ¬ IsIso ((_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).map
        zModTwoAugmentation) := by
  rw [HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences]
  exact not_homotopyEquivalence_zModTwoAugmentation

private lemma isZero_quotient_of_acyclic_two_term (C : CochainComplex AddCommGrpCat.{0} ℤ)
    (hA : C.Acyclic) (hZ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (C.X i)) :
    IsZero ((_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).obj C) := by
  have hex_neg : (C.sc' (-2) (-1) 0).Exact :=
    (C.exactAt_iff' (-2) (-1) 0 (by simp) (by simp)).mp (hA (-1))
  have hmono : Mono (C.d (-1) 0) :=
    hex_neg.mono_g ((hZ (-2) (by lia) (by lia)).eq_of_src _ _)
  have hex_zero : (C.sc' (-1) 0 1).Exact :=
    (C.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mp (hA 0)
  have hepi : Epi (C.d (-1) 0) :=
    hex_zero.epi_f ((hZ 1 (by lia) (by lia)).eq_of_tgt _ _)
  have hiso : IsIso (C.d (-1) 0) := isIso_of_mono_of_epi (C.d (-1) 0)
  let idC : C ⟶ C := 𝟙 C
  let zeroC : C ⟶ C := 0
  let k : ∀ i : ℤ, C.X i ⟶ C.X (i - 1) := fun i ↦
    if hi : i = 0 then
      (C.XIsoOfEq hi).hom ≫ inv (C.d (-1) 0) ≫
        (C.XIsoOfEq (show (-1 : ℤ) = i - 1 by lia)).hom
    else 0
  have hk : ∀ i : ℤ,
      idC.f i - zeroC.f i =
        k i ≫ C.d (i - 1) i +
          C.d i (i + 1) ≫ k (i + 1) ≫ (C.XIsoOfEq (add_sub_cancel_right i 1)).hom := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [k, idC, zeroC]
      rw [dite_eq_left rfl, dite_eq_right (by lia : (0 + 1 : ℤ) ≠ 0)]
      change 𝟙 (C.X 0) - 0 =
        ((C.XIsoOfEq rfl).hom ≫ inv (C.d (-1) 0) ≫ (C.XIsoOfEq rfl).hom) ≫ C.d (-1) 0 +
          C.d 0 (0 + 1) ≫ 0 ≫ (C.XIsoOfEq rfl).hom
      simp
    · by_cases hi1 : i = -1
      · subst hi1
        dsimp only [k, idC, zeroC]
        rw [dite_eq_right (by lia : (-1 : ℤ) ≠ 0), dite_eq_left (by lia : (-1 + 1 : ℤ) = 0)]
        change 𝟙 (C.X (-1)) - 0 =
          0 ≫ C.d (-1 - 1) (-1) +
            C.d (-1) 0 ≫
              ((C.XIsoOfEq rfl).hom ≫ inv (C.d (-1) 0) ≫ (C.XIsoOfEq rfl).hom) ≫
                (C.XIsoOfEq rfl).hom
        simp
      · exact (hZ i hi1 hi0).eq_of_src _ _
  rw [_root_.HomotopyCategory.isZero_quotient_obj_iff]
  exact ⟨homotopyOfPrevFamily zeroC idC k hk⟩

/-- No morphism in `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` from `(ZMod 2)[0]` to
`zModTwoResolution` factors the identity of `(ZMod 2)[0]` through `zModTwoAugmentation`. -/
theorem not_exists_factorization_zModTwoAugmentation :
    ∀ φ :
      (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
            (AddCommGrpCat.of (ZMod 2))) ⟶
        (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).obj
          zModTwoResolution,
      φ ≫ (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).map
          zModTwoAugmentation ≠
        (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).map (𝟙 _) := by
  let L₀ := (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
    (AddCommGrpCat.of (ZMod 2))
  let Q := _root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)
  intro φ hfac
  obtain ⟨g, rfl⟩ := Q.map_surjective φ
  rw [← Q.map_comp] at hfac
  have hq_g : QuasiIso g := by
    rw [quasiIso_cochain_iff_isIso_homologyMap]
    intro i
    have hhi : HomologicalComplex.homologyMap (g ≫ zModTwoAugmentation) i =
        HomologicalComplex.homologyMap (𝟙 L₀) i :=
      homologyMap_eq_of_nonempty_homotopy ⟨_root_.HomotopyCategory.homotopyOfEq _ _ hfac⟩ i
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hhi
    have hiso_β : IsIso (HomologicalComplex.homologyMap zModTwoAugmentation i) :=
      (quasiIso_cochain_iff_isIso_homologyMap zModTwoAugmentation).mp
        quasiIso_zModTwoAugmentation i
    have h_eq : HomologicalComplex.homologyMap g i =
        inv (HomologicalComplex.homologyMap zModTwoAugmentation i) := by
      rw [← cancel_mono (HomologicalComplex.homologyMap zModTwoAugmentation i), hhi,
        IsIso.inv_hom_id]
    rw [h_eq]
    infer_instance
  have hZeroCone : IsZero (Q.obj (mappingCone g)) := by
    refine isZero_quotient_of_acyclic_two_term (mappingCone g)
      (@acyclic_mappingCone_of_quasiIso _ _ _ _ _ g hq_g) (fun i hi1 hi0 ↦ ?_)
    rw [mappingCone.isZero_X_iff]
    exact ⟨HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (i + 1) (by lia),
      isZero_zModTwoResolution_X_of_ne i hi1 hi0⟩
  have hiso_g : IsIso (Q.map g) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ (mappingCone.triangleh g)
      (_root_.HomotopyCategory.mappingCone_triangleh_distinguished g)).mp hZeroCone
  rw [Q.map_comp, Q.map_id] at hfac
  have heq_β : Q.map zModTwoAugmentation = inv (Q.map g) := by
    rw [← cancel_epi (Q.map g), hfac, IsIso.hom_inv_id]
  have hiso_β : IsIso (Q.map zModTwoAugmentation) := by
    rw [heq_β]
    infer_instance
  exact not_isIso_quotient_map_zModTwoAugmentation hiso_β

/-- Every cochain morphism `(ZMod 2)[0] ⟶ zModTwoResolution` in
`CochainComplex AddCommGrpCat.{0} ℤ` is chain homotopic to `0`. -/
theorem nonempty_homotopy_zero_of_single_to_zModTwoResolution
    (g : (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
        (AddCommGrpCat.of (ZMod 2)) ⟶ zModTwoResolution) :
    Nonempty (Homotopy g 0) := by
  let Z₂ := AddCommGrpCat.of (ZMod 2)
  let L₀ := (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj Z₂
  let Q := _root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)
  obtain ⟨u, hu⟩ :=
    (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).map_surjective
      (g ≫ zModTwoAugmentation)
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
    intro x
    have hx := x.val_lt
    have hv : x.val = 0 ∨ x.val = 1 := by lia
    rcases hv with h0 | h1
    · exact Or.inl (ZMod.val_injective 2 (h0.trans (by rfl : (0 : ZMod 2).val = 0).symm))
    · exact Or.inr (ZMod.val_injective 2 (h1.trans (by rfl : (1 : ZMod 2).val = 1).symm))
  have hu0 : u = 0 := by
    rcases hz2 (u (1 : ZMod 2)) with h1 | h1
    · apply AddCommGrpCat.ext
      intro (x : ZMod 2)
      rcases hz2 x with rfl | rfl
      · exact map_zero u.hom
      · exact h1
    · exfalso
      have huid : u = 𝟙 Z₂ := by
        apply AddCommGrpCat.ext
        intro (x : ZMod 2)
        rcases hz2 x with rfl | rfl
        · exact map_zero u.hom
        · exact h1
      apply not_exists_factorization_zModTwoAugmentation (Q.map g)
      rw [← Q.map_comp, ← hu, huid, CategoryTheory.Functor.map_id]
  have hgβ : g ≫ zModTwoAugmentation = 0 := by
    rw [← hu, hu0, CategoryTheory.Functor.map_zero]
  have hiso_β0 : IsIso (HomologicalComplex.homologyMap zModTwoAugmentation 0) :=
    (quasiIso_cochain_iff_isIso_homologyMap zModTwoAugmentation).mp
      quasiIso_zModTwoAugmentation 0
  have hhom_g0 : HomologicalComplex.homologyMap g 0 = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap zModTwoAugmentation 0), zero_comp,
      ← HomologicalComplex.homologyMap_comp, hgβ, HomologicalComplex.homologyMap_zero]
  let eL : L₀.X 0 ≅ Z₂ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z₂
  have hp0 : (eL.inv ≫ g.f 0) ≫ zModTwoResolution.pOpcycles 0 = 0 := by
    rw [assoc, ← HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles (ComplexShape.up ℤ) 0 Z₂,
      assoc, ← HomologicalComplex.cyclesMap_i_assoc g 0,
      ← HomologicalComplex.homology_π_ι,
      ← HomologicalComplex.homologyπ_naturality_assoc g 0, hhom_g0, zero_comp, comp_zero, comp_zero]
  have hex_op :
      (ShortComplex.mk (zModTwoResolution.d (-1) 0) (zModTwoResolution.pOpcycles 0)
        (zModTwoResolution.d_pOpcycles (-1) 0)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (zModTwoResolution.opcyclesIsCokernel (-1) 0 (by simp))
  have hx0 : (zModTwoResolution.pOpcycles 0) ((eL.inv ≫ g.f 0) (1 : ZMod 2)) = 0 := by
    rw [← ConcreteCategory.comp_apply, hp0]
    rfl
  obtain ⟨y₀, hy₀⟩ := (ShortComplex.ab_exact_iff _).mp hex_op ((eL.inv ≫ g.f 0) (1 : ZMod 2)) hx0
  change (zModTwoResolution.d (-1) 0) y₀ = (eL.inv ≫ g.f 0) (1 : ZMod 2) at hy₀
  have hiso_β_neg : IsIso (HomologicalComplex.homologyMap zModTwoAugmentation (-1)) :=
    (quasiIso_cochain_iff_isIso_homologyMap zModTwoAugmentation).mp
      quasiIso_zModTwoAugmentation (-1)
  have hZeroH_neg : IsZero (zModTwoResolution.homology (-1)) :=
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 Z₂ (-1) (by lia)).of_iso
      (asIso (HomologicalComplex.homologyMap zModTwoAugmentation (-1)))
  have hex_neg : (zModTwoResolution.sc' (-2) (-1) 0).Exact :=
    (zModTwoResolution.exactAt_iff' (-2) (-1) 0 (by simp) (by simp)).mp
      ((zModTwoResolution.exactAt_iff_isZero_homology (-1)).mpr hZeroH_neg)
  have hmono_d : Mono (zModTwoResolution.d (-1) 0) :=
    hex_neg.mono_g ((isZero_zModTwoResolution_X_of_ne (-2) (by lia) (by lia)).eq_of_src _ _)
  have hinj_d : Function.Injective (zModTwoResolution.d (-1) 0) :=
    (AddCommGrpCat.mono_iff_injective _).mp hmono_d
  have hy₀_two : (2 : ℕ) • y₀ = 0 := by
    rw [two_nsmul]
    apply hinj_d
    change (zModTwoResolution.d (-1) 0).hom (y₀ + y₀) = (zModTwoResolution.d (-1) 0).hom 0
    rw [map_add, map_zero]
    change (zModTwoResolution.d (-1) 0) y₀ + (zModTwoResolution.d (-1) 0) y₀ = 0
    rw [hy₀]
    change (eL.inv ≫ g.f 0).hom 1 + (eL.inv ≫ g.f 0).hom 1 = 0
    rw [← map_add, show ((1 : ZMod 2) + 1) = 0 from rfl, map_zero]
  have hmod_smul : ∀ n : ℕ, (n % 2) • y₀ = n • y₀ := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 2]
    rw [add_nsmul, mul_nsmul, hy₀_two, smul_zero, zero_add]
  let liftZ2 : Z₂ ⟶ zModTwoResolution.X (-1) :=
    AddCommGrpCat.ofHom
      { toFun := fun x : ZMod 2 ↦ x.val • y₀
        map_zero' := by simp
        map_add' := fun a b ↦ by
          rw [ZMod.val_add, hmod_smul, add_nsmul] }
  have hlift : liftZ2 ≫ zModTwoResolution.d (-1) 0 = eL.inv ≫ g.f 0 := by
    apply AddCommGrpCat.ext
    intro (x : ZMod 2)
    rcases hz2 x with rfl | rfl
    · change (zModTwoResolution.d (-1) 0).hom ((0 : ZMod 2).val • y₀) = (eL.inv ≫ g.f 0).hom 0
      simp
    · change (zModTwoResolution.d (-1) 0).hom ((1 : ZMod 2).val • y₀) = (eL.inv ≫ g.f 0).hom 1
      have hval1 : (1 : ZMod 2).val = 1 := rfl
      rw [hval1, one_nsmul]
      exact hy₀
  let zeroMap : L₀ ⟶ zModTwoResolution := 0
  let k : ∀ i : ℤ, L₀.X i ⟶ zModTwoResolution.X (i - 1) := fun i ↦
    if hi : i = 0 then
      (L₀.XIsoOfEq hi).hom ≫ eL.hom ≫ liftZ2 ≫
        (zModTwoResolution.XIsoOfEq (show (-1 : ℤ) = i - 1 by lia)).hom
    else 0
  have hk : ∀ i : ℤ,
      g.f i - zeroMap.f i =
        k i ≫ zModTwoResolution.d (i - 1) i +
          L₀.d i (i + 1) ≫ k (i + 1) ≫
            (zModTwoResolution.XIsoOfEq (add_sub_cancel_right i 1)).hom := by
    intro i
    by_cases hi : i = 0
    · subst hi
      dsimp only [k, zeroMap]
      rw [dite_eq_left rfl]
      change g.f 0 - 0 =
        ((L₀.XIsoOfEq rfl).hom ≫ eL.hom ≫ liftZ2 ≫ (zModTwoResolution.XIsoOfEq rfl).hom) ≫
          zModTwoResolution.d (-1) 0 +
        0 ≫ k (0 + 1) ≫ (zModTwoResolution.XIsoOfEq (add_sub_cancel_right 0 1)).hom
      simp only [sub_zero, zero_comp, add_zero, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
        id_comp, comp_id, assoc]
      exact ((Iso.eq_inv_comp eL).mp hlift).symm
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z₂ i hi).eq_of_src _ _
  exact ⟨homotopyOfPrevFamily zeroMap g k hk⟩

/-- Every morphism in `HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)` from `(ZMod 2)[0]` to
`zModTwoResolution` is zero. -/
theorem hom_quotient_single_zModTwoResolution_eq_zero
    (φ :
      (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
            (AddCommGrpCat.of (ZMod 2))) ⟶
        (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).obj
          zModTwoResolution) :
    φ = 0 := by
  obtain ⟨g, rfl⟩ :=
    (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).map_surjective φ
  rw [_root_.HomotopyCategory.quotient_map_eq_zero_iff]
  exact nonempty_homotopy_zero_of_single_to_zModTwoResolution g

/-- For `α₀ = 𝟙 ((ZMod 2)[0])` and `β₀ = zModTwoAugmentation`, the right roof leg
`roofProjRight α₀ β₀` has non-zero image in
`HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)`. -/
theorem quotient_map_roofProjRight_zModTwoAugmentation_ne_zero :
    (_root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)).map
        (roofProjRight
          (𝟙 ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
            (AddCommGrpCat.of (ZMod 2))))
          zModTwoAugmentation) ≠ 0 := by
  let Z₂ := AddCommGrpCat.of (ZMod 2)
  let L₀ := (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj Z₂
  let Q := _root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)
  intro hzero
  have hcomm := roof_comm_homotopyCategory (𝟙 L₀) zModTwoAugmentation
  change Q.map (roofProjLeft (𝟙 L₀) zModTwoAugmentation) ≫ Q.map (𝟙 L₀) =
    Q.map (roofProjRight (𝟙 L₀) zModTwoAugmentation) ≫ Q.map zModTwoAugmentation at hcomm
  rw [hzero, zero_comp, Q.map_id, comp_id] at hcomm
  let pL := roofProjLeft (𝟙 L₀) zModTwoAugmentation
  have hq : QuasiIso pL := inferInstance
  let f0 := HomologicalComplex.homologyMap pL 0
  have hiso0 : IsIso f0 := (quasiIso_cochain_iff_isIso_homologyMap pL).mp hq 0
  have hhom0 : f0 = 0 := by
    dsimp only [f0]
    rw [← HomologicalComplex.homologyMap_zero
      (K := roofApex (𝟙 L₀) zModTwoAugmentation) (L := L₀) 0]
    exact homologyMap_eq_of_nonempty_homotopy
      ((_root_.HomotopyCategory.quotient_map_eq_zero_iff pL).mp hcomm) 0
  let inv_f0 := inv f0
  have hid0 : inv_f0 ≫ f0 = 𝟙 (L₀.homology 0) := IsIso.inv_hom_id f0
  rw [hhom0, comp_zero] at hid0
  have hZeroL : IsZero (L₀.homology 0) := (IsZero.iff_id_eq_zero _).mpr hid0.symm
  have hZeroZ₂ : IsZero Z₂ :=
    hZeroL.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Z₂).symm
  have hidZ₂ : 𝟙 Z₂ = 0 := hZeroZ₂.eq_of_src _ _
  have h10 : (1 : ZMod 2) = 0 :=
    congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom hidZ₂)) (1 : ZMod 2)
  exact one_ne_zero h10

/-- Joint non-vacuity and non-triviality benchmark in `AddCommGrpCat.{0}`: for `L₀ = (ZMod 2)[0]`,
`α₀ = 𝟙 L₀`, and `β₀ = zModTwoAugmentation : zModTwoResolution ⟶ L₀`, `β₀` is a quasi-isomorphism
whose image in `K(AddCommGrpCat.{0})` is not invertible and admits no direct factorization of `α₀`,
yet `roofApex α₀ β₀` produces a genuine regular roof with `QuasiIso (roofProjLeft α₀ β₀)`,
commuting diamond in `K(AddCommGrpCat.{0})`, and non-zero right leg in `K(AddCommGrpCat.{0})`. -/
theorem zModTwoAugmentation_roof_nontrivial :
    let L₀ := (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
      (AddCommGrpCat.of (ZMod 2))
    let α₀ := 𝟙 L₀
    let β₀ := zModTwoAugmentation
    let Q := _root_.HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.up ℤ)
    _root_.HomotopyCategory.quasiIso AddCommGrpCat.{0} (ComplexShape.up ℤ) (Q.map β₀) ∧
      ¬ IsIso (Q.map β₀) ∧
      (∀ φ : Q.obj L₀ ⟶ Q.obj zModTwoResolution, φ ≫ Q.map β₀ ≠ Q.map α₀) ∧
      QuasiIso (roofProjLeft α₀ β₀) ∧
      Q.map (roofProjLeft α₀ β₀) ≫ Q.map α₀ = Q.map (roofProjRight α₀ β₀) ≫ Q.map β₀ ∧
      Q.map (roofProjRight α₀ β₀) ≠ 0 :=
  ⟨quasiIso_quotient_map_zModTwoAugmentation,
    not_isIso_quotient_map_zModTwoAugmentation,
    not_exists_factorization_zModTwoAugmentation,
    inferInstance,
    roof_comm_homotopyCategory _ _,
    quotient_map_roofProjRight_zModTwoAugmentation_ne_zero⟩

end ZModTwoRoofWitness

end CochainComplex

end Papers.arxiv_1507_04685

end
