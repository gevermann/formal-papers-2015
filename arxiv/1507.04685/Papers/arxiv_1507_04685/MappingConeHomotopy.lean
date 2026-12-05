module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.QuasiIso

import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Mapping Cones, Chain Homotopies, and Quasi-Isomorphisms of Cochain Complexes

This module formalizes Section 2 ("Mapping Cone and Homotopy") of Selcan Aksoy,
*Composition of Roofs in Derived Category* (`arXiv:1507.04685v1`), over Mathlib's
canonical category `CochainComplex A ℤ` of `ℤ`-indexed cochain complexes.

## Main declarations

All public declarations live in `namespace Papers.arxiv_1507_04685.CochainComplex`:

- **Abelian structure and finite (co)products on `CochainComplex A ℤ`**:
  - `abelianCochainComplex`, `homAddCommGroup`, `hasFiniteProducts_cochainComplex`,
    `hasFiniteCoproducts_cochainComplex`.
- **Quasi-isomorphisms via cohomology**:
  - `quasiIso_cochain_iff_isIso_homologyMap`.
- **Mapping cone degreewise biproduct decomposition and explicit differential**:
  - `mappingConeXIsoBiprod`, `mappingConeXIsoBiprod_def`, `mappingConeXIsoBiprod'`,
    `mappingConeXIsoBiprod'_eq`, `mappingConeXIsoShiftBiprod`, `mappingConeXIsoShiftBiprod_def`.
  - `mappingConeXIsoBiprod_hom_fst`, `mappingConeXIsoBiprod_hom_snd`,
    `inl_mappingConeXIsoBiprod_inv`, `inr_mappingConeXIsoBiprod_inv`,
    `inl_v_mappingConeXIsoBiprod_hom`, `inr_f_mappingConeXIsoBiprod_hom`,
    `mappingConeXIsoBiprod_inv_fst_v`, `mappingConeXIsoBiprod_inv_snd_v`,
    `mappingConeXIsoBiprod_hom`, `mappingConeXIsoBiprod_inv`.
  - `mappingCone_d_biprod`, `mappingCone_d_biprod'`, `biprod_lift_mappingCone_d_biprod`,
    `biprod_lift_mappingCone_d_biprod'`, `mappingCone_d_comp_d`, `mappingCone_biprod_d_comp_d`.
- **Chain homotopies and homotopy equivalences**:
  - `homotopyOfPrevFamily`, `homotopyOfPrevFamily_def`, `homotopyOfPrevFamily_hom_prev`,
    `homotopyOfPrevFamily_hom_of_ne`, `homotopySymmOfPrevFamily`, `homotopySymmOfPrevFamily_def`,
    `homotopySymmOfPrevFamily_hom_prev`, `nonempty_homotopy_iff_exists_prev_family`,
    `nonempty_homotopy_iff_exists_cochain_prev`.
  - `mem_homotopyEquivalences_cochain_iff`, `nonempty_homotopyEquiv_cochain_iff`.
- **Cohomology invariance and strictness of homotopy equivalence vs. quasi-isomorphism**:
  - `homologyMap_eq_of_nonempty_homotopy`, `isIso_homologyMap_of_mem_homotopyEquivalences`,
    `nonempty_homology_iso_of_mem_homotopyEquivalences`, `quasiIso_of_mem_homotopyEquivalences`.
  - `zModTwoResolution`, `zModTwoAugmentation`, `instQuasiIsoZModTwoAugmentation`,
    `quasiIso_zModTwoAugmentation`, `not_homotopyEquivalence_zModTwoAugmentation`,
    `isZero_zModTwoResolution_X_of_ne`, `exists_quasiIso_not_homotopyEquivalence`.

## Source correspondence

- Section 2, opening paragraph (abelian structure, morphism groups, finite products and
  coproducts on $C(\mathcal{A})$): `Papers.arxiv_1507_04685.CochainComplex.abelianCochainComplex`,
  `Papers.arxiv_1507_04685.CochainComplex.homAddCommGroup`,
  `Papers.arxiv_1507_04685.CochainComplex.hasFiniteProducts_cochainComplex`,
  `Papers.arxiv_1507_04685.CochainComplex.hasFiniteCoproducts_cochainComplex`.
- Definition 2.0.1 (quasi-isomorphism of cochain complexes):
  `Papers.arxiv_1507_04685.CochainComplex.quasiIso_cochain_iff_isIso_homologyMap`.
- Section 2, mapping cone $MC(f)^i = A[1]^i \oplus B^i = A^{i+1} \oplus B^i$, explicit
  differential $d^i_{MC(f)}(a, b) = (-d^{i+1}_A(a), f^{i+1}(a) + d^i_B(b))$, and
  $d^{i+1}_{MC(f)} \circ d^i_{MC(f)} = 0$:
  `Papers.arxiv_1507_04685.CochainComplex.mappingConeXIsoShiftBiprod`,
  `Papers.arxiv_1507_04685.CochainComplex.mappingConeXIsoBiprod`,
  `Papers.arxiv_1507_04685.CochainComplex.mappingCone_d_biprod`,
  `Papers.arxiv_1507_04685.CochainComplex.biprod_lift_mappingCone_d_biprod`,
  `Papers.arxiv_1507_04685.CochainComplex.mappingCone_d_comp_d`,
  `Papers.arxiv_1507_04685.CochainComplex.mappingCone_biprod_d_comp_d`.
- Definition 2.0.2 (chain homotopy $k^i : A^i \to B^{i-1}$ with
  $g^i - f^i = d^{i-1}_B \circ k^i + k^{i+1} \circ d^i_A$ and homotopy relation $f \sim g$):
  `Papers.arxiv_1507_04685.CochainComplex.homotopyOfPrevFamily`,
  `Papers.arxiv_1507_04685.CochainComplex.homotopySymmOfPrevFamily`,
  `Papers.arxiv_1507_04685.CochainComplex.nonempty_homotopy_iff_exists_prev_family`,
  `Papers.arxiv_1507_04685.CochainComplex.nonempty_homotopy_iff_exists_cochain_prev`.
- Definition 2.0.3 (homotopy equivalence $f : A \to B$ and homotopy equivalent complexes):
  `Papers.arxiv_1507_04685.CochainComplex.mem_homotopyEquivalences_cochain_iff`,
  `Papers.arxiv_1507_04685.CochainComplex.nonempty_homotopyEquiv_cochain_iff`.
- Proposition 2.0.1 ($f \sim g \implies H^\bullet(f) = H^\bullet(g)$):
  `Papers.arxiv_1507_04685.CochainComplex.homologyMap_eq_of_nonempty_homotopy`.
- Corollary 2.0.1 ($f$ homotopy equivalence $\implies H^\bullet(A) \cong H^\bullet(B)$):
  `Papers.arxiv_1507_04685.CochainComplex.isIso_homologyMap_of_mem_homotopyEquivalences`,
  `Papers.arxiv_1507_04685.CochainComplex.nonempty_homology_iso_of_mem_homotopyEquivalences`.
- Section 2, closing remark (every homotopy equivalence is a quasi-isomorphism, whereas a
  quasi-isomorphism need not be a homotopy equivalence):
  `Papers.arxiv_1507_04685.CochainComplex.quasiIso_of_mem_homotopyEquivalences`,
  `Papers.arxiv_1507_04685.CochainComplex.zModTwoResolution`,
  `Papers.arxiv_1507_04685.CochainComplex.zModTwoAugmentation`,
  `Papers.arxiv_1507_04685.CochainComplex.quasiIso_zModTwoAugmentation`,
  `Papers.arxiv_1507_04685.CochainComplex.not_homotopyEquivalence_zModTwoAugmentation`,
  `Papers.arxiv_1507_04685.CochainComplex.exists_quasiIso_not_homotopyEquivalence`.
-/

public section

open CategoryTheory Category Limits Preadditive
open _root_.CochainComplex

namespace Papers.arxiv_1507_04685.CochainComplex

/-! ### Abelian structure and quasi-isomorphisms on `CochainComplex A ℤ` -/

section AbelianStructure

variable (A : Type*) [Category* A] [Abelian A]

/-- For an abelian category `A`, the category `CochainComplex A ℤ` of `ℤ`-indexed cochain
complexes in `A` is abelian. -/
@[instance_reducible]
noncomputable def abelianCochainComplex : Abelian (CochainComplex A ℤ) :=
  inferInstance

/-- Morphisms between two cochain complexes in an abelian category `A` form an additive
commutative group. -/
@[instance_reducible]
def homAddCommGroup (K L : CochainComplex A ℤ) : AddCommGroup (K ⟶ L) :=
  inferInstance

/-- For an abelian category `A`, the category `CochainComplex A ℤ` has all finite products. -/
theorem hasFiniteProducts_cochainComplex : HasFiniteProducts (CochainComplex A ℤ) :=
  inferInstance

/-- For an abelian category `A`, the category `CochainComplex A ℤ` has all finite coproducts. -/
theorem hasFiniteCoproducts_cochainComplex : HasFiniteCoproducts (CochainComplex A ℤ) :=
  inferInstance

end AbelianStructure

section QuasiIso

variable {A : Type*} [Category* A] [Abelian A] {K L : CochainComplex A ℤ}

/-- A morphism `f : K ⟶ L` of `ℤ`-indexed cochain complexes in an abelian category is a
quasi-isomorphism if and only if the induced cohomology map in every degree `i : ℤ` is an
isomorphism. -/
@[simp, grind =]
theorem quasiIso_cochain_iff_isIso_homologyMap (f : K ⟶ L) :
    QuasiIso f ↔ ∀ i : ℤ, IsIso (HomologicalComplex.homologyMap f i) := by
  simp_rw [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]

end QuasiIso

/-! ### Mapping cone degreewise biproduct decomposition and explicit differential -/

section MappingCone

variable {A : Type*} [Category* A] [Preadditive A] [HasBinaryBiproducts A]
  {K L : CochainComplex A ℤ}

/-- In degree `i : ℤ`, the mapping cone of `f : K ⟶ L` decomposes canonically as the binary
biproduct `K.X (i + 1) ⊞ L.X i`. -/
noncomputable def mappingConeXIsoBiprod (f : K ⟶ L) (i : ℤ) :
    (mappingCone f).X i ≅ K.X (i + 1) ⊞ L.X i :=
  HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl

theorem mappingConeXIsoBiprod_def (f : K ⟶ L) (i : ℤ) :
    mappingConeXIsoBiprod f i =
      HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl := by
  rfl

/-- Two-index variant of `mappingConeXIsoBiprod` identifying `(mappingCone f).X i` with
`K.X j ⊞ L.X i` whenever `i + 1 = j` (such as `j = i + 2` in degree `i + 1`). -/
noncomputable def mappingConeXIsoBiprod' (f : K ⟶ L) (i j : ℤ) (hij : i + 1 = j) :
    (mappingCone f).X i ≅ K.X j ⊞ L.X i :=
  HomologicalComplex.homotopyCofiber.XIsoBiprod f i j hij

theorem mappingConeXIsoBiprod'_eq (f : K ⟶ L) (i : ℤ) :
    mappingConeXIsoBiprod' f i (i + 1) rfl = mappingConeXIsoBiprod f i := by
  rfl

/-- In degree `i : ℤ`, the mapping cone of `f : K ⟶ L` decomposes canonically as the binary
biproduct `(K⟦(1 : ℤ)⟧).X i ⊞ L.X i`. -/
noncomputable def mappingConeXIsoShiftBiprod (f : K ⟶ L) (i : ℤ) :
    (mappingCone f).X i ≅ (K⟦(1 : ℤ)⟧).X i ⊞ L.X i :=
  mappingConeXIsoBiprod f i

theorem mappingConeXIsoShiftBiprod_def (f : K ⟶ L) (i : ℤ) :
    mappingConeXIsoShiftBiprod f i = mappingConeXIsoBiprod f i := by
  rfl

@[reassoc (attr := simp)]
theorem inl_mappingConeXIsoBiprod_inv (f : K ⟶ L) (i : ℤ) :
    biprod.inl ≫ (mappingConeXIsoBiprod f i).inv =
      (mappingCone.inl f).v (i + 1) i (add_neg_cancel_right i 1) := by
  dsimp [mappingConeXIsoBiprod, mappingCone.inl]
  exact HomologicalComplex.homotopyCofiber.inl_XIsoBiprod_inv f (i + 1) i rfl

@[reassoc (attr := simp)]
theorem inr_mappingConeXIsoBiprod_inv (f : K ⟶ L) (i : ℤ) :
    biprod.inr ≫ (mappingConeXIsoBiprod f i).inv = (mappingCone.inr f).f i := by
  dsimp [mappingConeXIsoBiprod, mappingCone.inr]
  exact HomologicalComplex.homotopyCofiber.inr_XIsoBiprod_inv f (i + 1) i rfl

@[reassoc (attr := simp)]
theorem inl_v_mappingConeXIsoBiprod_hom (f : K ⟶ L) (i : ℤ) :
    (mappingCone.inl f).v (i + 1) i (add_neg_cancel_right i 1) ≫
      (mappingConeXIsoBiprod f i).hom = biprod.inl := by
  rw [← inl_mappingConeXIsoBiprod_inv, assoc, Iso.inv_hom_id, comp_id]

@[reassoc (attr := simp)]
theorem inr_f_mappingConeXIsoBiprod_hom (f : K ⟶ L) (i : ℤ) :
    (mappingCone.inr f).f i ≫ (mappingConeXIsoBiprod f i).hom = biprod.inr := by
  rw [← inr_mappingConeXIsoBiprod_inv, assoc, Iso.inv_hom_id, comp_id]

@[reassoc (attr := simp)]
theorem mappingConeXIsoBiprod_hom_fst (f : K ⟶ L) (i : ℤ) :
    (mappingConeXIsoBiprod f i).hom ≫ biprod.fst =
      (mappingCone.fst f).1.v i (i + 1) rfl := by
  rw [← cancel_epi (mappingConeXIsoBiprod f i).inv, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext'
  · rw [inl_mappingConeXIsoBiprod_inv_assoc]
    simp
  · rw [inr_mappingConeXIsoBiprod_inv_assoc]
    simp

@[reassoc (attr := simp)]
theorem mappingConeXIsoBiprod_hom_snd (f : K ⟶ L) (i : ℤ) :
    (mappingConeXIsoBiprod f i).hom ≫ biprod.snd =
      (mappingCone.snd f).v i i (add_zero i) := by
  rw [← cancel_epi (mappingConeXIsoBiprod f i).inv, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext'
  · rw [inl_mappingConeXIsoBiprod_inv_assoc]
    simp
  · rw [inr_mappingConeXIsoBiprod_inv_assoc]
    simp

@[reassoc (attr := simp)]
theorem mappingConeXIsoBiprod_inv_fst_v (f : K ⟶ L) (i : ℤ) :
    (mappingConeXIsoBiprod f i).inv ≫ (mappingCone.fst f).1.v i (i + 1) rfl = biprod.fst := by
  rw [← mappingConeXIsoBiprod_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem mappingConeXIsoBiprod_inv_snd_v (f : K ⟶ L) (i : ℤ) :
    (mappingConeXIsoBiprod f i).inv ≫ (mappingCone.snd f).v i i (add_zero i) = biprod.snd := by
  rw [← mappingConeXIsoBiprod_hom_snd, Iso.inv_hom_id_assoc]

/-- The forward isomorphism `(mappingCone f).X i ⟶ K.X (i + 1) ⊞ L.X i` is the biproduct lift
of the first and second mapping-cone projections. -/
theorem mappingConeXIsoBiprod_hom (f : K ⟶ L) (i : ℤ) :
    (mappingConeXIsoBiprod f i).hom =
      biprod.lift ((mappingCone.fst f).1.v i (i + 1) rfl)
        ((mappingCone.snd f).v i i (add_zero i)) := by
  apply biprod.hom_ext <;> simp

/-- The inverse isomorphism `K.X (i + 1) ⊞ L.X i ⟶ (mappingCone f).X i` is the biproduct
descender of the left and right mapping-cone inclusions. -/
theorem mappingConeXIsoBiprod_inv (f : K ⟶ L) (i : ℤ) :
    (mappingConeXIsoBiprod f i).inv =
      biprod.desc ((mappingCone.inl f).v (i + 1) i (add_neg_cancel_right i 1))
        ((mappingCone.inr f).f i) := by
  apply biprod.hom_ext' <;> simp

/-- Under the degreewise biproduct identifications `(mappingCone f).X i ≅ K.X j ⊞ L.X i` and
`(mappingCone f).X j ≅ K.X k ⊞ L.X j` (for `i + 1 = j` and `j + 1 = k`), the differential
`(mappingCone f).d i j` has block matrix `[[-K.d j k, f.f j], [0, L.d i j]]`. -/
theorem mappingCone_d_biprod' (f : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) :
    (mappingConeXIsoBiprod' f i j hij).inv ≫ (mappingCone f).d i j ≫
        (mappingConeXIsoBiprod' f j k hjk).hom =
      biprod.desc
        (biprod.lift (-K.d j k) (f.f j))
        (biprod.lift 0 (L.d i j)) := by
  subst hij hjk
  simp only [mappingConeXIsoBiprod'_eq]
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp only [assoc, mappingConeXIsoBiprod_hom_fst,
        inl_mappingConeXIsoBiprod_inv_assoc,
        mappingCone.d_fst_v f i (i + 1) (i + 1 + 1) rfl rfl]
      simp
    · simp only [assoc, mappingConeXIsoBiprod_hom_snd,
        inl_mappingConeXIsoBiprod_inv_assoc,
        mappingCone.d_snd_v f i (i + 1) rfl]
      simp
  · apply biprod.hom_ext
    · simp only [assoc, inr_mappingConeXIsoBiprod_inv_assoc,
        mappingCone.inr_f_d_assoc]
      simp
    · simp only [assoc, inr_mappingConeXIsoBiprod_inv_assoc,
        mappingCone.inr_f_d_assoc]
      simp

/-- Under the degreewise biproduct identifications `(mappingCone f).X i ≅ K.X (i + 1) ⊞ L.X i`,
the differential `(mappingCone f).d i (i + 1)` has block matrix
`[[-K.d (i + 1) (i + 1 + 1), f.f (i + 1)], [0, L.d i (i + 1)]]`. -/
theorem mappingCone_d_biprod (f : K ⟶ L) (i : ℤ) :
    (mappingConeXIsoBiprod f i).inv ≫ (mappingCone f).d i (i + 1) ≫
        (mappingConeXIsoBiprod f (i + 1)).hom =
      biprod.desc
        (biprod.lift (-K.d (i + 1) (i + 1 + 1)) (f.f (i + 1)))
        (biprod.lift 0 (L.d i (i + 1))) :=
  mappingCone_d_biprod' f i (i + 1) (i + 1 + 1) rfl rfl

/-- Generalized-element formula for `(mappingCone f).d i j` under `mappingConeXIsoBiprod'`
(including `(j, k) = (i + 1, i + 2)`): `(a, b) ↦ (-d_K^j(a), f^j(a) + d_L^i(b))`. -/
theorem biprod_lift_mappingCone_d_biprod' (f : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j)
    (hjk : j + 1 = k) {T : A} (a : T ⟶ K.X j) (b : T ⟶ L.X i) :
    biprod.lift a b ≫ (mappingConeXIsoBiprod' f i j hij).inv ≫
        (mappingCone f).d i j ≫ (mappingConeXIsoBiprod' f j k hjk).hom =
      biprod.lift (-(a ≫ K.d j k)) (a ≫ f.f j + b ≫ L.d i j) := by
  rw [mappingCone_d_biprod']
  apply biprod.hom_ext <;> simp

/-- On generalized elements `(a, b) : T ⟶ K.X (i + 1) ⊞ L.X i`, the mapping-cone differential
acts by `(a, b) ↦ (-d_K^{i+1}(a), f^{i+1}(a) + d_L^i(b))`. -/
theorem biprod_lift_mappingCone_d_biprod (f : K ⟶ L) (i : ℤ)
    {T : A} (a : T ⟶ K.X (i + 1)) (b : T ⟶ L.X i) :
    biprod.lift a b ≫ (mappingConeXIsoBiprod f i).inv ≫
        (mappingCone f).d i (i + 1) ≫ (mappingConeXIsoBiprod f (i + 1)).hom =
      biprod.lift (-(a ≫ K.d (i + 1) (i + 1 + 1))) (a ≫ f.f (i + 1) + b ≫ L.d i (i + 1)) :=
  biprod_lift_mappingCone_d_biprod' f i (i + 1) (i + 1 + 1) rfl rfl a b

/-- Consecutive differentials of `mappingCone f` compose to zero in every degree `i : ℤ`. -/
theorem mappingCone_d_comp_d (f : K ⟶ L) (i : ℤ) :
    (mappingCone f).d i (i + 1) ≫ (mappingCone f).d (i + 1) (i + 2) = 0 :=
  (mappingCone f).d_comp_d i (i + 1) (i + 2)

/-- Consecutive explicit biproduct differential blocks of `mappingCone f` compose to zero in
every degree `i : ℤ`. -/
theorem mappingCone_biprod_d_comp_d (f : K ⟶ L) (i : ℤ) :
    biprod.desc
        (biprod.lift (-K.d (i + 1) (i + 2)) (f.f (i + 1)))
        (biprod.lift 0 (L.d i (i + 1))) ≫
      biprod.desc
        (biprod.lift (-K.d (i + 2) (i + 3)) (f.f (i + 2)))
        (biprod.lift 0 (L.d (i + 1) (i + 2))) = 0 := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp
    · simp [f.comm (i + 1) (i + 2)]
  · apply biprod.hom_ext <;> simp

end MappingCone

/-! ### Chain homotopies and homotopy equivalences -/

section Homotopy

variable {A : Type*} [Category* A] [Preadditive A] {K L : CochainComplex A ℤ}

private lemma hom_comp_XIsoOfEq_hom {X : A} (φ : ∀ j : ℤ, X ⟶ L.X j) {j j' : ℤ} (h : j = j') :
    φ j ≫ (L.XIsoOfEq h).hom = φ j' := by
  subst h
  simp

/-- A family of degree-`(-1)` morphisms `k i : K.X i ⟶ L.X (i - 1)` satisfying
`g.f i - f.f i = k i ≫ L.d (i - 1) i + K.d i (i + 1) ≫ k (i + 1)` (transported along
`(i + 1) - 1 = i`) defines a chain homotopy `Homotopy g f`. -/
def homotopyOfPrevFamily (f g : K ⟶ L) (k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1))
    (hk : ∀ i : ℤ,
      g.f i - f.f i =
        k i ≫ L.d (i - 1) i +
          K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom) :
    Homotopy g f where
  hom i j := if h : i - 1 = j then k i ≫ (L.XIsoOfEq h).hom else 0
  zero i j hij := by
    refine dite_eq_right ?_
    change ¬ j + 1 = i at hij
    lia
  comm i := by
    have hd : dNext i (fun i j ↦ if h : i - 1 = j then k i ≫ (L.XIsoOfEq h).hom else 0) =
        K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom := by
      rw [dNext_eq _ (rfl : (ComplexShape.up ℤ).Rel i (i + 1)),
        dite_eq_left (add_sub_cancel_right i 1)]
    have hp : prevD i (fun i j ↦ if h : i - 1 = j then k i ≫ (L.XIsoOfEq h).hom else 0) =
        k i ≫ L.d (i - 1) i := by
      rw [prevD_eq _ (sub_add_cancel i 1 : (ComplexShape.up ℤ).Rel (i - 1) i)]
      simp
    rw [hd, hp]
    have hki := sub_eq_iff_eq_add.mp (hk i)
    abel_nf at hki ⊢
    exact hki

theorem homotopyOfPrevFamily_def (f g : K ⟶ L) (k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1))
    (hk : ∀ i : ℤ,
      g.f i - f.f i =
        k i ≫ L.d (i - 1) i +
          K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom)
    (i j : ℤ) :
    (homotopyOfPrevFamily f g k hk).hom i j =
      if h : i - 1 = j then k i ≫ (L.XIsoOfEq h).hom else 0 := by
  rfl

@[simp, grind =]
theorem homotopyOfPrevFamily_hom_prev (f g : K ⟶ L) (k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1))
    (hk : ∀ i : ℤ,
      g.f i - f.f i =
        k i ≫ L.d (i - 1) i +
          K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom)
    (i : ℤ) :
    (homotopyOfPrevFamily f g k hk).hom i (i - 1) = k i := by
  simp [homotopyOfPrevFamily]

theorem homotopyOfPrevFamily_hom_of_ne (f g : K ⟶ L) (k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1))
    (hk : ∀ i : ℤ,
      g.f i - f.f i =
        k i ≫ L.d (i - 1) i +
          K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom)
    (i j : ℤ) (hij : i - 1 ≠ j) :
    (homotopyOfPrevFamily f g k hk).hom i j = 0 := by
  exact dite_eq_right hij

/-- Symmetric constructor producing `Homotopy f g` from a family `k i : K.X i ⟶ L.X (i - 1)`
satisfying `g.f i - f.f i = k i ≫ L.d (i - 1) i + K.d i (i + 1) ≫ k (i + 1)`. -/
def homotopySymmOfPrevFamily (f g : K ⟶ L) (k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1))
    (hk : ∀ i : ℤ,
      g.f i - f.f i =
        k i ≫ L.d (i - 1) i +
          K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom) :
    Homotopy f g :=
  (homotopyOfPrevFamily f g k hk).symm

theorem homotopySymmOfPrevFamily_def (f g : K ⟶ L) (k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1))
    (hk : ∀ i : ℤ,
      g.f i - f.f i =
        k i ≫ L.d (i - 1) i +
          K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom) :
    homotopySymmOfPrevFamily f g k hk = (homotopyOfPrevFamily f g k hk).symm := by
  rfl

@[simp, grind =]
theorem homotopySymmOfPrevFamily_hom_prev (f g : K ⟶ L) (k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1))
    (hk : ∀ i : ℤ,
      g.f i - f.f i =
        k i ≫ L.d (i - 1) i +
          K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom)
    (i : ℤ) :
    (homotopySymmOfPrevFamily f g k hk).hom i (i - 1) = -k i := by
  simp [homotopySymmOfPrevFamily]

/-- Two morphisms `f g : K ⟶ L` of `ℤ`-indexed cochain complexes are homotopic if and only if
there exists a family `k i : K.X i ⟶ L.X (i - 1)` such that
`g.f i - f.f i = k i ≫ L.d (i - 1) i + K.d i (i + 1) ≫ k (i + 1)` for every `i : ℤ`. -/
theorem nonempty_homotopy_iff_exists_prev_family (f g : K ⟶ L) :
    Nonempty (Homotopy f g) ↔
      ∃ k : ∀ i : ℤ, K.X i ⟶ L.X (i - 1),
        ∀ i : ℤ,
          g.f i - f.f i =
            k i ≫ L.d (i - 1) i +
              K.d i (i + 1) ≫ k (i + 1) ≫ (L.XIsoOfEq (add_sub_cancel_right i 1)).hom := by
  constructor
  · rintro ⟨h⟩
    refine ⟨fun i ↦ h.symm.hom i (i - 1), fun i ↦ ?_⟩
    have hc := h.symm.comm i
    rw [dNext_eq _ (rfl : (ComplexShape.up ℤ).Rel i (i + 1)),
      prevD_eq _ (sub_add_cancel i 1 : (ComplexShape.up ℤ).Rel (i - 1) i),
      ← hom_comp_XIsoOfEq_hom (h.symm.hom (i + 1)) (add_sub_cancel_right i 1)] at hc
    rw [sub_eq_iff_eq_add, hc]
    abel
  · rintro ⟨k, hk⟩
    exact ⟨homotopySymmOfPrevFamily f g k hk⟩

/-- Cochain formulation of chain homotopy without index-transport isomorphisms: `f` and `g` are
homotopic if and only if there exists a `(-1)`-cochain `k` satisfying
`g.f i - f.f i = k.v i (i - 1) _ ≫ L.d (i - 1) i + K.d i (i + 1) ≫ k.v (i + 1) i _` for all `i`. -/
theorem nonempty_homotopy_iff_exists_cochain_prev (f g : K ⟶ L) :
    Nonempty (Homotopy f g) ↔
      ∃ k : HomComplex.Cochain K L (-1),
        ∀ i : ℤ,
          g.f i - f.f i =
            k.v i (i - 1) (sub_eq_add_neg i 1).symm ≫ L.d (i - 1) i +
              K.d i (i + 1) ≫ k.v (i + 1) i (add_neg_cancel_right i 1) := by
  rw [nonempty_homotopy_iff_exists_prev_family]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨HomComplex.Cochain.mk (fun p q hpq ↦
      k p ≫ (L.XIsoOfEq (by lia : p - 1 = q)).hom), fun i ↦ ?_⟩
    simpa using hk i
  · rintro ⟨k, hk⟩
    refine ⟨fun i ↦ k.v i (i - 1) (sub_eq_add_neg i 1).symm, fun i ↦ ?_⟩
    rw [HomComplex.Cochain.v_comp_XIsoOfEq_hom]
    exact hk i

/-- A morphism `f : K ⟶ L` of `ℤ`-indexed cochain complexes is a homotopy equivalence if and
only if there exists a morphism `g : L ⟶ K` such that `g ≫ f` is homotopic to `𝟙 L` and
`f ≫ g` is homotopic to `𝟙 K`. -/
theorem mem_homotopyEquivalences_cochain_iff {f : K ⟶ L} :
    HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f ↔
      ∃ g : L ⟶ K, Nonempty (Homotopy (g ≫ f) (𝟙 L)) ∧ Nonempty (Homotopy (f ≫ g) (𝟙 K)) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.inv, ⟨e.homotopyInvHomId⟩, ⟨e.homotopyHomInvId⟩⟩
  · rintro ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩
    exact ⟨{ hom := f, inv := g, homotopyHomInvId := h₂, homotopyInvHomId := h₁ }, rfl⟩

/-- Two `ℤ`-indexed cochain complexes `K` and `L` are homotopy equivalent if and only if there
exists a homotopy equivalence `K ⟶ L`. -/
theorem nonempty_homotopyEquiv_cochain_iff (K L : CochainComplex A ℤ) :
    Nonempty (HomotopyEquiv K L) ↔
      ∃ f : K ⟶ L, HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom, ⟨e, rfl⟩⟩
  · rintro ⟨_, e, rfl⟩
    exact ⟨e⟩

end Homotopy

/-! ### Cohomology invariance and strictness of homotopy equivalence vs. quasi-isomorphism -/

section CohomologyAndQuasiIso

variable {A : Type*} [Category* A] [Abelian A] {K L : CochainComplex A ℤ}

/-- Homotopic morphisms of `ℤ`-indexed cochain complexes in an abelian category induce equal
morphisms on cohomology in every degree `i : ℤ`. -/
theorem homologyMap_eq_of_nonempty_homotopy {f g : K ⟶ L} (h : Nonempty (Homotopy f g))
    (i : ℤ) :
    HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i := by
  obtain ⟨ho⟩ := h
  exact ho.homologyMap_eq i

/-- Every homotopy equivalence of `ℤ`-indexed cochain complexes in an abelian category induces
an isomorphism on cohomology in every degree `i : ℤ`. -/
theorem isIso_homologyMap_of_mem_homotopyEquivalences {f : K ⟶ L}
    (hf : HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f) (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap f i) := by
  obtain ⟨e, rfl⟩ := hf
  exact (e.toHomologyIso i).isIso_hom

/-- If `f : K ⟶ L` is a homotopy equivalence of `ℤ`-indexed cochain complexes in an abelian
category, then `K.homology i` and `L.homology i` are isomorphic in every degree `i : ℤ`. -/
theorem nonempty_homology_iso_of_mem_homotopyEquivalences {f : K ⟶ L}
    (hf : HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f) (i : ℤ) :
    Nonempty (K.homology i ≅ L.homology i) := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨e.toHomologyIso i⟩

/-- Every homotopy equivalence of `ℤ`-indexed cochain complexes in an abelian category is a
quasi-isomorphism. -/
theorem quasiIso_of_mem_homotopyEquivalences {f : K ⟶ L}
    (hf : HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f) :
    QuasiIso f := by
  obtain ⟨e, rfl⟩ := hf
  infer_instance

end CohomologyAndQuasiIso

section Counterexample

private def zModTwoShortComplexAb : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk
    (AddCommGrpCat.ofHom
      { toFun := fun n : ℤ ↦ 2 * n
        map_zero' := by simp
        map_add' := fun a b ↦ mul_add 2 a b })
    (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)))
    (by
      apply AddCommGrpCat.ext
      intro (n : ℤ)
      change (((2 * n : ℤ) : ZMod 2)) = 0
      rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul])

private lemma shortExact_zModTwoShortComplexAb : zModTwoShortComplexAb.ShortExact where
  mono_f := by
    rw [AddCommGrpCat.mono_iff_injective]
    dsimp [zModTwoShortComplexAb]
    intro (a : ℤ) (b : ℤ) hab
    change (2 : ℤ) * a = 2 * b at hab
    lia
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    dsimp [zModTwoShortComplexAb]
    intro (x : ZMod 2)
    refine ⟨(x.val : ℤ), ?_⟩
    change (((x.val : ℕ) : ℤ) : ZMod 2) = x
    simp
  exact := by
    rw [ShortComplex.ab_exact_iff]
    dsimp [zModTwoShortComplexAb]
    intro (m : ℤ) hm
    change (m : ZMod 2) = 0 at hm
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp hm
    exact ⟨k, rfl⟩

private noncomputable def zModTwoShortComplex :
    ShortComplex (CochainComplex AddCommGrpCat.{0} ℤ) :=
  zModTwoShortComplexAb.map (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0)

private lemma shortExact_zModTwoShortComplex : zModTwoShortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i ↦ ?_)
  by_cases hi : i = 0
  · subst hi
    exact ShortComplex.shortExact_of_iso
      (zModTwoShortComplexAb.mapNatIso
        (HomologicalComplex.singleCompEvalIsoSelf AddCommGrpCat.{0} (ComplexShape.up ℤ) 0)).symm
      shortExact_zModTwoShortComplexAb
  · have hX₁ : IsZero ((zModTwoShortComplex.map
        (HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℤ) i)).X₁) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi
    have hX₂ : IsZero ((zModTwoShortComplex.map
        (HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℤ) i)).X₂) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi
    have hX₃ : IsZero ((zModTwoShortComplex.map
        (HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℤ) i)).X₃) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ hX₂
        mono_f := ⟨fun _ _ _ ↦ hX₁.eq_of_tgt _ _⟩
        epi_g := ⟨fun _ _ _ ↦ hX₃.eq_of_src _ _⟩ }

/-- Two-term free resolution `0 → ℤ -(*2)-> ℤ → 0` (concentrated in degrees `-1` and `0`) of
`ZMod 2` in `CochainComplex AddCommGrpCat.{0} ℤ`, realized as the mapping cone of multiplication
by `2` on `ℤ[0]`. -/
noncomputable def zModTwoResolution : CochainComplex AddCommGrpCat.{0} ℤ :=
  mappingCone zModTwoShortComplex.f

/-- Canonical augmentation morphism from `zModTwoResolution` to `ZMod 2` concentrated in
degree `0`. -/
noncomputable def zModTwoAugmentation :
    zModTwoResolution ⟶
      (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
        (AddCommGrpCat.of (ZMod 2)) :=
  mappingCone.descShortComplex zModTwoShortComplex

/-- The augmentation `zModTwoAugmentation : zModTwoResolution ⟶ (ZMod 2)[0]` is a
quasi-isomorphism. -/
instance instQuasiIsoZModTwoAugmentation : QuasiIso zModTwoAugmentation :=
  mappingCone.quasiIso_descShortComplex shortExact_zModTwoShortComplex

/-- Named theorem form of `instQuasiIsoZModTwoAugmentation`: the free-resolution augmentation onto
`(ZMod 2)[0]` is a quasi-isomorphism. -/
theorem quasiIso_zModTwoAugmentation : QuasiIso zModTwoAugmentation :=
  inferInstance

private lemma hom_zModTwo_to_int_eq_zero
    (φ : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℤ) : φ = 0 := by
  apply AddCommGrpCat.ext
  intro (x : ZMod 2)
  have h2x : (2 : ℕ) • x = 0 := by
    rw [nsmul_eq_mul]
    exact zero_mul x
  have h2φ : (2 : ℕ) • φ x = 0 := by
    rw [← map_nsmul φ.hom, h2x, map_zero]
  have hmul : (2 : ℤ) * φ x = 0 := by
    simpa [two_nsmul, two_mul] using h2φ
  change φ x = 0
  lia

/-- The quasi-isomorphism `zModTwoAugmentation` is not a homotopy equivalence in
`CochainComplex AddCommGrpCat.{0} ℤ`. -/
theorem not_homotopyEquivalence_zModTwoAugmentation :
    ¬ HomologicalComplex.homotopyEquivalences AddCommGrpCat.{0} (ComplexShape.up ℤ)
        zModTwoAugmentation := by
  let L : CochainComplex AddCommGrpCat.{0} ℤ :=
    (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
      (AddCommGrpCat.of (ZMod 2))
  intro hf
  rw [mem_homotopyEquivalences_cochain_iff] at hf
  obtain ⟨g, ⟨hgf⟩, _⟩ := hf
  have hg : g = 0 := by
    refine HomologicalComplex.Hom.ext ?_
    funext i
    by_cases hi : i = 0
    · subst hi
      change g.f 0 = 0
      let e0 : zModTwoResolution.X 0 ≅
          zModTwoShortComplex.X₁.X (0 + 1) ⊞ zModTwoShortComplex.X₂.X 0 :=
        mappingConeXIsoBiprod zModTwoShortComplex.f 0
      rw [← cancel_mono e0.hom, zero_comp]
      apply biprod.hom_ext
      · have hZ₁ : IsZero (zModTwoShortComplex.X₁.X (0 + 1)) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (0 + 1) (by lia)
        exact hZ₁.eq_of_tgt _ _
      · rw [zero_comp]
        let eL : L.X 0 ≅ AddCommGrpCat.of (ZMod 2) :=
          HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (AddCommGrpCat.of (ZMod 2))
        let eZ : zModTwoShortComplex.X₂.X 0 ≅ AddCommGrpCat.of ℤ :=
          HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (AddCommGrpCat.of ℤ)
        rw [← cancel_epi eL.inv, ← cancel_mono eZ.hom, comp_zero, zero_comp]
        exact hom_zModTwo_to_int_eq_zero _
    · have hLi : IsZero (L.X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi
      exact hLi.eq_of_src _ _
  rw [hg, zero_comp] at hgf
  have hhom : HomologicalComplex.homologyMap (0 : L ⟶ L) 0 =
      HomologicalComplex.homologyMap (𝟙 L) 0 :=
    hgf.homologyMap_eq 0
  rw [HomologicalComplex.homologyMap_zero, HomologicalComplex.homologyMap_id] at hhom
  have hZeroH : IsZero (L.homology 0) :=
    (IsZero.iff_id_eq_zero (L.homology 0)).mpr hhom.symm
  have hZeroZ2 : IsZero (AddCommGrpCat.of (ZMod 2)) :=
    hZeroH.of_iso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
        (AddCommGrpCat.of (ZMod 2))).symm
  have hid : 𝟙 (AddCommGrpCat.of (ZMod 2)) = 0 :=
    hZeroZ2.eq_of_src _ _
  have h10 : (1 : ZMod 2) = 0 :=
    congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom hid)) (1 : ZMod 2)
  exact one_ne_zero h10

/-- The resolution `zModTwoResolution` is zero in every degree outside `{-1, 0}`. -/
theorem isZero_zModTwoResolution_X_of_ne (i : ℤ) (hi₁ : i ≠ -1) (hi₀ : i ≠ 0) :
    IsZero (zModTwoResolution.X i) := by
  dsimp [zModTwoResolution]
  rw [mappingCone.isZero_X_iff]
  exact ⟨HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (i + 1) (by lia),
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi₀⟩

/-- Not every quasi-isomorphism of `ℤ`-indexed cochain complexes in an abelian category is a
homotopy equivalence. -/
theorem exists_quasiIso_not_homotopyEquivalence :
    ∃ (K L : CochainComplex AddCommGrpCat.{0} ℤ) (f : K ⟶ L),
      QuasiIso f ∧
        ¬ HomologicalComplex.homotopyEquivalences AddCommGrpCat.{0} (ComplexShape.up ℤ) f :=
  ⟨zModTwoResolution,
    (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj
      (AddCommGrpCat.of (ZMod 2)),
    zModTwoAugmentation,
    quasiIso_zModTwoAugmentation,
    not_homotopyEquivalence_zModTwoAugmentation⟩

end Counterexample

end Papers.arxiv_1507_04685.CochainComplex
