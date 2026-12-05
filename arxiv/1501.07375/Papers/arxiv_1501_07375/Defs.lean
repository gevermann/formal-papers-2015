module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.GromovHyperbolicDomains.UniformDomains
public import PaperLib.Analysis.Quasiconformal.CurveFamily
public import PaperLib.Analysis.Quasiconformal.Quasisymmetric

/-!
# Metric Quasihyperbolic Geometry, Uniform Domains, and Free Quasiconformality

Foundational definitions, structural bridges, and elementary observations from Sections 1, 2, and 5
of Y. Li, M. Huang, X. Wang, and Q. Zhou, *On the subinvariance of uniform domains in metric
spaces* (`arXiv:1501.07375`).

## Main declarations

- **Domains & homeomorphisms**: `IsDomain`, `IsProperDomain`, `IsNonPointCut`, `homeoImage`,
  `restrictHomeo`, `frontier_homeoImage_inter`.
- **Frontier distance**: `frontierDist`, `boundaryDist_le_frontierDist`,
  `frontierDist_pos_of_isProperDomain`, `frontier_sdiff_singleton`, `frontierDist_sdiff_singleton`.
- **Rectifiable curves & quasiconvexity**: `IsRectifiableCurveIn`, `concatCurve`,
  `eVariationOn_concatCurve`, `IsQuasiconvexSet`, `IsQuasiconvexSpace`,
  `IsRectifiablyConnectedSet`, `IsRectifiablyConnectedSpace`.
- **Quasihyperbolic, coarse, solid & short curves**: `qhDensity`, `qhLength`, `qhEDist`,
  `qhDist`, `qhLength_concatCurve`, `qhEDist_triangle`, `IsCoarseSeq`, `coarseQhLength`,
  `IsSolidCurve`, `IsShortCurve`.
- **Cigar-John, frontier-uniform & locally John domains**: `IsConeCurve`, `IsDoubleConeCurve`,
  `IsCigarJohnDomain`, `IsFrontierUniformDomain`, `IsLocallyJohnDomain`,
  `IsUniformDomain.isFrontierUniformDomain`, `IsJohnDomain.isCigarJohnDomain`.
- **Mapping classes & local dilatations**: `upperSphereDist`, `lowerSphereDist`,
  `IsMetricQuasiconformal`, `IsMetricQuasisymmetric`,
  `IsMetricQuasisymmetric.isMetricQuasiconformal`,
  `isMetricQuasisymmetric_iff_isWeaklyQuasisymmetricWith`,
  `IsQuasisymmetricWith.isWeaklyQuasisymmetricWith_eval_one`, `IsDistortionHomeo`, `IsSemisolid`,
  `IsSolidMap`, `IsFreelyQuasiconformal`, `IsCoarselyQH`, `IsQuasihyperbolicMap`,
  `IsFullyCoarselyQH`, `IsRelativeHomeo`, `IsFullRelativeHomeo`, `upperLocalLip`, `lowerLocalLip`,
  `upperQhLip`, `lowerQhLip`.

## Source correspondence

Read against `main.tex`:

- `\label{japan-30}`, `\label{japan-32}` (`main.tex:322-358`):
  `upperSphereDist`, `lowerSphereDist`, `IsMetricQuasiconformal`, `IsMetricQuasisymmetric`,
  `IsMetricQuasisymmetric.isMetricQuasiconformal`,
  `isMetricQuasisymmetric_iff_isWeaklyQuasisymmetricWith`,
  `IsQuasisymmetricWith.one_le_eval_one`,
  `IsQuasisymmetricWith.isWeaklyQuasisymmetricWith_eval_one`,
  `IsQuasisymmetricWith.isWeaklyQuasisymmetricWith_max_one`.
- `\label{japan-33}` (`main.tex:367-381`): `IsDistortionHomeo`, `IsSemisolid`, `IsSolidMap`,
  `IsFreelyQuasiconformal`.
- Non-point-cut & quasihyperbolic geometry (`main.tex:440, 486-556`): `IsNonPointCut`,
  `frontierDist`, `qhDensity`, `qhLength`, `qhEDist`, `qhDist`,
  `IsQuasiconvexSet`, `IsQuasiconvexSpace`, `IsCoarseSeq`, `coarseQhLength`, `IsSolidCurve`,
  `IsShortCurve`.
- `\label{def1.3}` (`main.tex:617-630`), `\label{wed-1}` (`main.tex:631-633`): `IsConeCurve`,
  `IsDoubleConeCurve`, `IsCigarJohnDomain`, `IsFrontierUniformDomain`, `IsLocallyJohnDomain`.
- Coarsely QH, relative & local Lipschitz (`main.tex:760-774`, `820-827`, `1448-1453`):
  `IsCoarselyQH`, `IsQuasihyperbolicMap`, `IsFullyCoarselyQH`, `IsRelativeHomeo`,
  `IsFullRelativeHomeo`, `upperLocalLip`, `lowerLocalLip`, `upperQhLip`, `lowerQhLip`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Domains and Homeomorphism Restrictions -/

section TopologicalDomains
variable {X : Type*} [TopologicalSpace X]

/-- A subset `G ⊆ X` is a *domain* if `IsOpen G ∧ IsConnected G`. -/
def IsDomain (G : Set X) : Prop := IsOpen G ∧ IsConnected G
lemma isDomain_def (G : Set X) : IsDomain G = (IsOpen G ∧ IsConnected G) := rfl
@[simp, grind =] lemma isDomain_iff {G : Set X} : IsDomain G ↔ IsOpen G ∧ IsConnected G := Iff.rfl
lemma IsDomain.isOpen {G : Set X} (h : IsDomain G) : IsOpen G := h.1
lemma IsDomain.isConnected {G : Set X} (h : IsDomain G) : IsConnected G := h.2
lemma IsDomain.nonempty {G : Set X} (h : IsDomain G) : G.Nonempty := h.2.nonempty

/-- A subset `G ⊆ X` is a *proper domain* if `IsDomain G ∧ G ≠ Set.univ`. -/
def IsProperDomain (G : Set X) : Prop := IsDomain G ∧ G ≠ Set.univ
lemma isProperDomain_def (G : Set X) : IsProperDomain G = (IsDomain G ∧ G ≠ Set.univ) := rfl
@[simp, grind =] lemma isProperDomain_iff {G : Set X} :
    IsProperDomain G ↔ IsDomain G ∧ G ≠ Set.univ := Iff.rfl
lemma IsProperDomain.isDomain {G : Set X} (h : IsProperDomain G) : IsDomain G := h.1
lemma IsProperDomain.isOpen {G : Set X} (h : IsProperDomain G) : IsOpen G := h.1.1
lemma IsProperDomain.isConnected {G : Set X} (h : IsProperDomain G) : IsConnected G := h.1.2
lemma IsProperDomain.ne_univ {G : Set X} (h : IsProperDomain G) : G ≠ Set.univ := h.2
/-- Every proper domain is nonempty. -/
theorem IsProperDomain.nonempty {G : Set X} (h : IsProperDomain G) : G.Nonempty := h.1.nonempty
/-- Every proper domain has nonempty complement. -/
theorem IsProperDomain.compl_nonempty {G : Set X} (h : IsProperDomain G) : Gᶜ.Nonempty :=
  nonempty_compl.mpr h.2
/-- In a connected space, every proper domain has nonempty topological frontier (`∂G ≠ ∅`). -/
theorem IsProperDomain.frontier_nonempty [ConnectedSpace X] {G : Set X} (h : IsProperDomain G) :
    (frontier G).Nonempty := nonempty_frontier_iff.mpr ⟨h.nonempty, h.ne_univ⟩

/-- A set `G ⊆ X` is *non-point-cut* if `G \ {x}` is a domain for all `x ∈ G` (`main.tex:440`). -/
def IsNonPointCut (G : Set X) : Prop := ∀ x ∈ G, IsDomain (G \ {x})
lemma isNonPointCut_def (G : Set X) : IsNonPointCut G = ∀ x ∈ G, IsDomain (G \ {x}) := rfl
@[simp, grind =] lemma isNonPointCut_iff {G : Set X} :
    IsNonPointCut G ↔ ∀ x ∈ G, IsDomain (G \ {x}) := Iff.rfl
end TopologicalDomains

section HomeoRestrictions
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Set X} {G' : Set Y}

/-- Ambient image in `Y` of a subset `D ⊆ X` under a homeomorphism `f : G ≃ₜ G'`. -/
def homeoImage (f : G ≃ₜ G') (D : Set X) : Set Y := {y | ∃ x : G, (x : X) ∈ D ∧ (f x : Y) = y}
lemma homeoImage_def (f : G ≃ₜ G') (D : Set X) :
    homeoImage f D = {y | ∃ x : G, (x : X) ∈ D ∧ (f x : Y) = y} := rfl
@[simp, grind =] lemma mem_homeoImage_iff {f : G ≃ₜ G'} {D : Set X} {y : Y} :
    y ∈ homeoImage f D ↔ ∃ x : G, (x : X) ∈ D ∧ (f x : Y) = y := Iff.rfl
lemma homeoImage_eq_image (f : G ≃ₜ G') (D : Set X) :
    homeoImage f D = Subtype.val '' (f '' (Subtype.val ⁻¹' D)) := by
  ext y; simp only [mem_homeoImage_iff, mem_image, mem_preimage, Subtype.exists]
  exact ⟨fun ⟨a, haG, haD, hfy⟩ ↦ ⟨(f ⟨a, haG⟩ : Y), (f ⟨a, haG⟩).2, ⟨a, haG, haD, rfl⟩, hfy⟩,
    fun ⟨_, _, ⟨a, haG, haD, hfa⟩, hfy⟩ ↦ ⟨a, haG, haD, hfy ▸ congrArg Subtype.val hfa⟩⟩

/-- Every image `homeoImage f D` lies in `G'`. -/
theorem homeoImage_subset (f : G ≃ₜ G') (D : Set X) : homeoImage f D ⊆ G' := by
  rintro _ ⟨x, -, rfl⟩; exact (f x).2
/-- The image of `G` itself under `f : G ≃ₜ G'` is `G'`. -/
@[simp] theorem homeoImage_eq_self (f : G ≃ₜ G') : homeoImage f G = G' := by
  ext y; refine ⟨fun h ↦ homeoImage_subset f G h, fun hy ↦ ?_⟩
  exact ⟨f.symm ⟨y, hy⟩, (f.symm ⟨y, hy⟩).2, congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)⟩
/-- Puncturing `D` at `x : G` punctures `homeoImage f D` at `f x`. -/
theorem homeoImage_sdiff_singleton (f : G ≃ₜ G') (D : Set X) (x : G) :
    homeoImage f (D \ {(x : X)}) = homeoImage f D \ {(f x : Y)} := by
  ext y; simp only [mem_homeoImage_iff, Set.mem_sdiff, mem_singleton_iff]
  exact ⟨fun ⟨z, ⟨hzD, hzx⟩, hfz⟩ ↦ ⟨⟨z, hzD, hfz⟩,
      fun hEq ↦ hzx (congrArg Subtype.val (f.injective (Subtype.ext (hfz.trans hEq))))⟩,
    fun ⟨⟨z, hzD, hfz⟩, hne⟩ ↦ ⟨z, ⟨hzD,
      fun hzx ↦ hne (hfz.symm.trans (congrArg (fun w : G ↦ (f w : Y)) (Subtype.ext hzx)))⟩, hfz⟩⟩
/-- Applying `f.symm` to `homeoImage f D` recovers `D` whenever `D ⊆ G`. -/
@[simp] theorem homeoImage_symm_homeoImage (f : G ≃ₜ G') {D : Set X} (hD : D ⊆ G) :
    homeoImage f.symm (homeoImage f D) = D := by
  ext x; simp only [mem_homeoImage_iff]
  refine ⟨?_, fun hxD ↦ ⟨f ⟨x, hD hxD⟩, ⟨⟨x, hD hxD⟩, hxD, rfl⟩, by simp⟩⟩
  rintro ⟨y, ⟨z, hzD, hfz⟩, hsymm⟩; have hyz : y = f z := Subtype.ext hfz.symm
  subst hyz; have hxz : (z : X) = x := by simpa using hsymm
  exact hxz ▸ hzD

/-- For open `G'`, `homeoImage f` preserves subdomains `D ⊆ G`. -/
theorem isDomain_homeoImage (f : G ≃ₜ G') (hG' : IsOpen G') {D : Set X} (hD : D ⊆ G)
    (hDom : IsDomain D) : IsDomain (homeoImage f D) := by
  rw [homeoImage_eq_image]
  have hbij := (Subtype.image_preimage_coe G D).trans (inter_eq_self_of_subset_right hD)
  obtain ⟨p, hp⟩ := hDom.nonempty
  have hpre : IsConnected (Subtype.val ⁻¹' D : Set G) := ⟨⟨⟨p, hD hp⟩, hp⟩,
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp (hbij.symm ▸ hDom.2.isPreconnected)⟩
  exact ⟨hG'.isOpenMap_subtype_val _ (f.isOpenMap _ (hDom.1.preimage continuous_subtype_val)),
    (hpre.image f f.continuous.continuousOn).image _ continuous_subtype_val.continuousOn⟩
/-- If `G'` is a proper domain, `homeoImage f D` is a proper domain for every subdomain `D ⊆ G`. -/
theorem isProperDomain_homeoImage (f : G ≃ₜ G') (hG' : IsProperDomain G') {D : Set X}
    (hD : D ⊆ G) (hDom : IsDomain D) : IsProperDomain (homeoImage f D) := by
  refine ⟨isDomain_homeoImage f hG'.isOpen hD hDom, fun huniv ↦ hG'.ne_univ ?_⟩
  have hsub := homeoImage_subset f D; rw [huniv] at hsub; exact univ_subset_iff.mp hsub
/-- Invariance of `IsNonPointCut` under homeomorphisms onto an open set `G'`. -/
theorem isNonPointCut_of_homeo (f : G ≃ₜ G') (hG' : IsOpen G') (hcut : IsNonPointCut G) :
    IsNonPointCut G' := fun y hy ↦ by
  let x : G := f.symm ⟨y, hy⟩
  have heq : G' \ {y} = homeoImage f (G \ {(x : X)}) := by
    rw [homeoImage_sdiff_singleton, homeoImage_eq_self,
      congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)]
  exact heq ▸ isDomain_homeoImage f hG' Set.sdiff_subset (hcut x.1 x.2)

lemma symm_mem_of_mem_homeoImage (f : G ≃ₜ G') {D : Set X} (y : homeoImage f D) :
    (f.symm ⟨y.1, homeoImage_subset f D y.2⟩ : X) ∈ D := by
  rcases y with ⟨yval, z, hzD, hfz⟩
  have hyz : (⟨yval, homeoImage_subset f D ⟨z, hzD, hfz⟩⟩ : G') = f z := Subtype.ext hfz.symm
  rw [hyz, f.symm_apply_apply]; exact hzD

/-- Restriction of a homeomorphism `f : G ≃ₜ G'` to a subset `D ⊆ G` onto `homeoImage f D`. -/
def restrictHomeo (f : G ≃ₜ G') {D : Set X} (hD : D ⊆ G) : D ≃ₜ homeoImage f D where
  toEquiv := { toFun := fun x ↦ ⟨(f ⟨x.1, hD x.2⟩ : Y), ⟨⟨x.1, hD x.2⟩, x.2, rfl⟩⟩
               invFun := fun y ↦ ⟨(f.symm ⟨y.1, homeoImage_subset f D y.2⟩ : X),
                 symm_mem_of_mem_homeoImage f y⟩
               left_inv := fun x ↦ Subtype.ext (by simp)
               right_inv := fun y ↦ Subtype.ext (by simp) }
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (f.continuous.comp (continuous_inclusion hD))) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (f.symm.continuous.comp (continuous_inclusion (homeoImage_subset f D)))) _

@[simp, grind =] lemma restrictHomeo_apply (f : G ≃ₜ G') {D : Set X} (hD : D ⊆ G) (x : D) :
    restrictHomeo f hD x = ⟨(f ⟨x.1, hD x.2⟩ : Y), ⟨⟨x.1, hD x.2⟩, x.2, rfl⟩⟩ := rfl
@[simp, grind =] lemma restrictHomeo_symm_apply (f : G ≃ₜ G') {D : Set X} (hD : D ⊆ G)
    (y : homeoImage f D) : (restrictHomeo f hD).symm y =
      ⟨(f.symm ⟨y.1, homeoImage_subset f D y.2⟩ : X), symm_mem_of_mem_homeoImage f y⟩ := rfl
lemma restrictHomeo_coe_apply (f : G ≃ₜ G') {D : Set X} (hD : D ⊆ G) (x : D) :
    ((restrictHomeo f hD x : homeoImage f D) : Y) = (f ⟨x.1, hD x.2⟩ : Y) := rfl
lemma restrictHomeo_symm_coe_apply (f : G ≃ₜ G') {D : Set X} (hD : D ⊆ G) (y : homeoImage f D) :
    (((restrictHomeo f hD).symm y : D) : X) = (f.symm ⟨y.1, homeoImage_subset f D y.2⟩ : X) := rfl

/-- Relative frontier correspondence under `f : G ≃ₜ G'` for open `G`, `G'` and `D ⊆ X`. -/
theorem frontier_homeoImage_inter (f : G ≃ₜ G') (hG : IsOpen G) (hG' : IsOpen G')
    (D : Set X) {y : Y} (hy : y ∈ G') :
    y ∈ frontier (homeoImage f D) ∩ G' ↔ (f.symm ⟨y, hy⟩ : X) ∈ frontier D ∩ G := by
  let U : Set G := Subtype.val ⁻¹' D; let V : Set G' := f '' U
  have hfront_G := hG.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val D
  have hfront_G' : Subtype.val ⁻¹' frontier (homeoImage f D) = frontier V := by
    rw [hG'.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val
      (homeoImage f D), homeoImage_eq_image, Subtype.val_injective.preimage_image]
  have hhomeo_front : frontier V = f '' frontier U := (f.image_frontier U).symm
  constructor
  · rintro ⟨hy_fr, -⟩
    have hyV : (⟨y, hy⟩ : G') ∈ f '' frontier U := by rw [← hhomeo_front, ← hfront_G']; exact hy_fr
    obtain ⟨x, hxU, hfx⟩ := hyV; refine ⟨?_, (f.symm ⟨y, hy⟩).2⟩
    change f.symm ⟨y, hy⟩ ∈ Subtype.val ⁻¹' frontier D
    rw [hfront_G, ← hfx, f.symm_apply_apply]; exact hxU
  · rintro ⟨hx_fr, -⟩
    refine ⟨?_, hy⟩
    change (⟨y, hy⟩ : G') ∈ Subtype.val ⁻¹' frontier (homeoImage f D)
    rw [hfront_G', hhomeo_front]; exact ⟨f.symm ⟨y, hy⟩, hfront_G ▸ hx_fr, f.apply_symm_apply _⟩
end HomeoRestrictions

/-! ### 2. Frontier Distance $\delta_G(x) = \mathrm{dist}(x, \partial G)$ -/

section FrontierDistPseudo
variable {X : Type*} [PseudoMetricSpace X]

/-- The *frontier distance* $\delta_G(x) = \mathrm{infDist}(x, \partial G)$ from `x` to `∂G`. -/
noncomputable def frontierDist (G : Set X) (x : X) : ℝ := infDist x (frontier G)
lemma frontierDist_def (G : Set X) (x : X) : frontierDist G x = infDist x (frontier G) := rfl
lemma frontierDist_nonneg (G : Set X) (x : X) : 0 ≤ frontierDist G x := infDist_nonneg
lemma lipschitzWith_one_frontierDist (G : Set X) : LipschitzWith 1 (frontierDist G) :=
  lipschitz_infDist_pt (frontier G)
lemma abs_frontierDist_sub_le (G : Set X) (x y : X) :
    |frontierDist G x - frontierDist G y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitzWith_one_frontierDist G).dist_le_mul x y
@[continuity, fun_prop] lemma continuous_frontierDist (G : Set X) : Continuous (frontierDist G) :=
  continuous_infDist_pt (frontier G)
lemma frontierDist_le_dist_of_mem_frontier {G : Set X} {x y : X} (hy : y ∈ frontier G) :
    frontierDist G x ≤ dist x y := infDist_le_dist_of_mem hy
lemma frontierDist_eq_zero_of_mem_frontier {G : Set X} {z : X} (hz : z ∈ frontier G) :
    frontierDist G z = 0 := infDist_zero_of_mem hz

/-- For open `G` with nonempty frontier, `boundaryDist G x ≤ frontierDist G x`. -/
theorem boundaryDist_le_frontierDist {G : Set X} (hG : IsOpen G) (hfr : (frontier G).Nonempty)
    (x : X) : boundaryDist G x ≤ frontierDist G x :=
  infDist_le_infDist_of_subset (by rw [frontier, hG.interior_eq]; exact fun _ hz ↦ hz.2) hfr
/-- If `G` is open and `(frontier G).Nonempty`, then `0 < frontierDist G x` for every `x ∈ G`. -/
theorem frontierDist_pos_of_isOpen {G : Set X} (hG : IsOpen G) (hfr : (frontier G).Nonempty)
    {x : X} (hx : x ∈ G) : 0 < frontierDist G x := by
  rw [frontierDist_def, ← isClosed_frontier.notMem_iff_infDist_pos hfr, frontier, hG.interior_eq]
  exact fun h ↦ h.2 hx
/-- In a connected pseudometric space, `0 < frontierDist G x` for every `x` in a proper domain. -/
theorem frontierDist_pos_of_isProperDomain [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {x : X} (hx : x ∈ G) : 0 < frontierDist G x :=
  frontierDist_pos_of_isOpen hG.isOpen hG.frontier_nonempty hx
end FrontierDistPseudo

section FrontierDistMetric
variable {X : Type*} [MetricSpace X]

/-- In a connected metric space, `frontier (G \ {x}) = frontier G ∪ {x}` for a proper domain `G`
and `x ∈ G`. -/
theorem frontier_sdiff_singleton [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {x : X} (hx : x ∈ G) : frontier (G \ {x}) = frontier G ∪ {x} := by
  have hx_not_open : ¬ IsOpen ({x} : Set X) := fun hopen ↦ by
    rcases isClopen_iff.mp ⟨isClosed_singleton, hopen⟩ with hemp | huniv
    · exact (singleton_nonempty x).ne_empty hemp
    · refine hG.ne_univ ?_; have hsub : ({x} : Set X) ⊆ G := singleton_subset_iff.mpr hx
      rw [huniv] at hsub; exact univ_subset_iff.mp hsub
  have hx_cl : x ∈ closure (G \ {x}) := mem_closure_iff_nhds.mpr fun U hU ↦ by
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU; by_contra hdisj
    have heq : G ∩ ball x r = {x} := Subset.antisymm
      (fun y ⟨hyG, hyB⟩ ↦ by_contra fun hyx ↦ hdisj ⟨y, hrU hyB, hyG, hyx⟩)
      (singleton_subset_iff.mpr ⟨hx, mem_ball_self hr⟩)
    exact hx_not_open (heq ▸ hG.isOpen.inter isOpen_ball)
  have hcl : closure (G \ {x}) = closure G := Subset.antisymm (closure_mono Set.sdiff_subset)
    (closure_minimal (fun y hy ↦ by
      by_cases hyx : y = x; exacts [hyx ▸ hx_cl, subset_closure ⟨hy, hyx⟩]) isClosed_closure)
  rw [frontier, frontier, hcl, (hG.isOpen.sdiff isClosed_singleton).interior_eq,
    hG.isOpen.interior_eq]
  ext z; simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, not_and, not_not]
  refine ⟨fun ⟨hz_cl, himp⟩ ↦ ?_, ?_⟩
  · by_cases hzx : z = x; exacts [Or.inr hzx, Or.inl ⟨hz_cl, fun hzG ↦ hzx (himp hzG)⟩]
  · rintro (⟨hz_cl, hz_notG⟩ | rfl)
    exacts [⟨hz_cl, fun hzG ↦ (hz_notG hzG).elim⟩, ⟨subset_closure hx, fun _ ↦ rfl⟩]

/-- In a connected metric space, `frontierDist (G \ {x}) y = min (frontierDist G y) (dist y x)`
for a proper domain `G` and `x ∈ G`. -/
theorem frontierDist_sdiff_singleton [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {x : X} (hx : x ∈ G) (y : X) :
    frontierDist (G \ {x}) y = min (frontierDist G y) (dist y x) := by
  rw [frontierDist_def, frontier_sdiff_singleton hG hx, infDist, infEDist_union, infEDist_singleton,
    ENNReal.toReal_inf (infEDist_ne_top hG.frontier_nonempty) (edist_ne_top y x), ← infDist,
    dist_edist]
  rfl
end FrontierDistMetric

/-! ### 3. Rectifiable Curves in Subsets and Quasiconvexity -/

section ConcatCurve
variable {X : Type*}

/-- Equal-halves concatenation of two curves `γ₁, γ₂ : ℝ → X` on `[0, 1]`. -/
noncomputable def concatCurve (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
lemma concatCurve_def (γ₁ γ₂ : ℝ → X) (t : ℝ) :
    concatCurve γ₁ γ₂ t = if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1) := rfl
lemma concatCurve_of_le {γ₁ γ₂ : ℝ → X} {t : ℝ} (ht : t ≤ 1 / 2) :
    concatCurve γ₁ γ₂ t = γ₁ (2 * t) := by rw [concatCurve_def]; split_ifs; rfl
lemma concatCurve_of_gt {γ₁ γ₂ : ℝ → X} {t : ℝ} (ht : 1 / 2 < t) :
    concatCurve γ₁ γ₂ t = γ₂ (2 * t - 1) := by
  rw [concatCurve_def]; split_ifs with h; exacts [absurd h ht.not_ge, rfl]
@[simp, grind =] lemma concatCurve_zero (γ₁ γ₂ : ℝ → X) : concatCurve γ₁ γ₂ 0 = γ₁ 0 := by
  simp [concatCurve_def]
@[simp, grind =] lemma concatCurve_half (γ₁ γ₂ : ℝ → X) : concatCurve γ₁ γ₂ 2⁻¹ = γ₁ 1 := by
  norm_num [concatCurve_def]
@[simp, grind =] lemma concatCurve_one (γ₁ γ₂ : ℝ → X) : concatCurve γ₁ γ₂ 1 = γ₂ 1 := by
  norm_num [concatCurve_def]
end ConcatCurve

section RectifiableCurvesInSet
variable {X : Type*} [PseudoMetricSpace X]

private lemma image_mul_two_Icc (t : ℝ) :
    (fun u : ℝ ↦ 2 * u) '' Icc 0 t = Icc 0 (2 * t) := by
  ext s; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨u, hu, hus⟩ ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun hs ↦ ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩⟩

private lemma image_two_mul_sub_one_Icc (t : ℝ) :
    (fun u : ℝ ↦ 2 * u - 1) '' Icc t 1 = Icc (2 * t - 1) 1 := by
  ext s; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨u, hu, hus⟩ ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun hs ↦ ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩⟩

/-- Continuity of `concatCurve γ₁ γ₂` on `[0, 1]` when `γ₁ 1 = γ₂ 0`. -/
theorem continuousOn_concatCurve {γ₁ γ₂ : ℝ → X} (h₁ : ContinuousOn γ₁ (Icc 0 1))
    (h₂ : ContinuousOn γ₂ (Icc 0 1)) (hjoin : γ₁ 1 = γ₂ 0) :
    ContinuousOn (concatCurve γ₁ γ₂) (Icc 0 1) := by
  have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  let φ₁ : ℝ → ℝ := fun t ↦ 2 * t; let φ₂ : ℝ → ℝ := fun t ↦ 2 * t - 1
  have hφ₁ : ContinuousOn φ₁ (Icc 0 (1 / 2)) := (continuous_const.mul continuous_id).continuousOn
  have hφ₂ : ContinuousOn φ₂ (Icc (1 / 2) 1) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
  have hleft : ContinuousOn (concatCurve γ₁ γ₂) (Icc 0 (1 / 2)) :=
    (h₁.comp hφ₁ fun t ht ↦ ⟨by dsimp [φ₁]; linarith [ht.1], by dsimp [φ₁]; linarith [ht.2]⟩).congr
      fun t ht ↦ concatCurve_of_le ht.2
  have hright : ContinuousOn (concatCurve γ₁ γ₂) (Icc (1 / 2) 1) :=
    (h₂.comp hφ₂ fun t ht ↦ ⟨by dsimp [φ₂]; linarith [ht.1], by dsimp [φ₂]; linarith [ht.2]⟩).congr
      fun t ht ↦ ht.1.eq_or_lt.elim (fun h ↦ by dsimp [φ₂]; norm_num [← h, concatCurve_def, hjoin])
        concatCurve_of_gt
  intro t ht; rw [hcov] at ht ⊢
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · refine (hleft t ⟨ht.elim And.left fun h ↦ by linarith [h.1], hlt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [← hcov]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hlt)] with u hu₁ hu₂
      using ⟨hu₁.1, hu₂⟩
  · exact continuousWithinAt_union.mpr
      ⟨hleft (1 / 2) ⟨by norm_num, le_rfl⟩, hright (1 / 2) ⟨le_rfl, by norm_num⟩⟩
  · refine (hright t ⟨hgt.le, ht.elim (fun h ↦ by linarith [h.2]) And.right⟩).mono_of_mem_nhdsWithin
      ?_
    rw [← hcov]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds hgt)] with u hu₁ hu₂
      using ⟨hu₂, hu₁.2⟩

/-- Additivity of total variation along `concatCurve γ₁ γ₂` when `γ₁ 1 = γ₂ 0`. -/
theorem eVariationOn_concatCurve {γ₁ γ₂ : ℝ → X} (hjoin : γ₁ 1 = γ₂ 0) :
    eVariationOn (concatCurve γ₁ γ₂) (Icc 0 1) =
      eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := by
  have h0h : Icc (0 : ℝ) 1 ∩ Icc 0 (1 / 2) = Icc 0 (1 / 2) :=
    inter_eq_self_of_subset_right (Icc_subset_Icc_right (by norm_num))
  have hh1 : Icc (0 : ℝ) 1 ∩ Icc (1 / 2) 1 = Icc (1 / 2) 1 :=
    inter_eq_self_of_subset_right (Icc_subset_Icc_left (by norm_num))
  have hsplit := eVariationOn.Icc_add_Icc (concatCurve γ₁ γ₂) (s := Icc (0 : ℝ) 1)
    (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  rw [h0h, hh1, inter_self] at hsplit; rw [← hsplit]; congr 1
  · have heq₁ : EqOn (concatCurve γ₁ γ₂) (γ₁ ∘ fun t : ℝ ↦ 2 * t) (Icc 0 (1 / 2)) :=
      fun t ht ↦ concatCurve_of_le ht.2
    rw [eVariationOn.congr heq₁,
      eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h ↦ by linarith,
      image_mul_two_Icc (1 / 2), show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  · have heq₂ : EqOn (concatCurve γ₁ γ₂) (γ₂ ∘ fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2) 1) :=
      fun t ht ↦ ht.1.eq_or_lt.elim
        (fun h ↦ by simp [← h, concatCurve_def, hjoin]) concatCurve_of_gt
    rw [eVariationOn.congr heq₂,
      eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h ↦ by linarith,
      image_two_mul_sub_one_Icc (1 / 2), show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]

/-- A curve `γ : ℝ → X` is a *rectifiable curve in `G` joining `x` to `y`*. -/
def IsRectifiableCurveIn (G : Set X) (γ : ℝ → X) (x y : X) : Prop :=
  IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) G
lemma isRectifiableCurveIn_def (G : Set X) (γ : ℝ → X) (x y : X) : IsRectifiableCurveIn G γ x y =
    (IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) G) := rfl
@[simp, grind =] lemma isRectifiableCurveIn_iff {G : Set X} {γ : ℝ → X} {x y : X} :
    IsRectifiableCurveIn G γ x y ↔
      IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) G := Iff.rfl
lemma IsRectifiableCurveIn.toIsRectifiableCurve {G : Set X} {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveIn G γ x y) : IsRectifiableCurve γ := ⟨h.1.continuousOn, h.2.1⟩
lemma IsRectifiableCurveIn.isCurveJoining {G : Set X} {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveIn G γ x y) : IsCurveJoining γ x y := h.1
lemma IsRectifiableCurveIn.boundedVariationOn {G : Set X} {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveIn G γ x y) : BoundedVariationOn γ (Icc 0 1) := h.2.1
lemma IsRectifiableCurveIn.mapsTo {G : Set X} {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveIn G γ x y) : MapsTo γ (Icc 0 1) G := h.2.2
lemma IsRectifiableCurveIn.joinedIn {G : Set X} {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveIn G γ x y) : JoinedIn G x y :=
  JoinedIn.ofLine h.1.continuousOn h.1.source h.1.target h.2.2.image_subset

/-- Monotonicity of `IsRectifiableCurveIn` in `G ⊆ G'`. -/
theorem IsRectifiableCurveIn.mono {G G' : Set X} {γ : ℝ → X} {x y : X} (hsub : G ⊆ G')
    (h : IsRectifiableCurveIn G γ x y) : IsRectifiableCurveIn G' γ x y :=
  ⟨h.1, h.2.1, h.2.2.mono_right hsub⟩
/-- The constant path is a rectifiable curve in `G` joining `x ∈ G` to itself. -/
theorem IsRectifiableCurveIn.refl {G : Set X} {x : X} (hx : x ∈ G) :
    IsRectifiableCurveIn G (fun _ ↦ x) x x :=
  ⟨⟨continuousOn_const, rfl, rfl⟩, by simp [BoundedVariationOn, eVariationOn.constant_on],
    fun _ _ ↦ hx⟩
/-- Every affine subcurve on `a, b ∈ [0, 1]` of a rectifiable curve in `G` is rectifiable in `G`. -/
theorem IsRectifiableCurveIn.subcurve {G : Set X} {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveIn G γ x y) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IsRectifiableCurveIn G (affineSubcurve γ a b) (γ a) (γ b) :=
  let hrect := h.toIsRectifiableCurve.affineSubcurve ha hb
  ⟨⟨hrect.1, by simp, by simp⟩, hrect.2,
    h.mapsTo.comp ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ha hb)⟩
/-- Orientation reversal via `affineSubcurve γ 1 0` reverses endpoints. -/
theorem IsRectifiableCurveIn.symm {G : Set X} {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveIn G γ x y) : IsRectifiableCurveIn G (affineSubcurve γ 1 0) y x := by
  simpa only [h.1.source, h.1.target] using h.subcurve ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
/-- Transitivity of `IsRectifiableCurveIn` via `concatCurve`. -/
theorem IsRectifiableCurveIn.trans {G : Set X} {γ₁ γ₂ : ℝ → X} {x y z : X}
    (h₁ : IsRectifiableCurveIn G γ₁ x y) (h₂ : IsRectifiableCurveIn G γ₂ y z) :
    IsRectifiableCurveIn G (concatCurve γ₁ γ₂) x z := by
  have hjoin : γ₁ 1 = γ₂ 0 := h₁.1.target.trans h₂.1.source.symm
  refine ⟨⟨continuousOn_concatCurve h₁.1.continuousOn h₂.1.continuousOn hjoin,
    by simp [h₁.1.source], by simp [h₂.1.target]⟩, ?_, fun t ht ↦ ?_⟩
  · rw [BoundedVariationOn, eVariationOn_concatCurve hjoin]
    exact ENNReal.add_ne_top.mpr ⟨h₁.2.1, h₂.2.1⟩
  · rw [concatCurve_def]; split_ifs with hle
    exacts [h₁.2.2 ⟨by linarith [ht.1], by linarith [hle]⟩,
      h₂.2.2 ⟨by linarith [hle], by linarith [ht.2]⟩]

/-- A subset `s ⊆ X` is *`c`-quasiconvex* (`1 ≤ c`, `main.tex:531`). -/
def IsQuasiconvexSet (s : Set X) (c : ℝ) : Prop := 1 ≤ c ∧ ∀ x ∈ s, ∀ y ∈ s,
  ∃ γ : ℝ → X, IsRectifiableCurveIn s γ x y ∧
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (c * dist x y)
lemma isQuasiconvexSet_def (s : Set X) (c : ℝ) : IsQuasiconvexSet s c = (1 ≤ c ∧ ∀ x ∈ s, ∀ y ∈ s,
    ∃ γ : ℝ → X, IsRectifiableCurveIn s γ x y ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (c * dist x y)) := rfl
@[simp, grind =] lemma isQuasiconvexSet_iff {s : Set X} {c : ℝ} : IsQuasiconvexSet s c ↔
    1 ≤ c ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → X, IsRectifiableCurveIn s γ x y ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (c * dist x y) := Iff.rfl

/-- A subset `s ⊆ X` is *rectifiably connected*. -/
def IsRectifiablyConnectedSet (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → X, IsRectifiableCurveIn s γ x y
lemma isRectifiablyConnectedSet_def (s : Set X) :
    IsRectifiablyConnectedSet s = ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → X, IsRectifiableCurveIn s γ x y := rfl
@[simp, grind =] lemma isRectifiablyConnectedSet_iff {s : Set X} :
    IsRectifiablyConnectedSet s ↔ ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → X, IsRectifiableCurveIn s γ x y :=
  Iff.rfl

/-- Monotonicity of `IsQuasiconvexSet` in `c₁ ≤ c₂`. -/
theorem IsQuasiconvexSet.mono {s : Set X} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h : IsQuasiconvexSet s c₁) :
    IsQuasiconvexSet s c₂ :=
  ⟨h.1.trans hc, fun x hx y hy ↦ let ⟨γ, hγ, hlen⟩ := h.2 x hx y hy
    ⟨γ, hγ, hlen.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc dist_nonneg))⟩⟩
/-- Every `c`-quasiconvex set is rectifiably connected. -/
theorem IsQuasiconvexSet.isRectifiablyConnectedSet {s : Set X} {c : ℝ}
    (h : IsQuasiconvexSet s c) : IsRectifiablyConnectedSet s :=
  fun x hx y hy ↦ let ⟨γ, hγ, _⟩ := h.2 x hx y hy; ⟨γ, hγ⟩
/-- Every nonempty rectifiably connected set is path-connected. -/
theorem IsRectifiablyConnectedSet.isPathConnected {s : Set X} (hs : s.Nonempty)
    (h : IsRectifiablyConnectedSet s) : IsPathConnected s :=
  isPathConnected_iff.mpr ⟨hs, fun x hx y hy ↦ let ⟨_, hγ⟩ := h x hx y hy; hγ.joinedIn⟩
/-- Every nonempty rectifiably connected set is connected. -/
theorem IsRectifiablyConnectedSet.isConnected {s : Set X} (hs : s.Nonempty)
    (h : IsRectifiablyConnectedSet s) : IsConnected s := (h.isPathConnected hs).isConnected
end RectifiableCurvesInSet

section QuasiconvexSpaceDefs
/-- A pseudometric space `X` is *`c`-quasiconvex* if `Set.univ` is `c`-quasiconvex. -/
def IsQuasiconvexSpace (X : Type*) [PseudoMetricSpace X] (c : ℝ) : Prop :=
  IsQuasiconvexSet (Set.univ : Set X) c
lemma isQuasiconvexSpace_def (X : Type*) [PseudoMetricSpace X] (c : ℝ) :
    IsQuasiconvexSpace X c = IsQuasiconvexSet (Set.univ : Set X) c := rfl
@[simp, grind =] lemma isQuasiconvexSpace_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ} :
    IsQuasiconvexSpace X c ↔ IsQuasiconvexSet (Set.univ : Set X) c := Iff.rfl

/-- A pseudometric space `X` is *rectifiably connected* if `Set.univ` is rectifiably connected. -/
def IsRectifiablyConnectedSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  IsRectifiablyConnectedSet (Set.univ : Set X)
lemma isRectifiablyConnectedSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsRectifiablyConnectedSpace X = IsRectifiablyConnectedSet (Set.univ : Set X) := rfl
@[simp, grind =] lemma isRectifiablyConnectedSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsRectifiablyConnectedSpace X ↔ IsRectifiablyConnectedSet (Set.univ : Set X) := Iff.rfl

/-- Every `c`-quasiconvex space is rectifiably connected. -/
theorem IsQuasiconvexSpace.isRectifiablyConnectedSpace {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    (h : IsQuasiconvexSpace X c) : IsRectifiablyConnectedSpace X :=
  IsQuasiconvexSet.isRectifiablyConnectedSet h
/-- Every nonempty rectifiably connected space is a `ConnectedSpace`. -/
theorem IsRectifiablyConnectedSpace.connectedSpace {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (h : IsRectifiablyConnectedSpace X) : ConnectedSpace X :=
  connectedSpace_iff_univ.mpr (IsRectifiablyConnectedSet.isConnected univ_nonempty h)
/-- Every nonempty `c`-quasiconvex space is a `ConnectedSpace`. -/
theorem IsQuasiconvexSpace.connectedSpace {X : Type*} [PseudoMetricSpace X] [Nonempty X] {c : ℝ}
    (h : IsQuasiconvexSpace X c) : ConnectedSpace X := h.isRectifiablyConnectedSpace.connectedSpace
end QuasiconvexSpaceDefs

/-! ### 4. Quasihyperbolic Length, Distance, Coarse Length, Solid & Short Curves -/

section QuasihyperbolicGeometry
variable {X : Type*} [MetricSpace X]

/-- The *quasihyperbolic density* $\delta_G(z)^{-1}$ in `ℝ≥0∞`. -/
noncomputable def qhDensity (G : Set X) (z : X) : ℝ≥0∞ := ENNReal.ofReal (frontierDist G z)⁻¹
lemma qhDensity_def (G : Set X) (z : X) :
    qhDensity G z = ENNReal.ofReal (frontierDist G z)⁻¹ := rfl
/-- The *quasihyperbolic length* $\ell_{k_G}(\gamma)$ (`main.tex:491`). -/
noncomputable def qhLength (G : Set X) (γ : ℝ → X) : ℝ≥0∞ := curveELIntegral (qhDensity G) γ
lemma qhLength_def (G : Set X) (γ : ℝ → X) : qhLength G γ = curveELIntegral (qhDensity G) γ := rfl
/-- Extended-real *quasihyperbolic distance* $k_G(x, y) \in [0, \infty]$ (`main.tex:501`). -/
noncomputable def qhEDist (G : Set X) (x y : X) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → X) (_ : IsRectifiableCurveIn G γ x y), qhLength G γ
lemma qhEDist_def (G : Set X) (x y : X) :
    qhEDist G x y = ⨅ (γ : ℝ → X) (_ : IsRectifiableCurveIn G γ x y), qhLength G γ := rfl
/-- Real-valued *quasihyperbolic distance* `k_G(x, y) = (qhEDist G x y).toReal`. -/
noncomputable def qhDist (G : Set X) (x y : X) : ℝ := (qhEDist G x y).toReal
lemma qhDist_def (G : Set X) (x y : X) : qhDist G x y = (qhEDist G x y).toReal := rfl

/-- Orientation reversal preserves `qhLength`. -/
theorem qhLength_symm (G : Set X) (γ : ℝ → X) :
    qhLength G (affineSubcurve γ 1 0) = qhLength G γ := by
  by_cases hγ : IsRectifiableCurve γ
  · rw [qhLength_def, qhLength_def]
    change curveELIntegral (qhDensity G) (γ ∘ AffineMap.lineMap (k := ℝ) 1 0) = _
    refine hγ.curveELIntegral_comp_of_antitoneOn (qhDensity G)
      (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      (fun _ _ _ _ hxy ↦ by simp only [AffineMap.lineMap_apply_ring']; linarith) ?_
    ext u; simp only [mem_image, mem_Icc, AffineMap.lineMap_apply_ring']
    exact ⟨fun ⟨t, ht, hu⟩ ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun hu ↦ ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by ring⟩⟩
  · have hrev : ¬ IsRectifiableCurve (affineSubcurve γ 1 0) := fun h ↦ hγ <| by
      simpa [affineSubcurve_affineSubcurve] using
        h.affineSubcurve ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    simp [qhLength_def, curveELIntegral_of_not_isRectifiableCurve hγ,
      curveELIntegral_of_not_isRectifiableCurve hrev]

/-- Subcurve formula for `qhLength` along `affineSubcurve γ a b` (`a, b ∈ [0, 1]`). -/
theorem qhLength_affineSubcurve_eq {G : Set X} {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    qhLength G (affineSubcurve γ a b) =
      ∫⁻ s in Icc (variationOnFromTo γ (Icc 0 1) 0 (min a b))
          (variationOnFromTo γ (Icc 0 1) 0 (max a b)),
        qhDensity G (naturalParameterization γ (Icc 0 1) 0 s) :=
  hγ.curveELIntegral_affineSubcurve_eq (qhDensity G) ha hb
/-- Subcurve monotonicity for `qhLength` along `affineSubcurve γ a b` (`a, b ∈ [0, 1]`). -/
theorem qhLength_affineSubcurve_le {G : Set X} {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    qhLength G (affineSubcurve γ a b) ≤ qhLength G γ :=
  hγ.curveELIntegral_affineSubcurve_le (qhDensity G) ha hb

/-- Additivity of `qhLength` along `concatCurve γ₁ γ₂` when `γ₁ 1 = γ₂ 0`. -/
theorem qhLength_concatCurve {G : Set X} {γ₁ γ₂ : ℝ → X} (h₁ : IsRectifiableCurve γ₁)
    (h₂ : IsRectifiableCurve γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    qhLength G (concatCurve γ₁ γ₂) = qhLength G γ₁ + qhLength G γ₂ := by
  have hγ : IsRectifiableCurve (concatCurve γ₁ γ₂) := ⟨continuousOn_concatCurve h₁.1 h₂.1 hjoin, by
    rw [BoundedVariationOn, eVariationOn_concatCurve hjoin]
    exact ENNReal.add_ne_top.mpr ⟨h₁.2, h₂.2⟩⟩
  have hsub₁ : EqOn (affineSubcurve (concatCurve γ₁ γ₂) 0 (1 / 2)) γ₁ (Icc 0 1) := fun t ht ↦ by
    rw [affineSubcurve_apply,
      concatCurve_of_le (by rw [AffineMap.lineMap_apply_ring']; linarith [ht.2])]
    congr 1; rw [AffineMap.lineMap_apply_ring']; ring
  have hsub₂ : EqOn (affineSubcurve (concatCurve γ₁ γ₂) (1 / 2) 1) γ₂ (Icc 0 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hpos
    · rw [affineSubcurve_apply, AffineMap.lineMap_apply_zero, one_div, concatCurve_half, hjoin]
    · rw [affineSubcurve_apply,
        concatCurve_of_gt (by rw [AffineMap.lineMap_apply_ring']; linarith)]
      congr 1; rw [AffineMap.lineMap_apply_ring']; ring
  have hlen₁ : qhLength G γ₁ = qhLength G (affineSubcurve (concatCurve γ₁ γ₂) 0 (1 / 2)) := by
    rw [qhLength_def, qhLength_def, curveELIntegral_congr (qhDensity G) hsub₁]
  have hlen₂ : qhLength G γ₂ = qhLength G (affineSubcurve (concatCurve γ₁ γ₂) (1 / 2) 1) := by
    rw [qhLength_def, qhLength_def, curveELIntegral_congr (qhDensity G) hsub₂]
  rw [hlen₁, hlen₂, qhLength_affineSubcurve_eq hγ ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩,
    qhLength_affineSubcurve_eq hγ ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩,
    qhLength_def, hγ.curveELIntegral_eq]
  set v := variationOnFromTo (concatCurve γ₁ γ₂) (Icc 0 1) 0
  have hv0 : v 0 = 0 := variationOnFromTo.self (concatCurve γ₁ γ₂) (Icc 0 1) 0
  have hv1 : v 1 = (eVariationOn (concatCurve γ₁ γ₂) (Icc 0 1)).toReal := by
    dsimp [v]; rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
  have hvhalf_0 : 0 ≤ v (1 / 2) := hv0 ▸ hγ.monotoneOn_variationOnFromTo ⟨le_rfl, zero_le_one⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hvhalf_1 : v (1 / 2) ≤ (eVariationOn (concatCurve γ₁ γ₂) (Icc 0 1)).toReal :=
    hv1 ▸ hγ.monotoneOn_variationOnFromTo ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
      (by norm_num)
  simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1),
    max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), hv0, hv1]
  have hdisj : Disjoint (Icc 0 (v (1 / 2)))
      (Ioc (v (1 / 2)) (eVariationOn (concatCurve γ₁ γ₂) (Icc 0 1)).toReal) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
  rw [← Icc_union_Ioc_eq_Icc hvhalf_0 hvhalf_1, lintegral_union measurableSet_Ioc hdisj,
    restrict_Ioc_eq_restrict_Icc]

@[simp] lemma qhLength_const (G : Set X) (x : X) : qhLength G (fun _ ↦ x) = 0 := by
  have hvar : eVariationOn (fun _ : ℝ ↦ x) (Icc 0 1) = 0 :=
    (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self x
  have hrect : IsRectifiableCurve (fun _ : ℝ ↦ x) :=
    ⟨continuousOn_const, by simp [BoundedVariationOn, hvar]⟩
  rw [qhLength_def, hrect.curveELIntegral_eq, hvar, ENNReal.toReal_zero,
    Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]

/-- `qhEDist G x x = 0` for every `x ∈ G`. -/
@[simp, grind =] theorem qhEDist_self {G : Set X} {x : X} (hx : x ∈ G) : qhEDist G x x = 0 :=
  nonpos_iff_eq_zero.mp ((iInf₂_le (fun _ ↦ x) (.refl hx)).trans_eq (qhLength_const G x))
/-- Symmetry of `qhEDist`. -/
theorem qhEDist_comm (G : Set X) (x y : X) : qhEDist G x y = qhEDist G y x :=
  le_antisymm
    (le_iInf₂ fun γ hγ ↦ (iInf₂_le (affineSubcurve γ 1 0) hγ.symm).trans_eq (qhLength_symm G γ))
    (le_iInf₂ fun γ hγ ↦ (iInf₂_le (affineSubcurve γ 1 0) hγ.symm).trans_eq (qhLength_symm G γ))
/-- `qhEDist G x y ≤ qhLength G γ` for any rectifiable curve `γ` in `G` joining `x` to `y`. -/
theorem qhEDist_le_qhLength {G : Set X} {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveIn G γ x y) : qhEDist G x y ≤ qhLength G γ := iInf₂_le γ hγ

/-- Triangle inequality for `qhEDist`. -/
theorem qhEDist_triangle (G : Set X) (x y z : X) :
    qhEDist G x z ≤ qhEDist G x y + qhEDist G y z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hhalf : ((ε : ℝ≥0∞) / 2) ≠ 0 :=
    (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top).ne'
  have hxy_top := ENNReal.lt_add_right (ne_top_of_le_ne_top hfin.ne le_self_add) hhalf
  have hyz_top := ENNReal.lt_add_right (ne_top_of_le_ne_top hfin.ne le_add_self) hhalf
  rw [qhEDist_def G x y] at hxy_top; rw [qhEDist_def G y z] at hyz_top
  simp only [iInf_lt_iff] at hxy_top hyz_top
  obtain ⟨γ₁, hγ₁, hlen₁⟩ := hxy_top; obtain ⟨γ₂, hγ₂, hlen₂⟩ := hyz_top
  calc qhEDist G x z ≤ qhLength G (concatCurve γ₁ γ₂) := qhEDist_le_qhLength (hγ₁.trans hγ₂)
    _ = qhLength G γ₁ + qhLength G γ₂ := qhLength_concatCurve hγ₁.toIsRectifiableCurve
        hγ₂.toIsRectifiableCurve (hγ₁.1.target.trans hγ₂.1.source.symm)
    _ ≤ (qhEDist G x y + (ε : ℝ≥0∞) / 2) + (qhEDist G y z + (ε : ℝ≥0∞) / 2) :=
        add_le_add hlen₁.le hlen₂.le
    _ = qhEDist G x y + qhEDist G y z + ε := by rw [add_add_add_comm, ENNReal.add_halves]

lemma qhDist_nonneg (G : Set X) (x y : X) : 0 ≤ qhDist G x y := ENNReal.toReal_nonneg
@[simp, grind =] theorem qhDist_self {G : Set X} {x : X} (hx : x ∈ G) : qhDist G x x = 0 := by
  simp [qhDist_def, qhEDist_self hx]
/-- Symmetry of `qhDist`. -/
theorem qhDist_comm (G : Set X) (x y : X) : qhDist G x y = qhDist G y x := by
  rw [qhDist_def, qhDist_def, qhEDist_comm]

/-- Finite `h`-coarse parameter sequence along `γ` in `G`. -/
def IsCoarseSeq (G : Set X) (γ : ℝ → X) (h : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ) : Prop :=
  1 ≤ n ∧ (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ Monotone t ∧
    ∀ j : Fin n, h ≤ qhDist G (γ (t j.castSucc)) (γ (t j.succ))
lemma isCoarseSeq_def (G : Set X) (γ : ℝ → X) (h : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    IsCoarseSeq G γ h n t = (1 ≤ n ∧ (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ Monotone t ∧
      ∀ j : Fin n, h ≤ qhDist G (γ (t j.castSucc)) (γ (t j.succ))) := rfl
@[simp, grind =] lemma isCoarseSeq_iff {G : Set X} {γ : ℝ → X} {h : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} : IsCoarseSeq G γ h n t ↔ 1 ≤ n ∧ (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧
      Monotone t ∧ ∀ j : Fin n, h ≤ qhDist G (γ (t j.castSucc)) (γ (t j.succ)) := Iff.rfl

/-- `h`-coarse quasihyperbolic length $\ell_{k_G}(\gamma, h)$. -/
noncomputable def coarseQhLength (G : Set X) (γ : ℝ → X) (h : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : IsCoarseSeq G γ h n t),
    ∑ j : Fin n, ENNReal.ofReal (qhDist G (γ (t j.castSucc)) (γ (t j.succ)))
lemma coarseQhLength_def (G : Set X) (γ : ℝ → X) (h : ℝ) :
    coarseQhLength G γ h = ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : IsCoarseSeq G γ h n t),
      ∑ j : Fin n, ENNReal.ofReal (qhDist G (γ (t j.castSucc)) (γ (t j.succ))) := rfl
/-- Antitonicity of `coarseQhLength` in `h₁ ≤ h₂`. -/
theorem coarseQhLength_anti {G : Set X} {γ : ℝ → X} {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    coarseQhLength G γ h₂ ≤ coarseQhLength G γ h₁ :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun ⟨hn, hmem, hmono, hstep⟩ ↦
    le_iSup_of_le ⟨hn, hmem, hmono, fun j ↦ hle.trans (hstep j)⟩ le_rfl

/-- `(ν, h)`-solid curve in `G` (`\label{def1.5}`, `main.tex:549-552`). -/
def IsSolidCurve (G : Set X) (ν h : ℝ) (γ : ℝ → X) : Prop :=
  1 ≤ ν ∧ 0 ≤ h ∧ ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) G ∧
    ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      coarseQhLength G (affineSubcurve γ a b) h ≤ ENNReal.ofReal (ν * qhDist G (γ a) (γ b))
lemma isSolidCurve_def (G : Set X) (ν h : ℝ) (γ : ℝ → X) :
    IsSolidCurve G ν h γ = (1 ≤ ν ∧ 0 ≤ h ∧ ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) G ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        coarseQhLength G (affineSubcurve γ a b) h ≤ ENNReal.ofReal (ν * qhDist G (γ a) (γ b))) :=
  rfl
@[simp, grind =] lemma isSolidCurve_iff {G : Set X} {ν h : ℝ} {γ : ℝ → X} :
    IsSolidCurve G ν h γ ↔ 1 ≤ ν ∧ 0 ≤ h ∧ ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) G ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        coarseQhLength G (affineSubcurve γ a b) h ≤ ENNReal.ofReal (ν * qhDist G (γ a) (γ b)) :=
  Iff.rfl

/-- `ε`-short curve in `G` joining `x` to `y` (`\label{def1.5}`, `main.tex:554`). -/
def IsShortCurve (G : Set X) (ε : ℝ) (γ : ℝ → X) (x y : X) : Prop :=
  0 ≤ ε ∧ IsRectifiableCurveIn G γ x y ∧ qhLength G γ ≤ ENNReal.ofReal (qhDist G x y + ε)
lemma isShortCurve_def (G : Set X) (ε : ℝ) (γ : ℝ → X) (x y : X) : IsShortCurve G ε γ x y =
    (0 ≤ ε ∧ IsRectifiableCurveIn G γ x y ∧ qhLength G γ ≤ ENNReal.ofReal (qhDist G x y + ε)) := rfl
@[simp, grind =] lemma isShortCurve_iff {G : Set X} {ε : ℝ} {γ : ℝ → X} {x y : X} :
    IsShortCurve G ε γ x y ↔
      0 ≤ ε ∧ IsRectifiableCurveIn G γ x y ∧ qhLength G γ ≤ ENNReal.ofReal (qhDist G x y + ε) :=
  Iff.rfl

/-- Existence of `ε`-short curves whenever `qhEDist G x y ≠ ⊤` and `ε > 0` (`main.tex:556`). -/
theorem exists_isShortCurve {G : Set X} {x y : X} (hfin : qhEDist G x y ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ : ℝ → X, IsShortCurve G ε γ x y := by
  have hlt : qhEDist G x y < ENNReal.ofReal (qhDist G x y + ε) := by
    rw [← ENNReal.ofReal_toReal hfin, ← qhDist_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (qhDist_nonneg G x y) hε)).mpr
      (lt_add_of_pos_right _ hε)
  rw [qhEDist_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨γ, hγ, hlen⟩ := hlt; exact ⟨γ, hε.le, hγ, hlen.le⟩
end QuasihyperbolicGeometry

/-! ### 5. Uniform, Cigar-John, and Locally John Domains -/

section UniformAndJohnDomains
variable {X : Type*} [PseudoMetricSpace X]

/-- `b`-cone curve in `G` joining `x` to `y` (`\label{def1.3}`, `main.tex:621-629`). -/
def IsConeCurve (G : Set X) (b : ℝ) (γ : ℝ → X) (x y : X) : Prop :=
  1 ≤ b ∧ IsRectifiableCurveIn G γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    min (eVariationOn γ (Icc 0 t)) (eVariationOn γ (Icc t 1)) ≤
      ENNReal.ofReal (b * frontierDist G (γ t))
lemma isConeCurve_def (G : Set X) (b : ℝ) (γ : ℝ → X) (x y : X) :
    IsConeCurve G b γ x y = (1 ≤ b ∧ IsRectifiableCurveIn G γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      min (eVariationOn γ (Icc 0 t)) (eVariationOn γ (Icc t 1)) ≤
        ENNReal.ofReal (b * frontierDist G (γ t))) := rfl
@[simp, grind =] lemma isConeCurve_iff {G : Set X} {b : ℝ} {γ : ℝ → X} {x y : X} :
    IsConeCurve G b γ x y ↔ 1 ≤ b ∧ IsRectifiableCurveIn G γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      min (eVariationOn γ (Icc 0 t)) (eVariationOn γ (Icc t 1)) ≤
        ENNReal.ofReal (b * frontierDist G (γ t)) := Iff.rfl

/-- Double `b`-cone curve in `G` joining `x` to `y` (`\label{def1.3}`, `main.tex:621-627`). -/
def IsDoubleConeCurve (G : Set X) (b : ℝ) (γ : ℝ → X) (x y : X) : Prop :=
  IsConeCurve G b γ x y ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (b * dist x y)
lemma isDoubleConeCurve_def (G : Set X) (b : ℝ) (γ : ℝ → X) (x y : X) :
    IsDoubleConeCurve G b γ x y =
      (IsConeCurve G b γ x y ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (b * dist x y)) := rfl
@[simp, grind =] lemma isDoubleConeCurve_iff {G : Set X} {b : ℝ} {γ : ℝ → X} {x y : X} :
    IsDoubleConeCurve G b γ x y ↔
      IsConeCurve G b γ x y ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (b * dist x y) := Iff.rfl

/-- Pairwise cigar `b`-John domain (`\label{def1.3}`, `main.tex:629`). -/
def IsCigarJohnDomain (G : Set X) (b : ℝ) : Prop :=
  1 ≤ b ∧ ∀ x ∈ G, ∀ y ∈ G, ∃ γ : ℝ → X, IsConeCurve G b γ x y
lemma isCigarJohnDomain_def (G : Set X) (b : ℝ) :
    IsCigarJohnDomain G b = (1 ≤ b ∧ ∀ x ∈ G, ∀ y ∈ G, ∃ γ : ℝ → X, IsConeCurve G b γ x y) := rfl
@[simp, grind =] lemma isCigarJohnDomain_iff {G : Set X} {b : ℝ} :
    IsCigarJohnDomain G b ↔ 1 ≤ b ∧ ∀ x ∈ G, ∀ y ∈ G, ∃ γ : ℝ → X, IsConeCurve G b γ x y :=
  Iff.rfl

/-- Frontier `b`-uniform domain (`\label{def1.3}`, `main.tex:617-627`). -/
def IsFrontierUniformDomain (G : Set X) (b : ℝ) : Prop :=
  1 ≤ b ∧ ∀ x ∈ G, ∀ y ∈ G, ∃ γ : ℝ → X, IsDoubleConeCurve G b γ x y
lemma isFrontierUniformDomain_def (G : Set X) (b : ℝ) : IsFrontierUniformDomain G b =
    (1 ≤ b ∧ ∀ x ∈ G, ∀ y ∈ G, ∃ γ : ℝ → X, IsDoubleConeCurve G b γ x y) := rfl
@[simp, grind =] lemma isFrontierUniformDomain_iff {G : Set X} {b : ℝ} :
    IsFrontierUniformDomain G b ↔
      1 ≤ b ∧ ∀ x ∈ G, ∀ y ∈ G, ∃ γ : ℝ → X, IsDoubleConeCurve G b γ x y := Iff.rfl

/-- Locally `a`-John domain (`\label{wed-1}`, `main.tex:631-633`). -/
def IsLocallyJohnDomain (G : Set X) (a : ℝ) : Prop :=
  1 ≤ a ∧ ∀ x ∈ G, ∀ r : ℝ, 0 < r → r ≤ frontierDist G x → IsCigarJohnDomain (ball x r) a
lemma isLocallyJohnDomain_def (G : Set X) (a : ℝ) : IsLocallyJohnDomain G a =
    (1 ≤ a ∧ ∀ x ∈ G, ∀ r : ℝ, 0 < r → r ≤ frontierDist G x → IsCigarJohnDomain (ball x r) a) := rfl
@[simp, grind =] lemma isLocallyJohnDomain_iff {G : Set X} {a : ℝ} : IsLocallyJohnDomain G a ↔
    1 ≤ a ∧ ∀ x ∈ G, ∀ r : ℝ, 0 < r → r ≤ frontierDist G x → IsCigarJohnDomain (ball x r) a :=
  Iff.rfl

/-- Monotonicity of `IsConeCurve` in `b₁ ≤ b₂`. -/
theorem IsConeCurve.mono {G : Set X} {b₁ b₂ : ℝ} {γ : ℝ → X} {x y : X} (hb : b₁ ≤ b₂)
    (h : IsConeCurve G b₁ γ x y) : IsConeCurve G b₂ γ x y :=
  ⟨h.1.trans hb, h.2.1, fun t ht ↦ (h.2.2 t ht).trans <| ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_right hb (frontierDist_nonneg G (γ t))⟩
/-- Monotonicity of `IsDoubleConeCurve` in `b₁ ≤ b₂`. -/
theorem IsDoubleConeCurve.mono {G : Set X} {b₁ b₂ : ℝ} {γ : ℝ → X} {x y : X} (hb : b₁ ≤ b₂)
    (h : IsDoubleConeCurve G b₁ γ x y) : IsDoubleConeCurve G b₂ γ x y :=
  ⟨h.1.mono hb, h.2.trans <| ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right hb dist_nonneg⟩
/-- Monotonicity of `IsCigarJohnDomain` in `b₁ ≤ b₂`. -/
theorem IsCigarJohnDomain.mono {G : Set X} {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (h : IsCigarJohnDomain G b₁) : IsCigarJohnDomain G b₂ :=
  ⟨h.1.trans hb, fun x hx y hy ↦ let ⟨γ, hγ⟩ := h.2 x hx y hy; ⟨γ, hγ.mono hb⟩⟩
/-- Monotonicity of `IsFrontierUniformDomain` in `b₁ ≤ b₂`. -/
theorem IsFrontierUniformDomain.mono {G : Set X} {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (h : IsFrontierUniformDomain G b₁) : IsFrontierUniformDomain G b₂ :=
  ⟨h.1.trans hb, fun x hx y hy ↦ let ⟨γ, hγ⟩ := h.2 x hx y hy; ⟨γ, hγ.mono hb⟩⟩
/-- Monotonicity of `IsLocallyJohnDomain` in `a₁ ≤ a₂`. -/
theorem IsLocallyJohnDomain.mono {G : Set X} {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂)
    (h : IsLocallyJohnDomain G a₁) : IsLocallyJohnDomain G a₂ :=
  ⟨h.1.trans ha, fun x hx r hr hle ↦ (h.2 x hx r hr hle).mono ha⟩

/-- Every frontier `b`-uniform domain is a `b`-cigar-John domain. -/
theorem IsFrontierUniformDomain.isCigarJohnDomain {G : Set X} {b : ℝ}
    (h : IsFrontierUniformDomain G b) : IsCigarJohnDomain G b :=
  ⟨h.1, fun x hx y hy ↦ let ⟨γ, hγ, _⟩ := h.2 x hx y hy; ⟨γ, hγ⟩⟩
/-- Every frontier `b`-uniform domain is a `b`-quasiconvex set (`main.tex:426-427`). -/
theorem IsFrontierUniformDomain.isQuasiconvexSet {G : Set X} {b : ℝ}
    (h : IsFrontierUniformDomain G b) : IsQuasiconvexSet G b :=
  ⟨h.1, fun x hx y hy ↦ let ⟨γ, hγ, hlen⟩ := h.2 x hx y hy; ⟨γ, hγ.2.1, hlen⟩⟩
/-- Every `b`-cigar-John domain is rectifiably connected. -/
theorem IsCigarJohnDomain.isRectifiablyConnectedSet {G : Set X} {b : ℝ}
    (h : IsCigarJohnDomain G b) : IsRectifiablyConnectedSet G :=
  fun x hx y hy ↦ let ⟨γ, hγ⟩ := h.2 x hx y hy; ⟨γ, hγ.2.1⟩
/-- Every nonempty `b`-cigar-John domain is connected. -/
theorem IsCigarJohnDomain.isConnected {G : Set X} {b : ℝ} (hne : G.Nonempty)
    (h : IsCigarJohnDomain G b) : IsConnected G := h.isRectifiablyConnectedSet.isConnected hne

/-- Bridge from `Metric.IsUniformDomain` to `Metric.IsFrontierUniformDomain` on open sets. -/
theorem IsUniformDomain.isFrontierUniformDomain {G : Set X} {A : ℝ} (hG : IsOpen G)
    (hfr : (frontier G).Nonempty) (h : IsUniformDomain G A) : IsFrontierUniformDomain G A := by
  refine ⟨h.one_le, fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := h.exists_isUniformCurve hx hy
  refine ⟨γ, ⟨⟨h.one_le, ⟨hγ.isCurveJoining, hγ.boundedVariationOn, hγ.mapsTo⟩, fun t ht ↦ ?_⟩,
    hγ.eVariationOn_Icc_le⟩⟩
  exact (hγ.min_eVariationOn_le ht).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (boundaryDist_le_frontierDist hG hfr (γ t))
      (zero_le_one.trans h.one_le)))

/-- Bridge from `Metric.IsJohnDomain` to `Metric.IsCigarJohnDomain` on open sets. -/
theorem IsJohnDomain.isCigarJohnDomain {G : Set X} {A : ℝ} (hG : IsOpen G)
    (hfr : (frontier G).Nonempty) (h : IsJohnDomain G A) : IsCigarJohnDomain G A := by
  obtain ⟨x₀, _, hc⟩ := isJohnDomain_iff.mp h
  have hA : 1 ≤ A := hc.one_le; have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨hA, fun x hx y hy ↦ ?_⟩
  obtain ⟨γx, hγx⟩ := hc.exists_isJohnCurve hx; obtain ⟨γy, hγy⟩ := hc.exists_isJohnCurve hy
  have hrx_in : IsRectifiableCurveIn G (affineSubcurve γx 1 0) x x₀ :=
    (show IsRectifiableCurveIn G γx x₀ x from
      ⟨hγx.isCurveJoining, hγx.boundedVariationOn, hγx.mapsTo⟩).symm
  have hγy_in : IsRectifiableCurveIn G γy x₀ y :=
    ⟨hγy.isCurveJoining, hγy.boundedVariationOn, hγy.mapsTo⟩
  refine ⟨concatCurve (affineSubcurve γx 1 0) γy, hA, hrx_in.trans hγy_in, fun t ht ↦ ?_⟩
  rcases le_or_gt t (1 / 2) with hle | hgt
  · refine (min_le_left _ _).trans ?_
    have heq : EqOn (concatCurve (affineSubcurve γx 1 0) γy)
        (γx ∘ fun u : ℝ ↦ 1 - 2 * u) (Icc 0 t) := fun u hu ↦ by
      rw [concatCurve_of_le (hu.2.trans hle), affineSubcurve_one_zero]; rfl
    have himg : (fun u : ℝ ↦ 1 - 2 * u) '' Icc 0 t = Icc (1 - 2 * t) 1 := by
      ext s; simp only [mem_image, mem_Icc]
      exact ⟨fun ⟨u, hu, hus⟩ ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        fun hs ↦ ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩⟩
    rw [eVariationOn.congr heq,
      eVariationOn.comp_eq_of_antitoneOn _ _ fun _ _ _ _ huv ↦ by linarith, himg,
      heq ⟨ht.1, le_rfl⟩]
    exact (hγx.eVariationOn_le ⟨by linarith, by linarith [ht.1]⟩).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (boundaryDist_le_frontierDist hG hfr _) hA0))
  · refine (min_le_right _ _).trans ?_
    have heq : EqOn (concatCurve (affineSubcurve γx 1 0) γy)
        (γy ∘ fun u : ℝ ↦ 2 * u - 1) (Icc t 1) := fun u hu ↦ concatCurve_of_gt (hgt.trans_le hu.1)
    rw [eVariationOn.congr heq,
      eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ huv ↦ by linarith,
      image_two_mul_sub_one_Icc t, heq ⟨le_rfl, ht.2⟩]
    exact (hγy.eVariationOn_le ⟨by linarith, by linarith [ht.2]⟩).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (boundaryDist_le_frontierDist hG hfr _) hA0))
end UniformAndJohnDomains

/-! ### 6. Mappings, Remark `japan-32`, and Section 5 Local Lipschitz Constants -/

section DistortionHomeo
/-- A *distortion homeomorphism* `φ : ℝ → ℝ` with `φ(t) ≥ t`. -/
def IsDistortionHomeo (φ : ℝ → ℝ) : Prop := IsDistortionFun φ ∧ ∀ t ≥ 0, t ≤ φ t
lemma isDistortionHomeo_def (φ : ℝ → ℝ) :
    IsDistortionHomeo φ = (IsDistortionFun φ ∧ ∀ t ≥ 0, t ≤ φ t) := rfl
@[simp, grind =] lemma isDistortionHomeo_iff {φ : ℝ → ℝ} :
    IsDistortionHomeo φ ↔ IsDistortionFun φ ∧ ∀ t ≥ 0, t ≤ φ t := Iff.rfl
end DistortionHomeo

section MetricQCAndQS
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Upper spherical distance $L_f(x, r)$ in `ℝ≥0∞` (`\label{japan-30}`, `main.tex:332`). -/
noncomputable def upperSphereDist (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (y : X) (_ : dist y x ≤ r), edist (f y) (f x)
lemma upperSphereDist_def (f : X → Y) (x : X) (r : ℝ) :
    upperSphereDist f x r = ⨆ (y : X) (_ : dist y x ≤ r), edist (f y) (f x) := rfl
/-- Lower complement distance $l_f(x, r)$ in `ℝ≥0∞` (`\label{japan-30}`, `main.tex:334`). -/
noncomputable def lowerSphereDist (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (y : X) (_ : r ≤ dist y x), edist (f y) (f x)
lemma lowerSphereDist_def (f : X → Y) (x : X) (r : ℝ) :
    lowerSphereDist f x r = ⨅ (y : X) (_ : r ≤ dist y x), edist (f y) (f x) := rfl

/-- Metric `H`-quasiconformality (`\label{japan-30}(1)`, `main.tex:325-327`). -/
def IsMetricQuasiconformal (H : ℝ) (f : X ≃ₜ Y) : Prop := 1 ≤ H ∧ ∀ x : X,
  limsup (fun r : ℝ ↦ upperSphereDist f x r / lowerSphereDist f x r) (𝓝[>] 0) ≤ ENNReal.ofReal H
lemma isMetricQuasiconformal_def (H : ℝ) (f : X ≃ₜ Y) : IsMetricQuasiconformal H f =
    (1 ≤ H ∧ ∀ x : X, limsup (fun r : ℝ ↦ upperSphereDist f x r / lowerSphereDist f x r) (𝓝[>] 0) ≤
      ENNReal.ofReal H) := rfl
@[simp, grind =] lemma isMetricQuasiconformal_iff {H : ℝ} {f : X ≃ₜ Y} :
    IsMetricQuasiconformal H f ↔ 1 ≤ H ∧ ∀ x : X,
      limsup (fun r : ℝ ↦ upperSphereDist f x r / lowerSphereDist f x r) (𝓝[>] 0) ≤
        ENNReal.ofReal H := Iff.rfl

/-- Metric `H`-quasisymmetry (`\label{japan-30}(2)`, `main.tex:329-331`). -/
def IsMetricQuasisymmetric (H : ℝ) (f : X ≃ₜ Y) : Prop :=
  1 ≤ H ∧ ∀ x : X, ∀ r : ℝ, 0 < r → upperSphereDist f x r ≤ ENNReal.ofReal H * lowerSphereDist f x r
lemma isMetricQuasisymmetric_def (H : ℝ) (f : X ≃ₜ Y) : IsMetricQuasisymmetric H f = (1 ≤ H ∧
    ∀ x : X, ∀ r : ℝ, 0 < r → upperSphereDist f x r ≤ ENNReal.ofReal H * lowerSphereDist f x r) :=
  rfl
@[simp, grind =] lemma isMetricQuasisymmetric_iff {H : ℝ} {f : X ≃ₜ Y} :
    IsMetricQuasisymmetric H f ↔ 1 ≤ H ∧ ∀ x : X, ∀ r : ℝ, 0 < r →
      upperSphereDist f x r ≤ ENNReal.ofReal H * lowerSphereDist f x r := Iff.rfl

/-- Ratio bound `L_f(x, r) / l_f(x, r) ≤ H` from `IsMetricQuasisymmetric`. -/
theorem IsMetricQuasisymmetric.div_le {H : ℝ} {f : X ≃ₜ Y} (h : IsMetricQuasisymmetric H f)
    (x : X) {r : ℝ} (hr : 0 < r) :
    upperSphereDist f x r / lowerSphereDist f x r ≤ ENNReal.ofReal H :=
  ENNReal.div_le_of_le_mul (h.2 x r hr)
/-- Metric `H`-quasisymmetry implies metric `H`-quasiconformality (`\label{japan-32}(1)`). -/
theorem IsMetricQuasisymmetric.isMetricQuasiconformal {H : ℝ} {f : X ≃ₜ Y}
    (h : IsMetricQuasisymmetric H f) : IsMetricQuasiconformal H f := by
  refine ⟨h.1, fun x ↦ limsup_le_of_le (h := ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using h.div_le x hr

/-- Metric `H`-quasisymmetry is equivalent to weak `H`-quasisymmetry (`\label{japan-32}(2)`). -/
theorem isMetricQuasisymmetric_iff_isWeaklyQuasisymmetricWith {H : ℝ} (f : X ≃ₜ Y) :
    IsMetricQuasisymmetric H f ↔ IsWeaklyQuasisymmetricWith H f := by
  rw [isMetricQuasisymmetric_iff, isWeaklyQuasisymmetricWith_iff]
  refine and_congr_right fun hH ↦ ?_
  have hH_pos : 0 < ENNReal.ofReal H := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hH)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  rw [and_iff_right f.isEmbedding]
  constructor
  · intro h x a b hab
    rcases eq_or_ne x b with rfl | hxb
    · have hxa : x = a := dist_le_zero.mp (by simpa using hab); subst hxa; simp
    · set r := dist b x; have hr : 0 < r := dist_pos.mpr hxb.symm
      have ha_le : dist a x ≤ r := by simpa [r, dist_comm] using hab
      have h1 := le_iSup₂ (f := fun y (_ : dist y x ≤ r) ↦ edist (f y) (f x)) a ha_le
      have hlow := iInf₂_le (f := fun y (_ : r ≤ dist y x) ↦ edist (f y) (f x)) b le_rfl
      have hed : edist (f a) (f x) ≤ ENNReal.ofReal H * edist (f b) (f x) :=
        (h1.trans (h x r hr)).trans (mul_le_mul_right hlow _)
      rw [edist_comm (f a), edist_comm (f b), edist_dist, edist_dist,
        ← ENNReal.ofReal_mul hH0] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hH0 dist_nonneg)).mp hed
  · intro h x r _
    rw [upperSphereDist_def]; refine iSup₂_le fun a ha ↦ ?_
    rw [← ENNReal.div_le_iff' hH_pos.ne' ENNReal.ofReal_ne_top, lowerSphereDist_def]
    refine le_iInf₂ fun b hb ↦ ?_
    rw [ENNReal.div_le_iff' hH_pos.ne' ENNReal.ofReal_ne_top]
    have hfab := h x a b (by rw [dist_comm x a, dist_comm x b]; exact ha.trans hb)
    rw [edist_comm (f a), edist_comm (f b), edist_dist, edist_dist, ← ENNReal.ofReal_mul hH0]
    exact ENNReal.ofReal_le_ofReal hfab

/-- On nontrivial `X`, `IsQuasisymmetricWith η f → 1 ≤ η 1` (`\label{japan-32}(3)`). -/
theorem IsQuasisymmetricWith.one_le_eval_one [Nontrivial X] {η : ℝ → ℝ} {f : X → Y}
    (h : IsQuasisymmetricWith η f) : 1 ≤ η 1 := by
  obtain ⟨x, b, hxb⟩ := exists_pair_ne X
  nlinarith [dist_pos.mpr (h.2.1.injective.ne hxb), h.2.2 x b b 1 zero_lt_one hxb (by simp)]
/-- On nontrivial `X`, `η`-quasisymmetry implies weak `η(1)`-QS (`\label{japan-32}(3)`). -/
theorem IsQuasisymmetricWith.isWeaklyQuasisymmetricWith_eval_one [Nontrivial X] {η : ℝ → ℝ}
    {f : X → Y} (h : IsQuasisymmetricWith η f) : IsWeaklyQuasisymmetricWith (η 1) f := by
  refine ⟨IsQuasisymmetricWith.one_le_eval_one h, h.2.1, fun x a b hab ↦ ?_⟩
  rcases eq_or_ne x b with rfl | hxb
  · have hxa : x = a := dist_le_zero.mp (by simpa using hab); subst hxa; simp
  · exact h.2.2 x a b 1 zero_lt_one hxb (by simpa using hab)
/-- Unconditionally on any `X`, `η`-quasisymmetry implies weak `max 1 (η 1)`-QS. -/
theorem IsQuasisymmetricWith.isWeaklyQuasisymmetricWith_max_one {η : ℝ → ℝ} {f : X → Y}
    (h : IsQuasisymmetricWith η f) : IsWeaklyQuasisymmetricWith (max 1 (η 1)) f := by
  refine ⟨le_max_left _ _, h.2.1, fun x a b hab ↦ ?_⟩
  rcases eq_or_ne x b with rfl | hxb
  · have hxa : x = a := dist_le_zero.mp (by simpa using hab); subst hxa; simp
  · exact (h.2.2 x a b 1 zero_lt_one hxb (by simpa using hab)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
end MetricQCAndQS

section DomainHomeomorphismClasses
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set X} {G' : Set Y}

/-- `φ`-semisolid homeomorphism (`\label{japan-33}(1)`, `main.tex:369-371`). -/
def IsSemisolid (φ : ℝ → ℝ) (f : G ≃ₜ G') : Prop :=
  IsDistortionHomeo φ ∧ ∀ x y : G, qhDist G' (f x) (f y) ≤ φ (qhDist G x y)
lemma isSemisolid_def (φ : ℝ → ℝ) (f : G ≃ₜ G') : IsSemisolid φ f =
    (IsDistortionHomeo φ ∧ ∀ x y : G, qhDist G' (f x) (f y) ≤ φ (qhDist G x y)) := rfl
@[simp, grind =] lemma isSemisolid_iff {φ : ℝ → ℝ} {f : G ≃ₜ G'} : IsSemisolid φ f ↔
    IsDistortionHomeo φ ∧ ∀ x y : G, qhDist G' (f x) (f y) ≤ φ (qhDist G x y) := Iff.rfl

/-- `φ`-solid homeomorphism (`\label{japan-33}(2)`, `main.tex:373`). -/
def IsSolidMap (φ : ℝ → ℝ) (f : G ≃ₜ G') : Prop := IsSemisolid φ f ∧ IsSemisolid φ f.symm
lemma isSolidMap_def (φ : ℝ → ℝ) (f : G ≃ₜ G') :
    IsSolidMap φ f = (IsSemisolid φ f ∧ IsSemisolid φ f.symm) := rfl
@[simp, grind =] lemma isSolidMap_iff {φ : ℝ → ℝ} {f : G ≃ₜ G'} :
    IsSolidMap φ f ↔ IsSemisolid φ f ∧ IsSemisolid φ f.symm := Iff.rfl
/-- Symmetry of `IsSolidMap` under `Homeomorph.symm`. -/
theorem IsSolidMap.symm {φ : ℝ → ℝ} {f : G ≃ₜ G'} (h : IsSolidMap φ f) : IsSolidMap φ f.symm :=
  ⟨h.2, h.1⟩

/-- Freely `φ`-quasiconformal (`φ`-FQC / fully `φ`-solid) homeomorphism (`\label{japan-33}(3)`). -/
def IsFreelyQuasiconformal (φ : ℝ → ℝ) (f : G ≃ₜ G') : Prop :=
  IsDistortionHomeo φ ∧ ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsSolidMap φ (restrictHomeo f hD)
lemma isFreelyQuasiconformal_def (φ : ℝ → ℝ) (f : G ≃ₜ G') : IsFreelyQuasiconformal φ f =
    (IsDistortionHomeo φ ∧ ∀ D : Set X, (hD : D ⊆ G) → IsDomain D →
      IsSolidMap φ (restrictHomeo f hD)) := rfl
@[simp, grind =] lemma isFreelyQuasiconformal_iff {φ : ℝ → ℝ} {f : G ≃ₜ G'} :
    IsFreelyQuasiconformal φ f ↔ IsDistortionHomeo φ ∧
      ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsSolidMap φ (restrictHomeo f hD) := Iff.rfl
/-- On a domain `G`, every freely `φ`-quasiconformal map `f : G ≃ₜ G'` is `φ`-solid on `G`. -/
theorem IsFreelyQuasiconformal.isSolidMap {φ : ℝ → ℝ} {f : G ≃ₜ G'} (hG : IsDomain G)
    (hf : IsFreelyQuasiconformal φ f) : IsSolidMap φ f := by
  have hsol := hf.2 G Subset.rfl hG
  refine ⟨⟨hf.1, fun x y ↦ ?_⟩, ⟨hf.1, fun x' y' ↦ ?_⟩⟩
  · have h1 := hsol.1.2 x y
    rw [restrictHomeo_coe_apply, restrictHomeo_coe_apply, homeoImage_eq_self] at h1; exact h1
  · let x'' : homeoImage f G := ⟨x'.1, (homeoImage_eq_self f).symm ▸ x'.2⟩
    let y'' : homeoImage f G := ⟨y'.1, (homeoImage_eq_self f).symm ▸ y'.2⟩
    have h2 := hsol.2.2 x'' y''
    rw [restrictHomeo_symm_coe_apply, restrictHomeo_symm_coe_apply] at h2
    change qhDist G (f.symm x' : X) (f.symm y' : X) ≤
      φ (qhDist (homeoImage f G) (x' : Y) (y' : Y)) at h2
    rwa [homeoImage_eq_self] at h2

/-- `(M, C)`-coarsely quasihyperbolic (`CQH`) homeomorphism (`main.tex:763-766`). -/
def IsCoarselyQH (M C : ℝ) (f : G ≃ₜ G') : Prop := 1 ≤ M ∧ 0 ≤ C ∧ ∀ x y : G,
  (qhDist G x y - C) / M ≤ qhDist G' (f x) (f y) ∧ qhDist G' (f x) (f y) ≤ M * qhDist G x y + C
lemma isCoarselyQH_def (M C : ℝ) (f : G ≃ₜ G') : IsCoarselyQH M C f = (1 ≤ M ∧ 0 ≤ C ∧ ∀ x y : G,
    (qhDist G x y - C) / M ≤ qhDist G' (f x) (f y) ∧
      qhDist G' (f x) (f y) ≤ M * qhDist G x y + C) := rfl
@[simp, grind =] lemma isCoarselyQH_iff {M C : ℝ} {f : G ≃ₜ G'} : IsCoarselyQH M C f ↔
    1 ≤ M ∧ 0 ≤ C ∧ ∀ x y : G, (qhDist G x y - C) / M ≤ qhDist G' (f x) (f y) ∧
      qhDist G' (f x) (f y) ≤ M * qhDist G x y + C := Iff.rfl
/-- If `f` is `(M, C)`-CQH, then `f.symm` is `(M, M * C)`-CQH. -/
theorem IsCoarselyQH.symm {M C : ℝ} {f : G ≃ₜ G'} (h : IsCoarselyQH M C f) :
    IsCoarselyQH M (M * C) f.symm := by
  have hM : 0 < M := zero_lt_one.trans_le h.1
  refine ⟨h.1, mul_nonneg hM.le h.2.1, fun x' y' ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := h.2.2 (f.symm x') (f.symm y')
  simp only [f.apply_symm_apply] at hlow hupp
  have h1 := (div_le_iff₀ hM).mp hlow; have hMC := le_mul_of_one_le_left h.2.1 h.1
  exact ⟨(div_le_iff₀ hM).mpr (by linarith), by linarith⟩

/-- `M`-quasihyperbolic (`M`-QH) homeomorphism (`main.tex:768-769`). -/
def IsQuasihyperbolicMap (M : ℝ) (f : G ≃ₜ G') : Prop := IsCoarselyQH M 0 f
lemma isQuasihyperbolicMap_def (M : ℝ) (f : G ≃ₜ G') :
    IsQuasihyperbolicMap M f = IsCoarselyQH M 0 f := rfl
@[simp, grind =] lemma isQuasihyperbolicMap_iff {M : ℝ} {f : G ≃ₜ G'} :
    IsQuasihyperbolicMap M f ↔ IsCoarselyQH M 0 f := Iff.rfl
/-- Symmetry of `IsQuasihyperbolicMap` under `Homeomorph.symm`. -/
theorem IsQuasihyperbolicMap.symm {M : ℝ} {f : G ≃ₜ G'} (h : IsQuasihyperbolicMap M f) :
    IsQuasihyperbolicMap M f.symm := by have hsymm := IsCoarselyQH.symm h; rwa [mul_zero] at hsymm

/-- Fully `C`-coarsely `M`-quasihyperbolic homeomorphism (`main.tex:771-773`). -/
def IsFullyCoarselyQH (M C : ℝ) (f : G ≃ₜ G') : Prop :=
  1 ≤ M ∧ 0 ≤ C ∧ ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsCoarselyQH M C (restrictHomeo f hD)
lemma isFullyCoarselyQH_def (M C : ℝ) (f : G ≃ₜ G') : IsFullyCoarselyQH M C f = (1 ≤ M ∧ 0 ≤ C ∧
    ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsCoarselyQH M C (restrictHomeo f hD)) := rfl
@[simp, grind =] lemma isFullyCoarselyQH_iff {M C : ℝ} {f : G ≃ₜ G'} :
    IsFullyCoarselyQH M C f ↔ 1 ≤ M ∧ 0 ≤ C ∧
      ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsCoarselyQH M C (restrictHomeo f hD) := Iff.rfl

/-- `(θ, t₀)`-relative homeomorphism (`main.tex:820-824`). -/
def IsRelativeHomeo (θ : ℝ → ℝ) (t₀ : ℝ) (f : G ≃ₜ G') : Prop :=
  0 < t₀ ∧ t₀ ≤ 1 ∧ ContinuousOn θ (Ico 0 t₀) ∧ StrictMonoOn θ (Ico 0 t₀) ∧ θ 0 = 0 ∧
    Tendsto θ (𝓝[<] t₀) atTop ∧ ∀ x y : G, dist (x : X) (y : X) < t₀ * frontierDist G (x : X) →
      dist (f x : Y) (f y : Y) / frontierDist G' (f x : Y) ≤
        θ (dist (x : X) (y : X) / frontierDist G (x : X))
lemma isRelativeHomeo_def (θ : ℝ → ℝ) (t₀ : ℝ) (f : G ≃ₜ G') : IsRelativeHomeo θ t₀ f =
    (0 < t₀ ∧ t₀ ≤ 1 ∧ ContinuousOn θ (Ico 0 t₀) ∧ StrictMonoOn θ (Ico 0 t₀) ∧ θ 0 = 0 ∧
      Tendsto θ (𝓝[<] t₀) atTop ∧ ∀ x y : G, dist (x : X) (y : X) < t₀ * frontierDist G (x : X) →
        dist (f x : Y) (f y : Y) / frontierDist G' (f x : Y) ≤
          θ (dist (x : X) (y : X) / frontierDist G (x : X))) := rfl
@[simp, grind =] lemma isRelativeHomeo_iff {θ : ℝ → ℝ} {t₀ : ℝ} {f : G ≃ₜ G'} :
    IsRelativeHomeo θ t₀ f ↔ 0 < t₀ ∧ t₀ ≤ 1 ∧ ContinuousOn θ (Ico 0 t₀) ∧
      StrictMonoOn θ (Ico 0 t₀) ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[<] t₀) atTop ∧
      ∀ x y : G, dist (x : X) (y : X) < t₀ * frontierDist G (x : X) →
        dist (f x : Y) (f y : Y) / frontierDist G' (f x : Y) ≤
          θ (dist (x : X) (y : X) / frontierDist G (x : X)) := Iff.rfl

/-- Fully `(θ, t₀)`-relative homeomorphism (`main.tex:825-827`). -/
def IsFullRelativeHomeo (θ : ℝ → ℝ) (t₀ : ℝ) (f : G ≃ₜ G') : Prop :=
  0 < t₀ ∧ t₀ ≤ 1 ∧ ContinuousOn θ (Ico 0 t₀) ∧ StrictMonoOn θ (Ico 0 t₀) ∧ θ 0 = 0 ∧
    Tendsto θ (𝓝[<] t₀) atTop ∧
    ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsRelativeHomeo θ t₀ (restrictHomeo f hD)
lemma isFullRelativeHomeo_def (θ : ℝ → ℝ) (t₀ : ℝ) (f : G ≃ₜ G') : IsFullRelativeHomeo θ t₀ f =
    (0 < t₀ ∧ t₀ ≤ 1 ∧ ContinuousOn θ (Ico 0 t₀) ∧ StrictMonoOn θ (Ico 0 t₀) ∧ θ 0 = 0 ∧
      Tendsto θ (𝓝[<] t₀) atTop ∧
      ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsRelativeHomeo θ t₀ (restrictHomeo f hD)) := rfl
@[simp, grind =] lemma isFullRelativeHomeo_iff {θ : ℝ → ℝ} {t₀ : ℝ} {f : G ≃ₜ G'} :
    IsFullRelativeHomeo θ t₀ f ↔ 0 < t₀ ∧ t₀ ≤ 1 ∧ ContinuousOn θ (Ico 0 t₀) ∧
      StrictMonoOn θ (Ico 0 t₀) ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[<] t₀) atTop ∧
      ∀ D : Set X, (hD : D ⊆ G) → IsDomain D → IsRelativeHomeo θ t₀ (restrictHomeo f hD) := Iff.rfl
end DomainHomeomorphismClasses

section LocalLipschitzConstants
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
/-- Upper local Lipschitz constant $L(x, f) = \limsup_{y \to x} |f(y) - f(x)| / |y - x|$
(`main.tex:1450`). -/
noncomputable def upperLocalLip (f : X → Y) (x : X) : ℝ≥0∞ :=
  limsup (fun y : X ↦ edist (f y) (f x) / edist y x) (𝓝[≠] x)
lemma upperLocalLip_def (f : X → Y) (x : X) :
    upperLocalLip f x = limsup (fun y : X ↦ edist (f y) (f x) / edist y x) (𝓝[≠] x) := rfl
/-- Lower local Lipschitz constant $l(x, f) = \liminf_{y \to x} |f(y) - f(x)| / |y - x|$
(`main.tex:1450`). -/
noncomputable def lowerLocalLip (f : X → Y) (x : X) : ℝ≥0∞ :=
  liminf (fun y : X ↦ edist (f y) (f x) / edist y x) (𝓝[≠] x)
lemma lowerLocalLip_def (f : X → Y) (x : X) :
    lowerLocalLip f x = liminf (fun y : X ↦ edist (f y) (f x) / edist y x) (𝓝[≠] x) := rfl
end LocalLipschitzConstants

section QuasihyperbolicLocalLipschitz
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
/-- Upper quasihyperbolic local Lipschitz constant $L_{k_G}(x, f)$ (`main.tex:1452`). -/
noncomputable def upperQhLip (G : Set X) (G' : Set Y) (f : G → G') (x : G) : ℝ≥0∞ :=
  limsup (fun y : G ↦
    ENNReal.ofReal (qhDist G' (f x : Y) (f y : Y)) / ENNReal.ofReal (qhDist G (x : X) (y : X)))
    (𝓝[≠] x)
lemma upperQhLip_def (G : Set X) (G' : Set Y) (f : G → G') (x : G) :
    upperQhLip G G' f x = limsup (fun y : G ↦
      ENNReal.ofReal (qhDist G' (f x : Y) (f y : Y)) / ENNReal.ofReal (qhDist G (x : X) (y : X)))
      (𝓝[≠] x) := rfl
/-- Lower quasihyperbolic local Lipschitz constant $l_{k_G}(x, f)$ (`main.tex:1452`). -/
noncomputable def lowerQhLip (G : Set X) (G' : Set Y) (f : G → G') (x : G) : ℝ≥0∞ :=
  liminf (fun y : G ↦
    ENNReal.ofReal (qhDist G' (f x : Y) (f y : Y)) / ENNReal.ofReal (qhDist G (x : X) (y : X)))
    (𝓝[≠] x)
lemma lowerQhLip_def (G : Set X) (G' : Set Y) (f : G → G') (x : G) :
    lowerQhLip G G' f x = liminf (fun y : G ↦
      ENNReal.ofReal (qhDist G' (f x : Y) (f y : Y)) / ENNReal.ofReal (qhDist G (x : X) (y : X)))
      (𝓝[≠] x) := rfl
end QuasihyperbolicLocalLipschitz

end Papers.arxiv_1501_07375
