module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Chlebík, "On the Erdős
   similarity problem", arXiv:1512.05607v1, https://arxiv.org/abs/1512.05607. Original paper
   copyright (c) 2015 Miroslav Chlebík, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Plane-Covering Foundations for the Erdős Similarity Problem

This module formalizes Section 1 (Introduction, plane-covering reformulation, outer measures
$\mu_X$ and $\tilde\mu_X$, and local-to-global covering equivalences) of Miroslav Chlebík,
*On the Erdős similarity problem* (`arXiv:1512.05607v1`), under standard Lean axioms.

Nonconstant affine similarities $x \mapsto a + b x$ ($b \neq 0$) on $\mathbb{R}$ are parameterized
by points $(a, b)$ in the punctured similarity plane $\mathbb{R} \times (\mathbb{R} \setminus
\{0\})$. Avoiding similar copies of a pattern $X \subseteq \mathbb{R}$ inside $\mathbb{R} \setminus
G$ is equivalent to covering $\mathbb{R} \times (\mathbb{R} \setminus \{0\})$ by the "bush-shaped"
union of lines $L_X(G) = \bigcup_{z \in G} \{(z - b x, b) : b \in \mathbb{R},\, x \in X\}$. The
infimal Lebesgue measure of covering sets $G \subseteq \mathbb{R}$ defines an outer measure $\mu_X$
on $\mathbb{R}^2$ (and by restriction on $\mathbb{R} \times (\mathbb{R} \setminus \{0\})$), while
its cofinite-pattern supremum $\tilde\mu_X(A) = \sup\{\mu_{X \setminus K}(A) : K \subseteq X
\text{ finite}\}$ governs simultaneous avoidance of all cofinite subsets of $X$.

## Main declarations

* `Papers.arxiv_1512_05607.ContainsSimilarCopy`,
  `Papers.arxiv_1512_05607.containsSimilarCopy_iff_exists_add_mul`,
  `Papers.arxiv_1512_05607.containsSimilarCopy_affine_image_right`: affine similarity containment
  and invariance.
* `Papers.arxiv_1512_05607.simPlane`, `Papers.arxiv_1512_05607.horizSlice`,
  `Papers.arxiv_1512_05607.scaleFirst`, `Papers.arxiv_1512_05607.shearFirst`,
  `Papers.arxiv_1512_05607.shearFirstEquiv`: plane-covering carriers and linear maps
  $\varphi_\delta$ and $\psi_c$.
* `Papers.arxiv_1512_05607.lineBushPt`, `Papers.arxiv_1512_05607.lineBush`: line bushes
  $L_X(z)$ and $L_X(G)$ with openness, measurability, affine-scaling, and closure properties.
* `Papers.arxiv_1512_05607.bushOuterMeasure`,
  `Papers.arxiv_1512_05607.bushOuterMeasureSimPlane`,
  `Papers.arxiv_1512_05607.tildeBushOuterMeasure`,
  `Papers.arxiv_1512_05607.tildeBushOuterMeasureSimPlane`: outer measures $\mu_X$ and
  $\tilde\mu_X$ on $\mathbb{R}^2$ and $\mathbb{R} \times (\mathbb{R} \setminus \{0\})$, with
  closure invariance, affine covariance, and null-set characterizations.
* `Papers.arxiv_1512_05607.IsUniversalPosMeasure`,
  `Papers.arxiv_1512_05607.IsUniversalFiniteCompl`,
  `Papers.arxiv_1512_05607.IsZeroSequence`: universality modulo similarities, zero-sequences,
  universality of finite sets, non-universality of unbounded sets, bounded equivalence, and
  reduction of the Erdős similarity problem to zero-sequences.
* `Papers.arxiv_1512_05607.bushOuterMeasure_simPlane_eq_zero_tfae`,
  `Papers.arxiv_1512_05607.not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero`,
  `Papers.arxiv_1512_05607.bushOuterMeasure_simPlane_eq_zero_iff_unitSquare`: equivalence between
  closed small-complement avoidance witnesses, global vanishing of $\mu_X$, local vanishing on any
  subset with nonempty interior (in particular $[0, 1] \times [1, 2]$), and non-universality.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 1, lines 66–358):
* Introduction (lines 71–139): `ContainsSimilarCopy`, `IsUniversalPosMeasure`,
  `IsUniversalFiniteCompl`, `IsZeroSequence`, `isUniversalPosMeasure_of_finite`,
  `not_isUniversalPosMeasure_of_not_isBounded`,
  `isUniversalPosMeasure_iff_isUniversalFiniteCompl_of_isBounded`,
  `forall_infinite_not_isUniversalPosMeasure_iff_zeroSequence`,
  `exists_finite_subset_lineBush_of_isCompact`.
* `\label{first}` (Proposition 1, parts (i)–(xiv)): `mem_lineBushPt_iff`, `mem_lineBush_iff`,
  `lineBush_add_smul`, `lineBush_smul_set`, `lineBush_sub_const`, `lineBush_closure_of_isOpen`,
  `bushOuterMeasure`, `bushOuterMeasureSimPlane`, `exists_isOpen_lineBush_superset_le`,
  `exists_isOpen_lineBush_superset_le_iff`, `bushOuterMeasure_anti`, `bushOuterMeasure_closure`,
  `bushOuterMeasure_add_smul`, `bushOuterMeasure_inv_smul`, `bushOuterMeasure_eq_zero_iff`,
  `tildeBushOuterMeasure`, `tildeBushOuterMeasureSimPlane`,
  `exists_isOpen_lineBush_superset_le_tilde`, `tildeBushOuterMeasure_anti`,
  `tildeBushOuterMeasure_closure`, `tildeBushOuterMeasure_add_smul`,
  `tildeBushOuterMeasure_inv_smul`, `tildeBushOuterMeasure_eq_zero_iff`.
* `\label{two}` (Theorem 2): `forall_exists_isClosed_avoiding_iff_bushOuterMeasure_eq_zero`,
  `bushOuterMeasure_simPlane_eq_zero_iff_exists_nonempty_interior`,
  `bushOuterMeasure_simPlane_eq_zero_tfae`,
  `not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero`,
  `isUniversalFiniteCompl_closure_iff`, `isUniversalPosMeasure_closure_iff`,
  `bushOuterMeasure_simPlane_eq_zero_iff_unitSquare`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1512_05607

/-! ### Similarity copy reparameterization and volume helpers -/

/-- A subset `E ⊆ ℝ` *contains a similar copy* of `S ⊆ ℝ` if there exist `a, b : ℝ` with `a ≠ 0`
such that `(fun x ↦ a * x + b) '' S ⊆ E`. -/
def ContainsSimilarCopy (E S : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ (fun x ↦ a * x + b) '' S ⊆ E

/-- Definitional unfolding of `ContainsSimilarCopy`. -/
theorem containsSimilarCopy_def (E S : Set ℝ) :
    ContainsSimilarCopy E S = (∃ a b : ℝ, a ≠ 0 ∧ (fun x ↦ a * x + b) '' S ⊆ E) := by rfl

/-- Equivalence characterization of `ContainsSimilarCopy`. -/
theorem containsSimilarCopy_iff {E S : Set ℝ} :
    ContainsSimilarCopy E S ↔ ∃ a b : ℝ, a ≠ 0 ∧ (fun x ↦ a * x + b) '' S ⊆ E := by rfl

/-- Antitonicity of `ContainsSimilarCopy` in the pattern `S`. -/
theorem ContainsSimilarCopy.mono_right {E S S' : Set ℝ} (h : ContainsSimilarCopy E S')
    (hSS' : S ⊆ S') : ContainsSimilarCopy E S := by
  rcases h with ⟨a, b, ha, hsub⟩
  exact ⟨a, b, ha, (Set.image_mono hSS').trans hsub⟩

/-- Every ambient set `E : Set ℝ` contains a similar copy of the empty pattern `∅`. -/
theorem containsSimilarCopy_empty_right (E : Set ℝ) : ContainsSimilarCopy E ∅ := by
  exact ⟨1, 0, one_ne_zero, by simp⟩

/-- Reparameterization of `ContainsSimilarCopy` using maps `x ↦ a + b * x` with `b ≠ 0`. -/
theorem containsSimilarCopy_iff_exists_add_mul {E S : Set ℝ} :
    ContainsSimilarCopy E S ↔
      ∃ a b : ℝ, b ≠ 0 ∧ (fun x ↦ a + b * x) '' S ⊆ E := by
  rw [containsSimilarCopy_iff]
  have heq : ∀ a b : ℝ, (fun x ↦ a + b * x) = (fun x ↦ b * x + a) :=
    fun a b ↦ funext fun x ↦ add_comm a (b * x)
  exact ⟨fun ⟨b, a, hb, h⟩ ↦ ⟨a, b, hb, (heq a b).symm ▸ h⟩,
    fun ⟨a, b, hb, h⟩ ↦ ⟨b, a, hb, heq a b ▸ h⟩⟩

/-- Invariance of `ContainsSimilarCopy` in the pattern under nonconstant affine maps
`x ↦ α + β * x`. -/
theorem containsSimilarCopy_affine_image_right {α β : ℝ} (hβ : β ≠ 0) (E S : Set ℝ) :
    ContainsSimilarCopy E ((fun x ↦ α + β * x) '' S) ↔
      ContainsSimilarCopy E S := by
  simp only [containsSimilarCopy_iff]
  constructor
  · rintro ⟨a, b, ha, hsub⟩
    refine ⟨a * β, a * α + b, mul_ne_zero ha hβ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hmem : a * (α + β * x) + b ∈ E := hsub ⟨α + β * x, ⟨x, hx, rfl⟩, rfl⟩
    have heq : a * β * x + (a * α + b) = a * (α + β * x) + b := by ring
    dsimp only; rwa [heq]
  · rintro ⟨a, b, ha, hsub⟩
    refine ⟨a * β⁻¹, b - a * β⁻¹ * α, mul_ne_zero ha (inv_ne_zero hβ), ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hmem : a * x + b ∈ E := hsub ⟨x, hx, rfl⟩
    have heq : a * β⁻¹ * (α + β * x) + (b - a * β⁻¹ * α) = a * x + b := by field_simp [hβ]; ring
    dsimp only; rwa [heq]

private lemma volume_real_smul (r : ℝ) (s : Set ℝ) :
    volume (r • s) = ENNReal.ofReal |r| * volume s := by simp [Module.finrank_self]

private lemma volume_real_affine (α β : ℝ) (s : Set ℝ) :
    volume ((fun y ↦ α + β * y) '' s) = ENNReal.ofReal |β| * volume s := by
  have heq : (fun y ↦ α + β * y) '' s = (α + ·) '' (β • s) := by
    ext z; simp only [mem_image, mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨β * y, ⟨y, hy, rfl⟩, hz⟩, fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, hz⟩⟩
  rw [heq, image_add_left, measure_preimage_add, volume_real_smul]

/-! ### Plane-covering carriers and linear maps -/

/-- The punctured similarity parameter plane `ℝ × (ℝ \ {0})`, representing nonconstant affine maps
`x ↦ a + b * x` with `b ≠ 0`. -/
def simPlane : Set (ℝ × ℝ) := Set.univ ×ˢ ({0}ᶜ : Set ℝ)

theorem simPlane_def : simPlane = Set.univ ×ˢ ({0}ᶜ : Set ℝ) := by rfl
@[simp, grind =] theorem mem_simPlane_iff {p : ℝ × ℝ} : p ∈ simPlane ↔ p.2 ≠ 0 := by simp [simPlane]

/-- The similarity parameter space `simPlane` is open in `ℝ × ℝ`. -/
theorem isOpen_simPlane : IsOpen simPlane := isOpen_univ.prod isOpen_compl_singleton

/-- The similarity parameter space `simPlane` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_simPlane : MeasurableSet simPlane := isOpen_simPlane.measurableSet

/-- The horizontal slice `E^b = {a ∈ ℝ | (a, b) ∈ E}` of a planar set `E ⊆ ℝ × ℝ` at height `b`. -/
def horizSlice (E : Set (ℝ × ℝ)) (b : ℝ) : Set ℝ := {a : ℝ | (a, b) ∈ E}

theorem horizSlice_def (E : Set (ℝ × ℝ)) (b : ℝ) : horizSlice E b = {a : ℝ | (a, b) ∈ E} := by rfl
@[simp, grind =]
theorem mem_horizSlice_iff {E : Set (ℝ × ℝ)} {b a : ℝ} : a ∈ horizSlice E b ↔ (a, b) ∈ E := by rfl
@[simp] theorem horizSlice_empty (b : ℝ) : horizSlice ∅ b = ∅ := by rfl
@[simp] theorem horizSlice_univ (b : ℝ) : horizSlice Set.univ b = Set.univ := by rfl

/-- Monotonicity of `horizSlice` with respect to set inclusion. -/
theorem horizSlice_mono {E₁ E₂ : Set (ℝ × ℝ)} (h : E₁ ⊆ E₂) (b : ℝ) :
    horizSlice E₁ b ⊆ horizSlice E₂ b := fun _ ha ↦ h ha

@[simp] theorem horizSlice_union (E₁ E₂ : Set (ℝ × ℝ)) (b : ℝ) :
    horizSlice (E₁ ∪ E₂) b = horizSlice E₁ b ∪ horizSlice E₂ b := by rfl
@[simp] theorem horizSlice_iUnion {ι : Sort*} (E : ι → Set (ℝ × ℝ)) (b : ℝ) :
    horizSlice (⋃ i, E i) b = ⋃ i, horizSlice (E i) b := by ext; simp
@[simp] theorem horizSlice_inter (E₁ E₂ : Set (ℝ × ℝ)) (b : ℝ) :
    horizSlice (E₁ ∩ E₂) b = horizSlice E₁ b ∩ horizSlice E₂ b := by rfl
@[simp] theorem horizSlice_compl (E : Set (ℝ × ℝ)) (b : ℝ) :
    horizSlice Eᶜ b = (horizSlice E b)ᶜ := by rfl
@[simp] theorem horizSlice_sdiff (E₁ E₂ : Set (ℝ × ℝ)) (b : ℝ) :
    horizSlice (E₁ \ E₂) b = horizSlice E₁ b \ horizSlice E₂ b := by rfl

/-- Horizontal slice of a horizontal translate `(u, 0) + E` shifts the slice by `u`. -/
theorem horizSlice_add_fst (u : ℝ) (E : Set (ℝ × ℝ)) (b : ℝ) :
    horizSlice (((u, (0 : ℝ)) + ·) '' E) b = (u + ·) '' horizSlice E b := by
  ext a
  simp only [mem_horizSlice_iff, mem_image, Prod.exists, Prod.mk_add_mk, zero_add, Prod.mk.injEq]
  exact ⟨fun ⟨x, _, hxy, ha, hb⟩ ↦ ⟨x, hb ▸ hxy, ha⟩, fun ⟨x, hx, ha⟩ ↦ ⟨x, b, hx, ha, rfl⟩⟩

/-- Every horizontal slice of an open planar set is open in `ℝ`. -/
theorem isOpen_horizSlice {E : Set (ℝ × ℝ)} (hE : IsOpen E) (b : ℝ) : IsOpen (horizSlice E b) :=
  hE.preimage (Continuous.prodMk_left b)

/-- Every horizontal slice of a measurable planar set is measurable in `ℝ`. -/
theorem measurableSet_horizSlice {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (b : ℝ) :
    MeasurableSet (horizSlice E b) := hE.preimage (Continuous.prodMk_left b).measurable

/-- Horizontal scaling `φ_δ(a, b) = (δ * a, b)` on `ℝ × ℝ`. -/
def scaleFirst (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (δ * p.1, p.2)

theorem scaleFirst_def (δ : ℝ) (p : ℝ × ℝ) : scaleFirst δ p = (δ * p.1, p.2) := by rfl
@[simp, grind =]
theorem scaleFirst_apply (δ : ℝ) (p : ℝ × ℝ) : scaleFirst δ p = (δ * p.1, p.2) := by rfl
@[simp] theorem scaleFirst_one : scaleFirst 1 = id := by ext p <;> simp

/-- Multiplicativity of horizontal scaling `scaleFirst`. -/
theorem scaleFirst_mul (δ₁ δ₂ : ℝ) (p : ℝ × ℝ) :
    scaleFirst (δ₁ * δ₂) p = scaleFirst δ₁ (scaleFirst δ₂ p) := by simp [mul_assoc]

/-- Left-inverse composition law for `scaleFirst` when `δ ≠ 0`. -/
theorem scaleFirst_inv_comp {δ : ℝ} (hδ : δ ≠ 0) : scaleFirst δ⁻¹ ∘ scaleFirst δ = id := by
  ext p
  · simp [inv_mul_cancel_left₀ hδ]
  · simp

/-- Right-inverse composition law for `scaleFirst` when `δ ≠ 0`. -/
theorem scaleFirst_comp_inv {δ : ℝ} (hδ : δ ≠ 0) : scaleFirst δ ∘ scaleFirst δ⁻¹ = id := by
  ext p
  · simp [mul_inv_cancel_left₀ hδ]
  · simp

/-- Injectivity of `scaleFirst δ` for `δ ≠ 0`. -/
theorem scaleFirst_injective {δ : ℝ} (hδ : δ ≠ 0) : Function.Injective (scaleFirst δ) :=
  Function.LeftInverse.injective (congr_fun (scaleFirst_inv_comp hδ))

/-- Continuity of `scaleFirst δ`. -/
theorem continuous_scaleFirst (δ : ℝ) : Continuous (scaleFirst δ) := by unfold scaleFirst; fun_prop

/-- `scaleFirst δ` preserves `simPlane`. -/
theorem mapsTo_scaleFirst_simPlane (δ : ℝ) : Set.MapsTo (scaleFirst δ) simPlane simPlane :=
  fun _ hp ↦ by simpa using hp

/-- For `δ ≠ 0`, `scaleFirst δ` maps `simPlane` onto itself. -/
theorem image_scaleFirst_simPlane {δ : ℝ} (hδ : δ ≠ 0) : scaleFirst δ '' simPlane = simPlane :=
  Subset.antisymm (mapsTo_scaleFirst_simPlane δ).image_subset fun p hp ↦
    ⟨scaleFirst δ⁻¹ p, mapsTo_scaleFirst_simPlane δ⁻¹ hp, congr_fun (scaleFirst_comp_inv hδ) p⟩

/-- Horizontal shear `ψ_c(a, b) = (a + b * c, b)` on `ℝ × ℝ`. -/
def shearFirst (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 * c, p.2)

theorem shearFirst_def (c : ℝ) (p : ℝ × ℝ) : shearFirst c p = (p.1 + p.2 * c, p.2) := by rfl
@[simp, grind =]
theorem shearFirst_apply (c : ℝ) (p : ℝ × ℝ) : shearFirst c p = (p.1 + p.2 * c, p.2) := by rfl
@[simp] theorem shearFirst_zero : shearFirst 0 = id := by ext p <;> simp

/-- Additivity of horizontal shears `shearFirst`. -/
theorem shearFirst_add (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    shearFirst (c₁ + c₂) p = shearFirst c₁ (shearFirst c₂ p) :=
  Prod.ext (by simp; ring) (by simp)

/-- Left-inverse composition law for `shearFirst`. -/
theorem shearFirst_neg_comp (c : ℝ) : shearFirst (-c) ∘ shearFirst c = id := by ext p <;> simp

/-- Right-inverse composition law for `shearFirst`. -/
theorem shearFirst_comp_neg (c : ℝ) : shearFirst c ∘ shearFirst (-c) = id := by ext p <;> simp

/-- Injectivity of `shearFirst c`. -/
theorem shearFirst_injective (c : ℝ) : Function.Injective (shearFirst c) :=
  Function.LeftInverse.injective (congr_fun (shearFirst_neg_comp c))

/-- `shearFirst c` preserves `simPlane`. -/
theorem mapsTo_shearFirst_simPlane (c : ℝ) : Set.MapsTo (shearFirst c) simPlane simPlane :=
  fun _ hp ↦ by simpa using hp

/-- The horizontal shear `ψ_c` packaged as a continuous linear equivalence on `ℝ × ℝ` with inverse
`ψ_{-c}`. -/
def shearFirstEquiv (c : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun := shearFirst c
  invFun := shearFirst (-c)
  map_add' p q := Prod.ext (by simp [shearFirst]; ring) (by simp [shearFirst])
  map_smul' r p := Prod.ext (by simp [shearFirst]; ring) (by simp [shearFirst])
  left_inv p := congr_fun (shearFirst_neg_comp c) p
  right_inv p := congr_fun (shearFirst_comp_neg c) p
  continuous_toFun := by unfold shearFirst; fun_prop
  continuous_invFun := by unfold shearFirst; fun_prop

@[simp] theorem shearFirstEquiv_apply (c : ℝ) (p : ℝ × ℝ) :
    shearFirstEquiv c p = (p.1 + p.2 * c, p.2) := by rfl
@[simp] theorem shearFirstEquiv_symm_apply (c : ℝ) (p : ℝ × ℝ) :
    (shearFirstEquiv c).symm p = (p.1 - p.2 * c, p.2) := by
  change (p.1 + p.2 * (-c), p.2) = (p.1 - p.2 * c, p.2); ring_nf

/-- Coercion of `shearFirstEquiv c` agrees with `shearFirst c`. -/
theorem coe_shearFirstEquiv (c : ℝ) : ⇑(shearFirstEquiv c) = shearFirst c := by rfl

/-- The inverse of `shearFirstEquiv c` is `shearFirstEquiv (-c)`. -/
theorem shearFirstEquiv_symm (c : ℝ) : (shearFirstEquiv c).symm = shearFirstEquiv (-c) := by
  ext p
  · simp [shearFirstEquiv_symm_apply, shearFirstEquiv_apply]; ring
  · simp [shearFirstEquiv_symm_apply, shearFirstEquiv_apply]

/-! ### Line bushes $L_X(z)$ and $L_X(G)$ -/

/-- The single-point line bush `L_X(z) = {(z - b * x, b) : b ∈ ℝ, x ∈ X}` through `(z, 0)`. -/
def lineBushPt (X : Set ℝ) (z : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ b : ℝ, ∃ x ∈ X, p = (z - b * x, b)}

theorem lineBushPt_def (X : Set ℝ) (z : ℝ) :
    lineBushPt X z = {p : ℝ × ℝ | ∃ b : ℝ, ∃ x ∈ X, p = (z - b * x, b)} := by rfl

/-- Membership in `lineBushPt X z`: `(a, b) ∈ L_X(z)` iff `z ∈ a + b * X`. -/
@[simp, grind =]
theorem mem_lineBushPt_iff {X : Set ℝ} {z : ℝ} {p : ℝ × ℝ} :
    p ∈ lineBushPt X z ↔ z ∈ (fun x ↦ p.1 + p.2 * x) '' X := by
  rw [lineBushPt_def, mem_ofPred_eq, mem_image]
  refine ⟨?_, fun ⟨x, hx, hzx⟩ ↦ ⟨p.2, x, hx, Prod.ext (by dsimp; linarith) rfl⟩⟩
  rintro ⟨b, x, hx, rfl⟩; exact ⟨x, hx, by ring⟩

/-- The line bush `L_X(G) = ⋃ z ∈ G, L_X(z)` associated with a pattern `X ⊆ ℝ` and target set
`G ⊆ ℝ`. -/
def lineBush (X G : Set ℝ) : Set (ℝ × ℝ) := ⋃ z ∈ G, lineBushPt X z

theorem lineBush_def (X G : Set ℝ) : lineBush X G = ⋃ z ∈ G, lineBushPt X z := by rfl

/-- Membership in `lineBush X G`: `(a, b) ∈ L_X(G)` iff `(a + b * X) ∩ G` is nonempty. -/
@[simp, grind =]
theorem mem_lineBush_iff {X G : Set ℝ} {p : ℝ × ℝ} :
    p ∈ lineBush X G ↔ ((fun x ↦ p.1 + p.2 * x) '' X ∩ G).Nonempty := by
  simp only [lineBush_def, mem_iUnion, mem_lineBushPt_iff, exists_prop]
  exact ⟨fun ⟨z, hzG, hzX⟩ ↦ ⟨z, hzX, hzG⟩, fun ⟨z, hzX, hzG⟩ ↦ ⟨z, hzG, hzX⟩⟩

/-- Preimage-union representation `L_X(G) = ⋃ x ∈ X, {(a, b) | a + b * x ∈ G}`. -/
theorem lineBush_eq_biUnion_preimage (X G : Set ℝ) :
    lineBush X G = ⋃ x ∈ X, (fun p : ℝ × ℝ ↦ p.1 + p.2 * x) ⁻¹' G := by
  ext p
  simp only [mem_lineBush_iff, Set.Nonempty, mem_inter_iff, mem_image, mem_iUnion, mem_preimage,
    exists_prop]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hzG⟩ ↦ ⟨x, hx, hzG⟩,
    fun ⟨x, hx, hxG⟩ ↦ ⟨p.1 + p.2 * x, ⟨x, hx, rfl⟩, hxG⟩⟩

@[simp] theorem lineBush_singleton_right (X : Set ℝ) (z : ℝ) : lineBush X {z} = lineBushPt X z := by
  simp [lineBush_def]
@[simp] theorem lineBush_empty_left (G : Set ℝ) : lineBush ∅ G = ∅ := by ext; simp
@[simp] theorem lineBush_empty_right (X : Set ℝ) : lineBush X ∅ = ∅ := by ext; simp

/-- Joint monotonicity of `lineBush` in `X` and `G`. -/
theorem lineBush_mono {X₁ X₂ G₁ G₂ : Set ℝ} (hX : X₁ ⊆ X₂) (hG : G₁ ⊆ G₂) :
    lineBush X₁ G₁ ⊆ lineBush X₂ G₂ :=
  fun _ hp ↦ mem_lineBush_iff.mpr ((mem_lineBush_iff.mp hp).mono
    (inter_subset_inter (image_mono hX) hG))

/-- Monotonicity of `lineBush` in the pattern `X`. -/
theorem lineBush_mono_left {X₁ X₂ : Set ℝ} (hX : X₁ ⊆ X₂) (G : Set ℝ) :
    lineBush X₁ G ⊆ lineBush X₂ G := lineBush_mono hX Subset.rfl

/-- Monotonicity of `lineBush` in the base set `G`. -/
theorem lineBush_mono_right (X : Set ℝ) {G₁ G₂ : Set ℝ} (hG : G₁ ⊆ G₂) :
    lineBush X G₁ ⊆ lineBush X G₂ := lineBush_mono Subset.rfl hG

theorem lineBush_union_left (X₁ X₂ G : Set ℝ) :
    lineBush (X₁ ∪ X₂) G = lineBush X₁ G ∪ lineBush X₂ G := by
  simp only [lineBush_eq_biUnion_preimage, biUnion_union]
theorem lineBush_union_right (X G₁ G₂ : Set ℝ) :
    lineBush X (G₁ ∪ G₂) = lineBush X G₁ ∪ lineBush X G₂ := by
  simp only [lineBush_def, biUnion_union]
theorem lineBush_iUnion_left {ι : Sort*} (X : ι → Set ℝ) (G : Set ℝ) :
    lineBush (⋃ i, X i) G = ⋃ i, lineBush (X i) G := by
  ext; simp only [lineBush_eq_biUnion_preimage, mem_iUnion, exists_prop]; aesop
theorem lineBush_iUnion_right {ι : Sort*} (X : Set ℝ) (G : ι → Set ℝ) :
    lineBush X (⋃ i, G i) = ⋃ i, lineBush X (G i) := by
  ext; simp only [lineBush_def, mem_iUnion, exists_prop]; aesop
theorem lineBush_biUnion_left {ι : Type*} (I : Set ι) (X : ι → Set ℝ) (G : Set ℝ) :
    lineBush (⋃ i ∈ I, X i) G = ⋃ i ∈ I, lineBush (X i) G := by
  ext; simp only [lineBush_eq_biUnion_preimage, mem_iUnion, exists_prop]; aesop
theorem lineBush_biUnion_right {ι : Type*} (X : Set ℝ) (I : Set ι) (G : ι → Set ℝ) :
    lineBush X (⋃ i ∈ I, G i) = ⋃ i ∈ I, lineBush X (G i) := by
  ext; simp only [lineBush_def, mem_iUnion, exists_prop]; aesop
theorem lineBush_sUnion_right (X : Set ℝ) (S : Set (Set ℝ)) :
    lineBush X (⋃₀ S) = ⋃ G ∈ S, lineBush X G := by
  rw [sUnion_eq_biUnion, lineBush_biUnion_right]
theorem lineBush_univ_of_nonempty {X : Set ℝ} (hX : X.Nonempty) :
    lineBush X Set.univ = Set.univ := by
  obtain ⟨x, hx⟩ := hX; ext p
  simp only [mem_lineBush_iff, inter_univ, mem_univ, iff_true]; exact ⟨p.1 + p.2 * x, x, hx, rfl⟩

/-- Whenever `G ⊆ ℝ` is open, `lineBush X G` is open in `ℝ × ℝ` for every pattern `X ⊆ ℝ`. -/
theorem IsOpen.lineBush {G : Set ℝ} (hG : IsOpen G) (X : Set ℝ) : IsOpen (lineBush X G) := by
  rw [lineBush_eq_biUnion_preimage]; exact isOpen_biUnion fun x _ ↦ hG.preimage (by fun_prop)

/-- Whenever `G ⊆ ℝ` is open, `lineBush X G` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_lineBush_of_isOpen {G : Set ℝ} (hG : IsOpen G) (X : Set ℝ) :
    MeasurableSet (lineBush X G) := (IsOpen.lineBush hG X).measurableSet

/-- For countable `X ⊆ ℝ` and measurable `G ⊆ ℝ`, `lineBush X G` is measurable in `ℝ × ℝ`. -/
theorem measurableSet_lineBush_of_countable {X G : Set ℝ} (hX : X.Countable)
    (hG : MeasurableSet G) : MeasurableSet (lineBush X G) := by
  rw [lineBush_eq_biUnion_preimage]
  exact MeasurableSet.biUnion hX fun x _ ↦ hG.preimage (by fun_prop)

/-- Horizontal slices of `lineBush X G` satisfy `[L_X(G)]^b = ⋃ x ∈ X, (G - b * x)`. -/
theorem horizSlice_lineBush_eq (X G : Set ℝ) (b : ℝ) :
    horizSlice (lineBush X G) b = ⋃ x ∈ X, (fun z ↦ z - b * x) '' G := by
  ext a; simp only [mem_horizSlice_iff, mem_lineBush_iff, Set.Nonempty, mem_inter_iff, mem_image,
    mem_iUnion, exists_prop]
  exact ⟨fun ⟨z, ⟨x, hx, hzx⟩, hzG⟩ ↦ ⟨x, hx, z, hzG, by linarith⟩,
    fun ⟨x, hx, z, hzG, ha⟩ ↦ ⟨z, ⟨x, hx, by linarith⟩, hzG⟩⟩

/-- At scale `b = 1`, the horizontal slice `[L_X(G)]^1` equals `G - X`. -/
theorem horizSlice_lineBush_one (X G : Set ℝ) : horizSlice (lineBush X G) 1 = G - X := by
  ext a
  simp only [horizSlice_lineBush_eq, one_mul, mem_iUnion, mem_image, exists_prop, Set.mem_sub]
  exact ⟨fun ⟨x, hx, z, hz, h⟩ ↦ ⟨z, hz, x, hx, h⟩, fun ⟨z, hz, x, hx, h⟩ ↦ ⟨x, hx, z, hz, h⟩⟩

/-- Compactness reduction for open base covers: if `K ⊆ ℝ × ℝ` is compact, `G ⊆ ℝ` is open, and
`K ⊆ L_X(G)`, then `K ⊆ L_Y(G)` for some finite subset `Y ⊆ X`. -/
theorem exists_finite_subset_lineBush_of_isCompact {X G : Set ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hG : IsOpen G) (hcov : K ⊆ lineBush X G) :
    ∃ Y ⊆ X, Y.Finite ∧ K ⊆ lineBush Y G := by
  have hcov' : K ⊆ ⋃ x ∈ X, lineBush {x} G := by
    simpa only [← lineBush_biUnion_left, biUnion_of_singleton] using hcov
  obtain ⟨Y, hYX, hYfin, hKY⟩ :=
    hK.elim_finite_subcover_image (fun x _ ↦ IsOpen.lineBush hG {x}) hcov'
  exact ⟨Y, hYX, hYfin, by simpa only [← lineBush_biUnion_left, biUnion_of_singleton] using hKY⟩

/-- Affine transformation of the base set in `lineBush`: for `β ≠ 0`,
`L_X(α + β G) = (α, 0) + β • L_X(G)`. -/
theorem lineBush_add_smul {α β : ℝ} (hβ : β ≠ 0) (X G : Set ℝ) :
    lineBush X ((fun y ↦ α + β * y) '' G) =
      (fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' lineBush X G := by
  ext ⟨a, b⟩; simp only [mem_lineBush_iff, Set.Nonempty, mem_inter_iff, mem_image, Prod.exists]
  constructor
  · rintro ⟨z, ⟨x, hx, hzx⟩, y, hy, hyz⟩
    refine ⟨β⁻¹ * (a - α), β⁻¹ * b, ⟨y, ⟨x, hx, by field_simp [hβ]; linarith⟩, hy⟩, ?_⟩
    exact Prod.ext (by dsimp; field_simp [hβ]; ring)
      (by dsimp; rw [zero_add]; exact mul_inv_cancel_left₀ hβ b)
  · rintro ⟨a', b', ⟨y, ⟨x, hx, hyx⟩, hy⟩, hp⟩
    have ha : α + β * a' = a := congr_arg Prod.fst hp
    have hb : β * b' = b := by simpa using congr_arg Prod.snd hp
    exact ⟨α + β * y, ⟨x, hx, by rw [← ha, ← hb, ← hyx]; ring⟩, y, hy, rfl⟩

/-- Translation covariance of `lineBush`: `L_X(α + G) = (α, 0) + L_X(G)`. -/
theorem lineBush_add_left (α : ℝ) (X G : Set ℝ) :
    lineBush X ((α + ·) '' G) = ((α, (0 : ℝ)) + ·) '' lineBush X G := by
  simpa [one_smul] using lineBush_add_smul one_ne_zero X G

/-- Scaling the pattern in `lineBush`: for `δ ≠ 0`, `L_{δ X}(G) = φ_δ(L_X(δ⁻¹ G))`. -/
theorem lineBush_smul_set {δ : ℝ} (hδ : δ ≠ 0) (X G : Set ℝ) :
    lineBush (δ • X) G = scaleFirst δ '' lineBush X (δ⁻¹ • G) := by
  ext ⟨a, b⟩; simp only [mem_lineBush_iff, Set.Nonempty, mem_inter_iff, mem_image, mem_smul_set,
    smul_eq_mul, Prod.exists, scaleFirst_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨z, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hzG⟩
    exact ⟨δ⁻¹ * a, b, ⟨δ⁻¹ * (a + b * (δ * x)), ⟨x, hx, by field_simp [hδ]⟩,
      ⟨a + b * (δ * x), hzG, rfl⟩⟩, mul_inv_cancel_left₀ hδ a, rfl⟩
  · rintro ⟨a', b', ⟨_, ⟨x, hx, hwx⟩, z, hzG, rfl⟩, rfl, rfl⟩
    have hz : δ * (a' + b' * x) = δ * (δ⁻¹ * z) := congr_arg (δ * ·) hwx
    rw [mul_inv_cancel_left₀ hδ] at hz
    exact ⟨z, ⟨δ * x, ⟨x, hx, rfl⟩, by linarith⟩, hzG⟩

/-- Translating the pattern in `lineBush`: `L_{X - c}(G) = ψ_c(L_X(G))`. -/
theorem lineBush_sub_const (c : ℝ) (X G : Set ℝ) :
    lineBush ((fun x ↦ x - c) '' X) G = shearFirst c '' lineBush X G := by
  ext ⟨a, b⟩; simp only [mem_lineBush_iff, Set.Nonempty, mem_inter_iff, mem_image, Prod.exists,
    shearFirst_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hzG⟩
    exact ⟨a - b * c, b, ⟨a + b * (x - c), ⟨x, hx, by ring⟩, hzG⟩, by ring, rfl⟩
  · rintro ⟨a', b', ⟨_, ⟨x, hx, rfl⟩, hzG⟩, rfl, rfl⟩
    exact ⟨a' + b' * x, ⟨x - c, ⟨x, hx, rfl⟩, by ring⟩, hzG⟩

/-- Closure invariance of `lineBush` for open base sets: `L_{\overline{X}}(G) = L_X(G)` whenever
`G` is open. -/
theorem lineBush_closure_of_isOpen {G : Set ℝ} (hG : IsOpen G) (X : Set ℝ) :
    lineBush (closure X) G = lineBush X G := by
  refine Subset.antisymm (fun p hp ↦ ?_) (lineBush_mono_left subset_closure G)
  rw [mem_lineBush_iff] at hp ⊢
  rcases hp with ⟨z, ⟨x₀, hx₀, rfl⟩, hzG⟩
  have hopen : IsOpen ((fun x : ℝ ↦ p.1 + p.2 * x) ⁻¹' G) := hG.preimage (by fun_prop)
  obtain ⟨x, hxG, hxX⟩ := mem_closure_iff.mp hx₀ _ hopen hzG
  exact ⟨p.1 + p.2 * x, ⟨x, hxX, rfl⟩, hxG⟩

/-! ### Bush outer measure $\mu_X$ -/

/-- The bush outer measure `μ_X(A) = inf {λ(G) : A ⊆ L_X(G)}` on `ℝ × ℝ`. -/
noncomputable def bushOuterMeasure (X : Set ℝ) : MeasureTheory.OuterMeasure (ℝ × ℝ) where
  measureOf A := ⨅ (G : Set ℝ) (_ : A ⊆ lineBush X G), volume G
  empty := le_antisymm
    ((iInf₂_le (f := fun (G : Set ℝ) (_ : (∅ : Set (ℝ × ℝ)) ⊆ lineBush X G) ↦ volume G)
      ∅ (empty_subset _)).trans_eq measure_empty) zero_le
  mono hA := le_iInf₂ fun G hG ↦ iInf₂_le G (hA.trans hG)
  iUnion_nat s _ := by
    set rhs := ∑' i : ℕ, ⨅ (G : Set ℝ) (_ : s i ⊆ lineBush X G), volume G
    rcases eq_top_or_lt_top rhs with hrhs | hrhs
    · exact hrhs ▸ le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
        ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
      have hex : ∀ i : ℕ, ∃ G : Set ℝ, s i ⊆ lineBush X G ∧
          volume G < (⨅ (H : Set ℝ) (_ : s i ⊆ lineBush X H), volume H) + δ i := fun i ↦ by
        have hlt_top : (⨅ (H : Set ℝ) (_ : s i ⊆ lineBush X H), volume H) < ⊤ :=
          (le_tsum (fun j ↦ ⨅ (H : Set ℝ) (_ : s j ⊆ lineBush X H), volume H) i).trans_lt hrhs
        simpa only [iInf_lt_iff, exists_prop] using ENNReal.lt_add_right hlt_top.ne (hδ_pos i).ne'
      choose G hGs hGvol using hex
      have hcov : ⋃ i, s i ⊆ lineBush X (⋃ i, G i) :=
        (iUnion_mono hGs).trans_eq (lineBush_iUnion_right X G).symm
      calc (⨅ (H : Set ℝ) (_ : ⋃ i, s i ⊆ lineBush X H), volume H)
          ≤ volume (⋃ i, G i) := iInf₂_le (⋃ i, G i) hcov
        _ ≤ ∑' i, volume (G i) := measure_iUnion_le G
        _ ≤ ∑' i, ((⨅ (H : Set ℝ) (_ : s i ⊆ lineBush X H), volume H) + δ i) :=
            tsum_le_tsum fun i ↦ (hGvol i).le
        _ = rhs + ∑' i, δ i := tsum_add
        _ ≤ rhs + ε := by gcongr

/-- Restriction of `bushOuterMeasure X` to an outer measure on `↑simPlane`. -/
noncomputable def bushOuterMeasureSimPlane (X : Set ℝ) : MeasureTheory.OuterMeasure ↑simPlane :=
  MeasureTheory.OuterMeasure.comap Subtype.val (bushOuterMeasure X)

theorem bushOuterMeasureSimPlane_def (X : Set ℝ) :
    bushOuterMeasureSimPlane X =
      MeasureTheory.OuterMeasure.comap Subtype.val (bushOuterMeasure X) := by rfl
@[simp, grind =] theorem bushOuterMeasureSimPlane_apply (X : Set ℝ) (A : Set ↑simPlane) :
    bushOuterMeasureSimPlane X A = bushOuterMeasure X (Subtype.val '' A) := by rfl

/-- Evaluation formula for `bushOuterMeasure`. -/
theorem bushOuterMeasure_apply (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    bushOuterMeasure X A = ⨅ (G : Set ℝ) (_ : A ⊆ lineBush X G), volume G := by rfl

/-- Upper bound on `bushOuterMeasure X A` from any covering set `A ⊆ lineBush X G`. -/
theorem bushOuterMeasure_le_of_subset_lineBush {X G : Set ℝ} {A : Set (ℝ × ℝ)}
    (h : A ⊆ lineBush X G) : bushOuterMeasure X A ≤ volume G := by
  rw [bushOuterMeasure_apply]; exact iInf₂_le G h

/-- `bushOuterMeasure X (lineBush X G)` is at most `volume G`. -/
theorem bushOuterMeasure_lineBush_le (X G : Set ℝ) :
    bushOuterMeasure X (lineBush X G) ≤ volume G :=
  bushOuterMeasure_le_of_subset_lineBush Subset.rfl

@[simp] theorem bushOuterMeasure_empty_left {A : Set (ℝ × ℝ)} (hA : A.Nonempty) :
    bushOuterMeasure ∅ A = ⊤ := by rw [bushOuterMeasure_apply]; simp [hA.ne_empty]

/-- Counterexample witnessing that for `X = ∅`, the singleton `{(0, 1)} ⊆ simPlane` admits no
covering set `G ⊆ ℝ` with `{(0, 1)} ⊆ L_∅(G)`. -/
theorem not_exists_lineBush_empty_superset_singleton :
    {(0, (1 : ℝ))} ⊆ simPlane ∧ ¬ ∃ G : Set ℝ, {(0, (1 : ℝ))} ⊆ lineBush ∅ G :=
  ⟨by simp, fun ⟨G, hG⟩ ↦ by simp at hG⟩

/-- Open covering approximation for `bushOuterMeasure`: if `X` is nonempty, then for every
`A ⊆ ℝ × ℝ` there exist open sets `G k ⊆ ℝ` covering `A` via `lineBush X (G k)` with
`volume (G k) ≤ bushOuterMeasure X A + 2^{-(k + 1)}`. -/
theorem exists_isOpen_lineBush_superset_le {X : Set ℝ} (hX : X.Nonempty) (A : Set (ℝ × ℝ)) :
    ∃ G : ℕ → Set ℝ, ∀ k, IsOpen (G k) ∧ A ⊆ lineBush X (G k) ∧
      volume (G k) ≤ bushOuterMeasure X A + (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  have hex : ∀ k : ℕ, ∃ U : Set ℝ, IsOpen U ∧ A ⊆ lineBush X U ∧
      volume U ≤ bushOuterMeasure X A + (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := fun k ↦ by
    rcases eq_top_or_lt_top (bushOuterMeasure X A) with htop | hlt
    · exact ⟨Set.univ, isOpen_univ,
        (subset_univ A).trans_eq (lineBush_univ_of_nonempty hX).symm, by simp [htop]⟩
    · set η : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (k + 2)
      have hη : η ≠ 0 := pow_ne_zero (k + 2) (ENNReal.inv_ne_zero.mpr (by norm_num))
      have hlt_inf := ENNReal.lt_add_right hlt.ne hη
      conv_lhs at hlt_inf => rw [bushOuterMeasure_apply]
      obtain ⟨H, hAH, hHvol⟩ := (iInf_lt_iff.mp hlt_inf).imp fun H h ↦ iInf_lt_iff.mp h
      obtain ⟨U, hHU, hUopen, hUvol⟩ := H.exists_isOpen_le_add volume hη
      refine ⟨U, hUopen, hAH.trans (lineBush_mono_right X hHU), ?_⟩
      have hη_two : η + η = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
        dsimp only [η]
        rw [pow_succ, ← mul_two, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          mul_one]
      calc volume U ≤ volume H + η := hUvol
        _ ≤ (bushOuterMeasure X A + η) + η := by gcongr
        _ = bushOuterMeasure X A + (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by rw [add_assoc, hη_two]
  choose G hG using hex; exact ⟨G, hG⟩

/-- Exact characterization of when a sequence of open bush-cover approximations exists for `X` and
`A`: such a sequence exists if and only if `X` is nonempty or `A = ∅`. -/
theorem exists_isOpen_lineBush_superset_le_iff {X : Set ℝ} {A : Set (ℝ × ℝ)} :
    (∃ G : ℕ → Set ℝ, ∀ k, IsOpen (G k) ∧ A ⊆ lineBush X (G k) ∧
      volume (G k) ≤ bushOuterMeasure X A + (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) ↔
      (X.Nonempty ∨ A = ∅) := by
  refine ⟨fun ⟨G, hG⟩ ↦ X.eq_empty_or_nonempty.elim
    (fun hX ↦ Or.inr (by have h := (hG 0).2.1; simpa [hX] using h)) Or.inl, ?_⟩
  rintro (hX | rfl)
  · exact exists_isOpen_lineBush_superset_le hX A
  · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨isOpen_empty, empty_subset _, by simp⟩⟩

/-- Antitonicity of `bushOuterMeasure` in the pattern `X`. -/
theorem bushOuterMeasure_anti {X Y : Set ℝ} (hYX : Y ⊆ X) :
    bushOuterMeasure X ≤ bushOuterMeasure Y := fun A ↦ by
  rw [bushOuterMeasure_apply, bushOuterMeasure_apply]
  exact le_iInf₂ fun G hG ↦ iInf₂_le G (hG.trans (lineBush_mono_left hYX G))

/-- Closure invariance of `bushOuterMeasure`: `μ_{\overline{X}} = μ_X` for every `X ⊆ ℝ`. -/
theorem bushOuterMeasure_closure (X : Set ℝ) :
    bushOuterMeasure (closure X) = bushOuterMeasure X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · refine le_antisymm (bushOuterMeasure_anti subset_closure) fun A ↦ ?_
    obtain ⟨G, hG⟩ := exists_isOpen_lineBush_superset_le (hX.mono subset_closure) A
    have hle : ∀ k : ℕ,
        bushOuterMeasure X A ≤ bushOuterMeasure (closure X) A + (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      intro k; obtain ⟨hGopen, hAcov, hGvol⟩ := hG k
      rw [lineBush_closure_of_isOpen hGopen] at hAcov
      exact (bushOuterMeasure_le_of_subset_lineBush hAcov).trans hGvol
    have htend : Tendsto (fun k : ℕ ↦ bushOuterMeasure (closure X) A + (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
        atTop (𝓝 (bushOuterMeasure (closure X) A + 0)) :=
      tendsto_const_nhds.add ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
    rw [add_zero] at htend; exact ge_of_tendsto' htend hle

private lemma bushOuterMeasure_add_smul_le {α β : ℝ} (hβ : β ≠ 0) (X : Set ℝ)
    (A : Set (ℝ × ℝ)) :
    bushOuterMeasure X ((fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' A) ≤
      ENNReal.ofReal |β| * bushOuterMeasure X A := by
  have hc0 : ENNReal.ofReal |β| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hβ)).ne'
  rcases eq_top_or_lt_top (bushOuterMeasure X A) with htop | _
  · rw [htop, ENNReal.mul_top hc0]; exact le_top
  · rw [bushOuterMeasure_apply X A, ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
    refine le_iInf fun G ↦ ?_
    by_cases hAG : A ⊆ lineBush X G
    · rw [iInf_pos hAG]
      have hcov : (fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' A ⊆
          lineBush X ((fun y ↦ α + β * y) '' G) :=
        (image_mono hAG).trans_eq (lineBush_add_smul hβ X G).symm
      exact (bushOuterMeasure_le_of_subset_lineBush hcov).trans_eq (volume_real_affine α β G)
    · rw [iInf_neg hAG, ENNReal.mul_top hc0]; exact le_top

/-- Affine-scaling covariance of `bushOuterMeasure`: for `β ≠ 0`,
`μ_X((α, 0) + β • A) = |β| * μ_X(A)`. -/
theorem bushOuterMeasure_add_smul {α β : ℝ} (hβ : β ≠ 0) (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    bushOuterMeasure X ((fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' A) =
      ENNReal.ofReal |β| * bushOuterMeasure X A := by
  refine le_antisymm (bushOuterMeasure_add_smul_le hβ X A) ?_
  have hcomp : ((fun p : ℝ × ℝ ↦ (-β⁻¹ * α, (0 : ℝ)) + β⁻¹ • p) ∘
      (fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p)) = id :=
    funext fun p ↦ Prod.ext (by dsimp; field_simp [hβ]; ring)
      (by dsimp; rw [zero_add, zero_add]; exact inv_mul_cancel_left₀ hβ p.2)
  have hinv_eq : A = (fun p : ℝ × ℝ ↦ (-β⁻¹ * α, (0 : ℝ)) + β⁻¹ • p) ''
      ((fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' A) := by rw [← image_comp, hcomp, image_id]
  calc ENNReal.ofReal |β| * bushOuterMeasure X A
      ≤ ENNReal.ofReal |β| * (ENNReal.ofReal |β⁻¹| *
          bushOuterMeasure X ((fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' A)) := by
        conv_lhs => rw [hinv_eq]
        gcongr; exact bushOuterMeasure_add_smul_le (inv_ne_zero hβ) X _
    _ = bushOuterMeasure X ((fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg β), abs_inv,
          mul_inv_cancel₀ (abs_ne_zero.mpr hβ), ENNReal.ofReal_one, one_mul]

/-- Horizontal translation invariance of `bushOuterMeasure`. -/
theorem bushOuterMeasure_add_fst (α : ℝ) (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    bushOuterMeasure X (((α, (0 : ℝ)) + ·) '' A) = bushOuterMeasure X A := by
  simpa [one_smul] using bushOuterMeasure_add_smul one_ne_zero X A

private lemma bushOuterMeasure_inv_smul_le {δ : ℝ} (hδ : δ ≠ 0) (X : Set ℝ)
    (A : Set (ℝ × ℝ)) :
    bushOuterMeasure (δ⁻¹ • X) A ≤
      (ENNReal.ofReal |δ|)⁻¹ * bushOuterMeasure X (scaleFirst δ '' A) := by
  have hc0 : (ENNReal.ofReal |δ|)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hctop : (ENNReal.ofReal |δ|)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (abs_pos.mpr hδ)).ne'
  rw [bushOuterMeasure_apply X (scaleFirst δ '' A), ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun G ↦ ?_
  by_cases hAG : scaleFirst δ '' A ⊆ lineBush X G
  · rw [iInf_pos hAG]
    have hcov : A ⊆ lineBush (δ⁻¹ • X) (δ⁻¹ • G) := by
      rw [lineBush_smul_set (inv_ne_zero hδ), inv_inv, smul_smul, mul_inv_cancel₀ hδ, one_smul]
      exact fun p hp ↦ ⟨scaleFirst δ p, hAG ⟨p, hp, rfl⟩, congr_fun (scaleFirst_inv_comp hδ) p⟩
    calc bushOuterMeasure (δ⁻¹ • X) A
        ≤ volume (δ⁻¹ • G) := bushOuterMeasure_le_of_subset_lineBush hcov
      _ = ENNReal.ofReal |δ⁻¹| * volume G := volume_real_smul δ⁻¹ G
      _ = (ENNReal.ofReal |δ|)⁻¹ * volume G := by
          rw [abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hδ)]
  · rw [iInf_neg hAG, ENNReal.mul_top hc0]; exact le_top

/-- Pattern-rescaling formula for `bushOuterMeasure`: for `δ ≠ 0`,
`μ_{δ⁻¹ X}(A) = |δ|⁻¹ * μ_X(φ_δ(A))`. -/
theorem bushOuterMeasure_inv_smul {δ : ℝ} (hδ : δ ≠ 0) (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    bushOuterMeasure (δ⁻¹ • X) A =
      (ENNReal.ofReal |δ|)⁻¹ * bushOuterMeasure X (scaleFirst δ '' A) := by
  refine le_antisymm (bushOuterMeasure_inv_smul_le hδ X A) ?_
  have hXeq : X = (δ⁻¹)⁻¹ • (δ⁻¹ • X) := by rw [inv_inv, smul_smul, mul_inv_cancel₀ hδ, one_smul]
  have hAeq : scaleFirst δ⁻¹ '' (scaleFirst δ '' A) = A := by
    rw [← image_comp, scaleFirst_inv_comp hδ, image_id]
  have hle := bushOuterMeasure_inv_smul_le (inv_ne_zero hδ) (δ⁻¹ • X) (scaleFirst δ '' A)
  rw [← hXeq, hAeq, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hδ), inv_inv] at hle
  have hc0 : ENNReal.ofReal |δ| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hδ)).ne'
  calc (ENNReal.ofReal |δ|)⁻¹ * bushOuterMeasure X (scaleFirst δ '' A)
      ≤ (ENNReal.ofReal |δ|)⁻¹ * (ENNReal.ofReal |δ| * bushOuterMeasure (δ⁻¹ • X) A) := by gcongr
    _ = bushOuterMeasure (δ⁻¹ • X) A := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- Pattern-translation invariance of `bushOuterMeasure` under `shearFirst`:
`μ_{X - c}(ψ_c(A)) = μ_X(A)`. -/
theorem bushOuterMeasure_sub_const (c : ℝ) (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    bushOuterMeasure ((fun x ↦ x - c) '' X) (shearFirst c '' A) = bushOuterMeasure X A := by
  simp only [bushOuterMeasure_apply, lineBush_sub_const,
    image_subset_image_iff (shearFirst_injective c)]

/-- Characterization of null sets of `bushOuterMeasure`: `μ_X(A) = 0` iff for every `ε > 0` there
exists an open set `G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` intersecting `a + b * X` for every
`(a, b) ∈ A`. -/
theorem bushOuterMeasure_eq_zero_iff {X : Set ℝ} {A : Set (ℝ × ℝ)} :
    bushOuterMeasure X A = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
        ∀ p ∈ A, ((fun x ↦ p.1 + p.2 * x) '' X ∩ G).Nonempty := by
  constructor
  · intro h0 ε hε
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    have hlt : bushOuterMeasure X A < ENNReal.ofReal (ε / 2) := h0.symm ▸ hpos
    rw [bushOuterMeasure_apply] at hlt
    obtain ⟨H, hAH, hHvol⟩ := (iInf_lt_iff.mp hlt).imp fun H h ↦ iInf_lt_iff.mp h
    obtain ⟨G, hHG, hGopen, hGvol⟩ := H.exists_isOpen_lt_add (hHvol.trans_le le_top).ne hpos.ne'
    refine ⟨G, hGopen, ?_, fun p hp ↦ mem_lineBush_iff.mp (lineBush_mono_right X hHG (hAH hp))⟩
    calc volume G < volume H + ENNReal.ofReal (ε / 2) := hGvol
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hHvol
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · intro h
    refine eq_bot_iff.mpr (le_of_forall_gt fun r hr ↦ ?_)
    set ε : ℝ := (min r 1).toReal
    have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
    have hmin_fin : min r 1 ≠ ⊤ := ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
    obtain ⟨G, _, hGvol, hGcov⟩ := h ε (ENNReal.toReal_pos hmin_pos.ne' hmin_fin)
    calc bushOuterMeasure X A
        ≤ volume G := bushOuterMeasure_le_of_subset_lineBush fun p hp ↦
            mem_lineBush_iff.mpr (hGcov p hp)
      _ < ENNReal.ofReal ε := hGvol
      _ = min r 1 := ENNReal.ofReal_toReal hmin_fin
      _ ≤ r := min_le_left r 1

/-! ### Cofinite-pattern bush outer measure $\tilde\mu_X$ -/

/-- The cofinite-pattern outer measure `μ̃_X(A) = sup {μ_{X \ K}(A) : K ⊆ X finite}` on `ℝ × ℝ`. -/
noncomputable def tildeBushOuterMeasure (X : Set ℝ) : MeasureTheory.OuterMeasure (ℝ × ℝ) :=
  ⨆ (K : Set ℝ) (_ : K ⊆ X ∧ K.Finite), bushOuterMeasure (X \ K)

/-- Restriction of `tildeBushOuterMeasure X` to an outer measure on `↑simPlane`. -/
noncomputable def tildeBushOuterMeasureSimPlane (X : Set ℝ) :
    MeasureTheory.OuterMeasure ↑simPlane :=
  MeasureTheory.OuterMeasure.comap Subtype.val (tildeBushOuterMeasure X)

theorem tildeBushOuterMeasureSimPlane_def (X : Set ℝ) :
    tildeBushOuterMeasureSimPlane X =
      MeasureTheory.OuterMeasure.comap Subtype.val (tildeBushOuterMeasure X) := by rfl
@[simp, grind =] theorem tildeBushOuterMeasureSimPlane_apply (X : Set ℝ) (A : Set ↑simPlane) :
    tildeBushOuterMeasureSimPlane X A = tildeBushOuterMeasure X (Subtype.val '' A) := by rfl

/-- Evaluation formula for `tildeBushOuterMeasure`. -/
theorem tildeBushOuterMeasure_apply (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    tildeBushOuterMeasure X A =
      ⨆ (K : Set ℝ) (_ : K ⊆ X ∧ K.Finite), bushOuterMeasure (X \ K) A := by
  simp [tildeBushOuterMeasure]

/-- Equivalent supremum over all `Finset ℝ` for `tildeBushOuterMeasure`. -/
theorem tildeBushOuterMeasure_eq_iSup_finset (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    tildeBushOuterMeasure X A = ⨆ K : Finset ℝ, bushOuterMeasure (X \ ↑K) A := by
  rw [tildeBushOuterMeasure_apply]
  refine le_antisymm (iSup₂_le fun K ⟨_, hKfin⟩ ↦ ?_) (iSup_le fun F ↦ ?_)
  · rw [← hKfin.coe_toFinset]
    exact le_iSup (fun F : Finset ℝ ↦ bushOuterMeasure (X \ ↑F) A) hKfin.toFinset
  · have hsub : X ∩ ↑F ⊆ X ∧ (X ∩ ↑F).Finite :=
      ⟨inter_subset_left, F.finite_toSet.inter_of_right X⟩
    have hdiff : X \ (X ∩ ↑F) = X \ ↑F := sdiff_self_inter
    rw [← hdiff]
    exact le_iSup₂ (f := fun (K : Set ℝ) (_ : K ⊆ X ∧ K.Finite) ↦ bushOuterMeasure (X \ K) A)
      (X ∩ ↑F) hsub

/-- `bushOuterMeasure X` is bounded above by `tildeBushOuterMeasure X`. -/
theorem bushOuterMeasure_le_tildeBushOuterMeasure (X : Set ℝ) :
    bushOuterMeasure X ≤ tildeBushOuterMeasure X := fun A ↦ by
  rw [tildeBushOuterMeasure_eq_iSup_finset]
  simpa using le_iSup (fun F : Finset ℝ ↦ bushOuterMeasure (X \ ↑F) A) ∅

/-- Open bush-cover upper bound for `tildeBushOuterMeasure` when `X` is infinite. -/
theorem exists_isOpen_lineBush_superset_le_tilde {X : Set ℝ} (hX : X.Infinite)
    (A : Set (ℝ × ℝ)) :
    ∃ G : ℕ → Set ℝ, ∀ k, IsOpen (G k) ∧ A ⊆ lineBush X (G k) ∧
      volume (G k) ≤ tildeBushOuterMeasure X A + (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  obtain ⟨G, hG⟩ := exists_isOpen_lineBush_superset_le hX.nonempty A
  refine ⟨G, fun k ↦ ?_⟩
  obtain ⟨hopen, hcov, hvol⟩ := hG k
  exact ⟨hopen, hcov, hvol.trans (by gcongr; exact bushOuterMeasure_le_tildeBushOuterMeasure X)⟩

/-- Antitonicity of `tildeBushOuterMeasure` in the pattern `X`. -/
theorem tildeBushOuterMeasure_anti {X Y : Set ℝ} (hYX : Y ⊆ X) :
    tildeBushOuterMeasure X ≤ tildeBushOuterMeasure Y := fun A ↦ by
  simp only [tildeBushOuterMeasure_eq_iSup_finset]
  exact iSup_mono fun F ↦ bushOuterMeasure_anti (sdiff_subset_sdiff_left hYX) A

private lemma closure_sdiff_subset_closure_sdiff_of_finite (X : Set ℝ) {K : Set ℝ}
    (hK : K.Finite) : closure X \ K ⊆ closure (X \ K) := by
  intro z ⟨hz_clos, hzK⟩
  rw [mem_closure_iff] at hz_clos ⊢
  intro U hU hzU
  obtain ⟨w, ⟨hwU, hwK⟩, hwX⟩ := hz_clos (U \ K) (hU.sdiff hK.isClosed) ⟨hzU, hzK⟩
  exact ⟨w, hwU, hwX, hwK⟩

/-- Closure invariance of `tildeBushOuterMeasure`: `μ̃_{\overline{X}} = μ̃_X` for every `X ⊆ ℝ`. -/
theorem tildeBushOuterMeasure_closure (X : Set ℝ) :
    tildeBushOuterMeasure (closure X) = tildeBushOuterMeasure X := by
  refine le_antisymm (tildeBushOuterMeasure_anti subset_closure) fun A ↦ ?_
  rw [tildeBushOuterMeasure_eq_iSup_finset, tildeBushOuterMeasure_eq_iSup_finset]
  refine iSup_le fun F ↦ ?_
  calc bushOuterMeasure (X \ ↑F) A
      = bushOuterMeasure (closure (X \ ↑F)) A :=
          DFunLike.congr_fun (bushOuterMeasure_closure (X \ ↑F)).symm A
    _ ≤ bushOuterMeasure (closure X \ ↑F) A :=
        bushOuterMeasure_anti (closure_sdiff_subset_closure_sdiff_of_finite X F.finite_toSet) A
    _ ≤ ⨆ K : Finset ℝ, bushOuterMeasure (closure X \ ↑K) A :=
        le_iSup (fun K : Finset ℝ ↦ bushOuterMeasure (closure X \ ↑K) A) F

/-- Affine-scaling covariance of `tildeBushOuterMeasure`: for `β ≠ 0`,
`μ̃_X((α, 0) + β • A) = |β| * μ̃_X(A)`. -/
theorem tildeBushOuterMeasure_add_smul {α β : ℝ} (hβ : β ≠ 0) (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    tildeBushOuterMeasure X ((fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' A) =
      ENNReal.ofReal |β| * tildeBushOuterMeasure X A := by
  simp only [tildeBushOuterMeasure_eq_iSup_finset, bushOuterMeasure_add_smul hβ, ENNReal.mul_iSup]

/-- Pattern-rescaling formula for `tildeBushOuterMeasure`: for `δ ≠ 0`,
`μ̃_{δ⁻¹ X}(A) = |δ|⁻¹ * μ̃_X(φ_δ(A))`. -/
theorem tildeBushOuterMeasure_inv_smul {δ : ℝ} (hδ : δ ≠ 0) (X : Set ℝ) (A : Set (ℝ × ℝ)) :
    tildeBushOuterMeasure (δ⁻¹ • X) A =
      (ENNReal.ofReal |δ|)⁻¹ * tildeBushOuterMeasure X (scaleFirst δ '' A) := by
  classical
  simp only [tildeBushOuterMeasure_eq_iSup_finset, ENNReal.mul_iSup]
  have heq : ∀ F : Finset ℝ, (δ⁻¹ • X) \ ↑F = δ⁻¹ • (X \ ↑(F.image (fun y ↦ δ * y))) := fun F ↦ by
    ext y; simp only [Set.mem_sdiff, mem_smul_set, smul_eq_mul, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hyF⟩
      refine ⟨x, ⟨hx, fun ⟨w, hwF, hwx⟩ ↦ hyF ?_⟩, rfl⟩
      have hwy : w = δ⁻¹ * x := (inv_mul_cancel_left₀ hδ w).symm.trans (congr_arg (δ⁻¹ * ·) hwx)
      rwa [← hwy]
    · rintro ⟨x, ⟨hx, hxF⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun hyF ↦ hxF ⟨δ⁻¹ * x, hyF, mul_inv_cancel_left₀ hδ x⟩⟩
  refine le_antisymm (iSup_le fun F ↦ ?_) (iSup_le fun F ↦ ?_)
  · rw [heq F, bushOuterMeasure_inv_smul hδ]
    exact le_iSup (fun K : Finset ℝ ↦
      (ENNReal.ofReal |δ|)⁻¹ * bushOuterMeasure (X \ ↑K) (scaleFirst δ '' A))
      (F.image (fun y ↦ δ * y))
  · let F' : Finset ℝ := F.image (fun x ↦ δ⁻¹ * x)
    have hF'_im : F'.image (fun y ↦ δ * y) = F := by
      ext y; simp only [F', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩; exact (mul_inv_cancel_left₀ hδ x).symm.trans hy ▸ hx
      · exact fun hy ↦ ⟨δ⁻¹ * y, ⟨y, hy, rfl⟩, mul_inv_cancel_left₀ hδ y⟩
    have hterm := heq F'; rw [hF'_im] at hterm
    rw [← bushOuterMeasure_inv_smul hδ, ← hterm]
    exact le_iSup (fun K : Finset ℝ ↦ bushOuterMeasure ((δ⁻¹ • X) \ ↑K) A) F'

/-- Null-set characterization of `tildeBushOuterMeasure` on subsets of `simPlane` when `X` is
infinite. -/
theorem tildeBushOuterMeasure_eq_zero_iff {X : Set ℝ} (hX : X.Infinite)
    {A : Set (ℝ × ℝ)} (hA : A ⊆ simPlane) :
    tildeBushOuterMeasure X A = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
        ∀ p ∈ A, ((fun x ↦ p.1 + p.2 * x) '' X ∩ G).Infinite := by
  classical
  constructor
  · intro h0 ε hε
    obtain ⟨D, hD_count, hDX, hX_clos⟩ := TopologicalSpace.exists_countable_dense_subset X
    have hD_inf : D.Infinite := fun hD_fin ↦
      hX (hD_fin.subset (hX_clos.trans_eq hD_fin.isClosed.closure_eq))
    obtain ⟨u, rfl⟩ := hD_count.exists_eq_range hD_inf.nonempty
    let K : ℕ → Set ℝ := fun k ↦ u '' {i : ℕ | i < k}
    let Xk : ℕ → Set ℝ := fun k ↦ range u \ K k
    have hXk_zero : ∀ k : ℕ, bushOuterMeasure (Xk k) A = 0 := fun k ↦ by
      have hK_fin : (K k).Finite := (Set.finite_lt_nat k).image u
      have hK_sub : K k ⊆ X := (image_subset_range u _).trans hDX
      have hsub_clos : X \ K k ⊆ closure (Xk k) := (sdiff_subset_sdiff_left hX_clos).trans
        (closure_sdiff_subset_closure_sdiff_of_finite (range u) hK_fin)
      refine le_antisymm ?_ zero_le
      calc bushOuterMeasure (Xk k) A = bushOuterMeasure (closure (Xk k)) A :=
              DFunLike.congr_fun (bushOuterMeasure_closure (Xk k)).symm A
        _ ≤ bushOuterMeasure (X \ K k) A := bushOuterMeasure_anti hsub_clos A
        _ ≤ tildeBushOuterMeasure X A := by
            rw [tildeBushOuterMeasure_apply]
            exact le_iSup₂ (f := fun (F : Set ℝ) (_ : F ⊆ X ∧ F.Finite) ↦
              bushOuterMeasure (X \ F) A) (K k) ⟨hK_sub, hK_fin⟩
        _ = 0 := h0
    have hexG : ∀ k : ℕ, ∃ Gk : Set ℝ, IsOpen Gk ∧
        volume Gk < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2) * ε) ∧
        ∀ p ∈ A, ((fun x ↦ p.1 + p.2 * x) '' Xk k ∩ Gk).Nonempty := fun k ↦
      (bushOuterMeasure_eq_zero_iff.mp (hXk_zero k)) ((2 : ℝ)⁻¹ ^ (k + 2) * ε) (by positivity)
    choose Gk hGk_open hGk_vol hGk_cov using hexG
    refine ⟨⋃ k, Gk k, isOpen_iUnion hGk_open, ?_, ?_⟩
    · have hsum_eq : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2) * ε)) =
          ENNReal.ofReal (ε / 2) := by
        have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2) * ε) =
            ((2 : ℝ≥0∞)⁻¹ ^ 2 * ENNReal.ofReal ε) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, pow_add]; ring
        simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.one_sub_inv_two, inv_inv]
        calc (2 : ℝ≥0∞)⁻¹ ^ 2 * ENNReal.ofReal ε * 2
            = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 2) * ENNReal.ofReal ε := by ring
          _ = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ε := by
              rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          _ = ENNReal.ofReal (ε / 2) := by
              rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      calc volume (⋃ k, Gk k) ≤ ∑' k, volume (Gk k) := measure_iUnion_le Gk
        _ ≤ ∑' k, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2) * ε) := tsum_le_tsum fun k ↦ (hGk_vol k).le
        _ = ENNReal.ofReal (ε / 2) := hsum_eq
        _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
    · intro p hp hfin
      have hp2 : p.2 ≠ 0 := mem_simPlane_iff.mp (hA hp)
      let fp : ℝ → ℝ := fun x ↦ p.1 + p.2 * x
      have hfp_inj : Function.Injective fp := fun x₁ x₂ h ↦
        mul_left_cancel₀ hp2 (by dsimp [fp] at h; linarith)
      let S : Set ℝ := {x ∈ range u | fp x ∈ ⋃ k, Gk k}
      have hS_im : fp '' S ⊆ fp '' X ∩ ⋃ k, Gk k := by
        rintro _ ⟨x, ⟨hxu, hxG⟩, rfl⟩; exact ⟨⟨x, hDX hxu, rfl⟩, hxG⟩
      have hS_fin : S.Finite := (hfin.subset hS_im).of_finite_image hfp_inj.injOn
      let idx : ℝ → ℕ := fun y ↦ if h : y ∈ range u then h.choose else 0
      let N : ℕ := hS_fin.toFinset.sup idx + 1
      obtain ⟨z, ⟨x, ⟨hxu, hxK⟩, rfl⟩, hzGk⟩ := hGk_cov N p hp
      have hxS : x ∈ S := ⟨hxu, mem_iUnion.mpr ⟨N, hzGk⟩⟩
      have hle : idx x ≤ hS_fin.toFinset.sup idx :=
        Finset.le_sup (f := idx) (hS_fin.mem_toFinset.mpr hxS)
      have hu_idx : u (idx x) = x := by dsimp only [idx]; split_ifs; exact hxu.choose_spec
      exact hxK ⟨idx x, Nat.lt_succ_of_le hle, hu_idx⟩
  · intro h
    rw [tildeBushOuterMeasure_apply, ENNReal.iSup_eq_zero]; intro K
    rw [ENNReal.iSup_eq_zero]; rintro ⟨_, hKfin⟩
    refine bushOuterMeasure_eq_zero_iff.mpr fun ε hε ↦ ?_
    obtain ⟨G, hGopen, hGvol, hGinf⟩ := h ε hε
    refine ⟨G, hGopen, hGvol, fun p hp ↦ ?_⟩
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : (fun x ↦ p.1 + p.2 * x) '' X ∩ G ⊆ (fun x ↦ p.1 + p.2 * x) '' K := by
      rintro z ⟨⟨x, hxX, rfl⟩, hzG⟩
      by_cases hxK : x ∈ K
      · exact ⟨x, hxK, rfl⟩
      · have hmem : p.1 + p.2 * x ∈ (fun x ↦ p.1 + p.2 * x) '' (X \ K) ∩ G :=
          ⟨⟨x, ⟨hxX, hxK⟩, rfl⟩, hzG⟩
        rw [hemp] at hmem; exact hmem.elim
    exact hGinf p hp ((hKfin.image _).subset hsub)

/-! ### Universality notions, zero-sequences, and Introduction equivalences -/

/-- A subset `X ⊆ ℝ` is *universal modulo similarities with respect to sets of positive measure* if
every Lebesgue measurable set `C ⊆ ℝ` with `0 < volume C` contains a nonconstant affine image of
`X`. -/
def IsUniversalPosMeasure (X : Set ℝ) : Prop :=
  ∀ C : Set ℝ, MeasurableSet C → 0 < volume C → ContainsSimilarCopy C X

theorem isUniversalPosMeasure_def (X : Set ℝ) : IsUniversalPosMeasure X =
    (∀ C : Set ℝ, MeasurableSet C → 0 < volume C → ContainsSimilarCopy C X) := by rfl
@[simp, grind =] theorem isUniversalPosMeasure_iff {X : Set ℝ} : IsUniversalPosMeasure X ↔
    ∀ C : Set ℝ, MeasurableSet C → 0 < volume C → ContainsSimilarCopy C X := by rfl

/-- A subset `X ⊆ ℝ` is *universal modulo similarities with respect to sets whose complement has
finite measure* if every Lebesgue measurable set `C ⊆ ℝ` with `volume Cᶜ < ⊤` contains a
nonconstant affine image of `X`. -/
def IsUniversalFiniteCompl (X : Set ℝ) : Prop :=
  ∀ C : Set ℝ, MeasurableSet C → volume Cᶜ < ⊤ → ContainsSimilarCopy C X

theorem isUniversalFiniteCompl_def (X : Set ℝ) : IsUniversalFiniteCompl X =
    (∀ C : Set ℝ, MeasurableSet C → volume Cᶜ < ⊤ → ContainsSimilarCopy C X) := by rfl
@[simp, grind =] theorem isUniversalFiniteCompl_iff {X : Set ℝ} : IsUniversalFiniteCompl X ↔
    ∀ C : Set ℝ, MeasurableSet C → volume Cᶜ < ⊤ → ContainsSimilarCopy C X := by rfl

/-- A *zero-sequence* is a strictly decreasing sequence of positive real numbers tending to `0`. -/
def IsZeroSequence (x : ℕ → ℝ) : Prop := (∀ k, 0 < x k) ∧ StrictAnti x ∧ Tendsto x atTop (𝓝 0)

theorem isZeroSequence_def (x : ℕ → ℝ) :
    IsZeroSequence x = ((∀ k, 0 < x k) ∧ StrictAnti x ∧ Tendsto x atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem isZeroSequence_iff {x : ℕ → ℝ} :
    IsZeroSequence x ↔ (∀ k, 0 < x k) ∧ StrictAnti x ∧ Tendsto x atTop (𝓝 0) := by rfl

/-- The range of any zero-sequence is infinite. -/
theorem IsZeroSequence.infinite_range {x : ℕ → ℝ} (hx : IsZeroSequence x) :
    (Set.range x).Infinite := Set.infinite_range_of_injective hx.2.1.injective

/-- The range of any zero-sequence is bounded in `ℝ`. -/
theorem IsZeroSequence.isBounded_range {x : ℕ → ℝ} (hx : IsZeroSequence x) :
    Bornology.IsBounded (Set.range x) := by
  refine (Metric.isBounded_Icc (0 : ℝ) (x 0)).subset ?_
  rintro _ ⟨k, rfl⟩; exact ⟨(hx.1 k).le, hx.2.1.antitone (Nat.zero_le k)⟩

/-- Subset monotonicity of `IsUniversalPosMeasure`. -/
theorem IsUniversalPosMeasure.mono {X Y : Set ℝ} (hX : IsUniversalPosMeasure X) (hYX : Y ⊆ X) :
    IsUniversalPosMeasure Y := fun C hC hvol ↦ (hX C hC hvol).mono_right hYX

/-- Subset monotonicity of `IsUniversalFiniteCompl`. -/
theorem IsUniversalFiniteCompl.mono {X Y : Set ℝ} (hX : IsUniversalFiniteCompl X) (hYX : Y ⊆ X) :
    IsUniversalFiniteCompl Y := fun C hC hvol ↦ (hX C hC hvol).mono_right hYX

/-- Invariance of `IsUniversalPosMeasure` under nonconstant affine maps `x ↦ α + β * x`. -/
theorem isUniversalPosMeasure_affine_image_iff {α β : ℝ} (hβ : β ≠ 0) (X : Set ℝ) :
    IsUniversalPosMeasure ((fun x ↦ α + β * x) '' X) ↔ IsUniversalPosMeasure X := by
  simp only [isUniversalPosMeasure_iff, containsSimilarCopy_affine_image_right hβ]

/-- Invariance of `IsUniversalFiniteCompl` under nonconstant affine maps `x ↦ α + β * x`. -/
theorem isUniversalFiniteCompl_affine_image_iff {α β : ℝ} (hβ : β ≠ 0) (X : Set ℝ) :
    IsUniversalFiniteCompl ((fun x ↦ α + β * x) '' X) ↔ IsUniversalFiniteCompl X := by
  simp only [isUniversalFiniteCompl_iff, containsSimilarCopy_affine_image_right hβ]

/-- Universality with respect to sets of positive measure implies universality with respect to sets
whose complement has finite measure. -/
theorem IsUniversalPosMeasure.isUniversalFiniteCompl {X : Set ℝ} (hX : IsUniversalPosMeasure X) :
    IsUniversalFiniteCompl X := by
  intro C hC hfin; refine hX C hC (pos_iff_ne_zero.mpr fun h0 ↦ ?_)
  have huniv : volume (Set.univ : Set ℝ) ≤ volume C + volume Cᶜ := measure_univ_le_add_compl C
  rw [Real.volume_univ, h0, zero_add] at huniv; exact not_top_lt (huniv.trans_lt hfin)

private lemma exists_density_closedBall {C : Set ℝ} (hC : MeasurableSet C) (hvol : 0 < volume C)
    {η : ℝ} (hη : 0 < η) :
    ∃ z₀ R : ℝ, 0 < R ∧ volume (Metric.closedBall z₀ R \ C) < ENNReal.ofReal (η * R) := by
  have hae := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) C
  have hex : ∃ z₀ : ℝ, Tendsto
      (fun r ↦ volume (C ∩ Metric.closedBall z₀ r) / volume (Metric.closedBall z₀ r))
      (𝓝[>] 0) (𝓝 1) := by
    by_contra hno; push Not at hno
    have hzero : (volume.restrict C) {x | ¬ Tendsto
        (fun r ↦ volume (C ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 1)} = 0 := ae_iff.mp hae
    have huniv : {x | ¬ Tendsto
        (fun r ↦ volume (C ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 1)} = Set.univ := eq_univ_of_forall hno
    rw [huniv, Measure.restrict_apply_univ] at hzero; exact hvol.ne' hzero
  obtain ⟨z₀, htend⟩ := hex
  set δ : ℝ := min (η / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eta : 2 * δ < η := by have := min_le_left (η / 4) (1 / 2); linarith
  have hlt1 : ENNReal.ofReal (1 - δ) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨R, hR_div, hR_pos⟩ :=
    ((htend.eventually (Ioi_mem_nhds hlt1)).and self_mem_nhdsWithin).exists
  change 0 < R at hR_pos
  have hball_vol : volume (Metric.closedBall z₀ R) = ENNReal.ofReal (2 * R) :=
    Real.volume_closedBall z₀ R
  have hball_ne0 : volume (Metric.closedBall z₀ R) ≠ 0 :=
    hball_vol ▸ (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hball_fin : volume (Metric.closedBall z₀ R) ≠ ⊤ := hball_vol ▸ ENNReal.ofReal_ne_top
  have hmul_lt : ENNReal.ofReal (1 - δ) * volume (Metric.closedBall z₀ R) <
      volume (C ∩ Metric.closedBall z₀ R) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hball_ne0) (Or.inl hball_fin)).mp hR_div
  have hinter_fin : volume (C ∩ Metric.closedBall z₀ R) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt hball_fin.lt_top).ne
  have hsdiff_fin : volume (Metric.closedBall z₀ R \ C) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hball_fin.lt_top).ne
  have hpart : volume (C ∩ Metric.closedBall z₀ R) + volume (Metric.closedBall z₀ R \ C) =
      volume (Metric.closedBall z₀ R) := by
    rw [inter_comm]; exact measure_inter_add_sdiff (Metric.closedBall z₀ R) hC
  have hpart_real : (volume (C ∩ Metric.closedBall z₀ R)).toReal +
      (volume (Metric.closedBall z₀ R \ C)).toReal = 2 * R := by
    have h1 := congr_arg ENNReal.toReal hpart
    rwa [ENNReal.toReal_add hinter_fin hsdiff_fin, hball_vol,
      ENNReal.toReal_ofReal (by linarith)] at h1
  have hinter_real : (1 - δ) * (2 * R) < (volume (C ∩ Metric.closedBall z₀ R)).toReal := by
    rw [hball_vol, ← ENNReal.ofReal_mul (by linarith)] at hmul_lt
    have h2 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hinter_fin).mpr hmul_lt
    rwa [ENNReal.toReal_ofReal (by nlinarith)] at h2
  refine ⟨z₀, R, hR_pos, ?_⟩; rw [← ENNReal.ofReal_toReal hsdiff_fin]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)

/-- Every finite subset `X ⊆ ℝ` is universal with respect to sets of positive Lebesgue measure. -/
theorem isUniversalPosMeasure_of_finite {X : Set ℝ} (hX : X.Finite) :
    IsUniversalPosMeasure X := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact fun C _ _ ↦ containsSimilarCopy_empty_right C
  · intro C hC hvol
    let F : Finset ℝ := hX.toFinset
    have hFne : F.Nonempty := hX.toFinset_nonempty.mpr hXne
    have hk_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
    obtain ⟨z₀, R, hR_pos, hR_sdiff⟩ :=
      exists_density_closedBall hC hvol (show 0 < 1 / (2 * (F.card : ℝ)) by positivity)
    let M : ℝ := F.sup' hFne (fun x ↦ |x|) + 1
    have hM_pos : 0 < M := by
      have := le_trans (abs_nonneg hFne.choose) (Finset.le_sup' (fun x ↦ |x|) hFne.choose_spec)
      dsimp [M]; linarith
    let b : ℝ := R / (2 * M)
    have hb_pos : 0 < b := by positivity
    let J : Set ℝ := Metric.closedBall z₀ (R / 2)
    let B : ℝ → Set ℝ := fun x ↦ {a ∈ J | a + b * x ∉ C}
    have hBx_le : ∀ x ∈ F, volume (B x) ≤ ENNReal.ofReal (R / (2 * F.card)) := fun x hxF ↦ by
      have hx_le : |x| ≤ M := by have := Finset.le_sup' (fun y ↦ |y|) hxF; dsimp [M]; linarith
      have hbx : |b * x| ≤ R / 2 := by
        rw [abs_mul, abs_of_pos hb_pos]
        exact (mul_le_mul_of_nonneg_left hx_le hb_pos.le).trans_eq
          (by dsimp [b]; field_simp [hM_pos.ne'])
      have hsub : B x ⊆ (fun a ↦ a + b * x) ⁻¹' (Metric.closedBall z₀ R \ C) := by
        rintro a ⟨haJ, haC⟩; rw [Metric.mem_closedBall, Real.dist_eq] at haJ
        refine ⟨?_, haC⟩; rw [Metric.mem_closedBall, Real.dist_eq]
        calc |a + b * x - z₀| = |(a - z₀) + b * x| := by ring_nf
          _ ≤ |a - z₀| + |b * x| := abs_add_le _ _
          _ ≤ R := by linarith
      calc volume (B x)
          ≤ volume ((fun a ↦ a + b * x) ⁻¹' (Metric.closedBall z₀ R \ C)) := measure_mono hsub
        _ = volume (Metric.closedBall z₀ R \ C) := measure_preimage_add_right volume (b * x) _
        _ ≤ ENNReal.ofReal (1 / (2 * (F.card : ℝ)) * R) := hR_sdiff.le
        _ = ENNReal.ofReal (R / (2 * F.card)) := by ring_nf
    have hunion_lt : volume (⋃ x ∈ F, B x) < volume J := by
      calc volume (⋃ x ∈ F, B x) ≤ ∑ x ∈ F, volume (B x) := measure_biUnion_finset_le F B
        _ ≤ ∑ _x ∈ F, ENNReal.ofReal (R / (2 * F.card)) := Finset.sum_le_sum hBx_le
        _ = F.card • ENNReal.ofReal (R / (2 * F.card)) := Finset.sum_const _
        _ = ENNReal.ofReal (R / 2) := by
            rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)]
            congr 1; field_simp [hk_pos.ne']
        _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (half_lt_self hR_pos)
        _ = volume J := by rw [Real.volume_closedBall]; ring_nf
    have hgood_ne : (J \ ⋃ x ∈ F, B x).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      exact (measure_mono hemp).not_gt hunion_lt
    obtain ⟨a, haJ, ha_notB⟩ := hgood_ne
    rw [containsSimilarCopy_iff_exists_add_mul]; refine ⟨a, b, hb_pos.ne', ?_⟩
    rintro _ ⟨x, hxX, rfl⟩; by_contra hnotC
    exact ha_notB (mem_biUnion (hX.mem_toFinset.mpr hxX) ⟨haJ, hnotC⟩)

/-- No unbounded subset `X ⊆ ℝ` is universal with respect to sets of positive measure. -/
theorem not_isUniversalPosMeasure_of_not_isBounded {X : Set ℝ} (hX : ¬ Bornology.IsBounded X) :
    ¬ IsUniversalPosMeasure X := by
  intro huniv
  obtain ⟨a, b, ha, hsub⟩ := huniv (Set.Icc 0 1) measurableSet_Icc (by simp [Real.volume_Icc])
  apply hX; rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨(1 + |b|) / |a|, fun x hx ↦ ?_⟩
  have hmem : a * x + b ∈ Set.Icc (0 : ℝ) 1 := hsub ⟨x, hx, rfl⟩
  have habs_le : |a * x + b| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hax : |a| * |x| ≤ 1 + |b| := calc
    |a| * |x| = |(a * x + b) - b| := by rw [← abs_mul]; ring_nf
    _ ≤ |a * x + b| + |b| := abs_sub _ _
    _ ≤ 1 + |b| := by gcongr
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (le_div_iff₀' (abs_pos.mpr ha)).mpr hax

/-- For bounded subsets `X ⊆ ℝ`, universality with respect to sets of positive measure is
equivalent to universality with respect to sets whose complement has finite measure. -/
theorem isUniversalPosMeasure_iff_isUniversalFiniteCompl_of_isBounded {X : Set ℝ}
    (hX : Bornology.IsBounded X) :
    IsUniversalPosMeasure X ↔ IsUniversalFiniteCompl X := by
  refine ⟨IsUniversalPosMeasure.isUniversalFiniteCompl, fun hfin_univ C hC hvol ↦ ?_⟩
  by_contra havoid
  have hex : ∀ n : ℕ, ∃ z R : ℝ, 0 < R ∧ volume (Metric.closedBall z R \ C) <
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1)) * R) := fun n ↦
    exists_density_closedBall hC hvol (by positivity)
  choose z R hR_pos hR_sdiff using hex
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / R n
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ div_pos (by positivity) (hR_pos n)
  let fn : ℕ → ℝ → ℝ := fun n y ↦ -(s n * z n) + s n * y
  let Cn : ℕ → Set ℝ := fun n ↦ fn n '' C
  let Gn : ℕ → Set ℝ := fun n ↦ Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) \ Cn n
  have hCn_meas : ∀ n : ℕ, MeasurableSet (Cn n) := fun n ↦ by
    have heq : Cn n = (fun w ↦ (s n)⁻¹ * w + z n) ⁻¹' C := by
      ext w; simp only [Cn, fn, mem_image, mem_preimage]
      refine ⟨?_, fun hw ↦ ⟨(s n)⁻¹ * w + z n, hw, by field_simp [(hs_pos n).ne']; ring⟩⟩
      rintro ⟨y, hy, rfl⟩
      have h : (s n)⁻¹ * (-(s n * z n) + s n * y) + z n = y := by
        field_simp [(hs_pos n).ne']; ring
      rwa [h]
    exact heq ▸ hC.preimage (Continuous.measurable (by fun_prop))
  have hGn_sub : ∀ n : ℕ, Gn n ⊆ fn n '' (Metric.closedBall (z n) (R n) \ C) := by
    intro n w ⟨hw_ball, hw_notCn⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hw_ball
    refine ⟨(s n)⁻¹ * w + z n, ⟨?_, fun hmemC ↦ hw_notCn ⟨_, hmemC, ?_⟩⟩, ?_⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_right, abs_mul,
        abs_of_pos (inv_pos.mpr (hs_pos n))]
      exact (mul_le_mul_of_nonneg_left hw_ball (inv_nonneg.mpr (hs_pos n).le)).trans_eq
        (by dsimp [s]; field_simp [(hR_pos n).ne'])
    · dsimp [fn]; field_simp [(hs_pos n).ne']; ring
    · dsimp [fn]; field_simp [(hs_pos n).ne']; ring
  have hGn_vol : ∀ n : ℕ, volume (Gn n) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun n ↦ by
    calc volume (Gn n)
        ≤ volume (fn n '' (Metric.closedBall (z n) (R n) \ C)) := measure_mono (hGn_sub n)
      _ = ENNReal.ofReal |s n| * volume (Metric.closedBall (z n) (R n) \ C) :=
          volume_real_affine (-(s n * z n)) (s n) _
      _ ≤ ENNReal.ofReal (s n) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1)) * R n) := by
          rw [abs_of_pos (hs_pos n)]; gcongr; exact (hR_sdiff n).le
      _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
          rw [← ENNReal.ofReal_mul (hs_pos n).le]
          have hprod : s n * ((2 : ℝ)⁻¹ ^ (n + 1) / ((n : ℝ) + 1) * R n) =
              (2 : ℝ)⁻¹ ^ (n + 1) := by
            dsimp [s]; have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn1, (hR_pos n).ne']
          rw [hprod, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]
  let G : Set ℝ := ⋃ n, Gn n
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iUnion fun n ↦ measurableSet_closedBall.diff (hCn_meas n)
  have hG_fin : volume G < ⊤ := calc
    volume G ≤ ∑' n, volume (Gn n) := measure_iUnion_le Gn
    _ ≤ ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := tsum_le_tsum hGn_vol
    _ = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by simp_rw [pow_succ', ENNReal.tsum_mul_left]
    _ = 1 := by
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    _ < ⊤ := ENNReal.one_lt_top
  obtain ⟨a, b, ha, hsubD⟩ :=
    hfin_univ Gᶜ hG_meas.compl (by simpa only [compl_compl] using hG_fin)
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hX
  obtain ⟨n, hn⟩ := exists_nat_gt (|a| * |M₀| + |b|)
  have him_ball : (fun x ↦ a * x + b) '' X ⊆ Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) := by
    rintro _ ⟨x, hxX, rfl⟩
    have hxM : |x| ≤ |M₀| := (by simpa [Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs] using hM₀ hxX : |x| ≤ M₀).trans (le_abs_self M₀)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    calc |a * x + b| ≤ |a| * |x| + |b| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |a| * |M₀| + |b| := by gcongr
      _ ≤ (n : ℝ) + 1 := by linarith
  have him_Cn : (fun x ↦ a * x + b) '' X ⊆ Cn n := fun w hw ↦ by
    by_contra hw_notCn; exact hsubD hw (mem_iUnion.mpr ⟨n, him_ball hw, hw_notCn⟩)
  apply havoid
  refine ⟨(s n)⁻¹ * a, (s n)⁻¹ * b + z n, mul_ne_zero (inv_ne_zero (hs_pos n).ne') ha, ?_⟩
  rintro _ ⟨x, hxX, rfl⟩; obtain ⟨y, hyC, hy_eq⟩ := him_Cn ⟨x, hxX, rfl⟩
  have hyeq' : (s n)⁻¹ * a * x + ((s n)⁻¹ * b + z n) = y := by
    dsimp [fn] at hy_eq; have hmul := congr_arg ((s n)⁻¹ * ·) hy_eq
    field_simp [(hs_pos n).ne'] at hmul ⊢; linarith
  dsimp only; rwa [hyeq']

private lemma exists_zeroSequence_in_pos_of_mem_closure {S : Set ℝ}
    (hpos : S ⊆ Set.Ioi 0) (h0 : (0 : ℝ) ∈ closure S) :
    ∃ u : ℕ → ℝ, IsZeroSequence u ∧ Set.range u ⊆ S := by
  classical
  have hstep : ∀ δ : ℝ, 0 < δ → ∃ y ∈ S, y < δ := fun δ hδ ↦ by
    obtain ⟨y, hyIoo, hyS⟩ := mem_closure_iff.mp h0 (Set.Ioo (-δ) δ) isOpen_Ioo ⟨by linarith, hδ⟩
    exact ⟨y, hyS, hyIoo.2⟩
  let next : ℝ → ℝ := fun δ ↦ if h : 0 < δ then (hstep δ h).choose else 1
  have hnext : ∀ {δ : ℝ}, 0 < δ → next δ ∈ S ∧ next δ < δ := fun {δ} hδ ↦ by
    dsimp only [next]; split_ifs; exact (hstep δ hδ).choose_spec
  let u : ℕ → ℝ := Nat.rec (next 1) fun k prev ↦ next (min prev (1 / ((k : ℝ) + 1)))
  have hu_mem : ∀ k : ℕ, u k ∈ S := fun k ↦ by
    induction k with
    | zero => exact (hnext zero_lt_one).1
    | succ k ih => exact (hnext (lt_min (hpos ih) (by positivity))).1
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ hpos (hu_mem k)
  have hu_succ : ∀ k : ℕ, u (k + 1) < min (u k) (1 / ((k : ℝ) + 1)) :=
    fun k ↦ (hnext (lt_min (hu_pos k) (by positivity))).2
  refine ⟨u, ⟨hu_pos, strictAnti_nat_of_succ_lt fun k ↦ (hu_succ k).trans_le (min_le_left _ _),
    ?_⟩, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (hu_pos (k + 1)).le) (fun k ↦ (hu_succ k).le.trans (min_le_right _ _))
  · rintro _ ⟨k, rfl⟩; exact hu_mem k

/-- Every bounded infinite subset `X ⊆ ℝ` has a nonconstant affine image containing the range of a
zero-sequence. -/
theorem exists_zeroSequence_subset_affine_image_of_isBounded_of_infinite {X : Set ℝ}
    (hbd : Bornology.IsBounded X) (hX : X.Infinite) :
    ∃ (α β : ℝ) (u : ℕ → ℝ), β ≠ 0 ∧ IsZeroSequence u ∧
      Set.range u ⊆ (fun x ↦ α + β * x) '' X := by
  obtain ⟨x₀, _, hx₀_acc⟩ :=
    hX.exists_accPt_of_subset_isCompact hbd.isCompact_closure subset_closure
  rw [accPt_iff_nhds] at hx₀_acc
  have hunion : X \ {x₀} = (X ∩ Set.Ioi x₀) ∪ (X ∩ Set.Iio x₀) := by
    ext x; simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨hx, hne⟩ ↦ (lt_or_gt_of_ne hne).symm.imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim (fun ⟨hx, hgt⟩ ↦ ⟨hx, hgt.ne'⟩) (fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.ne⟩)⟩
  have hclos_union : x₀ ∈ closure (X ∩ Set.Ioi x₀) ∨ x₀ ∈ closure (X ∩ Set.Iio x₀) := by
    rw [← mem_union, ← closure_union, ← hunion, mem_closure_iff]; intro U hU hxU
    obtain ⟨y, ⟨hyU, hyX⟩, hyne⟩ := hx₀_acc U (hU.mem_nhds hxU); exact ⟨y, hyU, hyX, hyne⟩
  have hbranch : ∀ (α β : ℝ) (T : Set ℝ), β ≠ 0 → T ⊆ X →
      (∀ x ∈ T, 0 < α + β * x) → α + β * x₀ = 0 → x₀ ∈ closure T →
      ∃ u : ℕ → ℝ, IsZeroSequence u ∧ Set.range u ⊆ (fun x ↦ α + β * x) '' X := by
    intro α β T _ hTX hTpos h0eq hx₀T
    let S : Set ℝ := (fun x ↦ α + β * x) '' T
    have hS_pos : S ⊆ Set.Ioi 0 := by rintro _ ⟨x, hx, rfl⟩; exact hTpos x hx
    have h0_clos : (0 : ℝ) ∈ closure S := by
      rw [mem_closure_iff]; intro V hV h0V
      have hopen : IsOpen ((fun x ↦ α + β * x) ⁻¹' V) := hV.preimage (by fun_prop)
      obtain ⟨x, hxV, hxT⟩ := mem_closure_iff.mp hx₀T _ hopen (by simpa [h0eq] using h0V)
      exact ⟨α + β * x, hxV, x, hxT, rfl⟩
    obtain ⟨u, hu_zero, hu_sub⟩ := exists_zeroSequence_in_pos_of_mem_closure hS_pos h0_clos
    exact ⟨u, hu_zero, hu_sub.trans (image_mono hTX)⟩
  rcases hclos_union with hright | hleft
  · obtain ⟨u, hu_zero, hu_sub⟩ := hbranch (-x₀) 1 (X ∩ Set.Ioi x₀) one_ne_zero inter_subset_left
      (fun x ⟨_, hx⟩ ↦ by simp only [mem_Ioi] at hx; linarith) (by ring) hright
    exact ⟨-x₀, 1, u, one_ne_zero, hu_zero, hu_sub⟩
  · obtain ⟨u, hu_zero, hu_sub⟩ := hbranch x₀ (-1) (X ∩ Set.Iio x₀) (by norm_num) inter_subset_left
      (fun x ⟨_, hx⟩ ↦ by simp only [mem_Iio] at hx; linarith) (by ring) hleft
    exact ⟨x₀, -1, u, by norm_num, hu_zero, hu_sub⟩

/-- Reduction of the Erdős similarity problem to zero-sequences: every infinite subset of `ℝ` is
non-universal with respect to sets of positive measure if and only if the range of every
zero-sequence is non-universal. -/
theorem forall_infinite_not_isUniversalPosMeasure_iff_zeroSequence :
    (∀ X : Set ℝ, X.Infinite → ¬ IsUniversalPosMeasure X) ↔
      (∀ u : ℕ → ℝ, IsZeroSequence u → ¬ IsUniversalPosMeasure (Set.range u)) := by
  refine ⟨fun h u hu ↦ h (Set.range u) hu.infinite_range, fun h X hX ↦ ?_⟩
  by_cases hbd : Bornology.IsBounded X
  · obtain ⟨α, β, u, hβ, hu_zero, hu_sub⟩ :=
      exists_zeroSequence_subset_affine_image_of_isBounded_of_infinite hbd hX
    exact fun huniv ↦ h u hu_zero (((isUniversalPosMeasure_affine_image_iff hβ X).mpr huniv).mono
      hu_sub)
  · exact not_isUniversalPosMeasure_of_not_isBounded hbd

/-! ### Plane-covering characterizations of non-universality and closure bridges -/

@[simp] theorem bushOuterMeasure_forall_subset_simPlane_eq_zero_iff {X : Set ℝ} :
    (∀ A ⊆ simPlane, bushOuterMeasure X A = 0) ↔ bushOuterMeasure X simPlane = 0 :=
  ⟨fun h ↦ h simPlane Subset.rfl, fun h _ hA ↦ measure_mono_null hA h⟩

/-- Equivalence between arbitrary-small-complement closed avoidance witnesses and vanishing of
`bushOuterMeasure X` on `simPlane`. -/
theorem forall_exists_isClosed_avoiding_iff_bushOuterMeasure_eq_zero (X : Set ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ C : Set ℝ, IsClosed C ∧ volume Cᶜ < ENNReal.ofReal ε ∧
      ¬ ContainsSimilarCopy C X) ↔
      ∀ A ⊆ simPlane, bushOuterMeasure X A = 0 := by
  rw [bushOuterMeasure_forall_subset_simPlane_eq_zero_iff, bushOuterMeasure_eq_zero_iff]
  constructor
  · intro h ε hε; obtain ⟨C, hC_closed, hC_vol, havoid⟩ := h ε hε
    refine ⟨Cᶜ, hC_closed.isOpen_compl, hC_vol, fun p hp ↦ ?_⟩
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    apply havoid; rw [containsSimilarCopy_iff_exists_add_mul]
    refine ⟨p.1, p.2, mem_simPlane_iff.mp hp, fun z hz ↦ ?_⟩
    by_contra hzC; have hmem : z ∈ (fun x ↦ p.1 + p.2 * x) '' X ∩ Cᶜ := ⟨hz, hzC⟩
    rw [hemp] at hmem; exact hmem
  · intro h ε hε; obtain ⟨G, hG_open, hG_vol, hG_cov⟩ := h ε hε
    refine ⟨Gᶜ, hG_open.isClosed_compl, by simpa only [compl_compl] using hG_vol, ?_⟩
    rw [containsSimilarCopy_iff_exists_add_mul]; rintro ⟨a, b, hb, hsub⟩
    obtain ⟨z, hzX, hzG⟩ := hG_cov (a, b) (mem_simPlane_iff.mpr hb); exact hsub hzX hzG

/-- Local-to-global vanishing of `bushOuterMeasure`: `μ_X` vanishes identically on `simPlane` if
and only if `μ_X(U) = 0` for some `U ⊆ simPlane` with nonempty interior. -/
theorem bushOuterMeasure_simPlane_eq_zero_iff_exists_nonempty_interior (X : Set ℝ) :
    bushOuterMeasure X simPlane = 0 ↔
      ∃ U : Set (ℝ × ℝ), U ⊆ simPlane ∧ (interior U).Nonempty ∧ bushOuterMeasure X U = 0 := by
  constructor
  · intro h0; refine ⟨simPlane, Subset.rfl, ⟨(0, 1), ?_⟩, h0⟩
    rw [isOpen_simPlane.interior_eq]; simp
  · rintro ⟨U, hU_sub, ⟨p₀, hp₀⟩, hU0⟩
    have hp₀2 : p₀.2 ≠ 0 := mem_simPlane_iff.mp (hU_sub (interior_subset hp₀))
    refine measure_null_of_locally_null simPlane fun q hq ↦ ?_
    have hq2 : q.2 ≠ 0 := mem_simPlane_iff.mp hq
    let β : ℝ := q.2 / p₀.2
    have hβ : β ≠ 0 := div_ne_zero hq2 hp₀2
    let α : ℝ := q.1 - β * p₀.1
    let F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := fun p ↦ (α, (0 : ℝ)) + β • p
        invFun := fun r ↦ β⁻¹ • (r - (α, (0 : ℝ)))
        left_inv := fun p ↦ Prod.ext (by dsimp; field_simp [hβ]; ring)
          (by dsimp; field_simp [hβ]; ring)
        right_inv := fun r ↦ Prod.ext (by dsimp; field_simp [hβ]; ring)
          (by dsimp; field_simp [hβ]; ring)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hFq : F p₀ = q := Prod.ext (by dsimp [F, α]; ring)
      (by dsimp [F, β]; rw [zero_add]; exact div_mul_cancel₀ q.2 hp₀2)
    have hopen : IsOpen (F '' interior U) := F.isOpenMap _ isOpen_interior
    have hnhds : F '' U ∈ 𝓝 q :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨p₀, hp₀, hFq⟩) (image_mono interior_subset)
    refine ⟨F '' U, nhdsWithin_le_nhds hnhds, ?_⟩
    change bushOuterMeasure X ((fun p : ℝ × ℝ ↦ (α, (0 : ℝ)) + β • p) '' U) = 0
    rw [bushOuterMeasure_add_smul hβ X U, hU0, mul_zero]

/-- Three-way equivalence (`List.TFAE`) between (1) closed avoidance witnesses of arbitrarily small
complement measure, (2) identical vanishing of `bushOuterMeasure X` on subsets of `simPlane`, and
(3) vanishing of `bushOuterMeasure X` on a single subset `U ⊆ simPlane` with nonempty interior. -/
theorem bushOuterMeasure_simPlane_eq_zero_tfae (X : Set ℝ) :
    List.TFAE
      [∀ ε : ℝ, 0 < ε → ∃ C : Set ℝ, IsClosed C ∧ volume Cᶜ < ENNReal.ofReal ε ∧
          ¬ ContainsSimilarCopy C X,
       ∀ A ⊆ simPlane, bushOuterMeasure X A = 0,
       ∃ U : Set (ℝ × ℝ), U ⊆ simPlane ∧ (interior U).Nonempty ∧ bushOuterMeasure X U = 0] := by
  tfae_have 1 ↔ 2 := forall_exists_isClosed_avoiding_iff_bushOuterMeasure_eq_zero X
  tfae_have 2 ↔ 3 := by
    rw [bushOuterMeasure_forall_subset_simPlane_eq_zero_iff]
    exact bushOuterMeasure_simPlane_eq_zero_iff_exists_nonempty_interior X
  tfae_finish

/-- Non-universality with respect to sets of finite-measure complement is equivalent to
`bushOuterMeasure X simPlane = 0`. -/
theorem not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero (X : Set ℝ) :
    ¬ IsUniversalFiniteCompl X ↔ bushOuterMeasure X simPlane = 0 := by
  rw [← bushOuterMeasure_forall_subset_simPlane_eq_zero_iff,
    ← forall_exists_isClosed_avoiding_iff_bushOuterMeasure_eq_zero]
  constructor
  · intro hnot ε hε
    rw [isUniversalFiniteCompl_iff] at hnot; push Not at hnot
    obtain ⟨C₀, _, hfin, havoid⟩ := hnot
    obtain ⟨G₀, hC₀G₀, hG₀_open, hG₀_lt⟩ := C₀ᶜ.exists_isOpen_lt_add hfin.ne one_ne_zero
    have hG₀_fin : volume G₀ < ⊤ := hG₀_lt.trans_le le_top
    let F : Set ℝ := G₀ᶜ
    have hFC₀ : F ⊆ C₀ := compl_subset_comm.mp hC₀G₀
    let M : ℝ := (volume G₀).toReal + 1
    have hM_pos : 0 < M := by have := @ENNReal.toReal_nonneg (volume G₀); linarith
    let δ : ℝ := ε / (2 * M)
    have hδ_pos : 0 < δ := by positivity
    let C : Set ℝ := δ • F
    have hC_closed : IsClosed C :=
      (Homeomorph.mulLeft₀ δ hδ_pos.ne').isClosed_image.mpr hG₀_open.isClosed_compl
    have hC_compl : Cᶜ = δ • G₀ := by
      ext y; simp only [C, F, mem_compl_iff, mem_smul_set, smul_eq_mul]
      constructor
      · intro hy; refine ⟨δ⁻¹ * y, ?_, mul_inv_cancel_left₀ hδ_pos.ne' y⟩
        by_contra hnotG₀; exact hy ⟨δ⁻¹ * y, hnotG₀, mul_inv_cancel_left₀ hδ_pos.ne' y⟩
      · rintro ⟨x, hxG₀, rfl⟩ ⟨x', hx'nG₀, hxx'⟩
        exact hx'nG₀ (mul_left_cancel₀ hδ_pos.ne' hxx' ▸ hxG₀)
    have hC_vol : volume Cᶜ < ENNReal.ofReal ε := by
      rw [hC_compl, volume_real_smul, abs_of_pos hδ_pos, ← ENNReal.ofReal_toReal hG₀_fin.ne,
        ← ENNReal.ofReal_mul hδ_pos.le]
      refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
      have hle : δ * (volume G₀).toReal ≤ δ * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hδ_pos.le
      have heq : δ * M = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
      linarith
    refine ⟨C, hC_closed, hC_vol, fun ⟨a, b, ha, hsub⟩ ↦ havoid ?_⟩
    refine ⟨δ⁻¹ * a, δ⁻¹ * b, mul_ne_zero (inv_ne_zero hδ_pos.ne') ha, ?_⟩
    rintro _ ⟨x, hxX, rfl⟩; obtain ⟨w, hwF, hw_eq⟩ := hsub ⟨x, hxX, rfl⟩
    have hwx : δ⁻¹ * a * x + δ⁻¹ * b = w := by
      have h1 := congr_arg (δ⁻¹ * ·) hw_eq; dsimp at h1; field_simp [hδ_pos.ne'] at h1 ⊢; linarith
    dsimp only; exact hFC₀ (hwx.symm ▸ hwF)
  · intro h hall; obtain ⟨C, hC_closed, hC_vol, havoid⟩ := h 1 zero_lt_one
    exact havoid (hall C hC_closed.measurableSet (hC_vol.trans_le le_top))

/-- Closure invariance of `IsUniversalFiniteCompl`. -/
theorem isUniversalFiniteCompl_closure_iff (X : Set ℝ) :
    IsUniversalFiniteCompl (closure X) ↔ IsUniversalFiniteCompl X := by
  rw [← not_iff_not, not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero,
    not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero, bushOuterMeasure_closure]

/-- Closure invariance of `IsUniversalPosMeasure`. -/
theorem isUniversalPosMeasure_closure_iff (X : Set ℝ) :
    IsUniversalPosMeasure (closure X) ↔ IsUniversalPosMeasure X := by
  by_cases hbd : Bornology.IsBounded X
  · rw [isUniversalPosMeasure_iff_isUniversalFiniteCompl_of_isBounded hbd.closure,
      isUniversalPosMeasure_iff_isUniversalFiniteCompl_of_isBounded hbd,
      isUniversalFiniteCompl_closure_iff]
  · have hbd' : ¬ Bornology.IsBounded (closure X) := fun hc ↦ hbd (hc.subset subset_closure)
    exact iff_of_false (not_isUniversalPosMeasure_of_not_isBounded hbd')
      (not_isUniversalPosMeasure_of_not_isBounded hbd)

/-- Localization to `[0, 1] × [1, 2]`: `bushOuterMeasure X simPlane = 0` iff
`bushOuterMeasure X ([0, 1] × [1, 2]) = 0`. -/
theorem bushOuterMeasure_simPlane_eq_zero_iff_unitSquare (X : Set ℝ) :
    bushOuterMeasure X simPlane = 0 ↔
      bushOuterMeasure X (Set.Icc 0 1 ×ˢ Set.Icc 1 2) = 0 := by
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2 ⊆ simPlane := by
    rintro ⟨_, b⟩ ⟨_, hb1, _⟩; rw [mem_simPlane_iff]; linarith
  refine ⟨fun h ↦ measure_mono_null hsub h, fun h0 ↦ ?_⟩
  rw [bushOuterMeasure_simPlane_eq_zero_iff_exists_nonempty_interior]
  refine ⟨Set.Icc 0 1 ×ˢ Set.Icc 1 2, hsub, ?_, h0⟩
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2 ⊆
      interior (Set.Icc 0 1 ×ˢ Set.Icc 1 2) :=
    interior_maximal (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (isOpen_Ioo.prod isOpen_Ioo)
  exact ⟨(1 / 2, 3 / 2), hIoo_sub ⟨by norm_num, by norm_num⟩⟩

/-- Localization of non-universality to open covers of `[0, 1] × [1, 2]`. -/
theorem not_isUniversalFiniteCompl_iff_forall_exists_isOpen_unitSquare (X : Set ℝ) :
    ¬ IsUniversalFiniteCompl X ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
        Set.Icc 0 1 ×ˢ Set.Icc 1 2 ⊆ lineBush X G := by
  rw [not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero,
    bushOuterMeasure_simPlane_eq_zero_iff_unitSquare, bushOuterMeasure_eq_zero_iff]
  simp only [subset_def, mem_lineBush_iff]

/-- Localization to `[0, 1] × [1, 2]` for `tildeBushOuterMeasure`. -/
theorem tildeBushOuterMeasure_simPlane_eq_zero_iff_unitSquare (X : Set ℝ) :
    tildeBushOuterMeasure X simPlane = 0 ↔
      tildeBushOuterMeasure X (Set.Icc 0 1 ×ˢ Set.Icc 1 2) = 0 := by
  simp only [tildeBushOuterMeasure_eq_iSup_finset, ENNReal.iSup_eq_zero,
    bushOuterMeasure_simPlane_eq_zero_iff_unitSquare]

/-- Equivalence between infinite intersection of `G` with every similar copy of `X` and avoidance
of all cofinite subsets `X \ K` by `Gᶜ`. -/
theorem forall_infinite_inter_similarCopy_iff_forall_finite_not_containsSimilarCopy
    (X G : Set ℝ) :
    (∀ a b : ℝ, b ≠ 0 → ((fun x ↦ a + b * x) '' X ∩ G).Infinite) ↔
      ∀ K : Set ℝ, K.Finite → ¬ ContainsSimilarCopy Gᶜ (X \ K) := by
  constructor
  · intro hinf K hKfin hcopy
    rw [containsSimilarCopy_iff_exists_add_mul] at hcopy; obtain ⟨a, b, hb, hsub⟩ := hcopy
    have him : (fun x ↦ a + b * x) '' X ∩ G ⊆ (fun x ↦ a + b * x) '' K := by
      rintro _ ⟨⟨x, hxX, rfl⟩, hxG⟩; by_cases hxK : x ∈ K
      · exact ⟨x, hxK, rfl⟩
      · exact absurd hxG (hsub ⟨x, ⟨hxX, hxK⟩, rfl⟩)
    exact hinf a b hb ((hKfin.image _).subset him)
  · intro havoid a b hb hfin
    let K : Set ℝ := (fun y ↦ b⁻¹ * (y - a)) '' ((fun x ↦ a + b * x) '' X ∩ G)
    apply havoid K (hfin.image _); rw [containsSimilarCopy_iff_exists_add_mul]
    refine ⟨a, b, hb, ?_⟩; rintro _ ⟨x, ⟨hxX, hxK⟩, rfl⟩ hxG
    exact hxK ⟨a + b * x, ⟨⟨x, hxX, rfl⟩, hxG⟩, by field_simp [hb]; ring⟩

end Papers.arxiv_1512_05607

end
