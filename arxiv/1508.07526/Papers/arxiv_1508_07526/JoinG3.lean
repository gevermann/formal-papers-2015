module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofei Zhou, "Some New Methods for
   Constructing 4-critical Planar Graphs", arXiv:1508.07526, https://arxiv.org/abs/1508.07526.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
public import PaperLib.Topology.JordanCurve.PlanarGraph.DiscDrawing
public import Papers.arxiv_1508_07526.ColoringUtils
public import Papers.arxiv_1508_07526.Defs
public import Papers.arxiv_1508_07526.DiscHelpers
public import Papers.arxiv_1508_07526.JoinQuotients

import PaperLib.Topology.JordanCurve.PlanarGraph.CircleMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Construction 3 (`joinG3`): Planarity and 4-Criticality

Formalizes Construction 3 (`g₃(G₁, G₂)`) and its 4-critical planarity theorem from Zhou (2015)
under standard Lean axioms:

- `joinG3_isTopologicallyPlanar`: planar drawing on two tangent discs at `0` with apex `2 * I`.
- `joinG3_not_colorable3`: non-3-colorability of `joinG3`.
- `joinG3_isEdgeChromaticCritical` and `joinG3_isEdgeChromaticCritical_and_planar`: 4-criticality
  and planar 4-criticality.

## Main declarations

- `joinG3_isTopologicallyPlanar`, `joinG3_not_colorable3`
- `joinG3_isEdgeChromaticCritical`, `joinG3_isEdgeChromaticCritical_and_planar`

## Source correspondence

- Construction 3 / Theorem 2.3 (Figure 3, lines 340--394): `joinG3_isTopologicallyPlanar`,
  `joinG3_not_colorable3`, `joinG3_isEdgeChromaticCritical`,
  `joinG3_isEdgeChromaticCritical_and_planar`.
-/

public section

namespace Papers.arxiv_1508_07526

open Complex Function Metric Set SimpleGraph
open scoped unitInterval

/-! ### 1. Planarity of Construction 3 (`joinG3`) -/

section Planarity

private lemma circle_coe_exp_pi_div_two : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp

private lemma circle_coe_exp_neg_pi_div_two : (Circle.exp (-Real.pi / 2) : ℂ) = -Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp [neg_div]

private lemma mem_closedBall_neg_one {z : ℂ} (hz : z ∈ closedBall (-1 : ℂ) 1) :
    (z.re + 1) ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [mem_closedBall_iff_norm, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at hz
  simpa [Complex.sub_re, Complex.sub_im, sq] using hz

private lemma mem_closedBall_one {z : ℂ} (hz : z ∈ closedBall (1 : ℂ) 1) :
    (z.re - 1) ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [mem_closedBall_iff_norm, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at hz
  simpa [Complex.sub_re, Complex.sub_im, sq] using hz

private lemma bounds_of_mem_closedBall_neg_one {z : ℂ} (hz : z ∈ closedBall (-1 : ℂ) 1) :
    z.re ≤ 0 ∧ -1 ≤ z.im ∧ z.im ≤ 1 := by
  have h := mem_closedBall_neg_one hz
  have him : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.re + 1)]
  exact ⟨by nlinarith [sq_nonneg z.im, sq_nonneg z.re], by nlinarith, by nlinarith⟩

private lemma bounds_of_mem_closedBall_one {z : ℂ} (hz : z ∈ closedBall (1 : ℂ) 1) :
    0 ≤ z.re ∧ -1 ≤ z.im ∧ z.im ≤ 1 := by
  have h := mem_closedBall_one hz
  have him : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.re - 1)]
  exact ⟨by nlinarith [sq_nonneg z.im, sq_nonneg z.re], by nlinarith, by nlinarith⟩

private lemma im_zero_of_mem_closedBall_pm_one_re_zero {z : ℂ}
    (hz : z ∈ closedBall (-1 : ℂ) 1 ∨ z ∈ closedBall (1 : ℂ) 1) (hre : z.re = 0) :
    z.im = 0 := by
  rcases hz with h | h
  · have hb := mem_closedBall_neg_one h; rw [hre] at hb; nlinarith
  · have hb := mem_closedBall_one h; rw [hre] at hb; nlinarith

private lemma eq_zero_of_mem_both_closedBalls {z : ℂ}
    (h1 : z ∈ closedBall (-1 : ℂ) 1) (h2 : z ∈ closedBall (1 : ℂ) 1) : z = 0 := by
  have hb1 := mem_closedBall_neg_one h1; have hb2 := mem_closedBall_one h2
  exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)

private lemma path_symm_injective {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) :
    Injective α.symm := fun _ _ h ↦ unitInterval.symm_bijective.injective (hα h)

private lemma path_symm_image_Ioo {x y : ℂ} {α : _root_.Path x y} :
    α.symm '' Ioo (0 : unitInterval) 1 = α '' Ioo (0 : unitInterval) 1 := by
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨unitInterval.symm t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨unitInterval.symm t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩,
      congrArg α (unitInterval.symm_symm t)⟩

private lemma segment_apply_complex (a b : ℂ) (t : unitInterval) :
    _root_.Path.segment a b t = ((1 - (t : ℝ) : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; simp [Complex.real_smul]

private lemma segment_top_re_im {b w : ℂ}
    (hw : w ∈ _root_.Path.segment (2 * Complex.I) b '' Ioo (0 : unitInterval) 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ w.re = t * b.re ∧ w.im = 2 * (1 - t) + t * b.im := by
  obtain ⟨t, ht, rfl⟩ := hw
  refine ⟨t, ht.1, ht.2, ?_, ?_⟩ <;> rw [segment_apply_complex] <;> simp; ring

private lemma twoSegment_u3_v3_injective :
    Injective (twoSegmentPath (-1 - Complex.I) (-2 * Complex.I) (1 - Complex.I)) := by
  refine twoSegmentPath_injective_of_disjoint ?_ ?_ fun s t hst ↦ ?_
  · intro h; have := congrArg Complex.re h; simp at this
  · intro h; have := congrArg Complex.re h; simp at this
  · have hs1 : (s : ℝ) ≤ 1 := s.2.2; have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have hre := congrArg Complex.re hst
    rw [segment_apply_complex, segment_apply_complex] at hre; simp at hre
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (t : ℝ) = 0 by linarith)⟩

private lemma twoSegment_u3_v3_interior {w : ℂ}
    (hw : w ∈ twoSegmentPath (-1 - Complex.I) (-2 * Complex.I) (1 - Complex.I) ''
      Ioo (0 : unitInterval) 1) : w.im < -1 := by
  rcases twoSegmentPath_image_Ioo_subset (-1 - Complex.I) (-2 * Complex.I) (1 - Complex.I) hw with
    (⟨s, hs, rfl⟩ | rfl) | ⟨t, ht, rfl⟩
  · have h0 : (0 : ℝ) < s := hs.1; rw [segment_apply_complex]; simp; linarith
  · simp
  · have h1 : (t : ℝ) < 1 := ht.2; rw [segment_apply_complex]; simp; linarith

/-- **Planarity of Construction 3 (`joinG3`)**: if `G₁` and `G₂` admit closed-disc planar drawings
with boundary vertex triples `[u₁, u₂, u₃]` and `[v₁, v₂, v₃]`, then
`joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃` is topologically planar. -/
theorem joinG3_isTopologicallyPlanar {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂)
    (hdraw₁ : G₁.HasBoundaryDiscDrawing [u₁, u₂, u₃])
    (hdraw₂ : G₂.HasBoundaryDiscDrawing [v₁, v₂, v₃]) :
    (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsTopologicallyPlanar := by
  classical
  let L₁ : List Circle := [1, Circle.exp (Real.pi / 2), Circle.exp (-Real.pi / 2)]
  have hL₁ : Circle.IsStrictCyclicList L₁ :=
    PaperLib.Circle.isStrictCyclicList_cardinal.of_sublist
      (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil))))
  let L₂ : List Circle := [-1, Circle.exp (-Real.pi / 2), Circle.exp (Real.pi / 2)]
  have hL₂ : Circle.IsStrictCyclicList L₂ :=
    ((PaperLib.Circle.isStrictCyclicList_rotate _ 2).mpr
      PaperLib.Circle.isStrictCyclicList_cardinal).of_sublist
      (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil))))
  obtain ⟨ν₁, γ₁, hD₁, hv₁_ball, he₁_ball, hmap₁⟩ :=
    exists_isPlanarDrawing_closedBall hdraw₁ hL₁ rfl (-1 : ℂ) zero_lt_one
  obtain ⟨ν₂, γ₂, hD₂, hv₂_ball, he₂_ball, hmap₂⟩ :=
    exists_isPlanarDrawing_closedBall (hasBoundaryDiscDrawing_swap_last hdraw₂) hL₂ rfl
      (1 : ℂ) zero_lt_one
  simp only [L₁, List.map_cons, List.map_nil, List.cons.injEq, and_true, Complex.ofReal_one,
    one_mul, Circle.coe_one, circle_coe_exp_pi_div_two, circle_coe_exp_neg_pi_div_two] at hmap₁
  simp only [L₂, List.map_cons, List.map_nil, List.cons.injEq, and_true, Complex.ofReal_one,
    one_mul, Circle.coe_neg, Circle.coe_one, circle_coe_exp_neg_pi_div_two,
    circle_coe_exp_pi_div_two] at hmap₂
  have hu1_eq : ν₁ u₁ = 0 := by linear_combination hmap₁.1
  have hu2_eq : ν₁ u₂ = -1 + Complex.I := by linear_combination hmap₁.2.1
  have hu3_eq : ν₁ u₃ = -1 - Complex.I := by linear_combination hmap₁.2.2
  have hv1_eq : ν₂ v₁ = 0 := by linear_combination hmap₂.1
  have hv3_eq : ν₂ v₃ = 1 - Complex.I := by linear_combination hmap₂.2.1
  have hv2_eq : ν₂ v₂ = 1 + Complex.I := by linear_combination hmap₂.2.2
  let ν := joinG3Lift ν₁ ν₂ (2 * Complex.I) (hu1_eq.trans hv1_eq.symm)
  have hν_center : ν (joinG3Center u₁ v₁) = 2 * Complex.I := rfl
  have hν_inl : ∀ x : V₁, ν (joinG3Inl u₁ v₁ x) = ν₁ x := fun _ ↦ rfl
  have hν_inr : ∀ y : V₂, ν (joinG3Inr u₁ v₁ y) = ν₂ y := fun _ ↦ rfl
  have hν_mem : ∀ w : JoinG3Vertex u₁ v₁,
      ν w = 2 * Complex.I ∨ ν w ∈ closedBall (-1 : ℂ) 1 ∨ ν w ∈ closedBall (1 : ℂ) 1 := by
    intro w; induction w using Quotient.inductionOn with | _ w =>
    rcases w with _ | (a | b)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hv₁_ball a))
    · exact Or.inr (Or.inr (hv₂_ball b))
  have him_lt_two : ∀ {z : ℂ}, z.im < 2 → z ≠ 2 * Complex.I := fun hz heq ↦ by
    have h2 := congrArg Complex.im heq; simp at h2; linarith
  have hb₁ : ∀ a : V₁, (ν₁ a).im ≤ 1 := fun a ↦ (bounds_of_mem_closedBall_neg_one (hv₁_ball a)).2.2
  have hb₂ : ∀ b : V₂, (ν₂ b).im ≤ 1 := fun b ↦ (bounds_of_mem_closedBall_one (hv₂_ball b)).2.2
  have hν_inj : Injective ν := by
    intro x y hxy
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    rcases x with _ | (a | b) <;> rcases y with _ | (a' | b')
    · rfl
    · change 2 * Complex.I = ν₁ a' at hxy
      exact absurd hxy.symm (him_lt_two (by linarith [hb₁ a']))
    · change 2 * Complex.I = ν₂ b' at hxy
      exact absurd hxy.symm (him_lt_two (by linarith [hb₂ b']))
    · change ν₁ a = 2 * Complex.I at hxy; exact absurd hxy (him_lt_two (by linarith [hb₁ a]))
    · exact congrArg (joinG3Inl u₁ v₁) (hD₁.injective_vertex hxy)
    · change ν₁ a = ν₂ b' at hxy
      have h0 : ν₁ a = 0 := eq_zero_of_mem_both_closedBalls (hv₁_ball a) (hxy ▸ hv₂_ball b')
      exact (congrArg _ (hD₁.injective_vertex (h0.trans hu1_eq.symm))).trans
        ((joinG3Inl_base_eq u₁ v₁).trans
          (congrArg _ (hD₂.injective_vertex ((hxy.symm.trans h0).trans hv1_eq.symm)).symm))
    · change ν₂ b = 2 * Complex.I at hxy; exact absurd hxy (him_lt_two (by linarith [hb₂ b]))
    · change ν₂ b = ν₁ a' at hxy
      have h0 : ν₁ a' = 0 := eq_zero_of_mem_both_closedBalls (hv₁_ball a') (hxy.symm ▸ hv₂_ball b)
      exact (congrArg _ (hD₂.injective_vertex ((hxy.trans h0).trans hv1_eq.symm))).trans
        ((joinG3Inl_base_eq u₁ v₁).symm.trans
          (congrArg _ (hD₁.injective_vertex (h0.trans hu1_eq.symm)).symm))
    · exact congrArg (joinG3Inr u₁ v₁) (hD₂.injective_vertex hxy)
  let baseArc : _root_.Path (-1 - Complex.I) (1 - Complex.I) :=
    twoSegmentPath (-1 - Complex.I) (-2 * Complex.I) (1 - Complex.I)
  let addedEdge : Fin 4 → Sym2 (JoinG3Vertex u₁ v₁)
    | 0 => s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₁)
    | 1 => s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₂)
    | 2 => s(joinG3Center u₁ v₁, joinG3Inr u₁ v₁ v₂)
    | 3 => s(joinG3Inl u₁ v₁ u₃, joinG3Inr u₁ v₁ v₃)
  let addedSet : Fin 4 → Set ℂ
    | 0 => _root_.Path.segment (2 * Complex.I) 0 '' Ioo (0 : unitInterval) 1
    | 1 => _root_.Path.segment (2 * Complex.I) (-1 + Complex.I) '' Ioo (0 : unitInterval) 1
    | 2 => _root_.Path.segment (2 * Complex.I) (1 + Complex.I) '' Ioo (0 : unitInterval) 1
    | 3 => baseArc '' Ioo (0 : unitInterval) 1
  let isG1 (x y : JoinG3Vertex u₁ v₁) : Prop := ∃ a b : V₁,
    (G₁.deleteEdges {s(u₂, u₃)}).Adj a b ∧ joinG3Inl u₁ v₁ a = x ∧ joinG3Inl u₁ v₁ b = y
  let isG2 (x y : JoinG3Vertex u₁ v₁) : Prop := ∃ a b : V₂,
    (G₂.deleteEdges {s(v₂, v₃)}).Adj a b ∧ joinG3Inr u₁ v₁ a = x ∧ joinG3Inr u₁ v₁ b = y
  have hto_g2 : ∀ {x y : JoinG3Vertex u₁ v₁},
      (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj x y →
      ¬(s(x, y) = addedEdge 0 ∨ s(x, y) = addedEdge 1 ∨ s(x, y) = addedEdge 2) →
      s(x, y) ≠ addedEdge 3 → ¬isG1 x y → isG2 x y := by
    intro x y hadj hz hc hg1
    rcases (joinG3_adj_iff G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).mp hadj with
      ⟨_, ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | h | h | h | h⟩
    · exact absurd ((Sym2.eq_iff.mp heq).elim (fun ⟨ha, hb⟩ ↦ ⟨a, b, hab, ha, hb⟩)
        (fun ⟨ha, hb⟩ ↦ ⟨b, a, hab.symm, hb, ha⟩)) hg1
    · exact (Sym2.eq_iff.mp heq).elim (fun ⟨ha, hb⟩ ↦ ⟨a, b, hab, ha, hb⟩)
        (fun ⟨ha, hb⟩ ↦ ⟨b, a, hab.symm, hb, ha⟩)
    · exact absurd (Or.inl h) hz
    · exact absurd (Or.inr (Or.inl h)) hz
    · exact absurd (Or.inr (Or.inr h)) hz
    · exact absurd h hc
  have hne_u3_v3 : joinG3Inl u₁ v₁ u₃ ≠ joinG3Inr u₁ v₁ v₃ := fun h ↦ by
    have hre := congrArg (Complex.re ∘ ν) h
    rw [Function.comp_apply, Function.comp_apply, hν_inl, hν_inr, hu3_eq, hv3_eq] at hre
    simp at hre; linarith
  let γ : ∀ ⦃x y : JoinG3Vertex u₁ v₁⦄,
      (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj x y → _root_.Path (ν x) (ν y) := fun x y hadj ↦
    if hz : s(x, y) = addedEdge 0 ∨ s(x, y) = addedEdge 1 ∨ s(x, y) = addedEdge 2 then
      _root_.Path.segment (ν x) (ν y)
    else if hc : s(x, y) = addedEdge 3 then
      if hx : x = joinG3Inl u₁ v₁ u₃ then
        have hy : y = joinG3Inr u₁ v₁ v₃ := (Sym2.eq_iff.mp hc).elim (fun ⟨_, hy⟩ ↦ hy)
          (fun ⟨hx2, _⟩ ↦ absurd (hx.symm.trans hx2) hne_u3_v3)
        baseArc.cast (by rw [hx, hν_inl, hu3_eq]) (by rw [hy, hν_inr, hv3_eq])
      else
        have hxy : x = joinG3Inr u₁ v₁ v₃ ∧ y = joinG3Inl u₁ v₁ u₃ :=
          (Sym2.eq_iff.mp hc).elim (fun ⟨hx1, _⟩ ↦ absurd hx1 hx) id
        baseArc.symm.cast (by rw [hxy.1, hν_inr, hv3_eq]) (by rw [hxy.2, hν_inl, hu3_eq])
    else if hg1 : isG1 x y then
      let a := hg1.choose; let b := hg1.choose_spec.choose; let spec := hg1.choose_spec.choose_spec
      (γ₁ (deleteEdges_adj.mp spec.1).1).cast
        ((congrArg ν spec.2.1.symm).trans (hν_inl a))
        ((congrArg ν spec.2.2.symm).trans (hν_inl b))
    else
      let hg2 := hto_g2 hadj hz hc hg1
      let a := hg2.choose; let b := hg2.choose_spec.choose; let spec := hg2.choose_spec.choose_spec
      (γ₂ (deleteEdges_adj.mp spec.1).1).cast
        ((congrArg ν spec.2.1.symm).trans (hν_inr a))
        ((congrArg ν spec.2.2.symm).trans (hν_inr b))
  have hseg_Ioo_symm : ∀ {x y a b : JoinG3Vertex u₁ v₁}, s(x, y) = s(a, b) →
      _root_.Path.segment (ν x) (ν y) '' Ioo (0 : unitInterval) 1 =
        _root_.Path.segment (ν a) (ν b) '' Ioo (0 : unitInterval) 1 := by
    intro x y a b heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [← _root_.Path.segment_symm]; exact path_symm_image_Ioo
  have hclassify : ∀ {x y : JoinG3Vertex u₁ v₁}
      (hadj : (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj x y), Injective (γ hadj) ∧
      ((∃ i : Fin 4, s(x, y) = addedEdge i ∧ γ hadj '' Ioo (0 : unitInterval) 1 = addedSet i) ∨
       (∃ a b : V₁, ∃ hab : G₁.Adj a b, s(joinG3Inl u₁ v₁ a, joinG3Inl u₁ v₁ b) = s(x, y) ∧
          γ hadj '' Ioo (0 : unitInterval) 1 = γ₁ hab '' Ioo (0 : unitInterval) 1) ∨
       (∃ a b : V₂, ∃ hab : G₂.Adj a b, s(joinG3Inr u₁ v₁ a, joinG3Inr u₁ v₁ b) = s(x, y) ∧
          γ hadj '' Ioo (0 : unitInterval) 1 = γ₂ hab '' Ioo (0 : unitInterval) 1)) := by
    intro x y hadj; dsimp only [γ]
    split_ifs with hz hc hx hg1
    · refine ⟨_root_.Path.segment_injective_of_ne (hν_inj.ne hadj.ne), Or.inl ?_⟩
      rcases hz with h | h | h
      · have h' := hseg_Ioo_symm h; rw [hν_center, hν_inl, hu1_eq] at h'; exact ⟨0, h, h'⟩
      · have h' := hseg_Ioo_symm h; rw [hν_center, hν_inl, hu2_eq] at h'; exact ⟨1, h, h'⟩
      · have h' := hseg_Ioo_symm h; rw [hν_center, hν_inr, hv2_eq] at h'; exact ⟨2, h, h'⟩
    · exact ⟨twoSegment_u3_v3_injective, Or.inl ⟨3, hc, rfl⟩⟩
    · exact ⟨path_symm_injective twoSegment_u3_v3_injective, Or.inl ⟨3, hc, path_symm_image_Ioo⟩⟩
    · exact ⟨hD₁.injective_arc _, Or.inr (Or.inl ⟨hg1.choose, hg1.choose_spec.choose,
        (deleteEdges_adj.mp hg1.choose_spec.choose_spec.1).1, congrArg₂ (fun u v ↦ s(u, v))
          hg1.choose_spec.choose_spec.2.1 hg1.choose_spec.choose_spec.2.2, rfl⟩)⟩
    · let hg2 := hto_g2 hadj hz hc hg1
      exact ⟨hD₂.injective_arc _, Or.inr (Or.inr ⟨hg2.choose, hg2.choose_spec.choose,
        (deleteEdges_adj.mp hg2.choose_spec.choose_spec.1).1, congrArg₂ (fun u v ↦ s(u, v))
          hg2.choose_spec.choose_spec.2.1 hg2.choose_spec.choose_spec.2.2, rfl⟩)⟩
  have hset0 : ∀ {w : ℂ}, w ∈ addedSet 0 → w.re = 0 ∧ 0 < w.im ∧ w.im < 2 := by
    intro w hw; obtain ⟨t, ht0, ht1, hre, him⟩ := segment_top_re_im hw
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at hre him
    exact ⟨hre, by linarith, by linarith⟩
  have hset1 : ∀ {w : ℂ}, w ∈ addedSet 1 → w.re < 0 ∧ 1 < w.im ∧ w.im < 2 := by
    intro w hw; obtain ⟨t, ht0, ht1, hre, him⟩ := segment_top_re_im hw
    simp at hre him; exact ⟨by linarith, by linarith, by linarith⟩
  have hset2 : ∀ {w : ℂ}, w ∈ addedSet 2 → 0 < w.re ∧ 1 < w.im ∧ w.im < 2 := by
    intro w hw; obtain ⟨t, ht0, ht1, hre, him⟩ := segment_top_re_im hw
    simp at hre him; exact ⟨by linarith, by linarith, by linarith⟩
  have hdisjoint_added_ball : ∀ (i : Fin 4) {w : ℂ}, w ∈ addedSet i →
      w ≠ 2 * Complex.I ∧ w ∉ closedBall (-1 : ℂ) 1 ∧ w ∉ closedBall (1 : ℂ) 1 := by
    intro i w hw; fin_cases i
    · obtain ⟨hre, him0, him2⟩ := hset0 hw
      exact ⟨him_lt_two him2,
        fun h1 ↦ by linarith [im_zero_of_mem_closedBall_pm_one_re_zero (.inl h1) hre],
        fun h2 ↦ by linarith [im_zero_of_mem_closedBall_pm_one_re_zero (.inr h2) hre]⟩
    · obtain ⟨_, _, him2⟩ := hset1 hw
      exact ⟨him_lt_two him2, fun h1 ↦ by linarith [(bounds_of_mem_closedBall_neg_one h1).2.2],
        fun h2 ↦ by linarith [(bounds_of_mem_closedBall_one h2).2.2]⟩
    · obtain ⟨_, _, him2⟩ := hset2 hw
      exact ⟨him_lt_two him2, fun h1 ↦ by linarith [(bounds_of_mem_closedBall_neg_one h1).2.2],
        fun h2 ↦ by linarith [(bounds_of_mem_closedBall_one h2).2.2]⟩
    · have him := twoSegment_u3_v3_interior hw
      exact ⟨him_lt_two (by linarith),
        fun h1 ↦ by linarith [(bounds_of_mem_closedBall_neg_one h1).2.1],
        fun h2 ↦ by linarith [(bounds_of_mem_closedBall_one h2).2.1]⟩
  have hadded_lt : ∀ {i j : Fin 4}, i < j → Disjoint (addedSet i) (addedSet j) := by
    intro i j hij; refine Set.disjoint_left.mpr fun w hwi hwj ↦ ?_
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | dsimp only at hwi hwj
    · linarith [(hset0 hwi).1, (hset1 hwj).1]
    · linarith [(hset0 hwi).1, (hset2 hwj).1]
    · linarith [(hset0 hwi).2.1, twoSegment_u3_v3_interior hwj]
    · linarith [(hset1 hwi).1, (hset2 hwj).1]
    · linarith [(hset1 hwi).2.1, twoSegment_u3_v3_interior hwj]
    · linarith [(hset2 hwi).2.1, twoSegment_u3_v3_interior hwj]
  have hcomp1_avoid : ∀ {a b : V₁} (hab : G₁.Adj a b) (w : JoinG3Vertex u₁ v₁),
      ν w ∉ γ₁ hab '' Ioo (0 : unitInterval) 1 := by
    intro a b hab w hmem
    have hcb : ν w ∈ closedBall (-1 : ℂ) 1 := he₁_ball hab (image_subset_range _ _ hmem)
    induction w using Quotient.inductionOn with | _ w =>
    rcases w with _ | (c | c)
    · have him := (bounds_of_mem_closedBall_neg_one hcb).2.2
      change (2 * Complex.I).im ≤ 1 at him; simp at him
    · exact hD₁.vertex_notMem_image_Ioo hab c hmem
    · have h0 : ν₂ c = 0 := eq_zero_of_mem_both_closedBalls hcb (hv₂_ball c)
      change ν₂ c ∈ _ at hmem; rw [h0, ← hu1_eq] at hmem
      exact hD₁.vertex_notMem_image_Ioo hab u₁ hmem
  have hcomp2_avoid : ∀ {a b : V₂} (hab : G₂.Adj a b) (w : JoinG3Vertex u₁ v₁),
      ν w ∉ γ₂ hab '' Ioo (0 : unitInterval) 1 := by
    intro a b hab w hmem
    have hcb : ν w ∈ closedBall (1 : ℂ) 1 := he₂_ball hab (image_subset_range _ _ hmem)
    induction w using Quotient.inductionOn with | _ w =>
    rcases w with _ | (c | c)
    · have him := (bounds_of_mem_closedBall_one hcb).2.2
      change (2 * Complex.I).im ≤ 1 at him; simp at him
    · have h0 : ν₁ c = 0 := eq_zero_of_mem_both_closedBalls (hv₁_ball c) hcb
      change ν₁ c ∈ _ at hmem; rw [h0, ← hv1_eq] at hmem
      exact hD₂.vertex_notMem_image_Ioo hab v₁ hmem
    · exact hD₂.vertex_notMem_image_Ioo hab c hmem
  refine IsPlanarDrawing.of_unsymmetrized hν_inj γ (fun _ _ hadj ↦ (hclassify hadj).1) ?_ ?_
  · intro x y hadj w hw
    rcases (hclassify hadj).2 with ⟨i, _, h⟩ | ⟨a, b, hab, _, h⟩ | ⟨a, b, hab, _, h⟩
    · rw [h] at hw; rcases hdisjoint_added_ball i hw with ⟨h0, h1, h2⟩
      rcases hν_mem w with hm | hm | hm <;> contradiction
    · rw [h] at hw; exact hcomp1_avoid hab w hw
    · rw [h] at hw; exact hcomp2_avoid hab w hw
  · intro x y x' y' hadj hadj' hne
    refine Set.disjoint_left.mpr fun w hw hw' ↦ ?_
    rcases (hclassify hadj).2 with ⟨i, he1, h1⟩ | ⟨a, b, hab, he1, h1⟩ | ⟨a, b, hab, he1, h1⟩ <;>
      rcases (hclassify hadj').2 with ⟨j, he2, h2⟩ | ⟨c, d, hcd, he2, h2⟩ | ⟨c, d, hcd, he2, h2⟩ <;>
      rw [h1] at hw <;> rw [h2] at hw'
    · rcases lt_trichotomy i j with hij | rfl | hij
      · exact Set.disjoint_left.mp (hadded_lt hij) hw hw'
      · exact hne (he1.trans he2.symm)
      · exact Set.disjoint_left.mp (hadded_lt hij).symm hw hw'
    · exact (hdisjoint_added_ball i hw).2.1 (he₁_ball hcd (image_subset_range _ _ hw'))
    · exact (hdisjoint_added_ball i hw).2.2 (he₂_ball hcd (image_subset_range _ _ hw'))
    · exact (hdisjoint_added_ball j hw').2.1 (he₁_ball hab (image_subset_range _ _ hw))
    · exact Set.disjoint_left.mp (hD₁.disjoint_image_Ioo hab hcd fun heq ↦ hne <| by
        rw [← he1, ← he2]; exact congrArg (Sym2.map (joinG3Inl u₁ v₁)) heq) hw hw'
    · have h0 : w = 0 := eq_zero_of_mem_both_closedBalls
        (he₁_ball hab (image_subset_range _ _ hw)) (he₂_ball hcd (image_subset_range _ _ hw'))
      exact hD₁.vertex_notMem_image_Ioo hab u₁ (hu1_eq ▸ h0 ▸ hw)
    · exact (hdisjoint_added_ball j hw').2.2 (he₂_ball hab (image_subset_range _ _ hw))
    · have h0 : w = 0 := eq_zero_of_mem_both_closedBalls
        (he₁_ball hcd (image_subset_range _ _ hw')) (he₂_ball hab (image_subset_range _ _ hw))
      exact hD₁.vertex_notMem_image_Ioo hcd u₁ (hu1_eq ▸ h0 ▸ hw')
    · exact Set.disjoint_left.mp (hD₂.disjoint_image_Ioo hab hcd fun heq ↦ hne <| by
        rw [← he1, ← he2]; exact congrArg (Sym2.map (joinG3Inr u₁ v₁)) heq) hw hw'

end Planarity

/-! ### 2. 4-Criticality of Construction 3 (`joinG3`, Theorem 2.3) -/

section Criticality

private lemma pair_ne_of_adj_ne {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : a ≠ c) : s(a, b) ≠ s(b, c) := fun heq ↦
  (Sym2.eq_iff.mp heq).elim (fun h ↦ hab.ne h.1) (fun h ↦ hac h.1)

/-- Construction 3 yields a non-3-colorable graph whenever neither `G₁` nor `G₂` is
3-colorable and `u₁u₂u₃`, `v₁v₂v₃` are 2-edge paths with distinct endpoints. -/
theorem joinG3_not_colorable3 {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    (hnot₁ : ¬ G₁.Colorable 3) (hnot₂ : ¬ G₂.Colorable 3)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃) :
    ¬ (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Colorable 3 := by
  rintro ⟨C⟩
  let hadj {x y : JoinG3Vertex u₁ v₁} :=
    (joinG3_adj_iff G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ (x := x) (y := y)).mpr
  let C₁ : (G₁.deleteEdges {s(u₂, u₃)}).Coloring (Fin 3) :=
    Coloring.mk (fun x ↦ C (joinG3Inl u₁ v₁ x)) fun {a b} hab ↦ C.valid
      (hadj ⟨(joinG3Inl_injective u₁ v₁).ne hab.ne, Or.inl ⟨a, b, hab, rfl⟩⟩)
  let C₂ : (G₂.deleteEdges {s(v₂, v₃)}).Coloring (Fin 3) :=
    Coloring.mk (fun y ↦ C (joinG3Inr u₁ v₁ y)) fun {a b} hab ↦ C.valid
      (hadj ⟨(joinG3Inr_injective u₁ v₁).ne hab.ne, Or.inr (Or.inl ⟨a, b, hab, rfl⟩)⟩)
  have h12 : C (joinG3Inl u₁ v₁ u₁) ≠ C (joinG3Inl u₁ v₁ u₂) :=
    C₁.valid (deleteEdges_adj.mpr ⟨hu12, pair_ne_of_adj_ne hu12 hu13⟩)
  have h1v2 : C (joinG3Inl u₁ v₁ u₁) ≠ C (joinG3Inr u₁ v₁ v₂) := by
    rw [joinG3Inl_base_eq]; exact C₂.valid (deleteEdges_adj.mpr ⟨hv12, pair_ne_of_adj_ne hv12 hv13⟩)
  have h2v2 : C (joinG3Inl u₁ v₁ u₂) ≠ C (joinG3Inr u₁ v₁ v₂) := by
    rw [show C (joinG3Inl u₁ v₁ u₂) = C (joinG3Inl u₁ v₁ u₃) from
        eq_of_coloring_deleteEdges_of_not_colorable hnot₁ hu23 C₁,
      show C (joinG3Inr u₁ v₁ v₂) = C (joinG3Inr u₁ v₁ v₃) from
        eq_of_coloring_deleteEdges_of_not_colorable hnot₂ hv23 C₂]
    refine C.valid (hadj ⟨fun heq ↦ hu13 ((joinG3Inl_eq_inr_iff u₁ v₁ u₃ v₃).mp heq).1.symm,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)
  have hz1 : C (joinG3Center u₁ v₁) ≠ C (joinG3Inl u₁ v₁ u₁) :=
    C.valid (hadj ⟨joinG3Center_ne_inl u₁ v₁ u₁, Or.inr (Or.inr (Or.inl rfl))⟩)
  have hz2 : C (joinG3Center u₁ v₁) ≠ C (joinG3Inl u₁ v₁ u₂) :=
    C.valid (hadj ⟨joinG3Center_ne_inl u₁ v₁ u₂, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
  have hzv2 : C (joinG3Center u₁ v₁) ≠ C (joinG3Inr u₁ v₁ v₂) :=
    C.valid (hadj ⟨joinG3Center_ne_inr u₁ v₁ v₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  generalize C (joinG3Inl u₁ v₁ u₁) = a at h12 h1v2 hz1
  generalize C (joinG3Inl u₁ v₁ u₂) = b at h12 h2v2 hz2
  generalize C (joinG3Inr u₁ v₁ v₂) = c at h1v2 h2v2 hzv2
  generalize C (joinG3Center u₁ v₁) = d at hz1 hz2 hzv2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    revert h12 h1v2 h2v2 hz1 hz2 hzv2 <;> decide

private lemma joinG3_colorable3_delete_of {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    {e : Sym2 (JoinG3Vertex u₁ v₁)}
    (C₁ : V₁ → Fin 3) (C₂ : V₂ → Fin 3) (cz : Fin 3) (hbase : C₁ u₁ = C₂ v₁)
    (hC₁ : ∀ ⦃a b : V₁⦄, (G₁.deleteEdges {s(u₂, u₃)}).Adj a b →
      s(joinG3Inl u₁ v₁ a, joinG3Inl u₁ v₁ b) ≠ e → C₁ a ≠ C₁ b)
    (hC₂ : ∀ ⦃a b : V₂⦄, (G₂.deleteEdges {s(v₂, v₃)}).Adj a b →
      s(joinG3Inr u₁ v₁ a, joinG3Inr u₁ v₁ b) ≠ e → C₂ a ≠ C₂ b)
    (hzu1 : e ≠ s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₁) → cz ≠ C₁ u₁)
    (hzu2 : e ≠ s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₂) → cz ≠ C₁ u₂)
    (hzv2 : e ≠ s(joinG3Center u₁ v₁, joinG3Inr u₁ v₁ v₂) → cz ≠ C₂ v₂)
    (hu3v3 : e ≠ s(joinG3Inl u₁ v₁ u₃, joinG3Inr u₁ v₁ v₃) → C₁ u₃ ≠ C₂ v₃) :
    ((joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges {e}).Colorable 3 := by
  refine ⟨Coloring.mk (joinG3Lift C₁ C₂ cz hbase) fun {x y} hxy ↦ ?_⟩
  obtain ⟨hxy_g, hne_e⟩ := deleteEdges_adj.mp hxy
  rw [Set.mem_singleton_iff] at hne_e
  rcases (joinG3_adj_iff G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).mp hxy_g with
    ⟨_, ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | heq | heq | heq | heq⟩
  · have h := hC₁ hab (heq.symm ▸ hne_e)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]
  · have h := hC₂ hab (heq.symm ▸ hne_e)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]
  · have h := hzu1 fun h0 ↦ hne_e (heq.trans h0.symm)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]
  · have h := hzu2 fun h0 ↦ hne_e (heq.trans h0.symm)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]
  · have h := hzv2 fun h0 ↦ hne_e (heq.trans h0.symm)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]
  · have h := hu3v3 fun h0 ↦ hne_e (heq.trans h0.symm)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]

private lemma joinG3_colorable3_del_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    {a b : V₁} {e₁ : Sym2 V₁} (he₁ : s(a, b) = e₁)
    (C₁ : (G₁.deleteEdges {e₁}).Coloring (Fin 3))
    (C₂ : (G₂.deleteEdges {s(v₂, v₃)}).Coloring (Fin 3)) (cz : Fin 3)
    (hbase : C₁ u₁ = C₂ v₁) (hzu1 : cz ≠ C₁ u₁) (hzu2 : cz ≠ C₁ u₂)
    (hzv2 : cz ≠ C₂ v₂) (hu3v3 : C₁ u₃ ≠ C₂ v₃) :
    ((joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges
      {s(joinG3Inl u₁ v₁ a, joinG3Inl u₁ v₁ b)}).Colorable 3 :=
  joinG3_colorable3_delete_of C₁ C₂ cz hbase
    (fun c d hcd hne ↦ C₁.valid (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hcd).1, fun h ↦
      hne <| by rw [Set.mem_singleton_iff, ← he₁] at h; exact
        (Sym2.map.injective (joinG3Inl_injective u₁ v₁)).eq_iff.mpr h⟩))
    (fun _ _ hcd _ ↦ C₂.valid hcd) (fun _ ↦ hzu1) (fun _ ↦ hzu2) (fun _ ↦ hzv2) (fun _ ↦ hu3v3)

private lemma joinG3_colorable3_del_inr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    {a b : V₂} {e₂ : Sym2 V₂} (he₂ : s(a, b) = e₂)
    (C₁ : (G₁.deleteEdges {s(u₂, u₃)}).Coloring (Fin 3))
    (C₂ : (G₂.deleteEdges {e₂}).Coloring (Fin 3)) (cz : Fin 3)
    (hbase : C₁ u₁ = C₂ v₁) (hzu1 : cz ≠ C₁ u₁) (hzu2 : cz ≠ C₁ u₂)
    (hzv2 : cz ≠ C₂ v₂) (hu3v3 : C₁ u₃ ≠ C₂ v₃) :
    ((joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges
      {s(joinG3Inr u₁ v₁ a, joinG3Inr u₁ v₁ b)}).Colorable 3 :=
  joinG3_colorable3_delete_of C₁ C₂ cz hbase (fun _ _ hcd _ ↦ C₁.valid hcd)
    (fun c d hcd hne ↦ C₂.valid (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hcd).1, fun h ↦
      hne <| by rw [Set.mem_singleton_iff, ← he₂] at h; exact
        (Sym2.map.injective (joinG3Inr_injective u₁ v₁)).eq_iff.mpr h⟩))
    (fun _ ↦ hzu1) (fun _ ↦ hzu2) (fun _ ↦ hzv2) (fun _ ↦ hu3v3)

private lemma joinG3_colorable3_added {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    {e : Sym2 (JoinG3Vertex u₁ v₁)}
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃)
    (c₁ c₂ d₂ cz : Fin 3) (hc : c₁ ≠ c₂) (hd : c₁ ≠ d₂)
    (hzu1 : e ≠ s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₁) → cz ≠ c₁)
    (hzu2 : e ≠ s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₂) → cz ≠ c₂)
    (hzv2 : e ≠ s(joinG3Center u₁ v₁, joinG3Inr u₁ v₁ v₂) → cz ≠ d₂)
    (hu3v3 : e ≠ s(joinG3Inl u₁ v₁ u₃, joinG3Inr u₁ v₁ v₃) → c₂ ≠ d₂) :
    ((joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges {e}).Colorable 3 := by
  obtain ⟨C₁, h1, h2, h3⟩ := exists_coloring_delete_snd hcrit₁ hu12 hu23 hu13 hc
  obtain ⟨C₂, k1, k2, k3⟩ := exists_coloring_delete_snd hcrit₂ hv12 hv23 hv13 hd
  exact joinG3_colorable3_delete_of C₁ C₂ cz (h1.trans k1.symm)
    (fun _ _ hcd _ ↦ C₁.valid hcd) (fun _ _ hcd _ ↦ C₂.valid hcd)
    (fun hne ↦ by rw [h1]; exact hzu1 hne) (fun hne ↦ by rw [h2]; exact hzu2 hne)
    (fun hne ↦ by rw [k2]; exact hzv2 hne) (fun hne ↦ by rw [h3, k3]; exact hu3v3 hne)

/-- **Edge-chromatic 4-criticality of `joinG3`**: if `G₁` and `G₂` are 4-edge-chromatic-critical
and `u₁ ~ u₂ ~ u₃` (`u₁ ≠ u₃`), `v₁ ~ v₂ ~ v₃` (`v₁ ≠ v₃`) are 2-edge paths with distinct endpoints,
then `joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃` is 4-edge-chromatic-critical. -/
theorem joinG3_isEdgeChromaticCritical {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃) :
    (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsEdgeChromaticCritical 4 := by
  refine isEdgeChromaticCritical_four_iff.mpr ⟨?_, fun e he ↦ ?_⟩
  · exact joinG3_not_colorable3 (isEdgeChromaticCritical_four_iff.mp hcrit₁).1
      (isEdgeChromaticCritical_four_iff.mp hcrit₂).1 hu12 hu23 hu13 hv12 hv23 hv13
  · induction e using Sym2.ind with | _ x y =>
    have hxy := (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).mem_edgeSet.mp he
    let add := @joinG3_colorable3_added _ _ G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ s(x, y)
      hcrit₁ hcrit₂ hu12 hu23 hu13 hv12 hv23 hv13
    rcases (joinG3_adj_iff G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).mp hxy with
      ⟨_, ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | heq | heq | heq | heq⟩
    · rw [← heq]; obtain ⟨hab₁, hne23⟩ := deleteEdges_adj.mp hab
      by_cases h12 : s(a, b) = s(u₁, u₂)
      · obtain ⟨C₁, h1, h2, h3⟩ :=
          exists_coloring_delete_fst hcrit₁ hu12 hu23 hu13 (by decide : (0 : Fin 3) ≠ 1)
        obtain ⟨C₂, k1, k2, k3⟩ :=
          exists_coloring_delete_snd hcrit₂ hv12 hv23 hv13 (by decide : (0 : Fin 3) ≠ 2)
        exact joinG3_colorable3_del_inl h12 C₁ C₂ 1 (h1.trans k1.symm)
          (by rw [h1]; decide) (by rw [h2]; decide) (by rw [k2]; decide) (by rw [h3, k3]; decide)
      · obtain ⟨C₁, h1, h2, h3⟩ := exists_coloring_delete_other hcrit₁ hu12 hu23
          (G₁.mem_edgeSet.mpr hab₁) h12 hne23 (by decide : (0 : Fin 3) ≠ 1)
        obtain ⟨C₂, k1, k2, k3⟩ :=
          exists_coloring_delete_snd hcrit₂ hv12 hv23 hv13 (by decide : (0 : Fin 3) ≠ 1)
        exact joinG3_colorable3_del_inl rfl C₁ C₂ 2 (h1.trans k1.symm)
          (by rw [h1]; decide) (by rw [h2]; decide) (by rw [k2]; decide) (by rw [k3]; exact h3)
    · rw [← heq]; obtain ⟨hab₂, hne23⟩ := deleteEdges_adj.mp hab
      by_cases h12 : s(a, b) = s(v₁, v₂)
      · obtain ⟨C₁, h1, h2, h3⟩ :=
          exists_coloring_delete_snd hcrit₁ hu12 hu23 hu13 (by decide : (0 : Fin 3) ≠ 2)
        obtain ⟨C₂, k1, k2, k3⟩ :=
          exists_coloring_delete_fst hcrit₂ hv12 hv23 hv13 (by decide : (0 : Fin 3) ≠ 1)
        exact joinG3_colorable3_del_inr h12 C₁ C₂ 1 (h1.trans k1.symm)
          (by rw [h1]; decide) (by rw [h2]; decide) (by rw [k2]; decide) (by rw [h3, k3]; decide)
      · obtain ⟨C₁, h1, h2, h3⟩ :=
          exists_coloring_delete_snd hcrit₁ hu12 hu23 hu13 (by decide : (0 : Fin 3) ≠ 1)
        obtain ⟨C₂, k1, k2, k3⟩ := exists_coloring_delete_other hcrit₂ hv12 hv23
          (G₂.mem_edgeSet.mpr hab₂) h12 hne23 (by decide : (0 : Fin 3) ≠ 1)
        exact joinG3_colorable3_del_inr rfl C₁ C₂ 2 (h1.trans k1.symm)
          (by rw [h1]; decide) (by rw [h2]; decide) (by rw [k2]; decide)
          (by rw [h3]; exact k3.symm)
    · refine add 0 1 2 0 (by decide) (by decide) (fun h ↦ (h heq).elim) ?_ ?_ ?_ <;>
        exact fun _ ↦ by decide
    · refine add 0 1 2 1 (by decide) (by decide) ?_ (fun h ↦ (h heq).elim) ?_ ?_ <;>
        exact fun _ ↦ by decide
    · refine add 0 2 1 1 (by decide) (by decide) ?_ ?_ (fun h ↦ (h heq).elim) ?_ <;>
        exact fun _ ↦ by decide
    · refine add 0 1 1 2 (by decide) (by decide) ?_ ?_ ?_ (fun h ↦ (h heq).elim) <;>
        exact fun _ ↦ by decide

/-- **4-critical planarity of `joinG3`**: if `G₁` and `G₂` are 4-critical and admit closed-disc
drawings with boundary triples `[u₁, u₂, u₃]` and `[v₁, v₂, v₃]` extending 2-edge paths
`u₁ ~ u₂ ~ u₃` and `v₁ ~ v₂ ~ v₃`, then `joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃` is both
4-edge-chromatic-critical and topologically planar. -/
theorem joinG3_isEdgeChromaticCritical_and_planar {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃)
    (hdraw₁ : G₁.HasBoundaryDiscDrawing [u₁, u₂, u₃])
    (hdraw₂ : G₂.HasBoundaryDiscDrawing [v₁, v₂, v₃]) :
    (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsEdgeChromaticCritical 4 ∧
      (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsTopologicallyPlanar := by
  have hu13 : u₁ ≠ u₃ := fun h ↦ (List.nodup_cons.mp hdraw₁.nodup).1 (by simp [h])
  have hv13 : v₁ ≠ v₃ := fun h ↦ (List.nodup_cons.mp hdraw₂.nodup).1 (by simp [h])
  exact ⟨joinG3_isEdgeChromaticCritical hcrit₁ hcrit₂ hu12 hu23 hu13 hv12 hv23 hv13,
    joinG3_isTopologicallyPlanar G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ hdraw₁ hdraw₂⟩

end Criticality

end Papers.arxiv_1508_07526

end
