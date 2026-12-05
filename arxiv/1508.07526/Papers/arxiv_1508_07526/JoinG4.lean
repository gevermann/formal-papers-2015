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
# Construction 4 and Theorem 2.4 (`joinG4`)

Formalizes Construction 4 (`joinG4`) and Theorem 2.4 of Zhou (2015) under standard Lean axioms:
explicitly embedding `G₁` and `G₂` in disjoint unit discs `closedBall (-2) 1` and `closedBall 2 1`
with piecewise-linear cross-arcs (`joinG4_isTopologicallyPlanar`), proving non-3-colorability
(`joinG4_not_colorable3`), proving 4-edge-chromatic-criticality with repaired case colorings and
`Sum.swap` symmetry (`joinG4_isEdgeChromaticCritical`), and combining them into Theorem 2.4.

## Main declarations

- `joinG4_isTopologicallyPlanar`, `joinG4_not_colorable3`
- `joinG4_isEdgeChromaticCritical`, `joinG4_isEdgeChromaticCritical_and_planar`
-/

public section

namespace Papers.arxiv_1508_07526

open Complex Function Metric Set SimpleGraph
open scoped unitInterval

/-! ### 1. Topological planarity of Construction 4 (`joinG4`) -/

section JoinG4Planarity

private lemma mem_closedBall_real_bounds {c : ℝ} {z : ℂ} (hz : z ∈ closedBall (c : ℂ) 1) :
    c - 1 ≤ z.re ∧ z.re ≤ c + 1 ∧ -1 ≤ z.im ∧ z.im ≤ 1 ∧
      (z.im = 1 → z = (c : ℂ) + Complex.I) ∧ (z.im = -1 → z = (c : ℂ) - Complex.I) := by
  rw [mem_closedBall_iff_norm, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at hz
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hz
  have him : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.re - c)]
  have hre : (z.re - c) ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    apply Complex.ext <;> simp [h] <;> nlinarith

private lemma mem_closedBall_neg_two_bounds {z : ℂ} (hz : z ∈ closedBall (-2 : ℂ) 1) :
    -3 ≤ z.re ∧ z.re ≤ -1 ∧ -1 ≤ z.im ∧ z.im ≤ 1 ∧
      (z.im = 1 → z = -2 + Complex.I) ∧ (z.im = -1 → z = -2 - Complex.I) := by
  have h := mem_closedBall_real_bounds (c := -2) (by simpa using hz)
  simpa [show (-2 : ℝ) - 1 = -3 by norm_num, show (-2 : ℝ) + 1 = -1 by norm_num] using h

private lemma mem_closedBall_two_bounds {z : ℂ} (hz : z ∈ closedBall (2 : ℂ) 1) :
    1 ≤ z.re ∧ z.re ≤ 3 ∧ -1 ≤ z.im ∧ z.im ≤ 1 ∧
      (z.im = 1 → z = 2 + Complex.I) ∧ (z.im = -1 → z = 2 - Complex.I) := by
  have h := mem_closedBall_real_bounds (c := 2) (by simpa using hz)
  simpa [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num] using h

private lemma closedBall_neg_two_disjoint_two {z : ℂ}
    (h1 : z ∈ closedBall (-2 : ℂ) 1) (h2 : z ∈ closedBall (2 : ℂ) 1) : False := by
  linarith [(mem_closedBall_neg_two_bounds h1).2.1, (mem_closedBall_two_bounds h2).1]

private lemma segment_re (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; simp [Complex.real_smul]

private lemma segment_im (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; simp [Complex.real_smul]

private lemma path_injective_symm {x y : ℂ} {p : _root_.Path x y} (hp : Injective p) :
    Injective p.symm := fun _ _ hst ↦
  unitInterval.symm_bijective.injective
    (hp (by simpa only [_root_.Path.symm_apply, Function.comp_apply] using hst))

private lemma path_symm_image_Ioo {x y : ℂ} {p : _root_.Path x y} :
    p.symm '' Ioo (0 : unitInterval) 1 = p '' Ioo (0 : unitInterval) 1 := by
  ext z
  constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩ <;>
    first
    | exact show (0 : ℝ) < 1 - (t : ℝ) by linarith [show (t : ℝ) < 1 from ht.2]
    | exact show 1 - (t : ℝ) < 1 by linarith [show (0 : ℝ) < (t : ℝ) from ht.1]
    | simp [_root_.Path.symm_apply]

private noncomputable def jg4Src : Fin 4 → ℂ
  | 0 => -2 + Complex.I
  | 1 => -1
  | 2 => -2 - Complex.I
  | 3 => -2 - Complex.I

private noncomputable def jg4Dst : Fin 4 → ℂ
  | 0 => 2 + Complex.I
  | 1 => 1
  | 2 => 2 - Complex.I
  | 3 => 1

private noncomputable def jg4CrossPath : ∀ i : Fin 4, _root_.Path (jg4Src i) (jg4Dst i)
  | 0 => _root_.Path.segment (-2 + Complex.I) (2 + Complex.I)
  | 1 => _root_.Path.segment (-1) 1
  | 2 => twoSegmentPath (-2 - Complex.I) (-2 * Complex.I) (2 - Complex.I)
  | 3 => twoSegmentPath (-2 - Complex.I) (-Complex.I) 1

private lemma twoSeg_inj_re {a m b : ℂ} (h1 : a.re < m.re) (h2 : m.re < b.re) :
    Injective (twoSegmentPath a m b) := by
  refine twoSegmentPath_injective_of_disjoint
    (fun h ↦ by linarith [congrArg Complex.re h])
    (fun h ↦ by linarith [congrArg Complex.re h]) fun s t hst ↦ ?_
  have hre := congrArg Complex.re hst; simp only [segment_re] at hre
  have hs1 : (s : ℝ) = 1 := by by_contra hs; nlinarith [lt_of_le_of_ne s.2.2 hs, t.2.1]
  have ht0 : (t : ℝ) = 0 := by by_contra ht; nlinarith [lt_of_le_of_ne t.2.1 (Ne.symm ht), s.2.2]
  exact ⟨Subtype.ext hs1, Subtype.ext ht0⟩

private lemma jg4CrossPath_injective (i : Fin 4) : Injective (jg4CrossPath i) := by
  fin_cases i
  · exact _root_.Path.segment_injective_of_ne fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
  · exact _root_.Path.segment_injective_of_ne (by norm_num)
  · exact twoSeg_inj_re (by norm_num) (by norm_num)
  · exact twoSeg_inj_re (by norm_num) (by norm_num)

private def jg4ImBound : Fin 4 → ℝ → Prop
  | 0, y => y = 1
  | 1, y => y = 0
  | 2, y => y < -1
  | 3, y => -1 ≤ y ∧ y < 0

private lemma jg4CrossPath_im_and_outside (i : Fin 4) {z : ℂ}
    (hz : z ∈ jg4CrossPath i '' Ioo (0 : unitInterval) 1) :
    jg4ImBound i z.im ∧ z ∉ closedBall (-2 : ℂ) 1 ∧ z ∉ closedBall (2 : ℂ) 1 := by
  fin_cases i
  · obtain ⟨t, ht, hzt⟩ := hz
    change _root_.Path.segment (-2 + Complex.I) (2 + Complex.I) t = z at hzt; subst hzt
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    have hre : (_root_.Path.segment (-2 + Complex.I) (2 + Complex.I) t).re =
        4 * (t : ℝ) - 2 := by rw [segment_re]; simp; ring
    have him : (_root_.Path.segment (-2 + Complex.I) (2 + Complex.I) t).im = 1 := by
      rw [segment_im]; simp
    refine ⟨him, fun hcb ↦ ?_, fun hcb ↦ ?_⟩
    · have := congrArg Complex.re ((mem_closedBall_neg_two_bounds hcb).2.2.2.2.1 him)
      simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.I_re, add_zero] at this
      rw [hre] at this; linarith
    · have := congrArg Complex.re ((mem_closedBall_two_bounds hcb).2.2.2.2.1 him)
      simp only [Complex.add_re, Complex.re_ofNat, Complex.I_re, add_zero] at this
      rw [hre] at this; linarith
  · obtain ⟨t, ht, hzt⟩ := hz
    change _root_.Path.segment (-1 : ℂ) 1 t = z at hzt; subst hzt
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    have hre : (_root_.Path.segment (-1 : ℂ) 1 t).re = 2 * (t : ℝ) - 1 := by
      rw [segment_re]; simp; ring
    have him : (_root_.Path.segment (-1 : ℂ) 1 t).im = 0 := by rw [segment_im]; simp
    refine ⟨him, fun hcb ↦ ?_, fun hcb ↦ ?_⟩
    · have hle := (mem_closedBall_neg_two_bounds hcb).2.1; rw [hre] at hle; linarith
    · have hle := (mem_closedBall_two_bounds hcb).1; rw [hre] at hle; linarith
  · have hsub := twoSegmentPath_image_Ioo_subset (-2 - Complex.I) (-2 * Complex.I)
      (2 - Complex.I) hz
    have him : z.im < -1 := by
      rcases hsub with (⟨s, hs, rfl⟩ | rfl) | ⟨t, ht, rfl⟩
      · rw [segment_im]; simp; linarith [show (0 : ℝ) < (s : ℝ) from hs.1]
      · simp
      · rw [segment_im]; simp; linarith [show (t : ℝ) < 1 from ht.2]
    exact ⟨him, fun hcb ↦ by linarith [(mem_closedBall_neg_two_bounds hcb).2.2.1],
      fun hcb ↦ by linarith [(mem_closedBall_two_bounds hcb).2.2.1]⟩
  · have hsub := twoSegmentPath_image_Ioo_subset (-2 - Complex.I) (-Complex.I) (1 : ℂ) hz
    have hgeom : (-1 ≤ z.im ∧ z.im < 0) ∧
        ((z.im = -1 ∧ -2 < z.re ∧ z.re ≤ 0) ∨ (0 < z.re ∧ z.re < 1)) := by
      rcases hsub with (⟨s, hs, rfl⟩ | rfl) | ⟨t, ht, rfl⟩
      · have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
        have hre : (_root_.Path.segment (-2 - Complex.I) (-Complex.I) s).re =
            -2 + 2 * (s : ℝ) := by rw [segment_re]; simp; ring
        have him : (_root_.Path.segment (-2 - Complex.I) (-Complex.I) s).im = -1 := by
          rw [segment_im]; simp; ring
        refine ⟨⟨by linarith, by linarith⟩, Or.inl ⟨him, ?_, ?_⟩⟩ <;> rw [hre] <;> linarith
      · exact ⟨⟨by simp, by simp⟩, Or.inl ⟨by simp, by simp, by simp⟩⟩
      · have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
        have hre : (_root_.Path.segment (-Complex.I) (1 : ℂ) t).re = (t : ℝ) := by
          rw [segment_re]; simp
        have him : (_root_.Path.segment (-Complex.I) (1 : ℂ) t).im = -1 + (t : ℝ) := by
          rw [segment_im]; simp; ring
        refine ⟨⟨by linarith, by linarith⟩, Or.inr ⟨?_, ?_⟩⟩ <;> rw [hre] <;> linarith
    refine ⟨hgeom.1, fun hcb ↦ ?_, fun hcb ↦ ?_⟩
    · rcases hgeom.2 with ⟨him, hgt, _⟩ | ⟨hgt, _⟩
      · have := congrArg Complex.re ((mem_closedBall_neg_two_bounds hcb).2.2.2.2.2 him)
        norm_num at this; linarith
      · linarith [(mem_closedBall_neg_two_bounds hcb).2.1]
    · have hle := (mem_closedBall_two_bounds hcb).1
      rcases hgeom.2 with ⟨_, _, hle0⟩ | ⟨_, hlt1⟩ <;> linarith

private lemma jg4CrossPath_disjoint {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (jg4CrossPath i '' Ioo (0 : unitInterval) 1)
      (jg4CrossPath j '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
  have hi := (jg4CrossPath_im_and_outside i hzi).1
  have hj := (jg4CrossPath_im_and_outside j hzj).1
  fin_cases i <;> fin_cases j <;> dsimp only [jg4ImBound] at hi hj <;>
    first | exact absurd rfl hij | linarith

private def CrossMatch {V₁ V₂ : Type*} (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) :
    Fin 4 → V₁ → V₂ → Prop
  | 0, a, b => a = u₁ ∧ b = v₁
  | 1, a, b => a = u₂ ∧ b = v₃
  | 2, a, b => a = u₃ ∧ b = v₂
  | 3, a, b => a = u₃ ∧ b = v₃

private lemma crossMatch_unique {V₁ V₂ : Type*} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    {i : Fin 4} {a a' : V₁} {b b' : V₂}
    (h1 : CrossMatch u₁ u₂ u₃ v₁ v₂ v₃ i a b)
    (h2 : CrossMatch u₁ u₂ u₃ v₁ v₂ v₃ i a' b') : a = a' ∧ b = b' := by
  fin_cases i <;> exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- **Planarity of Construction 4 (`joinG4`)**: if `G₁` and `G₂` admit boundary disc drawings with
boundary triples `[u₁, u₂, u₃]` and `[v₁, v₂, v₃]`, then `joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃` is
topologically planar. -/
theorem joinG4_isTopologicallyPlanar {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂)
    (hdraw₁ : G₁.HasBoundaryDiscDrawing [u₁, u₂, u₃])
    (hdraw₂ : G₂.HasBoundaryDiscDrawing [v₁, v₂, v₃]) :
    (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsTopologicallyPlanar := by
  classical
  have hrot : Circle.IsStrictCyclicList
      [Circle.exp (Real.pi / 2), -1, Circle.exp (-Real.pi / 2), 1] := by
    simpa [List.rotate] using (PaperLib.Circle.isStrictCyclicList_rotate
      [1, Circle.exp (Real.pi / 2), -1, Circle.exp (-Real.pi / 2)] 1).mpr
      PaperLib.Circle.isStrictCyclicList_cardinal
  let L₁ : List Circle := [Circle.exp (Real.pi / 2), Circle.exp (-Real.pi / 2), 1]
  let L₂ : List Circle := [Circle.exp (Real.pi / 2), -1, Circle.exp (-Real.pi / 2)]
  have hL₁ : Circle.IsStrictCyclicList L₁ :=
    hrot.of_sublist (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ .slnil))))
  have hL₂ : Circle.IsStrictCyclicList L₂ :=
    hrot.of_sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil))))
  obtain ⟨ν₁, γ₁, hD₁, hcb_v₁, hcb_e₁, hmap₁⟩ := exists_isPlanarDrawing_closedBall
    (hasBoundaryDiscDrawing_swap_last hdraw₁) hL₁ rfl (-2 : ℂ) one_pos
  obtain ⟨ν₂, γ₂, hD₂, hcb_v₂, hcb_e₂, hmap₂⟩ := exists_isPlanarDrawing_closedBall
    (hasBoundaryDiscDrawing_swap_last hdraw₂) hL₂ rfl (2 : ℂ) one_pos
  have hexp_pos : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hexp_neg : ((Circle.exp (-Real.pi / 2) : Circle) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp, neg_div, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    simp
  simp only [L₁, List.map_cons, List.map_nil, Complex.ofReal_one, one_mul, hexp_pos, hexp_neg,
    Circle.coe_one, List.cons.injEq, and_true] at hmap₁
  simp only [L₂, List.map_cons, List.map_nil, Complex.ofReal_one, one_mul, hexp_pos, hexp_neg,
    Circle.coe_neg, Circle.coe_one, List.cons.injEq, and_true] at hmap₂
  have hu1 : ν₁ u₁ = -2 + Complex.I := hmap₁.1
  have hu3 : ν₁ u₃ = -2 - Complex.I := by simpa [sub_eq_add_neg] using hmap₁.2.1
  have hu2 : ν₁ u₂ = -1 := by simpa [show (-2 : ℂ) + 1 = -1 by norm_num] using hmap₁.2.2
  have hv1 : ν₂ v₁ = 2 + Complex.I := hmap₂.1
  have hv3 : ν₂ v₃ = 1 := by simpa [show (2 : ℂ) + -1 = 1 by norm_num] using hmap₂.2.1
  have hv2 : ν₂ v₂ = 2 - Complex.I := by simpa [sub_eq_add_neg] using hmap₂.2.2
  let ν : V₁ ⊕ V₂ → ℂ := Sum.elim ν₁ ν₂
  have hν : Injective ν := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (hD₁.injective_vertex hab)
    · have hab' : ν₁ a = ν₂ b := hab
      exact (closedBall_neg_two_disjoint_two (hcb_v₁ a) (hab' ▸ hcb_v₂ b)).elim
    · have hab' : ν₂ a = ν₁ b := hab
      exact (closedBall_neg_two_disjoint_two (hcb_v₁ b) (hab' ▸ hcb_v₂ a)).elim
    · exact congrArg Sum.inr (hD₂.injective_vertex hab)
  let crossPath : ∀ (a : V₁) (b : V₂),
      (a = u₁ ∧ b = v₁) ∨ (a = u₂ ∧ b = v₃) ∨ (a = u₃ ∧ b = v₂) ∨ (a = u₃ ∧ b = v₃) →
      _root_.Path (ν₁ a) (ν₂ b) := fun a b h ↦
    if h1 : a = u₁ ∧ b = v₁ then
      (jg4CrossPath 0).cast (by rw [h1.1, hu1]; rfl) (by rw [h1.2, hv1]; rfl)
    else if h2 : a = u₂ ∧ b = v₃ then
      (jg4CrossPath 1).cast (by rw [h2.1, hu2]; rfl) (by rw [h2.2, hv3]; rfl)
    else if h3 : a = u₃ ∧ b = v₂ then
      (jg4CrossPath 2).cast (by rw [h3.1, hu3]; rfl) (by rw [h3.2, hv2]; rfl)
    else
      have h4 : a = u₃ ∧ b = v₃ := by rcases h with h' | h' | h' | h' <;> tauto
      (jg4CrossPath 3).cast (by rw [h4.1, hu3]; rfl) (by rw [h4.2, hv3]; rfl)
  have hcross_spec : ∀ (a : V₁) (b : V₂)
      (h : (a = u₁ ∧ b = v₁) ∨ (a = u₂ ∧ b = v₃) ∨ (a = u₃ ∧ b = v₂) ∨ (a = u₃ ∧ b = v₃)),
      Injective (crossPath a b h) ∧
        ∃ i : Fin 4, CrossMatch u₁ u₂ u₃ v₁ v₂ v₃ i a b ∧
          crossPath a b h '' Ioo (0 : unitInterval) 1 =
            jg4CrossPath i '' Ioo (0 : unitInterval) 1 := by
    intro a b h
    dsimp only [crossPath]
    split_ifs with h1 h2 h3
    · exact ⟨fun s t hst ↦ jg4CrossPath_injective 0 (by simpa [_root_.Path.cast_coe] using hst),
        0, h1, by ext z; simp [_root_.Path.cast_coe]⟩
    · exact ⟨fun s t hst ↦ jg4CrossPath_injective 1 (by simpa [_root_.Path.cast_coe] using hst),
        1, h2, by ext z; simp [_root_.Path.cast_coe]⟩
    · exact ⟨fun s t hst ↦ jg4CrossPath_injective 2 (by simpa [_root_.Path.cast_coe] using hst),
        2, h3, by ext z; simp [_root_.Path.cast_coe]⟩
    · exact ⟨fun s t hst ↦ jg4CrossPath_injective 3 (by simpa [_root_.Path.cast_coe] using hst),
        3, by rcases h with h' | h' | h' | h' <;> tauto, by ext z; simp [_root_.Path.cast_coe]⟩
  let G := joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃
  let γ : ∀ ⦃x y : V₁ ⊕ V₂⦄, G.Adj x y → _root_.Path (ν x) (ν y) := fun x y ↦
    match x, y with
    | .inl a, .inl b => fun h ↦
      γ₁ (deleteEdges_adj.mp ((joinG4_adj_inl_inl G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp h)).1
    | .inr a, .inr b => fun h ↦
      γ₂ (deleteEdges_adj.mp ((joinG4_adj_inr_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp h)).1
    | .inl a, .inr b => fun h ↦
      crossPath a b ((joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp h)
    | .inr b, .inl a => fun h ↦
      (crossPath a b ((joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp h.symm)).symm
  have hγ_inj : ∀ ⦃x y : V₁ ⊕ V₂⦄ (h : G.Adj x y), Injective (γ h) := by
    rintro (a | b) (a' | b') h
    · exact hD₁.injective_arc _
    · exact (hcross_spec a b' ((joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b').mp h)).1
    · exact path_injective_symm
        (hcross_spec a' b ((joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a' b).mp h.symm)).1
    · exact hD₂.injective_arc _
  have hγ_class : ∀ ⦃x y : V₁ ⊕ V₂⦄ (h : G.Adj x y),
      (∃ (a b : V₁) (hab : G₁.Adj a b),
        s(x, y) = s(.inl a, .inl b) ∧ γ h '' Ioo (0 : unitInterval) 1 = γ₁ hab '' Ioo 0 1) ∨
      (∃ (a b : V₂) (hab : G₂.Adj a b),
        s(x, y) = s(.inr a, .inr b) ∧ γ h '' Ioo (0 : unitInterval) 1 = γ₂ hab '' Ioo 0 1) ∨
      (∃ (i : Fin 4) (a : V₁) (b : V₂),
        s(x, y) = s(.inl a, .inr b) ∧ CrossMatch u₁ u₂ u₃ v₁ v₂ v₃ i a b ∧
          γ h '' Ioo (0 : unitInterval) 1 = jg4CrossPath i '' Ioo (0 : unitInterval) 1) := by
    rintro (a | b) (a' | b') h
    · exact Or.inl ⟨a, a', _, rfl, rfl⟩
    · obtain ⟨_, i, hcm, heq⟩ := hcross_spec a b'
        ((joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b').mp h)
      exact Or.inr (Or.inr ⟨i, a, b', rfl, hcm, heq⟩)
    · obtain ⟨_, i, hcm, heq⟩ := hcross_spec a' b
        ((joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a' b).mp h.symm)
      exact Or.inr (Or.inr ⟨i, a', b, Sym2.eq_swap, hcm, path_symm_image_Ioo.trans heq⟩)
    · exact Or.inr (Or.inl ⟨b, b', _, rfl, rfl⟩)
  refine IsPlanarDrawing.of_unsymmetrized hν γ hγ_inj ?_ ?_
  · intro x y h w hw
    rcases hγ_class h with ⟨a, b, hab, _, heq⟩ | ⟨a, b, hab, _, heq⟩ | ⟨i, _, _, _, _, heq⟩ <;>
      rw [heq] at hw <;> rcases w with c | c
    · exact hD₁.vertex_notMem_image_Ioo hab c hw
    · exact closedBall_neg_two_disjoint_two (hcb_e₁ hab (image_subset_range _ _ hw)) (hcb_v₂ c)
    · exact closedBall_neg_two_disjoint_two (hcb_v₁ c) (hcb_e₂ hab (image_subset_range _ _ hw))
    · exact hD₂.vertex_notMem_image_Ioo hab c hw
    · exact (jg4CrossPath_im_and_outside i hw).2.1 (hcb_v₁ c)
    · exact (jg4CrossPath_im_and_outside i hw).2.2 (hcb_v₂ c)
  · intro x y x' y' h h' hne
    rcases hγ_class h with ⟨a, b, hab, hs, heq⟩ | ⟨a, b, hab, hs, heq⟩ |
        ⟨i, a, b, hs, hcm, heq⟩ <;>
      rcases hγ_class h' with ⟨a', b', hab', hs', heq'⟩ | ⟨a', b', hab', hs', heq'⟩ |
        ⟨j, a', b', hs', hcm', heq'⟩ <;>
      rw [heq, heq']
    · refine hD₁.disjoint_image_Ioo hab hab' fun he ↦ hne ?_
      rw [hs, hs']; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
    · exact Set.disjoint_left.mpr fun z h1 h2 ↦ closedBall_neg_two_disjoint_two
        (hcb_e₁ hab (image_subset_range _ _ h1)) (hcb_e₂ hab' (image_subset_range _ _ h2))
    · exact Set.disjoint_left.mpr fun z h1 h2 ↦
        (jg4CrossPath_im_and_outside j h2).2.1 (hcb_e₁ hab (image_subset_range _ _ h1))
    · exact Set.disjoint_left.mpr fun z h1 h2 ↦ closedBall_neg_two_disjoint_two
        (hcb_e₁ hab' (image_subset_range _ _ h2)) (hcb_e₂ hab (image_subset_range _ _ h1))
    · refine hD₂.disjoint_image_Ioo hab hab' fun he ↦ hne ?_
      rw [hs, hs']; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
    · exact Set.disjoint_left.mpr fun z h1 h2 ↦
        (jg4CrossPath_im_and_outside j h2).2.2 (hcb_e₂ hab (image_subset_range _ _ h1))
    · exact Set.disjoint_left.mpr fun z h1 h2 ↦
        (jg4CrossPath_im_and_outside i h1).2.1 (hcb_e₁ hab' (image_subset_range _ _ h2))
    · exact Set.disjoint_left.mpr fun z h1 h2 ↦
        (jg4CrossPath_im_and_outside i h1).2.2 (hcb_e₂ hab' (image_subset_range _ _ h2))
    · by_cases hij : i = j
      · subst hij; obtain ⟨rfl, rfl⟩ := crossMatch_unique hcm hcm'
        exact absurd (hs.trans hs'.symm) hne
      · exact jg4CrossPath_disjoint hij

end JoinG4Planarity

/-! ### 2. 4-criticality and Theorem 2.4 for `joinG4` -/

section JoinG4Criticality

private lemma joinG4_deleteEdge_colorable3_of_parts {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    {e : Sym2 (V₁ ⊕ V₂)} (f₁ : V₁ → Fin 3) (f₂ : V₂ → Fin 3)
    (hf₁ : ∀ ⦃a b : V₁⦄, (G₁.deleteEdges {s(u₁, u₂)}).Adj a b →
      s(Sum.inl a, Sum.inl b) ≠ e → f₁ a ≠ f₁ b)
    (hf₂ : ∀ ⦃a b : V₂⦄, (G₂.deleteEdges {s(v₁, v₂)}).Adj a b →
      s(Sum.inr a, Sum.inr b) ≠ e → f₂ a ≠ f₂ b)
    (h11 : s(Sum.inl u₁, Sum.inr v₁) ≠ e → f₁ u₁ ≠ f₂ v₁)
    (h23 : s(Sum.inl u₂, Sum.inr v₃) ≠ e → f₁ u₂ ≠ f₂ v₃)
    (h32 : s(Sum.inl u₃, Sum.inr v₂) ≠ e → f₁ u₃ ≠ f₂ v₂)
    (h33 : s(Sum.inl u₃, Sum.inr v₃) ≠ e → f₁ u₃ ≠ f₂ v₃) :
    ((joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges {e}).Colorable 3 := by
  refine ⟨Coloring.mk (Sum.elim f₁ f₂) fun {x y} hxy ↦ ?_⟩
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
  rcases hxy with ⟨hadj, hne⟩
  rcases x with a | a <;> rcases y with b | b
  · exact hf₁ ((joinG4_adj_inl_inl G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp hadj) hne
  · rcases (joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp hadj with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h11 hne, h23 hne, h32 hne, h33 hne]
  · have hne' : s(Sum.inl b, Sum.inr a) ≠ e := by rwa [Sym2.eq_swap]
    rcases (joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ b a).mp hadj.symm with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(h11 hne').symm, (h23 hne').symm, (h32 hne').symm, (h33 hne').symm]
  · exact hf₂ ((joinG4_adj_inr_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp hadj) hne

private lemma joinG4_deleteEdge_colorable3_comm {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    {e : Sym2 (V₁ ⊕ V₂)}
    (h : ((joinG4 G₂ G₁ v₁ v₂ v₃ u₁ u₂ u₃).deleteEdges {e.map Sum.swap}).Colorable 3) :
    ((joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges {e}).Colorable 3 := by
  refine h.of_hom { toFun := Sum.swap, map_rel' := fun {x y} hxy ↦ ?_ }
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy ⊢
  refine ⟨?_, fun heq ↦ hxy.2 ?_⟩
  · rcases x with a | b <;> rcases y with a' | b'
    · simpa [joinG4_adj_inl_inl, joinG4_adj_inr_inr] using hxy.1
    · rw [Sum.swap_inl, Sum.swap_inr, SimpleGraph.adj_comm]
      have h1 := hxy.1; simp only [joinG4_adj_inl_inr] at h1 ⊢; tauto
    · rw [Sum.swap_inr, Sum.swap_inl]
      have h1 := hxy.1.symm; simp only [joinG4_adj_inl_inr] at h1 ⊢; tauto
    · simpa [joinG4_adj_inr_inr, joinG4_adj_inl_inl] using hxy.1
  · have hswap : ∀ z : Sym2 (V₁ ⊕ V₂), (z.map Sum.swap).map Sum.swap = z := fun z ↦ by
      induction z using Sym2.ind with | _ a b => simp [Sym2.map_mk]
    simpa [hswap, Sym2.map_mk] using congrArg (Sym2.map Sum.swap) heq

private lemma joinG4_deleteEdge_colorable3_inl_side {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃)
    {a b : V₁} (hab : (G₁.deleteEdges {s(u₁, u₂)}).Adj a b) :
    ((joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges {s(Sum.inl a, Sum.inl b)}).Colorable 3 := by
  have hab₁ : G₁.Adj a b := (deleteEdges_adj.mp hab).1
  have hne12 : s(a, b) ≠ s(u₁, u₂) := (deleteEdges_adj.mp hab).2
  by_cases he23 : s(a, b) = s(u₂, u₃)
  · obtain ⟨C₁, hc₁1, hc₁2, hc₁3⟩ :=
      exists_coloring_delete_snd hcrit₁ hu12 hu23 hu13 (by decide : (2 : Fin 3) ≠ 1)
    obtain ⟨C₂, hc₂1, hc₂2, hc₂3⟩ :=
      exists_coloring_delete_fst hcrit₂ hv12 hv23 hv13 (by decide : (0 : Fin 3) ≠ 2)
    refine joinG4_deleteEdge_colorable3_of_parts C₁ C₂ (fun x y hxy hne ↦ ?_)
      (fun x y hxy _ ↦ C₂.valid hxy) (fun _ ↦ by rw [hc₁1, hc₂1]; decide)
      (fun _ ↦ by rw [hc₁2, hc₂3]; decide) (fun _ ↦ by rw [hc₁3, hc₂2]; decide)
      (fun _ ↦ by rw [hc₁3, hc₂3]; decide)
    refine C₁.valid (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hxy).1, fun h ↦ hne ?_⟩)
    rw [← he23] at h
    simpa [Sym2.map_mk] using congrArg (Sym2.map (Sum.inl (β := V₂))) h
  · obtain ⟨C₁, hc₁1, hc₁2, hc₁3⟩ := exists_coloring_delete_other hcrit₁ hu12 hu23
      (G₁.mem_edgeSet.mpr hab₁) hne12 he23 (by decide : (0 : Fin 3) ≠ 1)
    have hvalid₁ : ∀ ⦃x y : V₁⦄, (G₁.deleteEdges {s(u₁, u₂)}).Adj x y →
        s(Sum.inl (β := V₂) x, Sum.inl y) ≠ s(Sum.inl a, Sum.inl b) → C₁ x ≠ C₁ y := by
      intro x y hxy hne
      refine C₁.valid (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hxy).1, fun h ↦ hne ?_⟩)
      simpa [Sym2.map_mk] using congrArg (Sym2.map (Sum.inl (β := V₂))) h
    obtain ⟨c₃, hc3_ne1, hc3_neu3⟩ : ∃ c₃ : Fin 3, (1 : Fin 3) ≠ c₃ ∧ C₁ u₃ ≠ c₃ := by
      match h3 : C₁ u₃ with
      | 0 => exact ⟨2, by decide, by decide⟩
      | 1 => exact absurd h3 hc₁3
      | 2 => exact ⟨0, by decide, by decide⟩
    obtain ⟨C₂, hc₂1, hc₂2, hc₂3⟩ :=
      exists_coloring_delete_fst hcrit₂ hv12 hv23 hv13 hc3_ne1
    refine joinG4_deleteEdge_colorable3_of_parts C₁ C₂ hvalid₁ (fun x y hxy _ ↦ C₂.valid hxy)
      (fun _ ↦ by rw [hc₁1, hc₂1]; decide) (fun _ ↦ by rw [hc₁2, hc₂3]; exact hc3_ne1)
      (fun _ ↦ by rw [hc₂2]; exact hc₁3) (fun _ ↦ by rw [hc₂3]; exact hc3_neu3)

private lemma joinG4_deleteEdge_colorable3_u2v3 {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃) :
    ((joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges {s(Sum.inl u₂, Sum.inr v₃)}).Colorable 3 := by
  obtain ⟨C₁, hc₁1, _, hc₁3⟩ :=
    exists_coloring_delete_fst hcrit₁ hu12 hu23 hu13 (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨C₂, hc₂1, hc₂2, hc₂3⟩ :=
    exists_coloring_delete_fst hcrit₂ hv12 hv23 hv13 (by decide : (2 : Fin 3) ≠ 0)
  refine joinG4_deleteEdge_colorable3_of_parts C₁ C₂ (fun x y hxy _ ↦ C₁.valid hxy)
    (fun x y hxy _ ↦ C₂.valid hxy) (fun _ ↦ by rw [hc₁1, hc₂1]; decide)
    (fun hne ↦ absurd rfl hne) (fun _ ↦ by rw [hc₁3, hc₂2]; decide)
    (fun _ ↦ by rw [hc₁3, hc₂3]; decide)

/-- **3-noncolorability in Construction 4 (`joinG4`)**: if neither `G₁` nor `G₂` is 3-colorable
along the 2-edge paths `u₁ ~ u₂ ~ u₃` (`u₁ ≠ u₃`) and `v₁ ~ v₂ ~ v₃` (`v₁ ≠ v₃`), then
`joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃` is not 3-colorable. -/
theorem joinG4_not_colorable3 {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂)
    (hnot₁ : ¬ G₁.Colorable 3) (hnot₂ : ¬ G₂.Colorable 3)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃) :
    ¬ (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Colorable 3 := by
  rintro ⟨C⟩
  let C₁ : (G₁.deleteEdges {s(u₁, u₂)}).Coloring (Fin 3) :=
    Coloring.mk (fun a ↦ C (.inl a)) fun hab ↦
      C.valid ((joinG4_adj_inl_inl G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ _ _).mpr hab)
  let C₂ : (G₂.deleteEdges {s(v₁, v₂)}).Coloring (Fin 3) :=
    Coloring.mk (fun b ↦ C (.inr b)) fun hab ↦
      C.valid ((joinG4_adj_inr_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ _ _).mpr hab)
  have hu12_eq : C (.inl u₁) = C (.inl u₂) :=
    eq_of_coloring_deleteEdges_of_not_colorable hnot₁ hu12 C₁
  have hv12_eq : C (.inr v₁) = C (.inr v₂) :=
    eq_of_coloring_deleteEdges_of_not_colorable hnot₂ hv12 C₂
  have hne_u23 : s(u₂, u₃) ≠ s(u₁, u₂) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [hu12.ne h1.symm, hu13 h2.symm]
  have hne_v23 : s(v₂, v₃) ≠ s(v₁, v₂) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [hv12.ne h1.symm, hv13 h2.symm]
  have hc12 : C (.inl u₂) ≠ C (.inr v₂) := by
    rw [← hu12_eq, ← hv12_eq]; exact C.valid (by simp)
  have hc_u3_u2 : C (.inl u₃) ≠ C (.inl u₂) := (C.valid (by simp [hu23, hne_u23])).symm
  have hc_u3_v2 : C (.inl u₃) ≠ C (.inr v₂) := C.valid (by simp)
  have hc_v3_u2 : C (.inr v₃) ≠ C (.inl u₂) := (C.valid (by simp)).symm
  have hc_v3_v2 : C (.inr v₃) ≠ C (.inr v₂) := (C.valid (by simp [hv23, hne_v23])).symm
  have hc_u3_v3 : C (.inl u₃) ≠ C (.inr v₃) := C.valid (by simp)
  have hfour : ∀ a b c d : Fin 3,
      a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d → False := fun a b c d ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  exact hfour _ _ _ _ hc12 hc_u3_u2 hc_u3_v2 hc_v3_u2 hc_v3_v2 hc_u3_v3

private lemma joinG4_deleteEdge_colorable3_cross {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ u₃ : V₁} {v₁ v₂ v₃ : V₂}
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃)
    {a : V₁} {b : V₂} (hab : (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj (.inl a) (.inr b)) :
    ((joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).deleteEdges {s(Sum.inl a, Sum.inr b)}).Colorable 3 := by
  rcases (joinG4_adj_inl_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨C₁, hc₁1, hc₁2, hc₁3⟩ :=
      exists_coloring_delete_fst hcrit₁ hu12 hu23 hu13 (by decide : (0 : Fin 3) ≠ 1)
    obtain ⟨C₂, hc₂1, hc₂2, hc₂3⟩ :=
      exists_coloring_delete_fst hcrit₂ hv12 hv23 hv13 (by decide : (0 : Fin 3) ≠ 2)
    refine joinG4_deleteEdge_colorable3_of_parts C₁ C₂ (fun x y hxy _ ↦ C₁.valid hxy)
      (fun x y hxy _ ↦ C₂.valid hxy) (fun hne ↦ absurd rfl hne)
      (fun _ ↦ by rw [hc₁2, hc₂3]; decide) (fun _ ↦ by rw [hc₁3, hc₂2]; decide)
      (fun _ ↦ by rw [hc₁3, hc₂3]; decide)
  · exact joinG4_deleteEdge_colorable3_u2v3 hcrit₁ hcrit₂ hu12 hu23 hu13 hv12 hv23 hv13
  · refine joinG4_deleteEdge_colorable3_comm ?_
    simpa [Sym2.map_mk, Sym2.eq_swap] using
      joinG4_deleteEdge_colorable3_u2v3 hcrit₂ hcrit₁ hv12 hv23 hv13 hu12 hu23 hu13
  · obtain ⟨C₁, hc₁1, hc₁2, hc₁3⟩ :=
      exists_coloring_delete_fst hcrit₁ hu12 hu23 hu13 (by decide : (0 : Fin 3) ≠ 1)
    obtain ⟨C₂, hc₂1, hc₂2, hc₂3⟩ :=
      exists_coloring_delete_fst hcrit₂ hv12 hv23 hv13 (by decide : (2 : Fin 3) ≠ 1)
    refine joinG4_deleteEdge_colorable3_of_parts C₁ C₂ (fun x y hxy _ ↦ C₁.valid hxy)
      (fun x y hxy _ ↦ C₂.valid hxy) (fun _ ↦ by rw [hc₁1, hc₂1]; decide)
      (fun _ ↦ by rw [hc₁2, hc₂3]; decide) (fun _ ↦ by rw [hc₁3, hc₂2]; decide)
      (fun hne ↦ absurd rfl hne)

/-- **Edge-chromatic 4-criticality of Construction 4 (`joinG4`)**: if `G₁` and `G₂` are
4-edge-chromatic-critical along `u₁ ~ u₂ ~ u₃` (`u₁ ≠ u₃`) and `v₁ ~ v₂ ~ v₃` (`v₁ ≠ v₃`), then
`joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃` is 4-edge-chromatic-critical. -/
theorem joinG4_isEdgeChromaticCritical {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂)
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃) :
    (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsEdgeChromaticCritical 4 := by
  rw [isEdgeChromaticCritical_four_iff]
  have hnot₁ := (isEdgeChromaticCritical_four_iff.mp hcrit₁).1
  have hnot₂ := (isEdgeChromaticCritical_four_iff.mp hcrit₂).1
  refine ⟨joinG4_not_colorable3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ hnot₁ hnot₂ hu12 hu23 hu13
    hv12 hv23 hv13, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ x y =>
  have hadj := (mem_edgeSet _).mp he
  rcases x with a | a <;> rcases y with b | b
  · exact joinG4_deleteEdge_colorable3_inl_side hcrit₁ hcrit₂ hu12 hu23 hu13 hv12 hv23 hv13
      ((joinG4_adj_inl_inl G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp hadj)
  · exact joinG4_deleteEdge_colorable3_cross hcrit₁ hcrit₂ hu12 hu23 hu13 hv12 hv23 hv13 hadj
  · rw [Sym2.eq_swap]
    exact joinG4_deleteEdge_colorable3_cross hcrit₁ hcrit₂ hu12 hu23 hu13 hv12 hv23 hv13 hadj.symm
  · refine joinG4_deleteEdge_colorable3_comm ?_
    simpa [Sym2.map_mk] using joinG4_deleteEdge_colorable3_inl_side hcrit₂ hcrit₁
      hv12 hv23 hv13 hu12 hu23 hu13 ((joinG4_adj_inr_inr G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ a b).mp hadj)

/-- **4-critical planarity of `joinG4`**: if `G₁` and `G₂` are 4-edge-chromatic-critical graphs
admitting boundary disc drawings along `[u₁, u₂, u₃]` and `[v₁, v₂, v₃]` with `u₁ ~ u₂ ~ u₃`
and `v₁ ~ v₂ ~ v₃`, then `joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃` is both 4-edge-chromatic-critical
and topologically planar. -/
theorem joinG4_isEdgeChromaticCritical_and_planar {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂)
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4) (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃)
    (hdraw₁ : G₁.HasBoundaryDiscDrawing [u₁, u₂, u₃])
    (hdraw₂ : G₂.HasBoundaryDiscDrawing [v₁, v₂, v₃]) :
    (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsEdgeChromaticCritical 4 ∧
      (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).IsTopologicallyPlanar := by
  have hu13 : u₁ ≠ u₃ := fun h ↦ (List.nodup_cons.mp hdraw₁.nodup).1 (by simp [h])
  have hv13 : v₁ ≠ v₃ := fun h ↦ (List.nodup_cons.mp hdraw₂.nodup).1 (by simp [h])
  exact ⟨joinG4_isEdgeChromaticCritical G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ hcrit₁ hcrit₂
      hu12 hu23 hu13 hv12 hv23 hv13,
    joinG4_isTopologicallyPlanar G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ hdraw₁ hdraw₂⟩

end JoinG4Criticality

end Papers.arxiv_1508_07526

end
