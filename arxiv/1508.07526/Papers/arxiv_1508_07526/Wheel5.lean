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

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
public import PaperLib.Topology.JordanCurve.PlanarGraph.DiscDrawing
public import Papers.arxiv_1508_07526.DiscHelpers

import PaperLib.Topology.JordanCurve.PlanarGraph.CircleMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_1508_07526.ColoringUtils

/-!
# 4-Edge-Chromatic-Criticality and Closed-Disc Planar Drawing of `W₅`

Proves that the 5-wheel `SimpleGraph.wheelGraph 5` is 4-edge-chromatic-critical and admits a
closed-disc planar drawing with `[some 0, some 1, some 2]` in cyclic order on the unit circle.
-/

public section

namespace Papers.arxiv_1508_07526

open Complex Metric Set SimpleGraph
open scoped unitInterval

private lemma segment_symm_subset_Ioo (a b : ℂ) {z : ℂ}
    (hz : z ∈ _root_.Path.segment b a '' Ioo (0 : unitInterval) 1) :
    z ∈ _root_.Path.segment a b '' Ioo (0 : unitInterval) 1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩,
    ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, ?_⟩
  simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  module

private lemma segment_mem_closedBall_zero {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (hb : b ∈ closedBall (0 : ℂ) 1) (t : unitInterval) :
    _root_.Path.segment a b t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at ha hb ⊢
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  calc
    ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖
        ≤ ‖(1 - (t : ℝ)) • a‖ + ‖(t : ℝ) • b‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          Real.norm_of_nonneg ht0]
    _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by nlinarith
    _ = 1 := by ring

private lemma segment_re_im (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re ∧
    (_root_.Path.segment a b t).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
  simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma isStrictCyclicList_cardinal3 :
    Circle.IsStrictCyclicList [1, Circle.exp (Real.pi / 2), -1] :=
  PaperLib.Circle.isStrictCyclicList_cardinal.of_sublist (by simp)

private lemma cycleGraph5_adj_add_one (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  fin_cases i <;> decide

private lemma eq_add_one_or_eq_add_one_of_cycleGraph5_adj {i j : Fin 5}
    (h : (cycleGraph 5).Adj i j) : j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- The 5-wheel `wheelGraph 5` is 4-edge-chromatic-critical. -/
theorem wheelGraph5_isEdgeChromaticCritical :
    (wheelGraph 5).IsEdgeChromaticCritical 4 := by
  rw [isEdgeChromaticCritical_four_iff]
  refine ⟨?_, fun e he ↦ ?_⟩
  · rintro ⟨C⟩
    refine false_of_odd_cycle_fin3_avoiding (k := 2)
      (f := fun i : Fin 5 ↦ C (some i)) (z := C none) ?_ ?_
    · intro i
      exact (C.valid (wheelGraph_adj_none_some 5 i)).symm
    · intro i
      exact C.valid ((wheelGraph_adj_some_some 5 i (i + 1)).mpr (cycleGraph5_adj_add_one i))
  · let rot (j : Fin 5) : wheelGraph 5 ≃g wheelGraph 5 :=
      { toFun := Option.map (· + j)
        invFun := Option.map (· - j)
        left_inv := fun x ↦ by cases x <;> simp [add_sub_cancel_right]
        right_inv := fun x ↦ by cases x <;> simp [sub_add_cancel]
        map_rel_iff' := fun {x y} ↦ by
          rcases x with _ | a <;> rcases y with _ | b
          · rfl
          · simp [wheelGraph_adj_none_some]
          · simp [adj_comm, wheelGraph_adj_none_some]
          · change (wheelGraph 5).Adj (some (a + j)) (some (b + j)) ↔
              (wheelGraph 5).Adj (some a) (some b)
            rw [wheelGraph_adj_some_some, wheelGraph_adj_some_some]
            constructor
            · intro h
              rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj h with h1 | h2
              · have : b = a + 1 := by
                  calc b = (b + j) - j := (add_sub_cancel_right b j).symm
                  _ = (a + j + 1) - j := by rw [h1]
                  _ = a + 1 := by abel
                subst this
                exact cycleGraph5_adj_add_one a
              · have : a = b + 1 := by
                  calc a = (a + j) - j := (add_sub_cancel_right a j).symm
                  _ = (b + j + 1) - j := by rw [h2]
                  _ = b + 1 := by abel
                subst this
                exact (cycleGraph5_adj_add_one b).symm
            · intro h
              rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj h with h1 | h2
              · subst h1
                rw [show a + 1 + j = a + j + 1 by abel]
                exact cycleGraph5_adj_add_one (a + j)
              · subst h2
                rw [show b + 1 + j = b + j + 1 by abel]
                exact (cycleGraph5_adj_add_one (b + j)).symm }
    have hrot_del : ∀ (j : Fin 5) (e' : Sym2 (Option (Fin 5))),
        ((wheelGraph 5).deleteEdges {e'}).Colorable 3 →
        ((wheelGraph 5).deleteEdges {e'.map (rot j)}).Colorable 3 := fun j e' ⟨C⟩ ↦ by
      refine ⟨Coloring.mk (fun x ↦ C ((rot j).symm x)) fun {x y} hxy ↦ ?_⟩
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy
      refine C.valid (deleteEdges_adj.mpr ⟨(rot j).symm.map_rel_iff.mpr hadj, fun h ↦ hne ?_⟩)
      rw [Set.mem_singleton_iff] at h ⊢
      have hmap := congrArg (Sym2.map (rot j)) h
      have hid : Sym2.map (rot j) s((rot j).symm x, (rot j).symm y) = s(x, y) := by
        simp [Sym2.map_mk]
      rwa [hid] at hmap
    let cSpoke : Option (Fin 5) → Fin 3 := fun x ↦ Option.elim x 0 ![0, 1, 2, 1, 2]
    have hcSpoke : ((wheelGraph 5).deleteEdges {s(none, some 0)}).Colorable 3 := by
      refine ⟨Coloring.mk cSpoke fun {x y} hxy ↦ ?_⟩
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy
      rcases x with _ | a <;> rcases y with _ | b
      · exact False.elim (wheelGraph_adj_none_none 5 hadj)
      · fin_cases b
        · exact False.elim (hne rfl)
        all_goals decide
      · fin_cases a
        · exact False.elim (hne Sym2.eq_swap)
        all_goals decide
      · rw [wheelGraph_adj_some_some] at hadj
        rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj hadj with h1 | h2
        · subst h1; fin_cases a <;> decide
        · subst h2; fin_cases b <;> decide
    let cRim : Option (Fin 5) → Fin 3 := fun x ↦ Option.elim x 0 ![1, 1, 2, 1, 2]
    have hcRim : ((wheelGraph 5).deleteEdges {s(some 0, some 1)}).Colorable 3 := by
      refine ⟨Coloring.mk cRim fun {x y} hxy ↦ ?_⟩
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy
      rcases x with _ | a <;> rcases y with _ | b
      · exact False.elim (wheelGraph_adj_none_none 5 hadj)
      · fin_cases b <;> decide
      · fin_cases a <;> decide
      · rw [wheelGraph_adj_some_some] at hadj
        rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj hadj with h1 | h2
        · subst h1; fin_cases a
          · exact False.elim (hne rfl)
          all_goals decide
        · subst h2; fin_cases b
          · exact False.elim (hne Sym2.eq_swap)
          all_goals decide
    induction e using Sym2.ind with | _ x y =>
    have hadj : (wheelGraph 5).Adj x y := (mem_edgeSet _).mp he
    rcases x with _ | a <;> rcases y with _ | b
    · exact False.elim (wheelGraph_adj_none_none 5 hadj)
    · have hmap : s(none, some b) = s(none, some (0 : Fin 5)).map (rot b) := by
        simp [Sym2.map_mk, rot]
      rw [hmap]
      exact hrot_del b _ hcSpoke
    · have hmap : s(some a, none) = s(none, some (0 : Fin 5)).map (rot a) := by
        rw [Sym2.eq_swap]; simp [Sym2.map_mk, rot]
      rw [hmap]
      exact hrot_del a _ hcSpoke
    · rw [wheelGraph_adj_some_some] at hadj
      rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj hadj with h1 | h2
      · subst h1
        have hmap : s(some a, some (a + 1)) = s(some (0 : Fin 5), some 1).map (rot a) := by
          simp [Sym2.map_mk, rot, add_comm]
        rw [hmap]
        exact hrot_del a _ hcRim
      · subst h2
        have hmap : s(some (b + 1), some b) = s(some (0 : Fin 5), some 1).map (rot b) := by
          rw [Sym2.eq_swap]; simp [Sym2.map_mk, rot, add_comm]
        rw [hmap]
        exact hrot_del b _ hcRim

private noncomputable def w5Pos : Option (Fin 5) → ℂ
  | none => 0
  | some 0 => 1
  | some 1 => Complex.I
  | some 2 => -1
  | some 3 => -Complex.I
  | some 4 => (1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I

private lemma w5Pos_mem_closedBall (x : Option (Fin 5)) : w5Pos x ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  rcases x with _ | i
  · simp [w5Pos]
  · fin_cases i
    on_goal 5 =>
      dsimp only [w5Pos]
      calc
        ‖(1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I‖
            ≤ ‖(1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = 1 := by simp; norm_num
    all_goals simp [w5Pos]

private lemma w5Pos_re (x : Option (Fin 5)) :
    (w5Pos x).re = Option.elim x 0 ![1, 0, -1, 0, 1 / 2] := by
  rcases x with _ | i
  · simp [w5Pos]
  · fin_cases i <;> simp [w5Pos]

private lemma w5Pos_im (x : Option (Fin 5)) :
    (w5Pos x).im = Option.elim x 0 ![0, 1, 0, -1, -(1 / 2)] := by
  rcases x with _ | i
  · simp [w5Pos]
  · fin_cases i <;> simp [w5Pos]

private lemma w5Pos_injective : Function.Injective w5Pos := by
  intro x y hxy
  have hre := congrArg Complex.re hxy
  have him := congrArg Complex.im hxy
  rw [w5Pos_re x, w5Pos_re y] at hre
  rw [w5Pos_im x, w5Pos_im y] at him
  rcases x with _ | a <;> rcases y with _ | b
  · rfl
  · fin_cases b <;> (exfalso; dsimp at hre him; linarith)
  · fin_cases a <;> (exfalso; dsimp at hre him; linarith)
  · fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; dsimp at hre him; linarith)

private noncomputable def w5Tag (z : ℂ) : ℕ :=
  if 0 < z.re ∧ z.re < 1 ∧ z.im = 0 then 0
  else if z.re = 0 ∧ 0 < z.im ∧ z.im < 1 then 1
  else if -1 < z.re ∧ z.re < 0 ∧ z.im = 0 then 2
  else if z.re = 0 ∧ -1 < z.im ∧ z.im < 0 then 3
  else if 0 < z.re ∧ z.re < 1 / 2 ∧ z.im = -z.re then 4
  else if 0 < z.re ∧ 0 < z.im then 5
  else if z.re < 0 ∧ 0 < z.im then 6
  else if z.re < 0 ∧ z.im < 0 then 7
  else if 0 < z.re ∧ z.im < 0 ∧ z.re + z.im < 0 then 8
  else if 0 < z.re ∧ z.im < 0 ∧ 0 < z.re + z.im then 9
  else 10

private def w5Idx : Option (Fin 5) → Fin 6
  | none => 0
  | some i => ⟨i.val + 1, by omega⟩

private def w5EdgeIdx (x y : Option (Fin 5)) : ℕ :=
  match min (w5Idx x) (w5Idx y), max (w5Idx x) (w5Idx y) with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 3
  | 0, 5 => 4
  | 1, 2 => 5
  | 2, 3 => 6
  | 3, 4 => 7
  | 4, 5 => 8
  | 1, 5 => 9
  | _, _ => 10

private lemma w5Tag_vertex (v : Option (Fin 5)) : w5Tag (w5Pos v) = 10 := by
  have hre := w5Pos_re v
  have him := w5Pos_im v
  rcases v with _ | i
  on_goal 2 => fin_cases i
  all_goals
    dsimp at hre him ⊢
    rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
      ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
      ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
      ite_eq_right (fun ⟨_, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _⟩ ↦ by linarith),
      ite_eq_right (fun ⟨_, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
      ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith)]

private lemma w5EdgeIdx_lt {x y : Option (Fin 5)} (hadj : (wheelGraph 5).Adj x y) :
    w5EdgeIdx x y < 10 := by
  rcases x with _ | a <;> rcases y with _ | b
  · exact False.elim (wheelGraph_adj_none_none 5 hadj)
  · fin_cases b <;> decide
  · fin_cases a <;> decide
  · rw [wheelGraph_adj_some_some] at hadj
    rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj hadj with h1 | h2
    · subst h1; fin_cases a <;> decide
    · subst h2; fin_cases b <;> decide

private def w5EdgeOfIdx : ℕ → Sym2 (Option (Fin 5))
  | 0 => s(none, some 0)
  | 1 => s(none, some 1)
  | 2 => s(none, some 2)
  | 3 => s(none, some 3)
  | 4 => s(none, some 4)
  | 5 => s(some 0, some 1)
  | 6 => s(some 1, some 2)
  | 7 => s(some 2, some 3)
  | 8 => s(some 3, some 4)
  | _ => s(some 4, some 0)

private lemma w5EdgeOfIdx_w5EdgeIdx {x y : Option (Fin 5)} (hadj : (wheelGraph 5).Adj x y) :
    w5EdgeOfIdx (w5EdgeIdx x y) = s(x, y) := by
  rcases x with _ | a <;> rcases y with _ | b
  · exact False.elim (wheelGraph_adj_none_none 5 hadj)
  · fin_cases b <;> decide
  · fin_cases a <;> decide
  · rw [wheelGraph_adj_some_some] at hadj
    rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj hadj with h1 | h2
    · subst h1; fin_cases a <;> decide
    · subst h2; fin_cases b <;> decide

private lemma w5Tag_eq_0 {z : ℂ} (h1 : 0 < z.re) (h2 : z.re < 1) (h3 : z.im = 0) : w5Tag z = 0 := by
  rw [w5Tag, ite_eq_left ⟨h1, h2, h3⟩]

private lemma w5Tag_eq_1 {z : ℂ} (h1 : z.re = 0) (h2 : 0 < z.im) (h3 : z.im < 1) : w5Tag z = 1 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma w5Tag_eq_2 {z : ℂ} (h1 : -1 < z.re) (h2 : z.re < 0) (h3 : z.im = 0) :
    w5Tag z = 2 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma w5Tag_eq_3 {z : ℂ} (h1 : z.re = 0) (h2 : -1 < z.im) (h3 : z.im < 0) :
    w5Tag z = 3 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_left ⟨h1, h2, h3⟩]

private lemma w5Tag_eq_4 {z : ℂ} (h1 : 0 < z.re) (h2 : z.re < 1 / 2) (h3 : z.im = -z.re) :
    w5Tag z = 4 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma w5Tag_eq_5 {z : ℂ} (h1 : 0 < z.re) (h2 : 0 < z.im) : w5Tag z = 5 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2⟩]

private lemma w5Tag_eq_6 {z : ℂ} (h1 : z.re < 0) (h2 : 0 < z.im) : w5Tag z = 6 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2⟩]

private lemma w5Tag_eq_7 {z : ℂ} (h1 : z.re < 0) (h2 : z.im < 0) : w5Tag z = 7 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2⟩]

private lemma w5Tag_eq_8 {z : ℂ} (h1 : 0 < z.re) (h2 : z.im < 0) (h3 : z.re + z.im < 0) :
    w5Tag z = 8 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma w5Tag_eq_9 {z : ℂ} (h1 : 0 < z.re) (h2 : z.im < 0) (h3 : 0 < z.re + z.im) :
    w5Tag z = 9 := by
  rw [w5Tag, ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma w5Tag_segment_lt {x y : Option (Fin 5)}
    (hadj : (wheelGraph 5).Adj x y) (hlt : w5Idx x < w5Idx y) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (w5Pos x) (w5Pos y) '' Ioo (0 : unitInterval) 1) :
    w5Tag z = w5EdgeIdx x y := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hre : (_root_.Path.segment (w5Pos x) (w5Pos y) t).re =
      (1 - (t : ℝ)) * (w5Pos x).re + (t : ℝ) * (w5Pos y).re := (segment_re_im _ _ _).1
  have him : (_root_.Path.segment (w5Pos x) (w5Pos y) t).im =
      (1 - (t : ℝ)) * (w5Pos x).im + (t : ℝ) * (w5Pos y).im := (segment_re_im _ _ _).2
  rw [w5Pos_re x, w5Pos_re y] at hre
  rw [w5Pos_im x, w5Pos_im y] at him
  rcases x with _ | a <;> rcases y with _ | b
  · exact False.elim (wheelGraph_adj_none_none 5 hadj)
  · fin_cases b <;> dsimp at hre him ⊢
    · rw [show w5EdgeIdx none (some 0) = 0 by decide]
      exact w5Tag_eq_0 (by linarith) (by linarith) (by linarith)
    · rw [show w5EdgeIdx none (some 1) = 1 by decide]
      exact w5Tag_eq_1 (by linarith) (by linarith) (by linarith)
    · rw [show w5EdgeIdx none (some 2) = 2 by decide]
      exact w5Tag_eq_2 (by linarith) (by linarith) (by linarith)
    · rw [show w5EdgeIdx none (some 3) = 3 by decide]
      exact w5Tag_eq_3 (by linarith) (by linarith) (by linarith)
    · rw [show w5EdgeIdx none (some 4) = 4 by decide]
      exact w5Tag_eq_4 (by linarith) (by linarith) (by linarith)
  · exfalso; simp [w5Idx] at hlt
  · rw [wheelGraph_adj_some_some] at hadj
    rcases eq_add_one_or_eq_add_one_of_cycleGraph5_adj hadj with h1 | h2
    · subst h1
      fin_cases a <;> dsimp at hre him ⊢
      · rw [show w5EdgeIdx (some 0) (some 1) = 5 by decide]
        exact w5Tag_eq_5 (by linarith) (by linarith)
      · rw [show w5EdgeIdx (some 1) (some 2) = 6 by decide]
        exact w5Tag_eq_6 (by linarith) (by linarith)
      · rw [show w5EdgeIdx (some 2) (some 3) = 7 by decide]
        exact w5Tag_eq_7 (by linarith) (by linarith)
      · rw [show w5EdgeIdx (some 3) (some 4) = 8 by decide]
        exact w5Tag_eq_8 (by linarith) (by linarith) (by linarith)
      · exfalso; revert hlt; decide
    · subst h2
      fin_cases b <;> dsimp at hre him ⊢
      · exfalso; revert hlt; decide
      · exfalso; revert hlt; decide
      · exfalso; revert hlt; decide
      · exfalso; revert hlt; decide
      · rw [show w5EdgeIdx (some 0) (some 4) = 9 by decide]
        exact w5Tag_eq_9 (by linarith) (by linarith) (by linarith)

private lemma w5Tag_segment {x y : Option (Fin 5)} (hadj : (wheelGraph 5).Adj x y) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (w5Pos x) (w5Pos y) '' Ioo (0 : unitInterval) 1) :
    w5Tag z = w5EdgeIdx x y := by
  rcases lt_trichotomy (w5Idx x) (w5Idx y) with hlt | heq | hgt
  · exact w5Tag_segment_lt hadj hlt hz
  · exfalso
    rcases x with _ | a <;> rcases y with _ | b
    · exact wheelGraph_adj_none_none 5 hadj
    · rw [Fin.ext_iff] at heq; dsimp [w5Idx] at heq; omega
    · rw [Fin.ext_iff] at heq; dsimp [w5Idx] at heq; omega
    · have hab : a = b := Fin.ext <| by
        dsimp only [w5Idx] at heq
        exact Nat.succ.inj (Fin.ext_iff.mp heq)
      exact hadj.ne (congrArg some hab)
  · rw [show w5EdgeIdx x y = w5EdgeIdx y x by dsimp only [w5EdgeIdx]; rw [min_comm, max_comm]]
    exact w5Tag_segment_lt hadj.symm hgt (segment_symm_subset_Ioo (w5Pos y) (w5Pos x) hz)

/-- The 5-wheel `wheelGraph 5` admits a closed-disc planar drawing with
`[some 0, some 1, some 2]` in cyclic order on the unit circle boundary. -/
theorem wheelGraph5_hasBoundaryDiscDrawing :
    (wheelGraph 5).HasBoundaryDiscDrawing [some 0, some 1, some 2] := by
  let γ : ∀ ⦃x y : Option (Fin 5)⦄, (wheelGraph 5).Adj x y →
      _root_.Path (w5Pos x) (w5Pos y) :=
    fun x y _ ↦ _root_.Path.segment (w5Pos x) (w5Pos y)
  have hP : (wheelGraph 5).IsPlanarDrawing w5Pos γ := by
    refine isPlanarDrawing_iff.mpr ⟨w5Pos_injective,
      fun _ _ hadj ↦ _root_.Path.segment_injective_of_ne (w5Pos_injective.ne hadj.ne),
      fun _ _ _ ↦ by dsimp only [γ]; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
      fun x y hadj w hw ↦ ?_,
      fun x y x' y' hadj hadj' hne ↦ ?_⟩
    · have ht := w5Tag_segment hadj hw
      rw [w5Tag_vertex] at ht
      have hlt := w5EdgeIdx_lt hadj
      omega
    · refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
      have ht₁ := w5Tag_segment hadj hz
      have ht₂ := w5Tag_segment hadj' hz'
      have heq : w5EdgeIdx x y = w5EdgeIdx x' y' := ht₁.symm.trans ht₂
      have hs := congrArg w5EdgeOfIdx heq
      rw [w5EdgeOfIdx_w5EdgeIdx hadj, w5EdgeOfIdx_w5EdgeIdx hadj'] at hs
      exact hne hs
  refine PaperLib.SimpleGraph.hasBoundaryDiscDrawing_iff.mpr ⟨w5Pos, γ,
    PaperLib.SimpleGraph.isBoundaryDiscDrawing_iff.mpr
      ⟨PaperLib.SimpleGraph.isClosedDiscDrawing_iff.mpr
        ⟨hP, w5Pos_mem_closedBall, fun x y _ _ hz ↦ by
          dsimp only [γ] at hz
          obtain ⟨t, rfl⟩ := hz
          exact segment_mem_closedBall_zero (w5Pos_mem_closedBall x)
            (w5Pos_mem_closedBall y) t⟩,
      [1, Circle.exp (Real.pi / 2), -1], isStrictCyclicList_cardinal3, ?_⟩⟩
  have hexp : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  simp [w5Pos, hexp]

end Papers.arxiv_1508_07526
