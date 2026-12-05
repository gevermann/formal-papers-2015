module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03819.SyncDynPartition
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid-Corner Obstacles and Counterexample to Literal Lemma `lem:matchIfD`

This module complements `SyncDynPartition.lean` with:

* **Counterexample to literal Lemma `lem:matchIfD`** (`main.tex:445–463`):
  `lemMatchIfDCounterA`, `lemMatchIfDCounterB`, and `lem_matchIfD_counterexample` construct a
  `2 × 2 × 2` pair of moving curves in `ℝ` at `ε = 1` where `(d, u) ∉ R⁺` holds and
  `syncDynFrechetDist A B = 1`, yet no `SyncDynBimonotone` (and hence no `SyncDynMatching`)
  achieves cost `≤ 1`.
* **Grid-corner obstacles `o_{i,j,k}`** (`main.tex:476–482`):
  `gridObstacleNbhd`, `gridObstacle`, `exists_mem_gridObstacle` (via Lemma `thm:convex`), and
  `gridObstacleCover`.

## Main definitions

* `lemMatchIfDCounterA`, `lemMatchIfDCounterB`: explicit `2 × 2` moving curves in `ℝ`.
* `gridObstacleNbhd`, `gridObstacle`, `gridObstacleCover`: finite grid-corner obstacle cover.

## Main results

* `lem_matchIfD_counterexample`: counterexample to literal Lemma `lem:matchIfD`.
* `mem_gridObstacle_self`, `gridObstacle_subset_nbhd`, `exists_mem_gridObstacle`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 4.2 (`main.tex:445–482`).
-/

public section

namespace Papers.arxiv_1507_03819

/-! ## Counterexample to Literal Lemma `lem:matchIfD` (`main.tex:445–463`) -/

section CounterexampleLemma5

private def clampIcc' (N : ℕ) (x : ℝ) : ParamIcc N :=
  ⟨max 0 (min (N : ℝ) x), le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_left _ _)⟩

private theorem continuous_clampIcc' (N : ℕ) : Continuous (clampIcc' N) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clampIcc'_eq {N : ℕ} (x : ParamIcc N) : clampIcc' N x.1 = x := by
  apply Subtype.ext
  change max 0 (min (N : ℝ) x.1) = x.1
  rw [min_eq_right x.2.2, max_eq_right x.2.1]

/-- Explicit `2 × 2` moving curve `A` in `ℝ` for the counterexample to literal
Lemma `lem:matchIfD`. -/
def lemMatchIfDCounterA : QuadMesh 2 2 ℝ where
  vertex i k :=
    match k.1 with
    | 0 => if i.1 = 2 then 1 else 0
    | 1 => 0
    | _ => if i.1 = 0 then 1 else -1

/-- Explicit `2 × 2` moving curve `B` in `ℝ` for the counterexample to literal
Lemma `lem:matchIfD`. -/
def lemMatchIfDCounterB : QuadMesh 2 2 ℝ where
  vertex j k :=
    match k.1 with
    | 0 => if j.1 = 0 then 0 else 2
    | 1 => 1
    | _ => if j.1 = 2 then 0 else 1

private theorem counterA_eval_slice0 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    lemMatchIfDCounterA.eval x 0 = max (x - 1) 0 := by
  rw [QuadMesh.eval_eq_pwlEval_x]
  have hrow : (fun i => pwlEval 2 (fun k => lemMatchIfDCounterA.vertex i k) 0) =
      fun i : Fin 3 => if i.1 = 2 then (1 : ℝ) else 0 := funext fun i => by
    have h := pwlEval_grid 2 (fun k => lemMatchIfDCounterA.vertex i k) 0
    simpa [lemMatchIfDCounterA] using h
  rw [hrow]
  by_cases hx1 : x ≤ 1
  · rw [pwlEval_cell (N := 2) (k := 0) (by norm_num) _ (by simpa using hx.1) (by simpa using hx1)]
    rw [max_eq_right (by linarith)]; norm_num
  · push Not at hx1
    rw [pwlEval_cell (N := 2) (k := 1) (by norm_num) _ (by simpa using hx1.le)
      (by norm_num; exact hx.2)]
    rw [max_eq_left (by linarith)]; norm_num

private theorem counterA_eval_slice1 (x : ℝ) : lemMatchIfDCounterA.eval x 1 = 0 := by
  have := norm_pwlEval_le (N := 2)
    (v := fun i => pwlEval 2 (fun k => lemMatchIfDCounterA.vertex i k) 1) (M := 0)
    (fun i => by
      have h := pwlEval_grid 2 (fun k => lemMatchIfDCounterA.vertex i k) 1
      have h1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
      rw [h1] at h; rw [h]; simp [lemMatchIfDCounterA]) x
  rw [← QuadMesh.eval_eq_pwlEval_x] at this
  exact norm_le_zero_iff.mp this

private theorem counterA_eval_slice2 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    lemMatchIfDCounterA.eval x 2 = 1 - 2 * min x 1 := by
  rw [QuadMesh.eval_eq_pwlEval_x]
  have hrow : (fun i => pwlEval 2 (fun k => lemMatchIfDCounterA.vertex i k) 2) =
      fun i : Fin 3 => if i.1 = 0 then (1 : ℝ) else -1 := funext fun i => by
    have h := pwlEval_grid 2 (fun k => lemMatchIfDCounterA.vertex i k) 2
    have h2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
    rw [h2] at h; rw [h]; rfl
  rw [hrow]
  by_cases hx1 : x ≤ 1
  · rw [pwlEval_cell (N := 2) (k := 0) (by norm_num) _ (by simpa using hx.1) (by simpa using hx1)]
    rw [min_eq_left hx1]; simp only [smul_eq_mul]; norm_num; ring
  · push Not at hx1
    rw [pwlEval_cell (N := 2) (k := 1) (by norm_num) _ (by simpa using hx1.le)
      (by norm_num; exact hx.2)]
    rw [min_eq_right hx1.le]; simp only [smul_eq_mul]; norm_num

private theorem counterB_eval_slice0 {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    lemMatchIfDCounterB.eval y 0 = 2 * min y 1 := by
  rw [QuadMesh.eval_eq_pwlEval_x]
  have hrow : (fun j => pwlEval 2 (fun k => lemMatchIfDCounterB.vertex j k) 0) =
      fun j : Fin 3 => if j.1 = 0 then (0 : ℝ) else 2 := funext fun j => by
    have h := pwlEval_grid 2 (fun k => lemMatchIfDCounterB.vertex j k) 0
    simpa [lemMatchIfDCounterB] using h
  rw [hrow]
  by_cases hy1 : y ≤ 1
  · rw [pwlEval_cell (N := 2) (k := 0) (by norm_num) _ (by simpa using hy.1) (by simpa using hy1)]
    rw [min_eq_left hy1]; simp only [smul_eq_mul]; norm_num; ring
  · push Not at hy1
    rw [pwlEval_cell (N := 2) (k := 1) (by norm_num) _ (by simpa using hy1.le)
      (by norm_num; exact hy.2)]
    rw [min_eq_right hy1.le]; simp only [smul_eq_mul]; norm_num; ring

private theorem counterB_eval_slice1 {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    lemMatchIfDCounterB.eval y 1 = 1 := by
  rw [QuadMesh.eval_eq_pwlEval_x]
  have hrow : (fun j => pwlEval 2 (fun k => lemMatchIfDCounterB.vertex j k) 1) =
      fun _ : Fin 3 => (1 : ℝ) := funext fun j => by
    have h := pwlEval_grid 2 (fun k => lemMatchIfDCounterB.vertex j k) 1
    have h1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
    rw [h1] at h; rw [h]; rfl
  rw [hrow]
  by_cases hy1 : y ≤ 1
  · rw [pwlEval_cell (N := 2) (k := 0) (by norm_num) _ (by simpa using hy.1) (by simpa using hy1)]
    simp only [smul_eq_mul]; ring
  · push Not at hy1
    rw [pwlEval_cell (N := 2) (k := 1) (by norm_num) _ (by simpa using hy1.le)
      (by norm_num; exact hy.2)]
    simp only [smul_eq_mul]; ring

private theorem counterB_eval_slice2 {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    lemMatchIfDCounterB.eval y 2 = 1 - max (y - 1) 0 := by
  rw [QuadMesh.eval_eq_pwlEval_x]
  have hrow : (fun j => pwlEval 2 (fun k => lemMatchIfDCounterB.vertex j k) 2) =
      fun j : Fin 3 => if j.1 = 2 then (0 : ℝ) else 1 := funext fun j => by
    have h := pwlEval_grid 2 (fun k => lemMatchIfDCounterB.vertex j k) 2
    have h2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
    rw [h2] at h; rw [h]; rfl
  rw [hrow]
  by_cases hy1 : y ≤ 1
  · rw [pwlEval_cell (N := 2) (k := 0) (by norm_num) _ (by simpa using hy.1) (by simpa using hy1)]
    rw [max_eq_right (by linarith)]; simp only [smul_eq_mul]; norm_num
  · push Not at hy1
    rw [pwlEval_cell (N := 2) (k := 1) (by norm_num) _ (by simpa using hy1.le)
      (by norm_num; exact hy.2)]
    rw [max_eq_left (by linarith)]; simp only [smul_eq_mul]; norm_num

private theorem counter_eval_lt_one {x y t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2)
    (hy : y ∈ Set.Icc (0 : ℝ) 2) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ‖lemMatchIfDCounterA.eval x t - lemMatchIfDCounterB.eval y t‖ > 1 ↔
      2 * min y 1 - max (x - 1) 0 > 1 := by
  have hA : lemMatchIfDCounterA.eval x t = (1 - t) * max (x - 1) 0 := by
    have ha := lemMatchIfDCounterA.eval_affine_t (j := 0) (by norm_num) x (t₁ := 0) (t₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := 1 - t) (b := t)
      (by linarith) ht0 (by ring)
    have hlin : (1 - t) * (0 : ℝ) + t * 1 = t := by ring
    rw [hlin, counterA_eval_slice0 hx, counterA_eval_slice1 x] at ha
    simpa [smul_eq_mul] using ha
  have hB : lemMatchIfDCounterB.eval y t = (1 - t) * (2 * min y 1) + t := by
    have hb := lemMatchIfDCounterB.eval_affine_t (j := 0) (by norm_num) y (t₁ := 0) (t₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := 1 - t) (b := t)
      (by linarith) ht0 (by ring)
    have hlin : (1 - t) * (0 : ℝ) + t * 1 = t := by ring
    rw [hlin, counterB_eval_slice0 hy, counterB_eval_slice1 hy] at hb
    simpa [smul_eq_mul] using hb
  rw [hA, hB, Real.norm_eq_abs]
  have hle1 : (1 - t) * max (x - 1) 0 - ((1 - t) * (2 * min y 1) + t) ≤ 1 := by
    have hm1 : max (x - 1) 0 ≤ 1 := max_le (by linarith [hx.2]) (by norm_num)
    have hm2 : 0 ≤ min y 1 := le_min hy.1 (by norm_num)
    nlinarith
  have hsub : ((1 - t) * (2 * min y 1) + t) - (1 - t) * max (x - 1) 0 =
      1 + (1 - t) * (2 * min y 1 - max (x - 1) 0 - 1) := by ring
  rw [abs_sub_comm, gt_iff_lt, lt_abs]
  constructor
  · rintro (hpos | hneg)
    · rw [hsub] at hpos; nlinarith
    · linarith
  · intro h; left; rw [hsub]; nlinarith

private theorem counter_eval_gt_one {x y t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2)
    (hy : y ∈ Set.Icc (0 : ℝ) 2) (ht1 : 1 < t) (ht2 : t ≤ 2) :
    ‖lemMatchIfDCounterA.eval x t - lemMatchIfDCounterB.eval y t‖ > 1 ↔
      2 * min x 1 - max (y - 1) 0 > 1 := by
  set u := t - 1
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hA : lemMatchIfDCounterA.eval x t = u * (1 - 2 * min x 1) := by
    have ha := lemMatchIfDCounterA.eval_affine_t (j := 1) (by norm_num) x (t₁ := 1) (t₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := 1 - u) (b := u)
      (by linarith) hu0.le (by ring)
    have hlin : (1 - u) * (1 : ℝ) + u * 2 = t := by dsimp only [u]; ring
    rw [hlin, counterA_eval_slice1 x, counterA_eval_slice2 hx] at ha
    simpa [smul_eq_mul] using ha
  have hB : lemMatchIfDCounterB.eval y t = 1 - u * max (y - 1) 0 := by
    have hb := lemMatchIfDCounterB.eval_affine_t (j := 1) (by norm_num) y (t₁ := 1) (t₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := 1 - u) (b := u)
      (by linarith) hu0.le (by ring)
    have hlin : (1 - u) * (1 : ℝ) + u * 2 = t := by dsimp only [u]; ring
    rw [hlin, counterB_eval_slice1 hy, counterB_eval_slice2 hy] at hb
    simp only [smul_eq_mul] at hb
    rw [hb]; ring
  rw [hA, hB, Real.norm_eq_abs]
  have hle1 : u * (1 - 2 * min x 1) - (1 - u * max (y - 1) 0) ≤ 1 := by
    have hm1 : 0 ≤ min x 1 := le_min hx.1 (by norm_num)
    have hm2 : max (y - 1) 0 ≤ 1 := max_le (by linarith [hy.2]) (by norm_num)
    nlinarith
  have hsub : (1 - u * max (y - 1) 0) - u * (1 - 2 * min x 1) =
      1 + u * (2 * min x 1 - max (y - 1) 0 - 1) := by ring
  rw [abs_sub_comm, gt_iff_lt, lt_abs]
  constructor
  · rintro (hpos | hneg)
    · rw [hsub] at hpos; nlinarith
    · linarith
  · intro h; left; rw [hsub]; nlinarith

/-- **Counterexample to literal Lemma `lem:matchIfD` (`main.tex:445–463`)**:
On the `2 × 2 × 2` pair `(lemMatchIfDCounterA, lemMatchIfDCounterB)` in `ℝ` at `ε = 1`, there
exists a finite connected obstacle cover `C` with `¬obsRelTrans C.all (obsD 2 2) (obsU 2 2)` and
`syncDynFrechetDist A B = 1`, yet NO `SyncDynBimonotone` (and hence NO `SyncDynMatching`) attains
cost `≤ 1`. -/
theorem lem_matchIfD_counterexample :
    ∃ (C : ObstacleCover lemMatchIfDCounterA lemMatchIfDCounterB 1),
      ¬obsRelTrans C.all (obsD 2 2) (obsU 2 2) ∧
      syncDynFrechetDist lemMatchIfDCounterA lemMatchIfDCounterB = 1 ∧
      (∀ Γ : SyncDynBimonotone 2 2 2,
        1 < bimonotoneSyncDynCost lemMatchIfDCounterA lemMatchIfDCounterB Γ) ∧
      (∀ μ : SyncDynMatching 2 2 2,
        1 < matchingCost lemMatchIfDCounterA lemMatchIfDCounterB μ.toHomeomorph) := by
  let A := lemMatchIfDCounterA
  let B := lemMatchIfDCounterB
  let ob : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 2 ∧ p.2.1 ∈ Set.Icc (0 : ℝ) 2 ∧
      0 ≤ p.2.2 ∧ p.2.2 < 1 ∧ 2 * min p.2.1 1 - max (p.1 - 1) 0 > 1}
  let oa : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 2 ∧ p.2.1 ∈ Set.Icc (0 : ℝ) 2 ∧
      1 < p.2.2 ∧ p.2.2 ≤ 2 ∧ 2 * min p.1 1 - max (p.2.1 - 1) 0 > 1}
  have hob_conn : IsPreconnected ob := by
    have hstar : ∀ p ∈ ob, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • p + s • ((0 : ℝ), (2 : ℝ), (0 : ℝ)) ∈ ob := by
      intro p hp s hs
      simp only [ob, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul, mul_zero, add_zero] at hp ⊢
      refine ⟨⟨by nlinarith [hp.1.1, hs.2], by nlinarith [hp.1.1, hp.1.2, hs.1, hs.2]⟩,
        ⟨by nlinarith [hp.2.1.1, hs.1, hs.2], by nlinarith [hp.2.1.2, hs.1, hs.2]⟩,
        by nlinarith [hp.2.2.1, hs.2], by nlinarith [hp.2.2.1, hp.2.2.2.1, hs.1, hs.2], ?_⟩
      have hmin_ge : min p.2.1 1 ≤ min ((1 - s) * p.2.1 + s * 2) 1 :=
        le_min (by nlinarith [min_le_left p.2.1 1, min_le_right p.2.1 1, hs.1, hs.2])
          (min_le_right p.2.1 1)
      have hmax_le : max ((1 - s) * p.1 - 1) 0 ≤ max (p.1 - 1) 0 :=
        max_le (by nlinarith [le_max_left (p.1 - 1) 0, hp.1.1, hs.1]) (le_max_right _ _)
      linarith [hp.2.2.2.2]
    have h0_mem : ((0 : ℝ), (2 : ℝ), (0 : ℝ)) ∈ ob := by
      simp only [ob, Set.mem_ofPred_eq]; norm_num
    intro U V hU hV hsub ⟨p₁, hp₁, hp₁U⟩ ⟨p₂, hp₂, hp₂V⟩
    have hseg : ∀ p ∈ ob, IsPreconnected
        ((fun s : ℝ => (1 - s) • p + s • ((0 : ℝ), (2 : ℝ), (0 : ℝ))) '' Set.Icc (0 : ℝ) 1) :=
      fun p _ => isPreconnected_Icc.image _
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn
    have hsub_seg : ∀ p ∈ ob,
        (fun s : ℝ => (1 - s) • p + s • ((0 : ℝ), (2 : ℝ), (0 : ℝ))) '' Set.Icc (0 : ℝ) 1 ⊆
          U ∪ V := by rintro p hp _ ⟨s, hs, rfl⟩; exact hsub (hstar p hp s hs)
    rcases hsub h0_mem with h0U | h0V
    · obtain ⟨z, ⟨s, hs, rfl⟩, hzU, hzV⟩ := hseg p₂ hp₂ U V hU hV (hsub_seg p₂ hp₂)
        ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩, h0U⟩
        ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩, hp₂V⟩
      exact ⟨_, hstar p₂ hp₂ s hs, hzU, hzV⟩
    · obtain ⟨z, ⟨s, hs, rfl⟩, hzU, hzV⟩ := hseg p₁ hp₁ U V hU hV (hsub_seg p₁ hp₁)
        ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩, hp₁U⟩
        ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩, h0V⟩
      exact ⟨_, hstar p₁ hp₁ s hs, hzU, hzV⟩
  have hoa_conn : IsPreconnected oa := by
    have hstar : ∀ p ∈ oa, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • p + s • ((2 : ℝ), (0 : ℝ), (2 : ℝ)) ∈ oa := by
      intro p hp s hs
      simp only [oa, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul, mul_zero, add_zero] at hp ⊢
      refine ⟨⟨by nlinarith [hp.1.1, hs.1, hs.2], by nlinarith [hp.1.2, hs.1, hs.2]⟩,
        ⟨by nlinarith [hp.2.1.1, hs.2], by nlinarith [hp.2.1.1, hp.2.1.2, hs.1, hs.2]⟩,
        by nlinarith [hp.2.2.1, hs.1, hs.2], by nlinarith [hp.2.2.2.1, hs.1, hs.2], ?_⟩
      have hmin_ge : min p.1 1 ≤ min ((1 - s) * p.1 + s * 2) 1 :=
        le_min (by nlinarith [min_le_left p.1 1, min_le_right p.1 1, hs.1, hs.2])
          (min_le_right p.1 1)
      have hmax_le : max ((1 - s) * p.2.1 - 1) 0 ≤ max (p.2.1 - 1) 0 :=
        max_le (by nlinarith [le_max_left (p.2.1 - 1) 0, hp.2.1.1, hs.1]) (le_max_right _ _)
      linarith [hp.2.2.2.2]
    have h0_mem : ((2 : ℝ), (0 : ℝ), (2 : ℝ)) ∈ oa := by
      simp only [oa, Set.mem_ofPred_eq]; norm_num
    intro U V hU hV hsub ⟨p₁, hp₁, hp₁U⟩ ⟨p₂, hp₂, hp₂V⟩
    have hseg : ∀ p ∈ oa, IsPreconnected
        ((fun s : ℝ => (1 - s) • p + s • ((2 : ℝ), (0 : ℝ), (2 : ℝ))) '' Set.Icc (0 : ℝ) 1) :=
      fun p _ => isPreconnected_Icc.image _
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn
    have hsub_seg : ∀ p ∈ oa,
        (fun s : ℝ => (1 - s) • p + s • ((2 : ℝ), (0 : ℝ), (2 : ℝ))) '' Set.Icc (0 : ℝ) 1 ⊆
          U ∪ V := by rintro p hp _ ⟨s, hs, rfl⟩; exact hsub (hstar p hp s hs)
    rcases hsub h0_mem with h0U | h0V
    · obtain ⟨z, ⟨s, hs, rfl⟩, hzU, hzV⟩ := hseg p₂ hp₂ U V hU hV (hsub_seg p₂ hp₂)
        ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩, h0U⟩
        ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩, hp₂V⟩
      exact ⟨_, hstar p₂ hp₂ s hs, hzU, hzV⟩
    · obtain ⟨z, ⟨s, hs, rfl⟩, hzU, hzV⟩ := hseg p₁ hp₁ U V hU hV (hsub_seg p₁ hp₁)
        ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩, hp₁U⟩
        ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩, h0V⟩
      exact ⟨_, hstar p₁ hp₁ s hs, hzU, hzV⟩
  have hcover_eq : ⋃₀ ({oa, ob} : Set (Set (ℝ × ℝ × ℝ))) =
      (Set.Icc (0 : ℝ) (2 : ℕ) ×ˢ (Set.Icc (0 : ℝ) (2 : ℕ) ×ˢ Set.Icc (0 : ℝ) (2 : ℕ))) \
        freeSpace3D A B 1 := by
    ext ⟨x, y, t⟩
    simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_sdiff, Set.mem_prod,
      mem_freeSpace3D_iff, Nat.cast_ofNat]
    constructor
    · rintro (ha | hb)
      · refine ⟨⟨ha.1, ha.2.1, by linarith [ha.2.2.1], ha.2.2.2.1⟩, fun hF => ?_⟩
        have hgt := (counter_eval_gt_one ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1).mpr ha.2.2.2.2
        linarith [hF.2.2.2]
      · refine ⟨⟨hb.1, hb.2.1, hb.2.2.1, by linarith [hb.2.2.2.1]⟩, fun hF => ?_⟩
        have hgt := (counter_eval_lt_one hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1).mpr hb.2.2.2.2
        linarith [hF.2.2.2]
    · rintro ⟨⟨hx, hy, ht0, ht2⟩, hnot⟩
      have hgt : 1 < ‖A.eval x t - B.eval y t‖ := by
        by_contra hle; push Not at hle; exact hnot ⟨hx, hy, ⟨ht0, ht2⟩, hle⟩
      rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
      · right; exact ⟨hx, hy, ht0, ht_lt, (counter_eval_lt_one hx hy ht0 ht_lt).mp hgt⟩
      · exfalso
        rw [counterA_eval_slice1 x, counterB_eval_slice1 hy] at hgt
        norm_num at hgt
      · left; exact ⟨hx, hy, ht_gt, ht2, (counter_eval_gt_one hx hy ht_gt ht2).mp hgt⟩
  let C : ObstacleCover A B 1 :=
    { inner := {oa, ob}
      inner_finite := (Set.finite_singleton ob).insert oa
      inner_preconnected := by
        rintro o (rfl | rfl)
        · exact hoa_conn
        · exact hob_conn
      sUnion_eq := hcover_eq }
  have hno_db : ¬obsRel (obsD 2 2) ob := by
    rw [obsRel_iff]
    rintro (⟨hd, hb, hconn⟩ | ⟨p, hp, q, hq, hx, hy, _⟩)
    · have hsep : obsD 2 2 ∪ ob ⊆
          {p : ℝ × ℝ × ℝ | p.2.1 < 1 / 4 ∨ 2 < p.1} ∪
          {p : ℝ × ℝ × ℝ | 1 / 4 < p.2.1 ∧ p.1 < 2} := by
        rintro p (hpd | hpb)
        · left; rw [mem_obsD_iff] at hpd; rcases hpd with ⟨_, h⟩ | ⟨h, _⟩
          · left; linarith
          · right; simpa using h
        · right
          have h1 : 2 * min p.2.1 1 - max (p.1 - 1) 0 > 1 := hpb.2.2.2.2
          have h2 : p.2.1 > 1 / 2 := by
            have := le_max_right (p.1 - 1) 0; have := min_le_left p.2.1 1; linarith
          have h3 : p.1 < 2 := by
            have := min_le_right p.2.1 1; have := le_max_left (p.1 - 1) 0; linarith
          exact ⟨by linarith, h3⟩
      have hU1 : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < 1 / 4 ∨ (2 : ℝ) < p.1} :=
        (isOpen_Iio.preimage (continuous_fst.comp continuous_snd)).union
          (isOpen_Ioi.preimage continuous_fst)
      have hU2 : IsOpen {p : ℝ × ℝ × ℝ | 1 / 4 < p.2.1 ∧ p.1 < (2 : ℝ)} :=
        (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)).inter
          (isOpen_Iio.preimage continuous_fst)
      obtain ⟨pd, hpd⟩ := hd; obtain ⟨pb, hpb⟩ := hb
      have h1 : pd ∈ {p : ℝ × ℝ × ℝ | p.2.1 < 1 / 4 ∨ (2 : ℝ) < p.1} := by
        rw [mem_obsD_iff] at hpd
        rcases hpd with ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inl (by linarith)
        · exact Or.inr (by simpa using h)
      have h2 : pb ∈ {p : ℝ × ℝ × ℝ | 1 / 4 < p.2.1 ∧ p.1 < (2 : ℝ)} := by
        have := hpb.2.2.2.2; have := le_max_right (pb.1 - 1) 0; have := min_le_left pb.2.1 1
        have := min_le_right pb.2.1 1; have := le_max_left (pb.1 - 1) 0
        exact ⟨by linarith, by linarith⟩
      obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ hU1 hU2 hsep ⟨pd, Or.inl hpd, h1⟩ ⟨pb, Or.inr hpb, h2⟩
      rcases hz1 with h | h <;> linarith [hz2.1, hz2.2]
    · have := hq.2.2.2.2; have := le_max_right (q.1 - 1) 0; have := min_le_left q.2.1 1
      have := min_le_right q.2.1 1; have := le_max_left (q.1 - 1) 0
      rw [mem_obsD_iff] at hp
      rcases hp with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · have h' : (2 : ℝ) < p.1 := by simpa using h
        linarith
  have hno_au : ¬obsRel oa (obsU 2 2) := by
    rw [obsRel_iff]
    rintro (⟨ha, hu, hconn⟩ | ⟨p, hp, q, hq, hx, hy, _⟩)
    · have hsep : oa ∪ obsU 2 2 ⊆
          {p : ℝ × ℝ × ℝ | 1 / 4 < p.1 ∧ p.2.1 < 2} ∪
          {p : ℝ × ℝ × ℝ | p.1 < 1 / 4 ∨ 2 < p.2.1} := by
        rintro p (hpa | hpu)
        · left
          have := hpa.2.2.2.2; have := le_max_right (p.2.1 - 1) 0; have := min_le_left p.1 1
          have := min_le_right p.1 1; have := le_max_left (p.2.1 - 1) 0
          exact ⟨by linarith, by linarith⟩
        · right; rw [mem_obsU_iff] at hpu; rcases hpu with ⟨h, _⟩ | ⟨_, h⟩
          · left; linarith
          · right; simpa using h
      have hU1 : IsOpen {p : ℝ × ℝ × ℝ | 1 / 4 < p.1 ∧ p.2.1 < (2 : ℝ)} :=
        (isOpen_Ioi.preimage continuous_fst).inter
          (isOpen_Iio.preimage (continuous_fst.comp continuous_snd))
      have hU2 : IsOpen {p : ℝ × ℝ × ℝ | p.1 < 1 / 4 ∨ (2 : ℝ) < p.2.1} :=
        (isOpen_Iio.preimage continuous_fst).union
          (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd))
      obtain ⟨pa, hpa⟩ := ha; obtain ⟨pu, hpu⟩ := hu
      have h1 : pa ∈ {p : ℝ × ℝ × ℝ | 1 / 4 < p.1 ∧ p.2.1 < (2 : ℝ)} := by
        have := hpa.2.2.2.2; have := le_max_right (pa.2.1 - 1) 0; have := min_le_left pa.1 1
        have := min_le_right pa.1 1; have := le_max_left (pa.2.1 - 1) 0
        exact ⟨by linarith, by linarith⟩
      have h2 : pu ∈ {p : ℝ × ℝ × ℝ | p.1 < 1 / 4 ∨ (2 : ℝ) < p.2.1} := by
        rw [mem_obsU_iff] at hpu
        rcases hpu with ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl (by linarith)
        · exact Or.inr (by simpa using h)
      obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ hU1 hU2 hsep ⟨pa, Or.inl hpa, h1⟩ ⟨pu, Or.inr hpu, h2⟩
      rcases hz2 with h | h <;> linarith [hz1.1, hz1.2]
    · have := hp.2.2.2.2; have := le_max_right (p.2.1 - 1) 0; have := min_le_left p.1 1
      have := min_le_right p.1 1; have := le_max_left (p.2.1 - 1) 0
      rw [mem_obsU_iff] at hq
      rcases hq with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · have h' : (2 : ℝ) < q.2.1 := by simpa using h
        linarith
  have hno_ab : ¬obsRel oa ob := by
    rw [obsRel_iff]
    rintro (⟨ha, hb, hconn⟩ | ⟨p, hp, q, hq, _, _, hpt⟩)
    · have hsep : oa ∪ ob ⊆
          {p : ℝ × ℝ × ℝ | (1 : ℝ) < p.2.2} ∪ {p : ℝ × ℝ × ℝ | p.2.2 < (1 : ℝ)} := by
        rintro p (hpa | hpb)
        · exact Or.inl hpa.2.2.1
        · exact Or.inr hpb.2.2.2.1
      have hU1 : IsOpen {p : ℝ × ℝ × ℝ | (1 : ℝ) < p.2.2} :=
        isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)
      have hU2 : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 < (1 : ℝ)} :=
        isOpen_Iio.preimage (continuous_snd.comp continuous_snd)
      obtain ⟨pa, hpa⟩ := ha; obtain ⟨pb, hpb⟩ := hb
      obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ hU1 hU2 hsep ⟨pa, Or.inl hpa, hpa.2.2.1⟩
        ⟨pb, Or.inr hpb, hpb.2.2.2.1⟩
      exact lt_asymm (show (1 : ℝ) < z.2.2 from hz1) (show z.2.2 < (1 : ℝ) from hz2)
    · linarith [hp.2.2.1, hq.2.2.2.1]
  have hnot_trans : ¬obsRelTrans C.all (obsD 2 2) (obsU 2 2) := by
    intro htr
    have hstep_cl : ∀ a b, obsRelOn C.all a b → (a = obsD 2 2 ∨ a = oa) →
        (b = obsD 2 2 ∨ b = oa) := by
      intro a b hab_on ha
      rw [obsRelOn_iff] at hab_on
      rcases hab_on with ⟨_, hb, hab⟩
      rw [C.mem_all_iff] at hb
      rcases ha with rfl | rfl
      · rcases hb with rfl | rfl | rfl | rfl
        · exact absurd hab (not_obsRel_obsD_obsU 2 2)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hab hno_db
      · rcases hb with rfl | rfl | rfl | rfl
        · exact absurd hab hno_au
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hab hno_ab
    have hclosed : ∀ x y, obsRelTrans C.all x y → (x = obsD 2 2 ∨ x = oa) →
        (y = obsD 2 2 ∨ y = oa) := fun x y h =>
      obsRelTrans_head_induction_on h (fun h1 => hstep_cl _ _ h1)
        (fun h1 _ ih ha => ih (hstep_cl _ _ h1 ha))
    rcases hclosed _ _ htr (Or.inl rfl) with h1 | h2
    · exact obsD_ne_obsU 2 2 h1.symm
    · have hmem : ((-1 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ obsU 2 2 :=
        mem_obsU_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
      rw [h2] at hmem; linarith [hmem.1.1]
  have hdist_eq : syncDynFrechetDist A B = 1 := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      exact hnot_trans ((thm_fdrel (by norm_num) (by norm_num) C).mp hgt)
    · refine le_syncDynFrechetDist
        ⟨SyncDynMatching.ofMonoHomeomorph 2 (MonoHomeomorph.refl 2)⟩ A B fun μ => ?_
      let t1 : ParamIcc 2 := ⟨1, by norm_num, by norm_num⟩
      have hpt := norm_sub_le_matchingCost A B μ.toHomeomorph.continuous (paramZero 2, t1)
      rw [μ.snd_eq (paramZero 2) t1] at hpt
      have hA1 := counterA_eval_slice1 (paramZero 2).1
      have hB1 := counterB_eval_slice1 (μ.toHomeomorph (paramZero 2, t1)).1.2
      change ‖A.eval (paramZero 2).1 1 - B.eval (μ.toHomeomorph (paramZero 2, t1)).1.1 1‖ ≤ _ at hpt
      rw [hA1, hB1] at hpt; norm_num at hpt; exact hpt
  have hno_bim : ∀ Γ : SyncDynBimonotone 2 2 2, 1 < bimonotoneSyncDynCost A B Γ := by
    intro Γ
    by_contra hle; push Not at hle
    have hpt := (bimonotoneSyncDynCost_le_iff A B Γ).mp hle
    let t1 : ParamIcc 2 := ⟨1, by norm_num, by norm_num⟩
    let g : ℝ → ℝ := fun r => Γ.fst (clampIcc' 1 r, t1) + Γ.snd (clampIcc' 1 r, t1)
    have hg_cont : Continuous g :=
      (Γ.fst_continuous.comp ((continuous_clampIcc' 1).prodMk continuous_const)).add
        (Γ.snd_continuous.comp ((continuous_clampIcc' 1).prodMk continuous_const))
    have hg0 : g 0 = 0 := by
      have hc : clampIcc' 1 0 = paramZero 1 := by
        simpa [paramZero_val] using clampIcc'_eq (paramZero 1)
      dsimp only [g]; rw [hc, Γ.fst_zero, Γ.snd_zero]; ring
    have hg1 : g 1 = 4 := by
      have hc : clampIcc' 1 1 = paramEnd 1 := by
        simpa [paramEnd_val] using clampIcc'_eq (paramEnd 1)
      dsimp only [g]; rw [hc, Γ.fst_one, Γ.snd_one]; norm_num
    obtain ⟨r₀, hr₀, hgr₀⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn
        (by rw [hg0, hg1]; norm_num : (2 : ℝ) ∈ Set.Icc (g 0) (g 1))
    let s₀ : ParamIcc 1 := ⟨r₀, hr₀.1, by simpa using hr₀.2⟩
    have hsum2 : Γ.fst (s₀, t1) + Γ.snd (s₀, t1) = 2 := by
      have hc : clampIcc' 1 r₀ = s₀ := clampIcc'_eq s₀
      simpa [g, hc] using hgr₀
    set x := Γ.fst (s₀, t1)
    set y := Γ.snd (s₀, t1)
    have hF1_le : 2 * min y 1 - max (x - 1) 0 ≤ 1 := by
      let φ : ℝ → ℝ := fun τ =>
        2 * min (Γ.snd (s₀, clampIcc' 2 τ)) 1 - max (Γ.fst (s₀, clampIcc' 2 τ) - 1) 0
      have hφ_cont : Continuous φ :=
        (continuous_const.mul ((Γ.snd_continuous.comp
          (continuous_const.prodMk (continuous_clampIcc' 2))).min continuous_const)).sub
          (((Γ.fst_continuous.comp
            (continuous_const.prodMk (continuous_clampIcc' 2))).sub continuous_const).max
            continuous_const)
      have hφ_le_lt : ∀ τ, 0 ≤ τ → τ < 1 → φ τ ≤ 1 := fun τ hτ0 hτ1 => by
        let tτ : ParamIcc 2 := ⟨τ, hτ0, by norm_num; linarith⟩
        have hcl : clampIcc' 2 τ = tτ := clampIcc'_eq tτ
        have hcost := hpt s₀ tτ
        by_contra hgt; push Not at hgt
        have hgt' := (counter_eval_lt_one (Γ.fst_mem s₀ tτ) (Γ.snd_mem s₀ tτ) hτ0 hτ1).mpr
          (by simpa [φ, hcl] using hgt)
        linarith
      by_contra hgt; push Not at hgt
      have hφ1 : φ 1 > 1 := by
        have hcl : clampIcc' 2 1 = t1 := clampIcc'_eq t1
        simpa [φ, hcl, x, y] using hgt
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt
        (φ 1 - 1) (by linarith)
      let τ := max 0 (1 - δ / 2)
      have hτ0 : 0 ≤ τ := le_max_left _ _
      have hτ1 : τ < 1 := max_lt (by norm_num) (by linarith)
      have hdist : dist τ 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : 1 - δ / 2 ≤ τ := le_max_right _ _
        linarith
      have hφτ := hnear hdist
      rw [Real.dist_eq] at hφτ
      have := (abs_lt.mp hφτ).1
      linarith [hφ_le_lt τ hτ0 hτ1]
    have hF2_le : 2 * min x 1 - max (y - 1) 0 ≤ 1 := by
      let ψ : ℝ → ℝ := fun τ =>
        2 * min (Γ.fst (s₀, clampIcc' 2 τ)) 1 - max (Γ.snd (s₀, clampIcc' 2 τ) - 1) 0
      have hψ_cont : Continuous ψ :=
        (continuous_const.mul ((Γ.fst_continuous.comp
          (continuous_const.prodMk (continuous_clampIcc' 2))).min continuous_const)).sub
          (((Γ.snd_continuous.comp
            (continuous_const.prodMk (continuous_clampIcc' 2))).sub continuous_const).max
            continuous_const)
      have hψ_le_gt : ∀ τ, 1 < τ → τ ≤ 2 → ψ τ ≤ 1 := fun τ hτ1 hτ2 => by
        let tτ : ParamIcc 2 := ⟨τ, by linarith, by simpa using hτ2⟩
        have hcl : clampIcc' 2 τ = tτ := clampIcc'_eq tτ
        have hcost := hpt s₀ tτ
        by_contra hgt; push Not at hgt
        have hgt' := (counter_eval_gt_one (Γ.fst_mem s₀ tτ) (Γ.snd_mem s₀ tτ) hτ1 hτ2).mpr
          (by simpa [ψ, hcl] using hgt)
        linarith
      by_contra hgt; push Not at hgt
      have hψ1 : ψ 1 > 1 := by
        have hcl : clampIcc' 2 1 = t1 := clampIcc'_eq t1
        simpa [ψ, hcl, x, y] using hgt
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt
        (ψ 1 - 1) (by linarith)
      let τ := min 2 (1 + δ / 2)
      have hτ1 : 1 < τ := lt_min (by norm_num) (by linarith)
      have hτ2 : τ ≤ 2 := min_le_left _ _
      have hdist : dist τ 1 < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : τ ≤ 1 + δ / 2 := min_le_right _ _
        linarith
      have hψτ := hnear hdist
      rw [Real.dist_eq] at hψτ
      have := (abs_lt.mp hψτ).1
      linarith [hψ_le_gt τ hτ1 hτ2]
    rcases le_total x 1 with hx1 | hx1
    · have hy1 : 1 ≤ y := by linarith
      rw [min_eq_right hy1, max_eq_right (by linarith)] at hF1_le; linarith
    · have hy1 : y ≤ 1 := by linarith
      rw [min_eq_right hx1, max_eq_right (by linarith)] at hF2_le; linarith
  refine ⟨C, hnot_trans, hdist_eq, hno_bim, fun μ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := exists_bimonotone_le_matchingCost A B μ
  exact lt_of_lt_of_le (hno_bim Γ) hΓ

end CounterexampleLemma5

/-! ## Grid-Corner Obstacles `o_{i,j,k}` (`main.tex:476–482`) -/

section GridObstacles

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The 2-cell neighborhood of grid point `(i, j, k)` intersected with `[0, P] × [0, Q] × [0, T]`
(`main.tex:480`). -/
def gridObstacleNbhd (P Q T : ℕ) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    Set (ℝ × ℝ × ℝ) :=
  (Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)) ∩
    (Set.Icc ((i : ℝ) - 1) ((i : ℝ) + 1) ×ˢ
      (Set.Icc ((j : ℝ) - 1) ((j : ℝ) + 1) ×ˢ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1)))

/-- The grid-corner obstacle `o_{i, j, k}` (`main.tex:480–481`): maximal connected component of
`gridObstacleNbhd P Q T i j k \ freeSpace3D A B ε` containing `(i, j, k)`, or `∅` (dummy
obstacle) when `(i, j, k) ∈ freeSpace3D A B ε`. -/
noncomputable def gridObstacle {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) : Set (ℝ × ℝ × ℝ) :=
  let _ := Classical.propDecidable
  let S := gridObstacleNbhd P Q T i j k \ freeSpace3D A B ε
  if ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ S then connectedComponentIn S ((i : ℝ), (j : ℝ), (k : ℝ))
  else ∅

theorem gridObstacle_subset_nbhd {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    gridObstacle A B ε i j k ⊆ gridObstacleNbhd P Q T i j k \ freeSpace3D A B ε := by
  unfold gridObstacle; dsimp only; split_ifs
  · exact connectedComponentIn_subset _ _
  · exact Set.empty_subset _

theorem isPreconnected_gridObstacle {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    IsPreconnected (gridObstacle A B ε i j k) := by
  unfold gridObstacle; dsimp only; split_ifs
  · exact isPreconnected_connectedComponentIn
  · exact isPreconnected_empty

theorem mem_gridObstacle_self {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1))
    (h : ((i : ℝ), (j : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε) :
    ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ gridObstacle A B ε i j k := by
  have hiP : (i.1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
  have hjQ : (j.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
  have hkT : (k.1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hnb : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ gridObstacleNbhd P Q T i j k :=
    ⟨⟨⟨Nat.cast_nonneg i.1, hiP⟩, ⟨Nat.cast_nonneg j.1, hjQ⟩, ⟨Nat.cast_nonneg k.1, hkT⟩⟩,
     ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  unfold gridObstacle; dsimp only
  rw [ite_eq_left ⟨hnb, h⟩]
  exact mem_connectedComponentIn ⟨hnb, h⟩

theorem gridObstacle_eq_empty_of_mem_freeSpace {P Q T : ℕ} (A : QuadMesh P T E)
    (B : QuadMesh Q T E) (ε : ℝ) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1))
    (h : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ freeSpace3D A B ε) :
    gridObstacle A B ε i j k = ∅ := by
  unfold gridObstacle; dsimp only
  rw [ite_eq_right (fun hm => hm.2 h)]

/-- Every point of `([0, P] × [0, Q] × [0, T]) \ F_ε` connects inside its cell to one of its
8 grid corners without entering `F_ε`, by Lemma `thm:convex`. -/
theorem exists_mem_gridObstacle {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {x y t : ℝ}
    (hp : (x, y, t) ∈ (Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)) \
      freeSpace3D A B ε) :
    ∃ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)),
      (x, y, t) ∈ gridObstacle A B ε i j k := by
  rcases hp with ⟨⟨hxP, hyQ, htT⟩, hnotF⟩
  have h1D_step : ∀ {a b c : ℝ} (f : ℝ → ℝ), a ≤ c → c ≤ b →
      (∀ u v θ, a ≤ u → u ≤ b → a ≤ v → v ≤ b → 0 ≤ θ → θ ≤ 1 →
        f ((1 - θ) * u + θ * v) ≤ (1 - θ) * f u + θ * f v) →
      ε < f c →
      (∀ z ∈ Set.Icc a c, ε < f z) ∨ (∀ z ∈ Set.Icc c b, ε < f z) := by
    intro a b c f hac hcb hconv hfc
    by_contra h; push Not at h
    obtain ⟨⟨z₁, hz₁, hf₁⟩, ⟨z₂, hz₂, hf₂⟩⟩ := h
    by_cases hzeq : z₁ = z₂
    · have hcz : c = z₁ := le_antisymm (hzeq ▸ hz₂.1) hz₁.2
      rw [hcz] at hfc; linarith
    · have hlt : z₁ < z₂ := lt_of_le_of_ne (hz₁.2.trans hz₂.1) hzeq
      let θ := (c - z₁) / (z₂ - z₁)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hz₁.2]) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz₂.1])
      have hlin : (1 - θ) * z₁ + θ * z₂ = c := by
        dsimp only [θ]; field_simp [show z₂ - z₁ ≠ 0 by linarith]; ring
      have hc_le := hconv z₁ z₂ θ hz₁.1 (hz₁.2.trans hcb) (hac.trans hz₂.1) hz₂.2 hθ0 hθ1
      rw [hlin] at hc_le; nlinarith
  -- Step 1: snap x to an integer corner i' ∈ Fin (P + 1)
  have hsnapX : ∃ i' : Fin (P + 1), |x - (i' : ℝ)| ≤ 1 ∧
      ∀ z ∈ Set.uIcc x (i' : ℝ), (z, y, t) ∉ freeSpace3D A B ε := by
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · have hx0 : x = 0 := le_antisymm (by simpa using hxP.2) hxP.1
      refine ⟨0, by simp [hx0], fun z hz => ?_⟩
      have hz0 : z = x := by
        rw [hx0, Set.uIcc_of_le (by simp)] at hz; simp at hz; linarith
      rw [hz0]; exact hnotF
    · obtain ⟨i, hi, hxi0, hxi1⟩ := exists_unit_cell hP hxP
      have hfx : ε < ‖A.eval x t - B.eval y t‖ := by
        by_contra hle; push Not at hle
        exact hnotF ((mem_freeSpace3D_iff A B ε x y t).mpr ⟨hxP, hyQ, htT, hle⟩)
      have hconvX : ∀ u v θ, (i : ℝ) ≤ u → u ≤ (i : ℝ) + 1 → (i : ℝ) ≤ v → v ≤ (i : ℝ) + 1 →
          0 ≤ θ → θ ≤ 1 →
          ‖A.eval ((1 - θ) * u + θ * v) t - B.eval y t‖ ≤
            (1 - θ) * ‖A.eval u t - B.eval y t‖ + θ * ‖A.eval v t - B.eval y t‖ := by
        intro u v θ hu0 hu1 hv0 hv1 hθ0 hθ1
        rw [A.eval_affine_x hi t hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring)]
        have hlin : ((1 - θ) • A.eval u t + θ • A.eval v t) - B.eval y t =
            (1 - θ) • (A.eval u t - B.eval y t) + θ • (A.eval v t - B.eval y t) := by
          have hb : B.eval y t = (1 - θ) • B.eval y t + θ • B.eval y t := by
            rw [← add_smul]; simp
          conv_lhs => rw [hb]
          rw [smul_sub, smul_sub]; abel
        rw [hlin]
        calc ‖_‖ ≤ ‖(1 - θ) • (A.eval u t - B.eval y t)‖ + ‖θ • (A.eval v t - B.eval y t)‖ :=
              norm_add_le _ _
          _ = (1 - θ) * ‖A.eval u t - B.eval y t‖ + θ * ‖A.eval v t - B.eval y t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      rcases h1D_step (fun z => ‖A.eval z t - B.eval y t‖) hxi0 hxi1 hconvX hfx with hL | hR
      · refine ⟨⟨i, Nat.lt_succ_of_lt hi⟩, abs_le.mpr ⟨by linarith, by linarith⟩, fun z hz hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        rw [Set.uIcc_comm, Set.uIcc_of_le hxi0] at hz
        linarith [hL z hz, hF.2.2.2]
      · refine ⟨⟨i + 1, Nat.succ_lt_succ hi⟩,
          by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩, fun z hz hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        push_cast at hz; rw [Set.uIcc_of_le hxi1] at hz
        linarith [hR z hz, hF.2.2.2]
  obtain ⟨i', hxi'_bd, hsegX⟩ := hsnapX
  have hi'_mem : (i' : ℝ) ∈ Set.Icc (0 : ℝ) P :=
    ⟨Nat.cast_nonneg i'.1, by exact_mod_cast Nat.le_of_lt_succ i'.2⟩
  have hnotF1 : ((i' : ℝ), y, t) ∉ freeSpace3D A B ε := hsegX (i' : ℝ) Set.right_mem_uIcc
  -- Step 2: snap y to an integer corner j' ∈ Fin (Q + 1)
  have hsnapY : ∃ j' : Fin (Q + 1), |y - (j' : ℝ)| ≤ 1 ∧
      ∀ z ∈ Set.uIcc y (j' : ℝ), ((i' : ℝ), z, t) ∉ freeSpace3D A B ε := by
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · have hy0 : y = 0 := le_antisymm (by simpa using hyQ.2) hyQ.1
      refine ⟨0, by simp [hy0], fun z hz => ?_⟩
      have hz0 : z = y := by
        rw [hy0, Set.uIcc_of_le (by simp)] at hz; simp at hz; linarith
      rw [hz0]; exact hnotF1
    · obtain ⟨j, hj, hyj0, hyj1⟩ := exists_unit_cell hQ hyQ
      have hfy : ε < ‖A.eval (i' : ℝ) t - B.eval y t‖ := by
        by_contra hle; push Not at hle
        exact hnotF1 ((mem_freeSpace3D_iff A B ε (i' : ℝ) y t).mpr ⟨hi'_mem, hyQ, htT, hle⟩)
      have hconvY : ∀ u v θ, (j : ℝ) ≤ u → u ≤ (j : ℝ) + 1 → (j : ℝ) ≤ v → v ≤ (j : ℝ) + 1 →
          0 ≤ θ → θ ≤ 1 →
          ‖A.eval (i' : ℝ) t - B.eval ((1 - θ) * u + θ * v) t‖ ≤
            (1 - θ) * ‖A.eval (i' : ℝ) t - B.eval u t‖ +
            θ * ‖A.eval (i' : ℝ) t - B.eval v t‖ := by
        intro u v θ hu0 hu1 hv0 hv1 hθ0 hθ1
        rw [B.eval_affine_x hj t hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring)]
        have hlin : A.eval (i' : ℝ) t - ((1 - θ) • B.eval u t + θ • B.eval v t) =
            (1 - θ) • (A.eval (i' : ℝ) t - B.eval u t) + θ • (A.eval (i' : ℝ) t - B.eval v t) := by
          have ha : A.eval (i' : ℝ) t = (1 - θ) • A.eval (i' : ℝ) t + θ • A.eval (i' : ℝ) t := by
            rw [← add_smul]; simp
          conv_lhs => rw [ha]
          rw [smul_sub, smul_sub]; abel
        rw [hlin]
        calc ‖_‖ ≤ ‖(1 - θ) • (A.eval (i' : ℝ) t - B.eval u t)‖ +
              ‖θ • (A.eval (i' : ℝ) t - B.eval v t)‖ := norm_add_le _ _
          _ = (1 - θ) * ‖A.eval (i' : ℝ) t - B.eval u t‖ +
              θ * ‖A.eval (i' : ℝ) t - B.eval v t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      rcases h1D_step (fun z => ‖A.eval (i' : ℝ) t - B.eval z t‖) hyj0 hyj1 hconvY hfy with
        hL | hR
      · refine ⟨⟨j, Nat.lt_succ_of_lt hj⟩, abs_le.mpr ⟨by linarith, by linarith⟩, fun z hz hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        rw [Set.uIcc_comm, Set.uIcc_of_le hyj0] at hz
        linarith [hL z hz, hF.2.2.2]
      · refine ⟨⟨j + 1, Nat.succ_lt_succ hj⟩,
          by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩, fun z hz hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        push_cast at hz; rw [Set.uIcc_of_le hyj1] at hz
        linarith [hR z hz, hF.2.2.2]
  obtain ⟨j', hyj'_bd, hsegY⟩ := hsnapY
  have hj'_mem : (j' : ℝ) ∈ Set.Icc (0 : ℝ) Q :=
    ⟨Nat.cast_nonneg j'.1, by exact_mod_cast Nat.le_of_lt_succ j'.2⟩
  have hnotF2 : ((i' : ℝ), (j' : ℝ), t) ∉ freeSpace3D A B ε := hsegY (j' : ℝ) Set.right_mem_uIcc
  -- Step 3: snap t to an integer corner k' ∈ Fin (T + 1)
  have hsnapT : ∃ k' : Fin (T + 1), |t - (k' : ℝ)| ≤ 1 ∧
      ∀ z ∈ Set.uIcc t (k' : ℝ), ((i' : ℝ), (j' : ℝ), z) ∉ freeSpace3D A B ε := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have ht0 : t = 0 := le_antisymm (by simpa using htT.2) htT.1
      refine ⟨0, by simp [ht0], fun z hz => ?_⟩
      have hz0 : z = t := by
        rw [ht0, Set.uIcc_of_le (by simp)] at hz; simp at hz; linarith
      rw [hz0]; exact hnotF2
    · obtain ⟨k, hk, htk0, htk1⟩ := exists_unit_cell hT htT
      have hft : ε < ‖A.eval (i' : ℝ) t - B.eval (j' : ℝ) t‖ := by
        by_contra hle; push Not at hle
        exact hnotF2 ((mem_freeSpace3D_iff A B ε (i' : ℝ) (j' : ℝ) t).mpr
          ⟨hi'_mem, hj'_mem, htT, hle⟩)
      have hconvT : ∀ u v θ, (k : ℝ) ≤ u → u ≤ (k : ℝ) + 1 → (k : ℝ) ≤ v → v ≤ (k : ℝ) + 1 →
          0 ≤ θ → θ ≤ 1 →
          ‖A.eval (i' : ℝ) ((1 - θ) * u + θ * v) - B.eval (j' : ℝ) ((1 - θ) * u + θ * v)‖ ≤
            (1 - θ) * ‖A.eval (i' : ℝ) u - B.eval (j' : ℝ) u‖ +
            θ * ‖A.eval (i' : ℝ) v - B.eval (j' : ℝ) v‖ := by
        intro u v θ hu0 hu1 hv0 hv1 hθ0 hθ1
        rw [A.eval_affine_t hk (i' : ℝ) hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring),
          B.eval_affine_t hk (j' : ℝ) hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring)]
        have hlin : ((1 - θ) • A.eval (i' : ℝ) u + θ • A.eval (i' : ℝ) v) -
            ((1 - θ) • B.eval (j' : ℝ) u + θ • B.eval (j' : ℝ) v) =
            (1 - θ) • (A.eval (i' : ℝ) u - B.eval (j' : ℝ) u) +
            θ • (A.eval (i' : ℝ) v - B.eval (j' : ℝ) v) := by
          rw [smul_sub, smul_sub]; abel
        rw [hlin]
        calc ‖_‖ ≤ ‖(1 - θ) • (A.eval (i' : ℝ) u - B.eval (j' : ℝ) u)‖ +
              ‖θ • (A.eval (i' : ℝ) v - B.eval (j' : ℝ) v)‖ := norm_add_le _ _
          _ = (1 - θ) * ‖A.eval (i' : ℝ) u - B.eval (j' : ℝ) u‖ +
              θ * ‖A.eval (i' : ℝ) v - B.eval (j' : ℝ) v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      rcases h1D_step (fun z => ‖A.eval (i' : ℝ) z - B.eval (j' : ℝ) z‖) htk0 htk1 hconvT hft with
        hL | hR
      · refine ⟨⟨k, Nat.lt_succ_of_lt hk⟩, abs_le.mpr ⟨by linarith, by linarith⟩, fun z hz hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        rw [Set.uIcc_comm, Set.uIcc_of_le htk0] at hz
        linarith [hL z hz, hF.2.2.2]
      · refine ⟨⟨k + 1, Nat.succ_lt_succ hk⟩,
          by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩, fun z hz hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        push_cast at hz; rw [Set.uIcc_of_le htk1] at hz
        linarith [hR z hz, hF.2.2.2]
  obtain ⟨k', htk'_bd, hsegT⟩ := hsnapT
  have hk'_mem : (k' : ℝ) ∈ Set.Icc (0 : ℝ) T :=
    ⟨Nat.cast_nonneg k'.1, by exact_mod_cast Nat.le_of_lt_succ k'.2⟩
  have hnotF3 : ((i' : ℝ), (j' : ℝ), (k' : ℝ)) ∉ freeSpace3D A B ε :=
    hsegT (k' : ℝ) Set.right_mem_uIcc
  refine ⟨i', j', k', ?_⟩
  let S := gridObstacleNbhd P Q T i' j' k' \ freeSpace3D A B ε
  have hpt_nbhd : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) P → b ∈ Set.Icc (0 : ℝ) Q →
      c ∈ Set.Icc (0 : ℝ) T → |a - (i' : ℝ)| ≤ 1 → |b - (j' : ℝ)| ≤ 1 → |c - (k' : ℝ)| ≤ 1 →
      (a, b, c) ∈ gridObstacleNbhd P Q T i' j' k' := fun a b c ha hb hc ha' hb' hc' =>
    ⟨⟨ha, hb, hc⟩, ⟨⟨by linarith [(abs_le.mp ha').1], by linarith [(abs_le.mp ha').2]⟩,
      ⟨by linarith [(abs_le.mp hb').1], by linarith [(abs_le.mp hb').2]⟩,
      ⟨by linarith [(abs_le.mp hc').1], by linarith [(abs_le.mp hc').2]⟩⟩⟩
  have hseg1_sub : (fun z => (z, y, t)) '' Set.uIcc x (i' : ℝ) ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hzP : z ∈ Set.Icc (0 : ℝ) P :=
      Set.uIcc_subset_Icc hxP hi'_mem hz
    have hzd : |z - (i' : ℝ)| ≤ 1 := by
      have habs := abs_le.mp hxi'_bd
      have hzb := Set.mem_uIcc.mp hz
      rcases hzb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hpt_nbhd z y t hzP hyQ htT hzd hyj'_bd htk'_bd, hsegX z hz⟩
  have hseg2_sub : (fun z => ((i' : ℝ), z, t)) '' Set.uIcc y (j' : ℝ) ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hzQ : z ∈ Set.Icc (0 : ℝ) Q :=
      Set.uIcc_subset_Icc hyQ hj'_mem hz
    have hzd : |z - (j' : ℝ)| ≤ 1 := by
      have habs := abs_le.mp hyj'_bd
      have hzb := Set.mem_uIcc.mp hz
      rcases hzb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hpt_nbhd (i' : ℝ) z t hi'_mem hzQ htT (by simp) hzd htk'_bd, hsegY z hz⟩
  have hseg3_sub : (fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.uIcc t (k' : ℝ) ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hzT : z ∈ Set.Icc (0 : ℝ) T :=
      Set.uIcc_subset_Icc htT hk'_mem hz
    have hzd : |z - (k' : ℝ)| ≤ 1 := by
      have habs := abs_le.mp htk'_bd
      have hzb := Set.mem_uIcc.mp hz
      rcases hzb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hpt_nbhd (i' : ℝ) (j' : ℝ) z hi'_mem hj'_mem hzT (by simp) (by simp) hzd, hsegT z hz⟩
  have hc1 : IsPreconnected ((fun z => (z, y, t)) '' Set.uIcc x (i' : ℝ)) :=
    isPreconnected_uIcc.image _ (continuous_id.prodMk continuous_const).continuousOn
  have hc2 : IsPreconnected ((fun z => ((i' : ℝ), z, t)) '' Set.uIcc y (j' : ℝ)) :=
    isPreconnected_uIcc.image _
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
  have hc3 : IsPreconnected ((fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.uIcc t (k' : ℝ)) :=
    isPreconnected_uIcc.image _
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
  have hc12 : IsPreconnected (((fun z => (z, y, t)) '' Set.uIcc x (i' : ℝ)) ∪
      ((fun z => ((i' : ℝ), z, t)) '' Set.uIcc y (j' : ℝ))) :=
    hc1.union' ⟨((i' : ℝ), y, t), ⟨(i' : ℝ), Set.right_mem_uIcc, rfl⟩,
      ⟨y, Set.left_mem_uIcc, rfl⟩⟩ hc2
  have hc123 : IsPreconnected ((((fun z => (z, y, t)) '' Set.uIcc x (i' : ℝ)) ∪
      ((fun z => ((i' : ℝ), z, t)) '' Set.uIcc y (j' : ℝ))) ∪
      ((fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.uIcc t (k' : ℝ))) :=
    hc12.union' ⟨((i' : ℝ), (j' : ℝ), t), Or.inr ⟨(j' : ℝ), Set.right_mem_uIcc, rfl⟩,
      ⟨t, Set.left_mem_uIcc, rfl⟩⟩ hc3
  have hsub123 : (((fun z => (z, y, t)) '' Set.uIcc x (i' : ℝ)) ∪
      ((fun z => ((i' : ℝ), z, t)) '' Set.uIcc y (j' : ℝ))) ∪
      ((fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.uIcc t (k' : ℝ)) ⊆ S :=
    Set.union_subset (Set.union_subset hseg1_sub hseg2_sub) hseg3_sub
  have hc3_mem : ((i' : ℝ), (j' : ℝ), (k' : ℝ)) ∈ S :=
    ⟨hpt_nbhd (i' : ℝ) (j' : ℝ) (k' : ℝ) hi'_mem hj'_mem hk'_mem (by simp) (by simp) (by simp),
      hnotF3⟩
  unfold gridObstacle; dsimp only
  rw [ite_eq_left hc3_mem]
  exact hc123.subset_connectedComponentIn (Or.inr ⟨(k' : ℝ), Set.right_mem_uIcc, rfl⟩) hsub123
    (Or.inl (Or.inl ⟨x, Set.left_mem_uIcc, rfl⟩))

theorem mem_gridObstacleNbhd_iff {P Q T : ℕ} {i : Fin (P + 1)} {j : Fin (Q + 1)}
    {k : Fin (T + 1)} {p : ℝ × ℝ × ℝ} :
    p ∈ gridObstacleNbhd P Q T i j k ↔
      (p.1 ∈ Set.Icc (0 : ℝ) P ∧ p.2.1 ∈ Set.Icc (0 : ℝ) Q ∧ p.2.2 ∈ Set.Icc (0 : ℝ) T) ∧
      (p.1 ∈ Set.Icc ((i : ℝ) - 1) ((i : ℝ) + 1) ∧
        p.2.1 ∈ Set.Icc ((j : ℝ) - 1) ((j : ℝ) + 1) ∧
        p.2.2 ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) :=
  Iff.rfl

theorem gridObstacle_nonempty_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    (gridObstacle A B ε i j k).Nonempty ↔ ((i : ℝ), (j : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε := by
  constructor
  · intro hne hF
    rw [gridObstacle_eq_empty_of_mem_freeSpace A B ε i j k hF] at hne
    exact hne.ne_empty rfl
  · intro hnotF
    exact ⟨_, mem_gridObstacle_self A B ε i j k hnotF⟩

theorem gridObstacle_anti {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    gridObstacle A B ε₂ i j k ⊆ gridObstacle A B ε₁ i j k := by
  by_cases hF2 : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ freeSpace3D A B ε₂
  · rw [gridObstacle_eq_empty_of_mem_freeSpace A B ε₂ i j k hF2]; exact Set.empty_subset _
  · have hF1 : ((i : ℝ), (j : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε₁ := fun h1 =>
      hF2 (freeSpace3D_mono A B hε h1)
    have hiP : (i.1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
    have hjQ : (j.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hkT : (k.1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hnb : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ gridObstacleNbhd P Q T i j k :=
      ⟨⟨⟨Nat.cast_nonneg i.1, hiP⟩, ⟨Nat.cast_nonneg j.1, hjQ⟩, ⟨Nat.cast_nonneg k.1, hkT⟩⟩,
       ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    have hsub : gridObstacle A B ε₂ i j k ⊆
        gridObstacleNbhd P Q T i j k \ freeSpace3D A B ε₁ := by
      intro p hp
      have h2 := gridObstacle_subset_nbhd A B ε₂ i j k hp
      exact ⟨h2.1, fun h1 => h2.2 (freeSpace3D_mono A B hε h1)⟩
    have hmem2 := mem_gridObstacle_self A B ε₂ i j k hF2
    conv_rhs => unfold gridObstacle; dsimp only
    rw [ite_eq_left ⟨hnb, hF1⟩]
    exact (isPreconnected_gridObstacle A B ε₂ i j k).subset_connectedComponentIn hmem2 hsub

theorem gridObstacle_mem_of_preconnected {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsPreconnected K)
    (hKsub : K ⊆ gridObstacleNbhd P Q T i j k \ freeSpace3D A B ε)
    {p q : ℝ × ℝ × ℝ} (hpO : p ∈ gridObstacle A B ε i j k) (hpK : p ∈ K) (hqK : q ∈ K) :
    q ∈ gridObstacle A B ε i j k := by
  have hnotF : ((i : ℝ), (j : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε :=
    (gridObstacle_nonempty_iff A B ε i j k).mp ⟨p, hpO⟩
  have hself := mem_gridObstacle_self A B ε i j k hnotF
  have hnb : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ gridObstacleNbhd P Q T i j k :=
    (gridObstacle_subset_nbhd A B ε i j k hself).1
  have hU : IsPreconnected (gridObstacle A B ε i j k ∪ K) :=
    (isPreconnected_gridObstacle A B ε i j k).union' ⟨p, hpO, hpK⟩ hK
  have hUsub : gridObstacle A B ε i j k ∪ K ⊆
      gridObstacleNbhd P Q T i j k \ freeSpace3D A B ε :=
    Set.union_subset (gridObstacle_subset_nbhd A B ε i j k) hKsub
  unfold gridObstacle; dsimp only
  rw [ite_eq_left ⟨hnb, hnotF⟩]
  exact hU.subset_connectedComponentIn (Or.inl hself) hUsub (Or.inr hqK)

private theorem nonfree_1d_side {a b c ε : ℝ} {f : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hconv : ∀ u v θ, a ≤ u → u ≤ b → a ≤ v → v ≤ b → 0 ≤ θ → θ ≤ 1 →
      f ((1 - θ) * u + θ * v) ≤ (1 - θ) * f u + θ * f v)
    (hfc : ε < f c) :
    (∀ z ∈ Set.Icc a c, ε < f z) ∨ (∀ z ∈ Set.Icc c b, ε < f z) := by
  by_contra h; push Not at h
  obtain ⟨⟨z₁, hz₁, hf₁⟩, ⟨z₂, hz₂, hf₂⟩⟩ := h
  by_cases hzeq : z₁ = z₂
  · have hcz : c = z₁ := le_antisymm (hzeq ▸ hz₂.1) hz₁.2
    rw [hcz] at hfc; linarith
  · have hlt : z₁ < z₂ := lt_of_le_of_ne (hz₁.2.trans hz₂.1) hzeq
    let θ := (c - z₁) / (z₂ - z₁)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hz₁.2]) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz₂.1])
    have hlin : (1 - θ) * z₁ + θ * z₂ = c := by
      dsimp only [θ]; field_simp [show z₂ - z₁ ≠ 0 by linarith]; ring
    have hc_le := hconv z₁ z₂ θ hz₁.1 (hz₁.2.trans hcb) (hac.trans hz₂.1) hz₂.2 hθ0 hθ1
    rw [hlin] at hc_le; nlinarith

/-- Any point `(x, y, t) ∈ gridObstacle A B ε i j k` connects at fixed `t` inside
`gridObstacle A B ε i j k` to a `t`-edge point `(i', j', t)` with `|i' - i| ≤ 1` and
`|j' - j| ≤ 1`. -/
theorem gridObstacle_snap_xy {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) {x y t : ℝ}
    (hmem : (x, y, t) ∈ gridObstacle A B ε i j k) :
    ∃ (i' : Fin (P + 1)) (j' : Fin (Q + 1)),
      |(i' : ℝ) - (i : ℝ)| ≤ 1 ∧ |(j' : ℝ) - (j : ℝ)| ≤ 1 ∧
      ((i' : ℝ), (j' : ℝ), t) ∈ gridObstacle A B ε i j k := by
  have hsub := gridObstacle_subset_nbhd A B ε i j k hmem
  rcases hsub with ⟨⟨⟨hxP, hyQ, htT⟩, ⟨hxi, hyj, htk⟩⟩, hnotF⟩
  -- Step 1: snap x to i' ∈ {i-1, i, i+1} ∩ [0, P] at fixed (y, t)
  have hsnapX : ∃ i' : Fin (P + 1), |(i' : ℝ) - (i : ℝ)| ≤ 1 ∧
      ((i' : ℝ), y, t) ∈ gridObstacle A B ε i j k := by
    rcases lt_trichotomy x (i : ℝ) with hlt | heq | hgt
    · have hi1 : 1 ≤ i.1 := by
        by_contra h0; push Not at h0
        have hi0 : i.1 = 0 := by omega
        have : (i : ℝ) = 0 := by exact_mod_cast hi0
        linarith [hxP.1]
      let iPrev : Fin (P + 1) := ⟨i.1 - 1, by omega⟩
      have hiPrev_eq : (iPrev : ℝ) = (i : ℝ) - 1 := by
        change ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1
        rw [Nat.cast_sub hi1, Nat.cast_one]
      have hiPrev_lt : iPrev.1 < P := by have := i.2; dsimp only [iPrev]; omega
      have hfx : ε < ‖A.eval x t - B.eval y t‖ := by
        by_contra hle; push Not at hle
        exact hnotF ((mem_freeSpace3D_iff A B ε x y t).mpr ⟨hxP, hyQ, htT, hle⟩)
      have hconvX : ∀ u v θ, (iPrev : ℝ) ≤ u → u ≤ (iPrev : ℝ) + 1 →
          (iPrev : ℝ) ≤ v → v ≤ (iPrev : ℝ) + 1 → 0 ≤ θ → θ ≤ 1 →
          ‖A.eval ((1 - θ) * u + θ * v) t - B.eval y t‖ ≤
            (1 - θ) * ‖A.eval u t - B.eval y t‖ + θ * ‖A.eval v t - B.eval y t‖ := by
        intro u v θ hu0 hu1 hv0 hv1 hθ0 hθ1
        rw [A.eval_affine_x hiPrev_lt t hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring)]
        have heq1 : ((1 - θ) • A.eval u t + θ • A.eval v t) - B.eval y t =
            (1 - θ) • (A.eval u t - B.eval y t) + θ • (A.eval v t - B.eval y t) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]; simp
        rw [heq1]
        calc ‖(1 - θ) • (A.eval u t - B.eval y t) + θ • (A.eval v t - B.eval y t)‖
            ≤ ‖(1 - θ) • (A.eval u t - B.eval y t)‖ + ‖θ • (A.eval v t - B.eval y t)‖ :=
              norm_add_le _ _
          _ = (1 - θ) * ‖A.eval u t - B.eval y t‖ + θ * ‖A.eval v t - B.eval y t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      have hx_lo : (iPrev : ℝ) ≤ x := by linarith [hxi.1]
      have hx_hi : x ≤ (iPrev : ℝ) + 1 := by linarith
      have hiPrevP : (iPrev : ℝ) ∈ Set.Icc (0 : ℝ) P :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ iPrev.2⟩
      have hiP : (i : ℝ) ∈ Set.Icc (0 : ℝ) P :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ i.2⟩
      rcases nonfree_1d_side (f := fun z => ‖A.eval z t - B.eval y t‖) hx_lo hx_hi hconvX hfx
        with hL | hR
      · refine ⟨iPrev, by rw [hiPrev_eq]; norm_num, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => (z, y, t))
            (continuous_id.prodMk continuous_const).continuousOn) ?_
          hmem ⟨x, Set.left_mem_uIcc, rfl⟩ ⟨(iPrev : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_comm, Set.uIcc_of_le hx_lo] at hz
        refine ⟨⟨⟨Set.uIcc_subset_Icc hiPrevP hxP (by rwa [Set.uIcc_of_le hx_lo]), hyQ, htT⟩,
          ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hyj, htk⟩⟩, fun hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hL z hz, hF.2.2.2]
      · refine ⟨i, by simp, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => (z, y, t))
            (continuous_id.prodMk continuous_const).continuousOn) ?_
          hmem ⟨x, Set.left_mem_uIcc, rfl⟩ ⟨(i : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_of_le hlt.le] at hz
        refine ⟨⟨⟨Set.uIcc_subset_Icc hxP hiP (by rwa [Set.uIcc_of_le hlt.le]), hyQ, htT⟩,
          ⟨⟨by linarith [hz.1, hxi.1], by linarith [hz.2]⟩, hyj, htk⟩⟩, fun hF => ?_⟩
        have hz' : z ∈ Set.Icc x ((iPrev : ℝ) + 1) := ⟨hz.1, by linarith [hz.2]⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hR z hz', hF.2.2.2]
    · exact ⟨i, by simp, heq ▸ hmem⟩
    · have hiP_lt : i.1 < P := by
        by_contra hge; push Not at hge
        have hiP_eq : (i : ℝ) = (P : ℝ) := by
          exact_mod_cast le_antisymm (Nat.le_of_lt_succ i.2) hge
        linarith [hxP.2]
      let iNext : Fin (P + 1) := ⟨i.1 + 1, by omega⟩
      have hiNext_eq : (iNext : ℝ) = (i : ℝ) + 1 := by
        change ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1; push_cast; rfl
      have hfx : ε < ‖A.eval x t - B.eval y t‖ := by
        by_contra hle; push Not at hle
        exact hnotF ((mem_freeSpace3D_iff A B ε x y t).mpr ⟨hxP, hyQ, htT, hle⟩)
      have hconvX : ∀ u v θ, (i : ℝ) ≤ u → u ≤ (i : ℝ) + 1 →
          (i : ℝ) ≤ v → v ≤ (i : ℝ) + 1 → 0 ≤ θ → θ ≤ 1 →
          ‖A.eval ((1 - θ) * u + θ * v) t - B.eval y t‖ ≤
            (1 - θ) * ‖A.eval u t - B.eval y t‖ + θ * ‖A.eval v t - B.eval y t‖ := by
        intro u v θ hu0 hu1 hv0 hv1 hθ0 hθ1
        rw [A.eval_affine_x hiP_lt t hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring)]
        have heq1 : ((1 - θ) • A.eval u t + θ • A.eval v t) - B.eval y t =
            (1 - θ) • (A.eval u t - B.eval y t) + θ • (A.eval v t - B.eval y t) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]; simp
        rw [heq1]
        calc ‖(1 - θ) • (A.eval u t - B.eval y t) + θ • (A.eval v t - B.eval y t)‖
            ≤ ‖(1 - θ) • (A.eval u t - B.eval y t)‖ + ‖θ • (A.eval v t - B.eval y t)‖ :=
              norm_add_le _ _
          _ = (1 - θ) * ‖A.eval u t - B.eval y t‖ + θ * ‖A.eval v t - B.eval y t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      have hiNextP : (iNext : ℝ) ∈ Set.Icc (0 : ℝ) P :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ iNext.2⟩
      have hiP : (i : ℝ) ∈ Set.Icc (0 : ℝ) P :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ i.2⟩
      rcases nonfree_1d_side (f := fun z => ‖A.eval z t - B.eval y t‖) hgt.le hxi.2 hconvX hfx
        with hL | hR
      · refine ⟨i, by simp, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => (z, y, t))
            (continuous_id.prodMk continuous_const).continuousOn) ?_
          hmem ⟨x, Set.left_mem_uIcc, rfl⟩ ⟨(i : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le] at hz
        refine ⟨⟨⟨Set.uIcc_subset_Icc hiP hxP (by rwa [Set.uIcc_of_le hgt.le]), hyQ, htT⟩,
          ⟨⟨by linarith [hz.1], by linarith [hz.2, hxi.2]⟩, hyj, htk⟩⟩, fun hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hL z hz, hF.2.2.2]
      · refine ⟨iNext, by rw [hiNext_eq]; norm_num, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => (z, y, t))
            (continuous_id.prodMk continuous_const).continuousOn) ?_
          hmem ⟨x, Set.left_mem_uIcc, rfl⟩ ⟨(iNext : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_of_le (by linarith [hxi.2])] at hz
        refine ⟨⟨⟨Set.uIcc_subset_Icc hxP hiNextP (by rwa [Set.uIcc_of_le (by linarith [hxi.2])]),
          hyQ, htT⟩, ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hyj, htk⟩⟩, fun hF => ?_⟩
        have hz' : z ∈ Set.Icc x ((i : ℝ) + 1) := ⟨hz.1, by linarith [hz.2]⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hR z hz', hF.2.2.2]
  obtain ⟨i', hi'_bd, hmem1⟩ := hsnapX
  have hsub1 := gridObstacle_subset_nbhd A B ε i j k hmem1
  rcases hsub1 with ⟨⟨⟨hi'P, hyQ', htT'⟩, ⟨hi'i, hyj', htk'⟩⟩, hnotF1⟩
  -- Step 2: snap y to j' ∈ {j-1, j, j+1} ∩ [0, Q] at fixed (i', t)
  have hsnapY : ∃ j' : Fin (Q + 1), |(j' : ℝ) - (j : ℝ)| ≤ 1 ∧
      ((i' : ℝ), (j' : ℝ), t) ∈ gridObstacle A B ε i j k := by
    rcases lt_trichotomy y (j : ℝ) with hlt | heq | hgt
    · have hj1 : 1 ≤ j.1 := by
        by_contra h0; push Not at h0
        have hj0 : j.1 = 0 := by omega
        have : (j : ℝ) = 0 := by exact_mod_cast hj0
        linarith [hyQ'.1]
      let jPrev : Fin (Q + 1) := ⟨j.1 - 1, by omega⟩
      have hjPrev_eq : (jPrev : ℝ) = (j : ℝ) - 1 := by
        change ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1
        rw [Nat.cast_sub hj1, Nat.cast_one]
      have hjPrev_lt : jPrev.1 < Q := by have := j.2; dsimp only [jPrev]; omega
      have hfy : ε < ‖A.eval (i' : ℝ) t - B.eval y t‖ := by
        by_contra hle; push Not at hle
        exact hnotF1 ((mem_freeSpace3D_iff A B ε (i' : ℝ) y t).mpr ⟨hi'P, hyQ', htT', hle⟩)
      have hconvY : ∀ u v θ, (jPrev : ℝ) ≤ u → u ≤ (jPrev : ℝ) + 1 →
          (jPrev : ℝ) ≤ v → v ≤ (jPrev : ℝ) + 1 → 0 ≤ θ → θ ≤ 1 →
          ‖A.eval (i' : ℝ) t - B.eval ((1 - θ) * u + θ * v) t‖ ≤
            (1 - θ) * ‖A.eval (i' : ℝ) t - B.eval u t‖ +
              θ * ‖A.eval (i' : ℝ) t - B.eval v t‖ := by
        intro u v θ hu0 hu1 hv0 hv1 hθ0 hθ1
        rw [B.eval_affine_x hjPrev_lt t hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring)]
        have heq1 : A.eval (i' : ℝ) t - ((1 - θ) • B.eval u t + θ • B.eval v t) =
            (1 - θ) • (A.eval (i' : ℝ) t - B.eval u t) +
              θ • (A.eval (i' : ℝ) t - B.eval v t) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]; simp
        rw [heq1]
        calc ‖(1 - θ) • (A.eval (i' : ℝ) t - B.eval u t) +
                θ • (A.eval (i' : ℝ) t - B.eval v t)‖
            ≤ ‖(1 - θ) • (A.eval (i' : ℝ) t - B.eval u t)‖ +
                ‖θ • (A.eval (i' : ℝ) t - B.eval v t)‖ := norm_add_le _ _
          _ = (1 - θ) * ‖A.eval (i' : ℝ) t - B.eval u t‖ +
                θ * ‖A.eval (i' : ℝ) t - B.eval v t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      have hy_lo : (jPrev : ℝ) ≤ y := by linarith [hyj'.1]
      have hy_hi : y ≤ (jPrev : ℝ) + 1 := by linarith
      have hjPrevQ : (jPrev : ℝ) ∈ Set.Icc (0 : ℝ) Q :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ jPrev.2⟩
      have hjQ : (j : ℝ) ∈ Set.Icc (0 : ℝ) Q :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ j.2⟩
      rcases nonfree_1d_side (f := fun z => ‖A.eval (i' : ℝ) t - B.eval z t‖) hy_lo hy_hi hconvY hfy
        with hL | hR
      · refine ⟨jPrev, by rw [hjPrev_eq]; norm_num, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => ((i' : ℝ), z, t))
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn) ?_
          hmem1 ⟨y, Set.left_mem_uIcc, rfl⟩ ⟨(jPrev : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_comm, Set.uIcc_of_le hy_lo] at hz
        refine ⟨⟨⟨hi'P, Set.uIcc_subset_Icc hjPrevQ hyQ' (by rwa [Set.uIcc_of_le hy_lo]), htT'⟩,
          ⟨hi'i, ⟨by linarith [hz.1], by linarith [hz.2]⟩, htk'⟩⟩, fun hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hL z hz, hF.2.2.2]
      · refine ⟨j, by simp, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => ((i' : ℝ), z, t))
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn) ?_
          hmem1 ⟨y, Set.left_mem_uIcc, rfl⟩ ⟨(j : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_of_le hlt.le] at hz
        refine ⟨⟨⟨hi'P, Set.uIcc_subset_Icc hyQ' hjQ (by rwa [Set.uIcc_of_le hlt.le]), htT'⟩,
          ⟨hi'i, ⟨by linarith [hz.1, hyj'.1], by linarith [hz.2]⟩, htk'⟩⟩, fun hF => ?_⟩
        have hz' : z ∈ Set.Icc y ((jPrev : ℝ) + 1) := ⟨hz.1, by linarith [hz.2]⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hR z hz', hF.2.2.2]
    · exact ⟨j, by simp, heq ▸ hmem1⟩
    · have hjQ_lt : j.1 < Q := by
        by_contra hge; push Not at hge
        have hjQ_eq : (j : ℝ) = (Q : ℝ) := by
          exact_mod_cast le_antisymm (Nat.le_of_lt_succ j.2) hge
        linarith [hyQ'.2]
      let jNext : Fin (Q + 1) := ⟨j.1 + 1, by omega⟩
      have hjNext_eq : (jNext : ℝ) = (j : ℝ) + 1 := by
        change ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1; push_cast; rfl
      have hfy : ε < ‖A.eval (i' : ℝ) t - B.eval y t‖ := by
        by_contra hle; push Not at hle
        exact hnotF1 ((mem_freeSpace3D_iff A B ε (i' : ℝ) y t).mpr ⟨hi'P, hyQ', htT', hle⟩)
      have hconvY : ∀ u v θ, (j : ℝ) ≤ u → u ≤ (j : ℝ) + 1 →
          (j : ℝ) ≤ v → v ≤ (j : ℝ) + 1 → 0 ≤ θ → θ ≤ 1 →
          ‖A.eval (i' : ℝ) t - B.eval ((1 - θ) * u + θ * v) t‖ ≤
            (1 - θ) * ‖A.eval (i' : ℝ) t - B.eval u t‖ +
              θ * ‖A.eval (i' : ℝ) t - B.eval v t‖ := by
        intro u v θ hu0 hu1 hv0 hv1 hθ0 hθ1
        rw [B.eval_affine_x hjQ_lt t hu0 hu1 hv0 hv1 (by linarith) hθ0 (by ring)]
        have heq1 : A.eval (i' : ℝ) t - ((1 - θ) • B.eval u t + θ • B.eval v t) =
            (1 - θ) • (A.eval (i' : ℝ) t - B.eval u t) +
              θ • (A.eval (i' : ℝ) t - B.eval v t) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]; simp
        rw [heq1]
        calc ‖(1 - θ) • (A.eval (i' : ℝ) t - B.eval u t) +
                θ • (A.eval (i' : ℝ) t - B.eval v t)‖
            ≤ ‖(1 - θ) • (A.eval (i' : ℝ) t - B.eval u t)‖ +
                ‖θ • (A.eval (i' : ℝ) t - B.eval v t)‖ := norm_add_le _ _
          _ = (1 - θ) * ‖A.eval (i' : ℝ) t - B.eval u t‖ +
                θ * ‖A.eval (i' : ℝ) t - B.eval v t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
      have hjNextQ : (jNext : ℝ) ∈ Set.Icc (0 : ℝ) Q :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ jNext.2⟩
      have hjQ : (j : ℝ) ∈ Set.Icc (0 : ℝ) Q :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ j.2⟩
      rcases nonfree_1d_side (f := fun z => ‖A.eval (i' : ℝ) t - B.eval z t‖) hgt.le hyj'.2 hconvY
        hfy with hL | hR
      · refine ⟨j, by simp, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => ((i' : ℝ), z, t))
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn) ?_
          hmem1 ⟨y, Set.left_mem_uIcc, rfl⟩ ⟨(j : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le] at hz
        refine ⟨⟨⟨hi'P, Set.uIcc_subset_Icc hjQ hyQ' (by rwa [Set.uIcc_of_le hgt.le]), htT'⟩,
          ⟨hi'i, ⟨by linarith [hz.1], by linarith [hz.2, hyj'.2]⟩, htk'⟩⟩, fun hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hL z hz, hF.2.2.2]
      · refine ⟨jNext, by rw [hjNext_eq]; norm_num, ?_⟩
        refine gridObstacle_mem_of_preconnected A B ε i j k
          (isPreconnected_uIcc.image (fun z => ((i' : ℝ), z, t))
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn) ?_
          hmem1 ⟨y, Set.left_mem_uIcc, rfl⟩ ⟨(jNext : ℝ), Set.right_mem_uIcc, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [Set.uIcc_of_le (by linarith [hyj'.2])] at hz
        refine ⟨⟨⟨hi'P, Set.uIcc_subset_Icc hyQ' hjNextQ
            (by rwa [Set.uIcc_of_le (by linarith [hyj'.2])]), htT'⟩,
          ⟨hi'i, ⟨by linarith [hz.1], by linarith [hz.2]⟩, htk'⟩⟩, fun hF => ?_⟩
        have hz' : z ∈ Set.Icc y ((j : ℝ) + 1) := ⟨hz.1, by linarith [hz.2]⟩
        rw [mem_freeSpace3D_iff] at hF
        linarith [hR z hz', hF.2.2.2]
  obtain ⟨j', hj'_bd, hmem2⟩ := hsnapY
  exact ⟨i', j', hi'_bd, hj'_bd, hmem2⟩

/-- The finite grid-corner obstacle cover `O' = {o_{i,j,k}}` (`main.tex:481`). -/
noncomputable def gridObstacleCover {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : ObstacleCover A B ε where
  inner := Set.range (fun p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1) =>
    gridObstacle A B ε p.1 p.2.1 p.2.2)
  inner_finite := Set.finite_range _
  inner_preconnected := by
    rintro _ ⟨⟨i, j, k⟩, rfl⟩; exact isPreconnected_gridObstacle A B ε i j k
  sUnion_eq := by
    ext ⟨x, y, t⟩
    constructor
    · rintro ⟨_, ⟨⟨i, j, k⟩, rfl⟩, hp⟩
      have h := gridObstacle_subset_nbhd A B ε i j k hp
      exact ⟨h.1.1, h.2⟩
    · intro hp
      obtain ⟨i, j, k, hmem⟩ := exists_mem_gridObstacle A B ε hp
      exact ⟨gridObstacle A B ε i j k, ⟨⟨i, j, k⟩, rfl⟩, hmem⟩

theorem gridObstacleCover_inner_eq {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) :
    (gridObstacleCover A B ε).inner =
      Set.range (fun p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1) =>
        gridObstacle A B ε p.1 p.2.1 p.2.2) := by
  rfl

end GridObstacles

end Papers.arxiv_1507_03819
