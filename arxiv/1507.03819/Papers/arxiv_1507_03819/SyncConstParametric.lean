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

public import Papers.arxiv_1507_03819.SyncConstCritical
public import Papers.arxiv_1507_03819.ColeParametricSearch
public import Papers.arxiv_1507_03819.RadicalBranch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronous Constant Parametric Search (`thm:fdIC`, Remarks 1 and 2)

This module instantiates Cole's (1987) parametric search (`coleSortParametricTimeM`) on the
Euclidean sublevel endpoint branches of Section 3.1 (`sec:paramConst`, `main.tex:335–366`):

* `syncConstComputeTimeM`: exact `TimeM ℕ` algorithm computing `syncConstFrechetDist A B`.
* `thm_fdIC_costIsBigO` (**Theorem `thm:fdIC`**, `main.tex:353`): `O(P^2 T log(P T))` time for
  equal-size `P × T` quadrilateral meshes.
* `remark1_costIsBigO` (**Remark 1**, `main.tex:357–361`): `O(P Q T log(P Q T))` time for
  rectangular `P × T` and `Q × T` quadrilateral meshes.
* `remark2_minimum_counterexample`, `remark2_optimal_linear_interp_eq_max`,
  `remark2_costIsBigO` (**Remark 2**, `main.tex:363–366`): counterexample for the
  "minimum" slip in `main.tex:365` plus exact optimal linear-interpolation characterization and
  `O(T P^2 log P)` algorithm computing the maximum slice Fréchet distance.

## Main definitions

* `syncConstComputeTimeM`: exact `TimeM ℕ` algorithm computing `syncConstFrechetDist A B`.
* `QuadMesh.slice`, `remark2ComputeTimeM`: per-timestamp curve extraction and Remark 2 algorithm.

## Main results

* `syncConstComputeTimeM_ret`, `syncConstComputeTimeM_time_le`.
* `thm_fdIC_costIsBigO` (**Theorem `thm:fdIC`**), `remark1_costIsBigO` (**Remark 1**).
* `remark2_minimum_counterexample`, `remark2_optimal_linear_interp_eq_max`, `remark2_costIsBigO`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 3.1 (`sec:paramConst`), Theorem 4 (`thm:fdIC`), Remarks 1–2.
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

private theorem list_flatMap_length_le {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ L, (f x).length ≤ k) : (L.flatMap f).length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hk a List.mem_cons_self
    have h2 := ih fun x hx => hk x (List.mem_cons_of_mem a hx)
    nlinarith

private theorem foldl_max_ge (L : List ℝ) (init : ℝ) :
    init ≤ L.foldl max init ∧ ∀ x ∈ L, x ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init a)
    refine ⟨(le_max_left init a).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right init x).trans h1
    · exact h2 x hx'

/-- Helper relating `Nat.clog 2 n` to `Real.log n / Real.log 2`. -/
theorem clog_two_cast_le_div_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hpos : 1 ≤ Nat.clog 2 n := by
    have := Nat.clog_monotone 2 hn
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have h1 : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hge; push Not at hge
    have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
    omega
  have hpow_lt : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast h1
  have hlog : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hcast] at hlog
  have hdiv : (Nat.clog 2 n : ℝ) - 1 < Real.log (n : ℝ) / Real.log 2 :=
    (lt_div_iff₀ hlog2).mpr hlog
  linarith

section SyncConstParametric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Bridge to `QuadMesh` horizontal and vertical edge endpoints -/

private theorem eval_horiz_seg {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin P) (j : Fin (Q + 1)) (t : Fin (T + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1)) :
    A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ) =
      A.vertex i.castSucc t + (x - i.1) • (A.vertex i.succ t - A.vertex i.castSucc t) -
        B.vertex j t := by
  rw [A.eval_eq_pwlEval_x, B.eval_grid]
  have hp : (fun k => pwlEval T (fun s => A.vertex k s) (t : ℝ)) = fun k => A.vertex k t :=
    funext fun k => pwlEval_grid T _ t
  rw [hp, pwlEval_cell i.2 _ hx.1 hx.2]
  have h1 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (P + 1)) = i.castSucc := rfl
  have h2 : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (P + 1)) = i.succ := rfl
  rw [h1, h2, sub_smul, one_smul, smul_sub]
  abel

private theorem eval_vert_seg {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin Q) (t : Fin (T + 1)) {y : ℝ}
    (hy : y ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1)) :
    ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖ =
      ‖B.vertex j.castSucc t + (y - j.1) • (B.vertex j.succ t - B.vertex j.castSucc t) -
        A.vertex i t‖ := by
  rw [norm_sub_rev, A.eval_grid, B.eval_eq_pwlEval_x]
  have hp : (fun k => pwlEval T (fun s => B.vertex k s) (t : ℝ)) = fun k => B.vertex k t :=
    funext fun k => pwlEval_grid T _ t
  rw [hp, pwlEval_cell j.2 _ hy.1 hy.2]
  have h1 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (Q + 1)) = j.castSucc := rfl
  have h2 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (Q + 1)) = j.succ := rfl
  rw [h1, h2, sub_smul, one_smul, smul_sub]
  congr 1; abel

private theorem horizEdgeMin_eq_segMin {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin P) (j : Fin (Q + 1)) (t : Fin (T + 1)) :
    horizEdgeMin A B i.1 j.1 t =
      segMin (A.vertex i.castSucc t)
        (A.vertex i.succ t - A.vertex i.castSucc t) (B.vertex j t) := by
  rw [horizEdgeMin_eq_sInf, ← segMin_eq_sInf (i.1 : ℝ)]
  congr 1; ext r; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by dsimp only; rw [eval_horiz_seg A B i j t hx]⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by dsimp only; rw [eval_horiz_seg A B i j t hx]⟩

private theorem vertEdgeMin_eq_segMin {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin Q) (t : Fin (T + 1)) :
    vertEdgeMin A B i.1 j.1 t =
      segMin (B.vertex j.castSucc t)
        (B.vertex j.succ t - B.vertex j.castSucc t) (A.vertex i t) := by
  rw [vertEdgeMin_eq_sInf, ← segMin_eq_sInf (j.1 : ℝ)]
  congr 1; ext r; constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (eval_vert_seg A B i j t hy).symm⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, eval_vert_seg A B i j t hy⟩

private theorem horizLayerSet_eq_seg {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i : Fin P) (j : Fin (Q + 1)) (t : Fin (T + 1)) :
    horizLayerSet A B ε i.1 j.1 t =
      {x : ℝ | x ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) ∧
        ‖A.vertex i.castSucc t + (x - i.1) • (A.vertex i.succ t - A.vertex i.castSucc t) -
          B.vertex j t‖ ≤ ε} := by
  ext x; rw [mem_horizLayerSet_iff]; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hx => by rw [eval_horiz_seg A B i j t hx]

private theorem vertLayerSet_eq_seg {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i : Fin (P + 1)) (j : Fin Q) (t : Fin (T + 1)) :
    vertLayerSet A B ε i.1 j.1 t =
      {y : ℝ | y ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) ∧
        ‖B.vertex j.castSucc t + (y - j.1) • (B.vertex j.succ t - B.vertex j.castSucc t) -
          A.vertex i t‖ ≤ ε} := by
  ext y; rw [mem_vertLayerSet_iff]; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hy => by rw [eval_vert_seg A B i j t hy]

/-! ## Nonnegativity and uniform vertex-distance upper bound -/

/-- Linear `MonoHomeomorph` scaling `[0, P]` onto `[0, Q]` for positive `P, Q`. -/
private noncomputable def linearMonoHomeomorph {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) :
    MonoHomeomorph P Q :=
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  MonoHomeomorph.ofStrictMono
    (fun x => ⟨x.1 * (Q : ℝ) / (P : ℝ),
      div_nonneg (mul_nonneg x.2.1 hQpos.le) hPpos.le,
      (div_le_iff₀ hPpos).mpr (by nlinarith [x.2.2])⟩)
    (Continuous.subtype_mk
      ((continuous_subtype_val.mul continuous_const).div_const (P : ℝ)) _)
    (fun a b hab => by
      change a.1 * (Q : ℝ) / (P : ℝ) < b.1 * (Q : ℝ) / (P : ℝ)
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab hQpos) hPpos)
    (Subtype.ext (by simp))
    (Subtype.ext (by simp [mul_div_cancel_left₀ _ hPpos.ne']))

theorem syncConstFrechetDist_nonneg_of_pos {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    0 ≤ syncConstFrechetDist A B :=
  le_syncConstFrechetDist ⟨linearMonoHomeomorph hP hQ⟩ A B fun π =>
    matchingCost_nonneg A B ((π.continuous_apply.comp continuous_fst).prodMk continuous_snd)

/-- Upper bound `syncConstFrechetDist A B ≤ M` whenever every vertex pair has distance `≤ M`. -/
theorem syncConstFrechetDist_le_of_vertex_le {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {M : ℝ}
    (hM : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (t : Fin (T + 1)),
      ‖A.vertex i t - B.vertex j t‖ ≤ M) :
    syncConstFrechetDist A B ≤ M := by
  rw [syncConstFrechetDist_le_iff_exists_bimonotone hP hQ]
  refine ⟨⟨fun s => s.1 * (P : ℝ), fun s => s.1 * (Q : ℝ),
    continuous_subtype_val.mul continuous_const, continuous_subtype_val.mul continuous_const,
    fun _ _ h => mul_le_mul_of_nonneg_right h (Nat.cast_nonneg P),
    fun _ _ h => mul_le_mul_of_nonneg_right h (Nat.cast_nonneg Q),
    by simp, by simp, by simp, by simp⟩, ?_⟩
  rw [bimonotoneSyncConstCost_le_iff]
  intro s t
  set x := s.1 * (P : ℝ)
  set y := s.1 * (Q : ℝ)
  set τ := t.1
  have hx_mem : x ∈ Set.Icc (0 : ℝ) P :=
    ⟨mul_nonneg s.2.1 (Nat.cast_nonneg P),
      by simpa using mul_le_mul_of_nonneg_right s.2.2 (Nat.cast_nonneg P)⟩
  have hy_mem : y ∈ Set.Icc (0 : ℝ) Q :=
    ⟨mul_nonneg s.2.1 (Nat.cast_nonneg Q),
      by simpa using mul_le_mul_of_nonneg_right s.2.2 (Nat.cast_nonneg Q)⟩
  obtain ⟨i, hi, hxi0, hxi1⟩ := exists_unit_cell hP hx_mem
  obtain ⟨j, hj, hyj0, hyj1⟩ := exists_unit_cell hQ hy_mem
  have hrow : ∀ (i' : Fin (P + 1)) (j' : Fin (Q + 1)),
      ‖pwlEval T (fun k => A.vertex i' k) τ - pwlEval T (fun k => B.vertex j' k) τ‖ ≤ M := by
    intro i' j'
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have hτ0 : τ = ((0 : Fin 1) : ℝ) := by
        simpa using le_antisymm (by simpa using t.2.2) t.2.1
      rw [hτ0, pwlEval_grid, pwlEval_grid]
      exact hM i' j' 0
    · obtain ⟨k, hk, htk0, htk1⟩ := exists_unit_cell hT t.2
      rw [pwlEval_cell hk _ htk0 htk1, pwlEval_cell hk _ htk0 htk1]
      set θ := τ - (k : ℝ)
      have hθ0 : 0 ≤ θ := by linarith
      have hθ1 : 0 ≤ 1 - θ := by linarith
      have hsub : ((1 - θ) • A.vertex ⟨i'.1, i'.2⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ +
            θ • A.vertex ⟨i'.1, i'.2⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩) -
          ((1 - θ) • B.vertex ⟨j'.1, j'.2⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ +
            θ • B.vertex ⟨j'.1, j'.2⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩) =
          (1 - θ) • (A.vertex i' ⟨k, Nat.lt_succ_of_lt hk⟩ -
              B.vertex j' ⟨k, Nat.lt_succ_of_lt hk⟩) +
          θ • (A.vertex i' ⟨k + 1, Nat.succ_lt_succ hk⟩ -
              B.vertex j' ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
        rw [smul_sub, smul_sub]; abel
      rw [hsub]
      calc ‖_‖ ≤ ‖(1 - θ) • (A.vertex i' ⟨k, Nat.lt_succ_of_lt hk⟩ -
              B.vertex j' ⟨k, Nat.lt_succ_of_lt hk⟩)‖ +
            ‖θ • (A.vertex i' ⟨k + 1, Nat.succ_lt_succ hk⟩ -
              B.vertex j' ⟨k + 1, Nat.succ_lt_succ hk⟩)‖ := norm_add_le _ _
        _ = (1 - θ) * ‖A.vertex i' ⟨k, Nat.lt_succ_of_lt hk⟩ -
              B.vertex j' ⟨k, Nat.lt_succ_of_lt hk⟩‖ +
            θ * ‖A.vertex i' ⟨k + 1, Nat.succ_lt_succ hk⟩ -
              B.vertex j' ⟨k + 1, Nat.succ_lt_succ hk⟩‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ1, Real.norm_of_nonneg hθ0]
        _ ≤ (1 - θ) * M + θ * M := add_le_add
            (mul_le_mul_of_nonneg_left (hM i' j' ⟨k, Nat.lt_succ_of_lt hk⟩) hθ1)
            (mul_le_mul_of_nonneg_left (hM i' j' ⟨k + 1, Nat.succ_lt_succ hk⟩) hθ0)
        _ = M := by ring
  rw [A.eval_eq_pwlEval_x, B.eval_eq_pwlEval_x, pwlEval_cell hi _ hxi0 hxi1,
    pwlEval_cell hj _ hyj0 hyj1]
  set α := x - (i : ℝ)
  set β := y - (j : ℝ)
  have hα0 : 0 ≤ α := by linarith
  have hα1 : 0 ≤ 1 - α := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : 0 ≤ 1 - β := by linarith
  let a0 := pwlEval T (fun k => A.vertex ⟨i, Nat.lt_succ_of_lt hi⟩ k) τ
  let a1 := pwlEval T (fun k => A.vertex ⟨i + 1, Nat.succ_lt_succ hi⟩ k) τ
  let b0 := pwlEval T (fun k => B.vertex ⟨j, Nat.lt_succ_of_lt hj⟩ k) τ
  let b1 := pwlEval T (fun k => B.vertex ⟨j + 1, Nat.succ_lt_succ hj⟩ k) τ
  have hcomb : ((1 - α) • a0 + α • a1) - ((1 - β) • b0 + β • b1) =
      ((1 - α) * (1 - β)) • (a0 - b0) + ((1 - α) * β) • (a0 - b1) +
      (α * (1 - β)) • (a1 - b0) + (α * β) • (a1 - b1) := by
    have ha : (1 - α) • a0 = ((1 - α) * (1 - β)) • a0 + ((1 - α) * β) • a0 := by
      rw [← add_smul]; congr 1; ring
    have ha' : α • a1 = (α * (1 - β)) • a1 + (α * β) • a1 := by
      rw [← add_smul]; congr 1; ring
    have hb : (1 - β) • b0 = ((1 - α) * (1 - β)) • b0 + (α * (1 - β)) • b0 := by
      rw [← add_smul]; congr 1; ring
    have hb' : β • b1 = ((1 - α) * β) • b1 + (α * β) • b1 := by
      rw [← add_smul]; congr 1; ring
    rw [ha, ha', hb, hb']
    simp only [smul_sub]
    abel
  change ‖((1 - α) • a0 + α • a1) - ((1 - β) • b0 + β • b1)‖ ≤ M
  rw [hcomb]
  have hle00 : ‖a0 - b0‖ ≤ M := hrow ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨j, Nat.lt_succ_of_lt hj⟩
  have hle01 : ‖a0 - b1‖ ≤ M := hrow ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩
  have hle10 : ‖a1 - b0‖ ≤ M := hrow ⟨i + 1, Nat.succ_lt_succ hi⟩ ⟨j, Nat.lt_succ_of_lt hj⟩
  have hle11 : ‖a1 - b1‖ ≤ M := hrow ⟨i + 1, Nat.succ_lt_succ hi⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩
  calc ‖_‖ ≤ ‖((1 - α) * (1 - β)) • (a0 - b0) + ((1 - α) * β) • (a0 - b1) +
            (α * (1 - β)) • (a1 - b0)‖ + ‖(α * β) • (a1 - b1)‖ := norm_add_le _ _
    _ ≤ ‖((1 - α) * (1 - β)) • (a0 - b0) + ((1 - α) * β) • (a0 - b1)‖ +
          ‖(α * (1 - β)) • (a1 - b0)‖ + ‖(α * β) • (a1 - b1)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖((1 - α) * (1 - β)) • (a0 - b0)‖ + ‖((1 - α) * β) • (a0 - b1)‖ +
          ‖(α * (1 - β)) • (a1 - b0)‖ + ‖(α * β) • (a1 - b1)‖ := by gcongr; exact norm_add_le _ _
    _ = ((1 - α) * (1 - β)) * ‖a0 - b0‖ + ((1 - α) * β) * ‖a0 - b1‖ +
          (α * (1 - β)) * ‖a1 - b0‖ + (α * β) * ‖a1 - b1‖ := by
        rw [norm_smul, norm_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hα1 hβ1), Real.norm_of_nonneg (mul_nonneg hα1 hβ0),
          Real.norm_of_nonneg (mul_nonneg hα0 hβ1), Real.norm_of_nonneg (mul_nonneg hα0 hβ0)]
    _ ≤ ((1 - α) * (1 - β)) * M + ((1 - α) * β) * M + (α * (1 - β)) * M + (α * β) * M := by
        gcongr
    _ = M := by ring

/-! ## Exact `O(P Q T log(P Q T))` / `O(P² T log(P T))` algorithm (`thm:fdIC`, Remark 1) -/

/-- List of all `O(P Q T)` type-(a) vertex distances and type-(b) edge minima. -/
private noncomputable def syncConstBaseVals {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) : List ℝ :=
  let vtx := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).map fun t => ‖A.vertex i t - B.vertex j t‖
  let hMin := (List.finRange P).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).map fun t =>
        segMin (A.vertex i.castSucc t) (A.vertex i.succ t - A.vertex i.castSucc t) (B.vertex j t)
  let vMin := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange Q).flatMap fun j =>
      (List.finRange (T + 1)).map fun t =>
        segMin (B.vertex j.castSucc t) (B.vertex j.succ t - B.vertex j.castSucc t) (A.vertex i t)
  vtx ++ hMin ++ vMin

private theorem syncConstBaseVals_length_le {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    (syncConstBaseVals A B).length ≤ 3 * ((P + 1) * (Q + 1) * (T + 1)) := by
  unfold syncConstBaseVals; dsimp only
  simp only [List.length_append]
  have h1 : ((List.finRange (P + 1)).flatMap fun i => (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).map fun t => ‖A.vertex i t - B.vertex j t‖).length ≤
      (P + 1) * (Q + 1) * (T + 1) := by
    have hq : ∀ i ∈ List.finRange (P + 1),
        ((List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).map fun t => ‖A.vertex i t - B.vertex j t‖).length ≤
          (Q + 1) * (T + 1) := fun i _ =>
      (list_flatMap_length_le (List.finRange (Q + 1)) _ (T + 1) fun j _ => by
        rw [List.length_map, List.length_finRange]).trans (by rw [List.length_finRange])
    have := list_flatMap_length_le (List.finRange (P + 1)) _ ((Q + 1) * (T + 1)) hq
    rw [List.length_finRange, ← mul_assoc] at this; exact this
  have h2 : ((List.finRange P).flatMap fun i => (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).map fun t =>
        segMin (A.vertex i.castSucc t) (A.vertex i.succ t - A.vertex i.castSucc t)
          (B.vertex j t)).length ≤ (P + 1) * (Q + 1) * (T + 1) := by
    have hq : ∀ i ∈ List.finRange P,
        ((List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).map fun t =>
            segMin (A.vertex i.castSucc t) (A.vertex i.succ t - A.vertex i.castSucc t)
              (B.vertex j t)).length ≤ (Q + 1) * (T + 1) := fun i _ =>
      (list_flatMap_length_le (List.finRange (Q + 1)) _ (T + 1) fun j _ => by
        rw [List.length_map, List.length_finRange]).trans (by rw [List.length_finRange])
    have := list_flatMap_length_le (List.finRange P) _ ((Q + 1) * (T + 1)) hq
    rw [List.length_finRange] at this
    exact this.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ P))
  have h3 : ((List.finRange (P + 1)).flatMap fun i => (List.finRange Q).flatMap fun j =>
      (List.finRange (T + 1)).map fun t =>
        segMin (B.vertex j.castSucc t) (B.vertex j.succ t - B.vertex j.castSucc t)
          (A.vertex i t)).length ≤ (P + 1) * (Q + 1) * (T + 1) := by
    have hq : ∀ i ∈ List.finRange (P + 1),
        ((List.finRange Q).flatMap fun j =>
          (List.finRange (T + 1)).map fun t =>
            segMin (B.vertex j.castSucc t) (B.vertex j.succ t - B.vertex j.castSucc t)
              (A.vertex i t)).length ≤ (Q + 1) * (T + 1) := fun i _ =>
      (list_flatMap_length_le (List.finRange Q) _ (T + 1) fun j _ => by
        rw [List.length_map, List.length_finRange]).trans (by
          rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (Nat.le_succ Q))
    have := list_flatMap_length_le (List.finRange (P + 1)) _ ((Q + 1) * (T + 1)) hq
    rw [List.length_finRange, ← mul_assoc] at this; exact this
  omega

/-- List of all `O(P Q T)` horizontal and vertical endpoint `RadicalBranch`es on `(lo₁, hi₁)`. -/
private noncomputable def syncConstBranches {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (lo₁ : ℝ) : List RadicalBranch :=
  let hB := (List.finRange P).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).flatMap fun t =>
        let p₀ := A.vertex i.castSucc t
        let v := A.vertex i.succ t - A.vertex i.castSucc t
        let q := B.vertex j t
        [segLeftBranch (i.1 : ℝ) p₀ v q lo₁, segRightBranch (i.1 : ℝ) p₀ v q lo₁]
  let vB := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange Q).flatMap fun j =>
      (List.finRange (T + 1)).flatMap fun t =>
        let p₀ := B.vertex j.castSucc t
        let v := B.vertex j.succ t - B.vertex j.castSucc t
        let q := A.vertex i t
        [segLeftBranch (j.1 : ℝ) p₀ v q lo₁, segRightBranch (j.1 : ℝ) p₀ v q lo₁]
  hB ++ vB

private theorem syncConstBranches_length_le {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (lo₁ : ℝ) :
    (syncConstBranches A B lo₁).length ≤ 4 * ((P + 1) * (Q + 1) * (T + 1)) := by
  unfold syncConstBranches; dsimp only
  rw [List.length_append]
  have h1 : ((List.finRange P).flatMap fun i => (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).flatMap fun t =>
        [segLeftBranch (i.1 : ℝ) (A.vertex i.castSucc t)
            (A.vertex i.succ t - A.vertex i.castSucc t) (B.vertex j t) lo₁,
         segRightBranch (i.1 : ℝ) (A.vertex i.castSucc t)
            (A.vertex i.succ t - A.vertex i.castSucc t) (B.vertex j t) lo₁]).length ≤
      2 * ((P + 1) * (Q + 1) * (T + 1)) := by
    have hq : ∀ i ∈ List.finRange P,
        ((List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).flatMap fun t =>
            [segLeftBranch (i.1 : ℝ) (A.vertex i.castSucc t)
                (A.vertex i.succ t - A.vertex i.castSucc t) (B.vertex j t) lo₁,
             segRightBranch (i.1 : ℝ) (A.vertex i.castSucc t)
                (A.vertex i.succ t - A.vertex i.castSucc t) (B.vertex j t) lo₁]).length ≤
          (Q + 1) * ((T + 1) * 2) := fun i _ =>
      (list_flatMap_length_le (List.finRange (Q + 1)) _ ((T + 1) * 2) fun j _ =>
        (list_flatMap_length_le (List.finRange (T + 1)) _ 2 fun _ _ => le_rfl).trans
          (by rw [List.length_finRange])).trans (by rw [List.length_finRange])
    have := list_flatMap_length_le (List.finRange P) _ ((Q + 1) * ((T + 1) * 2)) hq
    rw [List.length_finRange] at this
    calc _ ≤ P * ((Q + 1) * ((T + 1) * 2)) := this
      _ ≤ (P + 1) * ((Q + 1) * ((T + 1) * 2)) := Nat.mul_le_mul_right _ (Nat.le_succ P)
      _ = 2 * ((P + 1) * (Q + 1) * (T + 1)) := by ring
  have h2 : ((List.finRange (P + 1)).flatMap fun i => (List.finRange Q).flatMap fun j =>
      (List.finRange (T + 1)).flatMap fun t =>
        [segLeftBranch (j.1 : ℝ) (B.vertex j.castSucc t)
            (B.vertex j.succ t - B.vertex j.castSucc t) (A.vertex i t) lo₁,
         segRightBranch (j.1 : ℝ) (B.vertex j.castSucc t)
            (B.vertex j.succ t - B.vertex j.castSucc t) (A.vertex i t) lo₁]).length ≤
      2 * ((P + 1) * (Q + 1) * (T + 1)) := by
    have hq : ∀ i ∈ List.finRange (P + 1),
        ((List.finRange Q).flatMap fun j =>
          (List.finRange (T + 1)).flatMap fun t =>
            [segLeftBranch (j.1 : ℝ) (B.vertex j.castSucc t)
                (B.vertex j.succ t - B.vertex j.castSucc t) (A.vertex i t) lo₁,
             segRightBranch (j.1 : ℝ) (B.vertex j.castSucc t)
                (B.vertex j.succ t - B.vertex j.castSucc t) (A.vertex i t) lo₁]).length ≤
          (Q + 1) * ((T + 1) * 2) := fun i _ =>
      (list_flatMap_length_le (List.finRange Q) _ ((T + 1) * 2) fun j _ =>
        (list_flatMap_length_le (List.finRange (T + 1)) _ 2 fun _ _ => le_rfl).trans
          (by rw [List.length_finRange])).trans (by
            rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (Nat.le_succ Q))
    have := list_flatMap_length_le (List.finRange (P + 1)) _ ((Q + 1) * ((T + 1) * 2)) hq
    rw [List.length_finRange] at this
    calc _ ≤ (P + 1) * ((Q + 1) * ((T + 1) * 2)) := this
      _ = 2 * ((P + 1) * (Q + 1) * (T + 1)) := by ring
  omega

/-- **Theorem `thm:fdIC` & Remark 1 (`main.tex:353–361`)**: Exact `TimeM ℕ` algorithm computing
`syncConstFrechetDist A B` using binary search on type-(a)/(b) values followed by Cole's
parametric search on the `O(P Q T)` Euclidean radical endpoint branches. -/
noncomputable def syncConstComputeTimeM {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) : TimeM ℕ ℝ := do
  let dec := syncConstDecideTimeM hP hQ A B
  let b0 ← dec 0
  if b0 then
    return 0
  else
    let baseVals := syncConstBaseVals A B
    TimeM.tick (baseVals.length + 1)
    let hi₀ := baseVals.foldl max 0 + 1
    let r₁ ← binarySearchListTimeM baseVals dec 0 hi₀
    let lo₁ := r₁.1
    let hi₁ := r₁.2
    let branches := syncConstBranches A B lo₁
    TimeM.tick (branches.length + 1)
    let r₂ ← coleSortParametricTimeM branches (RadicalBranch.evalAt lo₁)
      (branchRootsAt lo₁) dec lo₁ hi₁
    return r₂.2

/-- Exactness of `syncConstComputeTimeM`: its return value equals `syncConstFrechetDist A B`. -/
theorem syncConstComputeTimeM_ret {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    (syncConstComputeTimeM hP hQ A B).ret = syncConstFrechetDist A B := by
  unfold syncConstComputeTimeM
  set dec := syncConstDecideTimeM hP hQ A B
  simp only [ret_bind]
  by_cases hb0 : (dec 0).ret = true
  · rw [ite_eq_left hb0, ret_pure]
    have hle0 : syncConstFrechetDist A B ≤ 0 := (syncConstDecide_iff hP hQ A B 0).mp hb0
    exact (le_antisymm hle0 (syncConstFrechetDist_nonneg_of_pos hP hQ A B)).symm
  · rw [ite_eq_right hb0]
    simp only [ret_bind, ret_pure]
    have hdec0 : (dec 0).ret = false := Bool.eq_false_iff.mpr hb0
    set baseVals := syncConstBaseVals A B
    set hi₀ := baseVals.foldl max 0 + 1
    have hfold := foldl_max_ge baseVals 0
    have hhi0_pos : 0 < hi₀ := by linarith [hfold.1]
    have hdec_hi0 : (dec hi₀).ret = true := by
      rw [syncConstDecide_iff hP hQ A B hi₀]
      refine syncConstFrechetDist_le_of_vertex_le hP hQ A B fun i j t => ?_
      have hmem : ‖A.vertex i t - B.vertex j t‖ ∈ baseVals := by
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]; exact ⟨t, List.mem_finRange t, rfl⟩
      linarith [hfold.2 _ hmem]
    set T_dec := (Q + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) + 1
    have hdec_time : ∀ ε, (dec ε).time ≤ T_dec := fun ε => syncConstDecideTimeM_time_le hP hQ A B ε
    obtain ⟨b1, b2, b3, b4, b5, b6, _⟩ :=
      binarySearchListTimeM_spec baseVals dec T_dec 0 hi₀ hhi0_pos hdec0 hdec_hi0 hdec_time
    set lo₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.1
    set hi₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.2
    set branches := syncConstBranches A B lo₁
    obtain ⟨c1, c2, c3, c4, c5, c6, _⟩ :=
      coleSortParametricTimeM_spec branches (RadicalBranch.evalAt lo₁) (branchRootsAt lo₁)
        dec T_dec lo₁ hi₁ b2 b4 b5 (branchRootsAt_length_le lo₁)
        (fun a b l r hl hlr _ hno => branchRootsAt_orderConstantOn b1 a b hl hlr hno) hdec_time
    set lo₂ := (coleSortParametricTimeM branches (RadicalBranch.evalAt lo₁)
      (branchRootsAt lo₁) dec lo₁ hi₁).ret.1
    set hi₂ := (coleSortParametricTimeM branches (RadicalBranch.evalAt lo₁)
      (branchRootsAt lo₁) dec lo₁ hi₁).ret.2
    have hnocrit : ∀ ε, lo₂ < ε → ε < hi₂ → ¬IsSyncConstCritical A B ε := by
      intro ε hε1 hε2 hcrit
      have hε_in1 : lo₁ < ε ∧ ε < hi₁ := ⟨lt_of_le_of_lt c1 hε1, lt_of_lt_of_le hε2 c3⟩
      have hmem_vtx : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (t : Fin (T + 1)),
          ‖A.vertex i t - B.vertex j t‖ ∈ baseVals := fun i j t => by
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]; exact ⟨t, List.mem_finRange t, rfl⟩
      have hmem_hMin : ∀ (i : Fin P) (j : Fin (Q + 1)) (t : Fin (T + 1)),
          horizEdgeMin A B i.1 j.1 t ∈ baseVals := fun i j t => by
        rw [horizEdgeMin_eq_segMin]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]; exact ⟨t, List.mem_finRange t, rfl⟩
      have hmem_vMin : ∀ (i : Fin (P + 1)) (j : Fin Q) (t : Fin (T + 1)),
          vertEdgeMin A B i.1 j.1 t ∈ baseVals := fun i j t => by
        rw [vertEdgeMin_eq_segMin]
        refine List.mem_append_right _ ?_
        rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]; exact ⟨t, List.mem_finRange t, rfl⟩
      rcases (isSyncConstCritical_iff A B ε).mp hcrit with
        ⟨i, j, t, rfl⟩ | ⟨i, j, t, rfl⟩ | ⟨i, j, t, rfl⟩ |
        ⟨i, j₁, j₂, t₁, t₂, hm1, hm2, heq⟩ | ⟨i₁, i₂, j, t₁, t₂, hm1, hm2, heq⟩
      · exact b6 _ (hmem_vtx i j t) hε_in1
      · exact b6 _ (hmem_hMin i j t) hε_in1
      · exact b6 _ (hmem_vMin i j t) hε_in1
      · have hm1_le : horizEdgeMin A B i.1 j₁.1 t₁ ≤ lo₁ := by
          by_contra hgt; push Not at hgt
          exact b6 _ (hmem_hMin i j₁ t₁) ⟨hgt, lt_of_le_of_lt hm1 hε_in1.2⟩
        have hm2_le : horizEdgeMin A B i.1 j₂.1 t₂ ≤ lo₁ := by
          by_contra hgt; push Not at hgt
          exact b6 _ (hmem_hMin i j₂ t₂) ⟨hgt, lt_of_le_of_lt hm2 hε_in1.2⟩
        set bL := segLeftBranch (i.1 : ℝ) (A.vertex i.castSucc t₁)
          (A.vertex i.succ t₁ - A.vertex i.castSucc t₁) (B.vertex j₁ t₁) lo₁
        set bR := segRightBranch (i.1 : ℝ) (A.vertex i.castSucc t₂)
          (A.vertex i.succ t₂ - A.vertex i.castSucc t₂) (B.vertex j₂ t₂) lo₁
        have hbL_mem : bL ∈ branches := by
          refine List.mem_append_left _ ?_
          rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_flatMap]; refine ⟨j₁, List.mem_finRange j₁, ?_⟩
          rw [List.mem_flatMap]; refine ⟨t₁, List.mem_finRange t₁, by simp [bL]⟩
        have hbR_mem : bR ∈ branches := by
          refine List.mem_append_left _ ?_
          rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_flatMap]; refine ⟨j₂, List.mem_finRange j₂, ?_⟩
          rw [List.mem_flatMap]; refine ⟨t₂, List.mem_finRange t₂, by simp [bR]⟩
        have hL_eq : horizLeft A B i.1 j₁.1 t₁ ε = bL.evalAt lo₁ ε := by
          rw [horizLeft_eq_sInf, horizLayerSet_eq_seg]
          exact segLeftBranch_eval_eq (i.1 : ℝ) _ _ _ b1
            ((horizEdgeMin_eq_segMin A B i j₁ t₁) ▸ hm1_le) hε_in1.1
            fun ⟨h1, h2⟩ => b6 _ (hmem_vtx i.castSucc j₁ t₁) ⟨h1, lt_of_le_of_lt h2 hε_in1.2⟩
        have hR_eq : horizRight A B i.1 j₂.1 t₂ ε = bR.evalAt lo₁ ε := by
          rw [horizRight_eq_sSup, horizLayerSet_eq_seg]
          refine segRightBranch_eval_eq (i.1 : ℝ) _ _ _ b1
            ((horizEdgeMin_eq_segMin A B i j₂ t₂) ▸ hm2_le) hε_in1.1
            fun ⟨h1, h2⟩ => ?_
          have hsimp : A.vertex i.castSucc t₂ + (A.vertex i.succ t₂ - A.vertex i.castSucc t₂) -
              B.vertex j₂ t₂ = A.vertex i.succ t₂ - B.vertex j₂ t₂ := by abel
          rw [hsimp] at h1 h2
          exact b6 _ (hmem_vtx i.succ j₂ t₂) ⟨h1, lt_of_le_of_lt h2 hε_in1.2⟩
        have hne := RadicalBranch.left_ne_right_of_orderConstantOn b1 c1 c2
          (segLeftBranch_beta_nonpos _ _ _ _ _) (segRightBranch_beta_nonneg _ _ _ _ _)
          (fun h1 h2 => segLeftBranch_ne_right_const _ _ _ _ _ _ _ _ h1 h2)
          (c6 bL hbL_mem bR hbR_mem) ε hε1 hε2
        exact hne (hL_eq.symm.trans (heq.trans hR_eq))
      · have hm1_le : vertEdgeMin A B i₁.1 j.1 t₁ ≤ lo₁ := by
          by_contra hgt; push Not at hgt
          exact b6 _ (hmem_vMin i₁ j t₁) ⟨hgt, lt_of_le_of_lt hm1 hε_in1.2⟩
        have hm2_le : vertEdgeMin A B i₂.1 j.1 t₂ ≤ lo₁ := by
          by_contra hgt; push Not at hgt
          exact b6 _ (hmem_vMin i₂ j t₂) ⟨hgt, lt_of_le_of_lt hm2 hε_in1.2⟩
        set bL := segLeftBranch (j.1 : ℝ) (B.vertex j.castSucc t₁)
          (B.vertex j.succ t₁ - B.vertex j.castSucc t₁) (A.vertex i₁ t₁) lo₁
        set bR := segRightBranch (j.1 : ℝ) (B.vertex j.castSucc t₂)
          (B.vertex j.succ t₂ - B.vertex j.castSucc t₂) (A.vertex i₂ t₂) lo₁
        have hbL_mem : bL ∈ branches := by
          refine List.mem_append_right _ ?_
          rw [List.mem_flatMap]; refine ⟨i₁, List.mem_finRange i₁, ?_⟩
          rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
          rw [List.mem_flatMap]; refine ⟨t₁, List.mem_finRange t₁, by simp [bL]⟩
        have hbR_mem : bR ∈ branches := by
          refine List.mem_append_right _ ?_
          rw [List.mem_flatMap]; refine ⟨i₂, List.mem_finRange i₂, ?_⟩
          rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
          rw [List.mem_flatMap]; refine ⟨t₂, List.mem_finRange t₂, by simp [bR]⟩
        have hL_eq : vertLeft A B i₁.1 j.1 t₁ ε = bL.evalAt lo₁ ε := by
          rw [vertLeft_eq_sInf, vertLayerSet_eq_seg]
          refine segLeftBranch_eval_eq (j.1 : ℝ) _ _ _ b1
            ((vertEdgeMin_eq_segMin A B i₁ j t₁) ▸ hm1_le) hε_in1.1
            fun ⟨h1, h2⟩ => ?_
          rw [norm_sub_rev] at h1 h2
          exact b6 _ (hmem_vtx i₁ j.castSucc t₁) ⟨h1, lt_of_le_of_lt h2 hε_in1.2⟩
        have hR_eq : vertRight A B i₂.1 j.1 t₂ ε = bR.evalAt lo₁ ε := by
          rw [vertRight_eq_sSup, vertLayerSet_eq_seg]
          refine segRightBranch_eval_eq (j.1 : ℝ) _ _ _ b1
            ((vertEdgeMin_eq_segMin A B i₂ j t₂) ▸ hm2_le) hε_in1.1
            fun ⟨h1, h2⟩ => ?_
          have hsimp : ‖B.vertex j.castSucc t₂ + (B.vertex j.succ t₂ - B.vertex j.castSucc t₂) -
              A.vertex i₂ t₂‖ = ‖A.vertex i₂ t₂ - B.vertex j.succ t₂‖ := by
            rw [norm_sub_rev]; congr 1; abel
          rw [hsimp] at h1 h2
          exact b6 _ (hmem_vtx i₂ j.succ t₂) ⟨h1, lt_of_le_of_lt h2 hε_in1.2⟩
        have hne := RadicalBranch.left_ne_right_of_orderConstantOn b1 c1 c2
          (segLeftBranch_beta_nonpos _ _ _ _ _) (segRightBranch_beta_nonneg _ _ _ _ _)
          (fun h1 h2 => segLeftBranch_ne_right_const _ _ _ _ _ _ _ _ h1 h2)
          (c6 bL hbL_mem bR hbR_mem) ε hε1 hε2
        exact hne (hL_eq.symm.trans (heq.trans hR_eq))
    have hgt_lo2 : lo₂ < syncConstFrechetDist A B := by
      by_contra hle; push Not at hle
      have : (dec lo₂).ret = true := (syncConstDecide_iff hP hQ A B lo₂).mpr hle
      rw [c4] at this; cases this
    have hle_hi2 : syncConstFrechetDist A B ≤ hi₂ := (syncConstDecide_iff hP hQ A B hi₂).mp c5
    by_contra hne
    have hlt_hi2 : syncConstFrechetDist A B < hi₂ := lt_of_le_of_ne hle_hi2 (Ne.symm hne)
    exact hnocrit _ hgt_lo2 hlt_hi2 (syncConstFrechetDist_isCritical hP hQ A B)

/-- Explicit polynomial-logarithmic step bound for `syncConstComputeTimeM`. -/
theorem syncConstComputeTimeM_time_le {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    let M := (P + 1) * (Q + 1) * (T + 1)
    (syncConstComputeTimeM hP hQ A B).time ≤
      (10 * coleSortConst + 100) * M * (Nat.clog 2 M + 3) := by
  dsimp only
  set M := (P + 1) * (Q + 1) * (T + 1)
  have hM_pos : 1 ≤ M :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos P) (Nat.succ_pos Q)) (Nat.succ_pos T)
  unfold syncConstComputeTimeM
  set dec := syncConstDecideTimeM hP hQ A B
  set T_dec := (Q + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) + 1
  have hTdec_le : T_dec ≤ 4 * M := by
    have h1 : 2 * P + 1 ≤ 2 * (P + 1) := by omega
    have h2 : P + 1 ≤ (P + 1) * (T + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos T)
    have h3 : (2 * P + 1) * (T + 1) + (P + 1) ≤ 3 * (P + 1) * (T + 1) := by nlinarith
    have h4 : (Q + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) ≤ 3 * M := by
      have := Nat.mul_le_mul_left (Q + 1) h3
      have hcomm : (Q + 1) * (3 * (P + 1) * (T + 1)) = 3 * M := by dsimp only [M]; ring
      omega
    omega
  have hdec_time : ∀ ε, (dec ε).time ≤ T_dec := fun ε => syncConstDecideTimeM_time_le hP hQ A B ε
  simp only [time_bind]
  by_cases hb0 : (dec 0).ret = true
  · rw [ite_eq_left hb0, time_pure, add_zero]
    have h0 := (hdec_time 0).trans hTdec_le
    have h4M : 4 * M ≤ (10 * coleSortConst + 100) * M :=
      Nat.mul_le_mul_right M (by omega)
    exact h0.trans (h4M.trans (Nat.le_mul_of_pos_right _ (by omega)))
  · rw [ite_eq_right hb0]
    simp only [time_bind, time_tick, time_pure, add_zero]
    have hdec0 : (dec 0).ret = false := Bool.eq_false_iff.mpr hb0
    set baseVals := syncConstBaseVals A B
    set hi₀ := baseVals.foldl max 0 + 1
    have hfold := foldl_max_ge baseVals 0
    have hhi0_pos : 0 < hi₀ := by linarith [hfold.1]
    have hdec_hi0 : (dec hi₀).ret = true := by
      rw [syncConstDecide_iff hP hQ A B hi₀]
      refine syncConstFrechetDist_le_of_vertex_le hP hQ A B fun i j t => ?_
      have hmem : ‖A.vertex i t - B.vertex j t‖ ∈ baseVals := by
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]; exact ⟨t, List.mem_finRange t, rfl⟩
      linarith [hfold.2 _ hmem]
    obtain ⟨b1, b2, _, b4, b5, _, hb_time⟩ :=
      binarySearchListTimeM_spec baseVals dec T_dec 0 hi₀ hhi0_pos hdec0 hdec_hi0 hdec_time
    set lo₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.1
    set hi₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.2
    set branches := syncConstBranches A B lo₁
    obtain ⟨_, _, _, _, _, _, hc_time⟩ :=
      coleSortParametricTimeM_spec branches (RadicalBranch.evalAt lo₁) (branchRootsAt lo₁)
        dec T_dec lo₁ hi₁ b2 b4 b5 (branchRootsAt_length_le lo₁)
        (fun a b l r hl hlr _ hno => branchRootsAt_orderConstantOn b1 a b hl hlr hno) hdec_time
    have hblen : baseVals.length ≤ 3 * M := syncConstBaseVals_length_le A B
    have hbrlen : branches.length ≤ 4 * M := syncConstBranches_length_le A B lo₁
    have hclog_4M : ∀ n, n ≤ 4 * M → Nat.clog 2 n ≤ Nat.clog 2 M + 2 := fun n hn => by
      have hle : n ≤ 2 ^ (Nat.clog 2 M + 2) := by
        have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
        have hpow : 2 ^ (Nat.clog 2 M + 2) = 4 * 2 ^ Nat.clog 2 M := by rw [pow_add]; ring
        omega
      exact (Nat.clog_monotone 2 hle).trans_eq (Nat.clog_pow 2 _ (by norm_num))
    have hclog_b : Nat.clog 2 baseVals.length ≤ Nat.clog 2 M + 2 := hclog_4M _ (by omega)
    have hclog_b1 : Nat.clog 2 (baseVals.length + 1) ≤ Nat.clog 2 M + 2 := hclog_4M _ (by omega)
    have hclog_br : Nat.clog 2 branches.length ≤ Nat.clog 2 M + 2 := hclog_4M _ hbrlen
    have ht0 : (dec 0).time ≤ 4 * M := (hdec_time 0).trans hTdec_le
    have h_bs1 : baseVals.length * Nat.clog 2 baseVals.length ≤ 3 * M * (Nat.clog 2 M + 3) :=
      Nat.mul_le_mul hblen (by omega)
    have h_bs2 : Nat.clog 2 (baseVals.length + 1) * (T_dec + 2) ≤ 6 * M * (Nat.clog 2 M + 3) := by
      have : T_dec + 2 ≤ 6 * M := by omega
      calc Nat.clog 2 (baseVals.length + 1) * (T_dec + 2)
          ≤ (Nat.clog 2 M + 3) * (6 * M) := Nat.mul_le_mul (by omega) this
        _ = 6 * M * (Nat.clog 2 M + 3) := by ring
    have h_cole : coleSortConst * (branches.length + T_dec + 1) * (Nat.clog 2 branches.length + 1) ≤
        9 * coleSortConst * M * (Nat.clog 2 M + 3) := by
      have ha : branches.length + T_dec + 1 ≤ 9 * M := by omega
      have hb : Nat.clog 2 branches.length + 1 ≤ Nat.clog 2 M + 3 := by omega
      calc coleSortConst * (branches.length + T_dec + 1) * (Nat.clog 2 branches.length + 1)
          ≤ coleSortConst * (9 * M) * (Nat.clog 2 M + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
        _ = 9 * coleSortConst * M * (Nat.clog 2 M + 3) := by ring
    have h_lin : 4 * M + (baseVals.length + 1) + baseVals.length + (branches.length + 1) ≤
        16 * M * (Nat.clog 2 M + 3) := by
      have : 4 * M + (baseVals.length + 1) + baseVals.length + (branches.length + 1) ≤ 16 * M := by
        omega
      calc _ ≤ 16 * M * 1 := by omega
        _ ≤ 16 * M * (Nat.clog 2 M + 3) := Nat.mul_le_mul_left _ (by omega)
    have hdist : (10 * coleSortConst + 100) * M * (Nat.clog 2 M + 3) =
        10 * coleSortConst * M * (Nat.clog 2 M + 3) + 100 * M * (Nat.clog 2 M + 3) := by ring
    have h9 : 9 * coleSortConst * M * (Nat.clog 2 M + 3) ≤
        10 * coleSortConst * M * (Nat.clog 2 M + 3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have h25 : 3 * M * (Nat.clog 2 M + 3) + 6 * M * (Nat.clog 2 M + 3) +
        16 * M * (Nat.clog 2 M + 3) ≤ 100 * M * (Nat.clog 2 M + 3) := by
      have : 3 * M * (Nat.clog 2 M + 3) + 6 * M * (Nat.clog 2 M + 3) +
          16 * M * (Nat.clog 2 M + 3) = 25 * M * (Nat.clog 2 M + 3) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega

/-- **Section 3.1, Remark 1 (`main.tex:357–361`)**: Exact synchronous constant Fréchet distance
between rectangular `P × T` and `Q × T` meshes in `O(P Q T log(P Q T))` time. -/
theorem remark1_costIsBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun n : ℕ × ℕ × ℕ =>
        (n.1 : ℝ) * (n.2.1 : ℝ) * (n.2.2 : ℝ) *
          Real.log ((n.1 : ℝ) * (n.2.1 : ℝ) * (n.2.2 : ℝ)))
      (fun x : Σ p : ℕ × ℕ × ℕ,
        PLift (0 < p.1 ∧ 0 < p.2.1) × QuadMesh p.1 p.2.2 E × QuadMesh p.2.1 p.2.2 E => x.1)
      (fun x => (syncConstComputeTimeM x.2.1.down.1 x.2.1.down.2 x.2.2.1 x.2.2.2).time) := by
  set C := 10 * coleSortConst + 100
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ × ℕ =>
      let M := (n.1 + 1) * (n.2.1 + 1) * (n.2.2 + 1)
      C * M * (Nat.clog 2 M + 3)) ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2.1 ≤ b.2.1 := hab.2.1
    have h3 : a.2.2 ≤ b.2.2 := hab.2.2
    dsimp only
    have hM : (a.1 + 1) * (a.2.1 + 1) * (a.2.2 + 1) ≤ (b.1 + 1) * (b.2.1 + 1) * (b.2.2 + 1) := by
      gcongr
    have hclog := Nat.clog_monotone 2 hM
    gcongr
  · refine Asymptotics.IsBigO.of_bound ((C : ℝ) * 8 * (8 / Real.log 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop ((2, 2, 2) : ℕ × ℕ × ℕ)] with n hn
    have hP : 2 ≤ n.1 := hn.1
    have hQ : 2 ≤ n.2.1 := hn.2.1
    have hT : 2 ≤ n.2.2 := hn.2.2
    set M := (n.1 + 1) * (n.2.1 + 1) * (n.2.2 + 1)
    set N := n.1 * n.2.1 * n.2.2
    have hN_ge : 8 ≤ N := by
      have hPQ : 4 ≤ n.1 * n.2.1 := by nlinarith
      dsimp only [N]; nlinarith
    have hM_le : M ≤ 8 * N := by
      have h1 : n.1 + 1 ≤ 2 * n.1 := by omega
      have h2 : n.2.1 + 1 ≤ 2 * n.2.1 := by omega
      have h3 : n.2.2 + 1 ≤ 2 * n.2.2 := by omega
      calc M = (n.1 + 1) * (n.2.1 + 1) * (n.2.2 + 1) := rfl
        _ ≤ (2 * n.1) * (2 * n.2.1) * (2 * n.2.2) := by gcongr
        _ = 8 * N := by dsimp only [N]; ring
    have hlogN_ge : 3 * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h8 : (2 : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hN_ge
      have h := Real.log_le_log (by positivity) h8
      rw [Real.log_pow] at h; norm_num at h; exact h
    have hM_ge2 : 2 ≤ M := by
      have : 1 ≤ (n.1 + 1) * (n.2.1 + 1) := by nlinarith
      dsimp only [M]; nlinarith
    have hclog_le := clog_two_cast_le_div_log M hM_ge2
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 3 * Real.log 2 := by
      have hle' : (M : ℝ) ≤ (2 : ℝ) ^ 3 * (N : ℝ) := by
        have : (M : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hM_le
        linarith
      have h := Real.log_le_log (by positivity) hle'
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
      norm_num at h; linarith
    have hclog3 : (Nat.clog 2 M : ℝ) + 3 ≤ (8 / Real.log 2) * Real.log (N : ℝ) := by
      have h1 : Real.log (M : ℝ) / Real.log 2 ≤ Real.log (N : ℝ) / Real.log 2 + 3 := by
        rw [div_le_iff₀ hlog2_pos]
        have hmul : (Real.log (N : ℝ) / Real.log 2 + 3) * Real.log 2 =
            Real.log (N : ℝ) + 3 * Real.log 2 := by field_simp [hlog2_pos.ne']
        linarith
      have h2 : (3 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlogN_ge
      have h3 : (8 / Real.log 2) * Real.log (N : ℝ) = 8 * (Real.log (N : ℝ) / Real.log 2) := by
        ring
      linarith
    have hN_cast : ((n.1 : ℝ) * (n.2.1 : ℝ) * (n.2.2 : ℝ)) = (N : ℝ) := by
      dsimp only [N]; push_cast; ring
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith
    rw [hN_cast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hlogN_nn)]
    push_cast
    have hM_cast : (M : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hM_le
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc (C : ℝ) * (M : ℝ) * ((Nat.clog 2 M : ℝ) + 3)
        ≤ (C : ℝ) * (8 * (N : ℝ)) * ((8 / Real.log 2) * Real.log (N : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_cast hC_nn) hclog3
            (by positivity) (by positivity)
      _ = (C : ℝ) * 8 * (8 / Real.log 2) * ((N : ℝ) * Real.log (N : ℝ)) := by ring
  · intro x
    exact syncConstComputeTimeM_time_le x.2.1.down.1 x.2.1.down.2 x.2.2.1 x.2.2.2

/-- **Theorem `thm:fdIC` (`main.tex:353`)**: The synchronous constant Fréchet distance between
equal-size `P × T` quadrilateral meshes can be computed in `O(P² T log(P T))` time. -/
theorem thm_fdIC_costIsBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun n : ℕ × ℕ => (n.1 : ℝ) ^ 2 * (n.2 : ℝ) * Real.log ((n.1 : ℝ) * (n.2 : ℝ)))
      (fun x : Σ p : ℕ × ℕ, PLift (0 < p.1) × QuadMesh p.1 p.2 E × QuadMesh p.1 p.2 E => x.1)
      (fun x => (syncConstComputeTimeM x.2.1.down x.2.1.down x.2.2.1 x.2.2.2).time) := by
  set C := 10 * coleSortConst + 100
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ =>
      let M := (n.1 + 1) * (n.1 + 1) * (n.2 + 1)
      C * M * (Nat.clog 2 M + 3)) ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2 ≤ b.2 := hab.2
    dsimp only
    have hM : (a.1 + 1) * (a.1 + 1) * (a.2 + 1) ≤ (b.1 + 1) * (b.1 + 1) * (b.2 + 1) := by gcongr
    have hclog := Nat.clog_monotone 2 hM
    gcongr
  · refine Asymptotics.IsBigO.of_bound ((C : ℝ) * 8 * (10 / Real.log 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop ((2, 2) : ℕ × ℕ)] with n hn
    have hP : 2 ≤ n.1 := hn.1
    have hT : 2 ≤ n.2 := hn.2
    set M := (n.1 + 1) * (n.1 + 1) * (n.2 + 1)
    set PT := n.1 * n.2
    have hPT_ge : 4 ≤ PT := by dsimp only [PT]; nlinarith
    have hM_le : M ≤ 8 * n.1 * PT := by
      have h1 : n.1 + 1 ≤ 2 * n.1 := by omega
      have h2 : n.2 + 1 ≤ 2 * n.2 := by omega
      calc M = (n.1 + 1) * (n.1 + 1) * (n.2 + 1) := rfl
        _ ≤ (2 * n.1) * (2 * n.1) * (2 * n.2) := by gcongr
        _ = 8 * n.1 * PT := by dsimp only [PT]; ring
    have hM_le_sq : M ≤ 8 * PT ^ 2 := by
      have : n.1 ≤ PT := by dsimp only [PT]; nlinarith
      calc M ≤ 8 * n.1 * PT := hM_le
        _ ≤ 8 * PT * PT := by gcongr
        _ = 8 * PT ^ 2 := by ring
    have hlogPT_ge : 2 * Real.log 2 ≤ Real.log (PT : ℝ) := by
      have h4 : (2 : ℝ) ^ 2 ≤ (PT : ℝ) := by exact_mod_cast hPT_ge
      have h := Real.log_le_log (by positivity) h4
      rw [Real.log_pow] at h; norm_num at h; exact h
    have hM_ge2 : 2 ≤ M := by dsimp only [M]; nlinarith
    have hclog_le := clog_two_cast_le_div_log M hM_ge2
    have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (PT : ℝ) + 3 * Real.log 2 := by
      have hle' : (M : ℝ) ≤ (2 : ℝ) ^ 3 * (PT : ℝ) ^ 2 := by
        have : (M : ℝ) ≤ 8 * (PT : ℝ) ^ 2 := by exact_mod_cast hM_le_sq
        linarith
      have h := Real.log_le_log (by positivity) hle'
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      norm_num at h; linarith
    have hclog3 : (Nat.clog 2 M : ℝ) + 3 ≤ (10 / Real.log 2) * Real.log (PT : ℝ) := by
      have h1 : Real.log (M : ℝ) / Real.log 2 ≤ 2 * (Real.log (PT : ℝ) / Real.log 2) + 3 := by
        rw [div_le_iff₀ hlog2_pos]
        have hmul : (2 * (Real.log (PT : ℝ) / Real.log 2) + 3) * Real.log 2 =
            2 * Real.log (PT : ℝ) + 3 * Real.log 2 := by field_simp [hlog2_pos.ne']
        linarith
      have h2 : (2 : ℝ) ≤ Real.log (PT : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlogPT_ge
      have h3 : (10 / Real.log 2) * Real.log (PT : ℝ) =
          10 * (Real.log (PT : ℝ) / Real.log 2) := by ring
      linarith
    have hPT_cast : (n.1 : ℝ) * (n.2 : ℝ) = (PT : ℝ) := by dsimp only [PT]; push_cast; ring
    have hP2T_cast : (n.1 : ℝ) ^ 2 * (n.2 : ℝ) = (n.1 : ℝ) * (PT : ℝ) := by
      dsimp only [PT]; push_cast; ring
    have hlogPT_nn : 0 ≤ Real.log (PT : ℝ) := by linarith
    rw [hPT_cast, hP2T_cast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hlogPT_nn)]
    push_cast
    have hM_cast : (M : ℝ) ≤ 8 * (n.1 : ℝ) * (PT : ℝ) := by exact_mod_cast hM_le
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc (C : ℝ) * (M : ℝ) * ((Nat.clog 2 M : ℝ) + 3)
        ≤ (C : ℝ) * (8 * (n.1 : ℝ) * (PT : ℝ)) * ((10 / Real.log 2) * Real.log (PT : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_cast hC_nn) hclog3
            (by positivity) (by positivity)
      _ = (C : ℝ) * 8 * (10 / Real.log 2) * ((n.1 : ℝ) * (PT : ℝ) * Real.log (PT : ℝ)) := by ring
  · intro x
    exact syncConstComputeTimeM_time_le x.2.1.down x.2.1.down x.2.2.1 x.2.2.2

/-! ## Section 3.1, Remark 2 (`main.tex:363–366`): Sequences of curves without interpolations -/

/-- Extract the static curve at integer timestamp `t` as a `P × 0` mesh. -/
def QuadMesh.slice {P T : ℕ} (A : QuadMesh P T E) (t : Fin (T + 1)) : QuadMesh P 0 E where
  vertex i _ := A.vertex i t

/-- Evaluate a static `P × 0` curve at `(x, s)` equals `A.eval x (t : ℝ)`. -/
theorem QuadMesh.slice_eval {P T : ℕ} (A : QuadMesh P T E) (t : Fin (T + 1)) (x s : ℝ) :
    (A.slice t).eval x s = A.eval x (t : ℝ) := by
  rw [QuadMesh.eval_eq_pwlEval_x, QuadMesh.eval_eq_pwlEval_x]
  refine congrArg (fun f => pwlEval P f x) (funext fun i => ?_)
  rw [pwlEval_grid]
  have h1 : pwlEval 0 (fun j => (A.slice t).vertex i j) s =
      pwlEval 0 (fun j => (A.slice t).vertex i j) ((0 : Fin 1) : ℝ) := by
    rw [pwlEval_clamp 0 _ s]
    have h0 : max (0 : ℝ) (min ((0 : ℕ) : ℝ) s) = ((0 : Fin 1) : ℝ) := by
      simp only [Nat.cast_zero, Fin.val_zero]
      rcases le_total 0 s with h | h
      · rw [min_eq_left h, max_self]
      · rw [min_eq_right h, max_eq_left h]
    rw [h0]
  rw [h1, pwlEval_grid]; rfl

/-- **Counterexample for the "minimum" slip in Remark 2 (`main.tex:365`)**:
For `P = 1, T = 1` in `ℝ` with `A₀ = B₀ = 0` (`δ_F(A₀, B₀) = 0`) and `A₁ = 0, B₁ = 1`
(`δ_F(A₁, B₁) = 1`), every synchronous (even dynamic) matching between `A` and `B` has cost
`≥ 1 > 0 = min_t δ_F(A_t, B_t)`. -/
theorem remark2_minimum_counterexample :
    ∃ (A B : QuadMesh 1 1 ℝ),
      syncConstFrechetDist (A.slice 0) (B.slice 0) = 0 ∧
      syncConstFrechetDist (A.slice 1) (B.slice 1) = 1 ∧
      1 ≤ syncDynFrechetDist A B ∧
      1 ≤ syncConstFrechetDist A B := by
  let A : QuadMesh 1 1 ℝ := ⟨fun _ _ => 0⟩
  let B : QuadMesh 1 1 ℝ := ⟨fun _ t => if t = 0 then 0 else 1⟩
  have hB1 : ∀ x, B.eval x 1 = 1 := fun x => by
    rw [QuadMesh.eval_eq_pwlEval_x]
    have hrow : (fun i => pwlEval 1 (fun j => B.vertex i j) 1) = fun _ => (1 : ℝ) :=
      funext fun i => by
        have := pwlEval_grid 1 (fun j => B.vertex i j) 1
        simpa [B] using this
    rw [hrow]
    have hconst : ∀ y, pwlEval 1 (fun _ => (1 : ℝ)) y = 1 := fun y => by
      have hcl := pwlEval_clamp 1 (fun _ => (1 : ℝ)) y
      set z := max (0 : ℝ) (min (1 : ℝ) y)
      rw [hcl, pwlEval_cell (N := 1) (k := 0) Nat.zero_lt_one _ (by simp) (by simp)]
      simp
    exact hconst x
  have hA0 : ∀ x t, A.eval x t = 0 := fun x t => by
    have := norm_pwlEval_le (N := 1) (v := fun i => pwlEval 1 (fun j => A.vertex i j) t) (M := 0)
      (fun i => norm_pwlEval_le (N := 1) (v := fun j => A.vertex i j) (M := 0)
        (fun _ => by simp [A]) t) x
    rw [← QuadMesh.eval_eq_pwlEval_x] at this
    exact norm_le_zero_iff.mp this
  have hdyn_ge : 1 ≤ syncDynFrechetDist A B := by
    refine le_syncDynFrechetDist ⟨SyncDynMatching.ofMonoHomeomorph 1 (MonoHomeomorph.refl 1)⟩ A B
      fun μ => ?_
    have hpt := norm_sub_le_matchingCost A B μ.toHomeomorph.continuous (paramZero 1, paramEnd 1)
    have ht : (μ.toHomeomorph (paramZero 1, paramEnd 1)).2 = paramEnd 1 :=
      μ.snd_eq (paramZero 1) (paramEnd 1)
    simp only [ht, paramEnd_val, Nat.cast_one, hA0, hB1] at hpt
    simpa using hpt
  refine ⟨A, B, ?_, ?_, hdyn_ge,
    hdyn_ge.trans (syncDynFrechetDist_le_syncConst ⟨MonoHomeomorph.refl 1⟩ A B)⟩
  · refine le_antisymm ?_ (syncConstFrechetDist_nonneg_of_pos Nat.zero_lt_one Nat.zero_lt_one _ _)
    exact syncConstFrechetDist_le_of_vertex_le Nat.zero_lt_one Nat.zero_lt_one _ _ fun i j _ => by
      simp [A, B, QuadMesh.slice]
  · refine le_antisymm ?_ ?_
    · exact syncConstFrechetDist_le_of_vertex_le Nat.zero_lt_one Nat.zero_lt_one _ _ fun i j _ => by
        simp [A, B, QuadMesh.slice]
    · refine le_syncConstFrechetDist ⟨MonoHomeomorph.refl 1⟩ (A.slice 1) (B.slice 1) fun π => ?_
      have hpt := norm_sub_le_matchingCost (A.slice 1) (B.slice 1)
        ((π.continuous_apply.comp continuous_fst).prodMk continuous_snd)
        (paramZero 1, paramZero 0)
      rw [QuadMesh.slice_eval, QuadMesh.slice_eval] at hpt
      have h1cast : ((1 : Fin 2) : ℝ) = 1 := by norm_num
      rw [h1cast, hA0, hB1] at hpt
      simpa using hpt

/-- **Repaired Section 3.1, Remark 2 (`main.tex:363–366`)**: For two sequences of `T + 1` static
curves `A_t, B_t`, every synchronous dynamic matching on any mesh agreeing with `A_t, B_t` at
integer timestamps has distance at least `max_t δ_F(A_t, B_t)`, and conversely linearly
interpolating optimal slice bimonotone paths attains `max_t δ_F(A_t, B_t)`. -/
theorem remark2_optimal_linear_interp_eq_max {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : Fin (T + 1) → QuadMesh P 0 E) (B : Fin (T + 1) → QuadMesh Q 0 E) :
    let dMax := Finset.univ.sup' Finset.univ_nonempty (fun t => syncConstFrechetDist (A t) (B t))
    (∀ (MA : QuadMesh P T E) (MB : QuadMesh Q T E),
      (∀ t, MA.slice t = A t) → (∀ t, MB.slice t = B t) →
      dMax ≤ syncDynFrechetDist MA MB) ∧
    (∃ γ : Fin (T + 1) → BimonotonePath P Q,
      ∀ (k : Fin T) (s : ParamIcc 1) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
        ‖((1 - θ) • (A k.castSucc).eval ((γ k.castSucc).fst s) 0 +
            θ • (A k.succ).eval ((γ k.succ).fst s) 0) -
         ((1 - θ) • (B k.castSucc).eval ((γ k.castSucc).snd s) 0 +
            θ • (B k.succ).eval ((γ k.succ).snd s) 0)‖ ≤ dMax) := by
  intro dMax
  constructor
  · intro MA MB hMA hMB
    rw [Finset.sup'_le_iff]
    intro t _
    refine le_syncDynFrechetDist
      ⟨SyncDynMatching.ofMonoHomeomorph T (linearMonoHomeomorph hP hQ)⟩ MA MB fun μ => ?_
    let pt : ParamIcc T := ⟨(t : ℝ), Nat.cast_nonneg t.1, by exact_mod_cast Nat.le_of_lt_succ t.2⟩
    have h0 : (μ.toHomeomorph (paramZero P, pt)).1 = paramZero Q := by
      obtain ⟨⟨p, t'⟩, hpt⟩ := μ.toHomeomorph.surjective (paramZero Q, pt)
      have ht : t' = pt := by simpa [μ.snd_eq] using congrArg Prod.snd hpt
      subst ht
      have hfst : (μ.toHomeomorph (p, pt)).1 = paramZero Q := congrArg Prod.fst hpt
      have hle : (μ.toHomeomorph (paramZero P, pt)).1.1 ≤ (paramZero Q).1 := by
        rw [← hfst]
        exact (μ.strictMono_fst pt).monotone (show paramZero P ≤ p by
          change (paramZero P).1 ≤ p.1; rw [paramZero_val]; exact p.2.1)
      apply Subtype.ext
      exact le_antisymm hle (by rw [paramZero_val]; exact (μ.toHomeomorph (paramZero P, pt)).1.2.1)
    have h1 : (μ.toHomeomorph (paramEnd P, pt)).1 = paramEnd Q := by
      obtain ⟨⟨p, t'⟩, hpt⟩ := μ.toHomeomorph.surjective (paramEnd Q, pt)
      have ht : t' = pt := by simpa [μ.snd_eq] using congrArg Prod.snd hpt
      subst ht
      have hfst : (μ.toHomeomorph (p, pt)).1 = paramEnd Q := congrArg Prod.fst hpt
      have hge : (paramEnd Q).1 ≤ (μ.toHomeomorph (paramEnd P, pt)).1.1 := by
        rw [← hfst]
        exact (μ.strictMono_fst pt).monotone (show p ≤ paramEnd P by
          change p.1 ≤ (paramEnd P).1; rw [paramEnd_val]; exact p.2.2)
      apply Subtype.ext
      exact le_antisymm (by rw [paramEnd_val]; exact (μ.toHomeomorph (paramEnd P, pt)).1.2.2) hge
    let πt : MonoHomeomorph P Q :=
      MonoHomeomorph.ofStrictMono (fun p => (μ.toHomeomorph (p, pt)).1)
        (continuous_fst.comp
          (μ.toHomeomorph.continuous.comp (continuous_id.prodMk continuous_const)))
        (μ.strictMono_fst pt) h0 h1
    have hle : syncConstFrechetDist (A t) (B t) ≤
        matchingCost (A t) (B t) (fun x => (πt.apply x.1, x.2)) :=
      syncConstFrechetDist_le (A t) (B t) πt
    refine hle.trans ?_
    have hcont_πt : Continuous (fun x : ParamIcc P × ParamIcc 0 => (πt.apply x.1, x.2)) :=
      (πt.continuous_apply.comp continuous_fst).prodMk continuous_snd
    rw [matchingCost_le_iff _ _ hcont_πt]
    intro ⟨p, r⟩
    have hπ : πt.apply p = (μ.toHomeomorph (p, pt)).1 := MonoHomeomorph.ofStrictMono_apply ..
    have hA_eq : (A t).eval p.1 r.1 = MA.eval p.1 pt.1 := by
      rw [← hMA t, QuadMesh.slice_eval]
    have hB_eq : (B t).eval (πt.apply p).1 r.1 =
        MB.eval (μ.toHomeomorph (p, pt)).1.1 (μ.toHomeomorph (p, pt)).2.1 := by
      rw [← hMB t, QuadMesh.slice_eval, hπ, μ.snd_eq]
    rw [hA_eq, hB_eq]
    exact norm_sub_le_matchingCost MA MB μ.toHomeomorph.continuous (p, pt)
  · have hex : ∀ t : Fin (T + 1), ∃ γ : BimonotonePath P Q,
        ∀ s : ParamIcc 1, ‖(A t).eval (γ.fst s) 0 - (B t).eval (γ.snd s) 0‖ ≤ dMax := by
      intro t
      have hle : syncConstFrechetDist (A t) (B t) ≤ dMax :=
        Finset.le_sup' (fun s => syncConstFrechetDist (A s) (B s)) (Finset.mem_univ t)
      obtain ⟨γ, hγ⟩ :=
        (syncConstFrechetDist_le_iff_exists_bimonotone hP hQ (A t) (B t) dMax).mp hle
      exact ⟨γ, fun s => by
        simpa [paramZero_val] using
          (bimonotoneSyncConstCost_le_iff (A t) (B t) γ).mp hγ s (paramZero 0)⟩
    choose γ hγ using hex
    refine ⟨γ, fun k s θ hθ => ?_⟩
    have hlin :
        ((1 - θ) • (A k.castSucc).eval ((γ k.castSucc).fst s) 0 +
          θ • (A k.succ).eval ((γ k.succ).fst s) 0) -
        ((1 - θ) • (B k.castSucc).eval ((γ k.castSucc).snd s) 0 +
          θ • (B k.succ).eval ((γ k.succ).snd s) 0) =
        (1 - θ) • ((A k.castSucc).eval ((γ k.castSucc).fst s) 0 -
            (B k.castSucc).eval ((γ k.castSucc).snd s) 0) +
        θ • ((A k.succ).eval ((γ k.succ).fst s) 0 - (B k.succ).eval ((γ k.succ).snd s) 0) := by
      rw [smul_sub, smul_sub]; abel
    rw [hlin]
    calc ‖_‖ ≤ ‖(1 - θ) • ((A k.castSucc).eval ((γ k.castSucc).fst s) 0 -
            (B k.castSucc).eval ((γ k.castSucc).snd s) 0)‖ +
          ‖θ • ((A k.succ).eval ((γ k.succ).fst s) 0 - (B k.succ).eval ((γ k.succ).snd s) 0)‖ :=
          norm_add_le _ _
      _ = (1 - θ) * ‖(A k.castSucc).eval ((γ k.castSucc).fst s) 0 -
            (B k.castSucc).eval ((γ k.castSucc).snd s) 0‖ +
          θ * ‖(A k.succ).eval ((γ k.succ).fst s) 0 - (B k.succ).eval ((γ k.succ).snd s) 0‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]),
            Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * dMax + θ * dMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hγ k.castSucc s) (by linarith [hθ.2]))
            (mul_le_mul_of_nonneg_left (hγ k.succ s) hθ.1)
      _ = dMax := by ring

/-- Auxiliary loop running `syncConstComputeTimeM` on slices `0, ..., m - 1` and taking the
maximum. -/
private noncomputable def remark2LoopTimeM {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : Fin (T + 1) → QuadMesh P 0 E) (B : Fin (T + 1) → QuadMesh Q 0 E) :
    ∀ (m : ℕ), m ≤ T + 1 → TimeM ℕ ℝ
  | 0, _ => return 0
  | m + 1, hm => do
    let prev ← remark2LoopTimeM hP hQ A B m (Nat.le_of_succ_le hm)
    let cur ← syncConstComputeTimeM hP hQ (A ⟨m, hm⟩) (B ⟨m, hm⟩)
    TimeM.tick 1
    return max prev cur

/-- **Section 3.1, Remark 2 (`main.tex:365–366`)**: Compute `max_t δ_F(A_t, B_t)` in
`O(T P² log P)` time by running `syncConstComputeTimeM` on each of the `T + 1` curve pairs. -/
noncomputable def remark2ComputeTimeM {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : Fin (T + 1) → QuadMesh P 0 E) (B : Fin (T + 1) → QuadMesh Q 0 E) : TimeM ℕ ℝ :=
  remark2LoopTimeM hP hQ A B (T + 1) le_rfl

theorem remark2ComputeTimeM_ret {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : Fin (T + 1) → QuadMesh P 0 E) (B : Fin (T + 1) → QuadMesh Q 0 E) :
    (remark2ComputeTimeM hP hQ A B).ret =
      Finset.univ.sup' Finset.univ_nonempty (fun t => syncConstFrechetDist (A t) (B t)) := by
  have haux : ∀ m (hm : m ≤ T + 1),
      (∀ (t : Fin (T + 1)), t.1 < m →
        syncConstFrechetDist (A t) (B t) ≤ (remark2LoopTimeM hP hQ A B m hm).ret) ∧
      (0 < m → ∃ (t : Fin (T + 1)), t.1 < m ∧
        (remark2LoopTimeM hP hQ A B m hm).ret = syncConstFrechetDist (A t) (B t)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ h => by omega, fun h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
      simp only [remark2LoopTimeM, ret_bind, ret_pure, syncConstComputeTimeM_ret]
      constructor
      · intro t ht
        by_cases hlt : t.1 < m
        · exact (ih1 t hlt).trans (le_max_left _ _)
        · have hval : t.1 = m := by omega
          have heq : t = ⟨m, hm⟩ := Fin.ext hval
          rw [heq]; exact le_max_right _ _
      · intro _
        by_cases hm0 : m = 0
        · subst hm0
          simp only [remark2LoopTimeM, ret_pure]
          refine ⟨⟨0, hm⟩, Nat.zero_lt_one, ?_⟩
          exact max_eq_right (syncConstFrechetDist_nonneg_of_pos hP hQ _ _)
        · obtain ⟨t₀, ht0, heq0⟩ := ih2 (Nat.pos_of_ne_zero hm0)
          rcases le_total (remark2LoopTimeM hP hQ A B m (Nat.le_of_succ_le hm)).ret
              (syncConstFrechetDist (A ⟨m, hm⟩) (B ⟨m, hm⟩)) with hle | hge
          · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, max_eq_right hle⟩
          · exact ⟨t₀, Nat.lt_succ_of_lt ht0, (max_eq_left hge).trans heq0⟩
  obtain ⟨hge, hex⟩ := haux (T + 1) le_rfl
  obtain ⟨t₀, _, heq0⟩ := hex (Nat.succ_pos T)
  unfold remark2ComputeTimeM
  apply le_antisymm
  · rw [heq0]; exact Finset.le_sup' (fun t => syncConstFrechetDist (A t) (B t)) (Finset.mem_univ t₀)
  · rw [Finset.sup'_le_iff]; exact fun t _ => hge t t.2

/-- **Section 3.1, Remark 2 (`main.tex:365–366`)**: Running time `O(T P² log P)` for computing
the exact maximum slice Fréchet distance over `T + 1` curve pairs of complexity `P`. -/
theorem remark2_costIsBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun n : ℕ × ℕ => (n.2 : ℝ) * (n.1 : ℝ) ^ 2 * Real.log (n.1 : ℝ))
      (fun x : Σ p : ℕ × ℕ,
        PLift (0 < p.1) × (Fin (p.2 + 1) → QuadMesh p.1 0 E) ×
          (Fin (p.2 + 1) → QuadMesh p.1 0 E) => x.1)
      (fun x => (remark2ComputeTimeM x.2.1.down x.2.1.down x.2.2.1 x.2.2.2).time) := by
  set C := 10 * coleSortConst + 101
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloop : ∀ {P T : ℕ} (hP : 0 < P) (A B : Fin (T + 1) → QuadMesh P 0 E) m (hm : m ≤ T + 1),
      (remark2LoopTimeM hP hP A B m hm).time ≤
        m * (C * ((P + 1) * (P + 1)) * (Nat.clog 2 ((P + 1) * (P + 1)) + 3)) := by
    intro P T hP A B m
    induction m with
    | zero => intro _; simp [remark2LoopTimeM]
    | succ m ih =>
      intro hm
      simp only [remark2LoopTimeM, time_bind, time_tick, time_pure, add_zero]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := syncConstComputeTimeM_time_le hP hP (A ⟨m, hm⟩) (B ⟨m, hm⟩)
      simp only [zero_add, mul_one] at h2
      have hpos : 1 ≤ (P + 1) * (P + 1) * (Nat.clog 2 ((P + 1) * (P + 1)) + 3) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos P) (Nat.succ_pos P)) (by omega)
      have hstep : (10 * coleSortConst + 100) * ((P + 1) * (P + 1)) *
          (Nat.clog 2 ((P + 1) * (P + 1)) + 3) + 1 ≤
          C * ((P + 1) * (P + 1)) * (Nat.clog 2 ((P + 1) * (P + 1)) + 3) := by
        dsimp only [C]; nlinarith
      have hdist : (m + 1) * (C * ((P + 1) * (P + 1)) * (Nat.clog 2 ((P + 1) * (P + 1)) + 3)) =
          m * (C * ((P + 1) * (P + 1)) * (Nat.clog 2 ((P + 1) * (P + 1)) + 3)) +
            C * ((P + 1) * (P + 1)) * (Nat.clog 2 ((P + 1) * (P + 1)) + 3) := by ring
      omega
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ =>
      (n.2 + 1) * (C * ((n.1 + 1) * (n.1 + 1)) * (Nat.clog 2 ((n.1 + 1) * (n.1 + 1)) + 3)))
    ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2 ≤ b.2 := hab.2
    dsimp only
    have hsq : (a.1 + 1) * (a.1 + 1) ≤ (b.1 + 1) * (b.1 + 1) := by gcongr
    have hclog := Nat.clog_monotone 2 hsq
    gcongr
  · refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ) * 4 * (8 / Real.log 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop ((2, 1) : ℕ × ℕ)] with n hn
    have hP : 2 ≤ n.1 := hn.1
    have hT : 1 ≤ n.2 := hn.2
    set M := (n.1 + 1) * (n.1 + 1)
    have hM_le : M ≤ 4 * n.1 ^ 2 := by
      have h1 : n.1 + 1 ≤ 2 * n.1 := by omega
      calc M = (n.1 + 1) * (n.1 + 1) := rfl
        _ ≤ (2 * n.1) * (2 * n.1) := by gcongr
        _ = 4 * n.1 ^ 2 := by ring
    have hlogP_ge : Real.log 2 ≤ Real.log (n.1 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hP)
    have hM_ge2 : 2 ≤ M := by dsimp only [M]; nlinarith
    have hclog_le := clog_two_cast_le_div_log M hM_ge2
    have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (n.1 : ℝ) + 2 * Real.log 2 := by
      have hle' : (M : ℝ) ≤ (2 : ℝ) ^ 2 * (n.1 : ℝ) ^ 2 := by
        have : (M : ℝ) ≤ 4 * (n.1 : ℝ) ^ 2 := by exact_mod_cast hM_le
        linarith
      have h := Real.log_le_log (by positivity) hle'
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      norm_num at h; linarith
    have hclog3 : (Nat.clog 2 M : ℝ) + 3 ≤ (8 / Real.log 2) * Real.log (n.1 : ℝ) := by
      have h1 : Real.log (M : ℝ) / Real.log 2 ≤ 2 * (Real.log (n.1 : ℝ) / Real.log 2) + 2 := by
        rw [div_le_iff₀ hlog2_pos]
        have hmul : (2 * (Real.log (n.1 : ℝ) / Real.log 2) + 2) * Real.log 2 =
            2 * Real.log (n.1 : ℝ) + 2 * Real.log 2 := by field_simp [hlog2_pos.ne']
        linarith
      have h2 : (1 : ℝ) ≤ Real.log (n.1 : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (by linarith)
      have h3 : (8 / Real.log 2) * Real.log (n.1 : ℝ) =
          8 * (Real.log (n.1 : ℝ) / Real.log 2) := by ring
      linarith
    have hT_cast : ((n.2 : ℝ) + 1) ≤ 2 * (n.2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n.2 : ℝ) := by exact_mod_cast hT
      linarith
    have hM_cast : (M : ℝ) ≤ 4 * (n.1 : ℝ) ^ 2 := by exact_mod_cast hM_le
    have hlogP_nn : 0 ≤ Real.log (n.1 : ℝ) := by linarith
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hlogP_nn)]
    push_cast
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc ((n.2 : ℝ) + 1) * ((C : ℝ) * (M : ℝ) * ((Nat.clog 2 M : ℝ) + 3))
        ≤ (2 * (n.2 : ℝ)) *
            ((C : ℝ) * (4 * (n.1 : ℝ) ^ 2) * ((8 / Real.log 2) * Real.log (n.1 : ℝ))) :=
          mul_le_mul hT_cast
            (mul_le_mul (mul_le_mul_of_nonneg_left hM_cast hC_nn) hclog3
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 2 * (C : ℝ) * 4 * (8 / Real.log 2) *
            ((n.2 : ℝ) * (n.1 : ℝ) ^ 2 * Real.log (n.1 : ℝ)) := by ring
  · intro x
    exact hloop x.2.1.down x.2.2.1 x.2.2.2 (x.1.2 + 1) le_rfl

end SyncConstParametric

end Papers.arxiv_1507_03819
