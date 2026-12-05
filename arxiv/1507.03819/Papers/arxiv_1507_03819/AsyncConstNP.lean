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

public import Papers.arxiv_1507_03819.SyncConstExact
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asynchronous Constant Fréchet Distance Is in NP (`thm:NP`)

This module formalizes Theorem 7 (`thm:NP`, `main.tex:615–622`) of Buchin–Ophelders–Speckmann
(`arXiv:1507.03819`) in the Real-RAM `TimeM ℕ` model, reusing `PwlGridAlignment` from
`IdentityAndConvexity` and `syncConstDecideTimeM` from `SyncConstDecision`/`SyncConstExact`:

* **Time-only mesh realignment** (`realignTimeA`, `realignTimeB`): realigning `A : QuadMesh P T₁ E`
  and `B : QuadMesh Q T₂ E` along a `PwlGridAlignment T₁ T₂ L` yields `P × L` and `Q × L` meshes
  whose bilinear evaluations coincide with `A` and `B` along each segment of `τ`.
* **Straightening via Lemma `thm:convex`** (`exists_pwlGridAlignment_of_matchingCost_le`): sorting
  the `T₁ + T₂ + 1` grid crossings of any `AsyncConstMatching` gives a `PwlGridAlignment` of size
  `L = T₁ + T₂` with no cost increase; a compact-subsequence limit closes exact attainment at `ε`.
* **Real-RAM NP verifier** (`asyncConstVerifyTimeM`): runs in `O(P Q (T₁ + T₂))` (`O(P² T)`) time
  via `syncConstDecideTimeM`, proved sound, complete (`thm_NP_iff`), and polynomially bounded
  (`thm_NP_verifier_costIsBigO`).

## Main definitions

* `realignTimeA`, `realignTimeB`: quadrilateral meshes realigned along a time `PwlGridAlignment`.
* `asyncConstVerifyTimeM`: `O(P Q (T₁ + T₂))` Real-RAM NP verifier for `asyncConstFrechetDist`.

## Main results

* `thm_NP_iff`: `asyncConstFrechetDist A B ≤ ε` iff there exists a certificate
  `τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)` accepted by `asyncConstVerifyTimeM`.
* `thm_NP_verifier_costIsBigO`: `asyncConstVerifyTimeM` runs in `O(P² T)` time for `Q ≤ P` and
  `T₁, T₂ ≤ T`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 5 (`sec:hardness`), Theorem 7 (`thm:NP`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

section AsyncConstNP

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Time-Only Mesh Realignment Along `PwlGridAlignment` -/

private theorem PwlGridAlignment.fst_mem {T₁ T₂ L : ℕ} (τ : PwlGridAlignment T₁ T₂ L)
    (r : Fin (L + 1)) : τ.fst r ∈ Set.Icc (0 : ℝ) T₁ :=
  ⟨τ.fst_zero ▸ τ.mono_fst (Fin.zero_le r), τ.fst_last ▸ τ.mono_fst (Fin.le_last r)⟩

private theorem PwlGridAlignment.snd_mem {T₁ T₂ L : ℕ} (τ : PwlGridAlignment T₁ T₂ L)
    (r : Fin (L + 1)) : τ.snd r ∈ Set.Icc (0 : ℝ) T₂ :=
  ⟨τ.snd_zero ▸ τ.mono_snd (Fin.zero_le r), τ.snd_last ▸ τ.mono_snd (Fin.le_last r)⟩

/-- Mesh `A` realigned along the `fst`-breakpoints of a time alignment `τ`. -/
def realignTimeA {P T₁ T₂ L : ℕ} (A : QuadMesh P T₁ E) (τ : PwlGridAlignment T₁ T₂ L) :
    QuadMesh P L E where
  vertex i r := A.eval (i : ℝ) (τ.fst r)

/-- Mesh `B` realigned along the `snd`-breakpoints of a time alignment `τ`. -/
def realignTimeB {Q T₁ T₂ L : ℕ} (B : QuadMesh Q T₂ E) (τ : PwlGridAlignment T₁ T₂ L) :
    QuadMesh Q L E where
  vertex j r := B.eval (j : ℝ) (τ.snd r)

private theorem realignTimeA_eval_grid_t {P T₁ T₂ L : ℕ} (A : QuadMesh P T₁ E)
    (τ : PwlGridAlignment T₁ T₂ L) (x : ℝ) (r : Fin (L + 1)) :
    (realignTimeA A τ).eval x (r : ℝ) = A.eval x (τ.fst r) := by
  rw [QuadMesh.eval_eq_pwlEval_x, A.eval_eq_pwlEval_x]
  congr 1; funext i
  rw [pwlEval_grid]
  change A.eval (i : ℝ) (τ.fst r) = pwlEval T₁ (fun j => A.vertex i j) (τ.fst r)
  rw [A.eval_eq_pwlEval_x, pwlEval_grid]

private theorem realignTimeB_eval_grid_t {Q T₁ T₂ L : ℕ} (B : QuadMesh Q T₂ E)
    (τ : PwlGridAlignment T₁ T₂ L) (y : ℝ) (r : Fin (L + 1)) :
    (realignTimeB B τ).eval y (r : ℝ) = B.eval y (τ.snd r) := by
  rw [QuadMesh.eval_eq_pwlEval_x, B.eval_eq_pwlEval_x]
  congr 1; funext j
  rw [pwlEval_grid]
  change B.eval (j : ℝ) (τ.snd r) = pwlEval T₂ (fun k => B.vertex j k) (τ.snd r)
  rw [B.eval_eq_pwlEval_x, pwlEval_grid]

/-- On every segment `r : Fin L` and `θ ∈ [0, 1]`, `(realignTimeA A τ).eval x (r + θ)` agrees
exactly with `A.eval x ((1 - θ) * τ.fst r + θ * τ.fst (r + 1))`. -/
theorem realignTimeA_eval {P T₁ T₂ L : ℕ} (A : QuadMesh P T₁ E)
    (τ : PwlGridAlignment T₁ T₂ L) (x : ℝ) (r : Fin L) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (realignTimeA A τ).eval x ((r.1 : ℝ) + θ) =
      A.eval x ((1 - θ) * τ.fst r.castSucc + θ * τ.fst r.succ) := by
  have hlin : (r.1 : ℝ) + θ = (1 - θ) * (r.1 : ℝ) + θ * ((r.1 : ℝ) + 1) := by ring
  rw [hlin, (realignTimeA A τ).eval_affine_t r.2 x le_rfl (by linarith) (by linarith) le_rfl
    (by linarith [hθ.2]) hθ.1 (by ring)]
  have hr0 : (r.1 : ℝ) = (r.castSucc : ℝ) := rfl
  have hr1 : (r.1 : ℝ) + 1 = (r.succ : ℝ) := by
    change (r.1 : ℝ) + 1 = ((r.1 + 1 : ℕ) : ℝ); push_cast; rfl
  rw [hr1, hr0, realignTimeA_eval_grid_t, realignTimeA_eval_grid_t]
  obtain ⟨k₁, hk₁, hc0, hc1⟩ := τ.cell_fst r
  exact (A.eval_affine_t hk₁ x hc0.1 hc0.2 hc1.1 hc1.2 (by linarith [hθ.2]) hθ.1 (by ring)).symm

/-- On every segment `r : Fin L` and `θ ∈ [0, 1]`, `(realignTimeB B τ).eval y (r + θ)` agrees
exactly with `B.eval y ((1 - θ) * τ.snd r + θ * τ.snd (r + 1))`. -/
theorem realignTimeB_eval {Q T₁ T₂ L : ℕ} (B : QuadMesh Q T₂ E)
    (τ : PwlGridAlignment T₁ T₂ L) (y : ℝ) (r : Fin L) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (realignTimeB B τ).eval y ((r.1 : ℝ) + θ) =
      B.eval y ((1 - θ) * τ.snd r.castSucc + θ * τ.snd r.succ) := by
  have hlin : (r.1 : ℝ) + θ = (1 - θ) * (r.1 : ℝ) + θ * ((r.1 : ℝ) + 1) := by ring
  rw [hlin, (realignTimeB B τ).eval_affine_t r.2 y le_rfl (by linarith) (by linarith) le_rfl
    (by linarith [hθ.2]) hθ.1 (by ring)]
  have hr0 : (r.1 : ℝ) = (r.castSucc : ℝ) := rfl
  have hr1 : (r.1 : ℝ) + 1 = (r.succ : ℝ) := by
    change (r.1 : ℝ) + 1 = ((r.1 + 1 : ℕ) : ℝ); push_cast; rfl
  rw [hr1, hr0, realignTimeB_eval_grid_t, realignTimeB_eval_grid_t]
  obtain ⟨k₂, hk₂, hc0, hc1⟩ := τ.cell_snd r
  exact (B.eval_affine_t hk₂ y hc0.1 hc0.2 hc1.1 hc1.2 (by linarith [hθ.2]) hθ.1 (by ring)).symm

/-- **Soundness of realignment**: if the realigned meshes have synchronous constant Fréchet
distance `≤ ε`, then `asyncConstFrechetDist A B ≤ ε`. -/
theorem asyncConstFrechetDist_le_of_realign {P Q T₁ T₂ L : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hL : 0 < L)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) (τ : PwlGridAlignment T₁ T₂ L) {ε : ℝ}
    (hle : syncConstFrechetDist (realignTimeA A τ) (realignTimeB B τ) ≤ ε) :
    asyncConstFrechetDist A B ≤ ε := by
  obtain ⟨π, hπ⟩ := (syncConstFrechetDist_le_iff_exists_bimonotone hP hQ _ _ ε).mp hle
  let γt : BimonotonePath T₁ T₂ :=
    { fst := fun s => pwlEval L τ.fst ((L : ℝ) * s.1)
      snd := fun s => pwlEval L τ.snd ((L : ℝ) * s.1)
      fst_continuous := (continuous_pwlEval L τ.fst).comp
        (continuous_const.mul continuous_subtype_val)
      snd_continuous := (continuous_pwlEval L τ.snd).comp
        (continuous_const.mul continuous_subtype_val)
      mono_fst := fun _ _ hs =>
        pwlEval_monotone hL τ.mono_fst (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L))
      mono_snd := fun _ _ hs =>
        pwlEval_monotone hL τ.mono_snd (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L))
      fst_zero := by
        have h0 : (L : ℝ) * (paramZero 1).1 = ((0 : Fin (L + 1)) : ℝ) := by simp
        rw [h0, pwlEval_grid, τ.fst_zero]
      snd_zero := by
        have h0 : (L : ℝ) * (paramZero 1).1 = ((0 : Fin (L + 1)) : ℝ) := by simp
        rw [h0, pwlEval_grid, τ.snd_zero]
      fst_one := by
        have h1 : (L : ℝ) * (paramEnd 1).1 = ((⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) : ℝ) := by
          simp
        rw [h1, pwlEval_grid, τ.fst_last]
      snd_one := by
        have h1 : (L : ℝ) * (paramEnd 1).1 = ((⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) : ℝ) := by
          simp
        rw [h1, pwlEval_grid, τ.snd_last] }
  refine (asyncConstFrechetDist_le_bimonotone hP hQ hT₁ hT₂ A B π γt).trans ?_
  rw [bimonotoneAsyncConstCost_le_iff]
  intro s₁ s₂
  have hs2_le : s₂.1 ≤ 1 := by simpa using s₂.2.2
  have hmul : (L : ℝ) * s₂.1 ∈ Set.Icc (0 : ℝ) L :=
    ⟨mul_nonneg (Nat.cast_nonneg L) s₂.2.1,
      by nlinarith [hs2_le, Nat.cast_nonneg (α := ℝ) L]⟩
  obtain ⟨r, hrL, hr0, hr1⟩ := exists_unit_cell hL hmul
  let rf : Fin L := ⟨r, hrL⟩
  set θ := (L : ℝ) * s₂.1 - (r : ℝ)
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfst : γt.fst s₂ = (1 - θ) * τ.fst rf.castSucc + θ * τ.fst rf.succ := by
    change pwlEval L τ.fst ((L : ℝ) * s₂.1) = _
    rw [pwlEval_cell hrL τ.fst hr0 hr1]
    simp only [smul_eq_mul]; rfl
  have hsnd : γt.snd s₂ = (1 - θ) * τ.snd rf.castSucc + θ * τ.snd rf.succ := by
    change pwlEval L τ.snd ((L : ℝ) * s₂.1) = _
    rw [pwlEval_cell hrL τ.snd hr0 hr1]
    simp only [smul_eq_mul]; rfl
  rw [hfst, hsnd, ← realignTimeA_eval A τ (π.fst s₁) rf hθ,
    ← realignTimeB_eval B τ (π.snd s₁) rf hθ]
  have hrt : (r : ℝ) + θ = (L : ℝ) * s₂.1 := by dsimp only [θ]; ring
  rw [hrt]
  exact (bimonotoneSyncConstCost_le_iff (realignTimeA A τ) (realignTimeB B τ) π).mp hπ
    s₁ ⟨(L : ℝ) * s₂.1, hmul⟩

/-! ### Sorting Grid Crossings and Straightening via Lemma `thm:convex` -/

private noncomputable def insertReal (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys =>
    @ite _ (x ≤ y) (Classical.propDecidable _) (x :: y :: ys) (y :: insertReal x ys)

private noncomputable def sortReals : List ℝ → List ℝ
  | [] => []
  | x :: xs => insertReal x (sortReals xs)

private theorem insertReal_length (x : ℝ) (L : List ℝ) :
    (insertReal x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    unfold insertReal
    by_cases h : x ≤ y
    · simp [h]
    · simp [h, ih]

private theorem sortReals_length (L : List ℝ) : (sortReals L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sortReals, insertReal_length, ih]

private theorem mem_insertReal {x z : ℝ} {L : List ℝ} :
    z ∈ insertReal x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertReal]
  | cons y ys ih =>
    unfold insertReal
    by_cases h : x ≤ y
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]; tauto

private theorem mem_sortReals {z : ℝ} {L : List ℝ} : z ∈ sortReals L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortReals]
  | cons x xs ih => simp [sortReals, mem_insertReal, ih]

private theorem pairwise_insertReal {x : ℝ} {L : List ℝ} (hL : L.Pairwise (· ≤ ·)) :
    (insertReal x L).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp [insertReal]
  | cons y ys ih =>
    unfold insertReal
    rcases List.pairwise_cons.mp hL with ⟨hy, hys⟩
    by_cases h : x ≤ y
    · rw [ite_eq_left h, List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact h.trans (hy z hz')
    · rw [ite_eq_right h, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hys⟩
      rcases mem_insertReal.mp hz with rfl | hz'
      · exact le_of_not_ge h
      · exact hy z hz'

private theorem pairwise_sortReals (L : List ℝ) : (sortReals L).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp [sortReals]
  | cons x xs ih => exact pairwise_insertReal ih

private theorem pairwise_le_getElem {L : List ℝ} (h : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp h i j hi hj hlt

/-- No element of a sorted list lies strictly between consecutive entries `L[r]` and `L[r+1]`. -/
private theorem not_mem_Ioo_adjacent {L : List ℝ} (h : L.Pairwise (· ≤ ·))
    {r : ℕ} (hr : r + 1 < L.length) {z : ℝ} (hz : z ∈ L) : ¬(L[r] < z ∧ z < L[r + 1]) := by
  intro ⟨h1, h2⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
  by_cases hle : idx ≤ r
  · exact not_le.mpr h1 (pairwise_le_getElem h hidx (by omega) hle)
  · exact not_le.mpr h2 (pairwise_le_getElem h hr hidx (by omega))

/-- Straighten any `AsyncConstMatching` of cost `≤ ε` into a `PwlGridAlignment T₁ T₂ (T₁ + T₂)`
whose realigned meshes satisfy `syncConstFrechetDist (realignTimeA A τ) (realignTimeB B τ) ≤ ε`. -/
theorem exists_pwlGridAlignment_of_matchingCost_le {P Q T₁ T₂ : ℕ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (μ : AsyncConstMatching P Q T₁ T₂) {ε : ℝ}
    (hμ : matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2)) ≤ ε) :
    ∃ τ : PwlGridAlignment T₁ T₂ (T₁ + T₂),
      syncConstFrechetDist (realignTimeA A τ) (realignTimeB B τ) ≤ ε := by
  -- Monotonicity and IVT preimages of `μ.time.apply` (via `BimonotonePath.ofMonoHomeomorph`)
  have hT1pos : (0 : ℝ) < (T₁ : ℝ) := Nat.cast_pos.mpr hT₁
  have htime_mono : ∀ x y : ParamIcc T₁, x.1 ≤ y.1 → (μ.time.apply x).1 ≤ (μ.time.apply y).1 := by
    intro x y hxy
    let sx : ParamIcc 1 := ⟨x.1 / (T₁ : ℝ), div_nonneg x.2.1 hT1pos.le,
      by simpa using (div_le_one hT1pos).mpr x.2.2⟩
    let sy : ParamIcc 1 := ⟨y.1 / (T₁ : ℝ), div_nonneg y.2.1 hT1pos.le,
      by simpa using (div_le_one hT1pos).mpr y.2.2⟩
    have hmon := (BimonotonePath.ofMonoHomeomorph μ.time).mono_snd
      (show sx ≤ sy from div_le_div_of_nonneg_right hxy hT1pos.le)
    rw [BimonotonePath.ofMonoHomeomorph_snd, BimonotonePath.ofMonoHomeomorph_snd] at hmon
    have hxEq : (⟨(T₁ : ℝ) * sx.1, mul_nonneg (Nat.cast_nonneg T₁) sx.2.1,
        by simpa using mul_le_mul_of_nonneg_left sx.2.2 (Nat.cast_nonneg T₁)⟩ : ParamIcc T₁) = x :=
      Subtype.ext (mul_div_cancel₀ x.1 hT1pos.ne')
    have hyEq : (⟨(T₁ : ℝ) * sy.1, mul_nonneg (Nat.cast_nonneg T₁) sy.2.1,
        by simpa using mul_le_mul_of_nonneg_left sy.2.2 (Nat.cast_nonneg T₁)⟩ : ParamIcc T₁) = y :=
      Subtype.ext (mul_div_cancel₀ y.1 hT1pos.ne')
    rwa [hxEq, hyEq] at hmon
  have hpre : ∀ j : Fin T₂, ∃ u : ParamIcc T₁, (μ.time.apply u).1 = (j.1 : ℝ) + 1 := by
    intro j
    let f : ℝ → ℝ := fun x => (μ.time.apply (clampParam T₁ x)).1
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) T₁) :=
      (continuous_subtype_val.comp (μ.time.continuous_apply.comp
        (continuous_clampParam T₁))).continuousOn
    have hf0 : f 0 = 0 := by
      have h0 : clampParam T₁ 0 = paramZero T₁ := by rw [← paramZero_val T₁, clampParam_eq]
      dsimp only [f]; rw [h0, μ.time.map_zero, paramZero_val]
    have hf1 : f (T₁ : ℝ) = (T₂ : ℝ) := by
      have h1 : clampParam T₁ (T₁ : ℝ) = paramEnd T₁ := by rw [← paramEnd_val T₁, clampParam_eq]
      dsimp only [f]; rw [h1, μ.time.map_end, paramEnd_val]
    have hj_mem : (j.1 : ℝ) + 1 ∈ Set.Icc (f 0) (f (T₁ : ℝ)) := by
      rw [hf0, hf1]
      exact ⟨by positivity, by exact_mod_cast Nat.succ_le_of_lt j.2⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (Nat.cast_nonneg T₁) hf_cont hj_mem
    refine ⟨⟨x, hx⟩, ?_⟩
    simpa only [f, clampParam_eq (⟨x, hx⟩ : ParamIcc T₁)] using hfx
  choose uPre huPre using hpre
  -- Merge the `T₁ + 1` vertical grid crossings and `T₂` horizontal grid crossings
  let raw : List ℝ :=
    (List.finRange (T₁ + 1)).map (fun k => (k.1 : ℝ)) ++
    (List.finRange T₂).map (fun k => (uPre k).1)
  let sL := sortReals raw
  have hlen : sL.length = T₁ + T₂ + 1 := by
    rw [sortReals_length]
    simp only [raw, List.length_append, List.length_map, List.length_finRange]; omega
  have hpw : sL.Pairwise (· ≤ ·) := pairwise_sortReals raw
  have hmem_Icc : ∀ x ∈ sL, x ∈ Set.Icc (0 : ℝ) T₁ := by
    intro x hx
    rw [mem_sortReals] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h1
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.2⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2
      exact (uPre k).2
  have h0_mem : (0 : ℝ) ∈ sL := by
    rw [mem_sortReals]; apply List.mem_append_left
    rw [List.mem_map]; exact ⟨0, List.mem_finRange 0, by simp⟩
  have hT1_mem : (T₁ : ℝ) ∈ sL := by
    rw [mem_sortReals]; apply List.mem_append_left
    rw [List.mem_map]; exact ⟨Fin.last T₁, List.mem_finRange _, by simp⟩
  let uFn : Fin (T₁ + T₂ + 1) → ℝ := fun r => sL[r.1]'(by omega)
  have hu_mem : ∀ r, uFn r ∈ Set.Icc (0 : ℝ) T₁ := fun r =>
    hmem_Icc _ (List.getElem_mem (by omega))
  have hu_mono : Monotone uFn := fun a b hab =>
    pairwise_le_getElem hpw (by omega) (by omega) hab
  have hu_zero : uFn 0 = 0 := by
    apply le_antisymm _ (hu_mem 0).1
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h0_mem
    exact (pairwise_le_getElem hpw (by omega) hidx (Nat.zero_le idx)).trans hval.le
  have hu_last : uFn ⟨T₁ + T₂, Nat.lt_succ_self _⟩ = (T₁ : ℝ) := by
    apply le_antisymm (hu_mem _).2
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hT1_mem
    have hle : idx ≤ T₁ + T₂ := by omega
    exact hval.ge.trans (pairwise_le_getElem hpw hidx (by omega) hle)
  let vFn : Fin (T₁ + T₂ + 1) → ℝ := fun r => (μ.time.apply ⟨uFn r, hu_mem r⟩).1
  have hv_mono : Monotone vFn := fun a b hab => htime_mono _ _ (hu_mono hab)
  have hv_zero : vFn 0 = 0 := by
    have hsub : (⟨uFn 0, hu_mem 0⟩ : ParamIcc T₁) = paramZero T₁ :=
      Subtype.ext (hu_zero.trans (paramZero_val T₁).symm)
    change (μ.time.apply ⟨uFn 0, hu_mem 0⟩).1 = 0
    rw [hsub, μ.time.map_zero, paramZero_val]
  have hv_last : vFn ⟨T₁ + T₂, Nat.lt_succ_self _⟩ = (T₂ : ℝ) := by
    have hsub : (⟨uFn ⟨T₁ + T₂, Nat.lt_succ_self _⟩, hu_mem _⟩ : ParamIcc T₁) = paramEnd T₁ :=
      Subtype.ext (hu_last.trans (paramEnd_val T₁).symm)
    change (μ.time.apply ⟨uFn ⟨T₁ + T₂, Nat.lt_succ_self _⟩, hu_mem _⟩).1 = (T₂ : ℝ)
    rw [hsub, μ.time.map_end, paramEnd_val]
  -- Every consecutive segment `(uFn r, uFn (r + 1))` lies in a single unit cell of `[0, T₁]`
  have hcellU : ∀ r : Fin (T₁ + T₂), ∃ k₁ : ℕ, k₁ < T₁ ∧
      uFn r.castSucc ∈ Set.Icc (k₁ : ℝ) ((k₁ : ℝ) + 1) ∧
      uFn r.succ ∈ Set.Icc (k₁ : ℝ) ((k₁ : ℝ) + 1) := by
    intro r
    have hstep_u : uFn r.castSucc ≤ uFn r.succ := hu_mono (Fin.castSucc_le_succ r)
    obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hT₁ (hu_mem r.castSucc)
    by_cases heq : uFn r.castSucc = (k : ℝ) + 1
    · by_cases hk1_lt : k + 1 < T₁
      · refine ⟨k + 1, hk1_lt, ⟨by push_cast; linarith, by push_cast; linarith⟩,
          ⟨by push_cast; linarith, ?_⟩⟩
        by_contra hgt; push Not at hgt
        have hmem_k2 : ((k + 2 : ℕ) : ℝ) ∈ sL := by
          rw [mem_sortReals]; apply List.mem_append_left
          rw [List.mem_map]; exact ⟨⟨k + 2, by omega⟩, List.mem_finRange _, rfl⟩
        have hlt1 : sL[r.1]'(by omega) < ((k + 2 : ℕ) : ℝ) := by
          change uFn r.castSucc < _; push_cast; linarith
        have hlt2 : ((k + 2 : ℕ) : ℝ) < sL[r.1 + 1]'(by omega) := by
          change _ < uFn r.succ; push_cast at hgt ⊢; linarith
        exact not_mem_Ioo_adjacent hpw (r := r.1) (by omega) hmem_k2 ⟨hlt1, hlt2⟩
      · have hT1_eq : (k : ℝ) + 1 = (T₁ : ℝ) := by exact_mod_cast (show k + 1 = T₁ by omega)
        exact ⟨k, hk, ⟨hk0, hk1⟩, ⟨hk0.trans hstep_u, (hu_mem r.succ).2.trans hT1_eq.ge⟩⟩
    · refine ⟨k, hk, ⟨hk0, hk1⟩, ⟨hk0.trans hstep_u, ?_⟩⟩
      by_contra hgt; push Not at hgt
      have hmem_k1 : ((k + 1 : ℕ) : ℝ) ∈ sL := by
        rw [mem_sortReals]; apply List.mem_append_left
        rw [List.mem_map]; exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, List.mem_finRange _, rfl⟩
      have hlt1 : sL[r.1]'(by omega) < ((k + 1 : ℕ) : ℝ) := by
        change uFn r.castSucc < _; push_cast; exact lt_of_le_of_ne hk1 heq
      have hlt2 : ((k + 1 : ℕ) : ℝ) < sL[r.1 + 1]'(by omega) := by
        change _ < uFn r.succ; push_cast; exact hgt
      exact not_mem_Ioo_adjacent hpw (r := r.1) (by omega) hmem_k1 ⟨hlt1, hlt2⟩
  -- Every consecutive segment `(vFn r, vFn (r + 1))` lies in a single unit cell of `[0, T₂]`
  have hcellV : ∀ r : Fin (T₁ + T₂), ∃ k₂ : ℕ, k₂ < T₂ ∧
      vFn r.castSucc ∈ Set.Icc (k₂ : ℝ) ((k₂ : ℝ) + 1) ∧
      vFn r.succ ∈ Set.Icc (k₂ : ℝ) ((k₂ : ℝ) + 1) := by
    intro r
    have hstep_v : vFn r.castSucc ≤ vFn r.succ := hv_mono (Fin.castSucc_le_succ r)
    have hvr0 : vFn r.castSucc ∈ Set.Icc (0 : ℝ) T₂ := (μ.time.apply _).2
    have hvr1 : vFn r.succ ∈ Set.Icc (0 : ℝ) T₂ := (μ.time.apply _).2
    obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hT₂ hvr0
    have hcross : ∀ j : Fin T₂, (uPre j).1 ∈ sL := by
      intro j
      rw [mem_sortReals]; apply List.mem_append_right
      rw [List.mem_map]; exact ⟨j, List.mem_finRange j, rfl⟩
    have hno_int : ∀ j : Fin T₂,
        ¬(vFn r.castSucc < (j.1 : ℝ) + 1 ∧ (j.1 : ℝ) + 1 < vFn r.succ) := by
      intro j ⟨h1, h2⟩
      have hlt1 : sL[r.1]'(by omega) < (uPre j).1 := by
        change uFn r.castSucc < (uPre j).1
        by_contra hle; push Not at hle
        have hmon := htime_mono (uPre j) ⟨uFn r.castSucc, hu_mem _⟩ hle
        rw [huPre j] at hmon; linarith
      have hlt2 : (uPre j).1 < sL[r.1 + 1]'(by omega) := by
        change (uPre j).1 < uFn r.succ
        by_contra hle; push Not at hle
        have hmon := htime_mono ⟨uFn r.succ, hu_mem _⟩ (uPre j) hle
        rw [huPre j] at hmon; linarith
      exact not_mem_Ioo_adjacent hpw (r := r.1) (by omega) (hcross j) ⟨hlt1, hlt2⟩
    by_cases heq : vFn r.castSucc = (k : ℝ) + 1
    · by_cases hk1_lt : k + 1 < T₂
      · refine ⟨k + 1, hk1_lt, ⟨by push_cast; linarith, by push_cast; linarith⟩,
          ⟨by push_cast; linarith, ?_⟩⟩
        by_contra hgt; push Not at hgt
        exact hno_int ⟨k + 1, hk1_lt⟩ ⟨by push_cast; linarith, by push_cast at hgt ⊢; linarith⟩
      · have hT2_eq : (k : ℝ) + 1 = (T₂ : ℝ) := by exact_mod_cast (show k + 1 = T₂ by omega)
        exact ⟨k, hk, ⟨hk0, hk1⟩, ⟨hk0.trans hstep_v, hvr1.2.trans hT2_eq.ge⟩⟩
    · refine ⟨k, hk, ⟨hk0, hk1⟩, ⟨hk0.trans hstep_v, ?_⟩⟩
      by_contra hgt; push Not at hgt
      exact hno_int ⟨k, hk⟩ ⟨lt_of_le_of_ne hk1 heq, hgt⟩
  let τ : PwlGridAlignment T₁ T₂ (T₁ + T₂) :=
    { fst := uFn, snd := vFn, fst_zero := hu_zero, snd_zero := hv_zero,
      fst_last := hu_last, snd_last := hv_last, mono_fst := hu_mono, mono_snd := hv_mono,
      cell_fst := hcellU, cell_snd := hcellV }
  refine ⟨τ, (syncConstFrechetDist_le (realignTimeA A τ) (realignTimeB B τ) μ.pos).trans ?_⟩
  refine (matchingCost_le_iff _ _
    ((μ.pos.continuous_apply.comp continuous_fst).prodMk continuous_snd)).mpr fun ⟨p, t⟩ => ?_
  have hLpos : 0 < T₁ + T₂ := by omega
  obtain ⟨r, hrL, hr0, hr1⟩ := exists_unit_cell hLpos t.2
  let rf : Fin (T₁ + T₂) := ⟨r, hrL⟩
  set θ := t.1 - (r : ℝ)
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hteq : t.1 = (r : ℝ) + θ := by dsimp only [θ]; ring
  dsimp only [Function.comp_apply]
  rw [hteq, realignTimeA_eval A τ p.1 rf hθ, realignTimeB_eval B τ (μ.pos.apply p).1 rf hθ]
  obtain ⟨k₁, hk₁, hcU0, hcU1⟩ := τ.cell_fst rf
  obtain ⟨k₂, hk₂, hcV0, hcV1⟩ := τ.cell_snd rf
  rw [A.eval_affine_t hk₁ p.1 hcU0.1 hcU0.2 hcU1.1 hcU1.2 (by linarith [hθ.2]) hθ.1 (by ring),
      B.eval_affine_t hk₂ (μ.pos.apply p).1 hcV0.1 hcV0.2 hcV1.1 hcV1.2
        (by linarith [hθ.2]) hθ.1 (by ring)]
  have hlin : ((1 - θ) • A.eval p.1 (τ.fst rf.castSucc) + θ • A.eval p.1 (τ.fst rf.succ)) -
      ((1 - θ) • B.eval (μ.pos.apply p).1 (τ.snd rf.castSucc) +
        θ • B.eval (μ.pos.apply p).1 (τ.snd rf.succ)) =
      (1 - θ) • (A.eval p.1 (τ.fst rf.castSucc) - B.eval (μ.pos.apply p).1 (τ.snd rf.castSucc)) +
      θ • (A.eval p.1 (τ.fst rf.succ) - B.eval (μ.pos.apply p).1 (τ.snd rf.succ)) := by
    rw [smul_sub, smul_sub]; abel
  rw [hlin]
  have hpt : ∀ idx : Fin (T₁ + T₂ + 1),
      ‖A.eval p.1 (τ.fst idx) - B.eval (μ.pos.apply p).1 (τ.snd idx)‖ ≤ ε := fun idx =>
    (matchingCost_le_iff A B ((μ.pos.continuous_apply.comp continuous_fst).prodMk
      (μ.time.continuous_apply.comp continuous_snd))).mp hμ (p, ⟨uFn idx, hu_mem idx⟩)
  calc ‖_‖ ≤ ‖(1 - θ) • (A.eval p.1 (τ.fst rf.castSucc) -
            B.eval (μ.pos.apply p).1 (τ.snd rf.castSucc))‖ +
          ‖θ • (A.eval p.1 (τ.fst rf.succ) - B.eval (μ.pos.apply p).1 (τ.snd rf.succ))‖ :=
          norm_add_le _ _
    _ = (1 - θ) * ‖A.eval p.1 (τ.fst rf.castSucc) - B.eval (μ.pos.apply p).1 (τ.snd rf.castSucc)‖ +
        θ * ‖A.eval p.1 (τ.fst rf.succ) - B.eval (μ.pos.apply p).1 (τ.snd rf.succ)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]),
          Real.norm_of_nonneg hθ.1]
    _ ≤ (1 - θ) * ε + θ * ε :=
        add_le_add (mul_le_mul_of_nonneg_left (hpt rf.castSucc) (by linarith [hθ.2]))
          (mul_le_mul_of_nonneg_left (hpt rf.succ) hθ.1)
    _ = ε := by ring

/-- Perturbation bound on `syncConstFrechetDist` under uniform vertex perturbations. -/
private theorem syncConstFrechetDist_perturb {P Q L : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A₁ A₂ : QuadMesh P L E) (B₁ B₂ : QuadMesh Q L E) {δ : ℝ}
    (hA : ∀ i r, ‖A₁.vertex i r - A₂.vertex i r‖ ≤ δ)
    (hB : ∀ j r, ‖B₁.vertex j r - B₂.vertex j r‖ ≤ δ) :
    syncConstFrechetDist A₁ B₁ ≤ syncConstFrechetDist A₂ B₂ + 2 * δ := by
  obtain ⟨γ, hγ⟩ := (syncConstFrechetDist_le_iff_exists_bimonotone hP hQ A₂ B₂ _).mp le_rfl
  rw [syncConstFrechetDist_le_iff_exists_bimonotone hP hQ]
  refine ⟨γ, (bimonotoneSyncConstCost_le_iff A₁ B₁ γ).mpr fun s t => ?_⟩
  have hAeval : ‖A₁.eval (γ.fst s) t.1 - A₂.eval (γ.fst s) t.1‖ ≤ δ := by
    rw [← QuadMesh.eval_sub, QuadMesh.eval_eq_pwlEval_x]
    simp_rw [QuadMesh.sub_vertex]
    exact norm_pwlEval_le (fun i => norm_pwlEval_le (fun r => hA i r) t.1) (γ.fst s)
  have hBeval : ‖B₁.eval (γ.snd s) t.1 - B₂.eval (γ.snd s) t.1‖ ≤ δ := by
    rw [← QuadMesh.eval_sub, QuadMesh.eval_eq_pwlEval_x]
    simp_rw [QuadMesh.sub_vertex]
    exact norm_pwlEval_le (fun j => norm_pwlEval_le (fun r => hB j r) t.1) (γ.snd s)
  have hmid := (bimonotoneSyncConstCost_le_iff A₂ B₂ γ).mp hγ s t
  have htri : A₁.eval (γ.fst s) t.1 - B₁.eval (γ.snd s) t.1 =
      (A₁.eval (γ.fst s) t.1 - A₂.eval (γ.fst s) t.1) +
      (A₂.eval (γ.fst s) t.1 - B₂.eval (γ.snd s) t.1) -
      (B₁.eval (γ.snd s) t.1 - B₂.eval (γ.snd s) t.1) := by abel
  rw [htri]
  calc ‖_‖ ≤ ‖(A₁.eval (γ.fst s) t.1 - A₂.eval (γ.fst s) t.1) +
            (A₂.eval (γ.fst s) t.1 - B₂.eval (γ.snd s) t.1)‖ +
          ‖B₁.eval (γ.snd s) t.1 - B₂.eval (γ.snd s) t.1‖ := norm_sub_le _ _
    _ ≤ ‖A₁.eval (γ.fst s) t.1 - A₂.eval (γ.fst s) t.1‖ +
          ‖A₂.eval (γ.fst s) t.1 - B₂.eval (γ.snd s) t.1‖ +
          ‖B₁.eval (γ.snd s) t.1 - B₂.eval (γ.snd s) t.1‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ syncConstFrechetDist A₂ B₂ + 2 * δ := by linarith

/-- **Exact completeness via compactness**: if `asyncConstFrechetDist A B ≤ ε`, then there exists
a grid alignment `τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)` whose realigned meshes satisfy
`syncConstFrechetDist (realignTimeA A τ) (realignTimeB B τ) ≤ ε`. -/
theorem exists_pwlGridAlignment_of_le {P Q T₁ T₂ : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) {ε : ℝ}
    (hle : asyncConstFrechetDist A B ≤ ε) :
    ∃ τ : PwlGridAlignment T₁ T₂ (T₁ + T₂),
      syncConstFrechetDist (realignTimeA A τ) (realignTimeB B τ) ≤ ε := by
  have hneM : Nonempty (AsyncConstMatching P Q T₁ T₂) :=
    ⟨⟨MonoHomeomorph.linear hP hQ, MonoHomeomorph.linear hT₁ hT₂⟩⟩
  have hseq : ∀ n : ℕ, ∃ τ : PwlGridAlignment T₁ T₂ (T₁ + T₂),
      syncConstFrechetDist (realignTimeA A τ) (realignTimeB B τ) ≤ ε + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : asyncConstFrechetDist A B < ε + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨μ, hμ⟩ := (asyncConstFrechetDist_lt_iff hneM A B).mp hlt
    exact exists_pwlGridAlignment_of_matchingCost_le hT₁ hT₂ A B μ hμ.le
  choose τn hτn using hseq
  have hcellChoice : ∀ n (r : Fin (T₁ + T₂)),
      ∃ c : Fin T₁ × Fin T₂,
        ((τn n).fst r.castSucc ∈ Set.Icc (c.1.1 : ℝ) ((c.1.1 : ℝ) + 1) ∧
          (τn n).fst r.succ ∈ Set.Icc (c.1.1 : ℝ) ((c.1.1 : ℝ) + 1)) ∧
        ((τn n).snd r.castSucc ∈ Set.Icc (c.2.1 : ℝ) ((c.2.1 : ℝ) + 1) ∧
          (τn n).snd r.succ ∈ Set.Icc (c.2.1 : ℝ) ((c.2.1 : ℝ) + 1)) := fun n r => by
    obtain ⟨i, hi, hi0, hi1⟩ := (τn n).cell_fst r
    obtain ⟨j, hj, hj0, hj1⟩ := (τn n).cell_snd r
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), ⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩
  choose celln hcelln using hcellChoice
  let X := (Fin (T₁ + T₂ + 1) → ℝ × ℝ) × (Fin (T₁ + T₂) → Fin T₁ × Fin T₂)
  let K : Set X :=
    (Set.univ.pi fun _ : Fin (T₁ + T₂ + 1) => Set.Icc (0 : ℝ) T₁ ×ˢ Set.Icc (0 : ℝ) T₂) ×ˢ
      Set.univ
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  let seq : ℕ → X := fun n => (fun r => ((τn n).fst r, (τn n).snd r), celln n)
  have hseqK : ∀ n, seq n ∈ K := fun n =>
    ⟨fun r _ => ⟨(τn n).fst_mem r, (τn n).snd_mem r⟩, trivial⟩
  obtain ⟨⟨uvStar, cellStar⟩, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hseqK
  have hlim_uv : Filter.Tendsto (fun n => (seq (φ n)).1) Filter.atTop (nhds uvStar) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hlim_cell : Filter.Tendsto (fun n => (seq (φ n)).2) Filter.atTop (nhds cellStar) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hev_cell : ∀ᶠ n in Filter.atTop, celln (φ n) = cellStar :=
    hlim_cell.eventually ((isOpen_discrete {cellStar}).mem_nhds rfl)
  have hlim_u : ∀ r, Filter.Tendsto (fun n => (τn (φ n)).fst r) Filter.atTop (nhds (uvStar r).1) :=
    fun r =>
      (continuous_fst.comp (continuous_apply r : Continuous fun g :
        Fin (T₁ + T₂ + 1) → ℝ × ℝ => g r)).continuousAt.tendsto.comp hlim_uv
  have hlim_v : ∀ r, Filter.Tendsto (fun n => (τn (φ n)).snd r) Filter.atTop (nhds (uvStar r).2) :=
    fun r =>
      (continuous_snd.comp (continuous_apply r : Continuous fun g :
        Fin (T₁ + T₂ + 1) → ℝ × ℝ => g r)).continuousAt.tendsto.comp hlim_uv
  let τStar : PwlGridAlignment T₁ T₂ (T₁ + T₂) :=
    { fst := fun r => (uvStar r).1
      snd := fun r => (uvStar r).2
      fst_zero := tendsto_nhds_unique (hlim_u 0)
        (by simp only [(τn _).fst_zero]; exact tendsto_const_nhds)
      snd_zero := tendsto_nhds_unique (hlim_v 0)
        (by simp only [(τn _).snd_zero]; exact tendsto_const_nhds)
      fst_last := tendsto_nhds_unique (hlim_u ⟨T₁ + T₂, Nat.lt_succ_self _⟩)
        (by simp only [(τn _).fst_last]; exact tendsto_const_nhds)
      snd_last := tendsto_nhds_unique (hlim_v ⟨T₁ + T₂, Nat.lt_succ_self _⟩)
        (by simp only [(τn _).snd_last]; exact tendsto_const_nhds)
      mono_fst := fun a b hab =>
        le_of_tendsto_of_tendsto (hlim_u a) (hlim_u b)
          (Filter.Eventually.of_forall fun n => (τn (φ n)).mono_fst hab)
      mono_snd := fun a b hab =>
        le_of_tendsto_of_tendsto (hlim_v a) (hlim_v b)
          (Filter.Eventually.of_forall fun n => (τn (φ n)).mono_snd hab)
      cell_fst := fun r => ⟨(cellStar r).1.1, (cellStar r).1.2,
        ⟨ge_of_tendsto (hlim_u r.castSucc) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).1.1.1; rwa [hn] at h),
          le_of_tendsto (hlim_u r.castSucc) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).1.1.2; rwa [hn] at h)⟩,
        ⟨ge_of_tendsto (hlim_u r.succ) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).1.2.1; rwa [hn] at h),
          le_of_tendsto (hlim_u r.succ) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).1.2.2; rwa [hn] at h)⟩⟩
      cell_snd := fun r => ⟨(cellStar r).2.1, (cellStar r).2.2,
        ⟨ge_of_tendsto (hlim_v r.castSucc) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).2.1.1; rwa [hn] at h),
          le_of_tendsto (hlim_v r.castSucc) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).2.1.2; rwa [hn] at h)⟩,
        ⟨ge_of_tendsto (hlim_v r.succ) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).2.2.1; rwa [hn] at h),
          le_of_tendsto (hlim_v r.succ) (hev_cell.mono fun n hn => by
            have h := (hcelln (φ n) r).2.2.2; rwa [hn] at h)⟩⟩ }
  refine ⟨τStar, le_of_forall_pos_le_add fun η hη => ?_⟩
  have hA_ev : ∀ i : Fin (P + 1), ∀ r : Fin (T₁ + T₂ + 1),
      ∀ᶠ n in Filter.atTop,
        ‖(realignTimeA A τStar).vertex i r - (realignTimeA A (τn (φ n))).vertex i r‖ ≤ η / 3 := by
    intro i r
    have hcont : Filter.Tendsto
        (fun n => ‖A.eval (i : ℝ) (τStar.fst r) - A.eval (i : ℝ) ((τn (φ n)).fst r)‖)
        Filter.atTop (nhds ‖A.eval (i : ℝ) (τStar.fst r) - A.eval (i : ℝ) (τStar.fst r)‖) :=
      ((continuous_const.sub (A.continuous_eval_right (i : ℝ))).norm).continuousAt.tendsto.comp
        (hlim_u r)
    rw [sub_self, norm_zero] at hcont
    exact (hcont.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))).mono fun _ h => h.le
  have hB_ev : ∀ j : Fin (Q + 1), ∀ r : Fin (T₁ + T₂ + 1),
      ∀ᶠ n in Filter.atTop,
        ‖(realignTimeB B τStar).vertex j r - (realignTimeB B (τn (φ n))).vertex j r‖ ≤ η / 3 := by
    intro j r
    have hcont : Filter.Tendsto
        (fun n => ‖B.eval (j : ℝ) (τStar.snd r) - B.eval (j : ℝ) ((τn (φ n)).snd r)‖)
        Filter.atTop (nhds ‖B.eval (j : ℝ) (τStar.snd r) - B.eval (j : ℝ) (τStar.snd r)‖) :=
      ((continuous_const.sub (B.continuous_eval_right (j : ℝ))).norm).continuousAt.tendsto.comp
        (hlim_v r)
    rw [sub_self, norm_zero] at hcont
    exact (hcont.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))).mono fun _ h => h.le
  have hA_all : ∀ᶠ n in Filter.atTop, ∀ (i : Fin (P + 1)) (r : Fin (T₁ + T₂ + 1)),
      ‖(realignTimeA A τStar).vertex i r - (realignTimeA A (τn (φ n))).vertex i r‖ ≤ η / 3 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun r => hA_ev i r
  have hB_all : ∀ᶠ n in Filter.atTop, ∀ (j : Fin (Q + 1)) (r : Fin (T₁ + T₂ + 1)),
      ‖(realignTimeB B τStar).vertex j r - (realignTimeB B (τn (φ n))).vertex j r‖ ≤ η / 3 :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun r => hB_ev j r
  have hinv_ev : ∀ᶠ n in Filter.atTop, (1 : ℝ) / ((φ n : ℝ) + 1) ≤ η / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / η)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hφge : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
    have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have h3 : 3 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
    nlinarith
  obtain ⟨n, hAn, hBn, hinvn⟩ := (hA_all.and (hB_all.and hinv_ev)).exists
  have hpert := syncConstFrechetDist_perturb hP hQ (realignTimeA A τStar)
    (realignTimeA A (τn (φ n))) (realignTimeB B τStar) (realignTimeB B (τn (φ n))) hAn hBn
  linarith [hτn (φ n)]

end AsyncConstNP

/-! ### Real-RAM NP Verifier (`thm:NP`) -/

section Verifier

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem `thm:NP` (`main.tex:615–622`)**: Real-RAM `TimeM ℕ` verifier for the asynchronous
constant Fréchet distance decision problem (`asyncConstFrechetDist A B ≤ ε`), taking a
piecewise-linear grid alignment certificate `τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)` and running
`syncConstDecideTimeM` on the realigned meshes `A*` and `B*`. -/
noncomputable def asyncConstVerifyTimeM {P Q T₁ T₂ : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) (ε : ℝ)
    (τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)) : TimeM ℕ Bool := do
  TimeM.tick ((P + 1) * (T₁ + T₂ + 1) + (Q + 1) * (T₁ + T₂ + 1))
  syncConstDecideTimeM hP hQ (realignTimeA A τ) (realignTimeB B τ) ε

/-- Exact return characterization of `asyncConstVerifyTimeM`. -/
theorem asyncConstVerifyTimeM_ret_iff {P Q T₁ T₂ : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) (ε : ℝ)
    (τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)) :
    (asyncConstVerifyTimeM hP hQ A B ε τ).ret = true ↔
      syncConstFrechetDist (realignTimeA A τ) (realignTimeB B τ) ≤ ε := by
  unfold asyncConstVerifyTimeM
  simp only [ret_bind, syncConstDecide_iff hP hQ]

/-- **Theorem `thm:NP` (`main.tex:615–622`) — Soundness and Completeness**:
`asyncConstFrechetDist A B ≤ ε` holds if and only if there exists a polynomial-size certificate
`τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)` accepted by `asyncConstVerifyTimeM`. -/
theorem thm_NP_iff {P Q T₁ T₂ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) (ε : ℝ) :
    asyncConstFrechetDist A B ≤ ε ↔
      ∃ τ : PwlGridAlignment T₁ T₂ (T₁ + T₂),
        (asyncConstVerifyTimeM hP hQ A B ε τ).ret = true := by
  simp_rw [asyncConstVerifyTimeM_ret_iff]
  exact ⟨exists_pwlGridAlignment_of_le hP hQ hT₁ hT₂ A B,
    fun ⟨τ, hτ⟩ => asyncConstFrechetDist_le_of_realign hP hQ hT₁ hT₂ (by omega) A B τ hτ⟩

/-- Concrete step bound for `asyncConstVerifyTimeM`. -/
theorem asyncConstVerifyTimeM_time_le {P Q T₁ T₂ : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) (ε : ℝ)
    (τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)) :
    (asyncConstVerifyTimeM hP hQ A B ε τ).time ≤
      (P + 1) * (T₁ + T₂ + 1) + (Q + 1) * (T₁ + T₂ + 1) +
        ((Q + 1) * ((2 * P + 1) * (T₁ + T₂ + 1) + (P + 1)) + 1) := by
  unfold asyncConstVerifyTimeM
  simp only [time_bind, time_tick]
  exact Nat.add_le_add_left (syncConstDecideTimeM_time_le hP hQ _ _ ε) _

/-- **Theorem `thm:NP` (`main.tex:615–622`) — Polynomial Verification Time**:
For `Q ≤ P` and `T₁, T₂ ≤ T`, `asyncConstVerifyTimeM` runs in `O(P² T)` time. -/
theorem thm_NP_verifier_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ × ℕ => (n.1 : ℝ) ^ 2 * (n.2 : ℝ))
      (fun x : Σ p : ℕ × ℕ,
        Σ Q T₁ T₂ : ℕ,
          PLift (0 < p.1 ∧ 0 < Q ∧ Q ≤ p.1 ∧ T₁ ≤ p.2 ∧ T₂ ≤ p.2) ×
          QuadMesh p.1 T₁ E × QuadMesh Q T₂ E × ℝ × PwlGridAlignment T₁ T₂ (T₁ + T₂) => x.1)
      (fun x =>
        (asyncConstVerifyTimeM x.2.2.2.2.1.down.1 x.2.2.2.2.1.down.2.1
          x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2).time) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ =>
      2 * (n.1 + 1) * (2 * n.2 + 1) +
        ((n.1 + 1) * ((2 * n.1 + 1) * (2 * n.2 + 1) + (n.1 + 1)) + 1)) ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2 ≤ b.2 := hab.2
    dsimp only; gcongr
  · refine Asymptotics.IsBigO.of_bound 60 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with n hn
    have hP : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hn.1
    have hT : (1 : ℝ) ≤ (n.2 : ℝ) := by exact_mod_cast hn.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hP),
      mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hT),
      mul_nonneg (sq_nonneg (n.1 : ℝ)) (sub_nonneg.mpr hT)]
  · intro x
    obtain ⟨hP, hQ, hQle, hT1, hT2⟩ := x.2.2.2.2.1.down
    have ht := asyncConstVerifyTimeM_time_le hP hQ
      x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2
    have hQ1 : x.2.1 + 1 ≤ x.1.1 + 1 := Nat.add_le_add_right hQle 1
    have hT12 : x.2.2.1 + x.2.2.2.1 + 1 ≤ 2 * x.1.2 + 1 := by omega
    have hlin : (x.1.1 + 1) * (x.2.2.1 + x.2.2.2.1 + 1) +
        (x.2.1 + 1) * (x.2.2.1 + x.2.2.2.1 + 1) ≤ 2 * (x.1.1 + 1) * (2 * x.1.2 + 1) := by
      calc _ ≤ (x.1.1 + 1) * (2 * x.1.2 + 1) + (x.1.1 + 1) * (2 * x.1.2 + 1) := by gcongr
        _ = 2 * (x.1.1 + 1) * (2 * x.1.2 + 1) := by ring
    exact ht.trans (by gcongr)

end Verifier

end Papers.arxiv_1507_03819
