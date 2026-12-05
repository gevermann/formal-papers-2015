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

public import Papers.arxiv_1507_03819.SyncDynDecision
public import Papers.arxiv_1507_03819.SyncDynCritical
public import Papers.arxiv_1507_03819.SyncConstParametric
public import Papers.arxiv_1507_03819.ColeParametricSearch
public import Papers.arxiv_1507_03819.RadicalBranch
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronous Dynamic Parametric Search (`thm:fdID`, `cor:runningtime`)

This module formalizes Section 4.3 (`sec:paramDyn`, `main.tex:494–539`) and Corollary 1
(`cor:runningtime`, `main.tex:587–590`) of Buchin–Ophelders–Speckmann (`arXiv:1507.03819`):

* **Theorem `thm:fdID`** (`main.tex:536–538`): `syncDynComputeWithOracleTimeM`,
  `syncDynComputeWithOracleTimeM_ret`, `syncDynComputeWithOracleTimeM_time_le`, and
  `thm_fdID_costIsBigO` (`O((P³ T + T_dec) log(P T))` time given any `T_dec`-time decision oracle).
* **Corollary `cor:runningtime`** (`main.tex:588–590`): `syncDynComputeTimeM`,
  `syncDynComputeTimeM_ret`, and `cor_runningtime_costIsBigO` (`O(P³ T log P log(P T))` time).

## Main definitions

* `syncDynComputeWithOracleTimeM`: parametric search parameterized by an arbitrary decision oracle.
* `syncDynComputeTimeM`: full `O(P³ T log P log(P T))` synchronous dynamic Fréchet algorithm.

## Main results

* `syncDynComputeWithOracleTimeM_ret`, `syncDynComputeWithOracleTimeM_time_le`,
  `thm_fdID_costIsBigO` (**Theorem `thm:fdID`**).
* `syncDynComputeTimeM_ret`, `cor_runningtime_costIsBigO` (**Corollary `cor:runningtime`**).

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 4.3 (`sec:paramDyn`), Theorem 6 (`thm:fdID`),
  Corollary 1 (`cor:runningtime`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

section SyncDynParametric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem foldl_max_ge' (L : List ℝ) (init : ℝ) :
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


/-- Nonnegativity of `syncDynFrechetDist` for positive `P, Q`. -/
theorem syncDynFrechetDist_nonneg_of_pos {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    0 ≤ syncDynFrechetDist A B := by
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let π₀ : MonoHomeomorph P Q := MonoHomeomorph.ofStrictMono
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
  exact le_syncDynFrechetDist ⟨SyncDynMatching.ofMonoHomeomorph T π₀⟩ A B fun μ =>
    matchingCost_nonneg A B μ.toHomeomorph.continuous

/-- Uniform vertex-distance upper bound on `syncDynFrechetDist`. -/
theorem syncDynFrechetDist_le_of_vertex_le {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {M : ℝ}
    (hM : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (t : Fin (T + 1)),
      ‖A.vertex i t - B.vertex j t‖ ≤ M) :
    syncDynFrechetDist A B ≤ M := by
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let π₀ : MonoHomeomorph P Q := MonoHomeomorph.ofStrictMono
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
  exact (syncDynFrechetDist_le_syncConst ⟨π₀⟩ A B).trans
    (syncConstFrechetDist_le_of_vertex_le hP hQ A B hM)


/-! ## Generic Oracle Parametric Search (`thm:fdID`) -/

/-- **Theorem `thm:fdID` (`main.tex:536–538`)**: Exact `TimeM ℕ` algorithm computing
`syncDynFrechetDist A B` using binary search on the `O(P³ T)` base/strip critical values followed
by Cole's parametric search on the `O(P Q T)` `t`-edge `RadicalBranch`es, given any decision
oracle `dec`. -/
noncomputable def syncDynComputeWithOracleTimeM {P Q T : ℕ} (_hP : 0 < P) (_hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (dec : ℝ → TimeM ℕ Bool) : TimeM ℕ ℝ := do
  let b0 ← dec 0
  if b0 then
    return 0
  else
    let baseVals := syncDynBaseVals A B
    TimeM.tick (baseVals.length + 1)
    let hi₀ := baseVals.foldl max 0 + 1
    let r₁ ← binarySearchListTimeM baseVals dec 0 hi₀
    let lo₁ := r₁.1
    let hi₁ := r₁.2
    let branches := syncDynTBranches A B lo₁
    TimeM.tick (branches.length + 1)
    let r₂ ← coleSortParametricTimeM branches (RadicalBranch.evalAt lo₁)
      (branchRootsAt lo₁) dec lo₁ hi₁
    return r₂.2


/-- Exactness of `syncDynComputeWithOracleTimeM` (`thm:fdID`). -/
theorem syncDynComputeWithOracleTimeM_ret {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (dec : ℝ → TimeM ℕ Bool) {T_dec : ℕ}
    (hdec_ret : ∀ ε, (dec ε).ret = true ↔ syncDynFrechetDist A B ≤ ε)
    (hdec_time : ∀ ε, (dec ε).time ≤ T_dec) :
    (syncDynComputeWithOracleTimeM hP hQ A B dec).ret = syncDynFrechetDist A B := by
  unfold syncDynComputeWithOracleTimeM; dsimp only
  simp only [ret_bind]
  by_cases hb0 : (dec 0).ret = true
  · rw [ite_eq_left hb0, ret_pure]
    exact (le_antisymm ((hdec_ret 0).mp hb0) (syncDynFrechetDist_nonneg_of_pos hP hQ A B)).symm
  · rw [ite_eq_right hb0]; simp only [ret_bind, ret_pure]
    have hdec0 : (dec 0).ret = false := Bool.eq_false_iff.mpr hb0
    set baseVals := syncDynBaseVals A B
    set hi₀ := baseVals.foldl max 0 + 1
    have hfold := foldl_max_ge' baseVals 0
    have hhi0_pos : 0 < hi₀ := by linarith [hfold.1]
    have hdec_hi0 : (dec hi₀).ret = true := by
      rw [hdec_ret]
      refine syncDynFrechetDist_le_of_vertex_le hP hQ A B fun i j k => ?_
      have hmem : ‖A.vertex i k - B.vertex j k‖ ∈ baseVals :=
        mem_syncDynBaseVals_vertex A B i j k
      linarith [hfold.2 _ hmem]
    obtain ⟨b1, b2, b3, b4, b5, b6, _⟩ :=
      binarySearchListTimeM_spec baseVals dec T_dec 0 hi₀ hhi0_pos hdec0 hdec_hi0 hdec_time
    set lo₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.1
    set hi₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.2
    set branches := syncDynTBranches A B lo₁
    obtain ⟨c1, c2, c3, c4, c5, c6, _⟩ :=
      coleSortParametricTimeM_spec branches (RadicalBranch.evalAt lo₁) (branchRootsAt lo₁)
        dec T_dec lo₁ hi₁ b2 b4 b5 (branchRootsAt_length_le lo₁)
        (fun a b l r hl hlr _ hno => branchRootsAt_orderConstantOn b1 a b hl hlr hno) hdec_time
    set lo₂ := (coleSortParametricTimeM branches (RadicalBranch.evalAt lo₁)
      (branchRootsAt lo₁) dec lo₁ hi₁).ret.1
    set hi₂ := (coleSortParametricTimeM branches (RadicalBranch.evalAt lo₁)
      (branchRootsAt lo₁) dec lo₁ hi₁).ret.2
    have hgt_lo2 : lo₂ < syncDynFrechetDist A B := by
      by_contra hle; push Not at hle
      have : (dec lo₂).ret = true := (hdec_ret lo₂).mpr hle
      rw [c4] at this; cases this
    have hle_hi2 : syncDynFrechetDist A B ≤ hi₂ := (hdec_ret hi₂).mp c5
    by_contra hne
    have hlt_hi2 : syncDynFrechetDist A B < hi₂ := lt_of_le_of_ne hle_hi2 (Ne.symm hne)
    -- Pick `ε₁ ∈ (lo₂, δ)` and `ε₂ ∈ (δ, hi₂)`: they disagree on `obsRelTrans`, contradiction!
    set ε₁ := (lo₂ + syncDynFrechetDist A B) / 2
    set ε₂ := (syncDynFrechetDist A B + hi₂) / 2
    have hε1 : lo₂ < ε₁ ∧ ε₁ < hi₂ := ⟨by dsimp only [ε₁]; linarith, by dsimp only [ε₁]; linarith⟩
    have hε2 : lo₂ < ε₂ ∧ ε₂ < hi₂ := ⟨by dsimp only [ε₂]; linarith, by dsimp only [ε₂]; linarith⟩
    have htr1 : obsRelTrans (gridObstacleCover A B ε₁).all (obsD P Q) (obsU P Q) :=
      (thm_fdrel hP hQ (gridObstacleCover A B ε₁)).mp (by dsimp only [ε₁]; linarith)
    have htr2 : ¬obsRelTrans (gridObstacleCover A B ε₂).all (obsD P Q) (obsU P Q) := fun h => by
      have := (thm_fdrel hP hQ (gridObstacleCover A B ε₂)).mpr h
      dsimp only [ε₂] at this; linarith
    exact htr2 ((obsRelTrans_const_on_interval A B b1 c1 c3 b6 c6 hε1 hε2).mp htr1)

/-- Explicit step bound for `syncDynComputeWithOracleTimeM` (`thm:fdID`). -/
theorem syncDynComputeWithOracleTimeM_time_le {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (dec : ℝ → TimeM ℕ Bool) {T_dec : ℕ}
    (hdec_ret : ∀ ε, (dec ε).ret = true ↔ syncDynFrechetDist A B ≤ ε)
    (hdec_time : ∀ ε, (dec ε).time ≤ T_dec) :
    let M := (P + 1) * (Q + 1) * (T + 1) * (31 + 25 * (P + 1) + 25 * (Q + 1))
    (syncDynComputeWithOracleTimeM hP hQ A B dec).time ≤
      (coleSortConst + 20) * (M + T_dec + 1) * (Nat.clog 2 (M + 1) + 3) := by
  dsimp only
  set N := (P + 1) * (Q + 1) * (T + 1)
  set M := N * (31 + 25 * (P + 1) + 25 * (Q + 1))
  have hN_pos : 1 ≤ N :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos P) (Nat.succ_pos Q)) (Nat.succ_pos T)
  have h2N_le_M : 2 * N ≤ M := by
    have : 2 ≤ 31 + 25 * (P + 1) + 25 * (Q + 1) := by omega
    calc 2 * N = N * 2 := by ring
      _ ≤ N * (31 + 25 * (P + 1) + 25 * (Q + 1)) := Nat.mul_le_mul_left N this
  unfold syncDynComputeWithOracleTimeM; dsimp only
  simp only [time_bind]
  by_cases hb0 : (dec 0).ret = true
  · rw [ite_eq_left hb0, time_pure, add_zero]
    have h0 := hdec_time 0
    have h1 : T_dec ≤ M + T_dec + 1 := by omega
    have h2 : M + T_dec + 1 ≤ (coleSortConst + 20) * (M + T_dec + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact h0.trans (h1.trans (h2.trans (Nat.le_mul_of_pos_right _ (by omega))))
  · rw [ite_eq_right hb0]; simp only [time_bind, time_tick, time_pure, add_zero]
    have hdec0 : (dec 0).ret = false := Bool.eq_false_iff.mpr hb0
    set baseVals := syncDynBaseVals A B
    set hi₀ := baseVals.foldl max 0 + 1
    have hfold := foldl_max_ge' baseVals 0
    have hhi0_pos : 0 < hi₀ := by linarith [hfold.1]
    have hdec_hi0 : (dec hi₀).ret = true := by
      rw [hdec_ret]
      refine syncDynFrechetDist_le_of_vertex_le hP hQ A B fun i j k => ?_
      have hmem : ‖A.vertex i k - B.vertex j k‖ ∈ baseVals :=
        mem_syncDynBaseVals_vertex A B i j k
      linarith [hfold.2 _ hmem]
    obtain ⟨b1, b2, _, b4, b5, _, hb_time⟩ :=
      binarySearchListTimeM_spec baseVals dec T_dec 0 hi₀ hhi0_pos hdec0 hdec_hi0 hdec_time
    set lo₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.1
    set hi₁ := (binarySearchListTimeM baseVals dec 0 hi₀).ret.2
    set branches := syncDynTBranches A B lo₁
    obtain ⟨_, _, _, _, _, _, hc_time⟩ :=
      coleSortParametricTimeM_spec branches (RadicalBranch.evalAt lo₁) (branchRootsAt lo₁)
        dec T_dec lo₁ hi₁ b2 b4 b5 (branchRootsAt_length_le lo₁)
        (fun a b l r hl hlr _ hno => branchRootsAt_orderConstantOn b1 a b hl hlr hno) hdec_time
    have hbv_len : baseVals.length ≤ M := syncDynBaseVals_length_le A B
    have hbr_len : branches.length ≤ M := (syncDynTBranches_length_le A B lo₁).trans h2N_le_M
    set S := M + T_dec + 1
    set L := Nat.clog 2 (M + 1) + 3
    have hclog_bv : Nat.clog 2 baseVals.length ≤ Nat.clog 2 (M + 1) :=
      Nat.clog_monotone 2 (by omega)
    have hclog_bv1 : Nat.clog 2 (baseVals.length + 1) ≤ Nat.clog 2 (M + 1) :=
      Nat.clog_monotone 2 (by omega)
    have hclog_br : Nat.clog 2 branches.length ≤ Nat.clog 2 (M + 1) :=
      Nat.clog_monotone 2 (by omega)
    have h0_le : (dec 0).time ≤ S := (hdec_time 0).trans (by omega)
    have hbin_le : (binarySearchListTimeM baseVals dec 0 hi₀).time ≤ 4 * S * L := by
      have ht1 : baseVals.length * Nat.clog 2 baseVals.length ≤ S * L :=
        Nat.mul_le_mul (by omega) (by omega)
      have ht1' : baseVals.length ≤ S * L := by
        calc baseVals.length ≤ S * 1 := by omega
          _ ≤ S * L := Nat.mul_le_mul_left S (by omega)
      have ht2 : Nat.clog 2 (baseVals.length + 1) * (T_dec + 2) ≤ 2 * S * L := by
        have h1 : T_dec + 2 ≤ 2 * S := by omega
        calc Nat.clog 2 (baseVals.length + 1) * (T_dec + 2)
            ≤ L * (2 * S) := Nat.mul_le_mul (by omega) h1
          _ = 2 * S * L := by ring
      have hdist : 4 * S * L = S * L + S * L + 2 * S * L := by ring
      omega
    have hcole_le : (coleSortParametricTimeM branches (RadicalBranch.evalAt lo₁)
        (branchRootsAt lo₁) dec lo₁ hi₁).time ≤ coleSortConst * S * L := by
      have h1 : branches.length + T_dec + 1 ≤ S := by omega
      have h2 : Nat.clog 2 branches.length + 1 ≤ L := by omega
      have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left coleSortConst h1) h2
      exact hc_time.trans h3
    have hlin_le : (dec 0).time + (baseVals.length + 1) + (branches.length + 1) ≤ 3 * S * L := by
      have h1 : (dec 0).time + (baseVals.length + 1) + (branches.length + 1) ≤ 3 * S := by omega
      calc _ ≤ 3 * S * 1 := by omega
        _ ≤ 3 * S * L := Nat.mul_le_mul_left _ (by omega)
    have htot : (coleSortConst + 20) * S * L =
        coleSortConst * S * L + 4 * S * L + 3 * S * L + 13 * S * L := by ring
    omega

/-- **Theorem `thm:fdID` (`main.tex:536–538`)**: Given any family of decision oracles running in
time `T_dec(P, T)` (monotone in `(P, T)`), `syncDynComputeWithOracleTimeM` computes
`syncDynFrechetDist A B` (for `Q ≤ P`) in `O((P³ T + T_dec(P, T)) log(P T))` time. -/
theorem thm_fdID_costIsBigO (T_dec : ℕ × ℕ → ℕ)
    (hT_mono : ∀ {a b : ℕ × ℕ}, a ≤ b → T_dec a ≤ T_dec b) :
    Cslib.CostIsBigO Filter.atTop
      (fun n : ℕ × ℕ =>
        ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) + (T_dec n : ℝ)) * Real.log ((n.1 : ℝ) * (n.2 : ℝ)))
      (fun x : Σ p : ℕ × ℕ,
        Σ Q : ℕ, Σ _h : PLift (0 < p.1 ∧ 0 < Q ∧ Q ≤ p.1),
        Σ A : QuadMesh p.1 p.2 E, Σ B : QuadMesh Q p.2 E,
          { dec : ℝ → TimeM ℕ Bool //
            (∀ ε, (dec ε).ret = true ↔ syncDynFrechetDist A B ≤ ε) ∧
            (∀ ε, (dec ε).time ≤ T_dec p) } => x.1)
      (fun x => (syncDynComputeWithOracleTimeM x.2.2.1.down.1 x.2.2.1.down.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).time) := by
  set C := coleSortConst + 20
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Mfn : ℕ × ℕ → ℕ := fun n =>
    (n.1 + 1) * (n.1 + 1) * (n.2 + 1) * (31 + 50 * (n.1 + 1))
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ => C * (Mfn n + T_dec n + 1) * (Nat.clog 2 (Mfn n + 1) + 3)) ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2 ≤ b.2 := hab.2
    have hM : Mfn a ≤ Mfn b := by dsimp only [Mfn]; gcongr
    have hTd : T_dec a ≤ T_dec b := hT_mono hab
    have hclog := Nat.clog_monotone 2 (Nat.add_le_add_right hM 1)
    dsimp only; gcongr
  · refine Asymptotics.IsBigO.of_bound ((C : ℝ) * 1400 * (25 / Real.log 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop ((2, 1) : ℕ × ℕ)] with n hn
    have hP : 2 ≤ n.1 := hn.1
    have hT : 1 ≤ n.2 := hn.2
    have hP1 : n.1 + 1 ≤ 2 * n.1 := by omega
    have hT1 : n.2 + 1 ≤ 2 * n.2 := by omega
    have hM_le : Mfn n ≤ 1300 * n.1 ^ 3 * n.2 := by
      have hlin : 31 + 50 * (n.1 + 1) ≤ 81 * (n.1 + 1) := by omega
      have hcube : (n.1 + 1) * (n.1 + 1) * (n.1 + 1) ≤ 8 * n.1 ^ 3 := by
        calc (n.1 + 1) * (n.1 + 1) * (n.1 + 1) ≤ (2 * n.1) * (2 * n.1) * (2 * n.1) := by gcongr
          _ = 8 * n.1 ^ 3 := by ring
      calc Mfn n = (n.1 + 1) * (n.1 + 1) * (n.2 + 1) * (31 + 50 * (n.1 + 1)) := rfl
        _ ≤ (n.1 + 1) * (n.1 + 1) * (2 * n.2) * (81 * (n.1 + 1)) := by gcongr
        _ = 162 * ((n.1 + 1) * (n.1 + 1) * (n.1 + 1)) * n.2 := by ring
        _ ≤ 162 * (8 * n.1 ^ 3) * n.2 := by gcongr
        _ = 1296 * n.1 ^ 3 * n.2 := by ring
        _ ≤ 1300 * n.1 ^ 3 * n.2 := by gcongr; omega
    have hPT_ge2 : 2 ≤ n.1 * n.2 := by nlinarith
    have hlogPT_ge : Real.log 2 ≤ Real.log ((n.1 : ℝ) * (n.2 : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hPT_ge2)
    have hlogPT_nn : 0 ≤ Real.log ((n.1 : ℝ) * (n.2 : ℝ)) := by linarith
    have hM1_le : Mfn n + 1 ≤ 2 ^ 11 * (n.1 * n.2) ^ 3 := by
      have h1 : 1 ≤ n.1 ^ 3 * n.2 := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
      have h2 : n.1 ^ 3 * n.2 ≤ (n.1 * n.2) ^ 3 := by
        have : n.2 ≤ n.2 ^ 3 := Nat.le_self_pow (by omega) n.2
        calc n.1 ^ 3 * n.2 ≤ n.1 ^ 3 * n.2 ^ 3 := by gcongr
          _ = (n.1 * n.2) ^ 3 := by ring
      have : 1300 * n.1 ^ 3 * n.2 + 1 ≤ 2048 * (n.1 * n.2) ^ 3 := by nlinarith
      have hpow : 2 ^ 11 = 2048 := by norm_num
      omega
    have hM1_ge2 : 2 ≤ Mfn n + 1 := by dsimp only [Mfn]; nlinarith
    have hclog_le := clog_two_cast_le_div_log (Mfn n + 1) hM1_ge2
    have hlogM1 : Real.log ((Mfn n + 1 : ℕ) : ℝ) ≤
        3 * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) + 11 * Real.log 2 := by
      have hcast : ((Mfn n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 11 * ((n.1 : ℝ) * (n.2 : ℝ)) ^ 3 := by
        exact_mod_cast hM1_le
      have h := Real.log_le_log (by positivity) hcast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      simp only [Nat.cast_ofNat] at h; linarith
    have hclog3 : (Nat.clog 2 (Mfn n + 1) : ℝ) + 3 ≤
        (25 / Real.log 2) * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) := by
      have h1 : Real.log ((Mfn n + 1 : ℕ) : ℝ) / Real.log 2 ≤
          3 * (Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2) + 11 := by
        rw [div_le_iff₀ hlog2]
        have heq : (3 * (Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2) + 11) * Real.log 2 =
            3 * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) + 11 * Real.log 2 := by field_simp [hlog2.ne']
        linarith
      have h2 : (1 : ℝ) ≤ Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr (by linarith)
      have h3 : (25 / Real.log 2) * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) =
          25 * (Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2) := by ring
      linarith
    have hsum_le : ((Mfn n : ℝ) + (T_dec n : ℝ) + 1) ≤
        1400 * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) + (T_dec n : ℝ)) := by
      have hM_cast : (Mfn n : ℝ) ≤ 1300 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by exact_mod_cast hM_le
      have hge1 : (1 : ℝ) ≤ (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by
        have : 1 ≤ n.1 ^ 3 * n.2 := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
        exact_mod_cast this
      have hTd_nn : (0 : ℝ) ≤ (T_dec n : ℝ) := Nat.cast_nonneg _
      linarith
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hlogPT_nn)]
    push_cast
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc (C : ℝ) * ((Mfn n : ℝ) + (T_dec n : ℝ) + 1) * ((Nat.clog 2 (Mfn n + 1) : ℝ) + 3)
        ≤ (C : ℝ) * (1400 * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) + (T_dec n : ℝ))) *
            ((25 / Real.log 2) * Real.log ((n.1 : ℝ) * (n.2 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hC_nn) hclog3
            (by positivity) (by positivity)
      _ = (C : ℝ) * 1400 * (25 / Real.log 2) *
            (((n.1 : ℝ) ^ 3 * (n.2 : ℝ) + (T_dec n : ℝ)) * Real.log ((n.1 : ℝ) * (n.2 : ℝ))) := by
          ring
  · intro x
    have hQle : x.2.1 ≤ x.1.1 := x.2.2.1.down.2.2
    have ht := syncDynComputeWithOracleTimeM_time_le x.2.2.1.down.1 x.2.2.1.down.2.1
      x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2
    have hM_le : (x.1.1 + 1) * (x.2.1 + 1) * (x.1.2 + 1) *
        (31 + 25 * (x.1.1 + 1) + 25 * (x.2.1 + 1)) ≤ Mfn x.1 := by
      dsimp only [Mfn]
      have h1 : x.2.1 + 1 ≤ x.1.1 + 1 := Nat.add_le_add_right hQle 1
      have h2 : 31 + 25 * (x.1.1 + 1) + 25 * (x.2.1 + 1) ≤ 31 + 50 * (x.1.1 + 1) := by omega
      gcongr
    have hclog := Nat.clog_monotone 2 (Nat.add_le_add_right hM_le 1)
    exact ht.trans (by dsimp only [C]; gcongr)

/-! ## Full `O(P³ T log P log(P T))` Algorithm (`cor:runningtime`) -/

/-- **Corollary `cor:runningtime` (`main.tex:588–590`)**: Full synchronous dynamic Fréchet distance
algorithm instantiating `syncDynComputeWithOracleTimeM` with the `O(P³ T log P)` decision
algorithm `syncDynDecideTimeM`. -/
noncomputable def syncDynComputeTimeM {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) : TimeM ℕ ℝ :=
  syncDynComputeWithOracleTimeM hP hQ A B (syncDynDecideTimeM hP hQ A B)

theorem syncDynComputeTimeM_ret {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    (syncDynComputeTimeM hP hQ A B).ret = syncDynFrechetDist A B :=
  syncDynComputeWithOracleTimeM_ret hP hQ A B (syncDynDecideTimeM hP hQ A B)
    (syncDynDecideTimeM_ret hP hQ A B) (syncDynDecideTimeM_time_le hP hQ A B)

/-- **Corollary `cor:runningtime` (`main.tex:588–590`)**: For `Q ≤ P`, `syncDynComputeTimeM`
computes `syncDynFrechetDist A B` in `O(P³ T log P log(P T))` time. -/
theorem cor_runningtime_costIsBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun n : ℕ × ℕ =>
        (n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ) * Real.log ((n.1 : ℝ) * (n.2 : ℝ)))
      (fun x : Σ p : ℕ × ℕ,
        Σ Q : ℕ, PLift (0 < p.1 ∧ 0 < Q ∧ Q ≤ p.1) ×
          QuadMesh p.1 p.2 E × QuadMesh Q p.2 E => x.1)
      (fun x => (syncDynComputeTimeM x.2.2.1.down.1 x.2.2.1.down.2.1
        x.2.2.2.1 x.2.2.2.2).time) := by
  let T_dec : ℕ × ℕ → ℕ := fun n =>
    (n.1 + 1) * (n.1 + 1) * (n.2 + 1) *
      (100 * (n.1 + 1) + (n.1 + 1) * (24 * Nat.clog 2 (n.1 + 1) + 120)) + 10
  set C := coleSortConst + 20
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Mfn : ℕ × ℕ → ℕ := fun n =>
    (n.1 + 1) * (n.1 + 1) * (n.2 + 1) * (31 + 50 * (n.1 + 1))
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ => C * (Mfn n + T_dec n + 1) * (Nat.clog 2 (Mfn n + 1) + 3)) ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2 ≤ b.2 := hab.2
    have hM : Mfn a ≤ Mfn b := by dsimp only [Mfn]; gcongr
    have hclogP := Nat.clog_monotone 2 (Nat.add_le_add_right h1 1)
    have hTd : T_dec a ≤ T_dec b := by dsimp only [T_dec]; gcongr
    have hclogM := Nat.clog_monotone 2 (Nat.add_le_add_right hM 1)
    dsimp only; gcongr
  · refine Asymptotics.IsBigO.of_bound ((C : ℝ) * (6100 / Real.log 2) * (25 / Real.log 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop ((2, 1) : ℕ × ℕ)] with n hn
    have hP : 2 ≤ n.1 := hn.1
    have hT : 1 ≤ n.2 := hn.2
    have hP1 : n.1 + 1 ≤ 2 * n.1 := by omega
    have hT1 : n.2 + 1 ≤ 2 * n.2 := by omega
    have hlogP_ge : Real.log 2 ≤ Real.log (n.1 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hP)
    have hlogP_nn : 0 ≤ Real.log (n.1 : ℝ) := by linarith
    have hPT_ge2 : 2 ≤ n.1 * n.2 := by nlinarith
    have hlogPT_ge : Real.log 2 ≤ Real.log ((n.1 : ℝ) * (n.2 : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hPT_ge2)
    have hlogPT_nn : 0 ≤ Real.log ((n.1 : ℝ) * (n.2 : ℝ)) := by linarith
    have h1_ratio : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n.1 : ℝ) := by
      have h := (le_div_iff₀ hlog2).mpr (by linarith : 1 * Real.log 2 ≤ Real.log (n.1 : ℝ))
      have heq : (1 / Real.log 2) * Real.log (n.1 : ℝ) = Real.log (n.1 : ℝ) / Real.log 2 := by ring
      linarith
    have hM_le : Mfn n ≤ 1300 * n.1 ^ 3 * n.2 := by
      have hlin : 31 + 50 * (n.1 + 1) ≤ 81 * (n.1 + 1) := by omega
      have hcube : (n.1 + 1) * (n.1 + 1) * (n.1 + 1) ≤ 8 * n.1 ^ 3 := by
        calc (n.1 + 1) * (n.1 + 1) * (n.1 + 1) ≤ (2 * n.1) * (2 * n.1) * (2 * n.1) := by gcongr
          _ = 8 * n.1 ^ 3 := by ring
      calc Mfn n = (n.1 + 1) * (n.1 + 1) * (n.2 + 1) * (31 + 50 * (n.1 + 1)) := rfl
        _ ≤ (n.1 + 1) * (n.1 + 1) * (2 * n.2) * (81 * (n.1 + 1)) := by gcongr
        _ = 162 * ((n.1 + 1) * (n.1 + 1) * (n.1 + 1)) * n.2 := by ring
        _ ≤ 162 * (8 * n.1 ^ 3) * n.2 := by gcongr
        _ = 1296 * n.1 ^ 3 * n.2 := by ring
        _ ≤ 1300 * n.1 ^ 3 * n.2 := by gcongr; omega
    have hclogP_le := clog_two_cast_le_div_log (n.1 + 1) (by omega)
    have hlogP1 : Real.log ((n.1 + 1 : ℕ) : ℝ) ≤ Real.log (n.1 : ℝ) + Real.log 2 := by
      have hle : ((n.1 + 1 : ℕ) : ℝ) ≤ 2 * (n.1 : ℝ) := by exact_mod_cast hP1
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by positivity) (by positivity)] at h; linarith
    have hclogP_bd : (Nat.clog 2 (n.1 + 1) : ℝ) ≤ (3 / Real.log 2) * Real.log (n.1 : ℝ) := by
      have h1 : Real.log ((n.1 + 1 : ℕ) : ℝ) / Real.log 2 ≤
          Real.log (n.1 : ℝ) / Real.log 2 + 1 := by
        rw [div_le_iff₀ hlog2]
        have heq : (Real.log (n.1 : ℝ) / Real.log 2 + 1) * Real.log 2 =
            Real.log (n.1 : ℝ) + Real.log 2 := by field_simp [hlog2.ne']
        linarith
      have h2 : (1 : ℝ) ≤ Real.log (n.1 : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
      have h3 : (3 / Real.log 2) * Real.log (n.1 : ℝ) =
          3 * (Real.log (n.1 : ℝ) / Real.log 2) := by ring
      linarith
    have hTdec_le : (T_dec n : ℝ) ≤
        (4700 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by
      dsimp only [T_dec]; push_cast
      have hinner : 100 * ((n.1 : ℝ) + 1) + ((n.1 : ℝ) + 1) *
          (24 * (Nat.clog 2 (n.1 + 1) : ℝ) + 120) ≤
          ((n.1 : ℝ) + 1) * ((292 / Real.log 2) * Real.log (n.1 : ℝ)) := by
        have h220 : (220 : ℝ) ≤ (220 / Real.log 2) * Real.log (n.1 : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left h1_ratio (by norm_num : (0 : ℝ) ≤ 220)
          have hr : (220 : ℝ) * (1 / Real.log 2 * Real.log (n.1 : ℝ)) =
              (220 / Real.log 2) * Real.log (n.1 : ℝ) := by ring
          linarith
        have hc : 100 + (24 * (Nat.clog 2 (n.1 + 1) : ℝ) + 120) ≤
            (292 / Real.log 2) * Real.log (n.1 : ℝ) := by
          have heq : (292 / Real.log 2) * Real.log (n.1 : ℝ) =
              24 * ((3 / Real.log 2) * Real.log (n.1 : ℝ)) +
                (220 / Real.log 2) * Real.log (n.1 : ℝ) := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (n.1 : ℝ) + 1)
        linarith
      have hcube : ((n.1 : ℝ) + 1) ^ 3 * ((n.2 : ℝ) + 1) ≤ 16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by
        have hP1R : (n.1 : ℝ) + 1 ≤ 2 * (n.1 : ℝ) := by exact_mod_cast hP1
        have hT1R : (n.2 : ℝ) + 1 ≤ 2 * (n.2 : ℝ) := by exact_mod_cast hT1
        have hc3 : ((n.1 : ℝ) + 1) ^ 3 ≤ (2 * (n.1 : ℝ)) ^ 3 := by gcongr
        have hm := mul_le_mul hc3 hT1R (by positivity) (by positivity)
        linarith
      have hmain : ((n.1 : ℝ) + 1) * ((n.1 : ℝ) + 1) * ((n.2 : ℝ) + 1) *
          (100 * ((n.1 : ℝ) + 1) + ((n.1 : ℝ) + 1) * (24 * (Nat.clog 2 (n.1 + 1) : ℝ) + 120)) ≤
          (16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ)) * ((292 / Real.log 2) * Real.log (n.1 : ℝ)) := by
        calc _ ≤ ((n.1 : ℝ) + 1) * ((n.1 : ℝ) + 1) * ((n.2 : ℝ) + 1) *
              (((n.1 : ℝ) + 1) * ((292 / Real.log 2) * Real.log (n.1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = (((n.1 : ℝ) + 1) ^ 3 * ((n.2 : ℝ) + 1)) *
              ((292 / Real.log 2) * Real.log (n.1 : ℝ)) := by ring
          _ ≤ (16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ)) *
              ((292 / Real.log 2) * Real.log (n.1 : ℝ)) :=
              mul_le_mul_of_nonneg_right hcube (by positivity)
      have h10 : (10 : ℝ) ≤
          (10 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by
        have hge1 : (1 : ℝ) ≤ (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by
          have : 1 ≤ n.1 ^ 3 * n.2 := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
          exact_mod_cast this
        have hm := mul_le_mul hge1 h1_ratio (by norm_num) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10)
        have hr : (10 : ℝ) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * (1 / Real.log 2 * Real.log (n.1 : ℝ))) =
            (10 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by ring
        linarith
      have hterm_nn : 0 ≤ ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) / Real.log 2 := by
        positivity
      have hcomb : (16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ)) * ((292 / Real.log 2) * Real.log (n.1 : ℝ)) +
          (10 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) ≤
          (4700 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by
        have h1 : (16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ)) * ((292 / Real.log 2) * Real.log (n.1 : ℝ)) +
            (10 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) =
            4682 * (((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) / Real.log 2) := by ring
        have h2 : (4700 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) =
            4700 * (((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) / Real.log 2) := by ring
        linarith
      linarith
    have hM1_le : Mfn n + 1 ≤ 2 ^ 11 * (n.1 * n.2) ^ 3 := by
      have h1 : 1 ≤ n.1 ^ 3 * n.2 := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
      have h2 : n.1 ^ 3 * n.2 ≤ (n.1 * n.2) ^ 3 := by
        have : n.2 ≤ n.2 ^ 3 := Nat.le_self_pow (by omega) n.2
        calc n.1 ^ 3 * n.2 ≤ n.1 ^ 3 * n.2 ^ 3 := by gcongr
          _ = (n.1 * n.2) ^ 3 := by ring
      have : 1300 * n.1 ^ 3 * n.2 + 1 ≤ 2048 * (n.1 * n.2) ^ 3 := by nlinarith
      have hpow : 2 ^ 11 = 2048 := by norm_num
      omega
    have hclog_M := clog_two_cast_le_div_log (Mfn n + 1) (by dsimp only [Mfn]; nlinarith)
    have hlogM1 : Real.log ((Mfn n + 1 : ℕ) : ℝ) ≤
        3 * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) + 11 * Real.log 2 := by
      have hcast : ((Mfn n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 11 * ((n.1 : ℝ) * (n.2 : ℝ)) ^ 3 := by
        exact_mod_cast hM1_le
      have h := Real.log_le_log (by positivity) hcast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      simp only [Nat.cast_ofNat] at h; linarith
    have hclog3 : (Nat.clog 2 (Mfn n + 1) : ℝ) + 3 ≤
        (25 / Real.log 2) * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) := by
      have h1 : Real.log ((Mfn n + 1 : ℕ) : ℝ) / Real.log 2 ≤
          3 * (Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2) + 11 := by
        rw [div_le_iff₀ hlog2]
        have heq : (3 * (Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2) + 11) * Real.log 2 =
            3 * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) + 11 * Real.log 2 := by field_simp [hlog2.ne']
        linarith
      have h2 : (1 : ℝ) ≤ Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr (by linarith)
      have h3 : (25 / Real.log 2) * Real.log ((n.1 : ℝ) * (n.2 : ℝ)) =
          25 * (Real.log ((n.1 : ℝ) * (n.2 : ℝ)) / Real.log 2) := by ring
      linarith
    have hM1_bd : (Mfn n : ℝ) + 1 ≤
        (1400 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by
      have hM_cast : (Mfn n : ℝ) ≤ 1300 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by exact_mod_cast hM_le
      have hge1 : (1 : ℝ) ≤ (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by
        have : 1 ≤ n.1 ^ 3 * n.2 := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
        exact_mod_cast this
      have h1400 : (Mfn n : ℝ) + 1 ≤ 1400 * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ)) := by linarith
      have hm := mul_le_mul_of_nonneg_left h1_ratio
        (show (0 : ℝ) ≤ 1400 * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ)) by positivity)
      have hr : 1400 * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ)) * (1 / Real.log 2 * Real.log (n.1 : ℝ)) =
          (1400 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by ring
      linarith
    have hsum_bd : (Mfn n : ℝ) + (T_dec n : ℝ) + 1 ≤
        (6100 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by
      have heq : (6100 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) =
          (1400 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) +
          (4700 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by ring
      linarith
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hlogP_nn) hlogPT_nn)]
    push_cast
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc (C : ℝ) * ((Mfn n : ℝ) + (T_dec n : ℝ) + 1) * ((Nat.clog 2 (Mfn n + 1) : ℝ) + 3)
        ≤ (C : ℝ) * ((6100 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ))) *
            ((25 / Real.log 2) * Real.log ((n.1 : ℝ) * (n.2 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd hC_nn) hclog3
            (by positivity) (by positivity)
      _ = (C : ℝ) * (6100 / Real.log 2) * (25 / Real.log 2) *
            ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ) *
              Real.log ((n.1 : ℝ) * (n.2 : ℝ))) := by ring
  · intro x
    have hQle : x.2.1 ≤ x.1.1 := x.2.2.1.down.2.2
    have hTd_le : ∀ ε, (syncDynDecideTimeM x.2.2.1.down.1 x.2.2.1.down.2.1
        x.2.2.2.1 x.2.2.2.2 ε).time ≤ T_dec x.1 := fun ε => by
      have h := syncDynDecideTimeM_time_le x.2.2.1.down.1 x.2.2.1.down.2.1
        x.2.2.2.1 x.2.2.2.2 ε
      have hQ1 : x.2.1 + 1 ≤ x.1.1 + 1 := Nat.add_le_add_right hQle 1
      exact h.trans (by dsimp only [T_dec]; gcongr)
    have ht := syncDynComputeWithOracleTimeM_time_le x.2.2.1.down.1 x.2.2.1.down.2.1
      x.2.2.2.1 x.2.2.2.2 (syncDynDecideTimeM x.2.2.1.down.1 x.2.2.1.down.2.1 x.2.2.2.1 x.2.2.2.2)
      (syncDynDecideTimeM_ret x.2.2.1.down.1 x.2.2.1.down.2.1 x.2.2.2.1 x.2.2.2.2) hTd_le
    have hM_le : (x.1.1 + 1) * (x.2.1 + 1) * (x.1.2 + 1) *
        (31 + 25 * (x.1.1 + 1) + 25 * (x.2.1 + 1)) ≤ Mfn x.1 := by
      dsimp only [Mfn]
      have h1 : x.2.1 + 1 ≤ x.1.1 + 1 := Nat.add_le_add_right hQle 1
      have h2 : 31 + 25 * (x.1.1 + 1) + 25 * (x.2.1 + 1) ≤ 31 + 50 * (x.1.1 + 1) := by omega
      gcongr
    have hclog := Nat.clog_monotone 2 (Nat.add_le_add_right hM_le 1)
    exact ht.trans (by dsimp only [C]; gcongr)

end SyncDynParametric

end Papers.arxiv_1507_03819
