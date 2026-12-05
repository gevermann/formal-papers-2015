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

public import Papers.arxiv_1507_03819.SyncConstParametric
public import Papers.arxiv_1507_03819.SyncDynParametric
public import Papers.arxiv_1507_03819.AsyncConstNP
public import Papers.arxiv_1507_03819.Hardness2D
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:1507.03819`)

This module provides unconditional, non-degenerate, intended-domain joint-hypothesis witnesses
instantiating the main structures and headline theorems of the `arXiv:1507.03819` formalization:

* Non-trivial `2 × 2` moving curves (`sampleMeshA`, `sampleMeshB`) with distinct vertex values
  simultaneously inhabiting `syncConstComputeTimeM`, `syncDynDecideTimeM`, `syncDynComputeTimeM`,
  `gridObstacleCover`, `thm_fdrel`, and `thm_NP_iff`.
* Concrete non-degenerate `3 × 3` matrix inhabiting `ParetoGrid.buildTimeM` and
  `ParetoGrid.queryTimeM`.
* Concrete nonempty satisfiable (`sampleSat3CNF`) and unsatisfiable (`sampleUnsat3CNF`) 3-CNF
  formulas simultaneously instantiating `lem_fd2_asyncConst`, `lem_fd2_asyncDyn`,
  `lem_fd3_asyncDyn`, `lem_fd3_asyncConst`, `lem_fdOrient_sat`, `lem_fdOrient_unsat`,
  `asyncConstGap15`, `asyncDynGap15`, and `orientGap15`.

## Main definitions

* `sampleMeshA`, `sampleMeshB`: non-constant `2 × 2` quadrilateral meshes in `ℝ`.
* `sampleSat3CNF`, `sampleUnsat3CNF`: concrete nonempty satisfiable and unsatisfiable 3-CNF
  formulas.

## Main results

* `nonvacuity_syncConst_and_syncDyn`: joint inhabitation of Sections 2–4 algorithms and
  `thm_fdrel` on `(sampleMeshA, sampleMeshB)` with `0 < syncDynFrechetDist ≤ syncConstFrechetDist`.
* `nonvacuity_asyncConst_verifier`: joint inhabitation of `thm_NP_iff` and `asyncConstVerifyTimeM`
  on `(sampleMeshA, sampleMeshB)` with an explicit `PwlGridAlignment`.
* `nonvacuity_paretoGrid`: joint inhabitation of `ParetoGrid` on a non-constant `3 × 3` matrix.
* `nonvacuity_hardness1D`: concrete SAT (`≤ 2`) and UNSAT (`≥ 3`) witnesses for `lem_fd2_*`,
  `lem_fd3_*`, `asyncConstGap15`, and `asyncDynGap15`.
* `nonvacuity_hardness2D`: concrete SAT (`≤ 2`) and UNSAT (`≥ 3`) witnesses for `lem_fdOrient_sat`,
  `lem_fdOrient_unsat`, and `orientGap15`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819.
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Logic.PL

/-! ### Non-Degenerate `2 × 2` Moving Curves Witnessing Sections 2–5 -/

/-- A non-constant `2 × 2` quadrilateral mesh in `ℝ` (`A(i, k) = i + k`). -/
def sampleMeshA : QuadMesh 2 2 ℝ where
  vertex i k := (i.1 : ℝ) + (k.1 : ℝ)

/-- A shifted non-constant `2 × 2` quadrilateral mesh in `ℝ` (`B(j, k) = j + k + 2`). -/
def sampleMeshB : QuadMesh 2 2 ℝ where
  vertex j k := (j.1 : ℝ) + (k.1 : ℝ) + 2

/-- Joint non-vacuity witness for Sections 2, 3, and 4: on the non-constant `2 × 2` meshes
`(sampleMeshA, sampleMeshB)`, the identity, synchronous constant, and synchronous dynamic Fréchet
distances are all non-degenerate (`= 2`), the exact algorithms `syncConstComputeTimeM`,
`syncDynDecideTimeM`, and `syncDynComputeTimeM` return exact answers, and `gridObstacleCover`
satisfies `thm_fdrel` at both `ε = 1` (blocked) and `ε = 2` (admissible). -/
theorem nonvacuity_syncConst_and_syncDyn :
    identityFrechetDist sampleMeshA sampleMeshB = 2 ∧
    (syncConstComputeTimeM (by omega) (by omega) sampleMeshA sampleMeshB).ret =
      syncConstFrechetDist sampleMeshA sampleMeshB ∧
    (syncDynComputeTimeM (by omega) (by omega) sampleMeshA sampleMeshB).ret =
      syncDynFrechetDist sampleMeshA sampleMeshB ∧
    (syncDynDecideTimeM (by omega) (by omega) sampleMeshA sampleMeshB 2).ret = true ∧
    (syncDynDecideTimeM (by omega) (by omega) sampleMeshA sampleMeshB 1).ret = false ∧
    obsRelTrans (gridObstacleCover sampleMeshA sampleMeshB 1).all (obsD 2 2) (obsU 2 2) ∧
    ¬obsRelTrans (gridObstacleCover sampleMeshA sampleMeshB 2).all (obsD 2 2) (obsU 2 2) := by
  have hid : identityFrechetDist sampleMeshA sampleMeshB = 2 := by
    rw [identityFrechetDist_eq_max_vertices]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ⟨i, k⟩ _ => ?_
      change ‖((i.1 : ℝ) + (k.1 : ℝ)) - ((i.1 : ℝ) + (k.1 : ℝ) + 2)‖ ≤ 2
      have : ((i.1 : ℝ) + (k.1 : ℝ)) - ((i.1 : ℝ) + (k.1 : ℝ) + 2) = -2 := by ring
      rw [this, Real.norm_eq_abs]; norm_num
    · refine le_trans ?_
        (Finset.le_sup' (f := fun ik : Fin 3 × Fin 3 =>
          ‖sampleMeshA.vertex ik.1 ik.2 - sampleMeshB.vertex ik.1 ik.2‖)
          (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3))))
      simp only [sampleMeshA, sampleMeshB, Fin.val_zero, Nat.cast_zero, add_zero, zero_add,
        zero_sub, norm_neg, Real.norm_eq_abs]
      norm_num
  have hdyn_le : syncDynFrechetDist sampleMeshA sampleMeshB ≤ 2 := by
    calc syncDynFrechetDist sampleMeshA sampleMeshB
        ≤ syncConstFrechetDist sampleMeshA sampleMeshB :=
          syncDynFrechetDist_le_syncConst ⟨MonoHomeomorph.refl 2⟩ _ _
      _ ≤ identityFrechetDist sampleMeshA sampleMeshB :=
          syncConstFrechetDist_le_identity _ _
      _ = 2 := hid
  have hdyn_ge : 2 ≤ syncDynFrechetDist sampleMeshA sampleMeshB := by
    refine le_syncDynFrechetDist ⟨SyncDynMatching.ofMonoHomeomorph 2 (MonoHomeomorph.refl 2)⟩
      sampleMeshA sampleMeshB fun μ => ?_
    have hpt := norm_sub_le_matchingCost sampleMeshA sampleMeshB μ.toHomeomorph.continuous
      (paramZero 2, paramZero 2)
    have hbot : (μ.toHomeomorph (paramZero 2, paramZero 2)).2 = paramZero 2 :=
      μ.snd_eq (paramZero 2) (paramZero 2)
    rw [hbot, paramZero_val] at hpt
    have hA0 : sampleMeshA.eval 0 0 = 0 := by
      simpa [sampleMeshA] using sampleMeshA.eval_grid 0 0
    have hy : (μ.toHomeomorph (paramZero 2, paramZero 2)).1.1 ∈ Set.Icc (0 : ℝ) 2 :=
      (μ.toHomeomorph (paramZero 2, paramZero 2)).1.2
    obtain ⟨j, hj, hj0, hj1⟩ := exists_unit_cell (by omega : 0 < 2) hy
    have hBge2 : 2 ≤ sampleMeshB.eval (μ.toHomeomorph (paramZero 2, paramZero 2)).1.1 0 := by
      rw [quadMesh_eval_horiz_seg hj sampleMeshB 0 hj0 hj1]
      have h1 : 2 ≤ sampleMeshB.eval (j : ℝ) 0 := by
        have he := sampleMeshB.eval_grid ⟨j, by omega⟩ 0
        rw [show (j : ℝ) = ((⟨j, by omega⟩ : Fin 3) : ℝ) from rfl,
          show (0 : ℝ) = ((0 : Fin 3) : ℝ) from by simp, he]
        simp only [sampleMeshB, Fin.val_zero, Nat.cast_zero, add_zero]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : 2 ≤ sampleMeshB.eval ((j : ℝ) + 1) 0 := by
        have he := sampleMeshB.eval_grid ⟨j + 1, by omega⟩ 0
        rw [show (j : ℝ) + 1 = ((⟨j + 1, by omega⟩ : Fin 3) : ℝ) from by push_cast; rfl,
          show (0 : ℝ) = ((0 : Fin 3) : ℝ) from by simp, he]
        simp only [sampleMeshB, Fin.val_zero, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    rw [hA0, Real.norm_eq_abs] at hpt
    have habs : 2 ≤ |0 - sampleMeshB.eval (μ.toHomeomorph (paramZero 2, paramZero 2)).1.1 0| := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact hBge2
    exact habs.trans hpt
  have hdyn_eq : syncDynFrechetDist sampleMeshA sampleMeshB = 2 := le_antisymm hdyn_le hdyn_ge
  refine ⟨hid,
    syncConstComputeTimeM_ret (by omega) (by omega) sampleMeshA sampleMeshB,
    syncDynComputeTimeM_ret (by omega) (by omega) sampleMeshA sampleMeshB,
    (syncDynDecideTimeM_ret (by omega) (by omega) sampleMeshA sampleMeshB 2).mpr hdyn_le,
    ?_,
    (thm_fdrel (by omega) (by omega) (gridObstacleCover sampleMeshA sampleMeshB 1)).mp
      (by linarith),
    ?_⟩
  · by_contra htrue
    have hle := (syncDynDecideTimeM_ret (by omega) (by omega) sampleMeshA sampleMeshB 1).mp
      (Bool.eq_true_of_not_eq_false htrue)
    linarith
  · intro hrel
    have hlt := (thm_fdrel (by omega) (by omega) (gridObstacleCover sampleMeshA sampleMeshB 2)).mpr
      hrel
    linarith

/-- Joint non-vacuity witness for Section 5 (`thm:NP`): `(sampleMeshA, sampleMeshB)` at `ε = 2`
admits a certificate `τ : PwlGridAlignment 2 2 4` accepted by `asyncConstVerifyTimeM`, while at
`ε = 1` no certificate is accepted (`2 ≤ asyncConstFrechetDist`). -/
theorem nonvacuity_asyncConst_verifier :
    (∃ τ : PwlGridAlignment 2 2 (2 + 2),
      (asyncConstVerifyTimeM (by omega) (by omega) sampleMeshA sampleMeshB 2 τ).ret = true) ∧
    (∀ τ : PwlGridAlignment 2 2 (2 + 2),
      (asyncConstVerifyTimeM (by omega) (by omega) sampleMeshA sampleMeshB 1 τ).ret = false) := by
  have hle : asyncConstFrechetDist sampleMeshA sampleMeshB ≤ 2 := by
    refine (asyncConstFrechetDist_le sampleMeshA sampleMeshB
      ⟨MonoHomeomorph.refl 2, MonoHomeomorph.refl 2⟩).trans ?_
    have h1 : matchingCost sampleMeshA sampleMeshB
        (fun x => ((MonoHomeomorph.refl 2).apply x.1, (MonoHomeomorph.refl 2).apply x.2)) ≤
        identityFrechetDist sampleMeshA sampleMeshB := by
      have hid_eq : identityFrechetDist sampleMeshA sampleMeshB = 2 :=
        nonvacuity_syncConst_and_syncDyn.1
      rw [hid_eq]
      refine (matchingCost_le_iff sampleMeshA sampleMeshB
        (((MonoHomeomorph.refl 2).continuous_apply.comp continuous_fst).prodMk
          ((MonoHomeomorph.refl 2).continuous_apply.comp continuous_snd))).mpr fun ⟨p, t⟩ => ?_
      simp only [Function.comp_apply, MonoHomeomorph.refl_apply]
      have := (identityFrechetDist_le_iff sampleMeshA sampleMeshB).mp le_rfl p t
      linarith
    exact h1.trans nonvacuity_syncConst_and_syncDyn.1.le
  have hge : 2 ≤ asyncConstFrechetDist sampleMeshA sampleMeshB := by
    refine le_asyncConstFrechetDist ⟨⟨MonoHomeomorph.refl 2, MonoHomeomorph.refl 2⟩⟩
      sampleMeshA sampleMeshB fun μ => ?_
    have hpt := norm_sub_le_matchingCost sampleMeshA sampleMeshB
      ((μ.pos.continuous_apply.comp continuous_fst).prodMk
        (μ.time.continuous_apply.comp continuous_snd))
      (paramZero 2, paramZero 2)
    simp only [Function.comp_apply, μ.pos.map_zero, μ.time.map_zero, paramZero_val] at hpt
    have hA0 : sampleMeshA.eval 0 0 = 0 := by
      simpa [sampleMeshA] using sampleMeshA.eval_grid 0 0
    have hB0 : sampleMeshB.eval 0 0 = 2 := by
      simpa [sampleMeshB] using sampleMeshB.eval_grid 0 0
    rw [hA0, hB0, Real.norm_eq_abs] at hpt
    norm_num at hpt; exact hpt
  refine ⟨(thm_NP_iff (by omega) (by omega) (by omega) (by omega)
    sampleMeshA sampleMeshB 2).mp hle, fun τ => ?_⟩
  by_contra hne
  have hret := Bool.eq_true_of_not_eq_false hne
  have hle1 := (thm_NP_iff (by omega) (by omega) (by omega) (by omega)
    sampleMeshA sampleMeshB 1).mpr ⟨τ, hret⟩
  linarith

/-- Joint non-vacuity witness for Section 4.5 (`ParetoQueries`): on a non-constant `3 × 3` matrix
`M(r, c) = r + 2 * c`, `ParetoGrid.buildTimeM` builds a valid structure and `ParetoGrid.queryTimeM`
returns a nonempty Pareto frontier dominating every cell `(x, y)` with `M y x ≤ 3`. -/
theorem nonvacuity_paretoGrid :
    let M : ℕ → ℕ → ℕ := fun r c => r + 2 * c
    let G := (ParetoGrid.buildTimeM (n := 3) (m := 3) (by omega) M).ret
    let F := (ParetoGrid.queryTimeM G 3 0 2 0 2).ret
    ParetoGrid.Valid M G ∧
    (∀ x y, x ≤ 2 → y ≤ 2 → M y x ≤ 3 → ∃ p ∈ F, p.1 ≤ x ∧ p.2 ≤ y) ∧
    F ≠ [] := by
  intro M G F
  have hbuild := ParetoGrid.buildTimeM_spec (n := 3) (m := 3) (by omega) M
  have hq := ParetoGrid.queryTimeM_spec hbuild.1 3 0 2 0 2
  have hdom : ∀ x y, x ≤ 2 → y ≤ 2 → M y x ≤ 3 → ∃ p ∈ F, p.1 ≤ x ∧ p.2 ≤ y :=
    fun x y hx hy hM =>
      hq.2.1 x y (Nat.zero_le x) hx (by omega) (Nat.zero_le y) hy (by omega) hM
  obtain ⟨p, hp, _, _⟩ := hdom 1 1 (by omega) (by omega) (by dsimp [M]; omega)
  exact ⟨hbuild.1, hdom, List.ne_nil_of_mem hp⟩

/-! ### Non-Degenerate SAT / UNSAT 3-CNF Witnesses for Section 5 & Section 5.1 -/

/-- A concrete nonempty satisfiable 3-CNF formula `(X₀ ∨ ¬X₁ ∨ X₂)`. -/
def sampleSat3CNF : CNF ℕ :=
  [[(0, true), (1, false), (2, true)]]

/-- A concrete nonempty unsatisfiable 3-CNF formula `(X₀ ∨ X₀ ∨ X₀) ∧ (¬X₀ ∨ ¬X₀ ∨ ¬X₀)`. -/
def sampleUnsat3CNF : CNF ℕ :=
  [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]

private theorem sampleSat3CNF_valid :
    sampleSat3CNF ≠ [] ∧ (∀ c ∈ sampleSat3CNF, c.length = 3) ∧ sampleSat3CNF.Satisfiable := by
  refine ⟨by simp [sampleSat3CNF], by simp [sampleSat3CNF], ⟨fun _ => true, ?_⟩⟩
  simp [sampleSat3CNF, CNF.eval, Clause.eval, Literal.eval]

private theorem sampleUnsat3CNF_valid :
    sampleUnsat3CNF ≠ [] ∧ (∀ c ∈ sampleUnsat3CNF, c.length = 3) ∧
      ¬sampleUnsat3CNF.Satisfiable := by
  refine ⟨by simp [sampleUnsat3CNF], by simp [sampleUnsat3CNF], ?_⟩
  rintro ⟨σ, hσ⟩
  simp [sampleUnsat3CNF, CNF.eval, Clause.eval, Literal.eval] at hσ

/-- Joint non-vacuity witness for Section 5 (`lem:thm:fd2`, `lem:thm:fd3`, `thm:fdApx`):
`sampleSat3CNF` maps into both `asyncConstGap15.yes` and `asyncDynGap15.yes` (`≤ 2`), while
`sampleUnsat3CNF` maps into both `asyncConstGap15.no` and `asyncDynGap15.no` (`≥ 3`). -/
theorem nonvacuity_hardness1D :
    asyncConstFrechetDist (hardMesh1DA sampleSat3CNF) (hardMesh1DB sampleSat3CNF) ≤ 2 ∧
    asyncDynFrechetDist (hardMesh1DA sampleSat3CNF) (hardMesh1DB sampleSat3CNF) ≤ 2 ∧
    3 ≤ asyncDynFrechetDist (hardMesh1DA sampleUnsat3CNF) (hardMesh1DB sampleUnsat3CNF) ∧
    3 ≤ asyncConstFrechetDist (hardMesh1DA sampleUnsat3CNF) (hardMesh1DB sampleUnsat3CNF) ∧
    reduce1D sampleSat3CNF ∈ asyncConstGap15.yes ∧
    reduce1D sampleUnsat3CNF ∈ asyncConstGap15.no ∧
    reduce1D sampleSat3CNF ∈ asyncDynGap15.yes ∧
    reduce1D sampleUnsat3CNF ∈ asyncDynGap15.no := by
  obtain ⟨hsne, hs3, hssat⟩ := sampleSat3CNF_valid
  obtain ⟨hune, hu3, huunsat⟩ := sampleUnsat3CNF_valid
  have h1 := lem_fd2_asyncConst sampleSat3CNF hsne hs3 hssat
  have h2 := lem_fd2_asyncDyn sampleSat3CNF hsne hs3 hssat
  have h3 := lem_fd3_asyncDyn sampleUnsat3CNF hune hu3 huunsat
  have h4 := lem_fd3_asyncConst sampleUnsat3CNF hune hu3 huunsat
  have hrS : reduce1D sampleSat3CNF = (gridA1D sampleSat3CNF, gridB1D sampleSat3CNF) :=
    reduce1D_of_nonempty (by decide) (by decide)
  have hrU : reduce1D sampleUnsat3CNF = (gridA1D sampleUnsat3CNF, gridB1D sampleUnsat3CNF) :=
    reduce1D_of_nonempty (by decide) (by decide)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [mem_yes_asyncConstGap15, hrS, meshPairAsyncConstDist_grid1D]; exact h1
  · rw [mem_no_asyncConstGap15, hrU, meshPairAsyncConstDist_grid1D]; exact h4
  · rw [mem_yes_asyncDynGap15, hrS, meshPairAsyncDynDist_grid1D]; exact h2
  · rw [mem_no_asyncDynGap15, hrU, meshPairAsyncDynDist_grid1D]; exact h3

/-- Joint non-vacuity witness for Section 5.1 (`thm:fdOrient`): `sampleSat3CNF` has 2D
orientation-preserving Fréchet distance `≤ 2` (`∈ orientGap15.yes`), while `sampleUnsat3CNF` has
distance `≥ 3` (`∈ orientGap15.no`). -/
theorem nonvacuity_hardness2D :
    orientPreservingFrechetDist (hardMesh2DA sampleSat3CNF) (hardMesh2DB sampleSat3CNF) ≤ 2 ∧
    3 ≤ orientPreservingFrechetDist (hardMesh2DA sampleUnsat3CNF)
      (hardMesh2DB sampleUnsat3CNF) := by
  obtain ⟨hsne, hs3, hssat⟩ := sampleSat3CNF_valid
  obtain ⟨hune, hu3, huunsat⟩ := sampleUnsat3CNF_valid
  exact ⟨lem_fdOrient_sat sampleSat3CNF hsne hs3 hssat,
    lem_fdOrient_unsat sampleUnsat3CNF hune hu3 huunsat⟩

end Papers.arxiv_1507_03819
