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

public import Papers.arxiv_1507_03819.HardnessGadget
public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of 1.5-Approximation for 1D Moving Curves (`thm:fd3`, `thm:fd2`, `thm:fdApx`)

This module formalizes Lemmas 8–9 (`thm:fd3`, `thm:fd2`, `main.tex:665–684`) and Theorem 10
(`thm:fdApx`, `main.tex:686–691`) of Buchin–Ophelders–Speckmann (`arXiv:1507.03819`), proving that
approximating `asyncConstFrechetDist` or `asyncDynFrechetDist` for 1D moving curves within factor
`1.5` (`≤ 2` vs `≥ 3`) is NP-hard via a polynomial-time reduction from `ExactThreeSAT`.

## Main definitions

* `satPosAlign`, `satTimeAlign`: piecewise-linear grid alignments achieving cost `≤ 2` from a
  satisfying assignment (reused by `Hardness2D`).

## Main results

* `lem_fd3_asyncDyn`, `lem_fd3_asyncConst` (**Lemma `thm:fd3`**).
* `lem_fd2_asyncConst`, `lem_fd2_asyncDyn` (**Lemma `thm:fd2`**).
* `computableInPolyTime_reduce1D`: polynomial-time computability of the reduction.
* `thm_fdApx_asyncConst`, `thm_fdApx_asyncDyn`, `thm_fdApx_asyncConst_notMem_PromiseP`,
  `thm_fdApx_asyncDyn_notMem_PromiseP` (**Theorem `thm:fdApx`**).

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 5 (`sec:hardness`), Lemmas 8–9 (`thm:fd3`, `thm:fd2`),
  Theorem 10 (`thm:fdApx`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- **Lemma `thm:fd3` (`main.tex:665–673`), asynchronous dynamic form**: If a nonempty 3-CNF
formula `φ` is unsatisfiable, then `3 ≤ asyncDynFrechetDist (hardMesh1DA φ) (hardMesh1DB φ)`. -/
theorem lem_fd3_asyncDyn (φ : CNF ℕ) (hne : φ ≠ []) (h3 : ∀ c ∈ φ, c.length = 3)
    (hunsat : ¬φ.Satisfiable) :
    3 ≤ asyncDynFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) := by
  let n := φ.distinctVars.length
  let m := φ.length
  have hm : 0 < m := List.length_pos_iff.mpr hne
  have hT1pos : 0 < 4 * m := by omega
  have hT2pos : 0 < 6 * m := by omega
  have hneM : Nonempty (AsyncDynMatching (4 * n + 1) (4 * n + 1) (4 * m) (6 * m)) :=
    ⟨AsyncDynMatching.ofAsyncConst
      ⟨MonoHomeomorph.refl (4 * n + 1), MonoHomeomorph.linear hT1pos hT2pos⟩⟩
  refine le_asyncDynFrechetDist hneM (hardMesh1DA φ) (hardMesh1DB φ) fun μ => ?_
  by_contra hlt; push Not at hlt
  let μO := OrientPreservingMatching.ofAsyncDyn μ
  have hpt : ∀ (p : ParamIcc (4 * n + 1)) (t : ParamIcc (4 * m)),
      |(hardMesh1DA φ).eval p.1 t.1 -
        (hardMesh1DB φ).eval (μO.toHomeomorph (p, t)).1.1 (μO.toHomeomorph (p, t)).2.1| < 3 := by
    intro p t
    have hfun : (fun x => (μ.posFamily.pos x.1 x.2, μ.time.apply x.2)) =
        (⇑μO.toHomeomorph) := funext fun x => (OrientPreservingMatching.ofAsyncDyn_apply μ x).symm
    have hle := norm_sub_le_matchingCost (hardMesh1DA φ) (hardMesh1DB φ)
      (hfun ▸ μO.toHomeomorph.continuous) (p, t)
    rw [hfun] at hle
    have hlt' : matchingCost (hardMesh1DA φ) (hardMesh1DB φ) (⇑μO.toHomeomorph) < 3 := by
      rwa [hfun] at hlt
    have hpt_eq := OrientPreservingMatching.ofAsyncDyn_apply μ (p, t)
    have h1 : (μO.toHomeomorph (p, t)).1 = μ.posFamily.pos p t := congrArg Prod.fst hpt_eq
    have h2 : (μO.toHomeomorph (p, t)).2 = μ.time.apply t := congrArg Prod.snd hpt_eq
    rw [h1, h2]
    simpa only [Real.norm_eq_abs] using lt_of_le_of_lt hle hlt'
  -- Step 1: Variable band lock gives a global truth assignment `σ : ℕ → Bool`!
  obtain ⟨σ, hσ⟩ := orient_var_band_lock φ hne μO hpt
  -- Step 2: Left-edge (`p = 0`) interleaving locks `τ(4c + 2) ∈ (6c, 6c + 6)` for every clause `c`!
  obtain ⟨hcovT, hordT, hleftT, hrightT⟩ := hardMesh1DB_left_sublevel_six φ hm
  let tBase : Fin (m + 1) → ParamIcc (4 * m) := fun c =>
    ⟨((4 * c.1 : ℕ) : ℝ), Nat.cast_nonneg _, by exact_mod_cast (show 4 * c.1 ≤ 4 * m by omega)⟩
  let tPeak : Fin m → ParamIcc (4 * m) := fun c =>
    ⟨((4 * c.1 + 2 : ℕ) : ℝ), Nat.cast_nonneg _,
      by exact_mod_cast (show 4 * c.1 + 2 ≤ 4 * m by omega)⟩
  let aT : Fin (m + 1) → ℝ := fun c => (μO.toHomeomorph (paramZero (4 * n + 1), tBase c)).2.1
  let bT : Fin m → ℝ := fun c => (μO.toHomeomorph (paramZero (4 * n + 1), tPeak c)).2.1
  have hgaT : ∀ c : Fin (m + 1), (hardMesh1DB φ).eval 0 (aT c) < 6 := fun c => by
    have h := hpt (paramZero (4 * n + 1)) (tBase c)
    rw [μO.map_left, paramZero_val] at h
    have hA3 : (hardMesh1DA φ).eval 0 ((4 * c.1 : ℕ) : ℝ) = 3 := by
      simpa [height1DA_zero, Nat.mul_mod_right] using
        hardMesh1DA_eval_grid φ 0 ⟨4 * c.1, by omega⟩
    dsimp only [tBase, aT] at h ⊢
    rw [hA3] at h
    linarith [(abs_lt.mp h).1]
  have hgbT : ∀ c : Fin m, 6 < (hardMesh1DB φ).eval 0 (bT c) := fun c => by
    have h := hpt (paramZero (4 * n + 1)) (tPeak c)
    rw [μO.map_left, paramZero_val] at h
    have hA9 : (hardMesh1DA φ).eval 0 ((4 * c.1 + 2 : ℕ) : ℝ) = 9 := by
      have hm4 : (4 * c.1 + 2) % 4 ≠ 0 := by omega
      simpa [height1DA_zero, hm4] using
        hardMesh1DA_eval_grid φ 0 ⟨4 * c.1 + 2, by omega⟩
    dsimp only [tPeak, bT] at h ⊢
    rw [hA9] at h
    linarith [(abs_lt.mp h).2]
  have habT : ∀ c : Fin m, aT c.castSucc < bT c ∧ bT c < aT c.succ := fun c =>
    ⟨μO.strictMono_left (show (tBase c.castSucc).1 < (tPeak c).1 by
        dsimp only [tBase, tPeak, Fin.val_castSucc]
        exact_mod_cast (show 4 * c.1 < 4 * c.1 + 2 by omega)),
     μO.strictMono_left (show (tPeak c).1 < (tBase c.succ).1 by
        dsimp only [tBase, tPeak, Fin.val_succ]
        exact_mod_cast (show 4 * c.1 + 2 < 4 * (c.1 + 1) by omega))⟩
  have hsepT : ∀ c₁ c₂ : Fin (m + 1), c₁ < c₂ →
      ∀ x ∈ Set.Ioo ((6 * c₁.1 : ℝ) - 1) ((6 * c₁.1 : ℝ) + 1),
      ∀ y ∈ Set.Ioo ((6 * c₂.1 : ℝ) - 1) ((6 * c₂.1 : ℝ) + 1), x < y := by
    intro c₁ c₂ hc x hx y hy
    have hle : (6 * c₁.1 : ℝ) + 1 ≤ (6 * c₂.1 : ℝ) - 1 := by
      have : (c₁.1 : ℝ) + 1 ≤ (c₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hc
      linarith
    linarith [hx.2, hy.1]
  have haT_in := interleave_blocks hcovT hsepT hordT
    (fun c => (μO.toHomeomorph (paramZero (4 * n + 1), tBase c)).2.2)
    hgaT (fun c => (hgbT c).le) habT
  -- Step 3: Derive `φ.eval σ = true`, contradicting `hunsat`!
  apply hunsat
  refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun cl hcl => ?_⟩
  obtain ⟨cIdx, hcIdx, rfl⟩ := List.getElem_of_mem hcl
  let cf : Fin m := ⟨cIdx, hcIdx⟩
  have hb_lo : (6 * cIdx : ℝ) < bT cf :=
    hleftT cf.castSucc (aT cf.castSucc) (bT cf) (haT_in cf.castSucc) (hgaT cf.castSucc)
      (habT cf).1 (hgbT cf).le
  have hb_hi : bT cf < (6 * (cIdx + 1) : ℝ) := by
    have h := hrightT cf.succ (aT cf.succ) (bT cf) (haT_in cf.succ) (hgaT cf.succ)
      (habT cf).2 (hgbT cf).le
    simpa [cf, Fin.val_succ] using h
  -- Pick disjunct `r ∈ {0, 1, 2}` such that `bT cf ∈ [6c + 2r, 6c + 2r + 2]`
  have hr_ex : ∃ r : ℕ, r < 3 ∧ ((6 * cIdx + 2 * r : ℕ) : ℝ) ≤ bT cf ∧
      bT cf ≤ ((6 * cIdx + 2 * r + 2 : ℕ) : ℝ) := by
    by_cases h1 : bT cf ≤ ((6 * cIdx + 2 : ℕ) : ℝ)
    · exact ⟨0, by omega, by push_cast; linarith, by simpa using h1⟩
    · by_cases h2 : bT cf ≤ ((6 * cIdx + 4 : ℕ) : ℝ)
      · exact ⟨1, by omega, by push_cast at h1 ⊢; linarith, by push_cast at h2 ⊢; linarith⟩
      · exact ⟨2, by omega, by push_cast at h2 ⊢; linarith, by push_cast; linarith⟩
  obtain ⟨r, hr, hbr0, hbr1⟩ := hr_ex
  have hcl_len : φ[cIdx].length = 3 := h3 φ[cIdx] (List.getElem_mem hcIdx)
  let lit := φ[cIdx][r]'(by omega)
  have hlit_mem : lit ∈ φ[cIdx] := List.getElem_mem (by omega)
  have hv_mem : lit.1 ∈ φ.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[cIdx], List.getElem_mem hcIdx, lit.2, hlit_mem⟩)
  obtain ⟨iIdx, hiIdx, hvi⟩ := List.getElem_of_mem hv_mem
  have hlit_eq : (φ.getD cIdx []).getD r (0, false) = (φ.distinctVars.getD iIdx 0, lit.2) := by
    have hcget : φ.getD cIdx [] = φ[cIdx] := by simp [List.getD_eq_getElem?_getD, hcIdx]
    have hrget : φ[cIdx].getD r (0, false) = lit := by
      simp [List.getD_eq_getElem?_getD, show r < φ[cIdx].length by omega, lit]
    have hvget : φ.distinctVars.getD iIdx 0 = lit.1 := by
      simp [List.getD_eq_getElem?_getD, hiIdx, hvi]
    rw [hcget, hrget, hvget]
  rw [Clause.eval_eq_true_iff]
  refine ⟨lit, hlit_mem, ?_⟩
  -- Show `σ lit.1 = lit.2`; otherwise the forbidden ridge gives `B ≤ 5` vs `A = 9`, contradiction!
  by_contra hne_pol
  let iFin : Fin n := ⟨iIdx, hiIdx⟩
  let pX : ParamIcc (4 * n + 1) :=
    ⟨((4 * iIdx + 3 : ℕ) : ℝ), Nat.cast_nonneg _,
      by exact_mod_cast (show 4 * iIdx + 3 ≤ 4 * n + 1 by omega)⟩
  have hband := hσ iFin (tPeak cf)
  dsimp only [iFin] at hband
  have hvget : φ.distinctVars.getD iIdx 0 = lit.1 := by
    simp [List.getD_eq_getElem?_getD, hiIdx, hvi]
  rw [hvget] at hband
  have htime_eq : (μO.toHomeomorph (pX, tPeak cf)).2.1 = bT cf := by
    dsimp only [bT, μO]
    rw [OrientPreservingMatching.ofAsyncDyn_apply, OrientPreservingMatching.ofAsyncDyn_apply]
  have hq_in : if lit.2 then
        (μO.toHomeomorph (pX, tPeak cf)).1.1 ∈
          Set.Icc ((4 * iIdx + 1 : ℕ) : ℝ) ((4 * iIdx + 3 : ℕ) : ℝ)
      else
        (μO.toHomeomorph (pX, tPeak cf)).1.1 ∈
          Set.Icc ((4 * iIdx + 3 : ℕ) : ℝ) ((4 * iIdx + 5 : ℕ) : ℝ) := by
    cases hpol : lit.2
    · have hst : σ lit.1 = true := by cases hs : σ lit.1 <;> simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hst] at hband; simp only [↓reduceIte] at hband
      exact ⟨hband.1.le, hband.2.le⟩
    · have hsf : σ lit.1 = false := by cases hs : σ lit.1 <;> simp_all
      simp only [↓reduceIte]
      rw [hsf] at hband; simp only [Bool.false_eq_true, ↓reduceIte] at hband
      exact ⟨hband.1.le, hband.2.le⟩
  have hBle5 := hardMesh1DB_forbid_le_five φ hiIdx hcIdx hr hlit_eq
    (ht0 := htime_eq ▸ hbr0) (ht1 := htime_eq ▸ hbr1) hq_in
  have hA9 : (hardMesh1DA φ).eval pX.1 (tPeak cf).1 = 9 := by
    have h := hardMesh1DA_eval_grid φ ⟨4 * iIdx + 3, by omega⟩ ⟨4 * cIdx + 2, by omega⟩
    have hne0 : 4 * iIdx + 3 ≠ 0 := by omega
    have hmodp : (4 * iIdx + 3 - 1) % 4 = 2 := by omega
    have hmodt : (4 * cIdx + 2) % 4 = 2 := by omega
    simpa [pX, tPeak, cf, height1DA_ridge hne0 hmodp, hmodt] using h
  have hdist := hpt pX (tPeak cf)
  rw [hA9] at hdist
  linarith [(abs_lt.mp hdist).2]

/-- **Lemma `thm:fd3` (`main.tex:665–673`), asynchronous constant form**: If a nonempty 3-CNF
formula `φ` is unsatisfiable, then `3 ≤ asyncConstFrechetDist (hardMesh1DA φ) (hardMesh1DB φ)`. -/
theorem lem_fd3_asyncConst (φ : CNF ℕ) (hne : φ ≠ []) (h3 : ∀ c ∈ φ, c.length = 3)
    (hunsat : ¬φ.Satisfiable) :
    3 ≤ asyncConstFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) := by
  have hm : 0 < φ.length := List.length_pos_iff.mpr hne
  have hneM : Nonempty (AsyncConstMatching (4 * φ.distinctVars.length + 1)
      (4 * φ.distinctVars.length + 1) (4 * φ.length) (6 * φ.length)) :=
    ⟨⟨MonoHomeomorph.refl _, MonoHomeomorph.linear (by omega) (by omega)⟩⟩
  exact (lem_fd3_asyncDyn φ hne h3 hunsat).trans (asyncDynFrechetDist_le_asyncConst hneM _ _)

/-! ### Lemma `thm:fd2`: Satisfiable 3-CNF Implies Fréchet Distance `≤ 2` -/

private def posStepSlow : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 3 | _ => 4

private def posStepFast : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 4 | _ => 4

private def timeStepU : ℕ → ℕ → ℕ
  | 0, s => match s with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | _ => 3
  | 1, s => match s with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | _ => 3
  | _, s => match s with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 2 | _ => 3

private def timeStepV : ℕ → ℕ → ℕ
  | 0, s => match s with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | _ => 5
  | 1, s => match s with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 4 | _ => 5
  | _, s => match s with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 5 | _ => 5

/-- Piecewise-linear grid positional alignment `PwlGridAlignment (4n + 1) (4n + 1) (6n + 1)`
induced by a truth assignment `σ : ℕ → Bool` (reused in `Hardness2D`!). -/
def satPosAlign (φ : CNF ℕ) (σ : ℕ → Bool) :
    PwlGridAlignment (4 * φ.distinctVars.length + 1) (4 * φ.distinctVars.length + 1)
      (6 * φ.distinctVars.length + 1) := by
  let n := φ.distinctVars.length
  let pf : ℕ → ℕ := fun k =>
    if k = 0 then 0
    else
      let i := (k - 1) / 6
      let s := (k - 1) % 6
      4 * i + if σ (φ.distinctVars.getD i 0) then posStepSlow s else posStepFast s
  let qf : ℕ → ℕ := fun k =>
    if k = 0 then 0
    else
      let i := (k - 1) / 6
      let s := (k - 1) % 6
      4 * i + if σ (φ.distinctVars.getD i 0) then posStepFast s else posStepSlow s
  have hstep_p : ∀ k : ℕ, pf k ≤ pf (k + 1) ∧ pf (k + 1) ≤ pf k + 1 := by
    intro k
    cases k with
    | zero =>
      dsimp only [pf]
      simp only [↓reduceIte, one_ne_zero, Nat.sub_self,
        Nat.zero_div, Nat.zero_mod, mul_zero, zero_add, posStepSlow, posStepFast, ite_self]
      omega
    | succ k' =>
      dsimp only [pf]
      have hne1 : k' + 1 ≠ 0 := by omega
      have hne2 : k' + 1 + 1 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte, Nat.add_sub_cancel]
      have hm : k' % 6 < 6 := Nat.mod_lt k' (by omega)
      interval_cases h : k' % 6
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 1 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 2 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 3 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 4 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 5 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 + 1 := by omega
        have h2 : (k' + 1) % 6 = 0 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
  have hstep_q : ∀ k : ℕ, qf k ≤ qf (k + 1) ∧ qf (k + 1) ≤ qf k + 1 := by
    intro k
    cases k with
    | zero =>
      dsimp only [qf]
      simp only [↓reduceIte, one_ne_zero, Nat.sub_self,
        Nat.zero_div, Nat.zero_mod, mul_zero, zero_add, posStepSlow, posStepFast, ite_self]
      omega
    | succ k' =>
      dsimp only [qf]
      have hne1 : k' + 1 ≠ 0 := by omega
      have hne2 : k' + 1 + 1 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte, Nat.add_sub_cancel]
      have hm : k' % 6 < 6 := Nat.mod_lt k' (by omega)
      interval_cases h : k' % 6
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 1 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 2 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 3 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 4 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 := by omega
        have h2 : (k' + 1) % 6 = 5 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
      · have h1 : (k' + 1) / 6 = k' / 6 + 1 := by omega
        have h2 : (k' + 1) % 6 = 0 := by omega
        rw [h1, h2]; simp only [posStepSlow, posStepFast]; split_ifs <;> omega
  have hpf_mono : Monotone pf := monotone_nat_of_le_succ fun k => (hstep_p k).1
  have hqf_mono : Monotone qf := monotone_nat_of_le_succ fun k => (hstep_q k).1
  have hpf_last : pf (6 * n + 1) = 4 * n + 1 := by
    dsimp only [pf]
    simp [posStepSlow, posStepFast]
  have hqf_last : qf (6 * n + 1) = 4 * n + 1 := by
    dsimp only [qf]
    simp [posStepSlow, posStepFast]
  exact
    { fst := fun k => (pf k.1 : ℝ)
      snd := fun k => (qf k.1 : ℝ)
      fst_zero := by simp [pf]
      snd_zero := by simp [qf]
      fst_last := by dsimp only; rw [hpf_last]
      snd_last := by dsimp only; rw [hqf_last]
      mono_fst := fun a b hab => Nat.cast_le.mpr (hpf_mono hab)
      mono_snd := fun a b hab => Nat.cast_le.mpr (hqf_mono hab)
      cell_fst := fun k => by
        have hle := hpf_mono (Nat.le_of_lt_succ (show k.1 + 1 < 6 * n + 1 + 1 by omega))
        rw [hpf_last] at hle
        rcases eq_or_lt_of_le (hstep_p k.1).1 with heq | hlt
        · by_cases htop : pf k.1 = 4 * n + 1
          · refine ⟨4 * n, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; rw [htop]; constructor <;> (push_cast; linarith)
            · dsimp only [Fin.val_succ]; rw [← heq, htop]; constructor <;> (push_cast; linarith)
          · refine ⟨pf k.1, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
            · dsimp only [Fin.val_succ]; rw [← heq]; exact ⟨le_rfl, by linarith⟩
        · refine ⟨pf k.1, by omega, ?_, ?_⟩
          · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
          · have h1 : pf (k.1 + 1) = pf k.1 + 1 := by have := (hstep_p k.1).2; omega
            dsimp only [Fin.val_succ]; rw [h1]; constructor <;> (push_cast; linarith)
      cell_snd := fun k => by
        have hle := hqf_mono (Nat.le_of_lt_succ (show k.1 + 1 < 6 * n + 1 + 1 by omega))
        rw [hqf_last] at hle
        rcases eq_or_lt_of_le (hstep_q k.1).1 with heq | hlt
        · by_cases htop : qf k.1 = 4 * n + 1
          · refine ⟨4 * n, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; rw [htop]; constructor <;> (push_cast; linarith)
            · dsimp only [Fin.val_succ]; rw [← heq, htop]; constructor <;> (push_cast; linarith)
          · refine ⟨qf k.1, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
            · dsimp only [Fin.val_succ]; rw [← heq]; exact ⟨le_rfl, by linarith⟩
        · refine ⟨qf k.1, by omega, ?_, ?_⟩
          · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
          · have h1 : qf (k.1 + 1) = qf k.1 + 1 := by have := (hstep_q k.1).2; omega
            dsimp only [Fin.val_succ]; rw [h1]; constructor <;> (push_cast; linarith) }

/-- Piecewise-linear grid temporal alignment `PwlGridAlignment (4m) (6m) (8m)` induced by a choice
of satisfying disjunct index `choice : ℕ → ℕ` (`choice c < 3`) for each clause `c < m` (reused in
`Hardness2D`!). For each clause `c`, the 8 segments traverse:
`(4c, 6c) → (4c+1, 6c+1) → [pause at 4c+1 to 6c+2r+1] → (4c+2, 6c+2r+1) → (4c+3, 6c+2r+1) →
[pause at 4c+3 to 6c+5] → (4c+4, 6c+6)`! -/
def satTimeAlign (m : ℕ) (hm : 0 < m) (choice : ℕ → ℕ) (hchoice : ∀ c, choice c < 3) :
    PwlGridAlignment (4 * m) (6 * m) (8 * m) := by
  let tf : ℕ → ℕ := fun k => 4 * (k / 8) + timeStepU (choice (k / 8)) (k % 8)
  let sf : ℕ → ℕ := fun k => 6 * (k / 8) + timeStepV (choice (k / 8)) (k % 8)
  have hstep_t : ∀ k : ℕ, tf k ≤ tf (k + 1) ∧ tf (k + 1) ≤ tf k + 1 := by
    intro k
    dsimp only [tf]
    have hr := hchoice (k / 8)
    have hms : k % 8 < 8 := Nat.mod_lt k (by omega)
    by_cases h7 : k % 8 = 7
    · have h1 : (k + 1) / 8 = k / 8 + 1 := by omega
      have h2 : (k + 1) % 8 = 0 := by omega
      have hr2 := hchoice (k / 8 + 1)
      rw [h7, h1, h2]
      interval_cases choice (k / 8) <;> interval_cases choice (k / 8 + 1) <;>
        (simp only [timeStepU]; omega)
    · have h1 : (k + 1) / 8 = k / 8 := by omega
      have h2 : (k + 1) % 8 = k % 8 + 1 := by omega
      rw [h1, h2]
      interval_cases choice (k / 8) <;> interval_cases h : k % 8 <;>
        (try omega) <;> (simp only [timeStepU]; omega)
  have hstep_s : ∀ k : ℕ, sf k ≤ sf (k + 1) ∧ sf (k + 1) ≤ sf k + 1 := by
    intro k
    dsimp only [sf]
    have hr := hchoice (k / 8)
    have hms : k % 8 < 8 := Nat.mod_lt k (by omega)
    by_cases h7 : k % 8 = 7
    · have h1 : (k + 1) / 8 = k / 8 + 1 := by omega
      have h2 : (k + 1) % 8 = 0 := by omega
      have hr2 := hchoice (k / 8 + 1)
      rw [h7, h1, h2]
      interval_cases choice (k / 8) <;> interval_cases choice (k / 8 + 1) <;>
        (simp only [timeStepV]; omega)
    · have h1 : (k + 1) / 8 = k / 8 := by omega
      have h2 : (k + 1) % 8 = k % 8 + 1 := by omega
      rw [h1, h2]
      interval_cases choice (k / 8) <;> interval_cases h : k % 8 <;>
        (try omega) <;> (simp only [timeStepV]; omega)
  have htf_mono : Monotone tf := monotone_nat_of_le_succ fun k => (hstep_t k).1
  have hsf_mono : Monotone sf := monotone_nat_of_le_succ fun k => (hstep_s k).1
  have htf_0 : tf 0 = 0 := by
    dsimp only [tf]; have := hchoice 0; interval_cases choice 0 <;> simp [timeStepU]
  have hsf_0 : sf 0 = 0 := by
    dsimp only [sf]; have := hchoice 0; interval_cases choice 0 <;> simp [timeStepV]
  have htf_last : tf (8 * m) = 4 * m := by
    dsimp only [tf]
    have h1 : 8 * m / 8 = m := by omega
    have h2 : 8 * m % 8 = 0 := by omega
    rw [h1, h2]; have := hchoice m; interval_cases choice m <;> simp [timeStepU]
  have hsf_last : sf (8 * m) = 6 * m := by
    dsimp only [sf]
    have h1 : 8 * m / 8 = m := by omega
    have h2 : 8 * m % 8 = 0 := by omega
    rw [h1, h2]; have := hchoice m; interval_cases choice m <;> simp [timeStepV]
  exact
    { fst := fun k => (tf k.1 : ℝ)
      snd := fun k => (sf k.1 : ℝ)
      fst_zero := by rw [Fin.val_zero, htf_0]; exact Nat.cast_zero
      snd_zero := by rw [Fin.val_zero, hsf_0]; exact Nat.cast_zero
      fst_last := by dsimp only; rw [htf_last]
      snd_last := by dsimp only; rw [hsf_last]
      mono_fst := fun a b hab => Nat.cast_le.mpr (htf_mono hab)
      mono_snd := fun a b hab => Nat.cast_le.mpr (hsf_mono hab)
      cell_fst := fun k => by
        have hle := htf_mono (Nat.le_of_lt_succ (show k.1 + 1 < 8 * m + 1 by omega))
        rw [htf_last] at hle
        rcases eq_or_lt_of_le (hstep_t k.1).1 with heq | hlt
        · by_cases htop : tf k.1 = 4 * m
          · refine ⟨4 * m - 1, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; rw [htop]
              have hc : ((4 * m - 1 : ℕ) : ℝ) + 1 = ((4 * m : ℕ) : ℝ) := by
                rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
              exact ⟨by linarith, by linarith⟩
            · dsimp only [Fin.val_succ]; rw [← heq, htop]
              have hc : ((4 * m - 1 : ℕ) : ℝ) + 1 = ((4 * m : ℕ) : ℝ) := by
                rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
              exact ⟨by linarith, by linarith⟩
          · refine ⟨tf k.1, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
            · dsimp only [Fin.val_succ]; rw [← heq]; exact ⟨le_rfl, by linarith⟩
        · refine ⟨tf k.1, by omega, ?_, ?_⟩
          · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
          · have h1 : tf (k.1 + 1) = tf k.1 + 1 := by have := (hstep_t k.1).2; omega
            dsimp only [Fin.val_succ]; rw [h1]; constructor <;> (push_cast; linarith)
      cell_snd := fun k => by
        have hle := hsf_mono (Nat.le_of_lt_succ (show k.1 + 1 < 8 * m + 1 by omega))
        rw [hsf_last] at hle
        rcases eq_or_lt_of_le (hstep_s k.1).1 with heq | hlt
        · by_cases htop : sf k.1 = 6 * m
          · refine ⟨6 * m - 1, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; rw [htop]
              have hc : ((6 * m - 1 : ℕ) : ℝ) + 1 = ((6 * m : ℕ) : ℝ) := by
                rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
              exact ⟨by linarith, by linarith⟩
            · dsimp only [Fin.val_succ]; rw [← heq, htop]
              have hc : ((6 * m - 1 : ℕ) : ℝ) + 1 = ((6 * m : ℕ) : ℝ) := by
                rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
              exact ⟨by linarith, by linarith⟩
          · refine ⟨sf k.1, by omega, ?_, ?_⟩
            · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
            · dsimp only [Fin.val_succ]; rw [← heq]; exact ⟨le_rfl, by linarith⟩
        · refine ⟨sf k.1, by omega, ?_, ?_⟩
          · dsimp only [Fin.val_castSucc]; exact ⟨le_rfl, by linarith⟩
          · have h1 : sf (k.1 + 1) = sf k.1 + 1 := by have := (hstep_s k.1).2; omega
            dsimp only [Fin.val_succ]; rw [h1]; constructor <;> (push_cast; linarith) }

/-- Every grid step of `satTimeAlign` lands on integer timestamps `(tA, tB)` preserving clause
boundaries (`tA % 4 = 0 ↔ tB % 6 = 0`), mapping peaks (`tA % 4 = 2`) to the chosen odd disjunct
row (`6c + 2r + 1`), and keeping interior non-peak rows away from `6c` (reused in `Hardness2D`). -/
theorem satTimeAlign_grid (m : ℕ) (hm : 0 < m) (choice : ℕ → ℕ) (hchoice : ∀ c, choice c < 3)
    (l : Fin (8 * m + 1)) :
    ∃ (tA tB : ℕ), tA ≤ 4 * m ∧ tB ≤ 6 * m ∧
      (satTimeAlign m hm choice hchoice).fst l = (tA : ℝ) ∧
      (satTimeAlign m hm choice hchoice).snd l = (tB : ℝ) ∧
      (tA % 4 = 0 ↔ tB % 6 = 0) ∧
      (tA % 4 = 2 → tB % 2 = 1 ∧ tB / 6 < m ∧ (tB % 6) / 2 = choice (tB / 6)) := by
  unfold satTimeAlign; dsimp only
  rcases l with ⟨lv, hlv⟩
  have hr := hchoice (lv / 8)
  have hms : lv % 8 < 8 := Nat.mod_lt lv (by omega)
  refine ⟨_, _, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · interval_cases choice (lv / 8) <;> interval_cases h8 : lv % 8 <;>
      (simp only [timeStepU]; omega)
  · interval_cases choice (lv / 8) <;> interval_cases h8 : lv % 8 <;>
      (simp only [timeStepV]; omega)
  · interval_cases choice (lv / 8) <;> interval_cases h8 : lv % 8 <;>
      (simp only [timeStepU, timeStepV]; omega)
  · intro htA2
    interval_cases hch : choice (lv / 8) <;> interval_cases hlm : lv % 8 <;>
      simp only [timeStepU, timeStepV] at htA2 ⊢ <;> (try omega)
    · exact ⟨by omega, by omega, by
        rw [show (6 * (lv / 8) + 1) / 6 = lv / 8 by omega, hch]; omega⟩
    · exact ⟨by omega, by omega, by
        rw [show (6 * (lv / 8) + 3) / 6 = lv / 8 by omega, hch]; omega⟩
    · exact ⟨by omega, by omega, by
        rw [show (6 * (lv / 8) + 5) / 6 = lv / 8 by omega, hch]; omega⟩

/-- Vertex-level cost bound `≤ 2` of `satPosAlign` and `satTimeAlign` on the 1D meshes
`hardMesh1DA φ` and `hardMesh1DB φ` (also reused in `Hardness2D`!). -/
theorem satAlign_vertex_diff_le_two (φ : CNF ℕ) (hm : 0 < φ.length)
    (σ : ℕ → Bool) (choice : ℕ → ℕ) (hchoice : ∀ c, choice c < 3)
    (hsat : ∀ c < φ.length, Literal.eval σ ((φ.getD c []).getD (choice c) (0, false)) = true)
    (k : Fin (6 * φ.distinctVars.length + 1 + 1)) (l : Fin (8 * φ.length + 1)) :
    let π := satPosAlign φ σ
    let τ := satTimeAlign φ.length hm choice hchoice
    |(hardMesh1DA φ).eval (π.fst k) (τ.fst l) - (hardMesh1DB φ).eval (π.snd k) (τ.snd l)| ≤ 2 := by
  intro π τ
  -- Both `π` and `τ` land on exact integer grid vertices!
  have hpi_nat : ∃ (p q : ℕ), p ≤ 4 * φ.distinctVars.length + 1 ∧
      q ≤ 4 * φ.distinctVars.length + 1 ∧ π.fst k = (p : ℝ) ∧ π.snd k = (q : ℝ) ∧
      ((p = 0 ∧ q = 0) ∨
       (p ≠ 0 ∧ q ≠ 0 ∧ (p - 1) % 4 = 0 ∧ (q - 1) % 4 = 0) ∨
       (p ≠ 0 ∧ q ≠ 0 ∧ ((p - 1) % 4 = 1 ∨ (p - 1) % 4 = 3) ∧
         ((q - 1) % 4 = 1 ∨ (q - 1) % 4 = 2 ∨ (q - 1) % 4 = 3)) ∨
       (p ≠ 0 ∧ q ≠ 0 ∧ (p - 1) % 4 = 2 ∧ (q - 1) / 4 = (p - 1) / 4 ∧
         ((σ (φ.distinctVars.getD ((p - 1) / 4) 0) = true ∧ (q - 1) % 4 = 3) ∨
          (σ (φ.distinctVars.getD ((p - 1) / 4) 0) = false ∧ (q - 1) % 4 = 1)))) := by
    unfold π satPosAlign; dsimp only
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => exact ⟨0, 0, by omega, by omega, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | succ k' =>
      have hne : k' + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      have hm6 : k' % 6 < 6 := Nat.mod_lt k' (by omega)
      by_cases hσv : σ (φ.distinctVars.getD (k' / 6) 0) = true
      · simp only [hσv, ↓reduceIte]
        interval_cases hs : k' % 6
        · refine ⟨4 * (k' / 6) + 1, 4 * (k' / 6) + 1, by omega, by omega,
            by simp [posStepSlow], by simp [posStepFast],
            Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)⟩
        · refine ⟨4 * (k' / 6) + 2, 4 * (k' / 6) + 2, by omega, by omega,
            by simp [posStepSlow], by simp [posStepFast],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩))⟩
        · refine ⟨4 * (k' / 6) + 2, 4 * (k' / 6) + 3, by omega, by omega,
            by simp [posStepSlow], by simp [posStepFast],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega),
              Or.inr (Or.inl (by omega))⟩))⟩
        · refine ⟨4 * (k' / 6) + 2, 4 * (k' / 6) + 4, by omega, by omega,
            by simp [posStepSlow], by simp [posStepFast],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega),
              Or.inr (Or.inr (by omega))⟩))⟩
        · refine ⟨4 * (k' / 6) + 3, 4 * (k' / 6) + 4, by omega, by omega,
            by simp [posStepSlow], by simp [posStepFast],
            Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega,
              Or.inl ⟨by rw [show (4 * (k' / 6) + 3 - 1) / 4 = k' / 6 by omega]; exact hσv,
                by omega⟩⟩))⟩
        · refine ⟨4 * (k' / 6) + 4, 4 * (k' / 6) + 4, by omega, by omega,
            by simp [posStepSlow], by simp [posStepFast],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr (by omega),
              Or.inr (Or.inr (by omega))⟩))⟩
      · have hσf : σ (φ.distinctVars.getD (k' / 6) 0) = false := Bool.eq_false_iff.mpr hσv
        simp only [hσf, Bool.false_eq_true, ↓reduceIte]
        interval_cases hs : k' % 6
        · refine ⟨4 * (k' / 6) + 1, 4 * (k' / 6) + 1, by omega, by omega,
            by simp [posStepFast], by simp [posStepSlow],
            Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)⟩
        · refine ⟨4 * (k' / 6) + 2, 4 * (k' / 6) + 2, by omega, by omega,
            by simp [posStepFast], by simp [posStepSlow],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩))⟩
        · refine ⟨4 * (k' / 6) + 3, 4 * (k' / 6) + 2, by omega, by omega,
            by simp [posStepFast], by simp [posStepSlow],
            Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega,
              Or.inr ⟨by rw [show (4 * (k' / 6) + 3 - 1) / 4 = k' / 6 by omega]; exact hσf,
                by omega⟩⟩))⟩
        · refine ⟨4 * (k' / 6) + 4, 4 * (k' / 6) + 2, by omega, by omega,
            by simp [posStepFast], by simp [posStepSlow],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr (by omega), Or.inl (by omega)⟩))⟩
        · refine ⟨4 * (k' / 6) + 4, 4 * (k' / 6) + 3, by omega, by omega,
            by simp [posStepFast], by simp [posStepSlow],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr (by omega),
              Or.inr (Or.inl (by omega))⟩))⟩
        · refine ⟨4 * (k' / 6) + 4, 4 * (k' / 6) + 4, by omega, by omega,
            by simp [posStepFast], by simp [posStepSlow],
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr (by omega),
              Or.inr (Or.inr (by omega))⟩))⟩
  obtain ⟨tA, tB, htA, htB, htf, hsf, hmod0, hpeak⟩ :=
    satTimeAlign_grid φ.length hm choice hchoice l
  obtain ⟨p, q, hp, hq, hpf, hqf, hpq⟩ := hpi_nat
  rw [hpf, hqf, htf, hsf]
  have hAe : (hardMesh1DA φ).eval (p : ℝ) (tA : ℝ) = (height1DA p tA : ℝ) :=
    hardMesh1DA_eval_grid φ ⟨p, by omega⟩ ⟨tA, by omega⟩
  have hBe : (hardMesh1DB φ).eval (q : ℝ) (tB : ℝ) = (height1DB φ q tB : ℝ) :=
    hardMesh1DB_eval_grid φ ⟨q, by omega⟩ ⟨tB, by omega⟩
  rw [hAe, hBe]
  rcases hpq with ⟨rfl, rfl⟩ | ⟨hp0, hq0, hpm, hqm⟩ | ⟨hp0, hq0, hpm, hqm⟩ |
    ⟨hp0, hq0, hpm, hdiv, hpol⟩
  · -- `p = 0, q = 0`: `height1DA 0 tA = height1DB φ 0 tB`!
    rw [height1DA_zero, height1DB_zero]
    by_cases h0 : tA % 4 = 0
    · have h0' : tB % 6 = 0 := hmod0.mp h0
      simp [h0, h0']
    · have h0' : tB % 6 ≠ 0 := mt hmod0.mpr h0
      simp [h0, h0']
  · -- Valleys: `0 - 0 = 0`!
    rw [height1DA_valley hp0 hpm, height1DB_valley φ hq0 hqm]; norm_num
  · -- Shoulders `5` vs `{3, 5, 7}`: diff `≤ 2`!
    have hA5 : height1DA p tA = 5 := height1DA_shoulder hp0 hpm tA
    have hBbd : 3 ≤ height1DB φ q tB ∧ height1DB φ q tB ≤ 7 :=
      height1DB_band_bounds φ hq0 hqm tB
    rw [hA5, abs_le]; push_cast
    have h1 : (3 : ℝ) ≤ (height1DB φ q tB : ℝ) := by exact_mod_cast hBbd.1
    have h2 : (height1DB φ q tB : ℝ) ≤ 7 := by exact_mod_cast hBbd.2
    constructor <;> linarith
  · -- Ridge `X_i` (`6` or `9`) vs chosen ridge `F_i`/`T_i` (`5` or `7`, and `7` at peaks!)
    by_cases ht2 : tA % 4 = 2
    · obtain ⟨hodd, hclt, hrem⟩ := hpeak ht2
      have hA9 : height1DA p tA = 9 := by rw [height1DA_ridge hp0 hpm]; simp only [ht2, ↓reduceIte]
      have hB7 : height1DB φ q tB = 7 := by
        have hsat_c := hsat (tB / 6) hclt
        rw [Literal.eval_eq_true_iff] at hsat_c
        rcases hpol with ⟨hT, hqm⟩ | ⟨hF, hqm⟩
        · refine height1DB_ridge_peak φ hq0 (by omega) (Or.inr hqm) ?_
          rw [hrem, hdiv, hqm]
          intro heq; rw [heq] at hsat_c; dsimp only at hsat_c
          simp only [show (3 : ℕ) ≠ 1 by omega, decide_false] at hsat_c
          rw [hT] at hsat_c; cases hsat_c
        · refine height1DB_ridge_peak φ hq0 (by omega) (Or.inl hqm) ?_
          rw [hrem, hdiv, hqm]
          intro heq; rw [heq] at hsat_c; dsimp only at hsat_c
          simp only [decide_true] at hsat_c
          rw [hF] at hsat_c; cases hsat_c
      rw [hA9, hB7]; norm_num
    · have hA6 : height1DA p tA = 6 := by rw [height1DA_ridge hp0 hpm]; simp only [ht2, ↓reduceIte]
      have hBbd : 5 ≤ height1DB φ q tB ∧ height1DB φ q tB ≤ 7 :=
        height1DB_ridge_bounds φ hq0 (by rcases hpol with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]) tB
      rw [hA6, abs_le]; push_cast
      have h1 : (5 : ℝ) ≤ (height1DB φ q tB : ℝ) := by exact_mod_cast hBbd.1
      have h2 : (height1DB φ q tB : ℝ) ≤ 7 := by exact_mod_cast hBbd.2
      constructor <;> linarith

/-- **Lemma `thm:fd2` (`main.tex:675–684`), asynchronous constant form**: If a nonempty 3-CNF
formula `φ` is satisfiable, then `asyncConstFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) ≤ 2`. -/
theorem lem_fd2_asyncConst (φ : CNF ℕ) (hne : φ ≠ []) (h3 : ∀ c ∈ φ, c.length = 3)
    (hsat : φ.Satisfiable) :
    asyncConstFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) ≤ 2 := by
  have hm : 0 < φ.length := List.length_pos_iff.mpr hne
  obtain ⟨σ, hσ⟩ := hsat
  have hchoice_ex : ∀ c : ℕ, ∃ r : ℕ, r < 3 ∧
      (c < φ.length → Literal.eval σ ((φ.getD c []).getD r (0, false)) = true) := by
    intro c
    by_cases hc : c < φ.length
    · have hcl : Clause.eval σ φ[c] = true :=
        (CNF.eval_eq_true_iff σ φ).mp hσ φ[c] (List.getElem_mem hc)
      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff σ φ[c]).mp hcl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hlen3 : φ[c].length = 3 := h3 φ[c] (List.getElem_mem hc)
      refine ⟨r, by omega, fun _ => ?_⟩
      have h1 : φ.getD c [] = φ[c] := by simp [List.getD_eq_getElem?_getD, hc]
      have h2 : φ[c].getD r (0, false) = φ[c][r] := by simp [List.getD_eq_getElem?_getD, hr]
      rw [h1, h2, Literal.eval_eq_true_iff]; exact hlev
    · exact ⟨0, by omega, fun h => absurd h hc⟩
  choose choice hchoice_lt hchoice_sat using hchoice_ex
  let π := satPosAlign φ σ
  let τ := satTimeAlign φ.length hm choice hchoice_lt
  have hK : 0 < 6 * φ.distinctVars.length + 1 := by omega
  have hL : 0 < 8 * φ.length := by omega
  refine (asyncConstFrechetDist_le_bimonotone (by omega) (by omega) (by omega) (by omega)
    (hardMesh1DA φ) (hardMesh1DB φ) (π.toBimonotonePath hK) (τ.toBimonotonePath hL)).trans ?_
  rw [bimonotoneAsyncConstCost_pwlGridAlignment hK hL, identityFrechetDist_eq_max_vertices]
  refine Finset.sup'_le _ _ fun ⟨k, l⟩ _ => ?_
  have hkI : (k.1 : ℝ) ∈ Set.Icc (0 : ℝ) ((6 * φ.distinctVars.length + 1 : ℕ) : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.2⟩
  have hlI : (l.1 : ℝ) ∈ Set.Icc (0 : ℝ) ((8 * φ.length : ℕ) : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ l.2⟩
  have hA : ((hardMesh1DA φ).realignFst π τ).vertex k l =
      (hardMesh1DA φ).eval (π.fst k) (τ.fst l) := by
    rw [← ((hardMesh1DA φ).realignFst π τ).eval_grid k l,
      pwlRealign_eval_fst hK hL _ π τ ⟨k.1, hkI⟩ ⟨l.1, hlI⟩, pwlEval_grid, pwlEval_grid]
  have hB : ((hardMesh1DB φ).realignSnd π τ).vertex k l =
      (hardMesh1DB φ).eval (π.snd k) (τ.snd l) := by
    rw [← ((hardMesh1DB φ).realignSnd π τ).eval_grid k l,
      pwlRealign_eval_snd hK hL _ π τ ⟨k.1, hkI⟩ ⟨l.1, hlI⟩, pwlEval_grid, pwlEval_grid]
  dsimp only
  rw [hA, hB, Real.norm_eq_abs]
  exact satAlign_vertex_diff_le_two φ hm σ choice hchoice_lt hchoice_sat k l

/-- **Lemma `thm:fd2` (`main.tex:675–684`), asynchronous dynamic form**: If a nonempty 3-CNF
formula `φ` is satisfiable, then `asyncDynFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) ≤ 2`. -/
theorem lem_fd2_asyncDyn (φ : CNF ℕ) (hne : φ ≠ []) (h3 : ∀ c ∈ φ, c.length = 3)
    (hsat : φ.Satisfiable) :
    asyncDynFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) ≤ 2 := by
  have hm : 0 < φ.length := List.length_pos_iff.mpr hne
  have hneM : Nonempty (AsyncConstMatching (4 * φ.distinctVars.length + 1)
      (4 * φ.distinctVars.length + 1) (4 * φ.length) (6 * φ.length)) :=
    ⟨⟨MonoHomeomorph.refl _, MonoHomeomorph.linear (by omega) (by omega)⟩⟩
  exact (asyncDynFrechetDist_le_asyncConst hneM _ _).trans (lem_fd2_asyncConst φ hne h3 hsat)

/-! ### Theorem `thm:fdApx` -/

/-- **Theorem `thm:fdApx` (`main.tex:686–691`), asynchronous constant form**:
Approximating the asynchronous constant Fréchet distance of 1D moving curves within factor `1.5`
(deciding `asyncConstGap15`, `≤ 2` vs `≥ 3`) is NP-hard. -/
theorem thm_fdApx_asyncConst : PromiseProblem.NPHard encMeshPair1D asyncConstGap15 := by
  refine (PromiseProblem.npHard_ofSet_iff.mpr ExactThreeSAT_npHard).trans
    ⟨reduce1D, computableInPolyTime_reduce1D, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · -- YES: `φ ∈ ExactThreeSAT` → `meshPairAsyncConstDist (reduce1D φ) ≤ 2`
    rcases hφ with ⟨h3, hsat⟩
    have hall : (φ.all fun c => c.length == 3) = true :=
      List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr (h3 c hc)
    rw [mem_yes_asyncConstGap15]
    by_cases hemp : φ.isEmpty = true
    · rw [reduce1D_of_empty hall hemp]; exact meshPairAsyncConstDist_satGadget1D
    · rw [reduce1D_of_nonempty hall (Bool.eq_false_iff.mpr hemp), meshPairAsyncConstDist_grid1D]
      exact lem_fd2_asyncConst φ (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)) h3 hsat
  · -- NO: `φ ∉ ExactThreeSAT` → `3 ≤ meshPairAsyncConstDist (reduce1D φ)`
    rw [mem_no_asyncConstGap15]
    by_cases hall : (φ.all fun c => c.length == 3) = true
    · have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc =>
        beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
      have hunsat : ¬φ.Satisfiable := fun hs => hφ ⟨h3, hs⟩
      have hne : φ ≠ [] := fun hemp => hunsat ⟨fun _ => false, by simp [hemp, CNF.eval]⟩
      have hemp : φ.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      rw [reduce1D_of_nonempty hall hemp, meshPairAsyncConstDist_grid1D]
      exact lem_fd3_asyncConst φ hne h3 hunsat
    · rw [reduce1D_of_not_exactThree (Bool.eq_false_iff.mpr hall)]
      exact meshPairAsyncConstDist_unsatGadget1D

/-- **Theorem `thm:fdApx` (`main.tex:686–691`), asynchronous dynamic form**:
Approximating the asynchronous dynamic Fréchet distance of 1D moving curves within factor `1.5`
(deciding `asyncDynGap15`, `≤ 2` vs `≥ 3`) is NP-hard. -/
theorem thm_fdApx_asyncDyn : PromiseProblem.NPHard encMeshPair1D asyncDynGap15 := by
  refine (PromiseProblem.npHard_ofSet_iff.mpr ExactThreeSAT_npHard).trans
    ⟨reduce1D, computableInPolyTime_reduce1D, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rcases hφ with ⟨h3, hsat⟩
    have hall : (φ.all fun c => c.length == 3) = true :=
      List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr (h3 c hc)
    rw [mem_yes_asyncDynGap15]
    by_cases hemp : φ.isEmpty = true
    · rw [reduce1D_of_empty hall hemp]; exact meshPairAsyncDynDist_satGadget1D
    · rw [reduce1D_of_nonempty hall (Bool.eq_false_iff.mpr hemp), meshPairAsyncDynDist_grid1D]
      exact lem_fd2_asyncDyn φ (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)) h3 hsat
  · rw [mem_no_asyncDynGap15]
    by_cases hall : (φ.all fun c => c.length == 3) = true
    · have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc =>
        beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
      have hunsat : ¬φ.Satisfiable := fun hs => hφ ⟨h3, hs⟩
      have hne : φ ≠ [] := fun hemp => hunsat ⟨fun _ => false, by simp [hemp, CNF.eval]⟩
      have hemp : φ.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      rw [reduce1D_of_nonempty hall hemp, meshPairAsyncDynDist_grid1D]
      exact lem_fd3_asyncDyn φ hne h3 hunsat
    · rw [reduce1D_of_not_exactThree (Bool.eq_false_iff.mpr hall)]
      exact meshPairAsyncDynDist_unsatGadget1D

/-- Corollary of `thm_fdApx_asyncConst`: unless `P = NP`, no polynomial-time algorithm solves
`asyncConstGap15` (i.e. approximates the 1D asynchronous constant Fréchet distance within `1.5`). -/
theorem thm_fdApx_asyncConst_notMem_PromiseP {α : Type} {enc : α ↪ List Bool}
    (hPneNP : P enc ≠ NP enc) : asyncConstGap15 ∉ PromiseP encMeshPair1D :=
  thm_fdApx_asyncConst.notMem_PromiseP hPneNP

/-- Corollary of `thm_fdApx_asyncDyn`: unless `P = NP`, no polynomial-time algorithm solves
`asyncDynGap15` (i.e. approximates the 1D asynchronous dynamic Fréchet distance within `1.5`). -/
theorem thm_fdApx_asyncDyn_notMem_PromiseP {α : Type} {enc : α ↪ List Bool}
    (hPneNP : P enc ≠ NP enc) : asyncDynGap15 ∉ PromiseP encMeshPair1D :=
  thm_fdApx_asyncDyn.notMem_PromiseP hPneNP

end Papers.arxiv_1507_03819
