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

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_1507_03819.Defs
import Mathlib.Data.Finset.Max

/-!
# Identity Matchings, Realignment, and Free-Space Convexity

This module formalizes Section 2 (`sec:identity`) and the three convexity lemmas of Section 3
(`sec:constant`) of Buchin–Ophelders–Speckmann (`arXiv:1507.03819`):

* **Section 2 (`sec:identity`)**:
  - Equation `eq:fdC` (`main.tex:229`): the identity Fréchet distance between equal-size `P × T`
    quadrilateral meshes equals the maximum distance over grid vertices and is computed in `O(PT)`
    time (`identityFrechetDistTimeM`, `identityFrechetDist_costIsBigO`).
  - Quadrilateral subdivision invariance (`main.tex:233`).
  - Piecewise-linear predefined realignment (`main.tex:235–251`): `PwlGridAlignment`,
    `QuadMesh.realignFst`, `QuadMesh.realignSnd`, reducing predefined piecewise-linear matching cost
    to the identity Fréchet distance on the realigned meshes of size `K × L`.
* **Section 3 (`sec:constant`)**:
  - **Lemma `thm:convex`** (`main.tex:297`): each 3D free-space cell `C_{i,j,k}` has convex
    intersection with any line parallel to the `xy`-plane or the `t`-axis.
  - **Lemma `thm:convexSnap`** (`main.tex:307`): the 2D free space `F^{2D}_ε` equals the
    intersection over integer timestamps `t ∈ {0, ..., T}`.
  - **Lemma `thm:isctConvexCell`** (`main.tex:319`): every 2D free-space cell `C_{i,j}` is convex.

## Main definitions

* `identityFrechetDistTimeM`: `O(PT)` time-tracked algorithm for the identity Fréchet distance.
* `PwlGridAlignment`, `QuadMesh.realignFst`, `QuadMesh.realignSnd`: piecewise-linear grid
  realignment of quadrilateral meshes.

## Main results

* `identityFrechetDist_eq_max_vertices`, `identityFrechetDist_costIsBigO`: Section 2 `eq:fdC`.
* `QuadMesh.subdivide_bilinear_eq`, `bimonotoneAsyncConstCost_pwlGridAlignment`: subdivision and
  realignment exactness.
* `freeSpaceCell3D_convex_xy_slice`, `freeSpaceCell3D_convex_xy_line`,
  `freeSpaceCell3D_convex_t_line`: Lemma `thm:convex`.
* `freeSpace2D_eq_iInter_nat`: Lemma `thm:convexSnap`.
* `freeSpaceCell2D_convex`: Lemma `thm:isctConvexCell`.
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Section 2: Identity Matchings, Subdivision, and Piecewise-Linear Realignment -/

/-- Every point on a quadrilateral mesh has norm bounded by the maximum vertex norm
(Section 2, line 224). -/
theorem QuadMesh.norm_eval_le_max_vertex {P T : ℕ} (A : QuadMesh P T E) (x t : ℝ) :
    ‖A.eval x t‖ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (P + 1) × Fin (T + 1) => ‖A.vertex p.1 p.2‖) := by
  rw [A.eval_eq_pwlEval_x]
  refine norm_pwlEval_le (fun i => norm_pwlEval_le (fun j => ?_) t) x
  exact Finset.le_sup' (f := fun p : Fin (P + 1) × Fin (T + 1) => ‖A.vertex p.1 p.2‖)
    (Finset.mem_univ (i, j))

/-- **Equation `eq:fdC` (`main.tex:229`)**: The identity Fréchet distance between two `P × T`
quadrilateral meshes equals the maximum distance between corresponding grid vertices. -/
theorem identityFrechetDist_eq_max_vertices {P T : ℕ} (A B : QuadMesh P T E) :
    identityFrechetDist A B =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (P + 1) × Fin (T + 1) => ‖A.vertex p.1 p.2 - B.vertex p.1 p.2‖) := by
  apply le_antisymm
  · rw [identityFrechetDist_le_iff]
    intro p t
    rw [← QuadMesh.eval_sub A B p.1 t.1]
    simpa [QuadMesh.sub_vertex] using (A.sub B).norm_eval_le_max_vertex p.1 t.1
  · refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ => ?_
    let p : ParamIcc P := ⟨(i : ℝ), Nat.cast_nonneg i.1,
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)⟩
    let t : ParamIcc T := ⟨(j : ℝ), Nat.cast_nonneg j.1,
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)⟩
    have h := (identityFrechetDist_le_iff A B).mp le_rfl p t
    simpa [p, t, QuadMesh.eval_grid] using h

/-- Explicit `O(PT)` time-tracked algorithm computing the identity Fréchet distance by scanning
all `(P + 1) * (T + 1)` grid vertex pairs (Section 2, line 226). -/
noncomputable def identityFrechetDistTimeM {P T : ℕ} (A B : QuadMesh P T E) : TimeM ℕ ℝ :=
  ⟨Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (P + 1) × Fin (T + 1) => ‖A.vertex p.1 p.2 - B.vertex p.1 p.2‖),
    (P + 1) * (T + 1)⟩

/-- Correctness of `identityFrechetDistTimeM`. -/
theorem identityFrechetDistTimeM_ret {P T : ℕ} (A B : QuadMesh P T E) :
    (identityFrechetDistTimeM A B).ret = identityFrechetDist A B :=
  (identityFrechetDist_eq_max_vertices A B).symm

omit [NormedSpace ℝ E] in
/-- Exact step count of `identityFrechetDistTimeM`. -/
theorem identityFrechetDistTimeM_time {P T : ℕ} (A B : QuadMesh P T E) :
    (identityFrechetDistTimeM A B).time = (P + 1) * (T + 1) := by
  rw [identityFrechetDistTimeM]

omit [NormedSpace ℝ E] in
/-- **Section 2 (`main.tex:226`)**: The identity Fréchet distance is computable in `O(PT)` time. -/
theorem identityFrechetDist_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ × ℕ => (n.1 : ℝ) * (n.2 : ℝ))
      (fun x : Σ p : ℕ × ℕ, QuadMesh p.1 p.2 E × QuadMesh p.1 p.2 E => x.1)
      (fun x => (identityFrechetDistTimeM x.2.1 x.2.2).time) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n : ℕ × ℕ => (n.1 + 1) * (n.2 + 1)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul (Nat.add_le_add_right hab.1 1) (Nat.add_le_add_right hab.2 1)
  · refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with n hn
    have h1 : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hn.1
    have h2 : (1 : ℝ) ≤ (n.2 : ℝ) := by exact_mod_cast hn.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith
  · intro x
    simp [identityFrechetDistTimeM_time]

/-- Quadrilateral subdivision invariance (Section 2, line 233): subdividing a unit bilinear
quadrilateral `[i, i + 1] × [j, j + 1]` at an arbitrary point produces four sub-quadrilaterals
whose bilinear interpolations agree identically with the original mesh. -/
theorem QuadMesh.subdivide_bilinear_eq {P T i j : ℕ} (hi : i < P) (hj : j < T)
    (A : QuadMesh P T E) {x₀ x₁ t₀ t₁ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1)) (hx₁ : x₁ ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1))
    (ht₀ : t₀ ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1)) (ht₁ : t₁ ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1))
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    A.eval ((1 - u) * x₀ + u * x₁) ((1 - v) * t₀ + v * t₁) =
      ((1 - u) * (1 - v)) • A.eval x₀ t₀ + ((1 - u) * v) • A.eval x₀ t₁ +
      (u * (1 - v)) • A.eval x₁ t₀ + (u * v) • A.eval x₁ t₁ := by
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  rw [A.eval_affine_x hi _ hx₀.1 hx₀.2 hx₁.1 hx₁.2 hu1 hu.1 (by ring)]
  rw [A.eval_affine_t hj x₀ ht₀.1 ht₀.2 ht₁.1 ht₁.2 hv1 hv.1 (by ring)]
  rw [A.eval_affine_t hj x₁ ht₀.1 ht₀.2 ht₁.1 ht₁.2 hv1 hv.1 (by ring)]
  simp only [smul_add, smul_smul, add_assoc]

/-- Every point `y ∈ [0, N]` (`0 < N`) lies in some unit cell `[k, k + 1]` with `k < N`. -/
theorem exists_unit_cell {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) N) :
    ∃ k : ℕ, k < N ∧ (k : ℝ) ≤ y ∧ y ≤ (k : ℝ) + 1 := by
  by_cases htop : y = N
  · refine ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one, ?_, ?_⟩
    · have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hN]
      linarith
    · have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hN]
      linarith
  · have hlt : y < N := lt_of_le_of_ne hy.2 htop
    exact ⟨Nat.floor y, (Nat.floor_lt hy.1).mpr hlt, Nat.floor_le hy.1,
      le_of_lt (Nat.lt_floor_add_one y)⟩

/-- Piecewise-linear interpolation of a monotone sequence of reals is monotone. -/
theorem pwlEval_monotone {K : ℕ} (hK : 0 < K) {v : Fin (K + 1) → ℝ} (hv : Monotone v) :
    Monotone (pwlEval K v) := by
  intro x₁ x₂ hx
  set y₁ := max 0 (min (K : ℝ) x₁)
  set y₂ := max 0 (min (K : ℝ) x₂)
  have hy : y₁ ≤ y₂ := max_le_max le_rfl (min_le_min le_rfl hx)
  rw [pwlEval_clamp K v x₁, pwlEval_clamp K v x₂]
  have hy1_mem : y₁ ∈ Set.Icc (0 : ℝ) K :=
    ⟨le_max_left _ _, max_le (Nat.cast_nonneg K) (min_le_left _ _)⟩
  have hy2_mem : y₂ ∈ Set.Icc (0 : ℝ) K :=
    ⟨le_max_left _ _, max_le (Nat.cast_nonneg K) (min_le_left _ _)⟩
  obtain ⟨k₁, hk₁, h10, h11⟩ := exists_unit_cell hK hy1_mem
  obtain ⟨k₂, hk₂, h20, h21⟩ := exists_unit_cell hK hy2_mem
  rw [pwlEval_cell hk₁ v h10 h11, pwlEval_cell hk₂ v h20 h21]
  simp only [smul_eq_mul]
  by_cases hkeq : k₁ = k₂
  · subst hkeq
    have hle : v ⟨k₁, Nat.lt_succ_of_lt hk₁⟩ ≤ v ⟨k₁ + 1, Nat.succ_lt_succ hk₁⟩ :=
      hv (Fin.mk_le_mk.mpr (Nat.le_succ k₁))
    nlinarith
  · by_cases hklt : k₁ + 1 ≤ k₂
    · have hle1 : v ⟨k₁, Nat.lt_succ_of_lt hk₁⟩ ≤ v ⟨k₁ + 1, Nat.succ_lt_succ hk₁⟩ :=
        hv (Fin.mk_le_mk.mpr (Nat.le_succ k₁))
      have hmid : v ⟨k₁ + 1, Nat.succ_lt_succ hk₁⟩ ≤ v ⟨k₂, Nat.lt_succ_of_lt hk₂⟩ :=
        hv (Fin.mk_le_mk.mpr hklt)
      have hle2 : v ⟨k₂, Nat.lt_succ_of_lt hk₂⟩ ≤ v ⟨k₂ + 1, Nat.succ_lt_succ hk₂⟩ :=
        hv (Fin.mk_le_mk.mpr (Nat.le_succ k₂))
      nlinarith
    · have h2le1 : k₂ + 1 ≤ k₁ := by omega
      have h2le1r : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h2le1
      have hy1eq : y₁ = (k₁ : ℝ) := by linarith
      have hy2eq : y₂ = (k₂ : ℝ) + 1 := by linarith
      have hkeq' : k₁ = k₂ + 1 := by exact_mod_cast (show (k₁ : ℝ) = (k₂ : ℝ) + 1 by linarith)
      subst hkeq'
      rw [hy1eq, hy2eq]
      push_cast
      ring_nf
      exact le_rfl

/-- A piecewise-linear monotone grid realignment between `[0, N₁]` and `[0, N₂]` with `K`
segments, where every segment `(x_k, y_k) → (x_{k+1}, y_{k+1})` lies inside a single grid cell
of `[0, N₁] × [0, N₂]` (Section 2, lines 235–251). -/
@[ext]
structure PwlGridAlignment (N₁ N₂ K : ℕ) where
  /-- Breakpoint coordinates along `[0, N₁]`. -/
  fst : Fin (K + 1) → ℝ
  /-- Breakpoint coordinates along `[0, N₂]`. -/
  snd : Fin (K + 1) → ℝ
  /-- Starts at `0`. -/
  fst_zero : fst 0 = 0
  /-- Starts at `0`. -/
  snd_zero : snd 0 = 0
  /-- Ends at `N₁`. -/
  fst_last : fst ⟨K, Nat.lt_succ_self K⟩ = N₁
  /-- Ends at `N₂`. -/
  snd_last : snd ⟨K, Nat.lt_succ_self K⟩ = N₂
  /-- Nondecreasing in first coordinate. -/
  mono_fst : Monotone fst
  /-- Nondecreasing in second coordinate. -/
  mono_snd : Monotone snd
  /-- Each segment lies in a single unit cell of `[0, N₁]`. -/
  cell_fst : ∀ k : Fin K, ∃ i : ℕ, i < N₁ ∧
    fst k.castSucc ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) ∧
    fst k.succ ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1)
  /-- Each segment lies in a single unit cell of `[0, N₂]`. -/
  cell_snd : ∀ k : Fin K, ∃ j : ℕ, j < N₂ ∧
    snd k.castSucc ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧
    snd k.succ ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1)

/-- Convert a `PwlGridAlignment` into a continuous `BimonotonePath`. -/
noncomputable def PwlGridAlignment.toBimonotonePath {N₁ N₂ K : ℕ} (hK : 0 < K)
    (a : PwlGridAlignment N₁ N₂ K) : BimonotonePath N₁ N₂ where
  fst s := pwlEval K a.fst ((K : ℝ) * s.1)
  snd s := pwlEval K a.snd ((K : ℝ) * s.1)
  fst_continuous := (continuous_pwlEval K a.fst).comp (continuous_const.mul continuous_subtype_val)
  snd_continuous := (continuous_pwlEval K a.snd).comp (continuous_const.mul continuous_subtype_val)
  mono_fst := fun _ _ hs =>
    pwlEval_monotone hK a.mono_fst (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K))
  mono_snd := fun _ _ hs =>
    pwlEval_monotone hK a.mono_snd (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K))
  fst_zero := by
    have h0 : (K : ℝ) * (paramZero 1).1 = ((0 : Fin (K + 1)) : ℝ) := by simp
    rw [h0, pwlEval_grid, a.fst_zero]
  snd_zero := by
    have h0 : (K : ℝ) * (paramZero 1).1 = ((0 : Fin (K + 1)) : ℝ) := by simp
    rw [h0, pwlEval_grid, a.snd_zero]
  fst_one := by
    have h1 : (K : ℝ) * (paramEnd 1).1 = ((⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) : ℝ) := by simp
    rw [h1, pwlEval_grid, a.fst_last]
  snd_one := by
    have h1 : (K : ℝ) * (paramEnd 1).1 = ((⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) : ℝ) := by simp
    rw [h1, pwlEval_grid, a.snd_last]

/-- Realigned mesh `A*` induced by a piecewise-linear grid alignment in position and time
(Section 2, lines 237–251). -/
def QuadMesh.realignFst {P Q T₁ T₂ K L : ℕ} (A : QuadMesh P T₁ E)
    (π : PwlGridAlignment P Q K) (τ : PwlGridAlignment T₁ T₂ L) : QuadMesh K L E where
  vertex k l := A.eval (π.fst k) (τ.fst l)

/-- Realigned mesh `B*` induced by a piecewise-linear grid alignment in position and time. -/
def QuadMesh.realignSnd {P Q T₁ T₂ K L : ℕ} (B : QuadMesh Q T₂ E)
    (π : PwlGridAlignment P Q K) (τ : PwlGridAlignment T₁ T₂ L) : QuadMesh K L E where
  vertex k l := B.eval (π.snd k) (τ.snd l)

/-- Realigned mesh `A*` agrees identically with `A` composed with `(π, τ)`. -/
theorem pwlRealign_eval_fst {P Q T₁ T₂ K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (A : QuadMesh P T₁ E) (π : PwlGridAlignment P Q K) (τ : PwlGridAlignment T₁ T₂ L)
    (u : ParamIcc K) (v : ParamIcc L) :
    (A.realignFst π τ).eval u.1 v.1 = A.eval (pwlEval K π.fst u.1) (pwlEval L τ.fst v.1) := by
  obtain ⟨k, hk, hu0, hu1⟩ := exists_unit_cell hK u.2
  obtain ⟨l, hl, hv0, hv1⟩ := exists_unit_cell hL v.2
  obtain ⟨i, hi, hi0, hi1⟩ := π.cell_fst ⟨k, hk⟩
  obtain ⟨j, hj, hj0, hj1⟩ := τ.cell_fst ⟨l, hl⟩
  rw [(A.realignFst π τ).eval_cell hk hl hu0 hu1 hv0 hv1]
  rw [pwlEval_cell hk π.fst hu0 hu1, pwlEval_cell hl τ.fst hv0 hv1]
  simp only [smul_eq_mul]
  exact (A.subdivide_bilinear_eq hi hj hi0 hi1 hj0 hj1 ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩).symm

/-- Realigned mesh `B*` agrees identically with `B` composed with `(π, τ)`. -/
theorem pwlRealign_eval_snd {P Q T₁ T₂ K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (B : QuadMesh Q T₂ E) (π : PwlGridAlignment P Q K) (τ : PwlGridAlignment T₁ T₂ L)
    (u : ParamIcc K) (v : ParamIcc L) :
    (B.realignSnd π τ).eval u.1 v.1 = B.eval (pwlEval K π.snd u.1) (pwlEval L τ.snd v.1) := by
  obtain ⟨k, hk, hu0, hu1⟩ := exists_unit_cell hK u.2
  obtain ⟨l, hl, hv0, hv1⟩ := exists_unit_cell hL v.2
  obtain ⟨i, hi, hi0, hi1⟩ := π.cell_snd ⟨k, hk⟩
  obtain ⟨j, hj, hj0, hj1⟩ := τ.cell_snd ⟨l, hl⟩
  rw [(B.realignSnd π τ).eval_cell hk hl hu0 hu1 hv0 hv1]
  rw [pwlEval_cell hk π.snd hu0 hu1, pwlEval_cell hl τ.snd hv0 hv1]
  simp only [smul_eq_mul]
  exact (B.subdivide_bilinear_eq hi hj hi0 hi1 hj0 hj1 ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩).symm

/-- **Section 2 (`main.tex:251`)**: Matching cost under a predefined piecewise-linear grid
alignment `(π, τ)` equals the identity Fréchet distance of the realigned meshes `A*` and `B*`,
computable in `O(K L)` time (`O((P + |π|)(T + |τ|))`). -/
theorem bimonotoneAsyncConstCost_pwlGridAlignment {P Q T₁ T₂ K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (π : PwlGridAlignment P Q K) (τ : PwlGridAlignment T₁ T₂ L) :
    bimonotoneAsyncConstCost A B (π.toBimonotonePath hK) (τ.toBimonotonePath hL) =
      identityFrechetDist (A.realignFst π τ) (B.realignSnd π τ) := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  apply le_antisymm
  · rw [bimonotoneAsyncConstCost_le_iff]
    intro s₁ s₂
    let u : ParamIcc K := ⟨(K : ℝ) * s₁.1, mul_nonneg hKr.le s₁.2.1,
      by simpa using mul_le_mul_of_nonneg_left s₁.2.2 hKr.le⟩
    let v : ParamIcc L := ⟨(L : ℝ) * s₂.1, mul_nonneg hLr.le s₂.2.1,
      by simpa using mul_le_mul_of_nonneg_left s₂.2.2 hLr.le⟩
    change ‖A.eval (pwlEval K π.fst u.1) (pwlEval L τ.fst v.1) -
      B.eval (pwlEval K π.snd u.1) (pwlEval L τ.snd v.1)‖ ≤ _
    rw [← pwlRealign_eval_fst hK hL A π τ u v, ← pwlRealign_eval_snd hK hL B π τ u v]
    exact (identityFrechetDist_le_iff (A.realignFst π τ) (B.realignSnd π τ)).mp le_rfl u v
  · rw [identityFrechetDist_le_iff]
    intro u v
    rw [pwlRealign_eval_fst hK hL A π τ u v, pwlRealign_eval_snd hK hL B π τ u v]
    let s₁ : ParamIcc 1 := ⟨u.1 / K, div_nonneg u.2.1 hKr.le,
      by simpa using (div_le_one hKr).mpr u.2.2⟩
    let s₂ : ParamIcc 1 := ⟨v.1 / L, div_nonneg v.2.1 hLr.le,
      by simpa using (div_le_one hLr).mpr v.2.2⟩
    have hu : (K : ℝ) * s₁.1 = u.1 := mul_div_cancel₀ u.1 hKr.ne'
    have hv : (L : ℝ) * s₂.1 = v.1 := mul_div_cancel₀ v.1 hLr.ne'
    have hle := (bimonotoneAsyncConstCost_le_iff A B (π.toBimonotonePath hK)
      (τ.toBimonotonePath hL)).mp le_rfl s₁ s₂
    simpa [PwlGridAlignment.toBimonotonePath, hu, hv] using hle

/-- Perturbing a `BimonotonePath` with `0 < P`, `0 < Q` yields a `MonoHomeomorph` achieving cost
within `ε + η` for synchronous constant comparison. -/
theorem BimonotonePath.exists_syncConst_matching_close {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (γ : BimonotonePath P Q)
    {ε η : ℝ} (hγ : bimonotoneSyncConstCost A B γ ≤ ε) (hη : 0 < η) :
    ∃ π : MonoHomeomorph P Q, matchingCost A B (fun x => (π.apply x.1, x.2)) ≤ ε + η := by
  obtain ⟨δA, hδA_pos, hδA⟩ := A.exists_uniform_delta (half_pos hη)
  obtain ⟨δB, hδB_pos, hδB⟩ := B.exists_uniform_delta (half_pos hη)
  set δ := min δA δB
  have hδ_pos : 0 < δ := lt_min hδA_pos hδB_pos
  set M := max (P : ℝ) (Q : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.cast_pos.mpr hP) (le_max_left _ _)
  set θ := min (1 / 2) (δ / (2 * M))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθM : θ * M < δ := by
    have h1 : θ ≤ δ / (2 * M) := min_le_right _ _
    have h2 : θ * M ≤ δ / 2 := by
      calc θ * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
        _ = δ / 2 := by field_simp [hM_pos.ne']
    linarith
  obtain ⟨π, hπ⟩ := γ.exists_perturb_pair hP hQ hθ0 hθ1
  refine ⟨π, (matchingCost_le_iff A B
    ((π.continuous_apply.comp _root_.continuous_fst).prodMk _root_.continuous_snd)).mpr
      fun ⟨p, t⟩ => ?_⟩
  obtain ⟨s, hsP, hsQ⟩ := hπ p
  have hdP : |p.1 - γ.fst s| < δA :=
    lt_of_le_of_lt (hsP.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0.le))
      (lt_of_lt_of_le hθM (min_le_left _ _))
  have hdQ : |(π.apply p).1 - γ.snd s| < δB :=
    lt_of_le_of_lt (hsQ.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0.le))
      (lt_of_lt_of_le hθM (min_le_right _ _))
  exact norm_sub_le_of_perturb
    (hδA p.1 (γ.fst s) p.2 (γ.fst_mem s) t.1 t.1 t.2 t.2 hdP (by simpa using hδA_pos))
    (hδB (π.apply p).1 (γ.snd s) (π.apply p).2 (γ.snd_mem s) t.1 t.1 t.2 t.2 hdQ
      (by simpa using hδB_pos))
    ((bimonotoneSyncConstCost_le_iff A B γ).mp hγ s t)

/-- `syncConstFrechetDist` equals the infimum of costs over bimonotone paths (Footnote 1). -/
theorem syncConstFrechetDist_eq_bimonotone {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    syncConstFrechetDist A B =
      sInf (Set.range fun γ : BimonotonePath P Q => bimonotoneSyncConstCost A B γ) := by
  have hne_bim : (Set.range fun γ : BimonotonePath P Q =>
      bimonotoneSyncConstCost A B γ).Nonempty :=
    ⟨_, ⟨BimonotonePath.ofMonoHomeomorph (MonoHomeomorph.linear hP hQ), rfl⟩⟩
  have hbdd_bim : BddBelow (Set.range fun γ : BimonotonePath P Q =>
      bimonotoneSyncConstCost A B γ) := by
    refine ⟨0, fun _ ⟨γ, hγ⟩ => hγ ▸ ?_⟩
    exact le_trans (norm_nonneg _)
      ((bimonotoneSyncConstCost_le_iff A B γ).mp le_rfl (paramZero 1) (paramZero T))
  apply le_antisymm
  · refine le_csInf hne_bim ?_
    rintro _ ⟨γ, rfl⟩
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨π, hπ⟩ := γ.exists_syncConst_matching_close hP hQ A B le_rfl hη
    exact le_trans (syncConstFrechetDist_le A B π) hπ
  · refine le_syncConstFrechetDist ⟨MonoHomeomorph.linear hP hQ⟩ A B fun π => ?_
    refine le_trans (csInf_le hbdd_bim ⟨BimonotonePath.ofMonoHomeomorph π, rfl⟩) ?_
    rw [bimonotoneSyncConstCost_le_iff]
    intro s t
    let p : ParamIcc P := ⟨(P : ℝ) * s.1,
      mul_nonneg (Nat.cast_nonneg P) s.2.1,
      by simpa using mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg P)⟩
    have h := norm_sub_le_matchingCost A B
      ((π.continuous_apply.comp continuous_fst).prodMk continuous_snd) (p, t)
    simpa [BimonotonePath.ofMonoHomeomorph_fst, BimonotonePath.ofMonoHomeomorph_snd, p] using h

/-- Perturbing a pair of bimonotone paths `(γp, γt)` with positive dimensions yields an
`AsyncConstMatching` achieving cost within `ε + η`. -/
theorem BimonotonePath.exists_asyncConst_matching_close {P Q T₁ T₂ : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (γp : BimonotonePath P Q) (γt : BimonotonePath T₁ T₂)
    {ε η : ℝ} (hγ : bimonotoneAsyncConstCost A B γp γt ≤ ε) (hη : 0 < η) :
    ∃ μ : AsyncConstMatching P Q T₁ T₂,
      matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2)) ≤ ε + η := by
  obtain ⟨δA, hδA_pos, hδA⟩ := A.exists_uniform_delta (half_pos hη)
  obtain ⟨δB, hδB_pos, hδB⟩ := B.exists_uniform_delta (half_pos hη)
  set δ := min δA δB
  have hδ_pos : 0 < δ := lt_min hδA_pos hδB_pos
  set M := max (max (P : ℝ) (Q : ℝ)) (max (T₁ : ℝ) (T₂ : ℝ))
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hP) (le_trans (le_max_left _ _) (le_max_left _ _))
  set θ := min (1 / 2) (δ / (2 * M))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθM : θ * M < δ := by
    have h1 : θ ≤ δ / (2 * M) := min_le_right _ _
    have h2 : θ * M ≤ δ / 2 := by
      calc θ * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
        _ = δ / 2 := by field_simp [hM_pos.ne']
    linarith
  obtain ⟨πp, hπp⟩ := γp.exists_perturb_pair hP hQ hθ0 hθ1
  obtain ⟨πt, hπt⟩ := γt.exists_perturb_pair hT₁ hT₂ hθ0 hθ1
  refine ⟨⟨πp, πt⟩, (matchingCost_le_iff A B
    ((πp.continuous_apply.comp _root_.continuous_fst).prodMk
      (πt.continuous_apply.comp _root_.continuous_snd))).mpr fun ⟨p, t⟩ => ?_⟩
  obtain ⟨sp, hspP, hspQ⟩ := hπp p
  obtain ⟨st, hst1, hst2⟩ := hπt t
  have hPM : (P : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hQM : (Q : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT1M : (T₁ : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT2M : (T₂ : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  exact norm_sub_le_of_perturb
    (hδA p.1 (γp.fst sp) p.2 (γp.fst_mem sp) t.1 (γt.fst st) t.2 (γt.fst_mem st)
      (lt_of_le_of_lt (hspP.trans (mul_le_mul_of_nonneg_left hPM hθ0.le))
        (lt_of_lt_of_le hθM (min_le_left _ _)))
      (lt_of_le_of_lt (hst1.trans (mul_le_mul_of_nonneg_left hT1M hθ0.le))
        (lt_of_lt_of_le hθM (min_le_left _ _))))
    (hδB (πp.apply p).1 (γp.snd sp) (πp.apply p).2 (γp.snd_mem sp)
      (πt.apply t).1 (γt.snd st) (πt.apply t).2 (γt.snd_mem st)
      (lt_of_le_of_lt (hspQ.trans (mul_le_mul_of_nonneg_left hQM hθ0.le))
        (lt_of_lt_of_le hθM (min_le_right _ _)))
      (lt_of_le_of_lt (hst2.trans (mul_le_mul_of_nonneg_left hT2M hθ0.le))
        (lt_of_lt_of_le hθM (min_le_right _ _))))
    ((bimonotoneAsyncConstCost_le_iff A B γp γt).mp hγ sp st)

/-- `asyncConstFrechetDist` is at most `bimonotoneAsyncConstCost A B γp γt` for any pair of
bimonotone paths `(γp, γt)` when dimensions are positive. -/
theorem asyncConstFrechetDist_le_bimonotone {P Q T₁ T₂ : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (γp : BimonotonePath P Q) (γt : BimonotonePath T₁ T₂) :
    asyncConstFrechetDist A B ≤ bimonotoneAsyncConstCost A B γp γt := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨μ, hμ⟩ := BimonotonePath.exists_asyncConst_matching_close hP hQ hT₁ hT₂ A B γp γt
    le_rfl hη
  exact le_trans (asyncConstFrechetDist_le A B μ) hμ

/-! ### Section 3: Convexity Lemmas (`thm:convex`, `thm:convexSnap`, `thm:isctConvexCell`) -/

/-- **Lemma `thm:convex` (`main.tex:297`), `xy`-slice form**: For fixed `t ∈ [k, k + 1]`, the
`xy`-slice of a 3D free-space cell `C_{i, j, k}` (`i < P, j < Q`) is convex. -/
theorem freeSpaceCell3D_convex_xy_slice {P Q T i j k : ℕ} (hi : i < P) (hj : j < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε t : ℝ) :
    Convex ℝ {p : ℝ × ℝ | (p.1, p.2, t) ∈ freeSpaceCell3D A B ε i j k} := by
  intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, mem_freeSpaceCell3D_iff, mem_freeSpace3D_iff,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₁ h₂ ⊢
  rcases h₁ with ⟨⟨hx₁P, hy₁Q, htT, hnorm₁⟩, hx₁i, hy₁j, htk⟩
  rcases h₂ with ⟨⟨hx₂P, hy₂Q, _, hnorm₂⟩, hx₂i, hy₂j, _⟩
  refine ⟨⟨⟨by nlinarith [hx₁P.1, hx₂P.1], by nlinarith [hx₁P.2, hx₂P.2]⟩,
      ⟨by nlinarith [hy₁Q.1, hy₂Q.1], by nlinarith [hy₁Q.2, hy₂Q.2]⟩, htT, ?_⟩,
      ⟨by nlinarith [hx₁i.1, hx₂i.1], by nlinarith [hx₁i.2, hx₂i.2]⟩,
      ⟨by nlinarith [hy₁j.1, hy₂j.1], by nlinarith [hy₁j.2, hy₂j.2]⟩, htk⟩
  change ‖A.eval (a * x₁ + b * x₂) t - B.eval (a * y₁ + b * y₂) t‖ ≤ ε
  rw [A.eval_affine_x hi t hx₁i.1 hx₁i.2 hx₂i.1 hx₂i.2 ha hb hab,
      B.eval_affine_x hj t hy₁j.1 hy₁j.2 hy₂j.1 hy₂j.2 ha hb hab]
  have hlin : (a • A.eval x₁ t + b • A.eval x₂ t) - (a • B.eval y₁ t + b • B.eval y₂ t) =
      a • (A.eval x₁ t - B.eval y₁ t) + b • (A.eval x₂ t - B.eval y₂ t) := by
    rw [smul_sub, smul_sub]; abel
  rw [hlin]
  calc ‖a • (A.eval x₁ t - B.eval y₁ t) + b • (A.eval x₂ t - B.eval y₂ t)‖
      ≤ ‖a • (A.eval x₁ t - B.eval y₁ t)‖ + ‖b • (A.eval x₂ t - B.eval y₂ t)‖ := norm_add_le _ _
    _ = a * ‖A.eval x₁ t - B.eval y₁ t‖ + b * ‖A.eval x₂ t - B.eval y₂ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := by gcongr
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- **Lemma `thm:convex` (`main.tex:297`), `xy`-parallel line form**: The intersection of a 3D
free-space cell `C_{i, j, k}` (`i < P, j < Q`) with any line parallel to the `xy`-plane is
convex. -/
theorem freeSpaceCell3D_convex_xy_line {P Q T i j k : ℕ} (hi : i < P) (hj : j < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε x₀ y₀ dx dy t₀ : ℝ) :
    Convex ℝ (freeSpaceCell3D A B ε i j k ∩
      {p : ℝ × ℝ × ℝ | ∃ s : ℝ, p = (x₀ + s * dx, y₀ + s * dy, t₀)}) := by
  rintro _ ⟨h₁, ⟨s₁, rfl⟩⟩ _ ⟨h₂, ⟨s₂, rfl⟩⟩ a b ha hb hab
  have hslice := freeSpaceCell3D_convex_xy_slice hi hj A B ε t₀
    (x := (x₀ + s₁ * dx, y₀ + s₁ * dy)) h₁ (y := (x₀ + s₂ * dx, y₀ + s₂ * dy)) h₂ ha hb hab
  have ht : a * t₀ + b * t₀ = t₀ := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, a * s₁ + b * s₂, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simpa [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, ht] using hslice
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; linear_combination x₀ * hab
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    linear_combination y₀ * hab
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; exact ht

/-- **Lemma `thm:convex` (`main.tex:297`), `t`-parallel line form**: The intersection of a 3D
free-space cell `C_{i, j, k}` (`k < T`) with any line parallel to the `t`-axis is convex. -/
theorem freeSpaceCell3D_convex_t_line {P Q T i j k : ℕ} (hk : k < T)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε x₀ y₀ : ℝ) :
    Convex ℝ (freeSpaceCell3D A B ε i j k ∩
      {p : ℝ × ℝ × ℝ | p.1 = x₀ ∧ p.2.1 = y₀}) := by
  rintro ⟨x₁, y₁, t₁⟩ ⟨h₁, hx₁, hy₁⟩ ⟨x₂, y₂, t₂⟩ ⟨h₂, hx₂, hy₂⟩ a b ha hb hab
  dsimp only at hx₁ hy₁ hx₂ hy₂
  rw [hx₁, hy₁] at h₁ ⊢
  rw [hx₂, hy₂] at h₂ ⊢
  rw [mem_freeSpaceCell3D_iff, mem_freeSpace3D_iff] at h₁ h₂
  rcases h₁ with ⟨⟨hx₁P, hy₁Q, ht₁T, hnorm₁⟩, hx₁i, hy₁j, ht₁k⟩
  rcases h₂ with ⟨⟨_, _, ht₂T, hnorm₂⟩, _, _, ht₂k⟩
  have hx : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
  have hy : a * y₀ + b * y₀ = y₀ := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_freeSpaceCell3D_iff, mem_freeSpace3D_iff]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    refine ⟨⟨?_, ?_, ⟨by nlinarith [ht₁T.1, ht₂T.1], by nlinarith [ht₁T.2, ht₂T.2]⟩, ?_⟩,
        ?_, ?_, ⟨by nlinarith [ht₁k.1, ht₂k.1], by nlinarith [ht₁k.2, ht₂k.2]⟩⟩
    · simpa [hx] using hx₁P
    · simpa [hy] using hy₁Q
    · rw [hx, hy, A.eval_affine_t hk x₀ ht₁k.1 ht₁k.2 ht₂k.1 ht₂k.2 ha hb hab,
          B.eval_affine_t hk y₀ ht₁k.1 ht₁k.2 ht₂k.1 ht₂k.2 ha hb hab]
      have hlin : (a • A.eval x₀ t₁ + b • A.eval x₀ t₂) - (a • B.eval y₀ t₁ + b • B.eval y₀ t₂) =
          a • (A.eval x₀ t₁ - B.eval y₀ t₁) + b • (A.eval x₀ t₂ - B.eval y₀ t₂) := by
        rw [smul_sub, smul_sub]; abel
      rw [hlin]
      calc ‖a • (A.eval x₀ t₁ - B.eval y₀ t₁) + b • (A.eval x₀ t₂ - B.eval y₀ t₂)‖
          ≤ ‖a • (A.eval x₀ t₁ - B.eval y₀ t₁)‖ + ‖b • (A.eval x₀ t₂ - B.eval y₀ t₂)‖ :=
            norm_add_le _ _
        _ = a * ‖A.eval x₀ t₁ - B.eval y₀ t₁‖ + b * ‖A.eval x₀ t₂ - B.eval y₀ t₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * ε + b * ε := by gcongr
        _ = ε := by rw [← add_mul, hab, one_mul]
    · simpa [hx] using hx₁i
    · simpa [hy] using hy₁j
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; exact hx
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; exact hy

/-- **Lemma `thm:convexSnap` (`main.tex:307–311`)**: The 2D free space `F^{2D}_ε` equals the
intersection over the integer timestamps `t ∈ {0, ..., T}`. -/
theorem freeSpace2D_eq_iInter_nat {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    freeSpace2D A B ε =
      ⋂ t : Fin (T + 1),
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) P ∧ p.2 ∈ Set.Icc (0 : ℝ) Q ∧
          ‖A.eval p.1 (t : ℝ) - B.eval p.2 (t : ℝ)‖ ≤ ε} := by
  ext ⟨x, y⟩
  rw [mem_freeSpace2D_iff]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro ⟨hx, hy, h⟩ t
    exact ⟨hx, hy, h (t : ℝ) ⟨Nat.cast_nonneg t.1, Nat.cast_le.mpr (Nat.lt_succ_iff.mp t.2)⟩⟩
  · intro h
    have h0 := h 0
    refine ⟨h0.1, h0.2.1, fun t ht => ?_⟩
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simpa [ht0] using h0.2.2
    · obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hT ht
      have hlo := (h ⟨k, Nat.lt_succ_of_lt hk⟩).2.2
      have hhi := (h ⟨k + 1, Nat.succ_lt_succ hk⟩).2.2
      have hconv : t = (1 - (t - k)) * (k : ℝ) + (t - k) * ((k : ℝ) + 1) := by ring
      rw [hconv]
      rw [A.eval_affine_t hk x le_rfl (by linarith) (by linarith) le_rfl
            (by linarith) (by linarith) (by ring),
          B.eval_affine_t hk y le_rfl (by linarith) (by linarith) le_rfl
            (by linarith) (by linarith) (by ring)]
      have hlin : ((1 - (t - k)) • A.eval x k + (t - k) • A.eval x (k + 1)) -
          ((1 - (t - k)) • B.eval y k + (t - k) • B.eval y (k + 1)) =
          (1 - (t - k)) • (A.eval x k - B.eval y k) +
          (t - k) • (A.eval x (k + 1) - B.eval y (k + 1)) := by
        rw [smul_sub, smul_sub]; abel
      rw [hlin]
      have hhi' : ‖A.eval x ((k : ℝ) + 1) - B.eval y ((k : ℝ) + 1)‖ ≤ ε := by
        simpa [Nat.cast_add, Nat.cast_one] using hhi
      calc ‖(1 - (t - k)) • (A.eval x k - B.eval y k) +
              (t - k) • (A.eval x (k + 1) - B.eval y (k + 1))‖
          ≤ ‖(1 - (t - k)) • (A.eval x k - B.eval y k)‖ +
            ‖(t - k) • (A.eval x (k + 1) - B.eval y (k + 1))‖ := norm_add_le _ _
        _ = (1 - (t - k)) * ‖A.eval x k - B.eval y k‖ +
            (t - k) * ‖A.eval x (k + 1) - B.eval y (k + 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg (by linarith)]
        _ ≤ (1 - (t - k)) * ε + (t - k) * ε := by gcongr; linarith
        _ = ε := by ring

/-- **Lemma `thm:isctConvexCell` (`main.tex:319–321`)**: Every cell `C_{i, j}` (`i < P, j < Q`) in
the 2D free space `F^{2D}_ε` is convex. -/
theorem freeSpaceCell2D_convex {P Q T i j : ℕ} (hi : i < P) (hj : j < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    Convex ℝ (freeSpaceCell2D A B ε i j) := by
  intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  rw [mem_freeSpaceCell2D_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hx₁i, hy₁j, h₁⟩
  rcases h₂ with ⟨hx₂i, hy₂j, h₂⟩
  rw [freeSpace2D_eq_iInter_nat] at h₁ h₂ ⊢
  simp only [Set.mem_iInter, Set.mem_ofPred_eq,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₁ h₂ ⊢
  refine ⟨⟨by nlinarith [hx₁i.1, hx₂i.1], by nlinarith [hx₁i.2, hx₂i.2]⟩,
      ⟨by nlinarith [hy₁j.1, hy₂j.1], by nlinarith [hy₁j.2, hy₂j.2]⟩, fun t => ?_⟩
  have ht1 := h₁ t
  have ht2 := h₂ t
  refine ⟨⟨by nlinarith [ht1.1.1, ht2.1.1], by nlinarith [ht1.1.2, ht2.1.2]⟩,
    ⟨by nlinarith [ht1.2.1.1, ht2.2.1.1], by nlinarith [ht1.2.1.2, ht2.2.1.2]⟩, ?_⟩
  change ‖A.eval (a * x₁ + b * x₂) (t : ℝ) - B.eval (a * y₁ + b * y₂) (t : ℝ)‖ ≤ ε
  rw [A.eval_affine_x hi (t : ℝ) hx₁i.1 hx₁i.2 hx₂i.1 hx₂i.2 ha hb hab,
      B.eval_affine_x hj (t : ℝ) hy₁j.1 hy₁j.2 hy₂j.1 hy₂j.2 ha hb hab]
  have hlin : (a • A.eval x₁ t + b • A.eval x₂ t) - (a • B.eval y₁ t + b • B.eval y₂ t) =
      a • (A.eval x₁ t - B.eval y₁ t) + b • (A.eval x₂ t - B.eval y₂ t) := by
    rw [smul_sub, smul_sub]; abel
  rw [hlin]
  calc ‖a • (A.eval x₁ t - B.eval y₁ t) + b • (A.eval x₂ t - B.eval y₂ t)‖
      ≤ ‖a • (A.eval x₁ t - B.eval y₁ t)‖ + ‖b • (A.eval x₂ t - B.eval y₂ t)‖ := norm_add_le _ _
    _ = a * ‖A.eval x₁ t - B.eval y₁ t‖ + b * ‖A.eval x₂ t - B.eval y₂ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := by
        gcongr
        · exact ht1.2.2
        · exact ht2.2.2
    _ = ε := by rw [← add_mul, hab, one_mul]

end Papers.arxiv_1507_03819
