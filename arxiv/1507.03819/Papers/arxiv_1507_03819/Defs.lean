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

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for Moving Curves and Fréchet Distance

This module defines quadrilateral meshes (moving curves represented by bilinear interpolation
between grid vertices), the six classes of matchings between moving curves studied in
Buchin–Ophelders–Speckmann (`arXiv:1507.03819`, Sections 1–6), their corresponding Fréchet
distances (Equation `eq:fdX`), and the 2D and 3D free-space diagrams (Equations `eq:fsd3d`,
`eq:fsdIsct`, `eq:fsd3dMain`).

## Main definitions

* `QuadMesh`: a quadrilateral mesh of size `P × T` in a normed real vector space `E`.
* `hatBasis`, `pwlEval`, `QuadMesh.eval`: continuous piecewise-linear and bilinear evaluation.
* `MonoHomeomorph`, `BimonotonePath`: 1D monotone homeomorphisms and their bimonotone path closure.
* `SyncDynMatching`, `SyncDynBimonotone`: synchronous dynamic matchings and their path closure.
* `AsyncConstMatching`, `AsyncDynMatching`, `OrientPreservingMatching`: asynchronous and
  orientation-preserving surface matchings.
* `identityFrechetDist`, `syncConstFrechetDist`, `syncDynFrechetDist`,
  `asyncConstFrechetDist`, `asyncDynFrechetDist`, `orientPreservingFrechetDist`: the six Fréchet
  distances between moving curves.
* `freeSpace3D`, `freeSpaceCell3D`, `freeSpace2D`, `freeSpaceCell2D`: 3D and 2D free spaces.

## Main results

* `QuadMesh.continuous_eval`: bilinear mesh evaluation is jointly continuous.
* `QuadMesh.eval_cell`: exact bilinear interpolation formula on each unit cell.
* `QuadMesh.eval_grid`: exact agreement at integer grid vertices.
* `syncConstFrechetDist_eq_bimonotone`: equivalence of homeomorphism infimum and bimonotone path
  closure for synchronous constant matchings (Footnote 1).
* Monotonicity chain between the six Fréchet distances.
-/

public section

namespace Papers.arxiv_1507_03819

/-! ### Piecewise-Linear Hat Basis and Quadrilateral Meshes -/

/-- The clamped piecewise-linear hat basis function centered at grid index `i` on `[0, N]`.
For `x ∈ [k, k + 1]` with `k < N`, only `hatBasis N k x = 1 - (x - k)` and
`hatBasis N (k + 1) x = x - k` are nonzero. -/
def hatBasis (N : ℕ) (i : Fin (N + 1)) (x : ℝ) : ℝ :=
  max 0 (1 - |max 0 (min (N : ℝ) x) - (i : ℝ)|)

/-- `hatBasis` is continuous in `x`. -/
@[fun_prop]
theorem continuous_hatBasis (N : ℕ) (i : Fin (N + 1)) : Continuous (hatBasis N i) := by
  unfold hatBasis
  exact continuous_const.max
    (continuous_const.sub (((continuous_const.max (continuous_const.min continuous_id)).sub
      continuous_const).abs))

/-- `hatBasis` is always nonnegative. -/
theorem hatBasis_nonneg (N : ℕ) (i : Fin (N + 1)) (x : ℝ) : 0 ≤ hatBasis N i x :=
  le_max_left 0 _

/-- At an integer grid point `k ≤ N`, `hatBasis N i k` is `1` if `i = k` and `0` otherwise. -/
theorem hatBasis_grid (N : ℕ) (i k : Fin (N + 1)) :
    hatBasis N i (k : ℝ) = if i = k then 1 else 0 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
  have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
  unfold hatBasis
  rw [min_eq_right hkN, max_eq_right hk0]
  split_ifs with h
  · subst h
    simp
  · have hne : i.1 ≠ k.1 := fun hval => h (Fin.ext hval)
    have hge : (1 : ℝ) ≤ |(k : ℝ) - (i : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : (k.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonpos (by linarith)]
        linarith
    exact max_eq_left (by linarith)

/-- On the unit interval `[k, k + 1]` (`k < N`), `hatBasis N i x` vanishes unless `i = k` or
`i = k + 1`. -/
theorem hatBasis_eq_zero_of_not_cell {N k : ℕ} (hk : k < N) {x : ℝ}
    (hx0 : (k : ℝ) ≤ x) (hx1 : x ≤ (k : ℝ) + 1) (i : Fin (N + 1))
    (hi0 : i.1 ≠ k) (hi1 : i.1 ≠ k + 1) : hatBasis N i x = 0 := by
  have h0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx0
  have hN : x ≤ (N : ℝ) := le_trans hx1 (by exact_mod_cast Nat.succ_le_of_lt hk)
  unfold hatBasis
  rw [min_eq_right hN, max_eq_right h0]
  apply max_eq_left
  rcases lt_or_gt_of_ne hi0 with hlt | hgt
  · have : (i.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hgt' : k + 1 < i.1 := lt_of_le_of_ne (Nat.succ_le_of_lt hgt) (Ne.symm hi1)
    have : (k : ℝ) + 2 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt'
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- On `[k, k + 1]` (`k < N`), `hatBasis N ⟨k, _⟩ x = 1 - (x - k)`. -/
theorem hatBasis_cell_left {N k : ℕ} (hk : k < N) {x : ℝ}
    (hx0 : (k : ℝ) ≤ x) (hx1 : x ≤ (k : ℝ) + 1) :
    hatBasis N ⟨k, Nat.lt_succ_of_lt hk⟩ x = 1 - (x - k) := by
  have h0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx0
  have hN : x ≤ (N : ℝ) := le_trans hx1 (by exact_mod_cast Nat.succ_le_of_lt hk)
  unfold hatBasis
  rw [min_eq_right hN, max_eq_right h0]
  simp only [abs_of_nonneg (sub_nonneg.mpr hx0)]
  exact max_eq_right (by linarith)

/-- On `[k, k + 1]` (`k < N`), `hatBasis N ⟨k + 1, _⟩ x = x - k`. -/
theorem hatBasis_cell_right {N k : ℕ} (hk : k < N) {x : ℝ}
    (hx0 : (k : ℝ) ≤ x) (hx1 : x ≤ (k : ℝ) + 1) :
    hatBasis N ⟨k + 1, Nat.succ_lt_succ hk⟩ x = x - k := by
  have h0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) hx0
  have hN : x ≤ (N : ℝ) := le_trans hx1 (by exact_mod_cast Nat.succ_le_of_lt hk)
  unfold hatBasis
  rw [min_eq_right hN, max_eq_right h0]
  have hsub : x - ((k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
  rw [abs_of_nonpos hsub]
  push_cast
  have hge : (0 : ℝ) ≤ 1 - -(x - ((k : ℝ) + 1)) := by linarith
  rw [max_eq_right hge]
  ring

/-- The hat basis functions form a partition of unity on `ℝ`. -/
theorem sum_hatBasis (N : ℕ) (x : ℝ) : ∑ i : Fin (N + 1), hatBasis N i x = 1 := by
  set y : ℝ := max 0 (min (N : ℝ) x)
  have hy0 : 0 ≤ y := le_max_left 0 _
  have hyN : y ≤ (N : ℝ) := max_le (Nat.cast_nonneg N) (min_le_left _ _)
  have heq : ∀ i : Fin (N + 1), hatBasis N i x = hatBasis N i y := fun i => by
    unfold hatBasis
    rw [min_eq_right hyN, max_eq_right hy0]
  simp_rw [heq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hy : y = 0 := le_antisymm (by simpa using hyN) hy0
    simp [hy, hatBasis]
  · by_cases hytop : y = (N : ℝ)
    · rw [hytop]
      let topIdx : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      have hterm : ∀ i : Fin (N + 1),
          hatBasis N i (N : ℝ) = if i = topIdx then 1 else 0 := fun i =>
        hatBasis_grid N i topIdx
      simp_rw [hterm]
      simp
    · have hylt : y < (N : ℝ) := lt_of_le_of_ne hyN hytop
      set k : ℕ := Nat.floor y
      have hk : k < N := (Nat.floor_lt hy0).mpr hylt
      have hkx0 : (k : ℝ) ≤ y := Nat.floor_le hy0
      have hkx1 : y ≤ (k : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one y)
      let i0 : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      let i1 : Fin (N + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
      have hne : i0 ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        simp [i0, i1] at this
      rw [Finset.sum_eq_add i0 i1 hne]
      · rw [hatBasis_cell_left hk hkx0 hkx1, hatBasis_cell_right hk hkx0 hkx1]
        ring
      · intro j _ ⟨hj1, hj2⟩
        exact hatBasis_eq_zero_of_not_cell hk hkx0 hkx1 j
          (fun h => hj1 (Fin.ext h)) (fun h => hj2 (Fin.ext h))
      · intro h; exact absurd (Finset.mem_univ i0) h
      · intro h; exact absurd (Finset.mem_univ i1) h

/-- Helper: finite sums of continuous functions into a seminormed group are continuous. -/
private theorem continuous_finset_sum' {α ι E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

/-- Piecewise-linear interpolation of `N + 1` vertices in a normed real vector space `E`. -/
def pwlEval {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ)
    (v : Fin (N + 1) → E) (x : ℝ) : E :=
  ∑ i : Fin (N + 1), hatBasis N i x • v i

/-- `pwlEval` is continuous in `x`. -/
@[fun_prop]
theorem continuous_pwlEval {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (v : Fin (N + 1) → E) : Continuous (pwlEval N v) := by
  unfold pwlEval
  exact continuous_finset_sum' _ _ fun i _ => (continuous_hatBasis N i).smul continuous_const

/-- At grid vertex `k`, `pwlEval N v k = v k`. -/
theorem pwlEval_grid {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (v : Fin (N + 1) → E) (k : Fin (N + 1)) :
    pwlEval N v (k : ℝ) = v k := by
  unfold pwlEval
  simp [hatBasis_grid]

/-- `pwlEval` is invariant under clamping `x` to `[0, N]`. -/
theorem pwlEval_clamp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (v : Fin (N + 1) → E) (x : ℝ) :
    pwlEval N v x = pwlEval N v (max 0 (min (N : ℝ) x)) := by
  refine Finset.sum_congr rfl fun i _ => congrArg (· • v i) ?_
  have h0 : 0 ≤ max 0 (min (N : ℝ) x) := le_max_left _ _
  have hN : max 0 (min (N : ℝ) x) ≤ (N : ℝ) := max_le (Nat.cast_nonneg N) (min_le_left _ _)
  unfold hatBasis
  rw [min_eq_right hN, max_eq_right h0]

/-- Norm of `pwlEval` is bounded by any uniform upper bound on the vertex norms. -/
theorem norm_pwlEval_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {v : Fin (N + 1) → E} {M : ℝ} (hM : ∀ i, ‖v i‖ ≤ M) (x : ℝ) :
    ‖pwlEval N v x‖ ≤ M := by
  calc ‖∑ i : Fin (N + 1), hatBasis N i x • v i‖
      ≤ ∑ i : Fin (N + 1), ‖hatBasis N i x • v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin (N + 1), hatBasis N i x * ‖v i‖ := Finset.sum_congr rfl fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg (hatBasis_nonneg N i x)]
    _ ≤ ∑ i : Fin (N + 1), hatBasis N i x * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hM i) (hatBasis_nonneg N i x)
    _ = M := by rw [← Finset.sum_mul, sum_hatBasis, one_mul]

/-- On unit interval `[k, k + 1]` (`k < N`), `pwlEval` is exact linear interpolation. -/
theorem pwlEval_cell {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N k : ℕ} (hk : k < N) (v : Fin (N + 1) → E) {x : ℝ}
    (hx0 : (k : ℝ) ≤ x) (hx1 : x ≤ (k : ℝ) + 1) :
    pwlEval N v x =
      (1 - (x - k)) • v ⟨k, Nat.lt_succ_of_lt hk⟩ +
      (x - k) • v ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  unfold pwlEval
  let i0 : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  let i1 : Fin (N + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  rw [Finset.sum_eq_add i0 i1 hne]
  · rw [hatBasis_cell_left hk hx0 hx1, hatBasis_cell_right hk hx0 hx1]
  · intro j _ ⟨hj1, hj2⟩
    rw [hatBasis_eq_zero_of_not_cell hk hx0 hx1 j
      (fun h => hj1 (Fin.ext h)) (fun h => hj2 (Fin.ext h)), zero_smul]
  · intro h; exact absurd (Finset.mem_univ i0) h
  · intro h; exact absurd (Finset.mem_univ i1) h

/-- A quadrilateral mesh (moving curve) of size `P × T` in `E`, represented by its
`(P + 1) × (T + 1)` grid of vertices (Section 1, line 141). -/
@[ext]
structure QuadMesh (P T : ℕ) (E : Type*) where
  /-- Vertex value at position index `i ∈ {0, ..., P}` and timestamp index `j ∈ {0, ..., T}`. -/
  vertex : Fin (P + 1) → Fin (T + 1) → E

namespace QuadMesh

/-- Pointwise subtraction of two quadrilateral meshes of equal size (Section 2, line 222). -/
def sub {P T : ℕ} {E : Type*} [Sub E] (A B : QuadMesh P T E) : QuadMesh P T E where
  vertex i j := A.vertex i j - B.vertex i j

/-- Vertex values of the difference mesh `A.sub B`. -/
@[simp]
theorem sub_vertex {P T : ℕ} {E : Type*} [Sub E] (A B : QuadMesh P T E)
    (i : Fin (P + 1)) (j : Fin (T + 1)) :
    (A.sub B).vertex i j = A.vertex i j - B.vertex i j := by
  rw [sub]

/-- Bilinear evaluation of a quadrilateral mesh on `[0, P] × [0, T]` (clamped outside). -/
def eval {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) (x t : ℝ) : E :=
  ∑ i : Fin (P + 1), ∑ j : Fin (T + 1), (hatBasis P i x * hatBasis T j t) • A.vertex i j

/-- Bilinear evaluation is jointly continuous in `(x, t)`. -/
@[fun_prop]
theorem continuous_eval {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) : Continuous (fun p : ℝ × ℝ => A.eval p.1 p.2) := by
  unfold eval
  refine continuous_finset_sum' _ _ fun i _ => continuous_finset_sum' _ _ fun j _ => ?_
  have h1 : Continuous (fun p : ℝ × ℝ => hatBasis P i p.1) :=
    (continuous_hatBasis P i).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => hatBasis T j p.2) :=
    (continuous_hatBasis T j).comp continuous_snd
  exact (h1.mul h2).smul continuous_const

/-- Composition of `QuadMesh.eval` with continuous coordinate maps is continuous. -/
theorem continuous_eval_comp {P T : ℕ} {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (A : QuadMesh P T E)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => A.eval (f x) (g x)) :=
  A.continuous_eval.comp (f := fun x => (f x, g x)) (hf.prodMk hg)

/-- Bilinear evaluation is continuous in `x` for fixed `t`. -/
theorem continuous_eval_left {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) (t : ℝ) : Continuous (fun x => A.eval x t) :=
  A.continuous_eval_comp continuous_id continuous_const

/-- Bilinear evaluation is continuous in `t` for fixed `x`. -/
theorem continuous_eval_right {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) (x : ℝ) : Continuous (fun t => A.eval x t) :=
  A.continuous_eval_comp continuous_const continuous_id

/-- Evaluation of the difference mesh equals the difference of evaluations (Section 2, line 222). -/
theorem eval_sub {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : QuadMesh P T E) (x t : ℝ) :
    (A.sub B).eval x t = A.eval x t - B.eval x t := by
  simp only [eval, sub_vertex, smul_sub, Finset.sum_sub_distrib]

/-- Bilinear evaluation agrees with the vertex array at integer grid points. -/
theorem eval_grid {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) (i : Fin (P + 1)) (j : Fin (T + 1)) :
    A.eval (i : ℝ) (j : ℝ) = A.vertex i j := by
  unfold eval
  simp [hatBasis_grid]

/-- Fixing `t`, evaluation is piecewise-linear in `x`. -/
theorem eval_eq_pwlEval_x {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) (x t : ℝ) :
    A.eval x t = pwlEval P (fun i => pwlEval T (fun j => A.vertex i j) t) x := by
  unfold eval pwlEval
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul]

/-- Fixing `x`, evaluation is piecewise-linear in `t`. -/
theorem eval_eq_pwlEval_t {P T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) (x t : ℝ) :
    A.eval x t = pwlEval T (fun j => pwlEval P (fun i => A.vertex i j) x) t := by
  rw [eval, Finset.sum_comm]
  unfold pwlEval
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_smul]

/-- Exact bilinear interpolation formula on a unit cell `[i, i + 1] × [j, j + 1]`. -/
theorem eval_cell {P T i j : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hi : i < P) (hj : j < T) (A : QuadMesh P T E) {x t : ℝ}
    (hx0 : (i : ℝ) ≤ x) (hx1 : x ≤ (i : ℝ) + 1)
    (ht0 : (j : ℝ) ≤ t) (ht1 : t ≤ (j : ℝ) + 1) :
    A.eval x t =
      ((1 - (x - i)) * (1 - (t - j))) •
        A.vertex ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨j, Nat.lt_succ_of_lt hj⟩ +
      ((1 - (x - i)) * (t - j)) •
        A.vertex ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ +
      ((x - i) * (1 - (t - j))) •
        A.vertex ⟨i + 1, Nat.succ_lt_succ hi⟩ ⟨j, Nat.lt_succ_of_lt hj⟩ +
      ((x - i) * (t - j)) •
        A.vertex ⟨i + 1, Nat.succ_lt_succ hi⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
  rw [eval_eq_pwlEval_x, pwlEval_cell hi _ hx0 hx1]
  rw [pwlEval_cell hj _ ht0 ht1, pwlEval_cell hj _ ht0 ht1]
  simp only [smul_add, smul_smul, add_assoc]

/-- On a cell `[i, i + 1] × [j, j + 1]`, `A.eval x t` is affine in `x` for fixed `t`. -/
theorem eval_affine_x {P T i : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hi : i < P) (A : QuadMesh P T E) (t : ℝ) {x₁ x₂ a b : ℝ}
    (hx₁0 : (i : ℝ) ≤ x₁) (hx₁1 : x₁ ≤ (i : ℝ) + 1)
    (hx₂0 : (i : ℝ) ≤ x₂) (hx₂1 : x₂ ≤ (i : ℝ) + 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    A.eval (a * x₁ + b * x₂) t = a • A.eval x₁ t + b • A.eval x₂ t := by
  have hx0 : (i : ℝ) ≤ a * x₁ + b * x₂ := by nlinarith
  have hx1 : a * x₁ + b * x₂ ≤ (i : ℝ) + 1 := by nlinarith
  rw [eval_eq_pwlEval_x, eval_eq_pwlEval_x, eval_eq_pwlEval_x]
  rw [pwlEval_cell hi _ hx0 hx1, pwlEval_cell hi _ hx₁0 hx₁1, pwlEval_cell hi _ hx₂0 hx₂1]
  have h1 : 1 - (a * x₁ + b * x₂ - (i : ℝ)) = a * (1 - (x₁ - i)) + b * (1 - (x₂ - i)) := by
    nlinarith
  have h2 : a * x₁ + b * x₂ - (i : ℝ) = a * (x₁ - i) + b * (x₂ - i) := by
    nlinarith
  rw [h1, h2, add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  abel

/-- On a cell `[i, i + 1] × [j, j + 1]`, `A.eval x t` is affine in `t` for fixed `x`. -/
theorem eval_affine_t {P T j : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hj : j < T) (A : QuadMesh P T E) (x : ℝ) {t₁ t₂ a b : ℝ}
    (ht₁0 : (j : ℝ) ≤ t₁) (ht₁1 : t₁ ≤ (j : ℝ) + 1)
    (ht₂0 : (j : ℝ) ≤ t₂) (ht₂1 : t₂ ≤ (j : ℝ) + 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    A.eval x (a * t₁ + b * t₂) = a • A.eval x t₁ + b • A.eval x t₂ := by
  have ht0 : (j : ℝ) ≤ a * t₁ + b * t₂ := by nlinarith
  have ht1 : a * t₁ + b * t₂ ≤ (j : ℝ) + 1 := by nlinarith
  rw [eval_eq_pwlEval_t, eval_eq_pwlEval_t, eval_eq_pwlEval_t]
  rw [pwlEval_cell hj _ ht0 ht1, pwlEval_cell hj _ ht₁0 ht₁1, pwlEval_cell hj _ ht₂0 ht₂1]
  have h1 : 1 - (a * t₁ + b * t₂ - (j : ℝ)) = a * (1 - (t₁ - j)) + b * (1 - (t₂ - j)) := by
    nlinarith
  have h2 : a * t₁ + b * t₂ - (j : ℝ) = a * (t₁ - j) + b * (t₂ - j) := by
    nlinarith
  rw [h1, h2, add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  abel

end QuadMesh

/-! ### Parameter Spaces and the Six Classes of Matchings -/

/-- Closed parameter interval `[0, N]` for a curve or time axis of size `N`. -/
abbrev ParamIcc (N : ℕ) : Type := Set.Icc (0 : ℝ) (N : ℝ)

/-- Zero endpoint of `ParamIcc N`. -/
def paramZero (N : ℕ) : ParamIcc N := ⟨0, le_rfl, Nat.cast_nonneg N⟩

/-- Upper endpoint `N` of `ParamIcc N`. -/
def paramEnd (N : ℕ) : ParamIcc N := ⟨N, Nat.cast_nonneg N, le_rfl⟩

/-- Value of `paramZero N`. -/
@[simp]
theorem paramZero_val (N : ℕ) : (paramZero N).1 = 0 := by
  rw [paramZero]

/-- Value of `paramEnd N`. -/
@[simp]
theorem paramEnd_val (N : ℕ) : (paramEnd N).1 = (N : ℝ) := by
  rw [paramEnd]

/-- Clamp a real number into `ParamIcc N`. -/
def clampParam (N : ℕ) (x : ℝ) : ParamIcc N :=
  ⟨max 0 (min (N : ℝ) x), le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_left _ _)⟩

/-- `clampParam N` is continuous. -/
@[fun_prop]
theorem continuous_clampParam (N : ℕ) : Continuous (clampParam N) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- `clampParam N` is the identity on `[0, N]`. -/
theorem clampParam_eq {N : ℕ} (x : ParamIcc N) : clampParam N x.1 = x := by
  apply Subtype.ext
  change max 0 (min (N : ℝ) x.1) = x.1
  rw [min_eq_right x.2.2, max_eq_right x.2.1]

/-- A strictly increasing homeomorphism between parameter intervals `[0, P]` and `[0, Q]`. -/
@[ext]
structure MonoHomeomorph (P Q : ℕ) where
  /-- The underlying homeomorphism `[0, P] ≃ₜ [0, Q]`. -/
  toHomeomorph : ParamIcc P ≃ₜ ParamIcc Q
  /-- Strict monotonicity (orientation preservation in 1D). -/
  strictMono' : StrictMono toHomeomorph

namespace MonoHomeomorph

/-- Evaluation of a `MonoHomeomorph` as a point in `[0, Q]`. -/
def apply {P Q : ℕ} (π : MonoHomeomorph P Q) (x : ParamIcc P) : ParamIcc Q :=
  π.toHomeomorph x

/-- Continuity of `MonoHomeomorph.apply`. -/
@[fun_prop]
theorem continuous_apply {P Q : ℕ} (π : MonoHomeomorph P Q) : Continuous π.apply :=
  π.toHomeomorph.continuous

/-- The identity `MonoHomeomorph` on `[0, P]`. -/
def refl (P : ℕ) : MonoHomeomorph P P where
  toHomeomorph := Homeomorph.refl (ParamIcc P)
  strictMono' := strictMono_id

/-- Value of `MonoHomeomorph.refl`. -/
@[simp]
theorem refl_apply (P : ℕ) (x : ParamIcc P) : (refl P).apply x = x := by
  rw [refl, apply]; rfl

/-- Any `MonoHomeomorph` sends `0` to `0`. -/
theorem map_zero {P Q : ℕ} (π : MonoHomeomorph P Q) : π.apply (paramZero P) = paramZero Q := by
  obtain ⟨x, hx⟩ := π.toHomeomorph.surjective (paramZero Q)
  have hle : paramZero P ≤ x := x.2.1
  have h1 : π.apply (paramZero P) ≤ paramZero Q := hx ▸ π.strictMono'.monotone hle
  have h2 : paramZero Q ≤ π.apply (paramZero P) := (π.apply (paramZero P)).2.1
  exact le_antisymm h1 h2

/-- Any `MonoHomeomorph` sends `P` to `Q`. -/
theorem map_end {P Q : ℕ} (π : MonoHomeomorph P Q) : π.apply (paramEnd P) = paramEnd Q := by
  obtain ⟨x, hx⟩ := π.toHomeomorph.surjective (paramEnd Q)
  have hle : x ≤ paramEnd P := x.2.2
  have h1 : paramEnd Q ≤ π.apply (paramEnd P) := hx ▸ π.strictMono'.monotone hle
  have h2 : π.apply (paramEnd P) ≤ paramEnd Q := (π.apply (paramEnd P)).2.2
  exact le_antisymm h2 h1

/-- Linear rescaling homeomorphism `[0, P] ≃ₜ [0, Q]` for `0 < P` and `0 < Q`. -/
noncomputable def linear {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) : MonoHomeomorph P Q :=
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  { toHomeomorph :=
      { toFun := fun x => ⟨(Q : ℝ) / (P : ℝ) * x.1,
          mul_nonneg (div_nonneg hQr.le hPr.le) x.2.1,
          by
            have := mul_le_mul_of_nonneg_left x.2.2 (div_nonneg hQr.le hPr.le)
            rwa [div_mul_cancel₀ _ hPr.ne'] at this⟩
        invFun := fun y => ⟨(P : ℝ) / (Q : ℝ) * y.1,
          mul_nonneg (div_nonneg hPr.le hQr.le) y.2.1,
          by
            have := mul_le_mul_of_nonneg_left y.2.2 (div_nonneg hPr.le hQr.le)
            rwa [div_mul_cancel₀ _ hQr.ne'] at this⟩
        left_inv := fun x => Subtype.ext (by field_simp [hPr.ne', hQr.ne'])
        right_inv := fun y => Subtype.ext (by field_simp [hPr.ne', hQr.ne'])
        continuous_toFun :=
          Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
        continuous_invFun :=
          Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _ }
    strictMono' := fun x y hxy => by
      change (Q : ℝ) / (P : ℝ) * x.1 < (Q : ℝ) / (P : ℝ) * y.1
      exact mul_lt_mul_of_pos_left hxy (div_pos hQr hPr) }

/-- Construct a `MonoHomeomorph` from a continuous strictly increasing map `[0, P] → [0, Q]`
matching endpoints. -/
noncomputable def ofStrictMono {P Q : ℕ} (f : ParamIcc P → ParamIcc Q)
    (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hf0 : f (paramZero P) = paramZero Q) (hf1 : f (paramEnd P) = paramEnd Q) :
    MonoHomeomorph P Q := by
  have hsurj : Function.Surjective f := by
    intro y
    let g : ℝ → ℝ := fun x => (f (clampParam P x)).1
    have hcontOn : ContinuousOn g (Set.Icc 0 P) :=
      (continuous_subtype_val.comp (hf_cont.comp (continuous_clampParam P))).continuousOn
    have h0val : g 0 = 0 := by
      change (f (clampParam P (paramZero P).1)).1 = 0
      rw [clampParam_eq, hf0, paramZero_val]
    have h1val : g P = Q := by
      change (f (clampParam P (paramEnd P).1)).1 = Q
      rw [clampParam_eq, hf1, paramEnd_val]
    have hy : y.1 ∈ Set.Icc (g 0) (g P) := by
      rw [h0val, h1val]; exact y.2
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (Nat.cast_nonneg P) hcontOn hy
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    have := clampParam_eq (⟨x, hx⟩ : ParamIcc P)
    simpa [g, this] using hfx
  have hbij : Function.Bijective f := ⟨hf_mono.injective, hsurj⟩
  exact
    { toHomeomorph := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf_cont
      strictMono' := hf_mono }

/-- Evaluation of `ofStrictMono`. -/
theorem ofStrictMono_apply {P Q : ℕ} (f : ParamIcc P → ParamIcc Q)
    (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hf0 : f (paramZero P) = paramZero Q) (hf1 : f (paramEnd P) = paramEnd Q) (x : ParamIcc P) :
    (ofStrictMono f hf_cont hf_mono hf0 hf1).apply x = f x := by
  rw [apply, ofStrictMono]; rfl

end MonoHomeomorph

/-- A continuous bimonotone path from `(0, 0)` to `(P, Q)` in `[0, P] × [0, Q]`, representing an
element of the closure of 1D matchings (Section 3, Footnote 1). -/
@[ext]
structure BimonotonePath (P Q : ℕ) where
  /-- First coordinate along `[0, P]`. -/
  fst : ParamIcc 1 → ℝ
  /-- Second coordinate along `[0, Q]`. -/
  snd : ParamIcc 1 → ℝ
  /-- Continuity of the first coordinate. -/
  fst_continuous : Continuous fst
  /-- Continuity of the second coordinate. -/
  snd_continuous : Continuous snd
  /-- Monotonicity of the first coordinate. -/
  mono_fst : Monotone fst
  /-- Monotonicity of the second coordinate. -/
  mono_snd : Monotone snd
  /-- Starts at `x = 0`. -/
  fst_zero : fst (paramZero 1) = 0
  /-- Starts at `y = 0`. -/
  snd_zero : snd (paramZero 1) = 0
  /-- Ends at `x = P`. -/
  fst_one : fst (paramEnd 1) = P
  /-- Ends at `y = Q`. -/
  snd_one : snd (paramEnd 1) = Q

namespace BimonotonePath

/-- First coordinate lies in `[0, P]`. -/
theorem fst_mem {P Q : ℕ} (γ : BimonotonePath P Q) (s : ParamIcc 1) :
    γ.fst s ∈ Set.Icc (0 : ℝ) P :=
  ⟨γ.fst_zero ▸ γ.mono_fst s.2.1, γ.fst_one ▸ γ.mono_fst s.2.2⟩

/-- Second coordinate lies in `[0, Q]`. -/
theorem snd_mem {P Q : ℕ} (γ : BimonotonePath P Q) (s : ParamIcc 1) :
    γ.snd s ∈ Set.Icc (0 : ℝ) Q :=
  ⟨γ.snd_zero ▸ γ.mono_snd s.2.1, γ.snd_one ▸ γ.mono_snd s.2.2⟩

/-- Embed a `MonoHomeomorph` as a `BimonotonePath`. -/
def ofMonoHomeomorph {P Q : ℕ} (π : MonoHomeomorph P Q) : BimonotonePath P Q where
  fst s := (P : ℝ) * s.1
  snd s := (π.apply ⟨(P : ℝ) * s.1,
    mul_nonneg (Nat.cast_nonneg P) s.2.1,
    by simpa using mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg P)⟩).1
  fst_continuous := continuous_const.mul continuous_subtype_val
  snd_continuous :=
    continuous_subtype_val.comp (π.continuous_apply.comp
      (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _))
  mono_fst := fun _ _ h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P)
  mono_snd := fun _ _ h =>
    π.strictMono'.monotone (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P))
  fst_zero := by simp
  snd_zero := by
    have h0 : (⟨(P : ℝ) * (paramZero 1).1,
        mul_nonneg (Nat.cast_nonneg P) (paramZero 1).2.1,
        by simp⟩ : ParamIcc P) = paramZero P := by
      apply Subtype.ext; simp
    rw [h0, π.map_zero, paramZero_val]
  fst_one := by simp
  snd_one := by
    have h1 : (⟨(P : ℝ) * (paramEnd 1).1,
        mul_nonneg (Nat.cast_nonneg P) (paramEnd 1).2.1,
        by simp⟩ : ParamIcc P) = paramEnd P := by
      apply Subtype.ext; simp
    rw [h1, π.map_end, paramEnd_val]

/-- First coordinate of `ofMonoHomeomorph`. -/
@[simp]
theorem ofMonoHomeomorph_fst {P Q : ℕ} (π : MonoHomeomorph P Q) (s : ParamIcc 1) :
    (ofMonoHomeomorph π).fst s = (P : ℝ) * s.1 := by
  rw [ofMonoHomeomorph]

/-- Second coordinate of `ofMonoHomeomorph`. -/
@[simp]
theorem ofMonoHomeomorph_snd {P Q : ℕ} (π : MonoHomeomorph P Q) (s : ParamIcc 1) :
    (ofMonoHomeomorph π).snd s = (π.apply ⟨(P : ℝ) * s.1,
      mul_nonneg (Nat.cast_nonneg P) s.2.1,
      by simpa using mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg P)⟩).1 := by
  rw [ofMonoHomeomorph]

/-- Perturbed coordinate `(1 - θ) * f s + θ * N * s` as a `MonoHomeomorph 1 N`. -/
private noncomputable def perturbMonoHomeo {N : ℕ} (hN : 0 < N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (f : ParamIcc 1 → ℝ)
    (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hf0 : f (paramZero 1) = 0) (hf1 : f (paramEnd 1) = N) :
    MonoHomeomorph 1 N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf_mem : ∀ s : ParamIcc 1, f s ∈ Set.Icc (0 : ℝ) N := fun s =>
    ⟨hf0 ▸ hf_mono s.2.1, hf1 ▸ hf_mono s.2.2⟩
  let g : ParamIcc 1 → ParamIcc N := fun s =>
    ⟨(1 - θ) * f s + θ * ((N : ℝ) * s.1),
      by
        have h1 : 0 ≤ (1 - θ) * f s := mul_nonneg (by linarith) (hf_mem s).1
        have h2 : 0 ≤ θ * ((N : ℝ) * s.1) := mul_nonneg hθ0.le (mul_nonneg hNr.le s.2.1)
        linarith,
      by
        have h1 : (1 - θ) * f s ≤ (1 - θ) * N :=
          mul_le_mul_of_nonneg_left (hf_mem s).2 (by linarith)
        have h2 : θ * ((N : ℝ) * s.1) ≤ θ * N := by
          have : (N : ℝ) * s.1 ≤ N := by
            have := mul_le_mul_of_nonneg_left s.2.2 hNr.le; simpa using this
          exact mul_le_mul_of_nonneg_left this hθ0.le
        linarith⟩
  refine MonoHomeomorph.ofStrictMono g
    (Continuous.subtype_mk ((continuous_const.mul hf_cont).add
      (continuous_const.mul (continuous_const.mul continuous_subtype_val))) _)
    (fun s₁ s₂ hlt => by
      change (1 - θ) * f s₁ + θ * ((N : ℝ) * s₁.1) < (1 - θ) * f s₂ + θ * ((N : ℝ) * s₂.1)
      have h1 : f s₁ ≤ f s₂ := hf_mono hlt.le
      have h1' : (1 - θ) * f s₁ ≤ (1 - θ) * f s₂ := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h2 : (N : ℝ) * s₁.1 < (N : ℝ) * s₂.1 :=
        mul_lt_mul_of_pos_left (show s₁.1 < s₂.1 from hlt) hNr
      have h2' : θ * ((N : ℝ) * s₁.1) < θ * ((N : ℝ) * s₂.1) := mul_lt_mul_of_pos_left h2 hθ0
      linarith)
    (Subtype.ext (by simp [g, hf0]))
    (Subtype.ext (by simp [g, hf1]; ring))

/-- Distance bound for `perturbMonoHomeo`. -/
private theorem perturbMonoHomeo_dist {N : ℕ} (hN : 0 < N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (f : ParamIcc 1 → ℝ)
    (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hf0 : f (paramZero 1) = 0) (hf1 : f (paramEnd 1) = N) (s : ParamIcc 1) :
    |((perturbMonoHomeo hN hθ0 hθ1 f hf_cont hf_mono hf0 hf1).apply s).1 - f s| ≤ θ * N := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hf_mem : f s ∈ Set.Icc (0 : ℝ) N := ⟨hf0 ▸ hf_mono s.2.1, hf1 ▸ hf_mono s.2.2⟩
  have hval : ((perturbMonoHomeo hN hθ0 hθ1 f hf_cont hf_mono hf0 hf1).apply s).1 =
      (1 - θ) * f s + θ * ((N : ℝ) * s.1) := rfl
  rw [hval]
  have hdiff : ((1 - θ) * f s + θ * ((N : ℝ) * s.1)) - f s = θ * ((N : ℝ) * s.1 - f s) := by ring
  rw [hdiff, abs_mul, abs_of_pos hθ0]
  have hNs0 : 0 ≤ (N : ℝ) * s.1 := mul_nonneg hNr s.2.1
  have hNsN : (N : ℝ) * s.1 ≤ N := by
    have := mul_le_mul_of_nonneg_left s.2.2 hNr; simpa using this
  have hbound : |(N : ℝ) * s.1 - f s| ≤ N :=
    abs_le.mpr ⟨by linarith [hf_mem.2], by linarith [hf_mem.1]⟩
  exact mul_le_mul_of_nonneg_left hbound hθ0.le

/-- Perturbing a `BimonotonePath` by `θ ∈ (0, 1)` produces a `MonoHomeomorph` together with
a common parameterization within `θ * max P Q` of `(γ.fst, γ.snd)`. -/
theorem exists_perturb_pair {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (γ : BimonotonePath P Q) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ π : MonoHomeomorph P Q, ∀ p : ParamIcc P, ∃ s : ParamIcc 1,
      |p.1 - γ.fst s| ≤ θ * P ∧ |(π.apply p).1 - γ.snd s| ≤ θ * Q := by
  let eα := perturbMonoHomeo hP hθ0 hθ1 γ.fst γ.fst_continuous γ.mono_fst γ.fst_zero γ.fst_one
  let eβ := perturbMonoHomeo hQ hθ0 hθ1 γ.snd γ.snd_continuous γ.mono_snd γ.snd_zero γ.snd_one
  let π : MonoHomeomorph P Q :=
    { toHomeomorph := eα.toHomeomorph.symm.trans eβ.toHomeomorph
      strictMono' := fun p₁ p₂ hlt => by
        have hsymm : eα.toHomeomorph.symm p₁ < eα.toHomeomorph.symm p₂ := by
          by_contra hge
          push Not at hge
          have := eα.strictMono'.monotone hge
          simp only [Homeomorph.apply_symm_apply] at this
          exact not_lt_of_ge this hlt
        exact eβ.strictMono' hsymm }
  refine ⟨π, fun p => ?_⟩
  set s := eα.toHomeomorph.symm p
  refine ⟨s, ?_, ?_⟩
  · have hp : p = eα.apply s := (eα.toHomeomorph.apply_symm_apply p).symm
    rw [hp]
    exact perturbMonoHomeo_dist hP hθ0 hθ1 γ.fst γ.fst_continuous γ.mono_fst γ.fst_zero γ.fst_one s
  · exact perturbMonoHomeo_dist hQ hθ0 hθ1 γ.snd γ.snd_continuous γ.mono_snd γ.snd_zero γ.snd_one s

end BimonotonePath

/-- A synchronous dynamic matching `μ(p, t) = (π_t(p), t)` between `[0, P] × [0, T]` and
`[0, Q] × [0, T]` (Section 4, lines 370–372). -/
@[ext]
structure SyncDynMatching (P Q T : ℕ) where
  /-- Underlying homeomorphism of parameter rectangles. -/
  toHomeomorph : (ParamIcc P × ParamIcc T) ≃ₜ (ParamIcc Q × ParamIcc T)
  /-- Time is matched by the identity. -/
  snd_eq : ∀ p t, (toHomeomorph (p, t)).2 = t
  /-- Positional matching is strictly increasing at every timestamp `t`. -/
  strictMono_fst : ∀ t, StrictMono (fun p => (toHomeomorph (p, t)).1)

namespace SyncDynMatching

/-- The positional matching `π_t(p)` at timestamp `t`. -/
def pos {P Q T : ℕ} (μ : SyncDynMatching P Q T) (p : ParamIcc P) (t : ParamIcc T) : ParamIcc Q :=
  (μ.toHomeomorph (p, t)).1

/-- A constant positional homeomorphism induces a synchronous dynamic matching. -/
def ofMonoHomeomorph {P Q : ℕ} (T : ℕ) (π : MonoHomeomorph P Q) : SyncDynMatching P Q T where
  toHomeomorph := Homeomorph.prodCongr π.toHomeomorph (Homeomorph.refl (ParamIcc T))
  snd_eq _ _ := rfl
  strictMono_fst _ := π.strictMono'

/-- At every timestamp `t`, `μ.pos` maps `0` to `0`. -/
theorem pos_zero {P Q T : ℕ} (μ : SyncDynMatching P Q T) (t : ParamIcc T) :
    μ.pos (paramZero P) t = paramZero Q := by
  obtain ⟨⟨p, t'⟩, hpt⟩ := μ.toHomeomorph.surjective (paramZero Q, t)
  have ht : t' = t := by
    have := congrArg Prod.snd hpt
    simpa [μ.snd_eq] using this
  subst t'
  have hp : μ.pos p t = paramZero Q := congrArg Prod.fst hpt
  exact le_antisymm (hp ▸ (μ.strictMono_fst t).monotone p.2.1) (μ.pos (paramZero P) t).2.1

/-- At every timestamp `t`, `μ.pos` maps `P` to `Q`. -/
theorem pos_end {P Q T : ℕ} (μ : SyncDynMatching P Q T) (t : ParamIcc T) :
    μ.pos (paramEnd P) t = paramEnd Q := by
  obtain ⟨⟨p, t'⟩, hpt⟩ := μ.toHomeomorph.surjective (paramEnd Q, t)
  have ht : t' = t := by
    have := congrArg Prod.snd hpt
    simpa [μ.snd_eq] using this
  subst t'
  have hp : μ.pos p t = paramEnd Q := congrArg Prod.fst hpt
  exact le_antisymm (μ.pos (paramEnd P) t).2.2 (hp ▸ (μ.strictMono_fst t).monotone p.2.2)

end SyncDynMatching

/-- A continuous family of bimonotone paths over time `[0, T]`, representing a synchronous dynamic
matching in the closure of matchings (Section 4, Footnote 1). -/
@[ext]
structure SyncDynBimonotone (P Q T : ℕ) where
  /-- First positional coordinate `α(s, t) ∈ [0, P]`. -/
  fst : ParamIcc 1 × ParamIcc T → ℝ
  /-- Second positional coordinate `β(s, t) ∈ [0, Q]`. -/
  snd : ParamIcc 1 × ParamIcc T → ℝ
  /-- Joint continuity of `α`. -/
  fst_continuous : Continuous fst
  /-- Joint continuity of `β`. -/
  snd_continuous : Continuous snd
  /-- Monotonicity of `α(·, t)` at each timestamp `t`. -/
  mono_fst : ∀ t, Monotone (fun s => fst (s, t))
  /-- Monotonicity of `β(·, t)` at each timestamp `t`. -/
  mono_snd : ∀ t, Monotone (fun s => snd (s, t))
  /-- Left endpoint `α(0, t) = 0`. -/
  fst_zero : ∀ t, fst (paramZero 1, t) = 0
  /-- Left endpoint `β(0, t) = 0`. -/
  snd_zero : ∀ t, snd (paramZero 1, t) = 0
  /-- Right endpoint `α(1, t) = P`. -/
  fst_one : ∀ t, fst (paramEnd 1, t) = P
  /-- Right endpoint `β(1, t) = Q`. -/
  snd_one : ∀ t, snd (paramEnd 1, t) = Q

namespace SyncDynBimonotone

/-- First coordinate lies in `[0, P]`. -/
theorem fst_mem {P Q T : ℕ} (Γ : SyncDynBimonotone P Q T) (s : ParamIcc 1) (t : ParamIcc T) :
    Γ.fst (s, t) ∈ Set.Icc (0 : ℝ) P :=
  ⟨Γ.fst_zero t ▸ Γ.mono_fst t s.2.1, Γ.fst_one t ▸ Γ.mono_fst t s.2.2⟩

/-- Second coordinate lies in `[0, Q]`. -/
theorem snd_mem {P Q T : ℕ} (Γ : SyncDynBimonotone P Q T) (s : ParamIcc 1) (t : ParamIcc T) :
    Γ.snd (s, t) ∈ Set.Icc (0 : ℝ) Q :=
  ⟨Γ.snd_zero t ▸ Γ.mono_snd t s.2.1, Γ.snd_one t ▸ Γ.mono_snd t s.2.2⟩

/-- Embed a `SyncDynMatching` as a `SyncDynBimonotone`. -/
def ofSyncDynMatching {P Q T : ℕ} (μ : SyncDynMatching P Q T) : SyncDynBimonotone P Q T where
  fst x := (P : ℝ) * x.1.1
  snd x := (μ.pos ⟨(P : ℝ) * x.1.1,
    mul_nonneg (Nat.cast_nonneg P) x.1.2.1,
    by simpa using mul_le_mul_of_nonneg_left x.1.2.2 (Nat.cast_nonneg P)⟩ x.2).1
  fst_continuous := continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  snd_continuous := by
    have hmap : Continuous (fun x : ParamIcc 1 × ParamIcc T =>
        ((⟨(P : ℝ) * x.1.1, mul_nonneg (Nat.cast_nonneg P) x.1.2.1,
          by simpa using mul_le_mul_of_nonneg_left x.1.2.2 (Nat.cast_nonneg P)⟩ : ParamIcc P),
         x.2)) :=
      (Continuous.subtype_mk
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) _).prodMk
        continuous_snd
    exact continuous_subtype_val.comp (continuous_fst.comp (μ.toHomeomorph.continuous.comp hmap))
  mono_fst _ _ _ h := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P)
  mono_snd t _ _ h :=
    (μ.strictMono_fst t).monotone (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P))
  fst_zero _ := by simp
  snd_zero t := by
    have h0 : (⟨(P : ℝ) * (paramZero 1).1,
        mul_nonneg (Nat.cast_nonneg P) (paramZero 1).2.1,
        by simp⟩ : ParamIcc P) = paramZero P := by
      apply Subtype.ext; simp
    rw [h0, μ.pos_zero, paramZero_val]
  fst_one _ := by simp
  snd_one t := by
    have h1 : (⟨(P : ℝ) * (paramEnd 1).1,
        mul_nonneg (Nat.cast_nonneg P) (paramEnd 1).2.1,
        by simp⟩ : ParamIcc P) = paramEnd P := by
      apply Subtype.ext; simp
    rw [h1, μ.pos_end, paramEnd_val]

end SyncDynBimonotone

/-- An asynchronous constant matching `μ(p, t) = (π(p), τ(t))` (Section 5, line 612). -/
@[ext]
structure AsyncConstMatching (P Q T₁ T₂ : ℕ) where
  /-- Constant positional reparameterization `π : [0, P] ≃ₜ [0, Q]`. -/
  pos : MonoHomeomorph P Q
  /-- Temporal reparameterization `τ : [0, T₁] ≃ₜ [0, T₂]`. -/
  time : MonoHomeomorph T₁ T₂

/-- An asynchronous dynamic matching `μ(p, t) = (π_t(p), τ(t))` (Section 5, line 613). -/
@[ext]
structure AsyncDynMatching (P Q T₁ T₂ : ℕ) where
  /-- Continuous time-varying positional matching `π_t : [0, P] ≃ₜ [0, Q]`. -/
  posFamily : SyncDynMatching P Q T₁
  /-- Temporal reparameterization `τ : [0, T₁] ≃ₜ [0, T₂]`. -/
  time : MonoHomeomorph T₁ T₂

/-- Embed an `AsyncConstMatching` into `AsyncDynMatching`. -/
def AsyncDynMatching.ofAsyncConst {P Q T₁ T₂ : ℕ}
    (μ : AsyncConstMatching P Q T₁ T₂) : AsyncDynMatching P Q T₁ T₂ where
  posFamily := SyncDynMatching.ofMonoHomeomorph T₁ μ.pos
  time := μ.time

/-- An orientation-preserving corner-aligned homeomorphism between parameter rectangles
`[0, P] × [0, T₁]` and `[0, Q] × [0, T₂]` (Section 1 line 204, Section 5.1 line 700). -/
@[ext]
structure OrientPreservingMatching (P Q T₁ T₂ : ℕ) where
  /-- The underlying homeomorphism of parameter rectangles. -/
  toHomeomorph : (ParamIcc P × ParamIcc T₁) ≃ₜ (ParamIcc Q × ParamIcc T₂)
  /-- Bottom edge maps into bottom edge. -/
  map_bottom : ∀ p, (toHomeomorph (p, paramZero T₁)).2 = paramZero T₂
  /-- Top edge maps into top edge. -/
  map_top : ∀ p, (toHomeomorph (p, paramEnd T₁)).2 = paramEnd T₂
  /-- Left edge maps into left edge. -/
  map_left : ∀ t, (toHomeomorph (paramZero P, t)).1 = paramZero Q
  /-- Right edge maps into right edge. -/
  map_right : ∀ t, (toHomeomorph (paramEnd P, t)).1 = paramEnd Q

namespace OrientPreservingMatching

/-- Corner alignment at `(0, 0)`. -/
theorem map_zero_zero {P Q T₁ T₂ : ℕ} (μ : OrientPreservingMatching P Q T₁ T₂) :
    μ.toHomeomorph (paramZero P, paramZero T₁) = (paramZero Q, paramZero T₂) :=
  Prod.ext (μ.map_left _) (μ.map_bottom _)

/-- Corner alignment at `(P, 0)`. -/
theorem map_end_zero {P Q T₁ T₂ : ℕ} (μ : OrientPreservingMatching P Q T₁ T₂) :
    μ.toHomeomorph (paramEnd P, paramZero T₁) = (paramEnd Q, paramZero T₂) :=
  Prod.ext (μ.map_right _) (μ.map_bottom _)

/-- Corner alignment at `(0, T₁)`. -/
theorem map_zero_end {P Q T₁ T₂ : ℕ} (μ : OrientPreservingMatching P Q T₁ T₂) :
    μ.toHomeomorph (paramZero P, paramEnd T₁) = (paramZero Q, paramEnd T₂) :=
  Prod.ext (μ.map_left _) (μ.map_top _)

/-- Corner alignment at `(P, T₁)`. -/
theorem map_end_end {P Q T₁ T₂ : ℕ} (μ : OrientPreservingMatching P Q T₁ T₂) :
    μ.toHomeomorph (paramEnd P, paramEnd T₁) = (paramEnd Q, paramEnd T₂) :=
  Prod.ext (μ.map_right _) (μ.map_top _)

/-- Helper: a continuous injective function `g : ParamIcc N → ℝ` with `g 0 ≤ g x` is strictly
increasing. -/
private theorem strictMono_of_continuous_injective_min_zero {N : ℕ}
    (g : ParamIcc N → ℝ) (hcont : Continuous g) (hinj : Function.Injective g)
    (hmin : ∀ x, g (paramZero N) ≤ g x) : StrictMono g := by
  intro p₁ p₂ hlt
  by_contra hge
  push Not at hge
  have hlt' : g p₂ < g p₁ := lt_of_le_of_ne hge (fun h => hlt.ne (hinj h.symm))
  let h : ℝ → ℝ := fun x => g (clampParam N x)
  have hcontOn : ContinuousOn h (Set.Icc 0 p₁.1) :=
    (hcont.comp (continuous_clampParam N)).continuousOn
  have h0eq : h 0 = g (paramZero N) := by
    change g (clampParam N (paramZero N).1) = g (paramZero N)
    rw [clampParam_eq]
  have h1eq : h p₁.1 = g p₁ := by
    change g (clampParam N p₁.1) = g p₁
    rw [clampParam_eq]
  have hmem : g p₂ ∈ Set.Icc (h 0) (h p₁.1) := by
    rw [h0eq, h1eq]; exact ⟨hmin p₂, hlt'.le⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc p₁.2.1 hcontOn hmem
  have hxN : x ∈ Set.Icc (0 : ℝ) N := ⟨hx.1, hx.2.trans p₁.2.2⟩
  have hxeq : clampParam N x = ⟨x, hxN⟩ := clampParam_eq ⟨x, hxN⟩
  have hgx' : g ⟨x, hxN⟩ = g p₂ := by simpa [h, hxeq] using hgx
  have hxp2 : (⟨x, hxN⟩ : ParamIcc N) = p₂ := hinj hgx'
  have : x = p₂.1 := congrArg Subtype.val hxp2
  linarith [hx.2, show p₁.1 < p₂.1 from hlt]

/-- The restriction of an orientation-preserving matching to the bottom edge is strictly
increasing. -/
theorem strictMono_bottom {P Q T₁ T₂ : ℕ} (μ : OrientPreservingMatching P Q T₁ T₂) :
    StrictMono (fun p => (μ.toHomeomorph (p, paramZero T₁)).1) := by
  refine strictMono_of_continuous_injective_min_zero
    (fun p => (μ.toHomeomorph (p, paramZero T₁)).1.1)
    (continuous_subtype_val.comp (continuous_fst.comp
      (μ.toHomeomorph.continuous.comp (continuous_id.prodMk continuous_const))))
    (fun p₁ p₂ h => ?_)
    (fun p => by
      have h0 : (μ.toHomeomorph (paramZero P, paramZero T₁)).1.1 = 0 := by
        rw [μ.map_left, paramZero_val]
      rw [h0]; exact (μ.toHomeomorph (p, paramZero T₁)).1.2.1)
  have h1 : (μ.toHomeomorph (p₁, paramZero T₁)).1 = (μ.toHomeomorph (p₂, paramZero T₁)).1 :=
    Subtype.ext h
  have h2 : (μ.toHomeomorph (p₁, paramZero T₁)).2 = (μ.toHomeomorph (p₂, paramZero T₁)).2 := by
    rw [μ.map_bottom, μ.map_bottom]
  exact congrArg Prod.fst (μ.toHomeomorph.injective (Prod.ext h1 h2))

/-- The restriction of an orientation-preserving matching to the left edge is strictly
increasing. -/
theorem strictMono_left {P Q T₁ T₂ : ℕ} (μ : OrientPreservingMatching P Q T₁ T₂) :
    StrictMono (fun t => (μ.toHomeomorph (paramZero P, t)).2) := by
  refine strictMono_of_continuous_injective_min_zero
    (fun t => (μ.toHomeomorph (paramZero P, t)).2.1)
    (continuous_subtype_val.comp (continuous_snd.comp
      (μ.toHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))))
    (fun t₁ t₂ h => ?_)
    (fun t => by
      have h0 : (μ.toHomeomorph (paramZero P, paramZero T₁)).2.1 = 0 := by
        rw [μ.map_bottom, paramZero_val]
      rw [h0]; exact (μ.toHomeomorph (paramZero P, t)).2.2.1)
  have h1 : (μ.toHomeomorph (paramZero P, t₁)).1 = (μ.toHomeomorph (paramZero P, t₂)).1 := by
    rw [μ.map_left, μ.map_left]
  have h2 : (μ.toHomeomorph (paramZero P, t₁)).2 = (μ.toHomeomorph (paramZero P, t₂)).2 :=
    Subtype.ext h
  exact congrArg Prod.snd (μ.toHomeomorph.injective (Prod.ext h1 h2))

/-- Embed an `AsyncDynMatching` into `OrientPreservingMatching`. -/
def ofAsyncDyn {P Q T₁ T₂ : ℕ} (μ : AsyncDynMatching P Q T₁ T₂) :
    OrientPreservingMatching P Q T₁ T₂ where
  toHomeomorph :=
    μ.posFamily.toHomeomorph.trans
      (Homeomorph.prodCongr (Homeomorph.refl (ParamIcc Q)) μ.time.toHomeomorph)
  map_bottom p := by
    change μ.time.apply (μ.posFamily.toHomeomorph (p, paramZero T₁)).2 = paramZero T₂
    rw [μ.posFamily.snd_eq, μ.time.map_zero]
  map_top p := by
    change μ.time.apply (μ.posFamily.toHomeomorph (p, paramEnd T₁)).2 = paramEnd T₂
    rw [μ.posFamily.snd_eq, μ.time.map_end]
  map_left t := by
    change μ.posFamily.pos (paramZero P) t = paramZero Q
    exact μ.posFamily.pos_zero t
  map_right t := by
    change μ.posFamily.pos (paramEnd P) t = paramEnd Q
    exact μ.posFamily.pos_end t

/-- Action of `ofAsyncDyn` on points. -/
theorem ofAsyncDyn_apply {P Q T₁ T₂ : ℕ} (μ : AsyncDynMatching P Q T₁ T₂)
    (x : ParamIcc P × ParamIcc T₁) :
    (ofAsyncDyn μ).toHomeomorph x = (μ.posFamily.pos x.1 x.2, μ.time.apply x.2) := by
  rcases x with ⟨p, t⟩
  exact Prod.ext rfl (by
    change μ.time.apply (μ.posFamily.toHomeomorph (p, t)).2 = μ.time.apply t
    rw [μ.posFamily.snd_eq])

end OrientPreservingMatching

/-! ### Matching Costs and the Six Fréchet Distances -/

section FrechetDistances

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cost `D_μ(A, B) = sup_{x ∈ [0, P] × [0, T₁]} ‖A(x) - B(μ(x))‖` of a matching `μ`
(Equation `eq:fdMu`, line 219). -/
noncomputable def matchingCost {P Q T₁ T₂ : ℕ} (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (μ : ParamIcc P × ParamIcc T₁ → ParamIcc Q × ParamIcc T₂) : ℝ :=
  sSup (Set.range fun x : ParamIcc P × ParamIcc T₁ =>
    ‖A.eval x.1.1 x.2.1 - B.eval (μ x).1.1 (μ x).2.1‖)

/-- For any continuous matching `μ`, the pointwise distances are bounded above. -/
theorem bddAbove_matchingCost_range {P Q T₁ T₂ : ℕ} (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    {μ : ParamIcc P × ParamIcc T₁ → ParamIcc Q × ParamIcc T₂} (hμ : Continuous μ) :
    BddAbove (Set.range fun x : ParamIcc P × ParamIcc T₁ =>
      ‖A.eval x.1.1 x.2.1 - B.eval (μ x).1.1 (μ x).2.1‖) := by
  have hA : Continuous (fun x : ParamIcc P × ParamIcc T₁ => A.eval x.1.1 x.2.1) :=
    A.continuous_eval_comp (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  have hB : Continuous (fun x : ParamIcc P × ParamIcc T₁ => B.eval (μ x).1.1 (μ x).2.1) :=
    B.continuous_eval_comp (continuous_subtype_val.comp (continuous_fst.comp hμ))
      (continuous_subtype_val.comp (continuous_snd.comp hμ))
  exact (isCompact_range (hA.sub hB).norm).bddAbove

/-- `matchingCost` is nonnegative for any continuous matching. -/
theorem matchingCost_nonneg {P Q T₁ T₂ : ℕ} (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    {μ : ParamIcc P × ParamIcc T₁ → ParamIcc Q × ParamIcc T₂} (hμ : Continuous μ) :
    0 ≤ matchingCost A B μ := by
  have h0 : 0 ≤ ‖A.eval 0 0 - B.eval (μ (paramZero P, paramZero T₁)).1.1
      (μ (paramZero P, paramZero T₁)).2.1‖ := norm_nonneg _
  exact le_trans h0 (le_csSup (bddAbove_matchingCost_range A B hμ)
    ⟨(paramZero P, paramZero T₁), by simp⟩)

/-- Upper-bound characterization of `matchingCost` for continuous matchings. -/
theorem matchingCost_le_iff {P Q T₁ T₂ : ℕ} (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    {μ : ParamIcc P × ParamIcc T₁ → ParamIcc Q × ParamIcc T₂} (hμ : Continuous μ) {ε : ℝ} :
    matchingCost A B μ ≤ ε ↔
      ∀ x : ParamIcc P × ParamIcc T₁,
        ‖A.eval x.1.1 x.2.1 - B.eval (μ x).1.1 (μ x).2.1‖ ≤ ε := by
  have hne : (Set.range fun x : ParamIcc P × ParamIcc T₁ =>
      ‖A.eval x.1.1 x.2.1 - B.eval (μ x).1.1 (μ x).2.1‖).Nonempty :=
    ⟨_, ⟨(paramZero P, paramZero T₁), rfl⟩⟩
  rw [matchingCost, csSup_le_iff (bddAbove_matchingCost_range A B hμ) hne]
  exact ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ => hx ▸ h x⟩

/-- Pointwise bound from `matchingCost`. -/
theorem norm_sub_le_matchingCost {P Q T₁ T₂ : ℕ} (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    {μ : ParamIcc P × ParamIcc T₁ → ParamIcc Q × ParamIcc T₂} (hμ : Continuous μ)
    (x : ParamIcc P × ParamIcc T₁) :
    ‖A.eval x.1.1 x.2.1 - B.eval (μ x).1.1 (μ x).2.1‖ ≤ matchingCost A B μ :=
  (matchingCost_le_iff A B hμ).mp le_rfl x

/-- Identity Fréchet distance `D_id(A, B)` (Section 2, Equation `eq:fdC`). -/
noncomputable def identityFrechetDist {P T : ℕ} (A B : QuadMesh P T E) : ℝ :=
  matchingCost A B id

/-- Upper-bound characterization of `identityFrechetDist`. -/
theorem identityFrechetDist_le_iff {P T : ℕ} (A B : QuadMesh P T E) {ε : ℝ} :
    identityFrechetDist A B ≤ ε ↔
      ∀ (p : ParamIcc P) (t : ParamIcc T), ‖A.eval p.1 t.1 - B.eval p.1 t.1‖ ≤ ε := by
  rw [identityFrechetDist, matchingCost_le_iff A B continuous_id]
  exact ⟨fun h p t => h (p, t), fun h ⟨p, t⟩ => h p t⟩

/-- Synchronous constant Fréchet distance (Section 3, line 256). -/
noncomputable def syncConstFrechetDist {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) : ℝ :=
  sInf (Set.range fun π : MonoHomeomorph P Q =>
    matchingCost A B (fun x => (π.apply x.1, x.2)))

/-- Synchronous dynamic Fréchet distance (Section 4, line 370). -/
noncomputable def syncDynFrechetDist {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) : ℝ :=
  sInf (Set.range fun μ : SyncDynMatching P Q T =>
    matchingCost A B μ.toHomeomorph)

/-- Asynchronous constant Fréchet distance (Section 5, line 612). -/
noncomputable def asyncConstFrechetDist {P Q T₁ T₂ : ℕ}
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) : ℝ :=
  sInf (Set.range fun μ : AsyncConstMatching P Q T₁ T₂ =>
    matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2)))

/-- Asynchronous dynamic Fréchet distance (Section 5, line 613). -/
noncomputable def asyncDynFrechetDist {P Q T₁ T₂ : ℕ}
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) : ℝ :=
  sInf (Set.range fun μ : AsyncDynMatching P Q T₁ T₂ =>
    matchingCost A B (fun x => (μ.posFamily.pos x.1 x.2, μ.time.apply x.2)))

/-- Orientation-preserving Fréchet distance (Section 5.1, line 696). -/
noncomputable def orientPreservingFrechetDist {P Q T₁ T₂ : ℕ}
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) : ℝ :=
  sInf (Set.range fun μ : OrientPreservingMatching P Q T₁ T₂ =>
    matchingCost A B μ.toHomeomorph)

/-- Cost of a 1D bimonotone path matching for synchronous constant comparison. -/
noncomputable def bimonotoneSyncConstCost {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (γ : BimonotonePath P Q) : ℝ :=
  sSup (Set.range fun x : ParamIcc 1 × ParamIcc T =>
    ‖A.eval (γ.fst x.1) x.2.1 - B.eval (γ.snd x.1) x.2.1‖)

/-- Cost of a continuous family of bimonotone paths for synchronous dynamic comparison. -/
noncomputable def bimonotoneSyncDynCost {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (Γ : SyncDynBimonotone P Q T) : ℝ :=
  sSup (Set.range fun x : ParamIcc 1 × ParamIcc T =>
    ‖A.eval (Γ.fst x) x.2.1 - B.eval (Γ.snd x) x.2.1‖)

/-- Cost of a pair of bimonotone paths `(π, τ)` for asynchronous constant comparison. -/
noncomputable def bimonotoneAsyncConstCost {P Q T₁ T₂ : ℕ}
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (π : BimonotonePath P Q) (τ : BimonotonePath T₁ T₂) : ℝ :=
  sSup (Set.range fun x : ParamIcc 1 × ParamIcc 1 =>
    ‖A.eval (π.fst x.1) (τ.fst x.2) - B.eval (π.snd x.1) (τ.snd x.2)‖)

/-- `BddAbove` for `bimonotoneSyncConstCost`. -/
theorem bddAbove_bimonotoneSyncConst {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (γ : BimonotonePath P Q) :
    BddAbove (Set.range fun x : ParamIcc 1 × ParamIcc T =>
      ‖A.eval (γ.fst x.1) x.2.1 - B.eval (γ.snd x.1) x.2.1‖) := by
  have hA : Continuous (fun x : ParamIcc 1 × ParamIcc T => A.eval (γ.fst x.1) x.2.1) :=
    A.continuous_eval_comp (γ.fst_continuous.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  have hB : Continuous (fun x : ParamIcc 1 × ParamIcc T => B.eval (γ.snd x.1) x.2.1) :=
    B.continuous_eval_comp (γ.snd_continuous.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  exact (isCompact_range (hA.sub hB).norm).bddAbove

/-- `BddAbove` for `bimonotoneSyncDynCost`. -/
theorem bddAbove_bimonotoneSyncDyn {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (Γ : SyncDynBimonotone P Q T) :
    BddAbove (Set.range fun x : ParamIcc 1 × ParamIcc T =>
      ‖A.eval (Γ.fst x) x.2.1 - B.eval (Γ.snd x) x.2.1‖) := by
  have hA : Continuous (fun x : ParamIcc 1 × ParamIcc T => A.eval (Γ.fst x) x.2.1) :=
    A.continuous_eval_comp Γ.fst_continuous (continuous_subtype_val.comp continuous_snd)
  have hB : Continuous (fun x : ParamIcc 1 × ParamIcc T => B.eval (Γ.snd x) x.2.1) :=
    B.continuous_eval_comp Γ.snd_continuous (continuous_subtype_val.comp continuous_snd)
  exact (isCompact_range (hA.sub hB).norm).bddAbove

/-- `bimonotoneSyncConstCost` upper-bound characterization. -/
theorem bimonotoneSyncConstCost_le_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (γ : BimonotonePath P Q) {ε : ℝ} :
    bimonotoneSyncConstCost A B γ ≤ ε ↔
      ∀ s : ParamIcc 1, ∀ t : ParamIcc T,
        ‖A.eval (γ.fst s) t.1 - B.eval (γ.snd s) t.1‖ ≤ ε := by
  have hne : (Set.range fun x : ParamIcc 1 × ParamIcc T =>
      ‖A.eval (γ.fst x.1) x.2.1 - B.eval (γ.snd x.1) x.2.1‖).Nonempty :=
    ⟨_, ⟨(paramZero 1, paramZero T), rfl⟩⟩
  rw [bimonotoneSyncConstCost, csSup_le_iff (bddAbove_bimonotoneSyncConst A B γ) hne]
  exact ⟨fun h s t => h _ ⟨(s, t), rfl⟩, fun h _ ⟨⟨s, t⟩, hx⟩ => hx ▸ h s t⟩

/-- `bimonotoneSyncDynCost` upper-bound characterization. -/
theorem bimonotoneSyncDynCost_le_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (Γ : SyncDynBimonotone P Q T) {ε : ℝ} :
    bimonotoneSyncDynCost A B Γ ≤ ε ↔
      ∀ s : ParamIcc 1, ∀ t : ParamIcc T,
        ‖A.eval (Γ.fst (s, t)) t.1 - B.eval (Γ.snd (s, t)) t.1‖ ≤ ε := by
  have hne : (Set.range fun x : ParamIcc 1 × ParamIcc T =>
      ‖A.eval (Γ.fst x) x.2.1 - B.eval (Γ.snd x) x.2.1‖).Nonempty :=
    ⟨_, ⟨(paramZero 1, paramZero T), rfl⟩⟩
  rw [bimonotoneSyncDynCost, csSup_le_iff (bddAbove_bimonotoneSyncDyn A B Γ) hne]
  exact ⟨fun h s t => h _ ⟨(s, t), rfl⟩, fun h _ ⟨⟨s, t⟩, hx⟩ => hx ▸ h s t⟩

/-- `bimonotoneAsyncConstCost` upper-bound characterization. -/
theorem bimonotoneAsyncConstCost_le_iff {P Q T₁ T₂ : ℕ}
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (π : BimonotonePath P Q) (τ : BimonotonePath T₁ T₂) {ε : ℝ} :
    bimonotoneAsyncConstCost A B π τ ≤ ε ↔
      ∀ s₁ s₂ : ParamIcc 1,
        ‖A.eval (π.fst s₁) (τ.fst s₂) - B.eval (π.snd s₁) (τ.snd s₂)‖ ≤ ε := by
  have hA : Continuous (fun x : ParamIcc 1 × ParamIcc 1 => A.eval (π.fst x.1) (τ.fst x.2)) :=
    A.continuous_eval_comp (π.fst_continuous.comp continuous_fst)
      (τ.fst_continuous.comp continuous_snd)
  have hB : Continuous (fun x : ParamIcc 1 × ParamIcc 1 => B.eval (π.snd x.1) (τ.snd x.2)) :=
    B.continuous_eval_comp (π.snd_continuous.comp continuous_fst)
      (τ.snd_continuous.comp continuous_snd)
  have hbdd : BddAbove (Set.range fun x : ParamIcc 1 × ParamIcc 1 =>
      ‖A.eval (π.fst x.1) (τ.fst x.2) - B.eval (π.snd x.1) (τ.snd x.2)‖) :=
    (isCompact_range (hA.sub hB).norm).bddAbove
  have hne : (Set.range fun x : ParamIcc 1 × ParamIcc 1 =>
      ‖A.eval (π.fst x.1) (τ.fst x.2) - B.eval (π.snd x.1) (τ.snd x.2)‖).Nonempty :=
    ⟨_, ⟨(paramZero 1, paramZero 1), rfl⟩⟩
  rw [bimonotoneAsyncConstCost, csSup_le_iff hbdd hne]
  exact ⟨fun h s₁ s₂ => h _ ⟨(s₁, s₂), rfl⟩, fun h _ ⟨⟨s₁, s₂⟩, hx⟩ => hx ▸ h s₁ s₂⟩

omit [NormedSpace ℝ E] in
/-- Triangle inequality combining perturbation bounds on `A` and `B`. -/
theorem norm_sub_le_of_perturb {a₁ a₂ b₁ b₂ : E} {ε η : ℝ}
    (ha : ‖a₁ - a₂‖ < η / 2) (hb : ‖b₁ - b₂‖ < η / 2) (hmid : ‖a₂ - b₂‖ ≤ ε) :
    ‖a₁ - b₁‖ ≤ ε + η := by
  have htri : a₁ - b₁ = (a₁ - a₂) + (a₂ - b₂) - (b₁ - b₂) := by abel
  rw [htri]
  calc ‖(a₁ - a₂) + (a₂ - b₂) - (b₁ - b₂)‖
      ≤ ‖(a₁ - a₂) + (a₂ - b₂)‖ + ‖b₁ - b₂‖ := norm_sub_le _ _
    _ ≤ ‖a₁ - a₂‖ + ‖a₂ - b₂‖ + ‖b₁ - b₂‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ε + η := by linarith

/-- Uniform continuity of `QuadMesh.eval` on `[0, P] × [0, T]`. -/
theorem QuadMesh.exists_uniform_delta {P T : ℕ} (A : QuadMesh P T E) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x₁ x₂ : ℝ, x₁ ∈ Set.Icc (0 : ℝ) P → x₂ ∈ Set.Icc (0 : ℝ) P →
      ∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc (0 : ℝ) T → t₂ ∈ Set.Icc (0 : ℝ) T →
      |x₁ - x₂| < δ → |t₁ - t₂| < δ → ‖A.eval x₁ t₁ - A.eval x₂ t₂‖ < η := by
  have huc : UniformContinuousOn (fun x : ℝ × ℝ => A.eval x.1 x.2)
      (Set.Icc (0 : ℝ) P ×ˢ Set.Icc (0 : ℝ) T) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      A.continuous_eval.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc η hη
  refine ⟨δ, hδ, fun x₁ x₂ hx₁ hx₂ t₁ t₂ ht₁ ht₂ hdx hdt => ?_⟩
  have hd : dist (x₁, t₁) (x₂, t₂) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hdx hdt
  simpa [dist_eq_norm] using h (x₁, t₁) ⟨hx₁, ht₁⟩ (x₂, t₂) ⟨hx₂, ht₂⟩ hd

/-! ### Nonnegativity and Monotonicity Chain Between the Six Fréchet Distances -/

/-- `syncConstFrechetDist` is bounded above by the cost of any `MonoHomeomorph`. -/
theorem syncConstFrechetDist_le {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (π : MonoHomeomorph P Q) :
    syncConstFrechetDist A B ≤ matchingCost A B (fun x => (π.apply x.1, x.2)) :=
  csInf_le ⟨0, fun _ ⟨π', hπ'⟩ => hπ' ▸ matchingCost_nonneg A B
    ((π'.continuous_apply.comp continuous_fst).prodMk continuous_snd)⟩ ⟨π, rfl⟩

/-- `syncDynFrechetDist` is bounded above by the cost of any `SyncDynMatching`. -/
theorem syncDynFrechetDist_le {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (μ : SyncDynMatching P Q T) :
    syncDynFrechetDist A B ≤ matchingCost A B μ.toHomeomorph :=
  csInf_le ⟨0, fun _ ⟨μ', hμ'⟩ => hμ' ▸ matchingCost_nonneg A B μ'.toHomeomorph.continuous⟩ ⟨μ, rfl⟩

/-- `asyncConstFrechetDist` is bounded above by the cost of any `AsyncConstMatching`. -/
theorem asyncConstFrechetDist_le {P Q T₁ T₂ : ℕ} (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (μ : AsyncConstMatching P Q T₁ T₂) :
    asyncConstFrechetDist A B ≤
      matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2)) :=
  csInf_le ⟨0, fun _ ⟨μ', hμ'⟩ => hμ' ▸ matchingCost_nonneg A B
    ((μ'.pos.continuous_apply.comp continuous_fst).prodMk
      (μ'.time.continuous_apply.comp continuous_snd))⟩ ⟨μ, rfl⟩

/-- `asyncDynFrechetDist` is bounded above by the cost of any `AsyncDynMatching`. -/
theorem asyncDynFrechetDist_le {P Q T₁ T₂ : ℕ} (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E)
    (μ : AsyncDynMatching P Q T₁ T₂) :
    asyncDynFrechetDist A B ≤
      matchingCost A B (fun x => (μ.posFamily.pos x.1 x.2, μ.time.apply x.2)) :=
  csInf_le ⟨0, fun _ ⟨μ', hμ'⟩ => hμ' ▸ matchingCost_nonneg A B
    ((continuous_fst.comp μ'.posFamily.toHomeomorph.continuous).prodMk
      (μ'.time.continuous_apply.comp continuous_snd))⟩ ⟨μ, rfl⟩

/-- `orientPreservingFrechetDist` is bounded above by the cost of any `OrientPreservingMatching`. -/
theorem orientPreservingFrechetDist_le {P Q T₁ T₂ : ℕ}
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) (μ : OrientPreservingMatching P Q T₁ T₂) :
    orientPreservingFrechetDist A B ≤ matchingCost A B μ.toHomeomorph :=
  csInf_le ⟨0, fun _ ⟨μ', hμ'⟩ => hμ' ▸ matchingCost_nonneg A B μ'.toHomeomorph.continuous⟩ ⟨μ, rfl⟩

/-- `syncConstFrechetDist ≤ identityFrechetDist`. -/
theorem syncConstFrechetDist_le_identity {P T : ℕ} (A B : QuadMesh P T E) :
    syncConstFrechetDist A B ≤ identityFrechetDist A B :=
  syncConstFrechetDist_le A B (MonoHomeomorph.refl P)

/-- `syncDynFrechetDist ≤ syncConstFrechetDist`. -/
theorem syncDynFrechetDist_le_syncConst {P Q T : ℕ} (h : Nonempty (MonoHomeomorph P Q))
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    syncDynFrechetDist A B ≤ syncConstFrechetDist A B := by
  obtain ⟨π₀⟩ := h
  refine le_csInf ⟨_, ⟨π₀, rfl⟩⟩ ?_
  rintro _ ⟨π, rfl⟩
  exact syncDynFrechetDist_le A B (SyncDynMatching.ofMonoHomeomorph T π)

/-- `asyncConstFrechetDist ≤ syncConstFrechetDist`. -/
theorem asyncConstFrechetDist_le_syncConst {P Q T : ℕ} (h : Nonempty (MonoHomeomorph P Q))
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    asyncConstFrechetDist A B ≤ syncConstFrechetDist A B := by
  obtain ⟨π₀⟩ := h
  refine le_csInf ⟨_, ⟨π₀, rfl⟩⟩ ?_
  rintro _ ⟨π, rfl⟩
  exact asyncConstFrechetDist_le A B ⟨π, MonoHomeomorph.refl T⟩

/-- `asyncDynFrechetDist ≤ asyncConstFrechetDist`. -/
theorem asyncDynFrechetDist_le_asyncConst {P Q T₁ T₂ : ℕ}
    (h : Nonempty (AsyncConstMatching P Q T₁ T₂))
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) :
    asyncDynFrechetDist A B ≤ asyncConstFrechetDist A B := by
  obtain ⟨μ₀⟩ := h
  refine le_csInf ⟨_, ⟨μ₀, rfl⟩⟩ ?_
  rintro _ ⟨μ, rfl⟩
  exact asyncDynFrechetDist_le A B (AsyncDynMatching.ofAsyncConst μ)

/-- `orientPreservingFrechetDist ≤ asyncDynFrechetDist`. -/
theorem orientPreservingFrechetDist_le_asyncDyn {P Q T₁ T₂ : ℕ}
    (h : Nonempty (AsyncDynMatching P Q T₁ T₂))
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) :
    orientPreservingFrechetDist A B ≤ asyncDynFrechetDist A B := by
  obtain ⟨μ₀⟩ := h
  refine le_csInf ⟨_, ⟨μ₀, rfl⟩⟩ ?_
  rintro _ ⟨μ, rfl⟩
  have hfun : (⇑(OrientPreservingMatching.ofAsyncDyn μ).toHomeomorph :
      ParamIcc P × ParamIcc T₁ → ParamIcc Q × ParamIcc T₂) =
      fun x => (μ.posFamily.pos x.1 x.2, μ.time.apply x.2) :=
    funext (OrientPreservingMatching.ofAsyncDyn_apply μ)
  have hle := orientPreservingFrechetDist_le A B (OrientPreservingMatching.ofAsyncDyn μ)
  rwa [hfun] at hle

/-- Lower bound on `syncConstFrechetDist` from a uniform lower bound on all `MonoHomeomorph`s. -/
theorem le_syncConstFrechetDist {P Q T : ℕ} (h : Nonempty (MonoHomeomorph P Q))
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {c : ℝ}
    (hc : ∀ π : MonoHomeomorph P Q, c ≤ matchingCost A B (fun x => (π.apply x.1, x.2))) :
    c ≤ syncConstFrechetDist A B :=
  le_csInf (h.elim fun π => ⟨_, ⟨π, rfl⟩⟩) fun _ ⟨π, hπ⟩ => hπ ▸ hc π

/-- Lower bound on `syncDynFrechetDist` from a uniform lower bound on all `SyncDynMatching`s. -/
theorem le_syncDynFrechetDist {P Q T : ℕ} (h : Nonempty (SyncDynMatching P Q T))
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {c : ℝ}
    (hc : ∀ μ : SyncDynMatching P Q T, c ≤ matchingCost A B μ.toHomeomorph) :
    c ≤ syncDynFrechetDist A B :=
  le_csInf (h.elim fun μ => ⟨_, ⟨μ, rfl⟩⟩) fun _ ⟨μ, hμ⟩ => hμ ▸ hc μ

/-- Strict upper-bound characterization of `syncDynFrechetDist`. -/
theorem syncDynFrechetDist_lt_iff {P Q T : ℕ} (h : Nonempty (SyncDynMatching P Q T))
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {r : ℝ} :
    syncDynFrechetDist A B < r ↔
      ∃ μ : SyncDynMatching P Q T, matchingCost A B μ.toHomeomorph < r := by
  have hbdd : BddBelow (Set.range fun μ : SyncDynMatching P Q T =>
      matchingCost A B μ.toHomeomorph) :=
    ⟨0, fun _ ⟨μ, hμ⟩ => hμ ▸ matchingCost_nonneg A B μ.toHomeomorph.continuous⟩
  have hne : (Set.range fun μ : SyncDynMatching P Q T =>
      matchingCost A B μ.toHomeomorph).Nonempty := h.elim fun μ => ⟨_, ⟨μ, rfl⟩⟩
  rw [syncDynFrechetDist, csInf_lt_iff hbdd hne]
  exact ⟨fun ⟨_, ⟨μ, hμ⟩, hr⟩ => ⟨μ, by simpa [hμ] using hr⟩, fun ⟨μ, hr⟩ => ⟨_, ⟨μ, rfl⟩, hr⟩⟩

/-- Lower bound on `asyncConstFrechetDist` from a uniform lower bound on matchings. -/
theorem le_asyncConstFrechetDist {P Q T₁ T₂ : ℕ} (h : Nonempty (AsyncConstMatching P Q T₁ T₂))
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) {c : ℝ}
    (hc : ∀ μ : AsyncConstMatching P Q T₁ T₂,
      c ≤ matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2))) :
    c ≤ asyncConstFrechetDist A B :=
  le_csInf (h.elim fun μ => ⟨_, ⟨μ, rfl⟩⟩) fun _ ⟨μ, hμ⟩ => hμ ▸ hc μ

/-- Strict upper-bound characterization of `asyncConstFrechetDist`. -/
theorem asyncConstFrechetDist_lt_iff {P Q T₁ T₂ : ℕ} (h : Nonempty (AsyncConstMatching P Q T₁ T₂))
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) {r : ℝ} :
    asyncConstFrechetDist A B < r ↔
      ∃ μ : AsyncConstMatching P Q T₁ T₂,
        matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2)) < r := by
  have hbdd : BddBelow (Set.range fun μ : AsyncConstMatching P Q T₁ T₂ =>
      matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2))) :=
    ⟨0, fun _ ⟨μ, hμ⟩ => hμ ▸ matchingCost_nonneg A B
      ((μ.pos.continuous_apply.comp continuous_fst).prodMk
        (μ.time.continuous_apply.comp continuous_snd))⟩
  have hne : (Set.range fun μ : AsyncConstMatching P Q T₁ T₂ =>
      matchingCost A B (fun x => (μ.pos.apply x.1, μ.time.apply x.2))).Nonempty :=
    h.elim fun μ => ⟨_, ⟨μ, rfl⟩⟩
  rw [asyncConstFrechetDist, csInf_lt_iff hbdd hne]
  exact ⟨fun ⟨_, ⟨μ, hμ⟩, hr⟩ => ⟨μ, by simpa [hμ] using hr⟩, fun ⟨μ, hr⟩ => ⟨_, ⟨μ, rfl⟩, hr⟩⟩

/-- Lower bound on `asyncDynFrechetDist` from a uniform lower bound on matchings. -/
theorem le_asyncDynFrechetDist {P Q T₁ T₂ : ℕ} (h : Nonempty (AsyncDynMatching P Q T₁ T₂))
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) {c : ℝ}
    (hc : ∀ μ : AsyncDynMatching P Q T₁ T₂,
      c ≤ matchingCost A B (fun x => (μ.posFamily.pos x.1 x.2, μ.time.apply x.2))) :
    c ≤ asyncDynFrechetDist A B :=
  le_csInf (h.elim fun μ => ⟨_, ⟨μ, rfl⟩⟩) fun _ ⟨μ, hμ⟩ => hμ ▸ hc μ

/-- Lower bound on `orientPreservingFrechetDist` from a uniform lower bound on matchings. -/
theorem le_orientPreservingFrechetDist {P Q T₁ T₂ : ℕ}
    (h : Nonempty (OrientPreservingMatching P Q T₁ T₂))
    (A : QuadMesh P T₁ E) (B : QuadMesh Q T₂ E) {c : ℝ}
    (hc : ∀ μ : OrientPreservingMatching P Q T₁ T₂, c ≤ matchingCost A B μ.toHomeomorph) :
    c ≤ orientPreservingFrechetDist A B :=
  le_csInf (h.elim fun μ => ⟨_, ⟨μ, rfl⟩⟩) fun _ ⟨μ, hμ⟩ => hμ ▸ hc μ

/-! ### 3D and 2D Free-Space Diagrams -/

/-- The 3D `ε`-freespace diagram `F_ε` (Equations `eq:fsd3d` and `eq:fsd3dMain`, lines 284, 402). -/
def freeSpace3D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) P ∧ p.2.1 ∈ Set.Icc (0 : ℝ) Q ∧ p.2.2 ∈ Set.Icc (0 : ℝ) T ∧
    ‖A.eval p.1 p.2.2 - B.eval p.2.1 p.2.2‖ ≤ ε}

/-- Cell `C_{i, j, k} = F_ε ∩ ([i, i+1] × [j, j+1] × [k, k+1])` of the 3D free space
(Section 3, line 282; Section 4.2, line 405). -/
def freeSpaceCell3D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  freeSpace3D A B ε ∩
    (Set.Icc (i : ℝ) ((i : ℝ) + 1) ×ˢ
      (Set.Icc (j : ℝ) ((j : ℝ) + 1) ×ˢ Set.Icc (k : ℝ) ((k : ℝ) + 1)))

/-- The 2D `ε`-freespace diagram `F^{2D}_ε = ⋂_{t ∈ [0, T]} {(x, y) | ‖A(x, t) - B(y, t)‖ ≤ ε}`
(Equation `eq:fsdIsct`, line 290). -/
def freeSpace2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) : Set (ℝ × ℝ) :=
  ⋂ t ∈ Set.Icc (0 : ℝ) T,
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) P ∧ p.2 ∈ Set.Icc (0 : ℝ) Q ∧
      ‖A.eval p.1 t - B.eval p.2 t‖ ≤ ε}

/-- Cell `C_{i, j} = ([i, i+1] × [j, j+1]) ∩ F^{2D}_ε` of the 2D free space
(Section 3, line 318). -/
def freeSpaceCell2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) : Set (ℝ × ℝ) :=
  (Set.Icc (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Icc (j : ℝ) ((j : ℝ) + 1)) ∩ freeSpace2D A B ε

/-- Membership characterization for `freeSpace3D`. -/
theorem mem_freeSpace3D_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (x y t : ℝ) :
    (x, y, t) ∈ freeSpace3D A B ε ↔
      x ∈ Set.Icc (0 : ℝ) P ∧ y ∈ Set.Icc (0 : ℝ) Q ∧ t ∈ Set.Icc (0 : ℝ) T ∧
        ‖A.eval x t - B.eval y t‖ ≤ ε :=
  Iff.rfl

/-- Membership characterization for `freeSpaceCell3D`. -/
theorem mem_freeSpaceCell3D_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j k : ℕ) (x y t : ℝ) :
    (x, y, t) ∈ freeSpaceCell3D A B ε i j k ↔
      (x, y, t) ∈ freeSpace3D A B ε ∧
      x ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) ∧ y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧
      t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
  Iff.rfl

/-- Membership characterization for `freeSpaceCell2D`. -/
theorem mem_freeSpaceCell2D_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (x y : ℝ) :
    (x, y) ∈ freeSpaceCell2D A B ε i j ↔
      x ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) ∧ y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧
      (x, y) ∈ freeSpace2D A B ε := by
  simp only [freeSpaceCell2D, Set.mem_inter_iff, Set.mem_prod, and_assoc]

/-- `freeSpace3D` is closed in `ℝ × ℝ × ℝ`. -/
theorem isClosed_freeSpace3D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    IsClosed (freeSpace3D A B ε) := by
  have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) P} :=
    isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ∈ Set.Icc (0 : ℝ) Q} :=
    isClosed_Icc.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.Icc (0 : ℝ) T} :=
    isClosed_Icc.preimage (continuous_snd.comp continuous_snd)
  have hA : Continuous (fun p : ℝ × ℝ × ℝ => A.eval p.1 p.2.2) :=
    A.continuous_eval_comp continuous_fst (continuous_snd.comp continuous_snd)
  have hB : Continuous (fun p : ℝ × ℝ × ℝ => B.eval p.2.1 p.2.2) :=
    B.continuous_eval_comp (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have h4 : IsClosed {p : ℝ × ℝ × ℝ | ‖A.eval p.1 p.2.2 - B.eval p.2.1 p.2.2‖ ≤ ε} :=
    isClosed_Iic.preimage (hA.sub hB).norm
  have hEq : freeSpace3D A B ε =
      {p : ℝ × ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) P} ∩
      ({p : ℝ × ℝ × ℝ | p.2.1 ∈ Set.Icc (0 : ℝ) Q} ∩
      ({p : ℝ × ℝ × ℝ | p.2.2 ∈ Set.Icc (0 : ℝ) T} ∩
      {p : ℝ × ℝ × ℝ | ‖A.eval p.1 p.2.2 - B.eval p.2.1 p.2.2‖ ≤ ε})) := by
    ext p; rfl
  rw [hEq]
  exact h1.inter (h2.inter (h3.inter h4))

/-- Membership characterization for `freeSpace2D`. -/
theorem mem_freeSpace2D_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (x y : ℝ) :
    (x, y) ∈ freeSpace2D A B ε ↔
      x ∈ Set.Icc (0 : ℝ) P ∧ y ∈ Set.Icc (0 : ℝ) Q ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ‖A.eval x t - B.eval y t‖ ≤ ε := by
  simp only [freeSpace2D, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0 ⟨le_rfl, Nat.cast_nonneg T⟩
    exact ⟨h0.1, h0.2.1, fun t ht => (h t ht).2.2⟩
  · intro ⟨hx, hy, h⟩ t ht
    exact ⟨hx, hy, h t ht⟩

/-- Monotonicity of `freeSpace3D` in `ε`. -/
theorem freeSpace3D_mono {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) : freeSpace3D A B ε₁ ⊆ freeSpace3D A B ε₂ :=
  fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hε⟩

/-- Monotonicity of `freeSpace2D` in `ε`. -/
theorem freeSpace2D_mono {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) : freeSpace2D A B ε₁ ⊆ freeSpace2D A B ε₂ := by
  intro ⟨x, y⟩ h
  rw [mem_freeSpace2D_iff] at h ⊢
  exact ⟨h.1, h.2.1, fun t ht => (h.2.2 t ht).trans hε⟩

end FrechetDistances

end Papers.arxiv_1507_03819
