module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze, "On a linear non-homogeneous ordinary
differential equation of the higher order whose coefficients are real-valued simple step
functions", arXiv:1505.06247 (v1), https://arxiv.org/abs/1505.06247. Original paper copyright (c)
2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite Interval Partitions, Simple Step Functions, and Grid Approximation

Infrastructure on half-open intervals $[-l, l[$ for linear ordinary differential equations with
continuous or real-valued simple step-function coefficients:

1. Finite strictly increasing partitions `Papers.arxiv_1505_06247.IntervalPartition` of $[-l, l[$,
   their half-open subintervals $[a_i, a_{i+1}[$, pairwise disjointness, covering of $[-l, l[$,
   interior breakpoint sets $\{a_1, \dots, a_{s-1}\}$, and open-interval isolation away from
   interior breakpoints.
2. Real-valued simple step functions `Papers.arxiv_1505_06247.stepFun` and predicate
   `Papers.arxiv_1505_06247.IsSimpleStepOn`, together with joint interior breakpoints
   `Papers.arxiv_1505_06247.jointBreakpoints` of finite families of partitions and simultaneous
   local constancy on open neighborhoods in $(-l, l) \setminus G$.
3. Uniform $S$-grid subintervals `Papers.arxiv_1505_06247.uniformSubinterval`, cell midpoints
   `Papers.arxiv_1505_06247.uniformMidpoint`, bundled grid partitions
   `Papers.arxiv_1505_06247.uniformPartition`, and pointwise convergence
   `Papers.arxiv_1505_06247.tendsto_sum_uniformSubinterval_indicator` of midpoint step
   approximations.
4. The four-quarter partition `Papers.arxiv_1505_06247.piQuarterPartition` of $[-\pi, \pi[$ and
   constant indicator decomposition `Papers.arxiv_1505_06247.const_eq_piQuarter_step`.
5. Quadratic-Hölder constancy rigidity `Papers.arxiv_1505_06247.eq_of_abs_sub_le_mul_sq_on_Ico`
   and `Papers.arxiv_1505_06247.eq_of_abs_sub_le_mul_sq` on half-open intervals.

## Main declarations

- `Papers.arxiv_1505_06247.IntervalPartition`: strictly increasing finite partition of $[-l, l[$.
- `Papers.arxiv_1505_06247.IntervalPartition.subinterval`: the $i$-th half-open cell $[a_i,
  a_{i+1}[$.
- `Papers.arxiv_1505_06247.IntervalPartition.interiorBreakpointFinset`,
  `Papers.arxiv_1505_06247.IntervalPartition.interiorBreakpoints`: interior breakpoints
  $\{a_1, \dots, a_{s-1}\}$.
- `Papers.arxiv_1505_06247.IntervalPartition.exists_subinterval_Ioo_subset`: local open ball
  around any point of $(-l, l) \setminus \{a_1, \dots, a_{s-1}\}$ contained in a single partition
  cell.
- `Papers.arxiv_1505_06247.stepFun`, `Papers.arxiv_1505_06247.forall_mem_Ico_stepFun_iff`,
  `Papers.arxiv_1505_06247.IsSimpleStepOn`: simple step functions on $[-l, l[$.
- `Papers.arxiv_1505_06247.jointBreakpoints`,
  `Papers.arxiv_1505_06247.exists_Ioo_subset_and_stepFun_const`:
  joint interior breakpoints of a finite family of partitions and simultaneous local constancy.
- `Papers.arxiv_1505_06247.uniformSubinterval`, `Papers.arxiv_1505_06247.uniformMidpoint`,
  `Papers.arxiv_1505_06247.uniformPartition`,
  `Papers.arxiv_1505_06247.sum_uniformSubinterval_indicator_eq`:
  uniform $S$-part decomposition of $[-l, l[$ and midpoints.
- `Papers.arxiv_1505_06247.tendsto_sum_uniformSubinterval_indicator`,
  `Papers.arxiv_1505_06247.tendsto_sum_uniformSubinterval_indicator_sum_mul`: pointwise convergence
  of midpoint step sums to functions continuous within $[-l, l[$ at $x$.
- `Papers.arxiv_1505_06247.piQuarterPartition`,
  `Papers.arxiv_1505_06247.stepFun_piQuarterPartition`,
  `Papers.arxiv_1505_06247.const_eq_piQuarter_step`: four-quarter partition of $[-\pi, \pi[$ and
  constant representation.
- `Papers.arxiv_1505_06247.eq_of_abs_sub_le_mul_sq_on_Ico`,
  `Papers.arxiv_1505_06247.eq_of_abs_sub_le_mul_sq`:
  constancy on $[a, b[$ of functions satisfying $|g(x + h) - g(x)| \le C |h|^2$.

## Source correspondence

- `arXiv:1505.06247v1` (`PanGioCharg.tex`), Section 3:
  uniform $S$-grid partition and midpoint step approximation (lines 240--268, Lemma 3.1),
  quadratic-Hölder condition on $[-l, l[$ (lines 300--311, Theorem 3.2), finite partitions and
  simple step functions on $[-l, l[$ (lines 431--449), and joint interior breakpoint complement
  $(-l, l) \setminus G$ (lines 466--504, Theorem 3.4).
- `arXiv:1505.06247v1`, Section 4: four-quarter partition of $[-\pi, \pi[$ (lines 526--560,
  Definition 4.1) and constant representation (4.3) (lines 705--711, Remark 4.2).
-/

public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_1505_06247

/-! ### 1. Finite partitions of `[-l, l[` -/

/-- A finite strictly increasing partition $(a_k)_{0 \le k \le s}$ of $[-l, l[$ satisfying
$-l = a_0 < a_1 < \dots < a_s = l$. -/
@[ext]
structure IntervalPartition (l : ℝ) (s : ℕ) where
  /-- The ordered endpoints $a_0, a_1, \dots, a_s$ of the partition. -/
  pts : Fin (s + 1) → ℝ
  /-- Strict monotonicity $a_0 < a_1 < \dots < a_s$ of the endpoints. -/
  strictMono_pts : StrictMono pts
  /-- The initial endpoint equals $-l$. -/
  pts_zero : pts 0 = -l
  /-- The terminal endpoint equals $l$. -/
  pts_last : pts (Fin.last s) = l

attribute [simp, grind =] IntervalPartition.pts_zero IntervalPartition.pts_last

namespace IntervalPartition

section Basic

variable {l : ℝ} {s : ℕ}

/-- Monotonicity of the endpoint sequence of an `IntervalPartition`. -/
theorem pts_mono (P : IntervalPartition l s) : Monotone P.pts :=
  P.strictMono_pts.monotone

/-- Every partition endpoint is bounded below by $-l$. -/
theorem neg_le_pts (P : IntervalPartition l s) (k : Fin (s + 1)) : -l ≤ P.pts k :=
  P.pts_zero.symm.trans_le (P.pts_mono (Fin.zero_le k))

/-- Every partition endpoint is bounded above by $l$. -/
theorem pts_le (P : IntervalPartition l s) (k : Fin (s + 1)) : P.pts k ≤ l :=
  (P.pts_mono (Fin.le_last k)).trans_eq P.pts_last

/-- Existence of a partition of $[-l, l[$ implies $0 \le l$. -/
theorem nonneg_of_intervalPartition (P : IntervalPartition l s) : 0 ≤ l := by
  have h := P.neg_le_pts (Fin.last s)
  rw [P.pts_last] at h
  linarith

/-- If $0 < l$, any partition of $[-l, l[$ has at least one subinterval ($1 \le s$). -/
theorem one_le_of_pos (P : IntervalPartition l s) (hl : 0 < l) : 1 ≤ s := by
  by_contra hs
  push Not at hs
  have hs0 : s = 0 := Nat.lt_one_iff.mp hs
  subst hs0
  have h0 : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
  have heq : -l = l := by
    rw [← P.pts_zero, h0, P.pts_last]
  linarith

/-- For any partition of $[-l, l[$, positivity $0 < l$ is equivalent to $1 \le s$. -/
theorem pos_iff_one_le (P : IntervalPartition l s) : 0 < l ↔ 1 ≤ s := by
  refine ⟨P.one_le_of_pos, fun hs ↦ ?_⟩
  have hlt : (0 : Fin (s + 1)) < Fin.last s := by
    simp [Fin.lt_def, Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero.mp hs]
  have hpts := P.strictMono_pts hlt
  rw [P.pts_zero, P.pts_last] at hpts
  linarith

/-- The $i$-th half-open subinterval $[a_i, a_{i+1}[$ of a partition `P`. -/
def subinterval (P : IntervalPartition l s) (i : Fin s) : Set ℝ :=
  Set.Ico (P.pts i.castSucc) (P.pts i.succ)

/-- Definitional unfolding of `IntervalPartition.subinterval`. -/
theorem subinterval_def (P : IntervalPartition l s) (i : Fin s) :
    P.subinterval i = Set.Ico (P.pts i.castSucc) (P.pts i.succ) := by
  rfl

@[simp, grind =]
theorem mem_subinterval_iff (P : IntervalPartition l s) (i : Fin s) (x : ℝ) :
    x ∈ P.subinterval i ↔ P.pts i.castSucc ≤ x ∧ x < P.pts i.succ :=
  Set.mem_Ico

/-- Consecutive partition endpoints satisfy $a_i < a_{i+1}$. -/
theorem pts_castSucc_lt_pts_succ (P : IntervalPartition l s) (i : Fin s) :
    P.pts i.castSucc < P.pts i.succ :=
  P.strictMono_pts i.castSucc_lt_succ

/-- Every subinterval $[a_i, a_{i+1}[$ of `P` is nonempty. -/
theorem subinterval_nonempty (P : IntervalPartition l s) (i : Fin s) :
    (P.subinterval i).Nonempty :=
  Set.nonempty_Ico.mpr (P.pts_castSucc_lt_pts_succ i)

/-- Every subinterval of `P` is contained in $[-l, l[$. -/
theorem subinterval_subset_Ico (P : IntervalPartition l s) (i : Fin s) :
    P.subinterval i ⊆ Set.Ico (-l) l := by
  intro x hx
  rw [mem_subinterval_iff] at hx
  exact ⟨(P.neg_le_pts i.castSucc).trans hx.1, hx.2.trans_le (P.pts_le i.succ)⟩

/-- Distinct subintervals of `P` are disjoint. -/
theorem disjoint_subinterval (P : IntervalPartition l s) {i j : Fin s} (hij : i ≠ j) :
    Disjoint (P.subinterval i) (P.subinterval j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_subinterval_iff] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : P.pts i.succ ≤ P.pts j.castSucc :=
      P.pts_mono (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hxi.2, hxj.1]
  · have hle : P.pts j.succ ≤ P.pts i.castSucc :=
      P.pts_mono (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hxj.2, hxi.1]

/-- The subintervals of `P` are pairwise disjoint. -/
theorem pairwiseDisjoint_subinterval (P : IntervalPartition l s) :
    Pairwise (Disjoint on P.subinterval) :=
  fun _ _ hij ↦ P.disjoint_subinterval hij

@[simp]
theorem iUnion_subinterval (P : IntervalPartition l s) :
    (⋃ i : Fin s, P.subinterval i) = Set.Ico (-l) l := by
  refine Set.Subset.antisymm (Set.iUnion_subset P.subinterval_subset_Ico) ?_
  intro x hx
  let S : Finset (Fin (s + 1)) := Finset.univ.filter (fun k ↦ P.pts k ≤ x)
  have h0 : (0 : Fin (s + 1)) ∈ S := by
    simp [S, hx.1]
  let k : Fin (s + 1) := S.max' ⟨0, h0⟩
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hk_le : P.pts k ≤ x := (Finset.mem_filter.mp hk_mem).2
  have hk_ne_last : k ≠ Fin.last s := by
    intro hlast
    rw [hlast, P.pts_last] at hk_le
    exact not_lt_of_ge hk_le hx.2
  obtain ⟨i, hi_eq⟩ := Fin.exists_castSucc_eq.mpr hk_ne_last
  rw [← hi_eq] at hk_le
  have hsucc_notMem : i.succ ∉ S := by
    intro hmem
    have hle : i.succ ≤ i.castSucc := hi_eq ▸ Finset.le_max' S i.succ hmem
    exact not_lt_of_ge hle i.castSucc_lt_succ
  have hx_lt : x < P.pts i.succ := by
    have hnot : ¬ P.pts i.succ ≤ x := fun hle ↦
      hsucc_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    exact lt_of_not_ge hnot
  exact Set.mem_iUnion.mpr ⟨i, hk_le, hx_lt⟩

/-- Every point $x \in [-l, l[$ belongs to a unique subinterval of `P`. -/
theorem existsUnique_mem_subinterval {x : ℝ} (P : IntervalPartition l s)
    (hx : x ∈ Set.Ico (-l) l) : ∃! i : Fin s, x ∈ P.subinterval i := by
  have hx' : x ∈ ⋃ i : Fin s, P.subinterval i := P.iUnion_subinterval.symm ▸ hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (P.disjoint_subinterval hji) hj hi

/-- At any $x \in P.\mathrm{subinterval}\,i$, a sum of subinterval indicators selects the $i$-th
branch $g_i(x)$. -/
theorem sum_subinterval_indicator_of_mem (P : IntervalPartition l s) (g : Fin s → ℝ → ℝ)
    {i : Fin s} {x : ℝ} (hx : x ∈ P.subinterval i) :
    (∑ j : Fin s, Set.indicator (P.subinterval j) (g j) x) = g i x := by
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx (g i)
  · intro j _ hji
    exact Set.indicator_of_notMem
      (fun hxj ↦ Set.disjoint_left.mp (P.disjoint_subinterval hji) hxj hx) (g j)
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Finite set $\{a_1, \dots, a_{s-1}\}$ of interior breakpoints of a partition `P`. -/
noncomputable def interiorBreakpointFinset (P : IntervalPartition l s) : Finset ℝ :=
  (Finset.univ.filter (fun k : Fin (s + 1) ↦ k ≠ 0 ∧ k ≠ Fin.last s)).image P.pts

/-- Definitional unfolding of `IntervalPartition.interiorBreakpointFinset`. -/
theorem interiorBreakpointFinset_def (P : IntervalPartition l s) :
    P.interiorBreakpointFinset =
      (Finset.univ.filter (fun k : Fin (s + 1) ↦ k ≠ 0 ∧ k ≠ Fin.last s)).image P.pts := by
  rfl

/-- Set $\{a_1, \dots, a_{s-1}\} \subseteq \mathbb{R}$ of interior breakpoints of `P`. -/
noncomputable def interiorBreakpoints (P : IntervalPartition l s) : Set ℝ :=
  (P.interiorBreakpointFinset : Set ℝ)

/-- Definitional unfolding of `IntervalPartition.interiorBreakpoints`. -/
theorem interiorBreakpoints_def (P : IntervalPartition l s) :
    P.interiorBreakpoints = (P.interiorBreakpointFinset : Set ℝ) := by
  rfl

@[simp, grind =]
theorem mem_interiorBreakpointFinset_iff (P : IntervalPartition l s) (x : ℝ) :
    x ∈ P.interiorBreakpointFinset ↔
      ∃ k : Fin (s + 1), k ≠ 0 ∧ k ≠ Fin.last s ∧ P.pts k = x := by
  simp [interiorBreakpointFinset, and_assoc]

@[simp, grind =]
theorem mem_interiorBreakpoints_iff (P : IntervalPartition l s) (x : ℝ) :
    x ∈ P.interiorBreakpoints ↔
      ∃ k : Fin (s + 1), k ≠ 0 ∧ k ≠ Fin.last s ∧ P.pts k = x := by
  rw [interiorBreakpoints_def, Finset.mem_coe, mem_interiorBreakpointFinset_iff]

/-- All interior breakpoints of `P` lie strictly inside $(-l, l)$. -/
theorem interiorBreakpoints_subset_Ioo (P : IntervalPartition l s) :
    P.interiorBreakpoints ⊆ Set.Ioo (-l) l := by
  intro x hx
  rw [mem_interiorBreakpoints_iff] at hx
  rcases hx with ⟨k, hk0, hklast, rfl⟩
  have h0lt : (0 : Fin (s + 1)) < k := Fin.pos_iff_ne_zero.mpr hk0
  have hltlast : k < Fin.last s := lt_of_le_of_ne (Fin.le_last k) hklast
  exact ⟨P.pts_zero.symm.trans_lt (P.strictMono_pts h0lt),
    (P.strictMono_pts hltlast).trans_eq P.pts_last⟩

/-- The set of interior breakpoints of `P` is finite. -/
theorem finite_interiorBreakpoints (P : IntervalPartition l s) :
    P.interiorBreakpoints.Finite :=
  P.interiorBreakpointFinset.finite_toSet

/-- The set of interior breakpoints of `P` is closed in $\mathbb{R}$. -/
theorem isClosed_interiorBreakpoints (P : IntervalPartition l s) :
    IsClosed P.interiorBreakpoints :=
  P.finite_interiorBreakpoints.isClosed

/-- When $s \le 1$, a partition of $[-l, l[$ has no interior breakpoints. -/
theorem interiorBreakpoints_eq_empty_of_le_one (P : IntervalPartition l s) (hs : s ≤ 1) :
    P.interiorBreakpoints = ∅ := by
  ext x
  simp only [mem_interiorBreakpoints_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk0, hklast, _⟩
  apply hklast
  ext
  simp only [Fin.val_last]
  have hk_lt : k.1 < s + 1 := k.2
  have hk_ne : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
  omega

/-- Every point $x_0 \in (-l, l) \setminus P.\mathrm{interiorBreakpoints}$ admits an open
interval $(x_0 - r, x_0 + r)$ with $r > 0$ contained inside a single subinterval of `P` and
disjoint from `P.interiorBreakpoints`. -/
theorem exists_subinterval_Ioo_subset (P : IntervalPartition l s) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-l) l \ P.interiorBreakpoints) :
    ∃ (i : Fin s) (r : ℝ), 0 < r ∧
      Set.Ioo (x₀ - r) (x₀ + r) ⊆ P.subinterval i ∧
      Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo (-l) l \ P.interiorBreakpoints := by
  obtain ⟨hx₀_Ioo, hx₀_notBp⟩ := hx₀
  obtain ⟨i, hi, _⟩ := P.existsUnique_mem_subinterval (Set.Ioo_subset_Ico_self hx₀_Ioo)
  rw [mem_subinterval_iff] at hi
  have hcast_lt : P.pts i.castSucc < x₀ := by
    refine lt_of_le_of_ne hi.1 (fun heq ↦ ?_)
    by_cases hi0 : i.castSucc = 0
    · rw [hi0, P.pts_zero] at heq
      exact hx₀_Ioo.1.ne heq
    · exact hx₀_notBp (mem_interiorBreakpoints_iff P x₀ |>.mpr
        ⟨i.castSucc, hi0, (Fin.castSucc_lt_last i).ne, heq⟩)
  let r : ℝ := min (x₀ - P.pts i.castSucc) (P.pts i.succ - x₀)
  have hr : 0 < r := lt_min (sub_pos.mpr hcast_lt) (sub_pos.mpr hi.2)
  have hr1 : r ≤ x₀ - P.pts i.castSucc := min_le_left _ _
  have hr2 : r ≤ P.pts i.succ - x₀ := min_le_right _ _
  refine ⟨i, r, hr, ?_, ?_⟩
  · intro x hx
    rw [mem_subinterval_iff]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    have hx_gt : P.pts i.castSucc < x := by linarith [hx.1]
    have hx_lt : x < P.pts i.succ := by linarith [hx.2]
    refine ⟨⟨(P.neg_le_pts i.castSucc).trans_lt hx_gt, hx_lt.trans_le (P.pts_le i.succ)⟩, ?_⟩
    intro hbp
    rw [mem_interiorBreakpoints_iff] at hbp
    rcases hbp with ⟨k, _, _, rfl⟩
    have hk1 : i.castSucc < k := P.strictMono_pts.lt_iff_lt.mp hx_gt
    have hk2 : k < i.succ := P.strictMono_pts.lt_iff_lt.mp hx_lt
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk1 hk2
    omega

end Basic

end IntervalPartition

/-! ### 2. Real-valued simple step functions and joint breakpoint complements -/

/-- Simple step function $\sum_{i=0}^{s-1} \mathrm{val}_i \mathbf{1}_{[a_i, a_{i+1}[}(x)$
associated to a partition `P` of $[-l, l[$ and subinterval values `val`. -/
noncomputable def stepFun {l : ℝ} {s : ℕ} (P : IntervalPartition l s)
    (val : Fin s → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin s, Set.indicator (P.subinterval i) (fun _ ↦ val i) x

/-- Definitional unfolding of `stepFun`. -/
theorem stepFun_def {l : ℝ} {s : ℕ} (P : IntervalPartition l s)
    (val : Fin s → ℝ) (x : ℝ) :
    stepFun P val x = ∑ i : Fin s, Set.indicator (P.subinterval i) (fun _ ↦ val i) x := by
  rfl

/-- On the `i`-th subinterval of `P`, `stepFun P val` evaluates to `val i`. -/
theorem stepFun_of_mem_subinterval {l : ℝ} {s : ℕ} {P : IntervalPartition l s} {i : Fin s}
    {x : ℝ} (val : Fin s → ℝ) (hx : x ∈ P.subinterval i) :
    stepFun P val x = val i := by
  rw [stepFun_def, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem
      (fun hxj ↦ Set.disjoint_left.mp (P.disjoint_subinterval hji) hxj hx) _
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Outside $[-l, l[$, `stepFun P val` evaluates to $0$. -/
theorem stepFun_of_notMem_Ico {l : ℝ} {s : ℕ} {P : IntervalPartition l s} {x : ℝ}
    (val : Fin s → ℝ) (hx : x ∉ Set.Ico (-l) l) :
    stepFun P val x = 0 := by
  rw [stepFun_def]
  refine Finset.sum_eq_zero (fun i _ ↦ Set.indicator_of_notMem ?_ _)
  exact fun hxi ↦ hx (P.subinterval_subset_Ico i hxi)

/-- A step function with constant value `c` on all subintervals equals `c` throughout $[-l, l[$. -/
theorem stepFun_const {l : ℝ} {s : ℕ} (P : IntervalPartition l s) (c : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (-l) l) :
    stepFun P (fun _ ↦ c) x = c := by
  obtain ⟨i, hi, _⟩ := P.existsUnique_mem_subinterval hx
  exact stepFun_of_mem_subinterval (fun _ ↦ c) hi

/-- A predicate `p` holds for `stepFun P val x` at every $x \in [-l, l[$ if and only if `p (val i)`
holds for every subinterval index `i : Fin s`. -/
theorem forall_mem_Ico_stepFun_iff {l : ℝ} {s : ℕ} (P : IntervalPartition l s)
    (val : Fin s → ℝ) {p : ℝ → Prop} :
    (∀ x ∈ Set.Ico (-l) l, p (stepFun P val x)) ↔ ∀ i : Fin s, p (val i) := by
  refine ⟨fun h i ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := P.subinterval_nonempty i
    have hx_Ico : x ∈ Set.Ico (-l) l := P.subinterval_subset_Ico i hx
    simpa [stepFun_of_mem_subinterval val hx] using h x hx_Ico
  · obtain ⟨i, hi, _⟩ := P.existsUnique_mem_subinterval hx
    simpa [stepFun_of_mem_subinterval val hi] using h i

/-- Predicate asserting that $g : \mathbb{R} \to \mathbb{R}$ coincides on $[-l, l[$ with a
simple step function associated to some finite partition of $[-l, l[$. -/
def IsSimpleStepOn (l : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ (s : ℕ) (P : IntervalPartition l s) (val : Fin s → ℝ),
    ∀ x ∈ Set.Ico (-l) l, g x = stepFun P val x

/-- Definitional unfolding of `IsSimpleStepOn`. -/
theorem isSimpleStepOn_def (l : ℝ) (g : ℝ → ℝ) :
    IsSimpleStepOn l g =
      ∃ (s : ℕ) (P : IntervalPartition l s) (val : Fin s → ℝ),
        ∀ x ∈ Set.Ico (-l) l, g x = stepFun P val x := by
  rfl

@[simp, grind =]
theorem isSimpleStepOn_iff {l : ℝ} {g : ℝ → ℝ} :
    IsSimpleStepOn l g ↔
      ∃ (s : ℕ) (P : IntervalPartition l s) (val : Fin s → ℝ),
        ∀ x ∈ Set.Ico (-l) l, g x = stepFun P val x := by
  rfl

/-- Every `stepFun P val` satisfies `IsSimpleStepOn l`. -/
theorem isSimpleStepOn_stepFun {l : ℝ} {s : ℕ} (P : IntervalPartition l s)
    (val : Fin s → ℝ) : IsSimpleStepOn l (stepFun P val) :=
  ⟨s, P, val, fun _ _ ↦ rfl⟩

/-- Every constant function on $[-l, l[$ (for $0 < l$) is a simple step function. -/
theorem isSimpleStepOn_const {l : ℝ} (hl : 0 < l) (c : ℝ) :
    IsSimpleStepOn l (fun _ ↦ c) := by
  let P : IntervalPartition l 1 :=
    { pts := ![-l, l]
      strictMono_pts := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by
        fin_cases i
        change -l < l
        linarith)
      pts_zero := rfl
      pts_last := rfl }
  exact ⟨1, P, fun _ ↦ c, fun _ hx ↦ (stepFun_const P c hx).symm⟩

/-- Joint interior breakpoint set $\bigcup_n P_n.\mathrm{interiorBreakpoints}$ of an indexed
family of partitions of $[-l, l[$. -/
noncomputable def jointBreakpoints {ι : Type*} {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) : Set ℝ :=
  ⋃ n : ι, (P n).interiorBreakpoints

/-- Definitional unfolding of `jointBreakpoints`. -/
theorem jointBreakpoints_def {ι : Type*} {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) :
    jointBreakpoints P = ⋃ n : ι, (P n).interiorBreakpoints := by
  rfl

@[simp, grind =]
theorem mem_jointBreakpoints_iff {ι : Type*} {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) (x : ℝ) :
    x ∈ jointBreakpoints P ↔ ∃ n : ι, x ∈ (P n).interiorBreakpoints := by
  rw [jointBreakpoints_def, Set.mem_iUnion]

/-- Every joint interior breakpoint lies in $(-l, l)$. -/
theorem jointBreakpoints_subset_Ioo {ι : Type*} {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) :
    jointBreakpoints P ⊆ Set.Ioo (-l) l :=
  Set.iUnion_subset (fun n ↦ (P n).interiorBreakpoints_subset_Ioo)

/-- For a finite index family, `jointBreakpoints P` is a finite set. -/
theorem finite_jointBreakpoints {ι : Type*} [Finite ι] {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) :
    (jointBreakpoints P).Finite :=
  Set.finite_iUnion (fun n ↦ (P n).finite_interiorBreakpoints)

/-- For a finite index family, `jointBreakpoints P` is closed in $\mathbb{R}$. -/
theorem isClosed_jointBreakpoints {ι : Type*} [Finite ι] {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) :
    IsClosed (jointBreakpoints P) :=
  (finite_jointBreakpoints P).isClosed

/-- The complement $(-l, l) \setminus \mathrm{jointBreakpoints}(P)$ is open in $\mathbb{R}$. -/
theorem isOpen_Ioo_sdiff_jointBreakpoints {ι : Type*} [Finite ι] {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) :
    IsOpen (Set.Ioo (-l) l \ jointBreakpoints P) :=
  isOpen_Ioo.sdiff (isClosed_jointBreakpoints P)

/-- Around any $x_0 \in (-l, l) \setminus \mathrm{jointBreakpoints}(P)$, there exists $r > 0$ such
that $(x_0 - r, x_0 + r) \subseteq (-l, l) \setminus \mathrm{jointBreakpoints}(P)$ and every
`stepFun (P n) (val n)` is constant on $(x_0 - r, x_0 + r)$. -/
theorem exists_Ioo_subset_and_stepFun_const {ι : Type*} [Finite ι] {l : ℝ} {s : ι → ℕ}
    (P : ∀ n, IntervalPartition l (s n)) (val : ∀ n, Fin (s n) → ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-l) l \ jointBreakpoints P) :
    ∃ r : ℝ, 0 < r ∧
      Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo (-l) l \ jointBreakpoints P ∧
      ∀ (n : ι) (x : ℝ), x ∈ Set.Ioo (x₀ - r) (x₀ + r) →
        stepFun (P n) (val n) x = stepFun (P n) (val n) x₀ := by
  classical
  cases nonempty_fintype ι
  obtain ⟨hx₀_Ioo, hx₀_notJoint⟩ := hx₀
  have hx₀_n : ∀ n : ι, x₀ ∈ Set.Ioo (-l) l \ (P n).interiorBreakpoints := fun n ↦
    ⟨hx₀_Ioo, fun hmem ↦ hx₀_notJoint (Set.mem_iUnion.mpr ⟨n, hmem⟩)⟩
  choose idx rad hrad_pos hrad_sub hrad_sdiff using
    fun n : ι ↦ (P n).exists_subinterval_Ioo_subset (hx₀_n n)
  let r₀ : ℝ := min (x₀ - (-l)) (l - x₀)
  have hr₀_pos : 0 < r₀ := lt_min (sub_pos.mpr hx₀_Ioo.1) (sub_pos.mpr hx₀_Ioo.2)
  let R : Finset ℝ := insert r₀ (Finset.univ.image rad)
  let r : ℝ := R.min' (Finset.insert_nonempty _ _)
  have hr_pos : 0 < r := by
    have hr_mem : r ∈ R := Finset.min'_mem R (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hr_mem with hr_eq | himg
    · exact hr_eq ▸ hr₀_pos
    · obtain ⟨n, _, hr_eq⟩ := Finset.mem_image.mp himg
      exact hr_eq ▸ hrad_pos n
  have hr_le_r₀ : r ≤ r₀ := Finset.min'_le R r₀ (Finset.mem_insert_self _ _)
  have hr_le_rad : ∀ n : ι, r ≤ rad n := fun n ↦
    Finset.min'_le R (rad n)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ n)))
  have hsub_rad : ∀ n : ι, Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo (x₀ - rad n) (x₀ + rad n) := by
    intro n x hx
    exact ⟨by linarith [hx.1, hr_le_rad n], by linarith [hx.2, hr_le_rad n]⟩
  refine ⟨r, hr_pos, ?_, ?_⟩
  · intro x hx
    have hr₀_left : r₀ ≤ x₀ - (-l) := min_le_left _ _
    have hr₀_right : r₀ ≤ l - x₀ := min_le_right _ _
    have hx_Ioo : x ∈ Set.Ioo (-l) l :=
      ⟨by linarith [hx.1, hr_le_r₀], by linarith [hx.2, hr_le_r₀]⟩
    refine ⟨hx_Ioo, ?_⟩
    rw [mem_jointBreakpoints_iff]
    rintro ⟨n, hxn⟩
    exact (hrad_sdiff n (hsub_rad n hx)).2 hxn
  · intro n x hx
    have hx_cell : x ∈ (P n).subinterval (idx n) := hrad_sub n (hsub_rad n hx)
    have hx₀_ball : x₀ ∈ Set.Ioo (x₀ - rad n) (x₀ + rad n) :=
      ⟨by linarith [hrad_pos n], by linarith [hrad_pos n]⟩
    have hx₀_cell : x₀ ∈ (P n).subinterval (idx n) := hrad_sub n hx₀_ball
    rw [stepFun_of_mem_subinterval (val n) hx_cell, stepFun_of_mem_subinterval (val n) hx₀_cell]

/-! ### 3. Uniform `S`-grid partition and midpoint approximation -/

/-- The $s$-th half-open cell $[\frac{l(2s - S)}{S}, \frac{l(2s + 2 - S)}{S}[$ of the uniform
$S$-grid on $[-l, l[$. -/
noncomputable def uniformSubinterval (l : ℝ) (S s : ℕ) : Set ℝ :=
  Set.Ico (l * (2 * (s : ℝ) - (S : ℝ)) / (S : ℝ))
    (l * (2 * (s : ℝ) + 2 - (S : ℝ)) / (S : ℝ))

/-- Definitional unfolding of `uniformSubinterval`. -/
theorem uniformSubinterval_def (l : ℝ) (S s : ℕ) :
    uniformSubinterval l S s =
      Set.Ico (l * (2 * (s : ℝ) - (S : ℝ)) / (S : ℝ))
        (l * (2 * (s : ℝ) + 2 - (S : ℝ)) / (S : ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_uniformSubinterval_iff (l : ℝ) (S s : ℕ) (x : ℝ) :
    x ∈ uniformSubinterval l S s ↔
      l * (2 * (s : ℝ) - (S : ℝ)) / (S : ℝ) ≤ x ∧
        x < l * (2 * (s : ℝ) + 2 - (S : ℝ)) / (S : ℝ) := by
  rw [uniformSubinterval_def, Set.mem_Ico]

/-- Midpoint $\frac{l(2s + 1 - S)}{S}$ of `uniformSubinterval l S s`. -/
noncomputable def uniformMidpoint (l : ℝ) (S s : ℕ) : ℝ :=
  l * (2 * (s : ℝ) + 1 - (S : ℝ)) / (S : ℝ)

/-- Definitional unfolding of `uniformMidpoint`. -/
theorem uniformMidpoint_def (l : ℝ) (S s : ℕ) :
    uniformMidpoint l S s = l * (2 * (s : ℝ) + 1 - (S : ℝ)) / (S : ℝ) := by
  rfl

/-- Uniform $S$-subinterval partition of $[-l, l[$ for $0 < l$ and $0 < S$. -/
noncomputable def uniformPartition (l : ℝ) (hl : 0 < l) (S : ℕ) (hS : 0 < S) :
    IntervalPartition l S where
  pts k := l * (2 * (k : ℝ) - (S : ℝ)) / (S : ℝ)
  strictMono_pts := by
    intro i j hij
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    refine div_lt_div_of_pos_right ?_ hS_pos
    nlinarith
  pts_zero := by
    have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
    simp only [Fin.val_zero, CharP.cast_eq_zero]
    field_simp
    ring
  pts_last := by
    have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
    simp only [Fin.val_last]
    field_simp
    ring

@[simp, grind =]
theorem uniformPartition_pts (l : ℝ) (hl : 0 < l) (S : ℕ) (hS : 0 < S) (k : Fin (S + 1)) :
    (uniformPartition l hl S hS).pts k = l * (2 * (k : ℝ) - (S : ℝ)) / (S : ℝ) := by
  rfl

@[simp, grind =]
theorem uniformPartition_subinterval (l : ℝ) (hl : 0 < l) (S : ℕ) (hS : 0 < S) (i : Fin S) :
    (uniformPartition l hl S hS).subinterval i = uniformSubinterval l S i.1 := by
  rw [IntervalPartition.subinterval_def, uniformSubinterval_def]
  congr 1
  simp only [uniformPartition_pts, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Decomposition of $[-l, l[$ as the union of `uniformSubinterval l S s` over
$s \in \mathrm{range}\,S$ for $0 < l$ and $0 < S$. -/
theorem Ico_eq_biUnion_uniformSubinterval {l : ℝ} (hl : 0 < l) {S : ℕ} (hS : 0 < S) :
    Set.Ico (-l) l = ⋃ s ∈ Finset.range S, uniformSubinterval l S s := by
  rw [← (uniformPartition l hl S hS).iUnion_subinterval]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, uniformPartition_subinterval]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨s, hs, hx⟩ ↦ ⟨⟨s, hs⟩, hx⟩⟩

/-- Pairwise disjointness of the uniform $S$-grid cells over `Finset.range S`. -/
theorem pairwiseDisjoint_uniformSubinterval {l : ℝ} (hl : 0 < l) {S : ℕ} (hS : 0 < S) :
    (Finset.range S : Set ℕ).PairwiseDisjoint (uniformSubinterval l S) := by
  intro s₁ hs₁ s₂ hs₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
  let i₁ : Fin S := ⟨s₁, hs₁⟩
  let i₂ : Fin S := ⟨s₂, hs₂⟩
  have hij : i₁ ≠ i₂ := fun h ↦ hne (congrArg Fin.val h)
  simpa [i₁, i₂] using (uniformPartition l hl S hS).disjoint_subinterval hij

/-- Every $x \in [-l, l[$ belongs to a unique uniform $S$-grid cell with
$s \in \mathrm{range}\,S$. -/
theorem existsUnique_mem_uniformSubinterval {l : ℝ} (hl : 0 < l) {S : ℕ} (hS : 0 < S)
    {x : ℝ} (hx : x ∈ Set.Ico (-l) l) :
    ∃! s : ℕ, s ∈ Finset.range S ∧ x ∈ uniformSubinterval l S s := by
  obtain ⟨i, hi, huniq⟩ := (uniformPartition l hl S hS).existsUnique_mem_subinterval hx
  rw [uniformPartition_subinterval] at hi
  refine ⟨i.1, ⟨Finset.mem_range.mpr i.2, hi⟩, ?_⟩
  rintro s ⟨hs, hxs⟩
  have hs_eq : (⟨s, Finset.mem_range.mp hs⟩ : Fin S) = i := by
    apply huniq
    simpa using hxs
  exact congrArg Fin.val hs_eq

/-- For $0 < l$ and $s < S$, the midpoint `uniformMidpoint l S s` belongs to
`uniformSubinterval l S s`. -/
theorem uniformMidpoint_mem_uniformSubinterval {l : ℝ} (hl : 0 < l) {S s : ℕ} (hs : s < S) :
    uniformMidpoint l S s ∈ uniformSubinterval l S s := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hs)
  rw [mem_uniformSubinterval_iff, uniformMidpoint_def]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hS_pos.le,
    div_lt_div_of_pos_right (by linarith) hS_pos⟩

/-- For $0 < l$ and $s < S$, the midpoint `uniformMidpoint l S s` lies in $(-l, l)$. -/
theorem uniformMidpoint_mem_Ioo {l : ℝ} (hl : 0 < l) {S s : ℕ} (hs : s < S) :
    uniformMidpoint l S s ∈ Set.Ioo (-l) l := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hs)
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hs_le : (s : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hs
  rw [Set.mem_Ioo, uniformMidpoint_def, lt_div_iff₀ hS_pos, div_lt_iff₀ hS_pos]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Distance bound $|\mathrm{uniformMidpoint}(l, S, s) - x| \le l / S$ for every point $x$ in
`uniformSubinterval l S s`. -/
theorem abs_uniformMidpoint_sub_le {l : ℝ} {S s : ℕ} {x : ℝ}
    (hx : x ∈ uniformSubinterval l S s) :
    |uniformMidpoint l S s - x| ≤ l / (S : ℝ) := by
  rw [mem_uniformSubinterval_iff] at hx
  have hleft : uniformMidpoint l S s - l / (S : ℝ) =
      l * (2 * (s : ℝ) - (S : ℝ)) / (S : ℝ) := by
    rw [uniformMidpoint_def, ← sub_div]
    ring
  have hright : uniformMidpoint l S s + l / (S : ℝ) =
      l * (2 * (s : ℝ) + 2 - (S : ℝ)) / (S : ℝ) := by
    rw [uniformMidpoint_def, ← add_div]
    ring
  rw [abs_le]
  exact ⟨by linarith [hx.2, hright], by linarith [hx.1, hleft]⟩

/-- Evaluating a sum of uniform-grid cell indicators at a point $x$ in
`uniformSubinterval l S s₀` with $s_0 < S$ selects the $s_0$-th summand. -/
theorem sum_uniformSubinterval_indicator_of_mem {l : ℝ} (hl : 0 < l) {S s₀ : ℕ}
    (hs₀ : s₀ < S) {x : ℝ} (hx : x ∈ uniformSubinterval l S s₀) (F : ℕ → ℝ → ℝ) :
    (∑ s ∈ Finset.range S, Set.indicator (uniformSubinterval l S s) (F s) x) = F s₀ x := by
  have hS : 0 < S := Nat.zero_lt_of_lt hs₀
  have hpwd := pairwiseDisjoint_uniformSubinterval hl hS
  rw [Finset.sum_eq_single s₀]
  · exact Set.indicator_of_mem hx (F s₀)
  · intro s hs hne
    have hdisj := hpwd hs (Finset.mem_range.mpr hs₀) hne
    exact Set.indicator_of_notMem (fun hxs ↦ Set.disjoint_left.mp hdisj hxs hx) (F s)
  · intro hnotMem
    exact False.elim (hnotMem (Finset.mem_range.mpr hs₀))

/-- Pointwise convergence of the uniform-grid midpoint step approximation to $A(x)$ at any
$x \in [-l, l[$ where $A$ is continuous within $[-l, l[$. -/
theorem tendsto_sum_uniformSubinterval_indicator {l : ℝ} (hl : 0 < l) {x : ℝ}
    (hx : x ∈ Set.Ico (-l) l) {A : ℝ → ℝ} (hA : ContinuousWithinAt A (Set.Ico (-l) l) x) :
    Filter.Tendsto
      (fun S : ℕ ↦ ∑ s ∈ Finset.range S,
        Set.indicator (uniformSubinterval l S s) (fun _ ↦ A (uniformMidpoint l S s)) x)
      Filter.atTop (𝓝 (A x)) := by
  classical
  let sIdx : ∀ S : ℕ, 0 < S → ℕ := fun S hS ↦
    (existsUnique_mem_uniformSubinterval hl hS hx).choose
  have hsIdx_spec : ∀ (S : ℕ) (hS : 0 < S),
      sIdx S hS ∈ Finset.range S ∧ x ∈ uniformSubinterval l S (sIdx S hS) :=
    fun S hS ↦ (existsUnique_mem_uniformSubinterval hl hS hx).choose_spec.1
  let m : ℕ → ℝ := fun S ↦
    if hS : 0 < S then uniformMidpoint l S (sIdx S hS) else x
  have hm_pos : ∀ (S : ℕ) (hS : 0 < S), m S = uniformMidpoint l S (sIdx S hS) :=
    fun S hS ↦ dite_eq_left_of_eq_true (eq_true hS)
  have hm_mem : ∀ S : ℕ, m S ∈ Set.Ico (-l) l := by
    intro S
    by_cases hS : 0 < S
    · rw [hm_pos S hS]
      exact Set.Ioo_subset_Ico_self
        (uniformMidpoint_mem_Ioo hl (Finset.mem_range.mp (hsIdx_spec S hS).1))
    · have hm_neg : m S = x := dite_eq_right_of_eq_false (eq_false hS)
      exact hm_neg ▸ hx
  have hm_dist : ∀ᶠ S : ℕ in Filter.atTop, dist (m S) x ≤ l / (S : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun S hS1 ↦ ?_⟩
    have hS : 0 < S := Nat.lt_of_lt_of_le Nat.zero_lt_one hS1
    rw [hm_pos S hS, Real.dist_eq]
    exact abs_uniformMidpoint_sub_le (hsIdx_spec S hS).2
  have hdiv : Filter.Tendsto (fun S : ℕ ↦ l / (S : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm_tendsto_dist : Filter.Tendsto (fun S ↦ dist (m S) x) Filter.atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ dist_nonneg)) hm_dist hdiv
  have hm_tendsto : Filter.Tendsto m Filter.atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr hm_tendsto_dist
  have hm_within : Filter.Tendsto m Filter.atTop (𝓝[Set.Ico (-l) l] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm_tendsto, Filter.Eventually.of_forall hm_mem⟩
  have hAm : Filter.Tendsto (fun S ↦ A (m S)) Filter.atTop (𝓝 (A x)) :=
    hA.tendsto.comp hm_within
  refine hAm.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun S hS1 ↦ ?_⟩
  have hS : 0 < S := Nat.lt_of_lt_of_le Nat.zero_lt_one hS1
  have hs_lt : sIdx S hS < S := Finset.mem_range.mp (hsIdx_spec S hS).1
  rw [hm_pos S hS]
  exact (sum_uniformSubinterval_indicator_of_mem hl hs_lt (hsIdx_spec S hS).2
    (fun s _ ↦ A (uniformMidpoint l S s))).symm

/-- Pointwise convergence of the uniform-grid midpoint step approximation when $A$ is
continuous on $[-l, l[$. -/
theorem tendsto_sum_uniformSubinterval_indicator_of_continuousOn_Ico {l : ℝ} (hl : 0 < l)
    {x : ℝ} (hx : x ∈ Set.Ico (-l) l) {A : ℝ → ℝ} (hA : ContinuousOn A (Set.Ico (-l) l)) :
    Filter.Tendsto
      (fun S : ℕ ↦ ∑ s ∈ Finset.range S,
        Set.indicator (uniformSubinterval l S s) (fun _ ↦ A (uniformMidpoint l S s)) x)
      Filter.atTop (𝓝 (A x)) :=
  tendsto_sum_uniformSubinterval_indicator hl hx (hA x hx)

/-- Pointwise convergence of the uniform-grid midpoint step approximation when $A$ is
continuous on $[-l, l]$. -/
theorem tendsto_sum_uniformSubinterval_indicator_of_continuousOn_Icc {l : ℝ} (hl : 0 < l)
    {x : ℝ} (hx : x ∈ Set.Ico (-l) l) {A : ℝ → ℝ} (hA : ContinuousOn A (Set.Icc (-l) l)) :
    Filter.Tendsto
      (fun S : ℕ ↦ ∑ s ∈ Finset.range S,
        Set.indicator (uniformSubinterval l S s) (fun _ ↦ A (uniformMidpoint l S s)) x)
      Filter.atTop (𝓝 (A x)) :=
  tendsto_sum_uniformSubinterval_indicator hl hx ((hA.mono Set.Ico_subset_Icc_self) x hx)

/-- Partition-of-unity identity on $[-l, l[$ for indicators of the uniform $S$-grid cells. -/
theorem sum_uniformSubinterval_indicator_eq {l : ℝ} (hl : 0 < l) {S : ℕ} (hS : 0 < S)
    {x : ℝ} (hx : x ∈ Set.Ico (-l) l) (g : ℝ → ℝ) :
    (∑ s ∈ Finset.range S, Set.indicator (uniformSubinterval l S s) g x) = g x := by
  obtain ⟨s₀, ⟨hs₀_mem, hx_mem⟩, _⟩ := existsUnique_mem_uniformSubinterval hl hS hx
  exact sum_uniformSubinterval_indicator_of_mem hl (Finset.mem_range.mp hs₀_mem) hx_mem
    (fun _ ↦ g)

/-- Pointwise convergence of uniform-grid midpoint approximations of finite linear combinations
$\sum_{n \in J} A_n(x) B_n(x)$ at any $x \in [-l, l[$ where each $A_n$ ($n \in J$) is continuous
within $[-l, l[$. -/
theorem tendsto_sum_uniformSubinterval_indicator_sum_mul {ι : Type*} (J : Finset ι)
    {l : ℝ} (hl : 0 < l) {x : ℝ} (hx : x ∈ Set.Ico (-l) l)
    (A B : ι → ℝ → ℝ) (hA : ∀ n ∈ J, ContinuousWithinAt (A n) (Set.Ico (-l) l) x) :
    Filter.Tendsto
      (fun S : ℕ ↦ ∑ s ∈ Finset.range S,
        Set.indicator (uniformSubinterval l S s)
          (fun y ↦ ∑ n ∈ J, A n (uniformMidpoint l S s) * B n y) x)
      Filter.atTop (𝓝 (∑ n ∈ J, A n x * B n x)) := by
  have hsum : Filter.Tendsto
      (fun S : ℕ ↦ ∑ n ∈ J,
        (∑ s ∈ Finset.range S,
          Set.indicator (uniformSubinterval l S s) (fun _ ↦ A n (uniformMidpoint l S s)) x) *
          B n x)
      Filter.atTop (𝓝 (∑ n ∈ J, A n x * B n x)) :=
    tendsto_finsetSum J (fun n hn ↦
      (tendsto_sum_uniformSubinterval_indicator hl hx (hA n hn)).mul_const (B n x))
  refine hsum.congr (fun S ↦ ?_)
  have hind : ∀ s ∈ Finset.range S,
      Set.indicator (uniformSubinterval l S s)
        (fun y ↦ ∑ n ∈ J, A n (uniformMidpoint l S s) * B n y) x =
      ∑ n ∈ J, Set.indicator (uniformSubinterval l S s)
        (fun _ ↦ A n (uniformMidpoint l S s)) x * B n x := by
    intro s _
    by_cases hxs : x ∈ uniformSubinterval l S s
    · simp [Set.indicator_of_mem hxs]
    · simp [Set.indicator_of_notMem hxs]
  rw [Finset.sum_congr rfl hind, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [Finset.sum_mul]

/-! ### 4. Four-quarter partition of `[-π, π[` -/

/-- The four-quarter partition $(-\pi, -\pi/2, 0, \pi/2, \pi)$ of $[-\pi, \pi[$. -/
noncomputable def piQuarterPartition : IntervalPartition Real.pi 4 where
  pts := ![-Real.pi, -Real.pi / 2, 0, Real.pi / 2, Real.pi]
  strictMono_pts := by
    refine Fin.strictMono_iff_lt_succ.mpr (fun i ↦ ?_)
    have hpi : 0 < Real.pi := Real.pi_pos
    fin_cases i
    · change -Real.pi < -Real.pi / 2; linarith
    · change -Real.pi / 2 < 0; linarith
    · change (0 : ℝ) < Real.pi / 2; linarith
    · change Real.pi / 2 < Real.pi; linarith
  pts_zero := rfl
  pts_last := rfl

@[simp]
theorem piQuarterPartition_subinterval_zero :
    piQuarterPartition.subinterval 0 = Set.Ico (-Real.pi) (-Real.pi / 2) := by
  rfl

@[simp]
theorem piQuarterPartition_subinterval_one :
    piQuarterPartition.subinterval 1 = Set.Ico (-Real.pi / 2) 0 := by
  rfl

@[simp]
theorem piQuarterPartition_subinterval_two :
    piQuarterPartition.subinterval 2 = Set.Ico 0 (Real.pi / 2) := by
  rfl

@[simp]
theorem piQuarterPartition_subinterval_three :
    piQuarterPartition.subinterval 3 = Set.Ico (Real.pi / 2) Real.pi := by
  rfl

@[simp]
theorem piQuarterPartition_interiorBreakpoints :
    piQuarterPartition.interiorBreakpoints = {-Real.pi / 2, 0, Real.pi / 2} := by
  ext x
  simp only [IntervalPartition.mem_interiorBreakpoints_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk0, hk4, rfl⟩
    fin_cases k
    · exact False.elim (hk0 rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (hk4 rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩
    · exact ⟨3, by decide, by decide, rfl⟩

/-- Expansion of `stepFun piQuarterPartition val x` into the sum of indicators of the four
quarter-intervals $[-\pi, -\pi/2[$, $[-\pi/2, 0[$, $[0, \pi/2[$, and $[\pi/2, \pi[$. -/
theorem stepFun_piQuarterPartition (val : Fin 4 → ℝ) (x : ℝ) :
    stepFun piQuarterPartition val x =
      Set.indicator (Set.Ico (-Real.pi) (-Real.pi / 2)) (fun _ ↦ val 0) x +
        Set.indicator (Set.Ico (-Real.pi / 2) 0) (fun _ ↦ val 1) x +
        Set.indicator (Set.Ico 0 (Real.pi / 2)) (fun _ ↦ val 2) x +
        Set.indicator (Set.Ico (Real.pi / 2) Real.pi) (fun _ ↦ val 3) x := by
  rw [stepFun_def, Fin.sum_univ_four, piQuarterPartition_subinterval_zero,
    piQuarterPartition_subinterval_one, piQuarterPartition_subinterval_two,
    piQuarterPartition_subinterval_three]

/-- Every constant $c \in \mathbb{R}$ equals the sum of its indicators over the four quarters of
$[-\pi, \pi[$ at every $x \in [-\pi, \pi[$. -/
theorem const_eq_piQuarter_step (c : ℝ) {x : ℝ} (hx : x ∈ Set.Ico (-Real.pi) Real.pi) :
    c = Set.indicator (Set.Ico (-Real.pi) (-Real.pi / 2)) (fun _ ↦ c) x +
      Set.indicator (Set.Ico (-Real.pi / 2) 0) (fun _ ↦ c) x +
      Set.indicator (Set.Ico 0 (Real.pi / 2)) (fun _ ↦ c) x +
      Set.indicator (Set.Ico (Real.pi / 2) Real.pi) (fun _ ↦ c) x := by
  rw [← stepFun_piQuarterPartition (fun _ ↦ c) x, stepFun_const piQuarterPartition c hx]

/-! ### 5. Quadratic-Hölder constancy rigidity -/

/-- Any function $g : \mathbb{R} \to \mathbb{R}$ satisfying $|g(x + h) - g(x)| \le C |h|^2$
whenever $x, x + h \in [a, b[$ is constant on $[a, b[$. -/
theorem eq_of_abs_sub_le_mul_sq_on_Ico {a b C : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Ico a b, ∀ h : ℝ, x + h ∈ Set.Ico a b → |g (x + h) - g x| ≤ C * |h| ^ 2)
    {x : ℝ} (hx : x ∈ Set.Ico a b) {y : ℝ} (hy : y ∈ Set.Ico a b) :
    g x = g y := by
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hbound : ∀ N : ℕ, 1 ≤ N → |g y - g x| ≤ (M * |y - x| ^ 2) / (N : ℝ) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    let h : ℝ := (y - x) / (N : ℝ)
    let z : ℕ → ℝ := fun k ↦ x + (k : ℝ) * h
    have hz_mem : ∀ k : ℕ, k ≤ N → z k ∈ Set.Ico a b := by
      intro k hk
      let t : ℝ := (k : ℝ) / (N : ℝ)
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hN_pos.le
      have ht1 : t ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      have hzk_eq : z k = (1 - t) * x + t * y := by
        simp only [z, h, t]
        ring
      rw [hzk_eq]
      refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · rw [← ht_zero]
        linarith [hx.2]
      · nlinarith [hx.2, hy.2]
    have htele : g y - g x = ∑ k ∈ Finset.range N, (g (z (k + 1)) - g (z k)) := by
      rw [Finset.sum_range_sub (fun k ↦ g (z k)) N]
      have hz0 : z 0 = x := by simp [z]
      have hzN : z N = y := by
        simp only [z, h]
        field_simp
        ring
      rw [hz0, hzN]
    have hstep : ∀ k ∈ Finset.range N,
        |g (z (k + 1)) - g (z k)| ≤ M * (|y - x| ^ 2 / (N : ℝ) ^ 2) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hzk_succ : z (k + 1) = z k + h := by
        simp only [z, Nat.cast_add, Nat.cast_one]
        ring
      rw [hzk_succ]
      have hstep_C := hg (z k) (hz_mem k hk_lt.le) h (hzk_succ ▸ hz_mem (k + 1) hk_lt)
      have hCM : C * |h| ^ 2 ≤ M * |h| ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg |h|)
      have hh_sq : |h| ^ 2 = |y - x| ^ 2 / (N : ℝ) ^ 2 := by
        simp [h, abs_div, abs_of_pos hN_pos, div_pow]
      rw [hh_sq] at hstep_C hCM
      exact hstep_C.trans hCM
    calc |g y - g x|
      _ = |∑ k ∈ Finset.range N, (g (z (k + 1)) - g (z k))| := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range N, |g (z (k + 1)) - g (z k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, M * (|y - x| ^ 2 / (N : ℝ) ^ 2) := Finset.sum_le_sum hstep
      _ = (N : ℝ) * (M * (|y - x| ^ 2 / (N : ℝ) ^ 2)) := by simp
      _ = (M * |y - x| ^ 2) / (N : ℝ) := by field_simp
  have htend : Filter.Tendsto (fun N : ℕ ↦ (M * |y - x| ^ 2) / (N : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle_zero : |g y - g x| ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
  have heq_zero : g y - g x = 0 := abs_nonpos_iff.mp hle_zero
  linarith

/-- Any function $g : \mathbb{R} \to \mathbb{R}$ satisfying $|g(x + h) - g(x)| \le C |h|^2$ for
all $x \in [a, b[$ and $h \in \mathbb{R}$ is constant on $[a, b[$. -/
theorem eq_of_abs_sub_le_mul_sq {a b C : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Ico a b, ∀ h : ℝ, |g (x + h) - g x| ≤ C * |h| ^ 2)
    {x : ℝ} (hx : x ∈ Set.Ico a b) {y : ℝ} (hy : y ∈ Set.Ico a b) :
    g x = g y :=
  eq_of_abs_sub_le_mul_sq_on_Ico (fun x hx h _ ↦ hg x hx h) hx hy

end Papers.arxiv_1505_06247

end
