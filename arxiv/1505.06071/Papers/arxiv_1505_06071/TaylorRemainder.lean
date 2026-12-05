module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meenu Goyal, P. N. Agrawal, "Bivaraiate
   Generalized Baskakov Kantorovich Operators", arXiv:1505.06071,
   https://arxiv.org/abs/1505.06071. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.OrderClosed
public import Papers.arxiv_1505_06071.Defs

/-!
# Taylor Remainder Estimates and Basis Weight Derivatives

This module establishes the first-, second-, and third-order bivariate Taylor remainder expansions
on $I = [0, \infty)^2$ with local-global $\varepsilon$-bounds in the weighted spaces
$C_{\gamma_1,\gamma_2}^m(I)$ ($m \in \{1, 2, 3\}$), the logarithmic derivative identities for the
generalized Baskakov basis weights $W_{n,k}^a(x)$ and $W_{n_1,n_2,k_1,k_2}^a(x,y)$ used in
Sections 4.2--4.3 (Theorems 5, 6, and 7), the counterexample to the printed second-derivative
coefficients in Theorem 5, and intended-domain non-vacuity witnesses for $C_B^2(I)$ and
$C_{\gamma_1,\gamma_2}^3(I)$.

## Main declarations

* `Papers.arxiv_1505_06071.taylorRemainder1` / `taylorRemainder2` / `taylorRemainder3`:
  first-, second-, and third-order Taylor remainders on $I = [0,\infty)^2$.
* `Papers.arxiv_1505_06071.abs_taylorRemainder1_le_add_abs` / `abs_taylorRemainder1_le`:
  first-order local-global $\varepsilon$-bound for $f \in C_{\gamma_1,\gamma_2}^1(I)$.
* `Papers.arxiv_1505_06071.abs_taylorRemainder2_le`:
  second-order local-global $\varepsilon$-bound for $f \in C_{\gamma_1,\gamma_2}^2(I)$.
* `Papers.arxiv_1505_06071.abs_taylorRemainder3_le`:
  third-order local-global $\varepsilon$-bound for $f \in C_{\gamma_1,\gamma_2}^3(I)$.
* `Papers.arxiv_1505_06071.hasDerivAt_baskakovWeight1D` / `hasDerivAt_baskakovWeight2D_fst` /
  `hasDerivAt_baskakovWeight2D_snd`: derivatives of $W_{n,k}^a$ and $W_{n_1,n_2,k_1,k_2}^a$.
* `Papers.arxiv_1505_06071.counterexample_theorem5_printed`: counterexample showing that for
  $f(u,v) = u^2 \in C_{2,0}^2(I)$ at $(x,y) = (1,0)$ and $a = 0$, the printed Theorem 5 limit
  formula evaluates to $2$ whereas the true Voronovskaja limit expression evaluates to $1$.
* `Papers.arxiv_1505_06071.isCB2_exp_neg_add` / `isWeightedC3_testMonomial_two_one`:
  non-vacuity witnesses for $C_B^2(I)$ and $C_{2,1}^3(I)$.
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology

/-! ### Bivariate Taylor Remainders of Orders 1, 2, and 3 -/

/-- First-order Taylor remainder of $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ centered at
$(x, y)$ and evaluated at $p = (u, v)$ (`main.tex` lines 547--550):
$R_1(f; x, y)(u, v) = f(u, v) - (f(x, y) + f_x(x, y)(u - x) + f_y(x, y)(v - y))$. -/
noncomputable def taylorRemainder1 (f : ℝ × ℝ → ℝ) (x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y))

lemma taylorRemainder1_def (f : ℝ × ℝ → ℝ) (x y : ℝ) (p : ℝ × ℝ) :
    taylorRemainder1 f x y p =
      f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) +
        partialDerivY f (x, y) * (p.2 - y)) := by rfl

@[simp]
lemma taylorRemainder1_apply (f : ℝ × ℝ → ℝ) (x y u v : ℝ) :
    taylorRemainder1 f x y (u, v) =
      f (u, v) - (f (x, y) + partialDerivX f (x, y) * (u - x) +
        partialDerivY f (x, y) * (v - y)) := by rfl

lemma taylorRemainder1_self (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    taylorRemainder1 f x y (x, y) = 0 := by simp [taylorRemainder1]

lemma continuousOn_taylorRemainder1 {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f quadrantI) (x y : ℝ) :
    ContinuousOn (taylorRemainder1 f x y) quadrantI := by
  unfold taylorRemainder1; fun_prop

/-- Second-order Taylor remainder of $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ centered at
$(x, y)$ and evaluated at $p = (u, v)$ (`main.tex` lines 500--504). -/
noncomputable def taylorRemainder2 (f : ℝ × ℝ → ℝ) (x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y) +
    (1 / 2) * (partialDerivXX f (x, y) * (p.1 - x) ^ 2 +
      2 * partialDerivXY f (x, y) * (p.1 - x) * (p.2 - y) +
      partialDerivYY f (x, y) * (p.2 - y) ^ 2))

lemma taylorRemainder2_def (f : ℝ × ℝ → ℝ) (x y : ℝ) (p : ℝ × ℝ) :
    taylorRemainder2 f x y p =
      f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y) +
        (1 / 2) * (partialDerivXX f (x, y) * (p.1 - x) ^ 2 +
          2 * partialDerivXY f (x, y) * (p.1 - x) * (p.2 - y) +
          partialDerivYY f (x, y) * (p.2 - y) ^ 2)) := by rfl

@[simp]
lemma taylorRemainder2_apply (f : ℝ × ℝ → ℝ) (x y u v : ℝ) :
    taylorRemainder2 f x y (u, v) =
      f (u, v) - (f (x, y) + partialDerivX f (x, y) * (u - x) +
        partialDerivY f (x, y) * (v - y) +
        (1 / 2) * (partialDerivXX f (x, y) * (u - x) ^ 2 +
          2 * partialDerivXY f (x, y) * (u - x) * (v - y) +
          partialDerivYY f (x, y) * (v - y) ^ 2)) := by rfl

lemma taylorRemainder2_self (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    taylorRemainder2 f x y (x, y) = 0 := by simp [taylorRemainder2]

lemma continuousOn_taylorRemainder2 {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f quadrantI) (x y : ℝ) :
    ContinuousOn (taylorRemainder2 f x y) quadrantI := by
  unfold taylorRemainder2; fun_prop

/-- Third-order Taylor remainder of $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ centered at
$(x, y)$ and evaluated at $p = (u, v)$ (`main.tex` lines 599--616). -/
noncomputable def taylorRemainder3 (f : ℝ × ℝ → ℝ) (x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y) +
    (1 / 2) * (partialDerivXX f (x, y) * (p.1 - x) ^ 2 +
      2 * partialDerivXY f (x, y) * (p.1 - x) * (p.2 - y) +
      partialDerivYY f (x, y) * (p.2 - y) ^ 2) +
    (1 / 6) * (partialDerivXXX f (x, y) * (p.1 - x) ^ 3 +
      3 * partialDerivXXY f (x, y) * (p.1 - x) ^ 2 * (p.2 - y) +
      3 * partialDerivXYY f (x, y) * (p.1 - x) * (p.2 - y) ^ 2 +
      partialDerivYYY f (x, y) * (p.2 - y) ^ 3))

lemma taylorRemainder3_def (f : ℝ × ℝ → ℝ) (x y : ℝ) (p : ℝ × ℝ) :
    taylorRemainder3 f x y p =
      f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y) +
        (1 / 2) * (partialDerivXX f (x, y) * (p.1 - x) ^ 2 +
          2 * partialDerivXY f (x, y) * (p.1 - x) * (p.2 - y) +
          partialDerivYY f (x, y) * (p.2 - y) ^ 2) +
        (1 / 6) * (partialDerivXXX f (x, y) * (p.1 - x) ^ 3 +
          3 * partialDerivXXY f (x, y) * (p.1 - x) ^ 2 * (p.2 - y) +
          3 * partialDerivXYY f (x, y) * (p.1 - x) * (p.2 - y) ^ 2 +
          partialDerivYYY f (x, y) * (p.2 - y) ^ 3)) := by rfl

@[simp]
lemma taylorRemainder3_apply (f : ℝ × ℝ → ℝ) (x y u v : ℝ) :
    taylorRemainder3 f x y (u, v) =
      f (u, v) - (f (x, y) + partialDerivX f (x, y) * (u - x) +
        partialDerivY f (x, y) * (v - y) +
        (1 / 2) * (partialDerivXX f (x, y) * (u - x) ^ 2 +
          2 * partialDerivXY f (x, y) * (u - x) * (v - y) +
          partialDerivYY f (x, y) * (v - y) ^ 2) +
        (1 / 6) * (partialDerivXXX f (x, y) * (u - x) ^ 3 +
          3 * partialDerivXXY f (x, y) * (u - x) ^ 2 * (v - y) +
          3 * partialDerivXYY f (x, y) * (u - x) * (v - y) ^ 2 +
          partialDerivYYY f (x, y) * (v - y) ^ 3)) := by rfl

lemma taylorRemainder3_self (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    taylorRemainder3 f x y (x, y) = 0 := by simp [taylorRemainder3]

lemma continuousOn_taylorRemainder3 {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f quadrantI) (x y : ℝ) :
    ContinuousOn (taylorRemainder3 f x y) quadrantI := by
  unfold taylorRemainder3; fun_prop

/-! ### 1D Mean Value Theorem on $[0, \infty)$ for Orders 1, 2, and 3 -/

private lemma continuousOn_Icc_of_diff_Ici {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g (Set.Ici 0) t)
    {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn g (Set.Icc a b) := by
  intro t ht
  exact (hg t (le_trans ha ht.1)).continuousWithinAt.mono (fun _ hs ↦ le_trans ha hs.1)

private lemma hasDerivAt_on_Ioo_of_diff_Ici {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g (Set.Ici 0) t)
    (hg' : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g (Set.Ici 0) t = g' t)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t := by
  intro t ht
  have ht_pos : 0 < t := lt_of_le_of_lt ha ht.1
  have ht0 : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht_pos
  have h1 := (hg t ht0).hasDerivWithinAt
  rw [hg' t ht0] at h1
  exact h1.hasDerivAt (Ici_mem_nhds ht_pos)

private lemma hasDerivAt_sub_sq (x t : ℝ) :
    HasDerivAt (fun s ↦ (s - x) ^ 2) (2 * (t - x)) t := by
  have h2 := ((hasDerivAt_id' t).sub_const x).pow 2
  change HasDerivAt (fun s ↦ (s - x) ^ 2) ((2 : ℕ) * (t - x) ^ (2 - 1) * 1) t at h2
  convert h2 using 1; push_cast; ring

private lemma hasDerivAt_sub_cube (x t : ℝ) :
    HasDerivAt (fun s ↦ (s - x) ^ 3) (3 * (t - x) ^ 2) t := by
  have h2 := ((hasDerivAt_id' t).sub_const x).pow 3
  change HasDerivAt (fun s ↦ (s - x) ^ 3) ((3 : ℕ) * (t - x) ^ (3 - 1) * 1) t at h2
  convert h2 using 1; push_cast; ring

private lemma exists_mvt1_Ici {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g (Set.Ici 0) t)
    (hg' : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g (Set.Ici 0) t = g' t)
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ∃ ξ ∈ Set.uIcc x u, g u - g x = g' ξ * (u - x) := by
  rcases lt_trichotomy x u with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (continuousOn_Icc_of_diff_Ici hg hx) (hasDerivAt_on_Ioo_of_diff_Ici hg hg' hx)
    refine ⟨ξ, ?_, ?_⟩
    · rw [Set.uIcc_of_le (le_of_lt hlt)]; exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    · rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))]
  · exact ⟨x, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (continuousOn_Icc_of_diff_Ici hg hu) (hasDerivAt_on_Ioo_of_diff_Ici hg hg' hu)
    refine ⟨ξ, ?_, ?_⟩
    · rw [Set.uIcc_of_ge (le_of_lt hgt)]; exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    · have h1 : g' ξ * (x - u) = g x - g u := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hgt))]
      linarith

private lemma exists_cauchy_mvt_uIcc {R R' S S' : ℝ → ℝ} {x u : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hRx : R x = 0) (hSx : S x = 0)
    (hR_cont : ∀ {a b}, 0 ≤ a → ContinuousOn R (Set.Icc a b))
    (hR_deriv : ∀ {a b}, 0 ≤ a → ∀ t ∈ Set.Ioo a b, HasDerivAt R (R' t) t)
    (hS_cont : ∀ a b, ContinuousOn S (Set.Icc a b))
    (hS_deriv : ∀ t, HasDerivAt S (S' t) t) (hne : x ≠ u) :
    ∃ ξ ∈ Set.uIcc x u, 0 ≤ ξ ∧ ξ ≠ x ∧ S u * R' ξ = R u * S' ξ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R' hlt
      (hR_cont hx) (hR_deriv hx) S S' (hS_cont x u) (fun t _ ↦ hS_deriv t)
    refine ⟨ξ, ?_, le_trans hx (le_of_lt hξ.1), ne_of_gt hξ.1, ?_⟩
    · rw [Set.uIcc_of_le (le_of_lt hlt)]; exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    · rw [hRx, hSx, sub_zero, sub_zero] at hratio; exact hratio
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R' hgt
      (hR_cont hu) (hR_deriv hu) S S' (hS_cont u x) (fun t _ ↦ hS_deriv t)
    refine ⟨ξ, ?_, le_trans hu (le_of_lt hξ.1), ne_of_lt hξ.2, ?_⟩
    · rw [Set.uIcc_of_ge (le_of_lt hgt)]; exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    · rw [hRx, hSx, zero_sub, zero_sub] at hratio; linarith

private lemma exists_mvt2_Ici {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g (Set.Ici 0) t)
    (hg' : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g (Set.Ici 0) t = g' t)
    (hdg' : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g' (Set.Ici 0) t)
    (hg'' : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g' (Set.Ici 0) t = g'' t)
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ∃ ξ ∈ Set.uIcc x u,
      g u - g x - g' x * (u - x) - (1 / 2) * g'' x * (u - x) ^ 2 =
        (1 / 2) * (g'' ξ - g'' x) * (u - x) ^ 2 := by
  by_cases hne : x = u
  · subst hne; exact ⟨x, Set.left_mem_uIcc, by ring⟩
  let R : ℝ → ℝ := fun t ↦ g t - g x - g' x * (t - x) - (1 / 2) * g'' x * (t - x) ^ 2
  let R' : ℝ → ℝ := fun t ↦ g' t - g' x - g'' x * (t - x)
  have hR_cont : ∀ {a b}, 0 ≤ a → ContinuousOn R (Set.Icc a b) := by
    intro a b ha
    have hc : ContinuousOn g (Set.Icc a b) := continuousOn_Icc_of_diff_Ici hg ha
    fun_prop
  have hR_deriv : ∀ {a b}, 0 ≤ a → ∀ t ∈ Set.Ioo a b, HasDerivAt R (R' t) t := by
    intro a b ha t ht
    have hd1 := hasDerivAt_on_Ioo_of_diff_Ici hg hg' ha t ht
    have hm1 := ((hasDerivAt_id' t).sub_const x).const_mul (g' x)
    have hm2 := (hasDerivAt_sub_sq x t).const_mul ((1 / 2) * g'' x)
    convert ((hd1.sub (hasDerivAt_const t (g x))).sub hm1).sub hm2 using 1; ring
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_nonneg, hξ₁_ne, hratio⟩ := exists_cauchy_mvt_uIcc hx hu
    (by simp [R]) (by simp) hR_cont hR_deriv (fun a b ↦ by fun_prop) (hasDerivAt_sub_sq x) hne
  obtain ⟨ξ₂, hξ₂, hmvt⟩ := exists_mvt1_Ici hdg' hg'' hx hξ₁_nonneg
  refine ⟨ξ₂, Set.uIcc_subset_uIcc_left hξ₁_mem hξ₂, ?_⟩
  have hR' : R' ξ₁ = (g'' ξ₂ - g'' x) * (ξ₁ - x) := by dsimp [R']; linarith
  rw [hR'] at hratio
  have hcalc : (ξ₁ - x) * (R u - (1 / 2) * (g'' ξ₂ - g'' x) * (u - x) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hcalc with hzero | hzero
  · exact False.elim (sub_ne_zero.mpr hξ₁_ne hzero)
  · dsimp [R] at hzero; linarith

private lemma exists_mvt3_Ici {g g' g'' g''' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g (Set.Ici 0) t)
    (hg' : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g (Set.Ici 0) t = g' t)
    (hdg' : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g' (Set.Ici 0) t)
    (hg'' : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g' (Set.Ici 0) t = g'' t)
    (hdg'' : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ g'' (Set.Ici 0) t)
    (hg''' : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g'' (Set.Ici 0) t = g''' t)
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ∃ ξ ∈ Set.uIcc x u,
      g u - g x - g' x * (u - x) - (1 / 2) * g'' x * (u - x) ^ 2 -
          (1 / 6) * g''' x * (u - x) ^ 3 =
        (1 / 6) * (g''' ξ - g''' x) * (u - x) ^ 3 := by
  by_cases hne : x = u
  · subst hne; exact ⟨x, Set.left_mem_uIcc, by ring⟩
  let R : ℝ → ℝ := fun t ↦
    g t - g x - g' x * (t - x) - (1 / 2) * g'' x * (t - x) ^ 2 -
      (1 / 6) * g''' x * (t - x) ^ 3
  let R' : ℝ → ℝ := fun t ↦
    g' t - g' x - g'' x * (t - x) - (1 / 2) * g''' x * (t - x) ^ 2
  have hR_cont : ∀ {a b}, 0 ≤ a → ContinuousOn R (Set.Icc a b) := by
    intro a b ha
    have hc : ContinuousOn g (Set.Icc a b) := continuousOn_Icc_of_diff_Ici hg ha
    fun_prop
  have hR_deriv : ∀ {a b}, 0 ≤ a → ∀ t ∈ Set.Ioo a b, HasDerivAt R (R' t) t := by
    intro a b ha t ht
    have hd1 := hasDerivAt_on_Ioo_of_diff_Ici hg hg' ha t ht
    have hm1 := ((hasDerivAt_id' t).sub_const x).const_mul (g' x)
    have hm2 := (hasDerivAt_sub_sq x t).const_mul ((1 / 2) * g'' x)
    have hm3 := (hasDerivAt_sub_cube x t).const_mul ((1 / 6) * g''' x)
    convert (((hd1.sub (hasDerivAt_const t (g x))).sub hm1).sub hm2).sub hm3 using 1; ring
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_nonneg, hξ₁_ne, hratio⟩ := exists_cauchy_mvt_uIcc hx hu
    (by simp [R]) (by simp) hR_cont hR_deriv (fun a b ↦ by fun_prop) (hasDerivAt_sub_cube x) hne
  obtain ⟨ξ₂, hξ₂, hmvt⟩ := exists_mvt2_Ici hdg' hg'' hdg'' hg''' hx hξ₁_nonneg
  refine ⟨ξ₂, Set.uIcc_subset_uIcc_left hξ₁_mem hξ₂, ?_⟩
  have hR' : R' ξ₁ = (1 / 2) * (g''' ξ₂ - g''' x) * (ξ₁ - x) ^ 2 := hmvt
  rw [hR'] at hratio
  have hcalc : (ξ₁ - x) ^ 2 * (R u - (1 / 6) * (g''' ξ₂ - g''' x) * (u - x) ^ 3) = 0 := by
    linarith
  rcases mul_eq_zero.mp hcalc with hzero | hzero
  · exact False.elim (pow_ne_zero 2 (sub_ne_zero.mpr hξ₁_ne) hzero)
  · dsimp [R] at hzero; linarith

/-! ### 2D Mean Value Representations and Local-Global $\varepsilon$-Bounds -/

private lemma exists_taylorRemainder1_eq {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC1 γ₁ γ₂ f) {x y u v : ℝ}
    (hxy : (x, y) ∈ quadrantI) (huv : (u, v) ∈ quadrantI) :
    ∃ ξ ∈ Set.uIcc x u, ∃ η ∈ Set.uIcc y v,
      taylorRemainder1 f x y (u, v) =
        (partialDerivX f (ξ, y) - partialDerivX f (x, y)) * (u - x) +
          (partialDerivY f (u, η) - partialDerivY f (x, y)) * (v - y) := by
  have hx0 : 0 ≤ x := (mem_quadrantI.mp hxy).1
  have hy0 : 0 ≤ y := (mem_quadrantI.mp hxy).2
  have hu0 : 0 ≤ u := (mem_quadrantI.mp huv).1
  have hv0 : 0 ≤ v := (mem_quadrantI.mp huv).2
  obtain ⟨ξ, hξ, h1⟩ := exists_mvt1_Ici
    (g := fun t ↦ f (t, y)) (g' := fun t ↦ partialDerivX f (t, y))
    (fun t ht ↦ hf.diffX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t _ ↦ (partialDerivX_def f (t, y)).symm) hx0 hu0
  obtain ⟨η, hη, h2⟩ := exists_mvt1_Ici
    (g := fun s ↦ f (u, s)) (g' := fun s ↦ partialDerivY f (u, s))
    (fun s hs ↦ hf.diffY (u, s) (mem_quadrantI.mpr ⟨hu0, hs⟩))
    (fun s _ ↦ (partialDerivY_def f (u, s)).symm) hy0 hv0
  refine ⟨ξ, hξ, η, hη, ?_⟩
  rw [taylorRemainder1_apply]; linarith

private lemma exists_taylorRemainder2_eq {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC2 γ₁ γ₂ f) {x y u v : ℝ}
    (hxy : (x, y) ∈ quadrantI) (huv : (u, v) ∈ quadrantI) :
    ∃ ξ₁ ∈ Set.uIcc x u, ∃ ξ₂ ∈ Set.uIcc x u, ∃ η₁ ∈ Set.uIcc y v,
      taylorRemainder2 f x y (u, v) =
        (1 / 2) * (partialDerivXX f (ξ₁, y) - partialDerivXX f (x, y)) * (u - x) ^ 2 +
          (partialDerivXY f (ξ₂, y) - partialDerivXY f (x, y)) * (u - x) * (v - y) +
          (1 / 2) * (partialDerivYY f (u, η₁) - partialDerivYY f (x, y)) * (v - y) ^ 2 := by
  have hx0 : 0 ≤ x := (mem_quadrantI.mp hxy).1
  have hy0 : 0 ≤ y := (mem_quadrantI.mp hxy).2
  have hu0 : 0 ≤ u := (mem_quadrantI.mp huv).1
  have hv0 : 0 ≤ v := (mem_quadrantI.mp huv).2
  obtain ⟨ξ₁, hξ₁, h1⟩ := exists_mvt2_Ici
    (g := fun t ↦ f (t, y)) (g' := fun t ↦ partialDerivX f (t, y))
    (g'' := fun t ↦ partialDerivXX f (t, y))
    (fun t ht ↦ hf.diffX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t _ ↦ (partialDerivX_def f (t, y)).symm)
    (fun t ht ↦ hf.diffXX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t _ ↦ by rw [partialDerivXX_def, partialDerivX_def]) hx0 hu0
  obtain ⟨η₁, hη₁, h2⟩ := exists_mvt2_Ici
    (g := fun s ↦ f (u, s)) (g' := fun s ↦ partialDerivY f (u, s))
    (g'' := fun s ↦ partialDerivYY f (u, s))
    (fun s hs ↦ hf.diffY (u, s) (mem_quadrantI.mpr ⟨hu0, hs⟩))
    (fun s _ ↦ (partialDerivY_def f (u, s)).symm)
    (fun s hs ↦ hf.diffYY (u, s) (mem_quadrantI.mpr ⟨hu0, hs⟩))
    (fun s _ ↦ by rw [partialDerivYY_def, partialDerivY_def]) hy0 hv0
  obtain ⟨ξ₂, hξ₂, h3⟩ := exists_mvt1_Ici
    (g := fun t ↦ partialDerivY f (t, y)) (g' := fun t ↦ partialDerivXY f (t, y))
    (fun t ht ↦ hf.diffYX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t ht ↦ by
      rw [← partialDerivX_def (partialDerivY f) (t, y)]
      exact hf.symm_xy (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩)) hx0 hu0
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, η₁, hη₁, ?_⟩
  rw [taylorRemainder2_apply]
  have h3_mul : (partialDerivY f (u, y) - partialDerivY f (x, y)) * (v - y) =
      partialDerivXY f (ξ₂, y) * (u - x) * (v - y) := by rw [h3]
  linarith

private lemma exists_taylorRemainder3_eq {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC3 γ₁ γ₂ f) {x y u v : ℝ}
    (hxy : (x, y) ∈ quadrantI) (huv : (u, v) ∈ quadrantI) :
    ∃ ξ₁ ∈ Set.uIcc x u, ∃ ξ₂ ∈ Set.uIcc x u, ∃ ξ₃ ∈ Set.uIcc x u, ∃ η₁ ∈ Set.uIcc y v,
      taylorRemainder3 f x y (u, v) =
        (1 / 6) * (partialDerivXXX f (ξ₁, y) - partialDerivXXX f (x, y)) * (u - x) ^ 3 +
          (1 / 2) * (partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)) * (u - x) ^ 2 * (v - y) +
          (1 / 2) * (partialDerivXYY f (ξ₃, y) - partialDerivXYY f (x, y)) * (u - x) * (v - y) ^ 2 +
          (1 / 6) * (partialDerivYYY f (u, η₁) - partialDerivYYY f (x, y)) * (v - y) ^ 3 := by
  have hx0 : 0 ≤ x := (mem_quadrantI.mp hxy).1
  have hy0 : 0 ≤ y := (mem_quadrantI.mp hxy).2
  have hu0 : 0 ≤ u := (mem_quadrantI.mp huv).1
  have hv0 : 0 ≤ v := (mem_quadrantI.mp huv).2
  obtain ⟨ξ₁, hξ₁, h1⟩ := exists_mvt3_Ici
    (g := fun t ↦ f (t, y)) (g' := fun t ↦ partialDerivX f (t, y))
    (g'' := fun t ↦ partialDerivXX f (t, y)) (g''' := fun t ↦ partialDerivXXX f (t, y))
    (fun t ht ↦ hf.diffX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t _ ↦ (partialDerivX_def f (t, y)).symm)
    (fun t ht ↦ hf.diffXX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t _ ↦ by rw [partialDerivXX_def, partialDerivX_def])
    (fun t ht ↦ hf.diffXXX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t _ ↦ by rw [partialDerivXXX_def, partialDerivX_def]) hx0 hu0
  obtain ⟨η₁, hη₁, h2⟩ := exists_mvt3_Ici
    (g := fun s ↦ f (u, s)) (g' := fun s ↦ partialDerivY f (u, s))
    (g'' := fun s ↦ partialDerivYY f (u, s)) (g''' := fun s ↦ partialDerivYYY f (u, s))
    (fun s hs ↦ hf.diffY (u, s) (mem_quadrantI.mpr ⟨hu0, hs⟩))
    (fun s _ ↦ (partialDerivY_def f (u, s)).symm)
    (fun s hs ↦ hf.diffYY (u, s) (mem_quadrantI.mpr ⟨hu0, hs⟩))
    (fun s _ ↦ by rw [partialDerivYY_def, partialDerivY_def])
    (fun s hs ↦ hf.diffYYY (u, s) (mem_quadrantI.mpr ⟨hu0, hs⟩))
    (fun s _ ↦ by rw [partialDerivYYY_def, partialDerivY_def]) hy0 hv0
  obtain ⟨ξ₂, hξ₂, h3⟩ := exists_mvt2_Ici
    (g := fun t ↦ partialDerivY f (t, y)) (g' := fun t ↦ partialDerivXY f (t, y))
    (g'' := fun t ↦ partialDerivXXY f (t, y))
    (fun t ht ↦ hf.diffYX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t ht ↦ by
      rw [← partialDerivX_def (partialDerivY f) (t, y)]
      exact hf.symm_xy (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t ht ↦ hf.diffXYX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t ht ↦ by
      rw [← partialDerivX_def (partialDerivXY f) (t, y)]
      exact hf.symm_xxy (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩)) hx0 hu0
  obtain ⟨ξ₃, hξ₃, h4⟩ := exists_mvt1_Ici
    (g := fun t ↦ partialDerivYY f (t, y)) (g' := fun t ↦ partialDerivXYY f (t, y))
    (fun t ht ↦ hf.diffYYX (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩))
    (fun t ht ↦ by
      rw [← partialDerivX_def (partialDerivYY f) (t, y)]
      exact hf.symm_xyy (t, y) (mem_quadrantI.mpr ⟨ht, hy0⟩)) hx0 hu0
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, η₁, hη₁, ?_⟩
  rw [taylorRemainder3_apply]
  have h3_mul :
      (partialDerivY f (u, y) - partialDerivY f (x, y) - partialDerivXY f (x, y) * (u - x) -
        (1 / 2) * partialDerivXXY f (x, y) * (u - x) ^ 2) * (v - y) =
      (1 / 2) * (partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)) * (u - x) ^ 2 * (v - y) := by
    rw [h3]
  have h4_mul :
      (1 / 2) * (partialDerivYY f (u, y) - partialDerivYY f (x, y)) * (v - y) ^ 2 =
      (1 / 2) * (partialDerivXYY f (ξ₃, y) * (u - x)) * (v - y) ^ 2 := by rw [h4]
  linarith

private lemma uIcc_nonneg_and_abs_sub_le {x u s : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hs : s ∈ Set.uIcc x u) :
    0 ≤ s ∧ |s - x| ≤ |u - x| ∧ (s ≤ x ∨ s ≤ u) := by
  rcases le_total x u with hxu | hux
  · rw [Set.uIcc_of_le hxu] at hs
    refine ⟨le_trans hx hs.1, ?_, Or.inr hs.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hxu)]
    linarith [hs.2]
  · rw [Set.uIcc_of_ge hux] at hs
    refine ⟨le_trans hu hs.1, ?_, Or.inl hs.2⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hux)]
    linarith [hs.1]

private lemma one_add_pow_le_mul_of_mem_uIcc (γ : ℕ) {x u s : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hs : s ∈ Set.uIcc x u) :
    1 + s ^ γ ≤ (1 + x ^ γ) * (1 + u ^ γ) := by
  obtain ⟨hs0, _, hle⟩ := uIcc_nonneg_and_abs_sub_le hx hu hs
  have hxγ : 0 ≤ x ^ γ := pow_nonneg hx γ
  have huγ : 0 ≤ u ^ γ := pow_nonneg hu γ
  have hprod : 0 ≤ x ^ γ * u ^ γ := mul_nonneg hxγ huγ
  rcases hle with hsx | hsu
  · linarith [pow_le_pow_left₀ hs0 hsx γ]
  · linarith [pow_le_pow_left₀ hs0 hsu γ]

private lemma exists_delta_and_global_bound {γ₁ γ₂ : ℕ} {h : ℝ × ℝ → ℝ}
    (hh : IsWeightedContinuous γ₁ γ₂ h) {x y : ℝ} (hxy : (x, y) ∈ quadrantI)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M > 0, ∀ {u v s t : ℝ}, (u, v) ∈ quadrantI →
      s ∈ Set.uIcc x u → t ∈ Set.uIcc y v →
      (|u - x| < δ ∧ |v - y| < δ → |h (s, t) - h (x, y)| ≤ ε) ∧
      |h (s, t) - h (x, y)| ≤ M / weight2D γ₁ γ₂ u v := by
  have hx0 : 0 ≤ x := (mem_quadrantI.mp hxy).1
  have hy0 : 0 ≤ y := (mem_quadrantI.mp hxy).2
  obtain ⟨δ, hδ_pos, hcont⟩ := Metric.continuousOn_iff.mp hh.continuousOn (x, y) hxy ε hε
  let M : ℝ := 2 * weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂)) + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    have h1 : 0 ≤ weightedNorm γ₁ γ₂ h := weightedNorm_nonneg γ₁ γ₂ h
    have h2 : 0 ≤ (1 + x ^ γ₁) * (1 + y ^ γ₂) :=
      mul_nonneg (by linarith [pow_nonneg hx0 γ₁]) (by linarith [pow_nonneg hy0 γ₂])
    positivity
  refine ⟨δ, hδ_pos, M, hM_pos, ?_⟩
  intro u v s t huv hs ht
  have hu0 : 0 ≤ u := (mem_quadrantI.mp huv).1
  have hv0 : 0 ≤ v := (mem_quadrantI.mp huv).2
  obtain ⟨hs0, hs_abs, _⟩ := uIcc_nonneg_and_abs_sub_le hx0 hu0 hs
  obtain ⟨ht0, ht_abs, _⟩ := uIcc_nonneg_and_abs_sub_le hy0 hv0 ht
  constructor
  · intro hlt
    have hdist : dist (s, t) (x, y) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq]
      exact ⟨lt_of_le_of_lt hs_abs hlt.1, lt_of_le_of_lt ht_abs hlt.2⟩
    have hlt_ε := hcont (s, t) (mem_quadrantI.mpr ⟨hs0, ht0⟩) hdist
    rw [Real.dist_eq] at hlt_ε
    exact le_of_lt hlt_ε
  · have hbound : ∀ {a b : ℝ}, a ∈ Set.uIcc x u → b ∈ Set.uIcc y v →
        |h (a, b)| ≤
          weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂)) / weight2D γ₁ γ₂ u v := by
      intro a b ha hb
      obtain ⟨ha0, _, _⟩ := uIcc_nonneg_and_abs_sub_le hx0 hu0 ha
      obtain ⟨hb0, _, _⟩ := uIcc_nonneg_and_abs_sub_le hy0 hv0 hb
      have h1 := abs_le_weightedNorm_div_weight2D hh.bounded ha0 hb0
      rw [div_eq_mul_inv, inv_weight2D] at h1
      have ha_pow := one_add_pow_le_mul_of_mem_uIcc γ₁ hx0 hu0 ha
      have hb_pow := one_add_pow_le_mul_of_mem_uIcc γ₂ hy0 hv0 hb
      have hb_pos : 0 ≤ 1 + b ^ γ₂ := by linarith [pow_nonneg hb0 γ₂]
      have hxu_pos : 0 ≤ (1 + x ^ γ₁) * (1 + u ^ γ₁) :=
        mul_nonneg (by linarith [pow_nonneg hx0 γ₁]) (by linarith [pow_nonneg hu0 γ₁])
      have h2 : (1 + a ^ γ₁) * (1 + b ^ γ₂) ≤
          (1 + x ^ γ₁) * (1 + y ^ γ₂) * ((1 + u ^ γ₁) * (1 + v ^ γ₂)) := by
        linarith [mul_le_mul ha_pow hb_pow hb_pos hxu_pos]
      rw [div_eq_mul_inv, inv_weight2D]
      calc |h (a, b)|
          ≤ weightedNorm γ₁ γ₂ h * ((1 + a ^ γ₁) * (1 + b ^ γ₂)) := h1
        _ ≤ weightedNorm γ₁ γ₂ h *
            ((1 + x ^ γ₁) * (1 + y ^ γ₂) * ((1 + u ^ γ₁) * (1 + v ^ γ₂))) :=
          mul_le_mul_of_nonneg_left h2 (weightedNorm_nonneg γ₁ γ₂ h)
        _ = weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂)) *
            ((1 + u ^ γ₁) * (1 + v ^ γ₂)) := by ring
    have hst := hbound hs ht
    have hxy_b := hbound Set.left_mem_uIcc Set.left_mem_uIcc
    have hw_pos : 0 < weight2D γ₁ γ₂ u v := weight2D_pos γ₁ γ₂ hu0 hv0
    have h_one_div : 0 ≤ 1 / weight2D γ₁ γ₂ u v := by positivity
    have hsum_eq :
        weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂)) / weight2D γ₁ γ₂ u v +
          weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂)) / weight2D γ₁ γ₂ u v =
        (2 * weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂))) / weight2D γ₁ γ₂ u v := by
      ring
    calc |h (s, t) - h (x, y)|
        ≤ |h (s, t)| + |h (x, y)| := abs_sub _ _
      _ ≤ weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂)) / weight2D γ₁ γ₂ u v +
          weightedNorm γ₁ γ₂ h * ((1 + x ^ γ₁) * (1 + y ^ γ₂)) / weight2D γ₁ γ₂ u v :=
        add_le_add hst hxy_b
      _ ≤ M / weight2D γ₁ γ₂ u v := by
        dsimp [M]; rw [add_div, hsum_eq]; linarith

private lemma add_le_three_div_delta_mul_sq_add_sq {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hfar : ¬ (a < δ ∧ b < δ)) :
    a + b ≤ (3 / δ) * (a ^ 2 + b ^ 2) := by
  have hsq : δ ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rw [not_and_or, not_lt, not_lt] at hfar
    rcases hfar with h1 | h2
    · linarith [pow_le_pow_left₀ (le_of_lt hδ) h1 2, sq_nonneg b]
    · linarith [pow_le_pow_left₀ (le_of_lt hδ) h2 2, sq_nonneg a]
  have ha1 : δ * a ≤ a ^ 2 + δ ^ 2 := by
    have : 0 ≤ (a - δ) ^ 2 + δ * a := by positivity
    linarith
  have hb1 : δ * b ≤ b ^ 2 + δ ^ 2 := by
    have : 0 ≤ (b - δ) ^ 2 + δ * b := by positivity
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith

private lemma sq_add_sq_le_three_div_delta_sq_mul_pow_four {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hfar : ¬ (a < δ ∧ b < δ)) :
    a ^ 2 + b ^ 2 ≤ (3 / δ ^ 2) * (a ^ 4 + b ^ 4) := by
  have ha4 : 0 ≤ a ^ 4 := pow_nonneg ha 4
  have hb4 : 0 ≤ b ^ 4 := pow_nonneg hb 4
  have hpow4 : δ ^ 4 ≤ a ^ 4 + b ^ 4 := by
    rw [not_and_or, not_lt, not_lt] at hfar
    rcases hfar with h1 | h2
    · linarith [pow_le_pow_left₀ (le_of_lt hδ) h1 4]
    · linarith [pow_le_pow_left₀ (le_of_lt hδ) h2 4]
  have ha2 : δ ^ 2 * a ^ 2 ≤ a ^ 4 + δ ^ 4 := by
    have : 0 ≤ (a ^ 2 - δ ^ 2) ^ 2 + δ ^ 2 * a ^ 2 := by positivity
    linarith
  have hb2 : δ ^ 2 * b ^ 2 ≤ b ^ 4 + δ ^ 4 := by
    have : 0 ≤ (b ^ 2 - δ ^ 2) ^ 2 + δ ^ 2 * b ^ 2 := by positivity
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]; linarith

private lemma cube_add_cube_le_three_div_delta_mul_pow_four {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hfar : ¬ (a < δ ∧ b < δ)) :
    a ^ 3 + b ^ 3 ≤ (3 / δ) * (a ^ 4 + b ^ 4) := by
  have ha4 : 0 ≤ a ^ 4 := pow_nonneg ha 4
  have hb4 : 0 ≤ b ^ 4 := pow_nonneg hb 4
  have hpow4 : δ ^ 4 ≤ a ^ 4 + b ^ 4 := by
    rw [not_and_or, not_lt, not_lt] at hfar
    rcases hfar with h1 | h2
    · linarith [pow_le_pow_left₀ (le_of_lt hδ) h1 4]
    · linarith [pow_le_pow_left₀ (le_of_lt hδ) h2 4]
  have ha3 : δ * a ^ 3 ≤ a ^ 4 + δ ^ 4 := by
    have : 0 ≤ (a - δ) ^ 2 * (a ^ 2 + a * δ + δ ^ 2) + δ ^ 3 * a := by positivity
    linarith
  have hb3 : δ * b ^ 3 ≤ b ^ 4 + δ ^ 4 := by
    have : 0 ≤ (b - δ) ^ 2 * (b ^ 2 + b * δ + δ ^ 2) + δ ^ 3 * b := by positivity
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith

/-- First-order Taylor remainder local-global $\varepsilon$-bound with $\ell^1$ linear term:
for $f \in C_{\gamma_1,\gamma_2}^1(I)$, $(x, y) \in I$, and $\varepsilon > 0$, there exists
$C > 0$ such that for all $(u, v) \in I$,
$|R_1(f; x, y)(u, v)| \le \varepsilon |u - x| + \varepsilon |v - y| +
C \frac{(u - x)^2 + (v - y)^2}{\omega_{\gamma_1,\gamma_2}(u, v)}$. -/
theorem abs_taylorRemainder1_le_add_abs {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC1 γ₁ γ₂ f) {x y : ℝ} (hxy : (x, y) ∈ quadrantI)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {u v : ℝ}, (u, v) ∈ quadrantI →
      |taylorRemainder1 f x y (u, v)| ≤
        ε * |u - x| + ε * |v - y| +
          C * ((u - x) ^ 2 + (v - y) ^ 2) / weight2D γ₁ γ₂ u v := by
  obtain ⟨δ₁, hδ₁, M₁, hM₁, hb₁⟩ := exists_delta_and_global_bound hf.weighted_x hxy hε
  obtain ⟨δ₂, hδ₂, M₂, hM₂, hb₂⟩ := exists_delta_and_global_bound hf.weighted_y hxy hε
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let M : ℝ := max M₁ M₂
  have hM : 0 < M := lt_of_lt_of_le hM₁ (le_max_left M₁ M₂)
  refine ⟨3 * M / δ, by positivity, ?_⟩
  intro u v huv
  have hu0 : 0 ≤ u := (mem_quadrantI.mp huv).1
  have hv0 : 0 ≤ v := (mem_quadrantI.mp huv).2
  obtain ⟨ξ, hξ, η, hη, hrem⟩ := exists_taylorRemainder1_eq hf hxy huv
  have h_step : ∀ {B : ℝ},
      |partialDerivX f (ξ, y) - partialDerivX f (x, y)| ≤ B →
      |partialDerivY f (u, η) - partialDerivY f (x, y)| ≤ B →
      |taylorRemainder1 f x y (u, v)| ≤ B * (|u - x| + |v - y|) := by
    intro B h1 h2
    rw [hrem]
    have ht := abs_add_le
      ((partialDerivX f (ξ, y) - partialDerivX f (x, y)) * (u - x))
      ((partialDerivY f (u, η) - partialDerivY f (x, y)) * (v - y))
    rw [abs_mul, abs_mul] at ht
    have hm1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (u - x))
    have hm2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (v - y))
    linarith
  have hw_pos : 0 < weight2D γ₁ γ₂ u v := weight2D_pos γ₁ γ₂ hu0 hv0
  have htail_nonneg : 0 ≤ (3 * M / δ) * ((u - x) ^ 2 + (v - y) ^ 2) / weight2D γ₁ γ₂ u v := by
    positivity
  by_cases hnear : |u - x| < δ ∧ |v - y| < δ
  · have hB := h_step
      ((hb₁ huv hξ Set.left_mem_uIcc).1
        ⟨lt_of_lt_of_le hnear.1 (min_le_left _ _), lt_of_lt_of_le hnear.2 (min_le_left _ _)⟩)
      ((hb₂ huv Set.right_mem_uIcc hη).1
        ⟨lt_of_lt_of_le hnear.1 (min_le_right _ _), lt_of_lt_of_le hnear.2 (min_le_right _ _)⟩)
    linarith
  · have hB := h_step
      (le_trans (hb₁ huv hξ Set.left_mem_uIcc).2
        (div_le_div_of_nonneg_right (le_max_left M₁ M₂) (le_of_lt hw_pos)))
      (le_trans (hb₂ huv Set.right_mem_uIcc hη).2
        (div_le_div_of_nonneg_right (le_max_right M₁ M₂) (le_of_lt hw_pos)))
    have hfar := add_le_three_div_delta_mul_sq_add_sq
      (abs_nonneg (u - x)) (abs_nonneg (v - y)) hδ hnear
    rw [sq_abs, sq_abs] at hfar
    have hm := mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ M / weight2D γ₁ γ₂ u v)
    have hglobal :
        (M / weight2D γ₁ γ₂ u v) * ((3 / δ) * ((u - x) ^ 2 + (v - y) ^ 2)) =
          (3 * M / δ) * ((u - x) ^ 2 + (v - y) ^ 2) / weight2D γ₁ γ₂ u v := by ring
    have heps_nonneg : 0 ≤ ε * |u - x| + ε * |v - y| := by positivity
    linarith

/-- First-order Taylor remainder local-global $\varepsilon$-bound (`main.tex` lines 547--550):
for $f \in C_{\gamma_1,\gamma_2}^1(I)$, $(x, y) \in I$, and $\varepsilon > 0$, there exists
$C > 0$ such that for all $(u, v) \in I$,
$|R_1(f; x, y)(u, v)| \le \varepsilon \sqrt{(u - x)^2 + (v - y)^2} +
C \frac{(u - x)^2 + (v - y)^2}{\omega_{\gamma_1,\gamma_2}(u, v)}$. -/
theorem abs_taylorRemainder1_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC1 γ₁ γ₂ f) {x y : ℝ} (hxy : (x, y) ∈ quadrantI)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {u v : ℝ}, (u, v) ∈ quadrantI →
      |taylorRemainder1 f x y (u, v)| ≤
        ε * Real.sqrt ((u - x) ^ 2 + (v - y) ^ 2) +
          C * ((u - x) ^ 2 + (v - y) ^ 2) / weight2D γ₁ γ₂ u v := by
  obtain ⟨C, hC, hbound⟩ := abs_taylorRemainder1_le_add_abs hf hxy (half_pos hε)
  refine ⟨C, hC, ?_⟩
  intro u v huv
  have h1 := hbound huv
  have hu_le : |u - x| ≤ Real.sqrt ((u - x) ^ 2 + (v - y) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v - y)])
  have hv_le : |v - y| ≤ Real.sqrt ((u - x) ^ 2 + (v - y) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u - x)])
  have hu_mul := mul_le_mul_of_nonneg_left hu_le (le_of_lt (half_pos hε))
  have hv_mul := mul_le_mul_of_nonneg_left hv_le (le_of_lt (half_pos hε))
  linarith

/-- Second-order Taylor remainder local-global $\varepsilon$-bound (`main.tex` lines 500--504):
for $f \in C_{\gamma_1,\gamma_2}^2(I)$, $(x, y) \in I$, and $\varepsilon > 0$, there exists
$C > 0$ such that for all $(u, v) \in I$,
$|R_2(f; x, y)(u, v)| \le \varepsilon ((u - x)^2 + (v - y)^2) +
C \frac{(u - x)^4 + (v - y)^4}{\omega_{\gamma_1,\gamma_2}(u, v)}$. -/
theorem abs_taylorRemainder2_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC2 γ₁ γ₂ f) {x y : ℝ} (hxy : (x, y) ∈ quadrantI)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {u v : ℝ}, (u, v) ∈ quadrantI →
      |taylorRemainder2 f x y (u, v)| ≤
        ε * ((u - x) ^ 2 + (v - y) ^ 2) +
          C * ((u - x) ^ 4 + (v - y) ^ 4) / weight2D γ₁ γ₂ u v := by
  obtain ⟨δ₁, hδ₁, M₁, hM₁, hb₁⟩ := exists_delta_and_global_bound hf.weighted_xx hxy hε
  obtain ⟨δ₂, hδ₂, M₂, hM₂, hb₂⟩ := exists_delta_and_global_bound hf.weighted_xy hxy hε
  obtain ⟨δ₃, hδ₃, M₃, hM₃, hb₃⟩ := exists_delta_and_global_bound hf.weighted_yy hxy hε
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let M : ℝ := max M₁ (max M₂ M₃)
  have hM : 0 < M := lt_of_lt_of_le hM₁ (le_max_left _ _)
  refine ⟨3 * M / δ ^ 2, by positivity, ?_⟩
  intro u v huv
  have hu0 : 0 ≤ u := (mem_quadrantI.mp huv).1
  have hv0 : 0 ≤ v := (mem_quadrantI.mp huv).2
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, η₁, hη₁, hrem⟩ := exists_taylorRemainder2_eq hf hxy huv
  have h_amgm : |u - x| * |v - y| ≤ (1 / 2) * ((u - x) ^ 2 + (v - y) ^ 2) := by
    have : 0 ≤ (|u - x| - |v - y|) ^ 2 := sq_nonneg _
    have hsq : |u - x| ^ 2 + |v - y| ^ 2 = (u - x) ^ 2 + (v - y) ^ 2 := by rw [sq_abs, sq_abs]
    linarith
  have h_step : ∀ {B : ℝ},
      |partialDerivXX f (ξ₁, y) - partialDerivXX f (x, y)| ≤ B →
      |partialDerivXY f (ξ₂, y) - partialDerivXY f (x, y)| ≤ B →
      |partialDerivYY f (u, η₁) - partialDerivYY f (x, y)| ≤ B →
      |taylorRemainder2 f x y (u, v)| ≤ B * ((u - x) ^ 2 + (v - y) ^ 2) := by
    intro B h1 h2 h3
    rw [hrem]
    have ht1 :
        |(1 / 2) * (partialDerivXX f (ξ₁, y) - partialDerivXX f (x, y)) * (u - x) ^ 2| ≤
          (1 / 2) * B * (u - x) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
      linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (u - x))]
    have ht2 :
        |(partialDerivXY f (ξ₂, y) - partialDerivXY f (x, y)) * (u - x) * (v - y)| ≤
          (1 / 2) * B * ((u - x) ^ 2 + (v - y) ^ 2) := by
      rw [abs_mul, abs_mul, mul_assoc]
      have hm1 := mul_le_mul_of_nonneg_left h_amgm
        (abs_nonneg (partialDerivXY f (ξ₂, y) - partialDerivXY f (x, y)))
      have hm2 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (u - x) ^ 2 + (v - y) ^ 2)
      linarith
    have ht3 :
        |(1 / 2) * (partialDerivYY f (u, η₁) - partialDerivYY f (x, y)) * (v - y) ^ 2| ≤
          (1 / 2) * B * (v - y) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
      linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (v - y))]
    have habs1 := abs_add_le
      ((1 / 2) * (partialDerivXX f (ξ₁, y) - partialDerivXX f (x, y)) * (u - x) ^ 2 +
        (partialDerivXY f (ξ₂, y) - partialDerivXY f (x, y)) * (u - x) * (v - y))
      ((1 / 2) * (partialDerivYY f (u, η₁) - partialDerivYY f (x, y)) * (v - y) ^ 2)
    have habs2 := abs_add_le
      ((1 / 2) * (partialDerivXX f (ξ₁, y) - partialDerivXX f (x, y)) * (u - x) ^ 2)
      ((partialDerivXY f (ξ₂, y) - partialDerivXY f (x, y)) * (u - x) * (v - y))
    linarith
  have hw_pos : 0 < weight2D γ₁ γ₂ u v := weight2D_pos γ₁ γ₂ hu0 hv0
  have htail_nonneg :
      0 ≤ (3 * M / δ ^ 2) * ((u - x) ^ 4 + (v - y) ^ 4) / weight2D γ₁ γ₂ u v := by positivity
  have hδ₁_le : δ ≤ δ₁ := min_le_left _ _
  have hδ₂_le : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₃_le : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM₁_le : M₁ ≤ M := le_max_left _ _
  have hM₂_le : M₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₃_le : M₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hnear : |u - x| < δ ∧ |v - y| < δ
  · have hB := h_step
      ((hb₁ huv hξ₁ Set.left_mem_uIcc).1
        ⟨lt_of_lt_of_le hnear.1 hδ₁_le, lt_of_lt_of_le hnear.2 hδ₁_le⟩)
      ((hb₂ huv hξ₂ Set.left_mem_uIcc).1
        ⟨lt_of_lt_of_le hnear.1 hδ₂_le, lt_of_lt_of_le hnear.2 hδ₂_le⟩)
      ((hb₃ huv Set.right_mem_uIcc hη₁).1
        ⟨lt_of_lt_of_le hnear.1 hδ₃_le, lt_of_lt_of_le hnear.2 hδ₃_le⟩)
    linarith
  · have hB := h_step
      (le_trans (hb₁ huv hξ₁ Set.left_mem_uIcc).2
        (div_le_div_of_nonneg_right hM₁_le (le_of_lt hw_pos)))
      (le_trans (hb₂ huv hξ₂ Set.left_mem_uIcc).2
        (div_le_div_of_nonneg_right hM₂_le (le_of_lt hw_pos)))
      (le_trans (hb₃ huv Set.right_mem_uIcc hη₁).2
        (div_le_div_of_nonneg_right hM₃_le (le_of_lt hw_pos)))
    have hfar := sq_add_sq_le_three_div_delta_sq_mul_pow_four
      (abs_nonneg (u - x)) (abs_nonneg (v - y)) hδ hnear
    have hpow4 : |u - x| ^ 4 + |v - y| ^ 4 = (u - x) ^ 4 + (v - y) ^ 4 := by
      have hx4 : |u - x| ^ 4 = (|u - x| ^ 2) ^ 2 := by ring
      have hy4 : |v - y| ^ 4 = (|v - y| ^ 2) ^ 2 := by ring
      rw [hx4, hy4, sq_abs, sq_abs]; ring
    rw [sq_abs, sq_abs, hpow4] at hfar
    have hm := mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ M / weight2D γ₁ γ₂ u v)
    have hglobal :
        (M / weight2D γ₁ γ₂ u v) * ((3 / δ ^ 2) * ((u - x) ^ 4 + (v - y) ^ 4)) =
          (3 * M / δ ^ 2) * ((u - x) ^ 4 + (v - y) ^ 4) / weight2D γ₁ γ₂ u v := by ring
    have heps_nonneg : 0 ≤ ε * ((u - x) ^ 2 + (v - y) ^ 2) := by positivity
    linarith

/-- Third-order Taylor remainder local-global $\varepsilon$-bound (`main.tex` lines 599--616):
for $f \in C_{\gamma_1,\gamma_2}^3(I)$, $(x, y) \in I$, and $\varepsilon > 0$, there exists
$C > 0$ such that for all $(u, v) \in I$,
$|R_3(f; x, y)(u, v)| \le \varepsilon (|u - x|^3 + |v - y|^3) +
C \frac{(u - x)^4 + (v - y)^4}{\omega_{\gamma_1,\gamma_2}(u, v)}$. -/
theorem abs_taylorRemainder3_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC3 γ₁ γ₂ f) {x y : ℝ} (hxy : (x, y) ∈ quadrantI)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {u v : ℝ}, (u, v) ∈ quadrantI →
      |taylorRemainder3 f x y (u, v)| ≤
        ε * (|u - x| ^ 3 + |v - y| ^ 3) +
          C * ((u - x) ^ 4 + (v - y) ^ 4) / weight2D γ₁ γ₂ u v := by
  obtain ⟨δ₁, hδ₁, M₁, hM₁, hb₁⟩ := exists_delta_and_global_bound hf.weighted_xxx hxy hε
  obtain ⟨δ₂, hδ₂, M₂, hM₂, hb₂⟩ := exists_delta_and_global_bound hf.weighted_xxy hxy hε
  obtain ⟨δ₃, hδ₃, M₃, hM₃, hb₃⟩ := exists_delta_and_global_bound hf.weighted_xyy hxy hε
  obtain ⟨δ₄, hδ₄, M₄, hM₄, hb₄⟩ := exists_delta_and_global_bound hf.weighted_yyy hxy hε
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  let M : ℝ := max (max M₁ M₂) (max M₃ M₄)
  have hM : 0 < M := lt_of_lt_of_le hM₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨3 * M / δ, by positivity, ?_⟩
  intro u v huv
  have hu0 : 0 ≤ u := (mem_quadrantI.mp huv).1
  have hv0 : 0 ≤ v := (mem_quadrantI.mp huv).2
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, η₁, hη₁, hrem⟩ := exists_taylorRemainder3_eq hf hxy huv
  let a : ℝ := |u - x|
  let b : ℝ := |v - y|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have h_young1 : a ^ 2 * b ≤ (2 / 3) * a ^ 3 + (1 / 3) * b ^ 3 := by
    have : 0 ≤ (a - b) ^ 2 * (2 * a + b) := by positivity
    linarith
  have h_young2 : a * b ^ 2 ≤ (1 / 3) * a ^ 3 + (2 / 3) * b ^ 3 := by
    have : 0 ≤ (a - b) ^ 2 * (a + 2 * b) := by positivity
    linarith
  have h_step : ∀ {B : ℝ}, 0 ≤ B →
      |partialDerivXXX f (ξ₁, y) - partialDerivXXX f (x, y)| ≤ B →
      |partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)| ≤ B →
      |partialDerivXYY f (ξ₃, y) - partialDerivXYY f (x, y)| ≤ B →
      |partialDerivYYY f (u, η₁) - partialDerivYYY f (x, y)| ≤ B →
      |taylorRemainder3 f x y (u, v)| ≤ B * (a ^ 3 + b ^ 3) := by
    intro B hB0 h1 h2 h3 h4
    rw [hrem]
    have ht1 :
        |(1 / 6) * (partialDerivXXX f (ξ₁, y) - partialDerivXXX f (x, y)) * (u - x) ^ 3| ≤
          (1 / 6) * B * a ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_pow]
      linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ a ^ 3)]
    have ht2 :
        |(1 / 2) * (partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)) *
            (u - x) ^ 2 * (v - y)| ≤
          (1 / 2) * B * ((2 / 3) * a ^ 3 + (1 / 3) * b ^ 3) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow,
        mul_assoc ((1 / 2) * |partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)|)]
      have hm1 := mul_le_mul_of_nonneg_left h_young1
        (by positivity : 0 ≤ (1 / 2) * |partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)|)
      have hm2 := mul_le_mul_of_nonneg_right h2
        (by positivity : 0 ≤ (2 / 3) * a ^ 3 + (1 / 3) * b ^ 3)
      linarith
    have ht3 :
        |(1 / 2) * (partialDerivXYY f (ξ₃, y) - partialDerivXYY f (x, y)) *
            (u - x) * (v - y) ^ 2| ≤
          (1 / 2) * B * ((1 / 3) * a ^ 3 + (2 / 3) * b ^ 3) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow,
        mul_assoc ((1 / 2) * |partialDerivXYY f (ξ₃, y) - partialDerivXYY f (x, y)|)]
      have hm1 := mul_le_mul_of_nonneg_left h_young2
        (by positivity : 0 ≤ (1 / 2) * |partialDerivXYY f (ξ₃, y) - partialDerivXYY f (x, y)|)
      have hm2 := mul_le_mul_of_nonneg_right h3
        (by positivity : 0 ≤ (1 / 3) * a ^ 3 + (2 / 3) * b ^ 3)
      linarith
    have ht4 :
        |(1 / 6) * (partialDerivYYY f (u, η₁) - partialDerivYYY f (x, y)) * (v - y) ^ 3| ≤
          (1 / 6) * B * b ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_pow]
      linarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ b ^ 3)]
    have habs1 := abs_add_le
      ((1 / 6) * (partialDerivXXX f (ξ₁, y) - partialDerivXXX f (x, y)) * (u - x) ^ 3 +
        (1 / 2) * (partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)) * (u - x) ^ 2 * (v - y) +
        (1 / 2) * (partialDerivXYY f (ξ₃, y) - partialDerivXYY f (x, y)) * (u - x) * (v - y) ^ 2)
      ((1 / 6) * (partialDerivYYY f (u, η₁) - partialDerivYYY f (x, y)) * (v - y) ^ 3)
    have habs2 := abs_add_le
      ((1 / 6) * (partialDerivXXX f (ξ₁, y) - partialDerivXXX f (x, y)) * (u - x) ^ 3 +
        (1 / 2) * (partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)) * (u - x) ^ 2 * (v - y))
      ((1 / 2) * (partialDerivXYY f (ξ₃, y) - partialDerivXYY f (x, y)) * (u - x) * (v - y) ^ 2)
    have habs3 := abs_add_le
      ((1 / 6) * (partialDerivXXX f (ξ₁, y) - partialDerivXXX f (x, y)) * (u - x) ^ 3)
      ((1 / 2) * (partialDerivXXY f (ξ₂, y) - partialDerivXXY f (x, y)) * (u - x) ^ 2 * (v - y))
    have hBa : 0 ≤ B * a ^ 3 := by positivity
    have hBb : 0 ≤ B * b ^ 3 := by positivity
    linarith
  have hw_pos : 0 < weight2D γ₁ γ₂ u v := weight2D_pos γ₁ γ₂ hu0 hv0
  have htail_nonneg :
      0 ≤ (3 * M / δ) * ((u - x) ^ 4 + (v - y) ^ 4) / weight2D γ₁ γ₂ u v := by positivity
  have hδ₁_le : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ₂_le : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ₃_le : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₄_le : δ ≤ δ₄ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM₁_le : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₂_le : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM₃_le : M₃ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₄_le : M₄ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hnear : a < δ ∧ b < δ
  · have hB := h_step (le_of_lt hε)
      ((hb₁ huv hξ₁ Set.left_mem_uIcc).1
        ⟨lt_of_lt_of_le hnear.1 hδ₁_le, lt_of_lt_of_le hnear.2 hδ₁_le⟩)
      ((hb₂ huv hξ₂ Set.left_mem_uIcc).1
        ⟨lt_of_lt_of_le hnear.1 hδ₂_le, lt_of_lt_of_le hnear.2 hδ₂_le⟩)
      ((hb₃ huv hξ₃ Set.left_mem_uIcc).1
        ⟨lt_of_lt_of_le hnear.1 hδ₃_le, lt_of_lt_of_le hnear.2 hδ₃_le⟩)
      ((hb₄ huv Set.right_mem_uIcc hη₁).1
        ⟨lt_of_lt_of_le hnear.1 hδ₄_le, lt_of_lt_of_le hnear.2 hδ₄_le⟩)
    linarith
  · have hB := h_step (by positivity)
      (le_trans (hb₁ huv hξ₁ Set.left_mem_uIcc).2
        (div_le_div_of_nonneg_right hM₁_le (le_of_lt hw_pos)))
      (le_trans (hb₂ huv hξ₂ Set.left_mem_uIcc).2
        (div_le_div_of_nonneg_right hM₂_le (le_of_lt hw_pos)))
      (le_trans (hb₃ huv hξ₃ Set.left_mem_uIcc).2
        (div_le_div_of_nonneg_right hM₃_le (le_of_lt hw_pos)))
      (le_trans (hb₄ huv Set.right_mem_uIcc hη₁).2
        (div_le_div_of_nonneg_right hM₄_le (le_of_lt hw_pos)))
    have hfar := cube_add_cube_le_three_div_delta_mul_pow_four ha hb hδ hnear
    have hpow4 : a ^ 4 + b ^ 4 = (u - x) ^ 4 + (v - y) ^ 4 := by
      have hx4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      have hy4 : b ^ 4 = (b ^ 2) ^ 2 := by ring
      rw [hx4, hy4, sq_abs, sq_abs]; ring
    rw [hpow4] at hfar
    have hm := mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ M / weight2D γ₁ γ₂ u v)
    have hglobal :
        (M / weight2D γ₁ γ₂ u v) * ((3 / δ) * ((u - x) ^ 4 + (v - y) ^ 4)) =
          (3 * M / δ) * ((u - x) ^ 4 + (v - y) ^ 4) / weight2D γ₁ γ₂ u v := by ring
    have heps_nonneg : 0 ≤ ε * (a ^ 3 + b ^ 3) := by positivity
    linarith

/-! ### Logarithmic Derivative of Generalized Baskakov Basis Weights -/

private lemma natCast_mul_pow_sub_one_eq_div {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    (k : ℝ) * x ^ (k - 1) = (k : ℝ) * x ^ k / x := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    rw [← mul_assoc, mul_div_cancel_right₀ _ hx]

/-- Logarithmic derivative of the univariate generalized Baskakov basis weight $W_{n,k}^a(x)$
(`main.tex` line 572): for all $a \in \mathbb{R}$, $n, k \in \mathbb{N}$, and $x > 0$,
$\frac{d}{dx} W_{n,k}^a(x) = \frac{(k - nx)(1 + x) - ax}{x(1 + x)^2} W_{n,k}^a(x)$. -/
theorem hasDerivAt_baskakovWeight1D (a : ℝ) (n k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (baskakovWeight1D a n k)
      ((((k : ℝ) - (n : ℝ) * x) * (1 + x) - a * x) / (x * (1 + x) ^ 2) *
        baskakovWeight1D a n k x) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h1x_ne : 1 + x ≠ 0 := by linarith
  have h1x_pow_ne : (1 + x) ^ (n + k) ≠ 0 := pow_ne_zero (n + k) h1x_ne
  have hd_u : HasDerivAt (fun t ↦ -a * t / (1 + t)) (-a / (1 + x) ^ 2) x := by
    have hnum : HasDerivAt (fun t ↦ -a * t) (-a * 1) x := (hasDerivAt_id' x).const_mul (-a)
    have hden : HasDerivAt (fun t ↦ 1 + t) (0 + 1) x :=
      (hasDerivAt_const x 1).add (hasDerivAt_id' x)
    convert hnum.div hden h1x_ne using 1; ring
  have hd_exp := hd_u.exp
  have hd_pow_x : HasDerivAt (fun t ↦ t ^ k) ((k : ℝ) * x ^ k / x) x := by
    have hp := (hasDerivAt_id' x).pow k
    change HasDerivAt (fun t ↦ t ^ k) ((k : ℝ) * x ^ (k - 1) * 1) x at hp
    rw [mul_one, natCast_mul_pow_sub_one_eq_div hx_ne k] at hp
    exact hp
  have hd_pow_1x : HasDerivAt (fun t ↦ (1 + t) ^ (n + k))
      (((n : ℝ) + (k : ℝ)) * (1 + x) ^ (n + k) / (1 + x)) x := by
    have h1 : HasDerivAt (fun t ↦ 1 + t) (0 + 1) x :=
      (hasDerivAt_const x 1).add (hasDerivAt_id' x)
    have hp := h1.pow (n + k)
    change HasDerivAt (fun t ↦ (1 + t) ^ (n + k))
      (((n + k : ℕ) : ℝ) * (1 + x) ^ (n + k - 1) * (0 + 1)) x at hp
    rw [zero_add, mul_one, natCast_mul_pow_sub_one_eq_div h1x_ne (n + k), Nat.cast_add] at hp
    exact hp
  have hd_rat : HasDerivAt (fun t ↦ t ^ k / (1 + t) ^ (n + k))
      ((((k : ℝ) - (n : ℝ) * x) / (x * (1 + x))) * (x ^ k / (1 + x) ^ (n + k))) x := by
    convert hd_pow_x.div hd_pow_1x h1x_pow_ne using 1
    field_simp [hx_ne, h1x_ne, h1x_pow_ne]; ring
  let c : ℝ := baskakovPoly n a k / (Nat.factorial k : ℝ)
  have hd_prod := (hd_exp.mul_const c).mul hd_rat
  have hfn : baskakovWeight1D a n k =
      fun t ↦ Real.exp (-a * t / (1 + t)) * c * (t ^ k / (1 + t) ^ (n + k)) :=
    funext (baskakovWeight1D_def a n k)
  rw [hfn]
  convert hd_prod using 1
  dsimp [c]; field_simp [hx_ne, h1x_ne, h1x_pow_ne]; ring

/-- Decomposition of the logarithmic derivative multiplier of $W_{n,k}^a(x)$ into the central
Baskakov term and the exponential perturbation term (`main.tex` lines 574--578). -/
lemma baskakovWeight1D_logDeriv_eq_sub (a : ℝ) (n k : ℕ) {x : ℝ} (hx : 0 < x) :
    (((k : ℝ) - (n : ℝ) * x) * (1 + x) - a * x) / (x * (1 + x) ^ 2) =
      ((k : ℝ) - (n : ℝ) * x) / (x * (1 + x)) - a / (1 + x) ^ 2 := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h1x_ne : 1 + x ≠ 0 := by linarith
  field_simp [hx_ne, h1x_ne]

/-- Decomposition of the logarithmic derivative multiplier of $W_{n,k}^a(x)$ in terms of
$\frac{k}{n} - x$ for $n \ge 1$ (`main.tex` lines 574--578). -/
lemma baskakovWeight1D_logDeriv_eq_div_n (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (((k : ℝ) - (n : ℝ) * x) * (1 + x) - a * x) / (x * (1 + x) ^ 2) =
      (n : ℝ) / (x * (1 + x)) * ((k : ℝ) / (n : ℝ) - x) - a / (1 + x) ^ 2 := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h1x_ne : 1 + x ≠ 0 := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hx_ne, h1x_ne, hn_ne]

/-- Partial derivative with respect to the first variable $x$ of the bivariate generalized
Baskakov basis weight $W_{n_1,n_2,k_1,k_2}^a(x, y)$ (`main.tex` lines 568--573). -/
theorem hasDerivAt_baskakovWeight2D_fst (a : ℝ) (n₁ n₂ k₁ k₂ : ℕ)
    {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun ω ↦ baskakovWeight2D a n₁ n₂ k₁ k₂ ω y)
      ((((k₁ : ℝ) - (n₁ : ℝ) * x) * (1 + x) - a * x) / (x * (1 + x) ^ 2) *
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y) x := by
  have hfn : (fun ω ↦ baskakovWeight2D a n₁ n₂ k₁ k₂ ω y) =
      fun ω ↦ baskakovWeight1D a n₁ k₁ ω * baskakovWeight1D a n₂ k₂ y :=
    funext (fun ω ↦ baskakovWeight2D_def a n₁ n₂ k₁ k₂ ω y)
  rw [hfn, baskakovWeight2D_def]
  convert (hasDerivAt_baskakovWeight1D a n₁ k₁ hx).mul_const (baskakovWeight1D a n₂ k₂ y) using 1
  ring

/-- Partial derivative with respect to the second variable $y$ of the bivariate generalized
Baskakov basis weight $W_{n_1,n_2,k_1,k_2}^a(x, y)$ (`main.tex` lines 538--541, 610--615). -/
theorem hasDerivAt_baskakovWeight2D_snd (a : ℝ) (n₁ n₂ k₁ k₂ : ℕ)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun ν ↦ baskakovWeight2D a n₁ n₂ k₁ k₂ x ν)
      ((((k₂ : ℝ) - (n₂ : ℝ) * y) * (1 + y) - a * y) / (y * (1 + y) ^ 2) *
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y) y := by
  have hfn : (fun ν ↦ baskakovWeight2D a n₁ n₂ k₁ k₂ x ν) =
      fun ν ↦ baskakovWeight1D a n₁ k₁ x * baskakovWeight1D a n₂ k₂ ν :=
    funext (fun ν ↦ baskakovWeight2D_def a n₁ n₂ k₁ k₂ x ν)
  rw [hfn, baskakovWeight2D_def]
  convert (hasDerivAt_baskakovWeight1D a n₂ k₂ hy).const_mul (baskakovWeight1D a n₁ k₁ x) using 1
  ring

/-! ### Counterexample to Printed Theorem 5 and Non-Vacuity Witnesses -/

private lemma diffX_and_partialDerivX_eq {F G Gx : ℝ × ℝ → ℝ}
    (hEq : ∀ p ∈ quadrantI, F p = G p)
    (hDeriv : ∀ p ∈ quadrantI, HasDerivAt (fun u ↦ G (u, p.2)) (Gx p) p.1) :
    (∀ p ∈ quadrantI, DifferentiableWithinAt ℝ (fun u ↦ F (u, p.2)) (Set.Ici 0) p.1) ∧
      (∀ p ∈ quadrantI, partialDerivX F p = Gx p) := by
  have hWithin : ∀ p ∈ quadrantI,
      HasDerivWithinAt (fun u ↦ F (u, p.2)) (Gx p) (Set.Ici 0) p.1 := by
    intro p hp
    have hy0 : 0 ≤ p.2 := (mem_quadrantI.mp hp).2
    exact (hDeriv p hp).hasDerivWithinAt.congr
      (fun u hu ↦ hEq (u, p.2) (mem_quadrantI.mpr ⟨hu, hy0⟩)) (hEq p hp)
  refine ⟨fun p hp ↦ (hWithin p hp).differentiableWithinAt, fun p hp ↦ ?_⟩
  rw [partialDerivX_def]
  exact (hWithin p hp).derivWithin (uniqueDiffOn_Ici 0 p.1 (mem_quadrantI.mp hp).1)

private lemma diffY_and_partialDerivY_eq {F G Gy : ℝ × ℝ → ℝ}
    (hEq : ∀ p ∈ quadrantI, F p = G p)
    (hDeriv : ∀ p ∈ quadrantI, HasDerivAt (fun v ↦ G (p.1, v)) (Gy p) p.2) :
    (∀ p ∈ quadrantI, DifferentiableWithinAt ℝ (fun v ↦ F (p.1, v)) (Set.Ici 0) p.2) ∧
      (∀ p ∈ quadrantI, partialDerivY F p = Gy p) := by
  have hWithin : ∀ p ∈ quadrantI,
      HasDerivWithinAt (fun v ↦ F (p.1, v)) (Gy p) (Set.Ici 0) p.2 := by
    intro p hp
    have hx0 : 0 ≤ p.1 := (mem_quadrantI.mp hp).1
    exact (hDeriv p hp).hasDerivWithinAt.congr
      (fun v hv ↦ hEq (p.1, v) (mem_quadrantI.mpr ⟨hx0, hv⟩)) (hEq p hp)
  refine ⟨fun p hp ↦ (hWithin p hp).differentiableWithinAt, fun p hp ↦ ?_⟩
  rw [partialDerivY_def]
  exact (hWithin p hp).derivWithin (uniqueDiffOn_Ici 0 p.2 (mem_quadrantI.mp hp).2)

private def IsBoundedLipOnIci (A : ℝ → ℝ) : Prop :=
  (∀ x ≥ (0 : ℝ), |A x| ≤ 1) ∧
    (∀ x₁ ≥ (0 : ℝ), ∀ x₂ ≥ (0 : ℝ), |A x₁ - A x₂| ≤ 2 * |x₁ - x₂|)

private lemma isBoundedLipOnIci_of_deriv {A A' : ℝ → ℝ}
    (hbdd : ∀ x ≥ (0 : ℝ), |A x| ≤ 1)
    (hderiv : ∀ x ≥ (0 : ℝ), HasDerivAt A (A' x) x)
    (hderiv_bdd : ∀ x ≥ (0 : ℝ), |A' x| ≤ 2) :
    IsBoundedLipOnIci A := by
  refine ⟨hbdd, ?_⟩
  intro x₁ hx₁ x₂ hx₂
  have hdiff : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ A (Set.Ici 0) t :=
    fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin A (Set.Ici 0) t = A' t :=
    fun t ht ↦ (hderiv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  obtain ⟨ξ, hξ, hmvt⟩ := exists_mvt1_Ici hdiff hderiv_eq hx₂ hx₁
  obtain ⟨hξ0, _, _⟩ := uIcc_nonneg_and_abs_sub_le hx₂ hx₁ hξ
  rw [hmvt, abs_mul]
  exact mul_le_mul_of_nonneg_right (hderiv_bdd ξ hξ0) (abs_nonneg _)

private lemma isBoundedLipOnIci_weight1D_zero : IsBoundedLipOnIci (weight1D 0) := by
  refine ⟨fun x hx ↦ ?_, fun x₁ _ x₂ _ ↦ ?_⟩
  · rw [abs_of_pos (weight1D_pos 0 hx)]; exact weight1D_le_one 0 hx
  · rw [weight1D_def, weight1D_def, pow_zero, pow_zero, sub_self, abs_zero]; positivity

private lemma isBoundedLipOnIci_exp_neg : IsBoundedLipOnIci (fun x : ℝ ↦ Real.exp (-x)) := by
  apply isBoundedLipOnIci_of_deriv (A' := fun x ↦ -Real.exp (-x))
  · intro x hx; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  · intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
    convert h1.exp using 1; ring
  · intro x hx
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]

private lemma isBoundedLipOnIci_weight1D_one : IsBoundedLipOnIci (weight1D 1) := by
  have hfn : weight1D 1 = fun x : ℝ ↦ (1 + x)⁻¹ := by ext x; rw [weight1D_def, pow_one]
  rw [hfn]
  apply isBoundedLipOnIci_of_deriv (A' := fun x ↦ -((1 + x) ^ 2)⁻¹)
  · intro x hx
    rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_le_one_of_one_le₀ (by linarith)
  · intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) x :=
      (hasDerivAt_const x 1).add (hasDerivAt_id' x)
    convert hd.inv h1x using 1; ring
  · intro x hx
    have h1 : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith
    rw [abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]
    exact le_trans (inv_le_one_of_one_le₀ h1) (by norm_num)

private lemma isBoundedLipOnIci_mul_weight1D_one :
    IsBoundedLipOnIci (fun x : ℝ ↦ x * weight1D 1 x) := by
  obtain ⟨_, hlip⟩ := isBoundedLipOnIci_weight1D_one
  have h_eq : ∀ x ≥ (0 : ℝ), x * weight1D 1 x = 1 - weight1D 1 x := by
    intro x hx; rw [weight1D_def, pow_one]
    have : 1 + x ≠ 0 := by linarith
    field_simp [this]; ring
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · dsimp only; rw [h_eq x hx, abs_of_nonneg (by linarith [weight1D_le_one 1 hx])]
    linarith [weight1D_nonneg 1 hx]
  · dsimp only; rw [h_eq x₁ hx₁, h_eq x₂ hx₂]
    have : (1 - weight1D 1 x₁) - (1 - weight1D 1 x₂) = -(weight1D 1 x₁ - weight1D 1 x₂) := by ring
    rw [this, abs_neg]; exact hlip x₁ hx₁ x₂ hx₂

private lemma isBoundedLipOnIci_weight1D_two : IsBoundedLipOnIci (weight1D 2) := by
  have hfn : weight1D 2 = fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := by ext x; rw [weight1D_def]
  rw [hfn]
  apply isBoundedLipOnIci_of_deriv (A' := fun x ↦ -2 * x / (1 + x ^ 2) ^ 2)
  · intro x _
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  · intro x _
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ (2 - 1) * 1) x :=
      (hasDerivAt_id' x).pow 2
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + ((2 : ℕ) * x ^ (2 - 1) * 1)) x :=
      (hasDerivAt_const x 1).add hp
    convert hd.inv h1x using 1; push_cast; ring
  · intro x hx
    have hden : 0 < (1 + x ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have : |-2 * x| = 2 * x := by
      rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_nonneg hx]; ring
    rw [this]
    nlinarith [sq_nonneg (1 - x), (by positivity : 0 ≤ x ^ 4)]

private lemma isBoundedLipOnIci_mul_weight1D_two :
    IsBoundedLipOnIci (fun x : ℝ ↦ x * weight1D 2 x) := by
  have hfn : (fun x : ℝ ↦ x * weight1D 2 x) = fun x : ℝ ↦ x / (1 + x ^ 2) := by
    ext x; rw [weight1D_def, div_eq_mul_inv]
  rw [hfn]
  apply isBoundedLipOnIci_of_deriv (A' := fun x ↦ (1 - x ^ 2) / (1 + x ^ 2) ^ 2)
  · intro x hx
    have hden : 0 < 1 + x ^ 2 := by positivity
    rw [abs_div, abs_of_nonneg hx, abs_of_pos hden, div_le_one hden]
    nlinarith [sq_nonneg (x - 1)]
  · intro x _
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ (2 - 1) * 1) x :=
      (hasDerivAt_id' x).pow 2
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + ((2 : ℕ) * x ^ (2 - 1) * 1)) x :=
      (hasDerivAt_const x 1).add hp
    have hdiv := (hasDerivAt_id' x).div hd h1x
    change HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2))
      ((1 * (1 + x ^ 2) - x * (0 + ((2 : ℕ) * x ^ (2 - 1) * 1))) / (1 + x ^ 2) ^ 2) x at hdiv
    convert hdiv using 1; push_cast; ring
  · intro x _
    have hden : 0 < (1 + x ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx4 : 0 ≤ x ^ 4 := by positivity
    constructor <;> nlinarith

private lemma isBoundedLipOnIci_sq_mul_weight1D_two :
    IsBoundedLipOnIci (fun x : ℝ ↦ x ^ 2 * weight1D 2 x) := by
  obtain ⟨_, hlip⟩ := isBoundedLipOnIci_weight1D_two
  have h_eq : ∀ x : ℝ, x ^ 2 * weight1D 2 x = 1 - weight1D 2 x := by
    intro x; rw [weight1D_def]
    have : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [this]; ring
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · dsimp only; rw [h_eq x, abs_of_nonneg (by linarith [weight1D_le_one 2 hx])]
    linarith [weight1D_nonneg 2 hx]
  · dsimp only; rw [h_eq x₁, h_eq x₂]
    have : (1 - weight1D 2 x₁) - (1 - weight1D 2 x₂) = -(weight1D 2 x₁ - weight1D 2 x₂) := by ring
    rw [this, abs_neg]; exact hlip x₁ hx₁ x₂ hx₂

private lemma isBoundedUniformContinuous_of_factors {f : ℝ × ℝ → ℝ}
    (c : ℝ) {A B : ℝ → ℝ}
    (hEq : ∀ p ∈ quadrantI, f p = c * A p.1 * B p.2)
    (hA : IsBoundedLipOnIci A) (hB : IsBoundedLipOnIci B) :
    IsBoundedUniformContinuous f := by
  refine ⟨?_, ?_⟩
  · apply (Metric.isBounded_Icc (0 : ℝ) |c|).subset
    rintro _ ⟨p, hp, rfl⟩
    have hx0 : 0 ≤ p.1 := (mem_quadrantI.mp hp).1
    have hy0 : 0 ≤ p.2 := (mem_quadrantI.mp hp).2
    refine ⟨abs_nonneg _, ?_⟩
    dsimp only; rw [hEq p hp, abs_mul, abs_mul]
    have h1 : |A p.1| * |B p.2| ≤ 1 * 1 :=
      mul_le_mul (hA.1 p.1 hx0) (hB.1 p.2 hy0) (abs_nonneg _) zero_le_one
    linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c)]
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let L : ℝ := 4 * |c| + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, ?_⟩
    intro p hp q hq hdist
    have hx₁ : 0 ≤ p.1 := (mem_quadrantI.mp hp).1
    have hy₁ : 0 ≤ p.2 := (mem_quadrantI.mp hp).2
    have hx₂ : 0 ≤ q.1 := (mem_quadrantI.mp hq).1
    have hy₂ : 0 ≤ q.2 := (mem_quadrantI.mp hq).2
    rw [Real.dist_eq, hEq p hp, hEq q hq]
    have hsplit : c * A p.1 * B p.2 - c * A q.1 * B q.2 =
        c * ((A p.1 - A q.1) * B p.2 + A q.1 * (B p.2 - B q.2)) := by ring
    rw [hsplit, abs_mul]
    have hd1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have htri : |(A p.1 - A q.1) * B p.2 + A q.1 * (B p.2 - B q.2)| ≤ 4 * dist p q := by
      have h1 := abs_add_le ((A p.1 - A q.1) * B p.2) (A q.1 * (B p.2 - B q.2))
      rw [abs_mul, abs_mul] at h1
      have h2 := mul_le_mul (hA.2 p.1 hx₁ q.1 hx₂) (hB.1 p.2 hy₁) (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul (hA.1 q.1 hx₂) (hB.2 p.2 hy₁ q.2 hy₂) (abs_nonneg _) zero_le_one
      linarith
    have hle : |c| * |(A p.1 - A q.1) * B p.2 + A q.1 * (B p.2 - B q.2)| ≤ L * dist p q := by
      have hm := mul_le_mul_of_nonneg_left htri (abs_nonneg c)
      have hd_nonneg : 0 ≤ dist p q := dist_nonneg
      dsimp [L]; linarith
    have hlt : L * dist p q < ε := by
      calc L * dist p q < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
    exact lt_of_le_of_lt hle hlt

private lemma isWeightedContinuous_of_factors {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hCont : ContinuousOn f quadrantI) (c : ℝ) {A B : ℝ → ℝ}
    (hEq : ∀ p ∈ quadrantI, weight2D γ₁ γ₂ p.1 p.2 * f p = c * A p.1 * B p.2)
    (hA : IsBoundedLipOnIci A) (hB : IsBoundedLipOnIci B) :
    IsWeightedContinuous γ₁ γ₂ f := by
  have hcb := isBoundedUniformContinuous_of_factors
    (f := fun p ↦ weight2D γ₁ γ₂ p.1 p.2 * f p) c hEq hA hB
  refine ⟨hCont, hcb.bounded.subset ?_, hcb.uniformContinuousOn⟩
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨p, hp, ?_⟩
  have hx0 : 0 ≤ p.1 := (mem_quadrantI.mp hp).1
  have hy0 : 0 ≤ p.2 := (mem_quadrantI.mp hp).2
  dsimp only; rw [abs_mul, abs_of_pos (weight2D_pos γ₁ γ₂ hx0 hy0), mul_comm]

private lemma isWeightedContinuous_congr {γ₁ γ₂ : ℕ} {F G : ℝ × ℝ → ℝ}
    (hFG : ∀ p ∈ quadrantI, F p = G p) (hG : IsWeightedContinuous γ₁ γ₂ G) :
    IsWeightedContinuous γ₁ γ₂ F := by
  refine ⟨hG.continuousOn.congr hFG, hG.bounded.subset ?_,
    hG.uniformContinuousOn.congr (fun p hp ↦ by simp [hFG p hp])⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, by simp [hFG p hp]⟩

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
  have hp := (hasDerivAt_id' x).pow 2
  change HasDerivAt (fun u ↦ u ^ 2) ((2 : ℕ) * x ^ (2 - 1) * 1) x at hp
  convert hp using 1; ring

/-- Non-vacuity witness for $C_B^2(I)$: the non-constant function
$g(x, y) = e^{-x - y}$ belongs to $C_B^2(I)$ and satisfies $g(0, 0) \neq g(1, 0)$. -/
theorem isCB2_exp_neg_add :
    IsCB2 (fun p : ℝ × ℝ ↦ Real.exp (-p.1 - p.2)) ∧
      Real.exp (-(0 : ℝ) - 0) ≠ Real.exp (-(1 : ℝ) - 0) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1 - p.2)
  let ng : ℝ × ℝ → ℝ := fun p ↦ -Real.exp (-p.1 - p.2)
  have h_exp_split : ∀ p : ℝ × ℝ, Real.exp (-p.1 - p.2) = Real.exp (-p.1) * Real.exp (-p.2) := by
    intro p; have : -p.1 - p.2 = -p.1 + -p.2 := by ring
    rw [this, Real.exp_add]
  have hg_cb : IsBoundedUniformContinuous g :=
    isBoundedUniformContinuous_of_factors 1
      (A := fun x ↦ Real.exp (-x)) (B := fun y ↦ Real.exp (-y))
      (fun p _ ↦ by dsimp [g]; rw [h_exp_split p]; ring)
      isBoundedLipOnIci_exp_neg isBoundedLipOnIci_exp_neg
  have hng_cb : IsBoundedUniformContinuous ng :=
    isBoundedUniformContinuous_of_factors (-1)
      (A := fun x ↦ Real.exp (-x)) (B := fun y ↦ Real.exp (-y))
      (fun p _ ↦ by dsimp [ng]; rw [h_exp_split p]; ring)
      isBoundedLipOnIci_exp_neg isBoundedLipOnIci_exp_neg
  have hcb_congr : ∀ {F G : ℝ × ℝ → ℝ}, (∀ p ∈ quadrantI, F p = G p) →
      IsBoundedUniformContinuous G → IsBoundedUniformContinuous F := by
    intro F G hFG hG
    refine ⟨hG.bounded.subset ?_, hG.uniformContinuousOn.congr (fun p hp ↦ (hFG p hp).symm)⟩
    rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, by simp [hFG p hp]⟩
  have hdx_g : ∀ p ∈ quadrantI, HasDerivAt (fun u ↦ g (u, p.2)) (ng p) p.1 := by
    intro p _
    have h1 : HasDerivAt (fun u ↦ -u - p.2) (-1 - 0) p.1 :=
      (hasDerivAt_id' p.1).neg.sub (hasDerivAt_const p.1 p.2)
    convert h1.exp using 1; dsimp [ng]; ring
  have hdy_g : ∀ p ∈ quadrantI, HasDerivAt (fun v ↦ g (p.1, v)) (ng p) p.2 := by
    intro p _
    have h1 : HasDerivAt (fun v ↦ -p.1 - v) (0 - 1) p.2 :=
      (hasDerivAt_const p.2 (-p.1)).sub (hasDerivAt_id' p.2)
    convert h1.exp using 1; dsimp [ng]; ring
  have hdx_ng : ∀ p ∈ quadrantI, HasDerivAt (fun u ↦ ng (u, p.2)) (g p) p.1 := by
    intro p hp; convert (hdx_g p hp).neg using 1; dsimp [g, ng]; ring
  have hdy_ng : ∀ p ∈ quadrantI, HasDerivAt (fun v ↦ ng (p.1, v)) (g p) p.2 := by
    intro p hp; convert (hdy_g p hp).neg using 1; dsimp [g, ng]; ring
  obtain ⟨hdiffX, hpx⟩ := diffX_and_partialDerivX_eq (fun _ _ ↦ rfl) hdx_g
  obtain ⟨hdiffY, hpy⟩ := diffY_and_partialDerivY_eq (fun _ _ ↦ rfl) hdy_g
  obtain ⟨hdiffXX, hpxx⟩ := diffX_and_partialDerivX_eq hpx hdx_ng
  obtain ⟨hdiffYY, hpyy⟩ := diffY_and_partialDerivY_eq hpy hdy_ng
  have hpxx' : ∀ p ∈ quadrantI, partialDerivXX g p = g p := by
    intro p hp; rw [partialDerivXX_def]; exact hpxx p hp
  have hpyy' : ∀ p ∈ quadrantI, partialDerivYY g p = g p := by
    intro p hp; rw [partialDerivYY_def]; exact hpyy p hp
  refine ⟨⟨hg_cb, hdiffX, hdiffXX, hdiffY, hdiffYY, hcb_congr hpx hng_cb,
    hcb_congr hpxx' hg_cb, hcb_congr hpy hng_cb, hcb_congr hpyy' hg_cb⟩, ?_⟩
  intro h_eq
  have hlt : -(1 : ℝ) - 0 < -(0 : ℝ) - 0 := by norm_num
  exact ne_of_gt (Real.exp_lt_exp.mpr hlt) h_eq

/-- The quadratic function $f(u, v) = u^2$ belongs to $C_{2,0}^2(I)$. -/
theorem isWeightedC2_sq_fst : IsWeightedC2 2 0 (fun p : ℝ × ℝ ↦ p.1 ^ 2) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
  let fx : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1
  let fxx : ℝ × ℝ → ℝ := fun _ ↦ 2
  let f0 : ℝ × ℝ → ℝ := fun _ ↦ 0
  have hf_wc : IsWeightedContinuous 2 0 f :=
    isWeightedContinuous_of_factors (by fun_prop) 1
      (fun p _ ↦ by dsimp [f]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_sq_mul_weight1D_two isBoundedLipOnIci_weight1D_zero
  have hfx_wc : IsWeightedContinuous 2 0 fx :=
    isWeightedContinuous_of_factors (by fun_prop) 2
      (fun p _ ↦ by dsimp [fx]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_mul_weight1D_two isBoundedLipOnIci_weight1D_zero
  have hfxx_wc : IsWeightedContinuous 2 0 fxx :=
    isWeightedContinuous_of_factors (by fun_prop) 2
      (fun p _ ↦ by dsimp [fxx]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_weight1D_two isBoundedLipOnIci_weight1D_zero
  have hf0_wc : IsWeightedContinuous 2 0 f0 :=
    isWeightedContinuous_of_factors (by fun_prop) 0 (fun _ _ ↦ by dsimp [f0]; ring)
      isBoundedLipOnIci_weight1D_two isBoundedLipOnIci_weight1D_zero
  have hdx_fx : ∀ p ∈ quadrantI, HasDerivAt (fun u ↦ fx (u, p.2)) (fxx p) p.1 := by
    intro p _; convert (hasDerivAt_id' p.1).const_mul 2 using 1; dsimp [fxx]; ring
  obtain ⟨hdiffX, hpx⟩ :=
    diffX_and_partialDerivX_eq (F := f) (Gx := fx) (fun _ _ ↦ rfl) (fun p _ ↦ hasDerivAt_sq p.1)
  obtain ⟨hdiffY, hpy⟩ := diffY_and_partialDerivY_eq (F := f) (Gy := f0) (fun _ _ ↦ rfl)
    (fun p _ ↦ hasDerivAt_const p.2 (p.1 ^ 2))
  obtain ⟨hdiffXX, hpxx⟩ := diffX_and_partialDerivX_eq hpx hdx_fx
  obtain ⟨hdiffXY, hpxy⟩ :=
    diffY_and_partialDerivY_eq (Gy := f0) hpx (fun p _ ↦ hasDerivAt_const p.2 (2 * p.1))
  obtain ⟨hdiffYX, hpyx⟩ :=
    diffX_and_partialDerivX_eq (Gx := f0) hpy (fun p _ ↦ hasDerivAt_const p.1 0)
  obtain ⟨hdiffYY, hpyy⟩ :=
    diffY_and_partialDerivY_eq (Gy := f0) hpy (fun p _ ↦ hasDerivAt_const p.2 0)
  have hpxx' : ∀ p ∈ quadrantI, partialDerivXX f p = fxx p :=
    fun p hp ↦ by rw [partialDerivXX_def]; exact hpxx p hp
  have hpxy' : ∀ p ∈ quadrantI, partialDerivXY f p = f0 p :=
    fun p hp ↦ by rw [partialDerivXY_def]; exact hpxy p hp
  have hpyy' : ∀ p ∈ quadrantI, partialDerivYY f p = f0 p :=
    fun p hp ↦ by rw [partialDerivYY_def]; exact hpyy p hp
  exact ⟨⟨hf_wc, hdiffX, hdiffY, isWeightedContinuous_congr hpx hfx_wc,
    isWeightedContinuous_congr hpy hf0_wc⟩, hdiffXX, hdiffXY, hdiffYX, hdiffYY,
    fun p hp ↦ by rw [hpyx p hp, hpxy' p hp], isWeightedContinuous_congr hpxx' hfxx_wc,
    isWeightedContinuous_congr hpxy' hf0_wc, isWeightedContinuous_congr hpyy' hf0_wc⟩

/-- Counterexample to the printed second-derivative coefficients $\frac{x}{2}(x+2)$ and
$\frac{y}{2}(y+2)$ in Theorem 5 (`main.tex` lines 491--494; see `README.md`,
`## Formalization Notes` §2): for $f(u, v) = u^2 \in C_{2,0}^2(I)$ at $(x, y) = (1, 0) \in I$ and
$a = 0$, we have $f_x(1, 0) = 2$, $f_{xx}(1, 0) = 2$, $f_y(1, 0) = f_{yy}(1, 0) = 0$, and the
printed Theorem 5 limit formula evaluates to $2$, whereas the true Voronovskaja limit formula with
$\frac{x}{2}(x+1)$ and $\frac{y}{2}(y+1)$ evaluates to $1 \neq 2$. -/
theorem counterexample_theorem5_printed :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
    let x : ℝ := 1
    let y : ℝ := 0
    let a : ℝ := 0
    IsWeightedC2 2 0 f ∧
      partialDerivX f (x, y) = 2 ∧
      partialDerivXX f (x, y) = 2 ∧
      partialDerivY f (x, y) = 0 ∧
      partialDerivYY f (x, y) = 0 ∧
      ((-x + a * x / (1 + x) + 1 / 2) * partialDerivX f (x, y) +
        (-y + a * y / (1 + y) + 1 / 2) * partialDerivY f (x, y) +
        (x / 2) * (x + 2) * partialDerivXX f (x, y) +
        (y / 2) * (y + 2) * partialDerivYY f (x, y) = 2) ∧
      ((-x + a * x / (1 + x) + 1 / 2) * partialDerivX f (x, y) +
        (-y + a * y / (1 + y) + 1 / 2) * partialDerivY f (x, y) +
        (x / 2) * (x + 1) * partialDerivXX f (x, y) +
        (y / 2) * (y + 1) * partialDerivYY f (x, y) = 1) ∧
      ((-x + a * x / (1 + x) + 1 / 2) * partialDerivX f (x, y) +
        (-y + a * y / (1 + y) + 1 / 2) * partialDerivY f (x, y) +
        (x / 2) * (x + 2) * partialDerivXX f (x, y) +
        (y / 2) * (y + 2) * partialDerivYY f (x, y) ≠
      (-x + a * x / (1 + x) + 1 / 2) * partialDerivX f (x, y) +
        (-y + a * y / (1 + y) + 1 / 2) * partialDerivY f (x, y) +
        (x / 2) * (x + 1) * partialDerivXX f (x, y) +
        (y / 2) * (y + 1) * partialDerivYY f (x, y)) := by
  dsimp only
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
  let fx : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1
  let f2 : ℝ × ℝ → ℝ := fun _ ↦ 2
  let f0 : ℝ × ℝ → ℝ := fun _ ↦ 0
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ quadrantI := mem_quadrantI.mpr ⟨by norm_num, by norm_num⟩
  have hdx_fx : ∀ p ∈ quadrantI, HasDerivAt (fun u ↦ fx (u, p.2)) (f2 p) p.1 := by
    intro p _; convert (hasDerivAt_id' p.1).const_mul 2 using 1; dsimp [f2]; ring
  obtain ⟨_, hpx⟩ :=
    diffX_and_partialDerivX_eq (F := f) (Gx := fx) (fun _ _ ↦ rfl) (fun p _ ↦ hasDerivAt_sq p.1)
  obtain ⟨_, hpy⟩ := diffY_and_partialDerivY_eq (F := f) (Gy := f0) (fun _ _ ↦ rfl)
    (fun p _ ↦ hasDerivAt_const p.2 (p.1 ^ 2))
  obtain ⟨_, hpxx⟩ := diffX_and_partialDerivX_eq hpx hdx_fx
  obtain ⟨_, hpyy⟩ :=
    diffY_and_partialDerivY_eq (Gy := f0) hpy (fun p _ ↦ hasDerivAt_const p.2 0)
  have hfx10 : partialDerivX f (1, 0) = 2 := by rw [hpx (1, 0) h10]; norm_num
  have hfxx10 : partialDerivXX f (1, 0) = 2 := by rw [partialDerivXX_def, hpxx (1, 0) h10]
  have hfy10 : partialDerivY f (1, 0) = 0 := hpy (1, 0) h10
  have hfyy10 : partialDerivYY f (1, 0) = 0 := by rw [partialDerivYY_def, hpyy (1, 0) h10]
  refine ⟨isWeightedC2_sq_fst, hfx10, hfxx10, hfy10, hfyy10, ?_, ?_, ?_⟩ <;>
    (rw [hfx10, hfxx10, hfy10, hfyy10]; norm_num)

/-- Non-vacuity witness for $C_{\gamma_1,\gamma_2}^3(I)$: the mixed cubic monomial
$f(x, y) = x^2 y = e_{2,1}(x, y)$ belongs to $C_{2,1}^3(I)$. -/
theorem isWeightedC3_testMonomial_two_one :
    IsWeightedC3 2 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * p.2
  let fx : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 * p.2
  let fy : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
  let fxx : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2
  let fxy : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1
  let f2 : ℝ × ℝ → ℝ := fun _ ↦ 2
  let f0 : ℝ × ℝ → ℝ := fun _ ↦ 0
  have hf_wc : IsWeightedContinuous 2 1 f :=
    isWeightedContinuous_of_factors (by fun_prop) 1
      (fun p _ ↦ by dsimp [f]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_sq_mul_weight1D_two isBoundedLipOnIci_mul_weight1D_one
  have hfx_wc : IsWeightedContinuous 2 1 fx :=
    isWeightedContinuous_of_factors (by fun_prop) 2
      (fun p _ ↦ by dsimp [fx]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_mul_weight1D_two isBoundedLipOnIci_mul_weight1D_one
  have hfy_wc : IsWeightedContinuous 2 1 fy :=
    isWeightedContinuous_of_factors (by fun_prop) 1
      (fun p _ ↦ by dsimp [fy]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_sq_mul_weight1D_two isBoundedLipOnIci_weight1D_one
  have hfxx_wc : IsWeightedContinuous 2 1 fxx :=
    isWeightedContinuous_of_factors (by fun_prop) 2
      (fun p _ ↦ by dsimp [fxx]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_weight1D_two isBoundedLipOnIci_mul_weight1D_one
  have hfxy_wc : IsWeightedContinuous 2 1 fxy :=
    isWeightedContinuous_of_factors (by fun_prop) 2
      (fun p _ ↦ by dsimp [fxy]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_mul_weight1D_two isBoundedLipOnIci_weight1D_one
  have hf2_wc : IsWeightedContinuous 2 1 f2 :=
    isWeightedContinuous_of_factors (by fun_prop) 2
      (fun p _ ↦ by dsimp [f2]; rw [weight2D_def]; ring)
      isBoundedLipOnIci_weight1D_two isBoundedLipOnIci_weight1D_one
  have hf0_wc : IsWeightedContinuous 2 1 f0 :=
    isWeightedContinuous_of_factors (by fun_prop) 0 (fun _ _ ↦ by dsimp [f0]; ring)
      isBoundedLipOnIci_weight1D_two isBoundedLipOnIci_weight1D_one
  have hdy_f : ∀ p ∈ quadrantI, HasDerivAt (fun v ↦ f (p.1, v)) (fy p) p.2 := by
    intro p _; convert (hasDerivAt_id' p.2).const_mul (p.1 ^ 2) using 1; dsimp [fy]; ring
  have hdx_fx : ∀ p ∈ quadrantI, HasDerivAt (fun u ↦ fx (u, p.2)) (fxx p) p.1 := by
    intro p _; convert ((hasDerivAt_id' p.1).const_mul 2).mul_const p.2 using 1; dsimp [fxx]; ring
  have hdy_fx : ∀ p ∈ quadrantI, HasDerivAt (fun v ↦ fx (p.1, v)) (fxy p) p.2 := by
    intro p _; convert (hasDerivAt_id' p.2).const_mul (2 * p.1) using 1; dsimp [fxy]; ring
  have hdy_fxx : ∀ p ∈ quadrantI, HasDerivAt (fun v ↦ fxx (p.1, v)) (f2 p) p.2 := by
    intro p _; convert (hasDerivAt_id' p.2).const_mul 2 using 1; dsimp [f2]; ring
  have hdx_fxy : ∀ p ∈ quadrantI, HasDerivAt (fun u ↦ fxy (u, p.2)) (f2 p) p.1 := by
    intro p _; convert (hasDerivAt_id' p.1).const_mul 2 using 1; dsimp [f2]; ring
  obtain ⟨hdiffX, hpx⟩ := diffX_and_partialDerivX_eq (F := f) (Gx := fx) (fun _ _ ↦ rfl)
    (fun p _ ↦ (hasDerivAt_sq p.1).mul_const p.2)
  obtain ⟨hdiffY, hpy⟩ := diffY_and_partialDerivY_eq (fun _ _ ↦ rfl) hdy_f
  obtain ⟨hdiffXX, hpxx⟩ := diffX_and_partialDerivX_eq hpx hdx_fx
  obtain ⟨hdiffXY, hpxy⟩ := diffY_and_partialDerivY_eq hpx hdy_fx
  obtain ⟨hdiffYX, hpyx⟩ := diffX_and_partialDerivX_eq (Gx := fxy) hpy (fun p _ ↦ hasDerivAt_sq p.1)
  obtain ⟨hdiffYY, hpyy⟩ :=
    diffY_and_partialDerivY_eq (Gy := f0) hpy (fun p _ ↦ hasDerivAt_const p.2 (p.1 ^ 2))
  have hpxx' : ∀ p ∈ quadrantI, partialDerivXX f p = fxx p :=
    fun p hp ↦ by rw [partialDerivXX_def]; exact hpxx p hp
  have hpxy' : ∀ p ∈ quadrantI, partialDerivXY f p = fxy p :=
    fun p hp ↦ by rw [partialDerivXY_def]; exact hpxy p hp
  have hpyy' : ∀ p ∈ quadrantI, partialDerivYY f p = f0 p :=
    fun p hp ↦ by rw [partialDerivYY_def]; exact hpyy p hp
  obtain ⟨hdiffXXX, hpxxx⟩ :=
    diffX_and_partialDerivX_eq hpxx' (fun p _ ↦ hasDerivAt_const p.1 (2 * p.2))
  obtain ⟨hdiffXXY, hpxxy⟩ := diffY_and_partialDerivY_eq hpxx' hdy_fxx
  obtain ⟨hdiffXYX, hpxyx⟩ := diffX_and_partialDerivX_eq hpxy' hdx_fxy
  obtain ⟨hdiffXYY, hpxyy⟩ :=
    diffY_and_partialDerivY_eq hpxy' (fun p _ ↦ hasDerivAt_const p.2 (2 * p.1))
  obtain ⟨hdiffYYX, hpyyx⟩ :=
    diffX_and_partialDerivX_eq hpyy' (fun p _ ↦ hasDerivAt_const p.1 0)
  obtain ⟨hdiffYYY, hpyyy⟩ :=
    diffY_and_partialDerivY_eq hpyy' (fun p _ ↦ hasDerivAt_const p.2 0)
  have hpxxx' : ∀ p ∈ quadrantI, partialDerivXXX f p = f0 p :=
    fun p hp ↦ by rw [partialDerivXXX_def]; exact hpxxx p hp
  have hpxxy' : ∀ p ∈ quadrantI, partialDerivXXY f p = f2 p :=
    fun p hp ↦ by rw [partialDerivXXY_def]; exact hpxxy p hp
  have hpxyy' : ∀ p ∈ quadrantI, partialDerivXYY f p = f0 p :=
    fun p hp ↦ by rw [partialDerivXYY_def]; exact hpxyy p hp
  have hpyyy' : ∀ p ∈ quadrantI, partialDerivYYY f p = f0 p :=
    fun p hp ↦ by rw [partialDerivYYY_def]; exact hpyyy p hp
  exact ⟨⟨⟨hf_wc, hdiffX, hdiffY, isWeightedContinuous_congr hpx hfx_wc,
    isWeightedContinuous_congr hpy hfy_wc⟩, hdiffXX, hdiffXY, hdiffYX, hdiffYY,
    fun p hp ↦ by rw [hpyx p hp, hpxy' p hp], isWeightedContinuous_congr hpxx' hfxx_wc,
    isWeightedContinuous_congr hpxy' hfxy_wc, isWeightedContinuous_congr hpyy' hf0_wc⟩,
    hdiffXXX, hdiffXXY, hdiffXYX, hdiffXYY, hdiffYYX, hdiffYYY,
    fun p hp ↦ by rw [hpxyx p hp, hpxxy' p hp], fun p hp ↦ by rw [hpyyx p hp, hpxyy' p hp],
    isWeightedContinuous_congr hpxxx' hf0_wc, isWeightedContinuous_congr hpxxy' hf2_wc,
    isWeightedContinuous_congr hpxyy' hf0_wc, isWeightedContinuous_congr hpyyy' hf0_wc⟩

end Papers.arxiv_1505_06071

end
