module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Vijay Gupta, "Approximation
   by Complex Baskakov-Szasz-Durrmeyer Operators in Compact Disks", arXiv:1506.07010v1,
   https://arxiv.org/abs/1506.07010, DOI: https://doi.org/10.4208/ata.2015.v31.n2.9. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_07010.DiskNorm
public import Papers.arxiv_1506_07010.Moments
public import Papers.arxiv_1506_07010.OperatorInjectivity
public import Papers.arxiv_1506_07010.UpperBounds
public import Papers.arxiv_1506_07010.Voronovskaja

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Order of Uniform and Simultaneous Approximation (Theorem 3)

This module establishes the exact $\asymp 1/n$ order of uniform approximation (`theorem_3_i`) and
simultaneous $p$-th derivative approximation (`theorem_3_ii`, `theorem_3_ii_ge_two`) for the
complex Baskakov–Szász–Durrmeyer operator $L_n^*(f)$ on compact disks $\overline{\mathbb{D}}_r$
from Sorin G. Gal and Vijay Gupta, *"Approximation by Complex Baskakov-Szász-Durrmeyer Operators
in Compact Disks"* (`arXiv:1506.07010v1`), together with a simultaneous non-vacuity check
(`theorem_3_nonvacuity_exp_half`) on the entire function $z \mapsto e^{z/4}$, all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_07010.theorem_3_i`: exact order $\|L_n^*(f) - f\|_r \asymp 1/n$ for
  $1 \le r < r + 1 < 1/A$ when $f$ is not a polynomial of degree at most $1$.
- `Papers.arxiv_1506_07010.theorem_3_ii`: repaired Theorem 3(ii) for all $p \in \mathbb{N}$,
  showing $\|[L_n^*(f)]^{(p)} - f^{(p)}\|_r \asymp 1/n$ when $f$ is not a polynomial of degree at
  most $\max(1, p - 1)$.
- `Papers.arxiv_1506_07010.theorem_3_ii_ge_two`: the verbatim Theorem 3(ii) statement for
  $p \ge 2$ assuming $f$ is not a polynomial of degree at most $p - 1$.
- `Papers.arxiv_1506_07010.theorem_3_nonvacuity_exp_half`: non-vacuity check verifying all
  hypotheses and conclusions of Theorems 1, 2, and 3 simultaneously on
  $f(z) = \exp(z / 4)$.

## Source correspondence

- Section 3, Theorem 3(i) (`main.tex`, lines 263–265, proof lines 271–305): `theorem_3_i`.
- Section 3, Theorem 3(ii) (`main.tex`, lines 267–269, proof lines 306–334): `theorem_3_ii`,
  `theorem_3_ii_ge_two`.

## Formalization notes

At $p = 1$, Theorem 3(ii) in the source assumes only that $f$ is not a polynomial of degree at
most $0$, whereas $L_n^*$ reproduces every affine function (`starOperator_poly_deg_le_one`,
`theorem_3_ii_counterexample`). The repaired statement `theorem_3_ii` requires $f$ not to agree on
$\mathbb{D}_R$ with any polynomial of degree at most $\max(1, p - 1)$, which coincides with the
source condition $p - 1$ for every $p \ge 2$ (`theorem_3_ii_ge_two`).
-/

public section

namespace Papers.arxiv_1506_07010

open Complex Filter Finset Metric Polynomial Set Topology

/-! ### Analytic and Asymptotic Helpers -/

private lemma diskNorm_congr_closedBall {r : ℝ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) r))
    (hfg : ∀ z ∈ Metric.closedBall (0 : ℂ) r, f z = g z) :
    diskNorm r f = diskNorm r g := by
  refine le_antisymm
    (diskNorm_le_of_forall_mem (diskNorm_nonneg r g) fun z hz ↦ ?_)
    (diskNorm_le_of_forall_mem (diskNorm_nonneg r f) fun z hz ↦ ?_)
  · rw [hfg z hz]
    exact norm_le_diskNorm hg hz
  · rw [← hfg z hz]
    exact norm_le_diskNorm hf hz

private lemma differentiableOn_iteratedDeriv_openBall {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (0 : ℂ) R)
  | 0 => by simpa using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_openBall hf k).deriv Metric.isOpen_ball

private lemma differentiableOn_mul_quadratic_second_deriv {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    DifferentiableOn ℂ (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w) (Metric.ball (0 : ℂ) R) :=
  (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 2))).mul
    (differentiableOn_iteratedDeriv_openBall hf 2)

private lemma norm_one_div_two_mul_natCast (n : ℕ) :
    ‖(1 : ℂ) / (2 * (n : ℂ))‖ = 1 / (2 * (n : ℝ)) := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]

private lemma exists_lower_const_of_asymp {r D K : ℝ} (hr : 1 ≤ r) (hD : 0 < D)
    {Φ : ℕ → ℝ} (hpos : ∀ {n : ℕ}, 4 ≤ n → 0 < Φ n)
    (hasymp : ∀ {n : ℕ}, 4 ≤ n → D / (2 * (n : ℝ)) - K / (n : ℝ) ^ 2 ≤ Φ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, r + 2 < (n : ℝ) → c / (n : ℝ) ≤ Φ n := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * K / D)
  set n₀ : ℕ := max m₀ 5
  have hn₀_ge5 : 5 ≤ n₀ := le_max_right m₀ 5
  have hn₀_gt : 4 * K / D < (n₀ : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 5)
  let S : Finset ℕ := Finset.Ico 4 n₀
  have hS_ne : S.Nonempty := ⟨4, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨m, hmS, hm_min⟩ := S.exists_min_image (fun n : ℕ ↦ (n : ℝ) * Φ n) hS_ne
  have hm4 : 4 ≤ m := (Finset.mem_Ico.mp hmS).1
  have hm_pos_nat : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_val_pos : 0 < (m : ℝ) * Φ m := mul_pos hm_pos_nat (hpos hm4)
  refine ⟨min ((m : ℝ) * Φ m) (D / 4), lt_min hm_val_pos (by positivity), ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by
    have h3 : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hlt : n < n₀
  · have hnS : n ∈ S := Finset.mem_Ico.mpr ⟨hn4, hlt⟩
    have hle : min ((m : ℝ) * Φ m) (D / 4) ≤ (n : ℝ) * Φ n :=
      (min_le_left _ _).trans (hm_min n hnS)
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  · have hn_ge : n₀ ≤ n := Nat.le_of_not_lt hlt
    have hn_gt : 4 * K / D < (n : ℝ) :=
      lt_of_lt_of_le hn₀_gt (by exact_mod_cast hn_ge)
    have hK_le : K / (n : ℝ) ≤ D / 4 := by
      have hmul : 4 * K < (n : ℝ) * D := (div_lt_iff₀ hD).mp hn_gt
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    have hD4_le : D / 4 ≤ D / 2 - K / (n : ℝ) := by linarith
    have hasymp_n : (D / 2 - K / (n : ℝ)) / (n : ℝ) ≤ Φ n := by
      have heq : (D / 2 - K / (n : ℝ)) / (n : ℝ) = D / (2 * (n : ℝ)) - K / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
      rw [heq]
      exact hasymp hn4
    have hmin_le : min ((m : ℝ) * Φ m) (D / 4) / (n : ℝ) ≤ (D / 2 - K / (n : ℝ)) / (n : ℝ) := by
      have hc_le : min ((m : ℝ) * Φ m) (D / 4) ≤ D / 2 - K / (n : ℝ) :=
        (min_le_right _ _).trans hD4_le
      exact div_le_div_of_nonneg_right hc_le hn_pos.le
    exact hmin_le.trans hasymp_n

/-! ### Exact Order of Uniform Approximation (Theorem 3(i)) -/

/-- **Theorem 3(i)**: for $f$ analytic on $\mathbb{D}_R$ ($2 < R$) with Taylor coefficients
$|c_k| \le M A^k / k!$ ($M > 0$, $1/R < A < 1$), if $1 \le r < r + 1 < 1/A$ and $f$ is not a
polynomial of degree at most $1$ on $\mathbb{D}_R$, then there exist constants $0 < c, C$
depending only on $f$, $R$, $A$, and $r$ such that
$c / n \le \|L_n^*(f) - f\|_r \le C / n$ for all $n > r + 2$. -/
theorem theorem_3_i {R M A r : ℝ} {f : ℂ → ℂ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M)
    (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r + 1 < 1 / A)
    (hnot : ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, r + 2 < (n : ℝ) →
      c / (n : ℝ) ≤ diskNorm r (fun z ↦ starOperator n f z - f z) ∧
        diskNorm r (fun z ↦ starOperator n f z - f z) ≤ C / (n : ℝ) := by
  have hR1 : 1 < R := by linarith
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 / A := by linarith
  have hrA_lt : r * A < 1 := (lt_div_iff₀ hA_pos).mp hr_lt
  have h1AR : 1 / A < R := by
    have hAR : 1 < A * R := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_lt_iff₀ hA_pos]; linarith
  have hrR : r < R := hr_lt.trans h1AR
  let D₂ : ℝ := diskNorm r (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w)
  have hD₂_pos : 0 < D₂ := diskNorm_mul_second_deriv_pos hr_pos hrR hf hnot
  let K₂ : ℝ := voronovskajaConst r A M
  have hasymp : ∀ {n : ℕ}, 4 ≤ n → D₂ / (2 * (n : ℝ)) - K₂ / (n : ℝ) ^ 2 ≤
      diskNorm r (fun z ↦ starOperator n f z - f z) := by
    intro n hn4
    let F : ℂ → ℂ := fun z ↦ (1 : ℂ) / (2 * (n : ℂ)) * (z * (z + 2) * iteratedDeriv 2 f z)
    let G : ℂ → ℂ := fun z ↦
      starOperator n f z - f z - z * (z + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f z
    have hdiff_star : DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) (1 / A)) :=
      differentiableOn_starOperator hA_pos hA.2 hc hn4
    have hdiff_f : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (1 / A)) :=
      hf.mono (Metric.ball_subset_ball h1AR.le)
    have hdiff_Q : DifferentiableOn ℂ (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w)
        (Metric.ball (0 : ℂ) (1 / A)) :=
      (differentiableOn_mul_quadratic_second_deriv hf).mono (Metric.ball_subset_ball h1AR.le)
    have hdiff_F : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) (1 / A)) :=
      hdiff_Q.const_mul _
    have hdiff_G : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (1 / A)) := by
      have hsub : DifferentiableOn ℂ (fun w ↦ starOperator n f w - f w)
          (Metric.ball (0 : ℂ) (1 / A)) := hdiff_star.sub hdiff_f
      have hG_eq : G = fun w ↦ (starOperator n f w - f w) -
          (1 : ℂ) / (2 * (n : ℂ)) * (w * (w + 2) * iteratedDeriv 2 f w) := by
        ext w; dsimp only [G]; ring
      rw [hG_eq]
      exact hsub.sub hdiff_F
    have hsub_ball : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (1 / A) :=
      Metric.closedBall_subset_ball hr_lt
    have hcont_F : ContinuousOn F (Metric.closedBall (0 : ℂ) r) :=
      hdiff_F.continuousOn.mono hsub_ball
    have hcont_G : ContinuousOn G (Metric.closedBall (0 : ℂ) r) :=
      hdiff_G.continuousOn.mono hsub_ball
    have hsum_eq : (fun z ↦ F z + G z) = fun z ↦ starOperator n f z - f z := by
      ext z; dsimp only [F, G]; ring
    have hrev := diskNorm_sub_ge_sub_diskNorm hcont_F hcont_G
    rw [hsum_eq] at hrev
    have hF_norm : diskNorm r F = D₂ / (2 * (n : ℝ)) := by
      dsimp only [F, D₂]
      rw [diskNorm_const_mul, norm_one_div_two_mul_natCast n]
      ring
    have hG_le : diskNorm r G ≤ K₂ / (n : ℝ) ^ 2 :=
      diskNorm_voronovskaja_le hR hf hM hA hc hr hrA hn4
    linarith
  have hpos : ∀ {n : ℕ}, 4 ≤ n → 0 < diskNorm r (fun z ↦ starOperator n f z - f z) := by
    intro n hn4
    simpa only [iteratedDeriv_zero] using
      diskNorm_iteratedDeriv_starOperator_sub_pos hR1 hf hM hA hc hr hr_lt hn4 0
        (by simpa using hnot)
  obtain ⟨c, hc_pos, hc_lb⟩ := exists_lower_const_of_asymp hr hD₂_pos hpos hasymp
  refine ⟨c, hc_pos, upperBoundConst r A M, upperBoundConst_pos hM hr hA_pos hrA_lt, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by
    have h3 : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h3
  exact ⟨hc_lb hn, diskNorm_starOperator_sub_le hR1 hf hM hA hc hr hr_lt hn4⟩

/-! ### Exact Order of Simultaneous Approximation (Theorem 3(ii)) -/

private lemma iteratedDeriv_starOperator_sub_eq {R M A r : ℝ} {f : ℂ → ℂ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr_lt : r < 1 / A) {n : ℕ} (hn4 : 4 ≤ n) (p : ℕ)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z =
      (1 : ℂ) / (2 * (n : ℂ)) *
          iteratedDeriv p (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w) z +
        iteratedDeriv p
          (fun w ↦ starOperator n f w - f w - w * (w + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f w)
          z := by
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have h1AR : 1 / A < R := by
    have hAR : 1 < A * R := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_lt_iff₀ hA_pos]; linarith
  have hdiff_star : DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) (1 / A)) :=
    differentiableOn_starOperator hA_pos hA.2 hc hn4
  have hdiff_f : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (1 / A)) :=
    hf.mono (Metric.ball_subset_ball h1AR.le)
  have hdiff_Q : DifferentiableOn ℂ (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w)
      (Metric.ball (0 : ℂ) (1 / A)) :=
    (differentiableOn_mul_quadratic_second_deriv hf).mono (Metric.ball_subset_ball h1AR.le)
  let cₙ : ℂ := (1 : ℂ) / (2 * (n : ℂ))
  let F : ℂ → ℂ := fun w ↦ cₙ * (w * (w + 2) * iteratedDeriv 2 f w)
  let G : ℂ → ℂ := fun w ↦
    starOperator n f w - f w - w * (w + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f w
  have hdiff_F : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) (1 / A)) := hdiff_Q.const_mul cₙ
  have hdiff_G : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (1 / A)) := by
    have hG_eq : G = fun w ↦ (starOperator n f w - f w) - F w := by
      ext w; dsimp only [G, F, cₙ]; ring
    rw [hG_eq]
    exact (hdiff_star.sub hdiff_f).sub hdiff_F
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 / A) := Metric.closedBall_subset_ball hr_lt hz
  have hmem : Metric.ball (0 : ℂ) (1 / A) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz_ball
  have hcd_star : ContDiffAt ℂ p (starOperator n f) z :=
    (hdiff_star.contDiffOn Metric.isOpen_ball).contDiffAt hmem
  have hcd_f : ContDiffAt ℂ p f z :=
    (hdiff_f.contDiffOn Metric.isOpen_ball).contDiffAt hmem
  have hcd_F : ContDiffAt ℂ p F z :=
    (hdiff_F.contDiffOn Metric.isOpen_ball).contDiffAt hmem
  have hcd_G : ContDiffAt ℂ p G z :=
    (hdiff_G.contDiffOn Metric.isOpen_ball).contDiffAt hmem
  have hdecomp : (fun w ↦ starOperator n f w - f w) = fun w ↦ F w + G w := by
    ext w; dsimp only [F, G, cₙ]; ring
  rw [← iteratedDeriv_fun_sub hcd_star hcd_f, hdecomp, iteratedDeriv_fun_add hcd_F hcd_G]
  congr 1
  exact iteratedDeriv_const_mul_field cₙ (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w)

/-- **Repaired Theorem 3(ii) for all `p : ℕ`**: for $f$ analytic on $\mathbb{D}_R$ ($2 < R$)
with Taylor coefficients $|c_k| \le M A^k / k!$ ($M > 0$, $1/R < A < 1$), if
$1 \le r < r_1 < r_1 + 1 < 1/A$ and $f$ does not agree on $\mathbb{D}_R$ with any polynomial of
degree at most $\max(1, p - 1)$, then there exist constants $0 < c, C$ depending only on $f$,
$R$, $A$, $r$, $r_1$, and $p$ such that
$c / n \le \|[L_n^*(f)]^{(p)} - f^{(p)}\|_r \le C / n$ for all $n > r + 2$. -/
theorem theorem_3_ii {R M A r r₁ : ℝ} {f : ℂ → ℂ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M)
    (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrr₁ : r < r₁) (hr₁A : r₁ + 1 < 1 / A) (p : ℕ)
    (hnot : ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ max 1 (p - 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, r + 2 < (n : ℝ) →
      c / (n : ℝ) ≤
        diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) ∧
        diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) ≤
          C / (n : ℝ) := by
  have hR1 : 1 < R := by linarith
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have hr_pos : 0 < r := by linarith
  have hr₁_ge1 : 1 ≤ r₁ := by linarith
  have hr₁_lt : r₁ < 1 / A := by linarith
  have hr_lt : r < 1 / A := hrr₁.trans hr₁_lt
  have h1AR : 1 / A < R := by
    have hAR : 1 < A * R := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_lt_iff₀ hA_pos]; linarith
  have hrR : r < R := hr_lt.trans h1AR
  have hr₁A_lt : r₁ * A < 1 := (lt_div_iff₀ hA_pos).mp hr₁_lt
  let Q : ℂ → ℂ := fun w ↦ w * (w + 2) * iteratedDeriv 2 f w
  let Dp : ℝ := diskNorm r (iteratedDeriv p Q)
  have hDp_pos : 0 < Dp := diskNorm_iteratedDeriv_mul_second_deriv_pos hR hr_pos hrR hf hnot
  let cauchyFac : ℝ := (p.factorial : ℝ) * r₁ / (r₁ - r) ^ (p + 1)
  have hcauchyFac_pos : 0 < cauchyFac := by
    have hpf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hr₁_pos : 0 < r₁ := by linarith
    have hsub_pos : 0 < r₁ - r := sub_pos.mpr hrr₁
    positivity
  let Kp : ℝ := cauchyFac * voronovskajaConst r₁ A M
  have hasymp : ∀ {n : ℕ}, 4 ≤ n → Dp / (2 * (n : ℝ)) - Kp / (n : ℝ) ^ 2 ≤
      diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) := by
    intro n hn4
    let g : ℂ → ℂ := fun w ↦
      starOperator n f w - f w - w * (w + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f w
    let Fp : ℂ → ℂ := fun z ↦ (1 : ℂ) / (2 * (n : ℂ)) * iteratedDeriv p Q z
    have hdiff_star : DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) (1 / A)) :=
      differentiableOn_starOperator hA_pos hA.2 hc hn4
    have hdiff_f : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (1 / A)) :=
      hf.mono (Metric.ball_subset_ball h1AR.le)
    have hdiff_Q : DifferentiableOn ℂ Q (Metric.ball (0 : ℂ) (1 / A)) :=
      (differentiableOn_mul_quadratic_second_deriv hf).mono (Metric.ball_subset_ball h1AR.le)
    have hdiff_g : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (1 / A)) := by
      have hg_eq : g = fun w ↦ (starOperator n f w - f w) -
          (1 : ℂ) / (2 * (n : ℂ)) * Q w := by
        ext w; dsimp only [g, Q]; ring
      rw [hg_eq]
      exact (hdiff_star.sub hdiff_f).sub (hdiff_Q.const_mul _)
    have hsub_ball : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (1 / A) :=
      Metric.closedBall_subset_ball hr_lt
    have hcont_sub : ContinuousOn
        (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z)
        (Metric.closedBall (0 : ℂ) r) :=
      ((differentiableOn_iteratedDeriv_openBall hdiff_star p).sub
        (differentiableOn_iteratedDeriv_openBall hdiff_f p)).continuousOn.mono hsub_ball
    have hcont_Fp : ContinuousOn Fp (Metric.closedBall (0 : ℂ) r) :=
      ((differentiableOn_iteratedDeriv_openBall hdiff_Q p).const_mul _).continuousOn.mono
        hsub_ball
    have hcont_gp : ContinuousOn (iteratedDeriv p g) (Metric.closedBall (0 : ℂ) r) :=
      (differentiableOn_iteratedDeriv_openBall hdiff_g p).continuousOn.mono hsub_ball
    have hcongr_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        Fp z + iteratedDeriv p g z =
          iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z := fun z hz ↦
      (iteratedDeriv_starOperator_sub_eq hR1 hf hA hc hr_lt hn4 p hz).symm
    have hcongr_norm :
        diskNorm r (fun z ↦ Fp z + iteratedDeriv p g z) =
          diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) :=
      diskNorm_congr_closedBall (hcont_Fp.add hcont_gp) hcont_sub hcongr_eq
    have hrev := diskNorm_sub_ge_sub_diskNorm hcont_Fp hcont_gp
    rw [hcongr_norm] at hrev
    have hFp_norm : diskNorm r Fp = Dp / (2 * (n : ℝ)) := by
      dsimp only [Fp, Dp]
      rw [diskNorm_const_mul, norm_one_div_two_mul_natCast n]
      ring
    have hcauchy_g : diskNorm r (iteratedDeriv p g) ≤ cauchyFac * diskNorm r₁ g :=
      diskNorm_iteratedDeriv_le p hr_pos.le hrr₁ hr₁_lt hdiff_g
    have hg_r1 : diskNorm r₁ g ≤ voronovskajaConst r₁ A M / (n : ℝ) ^ 2 :=
      diskNorm_voronovskaja_le hR hf hM hA hc hr₁_ge1 hr₁A hn4
    have hgp_le : diskNorm r (iteratedDeriv p g) ≤ Kp / (n : ℝ) ^ 2 := by
      calc diskNorm r (iteratedDeriv p g)
        _ ≤ cauchyFac * diskNorm r₁ g := hcauchy_g
        _ ≤ cauchyFac * (voronovskajaConst r₁ A M / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hg_r1 hcauchyFac_pos.le
        _ = Kp / (n : ℝ) ^ 2 := by dsimp only [Kp]; ring
    linarith
  have hpos : ∀ {n : ℕ}, 4 ≤ n →
      0 < diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) :=
    fun hn4 ↦ diskNorm_iteratedDeriv_starOperator_sub_pos hR1 hf hM hA hc hr hr_lt hn4 p hnot
  obtain ⟨c, hc_pos, hc_lb⟩ := exists_lower_const_of_asymp hr hDp_pos hpos hasymp
  let C : ℝ := (p.factorial : ℝ) * r₁ * upperBoundConst r₁ A M / (r₁ - r) ^ (p + 1)
  have hC_pos : 0 < C := by
    have hpf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hr₁_pos : 0 < r₁ := by linarith
    have hsub_pos : 0 < r₁ - r := sub_pos.mpr hrr₁
    have hU_pos : 0 < upperBoundConst r₁ A M :=
      upperBoundConst_pos hM hr₁_ge1 hA_pos hr₁A_lt
    positivity
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨hc_lb hn, diskNorm_le_of_forall_mem (div_nonneg hC_pos.le hn_pos.le) fun z hz ↦ ?_⟩
  have h1ii := theorem_1_ii hR1 hf hM hA hc hr hrr₁ hr₁_lt hn p hz
  calc ‖iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z‖
    _ ≤ (p.factorial : ℝ) * r₁ * upperBoundConst r₁ A M / ((n : ℝ) * (r₁ - r) ^ (p + 1)) :=
        h1ii
    _ = C / (n : ℝ) := by
        dsimp only [C]
        rw [div_div, mul_comm ((r₁ - r) ^ (p + 1)) (n : ℝ)]

/-- **Theorem 3(ii) for $p \ge 2$**: verbatim statement of Gal–Gupta Theorem 3(ii) when
$2 \le p$, assuming $f$ does not agree on $\mathbb{D}_R$ with any polynomial of degree at most
$p - 1$. -/
theorem theorem_3_ii_ge_two {R M A r r₁ : ℝ} {f : ℂ → ℂ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M)
    (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrr₁ : r < r₁) (hr₁A : r₁ + 1 < 1 / A) {p : ℕ} (hp : 2 ≤ p)
    (hnot : ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ p - 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, r + 2 < (n : ℝ) →
      c / (n : ℝ) ≤
        diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) ∧
        diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) ≤
          C / (n : ℝ) := by
  have hmax : max 1 (p - 1) = p - 1 := Nat.max_eq_right (by omega)
  exact theorem_3_ii hR hf hM hA hc hr hrr₁ hr₁A p (by simpa only [hmax] using hnot)

/-! ### Simultaneous Non-Vacuity Check on `z ↦ Complex.exp (z / 4)` -/

private lemma iteratedDeriv_complex_exp (k : ℕ) :
    iteratedDeriv k Complex.exp = Complex.exp := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact Complex.deriv_exp

private lemma taylorCoeff_exp_div_four (k : ℕ) :
    taylorCoeff (fun z ↦ Complex.exp (z / 4)) k = (k.factorial : ℂ)⁻¹ * (1 / 4 : ℂ) ^ k := by
  have hfun : (fun z : ℂ ↦ Complex.exp (z / 4)) =
      fun z : ℂ ↦ Complex.exp ((1 / 4 : ℂ) * z) := by
    ext z; ring_nf
  have hcd : ContDiff ℂ k Complex.exp :=
    contDiffOn_univ.mp (Complex.differentiable_exp.differentiableOn.contDiffOn isOpen_univ)
  rw [taylorCoeff_def, hfun, iteratedDeriv_comp_const_mul hcd (1 / 4 : ℂ),
    iteratedDeriv_complex_exp]
  simp only [mul_zero, Complex.exp_zero, mul_one]

private lemma not_poly_exp_div_four {R : ℝ} (hR : 0 < R) (d : ℕ) :
    ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (z / 4) = P.eval z := by
  rintro ⟨P, hdeg, heq⟩
  set f : ℂ → ℂ := fun z ↦ Complex.exp (z / 4)
  have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ P.eval z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
    exact heq z hz
  have htaylor_eq : taylorCoeff f (d + 1) = taylorCoeff (fun z ↦ P.eval z) (d + 1) := by
    simp only [taylorCoeff_def, hev.iteratedDeriv_eq (d + 1)]
  have hpoly_deriv : ∀ m : ℕ,
      iteratedDeriv m (fun z ↦ P.eval z) = fun z ↦ (derivative^[m] P).eval z := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      ext z; exact ((derivative^[m] P).hasDerivAt z).deriv
  have hrhs : taylorCoeff (fun z ↦ P.eval z) (d + 1) = 0 := by
    rw [taylorCoeff_def, hpoly_deriv (d + 1), Polynomial.iterate_derivative_eq_zero (by omega)]
    simp
  have hlhs : taylorCoeff f (d + 1) ≠ 0 := by
    rw [taylorCoeff_exp_div_four]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (pow_ne_zero _ (by norm_num))
  exact hlhs (htaylor_eq.trans hrhs)

/-- **Simultaneous non-vacuity check**: all hypotheses (and conclusions) of `theorem_1_i`,
`theorem_1_ii`, `theorem_2`, `theorem_3_i`, `theorem_3_ii`, and `theorem_3_ii_ge_two` hold
simultaneously on the non-polynomial entire function $f(z) = \exp(z / 4)$ with $R = 6$,
$A = 1/4$, $M = 1$, $r = 1$, and $r_1 = 3/2$. -/
theorem theorem_3_nonvacuity_exp_half :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z / 4)
    let R : ℝ := 6
    let A : ℝ := 1 / 4
    let M : ℝ := 1
    let r : ℝ := 1
    let r₁ : ℝ := 3 / 2
    2 < R ∧ DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) ∧ 0 < M ∧ A ∈ Set.Ioo (1 / R) 1 ∧
      (∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ)) ∧
      1 ≤ r ∧ r < r₁ ∧ r₁ + 1 < 1 / A ∧
      (∀ d : ℕ, ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧
        ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) ∧
      (∀ {n : ℕ} {z : ℂ}, r + 2 < (n : ℝ) → z ∈ Metric.closedBall (0 : ℂ) r →
        Summable (fun k : ℕ ↦ taylorCoeff f k * (momentPoly n k).eval z) ∧
          ‖starOperator n f z - f z‖ ≤ upperBoundConst r A M / (n : ℝ)) ∧
      (∀ (p : ℕ) {n : ℕ} {z : ℂ}, r + 2 < (n : ℝ) → z ∈ Metric.closedBall (0 : ℂ) r →
        ‖iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z‖ ≤
          (p.factorial : ℝ) * r₁ * upperBoundConst r₁ A M / ((n : ℝ) * (r₁ - r) ^ (p + 1))) ∧
      (∀ {n : ℕ} {z : ℂ}, r + 2 < (n : ℝ) → z ∈ Metric.closedBall (0 : ℂ) r →
        ‖starOperator n f z - f z - z * (z + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f z‖ ≤
          voronovskajaConst r A M / (n : ℝ) ^ 2) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, r + 2 < (n : ℝ) →
        c / (n : ℝ) ≤ diskNorm r (fun z ↦ starOperator n f z - f z) ∧
          diskNorm r (fun z ↦ starOperator n f z - f z) ≤ C / (n : ℝ)) ∧
      (∀ p : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, r + 2 < (n : ℝ) →
        c / (n : ℝ) ≤
          diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) ∧
          diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) ≤
            C / (n : ℝ)) := by
  intro f R A M r r₁
  have hR : 2 < R := by norm_num [R]
  have hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) :=
    (Complex.differentiable_exp.comp (differentiable_id.div_const 4)).differentiableOn
  have hM : 0 < M := by norm_num [M]
  have hA : A ∈ Set.Ioo (1 / R) 1 := by norm_num [A, R]
  have hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ) := fun k ↦ by
    rw [taylorCoeff_exp_div_four, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hnorm4 : ‖(1 / 4 : ℂ)‖ = A := by norm_num [A]
    rw [hnorm4]
    exact le_of_eq (by simp [M, div_eq_inv_mul])
  have hr : 1 ≤ r := by norm_num [r]
  have hrr₁ : r < r₁ := by norm_num [r, r₁]
  have hr₁A : r₁ + 1 < 1 / A := by norm_num [r₁, A]
  have hnot : ∀ d : ℕ, ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z := fun d ↦
    not_poly_exp_div_four (by norm_num [R]) d
  refine ⟨hR, hf, hM, hA, hc, hr, hrr₁, hr₁A, hnot, ?_, ?_, ?_, ?_, ?_⟩
  · intro n z hn hz
    exact theorem_1_i (by linarith) hf hM hA hc hr (by linarith) hn hz
  · intro p n z hn hz
    exact theorem_1_ii (by linarith) hf hM hA hc hr hrr₁ (by linarith) hn p hz
  · intro n z hn hz
    exact theorem_2 hR hf hM hA hc hr (by linarith) hn hz
  · exact theorem_3_i hR hf hM hA hc hr (by linarith) (hnot 1)
  · intro p
    by_cases hp : 2 ≤ p
    · exact theorem_3_ii_ge_two hR hf hM hA hc hr hrr₁ hr₁A hp (hnot (p - 1))
    · exact theorem_3_ii hR hf hM hA hc hr hrr₁ hr₁A p (hnot (max 1 (p - 1)))

end Papers.arxiv_1506_07010
