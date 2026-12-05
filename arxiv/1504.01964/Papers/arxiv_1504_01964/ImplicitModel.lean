module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Roberts, "A Robust Approximation to a
   Lambert-Type Function", arXiv:1504.01964v1, https://arxiv.org/abs/1504.01964. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.PrincipalLambertW
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Implicit Diode/Solar-Cell Equations and the Log-Lambert-W Transformation

Formalizes the implicit-to-explicit solution of the diode/solar-cell model equation
$a e^{b U} + b U = V$, the real-branch classification of $y e^y = x$, and the transformed
Lambert-type function $g(x) = \log(W_0(e^x))$ as the unique real solution of $y + e^y = x$,
including its bijective composition structure $g = \log \circ W_0 \circ \exp$, special values, and
real analyticity in all arguments and model parameters.

## Main declarations

* `Papers.arxiv_1504_01964.logLambertWExp`: the function $g(x) = \log(W_0(e^x))$.
* `Papers.arxiv_1504_01964.solarExplicit`: explicit solution
  $U = \frac{1}{b}\log\bigl(\frac{1}{a} W_0(a e^V)\bigr)$.
* `Papers.arxiv_1504_01964.bijOn_exp_Ioi`,
  `Papers.arxiv_1504_01964.bijOn_lambertW_Ioi`,
  `Papers.arxiv_1504_01964.bijOn_log_Ioi`,
  `Papers.arxiv_1504_01964.bijective_logLambertWExp`:
  bijective composition $g = h^{-1} \circ W_0 \circ h$ on $\mathbb{R}$.
* `Papers.arxiv_1504_01964.logLambertWExp_add_exp`,
  `Papers.arxiv_1504_01964.logLambertWExp_add_exp_self`,
  `Papers.arxiv_1504_01964.logLambertWExp_eq_iff`,
  `Papers.arxiv_1504_01964.existsUnique_add_exp_eq`: exact equivalence with $y + e^y = x$.
* `Papers.arxiv_1504_01964.solarExplicit_eq_iff`,
  `Papers.arxiv_1504_01964.solarExplicit_eq_logLambertWExp`: implicit-explicit equivalence and
  coordinate change $b U + \log a = g(V + \log a)$.
* `Papers.arxiv_1504_01964.lambertW_real_branches_classification`: real solutions of
  $y e^y = x$ across $x < -e^{-1}$, $x = -e^{-1}$, $-e^{-1} < x < 0$, and $x > 0$.
* `Papers.arxiv_1504_01964.analyticOnNhd_logLambertWExp`,
  `Papers.arxiv_1504_01964.contDiff_logLambertWExp`,
  `Papers.arxiv_1504_01964.analyticAt_solarExplicit_uncurry`,
  `Papers.arxiv_1504_01964.contDiff_solarExplicit`: real analyticity and $C^\infty$-smoothness.

## Source correspondence

* `robust-lamw-approx.tex` (`arXiv:1504.01964v1`):
  - Abstract & Section 1, Eq. (3) (`\label{eqlwefcn}`): `logLambertWExp`.
  - Section 1, Eqs. (1)–(2) (`\label{eqimplicit}`, `\label{eqexplicit}`): `solarExplicit`,
    `solarExplicit_eq_iff`, `solarExplicit_eq_logLambertWExp`, `analyticAt_solarExplicit_uncurry`,
    `contDiff_solarExplicit`.
  - Section 1, Figure 1 (`\label{fig-lamw-graph}`): `lambertW_real_branches_classification`.
  - Section 2, Eqs. (4)–(5) (`\label{eqyey}`, `\label{eqwew}`): `bijOn_exp_Ioi`,
    `bijOn_lambertW_Ioi`, `bijOn_log_Ioi`, `bijective_logLambertWExp`, `logLambertWExp_add_exp`,
    `logLambertWExp_add_exp_self`, `logLambertWExp_eq_iff`, `existsUnique_add_exp_eq`,
    `mul_exp_eq_iff_add_exp_eq`, `logLambertWExp_one`, `analyticOnNhd_logLambertWExp`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_1504_01964

/-! ### Core definitions and definitional API -/

/-- The Lambert-type function $g(x) = \log(W_0(\exp(x)))$ on $\mathbb{R}$, where $W_0$ denotes
the principal branch of the real Lambert $W$ function. -/
def logLambertWExp (x : ℝ) : ℝ :=
  Real.log (PaperLib.Real.lambertW0 (Real.exp x))

/-- Definitional unfolding of `logLambertWExp`. -/
theorem logLambertWExp_def (x : ℝ) :
    logLambertWExp x = Real.log (PaperLib.Real.lambertW0 (Real.exp x)) := by
  rfl

/-- Explicit solution formula $U = \frac{1}{b} \log\bigl(\frac{1}{a} W_0(a e^V)\bigr)$ for the
implicit equation $a e^{b U} + b U = V$. -/
def solarExplicit (a b V : ℝ) : ℝ :=
  (1 / b) * Real.log ((1 / a) * PaperLib.Real.lambertW0 (a * Real.exp V))

/-- Definitional unfolding of `solarExplicit`. -/
theorem solarExplicit_def (a b V : ℝ) :
    solarExplicit a b V =
      (1 / b) * Real.log ((1 / a) * PaperLib.Real.lambertW0 (a * Real.exp V)) := by
  rfl

/-! ### Bijective composition structure and defining equation `y + exp y = x` -/

/-- The exponential map restricts to a bijection from $\mathbb{R}$ onto $(0, \infty)$. -/
theorem bijOn_exp_Ioi : BijOn Real.exp univ (Ioi (0 : ℝ)) := by
  refine ⟨fun x _ ↦ Real.exp_pos x, fun x _ y _ h ↦ Real.exp_injective h, fun u hu ↦ ?_⟩
  exact ⟨Real.log u, mem_univ _, Real.exp_log hu⟩

/-- The principal Lambert $W$ branch restricts to a bijection from $(0, \infty)$ onto
$(0, \infty)$. -/
theorem bijOn_lambertW_Ioi : BijOn PaperLib.Real.lambertW0 (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := by
  refine ⟨fun u hu ↦ PaperLib.Real.lambertW0_pos hu, ?_, fun w hw ↦ ?_⟩
  · intro u hu v hv h
    have hu' : -Real.exp (-1) ≤ u := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hu.le
    have hv' : -Real.exp (-1) ≤ v := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hv.le
    rw [← PaperLib.Real.lambertW0_mul_exp hu', ← PaperLib.Real.lambertW0_mul_exp hv', h]
  · refine ⟨w * Real.exp w, mul_pos hw (Real.exp_pos w), ?_⟩
    exact PaperLib.Real.lambertW0_self_mul_exp (by linarith [mem_Ioi.mp hw])

/-- The natural logarithm restricts to a bijection from $(0, \infty)$ onto $\mathbb{R}$. -/
theorem bijOn_log_Ioi : BijOn Real.log (Ioi (0 : ℝ)) univ := by
  refine ⟨fun _ _ ↦ mem_univ _, fun u hu v hv h ↦ ?_, fun y _ ↦ ?_⟩
  · rw [← Real.exp_log hu, ← Real.exp_log hv, h]
  · exact ⟨Real.exp y, Real.exp_pos y, Real.log_exp y⟩

/-- Exponentiating `logLambertWExp x` recovers $W_0(e^x)$: $e^{g(x)} = W_0(e^x)$. -/
@[simp, grind =]
theorem exp_logLambertWExp (x : ℝ) :
    Real.exp (logLambertWExp x) = PaperLib.Real.lambertW0 (Real.exp x) :=
  Real.exp_log (PaperLib.Real.lambertW0_pos (Real.exp_pos x))

/-- Defining implicit equation $g(x) + e^{g(x)} = x$ for every $x \in \mathbb{R}$. -/
@[grind =]
theorem logLambertWExp_add_exp (x : ℝ) :
    logLambertWExp x + Real.exp (logLambertWExp x) = x := by
  have hWpos : 0 < PaperLib.Real.lambertW0 (Real.exp x) :=
    PaperLib.Real.lambertW0_pos (Real.exp_pos x)
  have hge : -Real.exp (-1) ≤ Real.exp x :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos x).le
  have hmul :
      PaperLib.Real.lambertW0 (Real.exp x) * Real.exp (PaperLib.Real.lambertW0 (Real.exp x)) =
        Real.exp x :=
    PaperLib.Real.lambertW0_mul_exp hge
  have hlog :
      Real.log (PaperLib.Real.lambertW0 (Real.exp x) *
          Real.exp (PaperLib.Real.lambertW0 (Real.exp x))) =
        Real.log (Real.exp x) := congrArg Real.log hmul
  rw [Real.log_mul hWpos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hlog
  rw [logLambertWExp_def, Real.exp_log hWpos]
  exact hlog

/-- Left inverse property: $g(y + e^y) = y$ for every $y \in \mathbb{R}$. -/
@[simp, grind =]
theorem logLambertWExp_add_exp_self (y : ℝ) : logLambertWExp (y + Real.exp y) = y := by
  have hW : PaperLib.Real.lambertW0 (Real.exp (y + Real.exp y)) = Real.exp y := by
    rw [Real.exp_add]
    exact PaperLib.Real.lambertW0_self_mul_exp (by linarith [Real.exp_pos y])
  rw [logLambertWExp_def, hW, Real.log_exp]

/-- Equivalence characterizing `logLambertWExp`: $g(x) = y \iff y + e^y = x$. -/
theorem logLambertWExp_eq_iff (x y : ℝ) : logLambertWExp x = y ↔ y + Real.exp y = x := by
  constructor
  · rintro rfl
    exact logLambertWExp_add_exp x
  · rintro rfl
    exact logLambertWExp_add_exp_self y

/-- Existence and uniqueness of the real solution to $y + e^y = x$. -/
theorem existsUnique_add_exp_eq (x : ℝ) : ∃! y : ℝ, y + Real.exp y = x :=
  ⟨logLambertWExp x, logLambertWExp_add_exp x,
    fun y hy ↦ ((logLambertWExp_eq_iff x y).mpr hy).symm⟩

/-- The map $g = \log \circ W_0 \circ \exp \colon \mathbb{R} \to \mathbb{R}$ is a bijection with
inverse $y \mapsto y + e^y$. -/
theorem bijective_logLambertWExp : Function.Bijective logLambertWExp := by
  have hcomp : logLambertWExp = Real.log ∘ PaperLib.Real.lambertW0 ∘ Real.exp := rfl
  rw [hcomp, ← bijOn_univ]
  exact bijOn_log_Ioi.comp (bijOn_lambertW_Ioi.comp bijOn_exp_Ioi)

/-- Coordinate change equivalence between $w e^w = z$ (with $w = e^y$, $z = e^x$) and
$y + e^y = x$. -/
theorem mul_exp_eq_iff_add_exp_eq (x y : ℝ) :
    Real.exp y * Real.exp (Real.exp y) = Real.exp x ↔ y + Real.exp y = x := by
  rw [← Real.exp_add]
  exact Real.exp_injective.eq_iff

/-! ### Special values -/

/-- Special value $g(1) = 0$. -/
@[simp, grind =]
theorem logLambertWExp_one : logLambertWExp 1 = 0 :=
  (logLambertWExp_eq_iff 1 0).mpr (by simp)

/-- Special value $g(1 + e) = 1$. -/
@[grind =]
theorem logLambertWExp_one_add_exp_one : logLambertWExp (1 + Real.exp 1) = 1 :=
  logLambertWExp_add_exp_self 1

/-- Special value $g(e^{-1} - 1) = -1$. -/
@[simp, grind =]
theorem logLambertWExp_exp_neg_one_sub_one : logLambertWExp (Real.exp (-1) - 1) = -1 := by
  rw [show Real.exp (-1) - 1 = (-1 : ℝ) + Real.exp (-1) by ring]
  exact logLambertWExp_add_exp_self (-1)

/-! ### Diode / solar-cell implicit-explicit equivalence and real Lambert-W branches -/

/-- Coordinate-change identity expressing `solarExplicit a b V` in terms of `logLambertWExp`:
for $a > 0$ and $b > 0$, $U = \frac{1}{b} (g(V + \log a) - \log a)$. -/
theorem solarExplicit_eq_logLambertWExp {a b : ℝ} (ha : 0 < a) (V : ℝ) :
    solarExplicit a b V = (logLambertWExp (V + Real.log a) - Real.log a) / b := by
  have harg : a * Real.exp V = Real.exp (V + Real.log a) := by
    rw [Real.exp_add, Real.exp_log ha, mul_comm]
  have hWpos : 0 < PaperLib.Real.lambertW0 (Real.exp (V + Real.log a)) :=
    PaperLib.Real.lambertW0_pos (Real.exp_pos _)
  rw [solarExplicit_def, harg, Real.log_mul (one_div_pos.mpr ha).ne' hWpos.ne',
    Real.log_div one_ne_zero ha.ne', Real.log_one, zero_sub, ← logLambertWExp_def]
  ring

/-- Exact equivalence between the implicit equation $a e^{b U} + b U = V$ and the explicit
Lambert-$W$ formula $U = \frac{1}{b} \log\bigl(\frac{1}{a} W_0(a e^V)\bigr)$ for positive
model parameters $a, b > 0$. -/
theorem solarExplicit_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (U V : ℝ) :
    a * Real.exp (b * U) + b * U = V ↔ U = solarExplicit a b V := by
  rw [solarExplicit_eq_logLambertWExp ha V]
  have heq : a * Real.exp (b * U) + b * U = V ↔
      (b * U + Real.log a) + Real.exp (b * U + Real.log a) = V + Real.log a := by
    rw [Real.exp_add, Real.exp_log ha, mul_comm (Real.exp (b * U)) a]
    constructor <;> intro h <;> linarith
  have hsol : U = (logLambertWExp (V + Real.log a) - Real.log a) / b ↔
      logLambertWExp (V + Real.log a) = b * U + Real.log a := by
    constructor <;> intro h
    · rw [h]
      field_simp [hb.ne']
      ring
    · rw [h]
      field_simp [hb.ne']
      ring
  rw [heq, hsol, logLambertWExp_eq_iff]

/-- The lower real branch $W_{-1}(x)$ of the Lambert $W$ function, defined as the inverse of
$y \mapsto y e^y$ on $(-\infty, -1)$. -/
def lambertWNeg (x : ℝ) : ℝ :=
  Function.invFunOn (fun y : ℝ ↦ y * Real.exp y) (Iio (-1)) x

private lemma hasDerivAt_mul_exp (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((1 + y) * Real.exp y) y := by
  simpa [Pi.mul_def] using
    ((hasDerivAt_id y).mul (Real.hasDerivAt_exp y)).congr_deriv (by simp; ring)

private lemma strictMonoOn_mul_exp_Ici :
    StrictMonoOn (fun y : ℝ ↦ y * Real.exp y) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1))
    (continuous_id.mul Real.continuous_exp).continuousOn fun y hy ↦ ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_mul_exp y).deriv]
  exact mul_pos (by linarith [mem_Ioi.mp hy]) (Real.exp_pos y)

private lemma strictAntiOn_mul_exp_Iic :
    StrictAntiOn (fun y : ℝ ↦ y * Real.exp y) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1))
    (continuous_id.mul Real.continuous_exp).continuousOn fun y hy ↦ ?_
  rw [interior_Iic] at hy
  rw [(hasDerivAt_mul_exp y).deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hy]) (Real.exp_pos y)

private lemma neg_exp_neg_one_le_mul_exp (y : ℝ) : -Real.exp (-1) ≤ y * Real.exp y := by
  rcases le_total y (-1) with hy | hy
  · have h := strictAntiOn_mul_exp_Iic.antitoneOn hy (mem_Iic.mpr le_rfl) hy
    simpa using h
  · have h := strictMonoOn_mul_exp_Ici.monotoneOn (mem_Ici.mpr le_rfl) hy hy
    simpa using h

private lemma exists_mul_exp_eq_of_neg_exp_neg_one_lt {x : ℝ}
    (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) :
    ∃ y ∈ Iio (-1 : ℝ), y * Real.exp y = x := by
  set t : ℝ := max 2 (5 / (-x))
  have hnegx : 0 < -x := by linarith
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht5 : 5 / (-x) ≤ t := le_max_right _ _
  have htpos : 0 < t := by linarith
  have hexp_half : 1 + t / 2 ≤ Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have hexp_ge : t ^ 2 / 4 ≤ Real.exp t := by
    have hsq : (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := by nlinarith
    have hexp_sq : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
      rw [sq, ← Real.exp_add]
      ring_nf
    linarith
  have hmul_le : t * Real.exp (-t) ≤ 4 / t := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos t) htpos]
    nlinarith
  have hfour_lt : 4 / t < -x := by
    have h1 : 4 / t ≤ 4 / (5 / (-x)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) ht5
    have h2 : 4 / (5 / (-x)) = 4 * (-x) / 5 := by field_simp
    linarith
  have hy₀_gt : x < (-t) * Real.exp (-t) := by linarith
  have hy₀_le : -t ≤ -1 := by linarith
  have hmem : x ∈ Icc ((-1 : ℝ) * Real.exp (-1)) ((-t) * Real.exp (-t)) :=
    ⟨by linarith, hy₀_gt.le⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hy₀_le
    (continuous_id.mul Real.continuous_exp).continuousOn hmem
  have hy_ne : y ≠ -1 := by
    rintro rfl
    simp only [Pi.mul_apply, id_eq, neg_one_mul] at hy_eq
    linarith
  exact ⟨y, lt_of_le_of_ne hy_mem.2 hy_ne, hy_eq⟩

/-- Real-branch classification of $y e^y = x$ across the four regimes $x < -e^{-1}$,
$x = -e^{-1}$, $-e^{-1} < x < 0$, and $x \ge 0$ (principal branch $y \ge -1$ vs lower branch
$y < -1$). -/
theorem lambertW_real_branches_classification (x : ℝ) :
    (x < -Real.exp (-1) → ¬ ∃ y : ℝ, y * Real.exp y = x) ∧
    (x = -Real.exp (-1) → ∀ y : ℝ, y * Real.exp y = x ↔ y = -1) ∧
    (-Real.exp (-1) < x → x < 0 →
      lambertWNeg x < -1 ∧ -1 < PaperLib.Real.lambertW0 x ∧
      ∀ y : ℝ, y * Real.exp y = x ↔
        y = PaperLib.Real.lambertW0 x ∨ y = lambertWNeg x) ∧
    (0 < x → 0 < PaperLib.Real.lambertW0 x ∧
      ∀ y : ℝ, y * Real.exp y = x ↔ y = PaperLib.Real.lambertW0 x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro hx ⟨y, rfl⟩
    linarith [neg_exp_neg_one_le_mul_exp y]
  · rintro rfl y
    constructor
    · intro h
      rcases lt_trichotomy y (-1) with hlt | rfl | hgt
      · have h1 := strictAntiOn_mul_exp_Iic (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
        simp only [neg_one_mul] at h1
        linarith
      · rfl
      · have h1 := strictMonoOn_mul_exp_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
        simp only [neg_one_mul] at h1
        linarith
    · rintro rfl
      ring
  · intro hx1 hx2
    have hx_mem : x ∈ (fun y : ℝ ↦ y * Real.exp y) '' Iio (-1) := by
      obtain ⟨y, hy_mem, hy_eq⟩ := exists_mul_exp_eq_of_neg_exp_neg_one_lt hx1 hx2
      exact ⟨y, hy_mem, hy_eq⟩
    have hneg_lt : lambertWNeg x < -1 := Function.invFunOn_mem hx_mem
    have hneg_eq : lambertWNeg x * Real.exp (lambertWNeg x) = x := Function.invFunOn_eq hx_mem
    have h0_mem : x ∈ Icc ((-1 : ℝ) * Real.exp (-1)) ((0 : ℝ) * Real.exp 0) :=
      ⟨by linarith, by simpa using hx2.le⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
      (continuous_id.mul Real.continuous_exp).continuousOn h0_mem
    have hw_lam : PaperLib.Real.lambertW0 x = w := by
      rw [← hw_eq]
      exact PaperLib.Real.lambertW0_self_mul_exp hw_mem.1
    have hw_ne : w ≠ -1 := by
      rintro rfl
      simp only [Pi.mul_apply, id_eq, neg_one_mul] at hw_eq
      linarith
    have hpos_gt : -1 < PaperLib.Real.lambertW0 x := by
      rw [hw_lam]
      exact lt_of_le_of_ne hw_mem.1 hw_ne.symm
    refine ⟨hneg_lt, hpos_gt, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
    · have hy_ne : y ≠ -1 := by
        rintro rfl
        linarith
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · right
        exact strictAntiOn_mul_exp_Iic.injOn hlt.le hneg_lt.le (hy.trans hneg_eq.symm)
      · left
        have hw_mul : PaperLib.Real.lambertW0 x * Real.exp (PaperLib.Real.lambertW0 x) = x :=
          PaperLib.Real.lambertW0_mul_exp hx1.le
        exact strictMonoOn_mul_exp_Ici.injOn hgt.le hpos_gt.le (hy.trans hw_mul.symm)
    · rintro (rfl | rfl)
      · exact PaperLib.Real.lambertW0_mul_exp hx1.le
      · exact hneg_eq
  · intro hx
    have hWpos : 0 < PaperLib.Real.lambertW0 x := PaperLib.Real.lambertW0_pos hx
    have hge : -Real.exp (-1) ≤ x :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hx.le
    refine ⟨hWpos, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
    · have hy_pos : 0 < y := by
        by_contra hy_le
        push Not at hy_le
        have hmul : y * Real.exp y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy_le (Real.exp_pos y).le
        linarith
      have hw_mul : PaperLib.Real.lambertW0 x * Real.exp (PaperLib.Real.lambertW0 x) = x :=
        PaperLib.Real.lambertW0_mul_exp hge
      exact strictMonoOn_mul_exp_Ici.injOn (mem_Ici.mpr (by linarith))
        (mem_Ici.mpr (by linarith)) (hy.trans hw_mul.symm)
    · rintro rfl
      exact PaperLib.Real.lambertW0_mul_exp hge

/-! ### Real analyticity and smoothness -/

private def addExp (y : ℝ) : ℝ := y + Real.exp y

private lemma hasDerivAt_addExp (y : ℝ) : HasDerivAt addExp (1 + Real.exp y) y :=
  (hasDerivAt_id y).add (Real.hasDerivAt_exp y)

private lemma deriv_addExp_ne_zero (y : ℝ) : deriv addExp y ≠ 0 := by
  rw [(hasDerivAt_addExp y).deriv]
  linarith [Real.exp_pos y]

private lemma analyticAt_addExp (y : ℝ) : AnalyticAt ℝ addExp y :=
  analyticAt_id.add analyticAt_rexp

private lemma strictMono_addExp : StrictMono addExp :=
  fun _ _ h ↦ add_lt_add h (Real.exp_lt_exp.mpr h)

/-- `logLambertWExp` is real analytic at every $x \in \mathbb{R}$. -/
theorem analyticAt_logLambertWExp (x : ℝ) : AnalyticAt ℝ logLambertWExp x := by
  set y : ℝ := logLambertWExp x
  have hf : AnalyticAt ℝ addExp y := analyticAt_addExp y
  have hf' : deriv addExp y ≠ 0 := deriv_addExp_ne_zero y
  have hloc := hf.analyticAt_localInverse hf'
  have hadd : addExp y = x := logLambertWExp_add_exp x
  rw [hadd] at hloc
  have hright : ∀ᶠ z in 𝓝 x,
      addExp ((hf.hasStrictDerivAt.localInverse addExp (deriv addExp y) y hf') z) = z := by
    have h := hf.hasStrictDerivAt.eventually_right_inverse (f' := deriv addExp y) (a := y) hf'
    simpa [hadd] using h
  refine hloc.congr ?_
  filter_upwards [hright] with z hz
  exact strictMono_addExp.injective (hz.trans (logLambertWExp_add_exp z).symm)

/-- `logLambertWExp` is real analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_logLambertWExp : AnalyticOnNhd ℝ logLambertWExp univ :=
  fun x _ ↦ analyticAt_logLambertWExp x

/-- `logLambertWExp` is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_logLambertWExp : ContDiff ℝ ∞ logLambertWExp :=
  analyticOnNhd_logLambertWExp.contDiff

/-- Continuity of `logLambertWExp` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_logLambertWExp : Continuous logLambertWExp :=
  contDiff_logLambertWExp.continuous

/-- Joint real analyticity of the explicit solar-cell formula $U(a, b, V)$ with respect to the
argument $V$ and positive model parameters $(a, b) \in (0, \infty)^2$. -/
theorem analyticAt_solarExplicit_uncurry {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ solarExplicit p.1 p.2.1 p.2.2) (a, b, V) := by
  have hcongr : (fun p : ℝ × ℝ × ℝ ↦ solarExplicit p.1 p.2.1 p.2.2) =ᶠ[𝓝 (a, b, V)]
      fun p : ℝ × ℝ × ℝ ↦ (logLambertWExp (p.2.2 + Real.log p.1) - Real.log p.1) / p.2.1 := by
    have hmem : {p : ℝ × ℝ × ℝ | 0 < p.1} ∈ 𝓝 (a, b, V) :=
      (isOpen_Ioi.preimage continuous_fst).mem_nhds ha
    filter_upwards [hmem] with p hp
    exact solarExplicit_eq_logLambertWExp hp p.2.2
  have hp1 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) (a, b, V) := analyticAt_fst
  have hp21 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (a, b, V) :=
    analyticAt_fst.comp analyticAt_snd
  have hp22 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (a, b, V) :=
    analyticAt_snd.comp analyticAt_snd
  have hlog1 : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (a, b, V) :=
    (analyticAt_log (x := a) ha).comp (g := Real.log) (f := fun p : ℝ × ℝ × ℝ ↦ p.1) hp1
  have hadd : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + Real.log p.1) (a, b, V) :=
    hp22.add hlog1
  have hcomp : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ ↦ logLambertWExp (p.2.2 + Real.log p.1))
      (a, b, V) :=
    (analyticAt_logLambertWExp (V + Real.log a)).comp (g := logLambertWExp)
      (f := fun p : ℝ × ℝ × ℝ ↦ p.2.2 + Real.log p.1) hadd
  exact ((hcomp.sub hlog1).div hp21 (by simpa using hb.ne')).congr hcongr.symm

/-- For fixed positive model parameters $a, b > 0$, $V \mapsto \mathrm{solarExplicit}\; a\; b\; V$
is real analytic on $\mathbb{R}$. -/
theorem analyticOnNhd_solarExplicit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticOnNhd ℝ (solarExplicit a b) univ := by
  intro V _
  have h : solarExplicit a b = fun t : ℝ ↦ (logLambertWExp (t + Real.log a) - Real.log a) / b := by
    ext t
    exact solarExplicit_eq_logLambertWExp ha t
  rw [h]
  have hshift : AnalyticAt ℝ (fun t : ℝ ↦ t + Real.log a) V := analyticAt_id.add analyticAt_const
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ logLambertWExp (t + Real.log a)) V :=
    (analyticAt_logLambertWExp (V + Real.log a)).comp (g := logLambertWExp)
      (f := fun t : ℝ ↦ t + Real.log a) hshift
  exact ((hcomp.sub analyticAt_const).div analyticAt_const hb.ne')

/-- For fixed positive model parameters $a, b > 0$, $V \mapsto \mathrm{solarExplicit}\; a\; b\; V$
is $C^\infty$-smooth on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_solarExplicit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiff ℝ ∞ (solarExplicit a b) :=
  (analyticOnNhd_solarExplicit ha hb).contDiff

end Papers.arxiv_1504_01964
