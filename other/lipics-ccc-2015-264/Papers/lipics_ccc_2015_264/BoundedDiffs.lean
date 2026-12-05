module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco A. Servedio, Li-Yang Tan, and John
   Wright, "Adaptivity Helps for Testing Juntas", lipics-ccc-2015-264, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.264. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.lipics_ccc_2015_264.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaged Bounded Differences with a Bad Event (Theorem 2.9)

Formalizes Theorem 2.9 (`thm_2_9`): the method of averaged bounded differences with a
rare bad event for independent `{0,1}`-valued random variables.
-/

public section
noncomputable section

open Finset
open scoped BigOperators unitInterval

namespace Papers.lipics_ccc_2015_264

/-! ### 1. Product Coin Distributions and Averaged Bounded Differences (Theorem 2.9) -/

/-- Product `PMF` over `Fin q → Bool` with independent per-coordinate coin biases `p`. -/
@[expose]
def productCoinPMF {q : ℕ} (p : Fin q → I) : PMF (Fin q → Bool) :=
  Cslib.Probability.PMF.pi fun j ↦ Cslib.Probability.PMF.coin (p j)

lemma productCoinPMF_apply_toReal {q : ℕ} (p : Fin q → I) (y : Fin q → Bool) :
    (productCoinPMF p y).toReal =
      ∏ j : Fin q, (Cslib.Probability.PMF.coin (p j) (y j)).toReal := by
  rw [productCoinPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

lemma productCoinPMF_const_toReal {q : ℕ} (p : I) (y : Fin q → Bool) :
    (productCoinPMF (fun _ ↦ p) y).toReal = wtEps p y := by
  rw [productCoinPMF_apply_toReal, wtEps_eq_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Cslib.Probability.PMF.coin_apply_toReal]

lemma sum_productCoinPMF_toReal {q : ℕ} (p : Fin q → I) :
    (∑ y : Fin q → Bool, (productCoinPMF p y).toReal) = 1 := by
  rw [productCoinPMF, Cslib.Probability.PMF.sum_toReal]

/-- Conditional expectation of `f` given prefix `b₀, …, b_{m-1}` under `productCoinPMF p`. -/
def suffixExpect {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (m : ℕ)
    (b : Fin q → Bool) : ℝ :=
  ∑ z : Fin q → Bool, (productCoinPMF p z).toReal * f fun i ↦ if i.1 < m then b i else z i

/-- Hybrid conditional expectation fixing `< j` to `b`, coordinate `j` to `c`, and `> j` to `p`. -/
@[expose]
def hybridEval {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (j : Fin q)
    (b : Fin q → Bool) (c : Bool) : ℝ :=
  ∑ z : Fin q → Bool,
    (productCoinPMF p z).toReal * f fun i ↦ if i.1 < j.1 then b i else if i = j then c else z i

lemma hybridEval_eq_sum {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (j : Fin q)
    (b : Fin q → Bool) (c : Bool) :
    hybridEval p f j b c = ∑ z : Fin q → Bool,
      (productCoinPMF p z).toReal *
        f fun i ↦ if i.1 < j.1 then b i else if i = j then c else z i := rfl

/-- Step-`j` averaged bounded difference `|E[f(b_j, y_{j+1})] - E[f(!b_j, y_{j+1})]|`. -/
@[expose]
def suffixDiff {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (j : Fin q)
    (b : Fin q → Bool) : ℝ :=
  |hybridEval p f j b (b j) - hybridEval p f j b (!b j)|

lemma suffixDiff_eq_abs {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (j : Fin q)
    (b : Fin q → Bool) :
    suffixDiff p f j b = |hybridEval p f j b (b j) - hybridEval p f j b (!b j)| := rfl

lemma suffixDiff_eq_abs_true_false {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (j : Fin q)
    (b : Fin q → Bool) :
    suffixDiff p f j b = |hybridEval p f j b true - hybridEval p f j b false| := by
  rw [suffixDiff]; cases hbj : b j <;> simp [abs_sub_comm]

private def withoutCoord {q : ℕ} (p : Fin q → I) (j₀ : Fin q) (b : Fin q → Bool) : ℝ :=
  ∏ j : Fin q, if j = j₀ then 1 else (Cslib.Probability.PMF.coin (p j) (b j)).toReal

private lemma productCoinPMF_toReal_eq_withoutCoord {q : ℕ} (p : Fin q → I) (j₀ : Fin q)
    (b : Fin q → Bool) :
    (productCoinPMF p b).toReal =
      withoutCoord p j₀ b * (Cslib.Probability.PMF.coin (p j₀) (b j₀)).toReal := by
  rw [productCoinPMF_apply_toReal, withoutCoord,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  simp only [↓reduceIte, one_mul]; rw [mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦
    (ite_eq_right_iff.mpr (fun h ↦ False.elim (Finset.ne_of_mem_erase hj h))).symm

private lemma sum_productCoinPMF_split {q : ℕ} (p : Fin q → I) (j₀ : Fin q)
    (G : (Fin q → Bool) → ℝ) :
    (∑ b : Fin q → Bool, (productCoinPMF p b).toReal * G b) =
      ∑ b : Fin q → Bool, if b j₀ = false then
        withoutCoord p j₀ b * ((p j₀ : ℝ) * G (Function.update b j₀ true) +
          (1 - (p j₀ : ℝ)) * G (Function.update b j₀ false)) else 0 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin q → Bool ↦ b j₀ = false)]
  have hfalse : (∑ b ∈ Finset.univ.filter (fun b : Fin q → Bool ↦ b j₀ = false),
        (productCoinPMF p b).toReal * G b) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin q → Bool ↦ b j₀ = false),
        withoutCoord p j₀ b * ((1 - (p j₀ : ℝ)) * G (Function.update b j₀ false)) :=
    Finset.sum_congr rfl fun b hb ↦ by
      have hbj : b j₀ = false := (Finset.mem_filter.mp hb).2
      have hupd : Function.update b j₀ false = b := by
        ext j; by_cases hj : j = j₀ <;> simp [hj, hbj]
      rw [productCoinPMF_toReal_eq_withoutCoord p j₀ b, hbj, hupd]
      simp only [Cslib.Probability.PMF.coin_apply_toReal, Bool.false_eq_true, ↓reduceIte]; ring
  have htrue : (∑ b ∈ Finset.univ.filter (fun b : Fin q → Bool ↦ ¬(b j₀ = false)),
        (productCoinPMF p b).toReal * G b) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin q → Bool ↦ b j₀ = false),
        withoutCoord p j₀ b * ((p j₀ : ℝ) * G (Function.update b j₀ true)) := by
    refine Finset.sum_bij (fun b _ ↦ Function.update b j₀ false) (fun _ _ ↦ by simp) ?_ ?_ ?_
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hb₁).2
      have h2 := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hb₂).2
      ext j; by_cases hj : j = j₀ <;> [subst hj; simpa [hj] using congrFun heq j]; rw [h1, h2]
    · intro b hb
      have hbj := (Finset.mem_filter.mp hb).2
      refine ⟨Function.update b j₀ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext j; by_cases hj : j = j₀ <;> simp [hj, hbj]
    · intro b hb
      have hbj := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hb).2
      have hupd1 : Function.update (Function.update b j₀ false) j₀ true = b := by
        ext j; by_cases hj : j = j₀ <;> simp [hj, hbj]
      have hwu : withoutCoord p j₀ (Function.update b j₀ false) = withoutCoord p j₀ b :=
        Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j = j₀ <;> simp [hj]
      rw [productCoinPMF_toReal_eq_withoutCoord p j₀ b, hbj, hupd1, hwu]
      simp only [Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte]; ring
  rw [htrue, hfalse, ← Finset.sum_add_distrib, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring

lemma sum_productCoinPMF_coord_expect {q : ℕ} (p : Fin q → I) (j₀ : Fin q)
    (G : (Fin q → Bool) → ℝ) :
    (∑ b : Fin q → Bool, (productCoinPMF p b).toReal * G b) =
      (p j₀ : ℝ) * (∑ b : Fin q → Bool,
        (productCoinPMF p b).toReal * G (Function.update b j₀ true)) +
      (1 - (p j₀ : ℝ)) * (∑ b : Fin q → Bool,
        (productCoinPMF p b).toReal * G (Function.update b j₀ false)) := by
  have hind : ∀ c : Bool,
      (∑ b : Fin q → Bool, (productCoinPMF p b).toReal * G (Function.update b j₀ c)) =
        ∑ b : Fin q → Bool,
          if b j₀ = false then withoutCoord p j₀ b * G (Function.update b j₀ c) else 0 := fun c ↦ by
    rw [sum_productCoinPMF_split p j₀ (fun b ↦ G (Function.update b j₀ c))]
    exact Finset.sum_congr rfl fun b _ ↦ by
      split_ifs <;> [simp only [Function.update_idem]; rfl]; ring
  rw [sum_productCoinPMF_split p j₀ G, hind true, hind false, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring

lemma sum_productCoinPMF_mul_indep {q : ℕ} (p : Fin q → I) (T : Finset (Fin q))
    (F H : (Fin q → Bool) → ℝ)
    (hF : ∀ z₁ z₂, (∀ i ∈ T, z₁ i = z₂ i) → F z₁ = F z₂)
    (hH : ∀ z₁ z₂, (∀ i ∉ T, z₁ i = z₂ i) → H z₁ = H z₂) :
    (∑ z : Fin q → Bool, (productCoinPMF p z).toReal * (F z * H z)) =
      (∑ z : Fin q → Bool, (productCoinPMF p z).toReal * F z) *
        (∑ z : Fin q → Bool, (productCoinPMF p z).toReal * H z) := by
  classical
  induction T using Finset.induction_on generalizing F H with
  | empty =>
    have hc : ∀ z, F z = F (fun _ ↦ false) := fun z ↦
      hF z _ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    have hsum1 : (∑ z : Fin q → Bool, (productCoinPMF p z).toReal * F z) = F (fun _ ↦ false) := by
      simp_rw [hc, ← Finset.sum_mul, productCoinPMF, Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [hsum1]; simp_rw [hc, mul_left_comm _ (F (fun _ ↦ false)), ← Finset.mul_sum]
  | @insert a T ha ih =>
    have hF' : ∀ c z₁ z₂, (∀ i ∈ T, z₁ i = z₂ i) →
        F (Function.update z₁ a c) = F (Function.update z₂ a c) := fun c z₁ z₂ hz ↦
      hF _ _ fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · simp
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hiT)
          rw [Function.update_of_ne hne, Function.update_of_ne hne, hz i hiT]
    have hH' : ∀ z₁ z₂, (∀ i ∉ T, z₁ i = z₂ i) → H z₁ = H z₂ := fun z₁ z₂ hz ↦
      hH z₁ z₂ fun i hi ↦ hz i (fun h ↦ hi (Finset.mem_insert_of_mem h))
    have hHa : ∀ z c, H (Function.update z a c) = H z := fun z c ↦
      hH _ _ fun i hi ↦ by simp [show i ≠ a from fun h ↦ hi (h ▸ Finset.mem_insert_self a T)]
    rw [sum_productCoinPMF_coord_expect p a (fun z ↦ F z * H z)]
    have hupd_eq : ∀ c, (∑ b : Fin q → Bool, (productCoinPMF p b).toReal *
          (F (Function.update b a c) * H (Function.update b a c))) =
          (∑ b : Fin q → Bool, (productCoinPMF p b).toReal * F (Function.update b a c)) *
            (∑ b : Fin q → Bool, (productCoinPMF p b).toReal * H b) := fun c ↦ by
      rw [Finset.sum_congr rfl (fun b _ ↦ by rw [hHa b c])]
      exact ih (fun z ↦ F (Function.update z a c)) H (hF' c) hH'
    rw [hupd_eq true, hupd_eq false, sum_productCoinPMF_coord_expect p a F]; ring

private lemma suffixExpect_zero {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (b : Fin q → Bool) :
    suffixExpect p f 0 b = ∑ z : Fin q → Bool, (productCoinPMF p z).toReal * f z := by
  simp [suffixExpect]

private lemma suffixExpect_self {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (b : Fin q → Bool) : suffixExpect p f q b = f b := by
  have h1 : ∀ z : Fin q → Bool, (fun i : Fin q ↦ if i.1 < q then b i else z i) = b := fun z ↦
    funext fun i ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h i.2)
  simp_rw [suffixExpect, h1, ← Finset.sum_mul, productCoinPMF, Cslib.Probability.PMF.sum_toReal,
    one_mul]

private lemma suffixExpect_succ {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (j : Fin q) (b : Fin q → Bool) :
    suffixExpect p f (j.1 + 1) b = hybridEval p f j b (b j) :=
  Finset.sum_congr rfl fun z _ ↦ by
    congr 2; ext i; by_cases hi1 : i.1 < j.1
    · simp [hi1, Nat.lt_succ_of_lt hi1]
    · by_cases hij : i = j
      · subst hij; simp
      · have hi2 : ¬(i.1 < j.1 + 1) := fun h ↦
          hij (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.le_of_not_lt hi1)))
        simp [hi1, hij, hi2]

private lemma suffixExpect_eq_hybrid {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (j : Fin q) (b : Fin q → Bool) :
    suffixExpect p f j.1 b =
      (p j : ℝ) * hybridEval p f j b true + (1 - (p j : ℝ)) * hybridEval p f j b false := by
  let g : (Fin q → Bool) → ℝ := fun z ↦ f fun i ↦ if i.1 < j.1 then b i else z i
  have hg : ∀ c : Bool,
      (∑ z : Fin q → Bool, (productCoinPMF p z).toReal * g (Function.update z j c)) =
        hybridEval p f j b c := fun c ↦
    Finset.sum_congr rfl fun z _ ↦ by
      congr 2; funext i; by_cases hi : i.1 < j.1
      · simp [Fin.ne_of_lt hi]
      · by_cases hij : i = j <;> [subst hij; simp [hij]]
        simp
  simpa only [suffixExpect, g, hg true, hg false] using sum_productCoinPMF_coord_expect p j g

private lemma hybridEval_eq_of_lt {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (j : Fin q) {b b' : Fin q → Bool} (hbb' : ∀ i : Fin q, i.1 < j.1 → b i = b' i)
    (c : Bool) : hybridEval p f j b c = hybridEval p f j b' c :=
  Finset.sum_congr rfl fun z _ ↦ by
    congr 2; ext i; split_ifs with hi <;> [exact hbb' i hi; rfl; rfl]

private lemma suffixDiff_eq_of_lt {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (j : Fin q) {b b' : Fin q → Bool} (hbb' : ∀ i : Fin q, i.1 < j.1 → b i = b' i) :
    suffixDiff p f j b = suffixDiff p f j b' := by
  rw [suffixDiff_eq_abs_true_false, suffixDiff_eq_abs_true_false,
    hybridEval_eq_of_lt p f j hbb' true, hybridEval_eq_of_lt p f j hbb' false]

private lemma hoeffding_coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    p * Real.exp ((1 - p) * s) + (1 - p) * Real.exp (-p * s) ≤ Real.exp (s ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simpa using Real.one_le_exp (by positivity : 0 ≤ s ^ 2 / 8)
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · simpa using Real.one_le_exp (by positivity : 0 ≤ s ^ 2 / 8)
  let D : ℝ → ℝ := fun x ↦ (1 - p) + p * Real.exp x
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x ↦ by
    dsimp only [D]; linarith [sub_pos.mpr hp_lt, mul_nonneg hp0 (Real.exp_pos x).le]
  let L : ℝ → ℝ := fun x ↦ -p * x + Real.log (D x) - x ^ 2 / 8
  let qf : ℝ → ℝ := fun x ↦ p * Real.exp x / D x
  let dL : ℝ → ℝ := fun x ↦ qf x - p - x / 4
  have hD_deriv : ∀ x : ℝ, HasDerivAt D (p * Real.exp x) x := fun x ↦
    ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
  have hL_deriv : ∀ x : ℝ, HasDerivAt L (dL x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -p * y) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 8) (2 * x / 8) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 8
    convert (h1.fun_add ((hD_deriv x).log (hD_pos x).ne')).fun_sub h3 using 1
    dsimp only [dL, qf]; ring
  have hdL_deriv : ∀ x : ℝ, HasDerivAt dL (qf x * (1 - qf x) - 1 / 4) x := fun x ↦ by
    have hq_deriv : HasDerivAt qf (qf x * (1 - qf x)) x := by
      convert ((Real.hasDerivAt_exp x).const_mul p).div (hD_deriv x) (hD_pos x).ne' using 1
      dsimp only [qf, D]; have hne : (1 - p) + p * Real.exp x ≠ 0 := (hD_pos x).ne'
      field_simp [hne]
    have hlin : HasDerivAt (fun y : ℝ ↦ y / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    convert (hq_deriv.fun_sub (hasDerivAt_const x p)).fun_sub hlin using 1; ring
  have hdL_anti : Antitone dL :=
    antitone_of_deriv_nonpos (fun x ↦ (hdL_deriv x).differentiableAt) fun x ↦ by
      rw [(hdL_deriv x).deriv]
      nlinarith [sq_nonneg (2 * qf x - 1)]
  have hL_cont : Continuous L :=
    ((continuous_const.mul continuous_id).add
      ((continuous_const.add (continuous_const.mul Real.continuous_exp)).log
        fun x ↦ (hD_pos x).ne')).sub ((continuous_pow 2).div_const 8)
  have hL_nonpos : L s ≤ 0 := by
    have hL0 : L 0 = 0 := by dsimp only [L, D]; simp
    have hdL0 : dL 0 = 0 := by dsimp only [dL, qf, D]; simp
    rcases le_total 0 s with hs | hs
    · have hanti : AntitoneOn L (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
        hL_cont.continuousOn (fun x _ ↦ (hL_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by rw [(hL_deriv x).deriv, ← hdL0]; exact hdL_anti (le_of_lt (by simpa using hx))
      simpa [hL0] using hanti (le_refl (0 : ℝ)) hs hs
    · have hmono : MonotoneOn L (Set.Iic 0) := monotoneOn_of_deriv_nonneg (convex_Iic 0)
        hL_cont.continuousOn (fun x _ ↦ (hL_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by rw [(hL_deriv x).deriv, ← hdL0]; exact hdL_anti (le_of_lt (by simpa using hx))
      simpa [hL0] using hmono hs (le_refl (0 : ℝ)) hs
  have hexp_eq :
      p * Real.exp ((1 - p) * s) + (1 - p) * Real.exp (-p * s) = Real.exp (-p * s) * D s := by
    dsimp only [D]
    rw [mul_add, show Real.exp (-p * s) * (p * Real.exp s) =
      p * (Real.exp (-p * s) * Real.exp s) by ring, ← Real.exp_add]; ring_nf
  rw [hexp_eq, ← Real.log_le_iff_le_exp (mul_pos (Real.exp_pos _) (hD_pos s)),
    Real.log_mul (Real.exp_pos _).ne' (hD_pos s).ne', Real.log_exp]
  dsimp only [L] at hL_nonpos; linarith

private lemma sum_fin_lt_succ {q m : ℕ} (hm : m < q) (g : Fin q → ℝ) :
    (∑ j : Fin q, if j.1 < m + 1 then g j else 0) =
      (∑ j : Fin q, if j.1 < m then g j else 0) + g ⟨m, hm⟩ := by
  let j₀ : Fin q := ⟨m, hm⟩
  have hlt_iff : ∀ j : Fin q, (j.1 < m + 1) ↔ (j.1 < m ∨ j = j₀) := fun j ↦ by
    rw [Nat.lt_succ_iff, le_iff_lt_or_eq]; simp [j₀, Fin.ext_iff]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ if j.1 < m then g j else 0) (Finset.mem_univ j₀)]
  simp only [show j₀.1 < m + 1 from Nat.lt_succ_self m, ↓reduceIte,
    show ¬(j₀.1 < m) from Nat.lt_irrefl m, zero_add]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hlt_iff, Finset.ne_of_mem_erase hj]

private def stoppedCumSq {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (m : ℕ)
    (b : Fin q → Bool) : ℝ :=
  ∑ j : Fin q, if j.1 < m then (suffixDiff p f j b) ^ 2 else 0

private def stoppedMgTerm {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (Δ : ℝ)
    (j : Fin q) (b : Fin q → Bool) : ℝ :=
  if stoppedCumSq p f (j.1 + 1) b ≤ Δ then
    suffixExpect p f (j.1 + 1) b - suffixExpect p f j.1 b
  else 0

private def stoppedExpMartingale {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (Δ lam : ℝ) (m : ℕ) (b : Fin q → Bool) : ℝ :=
  Real.exp (lam * (∑ j : Fin q, if j.1 < m then stoppedMgTerm p f Δ j b else 0) -
    (lam ^ 2 / 8) * (∑ j : Fin q, if j.1 < m then
      (if stoppedCumSq p f (j.1 + 1) b ≤ Δ then (suffixDiff p f j b) ^ 2 else 0) else 0))

private lemma thm_2_9_mgf_bound {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ) (Δ lam : ℝ) :
    ∀ m ≤ q, (∑ b : Fin q → Bool,
      (productCoinPMF p b).toReal * stoppedExpMartingale p f Δ lam m b) ≤ 1 := by
  intro m hm
  induction m with
  | zero =>
    simp_rw [show ∀ b, stoppedExpMartingale p f Δ lam 0 b = 1 from fun b ↦ by
      simp [stoppedExpMartingale], mul_one]
    rw [productCoinPMF, Cslib.Probability.PMF.sum_toReal]
  | succ m ih =>
    have hm_lt : m < q := hm
    let j₀ : Fin q := ⟨m, hm_lt⟩
    let step : (Fin q → Bool) → ℝ := fun b ↦
      if stoppedCumSq p f (m + 1) b ≤ Δ then
        Real.exp (lam * (suffixExpect p f (m + 1) b - suffixExpect p f m b) -
          (lam ^ 2 / 8) * (suffixDiff p f j₀ b) ^ 2) else 1
    have hZ_succ : ∀ b, stoppedExpMartingale p f Δ lam (m + 1) b =
        stoppedExpMartingale p f Δ lam m b * step b := fun b ↦ by
      dsimp only [stoppedExpMartingale, step]
      rw [sum_fin_lt_succ hm_lt (fun j ↦ stoppedMgTerm p f Δ j b), sum_fin_lt_succ hm_lt (fun j ↦
          if stoppedCumSq p f (j.1 + 1) b ≤ Δ then (suffixDiff p f j b) ^ 2 else 0)]
      dsimp only [stoppedMgTerm]
      by_cases hgood : stoppedCumSq p f (m + 1) b ≤ Δ
      · simp only [hgood, ↓reduceIte, ← Real.exp_add]; congr 1; dsimp only [j₀]; ring
      · simp [hgood]
    have hlt_indep : ∀ (r : Fin q), r.1 ≤ m → ∀ b c,
        suffixDiff p f r (Function.update b j₀ c) = suffixDiff p f r b := fun r hr b c ↦
      suffixDiff_eq_of_lt p f r fun i hi ↦ by
        have hij : i ≠ j₀ := fun h ↦ by
          have hv := Fin.val_eq_of_eq h; change i.1 = m at hv; omega
        simp [hij]
    have hexp_indep : ∀ (r : ℕ), r ≤ m → ∀ b c,
        suffixExpect p f r (Function.update b j₀ c) = suffixExpect p f r b := fun r hr b c ↦
      Finset.sum_congr rfl fun z _ ↦ by
        congr 2; ext i; split_ifs with hi
        · have hij : i ≠ j₀ := fun h ↦ by
            have hv := Fin.val_eq_of_eq h; change i.1 = m at hv; omega
          simp [hij]
        · rfl
    have hcum_indep : ∀ (r : ℕ), r ≤ m + 1 → ∀ b c,
        stoppedCumSq p f r (Function.update b j₀ c) = stoppedCumSq p f r b := fun r hr b c ↦
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs with hs
        · rw [hlt_indep s (Nat.le_of_lt_succ (lt_of_lt_of_le hs hr)) b c]
        · rfl
    have hZm_indep : ∀ b c,
        stoppedExpMartingale p f Δ lam m (Function.update b j₀ c) =
          stoppedExpMartingale p f Δ lam m b := fun b c ↦ by
      dsimp only [stoppedExpMartingale]; congr 2
      · congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r.1 < m
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr))]
          dsimp only [stoppedMgTerm]
          rw [hcum_indep (r.1 + 1) (Nat.succ_le_succ hr.le) b c, hexp_indep (r.1 + 1) hr b c,
            hexp_indep r.1 hr.le b c]
        · simp [hr]
      · congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r.1 < m
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr)),
            hcum_indep (r.1 + 1) (Nat.succ_le_succ hr.le) b c, hlt_indep r hr.le b c]
        · simp [hr]
    have hstep_expect : ∀ b : Fin q → Bool,
        (p j₀ : ℝ) * step (Function.update b j₀ true) +
          (1 - (p j₀ : ℝ)) * step (Function.update b j₀ false) ≤ 1 := fun b ↦ by
      dsimp only [step]
      rw [hcum_indep (m + 1) (le_refl _) b true, hcum_indep (m + 1) (le_refl _) b false]
      by_cases hgood : stoppedCumSq p f (m + 1) b ≤ Δ
      · simp only [hgood, ↓reduceIte]
        let A := hybridEval p f j₀ b true; let B := hybridEval p f j₀ b false
        have hlt_b : ∀ c (i : Fin q), i.1 < j₀.1 → Function.update b j₀ c i = b i :=
          fun c i hi ↦ by simp [show i ≠ j₀ from fun h ↦ Nat.lt_irrefl _ (Fin.val_eq_of_eq h ▸ hi)]
        have hE0 : ∀ c, suffixExpect p f m (Function.update b j₀ c) =
            (p j₀ : ℝ) * A + (1 - (p j₀ : ℝ)) * B := fun c ↦ by
          change suffixExpect p f j₀.1 (Function.update b j₀ c) = _
          rw [suffixExpect_eq_hybrid, hybridEval_eq_of_lt p f j₀ (hlt_b c) true,
            hybridEval_eq_of_lt p f j₀ (hlt_b c) false]
        have hE1 : ∀ c, suffixExpect p f (m + 1) (Function.update b j₀ c) =
            if c = true then A else B := fun c ↦ by
          change suffixExpect p f (j₀.1 + 1) (Function.update b j₀ c) = _
          rw [suffixExpect_succ, Function.update_self, hybridEval_eq_of_lt p f j₀ (hlt_b c) c]
          cases c <;> simp [A, B]
        have hd_eq : ∀ c, suffixDiff p f j₀ (Function.update b j₀ c) = |A - B| := fun c ↦ by
          rw [hlt_indep j₀ (le_refl m) b c]; exact suffixDiff_eq_abs_true_false p f j₀ b
        rw [hE1 true, hE1 false, hE0 true, hE0 false, hd_eq true, hd_eq false]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [show A - ((p j₀ : ℝ) * A + (1 - (p j₀ : ℝ)) * B) = (1 - (p j₀ : ℝ)) * (A - B) by ring,
          show B - ((p j₀ : ℝ) * A + (1 - (p j₀ : ℝ)) * B) = -(p j₀ : ℝ) * (A - B) by ring,
          sq_abs (A - B)]
        have hexp_pos : 0 < Real.exp (lam ^ 2 / 8 * (A - B) ^ 2) := Real.exp_pos _
        rw [show Real.exp (lam * ((1 - (p j₀ : ℝ)) * (A - B)) - lam ^ 2 / 8 * (A - B) ^ 2) =
            Real.exp ((1 - (p j₀ : ℝ)) * (lam * (A - B))) /
              Real.exp (lam ^ 2 / 8 * (A - B) ^ 2) by rw [← Real.exp_sub]; congr 1; ring,
          show Real.exp (lam * (-(p j₀ : ℝ) * (A - B)) - lam ^ 2 / 8 * (A - B) ^ 2) =
            Real.exp (-(p j₀ : ℝ) * (lam * (A - B))) /
              Real.exp (lam ^ 2 / 8 * (A - B) ^ 2) by rw [← Real.exp_sub]; congr 1; ring,
          ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_one hexp_pos]
        calc _ ≤ Real.exp ((lam * (A - B)) ^ 2 / 8) :=
                hoeffding_coin (p j₀ : ℝ) (p j₀).2.1 (p j₀).2.2 (lam * (A - B))
          _ = Real.exp (lam ^ 2 / 8 * (A - B) ^ 2) := by congr 1; ring
      · simp only [hgood, ↓reduceIte, mul_one]; linarith
    simp_rw [hZ_succ]
    rw [sum_productCoinPMF_coord_expect p j₀ (fun b ↦ stoppedExpMartingale p f Δ lam m b * step b)]
    simp_rw [hZm_indep]
    calc _ = ∑ b : Fin q → Bool, (productCoinPMF p b).toReal * stoppedExpMartingale p f Δ lam m b *
            ((p j₀ : ℝ) * step (Function.update b j₀ true) +
              (1 - (p j₀ : ℝ)) * step (Function.update b j₀ false)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ ≤ ∑ b : Fin q → Bool, (productCoinPMF p b).toReal * stoppedExpMartingale p f Δ lam m b :=
          Finset.sum_le_sum fun b _ ↦ mul_le_of_le_one_right
            (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (hstep_expect b)
      _ ≤ 1 := ih (Nat.le_of_lt hm_lt)

private lemma thm_2_9_one_sided {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (B : Finset (Fin q → Bool)) {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t)
    (hbd : ∀ b ∉ B, ∑ j : Fin q, (suffixDiff p f j b) ^ 2 ≤ Δ) :
    (∑ y : Fin q → Bool, if y ∉ B ∧ t < f y - (∑ z, (productCoinPMF p z).toReal * f z) then
        (productCoinPMF p y).toReal else 0) ≤ Real.exp (-2 * t ^ 2 / Δ) := by
  let lam : ℝ := 4 * t / Δ
  have hlam : 0 ≤ lam := by positivity
  let M : (Fin q → Bool) → ℝ := fun b ↦ ∑ j : Fin q, stoppedMgTerm p f Δ j b
  let S : (Fin q → Bool) → ℝ := fun b ↦
    ∑ j : Fin q, if stoppedCumSq p f (j.1 + 1) b ≤ Δ then (suffixDiff p f j b) ^ 2 else 0
  have hS_le : ∀ b : Fin q → Bool, S b ≤ Δ := fun b ↦ by
    have hmono : ∀ m, m ≤ q → (∑ j : Fin q, if j.1 < m then
        (if stoppedCumSq p f (j.1 + 1) b ≤ Δ then (suffixDiff p f j b) ^ 2 else 0) else 0) ≤ Δ := by
      intro m hm; induction m with
      | zero => simpa using hΔ.le
      | succ m ih =>
        have hm_lt : m < q := hm; rw [sum_fin_lt_succ hm_lt]
        by_cases hgood : stoppedCumSq p f (m + 1) b ≤ Δ
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgood))]
          have hle_cum : (∑ j : Fin q, if j.1 < m then
              (if stoppedCumSq p f (j.1 + 1) b ≤ Δ then (suffixDiff p f j b) ^ 2 else 0) else 0) ≤
              stoppedCumSq p f m b := Finset.sum_le_sum fun j _ ↦ by
            split_ifs <;> [exact le_rfl; exact sq_nonneg _; exact le_rfl]
          have hcum_succ : stoppedCumSq p f (m + 1) b =
              stoppedCumSq p f m b + (suffixDiff p f ⟨m, hm_lt⟩ b) ^ 2 :=
            sum_fin_lt_succ hm_lt (fun j ↦ (suffixDiff p f j b) ^ 2)
          linarith
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgood h)), add_zero]
          exact ih (Nat.le_of_lt hm_lt)
    rw [show S b = ∑ j : Fin q, if j.1 < q then
        (if stoppedCumSq p f (j.1 + 1) b ≤ Δ then (suffixDiff p f j b) ^ 2 else 0) else 0 from
      Finset.sum_congr rfl fun j _ ↦ (ite_eq_left_iff.mpr (fun h ↦ False.elim (h j.2))).symm]
    exact hmono q (le_refl q)
  have hM_mgf : (∑ b : Fin q → Bool,
        (productCoinPMF p b).toReal * Real.exp (lam * M b - lam ^ 2 * Δ / 8)) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg) (thm_2_9_mgf_bound p f Δ lam q (le_refl q))
    refine Real.exp_le_exp.mpr ?_
    rw [show (∑ j : Fin q, if j.1 < q then stoppedMgTerm p f Δ j b else 0) = M b from
        Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h j.2)),
      show (∑ j : Fin q, if j.1 < q then
          (if stoppedCumSq p f (j.1 + 1) b ≤ Δ then (suffixDiff p f j b) ^ 2 else 0) else 0) =
            S b from
        Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h j.2))]
    nlinarith [div_nonneg (sq_nonneg lam) (by norm_num : (0 : ℝ) ≤ 8), hS_le b]
  have hgood_M : ∀ b ∉ B, M b = f b - (∑ z, (productCoinPMF p z).toReal * f z) := fun b hb ↦ by
    have hcum_all : ∀ j : Fin q, stoppedCumSq p f (j.1 + 1) b ≤ Δ := fun j ↦
      (Finset.sum_le_sum fun r _ ↦ by
        split_ifs <;> [exact le_rfl; exact sq_nonneg _]).trans (hbd b hb)
    have hM_tel : M b = ∑ j : Fin q, (suffixExpect p f (j.1 + 1) b - suffixExpect p f j.1 b) :=
      Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hcum_all j)))
    rw [hM_tel, Fin.sum_univ_eq_sum_range (fun j ↦ suffixExpect p f (j +
      1) b - suffixExpect p f j b),
      Finset.sum_range_sub (fun m ↦ suffixExpect p f m b) q, suffixExpect_self, suffixExpect_zero]
  have hmarkov : (∑ y : Fin q → Bool,
        if y ∉ B ∧ t < f y - (∑ z, (productCoinPMF p z).toReal * f z) then
          (productCoinPMF p y).toReal else 0) ≤
        Real.exp (-(lam * t - lam ^ 2 * Δ / 8)) *
          ∑ y : Fin q → Bool, (productCoinPMF p y).toReal * Real.exp (lam * M y -
            lam ^ 2 * Δ / 8) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← mul_assoc, mul_comm (Real.exp _) ((productCoinPMF p y).toReal), mul_assoc, ← Real.exp_add]
    split_ifs with hy
    · exact le_mul_of_one_le_right ENNReal.toReal_nonneg
        (Real.one_le_exp (by rw [hgood_M y hy.1]; nlinarith [hy.2]))
    · exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  refine hmarkov.trans ?_
  rw [show -(lam * t - lam ^ 2 * Δ / 8) = -2 * t ^ 2 / Δ by
    dsimp only [lam]; field_simp [hΔ.ne']; ring]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hM_mgf

/-- **Theorem 2.9** (Averaged Bounded Differences with a Bad Event, [36] Thm 3.7). -/
theorem thm_2_9 {q : ℕ} (p : Fin q → I) (f : (Fin q → Bool) → ℝ)
    (B : Finset (Fin q → Bool)) {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : 0 ≤ t)
    (hbd : ∀ b ∉ B, ∑ j : Fin q, (suffixDiff p f j b) ^ 2 ≤ Δ) :
    (∑ y : Fin q → Bool,
      if t < |f y - (∑ z, (productCoinPMF p z).toReal * f z)| then
        (productCoinPMF p y).toReal
      else 0) ≤
      2 * Real.exp (-2 * t ^ 2 / Δ) + 2 * (∑ y ∈ B, (productCoinPMF p y).toReal) := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · have hsum_le : (∑ y : Fin q → Bool, if t < |f y - (∑ z, (productCoinPMF p z).toReal * f z)| then
        (productCoinPMF p y).toReal else 0) ≤ 1 :=
      (Finset.sum_le_sum fun y _ ↦ by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
        (by rw [productCoinPMF, Cslib.Probability.PMF.sum_toReal])
    have hB_nn : 0 ≤ ∑ y ∈ B, (productCoinPMF p y).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    simp only [div_zero, Real.exp_zero, mul_one]; linarith
  · have hpos := thm_2_9_one_sided p f B hΔ_pos ht hbd
    have hneg_bd : ∀ b ∉ B, ∑ j : Fin q, (suffixDiff p (fun y ↦ -f y) j b) ^ 2 ≤ Δ := fun b hb ↦ by
      have heq : ∀ j : Fin q, suffixDiff p (fun y ↦ -f y) j b = suffixDiff p f j b := fun j ↦ by
        rw [suffixDiff, suffixDiff]
        have h1 : ∀ c, hybridEval p (fun y ↦ -f y) j b c = -hybridEval p f j b c := fun c ↦ by
          simp [hybridEval, Finset.sum_neg_distrib]
        rw [h1, h1, neg_sub_neg, abs_sub_comm]
      simp_rw [heq]; exact hbd b hb
    have hneg := thm_2_9_one_sided p (fun y ↦ -f y) B hΔ_pos ht hneg_bd
    have hmean_neg :
        (∑ z, (productCoinPMF p z).toReal * (-f z)) =
          -(∑ z, (productCoinPMF p z).toReal * f z) := by simp [Finset.sum_neg_distrib]
    have hsplit : ∀ y : Fin q → Bool,
        (if t < |f y - (∑ z, (productCoinPMF p z).toReal * f z)| then
            (productCoinPMF p y).toReal else 0) ≤
          (if y ∉ B ∧ t < f y - (∑ z, (productCoinPMF p z).toReal * f z) then
            (productCoinPMF p y).toReal else 0) +
          (if y ∉ B ∧ t < -f y - (∑ z, (productCoinPMF p z).toReal * (-f z)) then
            (productCoinPMF p y).toReal else 0) +
          2 * (if y ∈ B then (productCoinPMF p y).toReal else 0) := fun y ↦ by
      rw [hmean_neg]; have hy0 : 0 ≤ (productCoinPMF p y).toReal := ENNReal.toReal_nonneg
      by_cases hyB : y ∈ B
      · simp only [hyB, not_true_eq_false, false_and, ↓reduceIte, zero_add]; split_ifs <;> linarith
      · simp only [hyB, not_false_eq_true, true_and, ↓reduceIte, mul_zero, add_zero]
        by_cases h1 : t < |f y - ∑ z, (productCoinPMF p z).toReal * f z|
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1))]
          rw [lt_abs] at h1
          rcases h1 with hgt | hlt
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt))]
            linarith [show 0 ≤ if t < -f y - -(∑ z, (productCoinPMF p z).toReal * f z) then
              (productCoinPMF p y).toReal else 0 by split_ifs <;> linarith]
          · have hlt' : t < -f y - -(∑ z, (productCoinPMF p z).toReal * f z) := by linarith
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt'))]
            linarith [show 0 ≤ if t < f y - ∑ z, (productCoinPMF p z).toReal * f z then
              (productCoinPMF p y).toReal else 0 by split_ifs <;> linarith]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]; split_ifs <;> linarith
    calc _ ≤ ∑ y : Fin q → Bool,
            ((if y ∉ B ∧ t < f y - (∑ z, (productCoinPMF p z).toReal * f z) then
                (productCoinPMF p y).toReal else 0) +
              (if y ∉ B ∧ t < -f y - (∑ z, (productCoinPMF p z).toReal * (-f z)) then
                (productCoinPMF p y).toReal else 0) +
              2 * (if y ∈ B then (productCoinPMF p y).toReal else 0)) :=
          Finset.sum_le_sum fun y _ ↦ hsplit y
      _ = (∑ y : Fin q → Bool, if y ∉ B ∧ t < f y - (∑ z, (productCoinPMF p z).toReal * f z) then
              (productCoinPMF p y).toReal else 0) +
            (∑ y : Fin q →
              Bool, if y ∉ B ∧ t < -f y - (∑ z, (productCoinPMF p z).toReal * (-f z)) then
              (productCoinPMF p y).toReal else 0) +
            2 * (∑ y ∈ B, (productCoinPMF p y).toReal) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
            Finset.univ_inter]
      _ ≤ 2 * Real.exp (-2 * t ^ 2 / Δ) + 2 * (∑ y ∈ B, (productCoinPMF p y).toReal) := by linarith


end Papers.lipics_ccc_2015_264
