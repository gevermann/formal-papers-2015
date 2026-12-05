module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhowmick, Shachar Lovett,
   "Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds", lipics-ccc-2015-72, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.72. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Papers.lipics_ccc_2015_72.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import PaperLib.Combinatorics.Additive.NonClassicalPolynomial

/-!
# Correlation Bounds with Modular Sums for Nonclassical Polynomials

Formalization of Section 2.2 (Gowers uniformity norm properties for nonclassical polynomials),
Section 3 (Theorems 3.1 and 3.2), and Theorem 1.1 of Abhishek Bhowmick and Shachar Lovett,
*Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds* (LIPIcs CCC 2015,
doi:10.4230/LIPIcs.CCC.2015.72).

All proofs use standard Lean axioms only.

## Main results

* `gowersNorm_mul_torusChar_eq`: invariance of the $U^d$ norm under multiplication by
  $e(f(x))$ for a nonclassical polynomial $f$ of degree at most $d - 1$ (Section 2.2).
* `gowersNorm_pi_prod`: multiplicativity of the $U^d$ norm on product functions
  $F(x_1, \dots, x_n) = \prod_i F_i(x_i)$ (Section 2.2).
* `theorem_3_1`: exponential upper bound on the correlation of degree-$< d$ nonclassical
  polynomials over $\mathbb{F}_2^n$ with $\omega_m^{a(x_1 + \dots + x_n)}$ for odd $m$
  (Theorem 3.1).
* `theorem_3_2`: matching $O(\log((n + m) / \varepsilon))$-degree nonclassical polynomial
  approximation to $\omega_m^{-a(x_1 + \dots + x_n)}$ (Theorem 3.2).
* `theorem_1_1_upper`, `theorem_1_1_lower`: specialization to $m = 3$, $a = 1$ (Theorem 1.1).
-/

namespace Papers.lipics_ccc_2015_72

open Finset
open scoped BigOperators fwdDiff

public section

/-! ### Section 2.2: Gowers Uniformity Norm Properties -/

private lemma mulDeriv_mul_torusChar {G : Type*} [AddCommGroup G] (h : G) (F : G → ℂ)
    (f : G → UnitAddCircle) :
    AddCommGroup.mulDeriv h (fun x ↦ F x * torusChar (f x)) =
      fun x ↦ AddCommGroup.mulDeriv h F x * torusChar (Δ_[h] f x) := by
  ext x
  simp only [AddCommGroup.mulDeriv_apply, fwdDiff_apply, map_mul, torusChar_sub]
  ring

private lemma exists_list_iterMulDeriv_mul_torusChar {d : ℕ} {G : Type*} [AddCommGroup G]
    (h : Fin d → G) (F : G → ℂ) (f : G → UnitAddCircle) :
    ∃ l : List G, l.length = d ∧
      AddCommGroup.iterMulDeriv h (fun x ↦ F x * torusChar (f x)) =
        fun x ↦ AddCommGroup.iterMulDeriv h F x * torusChar (TauCeti.fwdDiffList l f x) := by
  induction d with
  | zero =>
    exact ⟨[], rfl, by ext x; simp [TauCeti.fwdDiffList_nil]⟩
  | succ d ih =>
    obtain ⟨l, hlen, heq⟩ := ih (Fin.init h)
    refine ⟨h (Fin.last d) :: l, by simp [hlen], ?_⟩
    rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.iterMulDeriv_succ, heq,
      mulDeriv_mul_torusChar]
    ext x
    rw [TauCeti.fwdDiffList_cons, TauCeti.fwdDiff_fwdDiffList_comm]

/-- Multiplying a complex-valued function by the additive character of a nonclassical polynomial
of degree at most `d - 1` leaves its Gowers $U^d$ norm unchanged (Section 2.2). -/
theorem gowersNorm_mul_torusChar_eq {p n d : ℕ} [NeZero p] (hd : 1 ≤ d)
    (F : (Fin n → ZMod p) → ℂ) {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf : IsNonclassicalPolyOfDegLe p n (d - 1) f) :
    AddCommGroup.gowersNorm d (fun x ↦ F x * torusChar (f x)) =
      AddCommGroup.gowersNorm d F := by
  have hiter (h : Fin d → Fin n → ZMod p) (x : Fin n → ZMod p) :
      AddCommGroup.iterMulDeriv h (fun y ↦ F y * torusChar (f y)) x =
        AddCommGroup.iterMulDeriv h F x := by
    obtain ⟨l, hlen, heq⟩ := exists_list_iterMulDeriv_mul_torusChar h F f
    rw [heq]
    have hzero : TauCeti.fwdDiffList l f = 0 :=
      (GroupPolynomial.isGroupPolynomialOfDegLe_iff.mp hf) l (by omega)
    simp [hzero, torusChar_zero]
  have hdiag :
      AddCommGroup.gowersBoxDiag d (fun x ↦ F x * torusChar (f x)) =
        AddCommGroup.gowersBoxDiag d F := by
    have hpc :
        AddCommGroup.parityConj d
            (AddCommGroup.gowersBoxDiag d (fun x ↦ F x * torusChar (f x))) =
          AddCommGroup.parityConj d (AddCommGroup.gowersBoxDiag d F) := by
      rw [← AddCommGroup.expect_iterMulDeriv_eq_parityConj_gowersBoxDiag,
        ← AddCommGroup.expect_iterMulDeriv_eq_parityConj_gowersBoxDiag]
      exact Finset.expect_congr rfl fun x _ ↦
        Finset.expect_congr rfl fun h _ ↦ hiter h x
    simpa [AddCommGroup.parityConj_involutive] using congrArg (AddCommGroup.parityConj d) hpc
  rw [AddCommGroup.gowersNorm_def, AddCommGroup.gowersNorm_def, hdiag]

private lemma expect_pi_prod {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    (g : ι → B → ℂ) :
    (𝔼 f : ι → B, ∏ i : ι, g i (f i)) = ∏ i : ι, 𝔼 b : B, g i b := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const, ← Fintype.prod_sum]

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cubeShift_apply {d n : ℕ} {A : Type*} [AddCommMonoid A]
    (ω : Fin d → Bool) (h : Fin d → Fin n → A) (i : Fin n) :
    AddCommGroup.cubeShift ω h i = AddCommGroup.cubeShift ω (fun j ↦ h j i) := by
  simp only [AddCommGroup.cubeShift_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

private lemma parityConj_finset_prod {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℂ) :
    AddCommGroup.parityConj k (∏ i ∈ s, g i) =
      ∏ i ∈ s, AddCommGroup.parityConj k (g i) := by
  simp only [AddCommGroup.parityConj_def]
  split_ifs
  · rfl
  · exact map_prod (starRingEnd ℂ) g s

/-- Multiplicativity of the Gowers $U^d$ norm on tensor-product functions
$F(x_1, \dots, x_n) = \prod_{i=1}^n F_i(x_i)$ (Section 2.2). -/
theorem gowersNorm_pi_prod {n d : ℕ} {A : Type*} [AddCommGroup A] [Fintype A]
    (hd : 1 ≤ d) (F : Fin n → A → ℂ) :
    AddCommGroup.gowersNorm d (fun x : Fin n → A ↦ ∏ i : Fin n, F i (x i)) =
      ∏ i : Fin n, AddCommGroup.gowersNorm d (F i) := by
  have hdiag :
      AddCommGroup.gowersBoxDiag d (fun x : Fin n → A ↦ ∏ i : Fin n, F i (x i)) =
        ∏ i : Fin n, AddCommGroup.gowersBoxDiag d (F i) := by
    rw [AddCommGroup.gowersBoxDiag_def, AddCommGroup.gowersBoxInner_def]
    have hinner (x : Fin n → A) :
        (𝔼 h : (Fin d → Fin n → A),
            ∏ ω : (Fin d → Bool),
              AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
                (∏ i : Fin n, F i ((x + AddCommGroup.cubeShift ω h) i))) =
          ∏ i : Fin n, 𝔼 hi : (Fin d → A),
            ∏ ω : (Fin d → Bool),
              AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
                (F i (x i + AddCommGroup.cubeShift ω hi)) := by
      have hswap :
          (𝔼 h : (Fin d → Fin n → A),
              ∏ ω : (Fin d → Bool),
                AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
                  (∏ i : Fin n, F i ((x + AddCommGroup.cubeShift ω h) i))) =
            𝔼 h' : (Fin n → Fin d → A),
              ∏ i : Fin n, ∏ ω : (Fin d → Bool),
                AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
                  (F i (x i + AddCommGroup.cubeShift ω (h' i))) := by
        refine Fintype.expect_equiv (Equiv.piComm fun _ _ ↦ A) _ _ fun h ↦ ?_
        simp_rw [parityConj_finset_prod]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
        rw [Pi.add_apply, cubeShift_apply]
        rfl
      rw [hswap]
      exact expect_pi_prod fun i hi ↦
        ∏ ω : (Fin d → Bool),
          AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
            (F i (x i + AddCommGroup.cubeShift ω hi))
    simp_rw [hinner]
    exact expect_pi_prod fun i xi ↦
      𝔼 hi : (Fin d → A),
        ∏ ω : (Fin d → Bool),
          AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
            (F i (xi + AddCommGroup.cubeShift ω hi))
  have hre :
      (AddCommGroup.gowersBoxDiag d (fun x : Fin n → A ↦ ∏ i : Fin n, F i (x i))).re =
        ∏ i : Fin n, (AddCommGroup.gowersBoxDiag d (F i)).re := by
    have hprod_ofReal :
        AddCommGroup.gowersBoxDiag d (fun x : Fin n → A ↦ ∏ i : Fin n, F i (x i)) =
          ((∏ i : Fin n, (AddCommGroup.gowersBoxDiag d (F i)).re : ℝ) : ℂ) := by
      rw [hdiag, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (AddCommGroup.ofReal_gowersBoxDiag_re hd (F i)).symm
    rw [hprod_ofReal, Complex.ofReal_re]
  rw [AddCommGroup.gowersNorm_def, hre,
    prod_rpow_of_nonneg _ _ _ fun i _ ↦ AddCommGroup.gowersBoxDiag_re_nonneg hd (F i)]
  rfl

/-! ### Section 3: Theorem 3.1 (Upper Bound on Correlation with Modular Sums) -/

private lemma norm_iterMulDeriv_eq_one {d : ℕ} {G : Type*} [AddCommGroup G]
    {u : G → ℂ} (hu : ∀ x, ‖u x‖ = 1) (h : Fin d → G) (x : G) :
    ‖AddCommGroup.iterMulDeriv h u x‖ = 1 := by
  induction d generalizing x with
  | zero => exact hu x
  | succ d ih =>
    rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply, norm_mul,
      RCLike.norm_conj, ih, ih, mul_one]

private lemma iterMulDeriv_eq_one_of_exists_zero {d : ℕ} {G : Type*} [AddCommGroup G]
    {u : G → ℂ} (hu : ∀ x, ‖u x‖ = 1) {h : Fin d → G} (h0 : ∃ j : Fin d, h j = 0) :
    AddCommGroup.iterMulDeriv h u = 1 := by
  induction d with
  | zero => exact (Fin.elim0 h0.choose)
  | succ d ih =>
    rw [AddCommGroup.iterMulDeriv_succ]
    by_cases hlast : h (Fin.last d) = 0
    · ext x
      rw [hlast, AddCommGroup.mulDeriv_zero_step, norm_iterMulDeriv_eq_one hu (Fin.init h) x]
      simp
    · obtain ⟨j, hj⟩ := h0
      have hjlt : j.val < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
        (fun heq ↦ hlast ((Fin.ext heq : j = Fin.last d) ▸ hj))
      rw [ih ⟨⟨j.val, hjlt⟩, by simpa [Fin.init] using hj⟩, AddCommGroup.mulDeriv_one_right]

private lemma iterMulDeriv_const_one_zmod2 (ζ : ℂ) (k : ℕ) :
    let g : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else ζ
    AddCommGroup.iterMulDeriv (fun _ : Fin (k + 1) ↦ (1 : ZMod 2)) g 0 =
        AddCommGroup.parityConj k (ζ ^ (2 ^ k)) ∧
      AddCommGroup.iterMulDeriv (fun _ : Fin (k + 1) ↦ (1 : ZMod 2)) g 1 =
        AddCommGroup.parityConj (k + 1) (ζ ^ (2 ^ k)) := by
  intro g
  induction k with
  | zero =>
    constructor
    · simp [g, AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply]
    · simp [g, AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply,
        show (1 : ZMod 2) + 1 = 0 by decide]
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hinit : Fin.init (fun _ : Fin (k + 2) ↦ (1 : ZMod 2)) =
        fun _ : Fin (k + 1) ↦ (1 : ZMod 2) := rfl
    have hconj_step (m : ℕ) (z : ℂ) :
        starRingEnd ℂ (AddCommGroup.parityConj m z) = AddCommGroup.parityConj (m + 1) z := by
      rw [add_comm, AddCommGroup.parityConj_add, AddCommGroup.parityConj_one]
    have hpc_add2 (m : ℕ) (z : ℂ) :
        AddCommGroup.parityConj (m + 2) z = AddCommGroup.parityConj m z := by
      rw [AddCommGroup.parityConj_add, AddCommGroup.parityConj_of_even ⟨1, rfl⟩]
    constructor
    · rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply, hinit, zero_add,
        ih1, ih0, hconj_step, ← AddCommGroup.parityConj_mul_right, ← pow_add,
        ← two_mul, ← pow_succ']
    · rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply, hinit,
        show (1 : ZMod 2) + 1 = 0 by decide, ih0, ih1, hconj_step, hpc_add2,
        ← AddCommGroup.parityConj_mul_right, ← pow_add, ← two_mul, ← pow_succ', hpc_add2]

private lemma gowersBoxDiag_re_omegaRoot_zmod2 {d : ℕ} (hd : 1 ≤ d) (m a : ℕ) :
    (AddCommGroup.gowersBoxDiag d (fun x : ZMod 2 ↦ omegaRoot m ^ (a * x.val))).re =
      1 - (1 - Real.cos (2 * Real.pi * ((a * 2 ^ (d - 1) : ℕ) : ℝ) / (m : ℝ))) /
        (2 : ℝ) ^ d := by
  let g : ZMod 2 → ℂ := fun x ↦ omegaRoot m ^ (a * x.val)
  have hg_norm (x : ZMod 2) : ‖g x‖ = 1 := by simp [g, norm_pow, norm_omegaRoot]
  have hg_eq : g = fun x : ZMod 2 ↦ if x = 0 then 1 else omegaRoot m ^ a := by
    ext x
    have hx : x = 0 ∨ x = 1 := by
      revert x; decide
    rcases hx with rfl | rfl
    · simp [g]
    · have hne : (1 : ZMod 2) ≠ 0 := by decide
      have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
      simp [g, hne, hv1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hdiag_real :
      AddCommGroup.parityConj (k + 1) (AddCommGroup.gowersBoxDiag (k + 1) g) =
        AddCommGroup.gowersBoxDiag (k + 1) g := by
    rw [← AddCommGroup.ofReal_gowersBoxDiag_re hd g]
    simp only [AddCommGroup.parityConj_def]
    split_ifs <;> simp
  have hexp_eq :
      AddCommGroup.gowersBoxDiag (k + 1) g =
        𝔼 h : (Fin (k + 1) → ZMod 2), 𝔼 x : ZMod 2, AddCommGroup.iterMulDeriv h g x := by
    rw [← hdiag_real, ← AddCommGroup.expect_iterMulDeriv_eq_parityConj_gowersBoxDiag,
      Finset.expect_comm]
  let h1 : Fin (k + 1) → ZMod 2 := fun _ ↦ 1
  have h_one_avg :
      (𝔼 x : ZMod 2, AddCommGroup.iterMulDeriv h1 g x) =
        (Real.cos (2 * Real.pi * ((a * 2 ^ k : ℕ) : ℝ) / (m : ℝ)) : ℂ) := by
    rw [hg_eq]
    obtain ⟨hv0, hv1⟩ := iterMulDeriv_const_one_zmod2 (omegaRoot m ^ a) k
    have hsum :
        (𝔼 x : ZMod 2, AddCommGroup.iterMulDeriv h1
            (fun x : ZMod 2 ↦ if x = 0 then 1 else omegaRoot m ^ a) x) =
          (AddCommGroup.parityConj k ((omegaRoot m ^ a) ^ (2 ^ k)) +
            AddCommGroup.parityConj (k + 1) ((omegaRoot m ^ a) ^ (2 ^ k))) / 2 := by
      rw [Finset.expect_eq_sum_div_card]
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
        Finset.card_pair (by decide : (0 : ZMod 2) ≠ 1)]
      push_cast
      rw [hv0, hv1]
    rw [hsum]
    have hstep :
        AddCommGroup.parityConj (k + 1) ((omegaRoot m ^ a) ^ (2 ^ k)) =
          starRingEnd ℂ (AddCommGroup.parityConj k ((omegaRoot m ^ a) ^ (2 ^ k))) := by
      rw [add_comm, AddCommGroup.parityConj_add, AddCommGroup.parityConj_one]
    have hre_pc (z : ℂ) : (AddCommGroup.parityConj k z).re = z.re := by
      simp only [AddCommGroup.parityConj_def]
      split_ifs <;> simp
    rw [hstep, Complex.add_conj, hre_pc, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    have hpow :
        (omegaRoot m ^ a) ^ (2 ^ k) =
          Complex.exp (((2 * Real.pi * ((a * 2 ^ k : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← pow_mul, omegaRoot_pow]
      congr 1
      push_cast
      ring
    rw [hpow, Complex.exp_ofReal_mul_I_re]
  have h_other_avg (h : Fin (k + 1) → ZMod 2) (hne : h ≠ h1) :
      (𝔼 x : ZMod 2, AddCommGroup.iterMulDeriv h g x) = 1 := by
    have hex0 : ∃ j : Fin (k + 1), h j = 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext j
      generalize hv : h j = v
      fin_cases v
      · exact absurd hv (hall j)
      · rfl
    rw [iterMulDeriv_eq_one_of_exists_zero hg_norm hex0]
    simp
  have hsum_h :
      AddCommGroup.gowersBoxDiag (k + 1) g =
        ((((2 : ℝ) ^ (k + 1) - 1 +
          Real.cos (2 * Real.pi * ((a * 2 ^ k : ℕ) : ℝ) / (m : ℝ))) /
            (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    rw [hexp_eq, Finset.expect_eq_sum_div_card]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1) → ZMod 2))
      (fun h ↦ 𝔼 x : ZMod 2, AddCommGroup.iterMulDeriv h g x) (Finset.mem_univ h1)
    rw [← hsplit, h_one_avg]
    have herase :
        ∑ h ∈ Finset.univ.erase h1, (𝔼 x : ZMod 2, AddCommGroup.iterMulDeriv h g x) =
          ((2 : ℝ) ^ (k + 1) - 1 : ℂ) := by
      rw [Finset.sum_congr rfl fun h hh ↦ h_other_avg h (Finset.mem_erase.mp hh).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ h1),
        Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simp only [nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      push_cast
      rfl
    rw [herase, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  rw [hsum_h, Complex.ofReal_re]
  have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  field_simp [h2ne]
  ring

private lemma one_sub_cos_ge_of_odd {m a : ℕ} (hm : Odd m) (ha1 : 1 ≤ a) (ham : a < m) (k : ℕ) :
    8 / (m : ℝ) ^ 2 ≤
      1 - Real.cos (2 * Real.pi * ((a * 2 ^ k : ℕ) : ℝ) / (m : ℝ)) := by
  have hm3 : 3 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcop : Nat.Coprime m (2 ^ k) := (Nat.coprime_two_right.mpr hm).pow_right k
  have hndvd : ¬ m ∣ (a * 2 ^ k) := fun hdvd ↦
    absurd (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd)) (by omega)
  let N := a * 2 ^ k
  let r := N % m
  have hr_pos : 1 ≤ r := by
    have hr0 : r ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr_lt : r < m := Nat.mod_lt N (by omega)
  have hcos_eq :
      Real.cos (2 * Real.pi * (N : ℝ) / (m : ℝ)) =
        Real.cos (2 * Real.pi * (r : ℝ) / (m : ℝ)) := by
    have hdiv : (N : ℝ) = (m : ℝ) * ((N / m : ℕ) : ℝ) + (r : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N m).symm
    have harg :
        2 * Real.pi * (N : ℝ) / (m : ℝ) =
          2 * Real.pi * (r : ℝ) / (m : ℝ) + ((N / m : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hdiv]
      field_simp [hmpos.ne']
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  rw [hcos_eq]
  have hcos_le :
      Real.cos (2 * Real.pi * (r : ℝ) / (m : ℝ)) ≤ Real.cos (2 * Real.pi / (m : ℝ)) := by
    have hlow : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi * (r : ℝ) / (m : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      calc
        2 * Real.pi / (m : ℝ) = (2 * Real.pi / (m : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (2 * Real.pi / (m : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = 2 * Real.pi * (r : ℝ) / (m : ℝ) := by ring
    have hbase_le_pi : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hmpos]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      nlinarith [Real.pi_pos]
    by_cases hle : 2 * Real.pi * (r : ℝ) / (m : ℝ) ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, hbase_le_pi⟩ ⟨by positivity, hle⟩ hlow
    · push Not at hle
      rw [← Real.cos_two_pi_sub]
      have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by
        have h1 : (r : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ m - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
      have hlow' : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi - 2 * Real.pi * (r : ℝ) / (m : ℝ) := by
        have h1 : 2 * Real.pi * (r : ℝ) / (m : ℝ) ≤ 2 * Real.pi * ((m : ℝ) - 1) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity)) hmpos.le
        have h2 : 2 * Real.pi * ((m : ℝ) - 1) / (m : ℝ) = 2 * Real.pi - 2 * Real.pi / (m : ℝ) := by
          field_simp [hmpos.ne']
        linarith
      have h2pi_m_nonneg : 0 ≤ 2 * Real.pi / (m : ℝ) := by positivity
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨h2pi_m_nonneg, hbase_le_pi⟩ ⟨by linarith, by linarith⟩ hlow'
  have hsin_lb : 2 / (m : ℝ) ≤ Real.sin (Real.pi / (m : ℝ)) := by
    have hx1 : Real.pi / (m : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by exact_mod_cast (by omega : 2 ≤ m))
    have hmul := Real.mul_le_sin (by positivity) hx1
    have hsimp : 2 / Real.pi * (Real.pi / (m : ℝ)) = 2 / (m : ℝ) := by
      field_simp [Real.pi_ne_zero, hmpos.ne']
    rwa [hsimp] at hmul
  have hcos_sin :
      1 - Real.cos (2 * Real.pi / (m : ℝ)) = 2 * Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
    have h2 : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (Real.pi / (m : ℝ))]
  have hsq : (2 / (m : ℝ)) ^ 2 ≤ Real.sin (Real.pi / (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin_lb 2
  calc
    8 / (m : ℝ) ^ 2 = 2 * (2 / (m : ℝ)) ^ 2 := by ring
    _ ≤ 2 * Real.sin (Real.pi / (m : ℝ)) ^ 2 := by linarith
    _ = 1 - Real.cos (2 * Real.pi / (m : ℝ)) := hcos_sin.symm
    _ ≤ 1 - Real.cos (2 * Real.pi * (r : ℝ) / (m : ℝ)) := by linarith

/-- **Theorem 3.1**: For any odd modulus $m \in \mathbb{N}$, there is a constant $c > 0$
depending only on $m$ such that every nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$
of degree $< d$ (with $d \ge 1$) has correlation at most $\exp(-c n / 4^d)$ with
$\omega_m^{a(x_1 + \dots + x_n)}$ for every $a \in \{1, \dots, m - 1\}$. -/
theorem theorem_3_1 (m : ℕ) (hm : Odd m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ), 1 ≤ d →
        ∀ (f : (Fin n → ZMod 2) → UnitAddCircle), IsNonclassicalPolyOfDegLe 2 n (d - 1) f →
          ∀ (a : ℕ), 1 ≤ a → a < m →
            ‖𝔼 x : Fin n → ZMod 2,
              torusChar (f x) * omegaRoot m ^ (a * hammingWeight x)‖ ≤
                Real.exp (-c * (n : ℝ) / (4 : ℝ) ^ d) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by rcases hm with ⟨t, rfl⟩; positivity
  refine ⟨8 / (m : ℝ) ^ 2, by positivity, fun n d hd f hf a ha1 ham ↦ ?_⟩
  let g : ZMod 2 → ℂ := fun x ↦ omegaRoot m ^ (a * x.val)
  have h1 :
      ‖𝔼 x : Fin n → ZMod 2,
          torusChar (f x) * omegaRoot m ^ (a * hammingWeight x)‖ ≤
        (AddCommGroup.gowersNorm d g) ^ n := by
    have heq :
        (fun x : Fin n → ZMod 2 ↦ torusChar (f x) * omegaRoot m ^ (a * hammingWeight x)) =
          fun x ↦ (∏ i : Fin n, g (x i)) * torusChar (f x) := by
      ext x
      rw [mul_comm]
      congr 1
      have hhw : hammingWeight x = ∑ i : Fin n, (x i).val := rfl
      rw [hhw]
      simp only [g, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    rw [heq, ← AddCommGroup.gowersNorm_one_eq_norm_expect]
    calc
      AddCommGroup.gowersNorm 1 (fun x ↦ (∏ i : Fin n, g (x i)) * torusChar (f x))
          ≤ AddCommGroup.gowersNorm d (fun x ↦ (∏ i : Fin n, g (x i)) * torusChar (f x)) :=
            AddCommGroup.gowersNorm_one_le hd _
      _ = AddCommGroup.gowersNorm d (fun x : Fin n → ZMod 2 ↦ ∏ i : Fin n, g (x i)) :=
            gowersNorm_mul_torusChar_eq hd _ hf
      _ = ∏ _i : Fin n, AddCommGroup.gowersNorm d g := gowersNorm_pi_prod hd (fun _ ↦ g)
      _ = (AddCommGroup.gowersNorm d g) ^ n := by simp
  have hdiag_le :
      (AddCommGroup.gowersBoxDiag d g).re ≤ Real.exp (-(8 / (m : ℝ) ^ 2) / (2 : ℝ) ^ d) := by
    rw [gowersBoxDiag_re_omegaRoot_zmod2 hd m a]
    have hdiv :
        (8 / (m : ℝ) ^ 2) / (2 : ℝ) ^ d ≤
          (1 - Real.cos (2 * Real.pi * ((a * 2 ^ (d - 1) : ℕ) : ℝ) / (m : ℝ))) /
            (2 : ℝ) ^ d :=
      div_le_div_of_nonneg_right (one_sub_cos_ge_of_odd hm ha1 ham (d - 1)) (by positivity)
    calc
      1 - (1 - Real.cos (2 * Real.pi * ((a * 2 ^ (d - 1) : ℕ) : ℝ) / (m : ℝ))) / (2 : ℝ) ^ d
          ≤ -(8 / (m : ℝ) ^ 2) / (2 : ℝ) ^ d + 1 := by rw [neg_div]; linarith
      _ ≤ Real.exp (-(8 / (m : ℝ) ^ 2) / (2 : ℝ) ^ d) := Real.add_one_le_exp _
  have hgn_pow :
      (AddCommGroup.gowersNorm d g) ^ n ≤
        Real.exp (-(8 / (m : ℝ) ^ 2) * (n : ℝ) / (4 : ℝ) ^ d) := by
    rw [AddCommGroup.gowersNorm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (AddCommGroup.gowersBoxDiag_re_nonneg hd g)]
    calc
      (AddCommGroup.gowersBoxDiag d g).re ^ ((1 : ℝ) / (2 ^ d : ℝ) * (n : ℝ))
          ≤ (Real.exp (-(8 / (m : ℝ) ^ 2) / (2 : ℝ) ^ d)) ^
              ((1 : ℝ) / (2 ^ d : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow (AddCommGroup.gowersBoxDiag_re_nonneg hd g) hdiag_le (by positivity)
      _ = Real.exp (-(8 / (m : ℝ) ^ 2) / (2 : ℝ) ^ d * ((1 : ℝ) / (2 ^ d : ℝ) * (n : ℝ))) := by
            rw [← Real.exp_mul]
      _ = Real.exp (-(8 / (m : ℝ) ^ 2) * (n : ℝ) / (4 : ℝ) ^ d) := by
            congr 1
            have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
            rw [h4]
            ring
  exact h1.trans hgn_pow

private def boolToZModTwoEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) where
  toFun := boolToZMod (m := 2)
  invFun x i := decide (x i = 1)
  left_inv b := by
    ext i
    have hbi' : boolToZMod (m := 2) b i = if b i then 1 else 0 := rfl
    change decide (boolToZMod (m := 2) b i = 1) = b i
    rw [hbi']
    cases hbi : b i <;> simp
  right_inv x := by
    ext i
    have hbi' : boolToZMod (m := 2) (fun i ↦ decide (x i = 1)) i =
        if decide (x i = 1) then 1 else 0 := rfl
    rw [hbi']
    have hv : x i = 0 ∨ x i = 1 := by
      generalize x i = v; revert v; decide
    rcases hv with h | h <;> simp [h]

/-- Equivalence between uniform expectation over `{0, 1}^n` (`Fin n → Bool`) and uniform
expectation over `Fin n → ZMod 2`. -/
theorem expect_boolToZMod_eq {n : ℕ} (F : (Fin n → ZMod 2) → ℂ) :
    (𝔼 b : Fin n → Bool, F (boolToZMod b)) = 𝔼 x : Fin n → ZMod 2, F x :=
  Fintype.expect_equiv (boolToZModTwoEquiv n) _ _ fun _ ↦ rfl

/-- Boolean-hypercube form of Theorem 3.1 (via `boolToZMod` and `boolWeight`). -/
theorem theorem_3_1_bool (m : ℕ) (hm : Odd m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ), 1 ≤ d →
        ∀ (f : (Fin n → ZMod 2) → UnitAddCircle), IsNonclassicalPolyOfDegLe 2 n (d - 1) f →
          ∀ (a : ℕ), 1 ≤ a → a < m →
            ‖𝔼 b : Fin n → Bool,
              torusChar (f (boolToZMod b)) * omegaRoot m ^ (a * boolWeight b)‖ ≤
                Real.exp (-c * (n : ℝ) / (4 : ℝ) ^ d) := by
  obtain ⟨c, hc, hbound⟩ := theorem_3_1 m hm
  refine ⟨c, hc, fun n d hd f hf a ha1 ham ↦ ?_⟩
  have heq :
      (𝔼 b : Fin n → Bool,
          torusChar (f (boolToZMod b)) * omegaRoot m ^ (a * boolWeight b)) =
        𝔼 x : Fin n → ZMod 2, torusChar (f x) * omegaRoot m ^ (a * hammingWeight x) := by
    rw [← expect_boolToZMod_eq]
    refine Finset.expect_congr rfl fun b _ ↦ ?_
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [hammingWeight_boolToZMod b]
  rw [heq]
  exact hbound n d hd f hf a ha1 ham

/-! ### Section 3: Theorem 3.2 (Logarithmic-Degree Approximation of Modular Sums) -/

private lemma norm_exp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq :
      ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hhalf : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (t / 2)
      have h2 := Real.cos_sq_add_sin_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      linarith
    rw [mul_pow, sq_abs]
    nlinarith
  have heq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
    nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1),
      abs_nonneg (Real.sin (t / 2))]
  rw [heq]
  calc
    2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |t| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring

private lemma isGroupPolynomialOfDegLe_sum {Y G ι : Type*} [AddCommMonoid Y] [AddCommGroup G]
    {d : ℕ} (s : Finset ι) {f : ι → Y → G}
    (hf : ∀ i ∈ s, GroupPolynomial.IsGroupPolynomialOfDegLe d (f i)) :
    GroupPolynomial.IsGroupPolynomialOfDegLe d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isNonclassicalPolyOfDegLe_linear_hammingWeight {n k : ℕ} (hk : 1 ≤ k) (A : ℤ) :
    IsNonclassicalPolyOfDegLe 2 n k
      (fun x : Fin n → ZMod 2 ↦
        (((A * (hammingWeight x : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k : UnitAddCircle)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmono (j : Fin n) :
      GroupPolynomial.IsGroupPolynomialOfDegLe k
        (MultilinearMap.nonClassicalMonomial 2 k (Pi.single j 1)) := by
    apply MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial
    simp [hk]
  have hsum :
      GroupPolynomial.IsGroupPolynomialOfDegLe k
        (A • ∑ j : Fin n, MultilinearMap.nonClassicalMonomial 2 k (Pi.single j 1)) :=
    (isGroupPolynomialOfDegLe_sum Finset.univ fun j _ ↦ hmono j).smul A
  convert hsum using 1
  ext x
  simp only [Pi.smul_apply, Finset.sum_apply, MultilinearMap.nonClassicalMonomial_apply]
  have hterm (j : Fin n) :
      (((∏ i : Fin n, ((x i).val : ℤ) ^ (Pi.single j (1 : ℕ) i) : ℤ) : ℝ) /
          ((2 : ℕ) : ℝ) ^ ((k - ∑ i : Fin n, Pi.single j (1 : ℕ) i) / (2 - 1) + 1) :
            UnitAddCircle) =
        ((((x j).val : ℝ) / (2 : ℝ) ^ k : ℝ) : UnitAddCircle) := by
    have hprod : (∏ i : Fin n, ((x i).val : ℤ) ^ (Pi.single j (1 : ℕ) i)) = ((x j).val : ℤ) := by
      rw [Finset.prod_eq_single j]
      · simp [Pi.single_eq_same]
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hsum1 : ∑ i : Fin n, Pi.single j (1 : ℕ) i = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same]
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hexp : (k - ∑ i : Fin n, Pi.single j (1 : ℕ) i) / (2 - 1) + 1 = k := by
      rw [hsum1]
      omega
    rw [hprod, hexp]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  rw [← QuotientAddGroup.mk_sum, ← AddCircle.coe_zsmul]
  congr 1
  simp only [hammingWeight, zsmul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Theorem 3.2**: There is an absolute constant $C$ such that for every odd $m$, every
$a \in \{1, \dots, m - 1\}$, every $n \in \mathbb{N}$, and every $\varepsilon > 0$, there exists a
nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$ of degree at most
$\lfloor \log_2((n + m) / \varepsilon) + C \rfloor$ such that
$\bigl|\mathbb{E}_{x \in \mathbb{F}_2^n}[e(f(x))\,\omega_m^{a(x_1 + \dots + x_n)}] - 1\bigr|
\le \varepsilon$. -/
theorem theorem_3_2 :
    ∃ C : ℝ, ∀ (m : ℕ), Odd m → ∀ (a : ℕ), 1 ≤ a → a < m →
      ∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ∃ f : (Fin n → ZMod 2) → UnitAddCircle,
          IsNonclassicalPolyOfDegLe 2 n
            (Nat.floor (Real.logb 2 ((n + m : ℝ) / ε) + C)) f ∧
          ‖(𝔼 x : Fin n → ZMod 2,
            torusChar (f x) * omegaRoot m ^ (a * hammingWeight x)) - 1‖ ≤ ε := by
  refine ⟨4, fun m hm a ha1 ham n ε hε ↦ ?_⟩
  have hm3 : 3 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  by_cases hε2 : 2 ≤ ε
  · refine ⟨0, (GroupPolynomial.isGroupPolynomialOfDegLe_zero 0).mono (Nat.zero_le _), ?_⟩
    change ‖(𝔼 x : Fin n → ZMod 2, torusChar 0 * omegaRoot m ^ (a * hammingWeight x)) - 1‖ ≤ ε
    have hnorm1 :
        ‖𝔼 x : Fin n → ZMod 2,
            torusChar (0 : UnitAddCircle) * omegaRoot m ^ (a * hammingWeight x)‖ ≤ 1 := by
      rw [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
      have hcard : (0 : ℝ) < ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by simp
      rw [div_le_one hcard]
      calc
        ‖∑ x : Fin n → ZMod 2,
            torusChar 0 * omegaRoot m ^ (a * hammingWeight x)‖
            ≤ ∑ x : Fin n → ZMod 2,
                ‖torusChar 0 * omegaRoot m ^ (a * hammingWeight x)‖ := norm_sum_le _ _
        _ = ∑ _x : Fin n → ZMod 2, (1 : ℝ) :=
              Finset.sum_congr rfl fun x _ ↦ by simp [torusChar_zero, norm_omegaRoot]
        _ = ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by simp
    have htri := norm_sub_le
      (𝔼 x : Fin n → ZMod 2, torusChar 0 * omegaRoot m ^ (a * hammingWeight x)) 1
    simp only [norm_one] at htri
    linarith
  · push Not at hε2
    let X : ℝ := 2 * Real.pi * (n + m : ℝ) / ε
    have hX_gt2 : 2 < X := by
      have hnm3 : (3 : ℝ) ≤ (n + m : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + m)
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [show X = 2 * Real.pi * (n + m : ℝ) / ε from rfl, lt_div_iff₀ hε]
      nlinarith
    have hlog_gt1 : 1 < Real.logb 2 X := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hX_gt2
    let k : ℕ := Nat.ceil (Real.logb 2 X)
    have hk1 : 1 ≤ k := by
      have hk_pos : (1 : ℝ) < (k : ℝ) := hlog_gt1.trans_le (Nat.le_ceil _)
      exact_mod_cast hk_pos.le
    have hk_le_floor : k ≤ Nat.floor (Real.logb 2 ((n + m : ℝ) / ε) + 4) := by
      apply Nat.le_floor
      have hceil : (k : ℝ) < Real.logb 2 X + 1 := Nat.ceil_lt_add_one (by linarith)
      have hlog_split :
          Real.logb 2 X = Real.logb 2 (2 * Real.pi) + Real.logb 2 ((n + m : ℝ) / ε) := by
        have hX_eq : X = (2 * Real.pi) * ((n + m : ℝ) / ε) := by simp only [X]; ring
        rw [hX_eq, Real.logb_mul (by positivity) (by positivity)]
      have hlog2pi : Real.logb 2 (2 * Real.pi) < 3 := by
        have h2pi8 : 2 * Real.pi < (2 : ℝ) ^ (3 : ℕ) := by
          have := Real.pi_lt_four
          norm_num
          linarith
        calc
          Real.logb 2 (2 * Real.pi) < Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
            Real.logb_lt_logb (by norm_num) (by positivity) h2pi8
          _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      linarith
    have hpow_ge : X ≤ (2 : ℝ) ^ k := by
      calc
        X = (2 : ℝ) ^ (Real.logb 2 X) :=
          (Real.rpow_logb (by positivity) (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
    let r : ℕ := (a * 2 ^ k) % m
    let A : ℤ := -(((a * 2 ^ k) / m : ℕ) : ℤ)
    let f : (Fin n → ZMod 2) → UnitAddCircle :=
      fun x ↦ (((A * (hammingWeight x : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k : UnitAddCircle)
    refine ⟨f, (isNonclassicalPolyOfDegLe_linear_hammingWeight hk1 A).mono hk_le_floor, ?_⟩
    have hAm : (A : ℝ) * (m : ℝ) + (a : ℝ) * (2 : ℝ) ^ k = (r : ℝ) := by
      have hreal : (m : ℝ) * (((a * 2 ^ k) / m : ℕ) : ℝ) + (r : ℝ) = (a : ℝ) * (2 : ℝ) ^ k := by
        exact_mod_cast Nat.div_add_mod (a * 2 ^ k) m
      simp only [A, Int.cast_neg, Int.cast_natCast]
      linarith
    have hpt (x : Fin n → ZMod 2) :
        ‖torusChar (f x) * omegaRoot m ^ (a * hammingWeight x) - 1‖ ≤ ε := by
      let θ : ℝ := (r : ℝ) * (hammingWeight x : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k)
      have hprod :
          torusChar (f x) * omegaRoot m ^ (a * hammingWeight x) =
            Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
        rw [omegaRoot_pow_eq_torusChar, ← torusChar_add]
        have hsum_real :
            ((A * (hammingWeight x : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k +
              ((a * hammingWeight x : ℕ) : ℝ) / (m : ℝ) = θ := by
          simp only [θ, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [hmpos.ne', h2k]
          linear_combination (hammingWeight x : ℝ) * hAm
        have hadd_coe :
            f x + ((((a * hammingWeight x : ℕ) : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) =
              (θ : UnitAddCircle) := by
          simp only [f]
          rw [← QuotientAddGroup.mk_add, hsum_real]
        rw [hadd_coe, torusChar_coe]
        congr 1
        push_cast
        ring
      rw [hprod]
      have hw_le : (hammingWeight x : ℝ) ≤ (n : ℝ) := by
        have hnat : hammingWeight x ≤ n := by
          calc
            hammingWeight x = ∑ i : Fin n, (x i).val := rfl
            _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by
              have hi : (x i).val < 2 := ZMod.val_lt (x i)
              omega
            _ = n := by simp
        exact_mod_cast hnat
      have hr_le : (r : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.mod_lt (a * 2 ^ k) (by omega : 0 < m)).le
      have hθ_le : θ ≤ (n + m : ℝ) / (2 : ℝ) ^ k := by
        have h1 : (r : ℝ) * (hammingWeight x : ℝ) ≤ (m : ℝ) * (n + m : ℝ) := by
          calc
            (r : ℝ) * (hammingWeight x : ℝ) ≤ (m : ℝ) * (n : ℝ) :=
              mul_le_mul hr_le hw_le (by positivity) hmpos.le
            _ ≤ (m : ℝ) * (n + m : ℝ) := by nlinarith
        calc
          θ = (r : ℝ) * (hammingWeight x : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k) := rfl
          _ ≤ (m : ℝ) * (n + m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          _ = (n + m : ℝ) / (2 : ℝ) ^ k := mul_div_mul_left _ _ hmpos.ne'
      calc
        ‖Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ |2 * Real.pi * θ| := norm_exp_ofReal_mul_I_sub_one_le _
        _ = 2 * Real.pi * θ := abs_of_nonneg (by positivity)
        _ ≤ 2 * Real.pi * ((n + m : ℝ) / (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hθ_le (by positivity)
        _ = (2 * Real.pi * (n + m : ℝ)) / (2 : ℝ) ^ k := by ring
        _ ≤ ε := by
            rw [div_le_iff₀ (by positivity)]
            have := (div_le_iff₀ hε).mp hpow_ge
            linarith
    have hsub :
        (𝔼 x : Fin n → ZMod 2,
            torusChar (f x) * omegaRoot m ^ (a * hammingWeight x)) - 1 =
          𝔼 x : Fin n → ZMod 2,
            (torusChar (f x) * omegaRoot m ^ (a * hammingWeight x) - 1) := by
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    rw [hsub, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
    have hcard : (0 : ℝ) < ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by simp
    rw [div_le_iff₀ hcard]
    calc
      ‖∑ x : Fin n → ZMod 2,
          (torusChar (f x) * omegaRoot m ^ (a * hammingWeight x) - 1)‖
          ≤ ∑ x : Fin n → ZMod 2,
              ‖torusChar (f x) * omegaRoot m ^ (a * hammingWeight x) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin n → ZMod 2, ε := Finset.sum_le_sum fun x _ ↦ hpt x
      _ = ε * ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by simp [mul_comm]

/-- Degree-function form of Theorem 3.2 when $\varepsilon \le n + m$. -/
theorem theorem_3_2_nonclassicalDeg :
    ∃ C : ℝ, ∀ (m : ℕ), Odd m → ∀ (a : ℕ), 1 ≤ a → a < m →
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ (n + m : ℝ) →
        ∃ f : (Fin n → ZMod 2) → UnitAddCircle,
          GroupPolynomial.IsGroupPolynomial f ∧
          (nonclassicalDeg 2 n f : ℝ) ≤ Real.logb 2 ((n + m : ℝ) / ε) + C ∧
          ‖(𝔼 x : Fin n → ZMod 2,
            torusChar (f x) * omegaRoot m ^ (a * hammingWeight x)) - 1‖ ≤ ε := by
  obtain ⟨C, hC⟩ := theorem_3_2
  refine ⟨max C 0, fun m hm a ha1 ham n ε hε hεle ↦ ?_⟩
  obtain ⟨f, hfdeg, herr⟩ := hC m hm a ha1 ham n ε hε
  have hlog0 : 0 ≤ Real.logb 2 ((n + m : ℝ) / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hεle)
  have hdeg_le : nonclassicalDeg 2 n f ≤ Nat.floor (Real.logb 2 ((n + m : ℝ) / ε) + C) :=
    hfdeg.groupPolynomialDegree_le
  have hcast : (nonclassicalDeg 2 n f : ℝ) ≤ Real.logb 2 ((n + m : ℝ) / ε) + max C 0 := by
    by_cases hnonneg : 0 ≤ Real.logb 2 ((n + m : ℝ) / ε) + C
    · calc
        (nonclassicalDeg 2 n f : ℝ)
            ≤ (Nat.floor (Real.logb 2 ((n + m : ℝ) / ε) + C) : ℝ) := by exact_mod_cast hdeg_le
        _ ≤ Real.logb 2 ((n + m : ℝ) / ε) + C := Nat.floor_le hnonneg
        _ ≤ Real.logb 2 ((n + m : ℝ) / ε) + max C 0 := by linarith [le_max_left C 0]
    · push Not at hnonneg
      have hfl0 : Nat.floor (Real.logb 2 ((n + m : ℝ) / ε) + C) = 0 :=
        Nat.floor_eq_zero.mpr (by linarith)
      have hd0 : nonclassicalDeg 2 n f = 0 := Nat.eq_zero_of_le_zero (hfl0 ▸ hdeg_le)
      rw [hd0, Nat.cast_zero]
      linarith [le_max_right C 0]
  exact ⟨f, hfdeg.isGroupPolynomial, hcast, herr⟩

/-! ### Section 1.2: Theorem 1.1 (Mod-3 Specialization) -/

/-- **Theorem 1.1 (Upper bound)**: Every nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$
of degree at most $d$ has correlation at most $\exp(-c n / 4^d)$ with
$\omega_3^{x_1 + \dots + x_n}$ for an absolute constant $c > 0$. -/
theorem theorem_1_1_upper :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ) (f : (Fin n → ZMod 2) → UnitAddCircle),
        IsNonclassicalPolyOfDegLe 2 n d f →
        ‖𝔼 x : Fin n → ZMod 2,
          torusChar (f x) * omegaRoot 3 ^ hammingWeight x‖ ≤
            Real.exp (-c * (n : ℝ) / (4 : ℝ) ^ d) := by
  obtain ⟨c, hc, h31⟩ := theorem_3_1 3 ⟨1, rfl⟩
  refine ⟨c / 4, by positivity, fun n d f hf ↦ ?_⟩
  have h := h31 n (d + 1) (Nat.le_add_left 1 d) f (by simpa using hf) 1 (le_refl 1) (by decide)
  simpa only [one_mul] using h.trans_eq (by congr 1; rw [pow_succ]; ring)

/-- **Theorem 1.1 (Lower bound / tightness)**: For every $n \in \mathbb{N}$ and $\varepsilon > 0$,
there exists a nonclassical polynomial $f : \mathbb{F}_2^n \to \mathbb{T}$ of degree at most
$\lfloor \log_2((n + 3) / \varepsilon) + C \rfloor$ whose correlation with
$\omega_3^{x_1 + \dots + x_n}$ is within $\varepsilon$ of $1$ (in particular, has real part
at least $1 - \varepsilon$). -/
theorem theorem_1_1_lower :
    ∃ C : ℝ, ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      ∃ f : (Fin n → ZMod 2) → UnitAddCircle,
        IsNonclassicalPolyOfDegLe 2 n
          (Nat.floor (Real.logb 2 ((n + 3 : ℝ) / ε) + C)) f ∧
        ‖(𝔼 x : Fin n → ZMod 2,
          torusChar (f x) * omegaRoot 3 ^ hammingWeight x) - 1‖ ≤ ε ∧
        1 - ε ≤ (𝔼 x : Fin n → ZMod 2,
          torusChar (f x) * omegaRoot 3 ^ hammingWeight x).re := by
  obtain ⟨C, h32⟩ := theorem_3_2
  refine ⟨C, fun n ε hε ↦ ?_⟩
  obtain ⟨f, hfdeg, herr⟩ := h32 3 ⟨1, rfl⟩ 1 (le_refl 1) (by decide) n ε hε
  simp only [Nat.cast_ofNat, one_mul] at hfdeg herr
  refine ⟨f, hfdeg, herr, ?_⟩
  have hre :
      1 - (𝔼 x : Fin n → ZMod 2,
          torusChar (f x) * omegaRoot 3 ^ hammingWeight x).re ≤
        ‖(𝔼 x : Fin n → ZMod 2,
          torusChar (f x) * omegaRoot 3 ^ hammingWeight x) - 1‖ := by
    have h1 := Complex.re_le_norm
      (1 - 𝔼 x : Fin n → ZMod 2, torusChar (f x) * omegaRoot 3 ^ hammingWeight x)
    rw [norm_sub_rev] at h1
    simpa using h1
  linarith

end

end Papers.lipics_ccc_2015_72
