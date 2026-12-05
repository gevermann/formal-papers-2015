/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, "Quadratic polynomials of small
   modulus cannot represent OR", arXiv:1509.08896, https://arxiv.org/abs/1509.08896. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_08896.ZeroCount

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units

/-!
# Proof of the Main Theorem (Section 5, Theorem 1.2)

This module proves **Theorem 1.2 (`thm:main`)** of Holden Lee, *"Quadratic polynomials of small
modulus cannot represent OR"* (`arXiv:1509.08896`) unconditionally under standard Lean axioms:

* `quadratic_small_modulus_cannot_represent_or` (**Theorem 1.2, `thm:main`**): there exists a
  universal constant `C > 0` (`C = 100`) such that if `m ≥ 1` has `d = m.primeFactorsList.length`
  prime factors counted with multiplicity and `f ∈ lowDegree (ZMod m) (Fin n) 2` weakly represents
  `orFunc n`, then `n ≤ m ^ (C * d) ≤ m ^ (C * log₂ m)`.
* Unconditional non-degenerate joint-hypothesis non-vacuity witnesses (`main_theorem_nonvacuous`,
  `thm_2soln_nonvacuous`, `thm_rigid_nonvacuous`).
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped BigOperators Matrix

/-! ### 1. Arithmetic and prime-power-pair helpers -/

/-- Elementary bound `(log₂ n) ^ d ≤ (4 * d) ^ d * n ^ (1 / 2)` for `d ≥ 1` and `n ≥ 1`. -/
private lemma logb_pow_le_rpow_half {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (Real.logb 2 (n : ℝ)) ^ d ≤ ((4 * d : ℕ) : ℝ) ^ d * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set y : ℝ := (n : ℝ) ^ (1 / (2 * (d : ℝ)))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hlog_y : Real.logb 2 y ≤ 2 * y := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have h1 : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    nlinarith
  have hlogn : Real.logb 2 (n : ℝ) ≤ (4 * (d : ℝ)) * y := by
    have hy_log : Real.logb 2 y = (1 / (2 * (d : ℝ))) * Real.logb 2 (n : ℝ) :=
      Real.logb_rpow_eq_mul_logb_of_pos hn_pos
    have hmul := mul_le_mul_of_nonneg_left hlog_y (by positivity : 0 ≤ 2 * (d : ℝ))
    have hcancel : 2 * (d : ℝ) * ((1 / (2 * (d : ℝ))) * Real.logb 2 (n : ℝ)) =
        Real.logb 2 (n : ℝ) := by field_simp [hd_pos.ne']
    rw [hy_log, hcancel] at hmul
    linarith
  have hlogn_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hpow := pow_le_pow_left₀ hlogn_nonneg hlogn d
  rw [mul_pow] at hpow
  have hy_pow : y ^ d = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, show y = (n : ℝ) ^ (1 / (2 * (d : ℝ))) from rfl,
      ← Real.rpow_mul hn_pos.le]
    congr 1; field_simp [hd_pos.ne']
  rw [hy_pow] at hpow
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hpow

private lemma two_pow_length_le_prod (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

private lemma sum_factorization_eq_primeFactorsList_length {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ m.primeFactors, m.factorization p = m.primeFactorsList.length := by
  have haux : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
      l.prod ≠ 0 ∧ l.prod.factorization.sum (fun _ e => e) = l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons q l ih =>
      intro hq
      have hqprime : q.Prime := hq q (by simp)
      have ⟨hlne, hlsum⟩ := ih fun p hp => hq p (by simp [hp])
      refine ⟨mul_ne_zero hqprime.ne_zero hlne, ?_⟩
      rw [List.prod_cons, Nat.factorization_mul hqprime.ne_zero hlne,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Nat.Prime.factorization hqprime, Finsupp.sum_single_index rfl, hlsum,
        List.length_cons, add_comm]
  have hsum := (haux m.primeFactorsList fun p hp => Nat.prime_of_mem_primeFactorsList hp).2
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0), Finsupp.sum, Nat.support_factorization] at hsum
  exact hsum

/-- The finset `{(p, b) | p ∈ m.primeFactors, 1 ≤ b ≤ v_p(m)}` of cardinality `Ω(m)`. -/
private def primePowerPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  m.primeFactors.biUnion fun p => (Finset.Icc 1 (m.factorization p)).image fun b => (p, b)

private lemma mem_primePowerPairs {m : ℕ} {u : ℕ × ℕ} :
    u ∈ primePowerPairs m ↔ u.1 ∈ m.primeFactors ∧ 1 ≤ u.2 ∧ u.2 ≤ m.factorization u.1 := by
  rcases u with ⟨p, b⟩
  simp only [primePowerPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp', b', hb', rfl, rfl⟩; exact ⟨hp', hb'⟩
  · rintro ⟨hp, hb⟩; exact ⟨p, hp, b, hb, rfl, rfl⟩

private lemma card_primePowerPairs {m : ℕ} (hm : 1 ≤ m) :
    (primePowerPairs m).card = m.primeFactorsList.length := by
  rw [primePowerPairs, Finset.card_biUnion]
  · have hsum : ∑ p ∈ m.primeFactors,
        ((Finset.Icc 1 (m.factorization p)).image fun b => (p, b)).card =
        ∑ p ∈ m.primeFactors, m.factorization p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc]
      omega
    rw [hsum, sum_factorization_eq_primeFactorsList_length hm]
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hu2
    exact hne (Prod.mk.inj h2).1.symm

private lemma prod_primePowerPairs {m : ℕ} (hm : 1 ≤ m) :
    ∏ u ∈ primePowerPairs m, u.1 = m := by
  rw [primePowerPairs, Finset.prod_biUnion]
  · have h2 : ∏ p ∈ m.primeFactors,
        ∏ u ∈ (Finset.Icc 1 (m.factorization p)).image (fun b => (p, b)), u.1 =
        ∏ p ∈ m.primeFactors, primePowMod m p := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      simp [primePowMod_eq, Nat.card_Icc]
    rw [h2]
    have hfac := Nat.factorization_prod_pow_eq_self (f := m.factorization) (fun p hp =>
      Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp))
    have hne : m.factorization.prod (· ^ ·) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)).ne_zero
    have heq := Nat.factorization_inj hne (by omega : m ≠ 0) hfac
    simpa [Finsupp.prod, primePowMod_eq, Nat.support_factorization] using heq
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hu2
    exact hne (Prod.mk.inj h2).1.symm

/-- `pairRigidity g (p, b) = diagRigidity (B_{g mod p^b}) + 1` for `(p, b) ∈ primePowerPairs m`. -/
private noncomputable def pairRigidity {n m : ℕ} (g : Cslib.BitString n → ZMod m)
    (u : ℕ × ℕ) : ℕ :=
  if hu : u ∈ primePowerPairs m then
    let hdvd : u.1 ^ u.2 ∣ m :=
      dvd_trans (Nat.pow_dvd_pow u.1 (mem_primePowerPairs.mp hu).2.2) (Nat.ordProj_dvd m u.1)
    diagRigidity (quadOffDiagMatrix (fun x => ZMod.castHom hdvd (ZMod (u.1 ^ u.2)) (g x))) + 1
  else 1

private lemma pairRigidity_pos {n m : ℕ} (g : Cslib.BitString n → ZMod m) (u : ℕ × ℕ) :
    1 ≤ pairRigidity g u := by
  unfold pairRigidity
  by_cases hu : u ∈ primePowerPairs m
  · simp only [hu, ↓reduceDIte]; omega
  · simp only [hu, ↓reduceDIte]; omega

private lemma pairRigidity_mono {n m : ℕ} (g : Cslib.BitString n → ZMod m)
    {p b₁ b₂ : ℕ} (hp : p ∈ m.primeFactors) (hb₁ : 1 ≤ b₁) (h12 : b₁ ≤ b₂)
    (hb₂ : b₂ ≤ m.factorization p) :
    pairRigidity g (p, b₁) ≤ pairRigidity g (p, b₂) := by
  classical
  have hu1 : (p, b₁) ∈ primePowerPairs m := mem_primePowerPairs.mpr ⟨hp, hb₁, h12.trans hb₂⟩
  have hu2 : (p, b₂) ∈ primePowerPairs m := mem_primePowerPairs.mpr ⟨hp, hb₁.trans h12, hb₂⟩
  simp only [pairRigidity, hu1, hu2, ↓reduceDIte]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hmap : quadOffDiagMatrix (fun x => ZMod.castHom
        (dvd_trans (Nat.pow_dvd_pow p (h12.trans hb₂)) (Nat.ordProj_dvd m p))
        (ZMod (p ^ b₁)) (g x)) =
      (quadOffDiagMatrix (fun x => ZMod.castHom
        (dvd_trans (Nat.pow_dvd_pow p hb₂) (Nat.ordProj_dvd m p))
        (ZMod (p ^ b₂)) (g x))).map
        (ZMod.castHom (Nat.pow_dvd_pow p h12) (ZMod (p ^ b₁))) := by
    rw [← quadOffDiagMatrix_map_castHom (Nat.pow_dvd_pow p h12)]
    congr 1; funext x
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hmap]
  exact Nat.add_le_add_right (diagRigidity_map_castHom_le hprime h12 _) 1

/-- Character-sum bound for `j * g` via `pairRigidity g (p, v_p(m / gcd(m, j)))`. -/
private lemma exp_bound_of_pairRigidity {n m : ℕ} (hm2 : 2 ≤ m)
    {g : Cslib.BitString n → ZMod m}
    (hg_deg : g ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (j : ZMod m) (hj : j ≠ 0) (p : ℕ)
    (hp : p ∈ (m / Nat.gcd m j.val).primeFactors) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hRge : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) + 1 ≤
      (pairRigidity g (p, (m / Nat.gcd m j.val).factorization p) : ℝ)) :
    have : NeZero m := ⟨by omega⟩
    ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ < ε := by
  classical
  have : NeZero m := ⟨by omega⟩
  set m' := m / Nat.gcd m j.val
  have hg_pos : 0 < Nat.gcd m j.val := Nat.gcd_pos_of_pos_left _ (by omega)
  have hmdvd : m' ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m j.val)
  have hm'_ge2 : 2 ≤ m' := by
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 =>
      hj (by rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero])
    have hjlt : j.val < m := ZMod.val_lt j
    have hgle : Nat.gcd m j.val ≤ j.val := Nat.le_of_dvd hjpos (Nat.gcd_dvd_right m j.val)
    have hgm : Nat.gcd m j.val * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m j.val)
    have : Nat.gcd m j.val < m := lt_of_le_of_lt hgle hjlt
    nlinarith
  have : NeZero m' := ⟨by omega⟩
  let j' := j.val / Nat.gcd m j.val
  let g' : Cslib.BitString n → ZMod m' :=
    fun x => (j' : ZMod m') * ZMod.castHom hmdvd (ZMod m') (g x)
  have heq_exp : (𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)) =
      𝔼 x : Cslib.BitString n, ZMod.stdAddChar (g' x) :=
    Finset.expect_congr rfl fun x _ => stdAddChar_mul_eq_div_gcd j (g x)
  dsimp only
  rw [heq_exp]
  have hg'_deg : g' ∈ Cslib.BitString.lowDegree (ZMod m') (Fin n) 2 := by
    have h1 := mem_lowDegree_map_castHom hmdvd hg_deg
    have hg'_eq : g' = (j' : ZMod m') • fun x => ZMod.castHom hmdvd (ZMod m') (g x) := rfl
    rw [hg'_eq]
    exact (Cslib.BitString.lowDegree (ZMod m') (Fin n) 2).smul_mem _ h1
  have hcop : Nat.Coprime j' m' := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hcop_q : Nat.Coprime j' (primePowMod m' p) :=
    hcop.coprime_dvd_right (Nat.ordProj_dvd m' p)
  have hunit : IsUnit (j' : ZMod (primePowMod m' p)) :=
    (ZMod.isUnit_iff_coprime j' (primePowMod m' p)).mpr hcop_q
  rcases hunit with ⟨u, hu⟩
  have hpair_mem : (p, m'.factorization p) ∈ primePowerPairs m := by
    rw [mem_primePowerPairs]
    have hpm : p ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_trans hp.2.1 hmdvd, by omega⟩
    have hfac_pos : 1 ≤ m'.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (by omega)
        (Nat.dvd_of_mem_primeFactors hp)
    have hfac_le : m'.factorization p ≤ m.factorization p :=
      (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hmdvd p
    exact ⟨hpm, hfac_pos, hfac_le⟩
  have hrig_eq : diagRigidity (quadOffDiagMatrix (modPrimePow g' ⟨p, hp⟩)) =
      pairRigidity g (p, m'.factorization p) - 1 := by
    have hmod_g' : modPrimePow g' ⟨p, hp⟩ = fun x =>
        (u : ZMod (primePowMod m' p)) *
          ZMod.castHom (dvd_trans (Nat.ordProj_dvd m' p) hmdvd)
            (ZMod (primePowMod m' p)) (g x) := by
      funext x
      simp only [modPrimePow_apply, g', map_mul, map_natCast, hu]
      congr 1
      rw [← ZMod.natCast_zmod_val (g x), map_natCast, map_natCast, map_natCast]
    have hmat : quadOffDiagMatrix (modPrimePow g' ⟨p, hp⟩) =
        (u : ZMod (primePowMod m' p)) •
          quadOffDiagMatrix (fun x => ZMod.castHom (dvd_trans (Nat.ordProj_dvd m' p) hmdvd)
            (ZMod (primePowMod m' p)) (g x)) := by
      ext i j; simp only [hmod_g', quadOffDiagMatrix_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hmat, diagRigidity_smul_unit u]
    simp only [pairRigidity, hpair_mem, ↓reduceDIte, Nat.add_sub_cancel]
    rfl
  refine norm_expect_stdAddChar_lt_of_diagRigidity_ge hm'_ge2 hg'_deg ⟨p, hp⟩ hε0 hε1 ?_
  rw [hrig_eq]
  have hR1 : 1 ≤ pairRigidity g (p, m'.factorization p) := pairRigidity_pos g _
  have hsub_r : ((pairRigidity g (p, m'.factorization p) - 1 : ℕ) : ℝ) =
      (pairRigidity g (p, m'.factorization p) : ℝ) - 1 := by simpa using Nat.cast_sub hR1
  rw [hsub_r]
  have hm'_le : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hmdvd
  have hlog_pos : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr hε1.le)
  have hsq : (m' : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma master_bound_lt_n {n m d : ℕ} (hm2 : 2 ≤ m) (hn3 : 3 ≤ n) (hd_pos : 1 ≤ d)
    (hd_le_m : (d : ℝ) ≤ (m : ℝ)) (hgt : (m : ℝ) ^ ((100 : ℝ) * (d : ℝ)) < (n : ℝ)) :
    (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) * (Real.logb 2 (n : ℝ)) ^ d < (n : ℝ) := by
  have hm_r2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4d : ((4 * d : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by
    have h4 : (4 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by nlinarith
    have : ((4 * d : ℕ) : ℝ) = 4 * (d : ℝ) := by push_cast; rfl
    rw [this]; nlinarith [hd_le_m]
  have h4d_pow : ((4 * d : ℕ) : ℝ) ^ d ≤ (m : ℝ) ^ ((3 : ℝ) * (d : ℝ)) := by
    calc
      ((4 * d : ℕ) : ℝ) ^ d ≤ ((m : ℝ) ^ (3 : ℕ)) ^ d :=
        pow_le_pow_left₀ (by positivity) h4d d
      _ = (m : ℝ) ^ ((3 * d : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
      _ = (m : ℝ) ^ ((3 : ℝ) * (d : ℝ)) := by push_cast; rfl
  have hlog_bd := logb_pow_le_rpow_half (by omega : 1 ≤ n) hd_pos
  have hprod1 : (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) * (Real.logb 2 (n : ℝ)) ^ d ≤
      (m : ℝ) ^ ((27 : ℝ) * (d : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hcombine : (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) * (m : ℝ) ^ ((3 : ℝ) * (d : ℝ)) =
        (m : ℝ) ^ ((27 : ℝ) * (d : ℝ)) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hstep1 := mul_le_mul_of_nonneg_left hlog_bd
      (Real.rpow_nonneg hm_pos.le ((24 : ℝ) * (d : ℝ)))
    have hstep2 := mul_le_mul_of_nonneg_right h4d_pow
      (Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ))
    have hstep3 := mul_le_mul_of_nonneg_left hstep2
      (Real.rpow_nonneg hm_pos.le ((24 : ℝ) * (d : ℝ)))
    linarith [hstep1, hstep3,
      show (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) *
          ((m : ℝ) ^ ((3 : ℝ) * (d : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) =
        (m : ℝ) ^ ((27 : ℝ) * (d : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) by rw [← mul_assoc, hcombine]]
  have hm27_lt : (m : ℝ) ^ ((27 : ℝ) * (d : ℝ)) < (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h50 : (m : ℝ) ^ ((50 : ℝ) * (d : ℝ)) < (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hm_pos.le _) hgt
        (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.rpow_mul hm_pos.le,
        show (100 : ℝ) * (d : ℝ) * (1 / 2 : ℝ) = (50 : ℝ) * (d : ℝ) by ring] at hr
      exact hr
    have hle : (m : ℝ) ^ ((27 : ℝ) * (d : ℝ)) ≤ (m : ℝ) ^ ((50 : ℝ) * (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    exact lt_of_le_of_lt hle h50
  have hhalf_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hstrict := mul_lt_mul_of_pos_right hm27_lt (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ))
  linarith

/-! ### 2. The three cases of Section 5 -/

/-- **Case 1**: All prime-power rigidities are large, so every nontrivial character expectation is
`< 1 / (2 m)`, contradicting a unique zero via `card_zeros_eq_one_div_add_expect_stdAddChar`. -/
private lemma main_case1_contradiction {n m d : ℕ} (hm2 : 2 ≤ m) (hd_pos : 1 ≤ d)
    {g : Cslib.BitString n → ZMod m}
    (hg_deg : g ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (huniq_zero : (Finset.univ.filter fun x : Cslib.BitString n => g x = 0).card = 1)
    (hgt : (m : ℝ) ^ ((100 : ℝ) * (d : ℝ)) < (n : ℝ))
    (e : Fin d ≃ primePowerPairs m)
    (hR_dec : ∀ i j : Fin d, i ≤ j → pairRigidity g (e j).1 ≤ pairRigidity g (e i).1)
    (hcase1 : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1 ≤
      (pairRigidity g (e ⟨d - 1, by omega⟩).1 : ℝ)) : False := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hm_r2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hd_r1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hsum_small : ∀ j : ZMod m, j ≠ 0 →
      ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ < 1 / (2 * (m : ℝ)) := by
    intro j hj
    set m' := m / Nat.gcd m j.val
    have hm'_ge2 : 2 ≤ m' := by
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 =>
        hj (by rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero])
      have hgle : Nat.gcd m j.val ≤ j.val := Nat.le_of_dvd hjpos (Nat.gcd_dvd_right m j.val)
      have hgm : Nat.gcd m j.val * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m j.val)
      have : Nat.gcd m j.val < m := lt_of_le_of_lt hgle (ZMod.val_lt j)
      nlinarith
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m' ≠ 1)
    have hp_mem : p ∈ m'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
    have hpair : (p, m'.factorization p) ∈ primePowerPairs m := by
      rw [mem_primePowerPairs]
      have hmdvd : m' ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m j.val)
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd hmdvd, by omega⟩,
        Nat.Prime.factorization_pos_of_dvd hp_prime (by omega) hp_dvd,
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hmdvd p⟩
    have hRge : (pairRigidity g (e ⟨d - 1, by omega⟩).1 : ℝ) ≤
        (pairRigidity g (p, m'.factorization p) : ℝ) := by
      let t := e.symm ⟨(p, m'.factorization p), hpair⟩
      have hle := hR_dec t ⟨d - 1, by omega⟩ (Nat.le_sub_one_of_lt t.2)
      have ht_eq : (e t).1 = (p, m'.factorization p) :=
        congrArg Subtype.val (e.apply_symm_apply _)
      rw [ht_eq] at hle
      exact_mod_cast hle
    refine exp_bound_of_pairRigidity hm2 hg_deg j hj p hp_mem (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith) ?_
    rw [one_div_one_div]
    linarith
  have hct := congrArg Complex.re (card_zeros_eq_one_div_add_expect_stdAddChar (by omega) g)
  have hre_lhs : ((((Finset.univ.filter fun x : Cslib.BitString n => g x = 0).card : ℂ) /
      ((2 : ℂ) ^ n)).re) = (1 : ℝ) / (2 : ℝ) ^ n := by
    rw [huniq_zero]
    have : ((1 : ℕ) : ℂ) / ((2 : ℂ) ^ n) = (((1 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hre_rhs : ((1 / (m : ℂ)) + (1 / (m : ℂ)) *
      ∑ j ∈ Finset.univ.erase (0 : ZMod m),
        𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)).re ≥
      1 / (m : ℝ) - (1 / (m : ℝ)) *
        ∑ j ∈ Finset.univ.erase (0 : ZMod m),
          ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ := by
    have h1 : ((1 / (m : ℂ)) + (1 / (m : ℂ)) *
        ∑ j ∈ Finset.univ.erase (0 : ZMod m),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)).re =
        1 / (m : ℝ) + (1 / (m : ℝ)) *
          (∑ j ∈ Finset.univ.erase (0 : ZMod m),
            𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)).re := by
      have hmC : (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hmC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1]
    have hneg : -(∑ j ∈ Finset.univ.erase (0 : ZMod m),
          ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖) ≤
        (∑ j ∈ Finset.univ.erase (0 : ZMod m),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)).re := by
      have habs := (Complex.abs_re_le_norm _).trans
        (norm_sum_le (Finset.univ.erase (0 : ZMod m))
          fun j => 𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x))
      linarith [(abs_le.mp habs).1]
    have h1m : 0 ≤ 1 / (m : ℝ) := by positivity
    nlinarith
  have hsum_bd : ∑ j ∈ Finset.univ.erase (0 : ZMod m),
      ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ ≤
      ((m - 1 : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) := by
    have hcard : (Finset.univ.erase (0 : ZMod m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    calc
      ∑ j ∈ Finset.univ.erase (0 : ZMod m),
          ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖
          ≤ ∑ _j ∈ Finset.univ.erase (0 : ZMod m), (1 / (2 * (m : ℝ))) :=
        Finset.sum_le_sum fun j hj => (hsum_small j (Finset.mem_erase.mp hj).1).le
      _ = ((m - 1 : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) := by simp [hcard]
  have hfrac_ge : 1 / (2 * (m : ℝ)) ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
    have h1 : (1 / (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * (1 / (2 * (m : ℝ)))) ≤ 1 / (2 * (m : ℝ)) := by
      have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      have h1m : 0 ≤ 1 / (m : ℝ) := by positivity
      have h2m : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle h2m) h1m
      have hcancel : (1 / (m : ℝ)) * ((m : ℝ) * (1 / (2 * (m : ℝ)))) = 1 / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']
      linarith
    have hprod_le : (1 / (m : ℝ)) * ∑ j ∈ Finset.univ.erase (0 : ZMod m),
        ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ ≤ 1 / (2 * (m : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans h1
    have hdiff : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    linarith
  have h2n_le : (2 : ℝ) ^ n ≤ 2 * (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at hfrac_ge
    exact hfrac_ge
  have h2m_lt_n : 2 * (m : ℝ) < (n : ℝ) := by
    have h1 : 2 * (m : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by nlinarith
    have h2 : (m : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((100 : ℝ) * (d : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hn_lt_2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  linarith

/-- Helper for Case 2: every frequency `j : ZMod m` with `¬ (m₁ ∣ j.val)` has character expectation
`< 2 ^ (-E)`. -/
private lemma main_case2_nondiv_small {n m d : ℕ} (hm2 : 2 ≤ m) (hd_pos : 1 ≤ d)
    (hlog2m_ge2 : (2 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)))
    (hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ))
    {g : Cslib.BitString n → ZMod m}
    (hg_deg : g ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (e : Fin d ≃ primePowerPairs m)
    (hR_dec : ∀ i j : Fin d, i ≤ j → pairRigidity g (e j).1 ≤ pairRigidity g (e i).1)
    {K E : ℝ} (hE_pos : 0 < E)
    (hK_def : K = 160000 * (m : ℝ) ^ 3 * (d : ℝ) *
      Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ))
    (i0 : Fin d) (hi0_lt : i0.1 + 1 < d)
    (hgap_i0 : K * (pairRigidity g (e ⟨i0.1 + 1, hi0_lt⟩).1 : ℝ) ≤
      (pairRigidity g (e i0).1 : ℝ))
    (hE_le : E ≤ 3 * (m : ℝ) * (d : ℝ) * (pairRigidity g (e ⟨i0.1 + 1, hi0_lt⟩).1 : ℝ) *
      Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ))
    {m₁ m₂ : ℕ} (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂) (hm_split : m = m₁ * m₂)
    (hfac_S₂ : ∀ p : ℕ, p.Prime →
      m₂.factorization p = ((Finset.univ.filter fun t : Fin d => i0.1 < t.1).filter
        fun t => (e t).1.1 = p).card)
    (j : ZMod m) (hndvd : ¬ (m₁ ∣ j.val)) :
    have : NeZero m := ⟨by omega⟩
    ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ < (2 : ℝ) ^ (-E) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let S₁ : Finset (Fin d) := Finset.univ.filter fun t => t.1 ≤ i0.1
  let S₂ : Finset (Fin d) := Finset.univ.filter fun t => i0.1 < t.1
  let R : Fin d → ℕ := fun t => pairRigidity g (e t).1
  have hm_r2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hd_r1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hR1 : (1 : ℝ) ≤ (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) := by
    exact_mod_cast pairRigidity_pos g (e ⟨i0.1 + 1, hi0_lt⟩).1
  let ε : ℝ := (2 : ℝ) ^ (-E)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) (-E)
  have hε1 : ε < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hjne : j ≠ 0 := fun h0 => hndvd (by simp [h0])
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 =>
    hjne (by rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero])
  have hex_p : ∃ p : ℕ, p.Prime ∧ j.val.factorization p < m₁.factorization p := by
    by_contra hall
    push Not at hall
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd (by omega) hjpos.ne']
    intro p
    by_cases hp : p.Prime
    · exact hall p hp
    · simp [Nat.factorization_eq_zero_of_not_prime m₁ hp]
  obtain ⟨p, hp_prime, hvp_lt⟩ := hex_p
  set m' := m / Nat.gcd m j.val
  have hm_fac : m.factorization p = m₁.factorization p + m₂.factorization p := by
    rw [hm_split, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
  have hgcd_fac : (Nat.gcd m j.val).factorization p =
      min (m.factorization p) (j.val.factorization p) := by
    rw [Nat.factorization_gcd (by omega) hjpos.ne', Finsupp.inf_apply]
  have hm'_pos : 0 < m' := by
    have : 0 < Nat.gcd m j.val := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgm : Nat.gcd m j.val * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m j.val)
    nlinarith
  have hm'_fac :
      m'.factorization p = m.factorization p - (Nat.gcd m j.val).factorization p := by
    have hgm : Nat.gcd m j.val * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m j.val)
    have hmul := congrArg (fun k => k.factorization p) hgm
    rw [Nat.factorization_mul (Nat.gcd_pos_of_pos_left _ (by omega)).ne' hm'_pos.ne',
      Finsupp.add_apply] at hmul
    omega
  have hbp_lt : m₂.factorization p < m'.factorization p := by omega
  have hp_m' : p ∈ m'.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp_prime, Nat.dvd_of_factorization_pos (by omega), hm'_pos.ne'⟩
  have hbp_S₂ : m₂.factorization p = (S₂.filter fun t => (e t).1.1 = p).card :=
    hfac_S₂ p hp_prime
  have hpm : p ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp_prime, Nat.dvd_of_factorization_pos (by omega), by omega⟩
  have hm'_le_m : m'.factorization p ≤ m.factorization p := by
    rw [hm'_fac]; exact Nat.sub_le _ _
  have hex_t₁ : ∃ t ∈ S₁, (e t).1.1 = p ∧ (e t).1.2 ≤ m'.factorization p := by
    let Bpairs : Finset (primePowerPairs m) :=
      (Finset.Icc 1 (m'.factorization p)).attach.image fun b =>
        ⟨(p, b.1), mem_primePowerPairs.mpr ⟨hpm, (Finset.mem_Icc.mp b.2).1,
          (Finset.mem_Icc.mp b.2).2.trans hm'_le_m⟩⟩
    let Bidx : Finset (Fin d) := Bpairs.image e.symm
    have hBcard : Bidx.card = m'.factorization p := by
      rw [Finset.card_image_of_injective _ e.symm.injective,
        Finset.card_image_of_injective _
          (fun _ _ h => Subtype.ext (Prod.mk.inj (congrArg Subtype.val h)).2),
        Finset.card_attach, Nat.card_Icc]
      omega
    by_contra hnone
    push Not at hnone
    have hsub : Bidx ⊆ S₂.filter fun t => (e t).1.1 = p := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hu
      have hpb : (p, b.1) ∈ primePowerPairs m :=
        mem_primePowerPairs.mpr
          ⟨hpm, (Finset.mem_Icc.mp b.2).1, (Finset.mem_Icc.mp b.2).2.trans hm'_le_m⟩
      have hep : (e (e.symm ⟨(p, b.1), hpb⟩)).1 = (p, b.1) :=
        congrArg Subtype.val (e.apply_symm_apply ⟨(p, b.1), hpb⟩)
      have h1 : (e (e.symm ⟨(p, b.1), hpb⟩)).1.1 = p := congrArg Prod.fst hep
      have h2 : (e (e.symm ⟨(p, b.1), hpb⟩)).1.2 = b.1 := congrArg Prod.snd hep
      have hnotS₁ : e.symm ⟨(p, b.1), hpb⟩ ∉ S₁ := fun hS₁ => by
        have hlt := hnone _ hS₁ h1
        have hle := (Finset.mem_Icc.mp b.2).2
        omega
      have hS₂ : e.symm ⟨(p, b.1), hpb⟩ ∈ S₂ := by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hnotS₁ ⊢
        omega
      exact Finset.mem_filter.mpr ⟨hS₂, h1⟩
    have hle := Finset.card_le_card hsub
    rw [hBcard, ← hbp_S₂] at hle
    omega
  obtain ⟨t₁, ht₁S₁, ht₁p, ht₁b⟩ := hex_t₁
  have hRi_le_Rt₁ : R i0 ≤ R t₁ :=
    hR_dec t₁ i0 (Fin.mk_le_mk.mpr (Finset.mem_filter.mp ht₁S₁).2)
  have hRt₁_le : R t₁ ≤ pairRigidity g (p, m'.factorization p) := by
    have h1 := pairRigidity_mono g hpm (mem_primePowerPairs.mp (e t₁).2).2.1 ht₁b (by omega)
    have h2 : (p, (e t₁).1.2) = (e t₁).1 := Prod.ext ht₁p.symm rfl
    rwa [h2] at h1
  refine exp_bound_of_pairRigidity hm2 hg_deg j hjne p hp_m' hε0 hε1 ?_
  have hlog_inv : Real.logb 2 (1 / ε) = E := by
    simp only [ε, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog_inv]
  have hRge_i0 : (R i0 : ℝ) ≤ (pairRigidity g (p, m'.factorization p) : ℝ) := by
    exact_mod_cast hRi_le_Rt₁.trans hRt₁_le
  have h4000 : 4000 * (m : ℝ) ^ 2 * E + 1 ≤ K * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) := by
    have h1 : 4000 * (m : ℝ) ^ 2 * E ≤
        12000 * (m : ℝ) ^ 3 * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ 4000 * (m : ℝ) ^ 2)
      linarith
    have hpos_rest : (1 : ℝ) ≤ (m : ℝ) ^ 3 * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
        Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) := by
      have hA : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith [pow_pos hm_pos 2]
      have hB : (1 : ℝ) ≤ (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) := by nlinarith
      have hAB : (1 : ℝ) ≤ (m : ℝ) ^ 3 * ((d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ)) := by nlinarith
      have hABC : (1 : ℝ) ≤ (m : ℝ) ^ 3 * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) := by nlinarith
      nlinarith
    have hKeq : K * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) =
        160000 * ((m : ℝ) ^ 3 * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ)) := by
      rw [hK_def]; ring
    linarith
  linarith

/-- **Case 2**: There exists a largest gap `i0` with `K * R (i0 + 1) ≤ R i0`; splitting
`m = m₁ * m₂` and combining Theorem 4.1 (`m₁ ∤ j`) with the low-rank zero count mod `m₂`
contradicts a unique zero via `card_zeros_split_factor`. -/
private lemma main_case2_contradiction {n m d : ℕ} (hm2 : 2 ≤ m) (hn3 : 3 ≤ n)
    (hd_eq : d = m.primeFactorsList.length) (hd_pos : 1 ≤ d)
    (hd_le_m : (d : ℝ) ≤ (m : ℝ))
    (hlog2m_ge2 : (2 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)))
    (hlog2m_le_m2 : Real.logb 2 (2 * (m : ℝ)) ≤ (m : ℝ) ^ 2)
    (hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hmaster_lt_n : (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) * (Real.logb 2 (n : ℝ)) ^ d < (n : ℝ))
    {g : Cslib.BitString n → ZMod m}
    (hg_deg : g ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (hg0 : g (fun _ => false) = 0)
    (huniq_zero : (Finset.univ.filter fun x : Cslib.BitString n => g x = 0).card = 1)
    (e : Fin d ≃ primePowerPairs m)
    (hR_dec : ∀ i j : Fin d, i ≤ j → pairRigidity g (e j).1 ≤ pairRigidity g (e i).1)
    (hRd_lt : (pairRigidity g (e ⟨d - 1, by omega⟩).1 : ℝ) <
      4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1)
    {K : ℝ} (hK_def : K = 160000 * (m : ℝ) ^ 3 * (d : ℝ) *
      Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ))
    (hK_le : K ≤ (m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) (hK_ge1 : (1 : ℝ) ≤ K)
    (hbase_le : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1 ≤ (m : ℝ) ^ (17 : ℕ))
    (i0 : Fin d) (hi0_lt : i0.1 + 1 < d)
    (hgap_i0 : K * (pairRigidity g (e ⟨i0.1 + 1, hi0_lt⟩).1 : ℝ) ≤
      (pairRigidity g (e i0).1 : ℝ))
    (hi0_max : ∀ t : Fin d,
      (∃ h : t.1 + 1 < d,
        K * (pairRigidity g (e ⟨t.1 + 1, h⟩).1 : ℝ) ≤ (pairRigidity g (e t).1 : ℝ)) →
      t.1 ≤ i0.1) : False := by
  classical
  have : NeZero m := ⟨by omega⟩
  let R : Fin d → ℕ := fun t => pairRigidity g (e t).1
  have hR_pos : ∀ t : Fin d, 1 ≤ R t := fun t => pairRigidity_pos g (e t).1
  have hm_r2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hd_r1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hd2 : 2 ≤ d := by omega
  have hR_tail : ∀ s : ℕ, ∀ hs : s < d, i0.1 + 1 ≤ s →
      (R ⟨s, hs⟩ : ℝ) ≤ K ^ (d - 1 - s) * (R ⟨d - 1, by omega⟩ : ℝ) := by
    intro s
    induction hrem : d - 1 - s generalizing s with
    | zero =>
      intro hs _
      have hseq : s = d - 1 := by omega
      rw [show (⟨s, hs⟩ : Fin d) = ⟨d - 1, by omega⟩ from Fin.ext hseq]
      simp
    | succ k ih =>
      intro hs hge
      have hs1 : s + 1 < d := by omega
      have hnotgap : ¬ (K * (R ⟨s + 1, hs1⟩ : ℝ) ≤ (R ⟨s, hs⟩ : ℝ)) := fun hle => by
        have hmax := hi0_max ⟨s, hs⟩ ⟨hs1, hle⟩
        dsimp only at hmax
        omega
      have hlt_step : (R ⟨s, hs⟩ : ℝ) < K * (R ⟨s + 1, hs1⟩ : ℝ) := not_le.mp hnotgap
      have ih' := ih (s + 1) (by omega) hs1 (by omega)
      have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ K)
      rw [← mul_assoc, ← pow_succ'] at hmul
      linarith
  have hRi1_bd : (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) ≤
      K ^ (d - 2) * (4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1) := by
    have h1 := hR_tail (i0.1 + 1) hi0_lt le_rfl
    have hpow : K ^ (d - 1 - (i0.1 + 1)) ≤ K ^ (d - 2) :=
      pow_le_pow_right₀ hK_ge1 (by omega)
    exact h1.trans (mul_le_mul hpow hRd_lt.le (by positivity) (by positivity))
  let S₁ : Finset (Fin d) := Finset.univ.filter fun t => t.1 ≤ i0.1
  let S₂ : Finset (Fin d) := Finset.univ.filter fun t => i0.1 < t.1
  let m₁ : ℕ := ∏ t ∈ S₁, (e t).1.1
  let m₂ : ℕ := ∏ t ∈ S₂, (e t).1.1
  have hprod_all : (∏ t : Fin d, (e t).1.1) = m := by
    have h1 : (∏ t : Fin d, (e t).1.1) = ∏ u ∈ primePowerPairs m, u.1 := by
      refine Finset.prod_bij (fun t _ => (e t).1) (fun t _ => (e t).2)
        (fun _ _ _ _ h => e.injective (Subtype.ext h))
        (fun u hu => ⟨e.symm ⟨u, hu⟩, Finset.mem_univ _,
          congrArg Subtype.val (e.apply_symm_apply _)⟩)
        (fun _ _ => rfl)
    rw [h1, prod_primePowerPairs (by omega)]
  have hm_split : m = m₁ * m₂ := by
    rw [← hprod_all]
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext t
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt t.1 i0.1
    rw [← hunion, Finset.prod_union hdisj]
  have hprime_e : ∀ t : Fin d, (e t).1.1.Prime := fun t =>
    Nat.prime_of_mem_primeFactors (mem_primePowerPairs.mp (e t).2).1
  have hm₁_pos : 1 ≤ m₁ := Finset.one_le_prod fun t _ => (hprime_e t).pos
  have hm₂_ge2 : 2 ≤ m₂ := by
    have hmem : (⟨i0.1 + 1, hi0_lt⟩ : Fin d) ∈ S₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self i0.1⟩
    have hdvd : (e ⟨i0.1 + 1, hi0_lt⟩).1.1 ∣ m₂ := Finset.dvd_prod_of_mem _ hmem
    have hm₂_pos : 0 < m₂ := Finset.prod_pos fun t _ => (hprime_e t).pos
    exact (hprime_e ⟨i0.1 + 1, hi0_lt⟩).two_le.trans (Nat.le_of_dvd hm₂_pos hdvd)
  have hfac_S : ∀ (S : Finset (Fin d)) (p : ℕ), p.Prime →
      (∏ t ∈ S, (e t).1.1).factorization p = (S.filter fun t => (e t).1.1 = p).card := by
    intro S p _
    rw [Nat.factorization_prod (fun t _ => (hprime_e t).ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ t : Fin d,
        (e t).1.1.factorization p = if (e t).1.1 = p then 1 else 0 := fun t => by
      rw [Nat.Prime.factorization (hprime_e t), Finsupp.single_apply]
    simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
  let g₂ : Cslib.BitString n → ZMod m₂ :=
    fun x => ZMod.castHom (hm_split ▸ dvd_mul_left m₂ m₁) (ZMod m₂) (g x)
  have hg₂_deg : g₂ ∈ Cslib.BitString.lowDegree (ZMod m₂) (Fin n) 2 :=
    mem_lowDegree_map_castHom _ hg_deg
  have hg₂0 : g₂ (fun _ => false) = 0 := by simp [g₂, hg0]
  have hR₂_le :
      ∑ p : m₂.primeFactors, (diagRigidity (quadOffDiagMatrix (modPrimePow g₂ p)) + 1) ≤
        d * R ⟨i0.1 + 1, hi0_lt⟩ := by
    have hterm : ∀ p : m₂.primeFactors,
        diagRigidity (quadOffDiagMatrix (modPrimePow g₂ p)) + 1 ≤ R ⟨i0.1 + 1, hi0_lt⟩ := by
      intro p
      have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hbp_pos : 1 ≤ m₂.factorization p.1 :=
        Nat.Prime.factorization_pos_of_dvd hp_prime (by omega) (Nat.dvd_of_mem_primeFactors p.2)
      have hbp_eq : m₂.factorization p.1 = (S₂.filter fun t => (e t).1.1 = p.1).card :=
        hfac_S S₂ p.1 hp_prime
      have hex_t : ∃ t ∈ S₂.filter (fun t => (e t).1.1 = p.1),
          m₂.factorization p.1 ≤ (e t).1.2 := by
        by_contra hnone
        push Not at hnone
        have hmap_sub : (S₂.filter (fun t => (e t).1.1 = p.1)).image (fun t => (e t).1.2) ⊆
            Finset.Ico 1 (m₂.factorization p.1) := by
          intro b hb
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_Ico.mpr ⟨(mem_primePowerPairs.mp (e t).2).2.1, hnone t ht⟩
        have hinj : Set.InjOn (fun t : Fin d => (e t).1.2)
            (S₂.filter (fun t => (e t).1.1 = p.1) : Set (Fin d)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          have h1 : (e t₁).1.1 = p.1 := (Finset.mem_filter.mp ht₁).2
          have h2 : (e t₂).1.1 = p.1 := (Finset.mem_filter.mp ht₂).2
          exact e.injective (Subtype.ext (Prod.ext (h1.trans h2.symm) heq))
        have hcard_le := (Finset.card_image_of_injOn hinj).symm.le.trans
          (Finset.card_le_card hmap_sub)
        rw [Nat.card_Ico, ← hbp_eq] at hcard_le
        omega
      obtain ⟨t, ht_mem, hbt⟩ := hex_t
      have htS₂ : t ∈ S₂ := (Finset.mem_filter.mp ht_mem).1
      have htp : (e t).1.1 = p.1 := (Finset.mem_filter.mp ht_mem).2
      have hpm : p.1 ∈ m.primeFactors := by
        rw [← htp]; exact (mem_primePowerPairs.mp (e t).2).1
      have hbt_le : (e t).1.2 ≤ m.factorization p.1 := by
        rw [← htp]; exact (mem_primePowerPairs.mp (e t).2).2.2
      have hRval_le : pairRigidity g (p.1, m₂.factorization p.1) ≤ R t := by
        have h1 := pairRigidity_mono g hpm hbp_pos hbt hbt_le
        have h2 : (p.1, (e t).1.2) = (e t).1 := Prod.ext htp.symm rfl
        rwa [h2] at h1
      have hRt_le : R t ≤ R ⟨i0.1 + 1, hi0_lt⟩ :=
        hR_dec ⟨i0.1 + 1, hi0_lt⟩ t (Fin.mk_le_mk.mpr (by
          have : i0.1 < t.1 := (Finset.mem_filter.mp htS₂).2; omega))
      have hpair_p : (p.1, m₂.factorization p.1) ∈ primePowerPairs m :=
        mem_primePowerPairs.mpr ⟨hpm, hbp_pos, hbt.trans hbt_le⟩
      have hfun_eq : modPrimePow g₂ p = fun x =>
          ZMod.castHom (dvd_trans (Nat.pow_dvd_pow p.1 (hbt.trans hbt_le)) (Nat.ordProj_dvd m p.1))
            (ZMod (p.1 ^ m₂.factorization p.1)) (g x) := by
        funext x
        change ZMod.castHom (Nat.ordProj_dvd m₂ p.1) (ZMod (primePowMod m₂ p.1))
            (ZMod.castHom _ (ZMod m₂) (g x)) =
          ZMod.castHom _ (ZMod (primePowMod m₂ p.1)) (g x)
        rw [← ZMod.natCast_zmod_val (g x), map_natCast, map_natCast, map_natCast]
      have hEq_Rval : diagRigidity (quadOffDiagMatrix (modPrimePow g₂ p)) + 1 =
          pairRigidity g (p.1, m₂.factorization p.1) := by
        simp only [pairRigidity, hpair_p, ↓reduceDIte]
        rw [hfun_eq]
        congr 3
      rw [hEq_Rval]
      exact hRval_le.trans hRt_le
    calc
      ∑ p : m₂.primeFactors, (diagRigidity (quadOffDiagMatrix (modPrimePow g₂ p)) + 1)
          ≤ ∑ _p : m₂.primeFactors, R ⟨i0.1 + 1, hi0_lt⟩ :=
        Finset.sum_le_sum fun p _ => hterm p
      _ = m₂.primeFactors.card * R ⟨i0.1 + 1, hi0_lt⟩ := by simp
      _ ≤ d * R ⟨i0.1 + 1, hi0_lt⟩ := by
        refine Nat.mul_le_mul_right _ ?_
        have hcard_le : m₂.primeFactors.card ≤ m.primeFactors.card :=
          Finset.card_le_card fun p hp => by
            rw [Nat.mem_primeFactors] at hp ⊢
            exact ⟨hp.1, dvd_trans hp.2.1 (hm_split ▸ dvd_mul_left m₂ m₁), by omega⟩
        have hpf_le_d : m.primeFactors.card ≤ d := by
          rw [hd_eq, ← card_primePowerPairs (by omega : 1 ≤ m)]
          refine Finset.card_le_card_of_injOn (fun p => (p, 1)) ?_
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
          intro p hp
          rw [Finset.mem_coe, mem_primePowerPairs]
          exact ⟨hp, le_rfl, Nat.Prime.factorization_pos_of_dvd
            (Nat.prime_of_mem_primeFactors hp) (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
        exact hcard_le.trans hpf_le_d
  let E : ℝ := 2 * (m₂ : ℝ) * ((d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ)) *
    Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) + Real.logb 2 (2 * (m₁ : ℝ)) + 1
  have hE_pos : 0 < E := by
    have : (0 : ℝ) ≤ Real.logb 2 (2 * (m₁ : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 2 * m₁))
    have : (0 : ℝ) ≤ 2 * (m₂ : ℝ) * ((d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) := by positivity
    linarith
  have hE_le : E ≤ 3 * (m : ℝ) * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
      Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) := by
    have hm₂_le : (m₂ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) (hm_split ▸ dvd_mul_left m₂ m₁)
    have hm₁_le : (m₁ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) (hm_split ▸ dvd_mul_right m₁ m₂)
    have hlog_m₁ : Real.logb 2 (2 * (m₁ : ℝ)) ≤ Real.logb 2 (2 * (m : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hR1 : (1 : ℝ) ≤ (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) := by exact_mod_cast hR_pos _
    have hterm2 : Real.logb 2 (2 * (m₁ : ℝ)) + 1 ≤
        (m : ℝ) * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) := by
      have h1 : Real.logb 2 (2 * (m₁ : ℝ)) + 1 ≤ 2 * Real.logb 2 (2 * (m : ℝ)) := by linarith
      have hdR : (1 : ℝ) ≤ (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) := by nlinarith
      have h2 : (2 : ℝ) ≤
          (m : ℝ) * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) * Real.logb 2 (n : ℝ) := by
        have hmdR : (2 : ℝ) ≤ (m : ℝ) * ((d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ)) := by nlinarith
        have := mul_le_mul hmdR hlogn_ge1 (by norm_num) (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.logb 2 (2 * (m : ℝ)))
      linarith
    have hterm1 : 2 * (m₂ : ℝ) * ((d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) ≤
        2 * (m : ℝ) * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) := by
      have hnn : 0 ≤ (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : 2 * (m₂ : ℝ) ≤ 2 * (m : ℝ)) hnn
      linarith
    dsimp only [E]; linarith
  have hE_lt_n : E < (n : ℝ) := by
    have h3md : 3 * (m : ℝ) * (d : ℝ) * Real.logb 2 (2 * (m : ℝ)) ≤ (m : ℝ) ^ (6 : ℕ) := by
      have h3 : (3 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by nlinarith
      have h1 : 3 * (m : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right h3 hm_pos.le
      have h2 : 3 * (m : ℝ) * (d : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) * (m : ℝ) * (m : ℝ) :=
        mul_le_mul h1 hd_le_m (by positivity) (by positivity)
      have h3' := mul_le_mul h2 hlog2m_le_m2 (by linarith) (by positivity)
      linarith [show (m : ℝ) ^ (2 : ℕ) * (m : ℝ) * (m : ℝ) * (m : ℝ) ^ 2 =
        (m : ℝ) ^ (6 : ℕ) by ring]
    have hK_pow : K ^ (d - 2) ≤ ((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 2) :=
      pow_le_pow_left₀ (by linarith) hK_le (d - 2)
    have hE_bd1 : E ≤ (m : ℝ) ^ (6 : ℕ) * Real.logb 2 (n : ℝ) *
        (((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 2) * (m : ℝ) ^ (17 : ℕ)) := by
      have h1 : 3 * (m : ℝ) * (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ) =
          (3 * (m : ℝ) * (d : ℝ) * Real.logb 2 (2 * (m : ℝ))) * Real.logb 2 (n : ℝ) *
            (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) := by ring
      rw [h1] at hE_le
      have h2 : (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) ≤
          ((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 2) * (m : ℝ) ^ (17 : ℕ) :=
        hRi1_bd.trans (mul_le_mul hK_pow hbase_le (by positivity) (by positivity))
      have h3 : (3 * (m : ℝ) * (d : ℝ) * Real.logb 2 (2 * (m : ℝ))) * Real.logb 2 (n : ℝ) ≤
          (m : ℝ) ^ (6 : ℕ) * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right h3md (by linarith)
      exact hE_le.trans (mul_le_mul h3 h2 (by positivity) (by positivity))
    have hE_bd2 : (m : ℝ) ^ (6 : ℕ) * Real.logb 2 (n : ℝ) *
        (((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 2) * (m : ℝ) ^ (17 : ℕ)) ≤
        (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) * (Real.logb 2 (n : ℝ)) ^ d := by
      rw [mul_pow, ← pow_mul]
      have hmpow : (m : ℝ) ^ (6 : ℕ) * (m : ℝ) ^ (24 * (d - 2)) * (m : ℝ) ^ (17 : ℕ) ≤
          (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) := by
        rw [← pow_add, ← pow_add, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have : 6 + 24 * (d - 2) + 17 ≤ 24 * d := by omega
        exact_mod_cast this
      have hlogpow : Real.logb 2 (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ (d - 2) ≤
          (Real.logb 2 (n : ℝ)) ^ d := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hlogn_ge1 (by omega)
      have hrearr : (m : ℝ) ^ (6 : ℕ) * Real.logb 2 (n : ℝ) *
          ((m : ℝ) ^ (24 * (d - 2)) * (Real.logb 2 (n : ℝ)) ^ (d - 2) * (m : ℝ) ^ (17 : ℕ)) =
          ((m : ℝ) ^ (6 : ℕ) * (m : ℝ) ^ (24 * (d - 2)) * (m : ℝ) ^ (17 : ℕ)) *
          (Real.logb 2 (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ (d - 2)) := by ring
      rw [hrearr]
      exact mul_le_mul hmpow hlogpow (by positivity) (by positivity)
    exact lt_of_le_of_lt (hE_bd1.trans hE_bd2) hmaster_lt_n
  let ε : ℝ := (2 : ℝ) ^ (-E)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) (-E)
  have hnondiv_small : ∀ j : ZMod m, ¬ (m₁ ∣ j.val) →
      ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ < ε := fun j hndvd =>
    main_case2_nondiv_small hm2 hd_pos hlog2m_ge2 hlogn_ge1 hg_deg e hR_dec hE_pos hK_def i0
      hi0_lt hgap_i0 hE_le hm₁_pos (by omega) hm_split (hfac_S S₂) j hndvd
  have hsplit := congrArg Complex.re (card_zeros_split_factor hm₁_pos (by omega) hm_split g)
  have hre_lhs : ((((Finset.univ.filter fun x : Cslib.BitString n => g x = 0).card : ℂ) /
      ((2 : ℂ) ^ n)).re) = (1 : ℝ) / (2 : ℝ) ^ n := by
    rw [huniq_zero]
    have : ((1 : ℕ) : ℂ) / ((2 : ℂ) ^ n) = (((1 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hzeros_m₂ := card_zeros_ge_of_diagRigidity hm₂_ge2 (by omega : 2 ≤ n) hg₂_deg hg₂0
  have hmain_ge : 4 * ε ≤
      (((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℝ)) /
        ((m₁ : ℝ) * (2 : ℝ) ^ n) := by
    have hm₂_le : (m₂ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) (hm_split ▸ dvd_mul_left m₂ m₁)
    have hlog_m₂ : Real.logb 2 (2 * (m₂ : ℝ)) ≤ Real.logb 2 (2 * (m : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hR₂_r : ((∑ p : m₂.primeFactors,
          (diagRigidity (quadOffDiagMatrix (modPrimePow g₂ p)) + 1) : ℕ) : ℝ) ≤
        (d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ) := by exact_mod_cast hR₂_le
    have hpow_ge : (2 : ℝ) ^ ((n : ℝ) - (2 * (m₂ : ℝ) * ((d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ)) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ))) ≤
        ((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℝ) := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hzeros_m₂
      have hlog_m₂_nn : 0 ≤ Real.logb 2 (2 * (m₂ : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 2 * m₂))
      have h1 := mul_le_mul hR₂_r hlog_m₂ hlog_m₂_nn (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (m₂ : ℝ))
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.logb 2 (n : ℝ))
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h4ε : 4 * ε * ((m₁ : ℝ) * (2 : ℝ) ^ n) =
        (2 : ℝ) ^ ((n : ℝ) - (2 * (m₂ : ℝ) * ((d : ℝ) * (R ⟨i0.1 + 1, hi0_lt⟩ : ℝ)) *
          Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ))) := by
      have hm₁_pow : (2 : ℝ) ^ (Real.logb 2 (2 * (m₁ : ℝ))) = 2 * (m₁ : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      have h2m₁ : (2 : ℝ) * (m₁ : ℝ) = (2 : ℝ) ^ (Real.logb 2 (2 * (m₁ : ℝ))) := hm₁_pow.symm
      have hstep : 4 * ε * ((m₁ : ℝ) * (2 : ℝ) ^ n) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-E) * ((2 : ℝ) * (m₁ : ℝ)) * (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_one]; ring
      rw [hstep, h2m₁, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; dsimp only [E]; ring
    rw [h4ε]
    exact hpow_ge
  have herr_le : (1 / (m : ℝ)) *
      (∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
        ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖) ≤ ε := by
    have hcard_le :
        ((Finset.univ.filter fun j : ZMod m => ¬ (m₁ ∣ j.val)).card : ℝ) ≤ (m : ℝ) := by
      have : (Finset.univ.filter fun j : ZMod m => ¬ (m₁ ∣ j.val)).card ≤ m := by
        calc
          _ ≤ (Finset.univ : Finset (ZMod m)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = m := by simp [ZMod.card]
      exact_mod_cast this
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
        ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)‖ ≤ (m : ℝ) * ε := by
      calc
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)), ε :=
          Finset.sum_le_sum fun j hj => (hnondiv_small j (Finset.mem_filter.mp hj).2).le
        _ = ((Finset.univ.filter fun j : ZMod m => ¬ (m₁ ∣ j.val)).card : ℝ) * ε := by simp
        _ ≤ (m : ℝ) * ε := mul_le_mul_of_nonneg_right hcard_le hε0.le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (m : ℝ))
    have hcancel : (1 / (m : ℝ)) * ((m : ℝ) * ε) = ε := by field_simp [hm_pos.ne']
    linarith
  have hre_rhs : (((1 / (m : ℂ)) *
        ∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x)) +
      (1 / ((m₁ : ℂ) * (2 : ℂ) ^ n)) *
        ((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℂ)).re ≥
      (((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℝ)) /
        ((m₁ : ℝ) * (2 : ℝ) ^ n) - ε := by
    have h1 : (((1 / (m : ℂ)) *
        ∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x))).re ≥ -ε := by
      have hmC : (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hmC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have habs := (Complex.abs_re_le_norm _).trans
        (norm_sum_le (Finset.univ.filter fun j : ZMod m => ¬ (m₁ ∣ j.val))
          fun j => 𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * g x))
      have h1m : 0 ≤ 1 / (m : ℝ) := by positivity
      nlinarith [(abs_le.mp habs).1]
    have h2 : ((1 / ((m₁ : ℂ) * (2 : ℂ) ^ n)) *
        ((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℂ)).re =
        (((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℝ)) /
          ((m₁ : ℝ) * (2 : ℝ) ^ n) := by
      have hc : (1 / ((m₁ : ℂ) * (2 : ℂ) ^ n)) *
          ((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℂ) =
          ((((Finset.univ.filter fun x : Cslib.BitString n => g₂ x = 0).card : ℝ) /
            ((m₁ : ℝ) * (2 : ℝ) ^ n) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [Complex.add_re, h2]
    linarith
  have hε_gt : (1 : ℝ) / (2 : ℝ) ^ n < ε := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  linarith

/-- **Case 3**: No gap exists and `R (d - 1)` is small, so all rigidities are small, producing
`≥ 2` zeros of `g` via `card_zeros_ge_two_of_diagRigidity`. -/
private lemma main_case3_contradiction {n m d : ℕ} (hm2 : 2 ≤ m) (hn3 : 3 ≤ n)
    (hd_eq : d = m.primeFactorsList.length) (hd_pos : 1 ≤ d)
    (hd_le_m : (d : ℝ) ≤ (m : ℝ))
    (hlog2m_ge2 : (2 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)))
    (hlog2m_le_m2 : Real.logb 2 (2 * (m : ℝ)) ≤ (m : ℝ) ^ 2)
    (hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hmaster_lt_n : (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) * (Real.logb 2 (n : ℝ)) ^ d < (n : ℝ))
    {g : Cslib.BitString n → ZMod m}
    (hg_deg : g ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (hg0 : g (fun _ => false) = 0)
    (huniq_zero : (Finset.univ.filter fun x : Cslib.BitString n => g x = 0).card = 1)
    (e : Fin d ≃ primePowerPairs m)
    (hR_dec : ∀ i j : Fin d, i ≤ j → pairRigidity g (e j).1 ≤ pairRigidity g (e i).1)
    (hRd_lt : (pairRigidity g (e ⟨d - 1, by omega⟩).1 : ℝ) <
      4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1)
    {K : ℝ} (hK_le : K ≤ (m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) (hK_ge1 : (1 : ℝ) ≤ K)
    (hbase_le : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1 ≤ (m : ℝ) ^ (17 : ℕ))
    (hnogap : ∀ t : Fin d, ∀ h : t.1 + 1 < d,
      ¬ (K * (pairRigidity g (e ⟨t.1 + 1, h⟩).1 : ℝ) ≤ (pairRigidity g (e t).1 : ℝ))) : False := by
  classical
  let R : Fin d → ℕ := fun t => pairRigidity g (e t).1
  have hm_r2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hR_all : ∀ s : ℕ, ∀ hs : s < d,
      (R ⟨s, hs⟩ : ℝ) ≤ K ^ (d - 1 - s) * (R ⟨d - 1, by omega⟩ : ℝ) := by
    intro s
    induction hrem : d - 1 - s generalizing s with
    | zero =>
      intro hs
      have hseq : s = d - 1 := by omega
      rw [show (⟨s, hs⟩ : Fin d) = ⟨d - 1, by omega⟩ from Fin.ext hseq]
      simp
    | succ k ih =>
      intro hs
      have hs1 : s + 1 < d := by omega
      have hlt_step : (R ⟨s, hs⟩ : ℝ) < K * (R ⟨s + 1, hs1⟩ : ℝ) :=
        not_le.mp (hnogap ⟨s, hs⟩ hs1)
      have ih' := ih (s + 1) (by omega) hs1
      have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ K)
      rw [← mul_assoc, ← pow_succ'] at hmul
      linarith
  have hR0_bd : (R ⟨0, by omega⟩ : ℝ) ≤
      K ^ (d - 1) * (4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1) := by
    have h1 := hR_all 0 (by omega)
    simp only [Nat.sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hRd_lt.le (by positivity))
  have hsum_R_le :
      (∑ p : m.primeFactors, (diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1) : ℕ) ≤
        d * R ⟨0, by omega⟩ := by
    have hterm : ∀ p : m.primeFactors,
        diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1 ≤ R ⟨0, by omega⟩ := by
      intro p
      have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hbp_pos : 1 ≤ m.factorization p.1 :=
        Nat.Prime.factorization_pos_of_dvd hp_prime (by omega) (Nat.dvd_of_mem_primeFactors p.2)
      have hpair : (p.1, m.factorization p.1) ∈ primePowerPairs m :=
        mem_primePowerPairs.mpr ⟨p.2, hbp_pos, le_rfl⟩
      let t := e.symm ⟨(p.1, m.factorization p.1), hpair⟩
      have hle : R t ≤ R ⟨0, by omega⟩ := hR_dec ⟨0, by omega⟩ t (Nat.zero_le t.1)
      have he_t : (e t).1 = (p.1, m.factorization p.1) :=
        congrArg Subtype.val (e.apply_symm_apply _)
      have ht_eq : R t = diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1 := by
        dsimp only [R]
        rw [he_t]
        simp only [pairRigidity, hpair, ↓reduceDIte]
        rfl
      rwa [ht_eq] at hle
    calc
      ∑ p : m.primeFactors, (diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1)
          ≤ ∑ _p : m.primeFactors, R ⟨0, by omega⟩ := Finset.sum_le_sum fun p _ => hterm p
      _ = m.primeFactors.card * R ⟨0, by omega⟩ := by simp
      _ ≤ d * R ⟨0, by omega⟩ := by
        refine Nat.mul_le_mul_right _ ?_
        rw [hd_eq, ← card_primePowerPairs (by omega : 1 ≤ m)]
        refine Finset.card_le_card_of_injOn (fun p => (p, 1)) ?_
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
        intro p hp
        rw [Finset.mem_coe, mem_primePowerPairs]
        exact ⟨hp, le_rfl, Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp) (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hn_ge_cond : (2 * m : ℝ) *
      ((∑ p : m.primeFactors,
        (diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1) : ℕ) : ℝ) *
      Real.logb 2 (2 * m : ℝ) ≤ (n : ℝ) := by
    have hK_pow : K ^ (d - 1) ≤ ((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith) hK_le (d - 1)
    have hR0_m : (R ⟨0, by omega⟩ : ℝ) ≤
        ((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 1) * (m : ℝ) ^ (17 : ℕ) :=
      hR0_bd.trans (mul_le_mul hK_pow hbase_le (by positivity) (by positivity))
    have h2md : 2 * (m : ℝ) * (d : ℝ) * Real.logb 2 (2 * (m : ℝ)) ≤ (m : ℝ) ^ (5 : ℕ) := by
      have h1 : 2 * (m : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by nlinarith
      have h2 : 2 * (m : ℝ) * (d : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) * (m : ℝ) :=
        mul_le_mul h1 hd_le_m (by positivity) (by positivity)
      have h3 := mul_le_mul h2 hlog2m_le_m2 (by linarith) (by positivity)
      linarith [show (m : ℝ) ^ (2 : ℕ) * (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ (5 : ℕ) by ring]
    have hsum_r : ((∑ p : m.primeFactors,
        (diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1) : ℕ) : ℝ) ≤
        (d : ℝ) * (R ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hsum_R_le
    have hstep1 : (2 * (m : ℝ)) *
        ((∑ p : m.primeFactors,
          (diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1) : ℕ) : ℝ) *
        Real.logb 2 (2 * (m : ℝ)) ≤
        (m : ℝ) ^ (5 : ℕ) *
          (((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 1) * (m : ℝ) ^ (17 : ℕ)) := by
      have hmul1 : (2 * (m : ℝ)) *
          ((∑ p : m.primeFactors,
            (diagRigidity (quadOffDiagMatrix (modPrimePow g p)) + 1) : ℕ) : ℝ) *
          Real.logb 2 (2 * (m : ℝ)) ≤
          (2 * (m : ℝ) * (d : ℝ) * Real.logb 2 (2 * (m : ℝ))) * (R ⟨0, by omega⟩ : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_r (by positivity : 0 ≤ 2 * (m : ℝ))
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.logb 2 (2 * (m : ℝ)))
        linarith
      exact hmul1.trans (mul_le_mul h2md hR0_m (by positivity) (by positivity))
    have hstep2 : (m : ℝ) ^ (5 : ℕ) *
        (((m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ)) ^ (d - 1) * (m : ℝ) ^ (17 : ℕ)) ≤
        (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) * (Real.logb 2 (n : ℝ)) ^ d := by
      rw [mul_pow, ← pow_mul]
      have hmpow : (m : ℝ) ^ (5 : ℕ) * (m : ℝ) ^ (24 * (d - 1)) * (m : ℝ) ^ (17 : ℕ) ≤
          (m : ℝ) ^ ((24 : ℝ) * (d : ℝ)) := by
        rw [← pow_add, ← pow_add, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have : 5 + 24 * (d - 1) + 17 ≤ 24 * d := by omega
        exact_mod_cast this
      have hlogpow : (Real.logb 2 (n : ℝ)) ^ (d - 1) ≤ (Real.logb 2 (n : ℝ)) ^ d :=
        pow_le_pow_right₀ hlogn_ge1 (Nat.sub_le d 1)
      have hrearr : (m : ℝ) ^ (5 : ℕ) *
          ((m : ℝ) ^ (24 * (d - 1)) * (Real.logb 2 (n : ℝ)) ^ (d - 1) * (m : ℝ) ^ (17 : ℕ)) =
          ((m : ℝ) ^ (5 : ℕ) * (m : ℝ) ^ (24 * (d - 1)) * (m : ℝ) ^ (17 : ℕ)) *
          (Real.logb 2 (n : ℝ)) ^ (d - 1) := by ring
      rw [hrearr]
      exact mul_le_mul hmpow hlogpow (by positivity) (by positivity)
    exact (hstep1.trans hstep2).trans hmaster_lt_n.le
  have h2zeros := card_zeros_ge_two_of_diagRigidity hm2 (by omega : 1 ≤ n) hg_deg hg0 hn_ge_cond
  omega

/-! ### 3. Theorem 1.2 (`thm:main`): Main Theorem -/

/-- **Theorem 1.2 (`thm:main`, `or_poly.tex:65-71`)**:
There exists a universal constant `C > 0` (`C = 100`) such that for every modulus `m ≥ 1` with
`d = m.primeFactorsList.length` prime factors counted with multiplicity, and every quadratic
Boolean polynomial `f ∈ lowDegree (ZMod m) (Fin n) 2` that weakly represents `OR_n`,
`n ≤ m ^ (C * d) ≤ m ^ (C * log₂ m)`. -/
theorem quadratic_small_modulus_cannot_represent_or :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (n : ℕ) (f : Cslib.BitString n → ZMod m),
      f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2 →
      WeaklyRepresents f (orFunc n) →
      (n : ℝ) ≤ (m : ℝ) ^ (C * (m.primeFactorsList.length : ℝ)) ∧
      (m : ℝ) ^ (C * (m.primeFactorsList.length : ℝ)) ≤
        (m : ℝ) ^ (C * Real.logb 2 (m : ℝ)) := by
  classical
  refine ⟨100, by norm_num, fun m hm n f hf hrep => ?_⟩
  set d := m.primeFactorsList.length
  have h2pow_le_m : 2 ^ d ≤ m := by
    have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
    rw [← hprod]
    exact two_pow_length_le_prod m.primeFactorsList fun p hp =>
      (Nat.prime_of_mem_primeFactorsList hp).two_le
  have hd_le_logb : (d : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h1 : (2 : ℝ) ^ d ≤ (m : ℝ) := by exact_mod_cast h2pow_le_m
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hsecond : (m : ℝ) ^ ((100 : ℝ) * (d : ℝ)) ≤ (m : ℝ) ^ ((100 : ℝ) * Real.logb 2 (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
  refine ⟨?_, hsecond⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hn0 : n = 0 := by
      by_contra hne
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hne
      have hdisj := weaklyRepresents_orFunc_iff f |>.mp hrep (fun _ => true) ⟨⟨0, hn_pos⟩, rfl⟩
      exact hdisj (Subsingleton.elim _ _)
    subst hn0; simp
  have hm2 : 2 ≤ m := by omega
  have hd_pos : 1 ≤ d := by
    have hne : m.primeFactorsList ≠ [] := by
      intro hemp
      have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
      rw [hemp, List.prod_nil] at hprod
      omega
    exact List.length_pos_iff.mpr hne
  by_cases hn2 : n ≤ 2
  · have h1 : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℝ) := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h3 : (2 : ℝ) ^ (100 : ℝ) ≤ (m : ℝ) ^ ((100 : ℝ) * (d : ℝ)) := by
      calc
        (2 : ℝ) ^ (100 : ℝ) ≤ (m : ℝ) ^ (100 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm2) (by norm_num)
        _ ≤ (m : ℝ) ^ ((100 : ℝ) * (d : ℝ)) := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
    linarith
  have hn3 : 3 ≤ n := by omega
  by_contra hlt
  have hgt : (m : ℝ) ^ ((100 : ℝ) * (d : ℝ)) < (n : ℝ) := not_le.mp hlt
  let g : Cslib.BitString n → ZMod m := fun x => f x - f (fun _ => false)
  have hg_deg : g ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2 :=
    Submodule.sub_mem _ hf (Cslib.BitString.const_mem_lowDegree 2 (f (fun _ => false)))
  have hg0 : g (fun _ => false) = 0 := sub_self _
  have huniq_zero : (Finset.univ.filter fun x : Cslib.BitString n => g x = 0).card = 1 := by
    have hset : (Finset.univ.filter fun x : Cslib.BitString n => g x = 0) = {fun _ => false} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hgx
        have hfx : f x = f (fun _ => false) := sub_eq_zero.mp hgx
        funext i
        by_contra hxi
        have htrue : x i = true := by cases h : x i <;> simp_all
        exact (weaklyRepresents_orFunc_iff f).mp hrep x ⟨i, htrue⟩ hfx
      · rintro rfl; exact hg0
    rw [hset, Finset.card_singleton]
  have hPairs_card : (primePowerPairs m).card = d := card_primePowerPairs hm
  obtain ⟨e0, he0⟩ := exists_decreasing_equiv (pairRigidity g) (primePowerPairs m)
  let e : Fin d ≃ primePowerPairs m := (Fin.castOrderIso hPairs_card.symm).toEquiv.trans e0
  have hR_dec : ∀ i j : Fin d, i ≤ j → pairRigidity g (e j).1 ≤ pairRigidity g (e i).1 :=
    fun i j hij =>
      he0 ((Fin.castOrderIso hPairs_card.symm) i) ((Fin.castOrderIso hPairs_card.symm) j) hij
  have hm_r2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hd_r1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hd_le_m : (d : ℝ) ≤ (m : ℝ) := by
    have : d ≤ m := (Nat.lt_two_pow_self (n := d)).le.trans h2pow_le_m
    exact_mod_cast this
  have hlog2m_ge2 : (2 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4
    rwa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hlog2m_le_m2 : Real.logb 2 (2 * (m : ℝ)) ≤ (m : ℝ) ^ 2 := by
    have h2m_le : 2 * m ≤ 2 ^ (m ^ 2) := by
      have h1 : 2 * m ≤ m ^ 2 := by nlinarith
      exact h1.trans (Nat.lt_two_pow_self (n := m ^ 2)).le
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast h2m_le : (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (m ^ 2))
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_pow] at hlog
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ (n : ℝ))
    rwa [Real.logb_self_eq_one (by norm_num)] at hlog
  have hmaster_lt_n := master_bound_lt_n hm2 hn3 hd_pos hd_le_m hgt
  let K : ℝ := 160000 * (m : ℝ) ^ 3 * (d : ℝ) * Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (n : ℝ)
  have hK_le : K ≤ (m : ℝ) ^ (24 : ℕ) * Real.logb 2 (n : ℝ) := by
    have h16 : (160000 : ℝ) ≤ (m : ℝ) ^ (18 : ℕ) := by
      have : (160000 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hm_r2 18)
    have hprod :
        160000 * (m : ℝ) ^ 3 * (d : ℝ) * Real.logb 2 (2 * (m : ℝ)) ≤ (m : ℝ) ^ (24 : ℕ) := by
      have h1 : (m : ℝ) ^ (18 : ℕ) * (m : ℝ) ^ 3 * (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ (24 : ℕ) := by
        ring
      have h2 : 160000 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (18 : ℕ) * (m : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
      have h3 : 160000 * (m : ℝ) ^ 3 * (d : ℝ) ≤ (m : ℝ) ^ (18 : ℕ) * (m : ℝ) ^ 3 * (m : ℝ) :=
        mul_le_mul h2 hd_le_m (by positivity) (by positivity)
      have h4 := mul_le_mul h3 hlog2m_le_m2 (by linarith) (by positivity)
      linarith
    dsimp only [K]
    exact mul_le_mul_of_nonneg_right hprod (by linarith)
  have hK_ge1 : (1 : ℝ) ≤ K := by
    have h1 : (1 : ℝ) ≤ 160000 * (m : ℝ) ^ 3 * (d : ℝ) := by nlinarith [pow_pos hm_pos 3]
    have h2 : (1 : ℝ) ≤ 160000 * (m : ℝ) ^ 3 * (d : ℝ) * Real.logb 2 (2 * (m : ℝ)) := by nlinarith
    dsimp only [K]; nlinarith
  have hbase_le : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1 ≤ (m : ℝ) ^ (17 : ℕ) := by
    have h4001 : (4001 : ℝ) ≤ (m : ℝ) ^ (13 : ℕ) := by
      have : (4001 : ℝ) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hm_r2 13)
    have hm4 : (1 : ℝ) ≤ (m : ℝ) ^ (4 : ℕ) := by nlinarith
    have h1 : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) ≤ 4000 * (m : ℝ) ^ (4 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hlog2m_le_m2 (by positivity : 0 ≤ 4000 * (m : ℝ) ^ 2)
      linarith
    have h2 : (4001 : ℝ) * (m : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) ^ (13 : ℕ) * (m : ℝ) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_right h4001 (by positivity)
    have h3 : (m : ℝ) ^ (13 : ℕ) * (m : ℝ) ^ (4 : ℕ) = (m : ℝ) ^ (17 : ℕ) := by ring
    linarith
  by_cases hcase1 : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (2 * (m : ℝ)) + 1 ≤
      (pairRigidity g (e ⟨d - 1, by omega⟩).1 : ℝ)
  · exact main_case1_contradiction hm2 hd_pos hg_deg huniq_zero hgt e hR_dec hcase1
  · have hRd_lt := not_le.mp hcase1
    let gapSet : Finset (Fin d) := Finset.univ.filter fun t =>
      ∃ h : t.1 + 1 < d,
        K * (pairRigidity g (e ⟨t.1 + 1, h⟩).1 : ℝ) ≤ (pairRigidity g (e t).1 : ℝ)
    by_cases hgap : gapSet.Nonempty
    · obtain ⟨i0, hi0_mem, hi0_max⟩ := Finset.exists_max_image gapSet Fin.val hgap
      obtain ⟨hi0_lt, hgap_i0⟩ := (Finset.mem_filter.mp hi0_mem).2
      exact main_case2_contradiction hm2 hn3 rfl hd_pos hd_le_m hlog2m_ge2 hlog2m_le_m2 hlogn_ge1
        hmaster_lt_n hg_deg hg0 huniq_zero e hR_dec hRd_lt rfl hK_le hK_ge1 hbase_le i0 hi0_lt
        hgap_i0 (fun t ht => hi0_max t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
    · exact main_case3_contradiction hm2 hn3 rfl hd_pos hd_le_m hlog2m_ge2 hlog2m_le_m2 hlogn_ge1
        hmaster_lt_n hg_deg hg0 huniq_zero e hR_dec hRd_lt hK_le hK_ge1 hbase_le
        (fun t ht hle => hgap ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hle⟩⟩)

/-! ### 4. Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate intended-domain witness for **Theorem 1.2 (`thm:main`)**: over composite modulus
`m = 6` (`d = 2`), the genuinely quadratic polynomial `f(x₀, x₁) = x₀ + x₁ + x₀ x₁` lies in
`lowDegree (ZMod 6) (Fin 2) 2` and weakly represents `orFunc 2`. -/
theorem main_theorem_nonvacuous :
    let f : Cslib.BitString 2 → ZMod 6 := fun x =>
      bitVec (ZMod 6) x 0 + bitVec (ZMod 6) x 1 + bitVec (ZMod 6) x 0 * bitVec (ZMod 6) x 1
    f ∈ Cslib.BitString.lowDegree (ZMod 6) (Fin 2) 2 ∧ WeaklyRepresents f (orFunc 2) := by
  intro f
  have h0 : (fun x : Cslib.BitString 2 => bitVec (ZMod 6) x 0) ∈
      Cslib.BitString.lowDegree (ZMod 6) (Fin 2) 2 := by
    have heq : (fun x : Cslib.BitString 2 => bitVec (ZMod 6) x 0) =
        Cslib.BitString.monomial (ZMod 6) ({0} : Finset (Fin 2)) :=
      funext fun x => by simp [bitVec_apply, Cslib.BitString.monomial]
    rw [heq]
    exact Cslib.BitString.monomial_mem_lowDegree (by simp)
  have h1 : (fun x : Cslib.BitString 2 => bitVec (ZMod 6) x 1) ∈
      Cslib.BitString.lowDegree (ZMod 6) (Fin 2) 2 := by
    have heq : (fun x : Cslib.BitString 2 => bitVec (ZMod 6) x 1) =
        Cslib.BitString.monomial (ZMod 6) ({1} : Finset (Fin 2)) :=
      funext fun x => by simp [bitVec_apply, Cslib.BitString.monomial]
    rw [heq]
    exact Cslib.BitString.monomial_mem_lowDegree (by simp)
  have h01 : (fun x : Cslib.BitString 2 => bitVec (ZMod 6) x 0 * bitVec (ZMod 6) x 1) ∈
      Cslib.BitString.lowDegree (ZMod 6) (Fin 2) 2 := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have heq : (fun x : Cslib.BitString 2 => bitVec (ZMod 6) x 0 * bitVec (ZMod 6) x 1) =
        Cslib.BitString.monomial (ZMod 6) ({0, 1} : Finset (Fin 2)) :=
      funext fun x => by simp [bitVec_apply, Cslib.BitString.monomial, Finset.prod_pair hne]
    rw [heq]
    exact Cslib.BitString.monomial_mem_lowDegree (by rw [Finset.card_pair hne])
  have hdeg : f ∈ Cslib.BitString.lowDegree (ZMod 6) (Fin 2) 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h01
  refine ⟨hdeg, (weaklyRepresents_orFunc_iff f).mpr fun x ⟨i, hi⟩ => ?_⟩
  have hf0 : f (fun _ => false) = 0 := by simp [f, bitVec_apply, Cslib.BitString.bitVal]
  rw [hf0]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · fin_cases i <;> simp_all
  · simp only [f, bitVec_apply, hx0, hx1, Cslib.BitString.bitVal, Bool.false_eq_true, ↓reduceIte]
    decide
  · simp only [f, bitVec_apply, hx0, hx1, Cslib.BitString.bitVal, Bool.false_eq_true, ↓reduceIte]
    decide
  · simp only [f, bitVec_apply, hx0, hx1, Cslib.BitString.bitVal, ↓reduceIte]; decide

/-- Non-degenerate intended-domain witness for **Theorem 3.2 (`thm:2soln`)**: over composite modulus
`m = 6`, `n = 80`, the genuinely quadratic polynomial `f(x) = x₀ * x₁` has `f 0 = 0`,
`∑_{q ‖ 6} brank(f mod q) ≤ 4`, and satisfies the threshold `m * r * log₂ m ≤ n`. -/
theorem thm_2soln_nonvacuous :
    let f : Cslib.BitString 80 → ZMod 6 := fun x =>
      bitVec (ZMod 6) x 0 * bitVec (ZMod 6) x 1
    f ∈ Cslib.BitString.lowDegree (ZMod 6) (Fin 80) 2 ∧
      (∃ x₀ : Cslib.BitString 80, f x₀ = 0) ∧
      (6 : ℝ) * ((∑ p : (6 : ℕ).primeFactors, boolRank (modPrimePow f p) : ℕ) : ℝ) *
        Real.logb 2 (6 : ℝ) ≤ (80 : ℝ) := by
  intro f
  have hdeg : f ∈ Cslib.BitString.lowDegree (ZMod 6) (Fin 80) 2 := by
    have hne : (0 : Fin 80) ≠ 1 := by decide
    have heq : f = Cslib.BitString.monomial (ZMod 6) ({0, 1} : Finset (Fin 80)) :=
      funext fun x => by simp [f, bitVec_apply, Cslib.BitString.monomial, Finset.prod_pair hne]
    rw [heq]
    exact Cslib.BitString.monomial_mem_lowDegree (by rw [Finset.card_pair hne])
  have hzero : ∃ x₀ : Cslib.BitString 80, f x₀ = 0 :=
    ⟨fun _ => false, by simp [f, bitVec_apply, Cslib.BitString.bitVal]⟩
  have hbr_le2 : ∀ p : (6 : ℕ).primeFactors, boolRank (modPrimePow f p) ≤ 2 := by
    intro p
    let v : Fin 2 → Fin 80 → ZMod (primePowMod 6 p.1) := fun j =>
      if j = 0 then Pi.single 0 1 else Pi.single 1 1
    refine boolRank_le_of_factors ⟨v, fun y => y 0 * y 1, fun x => ?_⟩
    have hd : ∀ (k : Fin 80), (Pi.single k (1 : ZMod (primePowMod 6 p.1))) ⬝ᵥ
        bitVec (ZMod (primePowMod 6 p.1)) x =
        ZMod.castHom (Nat.ordProj_dvd 6 p.1) (ZMod (primePowMod 6 p.1)) (bitVec (ZMod 6) x k) := by
      intro k
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      cases x k <;> simp [bitVec_apply, Cslib.BitString.bitVal]
    have hv0 : v 0 = Pi.single 0 1 := by simp [v]
    have hv1 : v 1 = Pi.single 1 1 := by simp [v]
    simp only [modPrimePow_apply, f, map_mul]
    rw [hv0, hv1, hd 0, hd 1]
  have hpf_eq : (6 : ℕ).primeFactors = {2, 3} := by
    ext q
    rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      have hle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      have h2 : 2 ≤ q := hq.two_le
      interval_cases q
      · left; rfl
      · right; rfl
      · omega
      · omega
      · exact absurd hq (by decide)
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
      · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
  have hpf_card : (6 : ℕ).primeFactors.card = 2 := by
    rw [hpf_eq, Finset.card_pair (by norm_num)]
  have hsum_le : ∑ p : (6 : ℕ).primeFactors, boolRank (modPrimePow f p) ≤ 4 := by
    calc
      ∑ p : (6 : ℕ).primeFactors, boolRank (modPrimePow f p)
          ≤ ∑ _p : (6 : ℕ).primeFactors, 2 := Finset.sum_le_sum fun p _ => hbr_le2 p
      _ = (6 : ℕ).primeFactors.card * 2 := by simp
      _ = 4 := by rw [hpf_card]
  have hlog6 : Real.logb 2 (6 : ℝ) ≤ 3 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : (6 : ℝ) ≤ 8)
    rwa [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hlog6_nonneg : 0 ≤ Real.logb 2 (6 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
  have hsum_r : ((∑ p : (6 : ℕ).primeFactors, boolRank (modPrimePow f p) : ℕ) : ℝ) ≤ 4 := by
    exact_mod_cast hsum_le
  refine ⟨hdeg, hzero, ?_⟩
  nlinarith

/-- Non-degenerate intended-domain witness for **Theorem 4.1 (`thm:rigid`)**: over composite modulus
`m = 6`, for any `C > 0`, the genuinely quadratic polynomial `f(x₀, x₁) = x₀ * x₁` and
`p = 3 ∈ (6).primeFactors` satisfy ALL hypotheses of `norm_expect_stdAddChar_lt_of_boolRank_ge`
at `ε = 2 ^ (-1 / (C * 36)) ∈ (0, 1)`. -/
theorem thm_rigid_nonvacuous (C : ℝ) (hC : 0 < C) :
    let f : Cslib.BitString 2 → ZMod 6 := fun x => bitVec (ZMod 6) x 0 * bitVec (ZMod 6) x 1
    let p : (6 : ℕ).primeFactors :=
      ⟨3, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩⟩
    let ε : ℝ := (2 : ℝ) ^ (-(1 / (C * (6 : ℝ) ^ 2)))
    f ∈ Cslib.BitString.lowDegree (ZMod 6) (Fin 2) 2 ∧
      0 < ε ∧ ε < 1 ∧
      C * (6 : ℝ) ^ 2 * Real.logb 2 (1 / ε) ≤ (boolRank (modPrimePow f p) : ℝ) := by
  intro f p ε
  have hdeg : f ∈ Cslib.BitString.lowDegree (ZMod 6) (Fin 2) 2 := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have heq : f = Cslib.BitString.monomial (ZMod 6) ({0, 1} : Finset (Fin 2)) :=
      funext fun x => by simp [f, bitVec_apply, Cslib.BitString.monomial, Finset.prod_pair hne]
    rw [heq]
    exact Cslib.BitString.monomial_mem_lowDegree (by rw [Finset.card_pair hne])
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) _
  have hε1 : ε < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < 1 / (C * (6 : ℝ) ^ 2) := by positivity
    linarith)
  have hbr_ge1 : 1 ≤ boolRank (modPrimePow f p) := by
    by_contra hlt
    have h0 : boolRank (modPrimePow f p) = 0 := by omega
    have hq_ge2 : 2 ≤ primePowMod 6 3 := by
      have hfac : 1 ≤ (6 : ℕ).factorization 3 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by norm_num) (by norm_num)
      calc
        2 ≤ 3 := by norm_num
        _ = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (6 : ℕ).factorization 3 := Nat.pow_le_pow_right (by norm_num) hfac
    obtain ⟨v, F, hF⟩ := factorsThroughBoolLinear_boolRank (by omega : 1 ≤ primePowMod 6 3)
      (modPrimePow f p)
    have heq : modPrimePow f p ![false, false] = modPrimePow f p ![true, true] := by
      rw [hF ![false, false], hF ![true, true]]
      congr 1; funext i; exact (Nat.not_lt_zero i.1 (h0 ▸ i.2)).elim
    have hval0 : modPrimePow f p ![false, false] = 0 := by
      simp [modPrimePow_apply, f, bitVec_apply, Cslib.BitString.bitVal]
    have hval1 : modPrimePow f p ![true, true] = 1 := by
      simp [modPrimePow_apply, f, bitVec_apply, Cslib.BitString.bitVal]
    have : Nontrivial (ZMod (primePowMod 6 3)) := ZMod.nontrivial_iff.mpr (by omega)
    rw [hval0, hval1] at heq
    exact zero_ne_one heq
  have hlog : Real.logb 2 (1 / ε) = 1 / (C * (6 : ℝ) ^ 2) := by
    simp only [ε, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨hdeg, hε0, hε1, ?_⟩
  rw [hlog]
  have hcancel : C * (6 : ℝ) ^ 2 * (1 / (C * (6 : ℝ) ^ 2)) = 1 := by
    have : C * (6 : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [this]
  rw [hcancel]
  exact_mod_cast hbr_ge1

end Papers.arxiv_1509_08896
