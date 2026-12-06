module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Wen Deng, Ji-Qing Han, "Ramanujan
   subspace pursuit for signal periodic decomposition", arXiv:1512.08112 (v1),
   https://arxiv.org/abs/1512.08112. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_1512_08112.Defs

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.Count
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Orthogonal Decomposition of Periodic Subspaces and Spanning of Ramanujan Subspaces

This module formalizes Section 5.1 and the periodic representation spanning condition of
Section 4.2 of Shi-Wen Deng and Ji-Qing Han, *Ramanujan subspace pursuit for signal periodic
decomposition* (`arXiv:1512.08112v1`), proved under standard Lean axioms.

## Main declarations

* `ramanujanSubspace_le_periodicSubspace_of_dvd`, `ramanujanSubspace_eq_periodicSubspace_one`,
  `ramanujanSubspace_ne_periodicSubspace_of_one_lt`,
  `ramanujanSubspace_lt_periodicSubspace_of_dvd_of_one_lt`: containment of divisor Ramanujan
  subspaces $\mathcal{S}_d \subseteq \mathcal{P}_q$ for $d \mid q$, equality at $q = 1$, and
  strict containment for $q > 1$ when $q \le N$.
* `sum_intRamanujanSum_mul_sub_eq_zero_of_dvd_ne`, `isOrtho_ramanujanSubspaceBase_of_dvd_ne`,
  `isOrtho_ramanujanSubspace_of_dvd_ne`: orthogonality of Ramanujan sum columns modulo $q$ and
  pairwise orthogonality $\mathcal{S}_{d_1} \perp \mathcal{S}_{d_2}$ in $\mathbb{R}^N$ for
  distinct divisors $d_1, d_2 \mid q$ when $q \mid N$.
* `ramanujanSubspace_not_isOrtho_when_not_dvd`: counterexample showing $\mathcal{S}_1$ and
  $\mathcal{S}_2$ are not orthogonal in $\mathbb{R}^3$ when $q = 2 \nmid 3$.
* `orthogonalFamily_ramanujanSubspace_divisors`,
  `iSup_ramanujanSubspace_divisors_eq_periodicSubspace`,
  `directSum_isInternal_ramanujanSubspace_divisors`,
  `periodicSubspace_eq_sum_starProjection`, `periodicSubspace_norm_sq_eq_sum_starProjection`,
  `finrank_periodicSubspace_eq_sum_finrank_ramanujanSubspace`:
  orthogonal direct sum decomposition $\mathcal{P}_q = \bigoplus_{d \mid q} \mathcal{S}_d$,
  signal projection decomposition, Parseval energy identity, and Euler totient dimension
  identities.
* `totientSum`, `iSup_ramanujanSubspace_Icc_eq_top_of_totient_sum_ge`,
  `exists_max_starProjection_norm_sq_pos_of_totient_sum_ge`: totient sum
  $\Phi(Q) = \sum_{q=1}^Q \phi(q)$, full-space spanning
  $\mathcal{S}_1 + \cdots + \mathcal{S}_Q = \mathbb{R}^N$ when $\Phi(Q) \ge N$, and uniform
  positive lower bound on the maximum squared orthogonal projection norm on the unit sphere.

## Source correspondence (`arXiv:1512.08112v1`, `script_RSP.tex`)

* Lemma 1 (`script_RSP.tex:1223-1229`): `ramanujanSubspace_le_periodicSubspace_of_dvd`,
  `ramanujanSubspace_eq_periodicSubspace_one`,
  `ramanujanSubspace_ne_periodicSubspace_of_one_lt`,
  `ramanujanSubspace_lt_periodicSubspace_of_dvd_of_one_lt`.
* Theorem 4 (`script_RSP.tex:1253-1260`): `sum_intRamanujanSum_mul_sub_eq_zero_of_dvd_ne`,
  `isOrtho_ramanujanSubspaceBase_of_dvd_ne`, `isOrtho_ramanujanSubspace_of_dvd_ne`, and
  counterexample `ramanujanSubspace_not_isOrtho_when_not_dvd` when $q \nmid N$.
* Corollary 1, Equations (51)–(52) (`script_RSP.tex:1291-1314`):
  `orthogonalFamily_ramanujanSubspace_divisors`,
  `iSup_ramanujanSubspace_divisors_eq_periodicSubspace`,
  `directSum_isInternal_ramanujanSubspace_divisors`,
  `periodicSubspace_eq_sum_starProjection`, `periodicSubspace_norm_sq_eq_sum_starProjection`,
  `finrank_periodicSubspace_eq_sum_totient`.
* Section 4.2 spanning condition ($\Phi(Q) \ge N$, `script_RSP.tex:1054-1056`) and Mallat
  dictionary lower bound: `totientSum`, `iSup_ramanujanSubspace_Icc_eq_top_of_totient_sum_ge`,
  `exists_max_starProjection_norm_sq_pos_of_totient_sum_ge`.
-/

public section

namespace Papers.arxiv_1512_08112

open scoped InnerProductSpace
open Matrix Polynomial

/-! ### Containment of divisor Ramanujan subspaces in the periodic subspace -/

/-- Lemma 1 (`script_RSP.tex:1223-1229`): whenever `d ∣ q`, the `d`-Ramanujan subspace is
contained in the `q`-periodic subspace. -/
theorem ramanujanSubspace_le_periodicSubspace_of_dvd {d q N : ℕ} [NeZero d] [NeZero q]
    (hdq : d ∣ q) :
    ramanujanSubspace d N ≤ periodicSubspace q N :=
  (ramanujanSubspace_le_periodicSubspace d N).trans (periodicSubspace_le_of_dvd hdq)

private lemma ramanujanSubspaceBase_one :
    ramanujanSubspaceBase 1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [ramanujanSubspaceBase_def]
  refine ⟨v, ?_⟩
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    ramanujanMatrix_apply]

/-- For period `q = 1`, the Ramanujan subspace coincides with the `1`-periodic subspace. -/
theorem ramanujanSubspace_eq_periodicSubspace_one (N : ℕ) :
    ramanujanSubspace 1 N = periodicSubspace 1 N := by
  rw [ramanujanSubspace_def, ramanujanSubspaceBase_one, Submodule.map_top, periodicSubspace_def]

/-- For `1 < q` and `q ≤ N`, the Ramanujan subspace is strictly smaller than the `q`-periodic
subspace, so equality fails. -/
theorem ramanujanSubspace_ne_periodicSubspace_of_one_lt {q N : ℕ} [NeZero q]
    (hq : 1 < q) (hqN : q ≤ N) :
    ramanujanSubspace q N ≠ periodicSubspace q N := by
  intro heq
  let onesBase : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hmem_per : periodicExtend q N onesBase ∈ periodicSubspace q N := by
    rw [periodicSubspace_def]
    exact ⟨onesBase, rfl⟩
  rw [← heq, mem_ramanujanSubspace_iff] at hmem_per
  obtain ⟨v, hv, hv_eq⟩ := hmem_per
  have hv_ones : v = onesBase := periodicExtend_injective_of_le hqN hv_eq
  have hsum_zero : ∑ i : Fin q, v i = 0 := sum_eq_zero_of_mem_ramanujanSubspaceBase hq hv
  have hsum_q : ∑ i : Fin q, v i = (q : ℝ) := by
    rw [hv_ones]
    simp [onesBase]
  have hq_zero : (q : ℝ) = 0 := hsum_q.symm.trans hsum_zero
  exact (Nat.cast_ne_zero.mpr (by omega : q ≠ 0)) hq_zero

/-- For `1 < q`, `q ≤ N`, and any divisor `d ∣ q`, the `d`-Ramanujan subspace is strictly
contained in the `q`-periodic subspace. -/
theorem ramanujanSubspace_lt_periodicSubspace_of_dvd_of_one_lt {d q N : ℕ} [NeZero d] [NeZero q]
    (hdq : d ∣ q) (hq : 1 < q) (hqN : q ≤ N) :
    ramanujanSubspace d N < periodicSubspace q N := by
  refine lt_of_le_of_ne (ramanujanSubspace_le_periodicSubspace_of_dvd hdq) ?_
  by_cases hd_eq : d = q
  · subst hd_eq
    exact ramanujanSubspace_ne_periodicSubspace_of_one_lt hq hqN
  · intro heq
    have hd_le_q : d ≤ q := Nat.le_of_dvd (NeZero.pos q) hdq
    have hd_lt_q : d < q := lt_of_le_of_ne hd_le_q hd_eq
    have hper_le : periodicSubspace q N ≤ periodicSubspace d N := by
      rw [← heq]
      exact ramanujanSubspace_le_periodicSubspace d N
    have hfin_le : Module.finrank ℝ (periodicSubspace q N) ≤
        Module.finrank ℝ (periodicSubspace d N) :=
      Submodule.finrank_mono hper_le
    rw [finrank_periodicSubspace_of_le hqN,
      finrank_periodicSubspace_of_le (hd_le_q.trans hqN)] at hfin_le
    omega

/-! ### Orthogonality of Ramanujan subspaces across distinct divisors -/

private lemma stdAddChar_div_mul_eq {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q) (x : ℤ) :
    ZMod.stdAddChar (x : ZMod d) =
      ZMod.stdAddChar ((((q / d : ℕ) : ℤ) * x : ℤ) : ZMod q) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  obtain ⟨m, rfl⟩ := hdq
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hq0
  have : NeZero m := ⟨hm0⟩
  rw [Nat.mul_div_cancel_left m (NeZero.pos d)]
  exact (ZMod.stdAddChar_intCast_natCast_mul x).symm

private lemma gcd_val_div_mul_unit {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q)
    (u : (ZMod d)ˣ) :
    Nat.gcd ((((q / d) * (u : ZMod d).val : ℕ) : ZMod q).val) q = q / d := by
  have hq0 : q ≠ 0 := NeZero.ne q
  obtain ⟨m, rfl⟩ := hdq
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hq0)
  rw [Nat.mul_div_cancel_left m (NeZero.pos d), ZMod.val_natCast]
  have hu_lt : m * (u : ZMod d).val < d * m := by
    rw [mul_comm d m]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm_pos
  rw [Nat.mod_eq_of_lt hu_lt, mul_comm d m, Nat.gcd_mul_left,
    (ZMod.val_coe_unit_coprime u).gcd_eq_one, mul_one]

private lemma natCast_div_mul_unit_ne {q d₁ d₂ : ℕ} [NeZero q] [NeZero d₁] [NeZero d₂]
    (hd₁ : d₁ ∣ q) (hd₂ : d₂ ∣ q) (hne : d₁ ≠ d₂)
    (u₁ : (ZMod d₁)ˣ) (u₂ : (ZMod d₂)ˣ) :
    (((q / d₁) * (u₁ : ZMod d₁).val : ℕ) : ZMod q) ≠
      (((q / d₂) * (u₂ : ZMod d₂).val : ℕ) : ZMod q) := by
  intro heq
  have hgcd := congrArg (fun z : ZMod q ↦ Nat.gcd z.val q) heq
  simp only [gcd_val_div_mul_unit hd₁ u₁, gcd_val_div_mul_unit hd₂ u₂] at hgcd
  have h1 : d₁ * (q / d₁) = q := Nat.mul_div_cancel' hd₁
  have h2 : d₂ * (q / d₂) = q := Nat.mul_div_cancel' hd₂
  have hdiv_pos : 0 < q / d₂ := by
    by_contra h0
    have h0' : q / d₂ = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at h2
    exact NeZero.ne q h2.symm
  rw [hgcd] at h1
  exact hne (Nat.eq_of_mul_eq_mul_right hdiv_pos (h1.trans h2.symm))

/-- Convolution of integer Ramanujan sums over `Finset.range q` vanishes for distinct divisors
`d₁, d₂` of `q`. -/
theorem sum_intRamanujanSum_mul_sub_eq_zero_of_dvd_ne {q d₁ d₂ : ℕ} [NeZero q]
    (hd₁ : d₁ ∣ q) (hd₂ : d₂ ∣ q) (hne : d₁ ≠ d₂) (a b : ℤ) :
    ∑ k ∈ Finset.range q,
      ZMod.intRamanujanSum d₁ (a - k) * ZMod.intRamanujanSum d₂ (k - b) = 0 := by
  have : NeZero d₁ := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hd₁⟩
  have : NeZero d₂ := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hd₂⟩
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [← ZMod.sum_val_eq_sum_range
    (fun k : ℕ ↦ (ZMod.intRamanujanSum d₁ (a - k) : ℂ) *
      (ZMod.intRamanujanSum d₂ (k - b) : ℂ))]
  have hexpand : ∀ k : ZMod q,
      (ZMod.intRamanujanSum d₁ (a - (k.val : ℤ)) : ℂ) *
          (ZMod.intRamanujanSum d₂ ((k.val : ℤ) - b) : ℂ) =
        ∑ u₁ : (ZMod d₁)ˣ, ∑ u₂ : (ZMod d₂)ˣ,
          ZMod.stdAddChar
            (((q / d₁ : ℕ) : ZMod q) * (a : ZMod q) * ((u₁ : ZMod d₁).val : ZMod q) -
              ((q / d₂ : ℕ) : ZMod q) * (b : ZMod q) * ((u₂ : ZMod d₂).val : ZMod q)) *
            ZMod.stdAddChar
              (k * ((((q / d₂) * (u₂ : ZMod d₂).val : ℕ) : ZMod q) -
                (((q / d₁) * (u₁ : ZMod d₁).val : ℕ) : ZMod q))) := by
    intro k
    rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum d₁,
      ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum d₂,
      ZMod.ramanujanSum_eq_sum_units, ZMod.ramanujanSum_eq_sum_units, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
    have hc₁ : ((a - (k.val : ℤ) : ℤ) : ZMod d₁) * (u₁ : ZMod d₁) =
        (((a - (k.val : ℤ)) * ((u₁ : ZMod d₁).val : ℤ) : ℤ) : ZMod d₁) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hc₂ : (((k.val : ℤ) - b : ℤ) : ZMod d₂) * (u₂ : ZMod d₂) =
        ((((k.val : ℤ) - b) * ((u₂ : ZMod d₂).val : ℤ) : ℤ) : ZMod d₂) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hc₁, hc₂, stdAddChar_div_mul_eq hd₁, stdAddChar_div_mul_eq hd₂,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_zmod_val]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u₂ _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsub_ne :
      ((((q / d₂) * (u₂ : ZMod d₂).val : ℕ) : ZMod q) -
        (((q / d₁) * (u₁ : ZMod d₁).val : ℕ) : ZMod q)) ≠ 0 :=
    sub_ne_zero.mpr (natCast_div_mul_unit_ne hd₂ hd₁ hne.symm u₂ u₁)
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    ite_eq_right_iff.mpr fun h ↦ absurd h hsub_ne]
  simp

private lemma ramanujanExtend_coord {d N : ℕ} [NeZero d] (u : EuclideanSpace ℝ (Fin d))
    (k : Fin N) :
    periodicExtend d N (Matrix.toEuclideanLin (ramanujanMatrix d) u) k =
      ∑ r : Fin d, (ZMod.intRamanujanSum d ((k.1 : ℤ) - (r.1 : ℤ)) : ℝ) * u r := by
  rw [periodicExtend_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ramanujanMatrix_apply_int]
  congr 2
  have hmod : ((k.1 % d : ℕ) : ℤ) - (r.1 : ℤ) =
      ((k.1 : ℤ) - (r.1 : ℤ)) - ((k.1 / d : ℕ) : ℤ) * (d : ℤ) := by
    have hdiv : (d : ℤ) * ((k.1 / d : ℕ) : ℤ) + ((k.1 % d : ℕ) : ℤ) = (k.1 : ℤ) := by
      exact_mod_cast Nat.div_add_mod k.1 d
    linarith
  rw [hmod, sub_eq_add_neg, ← neg_mul, ZMod.intRamanujanSum_add_mul_right]

private lemma periodicExtend_ramanujanMatrix_mem (d N : ℕ) [NeZero d]
    (w : EuclideanSpace ℝ (Fin d)) :
    periodicExtend d N (Matrix.toEuclideanLin (ramanujanMatrix d) w) ∈
      ramanujanSubspace d N := by
  rw [mem_ramanujanSubspace_iff]
  refine ⟨Matrix.toEuclideanLin (ramanujanMatrix d) w, ?_, rfl⟩
  rw [ramanujanSubspaceBase_def]
  exact ⟨w, rfl⟩

/-- At period length `q`, the Ramanujan subspaces associated with distinct divisors `d₁, d₂` of
`q` are orthogonal in `EuclideanSpace ℝ (Fin q)`. -/
theorem isOrtho_ramanujanSubspaceBase_of_dvd_ne {q d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (hd₁ : d₁ ∣ q) (hd₂ : d₂ ∣ q) (hne : d₁ ≠ d₂) :
    Submodule.IsOrtho (ramanujanSubspace d₁ q) (ramanujanSubspace d₂ q) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  by_cases hq0 : q = 0
  · subst hq0
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, inner_zero_left]
  · have : NeZero q := ⟨hq0⟩
    rw [mem_ramanujanSubspace_iff] at hx hy
    obtain ⟨v₁, hv₁, rfl⟩ := hx
    obtain ⟨v₂, hv₂, rfl⟩ := hy
    rw [ramanujanSubspaceBase_def] at hv₁ hv₂
    obtain ⟨u₁, rfl⟩ := hv₁
    obtain ⟨u₂, rfl⟩ := hv₂
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, ramanujanExtend_coord]
    have hswap :
        ∑ k : Fin q, (∑ s : Fin d₂,
            (ZMod.intRamanujanSum d₂ ((k.1 : ℤ) - (s.1 : ℤ)) : ℝ) * u₂ s) *
          (∑ r : Fin d₁, (ZMod.intRamanujanSum d₁ ((k.1 : ℤ) - (r.1 : ℤ)) : ℝ) * u₁ r) =
        ∑ s : Fin d₂, ∑ r : Fin d₁, u₁ r * u₂ s *
          ∑ k : Fin q, (ZMod.intRamanujanSum d₁ ((r.1 : ℤ) - (k.1 : ℤ)) : ℝ) *
            (ZMod.intRamanujanSum d₂ ((k.1 : ℤ) - (s.1 : ℤ)) : ℝ) := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heven : ZMod.intRamanujanSum d₁ ((k.1 : ℤ) - (r.1 : ℤ)) =
          ZMod.intRamanujanSum d₁ ((r.1 : ℤ) - (k.1 : ℤ)) := by
        rw [← ZMod.intRamanujanSum_neg_right d₁ ((k.1 : ℤ) - (r.1 : ℤ)), neg_sub]
      rw [heven]
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ (ZMod.intRamanujanSum d₁ ((r.1 : ℤ) - (k : ℤ)) : ℝ) *
        (ZMod.intRamanujanSum d₂ ((k : ℤ) - (s.1 : ℤ)) : ℝ)) q]
    have hzero :
        (∑ k ∈ Finset.range q,
          (ZMod.intRamanujanSum d₁ ((r.1 : ℤ) - (k : ℤ)) : ℝ) *
            (ZMod.intRamanujanSum d₂ ((k : ℤ) - (s.1 : ℤ)) : ℝ)) = 0 := by
      exact_mod_cast sum_intRamanujanSum_mul_sub_eq_zero_of_dvd_ne hd₁ hd₂ hne r.1 s.1
    rw [hzero, mul_zero]

private lemma inner_periodicExtend_mul (q M : ℕ) [NeZero q]
    (x₀ y₀ : EuclideanSpace ℝ (Fin q)) :
    ⟪periodicExtend q (q * M) x₀, periodicExtend q (q * M) y₀⟫_ℝ = (M : ℝ) * ⟪x₀, y₀⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hbij :
      ∑ i : Fin (q * M),
          inner ℝ (periodicExtend q (q * M) x₀ i) (periodicExtend q (q * M) y₀ i) =
        ∑ p : Fin M × Fin q, inner ℝ (x₀ p.2) (y₀ p.2) := by
    let e : Fin M × Fin q ≃ Fin (q * M) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm M q))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmod : (e p).1 % q = p.2.1 := by
      change (p.2.1 + q * p.1.1) % q = p.2.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.2]
    have hfin : (⟨(e p).1 % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q) = p.2 := Fin.ext hmod
    simp [periodicExtend_apply, hfin]
  rw [hbij, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Theorem 4 (`script_RSP.tex:1253-1260`): for distinct divisors `d₁, d₂` of `q` and any signal
length `N` divisible by `q`, the Ramanujan subspaces `ramanujanSubspace d₁ N` and
`ramanujanSubspace d₂ N` are orthogonal. -/
theorem isOrtho_ramanujanSubspace_of_dvd_ne {N q d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (hqN : q ∣ N) (hd₁ : d₁ ∣ q) (hd₂ : d₂ ∣ q) (hne : d₁ ≠ d₂) :
    Submodule.IsOrtho (ramanujanSubspace d₁ N) (ramanujanSubspace d₂ N) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hN0 : N = 0 := zero_dvd_iff.mp hqN
    subst hN0
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x _ y _
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, inner_zero_left]
  · have : NeZero q := ⟨hq0⟩
    obtain ⟨M, rfl⟩ := hqN
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    rw [mem_ramanujanSubspace_iff] at hx hy
    obtain ⟨v₁, hv₁, rfl⟩ := hx
    obtain ⟨v₂, hv₂, rfl⟩ := hy
    rw [← periodicExtend_comp_of_dvd hd₁ v₁, ← periodicExtend_comp_of_dvd hd₂ v₂,
      inner_periodicExtend_mul]
    have hx₀ : periodicExtend d₁ q v₁ ∈ ramanujanSubspace d₁ q :=
      mem_ramanujanSubspace_iff.mpr ⟨v₁, hv₁, rfl⟩
    have hy₀ : periodicExtend d₂ q v₂ ∈ ramanujanSubspace d₂ q :=
      mem_ramanujanSubspace_iff.mpr ⟨v₂, hv₂, rfl⟩
    rw [(isOrtho_ramanujanSubspaceBase_of_dvd_ne hd₁ hd₂ hne).inner_eq hx₀ hy₀, mul_zero]

/-- Counterexample showing the divisibility hypothesis `q ∣ N` is indispensable for pairwise
orthogonality: for `N = 3` and `q = 2` (`1 ∣ 2`, `2 ∣ 2`, `2 ∤ 3`), the subspaces
`ramanujanSubspace 1 3` and `ramanujanSubspace 2 3` are not orthogonal. -/
theorem ramanujanSubspace_not_isOrtho_when_not_dvd :
    ¬ Submodule.IsOrtho (ramanujanSubspace 1 3) (ramanujanSubspace 2 3) := by
  intro horth
  let u₀ : EuclideanSpace ℝ (Fin 1) :=
    Matrix.toEuclideanLin (ramanujanMatrix 1) (EuclideanSpace.single 0 1)
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin (ramanujanMatrix 2) (EuclideanSpace.single 0 1)
  have hu : periodicExtend 1 3 u₀ ∈ ramanujanSubspace 1 3 :=
    periodicExtend_ramanujanMatrix_mem 1 3 (EuclideanSpace.single 0 1)
  have hv : periodicExtend 2 3 v₀ ∈ ramanujanSubspace 2 3 :=
    periodicExtend_ramanujanMatrix_mem 2 3 (EuclideanSpace.single 0 1)
  have hinner := horth.inner_eq hu hv
  have hu_coord : ∀ i : Fin 3, periodicExtend 1 3 u₀ i = 1 := by
    intro i
    rw [ramanujanExtend_coord]
    simp
  have hv0 : periodicExtend 2 3 v₀ 0 = 1 := by
    rw [ramanujanExtend_coord, Fin.sum_univ_two]
    simp [ZMod.intRamanujanSum_zero_right]
  have hv1 : periodicExtend 2 3 v₀ 1 = -1 := by
    rw [ramanujanExtend_coord, Fin.sum_univ_two]
    simp [ZMod.intRamanujanSum_one_right,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have hv2 : periodicExtend 2 3 v₀ 2 = 1 := by
    rw [ramanujanExtend_coord, Fin.sum_univ_two]
    have hc2 : ZMod.intRamanujanSum 2 (2 : ℤ) = 1 := by
      have h := ZMod.intRamanujanSum_add_mul_right 2 0 1
      simpa [ZMod.intRamanujanSum_zero_right] using h
    simp [hc2]
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hinner
  simp only [RCLike.inner_apply, conj_trivial, hu_coord, hv0, hv1, hv2] at hinner
  norm_num at hinner

/-! ### Orthogonal direct sum decomposition of the periodic subspace -/

/-- When `q ∣ N`, the Ramanujan subspaces indexed by `q.divisors` form an orthogonal family in
`EuclideanSpace ℝ (Fin N)`. -/
theorem orthogonalFamily_ramanujanSubspace_divisors {q N : ℕ} (hqN : q ∣ N) :
    OrthogonalFamily ℝ (fun d : q.divisors ↦ ramanujanSubspace d.1 N)
      (fun d ↦ (ramanujanSubspace d.1 N).subtypeₗᵢ) := by
  rw [orthogonalFamily_iff_pairwise]
  intro d₁ d₂ hne
  exact isOrtho_ramanujanSubspace_of_dvd_ne hqN (Nat.dvd_of_mem_divisors d₁.2)
    (Nat.dvd_of_mem_divisors d₂.2) (Subtype.coe_ne_coe.mpr hne)

/-- Corollary 1 (`script_RSP.tex:1291-1303`): the supremum of `ramanujanSubspace d N` over all
divisors `d` of `q` equals `periodicSubspace q N`. -/
theorem iSup_ramanujanSubspace_divisors_eq_periodicSubspace (q N : ℕ) [NeZero q] :
    (⨆ d : q.divisors, ramanujanSubspace d.1 N) = periodicSubspace q N := by
  apply le_antisymm
  · exact iSup_le fun d ↦
      ramanujanSubspace_le_periodicSubspace_of_dvd (Nat.dvd_of_mem_divisors d.2)
  · rw [periodicSubspace_def]
    rintro x ⟨v, rfl⟩
    have hv_sum : v = ∑ j : Fin q, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp
    rw [hv_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ (v j) ?_
    let w : ∀ d : q.divisors, EuclideanSpace ℝ (Fin N) := fun d ↦
      (1 / (q : ℝ)) • periodicExtend d.1 N
        (Matrix.toEuclideanLin (ramanujanMatrix d.1)
          (EuclideanSpace.single ⟨j.1 % d.1, Nat.mod_lt j.1 (NeZero.pos d.1)⟩ 1))
    have hw_mem : ∀ d : q.divisors, w d ∈ ⨆ d' : q.divisors, ramanujanSubspace d'.1 N := by
      intro d
      exact Submodule.mem_iSup_of_mem d (Submodule.smul_mem _ _
        (periodicExtend_ramanujanMatrix_mem d.1 N _))
    have hw_apply : ∀ (d : q.divisors) (i : Fin N),
        w d i = (1 / (q : ℝ)) * (ZMod.intRamanujanSum d.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℝ) := by
      intro d i
      change (1 / (q : ℝ)) *
        periodicExtend d.1 N
          (Matrix.toEuclideanLin (ramanujanMatrix d.1)
            (EuclideanSpace.single ⟨j.1 % d.1, Nat.mod_lt j.1 (NeZero.pos d.1)⟩ 1)) i = _
      rw [ramanujanExtend_coord]
      have hsingle :
          ∑ r : Fin d.1,
              (ZMod.intRamanujanSum d.1 ((i.1 : ℤ) - (r.1 : ℤ)) : ℝ) *
                (EuclideanSpace.single
                  ⟨j.1 % d.1, Nat.mod_lt j.1 (NeZero.pos d.1)⟩ (1 : ℝ)) r =
            (ZMod.intRamanujanSum d.1 ((i.1 : ℤ) - ((j.1 % d.1 : ℕ) : ℤ)) : ℝ) := by
        rw [Finset.sum_eq_single ⟨j.1 % d.1, Nat.mod_lt j.1 (NeZero.pos d.1)⟩]
        · simp
        · intro r _ hr
          simp [hr]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hsingle]
      congr 2
      have hdiff : (i.1 : ℤ) - ((j.1 % d.1 : ℕ) : ℤ) =
          ((i.1 : ℤ) - (j.1 : ℤ)) + ((j.1 / d.1 : ℕ) : ℤ) * (d.1 : ℤ) := by
        have hdiv : (d.1 : ℤ) * ((j.1 / d.1 : ℕ) : ℤ) + ((j.1 % d.1 : ℕ) : ℤ) = (j.1 : ℤ) := by
          exact_mod_cast Nat.div_add_mod j.1 d.1
        linarith
      rw [hdiff, ZMod.intRamanujanSum_add_mul_right]
    have hw_sum : ∑ d : q.divisors, w d =
        periodicExtend q N (EuclideanSpace.single j (1 : ℝ)) := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [hw_apply, ← Finset.mul_sum]
      have hdiv_sum :
          (∑ d : q.divisors, (ZMod.intRamanujanSum d.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℝ)) =
            if (q : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ)) then (q : ℝ) else 0 := by
        have hz := ZMod.sum_divisors_intRamanujanSum q ((i.1 : ℤ) - (j.1 : ℤ))
        rw [Finset.sum_coe_sort q.divisors
          (fun d ↦ (ZMod.intRamanujanSum d ((i.1 : ℤ) - (j.1 : ℤ)) : ℝ))]
        exact_mod_cast hz
      rw [hdiv_sum, periodicExtend_apply]
      have hdvd_iff : ((q : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ))) ↔
          (⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ : Fin q) = j := by
        rw [Fin.ext_iff]
        simp only [Int.dvd_iff_emod_eq_zero]
        constructor
        · intro hmod
          have h1 : (i.1 : ℤ) % (q : ℤ) = (j.1 : ℤ) % (q : ℤ) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod
          have h2 : i.1 % q = j.1 % q := by exact_mod_cast h1
          rwa [Nat.mod_eq_of_lt j.2] at h2
        · intro hmod
          apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
          have h2 : i.1 % q = j.1 % q := by rw [hmod, Nat.mod_eq_of_lt j.2]
          exact_mod_cast h2
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      by_cases h : (⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ : Fin q) = j
      · simp [hdvd_iff.mpr h, h, hq_ne]
      · have hndvd : ¬ ((q : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ))) := mt hdvd_iff.mp h
        simp [hndvd, h]
    rw [← hw_sum]
    exact Submodule.sum_mem _ fun d _ ↦ hw_mem d

/-- Corollary 1, Equation (51) (`script_RSP.tex:1308-1310`): every signal in `periodicSubspace q N`
decomposes as the sum of its orthogonal projections onto the divisor Ramanujan subspaces
`ramanujanSubspace d N` when `q ∣ N`. -/
theorem periodicSubspace_eq_sum_starProjection {q N : ℕ} [NeZero q] (hqN : q ∣ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ periodicSubspace q N) :
    x = ∑ d : q.divisors, (ramanujanSubspace d.1 N).starProjection x := by
  rw [← iSup_ramanujanSubspace_divisors_eq_periodicSubspace q N] at hx
  exact ((orthogonalFamily_ramanujanSubspace_divisors hqN).sum_projection_of_mem_iSup x hx).symm

/-- Corollary 1, Equation (52) (`script_RSP.tex:1312-1314`): Parseval energy identity for
`periodicSubspace q N`: when `q ∣ N`, the squared norm of any `q`-periodic signal equals the sum
of squared norms of its projections onto the divisor Ramanujan subspaces. -/
theorem periodicSubspace_norm_sq_eq_sum_starProjection {q N : ℕ} [NeZero q] (hqN : q ∣ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ periodicSubspace q N) :
    ‖x‖ ^ 2 = ∑ d : q.divisors, ‖(ramanujanSubspace d.1 N).starProjection x‖ ^ 2 := by
  have hsum := periodicSubspace_eq_sum_starProjection hqN hx
  have horth := orthogonalFamily_ramanujanSubspace_divisors hqN
  let l : ∀ d : q.divisors, ramanujanSubspace d.1 N :=
    fun d ↦ (ramanujanSubspace d.1 N).orthogonalProjectionOnto x
  have hsub : ∀ d : q.divisors,
      (ramanujanSubspace d.1 N).subtypeₗᵢ (l d) =
        (ramanujanSubspace d.1 N).starProjection x := fun d ↦
    (Submodule.starProjection_apply (ramanujanSubspace d.1 N) x).symm
  have hl : ∑ d : q.divisors, (ramanujanSubspace d.1 N).subtypeₗᵢ (l d) = x := by
    simp_rw [hsub]
    exact hsum.symm
  conv_lhs => rw [← hl, horth.norm_sum l Finset.univ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← (ramanujanSubspace d.1 N).subtypeₗᵢ.norm_map (l d), hsub d]

/-- When `q ∣ N`, the pullbacks of `ramanujanSubspace d N` along `(periodicSubspace q N).subtype`
form an internal direct sum decomposition of `periodicSubspace q N`. -/
theorem directSum_isInternal_ramanujanSubspace_divisors {q N : ℕ} [NeZero q] (hqN : q ∣ N) :
    DirectSum.IsInternal
      (fun d : q.divisors ↦ (ramanujanSubspace d.1 N).comap (periodicSubspace q N).subtype) := by
  let W : q.divisors → Submodule ℝ (periodicSubspace q N) :=
    fun d ↦ (ramanujanSubspace d.1 N).comap (periodicSubspace q N).subtype
  have horthW : OrthogonalFamily ℝ (fun d : q.divisors ↦ W d) (fun d ↦ (W d).subtypeₗᵢ) := by
    rw [orthogonalFamily_iff_pairwise]
    intro d₁ d₂ hne
    exact Submodule.IsOrtho.comap (periodicSubspace q N).subtypeₗᵢ
      ((orthogonalFamily_ramanujanSubspace_divisors hqN).isOrtho hne)
  have htop : iSup W = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hsum := periodicSubspace_eq_sum_starProjection hqN hx
    let y : q.divisors → periodicSubspace q N := fun d ↦
      ⟨(ramanujanSubspace d.1 N).starProjection x,
        ramanujanSubspace_le_periodicSubspace_of_dvd (Nat.dvd_of_mem_divisors d.2)
          (Submodule.starProjection_apply_mem _ x)⟩
    have hy_mem : ∀ d : q.divisors, y d ∈ iSup W := fun d ↦
      Submodule.mem_iSup_of_mem d (Submodule.starProjection_apply_mem _ x)
    have hy_sum : ∑ d : q.divisors, y d = ⟨x, hx⟩ := by
      ext1
      simpa [y, Submodule.coe_sum] using hsum.symm
    rw [← hy_sum]
    exact Submodule.sum_mem _ fun d _ ↦ hy_mem d
  rw [horthW.isInternal_iff, htop, Submodule.top_orthogonal_eq_bot]

private lemma finrank_ramanujanSubspaceBase_aux (q : ℕ) [NeZero q] :
    Module.finrank ℝ (ramanujanSubspaceBase q) = q.totient := by
  have hstrong : ∀ m : ℕ, 1 ≤ m → Module.finrank ℝ (ramanujanSubspaceBase m) = m.totient := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have : NeZero k := ⟨by omega⟩
      have hindep : iSupIndep (fun d : k.divisors ↦ ramanujanSubspace d.1 k) :=
        (orthogonalFamily_ramanujanSubspace_divisors (dvd_refl k)).independent
      have hdim_sum :
          ∑ d ∈ k.divisors, Module.finrank ℝ (ramanujanSubspaceBase d) = k := by
        rw [← Finset.sum_coe_sort k.divisors
          (fun d ↦ Module.finrank ℝ (ramanujanSubspaceBase d))]
        have hcongr : ∀ d : k.divisors,
            Module.finrank ℝ (ramanujanSubspaceBase d.1) =
              Module.finrank ℝ (ramanujanSubspace d.1 k) := by
          intro d
          have hd_le : d.1 ≤ k := Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors d.2)
          rw [ramanujanSubspace_def]
          exact ((ramanujanSubspaceBase d.1).equivMapOfInjective _
            (periodicExtend_injective_of_le hd_le)).finrank_eq
        simp_rw [hcongr]
        rw [← TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep,
          iSup_ramanujanSubspace_divisors_eq_periodicSubspace k k,
          finrank_periodicSubspace_of_le le_rfl]
      have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have htot_sum : ∑ d ∈ k.divisors, d.totient = k := Nat.sum_totient k
      rw [← Finset.sum_erase_add _ _ hk_mem] at hdim_sum htot_sum
      have herase_eq :
          ∑ d ∈ k.divisors.erase k, Module.finrank ℝ (ramanujanSubspaceBase d) =
            ∑ d ∈ k.divisors.erase k, d.totient := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_ne : d ≠ k := (Finset.mem_erase.mp hd).1
        have hd_mem : d ∈ k.divisors := (Finset.mem_erase.mp hd).2
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
        have hd_lt : d < k :=
          lt_of_le_of_ne (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd_mem)) hd_ne
        exact ih d hd_lt hd_pos
      omega
  exact hstrong q (NeZero.pos q)

private lemma finrank_ramanujanSubspace_of_le_aux {q N : ℕ} [NeZero q] (hqN : q ≤ N) :
    Module.finrank ℝ (ramanujanSubspace q N) = q.totient := by
  rw [ramanujanSubspace_def,
    ← ((ramanujanSubspaceBase q).equivMapOfInjective _
      (periodicExtend_injective_of_le hqN)).finrank_eq,
    finrank_ramanujanSubspaceBase_aux q]

/-- When `q ∣ N`, the dimension of `periodicSubspace q N` equals the sum of the dimensions of
the divisor Ramanujan subspaces `ramanujanSubspace d N`. -/
theorem finrank_periodicSubspace_eq_sum_finrank_ramanujanSubspace {q N : ℕ} [NeZero q]
    (hqN : q ∣ N) :
    Module.finrank ℝ (periodicSubspace q N) =
      ∑ d : q.divisors, Module.finrank ℝ (ramanujanSubspace d.1 N) := by
  rw [← iSup_ramanujanSubspace_divisors_eq_periodicSubspace q N,
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
      (orthogonalFamily_ramanujanSubspace_divisors hqN).independent]

/-- Dimension chain for the periodic subspace: when `1 ≤ N` and `q ∣ N`,
`dim(𝒫_q) = ∑_{d ∣ q} dim(𝒮_d) = ∑_{d ∣ q} φ(d) = q`. -/
theorem finrank_periodicSubspace_eq_sum_totient {q N : ℕ} [NeZero q] [NeZero N] (hqN : q ∣ N) :
    Module.finrank ℝ (periodicSubspace q N) =
      ∑ d : q.divisors, Module.finrank ℝ (ramanujanSubspace d.1 N) ∧
    (∑ d : q.divisors, Module.finrank ℝ (ramanujanSubspace d.1 N)) =
      ∑ d ∈ q.divisors, d.totient ∧
    (∑ d ∈ q.divisors, d.totient) = q := by
  refine ⟨finrank_periodicSubspace_eq_sum_finrank_ramanujanSubspace hqN, ?_, Nat.sum_totient q⟩
  rw [← Finset.sum_coe_sort q.divisors (fun d ↦ d.totient)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd_le : d.1 ≤ N :=
    Nat.le_of_dvd (NeZero.pos N) ((Nat.dvd_of_mem_divisors d.2).trans hqN)
  exact finrank_ramanujanSubspace_of_le_aux hd_le

/-! ### Full-space spanning condition for Ramanujan subspace pursuit -/

/-- Scoped `NeZero` instance for elements of `Finset.Icc 1 Q`. -/
scoped instance instNeZeroMemIccOne {Q : ℕ} (q : Finset.Icc 1 Q) : NeZero q.1 :=
  ⟨Nat.ne_of_gt (Finset.mem_Icc.mp q.2).1⟩

/-- The cumulative Euler totient sum `Φ(Q) = ∑_{q=1}^Q φ(q)`. -/
def totientSum (Q : ℕ) : ℕ :=
  ∑ q ∈ Finset.Icc 1 Q, q.totient

/-- Unapplied definition lemma for `totientSum`. -/
theorem totientSum_def : totientSum = fun Q ↦ ∑ q ∈ Finset.Icc 1 Q, q.totient := by
  rfl

/-- Evaluation formula for `totientSum`. -/
@[simp]
theorem totientSum_apply (Q : ℕ) :
    totientSum Q = ∑ q ∈ Finset.Icc 1 Q, q.totient := by
  rfl

/-- At `Q = 0`, `totientSum 0 = 0`. -/
theorem totientSum_zero : totientSum 0 = 0 := by
  simp

/-- If `1 ≤ N` and `N ≤ totientSum Q`, then `Finset.Icc 1 Q` is nonempty. -/
theorem nonempty_Icc_of_one_le_of_le_totientSum {N Q : ℕ} (hN : 1 ≤ N)
    (hPhi : N ≤ totientSum Q) :
    (Finset.Icc 1 Q).Nonempty := by
  have hQ : 1 ≤ Q := by
    by_contra hQ0
    have h0 : Q = 0 := by omega
    subst h0
    simp at hPhi
    omega
  exact Finset.nonempty_Icc.mpr hQ

private lemma stdAddChar_pow_eq (q : ℕ) [NeZero q] (z : ZMod q) (m : ℕ) :
    (ZMod.stdAddChar z) ^ m = ZMod.stdAddChar ((m : ZMod q) * z) := by
  induction m with
  | zero => simp [AddChar.map_zero_eq_one]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, AddChar.map_add_eq_mul]

private lemma stdAddChar_unit_pow_eq_one_iff {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (m : ℕ) :
    (ZMod.stdAddChar (u : ZMod q)) ^ m = 1 ↔ q ∣ m := by
  rw [stdAddChar_pow_eq, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
    ZMod.injective_stdAddChar.eq_iff, Units.mul_left_eq_zero,
    ZMod.natCast_eq_zero_iff]

private lemma sum_intRamanujanSum_mul_stdAddChar_pow (q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) (i : ℕ) :
    ∑ j : Fin q,
        (ZMod.intRamanujanSum q ((i : ℤ) - (j.1 : ℤ)) : ℂ) *
          (ZMod.stdAddChar (u : ZMod q)) ^ j.1 =
      (q : ℂ) * (ZMod.stdAddChar (u : ZMod q)) ^ i := by
  have hbij :
      ∑ j : Fin q,
          (ZMod.intRamanujanSum q ((i : ℤ) - (j.1 : ℤ)) : ℂ) *
            (ZMod.stdAddChar (u : ZMod q)) ^ j.1 =
        ∑ z : ZMod q,
          ZMod.ramanujanSum q ((i : ZMod q) - z) * ZMod.stdAddChar (z * (u : ZMod q)) := by
    refine Fintype.sum_bijective (fun j : Fin q ↦ (j.1 : ZMod q))
      ⟨fun a b hab ↦ Fin.ext (by
          have h1 := congrArg ZMod.val hab
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, ZMod.val_natCast,
            Nat.mod_eq_of_lt b.2] at h1),
       fun z ↦ ⟨⟨z.val, ZMod.val_lt z⟩, ZMod.natCast_zmod_val z⟩⟩ _ _ fun j ↦ ?_
    rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum q, stdAddChar_pow_eq]
    push_cast
    rfl
  rw [hbij]
  have hexpand : ∀ z : ZMod q,
      ZMod.ramanujanSum q ((i : ZMod q) - z) * ZMod.stdAddChar (z * (u : ZMod q)) =
        ∑ v : (ZMod q)ˣ,
          ZMod.stdAddChar ((i : ZMod q) * (v : ZMod q)) *
            ZMod.stdAddChar (z * ((u : ZMod q) - (v : ZMod q))) := by
    intro z
    rw [ZMod.ramanujanSum_eq_sum_units, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hsum :
      ∑ v : (ZMod q)ˣ,
          ∑ z : ZMod q,
            ZMod.stdAddChar ((i : ZMod q) * (v : ZMod q)) *
              ZMod.stdAddChar (z * ((u : ZMod q) - (v : ZMod q))) =
        ZMod.stdAddChar ((i : ZMod q) * (u : ZMod q)) * (q : ℂ) := by
    rw [Finset.sum_eq_single u]
    · rw [← Finset.mul_sum, sub_self]
      simp [AddChar.map_zero_eq_one]
    · intro v _ hvu
      rw [← Finset.mul_sum]
      have hsub : (u : ZMod q) - (v : ZMod q) ≠ 0 :=
        sub_ne_zero.mpr (mt Units.ext hvu.symm)
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
        ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
      simp
    · exact fun hu ↦ absurd (Finset.mem_univ u) hu
  rw [hsum, stdAddChar_pow_eq, mul_comm]

/-- Whenever `N ≤ totientSum Q`, the Ramanujan subspaces `ramanujanSubspace q N` for
`1 ≤ q ≤ Q` span the entire signal space `EuclideanSpace ℝ (Fin N)`. -/
theorem iSup_ramanujanSubspace_Icc_eq_top_of_totient_sum_ge {N Q : ℕ}
    (hPhi : N ≤ totientSum Q) :
    (⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N) = ⊤ := by
  by_cases hN0 : N = 0
  · subst hN0
    exact Subsingleton.elim _ _
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    have hy_orth : ∀ q : Finset.Icc 1 Q, y ∈ (ramanujanSubspace q.1 N)ᗮ := fun q ↦
      Submodule.orthogonal_le (le_iSup (fun q' : Finset.Icc 1 Q ↦ ramanujanSubspace q'.1 N) q) hy
    let P : ℂ[X] := ∑ i : Fin N, C (y i : ℂ) * X ^ i.1
    have hP_deg : P.natDegree < N := by
      have hle : P.natDegree ≤ N - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le (y i : ℂ) i.1).trans (by omega)
      omega
    let ι := Σ q : Finset.Icc 1 Q, (ZMod q.1)ˣ
    let root : ι → ℂ := fun p ↦ ZMod.stdAddChar (p.2 : ZMod p.1.1)
    have hcard : Fintype.card ι = totientSum Q := by
      rw [Fintype.card_sigma]
      simp_rw [ZMod.card_units_eq_totient]
      rw [Finset.sum_coe_sort (Finset.Icc 1 Q) Nat.totient, totientSum_apply]
    have hroot_inj : Function.Injective root := by
      rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h
      dsimp only [root] at h
      have hdvd₁₂ : q₁.1 ∣ q₂.1 := by
        rw [← stdAddChar_unit_pow_eq_one_iff u₁ q₂.1, h]
        exact (stdAddChar_unit_pow_eq_one_iff u₂ q₂.1).mpr dvd_rfl
      have hdvd₂₁ : q₂.1 ∣ q₁.1 := by
        rw [← stdAddChar_unit_pow_eq_one_iff u₂ q₁.1, ← h]
        exact (stdAddChar_unit_pow_eq_one_iff u₁ q₁.1).mpr dvd_rfl
      have hq_eq : q₁ = q₂ := Subtype.ext (Nat.dvd_antisymm hdvd₁₂ hdvd₂₁)
      subst hq_eq
      have hu_eq : u₁ = u₂ := Units.ext (ZMod.injective_stdAddChar h)
      subst hu_eq
      rfl
    have heval : ∀ p : ι, P.eval (root p) = 0 := by
      rintro ⟨q, u⟩
      dsimp only [root]
      let ζ : ℂ := ZMod.stdAddChar (u : ZMod q.1)
      have hcol_orth : ∀ j : Fin q.1,
          ∑ i : Fin N, (y i : ℂ) *
            (ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) = 0 := by
        intro j
        let col_j : EuclideanSpace ℝ (Fin q.1) :=
          Matrix.toEuclideanLin (ramanujanMatrix q.1) (EuclideanSpace.single j 1)
        have hx_j : periodicExtend q.1 N col_j ∈ ramanujanSubspace q.1 N :=
          periodicExtend_ramanujanMatrix_mem q.1 N (EuclideanSpace.single j 1)
        have hinner : ⟪y, periodicExtend q.1 N col_j⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hx_j (hy_orth q)
        rw [PiLp.inner_apply] at hinner
        have hreal :
            ∑ i : Fin N, y i * (ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℝ) = 0 := by
          have hcongr : ∀ i : Fin N,
              inner ℝ (y i) (periodicExtend q.1 N col_j i) =
                y i * (ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℝ) := by
            intro i
            simp only [RCLike.inner_apply, conj_trivial, col_j, ramanujanExtend_coord]
            rw [Finset.sum_eq_single j]
            · simp [mul_comm]
            · intro r _ hr
              simp [hr]
            · exact fun hj ↦ absurd (Finset.mem_univ j) hj
          rwa [Finset.sum_congr rfl fun i _ ↦ hcongr i] at hinner
        exact_mod_cast hreal
      have hsum_zero :
          ∑ j : Fin q.1,
            (∑ i : Fin N, (y i : ℂ) *
              (ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℂ)) * ζ ^ j.1 = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hcol_orth j, zero_mul]
      have hswap :
          ∑ j : Fin q.1,
              (∑ i : Fin N, (y i : ℂ) *
                (ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℂ)) * ζ ^ j.1 =
            (q.1 : ℂ) * ∑ i : Fin N, (y i : ℂ) * ζ ^ i.1 := by
        calc
          ∑ j : Fin q.1,
              (∑ i : Fin N, (y i : ℂ) *
                (ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℂ)) * ζ ^ j.1
              = ∑ j : Fin q.1, ∑ i : Fin N, (y i : ℂ) *
                  ((ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) * ζ ^ j.1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
          _ = ∑ i : Fin N, (y i : ℂ) *
                ∑ j : Fin q.1,
                  (ZMod.intRamanujanSum q.1 ((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) * ζ ^ j.1 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          _ = (q.1 : ℂ) * ∑ i : Fin N, (y i : ℂ) * ζ ^ i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sum_intRamanujanSum_mul_stdAddChar_pow q.1 u i]
            ring
      rw [hswap] at hsum_zero
      have hq_ne : (q.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q.1)
      have heval_sum : ∑ i : Fin N, (y i : ℂ) * ζ ^ i.1 = 0 :=
        (mul_eq_zero.mp hsum_zero).resolve_left hq_ne
      have hPeval : P.eval ζ = ∑ i : Fin N, (y i : ℂ) * ζ ^ i.1 := by
        rw [← Polynomial.coe_evalRingHom]
        simp [P, map_sum]
      exact hPeval.trans heval_sum
    have hP_zero : P = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hroot_inj heval
        (hP_deg.trans_le (by rwa [hcard]))
    ext i
    have hcoeff : P.coeff i.1 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    have hcoeff_eq : P.coeff i.1 = (y i : ℂ) := by
      change (Polynomial.lcoeff ℂ i.1) P = (y i : ℂ)
      simp only [P, map_sum, Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hval : i.1 ≠ k.1 := mt Fin.ext hki.symm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hval, mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hcoeff_eq] at hcoeff
    exact Complex.ofReal_eq_zero.mp hcoeff

/-- Uniform positive lower bound on the maximum squared projection norm onto the Ramanujan
dictionary `{ramanujanSubspace q N}_{1 ≤ q ≤ Q}` whenever `1 ≤ N` and `N ≤ totientSum Q`. -/
theorem exists_max_starProjection_norm_sq_pos_of_totient_sum_ge {N Q : ℕ}
    (hN : 1 ≤ N) (hPhi : N ≤ totientSum Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : EuclideanSpace ℝ (Fin N),
      c * ‖f‖ ^ 2 ≤ (Finset.Icc 1 Q).attach.sup'
        (nonempty_Icc_of_one_le_of_le_totientSum hN hPhi).attach
        (fun q ↦ ‖(ramanujanSubspace q.1 N).starProjection f‖ ^ 2) := by
  have hne : (Finset.Icc 1 Q).attach.Nonempty :=
    (nonempty_Icc_of_one_le_of_le_totientSum hN hPhi).attach
  let F : Finset.Icc 1 Q → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun q f ↦ ‖(ramanujanSubspace q.1 N).starProjection f‖ ^ 2
  let g : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun f ↦ (Finset.Icc 1 Q).attach.sup' hne (fun q ↦ F q f)
  have hg_cont : Continuous g := by
    refine Continuous.finset_sup'_apply hne fun q _ ↦ ?_
    exact ((ramanujanSubspace q.1 N).starProjection.continuous.norm).pow 2
  let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hS_nonempty : S.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), ?_⟩
    simp [S]
  obtain ⟨u, hu_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_nonempty hg_cont.continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [S] using hu_mem
  have hgu_pos : 0 < g u := by
    have hgu_nonneg : 0 ≤ g u := by
      obtain ⟨q₀, hq₀⟩ := hne
      exact le_trans (sq_nonneg _) (Finset.le_sup' (fun q ↦ F q u) hq₀)
    refine lt_of_le_of_ne hgu_nonneg fun hzero ↦ ?_
    have hu_orth : ∀ q : Finset.Icc 1 Q, u ∈ (ramanujanSubspace q.1 N)ᗮ := by
      intro q
      rw [← Submodule.starProjection_apply_eq_zero_iff]
      have hle : F q u ≤ 0 := by
        rw [hzero]
        exact Finset.le_sup' (fun q' ↦ F q' u) (Finset.mem_attach _ q)
      have hsq : ‖(ramanujanSubspace q.1 N).starProjection u‖ ^ 2 = 0 :=
        le_antisymm hle (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hu_iInf : u ∈ ⨅ q : Finset.Icc 1 Q, (ramanujanSubspace q.1 N)ᗮ :=
      (Submodule.mem_iInf _).mpr hu_orth
    rw [Submodule.iInf_orthogonal,
      iSup_ramanujanSubspace_Icc_eq_top_of_totient_sum_ge hPhi,
      Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hu_iInf
    rw [hu_iInf, norm_zero] at hu_norm
    norm_num at hu_norm
  refine ⟨g u, hgu_pos, fun f ↦ ?_⟩
  change g u * ‖f‖ ^ 2 ≤ g f
  by_cases hf0 : f = 0
  · subst hf0
    obtain ⟨q₀, hq₀⟩ := hne
    have h0 : g u * ‖(0 : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 0 := by simp
    rw [h0]
    exact le_trans (sq_nonneg _) (Finset.le_sup' (fun q ↦ F q 0) hq₀)
  · have hfn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
    let u' : EuclideanSpace ℝ (Fin N) := (‖f‖⁻¹ : ℝ) • f
    have hu'_mem : u' ∈ S := by
      simp [S, u', norm_smul, inv_mul_cancel₀ hfn]
    have hle_u' : g u ≤ g u' := hu_min hu'_mem
    obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (H := hne) (fun q ↦ F q u')
    have hscale : F q₀ u' * ‖f‖ ^ 2 = F q₀ f := by
      dsimp only [F]
      simp only [u', map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      field_simp [hfn]
    calc
      g u * ‖f‖ ^ 2 ≤ g u' * ‖f‖ ^ 2 := by gcongr
      _ = F q₀ f := by
        rw [← hscale]
        exact congrArg (· * ‖f‖ ^ 2) hq₀_eq
      _ ≤ g f := Finset.le_sup' (fun q ↦ F q f) hq₀_mem

end Papers.arxiv_1512_08112
