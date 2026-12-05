module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Hassan Jolany, Cristina
   B. Corcino, Takao Komatsu, "On Generalized Multi Poly-Euler and Multi Poly-Bernoulli
   Polynomials", arXiv:1512.05293v1, https://arxiv.org/abs/1512.05293v1. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_05293.Symmetrized

/-!
# Section 3 (Part II): Explicit Stirling-Number Formula for Symmetrized Multi Poly-Euler Polynomials

This module formalizes Section 3, Theorem 3.3 (`\label{thm555}`, repaired) of `arXiv:1512.05293`,
expressing the symmetrized multi poly-Euler polynomials
$\mathcal{D}_n^{(m)}(x, y; a, b, c)$ as a finite double sum involving Stirling numbers of the
second kind and higher-order Frobenius–Euler values $H_q^{(s)}(s; -1)$ around $t = 0$, under
standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section SectionThree

variable (K : Type*) [Field K] [CharZero K]

/-! ### Stirling-Number Coefficient Helpers -/

/-- Coefficient of $X^l$ in $(e^{a X} - 1)^c$:
$[X^l]\,(e^{a X} - 1)^c = c!\, a^l \frac{\{l\}_c}{l!}$. -/
private lemma coeff_rescale_exp_sub_one_pow (a : K) (c l : ℕ) :
    coeff l ((rescale a (exp K) - 1) ^ c) =
      (l.factorial : K)⁻¹ * ((c.factorial : K) * a ^ l * (Nat.stirlingSecond l c : K)) := by
  have h1 : rescale a (exp K) - 1 = rescale a (exp K - 1) := by
    rw [map_sub, map_one]
  have hC : rescale a (algebraMap K K⟦X⟧ (c.factorial : K)) = C (c.factorial : K) := by
    ext k
    cases k <;> simp
  rw [h1, ← map_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    Algebra.smul_def, map_mul, hC, coeff_C_mul, coeff_rescale, coeff_stirlingSecondPow,
    map_div₀, map_natCast, map_natCast]
  ring

/-- Coefficient of $X^l$ in $\prod_{i < s} (e^{(i+1)X} - 1)^{c_i}$ via multinomial
coefficients and Stirling numbers of the second kind. -/
private lemma coeff_prod_rescale_exp_sub_one_pow (s : ℕ) (c : Fin s → ℕ) (l : ℕ) :
    coeff l (∏ i : Fin s, (rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i)) =
      (l.factorial : K)⁻¹ *
        ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
          (Nat.multinomial Finset.univ d : K) *
            ∏ i : Fin s,
              ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                (Nat.stirlingSecond (d i) (c i) : K) := by
  induction s generalizing l with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_one]
    cases l with
    | zero =>
      rw [Finset.Nat.antidiagonalTuple_zero_right]
      simp [Nat.multinomial]
    | succ l =>
      rw [Finset.Nat.antidiagonalTuple_zero_succ]
      simp
  | succ s ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_antidiagonalTuple_succ, Finset.mul_sum]
    refine Finset.sum_congr (M := K) rfl fun i hi ↦ ?_
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [coeff_rescale_exp_sub_one_pow, ih (fun j ↦ c j.castSucc) (l - i)]
    conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    have hfac : ((l.factorial : K)⁻¹) * (l.choose i : K) =
        (i.factorial : K)⁻¹ * ((l - i).factorial : K)⁻¹ := by
      have hch := choose_factorial_ratio K l i hil
      have hl0 : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      calc
        ((l.factorial : K)⁻¹) * (l.choose i : K)
            = ((l.factorial : K)⁻¹) *
                ((l.factorial : K) * ((i.factorial : K)⁻¹ * ((l - i).factorial : K)⁻¹)) := by
              rw [hch]
        _ = (i.factorial : K)⁻¹ * ((l - i).factorial : K)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
    refine Finset.sum_congr (M := K) rfl fun (d' : Fin s → ℕ) hd' ↦ ?_
    have hd'_sum : ∑ u : Fin s, d' u = l - i := Finset.Nat.mem_antidiagonalTuple.mp hd'
    have hmult := multinomial_snoc s l i hil d' hd'_sum
    rw [hmult, Nat.cast_mul, Fin.prod_univ_castSucc,
      ← mul_assoc ((l.factorial : K)⁻¹) ((l.choose i : K) * (Nat.multinomial Finset.univ d' : K)),
      ← mul_assoc ((l.factorial : K)⁻¹) (l.choose i : K), hfac]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    ring

/-- Vanishing of $[X^l]\,\prod_{i < s} (e^{(i+1)X} - 1)^{c_i}$ when $l < \sum_i c_i$. -/
private lemma coeff_prod_rescale_exp_sub_one_pow_eq_zero_of_lt (s : ℕ) (c : Fin s → ℕ)
    {l : ℕ} (hl : l < ∑ i : Fin s, c i) :
    coeff l (∏ i : Fin s, (rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i)) = 0 := by
  rw [coeff_prod_rescale_exp_sub_one_pow]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd ↦ ?_)
  have hd_sum : ∑ i : Fin s, d i = l := Finset.Nat.mem_antidiagonalTuple.mp hd
  obtain ⟨i, _, hdi⟩ :=
    Finset.exists_lt_of_sum_lt (by omega : ∑ i : Fin s, d i < ∑ i : Fin s, c i)
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  rw [Nat.stirlingSecond_eq_zero_of_lt hdi, Nat.cast_zero, mul_zero]

/-! ### Explicit Stirling-Number Expansion -/

/-- Explicit finite Stirling-number expansion of symmetrized multi poly-Euler values
$\mathcal{D}_n^{(m)}(x, y; \alpha, \beta, \gamma)$ for order $r = s + 1 \ge 1$ and
$\alpha + \beta \ne 0$, expressed via higher-order Frobenius–Euler values $H_q^{(s)}(s; -1)$
around $t = 0$. -/
theorem symmMultiPolyEulerVal_eq_explicit_stirling (s : ℕ) {α β : K} (hab : α + β ≠ 0)
    (γ x y : K) (n m : ℕ) :
    symmMultiPolyEulerVal K s α β γ x y n m =
      (2 : K) * (((2 : K) ^ s)⁻¹) *
        ∑ k ∈ Finset.range (min n m + 1),
          ∑ c ∈ Finset.Nat.antidiagonalTuple s k,
            (∑ l ∈ Finset.range (m + 1),
              (m.choose l : K) *
                (((s : K) * γ * y + α) / (α + β) + (((s * (s + 1) / 2 : ℕ) : K))) ^ (m - l) *
                ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                  (Nat.multinomial Finset.univ d : K) *
                    ∏ i : Fin s,
                      ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                        (Nat.stirlingSecond (d i) (c i) : K)) *
            (∑ p ∈ Finset.range (n + 1),
              (n.choose p : K) *
                (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
                ∑ q ∈ Finset.range (n - p + 1),
                  ((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                    ((s : K) * ((x * γ - β) / (α + β))) ^ (n - p - q)) := by
  set ξ : K := (x * γ - β) / (α + β)
  set η : K := ((s : K) * γ * y + α) / (α + β)
  set τ : K := ((s * (s + 1) / 2 : ℕ) : K)
  set E_T1 := embedT K (rescale 1 (exp K))
  set M := max n m
  -- Step 1: Truncated geometric series in `Z_j = (E_T1 - 1) * (E_U(j+1) - 1)`
  let Z : Fin s → MvPowerSeries (Fin 2) K := fun j ↦
    (E_T1 - 1) * (embedU K (rescale (((j : ℕ) + 1 : ℕ) : K) (exp K)) - 1)
  have hZ_alg : ∀ j : Fin s,
      E_T1 + embedU K (rescale (((j : ℕ) + 1 : ℕ) : K) (exp K)) -
        E_T1 * embedU K (rescale (((j : ℕ) + 1 : ℕ) : K) (exp K)) = 1 - Z j := by
    intro j
    dsimp [Z]
    ring
  have hZ_pow_zero : ∀ (j : Fin s) (c : ℕ) (e : Fin 2 →₀ ℕ),
      e 0 < c ∨ e 1 < c → MvPowerSeries.coeff e (Z j ^ c) = 0 := by
    intro j c e he
    have hZ_eq : Z j ^ c =
        embedT K ((rescale 1 (exp K) - 1) ^ c) *
          embedU K ((rescale (((j : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ c) := by
      dsimp [Z, E_T1]
      rw [mul_pow, embedT_pow, embedU_pow, embedT_sub, embedT_one, embedU_sub, embedU_one]
    rw [hZ_eq, coeff_embedT_mul_embedU]
    have h0T : constantCoeff (rescale (1 : K) (exp K) - 1) = 0 := by simp
    have h0U : constantCoeff (rescale (((j : ℕ) + 1 : ℕ) : K) (exp K) - 1) = 0 := by simp
    rcases he with hT | hU
    · rw [coeff_pow_eq_zero_of_lt h0T hT, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt h0U hU, mul_zero]
  let GeomTrunc : MvPowerSeries (Fin 2) K :=
    ∏ j : Fin s, ∑ c ∈ Finset.range (M + 1), Z j ^ c
  let D_prod : MvPowerSeries (Fin 2) K :=
    ∏ j ∈ Finset.range s,
      (E_T1 + embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) -
        E_T1 * embedU K (rescale ((j + 1 : ℕ) : K) (exp K)))
  have hD_geom : ∀ e : Fin 2 →₀ ℕ, e 0 ≤ M → e 1 ≤ M →
      MvPowerSeries.coeff e (D_prod * GeomTrunc) = MvPowerSeries.coeff e 1 := by
    have hfin : ∀ (t : Finset (Fin s)) (e : Fin 2 →₀ ℕ), e 0 ≤ M → e 1 ≤ M →
        MvPowerSeries.coeff e
          ((∏ j ∈ t, (1 - Z j)) * (∏ j ∈ t, ∑ c ∈ Finset.range (M + 1), Z j ^ c)) =
          MvPowerSeries.coeff e 1 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro e _ _; simp
      | @insert a t ha ih =>
        intro e he0 he1
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have h1m : (1 - Z a) * (∑ c ∈ Finset.range (M + 1), Z a ^ c) = 1 - Z a ^ (M + 1) := by
          induction M with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, mul_add, ihk]
            ring
        calc
          MvPowerSeries.coeff e
              (((1 - Z a) * ∏ j ∈ t, (1 - Z j)) *
                ((∑ c ∈ Finset.range (M + 1), Z a ^ c) *
                  ∏ j ∈ t, ∑ c ∈ Finset.range (M + 1), Z j ^ c))
              = MvPowerSeries.coeff e
                  (((1 - Z a) * ∑ c ∈ Finset.range (M + 1), Z a ^ c) *
                    ((∏ j ∈ t, (1 - Z j)) *
                      (∏ j ∈ t, ∑ c ∈ Finset.range (M + 1), Z j ^ c))) := by
                ring_nf
          _ = MvPowerSeries.coeff e
                ((1 - Z a ^ (M + 1)) *
                  ((∏ j ∈ t, (1 - Z j)) *
                    (∏ j ∈ t, ∑ c ∈ Finset.range (M + 1), Z j ^ c))) := by
                rw [h1m]
          _ = MvPowerSeries.coeff e
                ((∏ j ∈ t, (1 - Z j)) * (∏ j ∈ t, ∑ c ∈ Finset.range (M + 1), Z j ^ c)) -
              MvPowerSeries.coeff e
                (Z a ^ (M + 1) *
                  ((∏ j ∈ t, (1 - Z j)) * (∏ j ∈ t, ∑ c ∈ Finset.range (M + 1), Z j ^ c))) := by
                rw [sub_mul, one_mul, map_sub]
          _ = MvPowerSeries.coeff e 1 - 0 := by
                rw [ih e he0 he1]
                congr 1
                rw [MvPowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
                rw [Finset.mem_antidiagonal] at huv
                have hu0 : u 0 < M + 1 := by
                  have : u 0 + v 0 = e 0 := by simpa using DFunLike.congr_fun huv 0
                  omega
                rw [hZ_pow_zero a (M + 1) u (Or.inl hu0), zero_mul]
          _ = MvPowerSeries.coeff e 1 := sub_zero _
    intro e he0 he1
    have hD_eq : D_prod = ∏ j : Fin s, (1 - Z j) := by
      dsimp [D_prod]
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ hZ_alg i
    rw [hD_eq]
    exact hfin Finset.univ e he0 he1
  -- Step 2: Expand `GeomTrunc` into sums over `k ≤ min n m` and `c ∈ antidiagonalTuple s k`
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 m
  have hd₀_0 : d₀ 0 = n := by simp [d₀]
  have hd₀_1 : d₀ 1 = m := by simp [d₀]
  have hGeom_expand :
      GeomTrunc =
        ∑ c ∈ (Finset.univ : Finset (Fin s → Fin (M + 1))),
          embedT K ((rescale 1 (exp K) - 1) ^ (∑ i : Fin s, (c i : ℕ))) *
            ∏ i : Fin s,
              embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i : ℕ)) := by
    dsimp [GeomTrunc]
    simp_rw [← Fin.sum_univ_eq_sum_range]
    rw [Fintype.prod_sum]
    have hpow_sum : ∀ (a : K⟦X⟧) (f : Fin s → ℕ),
        a ^ (∑ i : Fin s, f i) = ∏ i : Fin s, a ^ f i := by
      intro a f
      induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hZ_term : ∀ i : Fin s,
        Z i ^ (c i : ℕ) =
          embedT K ((rescale 1 (exp K) - 1) ^ (c i : ℕ)) *
            embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i : ℕ)) := by
      intro i
      dsimp [Z, E_T1]
      rw [mul_pow, embedT_pow, embedU_pow, embedT_sub, embedT_one, embedU_sub, embedU_one]
    simp_rw [hZ_term, Finset.prod_mul_distrib, ← embedT_prod, ← hpow_sum]
  -- Step 3: Euler inverse `(1 + E_T1)^s * embedT (frobeniusEulerSeries K s (-1) 0) = 2^s`
  have hEuler_inv :
      (1 + E_T1) ^ s * embedT K (frobeniusEulerSeries K s (-1) 0) =
        ((2 : K) ^ s) • (1 : MvPowerSeries (Fin 2) K) := by
    have hfe := mul_frobeniusEulerSeries K (by norm_num : (-1 : K) ≠ 1) s 0
    have h1 : exp K - C (-1 : K) = 1 + rescale 1 (exp K) := by
      rw [PowerSeries.rescale_one, RingHom.id_apply, map_neg, map_one, sub_neg_eq_add, add_comm]
    have h2 : C ((1 - (-1 : K)) ^ s) * rescale (0 : K) (exp K) = C ((2 : K) ^ s) := by
      rw [sub_neg_eq_add, one_add_one_eq_two, rescale_zero_exp, mul_one]
    rw [h1, h2] at hfe
    have hfe' := congrArg (embedT K) hfe
    rw [embedT_mul, embedT_pow, embedT_add, embedT_one, embedT_C] at hfe'
    rw [hfe', Algebra.smul_def, mul_one]
    rfl
  -- Step 4: Multiply Theorem 3.2 by `GeomTrunc * embedT (frobeniusEulerSeries K s (-1) 0)`
  have hT32 := symmMultiPolyEulerBivariateSeries_mul_denom K s hab γ x y
  have hlhs_d₀ :
      MvPowerSeries.coeff d₀
        (((1 + E_T1) ^ s * D_prod) * bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) *
          (GeomTrunc * embedT K (frobeniusEulerSeries K s (-1) 0))) =
      ((2 : K) ^ s) * (((n.factorial : K)⁻¹ * (m.factorial : K)⁻¹) *
        symmMultiPolyEulerVal K s α β γ x y n m) := by
    have hrearr :
        ((1 + E_T1) ^ s * D_prod) * bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) *
          (GeomTrunc * embedT K (frobeniusEulerSeries K s (-1) 0)) =
        (((1 + E_T1) ^ s * embedT K (frobeniusEulerSeries K s (-1) 0)) * (D_prod * GeomTrunc)) *
          bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) := by ring
    rw [hrearr, hEuler_inv, Algebra.smul_def, mul_one, mul_assoc]
    change MvPowerSeries.coeff d₀
      (MvPowerSeries.C ((2 : K) ^ s) *
        (D_prod * GeomTrunc * bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y))) = _
    rw [MvPowerSeries.coeff_C_mul]
    congr 1
    rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, d₀)]
    · rw [hD_geom 0 (Nat.zero_le M) (Nat.zero_le M), MvPowerSeries.coeff_one]
      simp [coeff_bivarExpGenSeries, hd₀_0, hd₀_1]
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.mem_antidiagonal] at huv
      have hu0 : u 0 ≤ M := by
        have : u 0 + v 0 = d₀ 0 := by simpa using DFunLike.congr_fun huv 0
        omega
      have hu1 : u 1 ≤ M := by
        have : u 1 + v 1 = d₀ 1 := by simpa using DFunLike.congr_fun huv 1
        omega
      rw [hD_geom u hu0 hu1, MvPowerSeries.coeff_one]
      split_ifs with hu_zero
      · exfalso
        apply hne
        subst hu_zero
        rw [zero_add] at huv
        exact Prod.ext rfl huv
      · rw [zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add d₀)) hnot
  have hET_simp :
      embedT K (rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K)) *
        embedT K ((1 - rescale (-1) (exp K)) ^ s) =
      embedT K (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
        (rescale 1 (exp K) - 1) ^ s) := by
    have hs_split : rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K) =
        rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
          rescale ((s : K) * 1) (exp K) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.exp_mul_exp_eq_exp_add]
      congr 2
      dsimp [ξ]
      rw [mul_one]
      have h1 : (s : K) * ((x * γ - β) / (α + β)) + (s : K) =
          (s : K) * ((x * γ + α) / (α + β)) := by
        rw [← mul_add_one, ← div_self hab, ← add_div]
        have hnum : x * γ - β + (α + β) = x * γ + α := by ring
        rw [hnum]
      linear_combination -h1
    have hpow_s : rescale ((s : K) * 1) (exp K) * (1 - rescale (-1) (exp K)) ^ s =
        (rescale 1 (exp K) - 1) ^ s := by
      rw [← rescale_exp_pow, ← mul_pow, mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add,
        add_neg_cancel, rescale_zero_exp]
    rw [← embedT_mul, hs_split, mul_assoc, hpow_s]
  have hterm_split : ∀ (k : ℕ) (c : Fin s → ℕ),
      MvPowerSeries.coeff d₀
        (((2 : MvPowerSeries (Fin 2) K) *
            embedU K (rescale (η + τ) (exp K)) *
            embedT K (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
              (rescale 1 (exp K) - 1) ^ s)) *
          ((embedT K ((rescale 1 (exp K) - 1) ^ k) *
              ∏ i : Fin s,
                embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i))) *
            embedT K (frobeniusEulerSeries K s (-1) 0))) =
      (2 : K) *
        coeff n ((rescale 1 (exp K) - 1) ^ k *
          (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
            (rescale 1 (exp K) - 1) ^ s * frobeniusEulerSeries K s (-1) 0)) *
        coeff m (rescale (η + τ) (exp K) *
          ∏ i : Fin s, (rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i)) := by
    intro k c
    have hrearr :
        ((2 : MvPowerSeries (Fin 2) K) *
            embedU K (rescale (η + τ) (exp K)) *
            embedT K (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
              (rescale 1 (exp K) - 1) ^ s)) *
          ((embedT K ((rescale 1 (exp K) - 1) ^ k) *
              ∏ i : Fin s,
                embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i))) *
            embedT K (frobeniusEulerSeries K s (-1) 0)) =
        (2 : MvPowerSeries (Fin 2) K) *
          (embedT K ((rescale 1 (exp K) - 1) ^ k *
              (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
                (rescale 1 (exp K) - 1) ^ s * frobeniusEulerSeries K s (-1) 0)) *
            embedU K (rescale (η + τ) (exp K) *
              ∏ i : Fin s, (rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i))) := by
      simp only [embedT_mul, embedU_mul, embedU_prod]
      ring
    rw [hrearr, show (2 : MvPowerSeries (Fin 2) K) = MvPowerSeries.C (2 : K) from
        (map_ofNat MvPowerSeries.C 2).symm,
      MvPowerSeries.coeff_C_mul, coeff_embedT_mul_embedU, hd₀_0, hd₀_1]
    ring
  have hmul_rhs := congrArg (fun F ↦ MvPowerSeries.coeff d₀
    (F * (GeomTrunc * embedT K (frobeniusEulerSeries K s (-1) 0)))) hT32
  rw [hlhs_d₀,
    mul_assoc ((2 : MvPowerSeries (Fin 2) K) * embedU K (rescale (η + τ) (exp K))),
    hET_simp, hGeom_expand] at hmul_rhs
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum] at hmul_rhs
  -- Reindex `c : Fin s → Fin (M + 1)` by `k = ∑ i, (c i : ℕ)`
  have hreidx :
      (∑ c ∈ (Finset.univ : Finset (Fin s → Fin (M + 1))),
        MvPowerSeries.coeff d₀
          (((2 : MvPowerSeries (Fin 2) K) *
              embedU K (rescale (η + τ) (exp K)) *
              embedT K (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
                (rescale 1 (exp K) - 1) ^ s)) *
            ((embedT K ((rescale 1 (exp K) - 1) ^ (∑ i : Fin s, (c i : ℕ))) *
                ∏ i : Fin s,
                  embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i : ℕ))) *
              embedT K (frobeniusEulerSeries K s (-1) 0)))) =
      ∑ k ∈ Finset.range (min n m + 1),
        ∑ c ∈ Finset.Nat.antidiagonalTuple s k,
          MvPowerSeries.coeff d₀
            (((2 : MvPowerSeries (Fin 2) K) *
                embedU K (rescale (η + τ) (exp K)) *
                embedT K (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
                  (rescale 1 (exp K) - 1) ^ s)) *
              ((embedT K ((rescale 1 (exp K) - 1) ^ k) *
                  ∏ i : Fin s,
                    embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i))) *
                embedT K (frobeniusEulerSeries K s (-1) 0))) := by
    rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, (Fin s → ℕ) ↦
      MvPowerSeries.coeff d₀
        (((2 : MvPowerSeries (Fin 2) K) *
            embedU K (rescale (η + τ) (exp K)) *
            embedT K (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
              (rescale 1 (exp K) - 1) ^ s)) *
          ((embedT K ((rescale 1 (exp K) - 1) ^ p.1) *
              ∏ i : Fin s,
                embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (p.2 i))) *
            embedT K (frobeniusEulerSeries K s (-1) 0))))]
    refine Finset.sum_bij_ne_zero
      (fun (c : Fin s → Fin (M + 1)) _ _ ↦ ⟨∑ i : Fin s, (c i : ℕ), fun i ↦ (c i : ℕ)⟩)
      (fun c _ hne ↦ ?_)
      (fun c₁ _ _ c₂ _ _ heq ↦ ?_)
      (fun p hp hne ↦ ?_)
      (fun c _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
      dsimp only
      refine ⟨?_, rfl⟩
      by_contra hlt
      apply hne
      have hk_gt : min n m < ∑ i : Fin s, (c i : ℕ) := by omega
      rw [hterm_split]
      rcases min_lt_iff.mp hk_gt with hkn | hkm
      · have h0T : coeff n ((rescale (1 : K) (exp K) - 1) ^ (∑ i : Fin s, (c i : ℕ)) *
            (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
              (rescale 1 (exp K) - 1) ^ s * frobeniusEulerSeries K s (-1) 0)) = 0 := by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun ⟨a, b⟩ hab_pair ↦ ?_
          rw [Finset.mem_antidiagonal] at hab_pair
          rw [coeff_pow_eq_zero_of_lt (by simp) (by omega), zero_mul]
        rw [h0T, mul_zero, zero_mul]
      · have h0U : coeff m (rescale (η + τ) (exp K) *
            ∏ i : Fin s, (rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i : ℕ)) = 0 := by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun ⟨a, b⟩ hab_pair ↦ ?_
          rw [Finset.mem_antidiagonal] at hab_pair
          rw [coeff_prod_rescale_exp_sub_one_pow_eq_zero_of_lt K s _ (by omega), mul_zero]
        rw [h0U, mul_zero]
    · ext i
      exact congrFun (eq_of_heq (Sigma.mk.inj heq).2) i
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hp
      have hci : ∀ i : Fin s, p.2 i < M + 1 := by
        intro i
        have hle : p.2 i ≤ ∑ j : Fin s, p.2 j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        dsimp [M]
        omega
      refine ⟨fun i ↦ ⟨p.2 i, hci i⟩, Finset.mem_univ _, ?_, ?_⟩
      · simpa only [hp.2] using hne
      · ext
        · exact hp.2
        · exact heq_of_eq (funext fun _ ↦ rfl)
  rw [hreidx] at hmul_rhs
  -- Evaluate each `(k, c)` summand via `coeff_prod_rescale_exp_sub_one_pow`
  have h2s0 : (2 : K) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsummand : ∀ (k : ℕ) (c : Fin s → ℕ),
      MvPowerSeries.coeff d₀
        (((2 : MvPowerSeries (Fin 2) K) *
            embedU K (rescale (η + τ) (exp K)) *
            embedT K (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
              (rescale 1 (exp K) - 1) ^ s)) *
          ((embedT K ((rescale 1 (exp K) - 1) ^ k) *
              ∏ i : Fin s,
                embedU K ((rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i))) *
            embedT K (frobeniusEulerSeries K s (-1) 0))) =
      ((n.factorial : K)⁻¹ * (m.factorial : K)⁻¹) *
        ((2 : K) *
          (∑ l ∈ Finset.range (m + 1),
            (m.choose l : K) * (η + τ) ^ (m - l) *
              ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                (Nat.multinomial Finset.univ d : K) *
                  ∏ i : Fin s,
                    ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                      (Nat.stirlingSecond (d i) (c i) : K)) *
          (∑ p ∈ Finset.range (n + 1),
            (n.choose p : K) *
              (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
              ∑ q ∈ Finset.range (n - p + 1),
                ((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                  ((s : K) * ξ) ^ (n - p - q))) := by
    intro k c
    rw [hterm_split]
    have hU_eval :
        coeff m (rescale (η + τ) (exp K) *
          ∏ i : Fin s, (rescale (((i : ℕ) + 1 : ℕ) : K) (exp K) - 1) ^ (c i)) =
        (m.factorial : K)⁻¹ *
          ∑ l ∈ Finset.range (m + 1),
            (m.choose l : K) * (η + τ) ^ (m - l) *
              ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                (Nat.multinomial Finset.univ d : K) *
                  ∏ i : Fin s,
                    ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                      (Nat.stirlingSecond (d i) (c i) : K) := by
      rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, one_div,
        coeff_prod_rescale_exp_sub_one_pow]
      have hfac := choose_factorial_ratio K m l hlm
      calc
        ((l.factorial : K)⁻¹ *
            ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
              (Nat.multinomial Finset.univ d : K) *
                ∏ i : Fin s,
                  ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                    (Nat.stirlingSecond (d i) (c i) : K)) *
            ((η + τ) ^ (m - l) * ((m - l).factorial : K)⁻¹)
            = (((m.factorial : K)⁻¹) *
                ((m.factorial : K) * ((l.factorial : K)⁻¹ * ((m - l).factorial : K)⁻¹))) *
                (η + τ) ^ (m - l) *
                ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                  (Nat.multinomial Finset.univ d : K) *
                    ∏ i : Fin s,
                      ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                        (Nat.stirlingSecond (d i) (c i) : K) := by
              rw [← mul_assoc ((m.factorial : K)⁻¹), inv_mul_cancel₀ hm0]
              ring
        _ = (m.factorial : K)⁻¹ *
              ((m.choose l : K) * (η + τ) ^ (m - l) *
                ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                  (Nat.multinomial Finset.univ d : K) *
                    ∏ i : Fin s,
                      ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                        (Nat.stirlingSecond (d i) (c i) : K)) := by
              rw [hfac]
              ring
    have hT_eval :
        coeff n ((rescale 1 (exp K) - 1) ^ k *
          (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
            (rescale 1 (exp K) - 1) ^ s * frobeniusEulerSeries K s (-1) 0)) =
        (n.factorial : K)⁻¹ *
          ∑ p ∈ Finset.range (n + 1),
            (n.choose p : K) *
              (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
              ∑ q ∈ Finset.range (n - p + 1),
                ((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                  ((s : K) * ξ) ^ (n - p - q) := by
      have hfe_shift : rescale (s : K) (exp K) * frobeniusEulerSeries K s (-1) 0 =
          frobeniusEulerSeries K s (-1) (s : K) := by
        rw [frobeniusEulerSeries_def, frobeniusEulerSeries_def, rescale_zero_exp, mul_one,
          mul_comm]
      have hcomb :
          (rescale (1 : K) (exp K) - 1) ^ k *
            (rescale ((s : K) * ξ) (exp K) * rescale (s : K) (exp K) *
              (rescale 1 (exp K) - 1) ^ s * frobeniusEulerSeries K s (-1) 0) =
          (rescale 1 (exp K) - 1) ^ (s + k) *
            (frobeniusEulerSeries K s (-1) (s : K) * rescale ((s : K) * ξ) (exp K)) := by
        rw [← hfe_shift, pow_add]
        ring
      rw [hcomb, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [coeff_rescale_exp_sub_one_pow, one_pow, mul_one, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      have hfac1 := choose_factorial_ratio K n p hpn
      have hprod1 :
          (∑ q ∈ Finset.range (n - p + 1),
            ((p.factorial : K)⁻¹ *
                (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K))) *
              (coeff q (frobeniusEulerSeries K s (-1) (s : K)) *
                coeff (n - p - q) (rescale ((s : K) * ξ) (exp K)))) =
          (n.factorial : K)⁻¹ *
            ((n.choose p : K) *
              (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
              ∑ q ∈ Finset.range (n - p + 1),
                ((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                  ((s : K) * ξ) ^ (n - p - q)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqnp : q ≤ n - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [coeff_frobeniusEulerSeries, coeff_rescale, coeff_exp, map_div₀, map_one,
          map_natCast, one_div]
        have hfac2 := choose_factorial_ratio K (n - p) q hqnp
        calc
          ((p.factorial : K)⁻¹ *
              (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K))) *
              ((q.factorial : K)⁻¹ * frobeniusEulerVal K s (-1) (s : K) q *
                (((s : K) * ξ) ^ (n - p - q) * ((n - p - q).factorial : K)⁻¹))
              = (((n.factorial : K)⁻¹) *
                  ((n.factorial : K) * ((p.factorial : K)⁻¹ * ((n - p).factorial : K)⁻¹))) *
                  (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
                  (((n - p).factorial : K) *
                    ((q.factorial : K)⁻¹ * ((n - p - q).factorial : K)⁻¹)) *
                  frobeniusEulerVal K s (-1) (s : K) q * ((s : K) * ξ) ^ (n - p - q) := by
                rw [← mul_assoc ((n.factorial : K)⁻¹), inv_mul_cancel₀ hn0]
                have hnp0 : ((n - p).factorial : K) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                ring_nf
                rw [mul_assoc _ ((n - p).factorial : K), mul_inv_cancel₀ hnp0, mul_one]
          _ = (n.factorial : K)⁻¹ *
                ((n.choose p : K) *
                  (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
                  (((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                    ((s : K) * ξ) ^ (n - p - q))) := by
                rw [hfac1, hfac2]
                ring
      dsimp only
      exact hprod1
    rw [hT_eval, hU_eval]
    ring
  simp_rw [hsummand, ← Finset.mul_sum] at hmul_rhs
  have hcancel :
      (2 : K) ^ s * (((n.factorial : K)⁻¹ * (m.factorial : K)⁻¹) *
        symmMultiPolyEulerVal K s α β γ x y n m) =
      (2 : K) ^ s * (((n.factorial : K)⁻¹ * (m.factorial : K)⁻¹) *
        ((2 : K) * (((2 : K) ^ s)⁻¹) *
          ∑ k ∈ Finset.range (min n m + 1),
            ∑ c ∈ Finset.Nat.antidiagonalTuple s k,
              (∑ l ∈ Finset.range (m + 1),
                (m.choose l : K) * (η + τ) ^ (m - l) *
                  ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                    (Nat.multinomial Finset.univ d : K) *
                      ∏ i : Fin s,
                        ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                          (Nat.stirlingSecond (d i) (c i) : K)) *
              (∑ p ∈ Finset.range (n + 1),
                (n.choose p : K) *
                  (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
                  ∑ q ∈ Finset.range (n - p + 1),
                    ((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                      ((s : K) * ξ) ^ (n - p - q)))) := by
    rw [hmul_rhs]
    calc
      ((n.factorial : K)⁻¹ * (m.factorial : K)⁻¹) *
          ∑ k ∈ Finset.range (min n m + 1),
            ∑ c ∈ Finset.Nat.antidiagonalTuple s k,
              (2 : K) *
                (∑ l ∈ Finset.range (m + 1),
                  (m.choose l : K) * (η + τ) ^ (m - l) *
                    ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                      (Nat.multinomial Finset.univ d : K) *
                        ∏ i : Fin s,
                          ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                            (Nat.stirlingSecond (d i) (c i) : K)) *
                (∑ p ∈ Finset.range (n + 1),
                  (n.choose p : K) *
                    (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
                    ∑ q ∈ Finset.range (n - p + 1),
                      ((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                        ((s : K) * ξ) ^ (n - p - q))
          = ((2 : K) ^ s * ((2 : K) ^ s)⁻¹) *
              (((n.factorial : K)⁻¹ * (m.factorial : K)⁻¹) *
                ((2 : K) *
                  ∑ k ∈ Finset.range (min n m + 1),
                    ∑ c ∈ Finset.Nat.antidiagonalTuple s k,
                      (∑ l ∈ Finset.range (m + 1),
                        (m.choose l : K) * (η + τ) ^ (m - l) *
                          ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                            (Nat.multinomial Finset.univ d : K) *
                              ∏ i : Fin s,
                                ((c i).factorial : K) * (((i : ℕ) + 1 : ℕ) : K) ^ (d i) *
                                  (Nat.stirlingSecond (d i) (c i) : K)) *
                      (∑ p ∈ Finset.range (n + 1),
                        (n.choose p : K) *
                          (((s + k).factorial : K) * (Nat.stirlingSecond p (s + k) : K)) *
                          ∑ q ∈ Finset.range (n - p + 1),
                            ((n - p).choose q : K) * frobeniusEulerVal K s (-1) (s : K) q *
                              ((s : K) * ξ) ^ (n - p - q)))) := by
            rw [mul_inv_cancel₀ h2s0, one_mul]
            conv_lhs => rw [Finset.mul_sum]
            conv_rhs => rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr (M := K) rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr (M := K) rfl fun c _ ↦ by ring
      _ = _ := by ring
  exact mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hn0) (inv_ne_zero hm0))
    (mul_left_cancel₀ h2s0 hcancel)

/-- Real specialization of the explicit finite Stirling-number expansion of symmetrized multi
poly-Euler polynomials $\mathcal{D}_n^{(m)}(x, y; a, b, c)$ for $a, b, c > 0$ with $a b \ne 1$
and order $r = s + 1 \ge 1$. -/
theorem symmMultiPolyEulerReal_eq_explicit_stirling (s : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a * b ≠ 1) (x y : ℝ) (n m : ℕ) :
    symmMultiPolyEulerReal s x y a b c n m =
      (2 : ℝ) * (((2 : ℝ) ^ s)⁻¹) *
        ∑ k ∈ Finset.range (min n m + 1),
          ∑ c' ∈ Finset.Nat.antidiagonalTuple s k,
            (∑ l ∈ Finset.range (m + 1),
              (m.choose l : ℝ) *
                (((s : ℝ) * Real.log c * y + Real.log a) /
                  (Real.log a + Real.log b) + (((s * (s + 1) / 2 : ℕ) : ℝ))) ^ (m - l) *
                ∑ d ∈ Finset.Nat.antidiagonalTuple s l,
                  (Nat.multinomial Finset.univ d : ℝ) *
                    ∏ i : Fin s,
                      ((c' i).factorial : ℝ) * (((i : ℕ) + 1 : ℕ) : ℝ) ^ (d i) *
                        (Nat.stirlingSecond (d i) (c' i) : ℝ)) *
            (∑ p ∈ Finset.range (n + 1),
              (n.choose p : ℝ) *
                (((s + k).factorial : ℝ) * (Nat.stirlingSecond p (s + k) : ℝ)) *
                ∑ q ∈ Finset.range (n - p + 1),
                  ((n - p).choose q : ℝ) * frobeniusEulerVal ℝ s (-1) (s : ℝ) q *
                    ((s : ℝ) * ((x * Real.log c - Real.log b) /
                      (Real.log a + Real.log b))) ^ (n - p - q)) := by
  have hlog : Real.log a + Real.log b ≠ 0 := by
    rw [← Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
    intro hzero
    have hmul_pos : 0 < a * b := mul_pos ha hb
    rcases Real.log_eq_zero.mp hzero with h1 | h2 | h3
    · linarith
    · exact hab h2
    · linarith
  exact symmMultiPolyEulerVal_eq_explicit_stirling ℝ s hlog (Real.log c) x y n m

end SectionThree

end Papers.arxiv_1512_05293
