module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry V. Dolgy, Dae San Kim, Taekyun Kim,
   "Some identities of symmetry for q-Euler polynomials under the symmetric group of degree n
   arising from fermionic p-adic q-integrals on Z_p", arXiv:1504.05801 (v1),
   https://arxiv.org/abs/1504.05801v1. Original paper copyright (c) 2015 Dmitry V. Dolgy,
   Dae San Kim, Taekyun Kim, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_05801.Basic

/-!
# $S_n$-Symmetry of the Fermionic $p$-adic $q$-Integral Generating Function

This module formalizes the integral-symmetry machinery of Section 2 of Dolgy, Kim, and Kim's
*Some identities of symmetry for $q$-Euler polynomials under the symmetric group of degree $n$
arising from fermionic $p$-adic $q$-integrals on $\mathbb{Z}_p$* (`arXiv:1504.05801v1`).
For an odd prime $p \ne 2$, a complete ultrametric field extension $K / \mathbb{Q}_p$,
$\lVert 1 - q \rVert < r_p$, $\lVert x \rVert \lVert 1 - q \rVert < r_p$,
$\max(1, \lVert x \rVert)\,\lVert t \rVert < r_p$, and odd positive weights $w_1, \dots, w_n$, we
construct the continuous $q$-bracket and exponential generating integrands on $\mathbb{Z}_p$,
prove the single-sum and double-sum limit formulas, establish the $S_n$-symmetric triple-sum
representation, and prove permutation invariance of the generating integral.

## Main declarations

* `Papers.arxiv_1504_05801.permBracketMap`,
  `Papers.arxiv_1504_05801.fullBracketMap`,
  `Papers.arxiv_1504_05801.norm_permBracketMap_le`,
  `Papers.arxiv_1504_05801.norm_fullBracketMap_le`: continuous $q$-bracket maps
  $[ \cdot ]_q$ on $\mathbb{Z}_p$ for permuted and full linear arguments, bounded in norm by
  $\max(1, \lVert x \rVert)$.
* `Papers.arxiv_1504_05801.permExpGenIntegrand`,
  `Papers.arxiv_1504_05801.fullExpGenIntegrand`: continuous exponential generating integrands
  $y \mapsto \exp([L(y)]_q t)$ in $C(\mathbb{Z}_p, K)$.
* `Papers.arxiv_1504_05801.permExpGenIntegral`,
  `Papers.arxiv_1504_05801.permExpGenIntegral_def`: permutation-indexed generating integral
  expression with repaired fermionic measure $\mathrm{d}\mu_{-q^{W_\sigma}}$.
* `Papers.arxiv_1504_05801.tendsto_eq8_single_sum`,
  `Papers.arxiv_1504_05801.tendsto_eq8_double_sum`: repaired single-sum and odd-modulus
  double-sum limit representations of the inner fermionic $q$-integral.
* `Papers.arxiv_1504_05801.tendsto_eq9_permExpGenIntegral`,
  `Papers.arxiv_1504_05801.eq9_sum_eq_fullBox`: triple-sum limit formula and reindexing to the
  permutation-invariant `Papers.arxiv_1504_05801.fullBox` sum.
* `Papers.arxiv_1504_05801.permExpGenIntegral_symm`,
  `Papers.arxiv_1504_05801.permExpGenIntegral_unitBall_symm`,
  `Papers.arxiv_1504_05801.permExpGenIntegral_padicInt_symm`,
  `Papers.arxiv_1504_05801.permExpGenIntegral_padicComplex_symm`:
  $S_n$-symmetry of the generating integral on $K$, the closed unit ball, $\mathbb{Z}_p$, and
  $\mathbb{C}_p$.

## Source correspondence

- `main.tex` (`arXiv:1504.05801v1`):
  - Equation (2.1) (repaired): `Papers.arxiv_1504_05801.tendsto_eq8_single_sum`,
    `Papers.arxiv_1504_05801.tendsto_eq8_double_sum`.
  - Equation (2.2): `Papers.arxiv_1504_05801.tendsto_eq9_permExpGenIntegral`,
    `Papers.arxiv_1504_05801.eq9_sum_eq_fullBox`.
  - Theorem 2.1 (repaired): `Papers.arxiv_1504_05801.permExpGenIntegral`,
    `Papers.arxiv_1504_05801.permExpGenIntegral_symm`,
    `Papers.arxiv_1504_05801.permExpGenIntegral_unitBall_symm`,
    `Papers.arxiv_1504_05801.permExpGenIntegral_padicInt_symm`,
    `Papers.arxiv_1504_05801.permExpGenIntegral_padicComplex_symm`.

## Formalization notes

- Equation (2.1) (`main.tex` line 171) omits the minus sign on the base $-q^{w_1 \cdots w_{n-1}}$
  in the normalizing denominator $[p^N]_{-q^{w_1 \cdots w_{n-1}}}^{-1}$;
  `Papers.arxiv_1504_05801.tendsto_eq8_single_sum` formalizes the corrected limit with
  `(QAnalogue.qInt (-(q ^ W)) (p ^ N))⁻¹`.
- Equation (2.1) (`main.tex` lines 177–180) writes upper limit $n$ rather than $n - 1$ in the
  inner sum and leave-one-out product $w_n \sum_{j=1}^n (\prod_{i \ne j}^n w_i) k_j$;
  `Papers.arxiv_1504_05801.tendsto_eq8_double_sum` formalizes the corrected expression indexed
  over `Fin (n - 1)`.
- Theorem 2.1 (`main.tex` line 221) writes $\mathrm{d}\mu_{q^{w_{\sigma(1)}\cdots
  w_{\sigma(n-1)}}}(y)$ in place of the fermionic measure
  $\mathrm{d}\mu_{-q^{w_{\sigma(1)}\cdots w_{\sigma(n-1)}}}(y)$;
  `Papers.arxiv_1504_05801.permExpGenIntegral` and
  `Papers.arxiv_1504_05801.permExpGenIntegral_symm` formalize the corrected statement using
  `PadicInt.fermionicQIntegral`.
-/

@[expose] public section

namespace Papers.arxiv_1504_05801

open Filter Topology Padic PadicInt QAnalogue

section Helpers

private lemma norm_natCast_mul_add_natCast_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a b : ℕ) (x : K) : ‖(a : K) * x + (b : K)‖ ≤ max 1 ‖x‖ := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg x)
      (IsUltrametricDist.norm_natCast_le_one K a)).trans (le_max_right 1 ‖x‖)
  · exact (IsUltrametricDist.norm_natCast_le_one K b).trans (le_max_left 1 ‖x‖)

private lemma norm_affine_const_mul_one_sub_lt {p : ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) (a b : ℕ) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) :
    ‖(a : K) * x + (b : K)‖ * ‖1 - q‖ < Padic.expRadius p := by
  calc
    ‖(a : K) * x + (b : K)‖ * ‖1 - q‖
      ≤ max 1 ‖x‖ * ‖1 - q‖ :=
        mul_le_mul_of_nonneg_right (norm_natCast_mul_add_natCast_le a b x) (norm_nonneg _)
    _ = max ‖1 - q‖ (‖x‖ * ‖1 - q‖) := by
        rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    _ < Padic.expRadius p := max_lt hq hx

private lemma norm_fullLinearArg_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ)
    (x : K) (y : ℤ_[p]) :
    ‖fullLinearArg w k x y‖ ≤ max 1 ‖x‖ := by
  rw [fullLinearArg_def, add_assoc]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
    (norm_natCast_mul_add_natCast_le _ _ x))
  rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
  exact ((mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one y)).trans
    (IsUltrametricDist.norm_natCast_le_one K _)).trans (le_max_left 1 ‖x‖)

private lemma norm_fullLinearArg_mul_one_sub_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ)
    {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p)
    (y : ℤ_[p]) :
    ‖fullLinearArg w k x y‖ * ‖1 - q‖ < Padic.expRadius p := by
  calc
    ‖fullLinearArg w k x y‖ * ‖1 - q‖
      ≤ max 1 ‖x‖ * ‖1 - q‖ :=
        mul_le_mul_of_nonneg_right (norm_fullLinearArg_le w k x y) (norm_nonneg _)
    _ = max ‖1 - q‖ (‖x‖ * ‖1 - q‖) := by
        rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    _ < Padic.expRadius p := max_lt hq hx

private lemma continuous_exp_mul {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (f : C(ℤ_[p], K))
    {t : K} (ht : ‖f‖ * ‖t‖ < Padic.expRadius p) :
    Continuous (fun y : ℤ_[p] ↦ Padic.exp (f y * t)) := by
  simp_rw [Padic.exp_def]
  refine continuous_tsum
    (fun m ↦ continuous_const.mul ((f.continuous.mul continuous_const).pow m))
    (summable_geometric_of_lt_one (div_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg t))
      Padic.expRadius_pos.le) ((div_lt_one Padic.expRadius_pos).mpr ht))
    fun m y ↦ ?_
  rw [norm_mul, norm_pow, norm_mul]
  have hfac := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m
  have hft : (‖f y‖ * ‖t‖) ^ m ≤ (‖f‖ * ‖t‖) ^ m :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (norm_nonneg _)) m
  calc
    ‖((m.factorial : K)⁻¹)‖ * (‖f y‖ * ‖t‖) ^ m
      ≤ ‖((m.factorial : K)⁻¹)‖ * (‖f‖ * ‖t‖) ^ m :=
        mul_le_mul_of_nonneg_left hft (norm_nonneg _)
    _ = (‖((m.factorial : K)⁻¹)‖ * Padic.expRadius p ^ m) *
          (‖f‖ * ‖t‖ / Padic.expRadius p) ^ m := by
        rw [div_pow]
        field_simp [(Padic.expRadius_pos (p := p)).ne']
    _ ≤ (‖f‖ * ‖t‖ / Padic.expRadius p) ^ m :=
        mul_le_of_le_one_left (pow_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          Padic.expRadius_pos.le) m) hfac

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ ξ ∈ Finset.range (m * n), g ξ =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, g (r + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]

private lemma norm_pow_sub_one_lt_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (m : ℕ) : ‖q ^ m - 1‖ < 1 := by
  rw [norm_sub_rev]
  exact (Padic.norm_one_sub_pow_lt_expRadius hq m).trans Padic.expRadius_lt_one

end Helpers

/-! ### 1. Continuous $q$-bracket maps, exponential integrands, and generating integral -/

section ContinuousMaps

/-- Continuous $q$-bracket map `y ↦ Padic.qBracket q (permLinearArg hn w σ k x y)` on `ℤ_[p]`. -/
noncomputable def permBracketMap (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  ⟨fun y : ℤ_[p] ↦ Padic.qBracket q (permLinearArg hn w σ k x y), by
    have heq : (fun y : ℤ_[p] ↦ Padic.qBracket q (permLinearArg hn w σ k x y)) =
        fun y : ℤ_[p] ↦ Padic.qBracket q (((fullWeightProd w : K) * x +
          ((w (permLastIdx hn σ) * prefixWeightSum hn w σ k : ℕ) : K)) +
          (prefixWeightProd hn w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p])) := by
      ext y
      rw [permLinearArg_def]
      congr 1
      ring
    rw [heq]
    exact (Padic.contDiffOne_qBracket_affine (p := p) hq
      (norm_affine_const_mul_one_sub_lt hq _ _ hx)
      (IsUltrametricDist.norm_natCast_le_one K _)).continuous⟩

@[simp]
theorem permBracketMap_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    {hq : ‖1 - q‖ < Padic.expRadius p} {n : ℕ} {hn : 1 ≤ n} {w : Fin n → ℕ}
    {σ : Equiv.Perm (Fin n)} {k : Fin (n - 1) → ℕ} {x : K}
    {hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p} (y : ℤ_[p]) :
    permBracketMap p q hq hn w σ k x hx y = Padic.qBracket q (permLinearArg hn w σ k x y) := rfl

/-- Ultrametric sup-norm bound `‖permBracketMap ...‖ ≤ max 1 ‖x‖`. -/
theorem norm_permBracketMap_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) :
    ‖permBracketMap p q hq hn w σ k x hx‖ ≤ max 1 ‖x‖ := by
  refine (ContinuousMap.norm_le _ (le_max_of_le_left zero_le_one)).mpr fun y ↦ ?_
  rw [permBracketMap_apply,
    Padic.norm_qBracket_eq hq (norm_permLinearArg_mul_one_sub_lt hn w σ k hq hx y)]
  exact norm_permLinearArg_le hn w σ k x y

/-- Continuous $q$-bracket map `y ↦ Padic.qBracket q (fullLinearArg w k x y)` on `ℤ_[p]`. -/
noncomputable def fullBracketMap (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  ⟨fun y : ℤ_[p] ↦ Padic.qBracket q (fullLinearArg w k x y), by
    have heq : (fun y : ℤ_[p] ↦ Padic.qBracket q (fullLinearArg w k x y)) =
        fun y : ℤ_[p] ↦ Padic.qBracket q (((fullWeightProd w : K) * x +
          (fullWeightSum w k : K)) +
          (fullWeightProd w : K) * algebraMap ℚ_[p] K (y : ℚ_[p])) := by
      ext y
      rw [fullLinearArg_def]
      congr 1
      ring
    rw [heq]
    exact (Padic.contDiffOne_qBracket_affine (p := p) hq
      (norm_affine_const_mul_one_sub_lt hq _ _ hx)
      (IsUltrametricDist.norm_natCast_le_one K _)).continuous⟩

@[simp]
theorem fullBracketMap_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    {hq : ‖1 - q‖ < Padic.expRadius p} {n : ℕ} {w : Fin n → ℕ} {k : Fin n → ℕ} {x : K}
    {hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p} (y : ℤ_[p]) :
    fullBracketMap p q hq w k x hx y = Padic.qBracket q (fullLinearArg w k x y) := rfl

/-- Ultrametric sup-norm bound `‖fullBracketMap ...‖ ≤ max 1 ‖x‖`. -/
theorem norm_fullBracketMap_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) :
    ‖fullBracketMap p q hq w k x hx‖ ≤ max 1 ‖x‖ := by
  refine (ContinuousMap.norm_le _ (le_max_of_le_left zero_le_one)).mpr fun y ↦ ?_
  rw [fullBracketMap_apply,
    Padic.norm_qBracket_eq hq (norm_fullLinearArg_mul_one_sub_lt w k hq hx y)]
  exact norm_fullLinearArg_le w k x y

/-- Continuous exponential generating integrand
`y ↦ Padic.exp (Padic.qBracket q (permLinearArg hn w σ k x y) * t)` on `ℤ_[p]`. -/
noncomputable def permExpGenIntegrand (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  ⟨fun y : ℤ_[p] ↦ Padic.exp (Padic.qBracket q (permLinearArg hn w σ k x y) * t), by
    simpa only [permBracketMap_apply] using
      continuous_exp_mul (permBracketMap p q hq hn w σ k x hx)
        ((mul_le_mul_of_nonneg_right (norm_permBracketMap_le hq hn w σ k hx)
          (norm_nonneg t)).trans_lt ht)⟩

@[simp]
theorem permExpGenIntegrand_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    {hq : ‖1 - q‖ < Padic.expRadius p} {n : ℕ} {hn : 1 ≤ n} {w : Fin n → ℕ}
    {σ : Equiv.Perm (Fin n)} {k : Fin (n - 1) → ℕ} {x : K}
    {hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p} {t : K}
    {ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p} (y : ℤ_[p]) :
    permExpGenIntegrand p q hq hn w σ k x hx t ht y =
      Padic.exp (Padic.qBracket q (permLinearArg hn w σ k x y) * t) := rfl

/-- Continuous exponential generating integrand
`y ↦ Padic.exp (Padic.qBracket q (fullLinearArg w k x y) * t)` on `ℤ_[p]`. -/
noncomputable def fullExpGenIntegrand (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  ⟨fun y : ℤ_[p] ↦ Padic.exp (Padic.qBracket q (fullLinearArg w k x y) * t), by
    simpa only [fullBracketMap_apply] using
      continuous_exp_mul (fullBracketMap p q hq w k x hx)
        ((mul_le_mul_of_nonneg_right (norm_fullBracketMap_le hq w k hx)
          (norm_nonneg t)).trans_lt ht)⟩

@[simp]
theorem fullExpGenIntegrand_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    {hq : ‖1 - q‖ < Padic.expRadius p} {n : ℕ} {w : Fin n → ℕ} {k : Fin n → ℕ} {x : K}
    {hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p} {t : K}
    {ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p} (y : ℤ_[p]) :
    fullExpGenIntegrand p q hq w k x hx t ht y =
      Padic.exp (Padic.qBracket q (fullLinearArg w k x y) * t) := rfl

/-- Permutation-indexed exponential generating integral expression (Theorem 2.1) using the
repaired fermionic measure `fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)`. -/
noncomputable def permExpGenIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p)
    (t : K) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) : K :=
  (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
    ∑ k ∈ prefixBox hn w σ,
      (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
        q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
        fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
          (by
            rw [norm_sub_rev]
            exact (Padic.norm_one_sub_pow_lt_expRadius hq
              (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
          (permExpGenIntegrand p q hq hn w σ k x hx t ht)

/-- Definitional unfolding of `permExpGenIntegral`. -/
theorem permExpGenIntegral_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p)
    (t : K) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    permExpGenIntegral p hp2 q hq hn w σ x hx t ht =
      (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
        ∑ k ∈ prefixBox hn w σ,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
            fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
              (by
                rw [norm_sub_rev]
                exact (Padic.norm_one_sub_pow_lt_expRadius hq
                  (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
              (permExpGenIntegrand p q hq hn w σ k x hx t ht) := rfl

end ContinuousMaps

/-! ### 2. Single-sum, double-sum, and triple-sum limit identities -/

section LimitIdentities

/-- Repaired single-sum limit formula (Equation (2.1)) for the inner fermionic $q$-integral
with normalizing denominator `[p ^ N]_{-q ^ W}⁻¹`. -/
theorem tendsto_eq8_single_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    let W : ℕ := prefixWeightProd hn w σ
    Tendsto (fun N : ℕ ↦
        (QAnalogue.qInt (-(q ^ W)) (p ^ N))⁻¹ *
          ∑ y ∈ Finset.range (p ^ N),
            (-(q ^ W)) ^ y * permExpGenIntegrand p q hq hn w σ k x hx t ht (y : ℤ_[p]))
      atTop
      (𝓝 (fermionicQIntegral p hp2 (q ^ W)
        (by
          rw [norm_sub_rev]
          exact (Padic.norm_one_sub_pow_lt_expRadius hq W).trans Padic.expRadius_lt_one)
        (permExpGenIntegrand p q hq hn w σ k x hx t ht))) := by
  simpa only [smul_eq_mul] using
    tendsto_fermionicQSum_qInt (p := p) hp2
      (norm_pow_sub_one_lt_one hq (prefixWeightProd hn w σ))
      (permExpGenIntegrand p q hq hn w σ k x hx t ht)

/-- Repaired double-sum limit formula (Equation (2.1)) for odd `w (permLastIdx hn σ)`
with inner coordinate sum indexed over `Fin (n - 1)`. -/
theorem tendsto_eq8_double_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (hw_last : Odd (w (permLastIdx hn σ)))
    (k : Fin (n - 1) → ℕ) (x : K) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    let W : ℕ := prefixWeightProd hn w σ
    Tendsto (fun N : ℕ ↦
        (1 / 2 : K) * QAnalogue.qInt (q ^ W) 2 *
          ∑ m ∈ Finset.range (w (permLastIdx hn σ)),
            ∑ y ∈ Finset.range (p ^ N),
              (-1 : K) ^ (m + y) *
                q ^ (W * (m + w (permLastIdx hn σ) * y)) *
                permExpGenIntegrand p q hq hn w σ k x hx t ht
                  ((m + w (permLastIdx hn σ) * y : ℕ) : ℤ_[p]))
      atTop
      (𝓝 (fermionicQIntegral p hp2 (q ^ W)
        (by
          rw [norm_sub_rev]
          exact (Padic.norm_one_sub_pow_lt_expRadius hq W).trans Padic.expRadius_lt_one)
        (permExpGenIntegrand p q hq hn w σ k x hx t ht))) := by
  set W : ℕ := prefixWeightProd hn w σ
  set d : ℕ := w (permLastIdx hn σ)
  have hqW : ‖q ^ W - 1‖ < 1 := norm_pow_sub_one_lt_one hq W
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have h1qW : 1 + q ^ W ≠ 0 := by
    simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hqW 1
  have hqInt2 : QAnalogue.qInt (q ^ W) 2 = 1 + q ^ W := by
    rw [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  have hlim := ((tendsto_unnormalized_fermionicQSum_mul_odd (p := p) hp2 hqW hw_last
    (permExpGenIntegrand p q hq hn w σ k x hx t ht)).const_mul
    ((1 / 2 : K) * QAnalogue.qInt (q ^ W) 2))
  have hcoeff : ((1 / 2 : K) * QAnalogue.qInt (q ^ W) 2) * (2 / (1 + q ^ W)) = 1 := by
    rw [hqInt2]
    field_simp [h2, h1qW]
  rw [smul_eq_mul, ← mul_assoc, hcoeff, one_mul] at hlim
  refine hlim.congr fun N ↦ ?_
  congr 1
  rw [sum_range_mul_split _ d (p ^ N)]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, neg_eq_neg_one_mul (q ^ W), mul_pow, pow_add, pow_mul (-1 : K) d y,
    hw_last.neg_one_pow, ← pow_add, ← pow_mul]

/-- Triple-sum limit representation (Equation (2.2)) of `permExpGenIntegral`. -/
theorem tendsto_eq9_permExpGenIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (hw_last : Odd (w (permLastIdx hn σ)))
    (x : K) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Tendsto (fun N : ℕ ↦
        (1 / 2 : K) * ∑ k ∈ prefixBox hn w σ,
          ∑ m ∈ Finset.range (w (permLastIdx hn σ)),
            ∑ y ∈ Finset.range (p ^ N),
              (-1 : K) ^ ((∑ i : Fin (n - 1), k i) + m + y) *
                q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k +
                  prefixWeightProd hn w σ * m + fullWeightProd w * y) *
                permExpGenIntegrand p q hq hn w σ k x hx t ht
                  ((m + w (permLastIdx hn σ) * y : ℕ) : ℤ_[p]))
      atTop (𝓝 (permExpGenIntegral p hp2 q hq hn w σ x hx t ht)) := by
  set W : ℕ := prefixWeightProd hn w σ
  set d : ℕ := w (permLastIdx hn σ)
  have hqInt_ne : QAnalogue.qInt (q ^ W) 2 ≠ 0 :=
    Padic.qInt_ne_zero_of_norm_one_sub_lt_expRadius (Padic.norm_one_sub_pow_lt_expRadius hq W)
      (by decide : 1 ≤ 2)
  have hterm : ∀ k ∈ prefixBox hn w σ, Tendsto (fun N : ℕ ↦
      (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
        q ^ (d * prefixWeightSum hn w σ k) *
        ((1 / 2 : K) * QAnalogue.qInt (q ^ W) 2 *
          ∑ m ∈ Finset.range d, ∑ y ∈ Finset.range (p ^ N),
            (-1 : K) ^ (m + y) * q ^ (W * (m + d * y)) *
              permExpGenIntegrand p q hq hn w σ k x hx t ht ((m + d * y : ℕ) : ℤ_[p])))
      atTop
      (𝓝 ((-1 : K) ^ (∑ i : Fin (n - 1), k i) *
        q ^ (d * prefixWeightSum hn w σ k) *
        fermionicQIntegral p hp2 (q ^ W) (norm_pow_sub_one_lt_one hq W)
          (permExpGenIntegrand p q hq hn w σ k x hx t ht))) :=
    fun k _ ↦ (tendsto_eq8_double_sum p hp2 q hq hn w σ hw_last k x hx t ht).const_mul _
  have hsum := (tendsto_finsetSum (prefixBox hn w σ) hterm).const_mul
    (QAnalogue.qInt (q ^ W) 2)⁻¹
  rw [← permExpGenIntegral_def] at hsum
  refine hsum.congr fun N ↦ ?_
  have hpull : (QAnalogue.qInt (q ^ W) 2)⁻¹ * ∑ k ∈ prefixBox hn w σ,
      (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
        q ^ (d * prefixWeightSum hn w σ k) *
        ((1 / 2 : K) * QAnalogue.qInt (q ^ W) 2 *
          ∑ m ∈ Finset.range d, ∑ y ∈ Finset.range (p ^ N),
            (-1 : K) ^ (m + y) * q ^ (W * (m + d * y)) *
              permExpGenIntegrand p q hq hn w σ k x hx t ht ((m + d * y : ℕ) : ℤ_[p])) =
      ((1 / 2 : K) * ((QAnalogue.qInt (q ^ W) 2)⁻¹ * QAnalogue.qInt (q ^ W) 2)) *
        ∑ k ∈ prefixBox hn w σ,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            q ^ (d * prefixWeightSum hn w σ k) *
            ∑ m ∈ Finset.range d, ∑ y ∈ Finset.range (p ^ N),
              (-1 : K) ^ (m + y) * q ^ (W * (m + d * y)) *
                permExpGenIntegrand p q hq hn w σ k x hx t ht ((m + d * y : ℕ) : ℤ_[p]) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hpull, inv_mul_cancel₀ hqInt_ne, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hexp : d * prefixWeightSum hn w σ k + W * (m + d * y) =
      d * prefixWeightSum hn w σ k + W * m + fullWeightProd w * y := by
    rw [mul_add, ← mul_assoc, prefixWeightProd_mul_last hn w σ, add_assoc]
  calc
    (-1 : K) ^ (∑ i : Fin (n - 1), k i) * q ^ (d * prefixWeightSum hn w σ k) *
        ((-1 : K) ^ (m + y) * q ^ (W * (m + d * y)) *
          permExpGenIntegrand p q hq hn w σ k x hx t ht ((m + d * y : ℕ) : ℤ_[p]))
      = ((-1 : K) ^ (∑ i : Fin (n - 1), k i) * (-1 : K) ^ (m + y)) *
          (q ^ (d * prefixWeightSum hn w σ k) * q ^ (W * (m + d * y))) *
          permExpGenIntegrand p q hq hn w σ k x hx t ht ((m + d * y : ℕ) : ℤ_[p]) := by ring
    _ = (-1 : K) ^ ((∑ i : Fin (n - 1), k i) + m + y) *
          q ^ (d * prefixWeightSum hn w σ k + W * m + fullWeightProd w * y) *
          permExpGenIntegrand p q hq hn w σ k x hx t ht ((m + d * y : ℕ) : ℤ_[p]) := by
        rw [← pow_add, ← pow_add, hexp, add_assoc (∑ i : Fin (n - 1), k i) m y]

/-- Reindexing the triple sum in Equation (2.2) into a permutation-invariant sum over
`fullBox w`. -/
theorem eq9_sum_eq_fullBox (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) (N : ℕ) :
    (1 / 2 : K) * ∑ k ∈ prefixBox hn w σ,
        ∑ m ∈ Finset.range (w (permLastIdx hn σ)),
          ∑ y ∈ Finset.range (p ^ N),
            (-1 : K) ^ ((∑ i : Fin (n - 1), k i) + m + y) *
              q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k +
                prefixWeightProd hn w σ * m + fullWeightProd w * y) *
              permExpGenIntegrand p q hq hn w σ k x hx t ht
                ((m + w (permLastIdx hn σ) * y : ℕ) : ℤ_[p]) =
      (1 / 2 : K) * ∑ κ ∈ fullBox w,
        ∑ y ∈ Finset.range (p ^ N),
          (-1 : K) ^ ((∑ i : Fin n, κ i) + y) *
            q ^ (fullWeightProd w * y + fullWeightSum w κ) *
            fullExpGenIntegrand p q hq w κ x hx t ht (y : ℤ_[p]) := by
  let F : (Fin n → ℕ) → K := fun κ ↦ ∑ y ∈ Finset.range (p ^ N),
    (-1 : K) ^ ((∑ i : Fin n, κ i) + y) *
      q ^ (fullWeightProd w * y + fullWeightSum w κ) *
      fullExpGenIntegrand p q hq w κ x hx t ht (y : ℤ_[p])
  refine congrArg ((1 / 2 : K) * ·) ?_
  trans (∑ k ∈ prefixBox hn w σ,
      ∑ m ∈ Finset.range (w (permLastIdx hn σ)), F (assembleIdx hn σ k m))
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sum_assembleIdx hn σ k m,
      mul_prefixWeightSum_add_mul_eq_fullWeightSum hn w σ k m,
      add_comm (fullWeightSum w _), permExpGenIntegrand_apply,
      fullExpGenIntegrand_apply, Nat.cast_add, Nat.cast_mul,
      permLinearArg_assemble hn w σ k m x (y : ℤ_[p])]
  · exact sum_prefixBox_sum_range_eq_sum_fullBox hn w σ F

end LimitIdentities

/-! ### 3. $S_n$-symmetry of the generating integral -/

section SymmetryTheorem

/-- $S_n$-symmetry of the fermionic $p$-adic $q$-integral generating function (Theorem 2.1):
for odd prime `p ≠ 2`, `1 ≤ n`, odd weights `w`, `‖1 - q‖ < Padic.expRadius p`,
`‖x‖ * ‖1 - q‖ < Padic.expRadius p`, `max 1 ‖x‖ * ‖t‖ < Padic.expRadius p`, and any
`σ₁ σ₂ : Equiv.Perm (Fin n)`, `permExpGenIntegral` takes the same value at `σ₁` and `σ₂`. -/
theorem permExpGenIntegral_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    permExpGenIntegral p hp2 q hq hn w σ₁ x hx t ht =
      permExpGenIntegral p hp2 q hq hn w σ₂ x hx t ht := by
  have h1 := (tendsto_eq9_permExpGenIntegral p hp2 q hq hn w σ₁
    (hw (permLastIdx hn σ₁)) x hx t ht).congr
    (fun N ↦ eq9_sum_eq_fullBox p q hq hn w σ₁ x hx t ht N)
  have h2 := (tendsto_eq9_permExpGenIntegral p hp2 q hq hn w σ₂
    (hw (permLastIdx hn σ₂)) x hx t ht).congr
    (fun N ↦ eq9_sum_eq_fullBox p q hq hn w σ₂ x hx t ht N)
  exact tendsto_nhds_unique h1 h2

/-- Closed unit-ball specialization of `permExpGenIntegral_symm` for `‖x‖ ≤ 1` and
`‖t‖ < Padic.expRadius p`. -/
theorem permExpGenIntegral_unitBall_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (x : K) (hx : ‖x‖ ≤ 1)
    (t : K) (ht : ‖t‖ < Padic.expRadius p) :
    permExpGenIntegral p hp2 q hq hn w σ₁ x
        ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hq) t
        (by simpa only [max_eq_left hx, one_mul] using ht) =
      permExpGenIntegral p hp2 q hq hn w σ₂ x
        ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hq) t
        (by simpa only [max_eq_left hx, one_mul] using ht) :=
  permExpGenIntegral_symm p hp2 q hq hn w hw σ₁ σ₂ x _ t _

/-- `ℤ_[p]`-point specialization of `permExpGenIntegral_symm` for `x : ℤ_[p]` coerced
via `algebraMap ℚ_[p] K (x : ℚ_[p])` and `‖t‖ < Padic.expRadius p`. -/
theorem permExpGenIntegral_padicInt_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (x : ℤ_[p])
    (t : K) (ht : ‖t‖ < Padic.expRadius p) :
    permExpGenIntegral p hp2 q hq hn w σ₁ (algebraMap ℚ_[p] K (x : ℚ_[p]))
        (by
          rw [norm_algebraMap', PadicInt.norm_coe]
          exact (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one).trans_lt hq) t
        (by
          simpa only [norm_algebraMap', PadicInt.norm_coe, max_eq_left x.norm_le_one,
            one_mul] using ht) =
      permExpGenIntegral p hp2 q hq hn w σ₂ (algebraMap ℚ_[p] K (x : ℚ_[p]))
        (by
          rw [norm_algebraMap', PadicInt.norm_coe]
          exact (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one).trans_lt hq) t
        (by
          simpa only [norm_algebraMap', PadicInt.norm_coe, max_eq_left x.norm_le_one,
            one_mul] using ht) :=
  permExpGenIntegral_unitBall_symm p hp2 q hq hn w hw σ₁ σ₂ _
    (by rw [norm_algebraMap', PadicInt.norm_coe]; exact x.norm_le_one) t ht

/-- `ℂ_[p]` specialization of `permExpGenIntegral_symm`. -/
theorem permExpGenIntegral_padicComplex_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (q : ℂ_[p]) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (x : ℂ_[p])
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : ℂ_[p])
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    permExpGenIntegral p hp2 q hq hn w σ₁ x hx t ht =
      permExpGenIntegral p hp2 q hq hn w σ₂ x hx t ht :=
  permExpGenIntegral_symm p hp2 q hq hn w hw σ₁ σ₂ x hx t ht

end SymmetryTheorem

end Papers.arxiv_1504_05801
