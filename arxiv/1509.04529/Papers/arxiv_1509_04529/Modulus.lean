module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hıfsı Altınok and Damla Yağdıran, "Lacunary statistical convergence of order β in difference
sequences of fuzzy numbers", arXiv:1509.04529 (v1), https://arxiv.org/abs/1509.04529. Original
paper copyright (c) 2015 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1509_04529.Definitions

/-!
# Modulus-Weighted Lacunary Summability Theorems and Definition 3.1 Counterexample

This module formalizes Theorems 3.2, 3.3, and 3.4 from Section 3 of Hıfsı Altınok and Damla
Yağdıran, *Lacunary statistical convergence of order $\beta$ in difference sequences of fuzzy
numbers* (`arXiv:1509.04529v1`, dated `2015-09-15`), together with a counterexample demonstrating
that the literal display formula printed in `Definition 3.1` (which omits the modulus function `f`)
breaks `Theorem 3.3`:

1. **Theorem 3.2** (`IsModulusLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`,
   `modulusLacunaryDiffSpace_subset_lacunaryStatDiffSpace`): for `0 < β ≤ γ` and bounded
   positive exponents `0 < h ≤ p k ≤ H`, $w_p^\beta(\theta, f, F, \Delta^m) \subseteq
   S_\theta^\gamma(F, \Delta^m)$ with limit preservation.
2. **Theorem 3.3** (`IsLacunaryStatDiffConvergentTo.isModulusLacunaryDiffSummableTo`,
   `lacunaryStatDiffSpace_subset_modulusLacunaryDiffSpace`): for a bounded Nakano modulus `f`,
   bounded positive exponents `0 < h ≤ p k ≤ H`, and $\lim_r h_r / h_r^\beta = 1$,
   $S_\theta^\beta(F, \Delta^m) \subseteq w_p^\beta(\theta, f, F, \Delta^m)$ with limit
   preservation.
3. **Theorem 3.4** (`IsModulusLacunaryDiffSummableTo.unique_of_tendsto_pos`,
   `IsModulusLacunaryDiffSummableTo.unique_of_bounded`): uniqueness of the
   $w_p^\beta(\theta, f, F, \Delta^m)$-limit for `0 < β ≤ 1` whenever `p k > 0` converges to
   `s > 0` or `0 < h ≤ p k ≤ H`.
4. **Definition 3.1 literal-display counterexample** (`literalCounterexampleSeq`): for
   $\theta = (2^r)$, `m = 0`, `β = 1`, `p k = 1`, and bounded modulus $f(x) = x / (1 + x)$,
   `literalCounterexampleSeq` belongs to $S_\theta^1(F, \Delta^0)$ and to
   $w_p^1(\theta, f, F, \Delta^0)$, yet fails the literal display of `Definition 3.1` where `f`
   is omitted.

## Main declarations

* `IsModulusLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`,
  `modulusLacunaryDiffSpace_subset_lacunaryStatDiffSpace`: `Theorem 3.2`.
* `IsLacunaryStatDiffConvergentTo.isModulusLacunaryDiffSummableTo`,
  `lacunaryStatDiffSpace_subset_modulusLacunaryDiffSpace`: `Theorem 3.3`.
* `IsModulusLacunaryDiffSummableTo.unique_of_tendsto_pos`,
  `IsModulusLacunaryDiffSummableTo.unique_of_bounded`: `Theorem 3.4`.
* `literalCounterexampleSeq`, `literalCounterexampleSeq_mem_lacunaryStatDiffSpace`,
  `literalCounterexampleSeq_mem_modulusLacunaryDiffSpace`,
  `literalCounterexampleSeq_not_mem_literalVarExpLacunaryDiffSpace`: counterexample to the
  unrepaired literal display of `Definition 3.1`.

## Source correspondence

All anchors refer to `hfs-dam-tez1.tex` (`arXiv:1509.04529v1`) inside
`namespace Papers.arxiv_1509_04529`:
* `Theorem 3.2`: `IsModulusLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`,
  `modulusLacunaryDiffSpace_subset_lacunaryStatDiffSpace`.
* `Theorem 3.3`: `IsLacunaryStatDiffConvergentTo.isModulusLacunaryDiffSummableTo`,
  `lacunaryStatDiffSpace_subset_modulusLacunaryDiffSpace`.
* `Theorem 3.4`: `IsModulusLacunaryDiffSummableTo.unique_of_tendsto_pos`,
  `IsModulusLacunaryDiffSummableTo.unique_of_bounded`.
* `Definition 3.1` literal-display counterexample: `literalCounterexampleSeq`,
  `literalCounterexampleSeq_mem_lacunaryStatDiffSpace`,
  `literalCounterexampleSeq_mem_modulusLacunaryDiffSpace`,
  `literalCounterexampleSeq_not_mem_literalVarExpLacunaryDiffSpace`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the literal-display counterexample formalized by
`literalCounterexampleSeq_not_mem_literalVarExpLacunaryDiffSpace`.
-/

@[expose] public section

namespace Papers.arxiv_1509_04529

open PaperLib
open _root_.Filter PaperLib.Filter FuzzyNumber
open scoped Topology

/-! ### Theorem 3.2: $w_p^\beta(\theta, f, F, \Delta^m) \subseteq S_\theta^\gamma(F, \Delta^m)$ -/

/-- Theorem 3.2 (limit-preserving form): for `0 < β ≤ γ`, a Nakano modulus `f`, and
`0 < h ≤ p k ≤ H`, `w_p^β(θ, f, F, Δ^m)`-summability to `X₀` implies
`S_θ^γ(F, Δ^m)`-convergence to `X₀`. -/
theorem IsModulusLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo {θ : LacunaryIndexSeq}
    {f : ModulusFun} {p : ℕ → ℝ} {β γ h H : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber}
    (hβ : 0 < β) (hβγ : β ≤ γ) (hh : 0 < h) (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H)
    (hX : IsModulusLacunaryDiffSummableTo θ f p β m X X₀) :
    IsLacunaryStatDiffConvergentTo θ γ m X X₀ :=
  Filter.IsModulusLacunarySummableTo.isLacunaryStatConvergentTo hβ hβγ hh hp hX

/-- Theorem 3.2 (space-inclusion form): for `0 < β ≤ γ`, a Nakano modulus `f`, and
`0 < h ≤ p k ≤ H`, `w_p^β(θ, f, F, Δ^m) ⊆ S_θ^γ(F, Δ^m)`. -/
theorem modulusLacunaryDiffSpace_subset_lacunaryStatDiffSpace (θ : LacunaryIndexSeq)
    (f : ModulusFun) (p : ℕ → ℝ) {β γ h H : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) (hh : 0 < h)
    (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H) (m : ℕ) :
    modulusLacunaryDiffSpace θ f p β m ⊆ lacunaryStatDiffSpace θ γ m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isLacunaryStatDiffConvergentTo hβ hβγ hh hp⟩

/-! ### Theorem 3.3: $S_\theta^\beta(F, \Delta^m) \subseteq w_p^\beta(\theta, f, F, \Delta^m)$ -/

/-- Theorem 3.3 (limit-preserving form): for a bounded Nakano modulus `f` (`f t ≤ K` on `[0, ∞)`),
bounded positive exponents `0 < h ≤ p k ≤ H`, and `h_r / h_r^β → 1`, `S_θ^β(F, Δ^m)`-convergence
to `X₀` implies `w_p^β(θ, f, F, Δ^m)`-summability to `X₀`. -/
theorem IsLacunaryStatDiffConvergentTo.isModulusLacunaryDiffSummableTo {θ : LacunaryIndexSeq}
    {f : ModulusFun} {p : ℕ → ℝ} {β h H K : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber}
    (hh : 0 < h) (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H) (hf : ∀ t : ℝ, 0 ≤ t → f t ≤ K)
    (hθ : Filter.Tendsto (fun r ↦ (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β)
      Filter.atTop (𝓝 1))
    (hX : IsLacunaryStatDiffConvergentTo θ β m X X₀) :
    IsModulusLacunaryDiffSummableTo θ f p β m X X₀ :=
  Filter.IsLacunaryStatConvergentTo.isModulusLacunarySummableTo hh hp hf hθ hX

/-- Theorem 3.3 (space-inclusion form): for a bounded Nakano modulus `f`,
`0 < h ≤ p k ≤ H`, and `h_r / h_r^β → 1`,
`S_θ^β(F, Δ^m) ⊆ w_p^β(θ, f, F, Δ^m)`. -/
theorem lacunaryStatDiffSpace_subset_modulusLacunaryDiffSpace (θ : LacunaryIndexSeq)
    (f : ModulusFun) (p : ℕ → ℝ) {β h H K : ℝ} (hh : 0 < h)
    (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H) (hf : ∀ t : ℝ, 0 ≤ t → f t ≤ K)
    (hθ : Filter.Tendsto (fun r ↦ (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β)
      Filter.atTop (𝓝 1))
    (m : ℕ) :
    lacunaryStatDiffSpace θ β m ⊆ modulusLacunaryDiffSpace θ f p β m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isModulusLacunaryDiffSummableTo hh hp hf hθ⟩

/-! ### Theorem 3.4: Uniqueness of $w_p^\beta(\theta, f, F, \Delta^m)$-limits -/

/-- Theorem 3.4 (convergent positive exponent sequence): if `0 < β ≤ 1`, `p k > 0` for all `k`,
and `p k → s > 0`, then the `w_p^β(θ, f, F, Δ^m)`-limit is unique. -/
theorem IsModulusLacunaryDiffSummableTo.unique_of_tendsto_pos {θ : LacunaryIndexSeq}
    {f : ModulusFun} {p : ℕ → ℝ} {β s : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ X₁ : FuzzyNumber}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp_pos : ∀ k : ℕ, 0 < p k)
    (hp_lim : Filter.Tendsto p Filter.atTop (𝓝 s)) (hs : 0 < s)
    (h₀ : IsModulusLacunaryDiffSummableTo θ f p β m X X₀)
    (h₁ : IsModulusLacunaryDiffSummableTo θ f p β m X X₁) :
    X₀ = X₁ :=
  Filter.IsModulusLacunarySummableTo.unique_of_tendsto_pos hβ0 hβ1 hp_pos hp_lim hs h₀ h₁

/-- Theorem 3.4 (bounded positive exponent sequence): if `0 < β ≤ 1` and `0 < h ≤ p k ≤ H`, then
the `w_p^β(θ, f, F, Δ^m)`-limit is unique. -/
theorem IsModulusLacunaryDiffSummableTo.unique_of_bounded {θ : LacunaryIndexSeq}
    {f : ModulusFun} {p : ℕ → ℝ} {β h H : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ X₁ : FuzzyNumber}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hh : 0 < h) (hp : ∀ k : ℕ, h ≤ p k ∧ p k ≤ H)
    (h₀ : IsModulusLacunaryDiffSummableTo θ f p β m X X₀)
    (h₁ : IsModulusLacunaryDiffSummableTo θ f p β m X X₁) :
    X₀ = X₁ :=
  Filter.IsModulusLacunarySummableTo.unique_of_bounded hβ0 hβ1 hh hp h₀ h₁

/-! ### Definition 3.1 Literal-Display Counterexample -/

/-- Counterexample sequence of fuzzy numbers: `X k = crisp (k : ℝ)` when `k = 2^r` (`r ≥ 1`) and
`X k = 0` otherwise. -/
noncomputable def literalCounterexampleSeq (k : ℕ) : FuzzyNumber := by
  classical
  exact if ∃ r : ℕ, 1 ≤ r ∧ k = 2 ^ r then crisp (k : ℝ) else 0

private lemma literalCounterexampleSeq_dyadic {r : ℕ} (hr : 1 ≤ r) :
    literalCounterexampleSeq (LacunaryIndexSeq.dyadic r) = crisp ((2 ^ r : ℕ) : ℝ) := by
  classical
  have hdy : LacunaryIndexSeq.dyadic r = 2 ^ r := LacunaryIndexSeq.dyadic_apply_pos hr
  dsimp only [literalCounterexampleSeq]
  rw [hdy, ite_eq_left]
  exact ⟨r, hr, rfl⟩

private lemma literalCounterexampleSeq_eq_zero_of_ne_pow {k : ℕ}
    (hk : ¬ ∃ r : ℕ, 1 ≤ r ∧ k = 2 ^ r) :
    literalCounterexampleSeq k = 0 := by
  classical
  dsimp only [literalCounterexampleSeq]
  rw [ite_eq_right]
  intro hex
  exact (hk hex).elim

/-- `literalCounterexampleSeq` belongs to `S_{2^r}^1(F, Δ^0)` with limit `0`. -/
theorem literalCounterexampleSeq_mem_lacunaryStatDiffSpace :
    literalCounterexampleSeq ∈ lacunaryStatDiffSpace LacunaryIndexSeq.dyadic 1 0 := by
  refine ⟨0, ?_⟩
  rw [isLacunaryStatDiffConvergentTo_iff, Filter.isLacunaryStatConvergentTo_iff]
  intro ε hε
  have hlim : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ (1 : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun r : ℕ ↦ (LacunaryIndexSeq.dyadic.blockLen r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp LacunaryIndexSeq.dyadic.tendsto_blockLen_real
    refine hinv.congr fun r ↦ ?_
    rw [Real.rpow_one, one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  classical
  have hsub :
      (LacunaryIndexSeq.dyadic.block r).filter
        (· ∈ {k : ℕ | ε ≤ dist (Function.iterSeqDiff 0 literalCounterexampleSeq k) 0}) ⊆
      {LacunaryIndexSeq.dyadic r} := by
    intro k hk
    rw [Finset.mem_singleton]
    obtain ⟨hkblk, hkε⟩ := Finset.mem_filter.mp hk
    rw [LacunaryIndexSeq.dyadic.mem_block_iff hr] at hkblk
    by_contra hne
    have hnotpow : ¬ ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s := by
      rintro ⟨s, hs1, rfl⟩
      have hdyr : LacunaryIndexSeq.dyadic r = 2 ^ r := LacunaryIndexSeq.dyadic_apply_pos hr
      have hs_lt_r : s < r := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        (lt_of_le_of_ne (hkblk.2.trans_eq hdyr) fun hEq ↦ hne (hEq.trans hdyr.symm))
      have hle_prev : 2 ^ s ≤ LacunaryIndexSeq.dyadic (r - 1) := by
        rcases eq_or_lt_of_le (show 1 ≤ r - 1 by omega) with hr1 | hr1
        · have hs_eq : s = 1 := by omega
          subst hs_eq
          have hr_eq : r - 1 = 1 := by omega
          rw [hr_eq, LacunaryIndexSeq.dyadic_apply_pos zero_lt_one]
        · rw [LacunaryIndexSeq.dyadic_apply_pos (by omega : 0 < r - 1)]
          exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Set.mem_ofPred_eq, Function.iterSeqDiff_zero,
      literalCounterexampleSeq_eq_zero_of_ne_pow hnotpow, dist_self] at hkε
    linarith
  have hcard :
      Filter.lacunaryCount LacunaryIndexSeq.dyadic
        {k : ℕ | ε ≤ dist (Function.iterSeqDiff 0 literalCounterexampleSeq k) 0} r ≤ 1 := by
    rw [Filter.lacunaryCount_eq_card_filter]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- By Theorem 3.3 with the bounded modulus `ModulusFun.bddRational` (`f x = x / (1 + x) ≤ 1`),
`literalCounterexampleSeq` belongs to `w_1^1((2^r), f, F, Δ^0)`. -/
theorem literalCounterexampleSeq_mem_modulusLacunaryDiffSpace :
    literalCounterexampleSeq ∈
      modulusLacunaryDiffSpace LacunaryIndexSeq.dyadic ModulusFun.bddRational (fun _ ↦ 1) 1 0 :=
  lacunaryStatDiffSpace_subset_modulusLacunaryDiffSpace LacunaryIndexSeq.dyadic
    ModulusFun.bddRational (fun _ ↦ 1) (h := 1) (H := 1) (K := 1) zero_lt_one
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun x _ ↦ ModulusFun.bddRational_le_one x)
    (tendsto_const_nhds.congr' <|
      (eventually_ge_atTop 1).mono fun r hr ↦ by
        dsimp only
        have hlen : (0 : ℝ) < (LacunaryIndexSeq.dyadic.blockLen r : ℝ) :=
          Nat.cast_pos.mpr (LacunaryIndexSeq.dyadic.blockLen_pos hr)
        rw [Real.rpow_one, div_self hlen.ne'])
    0 literalCounterexampleSeq_mem_lacunaryStatDiffSpace

/-- However, `literalCounterexampleSeq` does NOT belong to the literal `f`-omitted space printed
in `Definition 3.1` (`p k = 1`, `β = 1`, `m = 0`), refuting `Theorem 3.3` under that display. -/
theorem literalCounterexampleSeq_not_mem_literalVarExpLacunaryDiffSpace :
    literalCounterexampleSeq ∉
      literalVarExpLacunaryDiffSpace LacunaryIndexSeq.dyadic (fun _ ↦ 1) 1 0 := by
  rintro ⟨X₀, hX₀⟩
  rw [isLiteralVarExpLacunaryDiffSummableTo_iff] at hX₀
  have hlower :
      Tendsto (fun r : ℕ ↦ (2 : ℝ) - dist (0 : FuzzyNumber) X₀ / ((2 ^ (r - 1) : ℕ) : ℝ))
        atTop (𝓝 2) := by
    have hpow_top : Tendsto (fun r : ℕ ↦ ((2 ^ (r - 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat 1))
    have hzero : Tendsto (fun r : ℕ ↦ dist (0 : FuzzyNumber) X₀ / ((2 ^ (r - 1) : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow_top
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hle : ∀ᶠ r in atTop,
      (2 : ℝ) - dist (0 : FuzzyNumber) X₀ / ((2 ^ (r - 1) : ℕ) : ℝ) ≤
        (∑ k ∈ LacunaryIndexSeq.dyadic.block r,
          dist (Function.iterSeqDiff 0 literalCounterexampleSeq k) X₀ ^ (1 : ℝ)) /
            (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hr1 : 1 ≤ r := by omega
    have hmem : LacunaryIndexSeq.dyadic r ∈ LacunaryIndexSeq.dyadic.block r := by
      rw [LacunaryIndexSeq.dyadic.mem_block_iff hr1]
      exact ⟨LacunaryIndexSeq.dyadic.lt_succ (r - 1) |>.trans_eq (by congr 1; omega), le_rfl⟩
    have hterm :
        dist (Function.iterSeqDiff 0 literalCounterexampleSeq (LacunaryIndexSeq.dyadic r)) X₀ ^
            (1 : ℝ) ≤
          ∑ k ∈ LacunaryIndexSeq.dyadic.block r,
            dist (Function.iterSeqDiff 0 literalCounterexampleSeq k) X₀ ^ (1 : ℝ) :=
      Finset.single_le_sum
        (fun k _ ↦ Real.rpow_nonneg dist_nonneg (1 : ℝ)) hmem
    have hdist_dy :
        ((2 ^ r : ℕ) : ℝ) - dist (0 : FuzzyNumber) X₀ ≤
          dist (Function.iterSeqDiff 0 literalCounterexampleSeq (LacunaryIndexSeq.dyadic r))
            X₀ := by
      rw [Function.iterSeqDiff_zero, literalCounterexampleSeq_dyadic hr1]
      have hcrisp : dist (crisp ((2 ^ r : ℕ) : ℝ)) (0 : FuzzyNumber) = ((2 ^ r : ℕ) : ℝ) := by
        rw [← crisp_zero, dist_crisp, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      have htri := dist_triangle (crisp ((2 ^ r : ℕ) : ℝ)) X₀ (0 : FuzzyNumber)
      rw [dist_comm X₀ 0] at htri
      linarith
    have hlen_eq :
        (LacunaryIndexSeq.dyadic.blockLen r : ℝ) = ((2 ^ (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast LacunaryIndexSeq.blockLen_dyadic_of_two_le hr
    have hlen_pos : (0 : ℝ) < ((2 ^ (r - 1) : ℕ) : ℝ) := by positivity
    simp only [Real.rpow_one] at hterm ⊢
    rw [hlen_eq]
    calc (2 : ℝ) - dist (0 : FuzzyNumber) X₀ / ((2 ^ (r - 1) : ℕ) : ℝ)
        = (((2 ^ r : ℕ) : ℝ) - dist (0 : FuzzyNumber) X₀) / ((2 ^ (r - 1) : ℕ) : ℝ) := by
            have hpow2 : ((2 ^ r : ℕ) : ℝ) = 2 * ((2 ^ (r - 1) : ℕ) : ℝ) := by
              push_cast
              rw [← pow_succ', show r - 1 + 1 = r by omega]
            rw [hpow2, sub_div, mul_div_cancel_right₀ _ hlen_pos.ne']
      _ ≤ dist (Function.iterSeqDiff 0 literalCounterexampleSeq (LacunaryIndexSeq.dyadic r)) X₀ /
            ((2 ^ (r - 1) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hdist_dy hlen_pos.le
      _ ≤ (∑ k ∈ LacunaryIndexSeq.dyadic.block r,
              dist (Function.iterSeqDiff 0 literalCounterexampleSeq k) X₀) /
            ((2 ^ (r - 1) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hterm hlen_pos.le
  have hge2 : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlower hX₀ hle
  norm_num at hge2

end Papers.arxiv_1509_04529
