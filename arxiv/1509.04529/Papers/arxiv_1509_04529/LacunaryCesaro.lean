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
# Lacunary–Cesàro and Statistical Comparison Criteria for Fuzzy Difference Sequences

This module formalizes Theorems 2.9, 2.10, 2.11, 2.14, and 2.15 from Section 2 of Hıfsı Altınok
and Damla Yağdıran, *Lacunary statistical convergence of order $\beta$ in difference sequences of
fuzzy numbers* (`arXiv:1509.04529v1`, dated `2015-09-15`), comparing ordinary order-`β`
statistical and strong `(p, β)`-Cesàro difference spaces with their lacunary counterparts:

1. **Theorem 2.9** (`IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo`,
   `orderStatDiffSpace_subset_lacunaryStatDiffSpace`): if $\liminf_r q_r > 1$, then
   $S^\beta(F, \Delta^m) \subseteq S_\theta^\beta(F, \Delta^m)$ with limit preservation.
2. **Theorem 2.10** (`IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo_of_one`,
   `statDiffSpace_subset_lacunaryStatDiffSpace`): if $\liminf_r h_r^\beta / k_r > 0$, then
   $S(F, \Delta^m) \subseteq S_\theta^\beta(F, \Delta^m)$ with limit preservation.
3. **Theorem 2.11** (`IsLacunaryStatDiffConvergentTo.isOrderStatDiffConvergentTo_one`,
   `lacunaryStatDiffSpace_subset_statDiffSpace`): if $\limsup_r q_r < \infty$ and
   $0 < \beta \le 1$, then $S_\theta^\beta(F, \Delta^m) \subseteq S(F, \Delta^m)$ with limit
   preservation.
4. **Theorem 2.14** (`IsStrongCesaroDiffSummableTo.isStrongLacunaryDiffSummableTo`,
   `strongCesaroDiffSpace_subset_strongLacunaryDiffSpace`): if $\liminf_r q_r > 1$, then
   $w_p^\beta(F, \Delta^m) \subseteq N_\theta^\beta(p, F, \Delta^m)$ with limit preservation.
5. **Theorem 2.15** (`IsStrongLacunaryDiffSummableTo.isStrongCesaroDiffSummableTo`,
   `strongLacunaryDiffSpace_one_subset_strongCesaroDiffSpace`): if
   $\limsup_r k_r / k_{r-1}^\beta < \infty$ and $0 < \beta \le 1$, then
   $N_\theta(p, F, \Delta^m) \subseteq w_p^\beta(F, \Delta^m)$ with limit preservation.

## Main declarations

* `IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo`,
  `orderStatDiffSpace_subset_lacunaryStatDiffSpace`: `Theorem 2.9`.
* `IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo_of_one`,
  `statDiffSpace_subset_lacunaryStatDiffSpace`: `Theorem 2.10`.
* `IsLacunaryStatDiffConvergentTo.isOrderStatDiffConvergentTo_one`,
  `lacunaryStatDiffSpace_subset_statDiffSpace`: `Theorem 2.11`.
* `IsStrongCesaroDiffSummableTo.isStrongLacunaryDiffSummableTo`,
  `strongCesaroDiffSpace_subset_strongLacunaryDiffSpace`: `Theorem 2.14`.
* `IsStrongLacunaryDiffSummableTo.isStrongCesaroDiffSummableTo`,
  `strongLacunaryDiffSpace_one_subset_strongCesaroDiffSpace`: `Theorem 2.15`.

## Source correspondence

All anchors refer to `hfs-dam-tez1.tex` (`arXiv:1509.04529v1`) inside
`namespace Papers.arxiv_1509_04529`:
* `Theorem 2.9`: `IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo`,
  `orderStatDiffSpace_subset_lacunaryStatDiffSpace`.
* `Theorem 2.10`: `IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo_of_one`,
  `statDiffSpace_subset_lacunaryStatDiffSpace`.
* `Theorem 2.11`: `IsLacunaryStatDiffConvergentTo.isOrderStatDiffConvergentTo_one`,
  `lacunaryStatDiffSpace_subset_statDiffSpace`.
* `Theorem 2.14`: `IsStrongCesaroDiffSummableTo.isStrongLacunaryDiffSummableTo`,
  `strongCesaroDiffSpace_subset_strongLacunaryDiffSpace`.
* `Theorem 2.15`: `IsStrongLacunaryDiffSummableTo.isStrongCesaroDiffSummableTo`,
  `strongLacunaryDiffSpace_one_subset_strongCesaroDiffSpace`.
-/

@[expose] public section

namespace Papers.arxiv_1509_04529

open PaperLib
open _root_.Filter PaperLib.Filter FuzzyNumber
open scoped Topology

/-! ### Theorem 2.9: $S^\beta(F, \Delta^m) \subseteq S_\theta^\beta(F, \Delta^m)$ -/

/-- Theorem 2.9 (limit-preserving form): if `0 < β` and `liminf_r q_r > 1`, then
`S^β(F, Δ^m)`-convergence to `X₀` implies `S_θ^β(F, Δ^m)`-convergence to `X₀`. -/
theorem IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo {θ : LacunaryIndexSeq}
    {β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ : 0 < β)
    (hlim : (1 : EReal) < Filter.liminf (fun r ↦ (θ.ratio r : EReal)) Filter.atTop)
    (hX : IsOrderStatDiffConvergentTo β m X X₀) :
    IsLacunaryStatDiffConvergentTo θ β m X X₀ :=
  Filter.IsOrderStatisticallyConvergentTo.isLacunaryStatConvergentTo hβ hlim hX

/-- Theorem 2.9 (space-inclusion form): if `0 < β` and `liminf_r q_r > 1`, then
`S^β(F, Δ^m) ⊆ S_θ^β(F, Δ^m)`. -/
theorem orderStatDiffSpace_subset_lacunaryStatDiffSpace (θ : LacunaryIndexSeq) {β : ℝ}
    (hβ : 0 < β) (hlim : (1 : EReal) < Filter.liminf (fun r ↦ (θ.ratio r : EReal)) Filter.atTop)
    (m : ℕ) :
    orderStatDiffSpace β m ⊆ lacunaryStatDiffSpace θ β m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isLacunaryStatDiffConvergentTo hβ hlim⟩

/-! ### Theorem 2.10: $S(F, \Delta^m) \subseteq S_\theta^\beta(F, \Delta^m)$ -/

/-- Theorem 2.10 (limit-preserving form): if `0 < β` and `liminf_r h_r^β / θ r > 0`, then
`S(F, Δ^m)`-convergence to `X₀` implies `S_θ^β(F, Δ^m)`-convergence to `X₀`. -/
theorem IsOrderStatDiffConvergentTo.isLacunaryStatDiffConvergentTo_of_one {θ : LacunaryIndexSeq}
    {β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ : 0 < β)
    (hlim : (0 : EReal) <
      Filter.liminf (fun r ↦ (((θ.blockLen r : ℝ) ^ β / (θ r : ℝ) : ℝ) : EReal)) Filter.atTop)
    (hX : IsOrderStatDiffConvergentTo 1 m X X₀) :
    IsLacunaryStatDiffConvergentTo θ β m X X₀ :=
  Filter.IsOrderStatisticallyConvergentTo.isLacunaryStatConvergentTo_of_one hβ hlim hX

/-- Theorem 2.10 (space-inclusion form): if `0 < β` and `liminf_r h_r^β / θ r > 0`, then
`S(F, Δ^m) ⊆ S_θ^β(F, Δ^m)`. -/
theorem statDiffSpace_subset_lacunaryStatDiffSpace (θ : LacunaryIndexSeq) {β : ℝ} (hβ : 0 < β)
    (hlim : (0 : EReal) <
      Filter.liminf (fun r ↦ (((θ.blockLen r : ℝ) ^ β / (θ r : ℝ) : ℝ) : EReal)) Filter.atTop)
    (m : ℕ) :
    statDiffSpace m ⊆ lacunaryStatDiffSpace θ β m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isLacunaryStatDiffConvergentTo_of_one hβ hlim⟩

/-! ### Theorem 2.11: $S_\theta^\beta(F, \Delta^m) \subseteq S(F, \Delta^m)$ -/

/-- Theorem 2.11 (limit-preserving form): if `0 < β ≤ 1` and `limsup_r q_r < ⊤`, then
`S_θ^β(F, Δ^m)`-convergence to `X₀` implies `S(F, Δ^m)`-convergence to `X₀`. -/
theorem IsLacunaryStatDiffConvergentTo.isOrderStatDiffConvergentTo_one {θ : LacunaryIndexSeq}
    {β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim : Filter.limsup (fun r ↦ (θ.ratio r : EReal)) Filter.atTop < ⊤)
    (hX : IsLacunaryStatDiffConvergentTo θ β m X X₀) :
    IsOrderStatDiffConvergentTo 1 m X X₀ :=
  Filter.IsLacunaryStatConvergentTo.isOrderStatisticallyConvergentTo_one hβ0 hβ1 hlim hX

/-- Theorem 2.11 (space-inclusion form): if `0 < β ≤ 1` and `limsup_r q_r < ⊤`, then
`S_θ^β(F, Δ^m) ⊆ S(F, Δ^m)`. -/
theorem lacunaryStatDiffSpace_subset_statDiffSpace (θ : LacunaryIndexSeq) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim : Filter.limsup (fun r ↦ (θ.ratio r : EReal)) Filter.atTop < ⊤) (m : ℕ) :
    lacunaryStatDiffSpace θ β m ⊆ statDiffSpace m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isOrderStatDiffConvergentTo_one hβ0 hβ1 hlim⟩

/-! ### Theorem 2.14: $w_p^\beta(F, \Delta^m) \subseteq N_\theta^\beta(p, F, \Delta^m)$ -/

/-- Theorem 2.14 (limit-preserving form): if `0 < β` and `liminf_r q_r > 1`, then
`w_p^β(F, Δ^m)`-summability to `X₀` implies `N_θ^β(p, F, Δ^m)`-summability to `X₀`. -/
theorem IsStrongCesaroDiffSummableTo.isStrongLacunaryDiffSummableTo {θ : LacunaryIndexSeq}
    {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ : 0 < β)
    (hlim : (1 : EReal) < Filter.liminf (fun r ↦ (θ.ratio r : EReal)) Filter.atTop)
    (hX : IsStrongCesaroDiffSummableTo p β m X X₀) :
    IsStrongLacunaryDiffSummableTo θ p β m X X₀ :=
  Filter.IsStrongCesaroSummableTo.isStrongLacunarySummableTo hβ hlim hX

/-- Theorem 2.14 (space-inclusion form): if `0 < β` and `liminf_r q_r > 1`, then
`w_p^β(F, Δ^m) ⊆ N_θ^β(p, F, Δ^m)`. -/
theorem strongCesaroDiffSpace_subset_strongLacunaryDiffSpace (θ : LacunaryIndexSeq) (p : ℝ)
    {β : ℝ} (hβ : 0 < β)
    (hlim : (1 : EReal) < Filter.liminf (fun r ↦ (θ.ratio r : EReal)) Filter.atTop) (m : ℕ) :
    strongCesaroDiffSpace p β m ⊆ strongLacunaryDiffSpace θ p β m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isStrongLacunaryDiffSummableTo hβ hlim⟩

/-! ### Theorem 2.15: $N_\theta(p, F, \Delta^m) \subseteq w_p^\beta(F, \Delta^m)$ -/

/-- Theorem 2.15 (limit-preserving form): if `0 < β ≤ 1` and
`limsup_r (θ r / θ (r - 1) ^ β) < ⊤`, then `N_θ(p, F, Δ^m)`-summability to `X₀` implies
`w_p^β(F, Δ^m)`-summability to `X₀`. -/
theorem IsStrongLacunaryDiffSummableTo.isStrongCesaroDiffSummableTo {θ : LacunaryIndexSeq}
    {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim :
      Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal)) Filter.atTop < ⊤)
    (hX : IsStrongLacunaryDiffSummableTo θ p 1 m X X₀) :
    IsStrongCesaroDiffSummableTo p β m X X₀ :=
  Filter.IsStrongLacunarySummableTo.isStrongCesaroSummableTo hβ0 hβ1 hlim hX

/-- Theorem 2.15 (space-inclusion form): if `0 < β ≤ 1` and
`limsup_r (θ r / θ (r - 1) ^ β) < ⊤`, then `N_θ(p, F, Δ^m) ⊆ w_p^β(F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_one_subset_strongCesaroDiffSpace (θ : LacunaryIndexSeq) (p : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim :
      Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal)) Filter.atTop < ⊤)
    (m : ℕ) :
    strongLacunaryDiffSpace θ p 1 m ⊆ strongCesaroDiffSpace p β m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isStrongCesaroDiffSummableTo hβ0 hβ1 hlim⟩

end Papers.arxiv_1509_04529
