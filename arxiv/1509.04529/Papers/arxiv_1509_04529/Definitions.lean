module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hıfsı Altınok and Damla Yağdıran, "Lacunary statistical convergence of order β in difference
sequences of fuzzy numbers", arXiv:1509.04529 (v1), https://arxiv.org/abs/1509.04529. Original
paper copyright (c) 2015 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Calculus.FuzzyNumber.Metric
public import PaperLib.Analysis.SequenceSpace.LacunaryStatistical.Inclusions

/-!
# Difference-Sequence Convergence Spaces of Fuzzy Numbers and Algebraic Properties

This module formalizes the foundational definitions, order-density comparison, linearity, and
basic inclusion corollaries from Sections 1–3 of Hıfsı Altınok and Damla Yağdıran, *Lacunary
statistical convergence of order $\beta$ in difference sequences of fuzzy numbers*
(`arXiv:1509.04529v1`, dated `2015-09-15`), all inside `namespace Papers.arxiv_1509_04529`:

1. **Difference-sequence convergence spaces** (`Definition 2.1`, `Definition 2.4`,
   `Definition 3.1`): $S^\beta(F, \Delta^m)$, $S(F, \Delta^m)$, $S_\theta^\beta(F, \Delta^m)$,
   $N_\theta^\beta(p, F, \Delta^m)$, $w_p^\beta(F, \Delta^m)$, $w_{p,0}^\beta(F, \Delta^m)$,
   and $w_p^\beta(\theta, f, F, \Delta^m)$, together with the dyadic specializations
   $S_{2^r}^\beta(F, \Delta^m) = S^\beta(F, \Delta^m)$ and
   $N_{2^r}^\beta(p, F, \Delta^m) = w_p^\beta(F, \Delta^m)$ for `0 < β ≤ 1`.
2. **Upper $\theta$-density of order $\beta$ (`Lemma 2.2`)**: monotonicity of
   `lacunaryOrderUpperDensity` in $\beta$, pointwise density ratio inequality, and preservation
   under ordinary limits.
3. **Linearity and limit uniqueness (`Theorem 2.3`)**: real scalar homogeneity and additivity of
   $S_\theta^\beta(F, \Delta^m)$-limits (noting that `FuzzyNumber` carries real scalar scaling
   `ℝ`, whereas the preprint prints $c \in \mathbb{C}$) together with limit uniqueness for
   `0 < β ≤ 1`.
4. **Basic corollaries (`Corollary 2.6`, `Corollary 2.8`, `Corollary 2.13`, `Theorem 2.16`)**:
   order-$1$ coarsening, strong-to-statistical corollaries, and common-limit agreement under
   $\limsup_r \theta_r / \theta_{r-1}^\beta < \infty$.

## Main declarations

* `lacunaryOrderUpperDensity`, `lacunaryOrderUpperDensity_def`,
  `lacunaryOrderUpperDensity_antitone`, `lacunary_limit_le_of_le`: `Lemma 2.2` and upper
  $\theta$-density order monotonicity.
* `IsOrderStatDiffConvergentTo`, `orderStatDiffSpace`, `statDiffSpace`,
  `IsLacunaryStatDiffConvergentTo`, `lacunaryStatDiffSpace`, `lacunaryStatDiffSpace_dyadic_eq`,
  `lacunaryStatDiffSpace_dyadic_one_eq`: `Definition 2.1`.
* `IsStrongLacunaryDiffSummableTo`, `strongLacunaryDiffSpace`, `IsStrongCesaroDiffSummableTo`,
  `strongCesaroDiffSpace`, `strongCesaroZeroDiffSpace`, `strongLacunaryDiffSpace_dyadic_eq`:
  `Definition 2.4`.
* `IsModulusLacunaryDiffSummableTo`, `modulusLacunaryDiffSpace`,
  `IsLiteralVarExpLacunaryDiffSummableTo`, `literalVarExpLacunaryDiffSpace`,
  `modulusLacunaryDiffSpace_id_const_one`: `Definition 3.1` (intended modulus form and literal
  modulus-omitted form).
* `IsLacunaryStatDiffConvergentTo.unique`, `IsLacunaryStatDiffConvergentTo.smul`,
  `IsLacunaryStatDiffConvergentTo.add`: `Theorem 2.3`.
* `IsLacunaryStatDiffConvergentTo.order_one`, `lacunaryStatDiffSpace_subset_one`:
  post-`Lemma 2.2` corollary and `Corollary 2.6`.
* `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_self`,
  `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_one`,
  `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_self`,
  `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_one`: `Corollary 2.8`.
* `strongLacunaryDiffSpace_eq_of_eq`, `strongLacunaryDiffSpace_subset_one`: `Corollary 2.13`.
* `eq_of_isStrongCesaroDiffSummableTo_of_isStrongLacunaryDiffSummableTo`,
  `eq_of_isStrongCesaroDiffSummableTo_of_isStrongLacunaryDiffSummableTo_exponent`: `Theorem 2.16`.

## Source correspondence

All anchors refer to `hfs-dam-tez1.tex` (`arXiv:1509.04529v1`) inside
`namespace Papers.arxiv_1509_04529`:
* Section 1 (`L(\mathbb{R})`, $S^\beta(F)$, $\Delta^m$): `FuzzyNumber`,
  `IsOrderStatDiffConvergentTo`, `Function.iterSeqDiff`.
* `Definition 2.1`: `IsLacunaryStatDiffConvergentTo`, `lacunaryStatDiffSpace`,
  `orderStatDiffSpace`, `statDiffSpace`, `lacunaryStatDiffSpace_dyadic_eq`,
  `lacunaryStatDiffSpace_dyadic_one_eq`.
* `Lemma 2.2`: `lacunaryOrderUpperDensity`, `lacunaryOrderUpperDensity_antitone`,
  `lacunary_limit_le_of_le`.
* Post-`Lemma 2.2` corollary and `Corollary 2.6`: `IsLacunaryStatDiffConvergentTo.order_one`,
  `lacunaryStatDiffSpace_subset_one`.
* `Theorem 2.3`: `IsLacunaryStatDiffConvergentTo.unique`, `IsLacunaryStatDiffConvergentTo.smul`,
  `IsLacunaryStatDiffConvergentTo.add`.
* `Definition 2.4`: `IsStrongLacunaryDiffSummableTo`, `strongLacunaryDiffSpace`,
  `IsStrongCesaroDiffSummableTo`, `strongCesaroDiffSpace`, `strongCesaroZeroDiffSpace`,
  `strongLacunaryDiffSpace_dyadic_eq`.
* `Corollary 2.8`: `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_self`,
  `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_one`,
  `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_self`,
  `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_one`.
* `Corollary 2.13`: `strongLacunaryDiffSpace_eq_of_eq`, `strongLacunaryDiffSpace_subset_one`.
* `Theorem 2.16`: `eq_of_isStrongCesaroDiffSummableTo_of_isStrongLacunaryDiffSummableTo`.
* `Definition 3.1`: `IsModulusLacunaryDiffSummableTo`, `modulusLacunaryDiffSpace`,
  `IsLiteralVarExpLacunaryDiffSummableTo`, `literalVarExpLacunaryDiffSpace`,
  `modulusLacunaryDiffSpace_id_const_one`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for `Definition 3.1` (the omitted modulus function `f`
in the display for $w_p^\beta(\theta, f, F, \Delta^m)$) and `Theorem 2.3(i)` (real scalar
multiplication `c : ℝ` on `FuzzyNumber` in place of $c \in \mathbb{C}$).
-/

@[expose] public section

namespace Papers.arxiv_1509_04529

open PaperLib
open _root_.Filter PaperLib.Filter FuzzyNumber
open scoped Topology

/-! ### Lemma 2.2: Lacunary $\theta$-density of order $\beta$ -/

/-- Upper lacunary $\theta$-density of order `β` of a set `K ⊆ ℕ`, defined in `EReal` as
`limsup_{r → ∞} |K ∩ θ.block r| / (θ.blockLen r) ^ β`. -/
noncomputable def lacunaryOrderUpperDensity (θ : LacunaryIndexSeq) (β : ℝ) (K : Set ℕ) : EReal :=
  Filter.limsup
    (fun r : ℕ ↦ (((lacunaryCount θ K r : ℝ) / (θ.blockLen r : ℝ) ^ β : ℝ) : EReal))
    Filter.atTop

/-- Definitional unfolding of `lacunaryOrderUpperDensity`. -/
lemma lacunaryOrderUpperDensity_def (θ : LacunaryIndexSeq) (β : ℝ) (K : Set ℕ) :
    lacunaryOrderUpperDensity θ β K =
      Filter.limsup
        (fun r : ℕ ↦ (((lacunaryCount θ K r : ℝ) / (θ.blockLen r : ℝ) ^ β : ℝ) : EReal))
        Filter.atTop :=
  rfl

/-- Lemma 2.2 (upper density form): for `α ≤ β`, `S_θ^β(K) ≤ S_θ^α(K)`. -/
theorem lacunaryOrderUpperDensity_antitone (θ : LacunaryIndexSeq) (K : Set ℕ) {α β : ℝ}
    (hαβ : α ≤ β) :
    lacunaryOrderUpperDensity θ β K ≤ lacunaryOrderUpperDensity θ α K := by
  rw [lacunaryOrderUpperDensity_def, lacunaryOrderUpperDensity_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact EReal.coe_le_coe (lacunary_density_ratio_mono θ K hαβ hr)

/-- Lemma 2.2 (convergent limit form): if the normalized block ratios of order `α` and `β`
converge to real limits `Lα` and `Lβ` with `α ≤ β`, then `Lβ ≤ Lα`. -/
theorem lacunary_limit_le_of_le (θ : LacunaryIndexSeq) (K : Set ℕ) {α β Lα Lβ : ℝ}
    (hαβ : α ≤ β)
    (hlimα : Tendsto (fun r : ℕ ↦ (lacunaryCount θ K r : ℝ) / (θ.blockLen r : ℝ) ^ α)
      atTop (𝓝 Lα))
    (hlimβ : Tendsto (fun r : ℕ ↦ (lacunaryCount θ K r : ℝ) / (θ.blockLen r : ℝ) ^ β)
      atTop (𝓝 Lβ)) :
    Lβ ≤ Lα :=
  le_of_tendsto_of_tendsto hlimβ hlimα
    ((eventually_ge_atTop 1).mono fun _ hr ↦ lacunary_density_ratio_mono θ K hαβ hr)

/-! ### Difference-sequence convergence spaces (Definitions 2.1, 2.4, and 3.1) -/

/-- Order-`β` statistical convergence of the `m`-th difference sequence `Δ^m X` to `X₀`. -/
def IsOrderStatDiffConvergentTo (β : ℝ) (m : ℕ) (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) :
    Prop :=
  Filter.IsOrderStatisticallyConvergentTo β (Function.iterSeqDiff m X) X₀

/-- Definitional unfolding of `IsOrderStatDiffConvergentTo`. -/
lemma isOrderStatDiffConvergentTo_def (β : ℝ) (m : ℕ) (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) :
    IsOrderStatDiffConvergentTo β m X X₀ =
      Filter.IsOrderStatisticallyConvergentTo β (Function.iterSeqDiff m X) X₀ :=
  rfl

/-- Equivalence characterization for `IsOrderStatDiffConvergentTo`. -/
@[simp, grind =]
lemma isOrderStatDiffConvergentTo_iff {β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} :
    IsOrderStatDiffConvergentTo β m X X₀ ↔
      Filter.IsOrderStatisticallyConvergentTo β (Function.iterSeqDiff m X) X₀ :=
  Iff.rfl

/-- Space `S^β(F, Δ^m)` of sequences of fuzzy numbers whose `m`-th difference sequence is
order-`β` statistically convergent. -/
def orderStatDiffSpace (β : ℝ) (m : ℕ) : Set (ℕ → FuzzyNumber) :=
  {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsOrderStatDiffConvergentTo β m X X₀}

/-- Definitional unfolding of `orderStatDiffSpace`. -/
lemma orderStatDiffSpace_def (β : ℝ) (m : ℕ) :
    orderStatDiffSpace β m =
      {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsOrderStatDiffConvergentTo β m X X₀} :=
  rfl

/-- Membership characterization for `orderStatDiffSpace`. -/
@[simp, grind =]
lemma mem_orderStatDiffSpace_iff {β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} :
    X ∈ orderStatDiffSpace β m ↔ ∃ X₀ : FuzzyNumber, IsOrderStatDiffConvergentTo β m X X₀ :=
  Iff.rfl

/-- Space `S(F, Δ^m)` of sequences of fuzzy numbers whose `m`-th difference sequence is
statistically convergent (order `β = 1`). -/
def statDiffSpace (m : ℕ) : Set (ℕ → FuzzyNumber) :=
  orderStatDiffSpace 1 m

/-- Definitional unfolding of `statDiffSpace`. -/
lemma statDiffSpace_def (m : ℕ) : statDiffSpace m = orderStatDiffSpace 1 m :=
  rfl

/-- Characterization of `statDiffSpace` via classical statistical convergence
`Filter.IsStatisticallyConvergentTo`. -/
@[simp, grind =]
lemma mem_statDiffSpace_iff {m : ℕ} {X : ℕ → FuzzyNumber} :
    X ∈ statDiffSpace m ↔
      ∃ X₀ : FuzzyNumber, Filter.IsStatisticallyConvergentTo (Function.iterSeqDiff m X) X₀ := by
  simp only [statDiffSpace_def, mem_orderStatDiffSpace_iff, isOrderStatDiffConvergentTo_iff,
    Filter.isOrderStatisticallyConvergentTo_one_iff]

/-- Lacunary statistical convergence of order `β` of the `m`-th difference sequence `Δ^m X` to
`X₀`. -/
def IsLacunaryStatDiffConvergentTo (θ : LacunaryIndexSeq) (β : ℝ) (m : ℕ) (X : ℕ → FuzzyNumber)
    (X₀ : FuzzyNumber) : Prop :=
  Filter.IsLacunaryStatConvergentTo θ β (Function.iterSeqDiff m X) X₀

/-- Definitional unfolding of `IsLacunaryStatDiffConvergentTo`. -/
lemma isLacunaryStatDiffConvergentTo_def (θ : LacunaryIndexSeq) (β : ℝ) (m : ℕ)
    (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) :
    IsLacunaryStatDiffConvergentTo θ β m X X₀ =
      Filter.IsLacunaryStatConvergentTo θ β (Function.iterSeqDiff m X) X₀ :=
  rfl

/-- Equivalence characterization for `IsLacunaryStatDiffConvergentTo`. -/
@[simp, grind =]
lemma isLacunaryStatDiffConvergentTo_iff {θ : LacunaryIndexSeq} {β : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} :
    IsLacunaryStatDiffConvergentTo θ β m X X₀ ↔
      Filter.IsLacunaryStatConvergentTo θ β (Function.iterSeqDiff m X) X₀ :=
  Iff.rfl

/-- Space `S_θ^β(F, Δ^m)` of sequences of fuzzy numbers whose `m`-th difference sequence is
lacunary statistically convergent of order `β` with respect to `θ`. -/
def lacunaryStatDiffSpace (θ : LacunaryIndexSeq) (β : ℝ) (m : ℕ) : Set (ℕ → FuzzyNumber) :=
  {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsLacunaryStatDiffConvergentTo θ β m X X₀}

/-- Definitional unfolding of `lacunaryStatDiffSpace`. -/
lemma lacunaryStatDiffSpace_def (θ : LacunaryIndexSeq) (β : ℝ) (m : ℕ) :
    lacunaryStatDiffSpace θ β m =
      {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsLacunaryStatDiffConvergentTo θ β m X X₀} :=
  rfl

/-- Membership characterization for `lacunaryStatDiffSpace`. -/
@[simp, grind =]
lemma mem_lacunaryStatDiffSpace_iff {θ : LacunaryIndexSeq} {β : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} :
    X ∈ lacunaryStatDiffSpace θ β m ↔
      ∃ X₀ : FuzzyNumber, IsLacunaryStatDiffConvergentTo θ β m X X₀ :=
  Iff.rfl

/-- Definition 2.1 dyadic identification: for `0 < β ≤ 1`, `S_{2^r}^β(F, Δ^m) = S^β(F, Δ^m)`. -/
theorem lacunaryStatDiffSpace_dyadic_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (m : ℕ) :
    lacunaryStatDiffSpace LacunaryIndexSeq.dyadic β m = orderStatDiffSpace β m := by
  ext X
  simp only [mem_lacunaryStatDiffSpace_iff, mem_orderStatDiffSpace_iff,
    isLacunaryStatDiffConvergentTo_iff, isOrderStatDiffConvergentTo_iff]
  exact exists_congr fun X₀ ↦ Filter.isLacunaryStatConvergentTo_dyadic_iff hβ0 hβ1

/-- Definition 2.1 special case `β = 1`, `θ = (2^r)`: `S_{2^r}^1(F, Δ^m) = S(F, Δ^m)`. -/
theorem lacunaryStatDiffSpace_dyadic_one_eq (m : ℕ) :
    lacunaryStatDiffSpace LacunaryIndexSeq.dyadic 1 m = statDiffSpace m :=
  lacunaryStatDiffSpace_dyadic_eq zero_lt_one le_rfl m

/-- Strong `N_θ^β(p, F, Δ^m)`-summability of the `m`-th difference sequence `Δ^m X` to `X₀`. -/
def IsStrongLacunaryDiffSummableTo (θ : LacunaryIndexSeq) (p β : ℝ) (m : ℕ)
    (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) : Prop :=
  Filter.IsStrongLacunarySummableTo θ p β (Function.iterSeqDiff m X) X₀

/-- Definitional unfolding of `IsStrongLacunaryDiffSummableTo`. -/
lemma isStrongLacunaryDiffSummableTo_def (θ : LacunaryIndexSeq) (p β : ℝ) (m : ℕ)
    (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) :
    IsStrongLacunaryDiffSummableTo θ p β m X X₀ =
      Filter.IsStrongLacunarySummableTo θ p β (Function.iterSeqDiff m X) X₀ :=
  rfl

/-- Equivalence characterization for `IsStrongLacunaryDiffSummableTo`. -/
@[simp, grind =]
lemma isStrongLacunaryDiffSummableTo_iff {θ : LacunaryIndexSeq} {p β : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} :
    IsStrongLacunaryDiffSummableTo θ p β m X X₀ ↔
      Filter.IsStrongLacunarySummableTo θ p β (Function.iterSeqDiff m X) X₀ :=
  Iff.rfl

/-- Space `N_θ^β(p, F, Δ^m)` of sequences of fuzzy numbers whose `m`-th difference sequence is
strongly lacunary summable of order `β` with exponent `p`. -/
def strongLacunaryDiffSpace (θ : LacunaryIndexSeq) (p β : ℝ) (m : ℕ) : Set (ℕ → FuzzyNumber) :=
  {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsStrongLacunaryDiffSummableTo θ p β m X X₀}

/-- Definitional unfolding of `strongLacunaryDiffSpace`. -/
lemma strongLacunaryDiffSpace_def (θ : LacunaryIndexSeq) (p β : ℝ) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m =
      {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsStrongLacunaryDiffSummableTo θ p β m X X₀} :=
  rfl

/-- Membership characterization for `strongLacunaryDiffSpace`. -/
@[simp, grind =]
lemma mem_strongLacunaryDiffSpace_iff {θ : LacunaryIndexSeq} {p β : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} :
    X ∈ strongLacunaryDiffSpace θ p β m ↔
      ∃ X₀ : FuzzyNumber, IsStrongLacunaryDiffSummableTo θ p β m X X₀ :=
  Iff.rfl

/-- Strong `p`-Cesàro summability of order `β` of the `m`-th difference sequence `Δ^m X` to `X₀`. -/
def IsStrongCesaroDiffSummableTo (p β : ℝ) (m : ℕ) (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) :
    Prop :=
  Filter.IsStrongCesaroSummableTo p β (Function.iterSeqDiff m X) X₀

/-- Definitional unfolding of `IsStrongCesaroDiffSummableTo`. -/
lemma isStrongCesaroDiffSummableTo_def (p β : ℝ) (m : ℕ) (X : ℕ → FuzzyNumber)
    (X₀ : FuzzyNumber) :
    IsStrongCesaroDiffSummableTo p β m X X₀ =
      Filter.IsStrongCesaroSummableTo p β (Function.iterSeqDiff m X) X₀ :=
  rfl

/-- Equivalence characterization for `IsStrongCesaroDiffSummableTo`. -/
@[simp, grind =]
lemma isStrongCesaroDiffSummableTo_iff {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber}
    {X₀ : FuzzyNumber} :
    IsStrongCesaroDiffSummableTo p β m X X₀ ↔
      Filter.IsStrongCesaroSummableTo p β (Function.iterSeqDiff m X) X₀ :=
  Iff.rfl

/-- Space `w_p^β(F, Δ^m)` of sequences of fuzzy numbers whose `m`-th difference sequence is
strongly `p`-Cesàro summable of order `β`. -/
def strongCesaroDiffSpace (p β : ℝ) (m : ℕ) : Set (ℕ → FuzzyNumber) :=
  {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsStrongCesaroDiffSummableTo p β m X X₀}

/-- Definitional unfolding of `strongCesaroDiffSpace`. -/
lemma strongCesaroDiffSpace_def (p β : ℝ) (m : ℕ) :
    strongCesaroDiffSpace p β m =
      {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsStrongCesaroDiffSummableTo p β m X X₀} :=
  rfl

/-- Membership characterization for `strongCesaroDiffSpace`. -/
@[simp, grind =]
lemma mem_strongCesaroDiffSpace_iff {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} :
    X ∈ strongCesaroDiffSpace p β m ↔
      ∃ X₀ : FuzzyNumber, IsStrongCesaroDiffSummableTo p β m X X₀ :=
  Iff.rfl

/-- Null space `w_{p,0}^β(F, Δ^m)` of sequences of fuzzy numbers whose `m`-th difference sequence
is strongly `p`-Cesàro summable of order `β` to `0 = crisp 0`. -/
def strongCesaroZeroDiffSpace (p β : ℝ) (m : ℕ) : Set (ℕ → FuzzyNumber) :=
  {X : ℕ → FuzzyNumber | IsStrongCesaroDiffSummableTo p β m X 0}

/-- Definitional unfolding of `strongCesaroZeroDiffSpace`. -/
lemma strongCesaroZeroDiffSpace_def (p β : ℝ) (m : ℕ) :
    strongCesaroZeroDiffSpace p β m =
      {X : ℕ → FuzzyNumber | IsStrongCesaroDiffSummableTo p β m X 0} :=
  rfl

/-- Membership characterization for `strongCesaroZeroDiffSpace`. -/
@[simp, grind =]
lemma mem_strongCesaroZeroDiffSpace_iff {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} :
    X ∈ strongCesaroZeroDiffSpace p β m ↔ IsStrongCesaroDiffSummableTo p β m X 0 :=
  Iff.rfl

/-- Definition 2.4 dyadic identification: for `0 < β ≤ 1` and `0 < p`,
`N_{2^r}^β(p, F, Δ^m) = w_p^β(F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_dyadic_eq {p β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp : 0 < p)
    (m : ℕ) :
    strongLacunaryDiffSpace LacunaryIndexSeq.dyadic p β m = strongCesaroDiffSpace p β m := by
  ext X
  simp only [mem_strongLacunaryDiffSpace_iff, mem_strongCesaroDiffSpace_iff,
    isStrongLacunaryDiffSummableTo_iff, isStrongCesaroDiffSummableTo_iff]
  exact exists_congr fun X₀ ↦ Filter.isStrongLacunarySummableTo_dyadic_iff hβ0 hβ1 hp

/-- Strong `w_p^β(θ, f, F, Δ^m)`-modulus lacunary summability of `Δ^m X` to `X₀` (Definition 3.1
with the Nakano modulus function `f` applied as in Theorems 3.2–3.4). -/
def IsModulusLacunaryDiffSummableTo (θ : LacunaryIndexSeq) (f : ModulusFun) (p : ℕ → ℝ) (β : ℝ)
    (m : ℕ) (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) : Prop :=
  Filter.IsModulusLacunarySummableTo θ f p β (Function.iterSeqDiff m X) X₀

/-- Definitional unfolding of `IsModulusLacunaryDiffSummableTo`. -/
lemma isModulusLacunaryDiffSummableTo_def (θ : LacunaryIndexSeq) (f : ModulusFun) (p : ℕ → ℝ)
    (β : ℝ) (m : ℕ) (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) :
    IsModulusLacunaryDiffSummableTo θ f p β m X X₀ =
      Filter.IsModulusLacunarySummableTo θ f p β (Function.iterSeqDiff m X) X₀ :=
  rfl

/-- Equivalence characterization for `IsModulusLacunaryDiffSummableTo`. -/
@[simp, grind =]
lemma isModulusLacunaryDiffSummableTo_iff {θ : LacunaryIndexSeq} {f : ModulusFun} {p : ℕ → ℝ}
    {β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} :
    IsModulusLacunaryDiffSummableTo θ f p β m X X₀ ↔
      Filter.IsModulusLacunarySummableTo θ f p β (Function.iterSeqDiff m X) X₀ :=
  Iff.rfl

/-- Space `w_p^β(θ, f, F, Δ^m)` of sequences of fuzzy numbers whose `m`-th difference sequence is
strongly modulus lacunary summable of order `β`. -/
def modulusLacunaryDiffSpace (θ : LacunaryIndexSeq) (f : ModulusFun) (p : ℕ → ℝ) (β : ℝ)
    (m : ℕ) : Set (ℕ → FuzzyNumber) :=
  {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsModulusLacunaryDiffSummableTo θ f p β m X X₀}

/-- Definitional unfolding of `modulusLacunaryDiffSpace`. -/
lemma modulusLacunaryDiffSpace_def (θ : LacunaryIndexSeq) (f : ModulusFun) (p : ℕ → ℝ) (β : ℝ)
    (m : ℕ) :
    modulusLacunaryDiffSpace θ f p β m =
      {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsModulusLacunaryDiffSummableTo θ f p β m X X₀} :=
  rfl

/-- Membership characterization for `modulusLacunaryDiffSpace`. -/
@[simp, grind =]
lemma mem_modulusLacunaryDiffSpace_iff {θ : LacunaryIndexSeq} {f : ModulusFun} {p : ℕ → ℝ}
    {β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} :
    X ∈ modulusLacunaryDiffSpace θ f p β m ↔
      ∃ X₀ : FuzzyNumber, IsModulusLacunaryDiffSummableTo θ f p β m X X₀ :=
  Iff.rfl

/-- Literal display formula printed in Definition 3.1 (which omits the modulus function `f`),
defined in order to formalize the discrepancy with Theorem 3.3. -/
def IsLiteralVarExpLacunaryDiffSummableTo (θ : LacunaryIndexSeq) (p : ℕ → ℝ) (β : ℝ) (m : ℕ)
    (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) : Prop :=
  Tendsto
    (fun r : ℕ ↦ (∑ k ∈ θ.block r, dist (Function.iterSeqDiff m X k) X₀ ^ p k) /
      (θ.blockLen r : ℝ) ^ β)
    atTop (𝓝 0)

/-- Definitional unfolding of `IsLiteralVarExpLacunaryDiffSummableTo`. -/
lemma isLiteralVarExpLacunaryDiffSummableTo_def (θ : LacunaryIndexSeq) (p : ℕ → ℝ) (β : ℝ)
    (m : ℕ) (X : ℕ → FuzzyNumber) (X₀ : FuzzyNumber) :
    IsLiteralVarExpLacunaryDiffSummableTo θ p β m X X₀ =
      Tendsto
        (fun r : ℕ ↦ (∑ k ∈ θ.block r, dist (Function.iterSeqDiff m X k) X₀ ^ p k) /
          (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  rfl

/-- Equivalence characterization for `IsLiteralVarExpLacunaryDiffSummableTo`. -/
@[simp, grind =]
lemma isLiteralVarExpLacunaryDiffSummableTo_iff {θ : LacunaryIndexSeq} {p : ℕ → ℝ} {β : ℝ}
    {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} :
    IsLiteralVarExpLacunaryDiffSummableTo θ p β m X X₀ ↔
      Tendsto
        (fun r : ℕ ↦ (∑ k ∈ θ.block r, dist (Function.iterSeqDiff m X k) X₀ ^ p k) /
          (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  Iff.rfl

/-- Space defined by the literal Definition 3.1 display omitting `f`. -/
def literalVarExpLacunaryDiffSpace (θ : LacunaryIndexSeq) (p : ℕ → ℝ) (β : ℝ) (m : ℕ) :
    Set (ℕ → FuzzyNumber) :=
  {X : ℕ → FuzzyNumber | ∃ X₀ : FuzzyNumber, IsLiteralVarExpLacunaryDiffSummableTo θ p β m X X₀}

/-- Definitional unfolding of `literalVarExpLacunaryDiffSpace`. -/
lemma literalVarExpLacunaryDiffSpace_def (θ : LacunaryIndexSeq) (p : ℕ → ℝ) (β : ℝ) (m : ℕ) :
    literalVarExpLacunaryDiffSpace θ p β m =
      {X : ℕ → FuzzyNumber |
        ∃ X₀ : FuzzyNumber, IsLiteralVarExpLacunaryDiffSummableTo θ p β m X X₀} :=
  rfl

/-- Membership characterization for `literalVarExpLacunaryDiffSpace`. -/
@[simp, grind =]
lemma mem_literalVarExpLacunaryDiffSpace_iff {θ : LacunaryIndexSeq} {p : ℕ → ℝ} {β : ℝ}
    {m : ℕ} {X : ℕ → FuzzyNumber} :
    X ∈ literalVarExpLacunaryDiffSpace θ p β m ↔
      ∃ X₀ : FuzzyNumber, IsLiteralVarExpLacunaryDiffSummableTo θ p β m X X₀ :=
  Iff.rfl

/-- Definition 3.1 special case: when `f = ModulusFun.id` and `p k = 1` for all `k`,
`w_p^β(θ, f, F, Δ^m)` coincides with `N_θ^β(1, F, Δ^m)`. -/
theorem modulusLacunaryDiffSpace_id_const_one (θ : LacunaryIndexSeq) (β : ℝ) (m : ℕ) :
    modulusLacunaryDiffSpace θ ModulusFun.id (fun _ ↦ 1) β m =
      strongLacunaryDiffSpace θ 1 β m := by
  ext X
  simp only [mem_modulusLacunaryDiffSpace_iff, mem_strongLacunaryDiffSpace_iff,
    isModulusLacunaryDiffSummableTo_iff, isStrongLacunaryDiffSummableTo_iff,
    Filter.isModulusLacunarySummableTo_iff, Filter.isStrongLacunarySummableTo_iff,
    ModulusFun.id_apply]

/-! ### Limit uniqueness and Theorem 2.3 (linearity) -/

/-- Uniqueness of the `S_θ^β(F, Δ^m)`-limit when `0 < β ≤ 1`. -/
theorem IsLacunaryStatDiffConvergentTo.unique {θ : LacunaryIndexSeq} {β : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} {X₀ X₁ : FuzzyNumber} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (h₀ : IsLacunaryStatDiffConvergentTo θ β m X X₀)
    (h₁ : IsLacunaryStatDiffConvergentTo θ β m X X₁) :
    X₀ = X₁ :=
  Filter.IsLacunaryStatConvergentTo.unique hβ0 hβ1 h₀ h₁

/-- Theorem 2.3(i): scalar scaling linearity for `S_θ^β(F, Δ^m)` over `c : ℝ` (including `c < 0`).
-/
theorem IsLacunaryStatDiffConvergentTo.smul {θ : LacunaryIndexSeq} {β : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber}
    (hX : IsLacunaryStatDiffConvergentTo θ β m X X₀) (c : ℝ) :
    IsLacunaryStatDiffConvergentTo θ β m (fun k ↦ c • X k) (c • X₀) := by
  rw [isLacunaryStatDiffConvergentTo_iff, Filter.isLacunaryStatConvergentTo_iff] at hX ⊢
  have hdiff : Function.iterSeqDiff m (fun k ↦ c • X k) =
      fun k ↦ c • Function.iterSeqDiff m X k :=
    Function.iterSeqDiff_smul_of smul_sub m c X
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hset : {k : ℕ | ε ≤ dist (Function.iterSeqDiff m (fun k ↦ (0 : ℝ) • X k) k)
        ((0 : ℝ) • X₀)} = ∅ := by
      ext k
      rw [hdiff]
      simp [hε]
    rw [hset]
    simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hset : {k : ℕ | ε ≤ dist (Function.iterSeqDiff m (fun k ↦ c • X k) k) (c • X₀)} =
        {k : ℕ | ε / |c| ≤ dist (Function.iterSeqDiff m X k) X₀} := by
      ext k
      simp only [Set.mem_ofPred_eq, hdiff, FuzzyNumber.dist_smul]
      exact (div_le_iff₀' hc_pos).symm
    rw [hset]
    exact hX (ε / |c|) (div_pos hε hc_pos)

/-- Theorem 2.3(ii): Minkowski additivity of `S_θ^β(F, Δ^m)`-convergence. -/
theorem IsLacunaryStatDiffConvergentTo.add {θ : LacunaryIndexSeq} {β : ℝ} {m : ℕ}
    {X Y : ℕ → FuzzyNumber} {X₀ Y₀ : FuzzyNumber}
    (hX : IsLacunaryStatDiffConvergentTo θ β m X X₀)
    (hY : IsLacunaryStatDiffConvergentTo θ β m Y Y₀) :
    IsLacunaryStatDiffConvergentTo θ β m (fun k ↦ X k + Y k) (X₀ + Y₀) := by
  rw [isLacunaryStatDiffConvergentTo_iff, Filter.isLacunaryStatConvergentTo_iff] at hX hY ⊢
  have hdiff : Function.iterSeqDiff m (fun k ↦ X k + Y k) =
      fun k ↦ Function.iterSeqDiff m X k + Function.iterSeqDiff m Y k :=
    Function.iterSeqDiff_add_of add_sub_add_comm m X Y
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto (fun r : ℕ ↦
      (Filter.lacunaryCount θ {k : ℕ | ε / 2 ≤ dist (Function.iterSeqDiff m X k) X₀} r : ℝ) /
        (θ.blockLen r : ℝ) ^ β +
      (Filter.lacunaryCount θ {k : ℕ | ε / 2 ≤ dist (Function.iterSeqDiff m Y k) Y₀} r : ℝ) /
        (θ.blockLen r : ℝ) ^ β)
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) hhalf).add (hY (ε / 2) hhalf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun r ↦ ?_)
  have hsub :
      {k : ℕ | ε ≤ dist (Function.iterSeqDiff m (fun k ↦ X k + Y k) k) (X₀ + Y₀)} ⊆
        {k : ℕ | ε / 2 ≤ dist (Function.iterSeqDiff m X k) X₀} ∪
        {k : ℕ | ε / 2 ≤ dist (Function.iterSeqDiff m Y k) Y₀} := by
    intro k hk
    rw [Set.mem_ofPred_eq, hdiff] at hk
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : dist (Function.iterSeqDiff m X k + Function.iterSeqDiff m Y k) (X₀ + Y₀) < ε :=
      calc dist (Function.iterSeqDiff m X k + Function.iterSeqDiff m Y k) (X₀ + Y₀)
          ≤ dist (Function.iterSeqDiff m X k) X₀ + dist (Function.iterSeqDiff m Y k) Y₀ :=
            dist_add_add_le _ _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hnot.1 hnot.2
        _ = ε := add_halves ε
    linarith
  have hcnt :
      (Filter.lacunaryCount θ
        {k : ℕ | ε ≤ dist (Function.iterSeqDiff m (fun k ↦ X k + Y k) k) (X₀ + Y₀)} r : ℝ) ≤
      (Filter.lacunaryCount θ {k : ℕ | ε / 2 ≤ dist (Function.iterSeqDiff m X k) X₀} r : ℝ) +
      (Filter.lacunaryCount θ {k : ℕ | ε / 2 ≤ dist (Function.iterSeqDiff m Y k) Y₀} r : ℝ) := by
    exact_mod_cast
      (Filter.lacunaryCount_mono_set θ hsub r).trans (Filter.lacunaryCount_union_le θ _ _ r)
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcnt (Real.rpow_nonneg (Nat.cast_nonneg _) β)

/-! ### Basic corollaries (Post-Lemma 2.2, Corollaries 2.6, 2.8, 2.13, and Theorem 2.16) -/

/-- Post-Lemma 2.2 corollary and Corollary 2.6 (limit-preserving form): for `β ≤ 1`,
`S_θ^β(F, Δ^m)`-convergence to `X₀` implies `S_θ(F, Δ^m)`-convergence to `X₀`. -/
theorem IsLacunaryStatDiffConvergentTo.order_one {θ : LacunaryIndexSeq} {β : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ1 : β ≤ 1)
    (hX : IsLacunaryStatDiffConvergentTo θ β m X X₀) :
    IsLacunaryStatDiffConvergentTo θ 1 m X X₀ := by
  rw [isLacunaryStatDiffConvergentTo_iff, Filter.isLacunaryStatConvergentTo_iff] at hX ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX ε hε)
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun r hr ↦ Filter.lacunary_density_ratio_mono θ _ hβ1 hr)

/-- Post-Lemma 2.2 corollary and Corollary 2.6 (space-inclusion form): for `β ≤ 1`,
`S_θ^β(F, Δ^m) ⊆ S_θ(F, Δ^m)`. -/
theorem lacunaryStatDiffSpace_subset_one (θ : LacunaryIndexSeq) {β : ℝ} (hβ1 : β ≤ 1) (m : ℕ) :
    lacunaryStatDiffSpace θ β m ⊆ lacunaryStatDiffSpace θ 1 m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.order_one hβ1⟩

/-- Corollary 2.8(i) (limit-preserving form): for `0 < β` and `0 < p`,
`N_θ^β(p, F, Δ^m)`-summability to `X₀` implies `S_θ^β(F, Δ^m)`-convergence to `X₀`. -/
theorem IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_self
    {θ : LacunaryIndexSeq} {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber}
    (hβ0 : 0 < β) (hp : 0 < p) (hX : IsStrongLacunaryDiffSummableTo θ p β m X X₀) :
    IsLacunaryStatDiffConvergentTo θ β m X X₀ :=
  Filter.IsStrongLacunarySummableTo.isLacunaryStatConvergentTo hβ0 le_rfl hp hX

/-- Corollary 2.8(i) (space-inclusion form): for `0 < β` and `0 < p`,
`N_θ^β(p, F, Δ^m) ⊆ S_θ^β(F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_self (θ : LacunaryIndexSeq)
    {p β : ℝ} (hβ0 : 0 < β) (hp : 0 < p) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m ⊆ lacunaryStatDiffSpace θ β m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isLacunaryStatDiffConvergentTo_self hβ0 hp⟩

/-- Corollary 2.8(ii) (limit-preserving form): for `0 < β ≤ 1` and `0 < p`,
`N_θ^β(p, F, Δ^m)`-summability to `X₀` implies `S_θ(F, Δ^m)`-convergence to `X₀`. -/
theorem IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo_one
    {θ : LacunaryIndexSeq} {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp : 0 < p)
    (hX : IsStrongLacunaryDiffSummableTo θ p β m X X₀) :
    IsLacunaryStatDiffConvergentTo θ 1 m X X₀ :=
  Filter.IsStrongLacunarySummableTo.isLacunaryStatConvergentTo hβ0 hβ1 hp hX

/-- Corollary 2.8(ii) (space-inclusion form): for `0 < β ≤ 1` and `0 < p`,
`N_θ^β(p, F, Δ^m) ⊆ S_θ(F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace_one (θ : LacunaryIndexSeq)
    {p β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp : 0 < p) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m ⊆ lacunaryStatDiffSpace θ 1 m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isLacunaryStatDiffConvergentTo_one hβ0 hβ1 hp⟩

/-- Corollary 2.13(i): if `β = γ`, then `N_θ^β(p, F, Δ^m) = N_θ^γ(p, F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_eq_of_eq (θ : LacunaryIndexSeq) (p : ℝ) {β γ : ℝ}
    (hβγ : β = γ) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m = strongLacunaryDiffSpace θ p γ m := by
  subst hβγ
  rfl

/-- Corollary 2.13(ii): for `0 < β ≤ 1`, `N_θ^β(p, F, Δ^m) ⊆ N_θ(p, F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_subset_one (θ : LacunaryIndexSeq) (p : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m ⊆ strongLacunaryDiffSpace θ p 1 m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, Filter.IsStrongLacunarySummableTo.mono_order hβ0 hβ1 hX⟩

/-- Theorem 2.16: if `X` is both `w_p^β(F, Δ^m)`-summable to `X'` and
`N_θ^β(p, F, Δ^m)`-summable to `X''` for `0 < β ≤ 1`, `0 < p`, and
`limsup_r (θ r / θ (r - 1) ^ β) < ⊤`, then `X' = X''`. -/
theorem eq_of_isStrongCesaroDiffSummableTo_of_isStrongLacunaryDiffSummableTo
    {θ : LacunaryIndexSeq} {p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X' X'' : FuzzyNumber}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hp : 0 < p)
    (hlim :
      Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal)) Filter.atTop < ⊤)
    (hCes : IsStrongCesaroDiffSummableTo p β m X X')
    (hLac : IsStrongLacunaryDiffSummableTo θ p β m X X'') :
    X' = X'' :=
  Filter.IsStrongCesaroSummableTo.eq_of_isStrongLacunarySummableTo hβ0 hβ1 hp hlim hCes hLac

/-- Generalized Theorem 2.16 across distinct positive exponents `q, p > 0`. -/
theorem eq_of_isStrongCesaroDiffSummableTo_of_isStrongLacunaryDiffSummableTo_exponent
    {θ : LacunaryIndexSeq} {q p β : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X' X'' : FuzzyNumber}
    (hq : 0 < q) (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim :
      Filter.limsup (fun r ↦ (((θ r : ℝ) / (θ (r - 1) : ℝ) ^ β : ℝ) : EReal)) Filter.atTop < ⊤)
    (hCes : IsStrongCesaroDiffSummableTo q β m X X')
    (hLac : IsStrongLacunaryDiffSummableTo θ p β m X X'') :
    X' = X'' :=
  Filter.IsStrongCesaroSummableTo.eq_of_isStrongLacunarySummableTo_exponent
    hq hp hβ0 hβ1 hlim hCes hLac

end Papers.arxiv_1509_04529
