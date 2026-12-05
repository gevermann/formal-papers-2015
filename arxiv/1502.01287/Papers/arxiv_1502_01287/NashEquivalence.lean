module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Nardulli, Francesco G. Russo, "Two
   bounds on the noncommuting graph", arXiv:1502.01287 (arXiv:1502.01287v1),
   https://arxiv.org/abs/1502.01287, DOI: https://doi.org/10.1515/math-2015-0027. Original paper
   copyright (c) 2015 Stefano Nardulli, Francesco G. Russo, licensed under Creative Commons
   Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Nash
public import «Papers».arxiv_1502_01287.WeightedSobolev

import Mathlib.Tactic.FinCases

/-!
# Quantitative Sobolev–Nash Equivalence and Specialization to the Noncommuting Graph

This module formalizes Section 3 of Stefano Nardulli and Francesco G. Russo, *"Two bounds on the
noncommuting graph"*, `arXiv:1502.01287v1` (*Central European Journal of Mathematics* **13** (2015),
273–282), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantitative Sobolev–Nash equivalence under Property $P(\delta, \iota, R_0)$**: proves the
   forward Hölder interpolation $(\dag) \Rightarrow (\dag\dag)$ with $B = A > 0$
   (`nash_of_sobolev_of_hasPropertyP`), the converse dyadic-truncation implication
   $(\dag\dag) \Rightarrow (\dag)$ with explicit constant $A = (2^p - 1)^{2/p} 2^{2(p - 1)} B > 0$
   (`sobolev_of_nash_of_hasPropertyP`), their equivalence on functions supported in $\Omega$
   (`sobolev_iff_nash_of_hasPropertyP`), and direct small-volume validity of both $(\dag)$ and
   $(\dag\dag)$ below `subsetIsoThreshold` (`sobolev_and_nash_of_hasPropertyP`).
2. **Sharpness counterexamples**: exhibits $K_3$ with Property $P(1, 1, 1)$ and $n = 2$ where
   $n - 2 = 0$ (`hasPropertyP_completeGraph_fin3_dim_eq_two`), and refutes unrestricted
   quantification over all $f \in \mathbb{R}^V$ on $\Gamma_{Q_8}$
   (`not_sobolev_or_nash_all_functions_q8`).
3. **Specialization to $\Gamma_G$, $Q_8$, and $S_3$**: combines `hasPropertyP_noncommutingGraph`,
   `three_le_noncommutingRelIsoDimTwo` ($\nu_2 \ge 3 > 2$), and `sobolev_iff_nash_of_hasPropertyP`
   to establish the Sobolev–Nash equivalence (`noncommutingGraph_sobolev_iff_nash`) and direct
   Dirichlet bounds on proper subsets $\Omega \subsetneq G \setminus Z(G)$
   (`noncommutingGraph_sobolev_and_nash`), evaluated explicitly on `QuaternionGroup 2` ($Q_8$,
   $p = 4$) and `Equiv.Perm (Fin 3)` ($S_3$, $p = 6$).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1502.01287»`:

- **Sobolev–Nash equivalence and small-volume validity under Property $P$**:
  `nash_of_sobolev_of_hasPropertyP`, `sobolev_of_nash_of_hasPropertyP`,
  `sobolev_iff_nash_of_hasPropertyP`, `sobolev_and_nash_of_hasPropertyP`,
  `hasPropertyP_completeGraph_fin3_dim_eq_two`, `not_sobolev_or_nash_all_functions_q8`.
- **Sobolev–Nash equivalence and Dirichlet bounds on $\Gamma_G$, $Q_8$, and $S_3$**:
  `noncommutingGraph_sobolev_iff_nash`, `noncommutingGraph_sobolev_and_nash`,
  `q8_sobolev_and_nash`, `s3_sobolev_and_nash`.

## Source correspondence

- `main.tex` (`arXiv:1502.01287v1`):
  - Section 3, Theorem 3.1 (lines 184–277): `nash_of_sobolev_of_hasPropertyP`,
    `sobolev_of_nash_of_hasPropertyP`, `sobolev_iff_nash_of_hasPropertyP`,
    `sobolev_and_nash_of_hasPropertyP`.
  - Section 3, Corollary 3.2 (lines 281–285): `noncommutingGraph_sobolev_iff_nash`,
    `noncommutingGraph_sobolev_and_nash`, `q8_sobolev_and_nash`, `s3_sobolev_and_nash`.

## Implementation notes

See `Papers/arxiv-1502.01287/README.md` (`## Formalization Notes`) for full discussion:

- **Theorem 3.1 (lines 184–188) and Corollary 3.2 (lines 281–282)**:
  1. Exponent $p = 2n/(n - 2)$ requires $n > 2$ (`hasPropertyP_completeGraph_fin3_dim_eq_two`
     exhibits $K_3$ with $n = 2$, while on $\Gamma_G$ the bound $\nu_2 \ge 3 > 2$ holds
     automatically for every finite non-commutative group $G$).
  2. Both $(\dag)$ and $(\dag\dag)$ require the Dirichlet support restriction
     $\mathrm{supp}(f) \subseteq \Omega$ (with $\Omega \subsetneq G \setminus Z(G)$ on finite
     graphs); quantifying over all $f \in \mathbb{R}^V$ fails at $f \equiv 1$ on $\Gamma_{Q_8}$
     (`not_sobolev_or_nash_all_functions_q8`).
-/

public section

namespace Papers.arxiv_1502_01287

open PaperLib

/-! ### Section 3: Sobolev–Nash Equivalence under Property $P$ -/

section PropertyPNashSobolev

variable {X : Type*}

/-- **From Sobolev $(\dag)$ to Nash $(\dag\dag)$ under Property $P(\delta, \iota, R_0)$**: on any
weighted graph $(X, b)$ satisfying Property $P(\delta, \iota, R_0)$ with effective dimension
$n := \delta \nu_{R_0 + 1} > 2$, exponent $p = \frac{2n}{n - 2}$, and any nonempty finite vertex set
$\Omega \subseteq X$, if $(\dag)$ holds with constant $A \in \mathbb{R}$ for all $g \in C_c(X)$
supported in $\Omega$, then $A > 0$ and $(\dag\dag)$ holds on $\Omega$ with the same constant
$B = A$. -/
theorem nash_of_sobolev_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {δ ι R₀ p A : ℝ} (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    {Ω : Finset X} (hΩ : Ω.Nonempty)
    (hsob : ∀ g : X →₀ ℝ, (g.support : Set X) ⊆ (Ω : Set X) →
      (∑ x ∈ g.support, |g x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
        A * ∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) :
    0 < A ∧
      ∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
        (∑ x ∈ f.support, |f x| ^ 2 * WeightedGraph.weightedDegree b x) ^
            (1 + 2 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) ≤
          A * (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
            (∑ x ∈ f.support, |f x| * WeightedGraph.weightedDegree b x) ^
              (4 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  have hnt : Nontrivial X := hP.nontrivial
  have hconn : (WeightedGraph.supportGraph b hb).Connected :=
    ((WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP).1
  have hdeg_pos : 0 < WeightedGraph.weightedDegree b x₀ := by
    simpa using @WeightedGraph.vertexMeasure_pos_of_nonempty X hnt b hb hconn {x₀}
      (Finset.singleton_nonempty x₀)
  let g₀ : X →₀ ℝ := Finsupp.single x₀ 1
  have hg₀_supp : g₀.support = {x₀} := by classical ext z; simp [g₀]
  have hg₀_sub : (g₀.support : Set X) ⊆ (Ω : Set X) := by
    rw [hg₀_supp, Finset.coe_singleton, Set.singleton_subset_iff]; exact hx₀
  have htest := hsob g₀ hg₀_sub
  rw [hg₀_supp, Finset.sum_singleton, Finsupp.single_eq_same, abs_one, Real.one_rpow, one_mul]
    at htest
  have hlhs_pos : 0 < (WeightedGraph.weightedDegree b x₀) ^ (2 / p) :=
    Real.rpow_pos_of_pos hdeg_pos _
  have hE_nn : 0 ≤ ∑' q : X × X, b q.1 q.2 * (g₀ q.2 - g₀ q.1) ^ 2 :=
    tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
  have hA_pos : 0 < A := by
    by_contra hA_le
    push Not at hA_le
    linarith [mul_nonpos_of_nonpos_of_nonneg hA_le hE_nn]
  exact ⟨hA_pos, fun f hf ↦
    WeightedGraph.nash_of_sobolev_finsupp hb hn hp hA_pos.le f (hsob f hf)⟩

/-- **From Nash $(\dag\dag)$ to Sobolev $(\dag)$ under Property $P(\delta, \iota, R_0)$**: on any
weighted graph $(X, b)$ satisfying Property $P(\delta, \iota, R_0)$ with effective dimension
$n := \delta \nu_{R_0 + 1} > 2$, exponent $p = \frac{2n}{n - 2}$, and any nonempty finite vertex set
$\Omega \subseteq X$, if $(\dag\dag)$ holds with constant $B \in \mathbb{R}$ for all $g \in C_c(X)$
supported in $\Omega$, then $B > 0$ and $(\dag)$ holds on $\Omega$ with explicit positive constant
$A = (2^p - 1)^{2 / p} 2^{2(p - 1)} B$. -/
theorem sobolev_of_nash_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {δ ι R₀ p B : ℝ} (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    {Ω : Finset X} (hΩ : Ω.Nonempty)
    (hnash : ∀ g : X →₀ ℝ, (g.support : Set X) ⊆ (Ω : Set X) →
      (∑ x ∈ g.support, |g x| ^ 2 * WeightedGraph.weightedDegree b x) ^
          (1 + 2 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) ≤
        B * (∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) *
          (∑ x ∈ g.support, |g x| * WeightedGraph.weightedDegree b x) ^
             (4 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)))) :
    0 < ((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B ∧
      ∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
        (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
          ((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B *
            ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  have hnt : Nontrivial X := hP.nontrivial
  have hconn : (WeightedGraph.supportGraph b hb).Connected :=
    ((WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP).1
  have hdeg_pos : 0 < WeightedGraph.weightedDegree b x₀ := by
    simpa using @WeightedGraph.vertexMeasure_pos_of_nonempty X hnt b hb hconn {x₀}
      (Finset.singleton_nonempty x₀)
  let g₀ : X →₀ ℝ := Finsupp.single x₀ 1
  have hg₀_supp : g₀.support = {x₀} := by classical ext z; simp [g₀]
  have hg₀_sub : (g₀.support : Set X) ⊆ (Ω : Set X) := by
    rw [hg₀_supp, Finset.coe_singleton, Set.singleton_subset_iff]; exact hx₀
  have htest := hnash g₀ hg₀_sub
  rw [hg₀_supp, Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, abs_one,
    one_pow, one_mul] at htest
  have hlhs_pos : 0 < (WeightedGraph.weightedDegree b x₀) ^
      (1 + 2 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) :=
    Real.rpow_pos_of_pos hdeg_pos _
  have hfac_nn : 0 ≤ (∑' q : X × X, b q.1 q.2 * (g₀ q.2 - g₀ q.1) ^ 2) *
      (WeightedGraph.weightedDegree b x₀) ^
        (4 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) :=
    mul_nonneg (tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _))
      (Real.rpow_nonneg hdeg_pos.le _)
  have hB_pos : 0 < B := by
    by_contra hB_le
    push Not at hB_le
    rw [mul_assoc] at htest
    linarith [mul_nonpos_of_nonpos_of_nonneg hB_le hfac_nn]
  have hn2_pos : 0 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2 := sub_pos.mpr hn
  have hp_pos : 0 < p := zero_lt_two.trans (by rw [hp, lt_div_iff₀ hn2_pos]; linarith)
  have h2p_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp_pos)
  exact ⟨mul_pos (mul_pos (Real.rpow_pos_of_pos h2p_pos _) (Real.rpow_pos_of_pos two_pos _)) hB_pos,
    WeightedGraph.sobolev_of_nash_finsupp hb (Ω : Set X) hn hp hB_pos.le hnash⟩

/-- **Equivalence of homogeneous $\ell^2$-Sobolev $(\dag)$ and Nash $(\dag\dag)$ inequalities under
Property $P(\delta, \iota, R_0)$**: on any weighted graph $(X, b)$ satisfying Property
$P(\delta, \iota, R_0)$ with $n := \delta \nu_{R_0 + 1} > 2$ and $p = \frac{2n}{n - 2}$, every
finite subset $\Omega \subseteq X$ has strictly positive vertex measure iff $\Omega$ is nonempty,
and the homogeneous $\ell^2$-Sobolev inequality $(\dag)$ on $\{f \in C_c(X) \mid \mathrm{supp}(f)
\subseteq \Omega\}$ is equivalent to the Nash inequality $(\dag\dag)$ on $\{f \in C_c(X) \mid
\mathrm{supp}(f) \subseteq \Omega\}$. -/
theorem sobolev_iff_nash_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {δ ι R₀ p : ℝ} (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    (Ω : Finset X) :
    (Ω.Nonempty ↔ 0 < WeightedGraph.vertexMeasure b Ω) ∧
      ((∃ A > 0, ∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
          (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
            A * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) ↔
        (∃ B > 0, ∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
          (∑ x ∈ f.support, |f x| ^ 2 * WeightedGraph.weightedDegree b x) ^
              (1 + 2 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) ≤
            B * (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
              (∑ x ∈ f.support, |f x| * WeightedGraph.weightedDegree b x) ^
                (4 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))))) := by
  have hnt : Nontrivial X := hP.nontrivial
  have hconn : (WeightedGraph.supportGraph b hb).Connected :=
    ((WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP).1
  refine ⟨⟨fun hne ↦ @WeightedGraph.vertexMeasure_pos_of_nonempty X hnt b hb hconn Ω hne,
      fun hpos ↦ ?_⟩,
    WeightedGraph.sobolev_iff_nash_finsupp hb (Ω : Set X) hn hp⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, WeightedGraph.vertexMeasure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- **Small-volume validity of both Sobolev $(\dag)$ and Nash $(\dag\dag)$ under Property
$P(\delta, \iota, R_0)$**: on a locally finite weighted graph $(X, b)$ satisfying Property
$P(\delta, \iota, R_0)$ with $n := \delta \nu_{R_0 + 1} > 2$, $p = \frac{2n}{n - 2}$, and uniform
vertex degree lower bound $\deg_b(x) \ge \omega > 0$, both $(\dag)$ and $(\dag\dag)$ hold directly
with explicit positive constants on every finite subset $\Omega \subseteq X$ satisfying
$\mu(\Omega) \le \mathrm{subsetIsoThreshold}(b, \delta, \iota, R_0, \omega)$. -/
theorem sobolev_and_nash_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    (hfin : WeightedGraph.IsLocallyFiniteWeight b) {δ ι R₀ ω p : ℝ}
    (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    (hω_pos : 0 < ω) (hω : ∀ x : X, ω ≤ WeightedGraph.weightedDegree b x)
    {Ω : Finset X}
    (hΩ : WeightedGraph.vertexMeasure b Ω ≤ WeightedGraph.subsetIsoThreshold b hb δ ι R₀ ω) :
    let ν := WeightedGraph.relIsoDim b hb (R₀ + 1)
    let n := δ * ν
    let c := ω ^ (1 / n) / ((4 : ℝ) ^ (n + 3) * ν * ι * Real.exp (2 * n))
    let C_SN := (2 * (n - 1) / (c * (n - 2))) ^ 2
    0 < C_SN ∧
      (∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
        (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
          C_SN * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) ∧
      (∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
        (∑ x ∈ f.support, |f x| ^ 2 * WeightedGraph.weightedDegree b x) ^ (1 + 2 / n) ≤
          C_SN * (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
            (∑ x ∈ f.support, |f x| * WeightedGraph.weightedDegree b x) ^ (4 / n)) := by
  let ν := WeightedGraph.relIsoDim b hb (R₀ + 1)
  let n := δ * ν
  let c := ω ^ (1 / n) / ((4 : ℝ) ^ (n + 3) * ν * ι * Real.exp (2 * n))
  let v₀ := WeightedGraph.subsetIsoThreshold b hb δ ι R₀ ω
  have hnt : Nontrivial X := hP.nontrivial
  rcases (WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨hconn, hι, -, hR₀, -, -, -⟩
  have hν_ge1 : 1 ≤ ν := @WeightedGraph.one_le_relIsoDim X hnt b hb hconn (R₀ + 1) (by linarith)
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν_ge1
  have hn_pos : 0 < n := by linarith
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos hω_pos _) (by positivity)
  have hv₀_pos : 0 < v₀ :=
    hω_pos.trans (WeightedGraph.lt_subsetIsoThreshold_of_pos b hb δ ι R₀ hω_pos)
  have hiso : ∀ S : Finset X, WeightedGraph.vertexMeasure b S ≤ v₀ →
      c * (WeightedGraph.vertexMeasure b S) ^ (1 - 1 / n) ≤
        WeightedGraph.edgeBoundaryMeasure b S :=
    fun S hS ↦ WeightedGraph.subset_isoperimetric_of_hasPropertyP_of_one_lt hb hfin hP
      (by linarith) hω_pos hω S hS
  have hn1_pos : 0 < n - 1 := by linarith
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hCSN_pos : 0 < (2 * (n - 1) / (c * (n - 2))) ^ 2 := by positivity
  refine ⟨hCSN_pos, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have hsupp : WeightedGraph.vertexMeasure b f.support ≤ v₀ :=
      (WeightedGraph.vertexMeasure_mono hb (Finset.coe_subset.mp hf)).trans hΩ
    rw [hp]
    exact WeightedGraph.dirichlet_l2_sobolev_of_isoperimetry hb hc_pos hv₀_pos hn hiso hsupp
  · have hsupp : WeightedGraph.vertexMeasure b f.support ≤ v₀ :=
      (WeightedGraph.vertexMeasure_mono hb (Finset.coe_subset.mp hf)).trans hΩ
    exact WeightedGraph.nash_of_isoperimetry hb hc_pos hv₀_pos hn hiso hsupp

end PropertyPNashSobolev

/-! ### Sharpness Counterexamples for Section 3 -/

section Section3Counterexamples

/-- **Sharpness of $n > 2$ in Sobolev–Nash equivalence on $K_3$**: the complete graph $K_3$
(`⊤ : SimpleGraph (Fin 3)`) satisfies Property $P(1, 1, 1)$ with effective dimension
$n = 1 \cdot \nu_2 = 2$, so the denominator $n - 2$ in $p = \frac{2n}{n - 2}$ vanishes unless
$2 < n$ is assumed. -/
theorem hasPropertyP_completeGraph_fin3_dim_eq_two :
    let G : SimpleGraph (Fin 3) := ⊤
    let b := WeightedGraph.simpleGraphWeight G
    let hb := WeightedGraph.isGraphWeight_simpleGraphWeight G
    WeightedGraph.HasPropertyP b hb 1 1 1 ∧
      1 * WeightedGraph.relIsoDim b hb (1 + 1) = 2 ∧
      1 * WeightedGraph.relIsoDim b hb (1 + 1) - 2 = 0 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let b := WeightedGraph.simpleGraphWeight G
  let hb := WeightedGraph.isGraphWeight_simpleGraphWeight G
  have hdeg : ∀ x : Fin 3, G.degree x = 2 := fun x ↦ by fin_cases x <;> decide
  have hν : WeightedGraph.relIsoDim b hb (1 + 1) = 2 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num,
      WeightedGraph.relIsoDim_two_simpleGraphWeight G SimpleGraph.connected_top]
    have hset : {q : ℝ | ∃ x : Fin 3, q = (G.degree x : ℝ)} = {2} := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by simp [hx, hdeg x], fun hq ↦ ⟨0, by simp [hq, hdeg 0]⟩⟩
    rw [hset, csInf_singleton]
  exact ⟨WeightedGraph.hasPropertyP_completeGraph_fin3, by rw [hν]; norm_num, by rw [hν]; norm_num⟩

/-- **Counterexample to unrestricted quantification over all $f \in \mathbb{R}^V$ in $(\dag)$ and
$(\dag\dag)$ on $\Gamma_{Q_8}$**: the noncommuting graph of `QuaternionGroup 2` satisfies Property
$P(1, 1, 1)$ with $n = 4 > 2$ and $p = \frac{2n}{n - 2} = 4$, yet neither $(\dag)$ nor $(\dag\dag)$
holds for any real constant $A$ or $B$ when quantified over all functions
$f : \mathrm{Noncentral}(Q_8) \to \mathbb{R}$ without the Dirichlet support condition
$\mathrm{supp}(f) \subseteq \Omega$. -/
theorem not_sobolev_or_nash_all_functions_q8 :
    let b := noncommutingWeight (QuaternionGroup 2)
    let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
    let n := 1 * WeightedGraph.relIsoDim b hb (1 + 1)
    let p := 2 * n / (n - 2)
    WeightedGraph.HasPropertyP b hb 1 1 1 ∧
      n = 4 ∧
      p = 4 ∧
      (¬ ∃ A : ℝ, ∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ,
        (∑ x : Group.Noncentral (QuaternionGroup 2),
            |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
          A * ∑ x : Group.Noncentral (QuaternionGroup 2),
            ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) ∧
      (¬ ∃ B : ℝ, ∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ,
        (∑ x : Group.Noncentral (QuaternionGroup 2),
            |f x| ^ 2 * WeightedGraph.weightedDegree b x) ^ (1 + 2 / n) ≤
          B * (∑ x : Group.Noncentral (QuaternionGroup 2),
              ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) *
            (∑ x : Group.Noncentral (QuaternionGroup 2),
              |f x| * WeightedGraph.weightedDegree b x) ^ (4 / n)) := by
  let b := noncommutingWeight (QuaternionGroup 2)
  let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
  have hdeg4 : ∀ x : Group.Noncentral (QuaternionGroup 2),
      ((Group.noncommutingGraph (QuaternionGroup 2)).degree x : ℝ) = 4 := fun x ↦ by
    rw [QuaternionGroup.isRegularOfDegree_noncommutingGraph_two x]; norm_num
  have hn_eq : 1 * WeightedGraph.relIsoDim b hb (1 + 1) = 4 := by
    rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, ← noncommutingRelIsoDimTwo_def,
      noncommutingRelIsoDimTwo_quaternionGroup_two]
  have hp_eq : 2 * (1 * WeightedGraph.relIsoDim b hb (1 + 1)) /
      (1 * WeightedGraph.relIsoDim b hb (1 + 1) - 2) = 4 := by
    rw [hn_eq]; norm_num
  refine ⟨hasPropertyP_noncommutingGraph (Group.nonempty_noncentral_iff.mp ⟨q8I⟩),
    hn_eq, hp_eq, ?_, ?_⟩
  · rintro ⟨A, hA⟩
    have hspec := hA (fun _ ↦ 1)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, abs_one, Real.one_rpow, one_mul, weightedDegree_noncommutingWeight,
      hdeg4, Finset.sum_const, Finset.card_univ, QuaternionGroup.fintypeCard_noncentral_two,
      nsmul_eq_mul] at hspec
    exact not_lt_of_ge hspec (Real.rpow_pos_of_pos (by norm_num) _)
  · rintro ⟨B, hB⟩
    have hspec := hB (fun _ ↦ 1)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, zero_mul, abs_one, one_pow, one_mul, weightedDegree_noncommutingWeight,
      hdeg4, Finset.sum_const, Finset.card_univ, QuaternionGroup.fintypeCard_noncentral_two,
      nsmul_eq_mul] at hspec
    exact not_lt_of_ge hspec (Real.rpow_pos_of_pos (by norm_num) _)

end Section3Counterexamples

/-! ### Section 3: Sobolev and Nash Inequalities on $\Gamma_G$, $Q_8$, and $S_3$ -/

section NoncommutingGraphNash

private lemma fintype_finsupp_deg_norm_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (f : Group.Noncentral G → ℝ) {s : ℝ} (hs : 0 < s) :
    ∑ x ∈ (Finsupp.equivFunOnFinite.symm f).support,
        |(Finsupp.equivFunOnFinite.symm f) x| ^ s *
          WeightedGraph.weightedDegree (noncommutingWeight G) x =
      ∑ x : Group.Noncentral G, |f x| ^ s * ((Group.noncommutingGraph G).degree x : ℝ) := by
  let f₀ : Group.Noncentral G →₀ ℝ := Finsupp.equivFunOnFinite.symm f
  have hf₀_apply : ∀ x : Group.Noncentral G, f₀ x = f x := fun _ ↦ rfl
  change ∑ x ∈ f₀.support,
      |f₀ x| ^ s * WeightedGraph.weightedDegree (noncommutingWeight G) x =
    ∑ x : Group.Noncentral G, |f x| ^ s * ((Group.noncommutingGraph G).degree x : ℝ)
  rw [Finset.sum_subset (Finset.subset_univ f₀.support) fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, abs_zero, Real.zero_rpow hs.ne', zero_mul]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hf₀_apply, weightedDegree_noncommutingWeight]

private lemma fintype_finsupp_energy_eq {V : Type*} [Fintype V]
    (b : V → V → ℝ) (f : V → ℝ) :
    (∑' q : V × V,
        b q.1 q.2 * ((Finsupp.equivFunOnFinite.symm f) q.2 -
          (Finsupp.equivFunOnFinite.symm f) q.1) ^ 2) =
      ∑ x : V, ∑ y : V, b x y * (f y - f x) ^ 2 := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  rfl

private lemma support_subset_iff_forall_notMem_eq_zero {V : Type*} [Finite V]
    (Ω : Finset V) (f : V → ℝ) :
    (((Finsupp.equivFunOnFinite.symm f).support : Set V) ⊆ (Ω : Set V)) ↔
      ∀ x ∉ Ω, f x = 0 := by
  let f₀ : V →₀ ℝ := Finsupp.equivFunOnFinite.symm f
  have hf₀_apply : ∀ x : V, f₀ x = f x := fun _ ↦ rfl
  change (f₀.support : Set V) ⊆ (Ω : Set V) ↔ ∀ x ∉ Ω, f x = 0
  constructor
  · intro hsub x hxΩ
    by_contra hne
    exact hxΩ (hsub (Finsupp.mem_support_iff.mpr (by rw [hf₀_apply]; exact hne)))
  · intro hvan x hx
    rw [Finset.mem_coe] at hx ⊢
    by_contra hxΩ
    exact (Finsupp.mem_support_iff.mp hx) (by rw [hf₀_apply]; exact hvan x hxΩ)

/-- **Quantitative Sobolev–Nash equivalence on $\Gamma_G$**: for every finite non-commutative group
$G$ (where $\nu_2 \ge 3 > 2$ holds automatically) and every subset
$\Omega \subseteq G \setminus Z(G)$, setting $p = \frac{2\nu_2}{\nu_2 - 2}$, the homogeneous
$\ell^2$-Sobolev inequality $(\dag)$ and the Nash inequality $(\dag\dag)$ are equivalent on all
functions $f : \mathrm{Noncentral}\,G \to \mathbb{R}$ vanishing outside $\Omega$. -/
theorem noncommutingGraph_sobolev_iff_nash {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) (Ω : Finset (Group.Noncentral G)) :
    let b := noncommutingWeight G
    let ν₂ := noncommutingRelIsoDimTwo G
    let p := 2 * ν₂ / (ν₂ - 2)
    (∃ A > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
      (∑ x : Group.Noncentral G, |f x| ^ p * ((Group.noncommutingGraph G).degree x : ℝ)) ^
          (2 / p) ≤
        A * ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) ↔
    (∃ B > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
      (∑ x : Group.Noncentral G, |f x| ^ 2 * ((Group.noncommutingGraph G).degree x : ℝ)) ^
          (1 + 2 / ν₂) ≤
        B * (∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) *
          (∑ x : Group.Noncentral G, |f x| * ((Group.noncommutingGraph G).degree x : ℝ)) ^
            (4 / ν₂)) := by
  dsimp only
  let Γ := Group.noncommutingGraph G
  let b := noncommutingWeight G
  let hb := isGraphWeight_noncommutingWeight G
  let ν₂ := noncommutingRelIsoDimTwo G
  let p := 2 * ν₂ / (ν₂ - 2)
  have hν_eq_rel : 1 * WeightedGraph.relIsoDim b hb (1 + 1) = ν₂ := by
    rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, ← noncommutingRelIsoDimTwo_def]
  have hν_gt2 : 2 < ν₂ := by linarith [three_le_noncommutingRelIsoDimTwo hG]
  have hn_gt2 : 2 < 1 * WeightedGraph.relIsoDim b hb (1 + 1) := by linarith
  have hp_pos : 0 < p := div_pos (by linarith) (sub_pos.mpr hν_gt2)
  have hp_rel : p = 2 * (1 * WeightedGraph.relIsoDim b hb (1 + 1)) /
      (1 * WeightedGraph.relIsoDim b hb (1 + 1) - 2) := by
    rw [hν_eq_rel]
  have heq := (sobolev_iff_nash_of_hasPropertyP hb (hasPropertyP_noncommutingGraph hG)
    hn_gt2 hp_rel Ω).2
  rw [hν_eq_rel] at heq
  have hsob_iff :
      (∃ A > 0, ∀ f₀ : Group.Noncentral G →₀ ℝ,
        (f₀.support : Set (Group.Noncentral G)) ⊆ (Ω : Set (Group.Noncentral G)) →
          (∑ x ∈ f₀.support, |f₀ x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
            A * ∑' q : Group.Noncentral G × Group.Noncentral G,
              b q.1 q.2 * (f₀ q.2 - f₀ q.1) ^ 2) ↔
      (∃ A > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ p * (Γ.degree x : ℝ)) ^ (2 / p) ≤
          A * ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) := by
    refine exists_congr fun A ↦ and_congr_right fun _ ↦ ⟨fun h f hf ↦ ?_, fun h f₀ hf₀ ↦ ?_⟩
    · have h0 := h (Finsupp.equivFunOnFinite.symm f)
        ((support_subset_iff_forall_notMem_eq_zero Ω f).mpr hf)
      rwa [fintype_finsupp_deg_norm_eq f hp_pos, fintype_finsupp_energy_eq b f] at h0
    · let f : Group.Noncentral G → ℝ := f₀
      have hsub : f₀ = Finsupp.equivFunOnFinite.symm f := Finsupp.ext fun _ ↦ rfl
      have h0 := h f ((support_subset_iff_forall_notMem_eq_zero Ω f).mp (hsub ▸ hf₀))
      rw [hsub, fintype_finsupp_deg_norm_eq f hp_pos, fintype_finsupp_energy_eq b f]
      exact h0
  have hnash_iff :
      (∃ B > 0, ∀ f₀ : Group.Noncentral G →₀ ℝ,
        (f₀.support : Set (Group.Noncentral G)) ⊆ (Ω : Set (Group.Noncentral G)) →
          (∑ x ∈ f₀.support, |f₀ x| ^ 2 * WeightedGraph.weightedDegree b x) ^ (1 + 2 / ν₂) ≤
            B * (∑' q : Group.Noncentral G × Group.Noncentral G,
                b q.1 q.2 * (f₀ q.2 - f₀ q.1) ^ 2) *
              (∑ x ∈ f₀.support, |f₀ x| * WeightedGraph.weightedDegree b x) ^ (4 / ν₂)) ↔
      (∃ B > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (1 + 2 / ν₂) ≤
          B * (∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) *
            (∑ x : Group.Noncentral G, |f x| * (Γ.degree x : ℝ)) ^ (4 / ν₂)) := by
    refine exists_congr fun B ↦ and_congr_right fun _ ↦ ⟨fun h f hf ↦ ?_, fun h f₀ hf₀ ↦ ?_⟩
    · have h0 := h (Finsupp.equivFunOnFinite.symm f)
        ((support_subset_iff_forall_notMem_eq_zero Ω f).mpr hf)
      have h2 := fintype_finsupp_deg_norm_eq f two_pos
      have h1 := fintype_finsupp_deg_norm_eq f zero_lt_one
      simp only [Real.rpow_two, Real.rpow_one] at h2 h1
      rwa [h2, h1, fintype_finsupp_energy_eq b f] at h0
    · let f : Group.Noncentral G → ℝ := f₀
      have hsub : f₀ = Finsupp.equivFunOnFinite.symm f := Finsupp.ext fun _ ↦ rfl
      have h0 := h f ((support_subset_iff_forall_notMem_eq_zero Ω f).mp (hsub ▸ hf₀))
      have h2 := fintype_finsupp_deg_norm_eq f two_pos
      have h1 := fintype_finsupp_deg_norm_eq f zero_lt_one
      simp only [Real.rpow_two, Real.rpow_one] at h2 h1
      rw [hsub, h2, h1, fintype_finsupp_energy_eq b f]
      exact h0
  exact hsob_iff.symm.trans (heq.trans hnash_iff)

/-- **Dirichlet Sobolev $(\dag)$ and Nash $(\dag\dag)$ inequalities on $\Gamma_G$**: for every
finite non-commutative group $G$ and every proper subset $\Omega \subsetneq G \setminus Z(G)$,
setting $p = \frac{2\nu_2}{\nu_2 - 2}$ and $C_G = \bigl(\frac{2(\nu_2 - 1)}{c (\nu_2 - 2)}\bigr)^2
> 0$ with $c = \mathrm{noncommutingIsoConst}(G)$, both $(\dag)$ and $(\dag\dag)$ hold directly with
constant $C_G$ for every $f : \mathrm{Noncentral}\,G \to \mathbb{R}$ vanishing outside $\Omega$. -/
theorem noncommutingGraph_sobolev_and_nash {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) {Ω : Finset (Group.Noncentral G)} (hΩ : Ω ≠ Finset.univ) :
    let Γ := Group.noncommutingGraph G
    let b := noncommutingWeight G
    let ν₂ := noncommutingRelIsoDimTwo G
    let c := noncommutingIsoConst G
    let p := 2 * ν₂ / (ν₂ - 2)
    let C_G := (2 * (ν₂ - 1) / (c * (ν₂ - 2))) ^ 2
    0 < C_G ∧
      (∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ p * (Γ.degree x : ℝ)) ^ (2 / p) ≤
          C_G * ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) ∧
      (∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (1 + 2 / ν₂) ≤
          C_G * (∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) *
            (∑ x : Group.Noncentral G, |f x| * (Γ.degree x : ℝ)) ^ (4 / ν₂)) := by
  dsimp only
  let Γ := Group.noncommutingGraph G
  let b := noncommutingWeight G
  let hb := isGraphWeight_noncommutingWeight G
  let ν₂ := noncommutingRelIsoDimTwo G
  let c := noncommutingIsoConst G
  let p := 2 * ν₂ / (ν₂ - 2)
  let v₀ := 1 + ∑ x ∈ Ω, (Γ.degree x : ℝ)
  have hν_gt2 : 2 < ν₂ := by linarith [three_le_noncommutingRelIsoDimTwo hG]
  have hν1_pos : 0 < ν₂ - 1 := by linarith
  have hν2_pos : 0 < ν₂ - 2 := sub_pos.mpr hν_gt2
  have hp_pos : 0 < p := div_pos (by linarith) hν2_pos
  have hc_pos : 0 < c := noncommutingIsoConst_pos hG
  have hv₀_pos : 0 < v₀ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _)
  have hiso : ∀ S : Finset (Group.Noncentral G), WeightedGraph.vertexMeasure b S ≤ v₀ →
      c * (WeightedGraph.vertexMeasure b S) ^ (1 - 1 / ν₂) ≤
        WeightedGraph.edgeBoundaryMeasure b S :=
    fun S hS ↦ isoperimetric_noncommutingGraph hG S
      (proper_subset_of_vertexMeasure_le_one_add hΩ hS)
  have hCG_pos : 0 < (2 * (ν₂ - 1) / (c * (ν₂ - 2))) ^ 2 := by positivity
  refine ⟨hCG_pos, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have hμ_le : WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support ≤ v₀ := by
      calc WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support
          ≤ WeightedGraph.vertexMeasure b Ω := WeightedGraph.vertexMeasure_mono hb
            (Finset.coe_subset.mp ((support_subset_iff_forall_notMem_eq_zero Ω f).mpr hf))
        _ = ∑ x ∈ Ω, (Γ.degree x : ℝ) := vertexMeasure_noncommutingWeight G Ω
        _ ≤ v₀ := by dsimp only [v₀]; linarith
    have hsob := WeightedGraph.dirichlet_l2_sobolev_of_isoperimetry hb hc_pos hv₀_pos hν_gt2 hiso
      hμ_le
    rwa [fintype_finsupp_deg_norm_eq f hp_pos, fintype_finsupp_energy_eq b f] at hsob
  · have hμ_le : WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support ≤ v₀ := by
      calc WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support
          ≤ WeightedGraph.vertexMeasure b Ω := WeightedGraph.vertexMeasure_mono hb
            (Finset.coe_subset.mp ((support_subset_iff_forall_notMem_eq_zero Ω f).mpr hf))
        _ = ∑ x ∈ Ω, (Γ.degree x : ℝ) := vertexMeasure_noncommutingWeight G Ω
        _ ≤ v₀ := by dsimp only [v₀]; linarith
    have hnash := WeightedGraph.nash_of_isoperimetry hb hc_pos hv₀_pos hν_gt2 hiso hμ_le
    have h2 := fintype_finsupp_deg_norm_eq f two_pos
    have h1 := fintype_finsupp_deg_norm_eq f zero_lt_one
    simp only [Real.rpow_two, Real.rpow_one] at h2 h1
    rwa [h2, h1, fintype_finsupp_energy_eq b f] at hnash

/-- **Concrete Sobolev and Nash inequalities on `QuaternionGroup 2` ($Q_8$)**: on the $4$-regular
noncommuting graph $\Gamma_{Q_8}$, the relative isoperimetric dimension is $\nu_2 = 4$, the Sobolev
exponent is $p = \frac{2 \cdot 4}{4 - 2} = 4$, and for every proper subset
$\Omega \subsetneq \mathrm{Noncentral}(Q_8)$, both $(\dag)$ and $(\dag\dag)$ hold with an explicit
positive constant for all functions vanishing outside $\Omega$. -/
theorem q8_sobolev_and_nash {Ω : Finset (Group.Noncentral (QuaternionGroup 2))}
    (hΩ : Ω ≠ Finset.univ) :
    let Γ := Group.noncommutingGraph (QuaternionGroup 2)
    let b := noncommutingWeight (QuaternionGroup 2)
    noncommutingRelIsoDimTwo (QuaternionGroup 2) = 4 ∧
      ∃ C > 0,
        (∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (QuaternionGroup 2),
              |f x| ^ (4 : ℝ) * (Γ.degree x : ℝ)) ^ (1 / (2 : ℝ)) ≤
            C * ∑ x : Group.Noncentral (QuaternionGroup 2),
              ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) ∧
        (∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (QuaternionGroup 2),
              |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (3 / (2 : ℝ)) ≤
            C * (∑ x : Group.Noncentral (QuaternionGroup 2),
                ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) *
              (∑ x : Group.Noncentral (QuaternionGroup 2), |f x| * (Γ.degree x : ℝ))) := by
  have hmain := noncommutingGraph_sobolev_and_nash (Group.nonempty_noncentral_iff.mp ⟨q8I⟩) hΩ
  dsimp only at hmain
  rw [noncommutingRelIsoDimTwo_quaternionGroup_two, show (2 : ℝ) * 4 / (4 - 2) = 4 by norm_num,
    show (2 : ℝ) / 4 = 1 / 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    show (4 : ℝ) / 4 = 1 by norm_num] at hmain
  rcases hmain with ⟨hC_pos, hsob, hnash⟩
  refine ⟨noncommutingRelIsoDimTwo_quaternionGroup_two, _, hC_pos, hsob, fun f hf ↦ ?_⟩
  have hn := hnash f hf
  rwa [Real.rpow_one] at hn

/-- **Concrete Sobolev and Nash inequalities on `Equiv.Perm (Fin 3)` ($S_3$)**: on the non-regular
noncommuting graph $\Gamma_{S_3}$ (with vertex degrees $3$ and $4$), the relative isoperimetric
dimension is $\nu_2 = 3$, the Sobolev exponent is $p = \frac{2 \cdot 3}{3 - 2} = 6$, and for every
proper subset $\Omega \subsetneq \mathrm{Noncentral}(S_3)$, both $(\dag)$ and $(\dag\dag)$ hold
with an explicit positive constant for all functions vanishing outside $\Omega$. -/
theorem s3_sobolev_and_nash {Ω : Finset (Group.Noncentral (Equiv.Perm (Fin 3)))}
    (hΩ : Ω ≠ Finset.univ) :
    let Γ := Group.noncommutingGraph (Equiv.Perm (Fin 3))
    let b := noncommutingWeight (Equiv.Perm (Fin 3))
    noncommutingRelIsoDimTwo (Equiv.Perm (Fin 3)) = 3 ∧
      ∃ C > 0,
        (∀ f : Group.Noncentral (Equiv.Perm (Fin 3)) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
              |f x| ^ (6 : ℝ) * (Γ.degree x : ℝ)) ^ (1 / (3 : ℝ)) ≤
            C * ∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
              ∑ y : Group.Noncentral (Equiv.Perm (Fin 3)), b x y * (f y - f x) ^ 2) ∧
        (∀ f : Group.Noncentral (Equiv.Perm (Fin 3)) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
              |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (5 / (3 : ℝ)) ≤
            C * (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
                ∑ y : Group.Noncentral (Equiv.Perm (Fin 3)), b x y * (f y - f x) ^ 2) *
              (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
                |f x| * (Γ.degree x : ℝ)) ^ (4 / (3 : ℝ))) := by
  have hmain := noncommutingGraph_sobolev_and_nash Group.not_isMulCommutative_perm_fin_three hΩ
  dsimp only at hmain
  rw [noncommutingRelIsoDimTwo_perm_fin3, show (2 : ℝ) * 3 / (3 - 2) = 6 by norm_num,
    show (2 : ℝ) / 6 = 1 / 3 by norm_num,
    show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num] at hmain
  rcases hmain with ⟨hC_pos, hsob, hnash⟩
  exact ⟨noncommutingRelIsoDimTwo_perm_fin3, _, hC_pos, hsob, hnash⟩

end NoncommutingGraphNash

end Papers.arxiv_1502_01287
