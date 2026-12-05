module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Son Hoang Dau, Chau Yuen,
   "Erasure codes with symbol locality and group decodability for distributed storage",
   arXiv:1502.00842, https://arxiv.org/abs/1502.00842. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_00842.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Qify

/-!
# Incidence Matrix Combinatorics, Indicator Thresholds, and Optimal Constructions

This module formalizes the combinatorial analysis of incidence matrices $M_0$ and indicator
matrices $M$ of bucket configurations from Wentu Song, Son Hoang Dau, and Chau Yuen, *"Erasure
codes with symbol locality and group decodability for distributed storage"* (`arXiv:1502.00842`,
2015-07-28 revision, Sections III–IV and Appendices C–D):

1. **Minimum column-support union size $\xi_M(\ell)$ (`minColUnionCard`)**: monotonicity,
   attainment, and equivalence of `HasColSupportBound M δ` with $\xi_M(\ell + \delta) \ge \ell$.
2. **Appendix C Claims 1–4**: $\xi_{M_0}(i_0) = k - \Gamma(M_0) < k = \xi_{M_0}(i)$ for
   $i_0 = t - w_{\min}(M_0) < i \le t$, $\xi_M(\ell) = \xi_{M_0}(i)$ on bucket intervals,
   $\ell' - \xi_M(\ell') \le i_0\beta - \xi_M(i_0\beta)$, and `indicatorThreshold` $\delta_0$.
3. **Section III combinatorial upper bound**: for $t\alpha = sk + r$ ($s \ge 1$, $0 \le r < k$),
   $w_{\min}(M_0)\beta - \Gamma(M_0) + 1 \le s\beta - \lceil (k - r) / \binom{t}{s} \rceil + 1$.
4. **Appendix D and Section IV constructions**: existence of $M_0$ with column weight $\alpha$,
   $w_{\min}(M_0) = s$, $\Gamma(M_0) = 1$ when $k - r \le \binom{t}{s}$, and existence of an
   optimal incidence family achieving $\Gamma(M_0) = \lceil (k - r) / \binom{t}{s} \rceil$.

## Main declarations

* `Papers.arxiv_1502_00842.minColUnionCard`, `Papers.arxiv_1502_00842.minColUnionCard_mono`,
  `Papers.arxiv_1502_00842.minColUnionCard_le_card_biUnion`,
  `Papers.arxiv_1502_00842.exists_card_biUnion_eq_minColUnionCard`,
  `Papers.arxiv_1502_00842.hasColSupportBound_iff_forall_le_minColUnionCard`
* `Papers.arxiv_1502_00842.minRowWeight_incidenceMatrix_lt_t`,
  `Papers.arxiv_1502_00842.minColUnionCard_incidenceMatrix_eq_sub_maxMinRowRepetition`,
  `Papers.arxiv_1502_00842.minColUnionCard_incidenceMatrix_eq_k_of_gt`,
  `Papers.arxiv_1502_00842.minColUnionCard_indicatorMatrix_eq_incidenceMatrix`,
  `Papers.arxiv_1502_00842.sub_minColUnionCard_indicatorMatrix_le`
* `Papers.arxiv_1502_00842.indicatorThreshold`, `Papers.arxiv_1502_00842.indicatorThreshold_le`,
  `Papers.arxiv_1502_00842.sub_indicatorThreshold_eq`,
  `Papers.arxiv_1502_00842.hasColSupportBound_indicatorThreshold`,
  `Papers.arxiv_1502_00842.not_hasColSupportBound_of_lt_indicatorThreshold`
* `Papers.arxiv_1502_00842.minRowWeight_incidenceMatrix_le_s`,
  `Papers.arxiv_1502_00842.ceil_sub_div_choose_le_alpha`,
  `Papers.arxiv_1502_00842.incidenceMatrix_distance_bound_le`,
  `Papers.arxiv_1502_00842.exists_incidenceMatrix_minRowWeight_eq_and_maxMinRowRepetition_eq_one`,
  `Papers.arxiv_1502_00842.exists_optimal_incidence_family`

## Source correspondence

* `group_decodable_code.tex`: Section III (Lemma 14
  `\label{min-dst-rglr}`, Theorem 4 `\label{up-bnd}`, lines 544–609), Section IV (Lemma 15
  `\label{mat-contr}`, Theorem 5 `\label{up-bnd-tight}`, lines 611–687), Appendix C (Claims 1–4,
  lines 980–1264), Appendix D (proof of Lemma 15, lines 1266–1313).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_1502_00842

/-! ### 1. Minimum column-support union size $\xi_M(\ell)$ -/

section MinColUnionCard

/-- Minimum cardinality $\xi_M(\ell) = \min_{J \subseteq \mathrm{Fin}\, n,\, |J| = \ell}
|\bigcup_{j \in J} C_M(j)|$ of the union of $\ell$ column supports of a $k \times n$ binary matrix
$M$ (taking value $0$ when $\ell > n$). -/
def minColUnionCard {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (ℓ : ℕ) : ℕ :=
  if h : ℓ ≤ n then
    ((Finset.univ : Finset (Fin n)).powersetCard ℓ).inf'
      (by simp [Finset.powersetCard_nonempty, h])
      (fun J ↦ (J.biUnion (colSupport M)).card)
  else 0

/-- Defining equation for `minColUnionCard`. -/
theorem minColUnionCard_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (ℓ : ℕ) :
    minColUnionCard M ℓ =
      if h : ℓ ≤ n then
        ((Finset.univ : Finset (Fin n)).powersetCard ℓ).inf'
          (by simp [Finset.powersetCard_nonempty, h])
          (fun J ↦ (J.biUnion (colSupport M)).card)
      else 0 := by rfl

/-- At $\ell = 0$, the minimum column-support union size is $\xi_M(0) = 0$. -/
@[simp, grind =]
theorem minColUnionCard_zero {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) :
    minColUnionCard M 0 = 0 := by
  have h0 : 0 ≤ n := Nat.zero_le n
  rw [minColUnionCard_def, dite_eq_left_of_eq_true (eq_true h0)]
  apply le_antisymm _ (Nat.zero_le _)
  have hmem : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 0 := by simp
  exact (Finset.inf'_le _ hmem).trans (by simp)

/-- For every column subset $J \subseteq \mathrm{Fin}\, n$ of cardinality $|J| = \ell$,
$\xi_M(\ell) \le |\bigcup_{j \in J} C_M(j)|$. -/
theorem minColUnionCard_le_card_biUnion {k n ℓ : ℕ} (M : Matrix (Fin k) (Fin n) Bool)
    {J : Finset (Fin n)} (hJ : J.card = ℓ) :
    minColUnionCard M ℓ ≤ (J.biUnion (colSupport M)).card := by
  have hℓ : ℓ ≤ n := hJ ▸ J.card_le_univ.trans (by simp)
  rw [minColUnionCard_def, dite_eq_left_of_eq_true (eq_true hℓ)]
  exact Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩)

/-- Universal lower-bound characterization of $\xi_M(\ell)$ when $\ell \le n$:
$c \le \xi_M(\ell)$ if and only if $c \le |\bigcup_{j \in J} C_M(j)|$ for all $J \subseteq
\mathrm{Fin}\, n$ with $|J| = \ell$. -/
theorem le_minColUnionCard_iff {k n ℓ c : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (hℓ : ℓ ≤ n) :
    c ≤ minColUnionCard M ℓ ↔
      ∀ J : Finset (Fin n), J.card = ℓ → c ≤ (J.biUnion (colSupport M)).card := by
  rw [minColUnionCard_def, dite_eq_left_of_eq_true (eq_true hℓ), Finset.le_inf'_iff]
  exact ⟨fun h J hJ ↦ h J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩),
    fun h J hJ ↦ h J (Finset.mem_powersetCard.mp hJ).2⟩

/-- When $\ell \le n$, there exists an $\ell$-element column subset $J \subseteq \mathrm{Fin}\, n$
attaining $|\bigcup_{j \in J} C_M(j)| = \xi_M(\ell)$. -/
theorem exists_card_biUnion_eq_minColUnionCard {k n ℓ : ℕ} (M : Matrix (Fin k) (Fin n) Bool)
    (hℓ : ℓ ≤ n) :
    ∃ J : Finset (Fin n), J.card = ℓ ∧ (J.biUnion (colSupport M)).card = minColUnionCard M ℓ := by
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard ℓ).Nonempty := by
    simp [Finset.powersetCard_nonempty, hℓ]
  obtain ⟨J, hJmem, hJeq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun J : Finset (Fin n) ↦ (J.biUnion (colSupport M)).card)
  refine ⟨J, (Finset.mem_powersetCard.mp hJmem).2, ?_⟩
  rw [minColUnionCard_def, dite_eq_left_of_eq_true (eq_true hℓ), hJeq]

/-- The minimum column-support union size $\xi_M(\ell)$ is at most the number of rows $k$. -/
theorem minColUnionCard_le_k {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (ℓ : ℕ) :
    minColUnionCard M ℓ ≤ k := by
  by_cases hℓ : ℓ ≤ n
  · obtain ⟨J, -, hJeq⟩ := exists_card_biUnion_eq_minColUnionCard M hℓ
    exact hJeq ▸ (J.biUnion (colSupport M)).card_le_univ.trans (by simp)
  · rw [minColUnionCard_def, dite_eq_right_iff.mpr fun h ↦ (hℓ h).elim]
    exact Nat.zero_le k

/-- Monotonicity of $\xi_M(\ell)$ in $\ell$ for $\ell_1 \le \ell_2 \le n$:
$\xi_M(\ell_1) \le \xi_M(\ell_2)$. -/
theorem minColUnionCard_mono {k n ℓ₁ ℓ₂ : ℕ} (M : Matrix (Fin k) (Fin n) Bool)
    (h₁₂ : ℓ₁ ≤ ℓ₂) (h₂ : ℓ₂ ≤ n) :
    minColUnionCard M ℓ₁ ≤ minColUnionCard M ℓ₂ := by
  obtain ⟨J₂, hJ₂card, hJ₂eq⟩ := exists_card_biUnion_eq_minColUnionCard M h₂
  obtain ⟨J₁, hJ₁sub, hJ₁card⟩ := Finset.exists_subset_card_eq (hJ₂card ▸ h₁₂)
  calc minColUnionCard M ℓ₁
      ≤ (J₁.biUnion (colSupport M)).card := minColUnionCard_le_card_biUnion M hJ₁card
    _ ≤ (J₂.biUnion (colSupport M)).card :=
        Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left (colSupport M) hJ₁sub)
    _ = minColUnionCard M ℓ₂ := hJ₂eq

/-- If $\xi_M(\ell + \delta) \ge \ell$ for all $1 \le \ell \le k$, then `HasColSupportBound M δ`
holds. -/
theorem hasColSupportBound_of_forall_le_minColUnionCard {k n δ : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool)
    (h : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ℓ ≤ minColUnionCard M (ℓ + δ)) :
    HasColSupportBound M δ := by
  rw [hasColSupportBound_def]
  exact fun ℓ hℓ1 hℓk _ hJ ↦ (h ℓ hℓ1 hℓk).trans (minColUnionCard_le_card_biUnion M hJ)

/-- If `HasColSupportBound M δ` holds and $1 \le \ell \le k$ with $\ell + \delta \le n$, then
$\ell \le \xi_M(\ell + \delta)$. -/
theorem le_minColUnionCard_of_hasColSupportBound {k n δ ℓ : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool} (hM : HasColSupportBound M δ)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hℓδ : ℓ + δ ≤ n) :
    ℓ ≤ minColUnionCard M (ℓ + δ) := by
  rw [le_minColUnionCard_iff M hℓδ]
  rw [hasColSupportBound_def] at hM
  exact hM ℓ hℓ1 hℓk

/-- When $k \le n$ and $\delta \le n - k$, the column-support distance condition
`HasColSupportBound M δ` is equivalent to $\xi_M(\ell + \delta) \ge \ell$ for all
$1 \le \ell \le k$. -/
theorem hasColSupportBound_iff_forall_le_minColUnionCard {k n δ : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) (hk : k ≤ n) (hδ : δ ≤ n - k) :
    HasColSupportBound M δ ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ℓ ≤ minColUnionCard M (ℓ + δ) :=
  ⟨fun hM _ hℓ1 hℓk ↦ le_minColUnionCard_of_hasColSupportBound hM hℓ1 hℓk (by omega),
    hasColSupportBound_of_forall_le_minColUnionCard M⟩

end MinColUnionCard

/-! ### 2. Appendix C Claims 1–4: $\xi_{M_0}$, $\xi_M$, and the Indicator Threshold $\delta_0$ -/

section AppendixC

/-- A row index $r \in \mathrm{Fin}\, k$ is absent from the column-support union
$\bigcup_{j \in J} C_A(j)$ if and only if its row support $R_A(r)$ is contained in the complement
$J^c$. -/
private lemma notMem_biUnion_colSupport_iff_rowSupport_subset_compl {k ℓ : ℕ}
    (A : Matrix (Fin k) (Fin ℓ) Bool) (J : Finset (Fin ℓ)) (r : Fin k) :
    r ∉ J.biUnion (colSupport A) ↔ rowSupport A r ⊆ Jᶜ := by
  simp only [Finset.mem_biUnion, mem_colSupport_iff, not_exists, not_and, Bool.not_eq_true]
  refine ⟨fun h j hj ↦ Finset.mem_compl.mpr fun hjJ ↦
    Bool.false_ne_true ((mem_rowSupport_iff.mp hj).symm.trans (h j hjJ)).symm, fun h j hjJ ↦ ?_⟩
  by_contra htrue
  rw [Bool.not_eq_false] at htrue
  exact Finset.mem_compl.mp (h (mem_rowSupport_iff.mpr htrue)) hjJ

/-- When every bucket $S_j$ has cardinality $\alpha$, the sum of the row-support cardinalities of
the incidence matrix $M_0$ equals $t\alpha$. -/
theorem sum_card_rowSupport_incidenceMatrix {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ j : Fin t, (S j).card = α) :
    ∑ i : Fin k, (rowSupport (incidenceMatrix S) i).card = t * α := by
  rw [sum_card_rowSupport_eq_sum_card_colSupport,
    Finset.sum_congr rfl fun j _ ↦ card_colSupport_incidenceMatrix hS j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The product $k \cdot w_{\min}(M_0)$ is bounded above by the total number of ones $t\alpha$ in
the incidence matrix $M_0$. -/
theorem mul_minRowWeight_incidenceMatrix_le {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ j : Fin t, (S j).card = α) :
    k * minRowWeight (incidenceMatrix S) ≤ t * α := by
  calc k * minRowWeight (incidenceMatrix S)
      = ∑ _i : Fin k, minRowWeight (incidenceMatrix S) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin k, (rowSupport (incidenceMatrix S) i).card :=
        Finset.sum_le_sum fun i _ ↦ minRowWeight_le_card_rowSupport (incidenceMatrix S) i
    _ = t * α := sum_card_rowSupport_incidenceMatrix hS

/-- When $\bigcup_{j=0}^{t-1} S_j = \mathrm{Fin}\, k$ and $|S_j| = \alpha$ for all $j$, we have
$k \le t\alpha$. -/
theorem le_mul_of_biUnion_eq_univ {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hS : ∀ j : Fin t, (S j).card = α) :
    k ≤ t * α := by
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.biUnion S).card := by rw [hcov]
    _ ≤ ∑ i : Fin t, (S i).card := Finset.card_biUnion_le
    _ = ∑ _i : Fin t, α := Finset.sum_congr rfl fun i _ ↦ hS i
    _ = t * α := by simp

/-- When $\bigcup_{j=0}^{t-1} S_j = \mathrm{Fin}\, k$, $|S_j| = \alpha$, and $0 < \alpha < k$, the
minimum row weight of the incidence matrix $M_0$ is strictly less than $t$:
$w_{\min}(M_0) < t$. -/
theorem minRowWeight_incidenceMatrix_lt_t {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) :
    minRowWeight (incidenceMatrix S) < t := by
  have hkle : k ≤ t * α := le_mul_of_biUnion_eq_univ hcov hS
  have ht : 0 < t := by rcases eq_or_ne t 0 with rfl | ht0 <;> omega
  have hmul := mul_minRowWeight_incidenceMatrix_le hS
  have hlt : t * α < k * t := Nat.mul_comm k t ▸ Nat.mul_lt_mul_of_pos_left hαk ht
  exact (Nat.mul_lt_mul_left (by omega : 0 < k)).mp (hmul.trans_lt hlt)

/-- For any $k \times t$ binary matrix $A$, the maximum minimal-row repetition number satisfies
$\Gamma(A) \le k$. -/
theorem maxMinRowRepetition_le_k {k t : ℕ} (A : Matrix (Fin k) (Fin t) Bool) :
    maxMinRowRepetition A ≤ k := by
  rw [maxMinRowRepetition_def, Finset.sup_le_iff]
  intro i _; rw [rowRepetition_def]
  exact (Finset.univ.filter _).card_le_univ.trans (by simp)

/-- For any incidence matrix $M_0$, the maximum minimal-row repetition number satisfies
$\Gamma(M_0) \le k$, and when $k > 0$, $k - \Gamma(M_0) < k$. -/
theorem maxMinRowRepetition_incidenceMatrix_le_k {k t : ℕ} (S : Fin t → Finset (Fin k)) :
    maxMinRowRepetition (incidenceMatrix S) ≤ k :=
  maxMinRowRepetition_le_k (incidenceMatrix S)

/-- When $\bigcup_{j=0}^{t-1} S_j = \mathrm{Fin}\, k$ and $|S_j| = \alpha$ for all $j$, every
minimal-weight row of $M_0$ has repetition number at most $\alpha$, so $\Gamma(M_0) \le \alpha$. -/
theorem maxMinRowRepetition_incidenceMatrix_le_alpha {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hS : ∀ j : Fin t, (S j).card = α) :
    maxMinRowRepetition (incidenceMatrix S) ≤ α := by
  rw [maxMinRowRepetition_def, Finset.sup_le_iff]
  intro i₀ _
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (one_le_card_rowSupport_incidenceMatrix hcov i₀)
  rw [rowRepetition_def, ← hS j₀]
  exact Finset.card_le_card fun i hi ↦
    mem_rowSupport_incidenceMatrix_iff.mp ((Finset.mem_filter.mp hi).2.symm ▸ hj₀)

/-- **Appendix C, Claim 1 (first part)**: for $i_0 = t - w_{\min}(M_0)$,
$\xi_{M_0}(t - w_{\min}(M_0)) = k - \Gamma(M_0)$. -/
theorem minColUnionCard_incidenceMatrix_eq_sub_maxMinRowRepetition {k t : ℕ}
    {S : Fin t → Finset (Fin k)} (hk : 0 < k)
    (hw : minRowWeight (incidenceMatrix S) ≤ t) :
    minColUnionCard (incidenceMatrix S) (t - minRowWeight (incidenceMatrix S)) =
      k - maxMinRowRepetition (incidenceMatrix S) := by
  have hi₀ : t - minRowWeight (incidenceMatrix S) ≤ t := Nat.sub_le t _
  have hcompl_eq : ∀ {J : Finset (Fin t)},
      J.card = t - minRowWeight (incidenceMatrix S) →
      (J.biUnion (colSupport (incidenceMatrix S)))ᶜ =
        Finset.univ.filter (fun r : Fin k ↦ rowSupport (incidenceMatrix S) r = Jᶜ) := by
    intro J hJ
    have hJc : Jᶜ.card = minRowWeight (incidenceMatrix S) := by
      rw [Finset.card_compl, Fintype.card_fin, hJ]; omega
    ext r
    simp only [Finset.mem_compl, notMem_biUnion_colSupport_iff_rowSupport_subset_compl,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hsub ↦ Finset.eq_of_subset_of_card_le hsub
      (hJc.symm ▸ minRowWeight_le_card_rowSupport (incidenceMatrix S) r),
      fun heq ↦ heq ▸ Finset.Subset.refl _⟩
  apply le_antisymm
  · obtain ⟨r₀, hr₀_min, hr₀_rep⟩ :=
      exists_mem_minimalRows_rowRepetition_eq (incidenceMatrix S) hk
    let J : Finset (Fin t) := (rowSupport (incidenceMatrix S) r₀)ᶜ
    have hJcard : J.card = t - minRowWeight (incidenceMatrix S) := by
      rw [Finset.card_compl, Fintype.card_fin, mem_minimalRows_iff.mp hr₀_min]
    have hc := congrArg Finset.card (hcompl_eq hJcard)
    rw [compl_compl, ← rowRepetition_def, hr₀_rep, Finset.card_compl, Fintype.card_fin] at hc
    have hle : (J.biUnion (colSupport (incidenceMatrix S))).card ≤ k :=
      (J.biUnion (colSupport (incidenceMatrix S))).card_le_univ.trans (by simp)
    have hJbi : (J.biUnion (colSupport (incidenceMatrix S))).card =
        k - maxMinRowRepetition (incidenceMatrix S) := by omega
    exact hJbi ▸ minColUnionCard_le_card_biUnion (incidenceMatrix S) hJcard
  · rw [le_minColUnionCard_iff (incidenceMatrix S) hi₀]
    intro J hJcard
    have hc := congrArg Finset.card (hcompl_eq hJcard)
    rw [Finset.card_compl, Fintype.card_fin] at hc
    have hle_univ : (J.biUnion (colSupport (incidenceMatrix S))).card ≤ k :=
      (J.biUnion (colSupport (incidenceMatrix S))).card_le_univ.trans (by simp)
    by_cases hne :
        (Finset.univ.filter (fun r : Fin k ↦ rowSupport (incidenceMatrix S) r = Jᶜ)).Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      rw [Finset.mem_filter] at hr₀
      have hJc : Jᶜ.card = minRowWeight (incidenceMatrix S) := by
        rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega
      have hr₀_min : r₀ ∈ minimalRows (incidenceMatrix S) := by
        rw [mem_minimalRows_iff, hr₀.2, hJc]
      have hfilter_eq : (Finset.univ.filter (fun r : Fin k ↦
          rowSupport (incidenceMatrix S) r = Jᶜ)).card =
            rowRepetition (incidenceMatrix S) r₀ := by rw [rowRepetition_def, hr₀.2]
      have hrep_le := rowRepetition_le_maxMinRowRepetition hr₀_min
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty] at hc; omega

/-- **Appendix C, Claim 1 (second part)**: for every $i$ satisfying
$t - w_{\min}(M_0) + 1 \le i \le t$, we have $\xi_{M_0}(i) = k$. -/
theorem minColUnionCard_incidenceMatrix_eq_k_of_gt {k t : ℕ}
    {S : Fin t → Finset (Fin k)} (i : ℕ)
    (hi_lo : t - minRowWeight (incidenceMatrix S) + 1 ≤ i) (hi_hi : i ≤ t) :
    minColUnionCard (incidenceMatrix S) i = k := by
  apply le_antisymm (minColUnionCard_le_k (incidenceMatrix S) i)
  rw [le_minColUnionCard_iff (incidenceMatrix S) hi_hi]
  intro J hJcard
  have hbi_eq : J.biUnion (colSupport (incidenceMatrix S)) = Finset.univ := by
    ext r
    simp only [Finset.mem_univ, iff_true]
    by_contra hr_not
    have hsub :=
      (notMem_biUnion_colSupport_iff_rowSupport_subset_compl (incidenceMatrix S) J r).mp hr_not
    have hcard_le : (rowSupport (incidenceMatrix S) r).card ≤ Jᶜ.card := Finset.card_le_card hsub
    have hmin_le := minRowWeight_le_card_rowSupport (incidenceMatrix S) r
    rw [Finset.card_compl, Fintype.card_fin, hJcard] at hcard_le
    omega
  rw [hbi_eq, Finset.card_univ, Fintype.card_fin]

/-- The set of bucket indices $r \in \mathrm{Fin}\, t$ whose coordinate block
`bucketCoords t β r` intersects $J \subseteq \mathrm{Fin}(t\beta)$. -/
private def hitBuckets {t β : ℕ} (J : Finset (Fin (t * β))) : Finset (Fin t) :=
  Finset.univ.filter fun r : Fin t ↦ (J ∩ bucketCoords t β r).Nonempty

/-- Decomposition of $\bigcup_{j \in J} C_M(j)$ as $\bigcup_{r \in \text{hitBuckets}(J)} C_{M_0}(r)$
for any column subset $J \subseteq \mathrm{Fin}(t\beta)$. -/
private lemma biUnion_colSupport_indicatorMatrix_eq {k t β : ℕ}
    (S : Fin t → Finset (Fin k)) (J : Finset (Fin (t * β))) :
    J.biUnion (colSupport (indicatorMatrix β S)) =
      (hitBuckets J).biUnion (colSupport (incidenceMatrix S)) := by
  ext x
  simp only [Finset.mem_biUnion, hitBuckets, Finset.mem_filter, Finset.mem_univ, true_and,
    colSupport_incidenceMatrix]
  constructor
  · rintro ⟨j, hjJ, hx⟩
    have hj_mem : j ∈ Finset.univ.biUnion (bucketCoords t β) :=
      (biUnion_bucketCoords t β).symm ▸ Finset.mem_univ j
    rcases Finset.mem_biUnion.mp hj_mem with ⟨r, -, hjr⟩
    rw [colSupport_indicatorMatrix S hjr] at hx
    exact ⟨r, ⟨j, Finset.mem_inter.mpr ⟨hjJ, hjr⟩⟩, hx⟩
  · rintro ⟨r, ⟨j, hj_inter⟩, hx⟩
    rw [Finset.mem_inter] at hj_inter
    exact ⟨j, hj_inter.1, (colSupport_indicatorMatrix S hj_inter.2).symm ▸ hx⟩

/-- The cardinality of $J \subseteq \mathrm{Fin}(t\beta)$ is bounded above by
$|\text{hitBuckets}(J)| \cdot \beta$. -/
private lemma card_le_card_hitBuckets_mul {t β : ℕ} (J : Finset (Fin (t * β))) :
    J.card ≤ (hitBuckets J).card * β := by
  have hJ_eq : J = (hitBuckets J).biUnion (fun r ↦ J ∩ bucketCoords t β r) := by
    ext j
    simp only [Finset.mem_biUnion, hitBuckets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter]
    refine ⟨fun hjJ ↦ ?_, by rintro ⟨r, -, hjJ, -⟩; exact hjJ⟩
    have hj_mem : j ∈ Finset.univ.biUnion (bucketCoords t β) :=
      (biUnion_bucketCoords t β).symm ▸ Finset.mem_univ j
    rcases Finset.mem_biUnion.mp hj_mem with ⟨r, -, hjr⟩
    exact ⟨r, ⟨j, Finset.mem_inter.mpr ⟨hjJ, hjr⟩⟩, hjJ, hjr⟩
  calc J.card
      = ((hitBuckets J).biUnion (fun r ↦ J ∩ bucketCoords t β r)).card :=
        congrArg Finset.card hJ_eq
    _ ≤ ∑ r ∈ hitBuckets J, (J ∩ bucketCoords t β r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ hitBuckets J, β := Finset.sum_le_sum fun r _ ↦
        (Finset.card_le_card Finset.inter_subset_right).trans (card_bucketCoords t β r).le
    _ = (hitBuckets J).card * β := by simp

/-- **Appendix C, Claim 2**: for every $1 \le i \le t$ and every $\ell$ in the $i$-th bucket count
range $(i - 1)\beta + 1 \le \ell \le i\beta$, the minimum column-support union size of the
indicator matrix $M$ satisfies $\xi_M(\ell) = \xi_{M_0}(i)$. -/
theorem minColUnionCard_indicatorMatrix_eq_incidenceMatrix {k t β : ℕ}
    (S : Fin t → Finset (Fin k)) {i ℓ : ℕ}
    (hi1 : 1 ≤ i) (hit : i ≤ t)
    (hℓ_lo : (i - 1) * β + 1 ≤ ℓ) (hℓ_hi : ℓ ≤ i * β) :
    minColUnionCard (indicatorMatrix β S) ℓ = minColUnionCard (incidenceMatrix S) i := by
  have hβ : 0 < β := by rcases eq_or_ne β 0 with rfl | hβ0 <;> omega
  have hℓ_n : ℓ ≤ t * β := hℓ_hi.trans (Nat.mul_le_mul_right β hit)
  apply le_antisymm
  · obtain ⟨I, hIcard, hIeq⟩ := exists_card_biUnion_eq_minColUnionCard (incidenceMatrix S) hit
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    let I' := I.erase r₀
    have hI'card : I'.card = i - 1 := by rw [Finset.card_erase_of_mem hr₀, hIcard]
    let B' : Finset (Fin (t * β)) := I'.biUnion (bucketCoords t β)
    have hB'card : B'.card = (i - 1) * β := by
      rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ disjoint_bucketCoords hne)]
      simp [card_bucketCoords, hI'card]
    have hdisj_B' : Disjoint B' (bucketCoords t β r₀) := by
      rw [Finset.disjoint_biUnion_left]
      exact fun r hr ↦ disjoint_bucketCoords (Finset.ne_of_mem_erase hr)
    have hrem_le : ℓ - (i - 1) * β ≤ (bucketCoords t β r₀).card := by
      rw [card_bucketCoords]
      have : i * β = (i - 1) * β + β := by
        calc i * β = (i - 1 + 1) * β := by rw [Nat.sub_add_cancel hi1]
          _ = (i - 1) * β + β := by ring
      omega
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hrem_le
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    let J : Finset (Fin (t * β)) := B' ∪ K
    have hJcard : J.card = ℓ := by
      rw [Finset.card_union_of_disjoint (Disjoint.mono_right hKsub hdisj_B'), hB'card, hKcard]
      omega
    have hhit_eq : hitBuckets J = I := by
      ext r
      simp only [hitBuckets, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        rw [Finset.mem_inter] at hj
        rcases Finset.mem_union.mp hj.1 with hjB' | hjK
        · rcases Finset.mem_biUnion.mp hjB' with ⟨r', hr'I', hjr'⟩
          by_cases hrr' : r = r'
          · exact hrr' ▸ Finset.mem_of_mem_erase hr'I'
          · exact (Finset.disjoint_left.mp (disjoint_bucketCoords hrr') hj.2 hjr').elim
        · by_cases hrr₀ : r = r₀
          · exact hrr₀ ▸ hr₀
          · exact (Finset.disjoint_left.mp (disjoint_bucketCoords hrr₀) hj.2 (hKsub hjK)).elim
      · intro hrI
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          obtain ⟨j, hjK⟩ := hKne
          exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hjK, hKsub hjK⟩⟩
        · obtain ⟨j, hjr⟩ := Finset.card_pos.mp ((card_bucketCoords t β r).symm ▸ hβ)
          refine ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ?_, hjr⟩⟩
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_erase.mpr ⟨hrr₀, hrI⟩, hjr⟩
    calc minColUnionCard (indicatorMatrix β S) ℓ
        ≤ (J.biUnion (colSupport (indicatorMatrix β S))).card :=
          minColUnionCard_le_card_biUnion (indicatorMatrix β S) hJcard
      _ = (I.biUnion (colSupport (incidenceMatrix S))).card := by
          rw [biUnion_colSupport_indicatorMatrix_eq, hhit_eq]
      _ = minColUnionCard (incidenceMatrix S) i := hIeq
  · rw [le_minColUnionCard_iff (indicatorMatrix β S) hℓ_n]
    intro J hJcard
    have hcard_mul : (i - 1) * β < (hitBuckets J).card * β := by
      have hle := card_le_card_hitBuckets_mul J; omega
    have hi_le_hit : i ≤ (hitBuckets J).card := by
      have hlt := (Nat.mul_lt_mul_right hβ).mp hcard_mul; omega
    have hhit_le_t : (hitBuckets J).card ≤ t := (hitBuckets J).card_le_univ.trans (by simp)
    calc minColUnionCard (incidenceMatrix S) i
        ≤ minColUnionCard (incidenceMatrix S) (hitBuckets J).card :=
          minColUnionCard_mono (incidenceMatrix S) hi_le_hit hhit_le_t
      _ ≤ ((hitBuckets J).biUnion (colSupport (incidenceMatrix S))).card :=
          minColUnionCard_le_card_biUnion (incidenceMatrix S) rfl
      _ = (J.biUnion (colSupport (indicatorMatrix β S))).card := by
          rw [biUnion_colSupport_indicatorMatrix_eq]

/-- Bucket interval bounds for $i = \lfloor (m - 1) / \beta \rfloor + 1$ when $\beta > 0$ and
$m \ge 1$. -/
private lemma div_beta_succ_bounds {β m : ℕ} (hβ : 0 < β) (hm : 1 ≤ m) :
    ((m - 1) / β) * β + 1 ≤ m ∧
    ((m - 1) / β + 1 - 1) * β + 1 ≤ m ∧
    m ≤ ((m - 1) / β + 1) * β := by
  have hdiv_mod : ((m - 1) / β) * β + (m - 1) % β = m - 1 :=
    Nat.mul_comm _ _ ▸ Nat.div_add_mod (m - 1) β
  have hmod_lt : (m - 1) % β < β := Nat.mod_lt (m - 1) hβ
  have hsub : (m - 1) / β + 1 - 1 = (m - 1) / β := Nat.add_sub_cancel _ 1
  have hexp : ((m - 1) / β + 1) * β = ((m - 1) / β) * β + β := by ring
  rw [hsub]; omega

/-- Evaluation of $\xi_M(i_0\beta) = \xi_{M_0}(i_0) = k - \Gamma(M_0)$ for
$i_0 = t - w_{\min}(M_0)$. -/
private lemma minColUnionCard_indicatorMatrix_mul_eq {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) (hβ : 0 < β) :
    minColUnionCard (indicatorMatrix β S) ((t - minRowWeight (incidenceMatrix S)) * β) =
      minColUnionCard (incidenceMatrix S) (t - minRowWeight (incidenceMatrix S)) ∧
    minColUnionCard (incidenceMatrix S) (t - minRowWeight (incidenceMatrix S)) =
      k - maxMinRowRepetition (incidenceMatrix S) := by
  have hk : 0 < k := lt_trans hα hαk
  have hw_lt := minRowWeight_incidenceMatrix_lt_t hcov hS hα hαk
  have hi₀1 : 1 ≤ t - minRowWeight (incidenceMatrix S) := by omega
  have hi₀t : t - minRowWeight (incidenceMatrix S) ≤ t := Nat.sub_le t _
  have hi₀_lo : (t - minRowWeight (incidenceMatrix S) - 1) * β + 1 ≤
      (t - minRowWeight (incidenceMatrix S)) * β := by
    have hexp : (t - minRowWeight (incidenceMatrix S)) * β =
        (t - minRowWeight (incidenceMatrix S) - 1) * β + β := by
      calc (t - minRowWeight (incidenceMatrix S)) * β
          = (t - minRowWeight (incidenceMatrix S) - 1 + 1) * β := by
            rw [Nat.sub_add_cancel hi₀1]
        _ = (t - minRowWeight (incidenceMatrix S) - 1) * β + β := by ring
    omega
  exact ⟨minColUnionCard_indicatorMatrix_eq_incidenceMatrix S hi₀1 hi₀t hi₀_lo le_rfl,
    minColUnionCard_incidenceMatrix_eq_sub_maxMinRowRepetition hk (le_of_lt hw_lt)⟩

/-- When $|S_j| = \alpha$ for all $j \in \mathrm{Fin}\, t$, we have
$\xi_{M_0}(i) \le i\alpha$ for every $i \le t$. -/
theorem minColUnionCard_incidenceMatrix_le_mul {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ j : Fin t, (S j).card = α) {i : ℕ} (hi : i ≤ t) :
    minColUnionCard (incidenceMatrix S) i ≤ i * α := by
  obtain ⟨J, hJcard, -⟩ := exists_card_biUnion_eq_minColUnionCard (incidenceMatrix S) hi
  calc minColUnionCard (incidenceMatrix S) i
      ≤ (J.biUnion (colSupport (incidenceMatrix S))).card :=
        minColUnionCard_le_card_biUnion (incidenceMatrix S) hJcard
    _ ≤ ∑ j ∈ J, (colSupport (incidenceMatrix S) j).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ J, α := Finset.sum_congr rfl fun j _ ↦ card_colSupport_incidenceMatrix hS j
    _ = i * α := by simp [hJcard]

/-- Step bound for $\xi_{M_0}$: when $|S_j| = \alpha$ for all $j \in \mathrm{Fin}\, t$ and
$i < t$, we have $\xi_{M_0}(i + 1) - \xi_{M_0}(i) \le \alpha$. -/
theorem minColUnionCard_incidenceMatrix_succ_sub_le {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ j : Fin t, (S j).card = α) {i : ℕ} (hi : i < t) :
    minColUnionCard (incidenceMatrix S) (i + 1) - minColUnionCard (incidenceMatrix S) i ≤ α := by
  obtain ⟨J', hJ'card, hJ'eq⟩ :=
    exists_card_biUnion_eq_minColUnionCard (incidenceMatrix S) (le_of_lt hi)
  have hcompl_ne : J'ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hJ'card]; omega
  obtain ⟨j₀, hj₀⟩ := hcompl_ne
  rw [Finset.mem_compl] at hj₀
  let J := insert j₀ J'
  have hJcard : J.card = i + 1 := by rw [Finset.card_insert_of_notMem hj₀, hJ'card]
  have hbi : (J.biUnion (colSupport (incidenceMatrix S))).card ≤
      α + minColUnionCard (incidenceMatrix S) i := by
    rw [Finset.biUnion_insert]
    exact (Finset.card_union_le _ _).trans
      (by rw [card_colSupport_incidenceMatrix hS j₀, hJ'eq])
  have hle := (minColUnionCard_le_card_biUnion (incidenceMatrix S) hJcard).trans hbi
  omega

/-- Monotonicity of $i\beta - \xi_{M_0}(i)$ for $i \le i_0 \le t$ when $|S_j| = \alpha \le \beta$.
-/
private lemma mul_sub_minColUnionCard_incidenceMatrix_mono {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)} (hS : ∀ j : Fin t, (S j).card = α) (hαβ : α ≤ β)
    {i i₀ : ℕ} (hii₀ : i ≤ i₀) (hi₀t : i₀ ≤ t) :
    i * β - minColUnionCard (incidenceMatrix S) i ≤
      i₀ * β - minColUnionCard (incidenceMatrix S) i₀ := by
  induction hii₀ with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hmt : m < t := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hi₀t
    have hstep := minColUnionCard_incidenceMatrix_succ_sub_le hS hmt
    have hle_mul : minColUnionCard (incidenceMatrix S) m ≤ m * β :=
      (minColUnionCard_incidenceMatrix_le_mul hS (le_of_lt hmt)).trans
        (Nat.mul_le_mul_left m hαβ)
    have hexp : (m + 1) * β = m * β + β := by ring
    have hm_le : m * β - minColUnionCard (incidenceMatrix S) m ≤
        (m + 1) * β - minColUnionCard (incidenceMatrix S) (m + 1) := by omega
    exact (ih (le_of_lt hmt)).trans hm_le

/-- **Appendix C, Claim 3**: for $i_0 = t - w_{\min}(M_0)$ and every
$1 \le \ell' \le i_0\beta$,
$$\ell' - \xi_M(\ell') \le i_0\beta - \xi_M(i_0\beta).$$ -/
theorem sub_minColUnionCard_indicatorMatrix_le {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β)
    {ℓ' : ℕ} (hℓ'1 : 1 ≤ ℓ')
    (hℓ'hi : ℓ' ≤ (t - minRowWeight (incidenceMatrix S)) * β) :
    ℓ' - minColUnionCard (indicatorMatrix β S) ℓ' ≤
      (t - minRowWeight (incidenceMatrix S)) * β -
        minColUnionCard (indicatorMatrix β S)
          ((t - minRowWeight (incidenceMatrix S)) * β) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hi₀t : t - minRowWeight (incidenceMatrix S) ≤ t := Nat.sub_le t _
  obtain ⟨hℓ'_div, hℓ'_lo, hℓ'_hi⟩ := div_beta_succ_bounds hβ hℓ'1
  have hii₀ : (ℓ' - 1) / β + 1 ≤ t - minRowWeight (incidenceMatrix S) := by
    have hmul : ((ℓ' - 1) / β) * β < (t - minRowWeight (incidenceMatrix S)) * β := by omega
    have hlt := (Nat.mul_lt_mul_right hβ).mp hmul; omega
  have hit : (ℓ' - 1) / β + 1 ≤ t := hii₀.trans hi₀t
  rw [minColUnionCard_indicatorMatrix_eq_incidenceMatrix S
      (Nat.le_add_left 1 _) hit hℓ'_lo hℓ'_hi,
    (minColUnionCard_indicatorMatrix_mul_eq hcov hS hα hαk hβ).1]
  exact (Nat.sub_le_sub_right hℓ'_hi _).trans
    (mul_sub_minColUnionCard_incidenceMatrix_mono hS hαβ hii₀ hi₀t)

/-- The indicator threshold
$\delta_0 = (t - w_{\min}(M_0))\beta - (k - \Gamma(M_0)) = i_0\beta - \xi_{M_0}(i_0)$
characterizing the exact minimum column-support slack of `indicatorMatrix β S`. -/
def indicatorThreshold (β : ℕ) {k t : ℕ} (S : Fin t → Finset (Fin k)) : ℕ :=
  (t - minRowWeight (incidenceMatrix S)) * β -
    (k - maxMinRowRepetition (incidenceMatrix S))

/-- Defining equation for `indicatorThreshold`. -/
theorem indicatorThreshold_def (β : ℕ) {k t : ℕ} (S : Fin t → Finset (Fin k)) :
    indicatorThreshold β S =
      (t - minRowWeight (incidenceMatrix S)) * β -
        (k - maxMinRowRepetition (incidenceMatrix S)) := by rfl

/-- Under $|S_j| = \alpha$ and $0 < \alpha < k$, we have
$k - \Gamma(M_0) \le (t - w_{\min}(M_0))\alpha$. -/
theorem sub_maxMinRowRepetition_le_mul_alpha {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ j : Fin t, (S j).card = α) (hα : 0 < α) (hαk : α < k) :
    k - maxMinRowRepetition (incidenceMatrix S) ≤
      (t - minRowWeight (incidenceMatrix S)) * α := by
  have hk : 0 < k := lt_trans hα hαk
  by_cases hw : minRowWeight (incidenceMatrix S) ≤ t
  · rw [← minColUnionCard_incidenceMatrix_eq_sub_maxMinRowRepetition hk hw]
    exact minColUnionCard_incidenceMatrix_le_mul hS (Nat.sub_le t _)
  · have hmul := mul_minRowWeight_incidenceMatrix_le hS
    have h1 : t * k < k * minRowWeight (incidenceMatrix S) :=
      Nat.mul_comm t k ▸ Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hw) hk
    have h2 : t * α ≤ t * k := Nat.mul_le_mul_left t (le_of_lt hαk)
    omega

/-- Under $|S_j| = \alpha \le \beta$ and $0 < \alpha < k$, we have
$k - \Gamma(M_0) \le (t - w_{\min}(M_0))\beta$. -/
theorem sub_maxMinRowRepetition_le_mul_beta {k t α β : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ j : Fin t, (S j).card = α) (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β) :
    k - maxMinRowRepetition (incidenceMatrix S) ≤
      (t - minRowWeight (incidenceMatrix S)) * β :=
  (sub_maxMinRowRepetition_le_mul_alpha hS hα hαk).trans (Nat.mul_le_mul_left _ hαβ)

/-- Under $\bigcup_{j=0}^{t-1} S_j = \mathrm{Fin}\, k$, $|S_j| = \alpha \le \beta$, and
$0 < \alpha < k$, the maximum minimal-row repetition satisfies
$\Gamma(M_0) \le w_{\min}(M_0)\beta$. -/
theorem maxMinRowRepetition_le_minRowWeight_mul_beta {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β) :
    maxMinRowRepetition (incidenceMatrix S) ≤ minRowWeight (incidenceMatrix S) * β := by
  have hw1 := one_le_minRowWeight_incidenceMatrix hcov (lt_trans hα hαk)
  calc maxMinRowRepetition (incidenceMatrix S)
      ≤ α := maxMinRowRepetition_incidenceMatrix_le_alpha hcov hS
    _ ≤ β := hαβ
    _ = 1 * β := (Nat.one_mul β).symm
    _ ≤ minRowWeight (incidenceMatrix S) * β := Nat.mul_le_mul_right β hw1

/-- The indicator threshold $\delta_0$ satisfies $\delta_0 \le t\beta - k$. -/
theorem indicatorThreshold_le {k t α β : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β) :
    indicatorThreshold β S ≤ t * β - k := by
  rw [indicatorThreshold_def]
  have hw_lt := minRowWeight_incidenceMatrix_lt_t hcov hS hα hαk
  have hsub_le := sub_maxMinRowRepetition_le_mul_beta hS hα hαk hαβ
  have hrep_le := maxMinRowRepetition_le_minRowWeight_mul_beta hcov hS hα hαk hαβ
  have hrep_k := maxMinRowRepetition_incidenceMatrix_le_k S
  have hsplit : (t - minRowWeight (incidenceMatrix S)) * β +
      minRowWeight (incidenceMatrix S) * β = t * β := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hw_lt)]
  omega

/-- Exact distance-formula identity for the indicator threshold $\delta_0$:
$$t\beta - k + 1 - \delta_0 = w_{\min}(M_0)\beta - \Gamma(M_0) + 1.$$ -/
theorem sub_indicatorThreshold_eq {k t α β : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β) :
    t * β - k + 1 - indicatorThreshold β S =
      minRowWeight (incidenceMatrix S) * β - maxMinRowRepetition (incidenceMatrix S) + 1 := by
  rw [indicatorThreshold_def]
  have hw_lt := minRowWeight_incidenceMatrix_lt_t hcov hS hα hαk
  have hsub_le := sub_maxMinRowRepetition_le_mul_beta hS hα hαk hαβ
  have hrep_le := maxMinRowRepetition_le_minRowWeight_mul_beta hcov hS hα hαk hαβ
  have hrep_k := maxMinRowRepetition_incidenceMatrix_le_k S
  have hsplit : (t - minRowWeight (incidenceMatrix S)) * β +
      minRowWeight (incidenceMatrix S) * β = t * β := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hw_lt)]
  omega

/-- **Appendix C, Claim 4 (sufficiency)**: the indicator matrix `indicatorMatrix β S` satisfies
`HasColSupportBound (indicatorMatrix β S) (indicatorThreshold β S)`. -/
theorem hasColSupportBound_indicatorThreshold {k t α β : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β) :
    HasColSupportBound (indicatorMatrix β S) (indicatorThreshold β S) := by
  apply hasColSupportBound_of_forall_le_minColUnionCard
  intro ℓ hℓ1 hℓk
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  obtain ⟨hξ1, hξ2⟩ := minColUnionCard_indicatorMatrix_mul_eq hcov hS hα hαk hβ
  have hξ_i₀ := hξ1.trans hξ2
  by_cases hle : ℓ + indicatorThreshold β S ≤ (t - minRowWeight (incidenceMatrix S)) * β
  · have hclaim3 := sub_minColUnionCard_indicatorMatrix_le hcov hS hα hαk hαβ
      (by omega : 1 ≤ ℓ + indicatorThreshold β S) hle
    rw [hξ_i₀, ← indicatorThreshold_def] at hclaim3; omega
  · have hkle : k ≤ t * β :=
      (le_mul_of_biUnion_eq_univ hcov hS).trans (Nat.mul_le_mul_left t hαβ)
    have hδ₀_le := indicatorThreshold_le hcov hS hα hαk hαβ
    obtain ⟨hdiv, hlo, hhi⟩ := div_beta_succ_bounds hβ (by omega : 1 ≤ ℓ + indicatorThreshold β S)
    have hi_lo : t - minRowWeight (incidenceMatrix S) + 1 ≤
        (ℓ + indicatorThreshold β S - 1) / β + 1 := by
      have hmul : (t - minRowWeight (incidenceMatrix S)) * β <
          ((ℓ + indicatorThreshold β S - 1) / β + 1) * β := by omega
      have hlt := (Nat.mul_lt_mul_right hβ).mp hmul; omega
    have hit : (ℓ + indicatorThreshold β S - 1) / β + 1 ≤ t := by
      have hmul : ((ℓ + indicatorThreshold β S - 1) / β) * β < t * β := by omega
      have hlt := (Nat.mul_lt_mul_right hβ).mp hmul; omega
    rw [minColUnionCard_indicatorMatrix_eq_incidenceMatrix S (by omega) hit hlo hhi,
      minColUnionCard_incidenceMatrix_eq_k_of_gt _ hi_lo hit]
    exact hℓk

/-- **Appendix C, Claim 4 (minimality)**: no $\delta' < \delta_0$ satisfies
`HasColSupportBound (indicatorMatrix β S) δ'`. -/
theorem not_hasColSupportBound_of_lt_indicatorThreshold {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hS : ∀ j : Fin t, (S j).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β) :
    ∀ δ' < indicatorThreshold β S, ¬ HasColSupportBound (indicatorMatrix β S) δ' := by
  intro δ' hδ' hbound
  have hk : 0 < k := lt_trans hα hαk
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  obtain ⟨hξ1, hξ2⟩ := minColUnionCard_indicatorMatrix_mul_eq hcov hS hα hαk hβ
  have hξ_i₀ := hξ1.trans hξ2
  have hsub_le := sub_maxMinRowRepetition_le_mul_beta hS hα hαk hαβ
  have hrep_pos := one_le_maxMinRowRepetition (incidenceMatrix S) hk
  rw [indicatorThreshold_def] at hδ'
  have hi₀β_le : (t - minRowWeight (incidenceMatrix S)) * β ≤ t * β :=
    Nat.mul_le_mul_right β (Nat.sub_le t _)
  by_cases hcase : (t - minRowWeight (incidenceMatrix S)) * β - δ' ≤ k
  · have hℓ1 : 1 ≤ (t - minRowWeight (incidenceMatrix S)) * β - δ' := by omega
    have hℓδ' : (t - minRowWeight (incidenceMatrix S)) * β - δ' + δ' =
        (t - minRowWeight (incidenceMatrix S)) * β := by omega
    have hle := le_minColUnionCard_of_hasColSupportBound hbound hℓ1 hcase (hℓδ'.symm ▸ hi₀β_le)
    rw [hℓδ', hξ_i₀] at hle; omega
  · have hgt : k + δ' < (t - minRowWeight (incidenceMatrix S)) * β := by omega
    have hle_k := le_minColUnionCard_of_hasColSupportBound hbound (by omega : 1 ≤ k) le_rfl
      ((le_of_lt hgt).trans hi₀β_le)
    have hmono := minColUnionCard_mono (indicatorMatrix β S) (le_of_lt hgt) hi₀β_le
    rw [hξ_i₀] at hmono
    have : k ≤ k - maxMinRowRepetition (incidenceMatrix S) := hle_k.trans hmono
    omega

end AppendixC

/-! ### 3. Section III Combinatorial Upper Bound for Theorem 4 -/

section SectionIIIBound

/-- When $t\alpha = sk + r$ with $0 \le r < k$ and $|S_j| = \alpha$ for all
$j \in \mathrm{Fin}\, t$, the minimum row weight of the incidence matrix $M_0$ satisfies
$w_{\min}(M_0) \le \lfloor t\alpha / k \rfloor = s$. -/
theorem minRowWeight_incidenceMatrix_le_s {k t α s r : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ i : Fin t, (S i).card = α) (hr : r < k) (htα : t * α = s * k + r) :
    minRowWeight (incidenceMatrix S) ≤ s := by
  have hmul := htα ▸ mul_minRowWeight_incidenceMatrix_le hS
  by_contra hgt
  have h1 : k * (s + 1) ≤ k * minRowWeight (incidenceMatrix S) :=
    Nat.mul_le_mul_left k (by omega)
  have hexp : k * (s + 1) = s * k + k := by ring
  omega

/-- When $t\alpha = sk + r$ with $0 < \alpha < k$, $1 \le s$, and $r < k$, we have $s + 1 \le t$. -/
theorem succ_le_t_of_mul_eq {k t α s r : ℕ} (hα : 0 < α) (hαk : α < k)
    (hs : 1 ≤ s) (htα : t * α = s * k + r) :
    s + 1 ≤ t := by
  have hα_le : α ≤ k - 1 := by omega
  have ht_pos : 0 < t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · rcases Nat.mul_eq_zero.mp (by omega : s * k = 0) with hs0 | hk0 <;> omega
    · omega
  have h1 : s * k ≤ t * (k - 1) :=
    (Nat.le_add_right _ r).trans (htα.symm ▸ Nat.mul_le_mul_left t hα_le)
  by_contra hge
  have h2 : t * k ≤ s * k := Nat.mul_le_mul_right k (by omega)
  have h3 : t * (k - 1) + t = t * k := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  omega

/-- For $t\alpha = sk + r$ with $0 < \alpha < k$, $1 \le s$, and $r < k$,
$$\left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil \le \alpha.$$ -/
theorem ceil_sub_div_choose_le_alpha {k t α s r : ℕ}
    (hα : 0 < α) (hαk : α < k) (hs : 1 ≤ s) (htα : t * α = s * k + r) :
    ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ ≤ α := by
  have hst1 : s + 1 ≤ t := succ_le_t_of_mul_eq hα hαk hs htα
  have hchoose_pos : 0 < Nat.choose t s := Nat.choose_pos (le_of_lt hst1)
  have hchoose_prev_pos : 1 ≤ Nat.choose (t - 1) (s - 1) :=
    Nat.choose_pos (by omega : s - 1 ≤ t - 1)
  have hchoose_id : s * Nat.choose t s = t * Nat.choose (t - 1) (s - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (t - 1) (s - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel hs] at h1
    linarith
  have hmul_le : s * (k - r) ≤ s * (α * Nat.choose t s) := by
    calc s * (k - r)
        ≤ s * k + r := (Nat.mul_le_mul_left s (Nat.sub_le k r)).trans (Nat.le_add_right _ _)
      _ ≤ (s * k + r) * Nat.choose (t - 1) (s - 1) :=
          (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hchoose_prev_pos)
      _ = α * (t * Nat.choose (t - 1) (s - 1)) := by rw [← htα]; ring
      _ = s * (α * Nat.choose t s) := by rw [← hchoose_id]; ring
  have hkr_le : k - r ≤ α * Nat.choose t s :=
    (Nat.mul_le_mul_left_iff (by omega : 0 < s)).mp hmul_le
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  exact_mod_cast hkr_le

/-- **Section III Combinatorial Distance Bound**: for any bucket family
$S : \mathrm{Fin}\, t \to \mathrm{Finset}(\mathrm{Fin}\, k)$ covering $\mathrm{Fin}\, k$ with
$|S_i| = \alpha$, $0 < \alpha < k$, $\alpha \le \beta$, $1 \le s$, $r < k$, and
$t\alpha = sk + r$, the incidence matrix $M_0$ satisfies
$$w_{\min}(M_0)\beta - \Gamma(M_0) + 1 \le
  s\beta - \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil + 1.$$ -/
theorem incidenceMatrix_distance_bound_le
    {k t α β s r : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α ≤ β)
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r) :
    minRowWeight (incidenceMatrix S) * β - maxMinRowRepetition (incidenceMatrix S) + 1 ≤
      s * β - ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ + 1 := by
  have hk : 0 < k := lt_trans hα hαk
  have hw1 := one_le_minRowWeight_incidenceMatrix hcov hk
  have hw_le_s := minRowWeight_incidenceMatrix_le_s hS hr htα
  have hceil_le_β := (ceil_sub_div_choose_le_alpha hα hαk hs htα).trans hαβ
  have hrep_pos := one_le_maxMinRowRepetition (incidenceMatrix S) hk
  rcases eq_or_lt_of_le hw_le_s with hw_eq | hw_lt
  · have hsplit_sum :
        (∑ i ∈ minimalRows (incidenceMatrix S), (rowSupport (incidenceMatrix S) i).card) +
          (∑ i ∈ (minimalRows (incidenceMatrix S))ᶜ, (rowSupport (incidenceMatrix S) i).card) =
          s * k + r := by
      rw [Finset.sum_add_sum_compl, sum_card_rowSupport_incidenceMatrix hS, htα]
    have hsum_min :
        ∑ i ∈ minimalRows (incidenceMatrix S), (rowSupport (incidenceMatrix S) i).card =
          (minimalRows (incidenceMatrix S)).card * s := by
      rw [Finset.sum_congr rfl fun i hi ↦ (mem_minimalRows_iff.mp hi).trans hw_eq,
        Finset.sum_const, smul_eq_mul]
    have hsum_compl :
        ((minimalRows (incidenceMatrix S))ᶜ).card * (s + 1) ≤
          ∑ i ∈ (minimalRows (incidenceMatrix S))ᶜ, (rowSupport (incidenceMatrix S) i).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_compl, mem_minimalRows_iff] at hi
      have hle := minRowWeight_le_card_rowSupport (incidenceMatrix S) i; omega
    have hcompl_card :
        ((minimalRows (incidenceMatrix S))ᶜ).card = k - (minimalRows (incidenceMatrix S)).card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hmin_le_k : (minimalRows (incidenceMatrix S)).card ≤ k :=
      (minimalRows (incidenceMatrix S)).card_le_univ.trans (by simp)
    have hkr_le_Ns : k - r ≤ (minimalRows (incidenceMatrix S)).card := by
      have hlin : (minimalRows (incidenceMatrix S)).card * s +
          (k - (minimalRows (incidenceMatrix S)).card) * (s + 1) ≤ s * k + r := by
        rw [← hcompl_card, ← hsum_min, ← hsplit_sum]
        exact Nat.add_le_add_left hsum_compl _
      have hid : (minimalRows (incidenceMatrix S)).card * s +
          (k - (minimalRows (incidenceMatrix S)).card) * (s + 1) =
            s * k + (k - (minimalRows (incidenceMatrix S)).card) := by zify [hmin_le_k]; ring
      omega
    have hNs_le_mul :
        (minimalRows (incidenceMatrix S)).card ≤
          maxMinRowRepetition (incidenceMatrix S) *
            ((minimalRows (incidenceMatrix S)).image (rowSupport (incidenceMatrix S))).card := by
      refine Finset.card_le_mul_card_image (minimalRows (incidenceMatrix S))
        (maxMinRowRepetition (incidenceMatrix S)) fun R hR ↦ ?_
      rcases Finset.mem_image.mp hR with ⟨i, hi_min, rfl⟩
      have hsub_f := Finset.filter_subset_filter
        (fun i' ↦ rowSupport (incidenceMatrix S) i' = rowSupport (incidenceMatrix S) i)
        (Finset.subset_univ (minimalRows (incidenceMatrix S)))
      have hcard_le :
          ((minimalRows (incidenceMatrix S)).filter
            (fun i' ↦ rowSupport (incidenceMatrix S) i' = rowSupport (incidenceMatrix S) i)).card ≤
          rowRepetition (incidenceMatrix S) i := by
        rw [rowRepetition_def]; exact Finset.card_le_card hsub_f
      exact hcard_le.trans (rowRepetition_le_maxMinRowRepetition hi_min)
    have himg_le :
        ((minimalRows (incidenceMatrix S)).image (rowSupport (incidenceMatrix S))).card ≤
          Nat.choose t s := by
      have himg_sub :
          (minimalRows (incidenceMatrix S)).image (rowSupport (incidenceMatrix S)) ⊆
            (Finset.univ : Finset (Fin t)).powersetCard s := by
        intro R hR
        rcases Finset.mem_image.mp hR with ⟨i, hi_min, rfl⟩
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (mem_minimalRows_iff.mp hi_min).trans hw_eq⟩
      exact (Finset.card_le_card himg_sub).trans (by simp)
    have hkr_le_rep : k - r ≤ maxMinRowRepetition (incidenceMatrix S) * Nat.choose t s :=
      hkr_le_Ns.trans (hNs_le_mul.trans (Nat.mul_le_mul_left _ himg_le))
    have hchoose_pos : 0 < Nat.choose t s :=
      Nat.choose_pos (le_of_lt (succ_le_t_of_mul_eq hα hαk hs htα))
    have hceil_le_rep :
        ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ ≤
          maxMinRowRepetition (incidenceMatrix S) := by
      rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
      exact_mod_cast hkr_le_rep
    have hsb_pos : β ≤ s * β := Nat.le_mul_of_pos_left β (by omega)
    rw [hw_eq]; omega
  · have hw_le : minRowWeight (incidenceMatrix S) * β ≤ (s - 1) * β :=
      Nat.mul_le_mul_right β (by omega : minRowWeight (incidenceMatrix S) ≤ s - 1)
    have h1_le_wβ : β ≤ minRowWeight (incidenceMatrix S) * β := Nat.le_mul_of_pos_left β hw1
    have hexp : s * β = (s - 1) * β + β := by
      calc s * β = (s - 1 + 1) * β := by rw [Nat.sub_add_cancel hs]
        _ = (s - 1) * β + β := by ring
    omega

end SectionIIIBound

/-! ### 4. Appendix D & Section IV: Optimal Incidence Matrix Constructions -/

section OptimalConstructions

/-- The $k \times t$ binary matrix whose $i$-th row has support $R(i) \subseteq \mathrm{Fin}\, t$.
-/
private def matrixOfRows {k t : ℕ} (R : Fin k → Finset (Fin t)) : Matrix (Fin k) (Fin t) Bool :=
  Matrix.of fun i j ↦ decide (j ∈ R i)

@[simp]
private lemma rowSupport_matrixOfRows {k t : ℕ} (R : Fin k → Finset (Fin t)) (i : Fin k) :
    rowSupport (matrixOfRows R) i = R i := by ext j; simp [matrixOfRows]

private lemma colSupport_matrixOfRows {k t : ℕ} (R : Fin k → Finset (Fin t)) (j : Fin t) :
    colSupport (matrixOfRows R) j = Finset.univ.filter fun i : Fin k ↦ j ∈ R i := by
  ext i; simp [matrixOfRows]

/-- Column weight of the $j$-th column of a row configuration $R$. -/
private def colWeight {k t : ℕ} (R : Fin k → Finset (Fin t)) (j : Fin t) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ j ∈ R i).card

@[simp]
private lemma card_colSupport_matrixOfRows {k t : ℕ} (R : Fin k → Finset (Fin t)) (j : Fin t) :
    (colSupport (matrixOfRows R) j).card = colWeight R j := by
  rw [colSupport_matrixOfRows, colWeight]

private lemma sum_colWeight_eq_sum_card_row {k t : ℕ} (R : Fin k → Finset (Fin t)) :
    ∑ j : Fin t, colWeight R j = ∑ i : Fin k, (R i).card := by
  have h := (sum_card_rowSupport_eq_sum_card_colSupport (matrixOfRows R)).symm
  simp only [card_colSupport_matrixOfRows, rowSupport_matrixOfRows] at h
  exact h

/-- Column imbalance $\sum_{j \in \mathrm{Fin}\, t} \max(|C(j)| - \alpha, 0)$. -/
private def colImbalance {k t : ℕ} (α : ℕ) (R : Fin k → Finset (Fin t)) : ℕ :=
  ∑ j : Fin t, (colWeight R j - α)

private lemma colWeight_eq_of_colImbalance_eq_zero {k t α : ℕ}
    {R : Fin k → Finset (Fin t)} (hsum : ∑ j : Fin t, colWeight R j = t * α)
    (himb : colImbalance α R = 0) :
    ∀ j : Fin t, colWeight R j = α := by
  rw [colImbalance, Finset.sum_eq_zero_iff] at himb
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin t)), colWeight R j ≤ α := by
    intro j hj; have h0 := himb j hj; omega
  have hsum_eq : ∑ j : Fin t, colWeight R j = ∑ _j : Fin t, α := by
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact fun j ↦ (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq j (Finset.mem_univ j)

private lemma exists_lt_and_gt_of_colImbalance_pos {k t α : ℕ}
    {R : Fin k → Finset (Fin t)} (hsum : ∑ j : Fin t, colWeight R j = t * α)
    (himb : 0 < colImbalance α R) :
    ∃ j₁ j₂ : Fin t, colWeight R j₁ < α ∧ α < colWeight R j₂ := by
  have hne_zero : colImbalance α R ≠ 0 := Nat.ne_of_gt himb
  rw [colImbalance] at hne_zero
  obtain ⟨j₂, -, hj₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_zero
  have hj₂_gt : α < colWeight R j₂ := by omega
  by_contra hno
  have hge : ∀ j ∈ (Finset.univ : Finset (Fin t)), α ≤ colWeight R j :=
    fun j _ ↦ le_of_not_gt fun hlt ↦ hno ⟨j, j₂, hlt, hj₂_gt⟩
  have hlt : ∑ _j : Fin t, α < ∑ j : Fin t, colWeight R j :=
    Finset.sum_lt_sum hge ⟨j₂, Finset.mem_univ j₂, hj₂_gt⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hlt
  exact lt_irrefl _ hlt

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
  let f : Fin m ↪ Fin n := Fin.castLEEmb hm
  have hmap : Finset.univ.map f = Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨a, rfl⟩; exact a.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Appendix D valid row configuration: the first $m$ rows have weight $s$ and are pairwise
distinct, while the remaining $k - m$ rows have weight $s + 1$. -/
private def IsValidRowConfig (k t s m : ℕ) (R : Fin k → Finset (Fin t)) : Prop :=
  (∀ i : Fin k, i.1 < m → (R i).card = s) ∧
  (∀ i₁ i₂ : Fin k, i₁.1 < m → i₂.1 < m → R i₁ = R i₂ → i₁ = i₂) ∧
  (∀ i : Fin k, m ≤ i.1 → (R i).card = s + 1)

private lemma sum_colWeight_of_isValidRowConfig {k t s m : ℕ} {R : Fin k → Finset (Fin t)}
    (hm : m ≤ k) (hR : IsValidRowConfig k t s m R) :
    ∑ j : Fin t, colWeight R j = m * s + (k - m) * (s + 1) := by
  rw [sum_colWeight_eq_sum_card_row]
  let A := Finset.univ.filter fun i : Fin k ↦ i.1 < m
  have hAcard : A.card = m := card_filter_val_lt hm
  have hAc_card : Aᶜ.card = k - m := by rw [Finset.card_compl, Fintype.card_fin, hAcard]
  rw [← Finset.sum_add_sum_compl A]
  have hsumA : ∑ i ∈ A, (R i).card = m * s := by
    rw [Finset.sum_congr rfl fun i hi ↦ hR.1 i (Finset.mem_filter.mp hi).2,
      Finset.sum_const, hAcard, smul_eq_mul]
  have hsumAc : ∑ i ∈ Aᶜ, (R i).card = (k - m) * (s + 1) := by
    have hcongr : ∀ i ∈ Aᶜ, (R i).card = s + 1 := by
      intro i hi
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hR.2.2 i hi
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hAc_card, smul_eq_mul]
  rw [hsumA, hsumAc]

private lemma exists_isValidRowConfig {k t s m : ℕ}
    (hchoose : m ≤ Nat.choose t s) (hst1 : m < k → s + 1 ≤ t) :
    ∃ R : Fin k → Finset (Fin t), IsValidRowConfig k t s m R := by
  let P := (Finset.univ : Finset (Fin t)).powersetCard s
  have hPcard : P.card = Nat.choose t s := by simp [P]
  have hmP : m ≤ P.card := hPcard.symm ▸ hchoose
  let eP : Fin P.card ≃ ↥P := P.equivFin.symm
  let T₀ : Finset (Fin t) := Finset.univ.filter fun j : Fin t ↦ j.1 < s + 1
  let R : Fin k → Finset (Fin t) := fun i ↦
    if hi : i.1 < m then (eP ⟨i.1, hi.trans_le hmP⟩).1 else T₀
  refine ⟨R, fun i hi ↦ ?_, fun i₁ i₂ hi₁ hi₂ heq ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [R, hi, ↓reduceDIte]
    exact (Finset.mem_powersetCard.mp (eP ⟨i.1, hi.trans_le hmP⟩).2).2
  · simp only [R, hi₁, hi₂, ↓reduceDIte] at heq
    exact Fin.ext (congrArg (fun x : Fin P.card ↦ x.1) (eP.injective (Subtype.ext heq)))
  · have hnot : ¬ i.1 < m := not_lt.mpr hi
    simp only [R, hnot, ↓reduceDIte, T₀]
    exact card_filter_val_lt (hst1 (lt_of_le_of_lt hi i.2))

/-- Single 1-bit row modification replacing $j_2 \in R(i_0)$ by $j_1 \notin R(i_0)$ in row $i_0$.
-/
private def swapRow {k t : ℕ} (R : Fin k → Finset (Fin t))
    (i₀ : Fin k) (j₁ j₂ : Fin t) : Fin k → Finset (Fin t) :=
  Function.update R i₀ (insert j₁ ((R i₀).erase j₂))

private lemma card_swapRow {k t : ℕ} (R : Fin k → Finset (Fin t))
    {i₀ : Fin k} {j₁ j₂ : Fin t} (hj₁ : j₁ ∉ R i₀) (hj₂ : j₂ ∈ R i₀) (i : Fin k) :
    (swapRow R i₀ j₁ j₂ i).card = (R i).card := by
  by_cases hi : i = i₀
  · subst hi; simp only [swapRow, Function.update_self]
    have hnot : j₁ ∉ (R i).erase j₂ := fun h ↦ hj₁ (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hj₂]
    have hpos : 1 ≤ (R i).card := Finset.card_pos.mpr ⟨j₂, hj₂⟩; omega
  · simp [swapRow, hi]

private lemma colWeight_swapRow_j₁ {k t : ℕ} (R : Fin k → Finset (Fin t))
    {i₀ : Fin k} {j₁ j₂ : Fin t} (hj₁ : j₁ ∉ R i₀) :
    colWeight (swapRow R i₀ j₁ j₂) j₁ = colWeight R j₁ + 1 := by
  have hfilter :
      (Finset.univ.filter fun i : Fin k ↦ j₁ ∈ swapRow R i₀ j₁ j₂ i) =
        insert i₀ (Finset.univ.filter fun i : Fin k ↦ j₁ ∈ R i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = i₀
    · subst hi; simp [swapRow]
    · simp [swapRow, hi]
  have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin k ↦ j₁ ∈ R i) := by simp [hj₁]
  rw [colWeight, hfilter, Finset.card_insert_of_notMem hnot, colWeight]

private lemma colWeight_swapRow_j₂ {k t : ℕ} (R : Fin k → Finset (Fin t))
    {i₀ : Fin k} {j₁ j₂ : Fin t} (hj₁ : j₁ ∉ R i₀) (hj₂ : j₂ ∈ R i₀) :
    colWeight (swapRow R i₀ j₁ j₂) j₂ = colWeight R j₂ - 1 := by
  have hne : j₂ ≠ j₁ := fun h ↦ hj₁ (h ▸ hj₂)
  have hfilter :
      (Finset.univ.filter fun i : Fin k ↦ j₂ ∈ swapRow R i₀ j₁ j₂ i) =
        (Finset.univ.filter fun i : Fin k ↦ j₂ ∈ R i).erase i₀ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hi : i = i₀
    · subst hi; simp [swapRow, hne]
    · simp [swapRow, hi]
  have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ j₂ ∈ R i) := by simp [hj₂]
  rw [colWeight, hfilter, Finset.card_erase_of_mem hmem, colWeight]

private lemma colWeight_swapRow_of_ne {k t : ℕ} (R : Fin k → Finset (Fin t))
    (i₀ : Fin k) {j j₁ j₂ : Fin t} (h₁ : j ≠ j₁) (h₂ : j ≠ j₂) :
    colWeight (swapRow R i₀ j₁ j₂) j = colWeight R j := by
  rw [colWeight, colWeight]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i = i₀
  · subst hi; simp [swapRow, h₁, h₂]
  · simp [swapRow, hi]

private lemma colImbalance_swapRow {k t α : ℕ} (R : Fin k → Finset (Fin t))
    {i₀ : Fin k} {j₁ j₂ : Fin t} (hj₁ : j₁ ∉ R i₀) (hj₂ : j₂ ∈ R i₀)
    (hwt₁ : colWeight R j₁ < α) (hwt₂ : α < colWeight R j₂) :
    colImbalance α (swapRow R i₀ j₁ j₂) + 1 = colImbalance α R := by
  have hsum_R' : colImbalance α (swapRow R i₀ j₁ j₂) =
      (colWeight (swapRow R i₀ j₁ j₂) j₂ - α) +
        ∑ j ∈ (Finset.univ : Finset (Fin t)).erase j₂,
          (colWeight (swapRow R i₀ j₁ j₂) j - α) := by
    rw [colImbalance, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₂)]
  have hsum_R : colImbalance α R =
      (colWeight R j₂ - α) +
        ∑ j ∈ (Finset.univ : Finset (Fin t)).erase j₂, (colWeight R j - α) := by
    rw [colImbalance, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₂)]
  have herase_eq :
      ∑ j ∈ (Finset.univ : Finset (Fin t)).erase j₂, (colWeight (swapRow R i₀ j₁ j₂) j - α) =
        ∑ j ∈ (Finset.univ : Finset (Fin t)).erase j₂, (colWeight R j - α) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj₂_ne : j ≠ j₂ := Finset.ne_of_mem_erase hj
    by_cases hj₁_eq : j = j₁
    · subst hj₁_eq; rw [colWeight_swapRow_j₁ R hj₁]; omega
    · rw [colWeight_swapRow_of_ne R i₀ hj₁_eq hj₂_ne]
  rw [hsum_R', hsum_R, herase_eq, colWeight_swapRow_j₂ R hj₁ hj₂]; omega

private lemma exists_valid_swapRow {k t α s m : ℕ} {R : Fin k → Finset (Fin t)}
    (hR : IsValidRowConfig k t s m R)
    {j₁ j₂ : Fin t} (hwt₁ : colWeight R j₁ < α) (hwt₂ : α < colWeight R j₂) :
    ∃ R' : Fin k → Finset (Fin t),
      IsValidRowConfig k t s m R' ∧ colImbalance α R' < colImbalance α R := by
  by_cases hcase1 : ∃ i₀ : Fin k, m ≤ i₀.1 ∧ j₁ ∉ R i₀ ∧ j₂ ∈ R i₀
  · rcases hcase1 with ⟨i₀, hi₀m, hj₁, hj₂⟩
    refine ⟨swapRow R i₀ j₁ j₂, ⟨fun i hi ↦ ?_, fun i₁ i₂ hi₁ hi₂ heq ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [card_swapRow R hj₁ hj₂ i]; exact hR.1 i hi
    · have hne₁ : i₁ ≠ i₀ := fun h ↦ by subst h; omega
      have hne₂ : i₂ ≠ i₀ := fun h ↦ by subst h; omega
      simp only [swapRow, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at heq
      exact hR.2.1 i₁ i₂ hi₁ hi₂ heq
    · rw [card_swapRow R hj₁ hj₂ i]; exact hR.2.2 i hi
    · have himb := colImbalance_swapRow R hj₁ hj₂ hwt₁ hwt₂; omega
  · push Not at hcase1
    let C₁ := Finset.univ.filter fun i : Fin k ↦ j₁ ∈ R i
    let C₂ := Finset.univ.filter fun i : Fin k ↦ j₂ ∈ R i
    have hC₁_lt_C₂ : C₁.card < C₂.card := by change colWeight R j₁ < colWeight R j₂; omega
    have hdiff_lt : (C₁ \ C₂).card < (C₂ \ C₁).card := by
      have h1 := Finset.card_sdiff_add_card_inter C₁ C₂
      have h2 := Finset.card_sdiff_add_card_inter C₂ C₁
      rw [Finset.inter_comm C₂ C₁] at h2; omega
    let I₁ := (C₁ \ C₂).filter fun i : Fin k ↦ i.1 < m
    let I₂ := C₂ \ C₁
    have hmemI₂ : ∀ {i : Fin k}, i ∈ I₂ → j₂ ∈ R i ∧ j₁ ∉ R i := by
      intro i hi; simpa [I₂, C₁, C₂, Finset.mem_sdiff, Finset.mem_filter] using hi
    have hI₂_lt_m : ∀ i ∈ I₂, i.1 < m := fun i hi ↦ by
      by_contra hge; exact hcase1 i (le_of_not_gt hge) (hmemI₂ hi).2 (hmemI₂ hi).1
    have hI₁_lt_I₂ : I₁.card < I₂.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt hdiff_lt
    let f : Fin k → Finset (Fin t) := fun i ↦ insert j₁ ((R i).erase j₂)
    have hf_inj : Set.InjOn f I₂ := by
      intro i₁ hi₁ i₂ hi₂ hfeq
      have hrec : ∀ {i : Fin k}, i ∈ I₂ → insert j₂ ((f i).erase j₁) = R i := fun hi ↦ by
        have hnot : j₁ ∉ (R _).erase j₂ := fun h ↦ (hmemI₂ hi).2 (Finset.mem_of_mem_erase h)
        dsimp [f]; rw [Finset.erase_insert hnot, Finset.insert_erase (hmemI₂ hi).1]
      exact hR.2.1 i₁ i₂ (hI₂_lt_m i₁ hi₁) (hI₂_lt_m i₂ hi₂)
        (by rw [← hrec hi₁, ← hrec hi₂, hfeq])
    have hcard_img : (I₁.image R).card < (I₂.image f).card :=
      Finset.card_image_le.trans_lt (hI₁_lt_I₂.trans_eq (Finset.card_image_of_injOn hf_inj).symm)
    obtain ⟨T, hT₂, hT₁⟩ := Finset.not_subset.mp fun hsub ↦
      not_le_of_gt hcard_img (Finset.card_le_card hsub)
    rcases Finset.mem_image.mp hT₂ with ⟨i₀, hi₀I₂, rfl⟩
    have hj₂ : j₂ ∈ R i₀ := (hmemI₂ hi₀I₂).1
    have hj₁ : j₁ ∉ R i₀ := (hmemI₂ hi₀I₂).2
    have hne_j : j₁ ≠ j₂ := fun h ↦ hj₁ (h ▸ hj₂)
    have hf_ne_R : ∀ i' : Fin k, i'.1 < m → f i₀ ≠ R i' := by
      intro i' hi'm hfeq; apply hT₁
      refine Finset.mem_image.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hi'm⟩,
        hfeq.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i', hfeq ▸ Finset.mem_insert_self j₁ _⟩
      · rw [Finset.mem_filter]; rintro ⟨-, hj₂_in⟩; rw [← hfeq] at hj₂_in
        rcases Finset.mem_insert.mp hj₂_in with heq | herase
        · exact hne_j heq.symm
        · exact Finset.notMem_erase j₂ (R i₀) herase
    refine ⟨swapRow R i₀ j₁ j₂, ⟨fun i hi ↦ ?_, fun i₁ i₂ hi₁ hi₂ heq ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [card_swapRow R hj₁ hj₂ i]; exact hR.1 i hi
    · by_cases h1 : i₁ = i₀
      · subst h1
        by_cases h2 : i₂ = i₁
        · exact h2.symm
        · simp only [swapRow, Function.update_self, Function.update_of_ne h2] at heq
          exact (hf_ne_R i₂ hi₂ heq).elim
      · by_cases h2 : i₂ = i₀
        · subst h2
          simp only [swapRow, Function.update_of_ne h1, Function.update_self] at heq
          exact (hf_ne_R i₁ hi₁ heq.symm).elim
        · simp only [swapRow, Function.update_of_ne h1, Function.update_of_ne h2] at heq
          exact hR.2.1 i₁ i₂ hi₁ hi₂ heq
    · rw [card_swapRow R hj₁ hj₂ i]; exact hR.2.2 i hi
    · have himb := colImbalance_swapRow R hj₁ hj₂ hwt₁ hwt₂; omega

/-- Unified Appendix D balancing theorem: whenever $m \le k$, $m \le \binom{t}{s}$,
$m < k \to s + 1 \le t$, and $t\alpha = ms + (k - m)(s + 1)$, there exists a valid row
configuration $R : \mathrm{Fin}\, k \to \mathrm{Finset}(\mathrm{Fin}\, t)$ whose every column has
weight $\alpha$. -/
private lemma exists_balanced_rowConfig {k t α s m : ℕ}
    (hm : m ≤ k) (hchoose : m ≤ Nat.choose t s)
    (hst1 : m < k → s + 1 ≤ t) (htα : t * α = m * s + (k - m) * (s + 1)) :
    ∃ R : Fin k → Finset (Fin t),
      IsValidRowConfig k t s m R ∧ ∀ j : Fin t, colWeight R j = α := by
  obtain ⟨R₀, hR₀⟩ := exists_isValidRowConfig hchoose hst1
  suffices ∀ n : ℕ, ∀ R : Fin k → Finset (Fin t),
      IsValidRowConfig k t s m R → colImbalance α R ≤ n →
      ∃ R' : Fin k → Finset (Fin t),
        IsValidRowConfig k t s m R' ∧ ∀ j : Fin t, colWeight R' j = α by
    exact this (colImbalance α R₀) R₀ hR₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro R hR himb
    have hsum := (sum_colWeight_of_isValidRowConfig hm hR).trans htα.symm
    exact ⟨R, hR, colWeight_eq_of_colImbalance_eq_zero hsum (Nat.le_zero.mp himb)⟩
  | succ n ih =>
    intro R hR himb
    have hsum := (sum_colWeight_of_isValidRowConfig hm hR).trans htα.symm
    by_cases h0 : colImbalance α R = 0
    · exact ⟨R, hR, colWeight_eq_of_colImbalance_eq_zero hsum h0⟩
    · obtain ⟨j₁, j₂, hwt₁, hwt₂⟩ :=
        exists_lt_and_gt_of_colImbalance_pos hsum (Nat.pos_of_ne_zero h0)
      obtain ⟨R₁, hR₁, hlt⟩ := exists_valid_swapRow hR hwt₁ hwt₂
      exact ih R₁ hR₁ (by omega)

/-- **Appendix D / Section IV Construction Lemma**: if $t\alpha = sk + r$ with $0 < \alpha < k$,
$1 \le s$, $r < k$, and $k - r \le \binom{t}{s}$, then there exists a $k \times t$ binary matrix
$M_0$ such that every column of $M_0$ has weight $\alpha$, $w_{\min}(M_0) = s$, and
$\Gamma(M_0) = 1$. -/
theorem exists_incidenceMatrix_minRowWeight_eq_and_maxMinRowRepetition_eq_one
    {k t α s r : ℕ} (hα : 0 < α) (hαk : α < k)
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r)
    (hkr : k - r ≤ Nat.choose t s) :
    ∃ M₀ : Matrix (Fin k) (Fin t) Bool,
      (∀ j : Fin t, (colSupport M₀ j).card = α) ∧
      minRowWeight M₀ = s ∧
      maxMinRowRepetition M₀ = 1 := by
  have hk : 0 < k := lt_trans hα hαk
  have hst1 : s + 1 ≤ t := succ_le_t_of_mul_eq hα hαk hs htα
  have hm : k - r ≤ k := Nat.sub_le k r
  have htα' : t * α = (k - r) * s + (k - (k - r)) * (s + 1) := by
    rw [htα, (by omega : k - (k - r) = r)]; zify [le_of_lt hr]; ring
  obtain ⟨R, hR, hcol⟩ := exists_balanced_rowConfig hm hkr (fun _ ↦ hst1) htα'
  have hmin_eq : minRowWeight (matrixOfRows R) = s := by
    apply le_antisymm
    · let i₀ : Fin k := ⟨0, hk⟩
      calc minRowWeight (matrixOfRows R)
          ≤ (rowSupport (matrixOfRows R) i₀).card :=
            minRowWeight_le_card_rowSupport (matrixOfRows R) i₀
        _ = s := by rw [rowSupport_matrixOfRows, hR.1 i₀ (by change 0 < k - r; omega)]
    · obtain ⟨i, hi⟩ := exists_mem_minimalRows (matrixOfRows R) hk
      rw [mem_minimalRows_iff] at hi; rw [← hi, rowSupport_matrixOfRows]
      by_cases hlt : i.1 < k - r
      · rw [hR.1 i hlt]
      · rw [hR.2.2 i (le_of_not_gt hlt)]; omega
  have hrep_eq : maxMinRowRepetition (matrixOfRows R) = 1 := by
    apply le_antisymm _ (one_le_maxMinRowRepetition (matrixOfRows R) hk)
    rw [maxMinRowRepetition_def, Finset.sup_le_iff]
    intro i hi
    rw [mem_minimalRows_iff, hmin_eq, rowSupport_matrixOfRows] at hi
    have hi_lt : i.1 < k - r := by by_contra hge; have := hR.2.2 i (le_of_not_gt hge); omega
    have hfilter_eq :
        (Finset.univ.filter fun i' : Fin k ↦
          rowSupport (matrixOfRows R) i' = rowSupport (matrixOfRows R) i) = {i} := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        rowSupport_matrixOfRows]
      refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
      have hi'_lt : i'.1 < k - r := by
        by_contra hge; have hcard := hR.2.2 i' (le_of_not_gt hge); rw [heq, hi] at hcard; omega
      exact hR.2.1 i' i hi'_lt hi_lt heq
    rw [rowRepetition_def, hfilter_eq, Finset.card_singleton]
  exact ⟨matrixOfRows R, fun j ↦ (card_colSupport_matrixOfRows R j).trans (hcol j),
    hmin_eq, hrep_eq⟩

private lemma card_powersetCard_filter_mem {t s : ℕ} (hs : 1 ≤ s) (j : Fin t) :
    (((Finset.univ : Finset (Fin t)).powersetCard s).filter (fun T ↦ j ∈ T)).card =
      Nat.choose (t - 1) (s - 1) := by
  have hcard_erase : ((Finset.univ : Finset (Fin t)).erase j).card = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [← hcard_erase, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun T _ ↦ T.erase j) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j hT.1.1,
      (Finset.card_erase_of_mem hT.2).trans (hT.1.2 ▸ rfl)⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_filter] at hT₁ hT₂
    rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
  · intro T' hT'
    rw [Finset.mem_powersetCard] at hT'
    have hj_not : j ∉ T' := fun hj ↦ Finset.notMem_erase j Finset.univ (hT'.1 hj)
    refine ⟨insert j T', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j T'⟩, Finset.erase_insert hj_not⟩
    rw [Finset.card_insert_of_notMem hj_not, hT'.2, Nat.sub_add_cancel hs]

private lemma card_filter_comp_equiv_symm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ⊕ β ≃ γ) (Q : α ⊕ β → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun c : γ ↦ Q (e.symm c)).card =
      (Finset.univ.filter fun a : α ↦ Q (Sum.inl a)).card +
        (Finset.univ.filter fun b : β ↦ Q (Sum.inr b)).card := by
  simp only [Finset.card_filter]
  rw [e.symm.sum_comp (fun x : α ⊕ β ↦ if Q x then (1 : ℕ) else 0), Fintype.sum_sum_type]

private lemma card_filter_snd_comp_equiv_symm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (Q : β → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun c : γ ↦ Q (e.symm c).2).card =
      Fintype.card α * (Finset.univ.filter Q).card := by
  simp only [Finset.card_filter]
  rw [e.symm.sum_comp (fun x : α × β ↦ if Q x.2 then (1 : ℕ) else 0), Fintype.sum_prod_type]
  simp [Finset.sum_const, smul_eq_mul]

/-- **Section IV Optimal Incidence Family Construction**: for any parameters satisfying
$0 < \alpha < k$, $0 < t$, $1 \le s$, $r < k$, and $t\alpha = sk + r$, there exists a bucket family
$S : \mathrm{Fin}\, t \to \mathrm{Finset}(\mathrm{Fin}\, k)$ covering $\mathrm{Fin}\, k$ such that
$|S_j| = \alpha$ for all $j$, $w_{\min}(M_0) = s$, and
$$\Gamma(M_0) = \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil.$$ -/
theorem exists_optimal_incidence_family
    {k t α s r : ℕ} (hα : 0 < α) (hαk : α < k) (ht : 0 < t)
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r) :
    ∃ S : Fin t → Finset (Fin k),
      Finset.univ.biUnion S = Finset.univ ∧
      (∀ j : Fin t, (S j).card = α) ∧
      minRowWeight (incidenceMatrix S) = s ∧
      maxMinRowRepetition (incidenceMatrix S) =
        ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ := by
  have hk : 0 < k := lt_trans hα hαk
  have hst1 : s + 1 ≤ t := succ_le_t_of_mul_eq hα hαk hs htα
  let P := (Finset.univ : Finset (Fin t)).powersetCard s
  have hPcard : P.card = Nat.choose t s := by simp [P]
  have hC_pos : 0 < P.card := hPcard ▸ Nat.choose_pos (le_of_lt hst1)
  let u := (k - r) / P.card
  let v := (k - r) % P.card
  have huv : u * P.card + v = k - r := Nat.mul_comm _ _ ▸ Nat.div_add_mod (k - r) P.card
  have hv_lt : v < P.card := Nat.mod_lt (k - r) hC_pos
  have hk_split : u * P.card + (r + v) = k := by omega
  have hchoose_id : s * P.card = t * Nat.choose (t - 1) (s - 1) := by
    rw [hPcard]; have h1 := Nat.add_one_mul_choose_eq (t - 1) (s - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel hs] at h1; linarith
  have hu_mul_eq : t * (u * Nat.choose (t - 1) (s - 1)) = u * P.card * s := by
    calc t * (u * Nat.choose (t - 1) (s - 1))
        = u * (t * Nat.choose (t - 1) (s - 1)) := by ring
      _ = u * P.card * s := by rw [← hchoose_id]; ring
  let α' := α - u * Nat.choose (t - 1) (s - 1)
  have htα' : t * α' = v * s + (r + v - v) * (s + 1) := by
    rw [Nat.add_sub_cancel r v]; dsimp [α']
    rw [Nat.mul_sub_left_distrib, hu_mul_eq, htα]
    have hkr_eq : k = u * P.card + v + r := by omega
    have hring : s * (u * P.card + v + r) + r = u * P.card * s + (v * s + r * (s + 1)) := by ring
    rw [hkr_eq, hring, Nat.add_sub_cancel_left]
  obtain ⟨R₂, hR₂, hcol₂⟩ :=
    exists_balanced_rowConfig (Nat.le_add_left v r) (hPcard ▸ le_of_lt hv_lt) (fun _ ↦ hst1) htα'
  let eP : Fin P.card ≃ ↥P := P.equivFin.symm
  let R₁ : Fin (u * P.card) → Finset (Fin t) := fun x ↦ (eP (finProdFinEquiv.symm x).2).1
  have hR₁_card : ∀ x : Fin (u * P.card), (R₁ x).card = s :=
    fun x ↦ (Finset.mem_powersetCard.mp (eP (finProdFinEquiv.symm x).2).2).2
  have hR₁_col : ∀ j : Fin t, colWeight R₁ j = u * Nat.choose (t - 1) (s - 1) := by
    intro j; rw [colWeight]
    have hprod := card_filter_snd_comp_equiv_symm (α := Fin u) finProdFinEquiv
      (fun b : Fin P.card ↦ j ∈ (eP b).1)
    have hbij_P : (Finset.univ.filter (fun b : Fin P.card ↦ j ∈ (eP b).1)).card =
        (P.filter (fun T ↦ j ∈ T)).card := by
      refine Finset.card_bij (fun b _ ↦ (eP b).1)
        (fun b hb ↦ Finset.mem_filter.mpr ⟨(eP b).2, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h ↦ eP.injective (Subtype.ext h)) fun T hT ↦ ?_
      rw [Finset.mem_filter] at hT
      exact ⟨eP.symm ⟨T, hT.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hT.2]⟩, by simp⟩
    rw [hprod, Fintype.card_fin, hbij_P, card_powersetCard_filter_mem hs j]
  have hR₁_rep : ∀ T ∈ P,
      (Finset.univ.filter fun x : Fin (u * P.card) ↦ R₁ x = T).card = u := by
    intro T hT
    have hprod := card_filter_snd_comp_equiv_symm (α := Fin u) finProdFinEquiv
      (fun b : Fin P.card ↦ (eP b).1 = T)
    have hfilter_eq :
        (Finset.univ.filter fun b : Fin P.card ↦ (eP b).1 = T) = {eP.symm ⟨T, hT⟩} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ eP.injective (by rw [eP.apply_symm_apply]; exact Subtype.ext h),
        fun h ↦ by subst h; rw [eP.apply_symm_apply]⟩
    rw [hprod, Fintype.card_fin, hfilter_eq, Finset.card_singleton, Nat.mul_one]
  let eSum : Fin (u * P.card) ⊕ Fin (r + v) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr hk_split)
  let R : Fin k → Finset (Fin t) := fun i ↦ Sum.elim R₁ R₂ (eSum.symm i)
  have hR_apply : ∀ p, R (eSum p) = Sum.elim R₁ R₂ p :=
    fun p ↦ congrArg (Sum.elim R₁ R₂) (eSum.symm_apply_apply p)
  have hu_le_α : u * Nat.choose (t - 1) (s - 1) ≤ α := by
    have hmul : t * (u * Nat.choose (t - 1) (s - 1)) ≤ t * α := by
      rw [hu_mul_eq, htα]
      have h1 : u * P.card * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
      linarith
    exact (Nat.mul_le_mul_left_iff ht).mp hmul
  have hR_col : ∀ j : Fin t, colWeight R j = α := by
    intro j
    have hsum := card_filter_comp_equiv_symm eSum (fun p ↦ j ∈ Sum.elim R₁ R₂ p)
    change colWeight R j = colWeight R₁ j + colWeight R₂ j at hsum
    rw [hsum, hR₁_col j, hcol₂ j]; dsimp [α']; omega
  have hmin_eq : minRowWeight (matrixOfRows R) = s := by
    apply le_antisymm
    · by_cases hv0 : 0 < v
      · let i₀ := eSum (Sum.inr ⟨0, by omega⟩)
        exact (minRowWeight_le_card_rowSupport (matrixOfRows R) i₀).trans_eq
          (by rw [rowSupport_matrixOfRows, hR_apply, Sum.elim_inr]; exact hR₂.1 ⟨0, by omega⟩ hv0)
      · let i₀ := eSum (Sum.inl ⟨0, by omega⟩)
        exact (minRowWeight_le_card_rowSupport (matrixOfRows R) i₀).trans_eq
          (by rw [rowSupport_matrixOfRows, hR_apply, Sum.elim_inl, hR₁_card])
    · obtain ⟨i, hi⟩ := exists_mem_minimalRows (matrixOfRows R) hk
      rw [mem_minimalRows_iff] at hi
      rw [← hi, rowSupport_matrixOfRows, ← eSum.apply_symm_apply i, hR_apply]
      rcases eSum.symm i with x | y
      · rw [Sum.elim_inl, hR₁_card x]
      · rw [Sum.elim_inr]
        by_cases hy : y.1 < v
        · rw [hR₂.1 y hy]
        · rw [hR₂.2.2 y (le_of_not_gt hy)]; omega
  have hrep_T : ∀ T ∈ P,
      (Finset.univ.filter fun i : Fin k ↦ R i = T).card =
        u + (Finset.univ.filter fun y : Fin (r + v) ↦ R₂ y = T).card := by
    intro T hT
    have hsum := card_filter_comp_equiv_symm eSum (fun p ↦ Sum.elim R₁ R₂ p = T)
    change (Finset.univ.filter fun i : Fin k ↦ R i = T).card =
      (Finset.univ.filter fun x : Fin (u * P.card) ↦ R₁ x = T).card +
        (Finset.univ.filter fun y : Fin (r + v) ↦ R₂ y = T).card at hsum
    rw [hsum, hR₁_rep T hT]
  have hmin_mem_P : ∀ i ∈ minimalRows (matrixOfRows R), R i ∈ P := fun i hi ↦ by
    rw [mem_minimalRows_iff, hmin_eq, rowSupport_matrixOfRows] at hi
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hi⟩
  have hR₂_filter_le : ∀ T ∈ P,
      (Finset.univ.filter fun y : Fin (r + v) ↦ R₂ y = T).card ≤ if v = 0 then 0 else 1 := by
    intro T hT
    have hTcard : T.card = s := (Finset.mem_powersetCard.mp hT).2
    by_cases hv0 : v = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hv0).elim, Nat.le_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro y _ hy; have hcard := hR₂.2.2 y (by omega); rw [hy, hTcard] at hcard; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim, Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂; rw [Finset.mem_filter] at hy₁ hy₂
      have hy₁_lt : y₁.1 < v := by
        by_contra hge; have hcard := hR₂.2.2 y₁ (le_of_not_gt hge)
        rw [hy₁.2, hTcard] at hcard; omega
      have hy₂_lt : y₂.1 < v := by
        by_contra hge; have hcard := hR₂.2.2 y₂ (le_of_not_gt hge)
        rw [hy₂.2, hTcard] at hcard; omega
      exact hR₂.2.1 y₁ y₂ hy₁_lt hy₂_lt (hy₁.2.trans hy₂.2.symm)
  have hrep_eq :
      maxMinRowRepetition (matrixOfRows R) = ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ := by
    have hceil_eq :
        ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ = u + if v = 0 then 0 else 1 := by
      have hCq : (0 : ℚ) < (Nat.choose t s : ℚ) := hPcard ▸ by positivity
      by_cases hv0 : v = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hv0).elim, Nat.add_zero]
        have hkr_u : k - r = u * Nat.choose t s := by rw [← hPcard]; omega
        rw [hkr_u, Nat.cast_mul, mul_div_cancel_right₀ _ (ne_of_gt hCq), Nat.ceil_natCast]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim]
        apply le_antisymm
        · rw [Nat.ceil_le, div_le_iff₀ hCq]
          have : k - r ≤ (u + 1) * Nat.choose t s := by rw [← hPcard, Nat.add_one_mul]; omega
          exact_mod_cast this
        · by_contra hlt
          have hle : ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ ≤ u := by omega
          rw [Nat.ceil_le, div_le_iff₀ hCq] at hle
          have hnat : k - r ≤ u * Nat.choose t s := by exact_mod_cast hle
          rw [← hPcard] at hnat; omega
    rw [hceil_eq]
    apply le_antisymm
    · rw [maxMinRowRepetition_def, Finset.sup_le_iff]
      intro i hi; have hRi := hmin_mem_P i hi
      rw [rowRepetition_def]; simp only [rowSupport_matrixOfRows]
      rw [hrep_T (R i) hRi]; exact Nat.add_le_add_left (hR₂_filter_le (R i) hRi) u
    · by_cases hv0 : v = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hv0).elim, Nat.add_zero]
        let i₀ := eSum (Sum.inl ⟨0, by omega⟩)
        have hi₀_min : i₀ ∈ minimalRows (matrixOfRows R) := by
          rw [mem_minimalRows_iff, hmin_eq, rowSupport_matrixOfRows, hR_apply, Sum.elim_inl,
            hR₁_card]
        have hrep_i₀ : u ≤ rowRepetition (matrixOfRows R) i₀ := by
          rw [rowRepetition_def]; simp only [rowSupport_matrixOfRows]
          rw [hrep_T (R i₀) (hmin_mem_P i₀ hi₀_min)]; exact Nat.le_add_right u _
        exact hrep_i₀.trans (rowRepetition_le_maxMinRowRepetition hi₀_min)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim]
        have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
        let y₀ : Fin (r + v) := ⟨0, by omega⟩
        let i₀ := eSum (Sum.inr y₀)
        have hi₀_min : i₀ ∈ minimalRows (matrixOfRows R) := by
          rw [mem_minimalRows_iff, hmin_eq, rowSupport_matrixOfRows, hR_apply, Sum.elim_inr]
          exact hR₂.1 y₀ hv_pos
        have hy₀_mem : y₀ ∈ Finset.univ.filter (fun y : Fin (r + v) ↦ R₂ y = R i₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, (hR_apply (Sum.inr y₀)).symm⟩
        have hrep_i₀ : u + 1 ≤ rowRepetition (matrixOfRows R) i₀ := by
          rw [rowRepetition_def]; simp only [rowSupport_matrixOfRows]
          rw [hrep_T (R i₀) (hmin_mem_P i₀ hi₀_min)]
          exact Nat.add_le_add_left (Finset.card_pos.mpr ⟨y₀, hy₀_mem⟩) u
        exact hrep_i₀.trans (rowRepetition_le_maxMinRowRepetition hi₀_min)
  let S : Fin t → Finset (Fin k) := colSupport (matrixOfRows R)
  have hinc_eq : incidenceMatrix S = matrixOfRows R := by
    ext i j; simp [S, incidenceMatrix_apply, mem_colSupport_iff]
  refine ⟨S, ?_, fun j ↦ (card_colSupport_matrixOfRows R j).trans (hR_col j),
    by rw [hinc_eq, hmin_eq], by rw [hinc_eq, hrep_eq]⟩
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, S, mem_colSupport_iff,
    ← mem_rowSupport_iff]
  have hle := minRowWeight_le_card_rowSupport (matrixOfRows R) i
  exact Finset.card_pos.mp (by omega)

end OptimalConstructions

end Papers.arxiv_1502_00842
