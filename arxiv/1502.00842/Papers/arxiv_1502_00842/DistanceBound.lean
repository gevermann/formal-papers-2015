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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1502_00842.IncidenceMatrix
public import Papers.arxiv_1502_00842.SupportMatrix

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tight Minimum-Distance Bounds and Optimal Constructions for Group Decodable Codes

This module formalizes the incidence-matrix minimum-distance formula for
$(\mathcal{N}, \mathcal{S})$-group decodable codes, the general upper bound on the minimum Hamming
distance of $(\alpha, \beta, k, t)$-group decodable codes, the existence of distance-optimal
$(\alpha, \beta, k, t)$-group decodable codes over finite fields of cardinality
$|F| > \binom{t\beta - 1}{k - 1}$, the comparison with the all-symbol locality distance bound, and
concrete benchmark witnesses from Wentu Song, Son Hoang Dau, and Chau Yuen, *"Erasure codes with
symbol locality and group decodability for distributed storage"* (`arXiv:1502.00842`, 2015-07-28
revision):

1. **Exact minimum-distance formula in terms of the incidence matrix $M_0$**: for any bucket family
   $S : \mathrm{Fin}\, t \to \mathrm{Finset}(\mathrm{Fin}\, k)$ covering $\mathrm{Fin}\, k$ with
   $|S_i| = \alpha$ and $0 < \alpha < \min(k, \beta)$, every $(\mathcal{N}, \mathcal{S})$-group
   decodable code $C$ satisfies
   $$d_{\min}(C) \le w_{\min}(M_0)\beta - \Gamma(M_0) + 1$$
   (`hammingMinDist_le_of_isGroupDecodableCodeFor`), and when $|F| > \binom{t\beta - 1}{k - 1}$
   there exists an $(\mathcal{N}, \mathcal{S})$-group decodable code attaining equality
   (`exists_isGroupDecodableCodeFor_hammingMinDist_eq`,
   `hammingMinDist_le_and_exists_eq_of_incidenceMatrix`).
2. **Upper bound on the minimum distance of $(\alpha, \beta, k, t)$-group decodable codes**: for
   $t\alpha = sk + r$ with $s \ge 1$ and $0 \le r < k$, every $(\alpha, \beta, k, t)$-group
   decodable code $C$ satisfies
   $$d_{\min}(C) \le s\beta - \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil + 1$$
   (`gdcDistanceBound`, `hammingMinDist_le_of_isParamGroupDecodableCode`,
   `hammingMinDist_le_gdcDistanceBound`, and the parameter-free quotient-remainder form
   `hammingMinDist_le_of_isParamGroupDecodableCode_div_mod`).
3. **Tightness of the minimum-distance bound**: over any finite field $F$ of size
   $|F| > \binom{t\beta - 1}{k - 1}$, for any parameters $0 < \alpha < \min(k, \beta)$, $0 < t$,
   $1 \le s$, $r < k$, and $t\alpha = sk + r$, there exists an $(\alpha, \beta, k, t)$-group
   decodable code $C$ over $F$ attaining
   $$d_{\min}(C) = s\beta - \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil + 1$$
   (`exists_isParamGroupDecodableCode_hammingMinDist_eq`,
   `exists_isParamGroupDecodableCode_hammingMinDist_eq_gdcDistanceBound`,
   `exists_isParamGroupDecodableCode_hammingMinDist_eq_div_mod`).
4. **Comparison with the locally repairable code distance bound and concrete witnesses**:
   * the group decodable code distance bound is always at most the $(\alpha, \beta - \alpha + 1)_a$
     all-symbol locality bound (`gdcDistanceBound_le_localityBound`), with strict inequality
     demonstrated at $(\alpha, \beta, k, t) = (2, 4, 4, 3)$ where
     $\mathrm{gdcDistanceBound} = 4 < 7 = \mathrm{localityBound}$
     (`gdcDistanceBound_lt_localityBound_example`);
   * concrete $(2, 3, 3, 2)$-group decodable code witness over $\mathbb{F}_{11}$ of length $6$,
     dimension $3$, all-symbol locality $(2, 2)$, and exact minimum distance $3$
     (`exists_gdc_zmod11_witness`);
   * concrete $(4, 6, 6, 3)$-group decodable code witness for the Figure 2 bucket configuration
     `fig2Buckets` of length $18$, dimension $6$, all-symbol locality $(4, 3)$, and exact minimum
     distance $11$ (`fig2Buckets_attains_gdcDistanceBound`,
     `exists_fig2_groupDecodableCode_hammingMinDist_eq_eleven`).

## Main declarations

* `Papers.arxiv_1502_00842.hammingMinDist_le_of_isGroupDecodableCodeFor`
* `Papers.arxiv_1502_00842.exists_isGroupDecodableCodeFor_hammingMinDist_eq`
* `Papers.arxiv_1502_00842.hammingMinDist_le_and_exists_eq_of_incidenceMatrix`
* `Papers.arxiv_1502_00842.gdcDistanceBound`, `Papers.arxiv_1502_00842.gdcDistanceBound_def`
* `Papers.arxiv_1502_00842.hammingMinDist_le_of_isParamGroupDecodableCode`
* `Papers.arxiv_1502_00842.hammingMinDist_le_gdcDistanceBound`
* `Papers.arxiv_1502_00842.hammingMinDist_le_of_isParamGroupDecodableCode_div_mod`
* `Papers.arxiv_1502_00842.exists_isParamGroupDecodableCode_hammingMinDist_eq`
* `Papers.arxiv_1502_00842.exists_isParamGroupDecodableCode_hammingMinDist_eq_gdcDistanceBound`
* `Papers.arxiv_1502_00842.exists_isParamGroupDecodableCode_hammingMinDist_eq_div_mod`
* `Papers.arxiv_1502_00842.gdcDistanceBound_le_localityBound`
* `Papers.arxiv_1502_00842.gdcDistanceBound_lt_localityBound_example`
* `Papers.arxiv_1502_00842.exists_gdc_zmod11_witness`
* `Papers.arxiv_1502_00842.fig2Buckets_attains_gdcDistanceBound`
* `Papers.arxiv_1502_00842.exists_fig2_groupDecodableCode_hammingMinDist_eq_eleven`

## Source correspondence

* `group_decodable_code.tex`:
  * Section I, Fig. 2.
  * Section II, Theorem 4 (`\label{up-bnd}`, Eq. (4) `\label{eq-up-bnd}`), comparison with LRC
    bound (lines 352–356), Theorem 5, quotient-remainder parameter
    coverage (lines 367–370).
  * Section III, Lemma 14 (`\label{min-dst-rglr}`, Eq. (8) `\label{min-dst-rglr-eq}`), proof of
    Theorem 4 (Eqs. (9)–(10), lines 544–609).
  * Section IV, proof of Theorem 5 (Eqs. (11)–(12), lines 625–687).
  * Appendix C, proof of Lemma 14 (`\label{min-dst-rglr}`, lines 980–1026).
-/

public section

namespace Papers.arxiv_1502_00842

/-! ### 1. Exact Minimum-Distance Formula for $(\mathcal{N}, \mathcal{S})$-Group Decodable Codes -/

section IncidenceMatrixMinDist

/-- When $\bigcup_{i=0}^{t-1} S_i = \mathrm{Fin}\, k$, $|S_i| = \alpha$, $0 < \alpha < k$, and
$\alpha < \beta$, the indicator threshold $\delta_0 = \mathrm{indicatorThreshold}\, \beta\, S$ is
strictly positive. -/
private lemma indicatorThreshold_pos {k t α β : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β) :
    0 < indicatorThreshold β S := by
  rw [indicatorThreshold_def]
  have hw_lt := minRowWeight_incidenceMatrix_lt_t hcov hS hα hαk
  have hsub_α := sub_maxMinRowRepetition_le_mul_alpha hS hα hαk
  have hmul_lt :
      (t - minRowWeight (incidenceMatrix S)) * α <
        (t - minRowWeight (incidenceMatrix S)) * β :=
    Nat.mul_lt_mul_of_pos_left hαβ (by omega)
  omega

/-- **Incidence-matrix upper bound on the minimum distance of an $(\mathcal{N}, \mathcal{S})$-group
decodable code**: for any bucket family $S : \mathrm{Fin}\, t \to \mathrm{Finset}(\mathrm{Fin}\, k)$
covering $\mathrm{Fin}\, k$ with $|S_i| = \alpha$ and $0 < \alpha < \min(k, \beta)$, every
$(\mathcal{N}, \mathcal{S})$-group decodable code $C \le (\mathrm{Fin}(t\beta) \to F)$ satisfies
$$d_{\min}(C) \le w_{\min}(M_0)\beta - \Gamma(M_0) + 1,$$
where $M_0 = \mathrm{incidenceMatrix}\, S$. -/
theorem hammingMinDist_le_of_isGroupDecodableCodeFor
    {F : Type*} [Field F] [DecidableEq F] {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β)
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (hC : IsGroupDecodableCodeFor S C) :
    (C : Set (Fin (t * β) → F)).hammingMinDist ≤
      minRowWeight (incidenceMatrix S) * β -
        maxMinRowRepetition (incidenceMatrix S) + 1 := by
  by_contra hgt
  have hsupp : IsSupportGeneratorMatrix (indicatorMatrix β S) C :=
    isSupportGeneratorMatrix_indicatorMatrix_of_isGroupDecodableCodeFor hcov hS hα hαβ hC
  have hdim : Module.finrank F C = k := hC.finrank_eq
  have hδ₀_pos : 0 < indicatorThreshold β S :=
    indicatorThreshold_pos hcov hS hα hαk hαβ
  have hδ₀_le : indicatorThreshold β S ≤ t * β - k :=
    indicatorThreshold_le hcov hS hα hαk (le_of_lt hαβ)
  have hsub_eq := sub_indicatorThreshold_eq hcov hS hα hαk (le_of_lt hαβ)
  let δ' : ℕ := indicatorThreshold β S - 1
  have hδ'_lt : δ' < indicatorThreshold β S := by omega
  have hδ'_le : δ' ≤ t * β - k := by omega
  have hdist : t * β - k + 1 - δ' ≤ (C : Set (Fin (t * β) → F)).hammingMinDist := by omega
  have hcol : HasColSupportBound (indicatorMatrix β S) δ' :=
    hasColSupportBound_of_isSupportGeneratorMatrix (by omega : 1 ≤ k) hdim hδ'_le hsupp hdist
  exact not_hasColSupportBound_of_lt_indicatorThreshold hcov hS hα hαk (le_of_lt hαβ)
    δ' hδ'_lt hcol

/-- **Existence of an $(\mathcal{N}, \mathcal{S})$-group decodable code attaining the
incidence-matrix distance bound**: for any bucket family
$S : \mathrm{Fin}\, t \to \mathrm{Finset}(\mathrm{Fin}\, k)$ covering $\mathrm{Fin}\, k$ with
$|S_i| = \alpha$, $0 < \alpha < \min(k, \beta)$, and any finite field $F$ of cardinality
$|F| > \binom{t\beta - 1}{k - 1}$, there exists an $(\mathcal{N}, \mathcal{S})$-group decodable code
$C \le (\mathrm{Fin}(t\beta) \to F)$ with exact minimum Hamming distance
$$d_{\min}(C) = w_{\min}(M_0)\beta - \Gamma(M_0) + 1.$$ -/
theorem exists_isGroupDecodableCodeFor_hammingMinDist_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β)
    (hq : Nat.choose (t * β - 1) (k - 1) < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin (t * β)),
      IsGroupDecodableCodeFor S C ∧
      (C : Set (Fin (t * β) → F)).hammingMinDist =
        minRowWeight (incidenceMatrix S) * β -
          maxMinRowRepetition (incidenceMatrix S) + 1 := by
  have hδ₀_le : indicatorThreshold β S ≤ t * β - k :=
    indicatorThreshold_le hcov hS hα hαk (le_of_lt hαβ)
  have hcol : HasColSupportBound (indicatorMatrix β S) (indicatorThreshold β S) :=
    hasColSupportBound_indicatorThreshold hcov hS hα hαk (le_of_lt hαβ)
  obtain ⟨C, hC, hdist_ge⟩ :=
    exists_groupDecodableCodeFor_of_hasColSupportBound (by omega : 1 ≤ k) hcov hS hα hαβ
      hδ₀_le hcol hq
  rw [sub_indicatorThreshold_eq hcov hS hα hαk (le_of_lt hαβ)] at hdist_ge
  refine ⟨C, hC, le_antisymm ?_ hdist_ge⟩
  exact hammingMinDist_le_of_isGroupDecodableCodeFor hcov hS hα hαk hαβ hC

/-- **Combined statement of the incidence-matrix minimum-distance theorem**: every
$(\mathcal{N}, \mathcal{S})$-group decodable code satisfies
$d_{\min}(C) \le w_{\min}(M_0)\beta - \Gamma(M_0) + 1$, and equality is achieved over any finite
field $F$ of cardinality $|F| > \binom{t\beta - 1}{k - 1}$. -/
theorem hammingMinDist_le_and_exists_eq_of_incidenceMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α)
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β)
    (hq : Nat.choose (t * β - 1) (k - 1) < Fintype.card F) :
    (∀ C : TauCeti.LinearCode F (Fin (t * β)),
      IsGroupDecodableCodeFor S C →
        (C : Set (Fin (t * β) → F)).hammingMinDist ≤
          minRowWeight (incidenceMatrix S) * β -
            maxMinRowRepetition (incidenceMatrix S) + 1) ∧
    ∃ C : TauCeti.LinearCode F (Fin (t * β)),
      IsGroupDecodableCodeFor S C ∧
      (C : Set (Fin (t * β) → F)).hammingMinDist =
        minRowWeight (incidenceMatrix S) * β -
          maxMinRowRepetition (incidenceMatrix S) + 1 :=
  ⟨fun _ hC ↦ hammingMinDist_le_of_isGroupDecodableCodeFor hcov hS hα hαk hαβ hC,
    exists_isGroupDecodableCodeFor_hammingMinDist_eq hcov hS hα hαk hαβ hq⟩

end IncidenceMatrixMinDist

/-! ### 2. Upper Bound on the Minimum Distance of $(\alpha, \beta, k, t)$-Group Decodable Codes -/

section UpperBound

/-- The minimum-distance upper bound
$$s\beta - \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil + 1$$
for an $(\alpha, \beta, k, t)$-group decodable code where $t\alpha = sk + r$ ($s \ge 1$,
$0 \le r < k$). -/
def gdcDistanceBound (β k t s r : ℕ) : ℕ :=
  s * β - ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ + 1

/-- Defining equation for `gdcDistanceBound`. -/
theorem gdcDistanceBound_def (β k t s r : ℕ) :
    gdcDistanceBound β k t s r =
      s * β - ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ + 1 := by
  rfl

/-- **Minimum-distance upper bound for $(\alpha, \beta, k, t)$-group decodable codes**: let
$t\alpha = sk + r$ with $1 \le s$ and $r < k$. For any $(\alpha, \beta, k, t)$-group decodable code
$C \le (\mathrm{Fin}(t\beta) \to F)$,
$$d_{\min}(C) \le s\beta - \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil + 1.$$ -/
theorem hammingMinDist_le_of_isParamGroupDecodableCode
    {F : Type*} [Field F] [DecidableEq F] {α β k t s r : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r)
    (hC : IsParamGroupDecodableCode α β k t C) :
    (C : Set (Fin (t * β) → F)).hammingMinDist ≤
      s * β - ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ + 1 := by
  rw [isParamGroupDecodableCode_def] at hC
  rcases hC with ⟨hα, hαk, hαβ, -, S, hS, hGDC⟩
  have hcov : Finset.univ.biUnion S = Finset.univ := ((isGroupDecodableCodeFor_def S C).mp hGDC).1
  exact (hammingMinDist_le_of_isGroupDecodableCodeFor hcov hS hα hαk hαβ hGDC).trans
    (incidenceMatrix_distance_bound_le hcov hS hα hαk (le_of_lt hαβ) hs hr htα)

/-- Minimum-distance upper bound for an $(\alpha, \beta, k, t)$-group decodable code expressed via
`gdcDistanceBound`. -/
theorem hammingMinDist_le_gdcDistanceBound
    {F : Type*} [Field F] [DecidableEq F] {α β k t s r : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r)
    (hC : IsParamGroupDecodableCode α β k t C) :
    (C : Set (Fin (t * β) → F)).hammingMinDist ≤ gdcDistanceBound β k t s r := by
  rw [gdcDistanceBound_def]
  exact hammingMinDist_le_of_isParamGroupDecodableCode hs hr htα hC

/-- **Quotient-remainder form of the GDC minimum-distance upper bound**: for any
$(\alpha, \beta, k, t)$-group decodable code $C$, setting $s = \lfloor t\alpha / k \rfloor$ and
$r = (t\alpha) \bmod k$ yields
$$d_{\min}(C) \le \mathrm{gdcDistanceBound}(\beta, k, t, (t\alpha)/k, (t\alpha) \bmod k).$$ -/
theorem hammingMinDist_le_of_isParamGroupDecodableCode_div_mod
    {F : Type*} [Field F] [DecidableEq F] {α β k t : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (hC : IsParamGroupDecodableCode α β k t C) :
    (C : Set (Fin (t * β) → F)).hammingMinDist ≤
      gdcDistanceBound β k t ((t * α) / k) ((t * α) % k) := by
  have hs : 1 ≤ (t * α) / k := hC.le_mul_and_one_le_div.2
  have hC' := (isParamGroupDecodableCode_def α β k t C).mp hC
  have hk : 0 < k := lt_trans hC'.1 hC'.2.1
  have hr : (t * α) % k < k := Nat.mod_lt (t * α) hk
  have htα : t * α = ((t * α) / k) * k + (t * α) % k := by
    rw [Nat.mul_comm ((t * α) / k) k, Nat.div_add_mod]
  exact hammingMinDist_le_gdcDistanceBound hs hr htα hC

end UpperBound

/-! ### 3. Tightness of the Minimum-Distance Bound -/

section Tightness

/-- **Achievability of the minimum-distance upper bound for $(\alpha, \beta, k, t)$-group decodable
codes**: if $0 < \alpha < \min(k, \beta)$, $0 < t$, $t\alpha = sk + r$ with $1 \le s$ and $r < k$,
and $F$ is a finite field of cardinality $|F| > \binom{t\beta - 1}{k - 1}$, then there exists an
$(\alpha, \beta, k, t)$-group decodable code $C \le (\mathrm{Fin}(t\beta) \to F)$ with minimum
Hamming distance
$$d_{\min}(C) = s\beta - \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil + 1.$$ -/
theorem exists_isParamGroupDecodableCode_hammingMinDist_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α β k t s r : ℕ}
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β) (ht : 0 < t)
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r)
    (hq : Nat.choose (t * β - 1) (k - 1) < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin (t * β)),
      IsParamGroupDecodableCode α β k t C ∧
      (C : Set (Fin (t * β) → F)).hammingMinDist =
        s * β - ⌈((k - r : ℕ) : ℚ) / (Nat.choose t s : ℚ)⌉₊ + 1 := by
  obtain ⟨S, hcov, hS, hw, hrep⟩ :=
    exists_optimal_incidence_family hα hαk ht hs hr htα
  obtain ⟨C, hC, hdist⟩ :=
    exists_isGroupDecodableCodeFor_hammingMinDist_eq hcov hS hα hαk hαβ hq
  rw [hw, hrep] at hdist
  exact ⟨C, (isParamGroupDecodableCode_def α β k t C).mpr ⟨hα, hαk, hαβ, ht, S, hS, hC⟩, hdist⟩

/-- Achievability of the minimum-distance bound for $(\alpha, \beta, k, t)$-group decodable codes
expressed via `gdcDistanceBound`. -/
theorem exists_isParamGroupDecodableCode_hammingMinDist_eq_gdcDistanceBound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α β k t s r : ℕ}
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β) (ht : 0 < t)
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r)
    (hq : Nat.choose (t * β - 1) (k - 1) < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin (t * β)),
      IsParamGroupDecodableCode α β k t C ∧
      (C : Set (Fin (t * β) → F)).hammingMinDist = gdcDistanceBound β k t s r := by
  rw [gdcDistanceBound_def]
  exact exists_isParamGroupDecodableCode_hammingMinDist_eq hα hαk hαβ ht hs hr htα hq

/-- **Quotient-remainder form of the tightness theorem**: for any parameters satisfying
$0 < \alpha < \min(k, \beta)$, $0 < t$, $k \le t\alpha$, and any finite field $F$ with
$|F| > \binom{t\beta - 1}{k - 1}$, there exists an $(\alpha, \beta, k, t)$-group decodable code $C$
over $F$ attaining
$$d_{\min}(C) = \mathrm{gdcDistanceBound}(\beta, k, t, (t\alpha)/k, (t\alpha) \bmod k).$$ -/
theorem exists_isParamGroupDecodableCode_hammingMinDist_eq_div_mod
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α β k t : ℕ}
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β) (ht : 0 < t) (hktα : k ≤ t * α)
    (hq : Nat.choose (t * β - 1) (k - 1) < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin (t * β)),
      IsParamGroupDecodableCode α β k t C ∧
      (C : Set (Fin (t * β) → F)).hammingMinDist =
        gdcDistanceBound β k t ((t * α) / k) ((t * α) % k) := by
  have hk : 0 < k := lt_trans hα hαk
  have hs : 1 ≤ (t * α) / k := Nat.div_pos hktα hk
  have hr : (t * α) % k < k := Nat.mod_lt (t * α) hk
  have htα : t * α = ((t * α) / k) * k + (t * α) % k := by
    rw [Nat.mul_comm ((t * α) / k) k, Nat.div_add_mod]
  exact exists_isParamGroupDecodableCode_hammingMinDist_eq_gdcDistanceBound
    hα hαk hαβ ht hs hr htα hq

end Tightness

/-! ### 4. Comparison with the LRC Bound and Concrete Benchmark Witnesses -/

section ComparisonAndWitnesses

/-- **Comparison between the GDC minimum-distance bound and the all-symbol locality bound**: for any
valid GDC parameters ($0 < \alpha < \min(k, \beta)$, $0 < t$, $1 \le s$, $r < k$, and
$t\alpha = sk + r$), the tight GDC distance bound is at most the $(\alpha, \beta - \alpha + 1)_a$
locally repairable code distance bound:
$$\mathrm{gdcDistanceBound}(\beta, k, t, s, r) \le
  \mathrm{localityBound}(t\beta, k, \alpha, \beta - \alpha + 1).$$ -/
theorem gdcDistanceBound_le_localityBound {α β k t s r : ℕ}
    (hα : 0 < α) (hαk : α < k) (hαβ : α < β) (ht : 0 < t)
    (hs : 1 ≤ s) (hr : r < k) (htα : t * α = s * k + r) :
    gdcDistanceBound β k t s r ≤ TauCeti.localityBound (t * β) k α (β - α + 1) := by
  obtain ⟨p, hp_ge, hp_prime⟩ :=
    Nat.exists_infinite_primes (Nat.choose (t * β - 1) (k - 1) + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hq : Nat.choose (t * β - 1) (k - 1) < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    omega
  obtain ⟨C, hC, hdist⟩ :=
    exists_isParamGroupDecodableCode_hammingMinDist_eq_gdcDistanceBound
      (F := ZMod p) hα hαk hαβ ht hs hr htα hq
  rw [← hdist]
  exact hC.hammingMinDist_le_localityBound

/-- **Strict minimum-distance sacrifice from group decodability (Property P2)**: for the valid
parameter tuple $(\alpha, \beta, k, t) = (2, 4, 4, 3)$ ($n = 12, s = 1, r = 2$), the tight GDC
minimum-distance bound is $4$, whereas the $(2, 3)_a$ all-symbol locality bound is $7$. -/
theorem gdcDistanceBound_lt_localityBound_example :
    gdcDistanceBound 4 4 3 1 2 = 4 ∧
    TauCeti.localityBound 12 4 2 3 = 7 ∧
    gdcDistanceBound 4 4 3 1 2 < TauCeti.localityBound 12 4 2 3 := by
  have hgdc : gdcDistanceBound 4 4 3 1 2 = 4 := by
    rw [gdcDistanceBound_def]
    have hceil : ⌈((4 - 2 : ℕ) : ℚ) / (Nat.choose 3 1 : ℚ)⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
  have hlrc : TauCeti.localityBound 12 4 2 3 = 7 := by
    rw [TauCeti.localityBound_eq_nat_div 12 4 (by decide : 1 ≤ 2) 3]
  exact ⟨hgdc, hlrc, by omega⟩

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Concrete intended-domain non-vacuity witness over $\mathbb{F}_{11}$**: for
$(\alpha, \beta, k, t) = (2, 3, 3, 2)$ ($n = 6, s = 1, r = 1, \binom{5}{2} = 10 < 11$), there
exists a $(2, 3, 3, 2)$-group decodable code $C \le (\mathrm{Fin}\, 6 \to \mathrm{ZMod}\, 11)$ of
dimension $3$ with $(2, 2)_a$ all-symbol locality and exact minimum Hamming distance $3$. -/
theorem exists_gdc_zmod11_witness :
    ∃ C : TauCeti.LinearCode (ZMod 11) (Fin 6),
      IsParamGroupDecodableCode 2 3 3 2 C ∧
      Module.finrank (ZMod 11) C = 3 ∧
      TauCeti.HasAllSymbolLocality C 2 2 ∧
      (C : Set (Fin 6 → ZMod 11)).hammingMinDist = 3 := by
  have hq : Nat.choose (2 * 3 - 1) (3 - 1) < Fintype.card (ZMod 11) := by
    rw [ZMod.card]
    decide
  obtain ⟨C, hC, hdist⟩ :=
    exists_isParamGroupDecodableCode_hammingMinDist_eq
      (F := ZMod 11) (α := 2) (β := 3) (k := 3) (t := 2) (s := 1) (r := 1)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  have hceil : ⌈((3 - 1 : ℕ) : ℚ) / (Nat.choose 2 1 : ℚ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rw [hceil] at hdist
  exact ⟨C, hC, hC.finrank_eq, hC.hasAllSymbolLocality, hdist⟩

/-- The Figure 2 bucket configuration `fig2Buckets` for $(\alpha, \beta, k, t) = (4, 6, 6, 3)$
($s = 2, r = 0$) attains the optimal GDC minimum-distance bound $11$. -/
theorem fig2Buckets_attains_gdcDistanceBound :
    minRowWeight (incidenceMatrix fig2Buckets) * 6 -
        maxMinRowRepetition (incidenceMatrix fig2Buckets) + 1 =
      gdcDistanceBound 6 6 3 2 0 ∧
    gdcDistanceBound 6 6 3 2 0 = 11 := by
  obtain ⟨-, -, hw, hrep⟩ := fig2Buckets_properties
  have hgdc : gdcDistanceBound 6 6 3 2 0 = 11 := by
    rw [gdcDistanceBound_def]
    have hceil : ⌈((6 - 0 : ℕ) : ℚ) / (Nat.choose 3 2 : ℚ)⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
  rw [hw, hrep, hgdc]
  exact ⟨rfl, rfl⟩

/-- **Existence and exact minimum distance of the Figure 2 $(4, 6, 6, 3)$-group decodable code**:
over any finite field $F$ with $|F| > \binom{17}{5} = 6188$, there exists a $(4, 6, 6, 3)$-group
decodable code $C \le (\mathrm{Fin}\, 18 \to F)$ with bucket family `fig2Buckets`, dimension $6$,
all-symbol locality $(4, 3)$, and exact minimum Hamming distance $11$. -/
theorem exists_fig2_groupDecodableCode_hammingMinDist_eq_eleven
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 6188 < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin 18),
      IsGroupDecodableCodeFor (β := 6) fig2Buckets C ∧
      IsParamGroupDecodableCode 4 6 6 3 C ∧
      Module.finrank F C = 6 ∧
      TauCeti.HasAllSymbolLocality C 4 3 ∧
      (C : Set (Fin 18 → F)).hammingMinDist = 11 := by
  obtain ⟨hcov, hS, hw, hrep⟩ := fig2Buckets_properties
  have hchoose : Nat.choose (3 * 6 - 1) (6 - 1) = 6188 := by decide
  obtain ⟨C, hC, hdist⟩ :=
    exists_isGroupDecodableCodeFor_hammingMinDist_eq (F := F) (β := 6)
      hcov hS (by decide) (by decide) (by decide) (hchoose.symm ▸ hq)
  rw [hw, hrep] at hdist
  have hParam : IsParamGroupDecodableCode 4 6 6 3 C :=
    (isParamGroupDecodableCode_def 4 6 6 3 C).mpr
      ⟨by decide, by decide, by decide, by decide, fig2Buckets, hS, hC⟩
  exact ⟨C, hC, hParam, hParam.finrank_eq, hParam.hasAllSymbolLocality, hdist⟩

end ComparisonAndWitnesses

end Papers.arxiv_1502_00842
