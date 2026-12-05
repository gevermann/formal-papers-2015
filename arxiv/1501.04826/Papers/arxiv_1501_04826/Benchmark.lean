module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Albert Atserias, Jose L. Balcazar, and Marie Ely Piceno,
"Relative Entailment Among Probabilistic Implications", arXiv:1501.04826 (v5),
https://arxiv.org/abs/1501.04826 (published in Logical Methods in Computer
Science, Vol. 15, Issue 1, 2019, DOI 10.23638/LMCS-15(1:10)2019). Original paper
copyright (c) 2015-2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1501_04826.CriticalThreshold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Five-Attribute Three-Premise Cubic Benchmark (Example 6.4)

Exact computation of the critical threshold `γ_c ≈ 0.56984` and optimal non-uniform weight vector
`λ_c ≈ (0.43016, 0.32472, 0.24512)` for the five-attribute three-premise entailment
`B → ACH, C → AD, D → AB ⊨_γ BCDH → A`, refuting the conjecture that critical thresholds are always
of the form `(k - 1) / k`, formalized from Section 6.2 (Example 6.4, Eqs. (6.2)–(6.5)) of Albert
Atserias, José L. Balcázar, and Marie Ely Piceno, *Relative Entailment Among Probabilistic
Implications* (`arXiv:1501.04826v5`, LMCS 15(1:10), 2019).

## Main declarations

- `critPoly`, `critSum`, `existsUnique_critPoly_eq_zero`, `existsUnique_critSum_eq_one`,
  `gammaCrit`, `gammaCrit_mem_Ioo`, `gammaCrit_critSum_eq_one`,
  `one_lt_critSum_of_lt_gammaCrit`: Eq. (6.2) and Eq. (6.5) governing `γ_c ∈ (0.56984, 0.56985)`.
- `fiveAttrTarget`, `maxCritRatio_threePremiseBench` (Eq. (6.3)), `lambdaCrit`,
  `lambdaCrit_ratios_eq` (Eq. (6.4)), `lambdaCrit_bounds`, `gammaCrit_le_maxCritRatio`,
  `gammaStarOn_threePremiseBench`: exact critical threshold `γ*(threePremiseBench, BCDH) = γ_c`.
- `threePremiseBench_entails_iff_gammaCrit_le`,
  `threePremiseBench_properEntails_iff_gammaCrit_le`, `threePremiseBench_properEntails_gammaCrit`,
  `threePremiseBench_uniform_discrepancy`, `threePremiseBench_uniform_isDualWeightSol_iff`,
  `lambdaCrit_isDualWeightSol_gammaCrit`: entailment, proper entailment, and separation from the
  uniform `(1/3, 1/3, 1/3)` dual threshold `2 / 3`.

## Source correspondence

Anchored to `journal_revision_with_bib.tex` (`arXiv:1501.04826v5`):

- Section 6.2 (Example 6.4, Eqs. (6.2)–(6.5)): all declarations in this module.
-/

public section

namespace Papers.arxiv_1501_04826

section CubicBenchmark

/-- The cubic polynomial `γ^3 - γ^2 + 2γ - 1` governing the 5-attribute benchmark threshold. -/
@[expose]
def critPoly (γ : ℝ) : ℝ := γ ^ 3 - γ ^ 2 + 2 * γ - 1

/-- Definitional unfolding of `critPoly`. -/
theorem critPoly_def (γ : ℝ) : critPoly γ = γ ^ 3 - γ ^ 2 + 2 * γ - 1 := rfl

/-- The left-hand side `1 - γ + (1 - γ)^2 / γ + (1 - γ)^3 / γ^2` of Eq. (6.2). -/
@[expose]
noncomputable def critSum (γ : ℝ) : ℝ := 1 - γ + (1 - γ) ^ 2 / γ + (1 - γ) ^ 3 / γ ^ 2

/-- Definitional unfolding of `critSum`. -/
theorem critSum_def (γ : ℝ) :
    critSum γ = 1 - γ + (1 - γ) ^ 2 / γ + (1 - γ) ^ 3 / γ ^ 2 := rfl

/-- For `γ ≠ 0`, `critSum γ = 1` holds iff `critPoly γ = 0`. -/
theorem critSum_eq_one_iff_critPoly_eq_zero {γ : ℝ} (hγ : γ ≠ 0) :
    critSum γ = 1 ↔ critPoly γ = 0 := by
  rw [critSum_def, critPoly_def]
  have hid : (1 - γ + (1 - γ) ^ 2 / γ + (1 - γ) ^ 3 / γ ^ 2) - 1 =
      -(γ ^ 3 - γ ^ 2 + 2 * γ - 1) / γ ^ 2 := by field_simp [hγ]; ring
  constructor
  · intro h
    have h0 : -(γ ^ 3 - γ ^ 2 + 2 * γ - 1) / γ ^ 2 = 0 := by rw [← hid, h, sub_self]
    linarith [(div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hγ)]
  · intro h
    have h0 : (1 - γ + (1 - γ) ^ 2 / γ + (1 - γ) ^ 3 / γ ^ 2) - 1 = 0 := by
      rw [hid, h, neg_zero, zero_div]
    linarith

/-- The cubic polynomial `critPoly` is strictly increasing on `ℝ`. -/
theorem critPoly_strictMono : StrictMono critPoly := by
  intro a b hab
  rw [critPoly_def, critPoly_def]
  have hquad : 0 < a ^ 2 + a * b + b ^ 2 - a - b + 2 := by
    nlinarith [sq_nonneg (a + b - 1), sq_nonneg a, sq_nonneg b]
  have hdiff : b ^ 3 - b ^ 2 + 2 * b - 1 - (a ^ 3 - a ^ 2 + 2 * a - 1) =
      (b - a) * (a ^ 2 + a * b + b ^ 2 - a - b + 2) := by ring
  linarith [mul_pos (sub_pos.mpr hab) hquad]

/-- The critical sum `critSum` is strictly decreasing on `(0, 1]`. -/
theorem critSum_strictAntiOn : StrictAntiOn critSum (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  have hid_a : critSum a = 1 - a + (1 / a - 1) ^ 2 := by rw [critSum_def]; field_simp [ha0]; ring
  have hid_b : critSum b = 1 - b + (1 / b - 1) ^ 2 := by rw [critSum_def]; field_simp [hb0]; ring
  have hinv : 1 / b - 1 < 1 / a - 1 := by linarith [one_div_lt_one_div_of_lt ha.1 hab]
  have hinv_nn : 0 ≤ 1 / b - 1 := sub_nonneg.mpr ((one_le_div hb.1).mpr hb.2)
  have hsq : (1 / b - 1) ^ 2 < (1 / a - 1) ^ 2 := by
    nlinarith [sq_nonneg ((1 / a - 1) - (1 / b - 1))]
  rw [hid_a, hid_b]; linarith

/-- There exists a unique real root of `critPoly γ = 0`. -/
theorem existsUnique_critPoly_eq_zero : ∃! γ : ℝ, critPoly γ = 0 := by
  have hlo : critPoly (56984 / 100000 : ℝ) ≤ 0 := by rw [critPoly_def]; norm_num
  have hhi : 0 ≤ critPoly (56985 / 100000 : ℝ) := by rw [critPoly_def]; norm_num
  have hcont : Continuous critPoly := by
    change Continuous fun γ : ℝ ↦ γ ^ 3 - γ ^ 2 + 2 * γ - 1; fun_prop
  obtain ⟨γ, _, hγ⟩ := intermediate_value_Icc (by norm_num : (56984 / 100000 : ℝ) ≤ 56985 / 100000)
    hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨γ, hγ, fun x hx ↦ critPoly_strictMono.injective (hx.trans hγ.symm)⟩

/-- **Eq. (6.2)**: there exists a unique nonzero real solution to `critSum γ = 1`. -/
theorem existsUnique_critSum_eq_one : ∃! γ : ℝ, γ ≠ 0 ∧ critSum γ = 1 := by
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_critPoly_eq_zero
  have hγ0 : γ ≠ 0 := fun h0 ↦ by rw [h0, critPoly_def] at hγ; norm_num at hγ
  refine ⟨γ, ⟨hγ0, (critSum_eq_one_iff_critPoly_eq_zero hγ0).mpr hγ⟩, ?_⟩
  rintro x ⟨hx0, hx1⟩; exact huniq x ((critSum_eq_one_iff_critPoly_eq_zero hx0).mp hx1)

/-- The unique real root `γ_c` of `γ^3 - γ^2 + 2γ - 1 = 0`. -/
@[expose]
noncomputable def gammaCrit : ℝ := Classical.choose existsUnique_critPoly_eq_zero.exists

/-- `gammaCrit` satisfies `critPoly gammaCrit = 0`. -/
theorem gammaCrit_spec : critPoly gammaCrit = 0 :=
  Classical.choose_spec existsUnique_critPoly_eq_zero.exists

/-- Any real root of `critPoly γ = 0` equals `gammaCrit`. -/
theorem gammaCrit_eq_of_critPoly_eq_zero {γ : ℝ} (hγ : critPoly γ = 0) : γ = gammaCrit :=
  critPoly_strictMono.injective (hγ.trans gammaCrit_spec.symm)

private lemma gammaCrit_tight_mem_Ioo :
    gammaCrit ∈ Set.Ioo (569840 / 1000000 : ℝ) (5698405 / 10000000) := by
  have hlo : critPoly (569840 / 1000000 : ℝ) < critPoly gammaCrit := by
    rw [gammaCrit_spec, critPoly_def]; norm_num
  have hhi : critPoly gammaCrit < critPoly (5698405 / 10000000 : ℝ) := by
    rw [gammaCrit_spec, critPoly_def]; norm_num
  exact ⟨critPoly_strictMono.lt_iff_lt.mp hlo, critPoly_strictMono.lt_iff_lt.mp hhi⟩

/-- `gammaCrit` lies in `(0.56984, 0.56985)`. -/
theorem gammaCrit_mem_Ioo : gammaCrit ∈ Set.Ioo (56984 / 100000 : ℝ) (56985 / 100000) :=
  ⟨by linarith [gammaCrit_tight_mem_Ioo.1], by linarith [gammaCrit_tight_mem_Ioo.2]⟩

/-- `gammaCrit` is strictly positive. -/
theorem gammaCrit_pos : 0 < gammaCrit := by linarith [gammaCrit_mem_Ioo.1]

/-- `gammaCrit` is strictly less than `1`. -/
theorem gammaCrit_lt_one : gammaCrit < 1 := by linarith [gammaCrit_mem_Ioo.2]

/-- `gammaCrit` satisfies Eq. (6.2): `critSum gammaCrit = 1`. -/
theorem gammaCrit_critSum_eq_one : critSum gammaCrit = 1 :=
  (critSum_eq_one_iff_critPoly_eq_zero gammaCrit_pos.ne').mpr gammaCrit_spec

/-- **Eq. (6.5)**: for every `0 < γ₀ < gammaCrit`, `1 < critSum γ₀`. -/
theorem one_lt_critSum_of_lt_gammaCrit {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ : γ₀ < gammaCrit) :
    1 < critSum γ₀ := by
  have hlt := critSum_strictAntiOn ⟨hγ₀, (hγ.trans gammaCrit_lt_one).le⟩
    ⟨gammaCrit_pos, gammaCrit_lt_one.le⟩ hγ
  rwa [gammaCrit_critSum_eq_one] at hlt

/-- The conclusion `BCDH → A` (`⟨{1, 2, 3, 4}, {0}⟩`) of Example 6.4. -/
@[expose]
def fiveAttrTarget : PartialImpl (Fin 5) := ⟨{1, 2, 3, 4}, {0}⟩

/-- Definitional unfolding of `fiveAttrTarget`. -/
theorem fiveAttrTarget_def : fiveAttrTarget = ⟨{1, 2, 3, 4}, {0}⟩ := rfl

private lemma threePremiseBench_zero : threePremiseBench 0 = ⟨{1}, {0, 2, 4}⟩ := rfl
private lemma threePremiseBench_one : threePremiseBench 1 = ⟨{2}, {0, 3}⟩ := rfl
private lemma threePremiseBench_two : threePremiseBench 2 = ⟨{3}, {0, 1}⟩ := rfl

private lemma threePremiseBench_sum_witnesses (lam : Fin 3 → ℝ) (Z : Finset (Fin 5)) :
    (∑ i ∈ witnessingPremises threePremiseBench Finset.univ Z, lam i) =
      (if ({0, 1, 2, 4} : Finset (Fin 5)) ⊆ Z then lam 0 else 0) +
      (if ({0, 2, 3} : Finset (Fin 5)) ⊆ Z then lam 1 else 0) +
      (if ({0, 1, 3} : Finset (Fin 5)) ⊆ Z then lam 2 else 0) := by
  rw [witnessingPremises_eq_filter, Finset.sum_filter, Fin.sum_univ_three]
  have h0 : (threePremiseBench 0).Witnesses Z ↔ ({0, 1, 2, 4} : Finset (Fin 5)) ⊆ Z := by
    rw [threePremiseBench_zero, PartialImpl.witnesses_def,
      show ({1} ∪ {0, 2, 4} : Finset (Fin 5)) = {0, 1, 2, 4} by decide]
  have h1 : (threePremiseBench 1).Witnesses Z ↔ ({0, 2, 3} : Finset (Fin 5)) ⊆ Z := by
    rw [threePremiseBench_one, PartialImpl.witnesses_def,
      show ({2} ∪ {0, 3} : Finset (Fin 5)) = {0, 2, 3} by decide]
  have h2 : (threePremiseBench 2).Witnesses Z ↔ ({0, 1, 3} : Finset (Fin 5)) ⊆ Z := by
    rw [threePremiseBench_two, PartialImpl.witnesses_def,
      show ({3} ∪ {0, 1} : Finset (Fin 5)) = {0, 1, 3} by decide]
  simp only [h0, h1, h2]

private lemma threePremiseBench_sum_covers (lam : Fin 3 → ℝ) (Z : Finset (Fin 5)) :
    (∑ i ∈ coveringPremises threePremiseBench Finset.univ Z, lam i) =
      (if (1 : Fin 5) ∈ Z then lam 0 else 0) +
      (if (2 : Fin 5) ∈ Z then lam 1 else 0) +
      (if (3 : Fin 5) ∈ Z then lam 2 else 0) := by
  rw [coveringPremises_eq_filter, Finset.sum_filter, Fin.sum_univ_three]
  have h0 : (threePremiseBench 0).Covers Z ↔ (1 : Fin 5) ∈ Z := by
    rw [threePremiseBench_zero, PartialImpl.covers_iff, Finset.singleton_subset_iff]
  have h1 : (threePremiseBench 1).Covers Z ↔ (2 : Fin 5) ∈ Z := by
    rw [threePremiseBench_one, PartialImpl.covers_iff, Finset.singleton_subset_iff]
  have h2 : (threePremiseBench 2).Covers Z ↔ (3 : Fin 5) ∈ Z := by
    rw [threePremiseBench_two, PartialImpl.covers_iff, Finset.singleton_subset_iff]
  simp only [h0, h1, h2]

private lemma ratio_dom_23 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c / (a + c) ≤ (b + c) / (a + b + c) := by
  rcases (add_nonneg ha hc).eq_or_lt with hac0 | hac_pos
  · rw [← hac0, div_zero]; exact div_nonneg (add_nonneg hb hc) (by linarith)
  · rw [div_le_div_iff₀ hac_pos (by linarith)]; nlinarith [mul_nonneg ha hb]

private lemma critRatio_threePremiseBench_le {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {Z : Finset (Fin 5)} (hZ : ¬ ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ Z) :
    critRatio threePremiseBench Finset.univ lam Z ≤
      max ((lam 1 + lam 2) / (lam 0 + lam 1 + lam 2))
        (max (lam 0 / (lam 0 + lam 1)) (lam 1 / (lam 1 + lam 2))) := by
  let M := max ((lam 1 + lam 2) / (lam 0 + lam 1 + lam 2))
    (max (lam 0 / (lam 0 + lam 1)) (lam 1 / (lam 1 + lam 2)))
  have h0 := hlam 0; have h1 := hlam 1; have h2 := hlam 2
  have hM_nn : 0 ≤ M := le_trans (div_nonneg (add_nonneg h1 h2) (by linarith)) (le_max_left _ _)
  rw [critRatio_def, threePremiseBench_sum_witnesses, threePremiseBench_sum_covers]
  by_cases hw0 : ({0, 1, 2, 4} : Finset (Fin 5)) ⊆ Z
  · have h1Z : (1 : Fin 5) ∈ Z := hw0 (by decide)
    have h2Z : (2 : Fin 5) ∈ Z := hw0 (by decide)
    have h4Z : (4 : Fin 5) ∈ Z := hw0 (by decide)
    have h3Z : (3 : Fin 5) ∉ Z := fun h3 ↦ hZ (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h1Z, h2Z, h3, h4Z⟩)
    have hnw1 : ¬ ({0, 2, 3} : Finset (Fin 5)) ⊆ Z := fun h ↦ h3Z (h (by decide))
    have hnw2 : ¬ ({0, 1, 3} : Finset (Fin 5)) ⊆ Z := fun h ↦ h3Z (h (by decide))
    simp only [hw0, ↓reduceIte, hnw1, hnw2, h1Z, h2Z, h3Z, add_zero]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · by_cases hw1 : ({0, 2, 3} : Finset (Fin 5)) ⊆ Z
    · have h2Z : (2 : Fin 5) ∈ Z := hw1 (by decide)
      have h3Z : (3 : Fin 5) ∈ Z := hw1 (by decide)
      by_cases h1Z : (1 : Fin 5) ∈ Z
      · have hw2 : ({0, 1, 3} : Finset (Fin 5)) ⊆ Z := by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hw1 (by decide), h1Z, h3Z⟩
        simp only [hw0, ↓reduceIte, hw1, hw2, h1Z, h2Z, h3Z, zero_add]; exact le_max_left _ _
      · have hnw2 : ¬ ({0, 1, 3} : Finset (Fin 5)) ⊆ Z := fun h ↦ h1Z (h (by decide))
        simp only [hw0, ↓reduceIte, hw1, hnw2, h1Z, h2Z, h3Z, zero_add, add_zero]
        exact le_trans (le_max_right (lam 0 / (lam 0 + lam 1)) (lam 1 / (lam 1 + lam 2)))
          (le_max_right _ _)
    · by_cases hw2 : ({0, 1, 3} : Finset (Fin 5)) ⊆ Z
      · have h1Z : (1 : Fin 5) ∈ Z := hw2 (by decide)
        have h3Z : (3 : Fin 5) ∈ Z := hw2 (by decide)
        have h2Z : (2 : Fin 5) ∉ Z := fun h2 ↦ hw1 (by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hw2 (by decide), h2, h3Z⟩)
        simp only [hw0, ↓reduceIte, hw1, hw2, h1Z, h2Z, h3Z, zero_add, add_zero]
        exact (ratio_dom_23 h0 h1 h2).trans (le_max_left _ _)
      · simp only [hw0, ↓reduceIte, hw1, hw2, add_zero, zero_div]; exact hM_nn

/-- **Eq. (6.3)**: explicit formula for `maxCritRatio` on `threePremiseBench` toward `{1, 2, 3, 4}`
(`BCDH`) for every simplex vector `lam`. -/
theorem maxCritRatio_threePremiseBench {lam : Fin 3 → ℝ}
    (hlam : IsWeightSimplex Finset.univ lam) :
    maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lam =
      max ((lam 1 + lam 2) / (lam 0 + lam 1 + lam 2))
        (max (lam 0 / (lam 0 + lam 1)) (lam 1 / (lam 1 + lam 2))) := by
  have hnn : ∀ i, 0 ≤ lam i := fun i ↦ hlam.nonneg (Finset.mem_univ i)
  have hM_nn : 0 ≤ max ((lam 1 + lam 2) / (lam 0 + lam 1 + lam 2))
      (max (lam 0 / (lam 0 + lam 1)) (lam 1 / (lam 1 + lam 2))) :=
    le_trans (div_nonneg (add_nonneg (hnn 1) (hnn 2)) (by linarith [hnn 0, hnn 1, hnn 2]))
      (le_max_left _ _)
  have hmax_nn : 0 ≤ maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lam :=
    relMaxCritRatio_nonneg fun i _ ↦ hnn i
  refine le_antisymm
    ((maxCritRatio_le_iff hM_nn).mpr fun Z hZ ↦ critRatio_threePremiseBench_le hnn hZ) ?_
  have hbound : ∀ Z : Finset (Fin 5), ¬ ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ Z →
      critRatio threePremiseBench Finset.univ lam Z ≤
        maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lam :=
    (maxCritRatio_le_iff hmax_nn).mp le_rfl
  have hc1 : critRatio threePremiseBench Finset.univ lam {0, 1, 2, 3} =
      (lam 1 + lam 2) / (lam 0 + lam 1 + lam 2) := by
    rw [critRatio_def, threePremiseBench_sum_witnesses, threePremiseBench_sum_covers]
    simp [show ¬ ({0, 1, 2, 4} : Finset (Fin 5)) ⊆ {0, 1, 2, 3} by decide,
      show ({0, 2, 3} : Finset (Fin 5)) ⊆ {0, 1, 2, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 5)) ⊆ {0, 1, 2, 3} by decide,
      show (1 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) by decide,
      show (2 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) by decide,
      show (3 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) by decide]
  have hc2 : critRatio threePremiseBench Finset.univ lam {0, 1, 2, 4} =
      lam 0 / (lam 0 + lam 1) := by
    rw [critRatio_def, threePremiseBench_sum_witnesses, threePremiseBench_sum_covers]
    simp [show ¬ ({0, 2, 3} : Finset (Fin 5)) ⊆ {0, 1, 2, 4} by decide,
      show ¬ ({0, 1, 3} : Finset (Fin 5)) ⊆ {0, 1, 2, 4} by decide,
      show (1 : Fin 5) ∈ ({0, 1, 2, 4} : Finset (Fin 5)) by decide,
      show (2 : Fin 5) ∈ ({0, 1, 2, 4} : Finset (Fin 5)) by decide,
      show (3 : Fin 5) ∉ ({0, 1, 2, 4} : Finset (Fin 5)) by decide]
  have hc3 : critRatio threePremiseBench Finset.univ lam {0, 2, 3, 4} =
      lam 1 / (lam 1 + lam 2) := by
    rw [critRatio_def, threePremiseBench_sum_witnesses, threePremiseBench_sum_covers]
    simp [show ¬ ({0, 1, 2, 4} : Finset (Fin 5)) ⊆ {0, 2, 3, 4} by decide,
      show ({0, 2, 3} : Finset (Fin 5)) ⊆ {0, 2, 3, 4} by decide,
      show ¬ ({0, 1, 3} : Finset (Fin 5)) ⊆ {0, 2, 3, 4} by decide,
      show (1 : Fin 5) ∉ ({0, 2, 3, 4} : Finset (Fin 5)) by decide,
      show (2 : Fin 5) ∈ ({0, 2, 3, 4} : Finset (Fin 5)) by decide,
      show (3 : Fin 5) ∈ ({0, 2, 3, 4} : Finset (Fin 5)) by decide]
  exact max_le (hc1 ▸ hbound {0, 1, 2, 3} (by decide))
    (max_le (hc2 ▸ hbound {0, 1, 2, 4} (by decide)) (hc3 ▸ hbound {0, 2, 3, 4} (by decide)))

/-- The optimal critical multiplier vector `λ_c` for Example 6.4. -/
@[expose]
noncomputable def lambdaCrit : Fin 3 → ℝ :=
  ![1 - gammaCrit, (1 - gammaCrit) ^ 2 / gammaCrit, (1 - gammaCrit) ^ 3 / gammaCrit ^ 2]

/-- Every component of `lambdaCrit` is strictly positive. -/
theorem lambdaCrit_pos (i : Fin 3) : 0 < lambdaCrit i := by
  have h0 := gammaCrit_pos; have h1 := sub_pos.mpr gammaCrit_lt_one
  fin_cases i
  · exact h1
  · exact div_pos (pow_pos h1 2) h0
  · exact div_pos (pow_pos h1 3) (pow_pos h0 2)

/-- `lambdaCrit` belongs to `IsWeightSimplex Finset.univ`. -/
theorem lambdaCrit_isWeightSimplex : IsWeightSimplex Finset.univ lambdaCrit := by
  refine ⟨fun i _ ↦ (lambdaCrit_pos i).le, ?_⟩
  rw [Fin.sum_univ_three]
  change 1 - gammaCrit + (1 - gammaCrit) ^ 2 / gammaCrit +
      (1 - gammaCrit) ^ 3 / gammaCrit ^ 2 = 1
  rw [← critSum_def, gammaCrit_critSum_eq_one]

/-- **Eq. (6.4)**: all three critical ratios equal `gammaCrit` at `lambdaCrit`, and
`maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lambdaCrit = gammaCrit`. -/
theorem lambdaCrit_ratios_eq :
    (lambdaCrit 1 + lambdaCrit 2) / (lambdaCrit 0 + lambdaCrit 1 + lambdaCrit 2) = gammaCrit ∧
      lambdaCrit 0 / (lambdaCrit 0 + lambdaCrit 1) = gammaCrit ∧
      lambdaCrit 1 / (lambdaCrit 1 + lambdaCrit 2) = gammaCrit ∧
      maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lambdaCrit = gammaCrit := by
  have hg0 : gammaCrit ≠ 0 := gammaCrit_pos.ne'
  have h1g : 1 - gammaCrit ≠ 0 := (sub_pos.mpr gammaCrit_lt_one).ne'
  have hsum : lambdaCrit 0 + lambdaCrit 1 + lambdaCrit 2 = 1 := by
    simpa only [Fin.sum_univ_three] using lambdaCrit_isWeightSimplex.sum_eq_one
  have hr1 : (lambdaCrit 1 + lambdaCrit 2) / (lambdaCrit 0 + lambdaCrit 1 + lambdaCrit 2) =
      gammaCrit := by
    rw [hsum, div_one]; have h0 : lambdaCrit 0 = 1 - gammaCrit := rfl; linarith
  have hr2 : lambdaCrit 0 / (lambdaCrit 0 + lambdaCrit 1) = gammaCrit := by
    change (1 - gammaCrit) / ((1 - gammaCrit) + (1 - gammaCrit) ^ 2 / gammaCrit) = gammaCrit
    field_simp [hg0, h1g]; ring
  have hr3 : lambdaCrit 1 / (lambdaCrit 1 + lambdaCrit 2) = gammaCrit := by
    change ((1 - gammaCrit) ^ 2 / gammaCrit) /
        ((1 - gammaCrit) ^ 2 / gammaCrit + (1 - gammaCrit) ^ 3 / gammaCrit ^ 2) = gammaCrit
    field_simp [hg0, h1g]; ring
  have hmax : maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lambdaCrit = gammaCrit := by
    rw [maxCritRatio_threePremiseBench lambdaCrit_isWeightSimplex,
      hr1, hr2, hr3, max_self, max_self]
  exact ⟨hr1, hr2, hr3, hmax⟩

/-- Numerical bounds on the components of `lambdaCrit`:
`λ_c ≈ (0.43016, 0.32472, 0.24512)`. -/
theorem lambdaCrit_bounds :
    ((0.430159 : ℝ) < lambdaCrit 0 ∧ lambdaCrit 0 < 0.430160) ∧
      ((0.324717 : ℝ) < lambdaCrit 1 ∧ lambdaCrit 1 < 0.324719) ∧
      ((0.245121 : ℝ) < lambdaCrit 2 ∧ lambdaCrit 2 < 0.245124) := by
  obtain ⟨hg_lo, hg_hi⟩ := gammaCrit_tight_mem_Ioo
  have h1g_lo : (0.4301595 : ℝ) < 1 - gammaCrit := by linarith
  have h1g_hi : 1 - gammaCrit < (0.430160 : ℝ) := by linarith
  have h1_lo : (0.324717 : ℝ) < lambdaCrit 1 := by
    change (0.324717 : ℝ) < (1 - gammaCrit) ^ 2 / gammaCrit
    rw [lt_div_iff₀ gammaCrit_pos]
    nlinarith [show (0.4301595 : ℝ) ^ 2 < (1 - gammaCrit) ^ 2 by nlinarith]
  have h1_hi : lambdaCrit 1 < (0.324719 : ℝ) := by
    change (1 - gammaCrit) ^ 2 / gammaCrit < (0.324719 : ℝ)
    rw [div_lt_iff₀ gammaCrit_pos]
    nlinarith [show (1 - gammaCrit) ^ 2 < (0.430160 : ℝ) ^ 2 by nlinarith]
  have h2_lo : (0.245121 : ℝ) < lambdaCrit 2 := by
    change (0.245121 : ℝ) < (1 - gammaCrit) ^ 3 / gammaCrit ^ 2
    rw [lt_div_iff₀ (pow_pos gammaCrit_pos 2)]
    have hc := pow_lt_pow_left₀ h1g_lo (by norm_num) (by decide : 3 ≠ 0)
    have hs : gammaCrit ^ 2 < (0.5698405 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h2_hi : lambdaCrit 2 < (0.245124 : ℝ) := by
    change (1 - gammaCrit) ^ 3 / gammaCrit ^ 2 < (0.245124 : ℝ)
    rw [div_lt_iff₀ (pow_pos gammaCrit_pos 2)]
    have hc := pow_lt_pow_left₀ h1g_hi (sub_pos.mpr gammaCrit_lt_one).le (by decide : 3 ≠ 0)
    have hs : (0.569840 : ℝ) ^ 2 < gammaCrit ^ 2 := by nlinarith
    nlinarith
  exact ⟨⟨by change (0.430159 : ℝ) < 1 - gammaCrit; linarith,
    by change 1 - gammaCrit < (0.430160 : ℝ); exact h1g_hi⟩, ⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩

/-- For every `lam` in the weight simplex on `Fin 3`, `gammaCrit ≤ maxCritRatio`. -/
theorem gammaCrit_le_maxCritRatio {lam : Fin 3 → ℝ} (hlam : IsWeightSimplex Finset.univ lam) :
    gammaCrit ≤ maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lam := by
  by_contra hlt; push Not at hlt
  let γ₀ : ℝ := maxCritRatio threePremiseBench Finset.univ {1, 2, 3, 4} lam
  have hmax := maxCritRatio_threePremiseBench hlam
  have hr1 : (lam 1 + lam 2) / (lam 0 + lam 1 + lam 2) ≤ γ₀ := (le_max_left _ _).trans_eq hmax.symm
  have hr2 : lam 0 / (lam 0 + lam 1) ≤ γ₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_eq hmax.symm
  have hr3 : lam 1 / (lam 1 + lam 2) ≤ γ₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_eq hmax.symm
  have hsum : lam 0 + lam 1 + lam 2 = 1 := by
    simpa only [Fin.sum_univ_three] using hlam.sum_eq_one
  have h0_nn := hlam.nonneg (Finset.mem_univ 0)
  have h1_nn := hlam.nonneg (Finset.mem_univ 1)
  have h2_nn := hlam.nonneg (Finset.mem_univ 2)
  rw [hsum, div_one] at hr1
  have h1g : 0 < 1 - γ₀ := by linarith [gammaCrit_lt_one]
  have hlam0_lb : 1 - γ₀ ≤ lam 0 := by linarith
  have hlam0_pos : 0 < lam 0 := h1g.trans_le hlam0_lb
  rw [div_le_iff₀ (by linarith)] at hr2
  have hγ₀_pos : 0 < γ₀ := by
    by_contra hle0; push Not at hle0
    have hnn0 : 0 ≤ γ₀ := relMaxCritRatio_nonneg fun i hi ↦ hlam.nonneg hi
    rw [le_antisymm hle0 hnn0, zero_mul] at hr2; linarith
  have hlam1_lb : (1 - γ₀) ^ 2 / γ₀ ≤ lam 1 := by
    rw [div_le_iff₀ hγ₀_pos]; nlinarith [mul_le_mul_of_nonneg_left hlam0_lb h1g.le]
  have hlam1_pos : 0 < lam 1 := (div_pos (pow_pos h1g 2) hγ₀_pos).trans_le hlam1_lb
  rw [div_le_iff₀ (by linarith)] at hr3
  have hlam2_lb : (1 - γ₀) ^ 3 / γ₀ ^ 2 ≤ lam 2 := by
    rw [div_le_iff₀ (pow_pos hγ₀_pos 2)]
    have h1 : (1 - γ₀) * lam 1 ≤ γ₀ * lam 2 := by linarith
    have h2 : (1 - γ₀) ^ 3 / γ₀ ≤ (1 - γ₀) * lam 1 := by
      have : (1 - γ₀) * ((1 - γ₀) ^ 2 / γ₀) = (1 - γ₀) ^ 3 / γ₀ := by ring
      rw [← this]; exact mul_le_mul_of_nonneg_left hlam1_lb h1g.le
    have h3 : (1 - γ₀) ^ 3 ≤ γ₀ * ((1 - γ₀) * lam 1) := by
      rwa [div_le_iff₀ hγ₀_pos, mul_comm _ γ₀] at h2
    linarith [mul_le_mul_of_nonneg_left h1 hγ₀_pos.le,
      show γ₀ ^ 2 * lam 2 = γ₀ * (γ₀ * lam 2) by ring]
  have hcrit_le : critSum γ₀ ≤ 1 := by rw [critSum_def]; linarith
  exact absurd (one_lt_critSum_of_lt_gammaCrit hγ₀_pos hlt) (not_lt.mpr hcrit_le)

/-- **Example 6.4**: `gammaStarOn threePremiseBench Finset.univ {1, 2, 3, 4} = gammaCrit`. -/
theorem gammaStarOn_threePremiseBench :
    gammaStarOn threePremiseBench Finset.univ {1, 2, 3, 4} = gammaCrit :=
  le_antisymm
    (lambdaCrit_ratios_eq.2.2.2 ▸
      relGammaStarOn_le_of_mem (B := ∅) lambdaCrit_isWeightSimplex)
    ((le_relGammaStarOn_iff Finset.univ_nonempty).mpr fun _ hlam ↦ gammaCrit_le_maxCritRatio hlam)

private lemma threePremiseBench_ante_subset :
    Finset.univ.biUnion (fun i ↦ (threePremiseBench i).ante) ⊆ fiveAttrTarget.ante := by
  refine Finset.biUnion_subset.mpr fun i _ ↦ ?_
  fin_cases i <;> dsimp
  · rw [threePremiseBench_zero, fiveAttrTarget_def]; decide
  · rw [threePremiseBench_one, fiveAttrTarget_def]; decide
  · rw [threePremiseBench_two, fiveAttrTarget_def]; decide

private lemma threePremiseBench_support_cover :
    fiveAttrTarget.ante ⊆ Finset.univ.biUnion (fun i ↦ (threePremiseBench i).support) := by
  intro x hx; rw [fiveAttrTarget_def] at hx
  fin_cases x <;> dsimp at hx ⊢
  · exfalso; revert hx; decide
  · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by
      rw [threePremiseBench_zero, PartialImpl.mem_support]; decide⟩
  · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, by
      rw [threePremiseBench_one, PartialImpl.mem_support]; decide⟩
  · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ 2, by
      rw [threePremiseBench_two, PartialImpl.mem_support]; decide⟩
  · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by
      rw [threePremiseBench_zero, PartialImpl.mem_support]; decide⟩

private lemma threePremiseBench_cons_subset :
    ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      fiveAttrTarget.cons ⊆ fiveAttrTarget.ante ∪ (threePremiseBench i).cons := by
  intro i _
  fin_cases i <;> dsimp
  · rw [threePremiseBench_zero, fiveAttrTarget_def]; decide
  · rw [threePremiseBench_one, fiveAttrTarget_def]; decide
  · rw [threePremiseBench_two, fiveAttrTarget_def]; decide

private lemma finset_fin3_card_lt_two {L : Finset (Fin 3)} (hlt : L.card < 2) :
    L = ∅ ∨ L = {0} ∨ L = {1} ∨ L = {2} := by revert L hlt; decide

private lemma threePremiseBench_not_subset_of_card_le_two {L : Finset (Fin 3)}
    (hL : L.card ≤ 2) (hnice : EnforcesHomogeneityOn threePremiseBench L) :
    ¬ fiveAttrTarget.ante ⊆ L.biUnion (fun i ↦ (threePremiseBench i).support) := by
  rcases Nat.lt_or_eq_of_le hL with hlt | heq
  · rcases finset_fin3_card_lt_two hlt with rfl | rfl | rfl | rfl
    · rw [Finset.biUnion_empty, fiveAttrTarget_def]; decide
    · rw [Finset.singleton_biUnion, threePremiseBench_zero, PartialImpl.support_def,
        fiveAttrTarget_def]; decide
    · rw [Finset.singleton_biUnion, threePremiseBench_one, PartialImpl.support_def,
        fiveAttrTarget_def]; decide
    · rw [Finset.singleton_biUnion, threePremiseBench_two, PartialImpl.support_def,
        fiveAttrTarget_def]; decide
  · exact absurd hnice (threePremiseBench_not_enforcesHomogeneityOn_of_card_eq_two heq)

/-- **Example 6.4**: for `γ ∈ (0, 1)`, `threePremiseBench` entails `fiveAttrTarget` (`BCDH → A`)
at confidence `γ` iff `gammaCrit ≤ γ`. -/
theorem threePremiseBench_entails_iff_gammaCrit_le {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    EntailsOn threePremiseBench Finset.univ γ fiveAttrTarget ↔ gammaCrit ≤ γ := by
  rw [entailsOn_eq_relEntailsOn, relEntailsOn_iff_relGammaStar (k := 3) hγ.1 hγ.2]
  simp only [closure_empty_background]
  constructor
  · rintro (hsub | ⟨L, _, hnice, _, hsupp, _, hbot | hgam⟩)
    · exfalso; rw [fiveAttrTarget_def] at hsub
      exact (by decide : ¬ ({0} : Finset (Fin 5)) ⊆ {1, 2, 3, 4}) hsub
    · exfalso; rw [fiveAttrTarget_def] at hbot
      exact (by decide : ({1, 2, 3, 4} : Finset (Fin 5)) ≠ ∅) hbot
    · have hL_eq : L = Finset.univ := by
        by_contra hne
        have hlt : L.card < (Finset.univ : Finset (Fin 3)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
        simp only [Finset.card_univ, Fintype.card_fin] at hlt
        exact threePremiseBench_not_subset_of_card_le_two (by omega) hnice hsupp
      subst hL_eq
      rwa [relGammaStarOn_image, fiveAttrTarget_def, ← gammaStarOn_eq_relGammaStarOn,
        gammaStarOn_threePremiseBench] at hgam
  · intro hgam
    refine Or.inr ⟨Finset.univ, Finset.univ_nonempty, threePremiseBench_enforcesHomogeneityOn,
      threePremiseBench_ante_subset, threePremiseBench_support_cover,
      threePremiseBench_cons_subset, Or.inr ?_⟩
    rw [relGammaStarOn_image, fiveAttrTarget_def, ← gammaStarOn_eq_relGammaStarOn,
      gammaStarOn_threePremiseBench]
    exact hgam

/-- **Example 6.4**: for `γ ∈ (0, 1)`, `threePremiseBench` properly entails `fiveAttrTarget` at
confidence `γ` iff `gammaCrit ≤ γ`. -/
theorem threePremiseBench_properEntails_iff_gammaCrit_le {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ProperEntailsOn threePremiseBench Finset.univ γ fiveAttrTarget ↔ gammaCrit ≤ γ := by
  rw [properEntailsOn_iff_erase, threePremiseBench_entails_iff_gammaCrit_le hγ]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i _ hEnt ↦ ?_⟩⟩
  let K : Finset (Fin 3) := Finset.univ.erase i
  have hKcard : K.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [entailsOn_eq_relEntailsOn, relEntailsOn_iff_relGammaStarOn hγ.1 hγ.2] at hEnt
  simp only [closure_empty_background] at hEnt
  rcases hEnt with hsub | ⟨L, hLK, _, hnice, _, hsupp, _⟩
  · rw [fiveAttrTarget_def] at hsub
    exact (by decide : ¬ ({0} : Finset (Fin 5)) ⊆ {1, 2, 3, 4}) hsub
  · exact threePremiseBench_not_subset_of_card_le_two ((Finset.card_le_card hLK).trans_eq hKcard)
      hnice hsupp

/-- `threePremiseBench` properly entails `fiveAttrTarget` at `gammaCrit`. -/
theorem threePremiseBench_properEntails_gammaCrit :
    ProperEntailsOn threePremiseBench Finset.univ gammaCrit fiveAttrTarget :=
  (threePremiseBench_properEntails_iff_gammaCrit_le ⟨gammaCrit_pos, gammaCrit_lt_one⟩).mpr le_rfl

/-- At `Z = {0, 1, 2, 3}` (`ABCD`), the uniform vector `1 / 3` exceeds the weight of
`fiveAttrTarget` by `2 / 3 - γ`. -/
theorem threePremiseBench_uniform_discrepancy (γ : ℝ) :
    ∑ i : Fin 3, (1 / 3 : ℝ) * weight ({0, 1, 2, 3} : Finset (Fin 5)) γ (threePremiseBench i) -
      weight ({0, 1, 2, 3} : Finset (Fin 5)) γ fiveAttrTarget = 2 / 3 - γ := by
  have hw0 : weight ({0, 1, 2, 3} : Finset (Fin 5)) γ (threePremiseBench 0) = -γ := by
    apply weight_of_violates; rw [threePremiseBench_zero, PartialImpl.violates_iff]; decide
  have hw1 : weight ({0, 1, 2, 3} : Finset (Fin 5)) γ (threePremiseBench 1) = 1 - γ := by
    apply weight_of_witnesses; rw [threePremiseBench_one, PartialImpl.witnesses_def]; decide
  have hw2 : weight ({0, 1, 2, 3} : Finset (Fin 5)) γ (threePremiseBench 2) = 1 - γ := by
    apply weight_of_witnesses; rw [threePremiseBench_two, PartialImpl.witnesses_def]; decide
  have hwt : weight ({0, 1, 2, 3} : Finset (Fin 5)) γ fiveAttrTarget = 0 := by
    apply weight_of_not_covers; rw [fiveAttrTarget_def, PartialImpl.covers_iff]; decide
  rw [Fin.sum_univ_three, hw0, hw1, hw2, hwt]; ring

/-- For `γ ∈ (0, 1)`, `fun _ ↦ 1 / 3` is a dual weight solution for `threePremiseBench` toward
`fiveAttrTarget` iff `2 / 3 ≤ γ`. -/
theorem threePremiseBench_uniform_isDualWeightSol_iff {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsDualWeightSol threePremiseBench Finset.univ γ fiveAttrTarget (fun _ ↦ 1 / 3) ↔
      (2 : ℝ) / 3 ≤ γ := by
  constructor
  · intro hsol; by_contra hlt; push Not at hlt
    have hle := hsol.le_weight {0, 1, 2, 3}
    have hdisc := threePremiseBench_uniform_discrepancy γ
    change ∑ i : Fin 3, (1 / 3 : ℝ) * weight {0, 1, 2, 3} γ (threePremiseBench i) ≤
      weight {0, 1, 2, 3} γ fiveAttrTarget at hle
    linarith
  · intro hge
    have hsimplex : IsWeightSimplex Finset.univ (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
      ⟨fun _ _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
    have hmax : relMaxCritRatio ∅ threePremiseBench Finset.univ fiveAttrTarget.ante
        (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ≤ γ := by
      change maxCritRatio threePremiseBench Finset.univ fiveAttrTarget.ante
        (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ≤ γ
      rw [fiveAttrTarget_def, maxCritRatio_threePremiseBench hsimplex]; norm_num; exact hge
    exact isRelDualWeightSol_of_relMaxCritRatio_le (B := ∅) hγ.1.le hγ.2.le hsimplex
      threePremiseBench_ante_subset threePremiseBench_cons_subset hmax

/-- `lambdaCrit` is an explicit dual weight solution witnessing `threePremiseBench` entailing
`fiveAttrTarget` at `gammaCrit`. -/
theorem lambdaCrit_isDualWeightSol_gammaCrit :
    IsDualWeightSol threePremiseBench Finset.univ gammaCrit fiveAttrTarget lambdaCrit :=
  isRelDualWeightSol_of_relMaxCritRatio_le (B := ∅) gammaCrit_pos.le gammaCrit_lt_one.le
    lambdaCrit_isWeightSimplex threePremiseBench_ante_subset threePremiseBench_cons_subset
    (by
      change maxCritRatio threePremiseBench Finset.univ fiveAttrTarget.ante lambdaCrit ≤ gammaCrit
      rw [fiveAttrTarget_def]; exact lambdaCrit_ratios_eq.2.2.2.le)

end CubicBenchmark

end Papers.arxiv_1501_04826
