module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.QuasisymmetricBridge
public import Papers.arxiv_1501_07375.CurvePartition

/-!
# Subinvariance of Uniform Domains Under Weakly Quasisymmetric Mappings

Formalization of Section 3 (`\label{sec-4}`, `main.tex:831-1043`) and Theorem 1.1
(`\label{thm1.1}`, `main.tex:406-411`) of Y. Li, M. Huang, X. Wang, and Q. Zhou,
*On the subinvariance of uniform domains in metric spaces* (`arXiv:1501.07375`), proved completely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Explicit Theorem 1.1 constants**: `thm1_1_M`, `thm1_1_C`, `thm1_1_nu`, `thm1_1_h`, `thm1_1_mu`,
  `thm1_1_A1`, `thm1_1_A`, `thm1_1_const`.
- **Section 3 claims**: `eq_lwz4`, `eq_lwz1`, `sun_1`, `zzz_002`, `eq_l2`, `mon_3`.
- **Theorem 1.1**: `thm1_1` (`IsFrontierUniformDomain`) and `thm1_1_isUniformDomain`
  (`Metric.IsUniformDomain`).

## Source correspondence

Read against `main.tex`:

- `\label{eq-lwz4}` (`main.tex:905-916`): `eq_lwz4`.
- `\label{eq-lwz1}` (`main.tex:921-930`): `eq_lwz1`.
- `\label{sun-1}` (`main.tex:933-956`, using `2 * μ` inside `weakQsTheta b H`): `sun_1`.
- `\label{main-eq-1}` (`main.tex:861-972`): `main_eq_1_prefix`, `main_eq_1`.
- `\label{zzz-002}` (`main.tex:987-993`): `zzz_002`.
- `\label{eq-l2}` (`main.tex:996-1010`): `eq_l2`.
- `\label{mon-3}` (`main.tex:1013-1038`, via curve-reversal symmetry): `mon_3`.
- `\label{main-eq-2}` (`main.tex:975-1041`) and Theorem 1.1 (`\label{thm1.1}`, `main.tex:406-411`,
  `1042`): `thm1_1`, `thm1_1_isUniformDomain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Theorem 1.1 Constants and Elementary Bounds -/

section Constants

/-- Constant `M(c, H) = max 1 (2 * hlPhi c H 1)` from Lemma `\label{ll-000}`. -/
@[expose] noncomputable def thm1_1_M (c H : ℝ) : ℝ := max 1 (2 * hlPhi c H 1)

lemma thm1_1_M_def (c H : ℝ) : thm1_1_M c H = max 1 (2 * hlPhi c H 1) := rfl

/-- Constant `C(c, H) = hlPhi c H 1` from Lemma `\label{ll-000}`. -/
@[expose] noncomputable def thm1_1_C (c H : ℝ) : ℝ := hlPhi c H 1

lemma thm1_1_C_def (c H : ℝ) : thm1_1_C c H = hlPhi c H 1 := rfl

/-- Constant `ν(c, H)` from Lemma `\label{ll-001}`. -/
@[expose] noncomputable def thm1_1_nu (c H : ℝ) : ℝ :=
  4 * (thm1_1_C c H + 1) * thm1_1_M c H * (thm1_1_M c H + 1) / (2 * thm1_1_C c H + 1)

lemma thm1_1_nu_def (c H : ℝ) : thm1_1_nu c H =
    4 * (thm1_1_C c H + 1) * thm1_1_M c H * (thm1_1_M c H + 1) / (2 * thm1_1_C c H + 1) := rfl

/-- Constant `h(c, H)` from Lemma `\label{ll-001}`. -/
@[expose] noncomputable def thm1_1_h (c H : ℝ) : ℝ :=
  (2 * thm1_1_M c H + 1) * thm1_1_C c H + 2 * thm1_1_M c H

lemma thm1_1_h_def (c H : ℝ) :
    thm1_1_h c H = (2 * thm1_1_M c H + 1) * thm1_1_C c H + 2 * thm1_1_M c H := rfl

/-- Constant `μ(c, H, b) = solidInnerConst b ν h` from Lemma `\label{ll-15}`. -/
@[expose] noncomputable def thm1_1_mu (c H b : ℝ) : ℝ :=
  solidInnerConst b (thm1_1_nu c H) (thm1_1_h c H)

lemma thm1_1_mu_def (c H b : ℝ) :
    thm1_1_mu c H b = solidInnerConst b (thm1_1_nu c H) (thm1_1_h c H) := rfl

/-- Auxiliary constant `A₁(c, c₁, H, b)` (`main.tex:871`, `951-968`). -/
@[expose] noncomputable def thm1_1_A1 (c c₁ H b : ℝ) : ℝ :=
  2 * Real.exp (thm1_1_M c H + thm1_1_C c H) * (1 + thm1_1_mu c H b) *
    weakQsTheta c₁ H (6 * c * weakQsTheta b H (2 * thm1_1_mu c H b) *
      Real.exp (4 * b ^ 2 * thm1_1_M c H + thm1_1_C c H))

lemma thm1_1_A1_def (c c₁ H b : ℝ) : thm1_1_A1 c c₁ H b =
    2 * Real.exp (thm1_1_M c H + thm1_1_C c H) * (1 + thm1_1_mu c H b) *
      weakQsTheta c₁ H (6 * c * weakQsTheta b H (2 * thm1_1_mu c H b) *
        Real.exp (4 * b ^ 2 * thm1_1_M c H + thm1_1_C c H)) := rfl

/-- Cone-curve constant `A(c, c₁, H, b)` (`main.tex:871`). -/
@[expose] noncomputable def thm1_1_A (c c₁ H b : ℝ) : ℝ :=
  2 * Real.exp (8 * b ^ 2 * thm1_1_A1 c c₁ H b * (thm1_1_C c H + 1) * thm1_1_M c H)

lemma thm1_1_A_def (c c₁ H b : ℝ) : thm1_1_A c c₁ H b =
    2 * Real.exp (8 * b ^ 2 * thm1_1_A1 c c₁ H b * (thm1_1_C c H + 1) * thm1_1_M c H) := rfl

/-- Explicit uniformity constant `B(c, c₁, H, b)` for Theorem 1.1 (`main.tex:977`). -/
@[expose] noncomputable def thm1_1_const (c c₁ H b : ℝ) : ℝ :=
  12 * c * thm1_1_A c c₁ H b ^ 2 *
    Real.exp (6 * b ^ 2 * thm1_1_M c H * thm1_1_mu c H b *
      (1 + weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c))))

lemma thm1_1_const_def (c c₁ H b : ℝ) : thm1_1_const c c₁ H b =
    12 * c * thm1_1_A c c₁ H b ^ 2 *
      Real.exp (6 * b ^ 2 * thm1_1_M c H * thm1_1_mu c H b *
        (1 + weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c)))) := rfl

private lemma one_le_thm1_1_M (c H : ℝ) : 1 ≤ thm1_1_M c H := by
  rw [thm1_1_M_def]; exact le_max_left _ _

private lemma zero_le_thm1_1_C {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) : 0 ≤ thm1_1_C c H := by
  rw [thm1_1_C_def]; exact (isDistortionHomeo_hlPhi hc hH).1.nonneg zero_le_one

private lemma one_le_thm1_1_mu (c H b : ℝ) : 1 ≤ thm1_1_mu c H b := by
  rw [thm1_1_mu_def]; exact one_le_solidInnerConst _ _ _

private lemma eight_le_thm1_1_A1 {c c₁ H b : ℝ} (hc : 1 ≤ c) (hc₁ : 1 ≤ c₁) (hH : 1 ≤ H) :
    8 ≤ thm1_1_A1 c c₁ H b := by
  rw [thm1_1_A1_def]
  have hM := one_le_thm1_1_M c H; have hC := zero_le_thm1_1_C hc hH
  have hμ := one_le_thm1_1_mu c H b
  have hexp : 2 ≤ Real.exp (thm1_1_M c H + thm1_1_C c H) :=
    (by linarith : (2 : ℝ) ≤ thm1_1_M c H + thm1_1_C c H + 1).trans (Real.add_one_le_exp _)
  have hth := weakQsTheta_one_le hc₁ hH (6 * c * weakQsTheta b H (2 * thm1_1_mu c H b) *
    Real.exp (4 * b ^ 2 * thm1_1_M c H + thm1_1_C c H))
  have hprod : 8 ≤ 2 * Real.exp (thm1_1_M c H + thm1_1_C c H) * (1 + thm1_1_mu c H b) := by
    nlinarith
  exact hprod.trans (le_mul_of_one_le_right (by positivity) hth)

private lemma two_le_thm1_1_A {c c₁ H b : ℝ} (hc : 1 ≤ c) (hc₁ : 1 ≤ c₁) (hH : 1 ≤ H) :
    2 ≤ thm1_1_A c c₁ H b := by
  rw [thm1_1_A_def]
  have hM := one_le_thm1_1_M c H; have hC := zero_le_thm1_1_C hc hH
  have hA₁ := eight_le_thm1_1_A1 (b := b) hc hc₁ hH
  have hexp : 1 ≤ Real.exp (8 * b ^ 2 * thm1_1_A1 c c₁ H b * (thm1_1_C c H + 1) *
      thm1_1_M c H) := Real.one_le_exp (by positivity)
  linarith

private lemma twelve_c_A_lt_thm1_1_const {c c₁ H b : ℝ} (hc : 1 ≤ c) (hc₁ : 1 ≤ c₁)
    (hH : 1 ≤ H) : 12 * c * thm1_1_A c c₁ H b < thm1_1_const c c₁ H b := by
  rw [thm1_1_const_def]
  have hA := two_le_thm1_1_A (b := b) hc hc₁ hH
  have hM := one_le_thm1_1_M c H; have hμ := one_le_thm1_1_mu c H b
  have hth := weakQsTheta_one_le hc₁ hH ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c))
  have hexp : 1 ≤ Real.exp (6 * b ^ 2 * thm1_1_M c H * thm1_1_mu c H b *
      (1 + weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c)))) :=
    Real.one_le_exp (by positivity)
  exact (mul_lt_mul_of_pos_left (by nlinarith) (by linarith)).trans_le
    (le_mul_of_one_le_right (by positivity) hexp)

private lemma thm1_1_A_lt_thm1_1_const {c c₁ H b : ℝ} (hc : 1 ≤ c) (hc₁ : 1 ≤ c₁)
    (hH : 1 ≤ H) : thm1_1_A c c₁ H b < thm1_1_const c c₁ H b := by
  have hA := two_le_thm1_1_A (b := b) hc hc₁ hH
  exact (by nlinarith : thm1_1_A c c₁ H b < 12 * c * thm1_1_A c c₁ H b).trans
    (twelve_c_A_lt_thm1_1_const hc hc₁ hH)

private lemma one_le_thm1_1_const {c c₁ H b : ℝ} (hc : 1 ≤ c) (hc₁ : 1 ≤ c₁)
    (hH : 1 ≤ H) : 1 ≤ thm1_1_const c c₁ H b := by
  linarith [two_le_thm1_1_A (b := b) hc hc₁ hH, thm1_1_A_lt_thm1_1_const (b := b) hc hc₁ hH]

private lemma mon_4_const_lt_thm1_1_const {c c₁ H b : ℝ} (hc : 1 ≤ c) (hc₁ : 1 ≤ c₁)
    (hH : 1 ≤ H) (hb : 1 ≤ b) : (9 / 2) * c * Real.exp (3 / 2) < thm1_1_const c c₁ H b := by
  rw [thm1_1_const_def]
  have hA := two_le_thm1_1_A (b := b) hc hc₁ hH
  have hM := one_le_thm1_1_M c H; have hμ := one_le_thm1_1_mu c H b
  have hth := weakQsTheta_one_le hc₁ hH ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c))
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have harg : (3 / 2 : ℝ) ≤ 6 * b ^ 2 * thm1_1_M c H * thm1_1_mu c H b *
      (1 + weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c))) := by
    have hmul : 6 * (1 : ℝ) * 1 * 1 * (1 + 1) ≤ 6 * b ^ 2 * thm1_1_M c H * thm1_1_mu c H b *
        (1 + weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c))) := by gcongr
    linarith
  have hA2 : 4 ≤ thm1_1_A c c₁ H b ^ 2 := by nlinarith
  have h48 := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ 12 * c)
  have h1 : (9 / 2) * c * Real.exp (3 / 2) <
      12 * c * thm1_1_A c c₁ H b ^ 2 * Real.exp (3 / 2) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  exact h1.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity))

end Constants

/-! ### 2. Structural Helpers, Orientation Symmetry, and `mon_4` with `max` -/

section StructuralHelpers

private lemma isWeaklyQuasisymmetricWith_mono {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {H₁ H₂ : ℝ} {f : X → Y} (hH : H₁ ≤ H₂) (hf : IsWeaklyQuasisymmetricWith H₁ f) :
    IsWeaklyQuasisymmetricWith H₂ f := by
  obtain ⟨h1, hemb, hqs⟩ := isWeaklyQuasisymmetricWith_iff.mp hf
  exact isWeaklyQuasisymmetricWith_iff.mpr ⟨h1.trans hH, hemb, fun x a b hab ↦
    (hqs x a b hab).trans (mul_le_mul_of_nonneg_right hH dist_nonneg)⟩

private lemma isCoarselyQH_symm_exact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {G : Set X} {G' : Set Y} {M C : ℝ} {g : G ≃ₜ G'} (hg : IsCoarselyQH M C g) :
    IsCoarselyQH M C g.symm := by
  obtain ⟨hM, hC, hcqh⟩ := isCoarselyQH_iff.mp hg
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  refine isCoarselyQH_iff.mpr ⟨hM, hC, fun x' y' ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hcqh (g.symm x') (g.symm y')
  simp only [g.apply_symm_apply] at h1 h2
  have h1' := (div_le_iff₀ hM_pos).mp h1
  exact ⟨(div_le_iff₀ hM_pos).mpr (by linarith), by linarith⟩

private lemma isConeCurve_symm {X : Type*} [PseudoMetricSpace X] {G : Set X} {b : ℝ}
    {γ : ℝ → X} {x y : X} (h : IsConeCurve G b γ x y) :
    IsConeCurve G b (affineSubcurve γ 1 0) y x := by
  obtain ⟨hb, hrect, hcone⟩ := isConeCurve_iff.mp h
  refine isConeCurve_iff.mpr ⟨hb, hrect.symm, fun t ht ↦ ?_⟩
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq_left : eVariationOn (affineSubcurve γ 1 0) (Icc 0 t) =
      eVariationOn γ (Icc (1 - t) 1) := by
    have hsub : affineSubcurve (affineSubcurve γ 1 0) 0 t = affineSubcurve γ 1 (1 - t) := by
      ext u; simp only [affineSubcurve_apply, AffineMap.lineMap_apply_ring']; congr 1; ring
    rw [← uIcc_of_le ht.1, ← eVariationOn_affineSubcurve_eq, hsub,
      eVariationOn_affineSubcurve_eq, uIcc_comm, uIcc_of_le h1t.2]
  have heq_right : eVariationOn (affineSubcurve γ 1 0) (Icc t 1) =
      eVariationOn γ (Icc 0 (1 - t)) := by
    have hsub : affineSubcurve (affineSubcurve γ 1 0) t 1 = affineSubcurve γ (1 - t) 0 := by
      ext u; simp only [affineSubcurve_apply, AffineMap.lineMap_apply_ring']; congr 1; ring
    rw [← uIcc_of_le ht.2, ← eVariationOn_affineSubcurve_eq, hsub,
      eVariationOn_affineSubcurve_eq, uIcc_comm, uIcc_of_le h1t.1]
  rw [heq_left, heq_right, min_comm, affineSubcurve_one_zero]
  exact hcone (1 - t) h1t

private lemma toReal_eVariationOn_rev_right {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {t : ℝ} :
    (eVariationOn (affineSubcurve (affineSubcurve γ 1 0) (1 - t) 1) (Icc 0 1)).toReal =
      (eVariationOn (affineSubcurve γ 0 t) (Icc 0 1)).toReal := by
  have heq : affineSubcurve (affineSubcurve γ 1 0) (1 - t) 1 =
      affineSubcurve (affineSubcurve γ 0 t) 1 0 := by
    ext u; simp only [affineSubcurve_apply, AffineMap.lineMap_apply_ring']; congr 1; ring
  rw [heq, eVariationOn_affineSubcurve_eq, uIcc_comm 1 0, uIcc_of_le zero_le_one]

private lemma isConeCurve_left_le {Y : Type*} [PseudoMetricSpace Y] {D' : Set Y} {A : ℝ}
    {γ' : ℝ → Y} {x' y' : Y} (hcone : IsConeCurve D' A γ' x' y') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hle : (eVariationOn (affineSubcurve γ' 0 s) (Icc 0 1)).toReal ≤
      (eVariationOn (affineSubcurve γ' s 1) (Icc 0 1)).toReal) :
    (eVariationOn (affineSubcurve γ' 0 s) (Icc 0 1)).toReal ≤ A * frontierDist D' (γ' s) := by
  obtain ⟨hA1, hγ'_in, hcigar⟩ := isConeCurve_iff.mp hcone
  have hrect := hγ'_in.toIsRectifiableCurve
  have heq1 : eVariationOn γ' (Icc 0 s) = eVariationOn (affineSubcurve γ' 0 s) (Icc 0 1) := by
    rw [eVariationOn_affineSubcurve_eq, uIcc_of_le hs.1]
  have heq2 : eVariationOn γ' (Icc s 1) = eVariationOn (affineSubcurve γ' s 1) (Icc 0 1) := by
    rw [eVariationOn_affineSubcurve_eq, uIcc_of_le hs.2]
  have hfin1 : eVariationOn γ' (Icc 0 s) ≠ ⊤ := ne_top_of_le_ne_top hγ'_in.boundedVariationOn
    (eVariationOn.mono γ' (Icc_subset_Icc_right hs.2))
  have hfin2 : eVariationOn γ' (Icc s 1) ≠ ⊤ := ne_top_of_le_ne_top hγ'_in.boundedVariationOn
    (eVariationOn.mono γ' (Icc_subset_Icc_left hs.1))
  have hmin : min (eVariationOn γ' (Icc 0 s)) (eVariationOn γ' (Icc s 1)) =
      eVariationOn (affineSubcurve γ' 0 s) (Icc 0 1) := by
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2, heq1, heq2,
      min_eq_left (ENNReal.ofReal_le_ofReal hle), ← heq1, ENNReal.ofReal_toReal hfin1, heq1]
  have hc1 := hcigar s hs
  rw [hmin, ← ENNReal.ofReal_toReal (hrect.affineSubcurve ⟨le_rfl, zero_le_one⟩ hs).2] at hc1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hA1)
    (frontierDist_nonneg D' _))).mp hc1

private lemma isConeCurve_right_le {Y : Type*} [PseudoMetricSpace Y] {D' : Set Y} {A : ℝ}
    {γ' : ℝ → Y} {x' y' : Y} (hcone : IsConeCurve D' A γ' x' y') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hle : (eVariationOn (affineSubcurve γ' s 1) (Icc 0 1)).toReal ≤
      (eVariationOn (affineSubcurve γ' 0 s) (Icc 0 1)).toReal) :
    (eVariationOn (affineSubcurve γ' s 1) (Icc 0 1)).toReal ≤ A * frontierDist D' (γ' s) := by
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hle' : (eVariationOn (affineSubcurve (affineSubcurve γ' 1 0) 0 (1 - s))
      (Icc 0 1)).toReal ≤
      (eVariationOn (affineSubcurve (affineSubcurve γ' 1 0) (1 - s) 1) (Icc 0 1)).toReal := by
    rw [toReal_eVariationOn_rev_left hs, toReal_eVariationOn_rev_right]; exact hle
  have hres := isConeCurve_left_le (isConeCurve_symm hcone) hs' hle'
  rwa [toReal_eVariationOn_rev_left hs, affineSubcurve_one_zero, sub_sub_cancel] at hres

private lemma mon_4_max {X : Type*} [MetricSpace X] {c ε : ℝ} (hq : IsQuasiconvexSpace X c)
    {G : Set X} (hG : IsProperDomain G) {x y : X} (hx : x ∈ G) (hy : y ∈ G) {γ : ℝ → X}
    (hγ : IsShortCurve G ε γ x y) (hε : ε ≤ (1 / 2) * qhDist G x y)
    (hdist : dist x y ≤ (1 / (3 * c)) * max (frontierDist G x) (frontierDist G y)) :
    (eVariationOn γ (Icc 0 1)).toReal ≤ (9 / 2) * c * Real.exp (3 / 2) * dist x y := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  obtain ⟨hε0, hrect_in, hlen⟩ := isShortCurve_iff.mp hγ
  set δmax := max (frontierDist G x) (frontierDist G y)
  set δmin := min (frontierDist G x) (frontierDist G y)
  have hδmax : 0 < δmax := lt_max_of_lt_left (frontierDist_pos_of_isProperDomain hG hx)
  have hδmin : 0 < δmin := lt_min (frontierDist_pos_of_isProperDomain hG hx)
    (frontierDist_pos_of_isProperDomain hG hy)
  set L := (eVariationOn γ (Icc 0 1)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hlog_le_k : Real.log (1 + L / δmax) ≤ qhDist G x y + ε := by
    have hlog_min := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (qhDist_nonneg G x y) hε0)).mp
      ((log_one_add_length_div_le_qhLength hG hrect_in).trans hlen)
    have hmin_le_max : δmin ≤ δmax := (min_le_left _ _).trans (le_max_left _ _)
    exact (Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left hL hδmin hmin_le_max) 1)).trans hlog_min
  have hk_le : qhDist G x y ≤ 3 * c * (dist x y / δmax) := by
    rcases le_total (frontierDist G y) (frontierDist G x) with hyx | hxy
    · have hdx : dist x y ≤ frontierDist G x / (3 * c) := by
        simpa only [δmax, max_eq_left hyx, one_div_mul_eq_div] using hdist
      simpa only [δmax, max_eq_left hyx] using (ll_11_le hq hG hx hy (Or.inl hdx)).2
    · have hdy : dist y x ≤ frontierDist G y / (3 * c) := by
        rw [dist_comm]; simpa only [δmax, max_eq_right hxy, one_div_mul_eq_div] using hdist
      rw [qhDist_comm G x y, dist_comm x y]
      simpa only [δmax, max_eq_right hxy] using (ll_11_le hq hG hy hx (Or.inl hdy)).2
  have hlog_bound : Real.log (1 + L / δmax) ≤ (9 / 2) * c * (dist x y / δmax) := by linarith
  have h32 : (9 / 2) * c * (dist x y / δmax) ≤ 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδmax).mpr (by linarith) :
      dist x y / δmax ≤ 1 / (3 * c)) (by positivity : (0 : ℝ) ≤ (9 / 2) * c)
    have heq : (9 / 2) * c * (1 / (3 * c)) = (3 / 2 : ℝ) := by field_simp; ring
    linarith
  have h1u_le : 1 + L / δmax ≤ Real.exp (3 / 2) :=
    (Real.log_le_iff_le_exp (by positivity)).mp (hlog_bound.trans h32)
  have hu_le_log : L / δmax ≤ Real.exp (3 / 2) * Real.log (1 + L / δmax) := by
    set u := L / δmax
    have hu0 : 0 ≤ u := div_nonneg hL hδmax.le
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
    rw [Real.log_inv] at hinv
    have hsub : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
    have hdiv_le : u / (1 + u) ≤ Real.log (1 + u) := by linarith
    have hmul := div_mul_cancel₀ u (by linarith : 1 + u ≠ 0)
    have h1 := mul_le_mul hdiv_le h1u_le (by linarith) (Real.log_nonneg (by linarith))
    linarith
  exact (div_le_div_iff_of_pos_right hδmax).mp <| hu_le_log.trans <|
    (mul_le_mul_of_nonneg_left hlog_bound (Real.exp_pos _).le).trans_eq (by ring)

end StructuralHelpers

/-! ### 3. Claims `\label{eq-lwz4}`, and `\eqref{main-eq-1}`
-/

section ConeCurveSection

/-- Claim `\label{eq-lwz4}` (`main.tex:905-916`): image distance bound for a midpoint-radius point
`x₂ ∈ D` with `|x₁ - x₂| = (1 / 2) δ_D(x₁)`. -/
theorem eq_lwz4 {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ConnectedSpace X]
    {c b M C : ℝ} (hqY : IsQuasiconvexSpace Y c) {D : Set X} {D' : Set Y}
    (hD : IsProperDomain D) (hD' : IsProperDomain D') (hunif : IsFrontierUniformDomain D b)
    {g : D ≃ₜ D'} (hg : IsCoarselyQH M C g)
    {x₁ x₂ : D} (hx₁₂ : dist x₁.1 x₂.1 = (1 / 2) * frontierDist D x₁.1) :
    dist (g x₁ : Y) (g x₂ : Y) < Real.exp (4 * b ^ 2 * M + C) * frontierDist D' (g x₁ : Y) := by
  have : Nonempty Y := ⟨(g x₁).1⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hb := (isFrontierUniformDomain_iff.mp hunif).1
  have hM := (isCoarselyQH_iff.mp hg).1
  have hδ₁ := frontierDist_pos_of_isProperDomain hD x₁.2
  have hδ₂ := frontierDist_pos_of_isProperDomain hD x₂.2
  have hδ'₁ := frontierDist_pos_of_isProperDomain hD' (g x₁).2
  have hδ'₂ := frontierDist_pos_of_isProperDomain hD' (g x₂).2
  have hratio_le : dist x₁.1 x₂.1 / min (frontierDist D x₁.1) (frontierDist D x₂.1) ≤ 1 := by
    have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le D x₁.1 x₂.1)
    exact (div_le_one (lt_min hδ₁ hδ₂)).mpr (le_min (by linarith) (by linarith))
  have hk_D_lt : qhDist D x₁.1 x₂.1 < 4 * b ^ 2 := by
    have hlog2_lt : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
    have hk_D : qhDist D x₁.1 x₂.1 ≤ 4 * b ^ 2 * Real.log 2 :=
      (BHK_lem hD hunif x₁.2 x₂.2).trans <| mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by linarith)) (by positivity)
    have hmul := mul_lt_mul_of_pos_left hlog2_lt (by positivity : 0 < 4 * b ^ 2)
    linarith
  have hcqh := ((isCoarselyQH_iff.mp hg).2.2 x₁ x₂).2
  have hlog' : Real.log (1 + dist (g x₁ : Y) (g x₂ : Y) / frontierDist D' (g x₁ : Y)) ≤
      qhDist D' (g x₁ : Y) (g x₂ : Y) := by
    have hdiv := div_le_div_of_nonneg_left (dist_nonneg (x := (g x₁ : Y)) (y := (g x₂ : Y)))
      (lt_min hδ'₁ hδ'₂) (min_le_left _ _)
    exact (Real.log_le_log (by positivity) (add_le_add_right hdiv 1)).trans
      (log_one_add_dist_div_le_qhDist hD'
        (qhEDist_ne_top_of_isQuasiconvexSpace hqY hD' (g x₁).2 (g x₂).2))
  have hM_lt := mul_lt_mul_of_pos_left hk_D_lt (zero_lt_one.trans_le hM)
  have hexp_lt := (Real.log_lt_iff_lt_exp (by positivity)).mp (by linarith :
    Real.log (1 + dist (g x₁ : Y) (g x₂ : Y) / frontierDist D' (g x₁ : Y)) < 4 * b ^ 2 * M + C)
  exact (div_lt_iff₀ hδ'₁).mp (by linarith)

/-- Claim `\label{eq-lwz1}` (`main.tex:921-930`): comparing `|x'₁ - x'₂|` against `δ_{D'}(x'₃)`
at the half-length point `x'₃` of `γ'[x', x'₁]`. -/
theorem eq_lwz1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ConnectedSpace X]
    {c b M C A : ℝ} (hqY : IsQuasiconvexSpace Y c) {D : Set X} {D' : Set Y}
    (hD : IsProperDomain D) (hD' : IsProperDomain D') (hunif : IsFrontierUniformDomain D b)
    {g : D ≃ₜ D'} (hg : IsCoarselyQH M C g)
    {γ' : ℝ → Y} {t₁ t₃ : ℝ}
    (ht₁_var : (eVariationOn (affineSubcurve γ' 0 t₁) (Icc 0 1)).toReal =
      A * frontierDist D' (γ' t₁))
    (ht₃_var : (eVariationOn (affineSubcurve γ' 0 t₃) (Icc 0 1)).toReal =
      (1 / 2) * (eVariationOn (affineSubcurve γ' 0 t₁) (Icc 0 1)).toReal)
    (ht₃_lt : (eVariationOn (affineSubcurve γ' 0 t₃) (Icc 0 1)).toReal <
      A * frontierDist D' (γ' t₃))
    (hA : 0 < A) {x₁ x₂ : D} (hx₁ : (g x₁ : Y) = γ' t₁)
    (hx₁₂ : dist x₁.1 x₂.1 = (1 / 2) * frontierDist D x₁.1) :
    dist (g x₁ : Y) (g x₂ : Y) < 2 * Real.exp (4 * b ^ 2 * M + C) * frontierDist D' (γ' t₃) := by
  have heq4 := eq_lwz4 hqY hD hD' hunif hg hx₁₂
  rw [hx₁] at heq4 ⊢
  have hδ : frontierDist D' (γ' t₁) < 2 * frontierDist D' (γ' t₃) :=
    (mul_lt_mul_iff_right₀ hA).mp (by linarith)
  have hmul := mul_lt_mul_of_pos_left hδ (Real.exp_pos (4 * b ^ 2 * M + C))
  linarith

/-- Claim `\label{sun-1}` (`main.tex:933-956`, with `2 * μ` inside `weakQsTheta b H`): bound on
`|x'₁ - x'₃|` in terms of `δ_{D'}(x'₃)`. -/
theorem sun_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ConnectedSpace X]
    {c b M C H A μ : ℝ} (hqY : IsQuasiconvexSpace Y c) {D : Set X} {D' : Set Y}
    (hD : IsProperDomain D) (hD' : IsProperDomain D') (hunif : IsFrontierUniformDomain D b)
    {g : D ≃ₜ D'} (hg : IsCoarselyQH M C g)
    (hg_qs : IsWeaklyQuasisymmetricWith H (fun x : D ↦ (g x : Y)))
    {γ' : ℝ → Y} {t₁ t₃ : ℝ}
    (ht₁_var : (eVariationOn (affineSubcurve γ' 0 t₁) (Icc 0 1)).toReal =
      A * frontierDist D' (γ' t₁))
    (ht₃_var : (eVariationOn (affineSubcurve γ' 0 t₃) (Icc 0 1)).toReal =
      (1 / 2) * (eVariationOn (affineSubcurve γ' 0 t₁) (Icc 0 1)).toReal)
    (ht₃_lt : (eVariationOn (affineSubcurve γ' 0 t₃) (Icc 0 1)).toReal <
      A * frontierDist D' (γ' t₃))
    (hA : 0 < A) {x₁ x₂ x₃ : D} (hx₁ : (g x₁ : Y) = γ' t₁) (hx₃ : (g x₃ : Y) = γ' t₃)
    (hx₁₂ : dist x₁.1 x₂.1 = (1 / 2) * frontierDist D x₁.1)
    (hdist₁₃ : dist x₁.1 x₃.1 ≤ μ * frontierDist D x₁.1) :
    dist (γ' t₁) (γ' t₃) ≤
      2 * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C) * frontierDist D' (γ' t₃) := by
  have hb := (isFrontierUniformDomain_iff.mp hunif).1
  have hH := (isWeaklyQuasisymmetricWith_iff.mp hg_qs).1
  have heq1 := eq_lwz1 hqY hD hD' hunif hg ht₁_var ht₃_var ht₃_lt hA hx₁ hx₁₂
  have hdist_ratio : dist x₃.1 x₁.1 ≤ (2 * μ) * dist x₂.1 x₁.1 := by
    rw [dist_comm x₃.1 x₁.1, dist_comm x₂.1 x₁.1, hx₁₂]; linarith
  have hlem := lem_ll_0_set hunif.isQuasiconvexSet hg_qs (x := x₁) (y := x₃) (z := x₂) hdist_ratio
  rw [hx₃, dist_comm (γ' t₃) (g x₁ : Y), dist_comm (g x₂ : Y) (g x₁ : Y)] at hlem
  rw [← hx₁]
  calc dist (g x₁ : Y) (γ' t₃)
      ≤ weakQsTheta b H (2 * μ) * dist (g x₁ : Y) (g x₂ : Y) := hlem
    _ ≤ weakQsTheta b H (2 * μ) * (2 * Real.exp (4 * b ^ 2 * M + C) * frontierDist D' (γ' t₃)) :=
        mul_le_mul_of_nonneg_left heq1.le (weakQsTheta_pos hb hH (2 * μ)).le
    _ = 2 * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C) * frontierDist D' (γ' t₃) := by
        ring

private lemma main_eq_1_prefix {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c c₁ H b ε : ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG'qc : IsQuasiconvexSet G' c₁) (f : G ≃ₜ G')
    (hf : IsWeaklyQuasisymmetricWith H (fun x : G ↦ (f x : Y)))
    (hfi : IsWeaklyQuasisymmetricWith H (fun y : G' ↦ (f.symm y : X)))
    {D : Set X} (hDG : D ⊆ G) (hD : IsProperDomain D) (hD' : IsProperDomain (homeoImage f D))
    (hunif : IsFrontierUniformDomain D b)
    (hg_cqh : IsCoarselyQH (thm1_1_M c H) (thm1_1_C c H) (restrictHomeo f hDG))
    {γ' : ℝ → Y} {x' y' : Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1,
      frontierDist D (homeoMapCurve (restrictHomeo f hDG).symm hγ'.2.1.mapsTo t) ≤
        frontierDist D (homeoMapCurve (restrictHomeo f hDG).symm hγ'.2.1.mapsTo t₀)) :
    ∀ t ∈ Icc (0 : ℝ) t₀,
      (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal ≤
        thm1_1_A c c₁ H b * frontierDist (homeoImage f D) (γ' t) := by
  have : Nonempty X := ⟨hD.nonempty.some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨hD'.nonempty.some⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hγ'_in := (isShortCurve_iff.mp hγ').2.1
  have hγ'_rect := hγ'_in.toIsRectifiableCurve
  have hγ_solid : IsSolidCurve D (thm1_1_nu c H) (thm1_1_h c H)
      (homeoMapCurve (restrictHomeo f hDG).symm hγ'_in.mapsTo) := by
    simpa only [thm1_1_nu_def, thm1_1_h_def] using
      ll_001 hD' (isCoarselyQH_symm_exact hg_cqh) hγ' hε1
  set D' := homeoImage f D; set g := restrictHomeo f hDG
  set M := thm1_1_M c H; set C := thm1_1_C c H; set μ := thm1_1_mu c H b
  set A₁ := thm1_1_A1 c c₁ H b; set A := thm1_1_A c c₁ H b
  have hc := (isQuasiconvexSpace_iff.mp hqX).1; have hc₁ := (isQuasiconvexSet_iff.mp hG'qc).1
  have hH := (isWeaklyQuasisymmetricWith_iff.mp hf).1
  have hb := (isFrontierUniformDomain_iff.mp hunif).1
  have hM := one_le_thm1_1_M c H; have hC := zero_le_thm1_1_C hc hH
  have hμ := one_le_thm1_1_mu c H b; have hA₁ := eight_le_thm1_1_A1 (b := b) hc hc₁ hH
  have hA_pos : 0 < A := by linarith [two_le_thm1_1_A (b := b) hc hc₁ hH]
  set γ := homeoMapCurve g.symm hγ'_in.mapsTo
  have hγ_cont := (isSolidCurve_iff.mp hγ_solid).2.2.1
  have hγ_maps := (isSolidCurve_iff.mp hγ_solid).2.2.2.1
  have hg_eq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), (g ⟨γ t, hγ_maps ht⟩ : Y) = γ' t := fun t ht ↦ by
    have hsub : (⟨γ t, hγ_maps ht⟩ : D) = g.symm ⟨γ' t, hγ'_in.mapsTo ht⟩ :=
      Subtype.ext (homeoMapCurve_apply g.symm hγ'_in.mapsTo ht)
    rw [hsub, g.apply_symm_apply]
  have hprefix_diam := (ll_15_part1 hD hunif hγ_solid ht₀ hmax).1
  by_contra! hcontra
  obtain ⟨s₀, hs₀, hs₀_gt⟩ := hcontra
  let F : ℝ → ℝ := fun t ↦
    (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal - A * frontierDist D' (γ' t)
  have hF_cont : ContinuousOn F (Icc 0 t₀) :=
    (continuousOn_toReal_eVariationOn_left hγ'_rect ⟨le_rfl, zero_le_one⟩ ht₀).sub
      (continuousOn_const.mul ((continuous_frontierDist D').continuousOn.comp
        (hγ'_in.isCurveJoining.continuousOn.mono (Icc_subset_Icc_right ht₀.2))
        fun _ _ ↦ mem_univ _))
  have hvar_zero (a : ℝ) : (eVariationOn (affineSubcurve γ' a a) (Icc 0 1)).toReal = 0 := by
    rw [affineSubcurve_same, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self _,
      ENNReal.toReal_zero]
  have hF0 : F 0 < 0 := by
    have hδ0 := frontierDist_pos_of_isProperDomain hD' (hγ'_in.mapsTo ⟨le_rfl, zero_le_one⟩)
    dsimp [F]; rw [hvar_zero, zero_sub]; nlinarith
  obtain ⟨t₁, ht₁, _, _, hFt₁, hF_lt, _⟩ :=
    exists_first_hitting_zero hF_cont hF0 hs₀ (sub_pos.mpr hs₀_gt).le
  have ht₁01 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1, ht₁.2.trans ht₀.2⟩
  have hvar_t₁ : (eVariationOn (affineSubcurve γ' 0 t₁) (Icc 0 1)).toReal =
      A * frontierDist D' (γ' t₁) := sub_eq_zero.mp hFt₁
  set x₁ : D := ⟨γ t₁, hγ_maps ht₁01⟩
  have hx₁_eq : (g x₁ : Y) = γ' t₁ := hg_eq t₁ ht₁01
  obtain ⟨x₂_val, hx₂D, hx₁₂_dist⟩ := exists_mem_domain_dist_eq hqX hD x₁.2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  set x₂ : D := ⟨x₂_val, hx₂D⟩
  have hδ't₁ := frontierDist_pos_of_isProperDomain hD' (hγ'_in.mapsTo ht₁01)
  set L₀ := (1 / 2) * (eVariationOn (affineSubcurve γ' 0 t₁) (Icc 0 1)).toReal
  have hL₀_pos : 0 < L₀ := by dsimp [L₀]; rw [hvar_t₁]; positivity
  obtain ⟨t₃, ht₃, hvar_t₃, hvar_t₃₁⟩ := exists_param_eVariationOn_eq hγ'_rect
    ⟨le_rfl, zero_le_one⟩ ht₁01 ht₁.1 hL₀_pos.le (by dsimp [L₀] at hL₀_pos ⊢; linarith)
  have ht₃_ne_t₁ : t₃ ≠ t₁ := by
    rintro rfl; rw [hvar_zero] at hvar_t₃₁; dsimp [L₀] at hvar_t₃₁; linarith
  have ht₃01 : t₃ ∈ Icc (0 : ℝ) 1 := ⟨ht₃.1, ht₃.2.trans ht₁01.2⟩
  have hF_t₃ : (eVariationOn (affineSubcurve γ' 0 t₃) (Icc 0 1)).toReal <
      A * frontierDist D' (γ' t₃) := sub_neg.mp (hF_lt t₃ ⟨ht₃.1, lt_of_le_of_ne ht₃.2 ht₃_ne_t₁⟩)
  set x₃ : D := ⟨γ t₃, hγ_maps ht₃01⟩
  have hx₃_eq : (g x₃ : Y) = γ' t₃ := hg_eq t₃ ht₃01
  have hdist₁₃ : dist x₁.1 x₃.1 ≤ μ * frontierDist D x₁.1 := by
    have hcomp := (isCompact_Icc.image_of_continuousOn
      (hγ_cont.mono (Icc_subset_Icc_right ht₁01.2))).isBounded
    exact (dist_le_diam_of_mem hcomp (mem_image_of_mem γ ⟨ht₁.1, le_rfl⟩)
      (mem_image_of_mem γ ht₃)).trans (hprefix_diam t₁ ht₁)
  have hg_qs : IsWeaklyQuasisymmetricWith H (fun x : D ↦ (g x : Y)) := by
    simpa only [g, restrictHomeo_coe_apply] using IsWeaklyQuasisymmetricWith.restrict_subset hf hDG
  have hsun := sun_1 hqY hD hD' hunif hg_cqh hg_qs hvar_t₁ hvar_t₃ hF_t₃ hA_pos
    hx₁_eq hx₃_eq (x₂ := x₂) hx₁₂_dist hdist₁₃
  have hz_006 : (A₁ / (1 + μ)) * frontierDist D x₃.1 < dist x₁.1 x₃.1 := by
    have hsub_short := hγ'.subcurve_of_connected hD' ht₃01 ht₁01 ht₃.2
    have hsub_in := (isShortCurve_iff.mp hsub_short).2.1
    have hlog_sub : Real.log (1 + (eVariationOn (affineSubcurve γ' t₃ t₁) (Icc 0 1)).toReal /
        frontierDist D' (γ' t₁)) ≤ qhDist D' (γ' t₁) (γ' t₃) + ε := by
      have hdiv := div_le_div_of_nonneg_left (ENNReal.toReal_nonneg (a :=
        eVariationOn (affineSubcurve γ' t₃ t₁) (Icc 0 1)))
        (lt_min (frontierDist_pos_of_isProperDomain hD' (hγ'_in.mapsTo ht₃01)) hδ't₁)
        (min_le_right _ _)
      have h1 := Real.log_le_log (by positivity) (add_le_add_right hdiv 1)
      have h2 := (ENNReal.ofReal_le_iff_le_toReal (qhLength_ne_top hD' hsub_in)).mp
        (log_one_add_length_div_le_qhLength hD' hsub_in)
      have h3 := ENNReal.toReal_le_of_le_ofReal (add_nonneg (qhDist_nonneg D' _ _) hε0.le)
        (isShortCurve_iff.mp hsub_short).2.2
      rw [qhDist_comm D' (γ' t₃) (γ' t₁)] at h3; linarith
    have hk_sub_ge : Real.log (1 + A / 2) - 1 ≤ qhDist D' (γ' t₁) (γ' t₃) := by
      have hlen_half : (eVariationOn (affineSubcurve γ' t₃ t₁) (Icc 0 1)).toReal /
          frontierDist D' (γ' t₁) = A / 2 := by
        have h1 : (eVariationOn (affineSubcurve γ' t₃ t₁) (Icc 0 1)).toReal =
            (A / 2) * frontierDist D' (γ' t₁) := by
          dsimp [L₀] at hvar_t₃₁; rw [hvar_t₁] at hvar_t₃₁; linarith
        rw [h1]; have hne := hδ't₁.ne'; field_simp
      rw [hlen_half] at hlog_sub; linarith
    have hcqh_13 : qhDist D' (γ' t₁) (γ' t₃) ≤ M * qhDist D x₁.1 x₃.1 + C := by
      rw [← hx₁_eq, ← hx₃_eq]; exact ((isCoarselyQH_iff.mp hg_cqh).2.2 x₁ x₃).2
    have hlog_ge : (Real.log (1 + A / 2) - 1 - C) / (4 * b ^ 2 * M) ≤
        Real.log (1 + dist x₁.1 x₃.1 / min (frontierDist D x₁.1) (frontierDist D x₃.1)) := by
      have hM_bhk := mul_le_mul_of_nonneg_left (BHK_lem hD hunif x₁.2 x₃.2) (by linarith : 0 ≤ M)
      have hring : M * (4 * b ^ 2 * Real.log (1 + dist x₁.1 x₃.1 /
          min (frontierDist D x₁.1) (frontierDist D x₃.1))) = 4 * b ^ 2 * M * Real.log
            (1 + dist x₁.1 x₃.1 / min (frontierDist D x₁.1) (frontierDist D x₃.1)) := by ring
      rw [div_le_iff₀ (by positivity : 0 < 4 * b ^ 2 * M)]; linarith
    have hexp_A : 8 * b ^ 2 * A₁ * (C + 1) * M < Real.log (1 + A / 2) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr <| by
        have heq : A / 2 = Real.exp (8 * b ^ 2 * A₁ * (C + 1) * M) := by
          dsimp [A]; rw [thm1_1_A_def]; ring
        linarith
    have hlog_A₁_lt : Real.log (1 + A₁) < (Real.log (1 + A / 2) - 1 - C) / (4 * b ^ 2 * M) := by
      have hbm : 1 ≤ b ^ 2 * M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb (n := 2)) hM
      have hbmA : 8 ≤ b ^ 2 * M * A₁ :=
        (mul_le_mul hbm hA₁ (by norm_num) (by linarith)).trans_eq' (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right (by linarith : 32 ≤ 4 * (b ^ 2 * M * A₁))
        (by linarith : 0 ≤ 2 * C + 1)
      have hgap : 4 * b ^ 2 * M * A₁ + (1 + C) < 8 * b ^ 2 * A₁ * (C + 1) * M := by
        linarith [show 4 * (b ^ 2 * M * A₁) * (2 * C + 1) =
          8 * b ^ 2 * A₁ * (C + 1) * M - 4 * b ^ 2 * M * A₁ by ring]
      have hlt : A₁ < (Real.log (1 + A / 2) - 1 - C) / (4 * b ^ 2 * M) :=
        (lt_div_iff₀ (by positivity : 0 < 4 * b ^ 2 * M)).mpr (by linarith)
      exact (Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + A₁)).trans_lt
        (by linarith)
    have hmin13_pos := lt_min (frontierDist_pos_of_isProperDomain hD x₁.2)
      (frontierDist_pos_of_isProperDomain hD x₃.2)
    have hdist_gt : A₁ * min (frontierDist D x₁.1) (frontierDist D x₃.1) < dist x₁.1 x₃.1 := by
      have hlt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp
        (hlog_A₁_lt.trans_le hlog_ge)
      exact (lt_div_iff₀ hmin13_pos).mp (by linarith)
    have hδ3_le : frontierDist D x₃.1 ≤
        (1 + μ) * min (frontierDist D x₁.1) (frontierDist D x₃.1) := by
      have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le D x₃.1 x₁.1)
      rw [dist_comm] at hlip
      rcases le_total (frontierDist D x₁.1) (frontierDist D x₃.1) with hle | hle
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hle]
        exact le_mul_of_one_le_left (frontierDist_nonneg D x₃.1) (by linarith)
    have hdiv_le : frontierDist D x₃.1 / (1 + μ) ≤
        min (frontierDist D x₁.1) (frontierDist D x₃.1) :=
      (div_le_iff₀ (by positivity : 0 < 1 + μ)).mpr (by linarith)
    calc (A₁ / (1 + μ)) * frontierDist D x₃.1
        = A₁ * (frontierDist D x₃.1 / (1 + μ)) := by ring
      _ ≤ A₁ * min (frontierDist D x₁.1) (frontierDist D x₃.1) :=
          mul_le_mul_of_nonneg_left hdiv_le (by linarith)
      _ < dist x₁.1 x₃.1 := hdist_gt
  have h13c_lt : (1 / (3 * c) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨x'₄_val, hx'₄D', hx'₃₄_dist⟩ :=
    exists_mem_domain_dist_eq hqY hD' (hγ'_in.mapsTo ht₃01) (by positivity) h13c_lt
  set x'₄ : D' := ⟨x'₄_val, hx'₄D'⟩
  set x₄ : D := g.symm x'₄
  have hx'₄_eq : (g x₄ : Y) = x'₄_val := by simp [x₄, x'₄]
  have hdist_34 : dist x₃.1 x₄.1 < Real.exp (M + C) * frontierDist D x₃.1 := by
    have hle' : dist (g x₃ : Y) (g x₄ : Y) ≤ frontierDist D' (g x₃ : Y) / (3 * c) := by
      rw [hx₃_eq, hx'₄_eq, hx'₃₄_dist]; ring_nf; exact le_rfl
    have hk'_le_1 : qhDist D' (g x₃ : Y) (g x₄ : Y) ≤ 1 := by
      refine (ll_11_le hqY hD' (g x₃).2 (g x₄).2 (Or.inl hle')).2.trans ?_
      rw [hx₃_eq, hx'₄_eq, hx'₃₄_dist]
      have hδ3_ne := (frontierDist_pos_of_isProperDomain hD' (hγ'_in.mapsTo ht₃01)).ne'
      have hc_ne : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
      field_simp; exact le_rfl
    have h1 := (div_le_iff₀ (zero_lt_one.trans_le hM)).mp
      ((isCoarselyQH_iff.mp hg_cqh).2.2 x₃ x₄).1
    have hre := dist_le_exp_qhDist_sub_one_mul hD
      (qhEDist_ne_top_of_isQuasiconvexSpace hqX hD x₃.2 x₄.2)
    exact hre.trans_lt (mul_lt_mul_of_pos_right
      (by linarith [Real.exp_le_exp.mpr (by nlinarith : qhDist D x₃.1 x₄.1 ≤ M + C)])
      (frontierDist_pos_of_isProperDomain hD x₃.2))
  have hD'_sub := homeoImage_subset f D
  have hdist_G' : dist (γ' t₁) (γ' t₃) ≤
      (6 * c * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C)) * dist x'₄_val (γ' t₃) := by
    have heq : 2 * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C) *
        frontierDist D' (γ' t₃) =
        (6 * c * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C)) *
          ((1 / (3 * c)) * frontierDist D' (γ' t₃)) := by
      have hc_ne : c ≠ 0 := (zero_lt_one.trans_le hc).ne'; field_simp; ring
    rw [dist_comm x'₄_val (γ' t₃), hx'₃₄_dist, ← heq]; exact hsun
  have hlem_G' := lem_ll_0_set hG'qc hfi (x := ⟨γ' t₃, hD'_sub (hγ'_in.mapsTo ht₃01)⟩)
    (y := ⟨γ' t₁, hD'_sub (hγ'_in.mapsTo ht₁01)⟩) (z := ⟨x'₄_val, hD'_sub hx'₄D'⟩) hdist_G'
  have hf₁ : (f.symm ⟨γ' t₁, hD'_sub (hγ'_in.mapsTo ht₁01)⟩ : X) = x₁.1 :=
    ((congrArg Subtype.val ((congrArg g.symm (Subtype.ext hx₁_eq.symm)).trans
      (g.symm_apply_apply x₁))).symm.trans
      (restrictHomeo_symm_coe_apply f hDG ⟨γ' t₁, hγ'_in.mapsTo ht₁01⟩)).symm
  have hf₃ : (f.symm ⟨γ' t₃, hD'_sub (hγ'_in.mapsTo ht₃01)⟩ : X) = x₃.1 :=
    ((congrArg Subtype.val ((congrArg g.symm (Subtype.ext hx₃_eq.symm)).trans
      (g.symm_apply_apply x₃))).symm.trans
      (restrictHomeo_symm_coe_apply f hDG ⟨γ' t₃, hγ'_in.mapsTo ht₃01⟩)).symm
  have hf₄ : (f.symm ⟨x'₄_val, hD'_sub hx'₄D'⟩ : X) = x₄.1 :=
    (restrictHomeo_symm_coe_apply f hDG x'₄).symm
  change dist (f.symm ⟨γ' t₁, hD'_sub (hγ'_in.mapsTo ht₁01)⟩ : X)
      (f.symm ⟨γ' t₃, hD'_sub (hγ'_in.mapsTo ht₃01)⟩ : X) ≤
      weakQsTheta c₁ H (6 * c * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C)) *
        dist (f.symm ⟨x'₄_val, hD'_sub hx'₄D'⟩ : X)
          (f.symm ⟨γ' t₃, hD'_sub (hγ'_in.mapsTo ht₃01)⟩ : X) at hlem_G'
  rw [hf₁, hf₃, hf₄, dist_comm x₄.1 x₃.1] at hlem_G'
  have hth''_pos := weakQsTheta_pos hc₁ hH
    (6 * c * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C))
  have hcontra_13 : dist x₁.1 x₃.1 < (1 / 2) * dist x₁.1 x₃.1 := by
    calc dist x₁.1 x₃.1
        ≤ weakQsTheta c₁ H (6 * c * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C)) *
            dist x₃.1 x₄.1 := hlem_G'
      _ < weakQsTheta c₁ H (6 * c * weakQsTheta b H (2 * μ) * Real.exp (4 * b ^ 2 * M + C)) *
            (Real.exp (M + C) * frontierDist D x₃.1) := mul_lt_mul_of_pos_left hdist_34 hth''_pos
      _ = (1 / 2) * ((A₁ / (1 + μ)) * frontierDist D x₃.1) := by
          dsimp [A₁, M, C, μ]; rw [thm1_1_A1_def]; field_simp
      _ < (1 / 2) * dist x₁.1 x₃.1 := mul_lt_mul_of_pos_left hz_006 (by norm_num)
  linarith [dist_nonneg (x := x₁.1) (y := x₃.1)]

private lemma main_eq_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c c₁ H b ε : ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG'qc : IsQuasiconvexSet G' c₁) (f : G ≃ₜ G')
    (hf : IsWeaklyQuasisymmetricWith H (fun x : G ↦ (f x : Y)))
    (hfi : IsWeaklyQuasisymmetricWith H (fun y : G' ↦ (f.symm y : X)))
    {D : Set X} (hDG : D ⊆ G) (hD : IsProperDomain D) (hD' : IsProperDomain (homeoImage f D))
    (hunif : IsFrontierUniformDomain D b)
    (hg_cqh : IsCoarselyQH (thm1_1_M c H) (thm1_1_C c H) (restrictHomeo f hDG))
    {γ' : ℝ → Y} {x' y' : Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsConeCurve (homeoImage f D) (thm1_1_A c c₁ H b) γ' x' y' := by
  have hc := (isQuasiconvexSpace_iff.mp hqX).1; have hc₁ := (isQuasiconvexSet_iff.mp hG'qc).1
  have hH := (isWeaklyQuasisymmetricWith_iff.mp hf).1
  have hA : 1 ≤ thm1_1_A c c₁ H b := by linarith [two_le_thm1_1_A (b := b) hc hc₁ hH]
  set g := restrictHomeo f hDG
  have hγ'_in := (isShortCurve_iff.mp hγ').2.1
  set γ := homeoMapCurve g.symm hγ'_in.mapsTo
  have hγ_cont := continuousOn_homeoMapCurve g.symm hγ'_in.isCurveJoining.continuousOn hγ'_in.mapsTo
  obtain ⟨t₀, ht₀, hmax⟩ := exists_isMaxOn_frontierDist (D := D) hγ_cont
  have hleft := main_eq_1_prefix hqX hqY hG'qc f hf hfi hDG hD hD' hunif hg_cqh hγ' hε0 hε1
    ht₀ hmax
  have hγ'_rev := isShortCurve_symm hγ'
  have hγ'_rev_in := (isShortCurve_iff.mp hγ'_rev).2.1
  have ht₀' : 1 - t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
  have hmax' : ∀ t ∈ Icc (0 : ℝ) 1,
      frontierDist D (homeoMapCurve g.symm hγ'_rev_in.mapsTo t) ≤
        frontierDist D (homeoMapCurve g.symm hγ'_rev_in.mapsTo (1 - t₀)) := fun t ht ↦ by
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsub_t : (⟨affineSubcurve γ' 1 0 t, hγ'_rev_in.mapsTo ht⟩ : homeoImage f D) =
        ⟨γ' (1 - t), hγ'_in.mapsTo h1t⟩ := Subtype.ext (affineSubcurve_one_zero γ' t)
    have hsub_t₀ : (⟨affineSubcurve γ' 1 0 (1 - t₀), hγ'_rev_in.mapsTo ht₀'⟩ : homeoImage f D) =
        ⟨γ' t₀, hγ'_in.mapsTo ht₀⟩ :=
      Subtype.ext ((affineSubcurve_one_zero γ' (1 - t₀)).trans (congrArg γ' (sub_sub_cancel 1 t₀)))
    have heq_t : homeoMapCurve g.symm hγ'_rev_in.mapsTo t = γ (1 - t) := by
      dsimp only [γ]; rw [homeoMapCurve_apply g.symm hγ'_rev_in.mapsTo ht,
        homeoMapCurve_apply g.symm hγ'_in.mapsTo h1t, hsub_t]
    have heq_t₀ : homeoMapCurve g.symm hγ'_rev_in.mapsTo (1 - t₀) = γ t₀ := by
      dsimp only [γ]; rw [homeoMapCurve_apply g.symm hγ'_rev_in.mapsTo ht₀',
        homeoMapCurve_apply g.symm hγ'_in.mapsTo ht₀, hsub_t₀]
    rw [heq_t, heq_t₀]; exact hmax (1 - t) h1t
  have hright_rev := main_eq_1_prefix hqX hqY hG'qc f hf hfi hDG hD hD' hunif hg_cqh hγ'_rev
    hε0 hε1 ht₀' hmax'
  refine isConeCurve_of_double_side hA hγ'_in hleft fun t ht ↦ ?_
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans ht.1, ht.2⟩
  have hr := hright_rev (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rwa [affineSubcurve_one_zero, sub_sub_cancel, toReal_eVariationOn_rev_left ht01] at hr

end ConeCurveSection

/-! ### 4. Claims `\label{zzz-002}`, and `\eqref{main-eq-2}`
-/

section LengthBoundSection

/-- Claim `\label{zzz-002}` (`main.tex:987-993`): the cut points `w'₁ = γ' s₁` and `w'₂ = γ' s₂`
stay bounded away from `x'` and `y'` relative to `δ_{D'}(w'₁)` and `δ_{D'}(w'₂)`. -/
theorem zzz_002 {Y : Type*} [MetricSpace Y] {c A B : ℝ} {D' : Set Y} {γ' : ℝ → Y}
    {x' y' : Y} (hcone : IsConeCurve D' A γ' x' y') (hAB : 12 * c * A < B) (hc : 0 < c)
    (heq_lwz2 : (1 / (3 * c)) * max (frontierDist D' x') (frontierDist D' y') < dist x' y')
    (hlen : B * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
    (hvar₁ : (eVariationOn (affineSubcurve γ' 0 s₁) (Icc 0 1)).toReal = 6 * c * A * dist x' y')
    (hvar₂ : (eVariationOn (affineSubcurve γ' s₂ 1) (Icc 0 1)).toReal = 6 * c * A * dist x' y') :
    (1 / 2) * frontierDist D' (γ' s₁) ≤ dist x' (γ' s₁) ∧
      (1 / 2) * frontierDist D' (γ' s₂) ≤ dist y' (γ' s₂) := by
  obtain ⟨hA1, hγ'_in, _⟩ := isConeCurve_iff.mp hcone
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hrect := hγ'_in.toIsRectifiableCurve
  have hd_pos : 0 < dist x' y' :=
    (mul_nonneg (by positivity) (le_max_of_le_left (frontierDist_nonneg D' x'))).trans_lt heq_lwz2
  have hlen_gt : 12 * c * A * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal :=
    (mul_lt_mul_of_pos_right hAB hd_pos).trans hlen
  have hadd₁ := toReal_eVariationOn_affineSubcurve_add hrect ⟨le_rfl, zero_le_one⟩ hs₁
    ⟨zero_le_one, le_rfl⟩ hs₁.1 hs₁.2
  have hadd₂ := toReal_eVariationOn_affineSubcurve_add hrect ⟨le_rfl, zero_le_one⟩ hs₂
    ⟨zero_le_one, le_rfl⟩ hs₂.1 hs₂.2
  rw [affineSubcurve_zero_one] at hadd₁ hadd₂
  have hcone_s1 := isConeCurve_left_le hcone hs₁ (by linarith)
  have hcone_s2 := isConeCurve_right_le hcone hs₂ (by linarith)
  have h1_ge : 3 * c * dist x' y' ≤ (1 / 2) * frontierDist D' (γ' s₁) := by
    linarith [(mul_le_mul_iff_right₀ hA).mp (by linarith : A * (6 * c * dist x' y') ≤
      A * frontierDist D' (γ' s₁))]
  have h2_ge : 3 * c * dist x' y' ≤ (1 / 2) * frontierDist D' (γ' s₂) := by
    linarith [(mul_le_mul_iff_right₀ hA).mp (by linarith : A * (6 * c * dist x' y') ≤
      A * frontierDist D' (γ' s₂))]
  have hdiv_lt := (div_lt_iff₀ (by positivity : 0 < 3 * c)).mp
    (by simpa only [one_div_mul_eq_div] using heq_lwz2)
  have h3cx' : frontierDist D' x' < 3 * c * dist x' y' := (le_max_left _ _).trans_lt (by linarith)
  have h3cy' : frontierDist D' y' < 3 * c * dist x' y' := (le_max_right _ _).trans_lt (by linarith)
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le D' (γ' s₁) x')
    rw [dist_comm] at hlip; linarith
  · by_contra! hlt
    have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le D' (γ' s₂) y')
    rw [dist_comm] at hlip; linarith

/-- Claim `\label{eq-l2}` (`main.tex:996-1010`): lower bound on `|w₁ - w₂|` in terms of
`min {δ_D(w₁), δ_D(w₂)}`. -/
theorem eq_l2 {X Y : Type*} [MetricSpace X] [MetricSpace Y] {c c₁ H b ε : ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c) (hc₁ : 1 ≤ c₁) (hH : 1 ≤ H)
    {D : Set X} {D' : Set Y} (hD : IsProperDomain D) (hD' : IsProperDomain D')
    (hunif : IsFrontierUniformDomain D b) {g : D ≃ₜ D'}
    (hg : IsCoarselyQH (thm1_1_M c H) (thm1_1_C c H) g)
    {γ' : ℝ → Y} {x' y' : Y} (hγ' : IsShortCurve D' ε γ' x' y') (hε1 : ε ≤ 1)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hs12 : s₁ ≤ s₂)
    (hvar₁ : (eVariationOn (affineSubcurve γ' 0 s₁) (Icc 0 1)).toReal =
      6 * c * thm1_1_A c c₁ H b * dist x' y')
    (hvar₂ : (eVariationOn (affineSubcurve γ' s₂ 1) (Icc 0 1)).toReal =
      6 * c * thm1_1_A c c₁ H b * dist x' y')
    (hlen : thm1_1_const c c₁ H b * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hcone : IsConeCurve D' (thm1_1_A c c₁ H b) γ' x' y')
    (heq_lwz2 : (1 / (3 * c)) * max (frontierDist D' x') (frontierDist D' y') < dist x' y') :
    (1 + weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c))) * thm1_1_mu c H b *
        min (frontierDist D (g.symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X))
          (frontierDist D (g.symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X)) <
      dist (g.symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X)
        (g.symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X) := by
  set M := thm1_1_M c H; set C := thm1_1_C c H; set μ := thm1_1_mu c H b
  set A₁ := thm1_1_A1 c c₁ H b; set A := thm1_1_A c c₁ H b; set B := thm1_1_const c c₁ H b
  set θ'' := weakQsTheta c₁ H ((1 + 12 * c * A) / (3 * c))
  have hc := (isQuasiconvexSpace_iff.mp hqX).1; have hb := (isFrontierUniformDomain_iff.mp hunif).1
  have hM := one_le_thm1_1_M c H; have hC := zero_le_thm1_1_C hc hH
  have hA₁ := eight_le_thm1_1_A1 (b := b) hc hc₁ hH
  have hA := two_le_thm1_1_A (b := b) hc hc₁ hH
  have hB12 := twelve_c_A_lt_thm1_1_const (b := b) hc hc₁ hH
  have hγ'_in := (isShortCurve_iff.mp hγ').2.1
  have hγ'_rect := hγ'_in.toIsRectifiableCurve
  set w'₁ : D' := ⟨γ' s₁, hγ'_in.mapsTo hs₁⟩; set w'₂ : D' := ⟨γ' s₂, hγ'_in.mapsTo hs₂⟩
  set w₁ : D := g.symm w'₁; set w₂ : D := g.symm w'₂
  have : Nonempty X := ⟨w₁.1⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨w'₁.1⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hzzz := zzz_002 hcone hB12 (by positivity) heq_lwz2 hlen hs₁ hs₂ hvar₁ hvar₂
  have hd_pos : 0 < dist x' y' :=
    (mul_nonneg (by positivity) (le_max_of_le_left (frontierDist_nonneg D' x'))).trans_lt heq_lwz2
  have hδ'₁_le : frontierDist D' w'₁.1 ≤ 12 * c * A * dist x' y' := by
    have hdist_01 : dist x' w'₁.1 ≤ (eVariationOn (affineSubcurve γ' 0 s₁) (Icc 0 1)).toReal := by
      simpa only [hγ'_in.isCurveJoining.source] using
        dist_le_toReal_eVariationOn_affineSubcurve hγ'_rect ⟨le_rfl, zero_le_one⟩ hs₁
    linarith [hzzz.1]
  have hmin'_pos := lt_min (frontierDist_pos_of_isProperDomain hD' w'₁.2)
    (frontierDist_pos_of_isProperDomain hD' w'₂.2)
  have hmin'_le : min (frontierDist D' w'₁.1) (frontierDist D' w'₂.1) ≤ 12 * c * A * dist x' y' :=
    (min_le_left _ _).trans hδ'₁_le
  have hlen_12 : (B - 12 * c * A) * dist x' y' <
      (eVariationOn (affineSubcurve γ' s₁ s₂) (Icc 0 1)).toReal := by
    have hadd1 := toReal_eVariationOn_affineSubcurve_add hγ'_rect ⟨le_rfl, zero_le_one⟩ hs₁
      ⟨zero_le_one, le_rfl⟩ hs₁.1 hs₁.2
    have hadd2 := toReal_eVariationOn_affineSubcurve_add hγ'_rect hs₁ hs₂ ⟨zero_le_one, le_rfl⟩
      hs12 hs₂.2
    rw [affineSubcurve_zero_one] at hadd1; linarith
  have hratio_gt : (B - 12 * c * A) / (12 * c * A) <
      (eVariationOn (affineSubcurve γ' s₁ s₂) (Icc 0 1)).toReal /
        min (frontierDist D' w'₁.1) (frontierDist D' w'₂.1) := by
    have h1 : (B - 12 * c * A) / (12 * c * A) =
        ((B - 12 * c * A) * dist x' y') / (12 * c * A * dist x' y') := by
      have hd_ne := hd_pos.ne'; field_simp
    have h2 := div_le_div_of_nonneg_left
      (mul_nonneg (by linarith : 0 ≤ B - 12 * c * A) hd_pos.le) hmin'_pos hmin'_le
    exact (h1.trans_le h2).trans_lt (div_lt_div_of_pos_right hlen_12 hmin'_pos)
  have hsub_short := hγ'.subcurve_of_connected hD' hs₁ hs₂ hs12
  have hsub_in := (isShortCurve_iff.mp hsub_short).2.1
  have hlog_lt : Real.log (1 + (B - 12 * c * A) / (12 * c * A)) <
      qhDist D' w'₁.1 w'₂.1 + 1 := by
    have hpos : 0 < 1 + (B - 12 * c * A) / (12 * c * A) := by
      have : 0 < (B - 12 * c * A) / (12 * c * A) := div_pos (by linarith) (by positivity); linarith
    have h1 := Real.log_lt_log hpos (add_lt_add_right hratio_gt 1)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal (qhLength_ne_top hD' hsub_in)).mp
      (log_one_add_length_div_le_qhLength hD' hsub_in)
    have h3 := ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (qhDist_nonneg D' _ _) (isShortCurve_iff.mp hγ').1)
      (isShortCurve_iff.mp hsub_short).2.2
    linarith
  have hcqh_w : qhDist D' w'₁.1 w'₂.1 ≤ M * qhDist D w₁.1 w₂.1 + C := by
    simpa only [w₁, w₂, g.apply_symm_apply] using ((isCoarselyQH_iff.mp hg).2.2 w₁ w₂).2
  have hmin_pos := lt_min (frontierDist_pos_of_isProperDomain hD w₁.2)
    (frontierDist_pos_of_isProperDomain hD w₂.2)
  set lam : ℝ := (Real.log (1 + (B - 12 * c * A) / (12 * c * A)) - (1 + C)) / (4 * M * b ^ 2)
  have hlam_lt : lam <
      Real.log (1 + dist w₁.1 w₂.1 / min (frontierDist D w₁.1) (frontierDist D w₂.1)) := by
    have hM_bhk := mul_le_mul_of_nonneg_left (BHK_lem hD hunif w₁.2 w₂.2) (by linarith : 0 ≤ M)
    have hring : M * (4 * b ^ 2 * Real.log (1 + dist w₁.1 w₂.1 /
        min (frontierDist D w₁.1) (frontierDist D w₂.1))) = 4 * M * b ^ 2 * Real.log
          (1 + dist w₁.1 w₂.1 / min (frontierDist D w₁.1) (frontierDist D w₂.1)) := by ring
    exact (div_lt_iff₀ (by positivity : 0 < 4 * M * b ^ 2)).mpr (by linarith)
  have hlam_gt : (1 + θ'') * μ < lam := by
    have hA_pos : 0 < A := by linarith [two_le_thm1_1_A (b := b) hc hc₁ hH]
    have hfrac_eq : 1 + (B - 12 * c * A) / (12 * c * A) =
        A * Real.exp (6 * b ^ 2 * M * μ * (1 + θ'')) := by
      have hc_ne : c ≠ 0 := (zero_lt_one.trans_le hc).ne'; have hA_ne := hA_pos.ne'
      dsimp [B, θ'']; rw [thm1_1_const_def]; field_simp; ring
    have hlog_eq : Real.log (1 + (B - 12 * c * A) / (12 * c * A)) =
        Real.log A + 6 * b ^ 2 * M * μ * (1 + θ'') := by
      rw [hfrac_eq, Real.log_mul hA_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1C_lt_logA : 1 + C < Real.log A := by
      refine (Real.lt_log_iff_exp_lt hA_pos).mpr ?_
      have hbm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb (n := 2)) hM
      have hbmA : 8 ≤ b ^ 2 * M * A₁ :=
        (mul_le_mul hbm hA₁ (by norm_num) (by linarith)).trans_eq' (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hbmA (by linarith : 0 ≤ C + 1)
      have h8 : 1 + C < 8 * b ^ 2 * A₁ * (C + 1) * M := by
        linarith [show (b ^ 2 * M * A₁) * (C + 1) = b ^ 2 * A₁ * (C + 1) * M by ring]
      have hA_ge : Real.exp (8 * b ^ 2 * A₁ * (C + 1) * M) ≤ A := by
        dsimp [A]; rw [thm1_1_A_def]; linarith [Real.exp_pos (8 * b ^ 2 * A₁ * (C + 1) * M)]
      exact (Real.exp_lt_exp.mpr h8).trans_le hA_ge
    have hμ_pos : 0 < μ := by linarith [one_le_thm1_1_mu c H b]
    have hθ''_pos := weakQsTheta_pos hc₁ hH ((1 + 12 * c * A) / (3 * c))
    have hmbμθ : 0 < M * b ^ 2 * μ * (1 + θ'') := by positivity
    have h6 : 4 * M * b ^ 2 * ((1 + θ'') * μ) < 6 * b ^ 2 * M * μ * (1 + θ'') := by
      linarith [show 4 * M * b ^ 2 * ((1 + θ'') * μ) = 4 * (M * b ^ 2 * μ * (1 + θ'')) by ring,
        show 6 * b ^ 2 * M * μ * (1 + θ'') = 6 * (M * b ^ 2 * μ * (1 + θ'')) by ring]
    exact (lt_div_iff₀ (by positivity : 0 < 4 * M * b ^ 2)).mpr (by rw [hlog_eq]; linarith)
  have hexp_lt : 1 + (1 + θ'') * μ <
      1 + dist w₁.1 w₂.1 / min (frontierDist D w₁.1) (frontierDist D w₂.1) := by
    have h2 : Real.exp ((1 + θ'') * μ) < Real.exp (Real.log (1 + dist w₁.1 w₂.1 /
        min (frontierDist D w₁.1) (frontierDist D w₂.1))) :=
      Real.exp_lt_exp.mpr (hlam_gt.trans hlam_lt)
    rw [Real.exp_log (by positivity)] at h2
    linarith [Real.add_one_le_exp ((1 + θ'') * μ)]
  exact (lt_div_iff₀ hmin_pos).mp (by linarith)

private lemma mon_3_of_le {X Y : Type*} [MetricSpace X] [MetricSpace Y] {c c₁ H b ε : ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG'qc : IsQuasiconvexSet G' c₁) (f : G ≃ₜ G')
    (hfi : IsWeaklyQuasisymmetricWith H (fun y : G' ↦ (f.symm y : X)))
    {D : Set X} (hDG : D ⊆ G) (hD : IsProperDomain D) (hD' : IsProperDomain (homeoImage f D))
    (hunif : IsFrontierUniformDomain D b)
    (hg : IsCoarselyQH (thm1_1_M c H) (thm1_1_C c H) (restrictHomeo f hDG))
    {γ' : ℝ → Y} {x' y' : Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε1 : ε ≤ 1)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hs12 : s₁ ≤ s₂)
    (hvar₁ : (eVariationOn (affineSubcurve γ' 0 s₁) (Icc 0 1)).toReal =
      6 * c * thm1_1_A c c₁ H b * dist x' y')
    (hvar₂ : (eVariationOn (affineSubcurve γ' s₂ 1) (Icc 0 1)).toReal =
      6 * c * thm1_1_A c c₁ H b * dist x' y')
    (hlen : thm1_1_const c c₁ H b * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hcone : IsConeCurve (homeoImage f D) (thm1_1_A c c₁ H b) γ' x' y')
    (heq_lwz2 : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    (hmin : frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X) ≤
      frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X)) :
    dist ((restrictHomeo f hDG).symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X)
        ((restrictHomeo f hDG).symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X) ≤
      weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c)) * thm1_1_mu c H b *
        min (frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X))
          (frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X)) := by
  set D' := homeoImage f D; set g := restrictHomeo f hDG
  set A := thm1_1_A c c₁ H b; set μ := thm1_1_mu c H b
  have hc := (isQuasiconvexSpace_iff.mp hqX).1; have hc₁ := (isQuasiconvexSet_iff.mp hG'qc).1
  have hH := (isWeaklyQuasisymmetricWith_iff.mp hfi).1
  have hA : 2 ≤ A := two_le_thm1_1_A (b := b) hc hc₁ hH
  have hμ := one_le_thm1_1_mu c H b; have hB12 := twelve_c_A_lt_thm1_1_const (b := b) hc hc₁ hH
  have hγ'_in := (isShortCurve_iff.mp hγ').2.1
  have hγ'_rect := hγ'_in.toIsRectifiableCurve
  set w₁ : D := g.symm ⟨γ' s₁, hγ'_in.mapsTo hs₁⟩
  set w₂ : D := g.symm ⟨γ' s₂, hγ'_in.mapsTo hs₂⟩
  have : Nonempty X := ⟨w₁.1⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨γ' s₁⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have heq_l2 := eq_l2 hqX hqY hc₁ hH hD hD' hunif hg hγ' hε1 hs₁ hs₂ hs12 hvar₁ hvar₂ hlen
    hcone heq_lwz2
  rw [min_eq_left hmin] at heq_l2 ⊢
  have hγ_solid : IsSolidCurve D (thm1_1_nu c H) (thm1_1_h c H)
      (homeoMapCurve g.symm hγ'_in.mapsTo) := by
    simpa only [thm1_1_nu_def, thm1_1_h_def] using
      ll_001 hD' (isCoarselyQH_symm_exact hg) hγ' hε1
  set γ := homeoMapCurve g.symm hγ'_in.mapsTo
  have hγ_cont := (isSolidCurve_iff.mp hγ_solid).2.2.1
  obtain ⟨t₀, ht₀, hmax⟩ := exists_isMaxOn_frontierDist (D := D) hγ_cont
  have hpart := ll_15_part1 hD hunif hγ_solid ht₀ hmax
  have hγ_s₁ : γ s₁ = w₁.1 := homeoMapCurve_apply g.symm hγ'_in.mapsTo hs₁
  have hγ_s₂ : γ s₂ = w₂.1 := homeoMapCurve_apply g.symm hγ'_in.mapsTo hs₂
  have hγ_0 : γ 0 = (g.symm ⟨x', hγ'_in.isCurveJoining.source ▸
      hγ'_in.mapsTo ⟨le_rfl, zero_le_one⟩⟩ : X) := by
    simpa only [hγ'_in.isCurveJoining.source] using
      homeoMapCurve_apply g.symm hγ'_in.mapsTo ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt t₀ s₁ with ht₀_le | hs₁_lt
  · have hcomp := (isCompact_Icc.image_of_continuousOn
      (hγ_cont.mono (Icc_subset_Icc_left hs₁.1))).isBounded
    have hdist_12 : dist w₁.1 w₂.1 ≤ μ * frontierDist D w₁.1 := by
      have hd := dist_le_diam_of_mem hcomp (mem_image_of_mem γ ⟨le_rfl, hs₁.2⟩)
        (mem_image_of_mem γ ⟨hs12, hs₂.2⟩)
      rw [hγ_s₁, hγ_s₂] at hd; exact hd.trans (hγ_s₁ ▸ hpart.2 s₁ ⟨ht₀_le, hs₁.2⟩)
    have hθ''_ge := weakQsTheta_one_le hc₁ hH ((1 + 12 * c * A) / (3 * c))
    have hμδ : 0 ≤ μ * frontierDist D w₁.1 :=
      mul_nonneg (by linarith) (frontierDist_pos_of_isProperDomain hD w₁.2).le
    have hμ_le := le_mul_of_one_le_left hμδ
      (by linarith : 1 ≤ 1 + weakQsTheta c₁ H ((1 + 12 * c * A) / (3 * c)))
    exfalso; linarith
  · have hcomp := (isCompact_Icc.image_of_continuousOn
      (hγ_cont.mono (Icc_subset_Icc_right hs₁.2))).isBounded
    have hdist_x1 : dist (g.symm ⟨x', hγ'_in.isCurveJoining.source ▸
        hγ'_in.mapsTo ⟨le_rfl, zero_le_one⟩⟩ : X) w₁.1 ≤ μ * frontierDist D w₁.1 := by
      have hd := dist_le_diam_of_mem hcomp (mem_image_of_mem γ ⟨le_rfl, hs₁.1⟩)
        (mem_image_of_mem γ ⟨hs₁.1, le_rfl⟩)
      rw [hγ_0, hγ_s₁] at hd; exact hd.trans (hγ_s₁ ▸ hpart.1 s₁ ⟨hs₁.1, hs₁_lt.le⟩)
    have hzzz := zzz_002 hcone hB12 (by positivity) heq_lwz2 hlen hs₁ hs₂ hvar₁ hvar₂
    have hd_pos : 0 < dist x' y' :=
      (mul_nonneg (by positivity) (le_max_of_le_left (frontierDist_nonneg D' x'))).trans_lt heq_lwz2
    have hadd₁ := toReal_eVariationOn_affineSubcurve_add hγ'_rect ⟨le_rfl, zero_le_one⟩ hs₁
      ⟨zero_le_one, le_rfl⟩ hs₁.1 hs₁.2
    rw [affineSubcurve_zero_one] at hadd₁
    have hlen_gt : 12 * c * A * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal :=
      (mul_lt_mul_of_pos_right hB12 hd_pos).trans hlen
    have hcone_s1 := isConeCurve_left_le hcone hs₁ (by linarith)
    have hxw1_ge : 3 * c * dist x' y' ≤ dist x' (γ' s₁) := by
      linarith [(mul_le_mul_iff_right₀ (by linarith : 0 < A)).mp
        (by linarith : A * (6 * c * dist x' y') ≤ A * frontierDist D' (γ' s₁)), hzzz.1]
    have hw12_le : dist (γ' s₂) (γ' s₁) ≤ ((1 + 12 * c * A) / (3 * c)) * dist x' (γ' s₁) := by
      have hd_x1 : dist x' (γ' s₁) ≤ (eVariationOn (affineSubcurve γ' 0 s₁) (Icc 0 1)).toReal := by
        simpa only [hγ'_in.isCurveJoining.source] using
          dist_le_toReal_eVariationOn_affineSubcurve hγ'_rect ⟨le_rfl, zero_le_one⟩ hs₁
      have hd_2y : dist (γ' s₂) y' ≤ (eVariationOn (affineSubcurve γ' s₂ 1) (Icc 0 1)).toReal := by
        simpa only [hγ'_in.isCurveJoining.target] using
          dist_le_toReal_eVariationOn_affineSubcurve hγ'_rect hs₂ ⟨zero_le_one, le_rfl⟩
      have htri1 := dist_triangle (γ' s₂) y' x'; rw [dist_comm y' x'] at htri1
      have htri2 := dist_triangle (γ' s₂) x' (γ' s₁)
      have hbound : dist (γ' s₂) (γ' s₁) ≤ (1 + 12 * c * A) * dist x' y' := by linarith
      have hd_div : dist x' y' ≤ dist x' (γ' s₁) / (3 * c) :=
        (le_div_iff₀ (by positivity : 0 < 3 * c)).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hd_div (by positivity : 0 ≤ 1 + 12 * c * A)
      linarith [show (1 + 12 * c * A) * (dist x' (γ' s₁) / (3 * c)) =
        ((1 + 12 * c * A) / (3 * c)) * dist x' (γ' s₁) by ring]
    have hD'_sub := homeoImage_subset f D
    have hx'D' : x' ∈ D' := hγ'_in.isCurveJoining.source ▸ hγ'_in.mapsTo ⟨le_rfl, zero_le_one⟩
    have hlem := lem_ll_0_set hG'qc hfi (x := ⟨γ' s₁, hD'_sub (hγ'_in.mapsTo hs₁)⟩)
      (y := ⟨γ' s₂, hD'_sub (hγ'_in.mapsTo hs₂)⟩) (z := ⟨x', hD'_sub hx'D'⟩) hw12_le
    have hfx' : (f.symm ⟨x', hD'_sub hx'D'⟩ : X) = (g.symm ⟨x', hx'D'⟩ : X) :=
      (restrictHomeo_symm_coe_apply f hDG ⟨x', hx'D'⟩).symm
    have hfw₁ : (f.symm ⟨γ' s₁, hD'_sub (hγ'_in.mapsTo hs₁)⟩ : X) = w₁.1 :=
      (restrictHomeo_symm_coe_apply f hDG ⟨γ' s₁, hγ'_in.mapsTo hs₁⟩).symm
    have hfw₂ : (f.symm ⟨γ' s₂, hD'_sub (hγ'_in.mapsTo hs₂)⟩ : X) = w₂.1 :=
      (restrictHomeo_symm_coe_apply f hDG ⟨γ' s₂, hγ'_in.mapsTo hs₂⟩).symm
    change dist (f.symm ⟨γ' s₂, hD'_sub (hγ'_in.mapsTo hs₂)⟩ : X)
        (f.symm ⟨γ' s₁, hD'_sub (hγ'_in.mapsTo hs₁)⟩ : X) ≤
        weakQsTheta c₁ H ((1 + 12 * c * A) / (3 * c)) *
          dist (f.symm ⟨x', hD'_sub hx'D'⟩ : X)
            (f.symm ⟨γ' s₁, hD'_sub (hγ'_in.mapsTo hs₁)⟩ : X) at hlem
    rw [hfw₁, hfw₂, hfx', dist_comm w₂.1 w₁.1] at hlem
    calc dist w₁.1 w₂.1
        ≤ weakQsTheta c₁ H ((1 + 12 * c * A) / (3 * c)) * dist (g.symm ⟨x', hx'D'⟩ : X) w₁.1 :=
          hlem
      _ ≤ weakQsTheta c₁ H ((1 + 12 * c * A) / (3 * c)) * (μ * frontierDist D w₁.1) :=
          mul_le_mul_of_nonneg_left hdist_x1
            (weakQsTheta_pos hc₁ hH ((1 + 12 * c * A) / (3 * c))).le
      _ = weakQsTheta c₁ H ((1 + 12 * c * A) / (3 * c)) * μ * frontierDist D w₁.1 := by ring

/-- Claim `\label{mon-3}` (`main.tex:1013-1038`): upper bound on `|w₁ - w₂|` in terms of
`min {δ_D(w₁), δ_D(w₂)}`, proved cleanly via curve-reversal symmetry. -/
theorem mon_3 {X Y : Type*} [MetricSpace X] [MetricSpace Y] {c c₁ H b ε : ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG'qc : IsQuasiconvexSet G' c₁) (f : G ≃ₜ G')
    (hfi : IsWeaklyQuasisymmetricWith H (fun y : G' ↦ (f.symm y : X)))
    {D : Set X} (hDG : D ⊆ G) (hD : IsProperDomain D) (hD' : IsProperDomain (homeoImage f D))
    (hunif : IsFrontierUniformDomain D b)
    (hg : IsCoarselyQH (thm1_1_M c H) (thm1_1_C c H) (restrictHomeo f hDG))
    {γ' : ℝ → Y} {x' y' : Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε1 : ε ≤ 1)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hs12 : s₁ ≤ s₂)
    (hvar₁ : (eVariationOn (affineSubcurve γ' 0 s₁) (Icc 0 1)).toReal =
      6 * c * thm1_1_A c c₁ H b * dist x' y')
    (hvar₂ : (eVariationOn (affineSubcurve γ' s₂ 1) (Icc 0 1)).toReal =
      6 * c * thm1_1_A c c₁ H b * dist x' y')
    (hlen : thm1_1_const c c₁ H b * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hcone : IsConeCurve (homeoImage f D) (thm1_1_A c c₁ H b) γ' x' y')
    (heq_lwz2 : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y') :
    dist ((restrictHomeo f hDG).symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X)
        ((restrictHomeo f hDG).symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X) ≤
      weakQsTheta c₁ H ((1 + 12 * c * thm1_1_A c c₁ H b) / (3 * c)) * thm1_1_mu c H b *
        min (frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X))
          (frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X)) := by
  rcases le_total (frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₁, hγ'.2.1.mapsTo hs₁⟩ : X))
      (frontierDist D ((restrictHomeo f hDG).symm ⟨γ' s₂, hγ'.2.1.mapsTo hs₂⟩ : X)) with hmin | hmin
  · exact mon_3_of_le hqX hqY hG'qc f hfi hDG hD hD' hunif hg hγ' hε1 hs₁ hs₂ hs12
      hvar₁ hvar₂ hlen hcone heq_lwz2 hmin
  · have hγ'_rev := isShortCurve_symm hγ'
    have hs'₁ : 1 - s₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
    have hs'₂ : 1 - s₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
    have hvar₁' : (eVariationOn (affineSubcurve (affineSubcurve γ' 1 0) 0 (1 - s₂))
        (Icc 0 1)).toReal = 6 * c * thm1_1_A c c₁ H b * dist y' x' := by
      rw [toReal_eVariationOn_rev_left hs₂, dist_comm, hvar₂]
    have hvar₂' : (eVariationOn (affineSubcurve (affineSubcurve γ' 1 0) (1 - s₁) 1)
        (Icc 0 1)).toReal = 6 * c * thm1_1_A c c₁ H b * dist y' x' := by
      rw [toReal_eVariationOn_rev_right, dist_comm, hvar₁]
    have hlen' : thm1_1_const c c₁ H b * dist y' x' <
        (eVariationOn (affineSubcurve γ' 1 0) (Icc 0 1)).toReal := by
      rw [eVariationOn_affineSubcurve_eq, uIcc_comm, uIcc_of_le zero_le_one, dist_comm]; exact hlen
    have heq_lwz2' : (1 / (3 * c)) * max (frontierDist (homeoImage f D) y')
        (frontierDist (homeoImage f D) x') < dist y' x' := by
      rw [max_comm, dist_comm]; exact heq_lwz2
    have hpt₁ : affineSubcurve γ' 1 0 (1 - s₂) = γ' s₂ :=
      (affineSubcurve_one_zero γ' _).trans (congrArg γ' (sub_sub_cancel 1 s₂))
    have hpt₂ : affineSubcurve γ' 1 0 (1 - s₁) = γ' s₁ :=
      (affineSubcurve_one_zero γ' _).trans (congrArg γ' (sub_sub_cancel 1 s₁))
    have hmin' : frontierDist D ((restrictHomeo f hDG).symm
        ⟨affineSubcurve γ' 1 0 (1 - s₂), hγ'_rev.2.1.mapsTo hs'₁⟩ : X) ≤
        frontierDist D ((restrictHomeo f hDG).symm
          ⟨affineSubcurve γ' 1 0 (1 - s₁), hγ'_rev.2.1.mapsTo hs'₂⟩ : X) := by
      simpa only [hpt₁, hpt₂] using hmin
    have hres := mon_3_of_le hqX hqY hG'qc f hfi hDG hD hD' hunif hg hγ'_rev hε1 hs'₁ hs'₂
      (by linarith) hvar₁' hvar₂' hlen' (isConeCurve_symm hcone) heq_lwz2' hmin'
    simpa only [hpt₁, hpt₂, dist_comm, min_comm] using hres

private lemma main_eq_2 {X Y : Type*} [MetricSpace X] [MetricSpace Y] {c c₁ H b ε : ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG'qc : IsQuasiconvexSet G' c₁) (f : G ≃ₜ G')
    (hfi : IsWeaklyQuasisymmetricWith H (fun y : G' ↦ (f.symm y : X)))
    {D : Set X} (hDG : D ⊆ G) (hD : IsProperDomain D) (hD' : IsProperDomain (homeoImage f D))
    (hunif : IsFrontierUniformDomain D b)
    (hg : IsCoarselyQH (thm1_1_M c H) (thm1_1_C c H) (restrictHomeo f hDG))
    {γ' : ℝ → Y} {x' y' : Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε1 : ε ≤ 1) (hε_half : ε ≤ (1 / 2) * qhDist (homeoImage f D) x' y')
    (hcone : IsConeCurve (homeoImage f D) (thm1_1_A c c₁ H b) γ' x' y') :
    eVariationOn γ' (Icc 0 1) ≤ ENNReal.ofReal (thm1_1_const c c₁ H b * dist x' y') := by
  set D' := homeoImage f D; set A := thm1_1_A c c₁ H b; set B := thm1_1_const c c₁ H b
  set μ := thm1_1_mu c H b
  have hc := (isQuasiconvexSpace_iff.mp hqX).1; have hc₁ := (isQuasiconvexSet_iff.mp hG'qc).1
  have hH := (isWeaklyQuasisymmetricWith_iff.mp hfi).1
  have hb := (isFrontierUniformDomain_iff.mp hunif).1
  have hB12 := twelve_c_A_lt_thm1_1_const (b := b) hc hc₁ hH
  have hB_mon4 := mon_4_const_lt_thm1_1_const hc hc₁ hH hb
  have hγ'_in := (isShortCurve_iff.mp hγ').2.1
  rw [← ENNReal.ofReal_toReal hγ'_in.boundedVariationOn]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlen
  have hx' : x' ∈ D' := hγ'_in.isCurveJoining.source ▸ hγ'_in.mapsTo ⟨le_rfl, zero_le_one⟩
  have hy' : y' ∈ D' := hγ'_in.isCurveJoining.target ▸ hγ'_in.mapsTo ⟨zero_le_one, le_rfl⟩
  have heq_lwz2 : (1 / (3 * c)) * max (frontierDist D' x') (frontierDist D' y') < dist x' y' := by
    by_contra! hle
    have hmon4 := mon_4_max hqY hD' hx' hy' hγ' hε_half hle
    have hmul := mul_le_mul_of_nonneg_right hB_mon4.le (dist_nonneg (x := x') (y := y'))
    linarith
  have hd_pos : 0 < dist x' y' :=
    (mul_nonneg (by positivity) (le_max_of_le_left (frontierDist_nonneg D' x'))).trans_lt heq_lwz2
  set L₁ := 6 * c * A * dist x' y'
  have hL₁_nn : 0 ≤ L₁ := by
    have hA_nn : 0 ≤ A := by linarith [two_le_thm1_1_A (b := b) hc hc₁ hH]
    positivity
  have hL_sum : L₁ + L₁ < (eVariationOn γ' (Icc 0 1)).toReal := by
    have h1 : L₁ + L₁ = 12 * c * A * dist x' y' := by dsimp [L₁]; ring
    linarith [mul_lt_mul_of_pos_right hB12 hd_pos]
  obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hvar₁, hvar₂, _⟩ :=
    exists_two_cut_eVariationOn hγ'_in.toIsRectifiableCurve hL₁_nn hL₁_nn hL_sum
  have hl2 := eq_l2 hqX hqY hc₁ hH hD hD' hunif hg hγ' hε1 hs₁ hs₂ hs12.le hvar₁ hvar₂ hlen
    hcone heq_lwz2
  have hm3 := mon_3 hqX hqY hG'qc f hfi hDG hD hD' hunif hg hγ' hε1 hs₁ hs₂ hs12.le
    hvar₁ hvar₂ hlen hcone heq_lwz2
  set w₁_sub := (restrictHomeo f hDG).symm ⟨γ' s₁, hγ'_in.mapsTo hs₁⟩
  set w₂_sub := (restrictHomeo f hDG).symm ⟨γ' s₂, hγ'_in.mapsTo hs₂⟩
  set w₁ : X := w₁_sub.1; set w₂ : X := w₂_sub.1
  have : Nonempty X := ⟨w₁⟩; have : ConnectedSpace X := hqX.connectedSpace
  have hmin_pos := lt_min (frontierDist_pos_of_isProperDomain hD w₁_sub.2)
    (frontierDist_pos_of_isProperDomain hD w₂_sub.2)
  have hμ_pos : 0 < μ := by linarith [one_le_thm1_1_mu c H b]
  have hμ_min_pos : 0 < μ * min (frontierDist D w₁) (frontierDist D w₂) := by positivity
  linarith

end LengthBoundSection

/-! ### 5. Theorem 1.1 (`thm1_1` and `thm1_1_isUniformDomain`) -/

section MainTheorems

/-- Theorem 1.1 (`\label{thm1.1}`, `main.tex:406-411`, `1042`, frontier-uniform version): if `X`
and `Y` are complete `c`-quasiconvex metric spaces, `G ⊊ X` and `G' ⊊ Y` are proper domains with
`G'` `c₁`-quasiconvex, `f : G ≃ₜ G'` and `f.symm : G' ≃ₜ G` are weakly `H`-quasisymmetric, and
`D ⊆ G` is a frontier `b`-uniform subdomain, then `f(D)` is frontier
`thm1_1_const c c₁ H b`-uniform. -/
theorem thm1_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    {c c₁ H b : ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hG'qc : IsQuasiconvexSet G' c₁) (f : G ≃ₜ G')
    (hf : IsWeaklyQuasisymmetricWith H (fun x : G ↦ (f x : Y)))
    (hfi : IsWeaklyQuasisymmetricWith H (fun y : G' ↦ (f.symm y : X)))
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b) :
    IsFrontierUniformDomain (homeoImage f D) (thm1_1_const c c₁ H b) := by
  have hc := (isQuasiconvexSpace_iff.mp hqX).1; have hc₁ := (isQuasiconvexSet_iff.mp hG'qc).1
  have hH := (isWeaklyQuasisymmetricWith_iff.mp hf).1
  have hD_prop : IsProperDomain D :=
    ⟨hD_dom, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  have : Nonempty X := ⟨hD_prop.nonempty.some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨hD'_prop.nonempty.some⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hfcqh : IsFullyCoarselyQH (thm1_1_M c H) (thm1_1_C c H) f := by
    simpa only [thm1_1_M_def, thm1_1_C_def] using (ll_000 hqX hqY hG hG' f hf hfi).2
  have hg_cqh := (isFullyCoarselyQH_iff.mp hfcqh).2.2 D hDG hD_dom
  have hB1 := one_le_thm1_1_const (b := b) hc hc₁ hH
  have hAB := (thm1_1_A_lt_thm1_1_const (b := b) hc hc₁ hH).le
  refine isFrontierUniformDomain_iff.mpr ⟨hB1, fun x' hx' y' hy' ↦ ?_⟩
  rcases eq_or_ne x' y' with rfl | hne
  · have h0 (s : ℝ) : eVariationOn (fun _ : ℝ ↦ x') (Icc 0 s) = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self x'
    exact ⟨fun _ ↦ x', ⟨hB1, IsRectifiableCurveIn.refl hx', fun t _ ↦ by
      rw [h0, min_eq_left zero_le]; exact zero_le⟩, by rw [h0]; exact zero_le⟩
  · have hfin := qhEDist_ne_top_of_isQuasiconvexSpace hqY hD'_prop hx' hy'
    have hk_pos := qhDist_pos_of_ne hqY hD'_prop hx' hy' hne
    set ε := (1 / 2) * min 1 ((1 / 2) * qhDist (homeoImage f D) x' y')
    have hε0 : 0 < ε := mul_pos (by norm_num) (lt_min zero_lt_one (mul_pos (by norm_num) hk_pos))
    have hε1 : ε ≤ 1 := by
      dsimp [ε]; linarith [min_le_left 1 ((1 / 2) * qhDist (homeoImage f D) x' y')]
    have hε_half : ε ≤ (1 / 2) * qhDist (homeoImage f D) x' y' := by
      dsimp [ε]; linarith [min_le_right 1 ((1 / 2) * qhDist (homeoImage f D) x' y')]
    obtain ⟨γ', hγ'⟩ := exists_isShortCurve hfin hε0
    have hcone_A := main_eq_1 hqX hqY hG'qc f hf hfi hDG hD_prop hD'_prop hD_unif hg_cqh
      hγ' hε0 hε1
    have hlen_B := main_eq_2 hqX hqY hG'qc f hfi hDG hD_prop hD'_prop hD_unif hg_cqh hγ'
      hε1 hε_half hcone_A
    exact ⟨γ', hcone_A.mono hAB, hlen_B⟩

/-- Theorem 1.1 (`\label{thm1.1}`, `main.tex:406-411`) in terms of canonical
`Metric.IsUniformDomain`, allowing distinct ambient quasiconvexity constants `cX, cY` and
weak-quasisymmetry constants `H₁, H₂`. -/
theorem thm1_1_isUniformDomain {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] {cX cY c₁ H₁ H₂ b : ℝ}
    (hqX : IsQuasiconvexSpace X cX) (hqY : IsQuasiconvexSpace Y cY)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hG'qc : IsQuasiconvexSet G' c₁) (f : G ≃ₜ G')
    (hf : IsWeaklyQuasisymmetricWith H₁ (fun x : G ↦ (f x : Y)))
    (hfi : IsWeaklyQuasisymmetricWith H₂ (fun y : G' ↦ (f.symm y : X)))
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : Metric.IsUniformDomain D b) :
    Metric.IsUniformDomain (homeoImage f D)
      (cY * thm1_1_const (max cX cY) c₁ (max H₁ H₂) b) := by
  have hD_prop : IsProperDomain D :=
    ⟨hD_dom, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  have : Nonempty X := ⟨hD_prop.nonempty.some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have hD_fr :=
    IsUniformDomain.isFrontierUniformDomain hD_dom.isOpen hD_prop.frontier_nonempty hD_unif
  have hqX' : IsQuasiconvexSpace X (max cX cY) :=
    isQuasiconvexSpace_iff.mpr ((isQuasiconvexSpace_iff.mp hqX).mono (le_max_left cX cY))
  have hqY' : IsQuasiconvexSpace Y (max cX cY) :=
    isQuasiconvexSpace_iff.mpr ((isQuasiconvexSpace_iff.mp hqY).mono (le_max_right cX cY))
  have hres := thm1_1 hqX' hqY' hG hG' hG'qc f
    (isWeaklyQuasisymmetricWith_mono (le_max_left H₁ H₂) hf)
    (isWeaklyQuasisymmetricWith_mono (le_max_right H₁ H₂) hfi) hDG hD_dom hD_fr
  exact IsFrontierUniformDomain.isUniformDomain hqY hD'_prop hres

end MainTheorems

end Papers.arxiv_1501_07375
