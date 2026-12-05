module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meenu Goyal, P. N. Agrawal, "Bivaraiate
   Generalized Baskakov Kantorovich Operators", arXiv:1505.06071,
   https://arxiv.org/abs/1505.06071. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_1505_06071.Defs

/-!
# Moduli of Continuity, Peetre's $K$-Functional, and Steklov Averages

Analytical prerequisites for Section 4.1 and Section 4.2 of Goyal and Agrawal,
*Bivariate Generalized Baskakov Kantorovich Operators* (`arXiv:1505.06071v1`, lines 237--478).
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory

/-! ## Section 1: Moduli of Continuity on $C_B(I)$ -/

lemma mk_mem_quadrantI {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (x, y) ∈ quadrantI := by
  rw [mem_quadrantI]; exact ⟨hx, hy⟩

private lemma sSup_nonneg_of_forall_nonneg {s : Set ℝ} (h : ∀ x ∈ s, 0 ≤ x) : 0 ≤ sSup s := by
  by_cases hne : s.Nonempty
  · by_cases hbdd : BddAbove s
    · obtain ⟨x, hx⟩ := hne; exact le_csSup_of_le hbdd hx (h x hx)
    · rw [csSup_of_not_bddAbove hbdd, Real.sSup_empty]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem completeModulus2D_nonneg (f : ℝ × ℝ → ℝ) (δ : ℝ) : 0 ≤ completeModulus2D f δ := by
  rw [completeModulus2D_def]; apply sSup_nonneg_of_forall_nonneg; rintro _ ⟨q, _, rfl⟩; positivity

theorem partialModulusX_nonneg (f : ℝ × ℝ → ℝ) (δ : ℝ) : 0 ≤ partialModulusX f δ := by
  rw [partialModulusX_def]; apply sSup_nonneg_of_forall_nonneg; rintro _ ⟨q, _, rfl⟩; positivity

theorem partialModulusY_nonneg (f : ℝ × ℝ → ℝ) (δ : ℝ) : 0 ≤ partialModulusY f δ := by
  rw [partialModulusY_def]; apply sSup_nonneg_of_forall_nonneg; rintro _ ⟨q, _, rfl⟩; positivity

theorem secondModulus2D_nonneg (f : ℝ × ℝ → ℝ) (r : ℝ) : 0 ≤ secondModulus2D f r := by
  rw [secondModulus2D_def]; apply sSup_nonneg_of_forall_nonneg
  rintro x (hx | ⟨q, _, rfl⟩); · rw [Set.mem_singleton_iff.mp hx]
  · exact abs_nonneg _

theorem completeModulus2D_bddAbove {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) (δ : ℝ) :
    BddAbove ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |f q.1 - f q.2|) ''
      {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ quadrantI ∧ q.2 ∈ quadrantI ∧
        Real.sqrt ((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2) ≤ δ}) := by
  refine ⟨2 * supNormI f, ?_⟩; rintro _ ⟨q, ⟨hq1, hq2, _⟩, rfl⟩
  linarith [abs_le_supNormI hf.bounded hq1, abs_le_supNormI hf.bounded hq2,
    abs_sub (f q.1) (f q.2)]

theorem partialModulusX_bddAbove {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) (δ : ℝ) :
    BddAbove ((fun q : (ℝ × ℝ) × ℝ ↦ |f (q.1.1, q.2) - f (q.1.2, q.2)|) ''
      {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1 ∧ 0 ≤ q.1.2 ∧ 0 ≤ q.2 ∧ |q.1.1 - q.1.2| ≤ δ}) := by
  refine ⟨2 * supNormI f, ?_⟩; rintro _ ⟨q, ⟨hx1, hx2, hy, _⟩, rfl⟩
  linarith [abs_le_supNormI hf.bounded (mk_mem_quadrantI hx1 hy),
    abs_le_supNormI hf.bounded (mk_mem_quadrantI hx2 hy),
    abs_sub (f (q.1.1, q.2)) (f (q.1.2, q.2))]

theorem partialModulusY_bddAbove {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) (δ : ℝ) :
    BddAbove ((fun q : ℝ × (ℝ × ℝ) ↦ |f (q.1, q.2.1) - f (q.1, q.2.2)|) ''
      {q : ℝ × (ℝ × ℝ) | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ |q.2.1 - q.2.2| ≤ δ}) := by
  refine ⟨2 * supNormI f, ?_⟩; rintro _ ⟨q, ⟨hx, hy1, hy2, _⟩, rfl⟩
  linarith [abs_le_supNormI hf.bounded (mk_mem_quadrantI hx hy1),
    abs_le_supNormI hf.bounded (mk_mem_quadrantI hx hy2),
    abs_sub (f (q.1, q.2.1)) (f (q.1, q.2.2))]

private lemma secondModulus2D_mem_le_four_mul_supNormI {f : ℝ × ℝ → ℝ}
    (hf : IsBoundedUniformContinuous f) (r : ℝ) {x : ℝ}
    (hx : x ∈ ({0} ∪ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |f (q.1.1 + 2 * q.2.1, q.1.2 + 2 * q.2.2) -
        2 * f (q.1.1 + q.2.1, q.1.2 + q.2.2) + f q.1|) ''
      (quadrantI ×ˢ (Set.Icc 0 r ×ˢ Set.Icc 0 r)))) :
    x ≤ 4 * supNormI f := by
  rcases hx with hx | ⟨q, ⟨hq1, ⟨hh1, _⟩, ⟨hh2, _⟩⟩, rfl⟩
  · rw [Set.mem_singleton_iff.mp hx]; linarith [supNormI_nonneg f]
  · obtain ⟨hx0, hy0⟩ := mem_quadrantI.mp hq1
    have h1 := abs_le_supNormI hf.bounded
      (mk_mem_quadrantI (x := q.1.1 + 2 * q.2.1) (y := q.1.2 + 2 * q.2.2)
        (by linarith) (by linarith))
    have h2 := abs_le_supNormI hf.bounded
      (mk_mem_quadrantI (x := q.1.1 + q.2.1) (y := q.1.2 + q.2.2) (by linarith) (by linarith))
    have h3 := abs_le_supNormI hf.bounded hq1
    have h4 := abs_add_le (f (q.1.1 + 2 * q.2.1, q.1.2 + 2 * q.2.2) -
      2 * f (q.1.1 + q.2.1, q.1.2 + q.2.2)) (f q.1)
    have h5 := abs_sub (f (q.1.1 + 2 * q.2.1, q.1.2 + 2 * q.2.2))
      (2 * f (q.1.1 + q.2.1, q.1.2 + q.2.2))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h5; linarith

theorem secondModulus2D_bddAbove {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) (r : ℝ) :
    BddAbove ({0} ∪ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |f (q.1.1 + 2 * q.2.1, q.1.2 + 2 * q.2.2) -
        2 * f (q.1.1 + q.2.1, q.1.2 + q.2.2) + f q.1|) ''
      (quadrantI ×ˢ (Set.Icc 0 r ×ˢ Set.Icc 0 r))) :=
  ⟨4 * supNormI f, fun _ hx ↦ secondModulus2D_mem_le_four_mul_supNormI hf r hx⟩

theorem completeModulus2D_le_two_mul_supNormI {f : ℝ × ℝ → ℝ}
    (hf : IsBoundedUniformContinuous f) (δ : ℝ) :
    completeModulus2D f δ ≤ 2 * supNormI f := by
  rw [completeModulus2D_def]
  by_cases hne : ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |f q.1 - f q.2|) ''
      {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ quadrantI ∧ q.2 ∈ quadrantI ∧
        Real.sqrt ((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2) ≤ δ}).Nonempty
  · apply csSup_le hne; rintro _ ⟨q, ⟨hq1, hq2, _⟩, rfl⟩
    linarith [abs_le_supNormI hf.bounded hq1, abs_le_supNormI hf.bounded hq2,
      abs_sub (f q.1) (f q.2)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; linarith [supNormI_nonneg f]

theorem secondModulus2D_le_four_mul_supNormI {f : ℝ × ℝ → ℝ}
    (hf : IsBoundedUniformContinuous f) (r : ℝ) :
    secondModulus2D f r ≤ 4 * supNormI f := by
  rw [secondModulus2D_def]
  exact csSup_le ⟨0, Or.inl rfl⟩ (fun _ hx ↦ secondModulus2D_mem_le_four_mul_supNormI hf r hx)

theorem abs_sub_le_completeModulus2D {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f)
    {u v x y δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ : Real.sqrt ((u - x) ^ 2 + (v - y) ^ 2) ≤ δ) :
    |f (u, v) - f (x, y)| ≤ completeModulus2D f δ := by
  rw [completeModulus2D_def]
  exact le_csSup (completeModulus2D_bddAbove hf δ)
    ⟨((u, v), (x, y)), ⟨mk_mem_quadrantI hu hv, mk_mem_quadrantI hx hy, hδ⟩, rfl⟩

theorem abs_sub_le_completeModulus2D_dist {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f)
    {u v x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |f (u, v) - f (x, y)| ≤ completeModulus2D f (Real.sqrt ((u - x) ^ 2 + (v - y) ^ 2)) :=
  abs_sub_le_completeModulus2D hf hu hv hx hy le_rfl

theorem abs_sub_le_partialModulusX {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f)
    {x₁ x₂ y δ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy : 0 ≤ y) (hδ : |x₁ - x₂| ≤ δ) :
    |f (x₁, y) - f (x₂, y)| ≤ partialModulusX f δ := by
  rw [partialModulusX_def]
  exact le_csSup (partialModulusX_bddAbove hf δ) ⟨((x₁, x₂), y), ⟨hx₁, hx₂, hy, hδ⟩, rfl⟩

theorem abs_sub_le_partialModulusY {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f)
    {x y₁ y₂ δ : ℝ} (hx : 0 ≤ x) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hδ : |y₁ - y₂| ≤ δ) :
    |f (x, y₁) - f (x, y₂)| ≤ partialModulusY f δ := by
  rw [partialModulusY_def]
  exact le_csSup (partialModulusY_bddAbove hf δ) ⟨(x, (y₁, y₂)), ⟨hx, hy₁, hy₂, hδ⟩, rfl⟩

theorem abs_secondDiff_le_secondModulus2D {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f)
    {x y h₁ h₂ r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh₁ : 0 ≤ h₁) (hh₁r : h₁ ≤ r) (hh₂ : 0 ≤ h₂) (hh₂r : h₂ ≤ r) :
    |f (x + 2 * h₁, y + 2 * h₂) - 2 * f (x + h₁, y + h₂) + f (x, y)| ≤ secondModulus2D f r := by
  rw [secondModulus2D_def]
  exact le_csSup (secondModulus2D_bddAbove hf r)
    (Or.inr ⟨((x, y), (h₁, h₂)), ⟨mk_mem_quadrantI hx hy, ⟨hh₁, hh₁r⟩, ⟨hh₂, hh₂r⟩⟩, rfl⟩)

theorem completeModulus2D_mono {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    completeModulus2D f δ₁ ≤ completeModulus2D f δ₂ := by
  rw [completeModulus2D_def, completeModulus2D_def]
  apply csSup_le_csSup (completeModulus2D_bddAbove hf δ₂)
  · refine ⟨0, ((0, 0), (0, 0)), ⟨zero_mem_quadrantI, zero_mem_quadrantI, ?_⟩, by simp⟩
    simpa using hδ₁
  · exact Set.image_mono (fun _ ⟨hq1, hq2, hqδ⟩ ↦ ⟨hq1, hq2, le_trans hqδ hδ⟩)

theorem secondModulus2D_mono {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    secondModulus2D f r₁ ≤ secondModulus2D f r₂ := by
  rw [secondModulus2D_def, secondModulus2D_def]
  apply csSup_le_csSup (secondModulus2D_bddAbove hf r₂) ⟨0, Or.inl rfl⟩
  apply Set.union_subset_union_right; apply Set.image_mono
  rintro ⟨p, h⟩ ⟨hp, ⟨hh10, hh1⟩, ⟨hh20, hh2⟩⟩
  exact ⟨hp, ⟨hh10, le_trans hh1 hr⟩, ⟨hh20, le_trans hh2 hr⟩⟩

private lemma dist_prod_le_sqrt_sq_add_sq (p q : ℝ × ℝ) :
    dist p q ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [Prod.dist_eq, max_le_iff]
  constructor <;> rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs] <;>
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)])

theorem tendsto_completeModulus2D_zero {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) :
    Tendsto (completeModulus2D f) (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hucη⟩ :=
    Metric.uniformContinuousOn_iff.mp hf.uniformContinuousOn (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη, fun δ hδ0 hδ ↦ ?_⟩
  rw [Set.mem_Ici] at hδ; rw [Real.dist_eq, sub_zero] at hδ0 ⊢
  rw [abs_of_nonneg (completeModulus2D_nonneg f δ)]; rw [abs_of_nonneg hδ] at hδ0
  have hle : completeModulus2D f δ ≤ ε / 2 := by
    rw [completeModulus2D_def]; apply csSup_le
    · refine ⟨0, ((0, 0), (0, 0)), ⟨zero_mem_quadrantI, zero_mem_quadrantI, ?_⟩, by simp⟩
      simpa using hδ
    · rintro _ ⟨q, ⟨hq1, hq2, hqδ⟩, rfl⟩
      exact le_of_lt (hucη q.1 hq1 q.2 hq2
        (lt_of_le_of_lt (le_trans (dist_prod_le_sqrt_sq_add_sq q.1 q.2) hqδ) hδ0))
  linarith

theorem tendsto_partialModulusX_zero {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) :
    Tendsto (partialModulusX f) (𝓝[≥] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_completeModulus2D_zero hf) (Eventually.of_forall (partialModulusX_nonneg f))
  rw [eventually_nhdsWithin_iff]; refine Eventually.of_forall (fun δ hδ ↦ ?_)
  rw [Set.mem_Ici] at hδ; rw [partialModulusX_def]; apply csSup_le
  · refine ⟨0, ((0, 0), 0), ⟨le_rfl, le_rfl, le_rfl, ?_⟩, by simp⟩; simpa using hδ
  · rintro _ ⟨q, ⟨hx1, hx2, hy, hqδ⟩, rfl⟩
    exact abs_sub_le_completeModulus2D hf hx1 hy hx2 hy (by simpa [Real.sqrt_sq_eq_abs] using hqδ)

theorem tendsto_partialModulusY_zero {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) :
    Tendsto (partialModulusY f) (𝓝[≥] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_completeModulus2D_zero hf) (Eventually.of_forall (partialModulusY_nonneg f))
  rw [eventually_nhdsWithin_iff]; refine Eventually.of_forall (fun δ hδ ↦ ?_)
  rw [Set.mem_Ici] at hδ; rw [partialModulusY_def]; apply csSup_le
  · refine ⟨0, (0, (0, 0)), ⟨le_rfl, le_rfl, le_rfl, ?_⟩, by simp⟩; simpa using hδ
  · rintro _ ⟨q, ⟨hx, hy1, hy2, hqδ⟩, rfl⟩
    exact abs_sub_le_completeModulus2D hf hx hy1 hx hy2 (by simpa [Real.sqrt_sq_eq_abs] using hqδ)

theorem tendsto_secondModulus2D_zero {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) :
    Tendsto (secondModulus2D f) (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hucη⟩ :=
    Metric.uniformContinuousOn_iff.mp hf.uniformContinuousOn (ε / 3) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η / 2, half_pos hη, fun r hr0 hr ↦ ?_⟩
  rw [Set.mem_Ici] at hr; rw [Real.dist_eq, sub_zero] at hr0 ⊢
  rw [abs_of_nonneg (secondModulus2D_nonneg f r)]; rw [abs_of_nonneg hr] at hr0
  have hle : secondModulus2D f r ≤ 2 * (ε / 3) := by
    rw [secondModulus2D_def]; apply csSup_le ⟨0, Or.inl rfl⟩
    rintro x (hx | ⟨⟨⟨x₀, y₀⟩, ⟨h₁, h₂⟩⟩, ⟨hp0, ⟨hh10, hh1r⟩, ⟨hh20, hh2r⟩⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx]; linarith
    · obtain ⟨hx0, hy0⟩ := mem_quadrantI.mp hp0
      have hd1 : dist (x₀ + 2 * h₁, y₀ + 2 * h₂) (x₀ + h₁, y₀ + h₂) < η := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
          show x₀ + 2 * h₁ - (x₀ + h₁) = h₁ by ring, show y₀ + 2 * h₂ - (y₀ + h₂) = h₂ by ring,
          abs_of_nonneg hh10, abs_of_nonneg hh20]
        exact ⟨by linarith, by linarith⟩
      have hd2 : dist (x₀ + h₁, y₀ + h₂) (x₀, y₀) < η := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
          add_sub_cancel_left, add_sub_cancel_left, abs_of_nonneg hh10, abs_of_nonneg hh20]
        exact ⟨by linarith, by linarith⟩
      have hb1 := hucη (x₀ + 2 * h₁, y₀ + 2 * h₂) (mk_mem_quadrantI (by linarith) (by linarith))
        (x₀ + h₁, y₀ + h₂) (mk_mem_quadrantI (by linarith) (by linarith)) hd1
      have hb2 := hucη (x₀ + h₁, y₀ + h₂) (mk_mem_quadrantI (by linarith) (by linarith))
        (x₀, y₀) hp0 hd2
      rw [Real.dist_eq] at hb1 hb2
      have htri := abs_add_le (f (x₀ + 2 * h₁, y₀ + 2 * h₂) - f (x₀ + h₁, y₀ + h₂))
        (f (x₀, y₀) - f (x₀ + h₁, y₀ + h₂))
      rw [show (f (x₀ + 2 * h₁, y₀ + 2 * h₂) - f (x₀ + h₁, y₀ + h₂)) +
          (f (x₀, y₀) - f (x₀ + h₁, y₀ + h₂)) =
          f (x₀ + 2 * h₁, y₀ + 2 * h₂) - 2 * f (x₀ + h₁, y₀ + h₂) + f (x₀, y₀) by ring,
        abs_sub_comm (f (x₀, y₀))] at htri
      linarith
  linarith

/-! ## Section 2: Fundamental Theorem of Calculus on $[0,\infty)$ and 1D/2D Taylor Identities -/

lemma uIcc_subset_Ici_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.uIcc a b ⊆ Set.Ici 0 := by
  intro u hu; rw [Set.mem_uIcc] at hu; rw [Set.mem_Ici]
  rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

lemma mem_Icc_of_mem_uIoc {s u : ℝ} (hs : 0 ≤ s) (hu : u ∈ Set.uIoc 0 s) :
    0 ≤ u ∧ u ≤ s := by
  have h := Set.uIoc_subset_uIcc hu; rwa [Set.uIcc_of_le hs] at h

private lemma hasDerivWithinAt_partialDerivX {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableWithinAt ℝ (fun u ↦ f (u, (x, y).2)) (Set.Ici 0) (x, y).1) :
    HasDerivWithinAt (fun u ↦ f (u, y)) (partialDerivX f (x, y)) (Set.Ici 0) x := by
  rw [partialDerivX_def]; exact h.hasDerivWithinAt

private lemma hasDerivWithinAt_partialDerivY {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableWithinAt ℝ (fun v ↦ f ((x, y).1, v)) (Set.Ici 0) (x, y).2) :
    HasDerivWithinAt (fun v ↦ f (x, v)) (partialDerivY f (x, y)) (Set.Ici 0) y := by
  rw [partialDerivY_def]; exact h.hasDerivWithinAt

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici {ϕ ϕ' : ℝ → ℝ}
    (hϕ : ContinuousOn ϕ (Set.Ici 0)) (hϕ' : ContinuousOn ϕ' (Set.Ici 0))
    (hderiv : ∀ u ≥ 0, HasDerivWithinAt ϕ (ϕ' u) (Set.Ici 0) u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ u in a..b, ϕ' u) = ϕ b - ϕ a := by
  have hsub := uIcc_subset_Ici_zero ha hb
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hϕ.mono hsub)
  · intro u hu; have hu0 : 0 ≤ u := by linarith [le_min ha hb, hu.1]
    exact (hderiv u hu0).mono (fun w hw ↦ le_trans hu0 (le_of_lt hw))
  · exact (hϕ'.mono hsub).intervalIntegrable

private lemma taylor1D_integral_Ici {ϕ ϕ' ϕ'' : ℝ → ℝ}
    (hϕ : ContinuousOn ϕ (Set.Ici 0)) (hϕ' : ContinuousOn ϕ' (Set.Ici 0))
    (hϕ'' : ContinuousOn ϕ'' (Set.Ici 0))
    (hderiv1 : ∀ u ≥ 0, HasDerivWithinAt ϕ (ϕ' u) (Set.Ici 0) u)
    (hderiv2 : ∀ u ≥ 0, HasDerivWithinAt ϕ' (ϕ'' u) (Set.Ici 0) u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ϕ b - ϕ a = ϕ' a * (b - a) + ∫ α in a..b, (b - α) * ϕ'' α := by
  let Φ : ℝ → ℝ := fun α ↦ ϕ α + (b - α) * ϕ' α
  have hΦ : ContinuousOn Φ (Set.Ici 0) :=
    hϕ.add ((continuousOn_const.sub continuousOn_id).mul hϕ')
  have hΦ' : ContinuousOn (fun α ↦ (b - α) * ϕ'' α) (Set.Ici 0) :=
    (continuousOn_const.sub continuousOn_id).mul hϕ''
  have hΦderiv : ∀ α ≥ 0, HasDerivWithinAt Φ ((b - α) * ϕ'' α) (Set.Ici 0) α := by
    intro α hα
    have hd2 : HasDerivWithinAt (fun t ↦ b - t) (0 - 1) (Set.Ici 0) α :=
      (hasDerivWithinAt_const α (Set.Ici 0) b).sub (hasDerivWithinAt_id α (Set.Ici 0))
    convert (hderiv1 α hα).add (hd2.mul (hderiv2 α hα)) using 1; ring
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici hΦ hΦ' hΦderiv ha hb
  dsimp [Φ] at hint; linarith

/-- One-dimensional Taylor formula with integral remainder along the $x$-coordinate for
$g \in C_B^2(I)$. -/
theorem taylor1D_x_of_isCB2 {g : ℝ × ℝ → ℝ} (hg : IsCB2 g) {u x y : ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g (u, y) - g (x, y) =
      partialDerivX g (x, y) * (u - x) + ∫ α in x..u, (u - α) * partialDerivXX g (α, y) := by
  have hmap : ContinuousOn (fun α : ℝ ↦ (α, y)) (Set.Ici 0) :=
    continuousOn_id.prodMk continuousOn_const
  exact taylor1D_integral_Ici
    (hg.toIsBoundedUniformContinuous.continuousOn.comp hmap (fun _ hα ↦ mk_mem_quadrantI hα hy))
    (hg.cb_x.continuousOn.comp hmap (fun _ hα ↦ mk_mem_quadrantI hα hy))
    (hg.cb_xx.continuousOn.comp hmap (fun _ hα ↦ mk_mem_quadrantI hα hy))
    (fun α hα ↦ hasDerivWithinAt_partialDerivX (hg.diffX (α, y) (mk_mem_quadrantI hα hy)))
    (fun α hα ↦ by
      rw [partialDerivXX_def]
      exact hasDerivWithinAt_partialDerivX (hg.diffXX (α, y) (mk_mem_quadrantI hα hy))) hx hu

/-- One-dimensional Taylor formula with integral remainder along the $y$-coordinate for
$g \in C_B^2(I)$. -/
theorem taylor1D_y_of_isCB2 {g : ℝ × ℝ → ℝ} (hg : IsCB2 g) {u v y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    g (u, v) - g (u, y) =
      partialDerivY g (u, y) * (v - y) + ∫ β in y..v, (v - β) * partialDerivYY g (u, β) := by
  have hmap : ContinuousOn (fun β : ℝ ↦ (u, β)) (Set.Ici 0) :=
    continuousOn_const.prodMk continuousOn_id
  exact taylor1D_integral_Ici
    (hg.toIsBoundedUniformContinuous.continuousOn.comp hmap (fun _ hβ ↦ mk_mem_quadrantI hu hβ))
    (hg.cb_y.continuousOn.comp hmap (fun _ hβ ↦ mk_mem_quadrantI hu hβ))
    (hg.cb_yy.continuousOn.comp hmap (fun _ hβ ↦ mk_mem_quadrantI hu hβ))
    (fun β hβ ↦ hasDerivWithinAt_partialDerivY (hg.diffY (u, β) (mk_mem_quadrantI hu hβ)))
    (fun β hβ ↦ by
      rw [partialDerivYY_def]
      exact hasDerivWithinAt_partialDerivY (hg.diffYY (u, β) (mk_mem_quadrantI hu hβ))) hy hv

/-- Two-dimensional axis-aligned Taylor integral decomposition for $g \in C_B^2(I)$
(equation (4.3), `main.tex` lines 286--288). -/
theorem taylor2D_split_of_isCB2 {g : ℝ × ℝ → ℝ} (hg : IsCB2 g) {u v x y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g (u, v) - g (x, y) =
      partialDerivX g (x, y) * (u - x) + (∫ α in x..u, (u - α) * partialDerivXX g (α, y)) +
        partialDerivY g (u, y) * (v - y) + (∫ β in y..v, (v - β) * partialDerivYY g (u, β)) := by
  linarith [taylor1D_x_of_isCB2 hg hu hx hy, taylor1D_y_of_isCB2 hg hu hv hy]

private lemma abs_integral_sub_mul_le {ψ : ℝ → ℝ} {M a b : ℝ}
    (h : ∀ α ∈ Set.uIcc a b, |ψ α| ≤ M) :
    |∫ α in a..b, (b - α) * ψ α| ≤ (b - a) ^ 2 * M := by
  have hbound : ∀ α ∈ Set.uIoc a b, ‖(b - α) * ψ α‖ ≤ |b - a| * M := by
    intro α hα; have hαIcc := Set.uIoc_subset_uIcc hα
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul _ (h α hαIcc) (abs_nonneg _) (abs_nonneg _)
    rw [Set.mem_uIcc] at hαIcc
    rcases hαIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hint
  calc |∫ α in a..b, (b - α) * ψ α|
    _ ≤ |b - a| * M * |b - a| := hint
    _ = (b - a) ^ 2 * M := by rw [← sq_abs]; ring

/-- Quadratic upper bound for the $x$-direction Taylor remainder integral of $g \in C_B^2(I)$
(`main.tex` lines 301--307). -/
theorem abs_integral_taylor1D_x_le {g : ℝ × ℝ → ℝ} (hg : IsCB2 g) {u x y : ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |∫ α in x..u, (u - α) * partialDerivXX g (α, y)| ≤
      (u - x) ^ 2 * supNormI (partialDerivXX g) :=
  abs_integral_sub_mul_le (fun _ hα ↦
    abs_le_supNormI hg.cb_xx.bounded (mk_mem_quadrantI (uIcc_subset_Ici_zero hx hu hα) hy))

/-- Quadratic upper bound for the $y$-direction Taylor remainder integral of $g \in C_B^2(I)$
(`main.tex` lines 303--309). -/
theorem abs_integral_taylor1D_y_le {g : ℝ × ℝ → ℝ} (hg : IsCB2 g) {u v y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    |∫ β in y..v, (v - β) * partialDerivYY g (u, β)| ≤
      (v - y) ^ 2 * supNormI (partialDerivYY g) :=
  abs_integral_sub_mul_le (fun _ hβ ↦
    abs_le_supNormI hg.cb_yy.bounded (mk_mem_quadrantI hu (uIcc_subset_Ici_zero hy hv hβ)))

/-! ## Section 3: First-Order Decomposition and Weighted Bounds for $C_{\gamma_1,\gamma_2}^1(I)$ -/

/-- First-order line-integral decomposition for $f \in C_{\gamma_1,\gamma_2}^1(I)$
(equation (4.5), `main.tex` line 358). -/
theorem sub_eq_integral_partialDeriv_of_isWeightedC1 {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC1 γ₁ γ₂ f) {t z x y : ℝ}
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f (t, z) - f (x, y) =
      (∫ u in x..t, partialDerivX f (u, z)) + (∫ v in y..z, partialDerivY f (x, v)) := by
  have hx_map : ContinuousOn (fun u : ℝ ↦ (u, z)) (Set.Ici 0) :=
    continuousOn_id.prodMk continuousOn_const
  have hy_map : ContinuousOn (fun v : ℝ ↦ (x, v)) (Set.Ici 0) :=
    continuousOn_const.prodMk continuousOn_id
  have hx_int := integral_eq_sub_of_hasDerivWithinAt_Ici
    (hf.toIsWeightedContinuous.continuousOn.comp hx_map (fun _ hu ↦ mk_mem_quadrantI hu hz))
    (hf.weighted_x.continuousOn.comp hx_map (fun _ hu ↦ mk_mem_quadrantI hu hz))
    (fun u hu ↦ hasDerivWithinAt_partialDerivX (hf.diffX (u, z) (mk_mem_quadrantI hu hz))) hx ht
  have hy_int := integral_eq_sub_of_hasDerivWithinAt_Ici
    (hf.toIsWeightedContinuous.continuousOn.comp hy_map (fun _ hv ↦ mk_mem_quadrantI hx hv))
    (hf.weighted_y.continuousOn.comp hy_map (fun _ hv ↦ mk_mem_quadrantI hx hv))
    (fun v hv ↦ hasDerivWithinAt_partialDerivY (hf.diffY (x, v) (mk_mem_quadrantI hx hv))) hy hz
  dsimp [Function.comp] at hx_int hy_int; linarith

private lemma inv_weight1D_le_add_of_mem_uIcc (γ : ℕ) {a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ∈ Set.uIcc a b) :
    (weight1D γ u)⁻¹ ≤ (weight1D γ b)⁻¹ + (weight1D γ a)⁻¹ := by
  rw [inv_weight1D, inv_weight1D, inv_weight1D]
  have hu0 : 0 ≤ u := uIcc_subset_Ici_zero ha hb hu
  rw [Set.mem_uIcc] at hu
  rcases hu with ⟨_, hub⟩ | ⟨_, hua⟩
  · linarith [pow_le_pow_left₀ hu0 hub γ, pow_nonneg ha γ]
  · linarith [pow_le_pow_left₀ hu0 hua γ, pow_nonneg hb γ]

/-- Weighted integral estimate along the $x$-coordinate for $f \in C_{\gamma_1,\gamma_2}^1(I)$
(`main.tex` lines 363--367). -/
theorem abs_integral_partialDerivX_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC1 γ₁ γ₂ f) {t z x : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hx : 0 ≤ x) :
    |∫ u in x..t, partialDerivX f (u, z)| ≤
      weightedNorm γ₁ γ₂ (partialDerivX f) *
        ((weight2D γ₁ γ₂ t z)⁻¹ + (weight2D γ₁ γ₂ x z)⁻¹) * |t - x| := by
  rw [← Real.norm_eq_abs]; apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu; have huIcc := Set.uIoc_subset_uIcc hu
  have hu0 : 0 ≤ u := uIcc_subset_Ici_zero hx ht huIcc
  rw [Real.norm_eq_abs]
  have h1 := abs_le_weightedNorm_div_weight2D hf.weighted_x.bounded hu0 hz
  rw [div_eq_mul_inv] at h1; apply le_trans h1
  apply mul_le_mul_of_nonneg_left _ (weightedNorm_nonneg γ₁ γ₂ (partialDerivX f))
  simp only [weight2D_def, mul_inv]
  have h2 := inv_weight1D_le_add_of_mem_uIcc γ₁ hx ht huIcc
  have h3 : 0 ≤ (weight1D γ₂ z)⁻¹ := by rw [inv_weight1D]; linarith [pow_nonneg hz γ₂]
  nlinarith

/-- Weighted integral estimate along the $y$-coordinate for $f \in C_{\gamma_1,\gamma_2}^1(I)$
(`main.tex` lines 370--373). -/
theorem abs_integral_partialDerivY_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC1 γ₁ γ₂ f) {z x y : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |∫ v in y..z, partialDerivY f (x, v)| ≤
      weightedNorm γ₁ γ₂ (partialDerivY f) *
        ((weight2D γ₁ γ₂ x z)⁻¹ + (weight2D γ₁ γ₂ x y)⁻¹) * |z - y| := by
  rw [← Real.norm_eq_abs]; apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv; have hvIcc := Set.uIoc_subset_uIcc hv
  have hv0 : 0 ≤ v := uIcc_subset_Ici_zero hy hz hvIcc
  rw [Real.norm_eq_abs]
  have h1 := abs_le_weightedNorm_div_weight2D hf.weighted_y.bounded hx hv0
  rw [div_eq_mul_inv] at h1; apply le_trans h1
  apply mul_le_mul_of_nonneg_left _ (weightedNorm_nonneg γ₁ γ₂ (partialDerivY f))
  simp only [weight2D_def, mul_inv]
  have h2 := inv_weight1D_le_add_of_mem_uIcc γ₂ hy hz hvIcc
  have h3 : 0 ≤ (weight1D γ₁ x)⁻¹ := by rw [inv_weight1D]; linarith [pow_nonneg hx γ₁]
  nlinarith

/-! ## Section 4: Directional Moving Averages on $I = [0,\infty)^2$ -/

/-- Coordinate swap $(x, y) \mapsto (y, x)$ composed with a bivariate function. -/
@[expose] def swap2D (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ϕ (p.2, p.1)
theorem swap2D_def (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : swap2D ϕ p = ϕ (p.2, p.1) := rfl
/-- Directional moving average along the first coordinate of step size $s$. -/
@[expose] noncomputable def avgX (s : ℝ) (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  s⁻¹ * ∫ u in (0 : ℝ)..s, ϕ (p.1 + u, p.2)
theorem avgX_def (s : ℝ) (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    avgX s ϕ p = s⁻¹ * ∫ u in (0 : ℝ)..s, ϕ (p.1 + u, p.2) := rfl
/-- Directional moving average along the second coordinate of step size $t$. -/
@[expose] noncomputable def avgY (t : ℝ) (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  t⁻¹ * ∫ v in (0 : ℝ)..t, ϕ (p.1, p.2 + v)
theorem avgY_def (t : ℝ) (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    avgY t ϕ p = t⁻¹ * ∫ v in (0 : ℝ)..t, ϕ (p.1, p.2 + v) := rfl
/-- Extension of a function on $I = [0, \infty)^2$ to $\mathbb{R}^2$ by clamping negative
coordinates to $0$. -/
@[expose] def clamp2D (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ϕ (max p.1 0, max p.2 0)
theorem clamp2D_def (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    clamp2D ϕ p = ϕ (max p.1 0, max p.2 0) := rfl

lemma clamp2D_eq_of_nonneg (ϕ : ℝ × ℝ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    clamp2D ϕ (x, y) = ϕ (x, y) := by dsimp [clamp2D]; rw [max_eq_left hx, max_eq_left hy]

lemma continuous_clamp2D {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI) :
    Continuous (clamp2D ϕ) :=
  hϕ.comp_continuous
    ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
    (fun p ↦ mk_mem_quadrantI (le_max_right p.1 0) (le_max_right p.2 0))

private lemma continuousOn_swap2D {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI) :
    ContinuousOn (swap2D ϕ) quadrantI :=
  hϕ.comp (continuousOn_snd.prodMk continuousOn_fst)
    (fun _ hp ↦ mk_mem_quadrantI (mem_quadrantI.mp hp).2 (mem_quadrantI.mp hp).1)

lemma intervalIntegrable_shiftX {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    (s x y : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntervalIntegrable (fun u ↦ ϕ (x + u, y)) volume 0 s := by
  have hcont : Continuous (fun u ↦ clamp2D ϕ (x + u, y)) :=
    (continuous_clamp2D hϕ).comp ((continuous_const.add continuous_id).prodMk continuous_const)
  apply (hcont.intervalIntegrable 0 s).congr
  intro u hu; have hu0 := (mem_Icc_of_mem_uIoc hs hu).1
  exact clamp2D_eq_of_nonneg ϕ (by linarith) hy

private lemma intervalIntegrable_shiftY {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntervalIntegrable (fun v ↦ ϕ (x, y + v)) volume 0 t :=
  intervalIntegrable_shiftX (continuousOn_swap2D hϕ) t y x ht hy hx

lemma avgX_eq_clamp2D (ϕ : ℝ × ℝ → ℝ) {s x y : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    avgX s ϕ (x, y) = s⁻¹ * ∫ u in (0 : ℝ)..s, clamp2D ϕ (x + u, y) := by
  dsimp [avgX]; congr 1; apply intervalIntegral.integral_congr; intro u hu; dsimp
  have hu0 : 0 ≤ u := uIcc_subset_Ici_zero le_rfl hs hu
  rw [clamp2D_eq_of_nonneg ϕ (by linarith) hy]

private lemma avgY_eq_clamp2D (ϕ : ℝ × ℝ → ℝ) {t x y : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    avgY t ϕ (x, y) = t⁻¹ * ∫ v in (0 : ℝ)..t, clamp2D ϕ (x, y + v) := by
  dsimp [avgY]; congr 1; apply intervalIntegral.integral_congr; intro v hv; dsimp
  have hv0 : 0 ≤ v := uIcc_subset_Ici_zero le_rfl ht hv
  rw [clamp2D_eq_of_nonneg ϕ hx (by linarith)]

lemma continuous_avgX_of_continuous {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ) (s : ℝ) :
    Continuous (avgX s ψ) := by
  apply continuous_const.mul
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦ ψ (p.1 + u, p.2)
  have hF : Continuous F.uncurry :=
    hψ.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 s

lemma continuous_avgY_of_continuous {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    Continuous (avgY t ψ) := by
  apply continuous_const.mul
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p v ↦ ψ (p.1, p.2 + v)
  have hF : Continuous F.uncurry :=
    hψ.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 t

private lemma continuousOn_avgX {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    {s : ℝ} (hs : 0 ≤ s) : ContinuousOn (avgX s ϕ) quadrantI :=
  (continuous_avgX_of_continuous (continuous_clamp2D hϕ) s).continuousOn.congr
    (fun _ hp ↦ avgX_eq_clamp2D ϕ hs (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2)

private lemma continuousOn_avgY {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (avgY t ϕ) quadrantI :=
  continuousOn_swap2D (continuousOn_avgX (continuousOn_swap2D hϕ) ht)

lemma avgX_avgY_comm_of_continuous {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ)
    (s t : ℝ) (p : ℝ × ℝ) : avgX s (avgY t ψ) p = avgY t (avgX s ψ) p := by
  dsimp [avgX, avgY]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_assoc,
    ← mul_assoc, mul_comm s⁻¹ t⁻¹]
  congr 1
  let G : ℝ → ℝ → ℝ := fun u v ↦ ψ (p.1 + u, p.2 + v)
  have hGcont : Continuous G.uncurry :=
    hψ.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
  have hGint : IntegrableOn G.uncurry (Set.uIoc 0 s ×ˢ Set.uIoc 0 t) :=
    (hGcont.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap hGint

private lemma avgX_avgY_comm {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    {s t x y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    avgX s (avgY t ϕ) (x, y) = avgY t (avgX s ϕ) (x, y) := by
  have h1 : avgX s (avgY t ϕ) (x, y) = avgX s (avgY t (clamp2D ϕ)) (x, y) := by
    dsimp [avgX]; congr 1; apply intervalIntegral.integral_congr; intro u hu
    have hu0 : 0 ≤ u := uIcc_subset_Ici_zero le_rfl hs hu
    exact avgY_eq_clamp2D ϕ ht (by linarith) hy
  have h2 : avgY t (avgX s ϕ) (x, y) = avgY t (avgX s (clamp2D ϕ)) (x, y) := by
    dsimp [avgY]; congr 1; apply intervalIntegral.integral_congr; intro v hv
    have hv0 : 0 ≤ v := uIcc_subset_Ici_zero le_rfl ht hv
    exact avgX_eq_clamp2D ϕ hs hx (by linarith)
  rw [h1, h2, avgX_avgY_comm_of_continuous (continuous_clamp2D hϕ)]

private lemma integral_shift_eq_sub_primitive {ψ : ℝ → ℝ} (hψ : Continuous ψ) (s u : ℝ) :
    (∫ t in (0 : ℝ)..s, ψ (u + t)) = (∫ w in (0 : ℝ)..u + s, ψ w) - ∫ w in (0 : ℝ)..u, ψ w := by
  have hcomp : (∫ t in (0 : ℝ)..s, ψ (u + t)) = ∫ w in u..u + s, ψ w := by
    have := intervalIntegral.integral_comp_add_right ψ u (a := 0) (b := s); simp [add_comm]
  rw [hcomp]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hψ.intervalIntegrable (μ := volume) 0 u) (hψ.intervalIntegrable (μ := volume) u (u + s))]

lemma hasDerivWithinAt_avgX_add {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    {s a x y : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun u ↦ avgX s ϕ (u + a, y))
      (s⁻¹ * (ϕ (x + a + s, y) - ϕ (x + a, y))) (Set.Ici 0) x := by
  let ψ : ℝ → ℝ := fun w ↦ clamp2D ϕ (w, y)
  have hψ : Continuous ψ := (continuous_clamp2D hϕ).comp (continuous_id.prodMk continuous_const)
  let F : ℝ → ℝ := fun w ↦ ∫ t in (0 : ℝ)..w, ψ t
  have hF_deriv : ∀ w : ℝ, HasDerivAt F (ψ w) w :=
    fun w ↦ (hψ.integral_hasStrictDerivAt 0 w).hasDerivAt
  have hd1 := (hF_deriv (x + (a + s))).comp x ((hasDerivAt_id x).add_const (a + s))
  have hd2 := (hF_deriv (x + a)).comp x ((hasDerivAt_id x).add_const a)
  have h1 := ((hd1.sub hd2).const_mul s⁻¹).hasDerivWithinAt (s := Set.Ici 0)
  dsimp [ψ] at h1
  rw [mul_one, mul_one, ← add_assoc x a s,
    clamp2D_eq_of_nonneg ϕ (by linarith) hy, clamp2D_eq_of_nonneg ϕ (by linarith) hy] at h1
  apply h1.congr
  · intro u hu; rw [Set.mem_Ici] at hu
    rw [avgX_eq_clamp2D ϕ (le_of_lt hs) (by linarith) hy,
      integral_shift_eq_sub_primitive hψ s (u + a), add_assoc]
  · rw [avgX_eq_clamp2D ϕ (le_of_lt hs) (by linarith) hy,
      integral_shift_eq_sub_primitive hψ s (x + a), add_assoc]

lemma hasDerivWithinAt_avgX {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun u ↦ avgX s ϕ (u, y)) (s⁻¹ * (ϕ (x + s, y) - ϕ (x, y))) (Set.Ici 0) x := by
  simpa using hasDerivWithinAt_avgX_add hϕ hs le_rfl hx hy

lemma partialDerivX_avgX {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    partialDerivX (avgX s ϕ) (x, y) = s⁻¹ * (ϕ (x + s, y) - ϕ (x, y)) := by
  rw [partialDerivX_def]
  exact (hasDerivWithinAt_avgX hϕ hs hx hy).derivWithin (uniqueDiffOn_Ici 0 x hx)

private lemma hasDerivWithinAt_avgY {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ quadrantI)
    {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun v ↦ avgY t ϕ (x, v)) (t⁻¹ * (ϕ (x, y + t) - ϕ (x, y))) (Set.Ici 0) y :=
  hasDerivWithinAt_avgX (continuousOn_swap2D hϕ) ht hy hx

/-! ## Section 5: Bivariate Steklov Averages and the Weighted Modulus of Continuity -/

private lemma one_add_pow_le_two_pow_mul_one_add_pow (γ : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (1 + a) ^ γ ≤ 2 ^ γ * (1 + a ^ γ) := by
  induction γ with
  | zero => norm_num
  | succ γ ih =>
    have haux : a + a ^ γ ≤ 1 + a ^ (γ + 1) := by
      have hdiff : 1 + a ^ (γ + 1) - (a + a ^ γ) = (a - 1) * (a ^ γ - 1) := by
        rw [pow_succ']; ring
      have hnonneg : 0 ≤ (a - 1) * (a ^ γ - 1) := by
        rcases le_total a 1 with hle | hge
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
            (by linarith [pow_le_one₀ (n := γ) ha hle])
        · exact mul_nonneg (by linarith) (by linarith [one_le_pow₀ hge (n := γ)])
      linarith
    calc (1 + a) ^ (γ + 1)
      _ = (1 + a) * (1 + a) ^ γ := by rw [pow_succ']
      _ ≤ (1 + a) * (2 ^ γ * (1 + a ^ γ)) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = 2 ^ γ * (1 + a ^ (γ + 1) + (a + a ^ γ)) := by rw [pow_succ']; ring
      _ ≤ 2 ^ γ * (1 + a ^ (γ + 1) + (1 + a ^ (γ + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 ^ (γ + 1) * (1 + a ^ (γ + 1)) := by rw [pow_succ']; ring

private lemma const_add_pow_le (γ : ℕ) {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    (c + x) ^ γ ≤ (2 * c) ^ γ * (1 + x ^ γ) := by
  calc (c + x) ^ γ
    _ ≤ (c * (1 + x)) ^ γ := pow_le_pow_left₀ (by linarith) (by nlinarith) γ
    _ = c ^ γ * (1 + x) ^ γ := mul_pow c (1 + x) γ
    _ ≤ c ^ γ * (2 ^ γ * (1 + x ^ γ)) :=
        mul_le_mul_of_nonneg_left
          (one_add_pow_le_two_pow_mul_one_add_pow γ hx) (pow_nonneg (by linarith) γ)
    _ = (2 * c) ^ γ * (1 + x ^ γ) := by rw [mul_pow]; ring

private lemma weight1D_div_weight1D_add_le (γ : ℕ) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    weight1D γ x / weight1D γ (x + u) ≤ 2 * (2 * (1 + u)) ^ γ := by
  rw [weight1D_def, weight1D_def, inv_div_inv]
  have hpos : 0 < 1 + x ^ γ := by linarith [pow_nonneg hx γ]
  rw [div_le_iff₀ hpos]
  have h1 : (x + u) ^ γ ≤ (1 + u + x) ^ γ := pow_le_pow_left₀ (by linarith) (by linarith) γ
  have h2 := const_add_pow_le γ (c := 1 + u) (by linarith) hx
  have h3 : 1 ≤ (2 * (1 + u)) ^ γ * (1 + x ^ γ) := by
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * (1 + u)) (n := γ), pow_nonneg hx γ]
  linarith

private lemma pow_sub_pow_le (γ : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ γ - a ^ γ ≤ (γ : ℝ) * (1 + b) ^ γ * (b - a) := by
  induction γ with
  | zero => simp
  | succ γ ih =>
    have hb0 : 0 ≤ b := le_trans ha hab
    have hdiff : 0 ≤ b ^ γ - a ^ γ := sub_nonneg.mpr (pow_le_pow_left₀ ha hab γ)
    have ha_pow : a ^ γ ≤ (1 + b) ^ (γ + 1) := by
      calc a ^ γ
        _ ≤ (1 + b) ^ γ := pow_le_pow_left₀ ha (by linarith) γ
        _ ≤ (1 + b) ^ (γ + 1) := by
            rw [pow_succ']; nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + b) γ]
    calc b ^ (γ + 1) - a ^ (γ + 1)
      _ = b * (b ^ γ - a ^ γ) + a ^ γ * (b - a) := by simp [pow_succ']; ring
      _ ≤ (1 + b) * ((γ : ℝ) * (1 + b) ^ γ * (b - a)) + (1 + b) ^ (γ + 1) * (b - a) := by
          apply add_le_add
          · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hdiff)
              (mul_le_mul_of_nonneg_left ih (by linarith))
          · exact mul_le_mul_of_nonneg_right ha_pow (by linarith)
      _ = ((γ + 1 : ℕ) : ℝ) * (1 + b) ^ (γ + 1) * (b - a) := by push_cast; rw [pow_succ']; ring

private lemma abs_add_pow_sub_add_pow_le (γ : ℕ) {x₁ x₂ u s : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hu0 : 0 ≤ u) (hus : u ≤ s) (hdist : |x₁ - x₂| ≤ 1) :
    |(x₁ + u) ^ γ - (x₂ + u) ^ γ| ≤
      (γ : ℝ) * (2 * (2 + s)) ^ γ * (1 + x₁ ^ γ) * |x₁ - x₂| := by
  have hs0 : 0 ≤ s := le_trans hu0 hus
  have hmax : max (x₁ + u) (x₂ + u) ≤ 1 + s + x₁ := by
    rw [max_le_iff]; have := (abs_le.mp hdist).1; exact ⟨by linarith, by linarith⟩
  have hmax0 : 0 ≤ 1 + max (x₁ + u) (x₂ + u) := by
    have : 0 ≤ x₁ + u := by linarith
    linarith [le_max_left (x₁ + u) (x₂ + u)]
  have hpow_max : (1 + max (x₁ + u) (x₂ + u)) ^ γ ≤ (2 * (2 + s)) ^ γ * (1 + x₁ ^ γ) := by
    calc (1 + max (x₁ + u) (x₂ + u)) ^ γ
      _ ≤ (2 + s + x₁) ^ γ := pow_le_pow_left₀ hmax0 (by linarith) γ
      _ ≤ (2 * (2 + s)) ^ γ * (1 + x₁ ^ γ) := const_add_pow_le γ (by linarith) hx₁
  rcases le_total x₁ x₂ with hle | hle
  · have h1 := pow_sub_pow_le γ (a := x₁ + u) (b := x₂ + u) (by linarith) (by linarith)
    have hnonneg : 0 ≤ (x₂ + u) ^ γ - (x₁ + u) ^ γ :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) γ)
    rw [abs_sub_comm, abs_of_nonneg hnonneg, abs_sub_comm x₁ x₂,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    calc (x₂ + u) ^ γ - (x₁ + u) ^ γ
      _ ≤ (γ : ℝ) * (1 + (x₂ + u)) ^ γ * (x₂ - x₁) := by convert h1 using 2; ring
      _ ≤ (γ : ℝ) * (1 + max (x₁ + u) (x₂ + u)) ^ γ * (x₂ - x₁) := by
          gcongr; exact le_max_right _ _
      _ ≤ (γ : ℝ) * ((2 * (2 + s)) ^ γ * (1 + x₁ ^ γ)) * (x₂ - x₁) := by gcongr
      _ = (γ : ℝ) * (2 * (2 + s)) ^ γ * (1 + x₁ ^ γ) * (x₂ - x₁) := by ring
  · have h1 := pow_sub_pow_le γ (a := x₂ + u) (b := x₁ + u) (by linarith) (by linarith)
    have hnonneg : 0 ≤ (x₁ + u) ^ γ - (x₂ + u) ^ γ :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) γ)
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hle)]
    calc (x₁ + u) ^ γ - (x₂ + u) ^ γ
      _ ≤ (γ : ℝ) * (1 + (x₁ + u)) ^ γ * (x₁ - x₂) := by convert h1 using 2; ring
      _ ≤ (γ : ℝ) * (1 + max (x₁ + u) (x₂ + u)) ^ γ * (x₁ - x₂) := by
          gcongr; exact le_max_left _ _
      _ ≤ (γ : ℝ) * ((2 * (2 + s)) ^ γ * (1 + x₁ ^ γ)) * (x₁ - x₂) := by gcongr
      _ = (γ : ℝ) * (2 * (2 + s)) ^ γ * (1 + x₁ ^ γ) * (x₁ - x₂) := by ring

lemma abs_weight1D_div_sub_one_le (γ : ℕ) {x u : ℝ}
    (hx : 0 ≤ x) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |weight1D γ x / weight1D γ (x + u) - 1| ≤ (γ : ℝ) * 4 ^ γ * u := by
  rw [weight1D_def, weight1D_def, inv_div_inv]
  have hpos : 0 < 1 + x ^ γ := by linarith [pow_nonneg hx γ]
  have h1 : (1 + (x + u) ^ γ) / (1 + x ^ γ) - 1 = ((x + u) ^ γ - x ^ γ) / (1 + x ^ γ) := by
    rw [div_sub_one (ne_of_gt hpos)]; ring
  rw [h1, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have h2 := abs_add_pow_sub_add_pow_le γ (x₁ := x) (x₂ := x + u) (u := 0) (s := 0)
    hx (by linarith) le_rfl le_rfl
    (by rw [show x - (x + u) = -u by ring, abs_neg, abs_of_nonneg hu0]; exact hu1)
  rw [add_zero, add_zero, abs_sub_comm (x ^ γ) ((x + u) ^ γ),
    abs_sub_comm x (x + u), add_sub_cancel_left, abs_of_nonneg hu0] at h2
  calc |(x + u) ^ γ - x ^ γ|
    _ ≤ (γ : ℝ) * (2 * (2 + 0)) ^ γ * (1 + x ^ γ) * u := h2
    _ = (γ : ℝ) * 4 ^ γ * u * (1 + x ^ γ) := by ring

private lemma abs_weight1D_div_sub_weight1D_div_le (γ : ℕ) {x₁ x₂ u s : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hu0 : 0 ≤ u) (hus : u ≤ s) (hdist : |x₁ - x₂| ≤ 1) :
    |weight1D γ x₁ / weight1D γ (x₁ + u) - weight1D γ x₂ / weight1D γ (x₂ + u)| ≤
      3 * (γ : ℝ) * (8 * (2 + s)) ^ γ * |x₁ - x₂| := by
  have hs0 : 0 ≤ s := le_trans hu0 hus
  have hpos1 : 0 < 1 + x₁ ^ γ := by linarith [pow_nonneg hx₁ γ]
  have hpos2 : 0 < 1 + x₂ ^ γ := by linarith [pow_nonneg hx₂ γ]
  have hid : weight1D γ x₁ / weight1D γ (x₁ + u) - weight1D γ x₂ / weight1D γ (x₂ + u) =
      ((x₁ + u) ^ γ - (x₂ + u) ^ γ) / (1 + x₁ ^ γ) +
        (weight1D γ x₂ / weight1D γ (x₂ + u)) * ((x₂ ^ γ - x₁ ^ γ) / (1 + x₁ ^ γ)) := by
    rw [weight1D_def, weight1D_def, weight1D_def, weight1D_def, inv_div_inv, inv_div_inv]
    have hne1 : 1 + x₁ ^ γ ≠ 0 := ne_of_gt hpos1
    have hne2 : 1 + x₂ ^ γ ≠ 0 := ne_of_gt hpos2
    field_simp; ring
  rw [hid]
  have hb1 : |((x₁ + u) ^ γ - (x₂ + u) ^ γ) / (1 + x₁ ^ γ)| ≤
      (γ : ℝ) * (2 * (2 + s)) ^ γ * |x₁ - x₂| := by
    rw [abs_div, abs_of_pos hpos1, div_le_iff₀ hpos1]
    linarith [abs_add_pow_sub_add_pow_le γ hx₁ hx₂ hu0 hus hdist]
  have hb2 : |((x₂ ^ γ - x₁ ^ γ) / (1 + x₁ ^ γ))| ≤
      (γ : ℝ) * (2 * (2 + 0)) ^ γ * |x₁ - x₂| := by
    rw [abs_div, abs_of_pos hpos1, abs_sub_comm (x₂ ^ γ), div_le_iff₀ hpos1]
    have h := abs_add_pow_sub_add_pow_le γ (u := 0) (s := 0) hx₁ hx₂ le_rfl le_rfl hdist
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hratio_pos : 0 ≤ weight1D γ x₂ / weight1D γ (x₂ + u) :=
    div_nonneg (weight1D_nonneg γ hx₂) (weight1D_nonneg γ (by linarith))
  have hratio_le : weight1D γ x₂ / weight1D γ (x₂ + u) ≤ 2 * (2 * (1 + s)) ^ γ :=
    le_trans (weight1D_div_weight1D_add_le γ hx₂ hu0) (by gcongr)
  have hpow1 : (2 * (2 + s)) ^ γ ≤ (8 * (2 + s)) ^ γ :=
    pow_le_pow_left₀ (by positivity) (by linarith) γ
  have hpow2 : (2 * (1 + s)) ^ γ * (2 * (2 + 0)) ^ γ ≤ (8 * (2 + s)) ^ γ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) γ
  calc |((x₁ + u) ^ γ - (x₂ + u) ^ γ) / (1 + x₁ ^ γ) +
        (weight1D γ x₂ / weight1D γ (x₂ + u)) * ((x₂ ^ γ - x₁ ^ γ) / (1 + x₁ ^ γ))|
    _ ≤ |((x₁ + u) ^ γ - (x₂ + u) ^ γ) / (1 + x₁ ^ γ)| +
        |weight1D γ x₂ / weight1D γ (x₂ + u)| * |((x₂ ^ γ - x₁ ^ γ) / (1 + x₁ ^ γ))| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (γ : ℝ) * (2 * (2 + s)) ^ γ * |x₁ - x₂| +
        (2 * (2 * (1 + s)) ^ γ) * ((γ : ℝ) * (2 * (2 + 0)) ^ γ * |x₁ - x₂|) := by
        rw [abs_of_nonneg hratio_pos]
        exact add_le_add hb1 (mul_le_mul hratio_le hb2 (abs_nonneg _) (by positivity))
    _ = (γ : ℝ) * |x₁ - x₂| *
        ((2 * (2 + s)) ^ γ + 2 * ((2 * (1 + s)) ^ γ * (2 * (2 + 0)) ^ γ)) := by ring
    _ ≤ (γ : ℝ) * |x₁ - x₂| * ((8 * (2 + s)) ^ γ + 2 * (8 * (2 + s)) ^ γ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 3 * (γ : ℝ) * (8 * (2 + s)) ^ γ * |x₁ - x₂| := by ring

theorem weightedModulus_nonneg (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) (t s : ℝ) :
    0 ≤ weightedModulus γ₁ γ₂ f t s := by
  rw [weightedModulus_def]; apply sSup_nonneg_of_forall_nonneg
  rintro _ ⟨q, _, rfl⟩; exact weightedNorm_nonneg γ₁ γ₂ _

private lemma abs_apply_add_mul_weight2D_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |f (x + u, y + v)| * weight2D γ₁ γ₂ x y ≤
      weightedNorm γ₁ γ₂ f * (4 * (2 * (1 + u)) ^ γ₁ * (2 * (1 + v)) ^ γ₂) := by
  have hxu : 0 ≤ x + u := by linarith
  have hyv : 0 ≤ y + v := by linarith
  have hw1 : 0 ≤ weight1D γ₁ (x + u) := weight1D_nonneg γ₁ hxu
  have h1 := mul_weight2D_le_weightedNorm hf.bounded (x := x + u) (y := y + v) hxu hyv
  have hwx := (div_le_iff₀ (weight1D_pos γ₁ hxu)).mp (weight1D_div_weight1D_add_le γ₁ hx hu)
  have hwy := (div_le_iff₀ (weight1D_pos γ₂ hyv)).mp (weight1D_div_weight1D_add_le γ₂ hy hv)
  have h2 : weight2D γ₁ γ₂ x y ≤
      (4 * (2 * (1 + u)) ^ γ₁ * (2 * (1 + v)) ^ γ₂) * weight2D γ₁ γ₂ (x + u) (y + v) := by
    rw [weight2D_def, weight2D_def]
    calc weight1D γ₁ x * weight1D γ₂ y
      _ ≤ (2 * (2 * (1 + u)) ^ γ₁ * weight1D γ₁ (x + u)) *
          (2 * (2 * (1 + v)) ^ γ₂ * weight1D γ₂ (y + v)) :=
          mul_le_mul hwx hwy (weight1D_nonneg γ₂ hy) (by positivity)
      _ = (4 * (2 * (1 + u)) ^ γ₁ * (2 * (1 + v)) ^ γ₂) *
          (weight1D γ₁ (x + u) * weight1D γ₂ (y + v)) := by ring
  calc |f (x + u, y + v)| * weight2D γ₁ γ₂ x y
    _ ≤ |f (x + u, y + v)| *
        ((4 * (2 * (1 + u)) ^ γ₁ * (2 * (1 + v)) ^ γ₂) * weight2D γ₁ γ₂ (x + u) (y + v)) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = (|f (x + u, y + v)| * weight2D γ₁ γ₂ (x + u) (y + v)) *
        (4 * (2 * (1 + u)) ^ γ₁ * (2 * (1 + v)) ^ γ₂) := by ring
    _ ≤ weightedNorm γ₁ γ₂ f * (4 * (2 * (1 + u)) ^ γ₁ * (2 * (1 + v)) ^ γ₂) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma finiteDiff2D_weighted_bddAbove {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {u v t s : ℝ}
    (hu0 : 0 ≤ u) (hut : u ≤ t) (hv0 : 0 ≤ v) (hvs : v ≤ s) :
    ∀ p ∈ quadrantI, |finiteDiff2D f u v p| * weight2D γ₁ γ₂ p.1 p.2 ≤
      weightedNorm γ₁ γ₂ f * (4 * (2 * (1 + t)) ^ γ₁ * (2 * (1 + s)) ^ γ₂ + 1) := by
  intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  have ht0 : 0 ≤ t := le_trans hu0 hut; have hs0 : 0 ≤ s := le_trans hv0 hvs
  rw [finiteDiff2D_def]
  have h1 := abs_apply_add_mul_weight2D_le hf hx hy hu0 hv0
  have h2 := mul_weight2D_le_weightedNorm hf.bounded hx hy
  have htri : |f (p.1 + u, p.2 + v) - f p| * weight2D γ₁ γ₂ p.1 p.2 ≤
      |f (p.1 + u, p.2 + v)| * weight2D γ₁ γ₂ p.1 p.2 + |f p| * weight2D γ₁ γ₂ p.1 p.2 := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (weight2D_nonneg γ₁ γ₂ hx hy)
  have hmono : 4 * (2 * (1 + u)) ^ γ₁ * (2 * (1 + v)) ^ γ₂ ≤
      4 * (2 * (1 + t)) ^ γ₁ * (2 * (1 + s)) ^ γ₂ := by gcongr
  have h3 := le_trans h1 (mul_le_mul_of_nonneg_left hmono (weightedNorm_nonneg γ₁ γ₂ f))
  linarith

private lemma weightedNorm_finiteDiff2D_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {u v t s : ℝ}
    (hu0 : 0 ≤ u) (hut : u ≤ t) (hv0 : 0 ≤ v) (hvs : v ≤ s) :
    weightedNorm γ₁ γ₂ (finiteDiff2D f u v) ≤
      weightedNorm γ₁ γ₂ f * (4 * (2 * (1 + t)) ^ γ₁ * (2 * (1 + s)) ^ γ₂ + 1) := by
  rw [weightedNorm_def]; apply csSup_le (quadrantI_nonempty.image _)
  rintro _ ⟨p, hp, rfl⟩; exact finiteDiff2D_weighted_bddAbove hf hu0 hut hv0 hvs p hp

theorem weightedModulus_bddAbove {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) (t s : ℝ) :
    BddAbove ((fun q : ℝ × ℝ ↦ weightedNorm γ₁ γ₂ (finiteDiff2D f q.1 q.2)) ''
      (Set.Ioo 0 t ×ˢ Set.Ioo 0 s)) := by
  refine ⟨weightedNorm γ₁ γ₂ f * (4 * (2 * (1 + t)) ^ γ₁ * (2 * (1 + s)) ^ γ₂ + 1), ?_⟩
  rintro _ ⟨q, ⟨⟨hu0, hut⟩, ⟨hv0, hvs⟩⟩, rfl⟩
  exact weightedNorm_finiteDiff2D_le hf (le_of_lt hu0) (le_of_lt hut) (le_of_lt hv0) (le_of_lt hvs)

/-- Pointwise weighted forward-difference bound for $f \in C_{\gamma_1,\gamma_2}(I)$ and shifts
$u \in [0, h], v \in [0, \delta]$ (`main.tex` lines 125--128 and 444--452). -/
theorem abs_finiteDiff2D_mul_weight2D_le_weightedModulus {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ u v x y : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hu0 : 0 ≤ u) (huh : u ≤ h) (hv0 : 0 ≤ v) (hvδ : v ≤ δ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |finiteDiff2D f u v (x, y)| * weight2D γ₁ γ₂ x y ≤ weightedModulus γ₁ γ₂ f h δ := by
  let uθ : ℝ → ℝ := fun θ ↦ (1 - θ) * u + θ * (h / 2)
  let vθ : ℝ → ℝ := fun θ ↦ (1 - θ) * v + θ * (δ / 2)
  have hu_lim : Tendsto uθ (𝓝 0) (𝓝 u) := by
    have h1 : Continuous uθ := by continuity
    simpa [uθ] using h1.tendsto 0
  have hv_lim : Tendsto vθ (𝓝 0) (𝓝 v) := by
    have h1 : Continuous vθ := by continuity
    simpa [vθ] using h1.tendsto 0
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)
  have hp_lim : Tendsto (fun θ : ℝ ↦ (x + uθ θ, y + vθ θ)) (𝓝[>] 0)
      (𝓝[quadrantI] (x + u, y + v)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((tendsto_const_nhds.add hu_lim).prodMk_nhds
      (tendsto_const_nhds.add hv_lim)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hIoo_mem] with θ ⟨hθ0, hθ1⟩
    exact mk_mem_quadrantI (by dsimp [uθ]; nlinarith) (by dsimp [vθ]; nlinarith)
  have hf_lim : Tendsto (fun θ : ℝ ↦ f (x + uθ θ, y + vθ θ)) (𝓝[>] 0) (𝓝 (f (x + u, y + v))) :=
    (hf.continuousOn (x + u, y + v) (mk_mem_quadrantI (by linarith) (by linarith))).tendsto.comp
      hp_lim
  have hlim : Tendsto (fun θ : ℝ ↦ |finiteDiff2D f (uθ θ) (vθ θ) (x, y)| * weight2D γ₁ γ₂ x y)
      (𝓝[>] 0) (𝓝 (|finiteDiff2D f u v (x, y)| * weight2D γ₁ γ₂ x y)) := by
    simp only [finiteDiff2D_apply]
    exact ((hf_lim.sub tendsto_const_nhds).abs).mul tendsto_const_nhds
  apply le_of_tendsto hlim
  filter_upwards [hIoo_mem] with θ ⟨hθ0, hθ1⟩
  have hu_mem : uθ θ ∈ Set.Ioo 0 h := ⟨by dsimp [uθ]; nlinarith, by dsimp [uθ]; nlinarith⟩
  have hv_mem : vθ θ ∈ Set.Ioo 0 δ := ⟨by dsimp [vθ]; nlinarith, by dsimp [vθ]; nlinarith⟩
  have h1 : |finiteDiff2D f (uθ θ) (vθ θ) (x, y)| * weight2D γ₁ γ₂ x y ≤
      weightedNorm γ₁ γ₂ (finiteDiff2D f (uθ θ) (vθ θ)) := by
    rw [weightedNorm_def]; apply le_csSup
    · refine ⟨weightedNorm γ₁ γ₂ f * (4 * (2 * (1 + h)) ^ γ₁ * (2 * (1 + δ)) ^ γ₂ + 1), ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact finiteDiff2D_weighted_bddAbove hf
        (le_of_lt hu_mem.1) (le_of_lt hu_mem.2) (le_of_lt hv_mem.1) (le_of_lt hv_mem.2) p hp
    · exact Set.mem_image_of_mem _ (mk_mem_quadrantI hx hy)
  rw [weightedModulus_def]
  exact le_trans h1
    (le_csSup (weightedModulus_bddAbove hf h δ) ⟨(uθ θ, vθ θ), ⟨hu_mem, hv_mem⟩, rfl⟩)

private lemma steklovAverage2D_eq_avgX_avgY (f : ℝ × ℝ → ℝ) (h δ : ℝ) (p : ℝ × ℝ) :
    steklovAverage2D f h δ p = avgX h (avgY δ f) p := by
  rw [steklovAverage2D_def]; dsimp [avgX, avgY]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv]

/-- Integral representation of $f_{h,\delta}(x,y) - f(x,y)$ in terms of forward differences
(`main.tex` line 437). -/
theorem steklovAverage2D_sub {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ x y : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    steklovAverage2D f h δ (x, y) - f (x, y) =
      (h * δ)⁻¹ * ∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..δ, finiteDiff2D f u v (x, y) := by
  have hinner : ∀ u ∈ Set.uIcc 0 h,
      (∫ v in (0 : ℝ)..δ, finiteDiff2D f u v (x, y)) =
        (∫ v in (0 : ℝ)..δ, f (x + u, y + v)) - δ * f (x, y) := by
    intro u hu; have hu0 : 0 ≤ u := uIcc_subset_Ici_zero le_rfl (le_of_lt hh) hu
    have hint1 :=
      intervalIntegrable_shiftY hf.continuousOn δ (x + u) y (le_of_lt hδ) (by linarith) hy
    simp only [finiteDiff2D_apply]
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have houter_congr :
      (∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..δ, finiteDiff2D f u v (x, y)) =
        ∫ u in (0 : ℝ)..h, ((∫ v in (0 : ℝ)..δ, f (x + u, y + v)) - δ * f (x, y)) :=
    intervalIntegral.integral_congr hinner
  have hint_outer :
      IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..δ, f (x + u, y + v)) volume 0 h := by
    have havg := intervalIntegrable_shiftX
      (continuousOn_avgY hf.continuousOn (le_of_lt hδ)) h x y (le_of_lt hh) hx hy
    apply (havg.const_mul δ).congr
    intro u _; dsimp [avgY]; rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ), one_mul]
  rw [houter_congr, intervalIntegral.integral_sub hint_outer intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← steklovAverage2D_apply]
  have hne : h * δ ≠ 0 := mul_ne_zero (ne_of_gt hh) (ne_of_gt hδ)
  have hcancel : (h * δ)⁻¹ * (h * (δ * f (x, y))) = f (x, y) := by
    rw [← mul_assoc (h : ℝ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hcancel]

/-- Exact formula for $\frac{\partial}{\partial x} f_{h,\delta}(x,y)$ in terms of forward
differences (`main.tex` lines 438--439). -/
theorem partialDerivX_steklovAverage2D {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ x y : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    partialDerivX (steklovAverage2D f h δ) (x, y) =
      (h * δ)⁻¹ * ∫ v in (0 : ℝ)..δ, (finiteDiff2D f h v (x, y) - finiteDiff2D f 0 v (x, y)) := by
  have heq : steklovAverage2D f h δ = avgX h (avgY δ f) := by
    ext p; exact steklovAverage2D_eq_avgX_avgY f h δ p
  rw [heq, partialDerivX_avgX (continuousOn_avgY hf.continuousOn (le_of_lt hδ)) hh hx hy]
  dsimp [avgY]
  have hint1 := intervalIntegrable_shiftY hf.continuousOn δ (x + h) y (le_of_lt hδ) (by linarith) hy
  have hint2 := intervalIntegrable_shiftY hf.continuousOn δ x y (le_of_lt hδ) hx hy
  have hsub : (∫ v in (0 : ℝ)..δ, f (x + h, y + v)) - (∫ v in (0 : ℝ)..δ, f (x, y + v)) =
      ∫ v in (0 : ℝ)..δ, (finiteDiff2D f h v (x, y) - finiteDiff2D f 0 v (x, y)) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr (fun _ _ ↦ by simp [finiteDiff2D_apply])
  rw [← mul_sub, ← mul_assoc, ← mul_inv, hsub]

/-- Exact formula for $\frac{\partial}{\partial y} f_{h,\delta}(x,y)$ in terms of forward
differences (`main.tex` lines 440--441). -/
theorem partialDerivY_steklovAverage2D {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ x y : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    partialDerivY (steklovAverage2D f h δ) (x, y) =
      (h * δ)⁻¹ * ∫ u in (0 : ℝ)..h, (finiteDiff2D f u δ (x, y) - finiteDiff2D f u 0 (x, y)) := by
  have hd : HasDerivWithinAt (fun v ↦ steklovAverage2D f h δ (x, v))
      (δ⁻¹ * (avgX h f (x, y + δ) - avgX h f (x, y))) (Set.Ici 0) y := by
    apply (hasDerivWithinAt_avgY (continuousOn_avgX hf.continuousOn (le_of_lt hh)) hδ hx hy).congr
    · intro v hv
      rw [steklovAverage2D_eq_avgX_avgY,
        avgX_avgY_comm hf.continuousOn (le_of_lt hh) (le_of_lt hδ) hx hv]
    · rw [steklovAverage2D_eq_avgX_avgY,
        avgX_avgY_comm hf.continuousOn (le_of_lt hh) (le_of_lt hδ) hx hy]
  rw [partialDerivY_def]
  change derivWithin (fun v ↦ steklovAverage2D f h δ (x, v)) (Set.Ici 0) y = _
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 y hy)]; dsimp [avgX]
  have hint1 := intervalIntegrable_shiftX hf.continuousOn h x (y + δ) (le_of_lt hh) hx (by linarith)
  have hint2 := intervalIntegrable_shiftX hf.continuousOn h x y (le_of_lt hh) hx hy
  have hsub : (∫ u in (0 : ℝ)..h, f (x + u, y + δ)) - (∫ u in (0 : ℝ)..h, f (x + u, y)) =
      ∫ u in (0 : ℝ)..h, (finiteDiff2D f u δ (x, y) - finiteDiff2D f u 0 (x, y)) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr (fun _ _ ↦ by simp [finiteDiff2D_apply])
  rw [← mul_sub, ← mul_assoc, mul_comm δ⁻¹ h⁻¹, ← mul_inv, hsub]

/-- Equation (4.13) (`\label{m3}`, `main.tex` line 445):
$\|f_{h,\delta} - f\|_{\gamma_1,\gamma_2} \le \omega(f, C_{\gamma_1,\gamma_2}; h, \delta)$. -/
theorem weightedNorm_steklovAverage2D_sub_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    weightedNorm γ₁ γ₂ (fun p ↦ steklovAverage2D f h δ p - f p) ≤
      weightedModulus γ₁ γ₂ f h δ := by
  rw [weightedNorm_def]; apply csSup_le (quadrantI_nonempty.image _)
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩; dsimp only; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  have hwpos : 0 < weight2D γ₁ γ₂ x y := weight2D_pos γ₁ γ₂ hx hy
  rw [← le_div_iff₀ hwpos, steklovAverage2D_sub hf hh hδ hx hy, abs_mul,
    abs_of_pos (inv_pos.mpr (mul_pos hh hδ))]
  have hinner : ∀ u ∈ Set.uIoc 0 h,
      ‖∫ v in (0 : ℝ)..δ, finiteDiff2D f u v (x, y)‖ ≤
        (weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y) * |δ - 0| := by
    intro u hu; obtain ⟨hu0, huh⟩ := mem_Icc_of_mem_uIoc (le_of_lt hh) hu
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv; obtain ⟨hv0, hvδ⟩ := mem_Icc_of_mem_uIoc (le_of_lt hδ) hv
    rw [Real.norm_eq_abs, le_div_iff₀ hwpos]
    exact abs_finiteDiff2D_mul_weight2D_le_weightedModulus hf hh hδ hu0 huh hv0 hvδ hx hy
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const hinner
  rw [Real.norm_eq_abs, sub_zero, sub_zero, abs_of_pos hh, abs_of_pos hδ] at houter
  calc (h * δ)⁻¹ * |∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..δ, finiteDiff2D f u v (x, y)|
    _ ≤ (h * δ)⁻¹ * ((weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y) * δ * h) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = (weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y) * ((h * δ)⁻¹ * (h * δ)) := by ring
    _ = weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y := by
        rw [inv_mul_cancel₀ (mul_ne_zero (ne_of_gt hh) (ne_of_gt hδ)), mul_one]

/-- Symmetric form of equation (4.13) (`\label{m3}`, `main.tex` line 461):
$\|f - f_{h,\delta}\|_{\gamma_1,\gamma_2} \le \omega(f, C_{\gamma_1,\gamma_2}; h, \delta)$. -/
theorem weightedNorm_sub_steklovAverage2D_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    weightedNorm γ₁ γ₂ (fun p ↦ f p - steklovAverage2D f h δ p) ≤
      weightedModulus γ₁ γ₂ f h δ := by
  have heq : (fun p : ℝ × ℝ ↦ |f p - steklovAverage2D f h δ p| * weight2D γ₁ γ₂ p.1 p.2) =
      (fun p : ℝ × ℝ ↦ |steklovAverage2D f h δ p - f p| * weight2D γ₁ γ₂ p.1 p.2) := by
    ext p; rw [abs_sub_comm]
  rw [weightedNorm_def, heq, ← weightedNorm_def]
  exact weightedNorm_steklovAverage2D_sub_le hf hh hδ

/-- Equation (4.14) (`\label{m4}`, `main.tex` line 448):
$\|\frac{\partial f_{h,\delta}}{\partial x}\|_{\gamma_1,\gamma_2} \le
2 h^{-1} \omega(f, C_{\gamma_1,\gamma_2}; h, \delta)$. -/
theorem weightedNorm_partialDerivX_steklovAverage2D_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    weightedNorm γ₁ γ₂ (partialDerivX (steklovAverage2D f h δ)) ≤
      2 * h⁻¹ * weightedModulus γ₁ γ₂ f h δ := by
  rw [weightedNorm_def]; apply csSup_le (quadrantI_nonempty.image _)
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩; dsimp only; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  have hwpos : 0 < weight2D γ₁ γ₂ x y := weight2D_pos γ₁ γ₂ hx hy
  rw [← le_div_iff₀ hwpos, partialDerivX_steklovAverage2D hf hh hδ hx hy, abs_mul,
    abs_of_pos (inv_pos.mpr (mul_pos hh hδ))]
  have hbound : ∀ v ∈ Set.uIoc 0 δ,
      ‖finiteDiff2D f h v (x, y) - finiteDiff2D f 0 v (x, y)‖ ≤
        (2 * weightedModulus γ₁ γ₂ f h δ) / weight2D γ₁ γ₂ x y := by
    intro v hv; obtain ⟨hv0, hvδ⟩ := mem_Icc_of_mem_uIoc (le_of_lt hδ) hv
    rw [Real.norm_eq_abs, le_div_iff₀ hwpos]
    have h1 := abs_finiteDiff2D_mul_weight2D_le_weightedModulus hf hh hδ
      (le_of_lt hh) le_rfl hv0 hvδ hx hy
    have h2 := abs_finiteDiff2D_mul_weight2D_le_weightedModulus hf hh hδ
      le_rfl (le_of_lt hh) hv0 hvδ hx hy
    have htri := mul_le_mul_of_nonneg_right
      (abs_sub (finiteDiff2D f h v (x, y)) (finiteDiff2D f 0 v (x, y))) (le_of_lt hwpos)
    rw [add_mul] at htri; linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ] at hint
  calc (h * δ)⁻¹ * |∫ v in (0 : ℝ)..δ, (finiteDiff2D f h v (x, y) - finiteDiff2D f 0 v (x, y))|
    _ ≤ (h * δ)⁻¹ * ((2 * weightedModulus γ₁ γ₂ f h δ) / weight2D γ₁ γ₂ x y * δ) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (2 * h⁻¹ * weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y) * (δ⁻¹ * δ) := by
        rw [mul_inv]; ring
    _ = 2 * h⁻¹ * weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y := by
        rw [inv_mul_cancel₀ (ne_of_gt hδ), mul_one]

/-- Equation (4.15) (`\label{m5}`, `main.tex` line 451):
$\|\frac{\partial f_{h,\delta}}{\partial y}\|_{\gamma_1,\gamma_2} \le
2 \delta^{-1} \omega(f, C_{\gamma_1,\gamma_2}; h, \delta)$. -/
theorem weightedNorm_partialDerivY_steklovAverage2D_le {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    weightedNorm γ₁ γ₂ (partialDerivY (steklovAverage2D f h δ)) ≤
      2 * δ⁻¹ * weightedModulus γ₁ γ₂ f h δ := by
  rw [weightedNorm_def]; apply csSup_le (quadrantI_nonempty.image _)
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩; dsimp only; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  have hwpos : 0 < weight2D γ₁ γ₂ x y := weight2D_pos γ₁ γ₂ hx hy
  rw [← le_div_iff₀ hwpos, partialDerivY_steklovAverage2D hf hh hδ hx hy, abs_mul,
    abs_of_pos (inv_pos.mpr (mul_pos hh hδ))]
  have hbound : ∀ u ∈ Set.uIoc 0 h,
      ‖finiteDiff2D f u δ (x, y) - finiteDiff2D f u 0 (x, y)‖ ≤
        (2 * weightedModulus γ₁ γ₂ f h δ) / weight2D γ₁ γ₂ x y := by
    intro u hu; obtain ⟨hu0, huh⟩ := mem_Icc_of_mem_uIoc (le_of_lt hh) hu
    rw [Real.norm_eq_abs, le_div_iff₀ hwpos]
    have h1 := abs_finiteDiff2D_mul_weight2D_le_weightedModulus hf hh hδ
      hu0 huh (le_of_lt hδ) le_rfl hx hy
    have h2 := abs_finiteDiff2D_mul_weight2D_le_weightedModulus hf hh hδ
      hu0 huh le_rfl (le_of_lt hδ) hx hy
    have htri := mul_le_mul_of_nonneg_right
      (abs_sub (finiteDiff2D f u δ (x, y)) (finiteDiff2D f u 0 (x, y))) (le_of_lt hwpos)
    rw [add_mul] at htri; linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at hint
  calc (h * δ)⁻¹ * |∫ u in (0 : ℝ)..h, (finiteDiff2D f u δ (x, y) - finiteDiff2D f u 0 (x, y))|
    _ ≤ (h * δ)⁻¹ * ((2 * weightedModulus γ₁ γ₂ f h δ) / weight2D γ₁ γ₂ x y * h) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (2 * δ⁻¹ * weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y) * (h⁻¹ * h) := by
        rw [mul_inv]; ring
    _ = 2 * δ⁻¹ * weightedModulus γ₁ γ₂ f h δ / weight2D γ₁ γ₂ x y := by
        rw [inv_mul_cancel₀ (ne_of_gt hh), mul_one]

lemma isBounded_of_forall_le {g : ℝ × ℝ → ℝ} {M : ℝ}
    (h : ∀ p ∈ quadrantI, 0 ≤ g p ∧ g p ≤ M) :
    Bornology.IsBounded (g '' quadrantI) :=
  (Metric.isBounded_Icc 0 M).subset (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

private lemma exists_delta_weight2D_mul_shiftX {γ₁ γ₂ : ℕ} {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsWeightedContinuous γ₁ γ₂ ϕ) {s ε : ℝ} (hs0 : 0 ≤ s) (hε : 0 < ε) :
    ∃ η > 0, ∀ p ∈ quadrantI, ∀ q ∈ quadrantI, dist p q < η → ∀ u, 0 ≤ u → u ≤ s →
      |weight2D γ₁ γ₂ p.1 p.2 * ϕ (p.1 + u, p.2) -
        weight2D γ₁ γ₂ q.1 q.2 * ϕ (q.1 + u, q.2)| ≤ 2 * (ε / 3) := by
  have hMf : 0 ≤ weightedNorm γ₁ γ₂ ϕ := weightedNorm_nonneg γ₁ γ₂ ϕ
  let Mf := weightedNorm γ₁ γ₂ ϕ
  let Cx := 2 * (2 * (1 + s)) ^ γ₁
  let Lx := 3 * (γ₁ : ℝ) * (8 * (2 + s)) ^ γ₁
  let L := Lx * Mf + 1
  have hCx_pos : 0 < Cx := by positivity
  have hLx_nonneg : 0 ≤ Lx := by positivity
  have hL_pos : 0 < L := by positivity
  obtain ⟨η₁, hη₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hϕ.uniformContinuousOn
    (ε / (3 * Cx)) (div_pos hε (by positivity))
  refine ⟨min 1 (min η₁ (ε / (3 * L))),
    lt_min zero_lt_one (lt_min hη₁ (div_pos hε (by positivity))),
    fun p hp q hq hdist u hu0 hus ↦ ?_⟩
  have hd1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdη := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdε := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hpx, hpy⟩ := mem_quadrantI.mp hp; obtain ⟨hqx, hqy⟩ := mem_quadrantI.mp hq
  have hdx : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  let gp := weight2D γ₁ γ₂ (p.1 + u) p.2 * ϕ (p.1 + u, p.2)
  let gq := weight2D γ₁ γ₂ (q.1 + u) q.2 * ϕ (q.1 + u, q.2)
  let Rxp := weight1D γ₁ p.1 / weight1D γ₁ (p.1 + u)
  let Rxq := weight1D γ₁ q.1 / weight1D γ₁ (q.1 + u)
  have hgp_eq : weight2D γ₁ γ₂ p.1 p.2 * ϕ (p.1 + u, p.2) = Rxp * gp := by
    dsimp [Rxp, gp]; rw [weight2D_def, weight2D_def]
    have : weight1D γ₁ (p.1 + u) ≠ 0 := ne_of_gt (weight1D_pos γ₁ (by linarith))
    field_simp
  have hgq_eq : weight2D γ₁ γ₂ q.1 q.2 * ϕ (q.1 + u, q.2) = Rxq * gq := by
    dsimp [Rxq, gq]; rw [weight2D_def, weight2D_def]
    have : weight1D γ₁ (q.1 + u) ≠ 0 := ne_of_gt (weight1D_pos γ₁ (by linarith))
    field_simp
  rw [hgp_eq, hgq_eq, show Rxp * gp - Rxq * gq = (Rxp - Rxq) * gp + Rxq * (gp - gq) by ring]
  have hRx_diff : |Rxp - Rxq| ≤ Lx * dist p q :=
    le_trans (abs_weight1D_div_sub_weight1D_div_le γ₁ hpx hqx hu0 hus
      (le_trans hdx (le_of_lt hd1))) (mul_le_mul_of_nonneg_left hdx hLx_nonneg)
  have hRxq_le : Rxq ≤ Cx :=
    le_trans (weight1D_div_weight1D_add_le γ₁ hqx hu0) (by dsimp [Cx]; gcongr)
  have hRxq_nonneg : 0 ≤ Rxq :=
    div_nonneg (weight1D_nonneg γ₁ hqx) (weight1D_nonneg γ₁ (by linarith))
  have hgp_le : |gp| ≤ Mf := by
    dsimp [gp, Mf]
    rw [abs_mul, abs_of_pos (weight2D_pos γ₁ γ₂ (by linarith) hpy), mul_comm]
    exact mul_weight2D_le_weightedNorm hϕ.bounded (by linarith) hpy
  have hg_diff : |gp - gq| ≤ ε / (3 * Cx) := by
    have hd_shift : dist (p.1 + u, p.2) (q.1 + u, q.2) = dist p q := by
      simp [Prod.dist_eq, Real.dist_eq]
    have := huc (p.1 + u, p.2) (mk_mem_quadrantI (by linarith) hpy)
      (q.1 + u, q.2) (mk_mem_quadrantI (by linarith) hqy) (by rwa [hd_shift])
    rw [Real.dist_eq] at this; exact le_of_lt this
  have ht1 : |(Rxp - Rxq) * gp| ≤ ε / 3 := by
    rw [abs_mul]
    have h1 : |Rxp - Rxq| * |gp| ≤ L * dist p q := by
      calc |Rxp - Rxq| * |gp|
        _ ≤ (Lx * dist p q) * Mf := mul_le_mul hRx_diff hgp_le (abs_nonneg _) (by positivity)
        _ ≤ (Lx * Mf + 1) * dist p q := by linarith [@dist_nonneg _ _ p q]
    rw [lt_div_iff₀ (by positivity)] at hdε; linarith
  have ht2 : |Rxq * (gp - gq)| ≤ ε / 3 := by
    rw [abs_mul, abs_of_nonneg hRxq_nonneg]
    calc Rxq * |gp - gq|
      _ ≤ Cx * (ε / (3 * Cx)) := mul_le_mul hRxq_le hg_diff (abs_nonneg _) (le_of_lt hCx_pos)
      _ = ε / 3 := by have : Cx ≠ 0 := ne_of_gt hCx_pos; field_simp
  linarith [abs_add_le ((Rxp - Rxq) * gp) (Rxq * (gp - gq))]

private lemma uniformContinuousOn_weight2D_mul_translateX {γ₁ γ₂ : ℕ} {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsWeightedContinuous γ₁ γ₂ ϕ) {a : ℝ} (ha : 0 ≤ a) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ weight2D γ₁ γ₂ p.1 p.2 * ϕ (p.1 + a, p.2))
      quadrantI := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨η, hη, hbound⟩ := exists_delta_weight2D_mul_shiftX hϕ ha hε
  refine ⟨η, hη, fun p hp q hq hdist ↦ ?_⟩
  rw [Real.dist_eq]; linarith [hbound p hp q hq hdist a ha le_rfl]

private lemma uniformContinuousOn_weight2D_mul_avgX {γ₁ γ₂ : ℕ} {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsWeightedContinuous γ₁ γ₂ ϕ) {s : ℝ} (hs : 0 < s) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ weight2D γ₁ γ₂ p.1 p.2 * avgX s ϕ p)
      quadrantI := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨η, hη, hbound⟩ := exists_delta_weight2D_mul_shiftX hϕ (le_of_lt hs) hε
  refine ⟨η, hη, fun p hp q hq hdist ↦ ?_⟩
  obtain ⟨hpx, hpy⟩ := mem_quadrantI.mp hp; obtain ⟨hqx, hqy⟩ := mem_quadrantI.mp hq
  have hint_p := intervalIntegrable_shiftX hϕ.continuousOn s p.1 p.2 (le_of_lt hs) hpx hpy
  have hint_q := intervalIntegrable_shiftX hϕ.continuousOn s q.1 q.2 (le_of_lt hs) hqx hqy
  have hdiff_eq : weight2D γ₁ γ₂ p.1 p.2 * avgX s ϕ p - weight2D γ₁ γ₂ q.1 q.2 * avgX s ϕ q =
      s⁻¹ * ∫ u in (0 : ℝ)..s,
        (weight2D γ₁ γ₂ p.1 p.2 * ϕ (p.1 + u, p.2) -
          weight2D γ₁ γ₂ q.1 q.2 * ϕ (q.1 + u, q.2)) := by
    dsimp [avgX]
    rw [← mul_left_comm s⁻¹, ← mul_left_comm s⁻¹, ← mul_sub,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_p.const_mul _) (hint_q.const_mul _)]
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (ε / 3))
    (fun u hu ↦ by
      obtain ⟨hu0, hus⟩ := mem_Icc_of_mem_uIoc (le_of_lt hs) hu
      rw [Real.norm_eq_abs]; exact hbound p hp q hq hdist u hu0 hus)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs] at hint
  have hle : s⁻¹ * |∫ u in (0 : ℝ)..s,
      (weight2D γ₁ γ₂ p.1 p.2 * ϕ (p.1 + u, p.2) -
        weight2D γ₁ γ₂ q.1 q.2 * ϕ (q.1 + u, q.2))| ≤ 2 * (ε / 3) := by
    calc s⁻¹ * |∫ u in (0 : ℝ)..s,
        (weight2D γ₁ γ₂ p.1 p.2 * ϕ (p.1 + u, p.2) -
          weight2D γ₁ γ₂ q.1 q.2 * ϕ (q.1 + u, q.2))|
      _ ≤ s⁻¹ * (2 * (ε / 3) * s) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 2 * (ε / 3) := by
        rw [mul_comm (2 * (ε / 3)), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
  linarith

private lemma isWeightedContinuous_swap {γ₁ γ₂ : ℕ} {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsWeightedContinuous γ₁ γ₂ ϕ) :
    IsWeightedContinuous γ₂ γ₁ (swap2D ϕ) where
  continuousOn := continuousOn_swap2D hϕ.continuousOn
  bounded := by
    apply hϕ.bounded.subset; rintro _ ⟨p, hp, rfl⟩; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    refine ⟨(p.2, p.1), mk_mem_quadrantI hy hx, ?_⟩
    dsimp [swap2D]; rw [weight2D_def, weight2D_def, mul_comm (weight1D γ₂ p.1)]
  uniformContinuousOn := by
    have hcomp := hϕ.uniformContinuousOn.comp
      (uniformContinuous_snd.prodMk uniformContinuous_fst).uniformContinuousOn
      (fun _ hp ↦ mk_mem_quadrantI (mem_quadrantI.mp hp).2 (mem_quadrantI.mp hp).1)
    apply hcomp.congr; intro p _; dsimp [Function.comp, swap2D]
    rw [weight2D_def, weight2D_def, mul_comm (weight1D γ₂ p.1)]

private lemma isWeightedContinuous_avgX {γ₁ γ₂ : ℕ} {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsWeightedContinuous γ₁ γ₂ ϕ) {s : ℝ} (hs : 0 < s) :
    IsWeightedContinuous γ₁ γ₂ (avgX s ϕ) where
  continuousOn := continuousOn_avgX hϕ.continuousOn (le_of_lt hs)
  bounded := by
    let M := weightedNorm γ₁ γ₂ ϕ * (4 * (2 * (1 + s)) ^ γ₁ * (2 * (1 + 0)) ^ γ₂)
    apply isBounded_of_forall_le (M := M); intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    refine ⟨mul_nonneg (abs_nonneg _) (weight2D_nonneg γ₁ γ₂ hx hy), ?_⟩
    have hwpos : 0 < weight2D γ₁ γ₂ p.1 p.2 := weight2D_pos γ₁ γ₂ hx hy
    rw [← le_div_iff₀ hwpos]; dsimp [avgX]; rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    have hbound : ∀ u ∈ Set.uIoc 0 s, ‖ϕ (p.1 + u, p.2)‖ ≤ M / weight2D γ₁ γ₂ p.1 p.2 := by
      intro u hu; obtain ⟨hu0, hus⟩ := mem_Icc_of_mem_uIoc (le_of_lt hs) hu
      rw [Real.norm_eq_abs, le_div_iff₀ hwpos]
      have h1 := abs_apply_add_mul_weight2D_le hϕ hx hy hu0 (v := 0) le_rfl
      rw [add_zero] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (by gcongr) (weightedNorm_nonneg γ₁ γ₂ ϕ))
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs] at hint
    calc s⁻¹ * |∫ u in (0 : ℝ)..s, ϕ (p.1 + u, p.2)|
      _ ≤ s⁻¹ * (M / weight2D γ₁ γ₂ p.1 p.2 * s) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = M / weight2D γ₁ γ₂ p.1 p.2 := by
          rw [mul_comm (M / _), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
  uniformContinuousOn := uniformContinuousOn_weight2D_mul_avgX hϕ hs

private lemma isWeightedContinuous_avgY {γ₁ γ₂ : ℕ} {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsWeightedContinuous γ₁ γ₂ ϕ) {t : ℝ} (ht : 0 < t) :
    IsWeightedContinuous γ₁ γ₂ (avgY t ϕ) :=
  isWeightedContinuous_swap (isWeightedContinuous_avgX (isWeightedContinuous_swap hϕ) ht)

lemma uniformContinuousOn_linear {f₁ f₂ : ℝ × ℝ → ℝ} (c₁ c₂ : ℝ)
    (h₁ : UniformContinuousOn f₁ quadrantI) (h₂ : UniformContinuousOn f₂ quadrantI) :
    UniformContinuousOn (fun p ↦ c₁ * f₁ p - c₂ * f₂ p) quadrantI := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  let C := |c₁| + |c₂| + 1
  have hC : 0 < C := by positivity
  have hpos : 0 < ε / (2 * C) := div_pos hε (by positivity)
  obtain ⟨η₁, hη₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp h₁ _ hpos
  obtain ⟨η₂, hη₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp h₂ _ hpos
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun p hp q hq hd ↦ ?_⟩
  have hd₁ := huc₁ p hp q hq (lt_of_lt_of_le hd (min_le_left _ _))
  have hd₂ := huc₂ p hp q hq (lt_of_lt_of_le hd (min_le_right _ _))
  rw [Real.dist_eq] at hd₁ hd₂ ⊢
  rw [show (c₁ * f₁ p - c₂ * f₂ p) - (c₁ * f₁ q - c₂ * f₂ q) =
      c₁ * (f₁ p - f₁ q) - c₂ * (f₂ p - f₂ q) by ring]
  have htri := abs_sub (c₁ * (f₁ p - f₁ q)) (c₂ * (f₂ p - f₂ q))
  rw [abs_mul, abs_mul] at htri
  have hle1 : |c₁| * |f₁ p - f₁ q| ≤ C * |f₁ p - f₁ q| :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg c₂]) (abs_nonneg _)
  have hle2 : |c₂| * |f₂ p - f₂ q| ≤ C * |f₂ p - f₂ q| :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg c₁]) (abs_nonneg _)
  calc |c₁ * (f₁ p - f₁ q) - c₂ * (f₂ p - f₂ q)|
    _ ≤ C * (|f₁ p - f₁ q| + |f₂ p - f₂ q|) := by linarith
    _ < C * (ε / (2 * C) + ε / (2 * C)) :=
        mul_lt_mul_of_pos_left (add_lt_add hd₁ hd₂) hC
    _ = ε := by have : C ≠ 0 := ne_of_gt hC; field_simp; ring

private lemma isWeightedContinuous_congr {γ₁ γ₂ : ℕ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : IsWeightedContinuous γ₁ γ₂ f₁) (hEq : Set.EqOn f₂ f₁ quadrantI) :
    IsWeightedContinuous γ₁ γ₂ f₂ where
  continuousOn := h₁.continuousOn.congr hEq
  bounded := h₁.bounded.subset (by
    rintro _ ⟨p, hp, rfl⟩; refine ⟨p, hp, ?_⟩; dsimp; rw [hEq hp])
  uniformContinuousOn := h₁.uniformContinuousOn.congr (fun p hp ↦ by dsimp; rw [hEq hp])

private lemma isWeightedContinuous_diffX {γ₁ γ₂ : ℕ} {ψ : ℝ × ℝ → ℝ}
    (hψ : IsWeightedContinuous γ₁ γ₂ ψ) {h : ℝ} (hh : 0 < h) :
    IsWeightedContinuous γ₁ γ₂ (fun p ↦ h⁻¹ * (ψ (p.1 + h, p.2) - ψ p)) where
  continuousOn := by
    apply continuousOn_const.mul ((hψ.continuousOn.comp
      ((continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd) ?_).sub hψ.continuousOn)
    intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    exact mk_mem_quadrantI (by dsimp; linarith) hy
  bounded := by
    let M := |h⁻¹| * (weightedNorm γ₁ γ₂ ψ *
      (4 * (2 * (1 + h)) ^ γ₁ * (2 * (1 + 0)) ^ γ₂ + 1))
    apply isBounded_of_forall_le (M := M); intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    refine ⟨mul_nonneg (abs_nonneg _) (weight2D_nonneg γ₁ γ₂ hx hy), ?_⟩
    dsimp [M]; rw [abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [finiteDiff2D_def] using
      finiteDiff2D_weighted_bddAbove hψ (le_of_lt hh) le_rfl (v := 0) (s := 0) le_rfl le_rfl p hp
  uniformContinuousOn := by
    apply (uniformContinuousOn_linear h⁻¹ h⁻¹
      (uniformContinuousOn_weight2D_mul_translateX hψ (le_of_lt hh))
      hψ.uniformContinuousOn).congr
    intro p _; dsimp only; ring

/-- For $f \in C_{\gamma_1,\gamma_2}(I)$ and $h, \delta > 0$, the Steklov average $f_{h,\delta}$
belongs to $C_{\gamma_1,\gamma_2}^1(I)$ (`main.tex` lines 431--452). -/
theorem isWeightedC1_steklovAverage2D {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    IsWeightedC1 γ₁ γ₂ (steklovAverage2D f h δ) where
  toIsWeightedContinuous := by
    have heq : steklovAverage2D f h δ = avgX h (avgY δ f) := by
      ext p; exact steklovAverage2D_eq_avgX_avgY f h δ p
    rw [heq]; exact isWeightedContinuous_avgX (isWeightedContinuous_avgY hf hδ) hh
  diffX := by
    intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    have heq : steklovAverage2D f h δ = avgX h (avgY δ f) := by
      ext q; exact steklovAverage2D_eq_avgX_avgY f h δ q
    rw [heq]
    exact (hasDerivWithinAt_avgX
      (continuousOn_avgY hf.continuousOn (le_of_lt hδ)) hh hx hy).differentiableWithinAt
  diffY := by
    intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    refine (hasDerivWithinAt_avgY
      (continuousOn_avgX hf.continuousOn (le_of_lt hh)) hδ hx hy).congr
      (fun v hv ↦ ?_) ?_ |>.differentiableWithinAt
    · rw [steklovAverage2D_eq_avgX_avgY,
        avgX_avgY_comm hf.continuousOn (le_of_lt hh) (le_of_lt hδ) hx hv]
    · rw [steklovAverage2D_eq_avgX_avgY,
        avgX_avgY_comm hf.continuousOn (le_of_lt hh) (le_of_lt hδ) hx hy]
  weighted_x := by
    let ψ := avgY δ f
    have hψ : IsWeightedContinuous γ₁ γ₂ ψ := isWeightedContinuous_avgY hf hδ
    apply isWeightedContinuous_congr (isWeightedContinuous_diffX hψ hh)
    intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    have heq : steklovAverage2D f h δ = avgX h ψ := by
      ext q; exact steklovAverage2D_eq_avgX_avgY f h δ q
    rw [heq, partialDerivX_avgX hψ.continuousOn hh hx hy]
  weighted_y := by
    let ψ := avgX h f
    have hψ : IsWeightedContinuous γ₁ γ₂ ψ := isWeightedContinuous_avgX hf hh
    apply isWeightedContinuous_congr
      (isWeightedContinuous_swap (isWeightedContinuous_diffX (isWeightedContinuous_swap hψ) hδ))
    intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    have hd : HasDerivWithinAt (fun v ↦ steklovAverage2D f h δ (p.1, v))
        (δ⁻¹ * (ψ (p.1, p.2 + δ) - ψ p)) (Set.Ici 0) p.2 := by
      apply (hasDerivWithinAt_avgY hψ.continuousOn hδ hx hy).congr
      · intro v hv
        rw [steklovAverage2D_eq_avgX_avgY,
          avgX_avgY_comm hf.continuousOn (le_of_lt hh) (le_of_lt hδ) hx hv]
      · rw [steklovAverage2D_eq_avgX_avgY,
          avgX_avgY_comm hf.continuousOn (le_of_lt hh) (le_of_lt hδ) hx hy]
    rw [partialDerivY_def]; exact hd.derivWithin (uniqueDiffOn_Ici 0 p.2 hy)


end Papers.arxiv_1505_06071

end
