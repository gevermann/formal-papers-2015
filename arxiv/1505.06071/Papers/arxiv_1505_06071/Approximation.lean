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

public import Papers.arxiv_1505_06071.MomentBounds
public import Papers.arxiv_1505_06071.PeetreKFunctional

/-!
# Local Approximation and Rate of Convergence for $K_{n_1,n_2}^a$ (Theorems 1--4)

This module proves the main local approximation, weighted rate of convergence, and pointwise
convergence results of Section 4.1 and Section 4.2 for the bivariate generalized
Baskakov-Kantorovich operators $K_{n_1,n_2}^a$ under standard Lean axioms:

* **Theorem 1** (`abs_baskakovKantorovich2D_sub_le_peetreKFunctional`,
  `abs_baskakovKantorovich2D_sub_le_secondModulus2D`,
  `abs_baskakovKantorovich2D_sub_le_secondModulus2D_of_isCB2`): local approximation bounds in
  $C_B(I)$ via Peetre's $K$-functional $\mathcal{K}(f; M_{n_1,n_2}(x,y))$, the second-order
  modulus $\omega_2$, and the complete modulus $\omega$.
* **Theorem 2** (`weight2D_mul_abs_baskakovKantorovich2D_sub_le_of_isWeightedC1`): weighted rate
  of convergence on $C_{\gamma_1,\gamma_2}^1(I)$.
* **Theorem 3** (`weight2D_mul_abs_baskakovKantorovich2D_sub_le_weightedModulus`,
  `weight2D_mul_abs_baskakovKantorovich2D_diag_sub_le_weightedModulus`): weighted rate of
  convergence on $C_{\gamma_1,\gamma_2}(I)$ in terms of the weighted modulus of continuity
  $\omega(f, C_{\gamma_1,\gamma_2}; \delta_{n_1}^a(x)/\sqrt{n_1+1},
  \delta_{n_2}^a(y)/\sqrt{n_2+1})$.
* **Theorem 4** (`tendsto_baskakovKantorovich2D`, `tendsto_baskakovKantorovich2D_diag`):
  pointwise convergence $K_{n_1,n_2}^a(f; x, y) \to f(x, y)$ as $(n_1, n_2) \to (\infty, \infty)$
  and along the diagonal $n_1 = n_2 = n \to \infty$ for every $f \in C_{\gamma_1,\gamma_2}(I)$.

## Source correspondence

* `main.tex`, lines 265--346: Theorem 1 and auxiliary operator
  $\overline{K}_{n_1,n_2}^a$ (equations (4.2) and (4.4)).
* `main.tex`, lines 349--421: Theorem 2.
* `main.tex`, lines 423--478: Theorem 3.
* `main.tex`, lines 480--486: Theorem 4.
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory

/-! ### Reusable 2D Operator Linearity, Monotonicity, and Space Closure Helpers -/

private lemma intervalIntegrable_inner_of_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (n₁ k₁ : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    IntervalIntegrable (fun u ↦ f (u, v)) volume
      ((k₁ : ℝ) / ((n₁ : ℝ) + 1)) (((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1)) := by
  have hcont : ContinuousOn (fun u ↦ f (u, v))
      (Set.uIcc ((k₁ : ℝ) / ((n₁ : ℝ) + 1)) (((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1))) := by
    rw [Set.uIcc_of_le (cellLeft_le_cellRight n₁ k₁)]
    exact hf.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu ↦
      mk_mem_quadrantI ((cellLeft_nonneg n₁ k₁).trans hu.1) hv
  exact hcont.intervalIntegrable

private lemma continuousOn_inner_integral_of_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (n₁ n₂ k₁ k₂ : ℕ) :
    ContinuousOn
      (fun v ↦ ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v))
      (Set.uIcc ((k₂ : ℝ) / ((n₂ : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1))) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ f (max p.1 0, max p.2 0)
  have hψ : Continuous ψ :=
    hf.comp_continuous
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
      (fun p ↦ mk_mem_quadrantI (le_max_right p.1 0) (le_max_right p.2 0))
  let F : ℝ → ℝ → ℝ := fun v u ↦ ψ (u, v)
  have hF : Continuous F.uncurry := hψ.comp (continuous_snd.prodMk continuous_fst)
  have hcont_param : Continuous
      (fun v ↦ ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), ψ (u, v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  refine hcont_param.continuousOn.congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le (cellLeft_le_cellRight n₂ k₂)] at hv
  have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (cellLeft_le_cellRight n₁ k₁)] at hu
  have hu0 : 0 ≤ u := (cellLeft_nonneg n₁ k₁).trans hu.1
  dsimp [ψ]
  rw [max_eq_left hu0, max_eq_left hv0]

private lemma intervalIntegrable_outer_of_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (n₁ n₂ k₁ k₂ : ℕ) :
    IntervalIntegrable
      (fun v ↦ ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v))
      volume ((k₂ : ℝ) / ((n₂ : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1)) :=
  (continuousOn_inner_integral_of_continuousOn hf n₁ n₂ k₁ k₂).intervalIntegrable

private lemma kantorovichCellAvg2D_add (n₁ n₂ k₁ k₂ : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (hg : ContinuousOn g quadrantI) :
    kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p + g p) =
      kantorovichCellAvg2D n₁ n₂ k₁ k₂ f + kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def, kantorovichCellAvg2D_def]
  have hinner :
      (∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1),
        ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1),
          f (u, v) + g (u, v)) =
      (∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1),
        (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v)) +
          (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), g (u, v))) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (cellLeft_le_cellRight n₂ k₂)] at hv
    have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
    exact intervalIntegral.integral_add
      (intervalIntegrable_inner_of_continuousOn hf n₁ k₁ hv0)
      (intervalIntegrable_inner_of_continuousOn hg n₁ k₁ hv0)
  rw [hinner, intervalIntegral.integral_add
    (intervalIntegrable_outer_of_continuousOn hf n₁ n₂ k₁ k₂)
    (intervalIntegrable_outer_of_continuousOn hg n₁ n₂ k₁ k₂)]
  ring

private lemma kantorovichCellAvg2D_sub (n₁ n₂ k₁ k₂ : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (hg : ContinuousOn g quadrantI) :
    kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p - g p) =
      kantorovichCellAvg2D n₁ n₂ k₁ k₂ f - kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def, kantorovichCellAvg2D_def]
  have hinner :
      (∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1),
        ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1),
          f (u, v) - g (u, v)) =
      (∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1),
        (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v)) -
          (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), g (u, v))) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (cellLeft_le_cellRight n₂ k₂)] at hv
    have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
    exact intervalIntegral.integral_sub
      (intervalIntegrable_inner_of_continuousOn hf n₁ k₁ hv0)
      (intervalIntegrable_inner_of_continuousOn hg n₁ k₁ hv0)
  rw [hinner, intervalIntegral.integral_sub
    (intervalIntegrable_outer_of_continuousOn hf n₁ n₂ k₁ k₂)
    (intervalIntegrable_outer_of_continuousOn hg n₁ n₂ k₁ k₂)]
  ring

private lemma kantorovichCellAvg2D_mono (n₁ n₂ k₁ k₂ : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (hg : ContinuousOn g quadrantI)
    (hfg : ∀ p ∈ quadrantI, f p ≤ g p) :
    kantorovichCellAvg2D n₁ n₂ k₁ k₂ f ≤ kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₂ k₂)
    (intervalIntegrable_outer_of_continuousOn hf n₁ n₂ k₁ k₂)
    (intervalIntegrable_outer_of_continuousOn hg n₁ n₂ k₁ k₂) fun v hv ↦ ?_
  have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
  refine intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₁ k₁)
    (intervalIntegrable_inner_of_continuousOn hf n₁ k₁ hv0)
    (intervalIntegrable_inner_of_continuousOn hg n₁ k₁ hv0) fun u hu ↦ ?_
  exact hfg (u, v) (mk_mem_quadrantI ((cellLeft_nonneg n₁ k₁).trans hu.1) hv0)

private lemma abs_kantorovichCellAvg2D_le (n₁ n₂ k₁ k₂ : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) :
    |kantorovichCellAvg2D n₁ n₂ k₁ k₂ f| ≤
      kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ |f p|) := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have houter := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun v ↦ ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v))
    (cellLeft_le_cellRight n₂ k₂)
  refine houter.trans (intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₂ k₂)
    ((continuousOn_inner_integral_of_continuousOn hf n₁ n₂ k₁ k₂).abs.intervalIntegrable)
    (intervalIntegrable_outer_of_continuousOn hf.abs n₁ n₂ k₁ k₂) fun _ _ ↦ ?_)
  exact intervalIntegral.abs_integral_le_integral_abs (cellLeft_le_cellRight n₁ k₁)

private lemma summable_inner_and_outer_of_dominated {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f quadrantI)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hs1 : Summable (fun k₁ : ℕ ↦ baskakovWeight1D a n₁ k₁ x * kantorovichCellAvg1D n₁ k₁ g₁))
    (hs2 : Summable (fun k₂ : ℕ ↦ baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg1D n₂ k₂ g₂))
    (hdom : ∀ p ∈ quadrantI, |f p| ≤ g₁ p.1 * g₂ p.2) :
    (∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f)) ∧
    Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f) := by
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) quadrantI :=
    (hg₁.comp continuousOn_fst fun p hp ↦ (mem_quadrantI.mp hp).1).mul
      (hg₂.comp continuousOn_snd fun p hp ↦ (mem_quadrantI.mp hp).2)
  have hcell : ∀ k₁ k₂ : ℕ, |kantorovichCellAvg2D n₁ n₂ k₁ k₂ f| ≤
      kantorovichCellAvg1D n₁ k₁ g₁ * kantorovichCellAvg1D n₂ k₂ g₂ := fun k₁ k₂ ↦ by
    refine (abs_kantorovichCellAvg2D_le n₁ n₂ k₁ k₂ hf).trans ?_
    rw [← kantorovichCellAvg2D_mul_split]
    exact kantorovichCellAvg2D_mono n₁ n₂ k₁ k₂ hf.abs hg_cont hdom
  have hpt : ∀ k₁ k₂ : ℕ,
      ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖ ≤
        (baskakovWeight1D a n₁ k₁ x * kantorovichCellAvg1D n₁ k₁ g₁) *
          (baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg1D n₂ k₂ g₂) := fun k₁ k₂ ↦ by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy), baskakovWeight2D_def]
    refine (mul_le_mul_of_nonneg_left (hcell k₁ k₂)
      (mul_nonneg (baskakovWeight1D_nonneg ha n₁ k₁ hx)
        (baskakovWeight1D_nonneg ha n₂ k₂ hy))).trans_eq (by ring)
  have hinner_norm : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖) := fun k₁ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hpt k₁) (hs2.mul_left _)
  refine ⟨fun k₁ ↦ (hinner_norm k₁).of_norm, ?_⟩
  refine Summable.of_norm_bounded (hs1.mul_right (baskakovKantorovich1D a n₂ g₂ y)) fun k₁ ↦ ?_
  refine (norm_tsum_le_tsum_norm (hinner_norm k₁)).trans ?_
  refine ((hinner_norm k₁).tsum_le_tsum (hpt k₁) (hs2.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, ← baskakovKantorovich1D_def]

private lemma summable_inner_and_outer_of_weight2D_bound {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ γ₁ γ₂ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f quadrantI)
    (C : ℝ) (hdom : ∀ p ∈ quadrantI, |f p| ≤ C * (weight1D γ₁ p.1)⁻¹ * (weight1D γ₂ p.2)⁻¹) :
    (∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f)) ∧
    Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f) := by
  have hcont1 : ContinuousOn (fun u : ℝ ↦ C * (weight1D γ₁ u)⁻¹) (Set.Ici 0) := by
    simp_rw [inv_weight1D]
    exact (continuous_const.mul (continuous_const.add (continuous_pow γ₁))).continuousOn
  have hcont2 : ContinuousOn (fun v : ℝ ↦ (weight1D γ₂ v)⁻¹) (Set.Ici 0) := by
    simp_rw [inv_weight1D]
    exact (continuous_const.add (continuous_pow γ₂)).continuousOn
  exact summable_inner_and_outer_of_dominated ha n₁ n₂ hx hy hf hcont1 hcont2
    (summable_baskakovWeight1D_smul
      (summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₁ γ₁ hx) C)
    (summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy)
    fun p hp ↦ (hdom p hp).trans_eq (by ring)

private lemma summable_inner_and_outer_add (a : ℝ) (n₁ n₂ : ℕ) {f g : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf_cont : ContinuousOn f quadrantI) (hg_cont : ContinuousOn g quadrantI)
    (hsf : (∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f)) ∧
      Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f))
    (hsg : (∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g)) ∧
      Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g)) :
    (∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
          kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p + g p))) ∧
      Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
          kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p + g p)) := by
  refine ⟨fun k₁ ↦ ((hsf.1 k₁).add (hsg.1 k₁)).congr fun k₂ ↦ ?_,
    (hsf.2.add hsg.2).congr fun k₁ ↦ ?_⟩
  · rw [← mul_add, ← kantorovichCellAvg2D_add n₁ n₂ k₁ k₂ hf_cont hg_cont]
  · rw [← (hsf.1 k₁).tsum_add (hsg.1 k₁)]
    congr 1; ext k₂
    rw [← mul_add, ← kantorovichCellAvg2D_add n₁ n₂ k₁ k₂ hf_cont hg_cont]

private lemma baskakovKantorovich2D_add (a : ℝ) (n₁ n₂ : ℕ) {f g : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf_cont : ContinuousOn f quadrantI) (hg_cont : ContinuousOn g quadrantI)
    (hf_in : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f))
    (hg_in : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g))
    (hf_out : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f))
    (hg_out : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g)) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p + g p) x y =
      baskakovKantorovich2D a n₁ n₂ f x y + baskakovKantorovich2D a n₁ n₂ g x y := by
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def, baskakovKantorovich2D_def]
  have hinner : ∀ k₁ : ℕ,
      (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
        kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p + g p)) =
      (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f) +
        (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
          kantorovichCellAvg2D n₁ n₂ k₁ k₂ g) := fun k₁ ↦ by
    have hterm : ∀ k₂ : ℕ,
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
          kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p + g p) =
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f +
          baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := fun k₂ ↦ by
      rw [kantorovichCellAvg2D_add n₁ n₂ k₁ k₂ hf_cont hg_cont, mul_add]
    simp_rw [hterm]
    exact (hf_in k₁).tsum_add (hg_in k₁)
  simp_rw [hinner]
  exact hf_out.tsum_add hg_out

private lemma baskakovKantorovich2D_sub (a : ℝ) (n₁ n₂ : ℕ) {f g : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf_cont : ContinuousOn f quadrantI) (hg_cont : ContinuousOn g quadrantI)
    (hf_in : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f))
    (hg_in : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g))
    (hf_out : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f))
    (hg_out : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g)) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y =
      baskakovKantorovich2D a n₁ n₂ f x y - baskakovKantorovich2D a n₁ n₂ g x y := by
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def, baskakovKantorovich2D_def]
  have hinner : ∀ k₁ : ℕ,
      (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
        kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p - g p)) =
      (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f) -
        (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
          kantorovichCellAvg2D n₁ n₂ k₁ k₂ g) := fun k₁ ↦ by
    have hterm : ∀ k₂ : ℕ,
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
          kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p - g p) =
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f -
          baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := fun k₂ ↦ by
      rw [kantorovichCellAvg2D_sub n₁ n₂ k₁ k₂ hf_cont hg_cont, mul_sub]
    simp_rw [hterm]
    exact (hf_in k₁).tsum_sub (hg_in k₁)
  simp_rw [hinner]
  exact hf_out.tsum_sub hg_out

private lemma baskakovKantorovich2D_mono {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ : ℕ) {f g : ℝ × ℝ → ℝ}
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf_cont : ContinuousOn f quadrantI) (hg_cont : ContinuousOn g quadrantI)
    (hf_in : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f))
    (hg_in : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g))
    (hf_out : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f))
    (hg_out : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g))
    (hfg : ∀ p ∈ quadrantI, f p ≤ g p) :
    baskakovKantorovich2D a n₁ n₂ f x y ≤ baskakovKantorovich2D a n₁ n₂ g x y := by
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def]
  refine hf_out.tsum_le_tsum (fun k₁ ↦ ?_) hg_out
  refine (hf_in k₁).tsum_le_tsum (fun k₂ ↦ ?_) (hg_in k₁)
  exact mul_le_mul_of_nonneg_left
    (kantorovichCellAvg2D_mono n₁ n₂ k₁ k₂ hf_cont hg_cont hfg)
    (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)

private lemma abs_baskakovKantorovich2D_le {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ : ℕ) {f : ℝ × ℝ → ℝ}
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hf_cont : ContinuousOn f quadrantI)
    (habs_in : ∀ k₁ : ℕ, Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ |f p|)))
    (habs_out : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ |f p|))) :
    |baskakovKantorovich2D a n₁ n₂ f x y| ≤
      baskakovKantorovich2D a n₁ n₂ (fun p ↦ |f p|) x y := by
  have hinner_le : ∀ k₁ : ℕ,
      ‖∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖ ≤
        ∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
          kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ |f p|) := fun k₁ ↦ by
    have hpt : ∀ k₂ : ℕ,
        ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖ ≤
          baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
            kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ |f p|) := fun k₂ ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)]
      exact mul_le_mul_of_nonneg_left (abs_kantorovichCellAvg2D_le n₁ n₂ k₁ k₂ hf_cont)
        (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)
    have hnorm : Summable (fun k₂ : ℕ ↦
        ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (habs_in k₁)
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hpt (habs_in k₁))
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def, ← Real.norm_eq_abs]
  have houter_norm : Summable (fun k₁ : ℕ ↦
      ‖∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hinner_le habs_out
  exact (norm_tsum_le_tsum_norm houter_norm).trans (houter_norm.tsum_le_tsum hinner_le habs_out)

/-- For $f \in C_B(I)$, the bivariate generalized Baskakov-Kantorovich operator is a contraction
in the supremum norm: $|K_{n_1,n_2}^a(f; x, y)| \le \|f\|_{C_B(I)}$. -/
theorem abs_baskakovKantorovich2D_le_supNormI {a : ℝ} (ha : 0 ≤ a) {f : ℝ × ℝ → ℝ}
    (hf : IsBoundedUniformContinuous f) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |baskakovKantorovich2D a n₁ n₂ f x y| ≤ supNormI f := by
  have hs_abs := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 0 0 hx hy
    hf.continuousOn.abs (supNormI f) fun p hp ↦ by
      simp only [abs_abs, inv_weight1D, pow_zero]
      nlinarith [abs_le_supNormI hf.bounded hp, supNormI_nonneg f]
  have hs_const := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 0 0 hx hy
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ supNormI f) quadrantI) (supNormI f)
    fun _ _ ↦ by
      simp only [inv_weight1D, pow_zero]
      rw [abs_of_nonneg (supNormI_nonneg f)]
      nlinarith [supNormI_nonneg f]
  calc
    |baskakovKantorovich2D a n₁ n₂ f x y|
        ≤ baskakovKantorovich2D a n₁ n₂ (fun p ↦ |f p|) x y :=
          abs_baskakovKantorovich2D_le ha n₁ n₂ hx hy hf.continuousOn hs_abs.1 hs_abs.2
    _ ≤ baskakovKantorovich2D a n₁ n₂ (fun _ ↦ supNormI f) x y :=
          baskakovKantorovich2D_mono ha n₁ n₂ hx hy hf.continuousOn.abs continuousOn_const
            hs_abs.1 hs_const.1 hs_abs.2 hs_const.2 fun p hp ↦ abs_le_supNormI hf.bounded hp
    _ = supNormI f := baskakovKantorovich2D_const a n₁ n₂ (supNormI f) hx hy

/-- Linearity of $K_{n_1,n_2}^a$ under subtraction on $C_B(I)$. -/
theorem baskakovKantorovich2D_sub_of_isBoundedUniformContinuous {a : ℝ} (ha : 0 ≤ a)
    {f g : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) (hg : IsBoundedUniformContinuous g)
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y =
      baskakovKantorovich2D a n₁ n₂ f x y - baskakovKantorovich2D a n₁ n₂ g x y := by
  have hsf := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 0 0 hx hy hf.continuousOn
    (supNormI f) fun p hp ↦ by
      simp only [inv_weight1D, pow_zero]
      nlinarith [abs_le_supNormI hf.bounded hp, supNormI_nonneg f]
  have hsg := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 0 0 hx hy hg.continuousOn
    (supNormI g) fun p hp ↦ by
      simp only [inv_weight1D, pow_zero]
      nlinarith [abs_le_supNormI hg.bounded hp, supNormI_nonneg g]
  exact baskakovKantorovich2D_sub a n₁ n₂ hf.continuousOn hg.continuousOn
    hsf.1 hsg.1 hsf.2 hsg.2

/-- Linearity of $K_{n_1,n_2}^a$ under subtraction on $C_{\gamma_1,\gamma_2}(I)$. -/
theorem baskakovKantorovich2D_sub_of_isWeightedContinuous {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f g : ℝ × ℝ → ℝ} (hf : IsWeightedContinuous γ₁ γ₂ f) (hg : IsWeightedContinuous γ₁ γ₂ g)
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y =
      baskakovKantorovich2D a n₁ n₂ f x y - baskakovKantorovich2D a n₁ n₂ g x y := by
  have hsf := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ γ₁ γ₂ hx hy hf.continuousOn
    (weightedNorm γ₁ γ₂ f) fun p hp ↦ by
      have h := abs_le_weightedNorm_div_weight2D hf.bounded
        (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2
      refine h.trans_eq ?_
      rw [weight2D_def, div_eq_mul_inv, mul_inv]; ring
  have hsg := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ γ₁ γ₂ hx hy hg.continuousOn
    (weightedNorm γ₁ γ₂ g) fun p hp ↦ by
      have h := abs_le_weightedNorm_div_weight2D hg.bounded
        (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2
      refine h.trans_eq ?_
      rw [weight2D_def, div_eq_mul_inv, mul_inv]; ring
  exact baskakovKantorovich2D_sub a n₁ n₂ hf.continuousOn hg.continuousOn
    hsf.1 hsg.1 hsf.2 hsg.2

/-- Closure of $C_B(I)$ under subtraction. -/
theorem isBoundedUniformContinuous_sub {f g : ℝ × ℝ → ℝ}
    (hf : IsBoundedUniformContinuous f) (hg : IsBoundedUniformContinuous g) :
    IsBoundedUniformContinuous (fun p ↦ f p - g p) where
  bounded := by
    refine isBounded_of_forall_le (M := supNormI f + supNormI g) fun p hp ↦ ⟨abs_nonneg _, ?_⟩
    calc
      |f p - g p| ≤ |f p| + |g p| := abs_sub (f p) (g p)
      _ ≤ supNormI f + supNormI g :=
        add_le_add (abs_le_supNormI hf.bounded hp) (abs_le_supNormI hg.bounded hp)
  uniformContinuousOn := by
    have heq : (fun p : ℝ × ℝ ↦ f p - g p) = fun p ↦ 1 * f p - 1 * g p := by ext p; ring
    rw [heq]
    exact uniformContinuousOn_linear 1 1 hf.uniformContinuousOn hg.uniformContinuousOn

/-- Closure of $C_{\gamma_1,\gamma_2}(I)$ under subtraction. -/
theorem isWeightedContinuous_sub {γ₁ γ₂ : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) (hg : IsWeightedContinuous γ₁ γ₂ g) :
    IsWeightedContinuous γ₁ γ₂ (fun p ↦ f p - g p) where
  continuousOn := hf.continuousOn.sub hg.continuousOn
  bounded := by
    refine isBounded_of_forall_le (M := weightedNorm γ₁ γ₂ f + weightedNorm γ₁ γ₂ g) fun p hp ↦ ?_
    have hw := weight2D_nonneg γ₁ γ₂ (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2
    refine ⟨mul_nonneg (abs_nonneg _) hw, ?_⟩
    calc
      |f p - g p| * weight2D γ₁ γ₂ p.1 p.2
          ≤ (|f p| + |g p|) * weight2D γ₁ γ₂ p.1 p.2 :=
            mul_le_mul_of_nonneg_right (abs_sub (f p) (g p)) hw
      _ = |f p| * weight2D γ₁ γ₂ p.1 p.2 + |g p| * weight2D γ₁ γ₂ p.1 p.2 := add_mul _ _ _
      _ ≤ weightedNorm γ₁ γ₂ f + weightedNorm γ₁ γ₂ g :=
            add_le_add
              (mul_weight2D_le_weightedNorm hf.bounded
                (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2)
              (mul_weight2D_le_weightedNorm hg.bounded
                (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2)
  uniformContinuousOn := by
    have heq : (fun p : ℝ × ℝ ↦ weight2D γ₁ γ₂ p.1 p.2 * (f p - g p)) =
        fun p ↦ 1 * (weight2D γ₁ γ₂ p.1 p.2 * f p) - 1 * (weight2D γ₁ γ₂ p.1 p.2 * g p) := by
      ext p; ring
    rw [heq]
    exact uniformContinuousOn_linear 1 1 hf.uniformContinuousOn hg.uniformContinuousOn

/-! ### Section 4.1: Auxiliary Operator and Local Approximation via Peetre's $K$-Functional -/

private lemma summable_1D_of_weight1D_bound {a : ℝ} (ha : 0 ≤ a) (n γ : ℕ)
    {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (C : ℝ)
    (hdom : ∀ t ≥ 0, |f t| ≤ C * (weight1D γ t)⁻¹) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k f) := by
  have hcont_w : Continuous (fun t : ℝ ↦ C * (weight1D γ t)⁻¹) := by
    simp_rw [inv_weight1D]
    exact continuous_const.mul (continuous_const.add (continuous_pow γ))
  have hs := (summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n γ hx).mul_left C
  refine Summable.of_norm_bounded hs fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (baskakovWeight1D_nonneg ha n k hx)]
  have hcell : |kantorovichCellAvg1D n k f| ≤
      C * kantorovichCellAvg1D n k (fun t ↦ (weight1D γ t)⁻¹) := by
    refine (abs_kantorovichCellAvg1D_le n k f).trans ?_
    rw [← kantorovichCellAvg1D_smul]
    have hcont_abs : ContinuousOn (fun t ↦ |f t|)
        (Set.uIcc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) := by
      rw [Set.uIcc_of_le (cellLeft_le_cellRight n k)]
      exact hf.abs.mono fun t ht ↦ (cellLeft_nonneg n k).trans ht.1
    exact kantorovichCellAvg1D_mono n k hcont_abs.intervalIntegrable
      (hcont_w.intervalIntegrable _ _) fun t ht ↦ hdom t ((cellLeft_nonneg n k).trans ht.1)
  refine (mul_le_mul_of_nonneg_left hcell (baskakovWeight1D_nonneg ha n k hx)).trans_eq (by ring)

private lemma baskakovKantorovich1D_sub_shiftedPoint {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ t - shiftedPoint1D a n x) x = 0 := by
  have hc_id : Continuous (fun t : ℝ ↦ t) := continuous_id
  have hs_id := summable_1D_of_weight1D_bound ha n 1 hx hc_id.continuousOn 1 fun t ht ↦ by
    rw [inv_weight1D, pow_one, one_mul, abs_of_nonneg ht]; linarith
  have hs_const := summable_1D_of_weight1D_bound ha n 0 hx
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ shiftedPoint1D a n x) (Set.Ici 0))
    |shiftedPoint1D a n x| fun _ _ ↦ by
      rw [inv_weight1D, pow_zero]; nlinarith [abs_nonneg (shiftedPoint1D a n x)]
  rw [baskakovKantorovich1D_sub a n (fun k ↦ hc_id.intervalIntegrable _ _)
    (fun k ↦ continuous_const.intervalIntegrable _ _) hs_id hs_const,
    baskakovKantorovich1D_id a n hx, baskakovKantorovich1D_const a n _ hx, shiftedPoint1D_def]
  ring

private lemma baskakovKantorovich1D_sq_sub_shiftedPoint_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ (t - shiftedPoint1D a n x) ^ 2) x ≤
      deltaSqBaskakov a n x / ((n : ℝ) + 1) := by
  set x₁ := shiftedPoint1D a n x
  have hsplit : (fun t : ℝ ↦ (t - x₁) ^ 2) =
      fun t ↦ ((t - x) ^ 2 - (2 * (x₁ - x)) * (t - x)) + (x₁ - x) ^ 2 := by
    ext t; ring
  have hc_sq : Continuous (fun t : ℝ ↦ (t - x) ^ 2) := by fun_prop
  have hc_lin : Continuous (fun t : ℝ ↦ (2 * (x₁ - x)) * (t - x)) := by fun_prop
  have hc_sub : Continuous (fun t : ℝ ↦ (t - x) ^ 2 - (2 * (x₁ - x)) * (t - x)) := by fun_prop
  have hs_sq := summable_1D_of_weight1D_bound ha n 2 hx hc_sq.continuousOn (1 + x ^ 2) fun t ht ↦ by
    rw [inv_weight1D, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg ht hx, sq_nonneg (t * x)]
  have hs_lin := summable_1D_of_weight1D_bound ha n 1 hx hc_lin.continuousOn
    (|2 * (x₁ - x)| * (1 + x)) fun t ht ↦ by
      rw [inv_weight1D, pow_one, abs_mul]
      have h1 : |t - x| ≤ (1 + x) * (1 + t) := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg ht hx]
      nlinarith [abs_nonneg (2 * (x₁ - x))]
  have hs_sub : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x *
        kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ 2 - (2 * (x₁ - x)) * (t - x))) := by
    refine (hs_sq.sub hs_lin).congr fun k ↦ ?_
    rw [← mul_sub, ← kantorovichCellAvg1D_sub n k (hc_sq.intervalIntegrable _ _)
      (hc_lin.intervalIntegrable _ _)]
  have hs_const := summable_1D_of_weight1D_bound ha n 0 hx
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (x₁ - x) ^ 2) (Set.Ici 0)) ((x₁ - x) ^ 2)
    fun _ _ ↦ by
      rw [inv_weight1D, pow_zero, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (x₁ - x)]
  have hval : baskakovKantorovich1D a n (fun t ↦ (t - x₁) ^ 2) x =
      baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x - (x₁ - x) ^ 2 := by
    rw [hsplit, baskakovKantorovich1D_add a n (fun k ↦ hc_sub.intervalIntegrable _ _)
      (fun k ↦ continuous_const.intervalIntegrable _ _) hs_sub hs_const,
      baskakovKantorovich1D_sub a n (fun k ↦ hc_sq.intervalIntegrable _ _)
        (fun k ↦ hc_lin.intervalIntegrable _ _) hs_sq hs_lin,
      baskakovKantorovich1D_smul, baskakovKantorovich1D_const a n _ hx]
    have hcm1 : baskakovKantorovich1D a n (fun t ↦ t - x) x = x₁ - x := by
      have h1 : (fun t : ℝ ↦ t - x) = fun t ↦ (t - x) ^ 1 := by ext t; ring
      rw [h1, ← centralMoment1D_def, centralMoment1D_one a n hx, ← shiftedPoint1D_sub a n x]
    rw [hcm1]; ring
  rw [hval]
  linarith [baskakovKantorovich1D_sq_sub_le ha n hx, sq_nonneg (x₁ - x)]

/-- The auxiliary operator $\overline{K}_{n_1,n_2}^a$ annihilates the first coordinate shift
$u - x$. -/
theorem auxOperator2D_sub_fst_eq_zero (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    auxOperator2D a n₁ n₂ (fun p ↦ p.1 - x) x y = 0 := by
  rw [auxOperator2D_def, baskakovKantorovich2D_sub_fst a n₁ n₂ hx hy, shiftedPoint1D_sub]
  ring

/-- The auxiliary operator $\overline{K}_{n_1,n_2}^a$ annihilates the second coordinate shift
$v - y$. -/
theorem auxOperator2D_sub_snd_eq_zero (a : ℝ) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    auxOperator2D a n₁ n₂ (fun p ↦ p.2 - y) x y = 0 := by
  rw [auxOperator2D_def, baskakovKantorovich2D_sub_snd a n₁ n₂ hx hy, shiftedPoint1D_sub]
  ring

/-- Uniform operator bound for the auxiliary operator $\overline{K}_{n_1,n_2}^a$ on $C_B(I)$:
$|\overline{K}_{n_1,n_2}^a(f; x, y)| \le 3 \|f\|_{C_B(I)}$. -/
theorem abs_auxOperator2D_le {a : ℝ} (ha : 0 ≤ a) {f : ℝ × ℝ → ℝ}
    (hf : IsBoundedUniformContinuous f) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |auxOperator2D a n₁ n₂ f x y| ≤ 3 * supNormI f := by
  rw [auxOperator2D_def]
  have hx₁ := shiftedPoint1D_nonneg ha n₁ hx
  have hy₁ := shiftedPoint1D_nonneg ha n₂ hy
  have h1 := abs_baskakovKantorovich2D_le_supNormI ha hf n₁ n₂ hx hy
  have h2 := abs_le_supNormI hf.bounded (mk_mem_quadrantI hx₁ hy₁)
  have h3 := abs_le_supNormI hf.bounded (mk_mem_quadrantI hx hy)
  linarith [abs_add_le (baskakovKantorovich2D a n₁ n₂ f x y -
    f (shiftedPoint1D a n₁ x, shiftedPoint1D a n₂ y)) (f (x, y)),
    abs_sub (baskakovKantorovich2D a n₁ n₂ f x y)
      (f (shiftedPoint1D a n₁ x, shiftedPoint1D a n₂ y))]

/-- Second-order error bound for the auxiliary operator $\overline{K}_{n_1,n_2}^a$ on $C_B^2(I)$:
$|\overline{K}_{n_1,n_2}^a(g; x, y) - g(x, y)| \le 2 M_{n_1,n_2}(x, y) \|g\|_{C_B^2(I)}$. -/
theorem abs_auxOperator2D_sub_le_of_isCB2 {a : ℝ} (ha : 0 ≤ a) {g : ℝ × ℝ → ℝ}
    (hg : IsCB2 g) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |auxOperator2D a n₁ n₂ g x y - g (x, y)| ≤ 2 * peetreScale a n₁ n₂ x y * normCB2 g := by
  set x₁ := shiftedPoint1D a n₁ x
  set y₁ := shiftedPoint1D a n₂ y
  have hx₁ : 0 ≤ x₁ := shiftedPoint1D_nonneg ha n₁ hx
  have hy₁ : 0 ≤ y₁ := shiftedPoint1D_nonneg ha n₂ hy
  have haux : auxOperator2D a n₁ n₂ g x y - g (x, y) =
      baskakovKantorovich2D a n₁ n₂ (fun p ↦ g p - g (x₁, y₁)) x y := by
    rw [auxOperator2D_def]
    have hconst : IsBoundedUniformContinuous (fun _ : ℝ × ℝ ↦ g (x₁, y₁)) :=
      { bounded := isBounded_of_forall_le (M := |g (x₁, y₁)|) fun _ _ ↦ ⟨abs_nonneg _, le_rfl⟩
        uniformContinuousOn := uniformContinuous_const.uniformContinuousOn }
    rw [baskakovKantorovich2D_sub_of_isBoundedUniformContinuous ha
      hg.toIsBoundedUniformContinuous hconst n₁ n₂ hx hy,
      baskakovKantorovich2D_const a n₁ n₂ (g (x₁, y₁)) hx hy]
    ring
  rw [haux]
  let T₁ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - x₁) * partialDerivX g (x₁, p.2)
  let T₂ : ℝ × ℝ → ℝ := fun p ↦ (1 : ℝ) * (partialDerivY g (x₁, y₁) * (p.2 - y₁))
  let Rx : ℝ × ℝ → ℝ := fun p ↦ g p - g (x₁, p.2) - partialDerivX g (x₁, p.2) * (p.1 - x₁)
  let Ry : ℝ × ℝ → ℝ := fun p ↦
    g (x₁, p.2) - g (x₁, y₁) - partialDerivY g (x₁, y₁) * (p.2 - y₁)
  let R : ℝ × ℝ → ℝ := fun p ↦ Rx p + Ry p
  have hg_slice : ContinuousOn (fun p : ℝ × ℝ ↦ g (x₁, p.2)) quadrantI :=
    hg.continuousOn.comp (continuous_const.prodMk continuous_snd).continuousOn
      fun p hp ↦ mk_mem_quadrantI hx₁ (mem_quadrantI.mp hp).2
  have hgx_slice : ContinuousOn (fun p : ℝ × ℝ ↦ partialDerivX g (x₁, p.2)) quadrantI :=
    hg.cb_x.continuousOn.comp (continuous_const.prodMk continuous_snd).continuousOn
      fun p hp ↦ mk_mem_quadrantI hx₁ (mem_quadrantI.mp hp).2
  have hT₁_cont : ContinuousOn T₁ quadrantI :=
    (continuous_fst.sub continuous_const).continuousOn.mul hgx_slice
  have hT₂_cont : ContinuousOn T₂ quadrantI :=
    (continuous_const.mul (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn
  have hT₁₂_cont : ContinuousOn (fun p ↦ T₁ p + T₂ p) quadrantI := hT₁_cont.add hT₂_cont
  have hRx_cont : ContinuousOn Rx quadrantI :=
    (hg.continuousOn.sub hg_slice).sub
      (hgx_slice.mul (continuous_fst.sub continuous_const).continuousOn)
  have hRy_cont : ContinuousOn Ry quadrantI :=
    (hg_slice.sub continuousOn_const).sub
      (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
  have hR_cont : ContinuousOn R quadrantI := hRx_cont.add hRy_cont
  have hR_bound : ∀ p ∈ quadrantI,
      |R p| ≤ supNormI (partialDerivXX g) * (p.1 - x₁) ^ 2 +
        supNormI (partialDerivYY g) * (p.2 - y₁) ^ 2 := fun p hp ↦ by
    have hu := (mem_quadrantI.mp hp).1
    have hv := (mem_quadrantI.mp hp).2
    have hRx_le : |Rx p| ≤ supNormI (partialDerivXX g) * (p.1 - x₁) ^ 2 := by
      have htay := taylor1D_x_of_isCB2 hg hu hx₁ hv
      have heq : Rx p = ∫ α in x₁..p.1, (p.1 - α) * partialDerivXX g (α, p.2) := by
        dsimp only [Rx]; linarith
      rw [heq]
      exact (abs_integral_taylor1D_x_le hg hu hx₁ hv).trans_eq (mul_comm _ _)
    have hRy_le : |Ry p| ≤ supNormI (partialDerivYY g) * (p.2 - y₁) ^ 2 := by
      have htay := taylor1D_y_of_isCB2 hg hx₁ hv hy₁
      have heq : Ry p = ∫ β in y₁..p.2, (p.2 - β) * partialDerivYY g (x₁, β) := by
        dsimp only [Ry]; linarith
      rw [heq]
      exact (abs_integral_taylor1D_y_le hg hx₁ hv hy₁).trans_eq (mul_comm _ _)
    exact (abs_add_le (Rx p) (Ry p)).trans (add_le_add hRx_le hRy_le)
  have hsT₁ := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 1 0 hx hy hT₁_cont
    ((1 + x₁) * supNormI (partialDerivX g)) fun p hp ↦ by
      have hu := (mem_quadrantI.mp hp).1
      have hv := (mem_quadrantI.mp hp).2
      dsimp only [T₁]
      rw [abs_mul, inv_weight1D, inv_weight1D, pow_one, pow_zero]
      have h1 : |p.1 - x₁| ≤ (1 + x₁) * (1 + p.1) := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg hu hx₁]
      have h2 := abs_le_supNormI hg.cb_x.bounded (mk_mem_quadrantI hx₁ hv)
      have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have hnn : 0 ≤ (1 + x₁) * supNormI (partialDerivX g) * (1 + p.1) := by
        have := supNormI_nonneg (partialDerivX g); positivity
      linarith
  have hsT₂ := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 0 1 hx hy hT₂_cont
    ((1 + y₁) * supNormI (partialDerivY g)) fun p hp ↦ by
      have hv := (mem_quadrantI.mp hp).2
      dsimp only [T₂]
      rw [one_mul, abs_mul, inv_weight1D, inv_weight1D, pow_one, pow_zero]
      have h1 : |p.2 - y₁| ≤ (1 + y₁) * (1 + p.2) := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg hv hy₁]
      have h2 := abs_le_supNormI hg.cb_y.bounded (mk_mem_quadrantI hx₁ hy₁)
      have hm := mul_le_mul h2 h1 (abs_nonneg _) (supNormI_nonneg (partialDerivY g))
      have hnn : 0 ≤ (1 + y₁) * supNormI (partialDerivY g) * (1 + p.2) := by
        have := supNormI_nonneg (partialDerivY g); positivity
      linarith
  have hQ_dom : ∀ p ∈ quadrantI,
      supNormI (partialDerivXX g) * (p.1 - x₁) ^ 2 +
        supNormI (partialDerivYY g) * (p.2 - y₁) ^ 2 ≤
      (supNormI (partialDerivXX g) * (1 + x₁ ^ 2) +
        supNormI (partialDerivYY g) * (1 + y₁ ^ 2)) *
        (weight1D 2 p.1)⁻¹ * (weight1D 2 p.2)⁻¹ := fun p hp ↦ by
    have hu := (mem_quadrantI.mp hp).1
    have hv := (mem_quadrantI.mp hp).2
    rw [inv_weight1D, inv_weight1D]
    have hsq1 : (p.1 - x₁) ^ 2 ≤ (1 + x₁ ^ 2) * (1 + p.1 ^ 2) := by
      nlinarith [mul_nonneg hu hx₁, sq_nonneg (p.1 * x₁)]
    have hsq2 : (p.2 - y₁) ^ 2 ≤ (1 + y₁ ^ 2) * (1 + p.2 ^ 2) := by
      nlinarith [mul_nonneg hv hy₁, sq_nonneg (p.2 * y₁)]
    have h1 : (1 : ℝ) ≤ 1 + p.1 ^ 2 := by nlinarith [sq_nonneg p.1]
    have h2 : (1 : ℝ) ≤ 1 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
    have hxx := supNormI_nonneg (partialDerivXX g)
    have hyy := supNormI_nonneg (partialDerivYY g)
    have ha1 : supNormI (partialDerivXX g) * (p.1 - x₁) ^ 2 ≤
        supNormI (partialDerivXX g) * (1 + x₁ ^ 2) * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by
      have hm1 := mul_le_mul_of_nonneg_left hsq1 hxx
      have hm2 := le_mul_of_one_le_right
        (by positivity : 0 ≤ supNormI (partialDerivXX g) * ((1 + x₁ ^ 2) * (1 + p.1 ^ 2))) h2
      linarith
    have ha2 : supNormI (partialDerivYY g) * (p.2 - y₁) ^ 2 ≤
        supNormI (partialDerivYY g) * (1 + y₁ ^ 2) * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by
      have hm1 := mul_le_mul_of_nonneg_left hsq2 hyy
      have hm2 := le_mul_of_one_le_right
        (by positivity : 0 ≤ supNormI (partialDerivYY g) * ((1 + y₁ ^ 2) * (1 + p.2 ^ 2))) h1
      linarith
    linarith
  have hsR := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 2 2 hx hy hR_cont
    (supNormI (partialDerivXX g) * (1 + x₁ ^ 2) + supNormI (partialDerivYY g) * (1 + y₁ ^ 2))
    fun p hp ↦ (hR_bound p hp).trans (hQ_dom p hp)
  have hsR_abs := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 2 2 hx hy hR_cont.abs
    (supNormI (partialDerivXX g) * (1 + x₁ ^ 2) + supNormI (partialDerivYY g) * (1 + y₁ ^ 2))
    fun p hp ↦ by rw [abs_abs]; exact (hR_bound p hp).trans (hQ_dom p hp)
  have hsT₁₂ := summable_inner_and_outer_add a n₁ n₂ hT₁_cont hT₂_cont hsT₁ hsT₂
  have hdecomp : (fun p : ℝ × ℝ ↦ g p - g (x₁, y₁)) = fun p ↦ (T₁ p + T₂ p) + R p := by
    ext p; dsimp only [T₁, T₂, R, Rx, Ry]; ring
  have hKT₁ : baskakovKantorovich2D a n₁ n₂ T₁ x y = 0 := by
    dsimp only [T₁]
    rw [baskakovKantorovich2D_mul_split a n₁ n₂ (fun u ↦ u - x₁)
      (fun v ↦ partialDerivX g (x₁, v)) x y,
      baskakovKantorovich1D_sub_shiftedPoint ha n₁ hx, zero_mul]
  have hKT₂ : baskakovKantorovich2D a n₁ n₂ T₂ x y = 0 := by
    dsimp only [T₂]
    rw [baskakovKantorovich2D_mul_split a n₁ n₂ (fun _ ↦ (1 : ℝ))
      (fun v ↦ partialDerivY g (x₁, y₁) * (v - y₁)) x y,
      baskakovKantorovich1D_smul, baskakovKantorovich1D_sub_shiftedPoint ha n₂ hy,
      mul_zero, mul_zero]
  have hKeq : baskakovKantorovich2D a n₁ n₂ (fun p ↦ g p - g (x₁, y₁)) x y =
      baskakovKantorovich2D a n₁ n₂ R x y := by
    rw [hdecomp, baskakovKantorovich2D_add a n₁ n₂ hT₁₂_cont hR_cont
      hsT₁₂.1 hsR.1 hsT₁₂.2 hsR.2,
      baskakovKantorovich2D_add a n₁ n₂ hT₁_cont hT₂_cont hsT₁.1 hsT₂.1 hsT₁.2 hsT₂.2,
      hKT₁, hKT₂, zero_add, zero_add]
  rw [hKeq]
  let Q₁ : ℝ × ℝ → ℝ := fun p ↦ supNormI (partialDerivXX g) * (p.1 - x₁) ^ 2
  let Q₂ : ℝ × ℝ → ℝ := fun p ↦ supNormI (partialDerivYY g) * (p.2 - y₁) ^ 2
  have hQ₁_cont : ContinuousOn Q₁ quadrantI := (by fun_prop : Continuous Q₁).continuousOn
  have hQ₂_cont : ContinuousOn Q₂ quadrantI := (by fun_prop : Continuous Q₂).continuousOn
  have hQ₁₂_cont : ContinuousOn (fun p ↦ Q₁ p + Q₂ p) quadrantI := hQ₁_cont.add hQ₂_cont
  have hsQ₁ := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 2 0 hx hy hQ₁_cont
    (supNormI (partialDerivXX g) * (1 + x₁ ^ 2)) fun p hp ↦ by
      have hu := (mem_quadrantI.mp hp).1
      dsimp only [Q₁]
      rw [abs_of_nonneg (mul_nonneg (supNormI_nonneg _) (sq_nonneg _)),
        inv_weight1D, inv_weight1D, pow_zero]
      have hsq1 : (p.1 - x₁) ^ 2 ≤ (1 + x₁ ^ 2) * (1 + p.1 ^ 2) := by
        nlinarith [mul_nonneg hu hx₁, sq_nonneg (p.1 * x₁)]
      nlinarith [mul_le_mul_of_nonneg_left hsq1 (supNormI_nonneg (partialDerivXX g)),
        supNormI_nonneg (partialDerivXX g)]
  have hsQ₂ := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 0 2 hx hy hQ₂_cont
    (supNormI (partialDerivYY g) * (1 + y₁ ^ 2)) fun p hp ↦ by
      have hv := (mem_quadrantI.mp hp).2
      dsimp only [Q₂]
      rw [abs_of_nonneg (mul_nonneg (supNormI_nonneg _) (sq_nonneg _)),
        inv_weight1D, inv_weight1D, pow_zero]
      have hsq2 : (p.2 - y₁) ^ 2 ≤ (1 + y₁ ^ 2) * (1 + p.2 ^ 2) := by
        nlinarith [mul_nonneg hv hy₁, sq_nonneg (p.2 * y₁)]
      nlinarith [mul_le_mul_of_nonneg_left hsq2 (supNormI_nonneg (partialDerivYY g)),
        supNormI_nonneg (partialDerivYY g)]
  have hsQ := summable_inner_and_outer_add a n₁ n₂ hQ₁_cont hQ₂_cont hsQ₁ hsQ₂
  have hKQ₁ : baskakovKantorovich2D a n₁ n₂ Q₁ x y ≤
      supNormI (partialDerivXX g) * (deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1)) := by
    dsimp only [Q₁]
    rw [baskakovKantorovich2D_smul,
      baskakovKantorovich2D_fst a n₁ n₂ (fun u ↦ (u - x₁) ^ 2) x hy]
    exact mul_le_mul_of_nonneg_left
      (baskakovKantorovich1D_sq_sub_shiftedPoint_le ha n₁ hx) (supNormI_nonneg _)
  have hKQ₂ : baskakovKantorovich2D a n₁ n₂ Q₂ x y ≤
      supNormI (partialDerivYY g) * (deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1)) := by
    dsimp only [Q₂]
    rw [baskakovKantorovich2D_smul,
      baskakovKantorovich2D_snd a n₁ n₂ (fun v ↦ (v - y₁) ^ 2) hx y]
    exact mul_le_mul_of_nonneg_left
      (baskakovKantorovich1D_sq_sub_shiftedPoint_le ha n₂ hy) (supNormI_nonneg _)
  have hxx_le : supNormI (partialDerivXX g) ≤ normCB2 g := by
    rw [normCB2_def]
    linarith [supNormI_nonneg g, supNormI_nonneg (partialDerivX g),
      supNormI_nonneg (partialDerivY g), supNormI_nonneg (partialDerivYY g)]
  have hyy_le : supNormI (partialDerivYY g) ≤ normCB2 g := by
    rw [normCB2_def]
    linarith [supNormI_nonneg g, supNormI_nonneg (partialDerivX g),
      supNormI_nonneg (partialDerivXX g), supNormI_nonneg (partialDerivY g)]
  have hd1 : 0 ≤ deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1) :=
    div_nonneg (deltaSqBaskakov_nonneg a n₁ x) (by positivity)
  have hd2 : 0 ≤ deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1) :=
    div_nonneg (deltaSqBaskakov_nonneg a n₂ y) (by positivity)
  calc
    |baskakovKantorovich2D a n₁ n₂ R x y|
        ≤ baskakovKantorovich2D a n₁ n₂ (fun p ↦ |R p|) x y :=
          abs_baskakovKantorovich2D_le ha n₁ n₂ hx hy hR_cont hsR_abs.1 hsR_abs.2
    _ ≤ baskakovKantorovich2D a n₁ n₂ (fun p ↦ Q₁ p + Q₂ p) x y :=
          baskakovKantorovich2D_mono ha n₁ n₂ hx hy hR_cont.abs hQ₁₂_cont
            hsR_abs.1 hsQ.1 hsR_abs.2 hsQ.2 hR_bound
    _ = baskakovKantorovich2D a n₁ n₂ Q₁ x y + baskakovKantorovich2D a n₁ n₂ Q₂ x y :=
          baskakovKantorovich2D_add a n₁ n₂ hQ₁_cont hQ₂_cont hsQ₁.1 hsQ₂.1 hsQ₁.2 hsQ₂.2
    _ ≤ supNormI (partialDerivXX g) * (deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1)) +
          supNormI (partialDerivYY g) * (deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1)) :=
          add_le_add hKQ₁ hKQ₂
    _ ≤ normCB2 g * (deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1)) +
          normCB2 g * (deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right hxx_le hd1)
            (mul_le_mul_of_nonneg_right hyy_le hd2)
    _ = peetreScale a n₁ n₂ x y * normCB2 g := by rw [peetreScale_def]; ring
    _ ≤ 2 * peetreScale a n₁ n₂ x y * normCB2 g := by
          nlinarith [peetreScale_nonneg a n₁ n₂ x y, normCB2_nonneg g]

private lemma isCB2_zero : IsCB2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) := by
  have hcb0 : IsBoundedUniformContinuous (fun _ : ℝ × ℝ ↦ (0 : ℝ)) :=
    { bounded := isBounded_of_forall_le (M := 0) fun _ _ ↦ by simp
      uniformContinuousOn := uniformContinuous_const.uniformContinuousOn }
  have hdx : partialDerivX (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext p; simp [partialDerivX_def]
  have hdy : partialDerivY (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext p; simp [partialDerivY_def]
  have hdxx : partialDerivXX (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    rw [partialDerivXX_def, hdx, hdx]
  have hdyy : partialDerivYY (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    rw [partialDerivYY_def, hdy, hdy]
  exact
    { toIsBoundedUniformContinuous := hcb0
      diffX := fun _ _ ↦ differentiableWithinAt_const 0
      diffXX := fun _ _ ↦ by rw [hdx]; exact differentiableWithinAt_const 0
      diffY := fun _ _ ↦ differentiableWithinAt_const 0
      diffYY := fun _ _ ↦ by rw [hdy]; exact differentiableWithinAt_const 0
      cb_x := by rw [hdx]; exact hcb0
      cb_xx := by rw [hdxx]; exact hcb0
      cb_y := by rw [hdy]; exact hcb0
      cb_yy := by rw [hdyy]; exact hcb0 }

/-- Local approximation estimate in $C_B(I)$ via Peetre's $K$-functional and the complete
modulus of continuity: for $a \ge 0$, $f \in C_B(I)$, $n_1, n_2 \in \mathbb{N}$, and $x, y \ge 0$,
$|K_{n_1,n_2}^a(f; x, y) - f(x, y)| \le 4 \mathcal{K}(f; M_{n_1,n_2}(x, y))
+ \omega\left(f; \sqrt{\left(\frac{-x + \frac{ax}{1+x} + \frac{1}{2}}{n_1+1}\right)^2
+ \left(\frac{-y + \frac{ay}{1+y} + \frac{1}{2}}{n_2+1}\right)^2}\right)$. -/
theorem abs_baskakovKantorovich2D_sub_le_peetreKFunctional {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ × ℝ → ℝ} (hf : IsBoundedUniformContinuous f) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| ≤
      4 * peetreKFunctional f (peetreScale a n₁ n₂ x y) +
        completeModulus2D f (Real.sqrt
          ((((-x + a * x / (1 + x) + 1 / 2) / ((n₁ : ℝ) + 1)) ^ 2) +
            (((-y + a * y / (1 + y) + 1 / 2) / ((n₂ : ℝ) + 1)) ^ 2))) := by
  set x₁ := shiftedPoint1D a n₁ x
  set y₁ := shiftedPoint1D a n₂ y
  have hx₁ : 0 ≤ x₁ := shiftedPoint1D_nonneg ha n₁ hx
  have hy₁ : 0 ≤ y₁ := shiftedPoint1D_nonneg ha n₂ hy
  set ω := completeModulus2D f (Real.sqrt
    ((((-x + a * x / (1 + x) + 1 / 2) / ((n₁ : ℝ) + 1)) ^ 2) +
      (((-y + a * y / (1 + y) + 1 / 2) / ((n₂ : ℝ) + 1)) ^ 2)))
  have hmod : |f (x₁, y₁) - f (x, y)| ≤ ω := by
    have hdist := abs_sub_le_completeModulus2D_dist hf hx₁ hy₁ hx hy
    rwa [shiftedPoint1D_sub, shiftedPoint1D_sub] at hdist
  have hfor : ∀ g : ℝ × ℝ → ℝ, IsCB2 g →
      (|baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| - ω) / 4 ≤
        supNormI (fun p ↦ f p - g p) + peetreScale a n₁ n₂ x y * normCB2 g := fun g hg ↦ by
    have hfg : IsBoundedUniformContinuous (fun p ↦ f p - g p) :=
      isBoundedUniformContinuous_sub hf hg.toIsBoundedUniformContinuous
    have hlin : auxOperator2D a n₁ n₂ (fun p ↦ f p - g p) x y +
        auxOperator2D a n₁ n₂ g x y = auxOperator2D a n₁ n₂ f x y := by
      rw [auxOperator2D_def, auxOperator2D_def, auxOperator2D_def,
        baskakovKantorovich2D_sub_of_isBoundedUniformContinuous ha hf
          hg.toIsBoundedUniformContinuous n₁ n₂ hx hy]
      ring
    have hsplit : baskakovKantorovich2D a n₁ n₂ f x y - f (x, y) =
        auxOperator2D a n₁ n₂ (fun p ↦ f p - g p) x y +
          (auxOperator2D a n₁ n₂ g x y - g (x, y)) +
          (g (x, y) - f (x, y)) + (f (x₁, y₁) - f (x, y)) := by
      have h1 : auxOperator2D a n₁ n₂ f x y - f (x, y) + (f (x₁, y₁) - f (x, y)) =
          baskakovKantorovich2D a n₁ n₂ f x y - f (x, y) := by
        rw [auxOperator2D_def]; ring
      linarith
    have h1 := abs_auxOperator2D_le ha hfg n₁ n₂ hx hy
    have h2 := abs_auxOperator2D_sub_le_of_isCB2 ha hg n₁ n₂ hx hy
    have h3 : |g (x, y) - f (x, y)| ≤ supNormI (fun p ↦ f p - g p) := by
      rw [abs_sub_comm]
      exact abs_le_supNormI hfg.bounded (mk_mem_quadrantI hx hy)
    have htri : |baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| ≤
        |auxOperator2D a n₁ n₂ (fun p ↦ f p - g p) x y| +
          |auxOperator2D a n₁ n₂ g x y - g (x, y)| +
          |g (x, y) - f (x, y)| + |f (x₁, y₁) - f (x, y)| := by
      rw [hsplit]
      linarith [
        abs_add_le (auxOperator2D a n₁ n₂ (fun p ↦ f p - g p) x y +
          (auxOperator2D a n₁ n₂ g x y - g (x, y)) + (g (x, y) - f (x, y)))
          (f (x₁, y₁) - f (x, y)),
        abs_add_le (auxOperator2D a n₁ n₂ (fun p ↦ f p - g p) x y +
          (auxOperator2D a n₁ n₂ g x y - g (x, y))) (g (x, y) - f (x, y)),
        abs_add_le (auxOperator2D a n₁ n₂ (fun p ↦ f p - g p) x y)
          (auxOperator2D a n₁ n₂ g x y - g (x, y))]
    have hnn : 0 ≤ peetreScale a n₁ n₂ x y * normCB2 g :=
      mul_nonneg (peetreScale_nonneg a n₁ n₂ x y) (normCB2_nonneg g)
    linarith
  have hinf : (|baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| - ω) / 4 ≤
      peetreKFunctional f (peetreScale a n₁ n₂ x y) := by
    rw [peetreKFunctional_def]
    refine le_csInf (Set.Nonempty.image _ ⟨fun _ ↦ 0, isCB2_zero⟩) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hfor g hg
  linarith

/-- Local approximation estimate in $C_B(I)$ via the second-order modulus of continuity
$\omega_2$ and complete modulus $\omega$: there exists a universal constant $M \ge 0$ such that
for all $a \ge 0$, $f \in C_B(I)$, $n_1, n_2 \in \mathbb{N}$, and $x, y \ge 0$,
$|K_{n_1,n_2}^a(f; x, y) - f(x, y)| \le M\{\omega_2(f; \sqrt{M_{n_1,n_2}(x, y)})
+ \min(1, M_{n_1,n_2}(x, y)) \|f\|_{C_B(I)}\} + \omega(f; \dots)$. -/
theorem abs_baskakovKantorovich2D_sub_le_secondModulus2D :
    ∃ M ≥ 0, ∀ {a : ℝ}, 0 ≤ a → ∀ {f : ℝ × ℝ → ℝ}, IsBoundedUniformContinuous f →
      ∀ n₁ n₂ : ℕ, ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        |baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| ≤
          M * (secondModulus2D f (Real.sqrt (peetreScale a n₁ n₂ x y)) +
            min 1 (peetreScale a n₁ n₂ x y) * supNormI f) +
          completeModulus2D f (Real.sqrt
            ((((-x + a * x / (1 + x) + 1 / 2) / ((n₁ : ℝ) + 1)) ^ 2) +
              (((-y + a * y / (1 + y) + 1 / 2) / ((n₂ : ℝ) + 1)) ^ 2))) := by
  rcases peetreKFunctional_le_secondModulus2D with ⟨M₁, hM₁_pos, hM₁⟩
  refine ⟨4 * M₁, by linarith, fun {a} ha {f} hf n₁ n₂ {x y} hx hy ↦ ?_⟩
  have h1 := abs_baskakovKantorovich2D_sub_le_peetreKFunctional ha hf n₁ n₂ hx hy
  have h2 := hM₁ f hf (peetreScale a n₁ n₂ x y) (peetreScale_pos ha n₁ n₂ x y)
  linarith

/-- Specialization of the second-order modulus local approximation estimate to $f \in C_B^2(I)$
with the $C_B^2(I)$ norm $\|f\|_{C_B^2(I)}$. -/
theorem abs_baskakovKantorovich2D_sub_le_secondModulus2D_of_isCB2 :
    ∃ M ≥ 0, ∀ {a : ℝ}, 0 ≤ a → ∀ {f : ℝ × ℝ → ℝ}, IsCB2 f →
      ∀ n₁ n₂ : ℕ, ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        |baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| ≤
          M * (secondModulus2D f (Real.sqrt (peetreScale a n₁ n₂ x y)) +
            min 1 (peetreScale a n₁ n₂ x y) * normCB2 f) +
          completeModulus2D f (Real.sqrt
            ((((-x + a * x / (1 + x) + 1 / 2) / ((n₁ : ℝ) + 1)) ^ 2) +
              (((-y + a * y / (1 + y) + 1 / 2) / ((n₂ : ℝ) + 1)) ^ 2))) := by
  rcases abs_baskakovKantorovich2D_sub_le_secondModulus2D with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun {a} ha {f} hf n₁ n₂ {x y} hx hy ↦ ?_⟩
  have h1 := hbound ha hf.toIsBoundedUniformContinuous n₁ n₂ hx hy
  have hnorm : supNormI f ≤ normCB2 f := by
    rw [normCB2_def]
    linarith [supNormI_nonneg (partialDerivX f), supNormI_nonneg (partialDerivXX f),
      supNormI_nonneg (partialDerivY f), supNormI_nonneg (partialDerivYY f)]
  have hmin : 0 ≤ min 1 (peetreScale a n₁ n₂ x y) :=
    le_min zero_le_one (peetreScale_nonneg a n₁ n₂ x y)
  have hm := mul_le_mul_of_nonneg_left hnorm hmin
  nlinarith

/-! ### Section 4.2: Rate of Convergence and Pointwise Convergence -/

/-- Weighted rate of convergence on $C_{\gamma_1,\gamma_2}^1(I)$: for $a \ge 0$ and
$\gamma_1, \gamma_2 \in \mathbb{N}$, there exists $M_5 > 0$ such that for every
$f \in C_{\gamma_1,\gamma_2}^1(I)$, all $n_1, n_2 \in \mathbb{N}$, and all $x, y \ge 0$,
$\omega_{\gamma_1,\gamma_2}(x, y) |K_{n_1,n_2}^a(f; x, y) - f(x, y)|
\le M_5 \left\{\|f_x\|_{\gamma_1,\gamma_2} \frac{\delta_{n_1}^a(x)}{\sqrt{n_1+1}}
+ \|f_y\|_{\gamma_1,\gamma_2} \frac{\delta_{n_2}^a(y)}{\sqrt{n_2+1}}\right\}$. -/
theorem weight2D_mul_abs_baskakovKantorovich2D_sub_le_of_isWeightedC1 {a : ℝ} (ha : 0 ≤ a)
    (γ₁ γ₂ : ℕ) :
    ∃ M₅ > 0, ∀ {f : ℝ × ℝ → ℝ}, IsWeightedC1 γ₁ γ₂ f → ∀ n₁ n₂ : ℕ,
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        weight2D γ₁ γ₂ x y * |baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| ≤
          M₅ * (weightedNorm γ₁ γ₂ (partialDerivX f) *
              (deltaBaskakov a n₁ x / Real.sqrt ((n₁ : ℝ) + 1)) +
            weightedNorm γ₁ γ₂ (partialDerivY f) *
              (deltaBaskakov a n₂ y / Real.sqrt ((n₂ : ℝ) + 1))) := by
  rcases weight1D_mul_baskakovKantorovich1D_inv_weight1D_le ha γ₂ with ⟨M_w2, hMw2_pos, hMw2⟩
  rcases weight1D_mul_baskakovKantorovich1D_abs_sub_div_weight1D_le ha γ₁ with ⟨M₆, hM₆_pos, hM₆⟩
  rcases weight1D_mul_baskakovKantorovich1D_abs_sub_div_weight1D_le ha γ₂ with ⟨M₇, hM₇_pos, hM₇⟩
  set M₅ := max (M_w2 * (M₆ + 1)) (M₇ + 1)
  have hM₅_pos : 0 < M₅ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨M₅, hM₅_pos, fun {f} hf n₁ n₂ {x y} hx hy ↦ ?_⟩
  have hsf := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ γ₁ γ₂ hx hy hf.continuousOn
    (weightedNorm γ₁ γ₂ f) fun p hp ↦ by
      have h := abs_le_weightedNorm_div_weight2D hf.bounded
        (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2
      refine h.trans_eq ?_
      rw [weight2D_def, div_eq_mul_inv, mul_inv]; ring
  have hsc := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ 0 0 hx hy
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ f (x, y)) quadrantI) |f (x, y)|
    fun _ _ ↦ by
      simp only [inv_weight1D, pow_zero]; nlinarith [abs_nonneg (f (x, y))]
  have hsub_eq : baskakovKantorovich2D a n₁ n₂ f x y - f (x, y) =
      baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - f (x, y)) x y := by
    rw [baskakovKantorovich2D_sub a n₁ n₂ hf.continuousOn continuousOn_const
      hsf.1 hsc.1 hsf.2 hsc.2, baskakovKantorovich2D_const a n₁ n₂ (f (x, y)) hx hy]
  rw [hsub_eq]
  set Cx := weightedNorm γ₁ γ₂ (partialDerivX f)
  set Cy := weightedNorm γ₁ γ₂ (partialDerivY f)
  have hCx_nn : 0 ≤ Cx := weightedNorm_nonneg γ₁ γ₂ (partialDerivX f)
  have hCy_nn : 0 ≤ Cy := weightedNorm_nonneg γ₁ γ₂ (partialDerivY f)
  let B₁ : ℝ × ℝ → ℝ := fun p ↦ (Cx * (|p.1 - x| / weight1D γ₁ p.1)) * (weight1D γ₂ p.2)⁻¹
  let B₂ : ℝ × ℝ → ℝ := fun p ↦
    (Cx * (weight1D γ₁ x)⁻¹ * |p.1 - x|) * (weight1D γ₂ p.2)⁻¹
  let B₃ : ℝ × ℝ → ℝ := fun p ↦ (Cy * (weight1D γ₁ x)⁻¹) * (|p.2 - y| / weight1D γ₂ p.2)
  let B₄ : ℝ × ℝ → ℝ := fun p ↦
    (Cy * (weight1D γ₁ x)⁻¹ * (weight1D γ₂ y)⁻¹) * |p.2 - y|
  have hpt_bound : ∀ p ∈ quadrantI,
      |f p - f (x, y)| ≤ (B₁ p + B₂ p) + (B₃ p + B₄ p) := fun p hp ↦ by
    have ht := (mem_quadrantI.mp hp).1
    have hz := (mem_quadrantI.mp hp).2
    have hsplit : f p - f (x, y) =
        (∫ u in x..p.1, partialDerivX f (u, p.2)) + (∫ v in y..p.2, partialDerivY f (x, v)) :=
      sub_eq_integral_partialDeriv_of_isWeightedC1 hf ht hz hx hy
    rw [hsplit]
    refine (abs_add_le _ _).trans
      ((add_le_add (abs_integral_partialDerivX_le hf ht hz hx)
        (abs_integral_partialDerivY_le hf hz hx hy)).trans_eq ?_)
    dsimp only [B₁, B₂, B₃, B₄]
    simp only [weight2D_def, mul_inv, div_eq_mul_inv]
    ring
  have hcont_w1 : Continuous (fun t : ℝ ↦ (weight1D γ₁ t)⁻¹) := by
    simp_rw [inv_weight1D]; fun_prop
  have hcont_w2 : Continuous (fun z : ℝ ↦ (weight1D γ₂ z)⁻¹) := by
    simp_rw [inv_weight1D]; fun_prop
  have hcont_abs_x : Continuous (fun t : ℝ ↦ |t - x|) := by fun_prop
  have hcont_abs_y : Continuous (fun z : ℝ ↦ |z - y|) := by fun_prop
  have hcont_adw1 : Continuous (fun t : ℝ ↦ |t - x| / weight1D γ₁ t) := by
    simp_rw [div_eq_mul_inv]; exact hcont_abs_x.mul hcont_w1
  have hcont_adw2 : Continuous (fun z : ℝ ↦ |z - y| / weight1D γ₂ z) := by
    simp_rw [div_eq_mul_inv]; exact hcont_abs_y.mul hcont_w2
  have hB₁_cont : ContinuousOn B₁ quadrantI :=
    ((continuous_const.mul (hcont_adw1.comp continuous_fst)).mul
      (hcont_w2.comp continuous_snd)).continuousOn
  have hB₂_cont : ContinuousOn B₂ quadrantI :=
    ((continuous_const.mul (hcont_abs_x.comp continuous_fst)).mul
      (hcont_w2.comp continuous_snd)).continuousOn
  have hB₃_cont : ContinuousOn B₃ quadrantI :=
    (continuous_const.mul (hcont_adw2.comp continuous_snd)).continuousOn
  have hB₄_cont : ContinuousOn B₄ quadrantI :=
    (continuous_const.mul (hcont_abs_y.comp continuous_snd)).continuousOn
  have hB₁₂_cont : ContinuousOn (fun p ↦ B₁ p + B₂ p) quadrantI := hB₁_cont.add hB₂_cont
  have hB₃₄_cont : ContinuousOn (fun p ↦ B₃ p + B₄ p) quadrantI := hB₃_cont.add hB₄_cont
  have hB_cont : ContinuousOn (fun p ↦ (B₁ p + B₂ p) + (B₃ p + B₄ p)) quadrantI :=
    hB₁₂_cont.add hB₃₄_cont
  have hsB₁ := summable_inner_and_outer_of_dominated ha n₁ n₂ hx hy hB₁_cont
    (g₁ := fun t ↦ Cx * (|t - x| / weight1D γ₁ t)) (g₂ := fun z ↦ (weight1D γ₂ z)⁻¹)
    (continuous_const.mul hcont_adw1).continuousOn hcont_w2.continuousOn
    (summable_baskakovWeight1D_smul
      (summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub_div_weight1D ha n₁ γ₁ hx) Cx)
    (summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy)
    fun p hp ↦ by
      dsimp only [B₁]
      rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg hCx_nn (div_nonneg (abs_nonneg _) (weight1D_nonneg γ₁ (mem_quadrantI.mp hp).1)))
        (inv_nonneg.mpr (weight1D_nonneg γ₂ (mem_quadrantI.mp hp).2)))]
  have hsB₂ := summable_inner_and_outer_of_dominated ha n₁ n₂ hx hy hB₂_cont
    (g₁ := fun t ↦ Cx * (weight1D γ₁ x)⁻¹ * |t - x|) (g₂ := fun z ↦ (weight1D γ₂ z)⁻¹)
    (continuous_const.mul hcont_abs_x).continuousOn hcont_w2.continuousOn
    (summable_baskakovWeight1D_smul
      (summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub ha n₁ hx) _)
    (summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy)
    fun p hp ↦ by
      dsimp only [B₂]
      rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg hCx_nn (inv_nonneg.mpr (weight1D_nonneg γ₁ hx))) (abs_nonneg _))
        (inv_nonneg.mpr (weight1D_nonneg γ₂ (mem_quadrantI.mp hp).2)))]
  have hs_const1 : Summable (fun k₁ : ℕ ↦
      baskakovWeight1D a n₁ k₁ x * kantorovichCellAvg1D n₁ k₁ (fun _ ↦ Cy * (weight1D γ₁ x)⁻¹)) :=
    by
      simp_rw [kantorovichCellAvg1D_const]
      exact (summable_baskakovWeight1D a n₁ hx).mul_right _
  have hs_const2 : Summable (fun k₁ : ℕ ↦
      baskakovWeight1D a n₁ k₁ x *
        kantorovichCellAvg1D n₁ k₁ (fun _ ↦ Cy * (weight1D γ₁ x)⁻¹ * (weight1D γ₂ y)⁻¹)) := by
    simp_rw [kantorovichCellAvg1D_const]
    exact (summable_baskakovWeight1D a n₁ hx).mul_right _
  have hsB₃ := summable_inner_and_outer_of_dominated ha n₁ n₂ hx hy hB₃_cont
    (g₁ := fun _ ↦ Cy * (weight1D γ₁ x)⁻¹) (g₂ := fun z ↦ |z - y| / weight1D γ₂ z)
    continuousOn_const hcont_adw2.continuousOn hs_const1
    (summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub_div_weight1D ha n₂ γ₂ hy)
    fun p hp ↦ by
      dsimp only [B₃]
      rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg hCy_nn (inv_nonneg.mpr (weight1D_nonneg γ₁ hx)))
        (div_nonneg (abs_nonneg _) (weight1D_nonneg γ₂ (mem_quadrantI.mp hp).2)))]
  have hsB₄ := summable_inner_and_outer_of_dominated ha n₁ n₂ hx hy hB₄_cont
    (g₁ := fun _ ↦ Cy * (weight1D γ₁ x)⁻¹ * (weight1D γ₂ y)⁻¹) (g₂ := fun z ↦ |z - y|)
    continuousOn_const hcont_abs_y.continuousOn hs_const2
    (summable_baskakovWeight1D_kantorovichCellAvg1D_abs_sub ha n₂ hy)
    fun _ _ ↦ by
      dsimp only [B₄]
      rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg hCy_nn (inv_nonneg.mpr (weight1D_nonneg γ₁ hx)))
          (inv_nonneg.mpr (weight1D_nonneg γ₂ hy)))
        (abs_nonneg _))]
  have hs12 := summable_inner_and_outer_add a n₁ n₂ hB₁_cont hB₂_cont hsB₁ hsB₂
  have hs34 := summable_inner_and_outer_add a n₁ n₂ hB₃_cont hB₄_cont hsB₃ hsB₄
  have hsB := summable_inner_and_outer_add a n₁ n₂ hB₁₂_cont hB₃₄_cont hs12 hs34
  have hdiff_cont : ContinuousOn (fun p ↦ f p - f (x, y)) quadrantI :=
    hf.continuousOn.sub continuousOn_const
  have hs_abs := summable_inner_and_outer_of_weight2D_bound ha n₁ n₂ γ₁ γ₂ hx hy hdiff_cont.abs
    (weightedNorm γ₁ γ₂ f + |f (x, y)|) fun p hp ↦ by
      have hu := (mem_quadrantI.mp hp).1
      have hv := (mem_quadrantI.mp hp).2
      rw [abs_abs]
      have h1 : |f p| ≤ weightedNorm γ₁ γ₂ f * (weight1D γ₁ p.1)⁻¹ * (weight1D γ₂ p.2)⁻¹ := by
        have h := abs_le_weightedNorm_div_weight2D hf.bounded hu hv
        refine h.trans_eq ?_
        rw [weight2D_def, div_eq_mul_inv, mul_inv]; ring
      have hw1 : (1 : ℝ) ≤ (weight1D γ₁ p.1)⁻¹ := by
        rw [inv_weight1D]; linarith [pow_nonneg hu γ₁]
      have hw2 : (1 : ℝ) ≤ (weight1D γ₂ p.2)⁻¹ := by
        rw [inv_weight1D]; linarith [pow_nonneg hv γ₂]
      have h2 : |f (x, y)| ≤ |f (x, y)| * (weight1D γ₁ p.1)⁻¹ * (weight1D γ₂ p.2)⁻¹ := by
        have hm1 : |f (x, y)| ≤ |f (x, y)| * (weight1D γ₁ p.1)⁻¹ :=
          le_mul_of_one_le_right (abs_nonneg _) hw1
        exact hm1.trans (le_mul_of_one_le_right (by positivity) hw2)
      linarith [abs_sub (f p) (f (x, y))]
  have hK_le : |baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - f (x, y)) x y| ≤
      baskakovKantorovich2D a n₁ n₂ B₁ x y + baskakovKantorovich2D a n₁ n₂ B₂ x y +
        baskakovKantorovich2D a n₁ n₂ B₃ x y + baskakovKantorovich2D a n₁ n₂ B₄ x y := by
    calc
      |baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - f (x, y)) x y|
          ≤ baskakovKantorovich2D a n₁ n₂ (fun p ↦ |f p - f (x, y)|) x y :=
            abs_baskakovKantorovich2D_le ha n₁ n₂ hx hy hdiff_cont hs_abs.1 hs_abs.2
      _ ≤ baskakovKantorovich2D a n₁ n₂ (fun p ↦ (B₁ p + B₂ p) + (B₃ p + B₄ p)) x y :=
            baskakovKantorovich2D_mono ha n₁ n₂ hx hy hdiff_cont.abs hB_cont
              hs_abs.1 hsB.1 hs_abs.2 hsB.2 hpt_bound
      _ = (baskakovKantorovich2D a n₁ n₂ B₁ x y + baskakovKantorovich2D a n₁ n₂ B₂ x y) +
            (baskakovKantorovich2D a n₁ n₂ B₃ x y + baskakovKantorovich2D a n₁ n₂ B₄ x y) := by
            rw [baskakovKantorovich2D_add a n₁ n₂ hB₁₂_cont hB₃₄_cont
                hs12.1 hs34.1 hs12.2 hs34.2,
              baskakovKantorovich2D_add a n₁ n₂ hB₁_cont hB₂_cont hsB₁.1 hsB₂.1 hsB₁.2 hsB₂.2,
              baskakovKantorovich2D_add a n₁ n₂ hB₃_cont hB₄_cont hsB₃.1 hsB₄.1 hsB₃.2 hsB₄.2]
      _ = _ := by ring
  have hw1_ne : weight1D γ₁ x ≠ 0 := ne_of_gt (weight1D_pos γ₁ hx)
  have hw2_ne : weight1D γ₂ y ≠ 0 := ne_of_gt (weight1D_pos γ₂ hy)
  have hw1_nn : 0 ≤ weight1D γ₁ x := weight1D_nonneg γ₁ hx
  set δ₁ := deltaBaskakov a n₁ x / Real.sqrt ((n₁ : ℝ) + 1)
  set δ₂ := deltaBaskakov a n₂ y / Real.sqrt ((n₂ : ℝ) + 1)
  have hδ₁_nn : 0 ≤ δ₁ := div_nonneg (deltaBaskakov_nonneg a n₁ x) (Real.sqrt_nonneg _)
  have hδ₂_nn : 0 ≤ δ₂ := div_nonneg (deltaBaskakov_nonneg a n₂ y) (Real.sqrt_nonneg _)
  have hKa1_nn : 0 ≤ baskakovKantorovich1D a n₁ (fun t ↦ |t - x| / weight1D γ₁ t) x :=
    baskakovKantorovich1D_nonneg ha n₁ hx fun t ht ↦
      div_nonneg (abs_nonneg _) (weight1D_nonneg γ₁ ht)
  have hKabs1_nn : 0 ≤ baskakovKantorovich1D a n₁ (fun t ↦ |t - x|) x :=
    baskakovKantorovich1D_nonneg ha n₁ hx fun _ _ ↦ abs_nonneg _
  have hT1 : weight2D γ₁ γ₂ x y * baskakovKantorovich2D a n₁ n₂ B₁ x y ≤
      Cx * (M_w2 * M₆) * δ₁ := by
    dsimp only [B₁]
    rw [baskakovKantorovich2D_mul_split a n₁ n₂ (fun t ↦ Cx * (|t - x| / weight1D γ₁ t))
      (fun z ↦ (weight1D γ₂ z)⁻¹) x y, baskakovKantorovich1D_smul, weight2D_def]
    have hrew : weight1D γ₁ x * weight1D γ₂ y *
        (Cx * baskakovKantorovich1D a n₁ (fun t ↦ |t - x| / weight1D γ₁ t) x *
          baskakovKantorovich1D a n₂ (fun z ↦ (weight1D γ₂ z)⁻¹) y) =
        Cx * ((weight1D γ₂ y * baskakovKantorovich1D a n₂ (fun z ↦ (weight1D γ₂ z)⁻¹) y) *
          (weight1D γ₁ x * baskakovKantorovich1D a n₁ (fun t ↦ |t - x| / weight1D γ₁ t) x)) := by
      ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (hMw2 n₂ hy) (hM₆ n₁ hx)
        (mul_nonneg hw1_nn hKa1_nn) (le_of_lt hMw2_pos)) hCx_nn).trans_eq (by ring)
  have hT2 : weight2D γ₁ γ₂ x y * baskakovKantorovich2D a n₁ n₂ B₂ x y ≤ Cx * M_w2 * δ₁ := by
    dsimp only [B₂]
    rw [baskakovKantorovich2D_mul_split a n₁ n₂ (fun t ↦ Cx * (weight1D γ₁ x)⁻¹ * |t - x|)
      (fun z ↦ (weight1D γ₂ z)⁻¹) x y, baskakovKantorovich1D_smul, weight2D_def]
    have hrew : weight1D γ₁ x * weight1D γ₂ y *
        (Cx * (weight1D γ₁ x)⁻¹ * baskakovKantorovich1D a n₁ (fun t ↦ |t - x|) x *
          baskakovKantorovich1D a n₂ (fun z ↦ (weight1D γ₂ z)⁻¹) y) =
        Cx * ((weight1D γ₂ y * baskakovKantorovich1D a n₂ (fun z ↦ (weight1D γ₂ z)⁻¹) y) *
          baskakovKantorovich1D a n₁ (fun t ↦ |t - x|) x) := by
      field_simp [hw1_ne]
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (hMw2 n₂ hy) (baskakovKantorovich1D_abs_sub_le ha n₁ hx)
        hKabs1_nn (le_of_lt hMw2_pos)) hCx_nn).trans_eq (by ring)
  have hT3 : weight2D γ₁ γ₂ x y * baskakovKantorovich2D a n₁ n₂ B₃ x y ≤ Cy * M₇ * δ₂ := by
    dsimp only [B₃]
    rw [baskakovKantorovich2D_mul_split a n₁ n₂ (fun _ ↦ Cy * (weight1D γ₁ x)⁻¹)
      (fun z ↦ |z - y| / weight1D γ₂ z) x y, baskakovKantorovich1D_const a n₁ _ hx, weight2D_def]
    have hrew : weight1D γ₁ x * weight1D γ₂ y *
        (Cy * (weight1D γ₁ x)⁻¹ *
          baskakovKantorovich1D a n₂ (fun z ↦ |z - y| / weight1D γ₂ z) y) =
        Cy * (weight1D γ₂ y *
          baskakovKantorovich1D a n₂ (fun z ↦ |z - y| / weight1D γ₂ z) y) := by
      field_simp [hw1_ne]
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left (hM₇ n₂ hy) hCy_nn).trans_eq (by ring)
  have hT4 : weight2D γ₁ γ₂ x y * baskakovKantorovich2D a n₁ n₂ B₄ x y ≤ Cy * δ₂ := by
    dsimp only [B₄]
    rw [baskakovKantorovich2D_mul_split a n₁ n₂
      (fun _ ↦ Cy * (weight1D γ₁ x)⁻¹ * (weight1D γ₂ y)⁻¹) (fun z ↦ |z - y|) x y,
      baskakovKantorovich1D_const a n₁ _ hx, weight2D_def]
    have hrew : weight1D γ₁ x * weight1D γ₂ y *
        (Cy * (weight1D γ₁ x)⁻¹ * (weight1D γ₂ y)⁻¹ *
          baskakovKantorovich1D a n₂ (fun z ↦ |z - y|) y) =
        Cy * baskakovKantorovich1D a n₂ (fun z ↦ |z - y|) y := by
      field_simp [hw1_ne, hw2_ne]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (baskakovKantorovich1D_abs_sub_le ha n₂ hy) hCy_nn
  have hmul_le := mul_le_mul_of_nonneg_left hK_le (weight2D_nonneg γ₁ γ₂ hx hy)
  have hsum1 : Cx * (M_w2 * M₆) * δ₁ + Cx * M_w2 * δ₁ ≤ M₅ * (Cx * δ₁) := by
    have : Cx * (M_w2 * M₆) * δ₁ + Cx * M_w2 * δ₁ = (M_w2 * (M₆ + 1)) * (Cx * δ₁) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hCx_nn hδ₁_nn)
  have hsum2 : Cy * M₇ * δ₂ + Cy * δ₂ ≤ M₅ * (Cy * δ₂) := by
    have : Cy * M₇ * δ₂ + Cy * δ₂ = (M₇ + 1) * (Cy * δ₂) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hCy_nn hδ₂_nn)
  linarith

/-- Weighted rate of convergence on $C_{\gamma_1,\gamma_2}(I)$ for general $(n_1, n_2)$:
for $a \ge 0$ and $\gamma_1, \gamma_2 \in \mathbb{N}$, there exists $M_9 > 0$ such that for every
$f \in C_{\gamma_1,\gamma_2}(I)$, all $n_1, n_2 \in \mathbb{N}$, and all $x, y \ge 0$,
$\omega_{\gamma_1,\gamma_2}(x, y) |K_{n_1,n_2}^a(f; x, y) - f(x, y)| \le M_9
\omega\left(f, C_{\gamma_1,\gamma_2}; \frac{\delta_{n_1}^a(x)}{\sqrt{n_1+1}},
\frac{\delta_{n_2}^a(y)}{\sqrt{n_2+1}}\right)$. -/
theorem weight2D_mul_abs_baskakovKantorovich2D_sub_le_weightedModulus {a : ℝ} (ha : 0 ≤ a)
    (γ₁ γ₂ : ℕ) :
    ∃ M₉ > 0, ∀ {f : ℝ × ℝ → ℝ}, IsWeightedContinuous γ₁ γ₂ f → ∀ n₁ n₂ : ℕ,
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        weight2D γ₁ γ₂ x y * |baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| ≤
          M₉ * weightedModulus γ₁ γ₂ f
            (deltaBaskakov a n₁ x / Real.sqrt ((n₁ : ℝ) + 1))
            (deltaBaskakov a n₂ y / Real.sqrt ((n₂ : ℝ) + 1)) := by
  rcases abs_baskakovKantorovich2D_mul_weight2D_le ha γ₁ γ₂ with ⟨M₃, hM₃_pos, hM₃⟩
  rcases weight2D_mul_abs_baskakovKantorovich2D_sub_le_of_isWeightedC1 ha γ₁ γ₂ with
    ⟨M₅, hM₅_pos, hM₅⟩
  refine ⟨M₃ + 4 * M₅ + 1, by linarith, fun {f} hf n₁ n₂ {x y} hx hy ↦ ?_⟩
  set h := deltaBaskakov a n₁ x / Real.sqrt ((n₁ : ℝ) + 1)
  set δ := deltaBaskakov a n₂ y / Real.sqrt ((n₂ : ℝ) + 1)
  have hh : 0 < h := div_pos (deltaBaskakov_pos ha n₁ x) (Real.sqrt_pos.mpr (by positivity))
  have hδ : 0 < δ := div_pos (deltaBaskakov_pos ha n₂ y) (Real.sqrt_pos.mpr (by positivity))
  set g := steklovAverage2D f h δ
  have hg : IsWeightedC1 γ₁ γ₂ g := isWeightedC1_steklovAverage2D hf hh hδ
  have hfg : IsWeightedContinuous γ₁ γ₂ (fun p ↦ f p - g p) :=
    isWeightedContinuous_sub hf hg.toIsWeightedContinuous
  have hgf : IsWeightedContinuous γ₁ γ₂ (fun p ↦ g p - f p) :=
    isWeightedContinuous_sub hg.toIsWeightedContinuous hf
  have hsplit : baskakovKantorovich2D a n₁ n₂ f x y - f (x, y) =
      baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y +
        (baskakovKantorovich2D a n₁ n₂ g x y - g (x, y)) + (g (x, y) - f (x, y)) := by
    rw [baskakovKantorovich2D_sub_of_isWeightedContinuous ha hf hg.toIsWeightedContinuous
      n₁ n₂ hx hy]
    ring
  have htri : |baskakovKantorovich2D a n₁ n₂ f x y - f (x, y)| ≤
      |baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y| +
        |baskakovKantorovich2D a n₁ n₂ g x y - g (x, y)| + |g (x, y) - f (x, y)| := by
    rw [hsplit]
    linarith [
      abs_add_le (baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y +
        (baskakovKantorovich2D a n₁ n₂ g x y - g (x, y))) (g (x, y) - f (x, y)),
      abs_add_le (baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y)
        (baskakovKantorovich2D a n₁ n₂ g x y - g (x, y))]
  have hR1 : weight2D γ₁ γ₂ x y * |baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y| ≤
      M₃ * weightedModulus γ₁ γ₂ f h δ := by
    rw [mul_comm]
    exact (hM₃ hfg n₁ n₂ hx hy).trans
      (mul_le_mul_of_nonneg_left (weightedNorm_sub_steklovAverage2D_le hf hh hδ)
        (le_of_lt hM₃_pos))
  have hR2 : weight2D γ₁ γ₂ x y * |baskakovKantorovich2D a n₁ n₂ g x y - g (x, y)| ≤
      4 * M₅ * weightedModulus γ₁ γ₂ f h δ := by
    have h2 := hM₅ hg n₁ n₂ hx hy
    have hgx := mul_le_mul_of_nonneg_right
      (weightedNorm_partialDerivX_steklovAverage2D_le hf hh hδ) (le_of_lt hh)
    have hgy := mul_le_mul_of_nonneg_right
      (weightedNorm_partialDerivY_steklovAverage2D_le hf hh hδ) (le_of_lt hδ)
    have hgx' : 2 * h⁻¹ * weightedModulus γ₁ γ₂ f h δ * h = 2 * weightedModulus γ₁ γ₂ f h δ := by
      field_simp [ne_of_gt hh]
    have hgy' : 2 * δ⁻¹ * weightedModulus γ₁ γ₂ f h δ * δ = 2 * weightedModulus γ₁ γ₂ f h δ := by
      field_simp [ne_of_gt hδ]
    rw [hgx'] at hgx
    rw [hgy'] at hgy
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hgx hgy) (le_of_lt hM₅_pos)
    linarith
  have hR3 : weight2D γ₁ γ₂ x y * |g (x, y) - f (x, y)| ≤ weightedModulus γ₁ γ₂ f h δ := by
    rw [mul_comm]
    exact (mul_weight2D_le_weightedNorm hgf.bounded hx hy).trans
      (weightedNorm_steklovAverage2D_sub_le hf hh hδ)
  have hmul := mul_le_mul_of_nonneg_left htri (weight2D_nonneg γ₁ γ₂ hx hy)
  linarith

/-- Diagonal specialization ($n_1 = n_2 = n$) of the weighted rate of convergence on
$C_{\gamma_1,\gamma_2}(I)$. -/
theorem weight2D_mul_abs_baskakovKantorovich2D_diag_sub_le_weightedModulus {a : ℝ} (ha : 0 ≤ a)
    (γ₁ γ₂ : ℕ) :
    ∃ M₉ > 0, ∀ {f : ℝ × ℝ → ℝ}, IsWeightedContinuous γ₁ γ₂ f → ∀ n : ℕ,
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        weight2D γ₁ γ₂ x y * |baskakovKantorovich2D a n n f x y - f (x, y)| ≤
          M₉ * weightedModulus γ₁ γ₂ f
            (deltaBaskakov a n x / Real.sqrt ((n : ℝ) + 1))
            (deltaBaskakov a n y / Real.sqrt ((n : ℝ) + 1)) := by
  rcases weight2D_mul_abs_baskakovKantorovich2D_sub_le_weightedModulus ha γ₁ γ₂ with
    ⟨M₉, hM₉_pos, hM₉⟩
  exact ⟨M₉, hM₉_pos, fun {_f} hf n {_x _y} hx hy ↦ hM₉ hf n n hx hy⟩

private lemma tendsto_deltaBaskakov_div_sqrt (a x : ℝ) :
    Tendsto (fun n : ℕ ↦ deltaBaskakov a n x / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (phiBaskakov x) ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have h2 : Tendsto (fun n : ℕ ↦ (1 + a) ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnat)
  have hsq : Tendsto (fun n : ℕ ↦ deltaSqBaskakov a n x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ deltaSqBaskakov a n x / ((n : ℝ) + 1)) =
        fun n : ℕ ↦ (phiBaskakov x) ^ 2 / ((n : ℝ) + 1) +
          (1 + a) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      ext n
      rw [deltaSqBaskakov_def]
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
    rw [heq]
    simpa using h1.add h2
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (deltaSqBaskakov a n x / ((n : ℝ) + 1)))
      atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  rw [Real.sqrt_div (deltaSqBaskakov_nonneg a n x), deltaBaskakov_def]

/-- Pointwise convergence of the bivariate generalized Baskakov-Kantorovich operators on
$C_{\gamma_1,\gamma_2}(I)$: for every $a \ge 0$, $f \in C_{\gamma_1,\gamma_2}(I)$, and
$(x, y) \in I$, $\lim_{n_1, n_2 \to \infty} K_{n_1,n_2}^a(f; x, y) = f(x, y)$. -/
theorem tendsto_baskakovKantorovich2D {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : IsWeightedContinuous γ₁ γ₂ f)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun p : ℕ × ℕ ↦ baskakovKantorovich2D a p.1 p.2 f x y)
      (atTop ×ˢ atTop) (𝓝 (f (x, y))) := by
  rcases weight2D_mul_abs_baskakovKantorovich2D_sub_le_weightedModulus ha γ₁ γ₂ with
    ⟨M₉, _hM₉_pos, hM₉⟩
  let t : ℕ × ℕ → ℝ := fun p ↦ deltaBaskakov a p.1 x / Real.sqrt ((p.1 : ℝ) + 1)
  let s : ℕ × ℕ → ℝ := fun p ↦ deltaBaskakov a p.2 y / Real.sqrt ((p.2 : ℝ) + 1)
  have ht0 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 0 < t p :=
    Filter.Eventually.of_forall fun p ↦
      div_pos (deltaBaskakov_pos ha p.1 x) (Real.sqrt_pos.mpr (by positivity))
  have hs0 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 0 < s p :=
    Filter.Eventually.of_forall fun p ↦
      div_pos (deltaBaskakov_pos ha p.2 y) (Real.sqrt_pos.mpr (by positivity))
  have ht : Tendsto t (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_deltaBaskakov_div_sqrt a x).comp tendsto_fst
  have hs : Tendsto s (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_deltaBaskakov_div_sqrt a y).comp tendsto_snd
  have hmod : Tendsto (fun p : ℕ × ℕ ↦ weightedModulus γ₁ γ₂ f (t p) (s p))
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_weightedModulus_zero hf ht0 hs0 ht hs
  have hw_pos : 0 < weight2D γ₁ γ₂ x y := weight2D_pos γ₁ γ₂ hx hy
  have hupper : Tendsto
      (fun p : ℕ × ℕ ↦ (M₉ / weight2D γ₁ γ₂ x y) * weightedModulus γ₁ γ₂ f (t p) (s p))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using hmod.const_mul (M₉ / weight2D γ₁ γ₂ x y)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hupper
  rw [Real.norm_eq_abs]
  calc
    |baskakovKantorovich2D a p.1 p.2 f x y - f (x, y)|
        = (weight2D γ₁ γ₂ x y * |baskakovKantorovich2D a p.1 p.2 f x y - f (x, y)|) /
            weight2D γ₁ γ₂ x y := by field_simp [ne_of_gt hw_pos]
    _ ≤ (M₉ * weightedModulus γ₁ γ₂ f (t p) (s p)) / weight2D γ₁ γ₂ x y :=
          div_le_div_of_nonneg_right (hM₉ hf p.1 p.2 hx hy) (le_of_lt hw_pos)
    _ = (M₉ / weight2D γ₁ γ₂ x y) * weightedModulus γ₁ γ₂ f (t p) (s p) := by ring

/-- Diagonal pointwise convergence $\lim_{n \to \infty} K_{n,n}^a(f; x, y) = f(x, y)$ on
$C_{\gamma_1,\gamma_2}(I)$. -/
theorem tendsto_baskakovKantorovich2D_diag {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : IsWeightedContinuous γ₁ γ₂ f)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ baskakovKantorovich2D a n n f x y) atTop (𝓝 (f (x, y))) :=
  (tendsto_baskakovKantorovich2D ha hf hx hy).comp (tendsto_id.prodMk tendsto_id)

end Papers.arxiv_1505_06071

end
