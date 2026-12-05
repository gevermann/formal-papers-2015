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

public import Papers.arxiv_1505_06071.Modulus

/-!
# Peetre's $K$-Functional and the Butzer--Berens Inequality

This module establishes the vanishing of the weighted modulus of continuity
$\omega(f, C_{\gamma_1,\gamma_2}; t, s) \to 0$ as $(t, s) \to (0^+, 0^+)$ for
$f \in C_{\gamma_1,\gamma_2}(I)$ and the Butzer--Berens inequality (equation (4.1),
`main.tex` line 249) bounding Peetre's $K$-functional $\mathcal{K}(f; \delta)$ by the second-order
modulus of continuity $\omega_2(f; \sqrt{\delta}) + \min(1, \delta)\|f\|_{C_B(I)}$ on $C_B(I)$.
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory

/-- Convergence of the weighted modulus of continuity
$\omega(f, C_{\gamma_1,\gamma_2}; t_k, s_k) \to 0$ as $(t_k, s_k) \to (0^+, 0^+)$ for
$f \in C_{\gamma_1,\gamma_2}(I)$ (`main.tex` lines 125--128 and 473--477). -/
theorem tendsto_weightedModulus_zero {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) {α : Type*} {l : Filter α} {t s : α → ℝ}
    (ht0 : ∀ᶠ k in l, 0 < t k) (hs0 : ∀ᶠ k in l, 0 < s k)
    (ht : Tendsto t l (𝓝 0)) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun k ↦ weightedModulus γ₁ γ₂ f (t k) (s k)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hMf : 0 ≤ weightedNorm γ₁ γ₂ f := weightedNorm_nonneg γ₁ γ₂ f
  let Mf := weightedNorm γ₁ γ₂ f
  let C₁ := (γ₁ : ℝ) * 4 ^ γ₁
  let C₂ := (γ₂ : ℝ) * 4 ^ γ₂
  let K := ((1 + C₁) * C₂ + C₁) * Mf + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨η₁, hη₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hf.uniformContinuousOn
    (ε / 3) (by linarith)
  let η := min 1 (min η₁ (ε / (3 * K)))
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min hη₁ (div_pos hε (by positivity)))
  filter_upwards [ht0, hs0, (tendsto_order.mp ht).2 η hη_pos,
    (tendsto_order.mp hs).2 η hη_pos] with k htk0 hsk0 htkη hskη
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedModulus_nonneg γ₁ γ₂ f (t k) (s k))]
  have hle : weightedModulus γ₁ γ₂ f (t k) (s k) ≤ 2 * (ε / 3) := by
    rw [weightedModulus_def]; apply csSup_le
    · refine ⟨_, (t k / 2, s k / 2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
    · rintro _ ⟨⟨u, v⟩, ⟨⟨hu0, hut⟩, ⟨hv0, hvs⟩⟩, rfl⟩
      dsimp only; rw [weightedNorm_def]; apply csSup_le (quadrantI_nonempty.image _)
      rintro _ ⟨p, hp, rfl⟩; dsimp only; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
      have hu_lt_η : u < η := lt_trans hut htkη
      have hv_lt_η : v < η := lt_trans hvs hskη
      have hu_le_1 : u ≤ 1 := le_of_lt (lt_of_lt_of_le hu_lt_η (min_le_left _ _))
      have hv_le_1 : v ≤ 1 := le_of_lt (lt_of_lt_of_le hv_lt_η (min_le_left _ _))
      have hu_lt_η1 : u < η₁ :=
        lt_of_lt_of_le hu_lt_η (le_trans (min_le_right _ _) (min_le_left _ _))
      have hv_lt_η1 : v < η₁ :=
        lt_of_lt_of_le hv_lt_η (le_trans (min_le_right _ _) (min_le_left _ _))
      have hu_lt_ε : u < ε / (3 * K) :=
        lt_of_lt_of_le hu_lt_η (le_trans (min_le_right _ _) (min_le_right _ _))
      have hv_lt_ε : v < ε / (3 * K) :=
        lt_of_lt_of_le hv_lt_η (le_trans (min_le_right _ _) (min_le_right _ _))
      let gp := weight2D γ₁ γ₂ p.1 p.2 * f p
      let gpu := weight2D γ₁ γ₂ (p.1 + u) (p.2 + v) * f (p.1 + u, p.2 + v)
      let Rx := weight1D γ₁ p.1 / weight1D γ₁ (p.1 + u)
      let Ry := weight1D γ₂ p.2 / weight1D γ₂ (p.2 + v)
      have hid : (f (p.1 + u, p.2 + v) - f p) * weight2D γ₁ γ₂ p.1 p.2 =
          (gpu - gp) + gpu * (Rx * (Ry - 1) + (Rx - 1)) := by
        dsimp [gp, gpu, Rx, Ry]; rw [weight2D_def, weight2D_def]
        have h1 : weight1D γ₁ (p.1 + u) ≠ 0 := ne_of_gt (weight1D_pos γ₁ (by linarith))
        have h2 : weight1D γ₂ (p.2 + v) ≠ 0 := ne_of_gt (weight1D_pos γ₂ (by linarith))
        field_simp; ring
      rw [finiteDiff2D_def, ← abs_of_pos (weight2D_pos γ₁ γ₂ hx hy), ← abs_mul, hid]
      have hdiff_g : |gpu - gp| ≤ ε / 3 := by
        have hdist : dist (p.1 + u, p.2 + v) p < η₁ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
            add_sub_cancel_left, add_sub_cancel_left, abs_of_pos hu0, abs_of_pos hv0]
          exact ⟨hu_lt_η1, hv_lt_η1⟩
        have := huc (p.1 + u, p.2 + v) (mk_mem_quadrantI (by linarith) (by linarith)) p hp hdist
        rw [Real.dist_eq] at this; exact le_of_lt this
      have hRx_sub : |Rx - 1| ≤ C₁ * u := abs_weight1D_div_sub_one_le γ₁ hx (le_of_lt hu0) hu_le_1
      have hRy_sub : |Ry - 1| ≤ C₂ * v := abs_weight1D_div_sub_one_le γ₂ hy (le_of_lt hv0) hv_le_1
      have hRx_le : |Rx| ≤ 1 + C₁ := by
        have h1 : |Rx| ≤ 1 + |Rx - 1| := by simpa using abs_add_le (1 : ℝ) (Rx - 1)
        have : C₁ * u ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hu_le_1 (by positivity)
        linarith
      have hgpu_le : |gpu| ≤ Mf := by
        dsimp [gpu, Mf]
        rw [abs_mul, abs_of_pos (weight2D_pos γ₁ γ₂ (by linarith) (by linarith)), mul_comm]
        exact mul_weight2D_le_weightedNorm hf.bounded (by linarith) (by linarith)
      have hterm2 : |gpu * (Rx * (Ry - 1) + (Rx - 1))| ≤ ε / 3 := by
        rw [abs_mul]
        have huv_max : max u v ≤ ε / (3 * K) := max_le (le_of_lt hu_lt_ε) (le_of_lt hv_lt_ε)
        have hC1 : 0 ≤ C₁ := by positivity
        have hC2 : 0 ≤ C₂ := by positivity
        have h1 : |Rx * (Ry - 1) + (Rx - 1)| ≤ ((1 + C₁) * C₂ + C₁) * max u v := by
          calc |Rx * (Ry - 1) + (Rx - 1)|
            _ ≤ |Rx * (Ry - 1)| + |Rx - 1| := abs_add_le _ _
            _ = |Rx| * |Ry - 1| + |Rx - 1| := by rw [abs_mul]
            _ ≤ (1 + C₁) * (C₂ * v) + C₁ * u :=
                add_le_add (mul_le_mul hRx_le hRy_sub (abs_nonneg _) (by positivity)) hRx_sub
            _ ≤ (1 + C₁) * (C₂ * max u v) + C₁ * max u v :=
                add_le_add
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (le_max_right u v) hC2) (by positivity))
                  (mul_le_mul_of_nonneg_left (le_max_left u v) hC1)
            _ = ((1 + C₁) * C₂ + C₁) * max u v := by ring
        have h2 : |gpu| * |Rx * (Ry - 1) + (Rx - 1)| ≤ K * (ε / (3 * K)) := by
          calc |gpu| * |Rx * (Ry - 1) + (Rx - 1)|
            _ ≤ Mf * (((1 + C₁) * C₂ + C₁) * max u v) :=
                mul_le_mul hgpu_le h1 (abs_nonneg _) hMf
            _ ≤ (((1 + C₁) * C₂ + C₁) * Mf + 1) * max u v := by
                have : 0 ≤ max u v := le_trans (le_of_lt hu0) (le_max_left u v)
                linarith
            _ ≤ K * (ε / (3 * K)) := mul_le_mul_of_nonneg_left huv_max (le_of_lt hK_pos)
        have h3 : K * (ε / (3 * K)) = ε / 3 := by
          have : K ≠ 0 := ne_of_gt hK_pos; field_simp
        linarith
      linarith [abs_add_le (gpu - gp) (gpu * (Rx * (Ry - 1) + (Rx - 1)))]
  linarith

/-! ## Peetre's $K$-Functional and the Butzer--Berens Inequality -/

lemma supNormI_le_of_forall_le {h : ℝ × ℝ → ℝ} {M : ℝ}
    (hle : ∀ p ∈ quadrantI, |h p| ≤ M) : supNormI h ≤ M := by
  rw [supNormI_def]; apply csSup_le (quadrantI_nonempty.image _)
  rintro _ ⟨p, hp, rfl⟩; exact hle p hp

private lemma supNormI_zero : supNormI (fun _ ↦ 0) = 0 :=
  le_antisymm (supNormI_le_of_forall_le (fun _ _ ↦ by simp)) (supNormI_nonneg _)

private lemma partialDerivX_zero : partialDerivX (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext p; simp [partialDerivX_def]

private lemma partialDerivY_zero : partialDerivY (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext p; simp [partialDerivY_def]

private lemma partialDerivXX_zero : partialDerivXX (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext p; rw [partialDerivXX_def, partialDerivX_zero]; exact congrFun partialDerivX_zero p

private lemma partialDerivYY_zero : partialDerivYY (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext p; rw [partialDerivYY_def, partialDerivY_zero]; exact congrFun partialDerivY_zero p

private lemma isBoundedUniformContinuous_zero : IsBoundedUniformContinuous (fun _ ↦ 0) where
  bounded := isBounded_of_forall_le (M := 0) (fun _ _ ↦ by simp)
  uniformContinuousOn := uniformContinuous_const.uniformContinuousOn

private lemma isCB2_zero : IsCB2 (fun _ ↦ 0) where
  toIsBoundedUniformContinuous := isBoundedUniformContinuous_zero
  diffX := fun _ _ ↦ differentiableWithinAt_const 0
  diffXX := fun _ _ ↦ by rw [partialDerivX_zero]; exact differentiableWithinAt_const 0
  diffY := fun _ _ ↦ differentiableWithinAt_const 0
  diffYY := fun _ _ ↦ by rw [partialDerivY_zero]; exact differentiableWithinAt_const 0
  cb_x := by rw [partialDerivX_zero]; exact isBoundedUniformContinuous_zero
  cb_xx := by rw [partialDerivXX_zero]; exact isBoundedUniformContinuous_zero
  cb_y := by rw [partialDerivY_zero]; exact isBoundedUniformContinuous_zero
  cb_yy := by rw [partialDerivYY_zero]; exact isBoundedUniformContinuous_zero

private lemma normCB2_zero : normCB2 (fun _ ↦ 0) = 0 := by
  rw [normCB2_def, partialDerivX_zero, partialDerivXX_zero, partialDerivY_zero,
    partialDerivYY_zero, supNormI_zero]
  ring

theorem peetreKFunctional_nonneg (f : ℝ × ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ peetreKFunctional f δ := by
  rw [peetreKFunctional_def]; apply Real.sInf_nonneg; rintro _ ⟨g, _, rfl⟩
  have := supNormI_nonneg (fun p ↦ f p - g p); have := normCB2_nonneg g; positivity

theorem peetreKFunctional_le_of_isCB2 (f : ℝ × ℝ → ℝ) {g : ℝ × ℝ → ℝ}
    (hg : IsCB2 g) {δ : ℝ} (hδ : 0 ≤ δ) :
    peetreKFunctional f δ ≤ supNormI (fun p ↦ f p - g p) + δ * normCB2 g := by
  rw [peetreKFunctional_def]; apply csInf_le
  · refine ⟨0, ?_⟩; rintro _ ⟨h, _, rfl⟩
    have := supNormI_nonneg (fun p ↦ f p - h p); have := normCB2_nonneg h; positivity
  · exact ⟨g, hg, rfl⟩

theorem peetreKFunctional_le_supNormI (f : ℝ × ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    peetreKFunctional f δ ≤ supNormI f := by
  have h := peetreKFunctional_le_of_isCB2 f isCB2_zero hδ
  simpa [normCB2_zero] using h

private lemma normCB2_le_of_isCB2 {g : ℝ × ℝ → ℝ} (hg : IsCB2 g) :
    normCB2 g ≤
      5 * supNormI g + 2 * supNormI (partialDerivXX g) + 2 * supNormI (partialDerivYY g) := by
  have hx_le : supNormI (partialDerivX g) ≤ 2 * supNormI g + supNormI (partialDerivXX g) := by
    apply supNormI_le_of_forall_le; rintro ⟨x, y⟩ hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    dsimp only at hx hy ⊢
    have ht := taylor1D_x_of_isCB2 hg (u := x + 1) (by linarith) hx hy
    have hi := abs_integral_taylor1D_x_le hg (u := x + 1) (by linarith) hx hy
    have h1 := abs_le_supNormI hg.bounded (mk_mem_quadrantI (x := x + 1) (by linarith) hy)
    have h2 := abs_le_supNormI hg.bounded hp
    rw [add_sub_cancel_left, mul_one] at ht
    rw [add_sub_cancel_left, one_pow, one_mul] at hi
    have h3 : partialDerivX g (x, y) = (g (x + 1, y) - g (x, y)) -
        ∫ α in x..(x + 1), (x + 1 - α) * partialDerivXX g (α, y) := by linarith
    rw [h3]
    linarith [abs_sub (g (x + 1, y) - g (x, y))
      (∫ α in x..(x + 1), (x + 1 - α) * partialDerivXX g (α, y)),
      abs_sub (g (x + 1, y)) (g (x, y))]
  have hy_le : supNormI (partialDerivY g) ≤ 2 * supNormI g + supNormI (partialDerivYY g) := by
    apply supNormI_le_of_forall_le; rintro ⟨x, y⟩ hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    dsimp only at hx hy ⊢
    have ht := taylor1D_y_of_isCB2 hg (v := y + 1) hx (by linarith) hy
    have hi := abs_integral_taylor1D_y_le hg (v := y + 1) hx (by linarith) hy
    have h1 := abs_le_supNormI hg.bounded (mk_mem_quadrantI hx (y := y + 1) (by linarith))
    have h2 := abs_le_supNormI hg.bounded hp
    rw [add_sub_cancel_left, mul_one] at ht
    rw [add_sub_cancel_left, one_pow, one_mul] at hi
    have h3 : partialDerivY g (x, y) = (g (x, y + 1) - g (x, y)) -
        ∫ β in y..(y + 1), (y + 1 - β) * partialDerivYY g (x, β) := by linarith
    rw [h3]
    linarith [abs_sub (g (x, y + 1) - g (x, y))
      (∫ β in y..(y + 1), (y + 1 - β) * partialDerivYY g (x, β)),
      abs_sub (g (x, y + 1)) (g (x, y))]
  rw [normCB2_def]; linarith

private noncomputable def avg2X (s : ℝ) (ϕ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := avgX s (avgX s ϕ)
private noncomputable def avg2Y (t : ℝ) (ϕ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := avgY t (avgY t ϕ)
private noncomputable def steklov2X (r : ℝ) (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * avg2X (r / 2) ϕ p - avg2X r ϕ p
private noncomputable def steklov2Y (r : ℝ) (ϕ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * avg2Y (r / 2) ϕ p - avg2Y r ϕ p

private lemma isBoundedUniformContinuous_congr {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : IsBoundedUniformContinuous f₁) (hEq : Set.EqOn f₂ f₁ quadrantI) :
    IsBoundedUniformContinuous f₂ where
  bounded := h₁.bounded.subset (by
    rintro _ ⟨p, hp, rfl⟩; refine ⟨p, hp, ?_⟩; dsimp; rw [hEq hp])
  uniformContinuousOn := h₁.uniformContinuousOn.congr hEq.symm

private lemma isBoundedUniformContinuous_swap {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) : IsBoundedUniformContinuous (swap2D ϕ) where
  bounded := hϕ.bounded.subset (by
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    exact ⟨(p.2, p.1), mk_mem_quadrantI hy hx, rfl⟩)
  uniformContinuousOn := hϕ.uniformContinuousOn.comp
    (uniformContinuous_snd.prodMk uniformContinuous_fst).uniformContinuousOn
    (fun _ hp ↦ mk_mem_quadrantI (mem_quadrantI.mp hp).2 (mem_quadrantI.mp hp).1)

private lemma supNormI_swap2D (ϕ : ℝ × ℝ → ℝ) : supNormI (swap2D ϕ) = supNormI ϕ := by
  rw [supNormI_def, supNormI_def]; congr 1; ext z; constructor
  · rintro ⟨p, hp, rfl⟩; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    exact ⟨(p.2, p.1), mk_mem_quadrantI hy hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    exact ⟨(p.2, p.1), mk_mem_quadrantI hy hx, rfl⟩

private lemma secondModulus2D_swap2D (ϕ : ℝ × ℝ → ℝ) (r : ℝ) :
    secondModulus2D (swap2D ϕ) r = secondModulus2D ϕ r := by
  rw [secondModulus2D_def, secondModulus2D_def]; congr 2; ext z; constructor
  · rintro ⟨⟨p, h⟩, ⟨hp, hh1, hh2⟩, rfl⟩; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    exact ⟨((p.2, p.1), (h.2, h.1)), ⟨mk_mem_quadrantI hy hx, hh2, hh1⟩, rfl⟩
  · rintro ⟨⟨p, h⟩, ⟨hp, hh1, hh2⟩, rfl⟩; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    exact ⟨((p.2, p.1), (h.2, h.1)), ⟨mk_mem_quadrantI hy hx, hh2, hh1⟩, rfl⟩

private lemma isBoundedUniformContinuous_linear {f₁ f₂ : ℝ × ℝ → ℝ} (c₁ c₂ : ℝ)
    (h₁ : IsBoundedUniformContinuous f₁) (h₂ : IsBoundedUniformContinuous f₂) :
    IsBoundedUniformContinuous (fun p ↦ c₁ * f₁ p - c₂ * f₂ p) where
  bounded := isBounded_of_forall_le (M := |c₁| * supNormI f₁ + |c₂| * supNormI f₂) (fun p hp ↦ by
    refine ⟨abs_nonneg _, ?_⟩
    have htri := abs_sub (c₁ * f₁ p) (c₂ * f₂ p)
    rw [abs_mul, abs_mul] at htri
    exact le_trans htri (add_le_add
      (mul_le_mul_of_nonneg_left (abs_le_supNormI h₁.bounded hp) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_le_supNormI h₂.bounded hp) (abs_nonneg _))))
  uniformContinuousOn :=
    uniformContinuousOn_linear c₁ c₂ h₁.uniformContinuousOn h₂.uniformContinuousOn

private lemma isBoundedUniformContinuous_shiftX {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {a : ℝ} (ha : 0 ≤ a) :
    IsBoundedUniformContinuous (fun p ↦ ϕ (p.1 + a, p.2)) where
  bounded := isBounded_of_forall_le (M := supNormI ϕ) (fun p hp ↦ by
    obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
    exact ⟨abs_nonneg _, abs_le_supNormI hϕ.bounded (mk_mem_quadrantI (by linarith) hy)⟩)
  uniformContinuousOn := hϕ.uniformContinuousOn.comp
    ((uniformContinuous_fst.add uniformContinuous_const).prodMk
      uniformContinuous_snd).uniformContinuousOn
    (fun _ hp ↦ mk_mem_quadrantI (by linarith [(mem_quadrantI.mp hp).1])
      (mem_quadrantI.mp hp).2)

private lemma abs_avgX_le {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {s : ℝ} (hs : 0 < s) {p : ℝ × ℝ} (hp : p ∈ quadrantI) : |avgX s ϕ p| ≤ supNormI ϕ := by
  obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  rw [avgX_def, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := supNormI ϕ) (fun u hu ↦ by
    rw [Real.norm_eq_abs]; have hu0 := (mem_Icc_of_mem_uIoc (le_of_lt hs) hu).1
    exact abs_le_supNormI hϕ.bounded (mk_mem_quadrantI (x := p.1 + u) (by linarith) hy))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs] at hint
  calc s⁻¹ * |∫ u in (0 : ℝ)..s, ϕ (p.1 + u, p.2)|
    _ ≤ s⁻¹ * (supNormI ϕ * s) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = supNormI ϕ := by
      rw [mul_comm (supNormI ϕ), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]

private lemma isBoundedUniformContinuous_avgX {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {s : ℝ} (hs : 0 < s) :
    IsBoundedUniformContinuous (avgX s ϕ) where
  bounded := isBounded_of_forall_le (M := supNormI ϕ)
    (fun _ hp ↦ ⟨abs_nonneg _, abs_avgX_le hϕ hs hp⟩)
  uniformContinuousOn := by
    rw [Metric.uniformContinuousOn_iff]; intro ε hε
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp hϕ.uniformContinuousOn
      (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun p hp q hq hd ↦ ?_⟩
    obtain ⟨hpx, hpy⟩ := mem_quadrantI.mp hp; obtain ⟨hqx, hqy⟩ := mem_quadrantI.mp hq
    have hsub : avgX s ϕ p - avgX s ϕ q =
        s⁻¹ * ∫ u in (0 : ℝ)..s, (ϕ (p.1 + u, p.2) - ϕ (q.1 + u, q.2)) := by
      rw [avgX_def, avgX_def, ← mul_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_shiftX hϕ.continuousOn s p.1 p.2 (le_of_lt hs) hpx hpy)
        (intervalIntegrable_shiftX hϕ.continuousOn s q.1 q.2 (le_of_lt hs) hqx hqy)]
    rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) (fun u hu ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      have hu0 := (mem_Icc_of_mem_uIoc (le_of_lt hs) hu).1
      have hdu : dist (p.1 + u, p.2) (q.1 + u, q.2) = dist p q := by
        simp [Prod.dist_eq, Real.dist_eq]
      exact le_of_lt (huc (p.1 + u, p.2) (mk_mem_quadrantI (x := p.1 + u) (by linarith) hpy)
        (q.1 + u, q.2) (mk_mem_quadrantI (x := q.1 + u) (by linarith) hqy) (by rwa [hdu])))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs] at hint
    have hle : s⁻¹ * |∫ u in (0 : ℝ)..s, (ϕ (p.1 + u, p.2) - ϕ (q.1 + u, q.2))| ≤ ε / 2 := by
      calc s⁻¹ * |∫ u in (0 : ℝ)..s, (ϕ (p.1 + u, p.2) - ϕ (q.1 + u, q.2))|
        _ ≤ s⁻¹ * (ε / 2 * s) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ε / 2 := by rw [mul_comm (ε / 2), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
    linarith

private lemma supNormI_avgX_le {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {s : ℝ} (hs : 0 < s) : supNormI (avgX s ϕ) ≤ supNormI ϕ :=
  supNormI_le_of_forall_le (fun _ hp ↦ abs_avgX_le hϕ hs hp)

private lemma secondModulus2D_avgX_le {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {s r : ℝ} (hs : 0 < s) : secondModulus2D (avgX s ϕ) r ≤ secondModulus2D ϕ r := by
  rw [secondModulus2D_def]; apply csSup_le ⟨0, Or.inl rfl⟩
  rintro x (hx | ⟨⟨⟨x₀, y₀⟩, ⟨h₁, h₂⟩⟩, ⟨hp0, ⟨hh10, hh1r⟩, ⟨hh20, hh2r⟩⟩, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hx]; exact secondModulus2D_nonneg ϕ r
  · dsimp only at hp0 hh10 hh1r hh20 hh2r ⊢
    obtain ⟨hx0, hy0⟩ := mem_quadrantI.mp hp0
    have hint1 := intervalIntegrable_shiftX hϕ.continuousOn s (x₀ + 2 * h₁) (y₀ + 2 * h₂)
      (le_of_lt hs) (by linarith) (by linarith)
    have hint2 := intervalIntegrable_shiftX hϕ.continuousOn s (x₀ + h₁) (y₀ + h₂)
      (le_of_lt hs) (by linarith) (by linarith)
    have hint3 := intervalIntegrable_shiftX hϕ.continuousOn s x₀ y₀ (le_of_lt hs) hx0 hy0
    have hid : avgX s ϕ (x₀ + 2 * h₁, y₀ + 2 * h₂) -
        2 * avgX s ϕ (x₀ + h₁, y₀ + h₂) + avgX s ϕ (x₀, y₀) =
        s⁻¹ * ∫ u in (0 : ℝ)..s,
          (ϕ (x₀ + u + 2 * h₁, y₀ + 2 * h₂) - 2 * ϕ (x₀ + u + h₁, y₀ + h₂) + ϕ (x₀ + u, y₀)) := by
      rw [avgX_def, avgX_def, avgX_def]
      have hcongr : (∫ u in (0 : ℝ)..s,
          (ϕ (x₀ + u + 2 * h₁, y₀ + 2 * h₂) - 2 * ϕ (x₀ + u + h₁, y₀ + h₂) + ϕ (x₀ + u, y₀))) =
          ∫ u in (0 : ℝ)..s,
            (ϕ (x₀ + 2 * h₁ + u, y₀ + 2 * h₂) - 2 * ϕ (x₀ + h₁ + u, y₀ + h₂) + ϕ (x₀ + u, y₀)) :=
        intervalIntegral.integral_congr (fun u _ ↦ by
          rw [show x₀ + u + 2 * h₁ = x₀ + 2 * h₁ + u by ring,
            show x₀ + u + h₁ = x₀ + h₁ + u by ring])
      rw [hcongr, intervalIntegral.integral_add (hint1.sub (hint2.const_mul 2)) hint3,
        intervalIntegral.integral_sub hint1 (hint2.const_mul 2),
        intervalIntegral.integral_const_mul]
      ring
    rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := secondModulus2D ϕ r)
      (fun u hu ↦ by
        rw [Real.norm_eq_abs]; have hu0 := (mem_Icc_of_mem_uIoc (le_of_lt hs) hu).1
        exact abs_secondDiff_le_secondModulus2D hϕ (x := x₀ + u) (y := y₀)
          (by linarith) hy0 hh10 hh1r hh20 hh2r)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs] at hint
    calc s⁻¹ * |∫ u in (0 : ℝ)..s,
        (ϕ (x₀ + u + 2 * h₁, y₀ + 2 * h₂) - 2 * ϕ (x₀ + u + h₁, y₀ + h₂) + ϕ (x₀ + u, y₀))|
      _ ≤ s⁻¹ * (secondModulus2D ϕ r * s) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = secondModulus2D ϕ r := by
        rw [mul_comm (secondModulus2D ϕ r), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]

private lemma isBoundedUniformContinuous_avg2X {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {s : ℝ} (hs : 0 < s) :
    IsBoundedUniformContinuous (avg2X s ϕ) :=
  isBoundedUniformContinuous_avgX (isBoundedUniformContinuous_avgX hϕ hs) hs

private lemma isBoundedUniformContinuous_steklov2X {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {r : ℝ} (hr : 0 < r) :
    IsBoundedUniformContinuous (steklov2X r ϕ) :=
  isBoundedUniformContinuous_congr
    (isBoundedUniformContinuous_linear 2 1
      (isBoundedUniformContinuous_avg2X hϕ (half_pos hr))
      (isBoundedUniformContinuous_avg2X hϕ hr))
    (fun _ _ ↦ by dsimp [steklov2X]; ring)

private lemma supNormI_steklov2X_le {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {r : ℝ} (hr : 0 < r) : supNormI (steklov2X r ϕ) ≤ 3 * supNormI ϕ := by
  apply supNormI_le_of_forall_le; intro p hp
  have h1 := le_trans (abs_avgX_le (isBoundedUniformContinuous_avgX hϕ (half_pos hr))
    (half_pos hr) hp) (supNormI_avgX_le hϕ (half_pos hr))
  have h2 := le_trans (abs_avgX_le (isBoundedUniformContinuous_avgX hϕ hr) hr hp)
    (supNormI_avgX_le hϕ hr)
  dsimp [steklov2X, avg2X]
  have h3 := abs_sub (2 * avgX (r / 2) (avgX (r / 2) ϕ) p) (avgX r (avgX r ϕ) p)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h3; linarith

private lemma secondModulus2D_steklov2X_le {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {r : ℝ} (hr : 0 < r) : secondModulus2D (steklov2X r ϕ) r ≤ 3 * secondModulus2D ϕ r := by
  have hhalf : secondModulus2D (avg2X (r / 2) ϕ) r ≤ secondModulus2D ϕ r :=
    le_trans (secondModulus2D_avgX_le (isBoundedUniformContinuous_avgX hϕ (half_pos hr))
      (r := r) (half_pos hr)) (secondModulus2D_avgX_le hϕ (half_pos hr))
  have hfull : secondModulus2D (avg2X r ϕ) r ≤ secondModulus2D ϕ r :=
    le_trans (secondModulus2D_avgX_le (isBoundedUniformContinuous_avgX hϕ hr)
      (r := r) hr) (secondModulus2D_avgX_le hϕ hr)
  rw [secondModulus2D_def]; apply csSup_le ⟨0, Or.inl rfl⟩
  rintro x (hx | ⟨⟨⟨x₀, y₀⟩, ⟨h₁, h₂⟩⟩, ⟨hp0, ⟨hh10, hh1r⟩, ⟨hh20, hh2r⟩⟩, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hx]; linarith [secondModulus2D_nonneg ϕ r]
  · dsimp only at hp0 hh10 hh1r hh20 hh2r ⊢
    obtain ⟨hx0, hy0⟩ := mem_quadrantI.mp hp0
    have hb1 := le_trans (abs_secondDiff_le_secondModulus2D
      (isBoundedUniformContinuous_avg2X hϕ (half_pos hr)) hx0 hy0 hh10 hh1r hh20 hh2r) hhalf
    have hb2 := le_trans (abs_secondDiff_le_secondModulus2D
      (isBoundedUniformContinuous_avg2X hϕ hr) hx0 hy0 hh10 hh1r hh20 hh2r) hfull
    dsimp [steklov2X]
    have hid : (2 * avg2X (r / 2) ϕ (x₀ + 2 * h₁, y₀ + 2 * h₂) -
        avg2X r ϕ (x₀ + 2 * h₁, y₀ + 2 * h₂)) -
        2 * (2 * avg2X (r / 2) ϕ (x₀ + h₁, y₀ + h₂) - avg2X r ϕ (x₀ + h₁, y₀ + h₂)) +
        (2 * avg2X (r / 2) ϕ (x₀, y₀) - avg2X r ϕ (x₀, y₀)) =
        2 * (avg2X (r / 2) ϕ (x₀ + 2 * h₁, y₀ + 2 * h₂) -
          2 * avg2X (r / 2) ϕ (x₀ + h₁, y₀ + h₂) + avg2X (r / 2) ϕ (x₀, y₀)) -
        (avg2X r ϕ (x₀ + 2 * h₁, y₀ + 2 * h₂) -
          2 * avg2X r ϕ (x₀ + h₁, y₀ + h₂) + avg2X r ϕ (x₀, y₀)) := by ring
    rw [hid]
    have htri := abs_sub
      (2 * (avg2X (r / 2) ϕ (x₀ + 2 * h₁, y₀ + 2 * h₂) -
        2 * avg2X (r / 2) ϕ (x₀ + h₁, y₀ + h₂) + avg2X (r / 2) ϕ (x₀, y₀)))
      (avg2X r ϕ (x₀ + 2 * h₁, y₀ + 2 * h₂) -
        2 * avg2X r ϕ (x₀ + h₁, y₀ + h₂) + avg2X r ϕ (x₀, y₀))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith

private lemma hasDerivWithinAt_avg2X {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun u ↦ avg2X s ϕ (u, y))
      (s⁻¹ * (avgX s ϕ (x + s, y) - avgX s ϕ (x, y))) (Set.Ici 0) x :=
  hasDerivWithinAt_avgX (isBoundedUniformContinuous_avgX hϕ hs).continuousOn hs hx hy

private lemma partialDerivX_avg2X {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    partialDerivX (avg2X s ϕ) (x, y) = s⁻¹ * (avgX s ϕ (x + s, y) - avgX s ϕ (x, y)) :=
  partialDerivX_avgX (isBoundedUniformContinuous_avgX hϕ hs).continuousOn hs hx hy

private lemma isBoundedUniformContinuous_partialDerivX_avg2X {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {s : ℝ} (hs : 0 < s) :
    IsBoundedUniformContinuous (partialDerivX (avg2X s ϕ)) := by
  have havg := isBoundedUniformContinuous_avgX hϕ hs
  apply isBoundedUniformContinuous_congr
    (isBoundedUniformContinuous_linear s⁻¹ s⁻¹
      (isBoundedUniformContinuous_shiftX havg (le_of_lt hs)) havg)
  intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  dsimp only; rw [partialDerivX_avg2X hϕ hs hx hy]; ring

private lemma hasDerivWithinAt_partialDerivX_avg2X {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun u ↦ partialDerivX (avg2X s ϕ) (u, y))
      ((s ^ 2)⁻¹ * (ϕ (x + 2 * s, y) - 2 * ϕ (x + s, y) + ϕ (x, y))) (Set.Ici 0) x := by
  have hd1 := hasDerivWithinAt_avgX_add hϕ.continuousOn hs (le_of_lt hs) hx hy
  have hd2 := hasDerivWithinAt_avgX hϕ.continuousOn hs hx hy
  have hd := ((hd1.sub hd2).const_mul s⁻¹).congr
    (fun u hu ↦ partialDerivX_avg2X hϕ hs hu hy) (partialDerivX_avg2X hϕ hs hx hy)
  rw [show x + s + s = x + 2 * s by ring] at hd
  convert hd using 1; ring

private lemma partialDerivXX_avg2X {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    partialDerivXX (avg2X s ϕ) (x, y) =
      (s ^ 2)⁻¹ * (ϕ (x + 2 * s, y) - 2 * ϕ (x + s, y) + ϕ (x, y)) := by
  rw [partialDerivXX_def, partialDerivX_def]
  exact (hasDerivWithinAt_partialDerivX_avg2X hϕ hs hx hy).derivWithin (uniqueDiffOn_Ici 0 x hx)

private lemma isBoundedUniformContinuous_partialDerivXX_avg2X {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {s : ℝ} (hs : 0 < s) :
    IsBoundedUniformContinuous (partialDerivXX (avg2X s ϕ)) := by
  have h1 := isBoundedUniformContinuous_linear 1 2
    (isBoundedUniformContinuous_shiftX hϕ (by positivity : 0 ≤ 2 * s))
    (isBoundedUniformContinuous_shiftX hϕ (le_of_lt hs))
  apply isBoundedUniformContinuous_congr
    (isBoundedUniformContinuous_linear (s ^ 2)⁻¹ (-(s ^ 2)⁻¹) h1 hϕ)
  intro p hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  dsimp only; rw [partialDerivXX_avg2X hϕ hs hx hy]; ring

private lemma hasDerivWithinAt_steklov2X {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun u ↦ steklov2X r ϕ (u, y))
      (2 * partialDerivX (avg2X (r / 2) ϕ) (x, y) - partialDerivX (avg2X r ϕ) (x, y))
      (Set.Ici 0) x := by
  have hd1 := hasDerivWithinAt_avg2X hϕ (half_pos hr) hx hy
  have hd2 := hasDerivWithinAt_avg2X hϕ hr hx hy
  rw [← partialDerivX_avg2X hϕ (half_pos hr) hx hy] at hd1
  rw [← partialDerivX_avg2X hϕ hr hx hy] at hd2
  exact (hd1.const_mul 2).sub hd2

private lemma partialDerivX_steklov2X {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    partialDerivX (steklov2X r ϕ) (x, y) =
      2 * partialDerivX (avg2X (r / 2) ϕ) (x, y) - partialDerivX (avg2X r ϕ) (x, y) := by
  rw [partialDerivX_def]
  exact (hasDerivWithinAt_steklov2X hϕ hr hx hy).derivWithin (uniqueDiffOn_Ici 0 x hx)

private lemma hasDerivWithinAt_partialDerivX_steklov2X {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivWithinAt (fun u ↦ partialDerivX (steklov2X r ϕ) (u, y))
      (2 * partialDerivXX (avg2X (r / 2) ϕ) (x, y) - partialDerivXX (avg2X r ϕ) (x, y))
      (Set.Ici 0) x := by
  have hd1 := hasDerivWithinAt_partialDerivX_avg2X hϕ (half_pos hr) hx hy
  have hd2 := hasDerivWithinAt_partialDerivX_avg2X hϕ hr hx hy
  rw [← partialDerivXX_avg2X hϕ (half_pos hr) hx hy] at hd1
  rw [← partialDerivXX_avg2X hϕ hr hx hy] at hd2
  exact ((hd1.const_mul 2).sub hd2).congr
    (fun u hu ↦ partialDerivX_steklov2X hϕ hr hu hy) (partialDerivX_steklov2X hϕ hr hx hy)

private lemma partialDerivXX_steklov2X {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    partialDerivXX (steklov2X r ϕ) (x, y) =
      2 * partialDerivXX (avg2X (r / 2) ϕ) (x, y) - partialDerivXX (avg2X r ϕ) (x, y) := by
  rw [partialDerivXX_def, partialDerivX_def]
  exact (hasDerivWithinAt_partialDerivX_steklov2X hϕ hr hx hy).derivWithin
    (uniqueDiffOn_Ici 0 x hx)

private lemma supNormI_partialDerivXX_steklov2X_le {ϕ : ℝ × ℝ → ℝ}
    (hϕ : IsBoundedUniformContinuous ϕ) {r : ℝ} (hr : 0 < r) :
    supNormI (partialDerivXX (steklov2X r ϕ)) ≤ 9 * (r ^ 2)⁻¹ * secondModulus2D ϕ r := by
  apply supNormI_le_of_forall_le; rintro ⟨x, y⟩ hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  dsimp only at hx hy ⊢
  rw [partialDerivXX_steklov2X hϕ hr hx hy,
    partialDerivXX_avg2X hϕ (half_pos hr) hx hy, partialDerivXX_avg2X hϕ hr hx hy,
    show ((r / 2) ^ 2)⁻¹ = 4 * (r ^ 2)⁻¹ by ring]
  have hb1 := abs_secondDiff_le_secondModulus2D hϕ hx hy
    (le_of_lt (half_pos hr)) (by linarith) le_rfl (le_of_lt hr)
  have hb2 := abs_secondDiff_le_secondModulus2D hϕ hx hy
    (le_of_lt hr) le_rfl le_rfl (le_of_lt hr)
  simp only [mul_zero, add_zero] at hb1 hb2
  have h1 : |2 * (4 * (r ^ 2)⁻¹ * (ϕ (x + 2 * (r / 2), y) - 2 * ϕ (x + r / 2, y) + ϕ (x, y)))| ≤
      8 * (r ^ 2)⁻¹ * secondModulus2D ϕ r := by
    rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < 2 * (4 * (r ^ 2)⁻¹))]
    linarith [mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 2 * (4 * (r ^ 2)⁻¹))]
  have h2 : |(r ^ 2)⁻¹ * (ϕ (x + 2 * r, y) - 2 * ϕ (x + r, y) + ϕ (x, y))| ≤
      (r ^ 2)⁻¹ * secondModulus2D ϕ r := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (r ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ (r ^ 2)⁻¹)
  linarith [abs_sub
    (2 * (4 * (r ^ 2)⁻¹ * (ϕ (x + 2 * (r / 2), y) - 2 * ϕ (x + r / 2, y) + ϕ (x, y))))
    ((r ^ 2)⁻¹ * (ϕ (x + 2 * r, y) - 2 * ϕ (x + r, y) + ϕ (x, y)))]

private lemma avg_half_eq_avg (ψ : ℝ → ℝ) (r : ℝ) :
    (r / 2)⁻¹ * (∫ u in (0 : ℝ)..(r / 2), ψ u) = r⁻¹ * ∫ u in (0 : ℝ)..r, ψ (2⁻¹ * u) := by
  have h := intervalIntegral.integral_comp_mul_left (f := ψ) (c := (2 : ℝ)⁻¹)
    (by norm_num) (a := 0) (b := r)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  rw [h, show (2 : ℝ)⁻¹ * r = r / 2 by ring]; ring

private lemma supNormI_sub_steklov2X_le {ϕ : ℝ × ℝ → ℝ} (hϕ : IsBoundedUniformContinuous ϕ)
    {r : ℝ} (hr : 0 < r) : supNormI (fun p ↦ ϕ p - steklov2X r ϕ p) ≤ secondModulus2D ϕ r := by
  apply supNormI_le_of_forall_le; rintro ⟨x, y⟩ hp; obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp
  dsimp only at hx hy ⊢
  let ψ := clamp2D ϕ
  have hψ : Continuous ψ := continuous_clamp2D hϕ.continuousOn
  have havg_eq : ∀ s > 0, avg2X s ϕ (x, y) = avg2X s ψ (x, y) := by
    intro s hs; dsimp [avg2X]
    rw [avgX_eq_clamp2D (avgX s ϕ) (le_of_lt hs) hx hy, avgX_def]
    congr 1; apply intervalIntegral.integral_congr; intro u hu; dsimp
    have hu0 : 0 ≤ u := uIcc_subset_Ici_zero le_rfl (le_of_lt hs) hu
    rw [clamp2D_eq_of_nonneg (avgX s ϕ) (by linarith) hy]
    exact avgX_eq_clamp2D ϕ (le_of_lt hs) (by linarith) hy
  have hstek_eq : ϕ (x, y) - steklov2X r ϕ (x, y) = ψ (x, y) - steklov2X r ψ (x, y) := by
    dsimp [steklov2X]
    rw [havg_eq (r / 2) (half_pos hr), havg_eq r hr, ← clamp2D_eq_of_nonneg ϕ hx hy]
  rw [hstek_eq]
  let g₁ : ℝ → ℝ := fun u ↦ r⁻¹ * ∫ v in (0 : ℝ)..r, ψ (x + 2⁻¹ * u + 2⁻¹ * v, y)
  let g₂ : ℝ → ℝ := fun u ↦ r⁻¹ * ∫ v in (0 : ℝ)..r, ψ (x + u + v, y)
  have hg₁_eq : ∀ u : ℝ, g₁ u = avgX (r / 2) ψ (x + 2⁻¹ * u, y) :=
    fun u ↦ (avg_half_eq_avg (fun v ↦ ψ (x + 2⁻¹ * u + v, y)) r).symm
  have hg₁_cont : Continuous g₁ := by
    rw [funext hg₁_eq]
    exact (continuous_avgX_of_continuous hψ (r / 2)).comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
  have hg₂_cont : Continuous g₂ :=
    (continuous_avgX_of_continuous hψ r).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)
  have hhalf : avg2X (r / 2) ψ (x, y) = r⁻¹ * ∫ u in (0 : ℝ)..r, g₁ u := by
    dsimp [avg2X]; simp_rw [avgX_def]
    rw [avg_half_eq_avg (fun u ↦ (r / 2)⁻¹ * ∫ v in (0 : ℝ)..(r / 2), ψ (x + u + v, y)) r]
    congr 1; apply intervalIntegral.integral_congr; intro u _; exact (hg₁_eq u).symm
  have hfull : avg2X r ψ (x, y) = r⁻¹ * ∫ u in (0 : ℝ)..r, g₂ u := rfl
  have houter_eq : ψ (x, y) - steklov2X r ψ (x, y) =
      r⁻¹ * ∫ u in (0 : ℝ)..r, (ψ (x, y) - 2 * g₁ u + g₂ u) := by
    change ψ (x, y) - (2 * avg2X (r / 2) ψ (x, y) - avg2X r ψ (x, y)) = _
    rw [hhalf, hfull]
    have hi1 := hg₁_cont.intervalIntegrable (μ := volume) 0 r
    have hi2 := hg₂_cont.intervalIntegrable (μ := volume) 0 r
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hi1.const_mul 2)) hi2,
      intervalIntegral.integral_sub intervalIntegrable_const (hi1.const_mul 2),
      intervalIntegral.integral_const_mul (2 : ℝ) g₁,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_add, mul_sub, ← mul_assoc r⁻¹ r (ψ (x, y)), inv_mul_cancel₀ (ne_of_gt hr), one_mul]
    ring
  rw [houter_eq, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  have hinner_le : ∀ u ∈ Set.uIoc 0 r, ‖ψ (x, y) - 2 * g₁ u + g₂ u‖ ≤ secondModulus2D ϕ r := by
    intro u hu; obtain ⟨hu0, hur⟩ := mem_Icc_of_mem_uIoc (le_of_lt hr) hu
    rw [Real.norm_eq_abs]; dsimp [g₁, g₂]
    have hc1 : Continuous (fun v ↦ ψ (x + 2⁻¹ * u + 2⁻¹ * v, y)) :=
      hψ.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
    have hc2 : Continuous (fun v ↦ ψ (x + u + v, y)) :=
      hψ.comp ((continuous_const.add continuous_id).prodMk continuous_const)
    have hi1 := hc1.intervalIntegrable (μ := volume) 0 r
    have hi2 := hc2.intervalIntegrable (μ := volume) 0 r
    have hcomb : ψ (x, y) - 2 * (r⁻¹ * ∫ v in (0 : ℝ)..r, ψ (x + 2⁻¹ * u + 2⁻¹ * v, y)) +
        r⁻¹ * ∫ v in (0 : ℝ)..r, ψ (x + u + v, y) =
        r⁻¹ * ∫ v in (0 : ℝ)..r,
          (ψ (x + u + v, y) - 2 * ψ (x + 2⁻¹ * u + 2⁻¹ * v, y) + ψ (x, y)) := by
      rw [intervalIntegral.integral_add (hi2.sub (hi1.const_mul 2)) intervalIntegrable_const,
        intervalIntegral.integral_sub hi2 (hi1.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_add, mul_sub, ← mul_assoc r⁻¹ r (ψ (x, y)),
        inv_mul_cancel₀ (ne_of_gt hr), one_mul]
      ring
    rw [hcomb, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun v ↦ ψ (x + u + v, y) - 2 * ψ (x + 2⁻¹ * u + 2⁻¹ * v, y) + ψ (x, y))
      (C := secondModulus2D ϕ r)
      (fun v hv ↦ by
        obtain ⟨hv0, hvr⟩ := mem_Icc_of_mem_uIoc (le_of_lt hr) hv
        rw [Real.norm_eq_abs]
        dsimp [ψ]
        rw [clamp2D_eq_of_nonneg ϕ (by linarith) hy, clamp2D_eq_of_nonneg ϕ (by linarith) hy,
          clamp2D_eq_of_nonneg ϕ hx hy,
          show x + u + v = x + 2 * (2⁻¹ * (u + v)) by ring,
          show x + 2⁻¹ * u + 2⁻¹ * v = x + 2⁻¹ * (u + v) by ring]
        have hsec := abs_secondDiff_le_secondModulus2D hϕ (x := x) (y := y)
          (h₁ := 2⁻¹ * (u + v)) (h₂ := 0) hx hy (by linarith) (by linarith) le_rfl (le_of_lt hr)
        simp only [mul_zero, add_zero] at hsec
        exact hsec)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr] at hint
    calc r⁻¹ * |∫ v in (0 : ℝ)..r,
        (ψ (x + u + v, y) - 2 * ψ (x + 2⁻¹ * u + 2⁻¹ * v, y) + ψ (x, y))|
      _ ≤ r⁻¹ * (secondModulus2D ϕ r * r) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = secondModulus2D ϕ r := by
        rw [mul_comm (secondModulus2D ϕ r), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), one_mul]
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const hinner_le
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr] at houter
  calc r⁻¹ * |∫ u in (0 : ℝ)..r, (ψ (x, y) - 2 * g₁ u + g₂ u)|
    _ ≤ r⁻¹ * (secondModulus2D ϕ r * r) := mul_le_mul_of_nonneg_left houter (by positivity)
    _ = secondModulus2D ϕ r := by
      rw [mul_comm (secondModulus2D ϕ r), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), one_mul]

private lemma partialDerivY_swap2D (ψ : ℝ × ℝ → ℝ) :
    partialDerivY (swap2D ψ) = swap2D (partialDerivX ψ) := by
  ext p; rw [partialDerivY_def, swap2D_def, partialDerivX_def]; rfl

private lemma partialDerivYY_swap2D (ψ : ℝ × ℝ → ℝ) :
    partialDerivYY (swap2D ψ) = swap2D (partialDerivXX ψ) := by
  ext p; rw [partialDerivYY_def, partialDerivY_swap2D, partialDerivY_swap2D, partialDerivXX_def]

private lemma avg2X_steklov2Y_linear {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ) (r s : ℝ) (p : ℝ × ℝ) :
    avg2X s (steklov2Y r ψ) p =
      2 * avg2X s (avg2Y (r / 2) ψ) p - avg2X s (avg2Y r ψ) p := by
  have hc1 : Continuous (avg2Y (r / 2) ψ) :=
    continuous_avgY_of_continuous (continuous_avgY_of_continuous hψ (r / 2)) (r / 2)
  have hc2 : Continuous (avg2Y r ψ) :=
    continuous_avgY_of_continuous (continuous_avgY_of_continuous hψ r) r
  have hlin1 : ∀ f₁ f₂ : ℝ × ℝ → ℝ, Continuous f₁ → Continuous f₂ → ∀ q : ℝ × ℝ,
      avgX s (fun z ↦ 2 * f₁ z - f₂ z) q = 2 * avgX s f₁ q - avgX s f₂ q := by
    intro f₁ f₂ hf₁ hf₂ q; rw [avgX_def, avgX_def, avgX_def]
    have hi1 : IntervalIntegrable (fun u ↦ f₁ (q.1 + u, q.2)) volume 0 s :=
      (hf₁.comp ((continuous_const.add continuous_id).prodMk
        continuous_const)).intervalIntegrable 0 s
    have hi2 : IntervalIntegrable (fun u ↦ f₂ (q.1 + u, q.2)) volume 0 s :=
      (hf₂.comp ((continuous_const.add continuous_id).prodMk
        continuous_const)).intervalIntegrable 0 s
    rw [intervalIntegral.integral_sub (hi1.const_mul 2) hi2, intervalIntegral.integral_const_mul]
    ring
  dsimp [avg2X]
  have hstep1 : avgX s (steklov2Y r ψ) =
      fun q ↦ 2 * avgX s (avg2Y (r / 2) ψ) q - avgX s (avg2Y r ψ) q :=
    funext (hlin1 _ _ hc1 hc2)
  rw [hstep1]
  exact hlin1 _ _ (continuous_avgX_of_continuous hc1 s) (continuous_avgX_of_continuous hc2 s) p

private lemma steklov2X_steklov2Y_comm_of_continuous {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ) (r : ℝ) :
    steklov2X r (steklov2Y r ψ) = swap2D (steklov2X r (steklov2Y r (swap2D ψ))) := by
  have hxy : ∀ s t : ℝ, ∀ ϕ : ℝ × ℝ → ℝ, Continuous ϕ → avgX s (avgY t ϕ) = avgY t (avgX s ϕ) :=
    fun s t ϕ hϕ ↦ funext (avgX_avgY_comm_of_continuous hϕ s t)
  have h2x_y : ∀ s t : ℝ, ∀ ϕ : ℝ × ℝ → ℝ, Continuous ϕ →
      avg2X s (avgY t ϕ) = avgY t (avg2X s ϕ) := by
    intro s t ϕ hϕ; dsimp [avg2X]
    rw [hxy s t ϕ hϕ, hxy s t (avgX s ϕ) (continuous_avgX_of_continuous hϕ s)]
  have h2x_2y : ∀ s t : ℝ, avg2X s (avg2Y t ψ) = avg2Y t (avg2X s ψ) := by
    intro s t; dsimp [avg2Y]
    rw [h2x_y s t (avgY t ψ) (continuous_avgY_of_continuous hψ t), h2x_y s t ψ hψ]
  have hψ_swap : Continuous (swap2D ψ) := hψ.comp (continuous_snd.prodMk continuous_fst)
  ext p
  have hlinY : ∀ t : ℝ, avg2Y t (steklov2X r ψ) p =
      2 * avg2Y t (avg2X (r / 2) ψ) p - avg2Y t (avg2X r ψ) p :=
    fun t ↦ avg2X_steklov2Y_linear hψ_swap r t (p.2, p.1)
  change 2 * avg2X (r / 2) (steklov2Y r ψ) p - avg2X r (steklov2Y r ψ) p =
    2 * avg2Y (r / 2) (steklov2X r ψ) p - avg2Y r (steklov2X r ψ) p
  rw [avg2X_steklov2Y_linear hψ r (r / 2) p, avg2X_steklov2Y_linear hψ r r p,
    hlinY (r / 2), hlinY r,
    h2x_2y (r / 2) (r / 2), h2x_2y (r / 2) r, h2x_2y r (r / 2), h2x_2y r r]
  ring

/-- The Butzer--Berens inequality relating Peetre's $K$-functional to the second-order modulus
of continuity on $C_B(I)$ (equation (4.1), `main.tex` line 249). -/
theorem peetreKFunctional_le_secondModulus2D :
    ∃ M₁ > 0, ∀ f : ℝ × ℝ → ℝ, IsBoundedUniformContinuous f →
      ∀ δ > 0,
        peetreKFunctional f δ ≤
          M₁ * (secondModulus2D f (Real.sqrt δ) + min 1 δ * supNormI f) := by
  refine ⟨112, by norm_num, fun f hf δ hδ ↦ ?_⟩
  rcases le_total 1 δ with hδ1 | hδ1
  · have h1 := peetreKFunctional_le_supNormI f (le_of_lt hδ)
    have h2 : min 1 δ = 1 := min_eq_left hδ1
    rw [h2, one_mul]
    linarith [secondModulus2D_nonneg f (Real.sqrt δ), supNormI_nonneg f]
  · have hmin : min 1 δ = δ := min_eq_right hδ1
    let r := Real.sqrt δ
    have hr : 0 < r := Real.sqrt_pos.mpr hδ
    have hr_sq : r ^ 2 = δ := Real.sq_sqrt (le_of_lt hδ)
    let ψ := clamp2D f
    have hψ_cont : Continuous ψ := continuous_clamp2D hf.continuousOn
    have hψ_eq : Set.EqOn ψ f quadrantI :=
      fun _ hp ↦ clamp2D_eq_of_nonneg f (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2
    have hψ_cb : IsBoundedUniformContinuous ψ := isBoundedUniformContinuous_congr hf hψ_eq
    have hψ_norm : supNormI ψ = supNormI f := by
      rw [supNormI_def, supNormI_def]; congr 1
      exact Set.image_congr (fun _ hp ↦ by rw [hψ_eq hp])
    have hψ_mod : secondModulus2D ψ r = secondModulus2D f r := by
      rw [secondModulus2D_def, secondModulus2D_def]; congr 2
      apply Set.image_congr; rintro ⟨⟨x, y⟩, ⟨h₁, h₂⟩⟩ ⟨hp, ⟨hh10, _⟩, ⟨hh20, _⟩⟩
      obtain ⟨hx, hy⟩ := mem_quadrantI.mp hp; dsimp [ψ]
      rw [clamp2D_eq_of_nonneg f (by linarith) (by linarith),
        clamp2D_eq_of_nonneg f (by linarith) (by linarith), clamp2D_eq_of_nonneg f hx hy]
    let g := steklov2X r (steklov2Y r ψ)
    have hgy_cb : ∀ ϕ : ℝ × ℝ → ℝ, IsBoundedUniformContinuous ϕ →
        IsBoundedUniformContinuous (steklov2Y r ϕ) :=
      fun ϕ hϕ ↦ isBoundedUniformContinuous_swap
        (isBoundedUniformContinuous_steklov2X (isBoundedUniformContinuous_swap hϕ) hr)
    have hcb_x : ∀ ϕ : ℝ × ℝ → ℝ, IsBoundedUniformContinuous ϕ →
        IsBoundedUniformContinuous (partialDerivX (steklov2X r ϕ)) ∧
          IsBoundedUniformContinuous (partialDerivXX (steklov2X r ϕ)) := by
      intro ϕ hϕ
      refine ⟨isBoundedUniformContinuous_congr
        (isBoundedUniformContinuous_linear 2 1
          (isBoundedUniformContinuous_partialDerivX_avg2X hϕ (half_pos hr))
          (isBoundedUniformContinuous_partialDerivX_avg2X hϕ hr))
        (fun ⟨x, y⟩ hp ↦ by
          rw [partialDerivX_steklov2X hϕ hr (mem_quadrantI.mp hp).1
            (mem_quadrantI.mp hp).2]; ring),
        isBoundedUniformContinuous_congr
        (isBoundedUniformContinuous_linear 2 1
          (isBoundedUniformContinuous_partialDerivXX_avg2X hϕ (half_pos hr))
          (isBoundedUniformContinuous_partialDerivXX_avg2X hϕ hr))
        (fun ⟨x, y⟩ hp ↦ by
          rw [partialDerivXX_steklov2X hϕ hr (mem_quadrantI.mp hp).1
            (mem_quadrantI.mp hp).2]; ring)⟩
    have hcomm : g = swap2D (steklov2X r (steklov2Y r (swap2D ψ))) :=
      steklov2X_steklov2Y_comm_of_continuous hψ_cont r
    have hϕ₁ := hgy_cb ψ hψ_cb
    have hϕ₂ := hgy_cb (swap2D ψ) (isBoundedUniformContinuous_swap hψ_cb)
    have hg_isCB2 : IsCB2 g :=
      { toIsBoundedUniformContinuous := isBoundedUniformContinuous_steklov2X hϕ₁ hr
        diffX := fun p hp ↦ (hasDerivWithinAt_steklov2X hϕ₁ hr
          (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2).differentiableWithinAt
        diffXX := fun p hp ↦ (hasDerivWithinAt_partialDerivX_steklov2X hϕ₁ hr
          (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2).differentiableWithinAt
        diffY := fun p hp ↦ by
          rw [hcomm]; exact (hasDerivWithinAt_steklov2X hϕ₂ hr
            (mem_quadrantI.mp hp).2 (mem_quadrantI.mp hp).1).differentiableWithinAt
        diffYY := fun p hp ↦ by
          rw [hcomm, partialDerivY_swap2D]; exact (hasDerivWithinAt_partialDerivX_steklov2X hϕ₂ hr
            (mem_quadrantI.mp hp).2 (mem_quadrantI.mp hp).1).differentiableWithinAt
        cb_x := (hcb_x _ hϕ₁).1
        cb_xx := (hcb_x _ hϕ₁).2
        cb_y := by
          rw [hcomm, partialDerivY_swap2D]; exact isBoundedUniformContinuous_swap (hcb_x _ hϕ₂).1
        cb_yy := by
          rw [hcomm, partialDerivYY_swap2D]; exact isBoundedUniformContinuous_swap (hcb_x _ hϕ₂).2 }
    have hgy_mod : ∀ ϕ : ℝ × ℝ → ℝ, IsBoundedUniformContinuous ϕ →
        secondModulus2D (steklov2Y r ϕ) r ≤ 3 * secondModulus2D ϕ r := by
      intro ϕ hϕ
      have h := secondModulus2D_steklov2X_le (isBoundedUniformContinuous_swap hϕ) hr
      rwa [← secondModulus2D_swap2D (steklov2X r (swap2D ϕ)) r, secondModulus2D_swap2D ϕ r] at h
    have hfg_le : supNormI (fun p ↦ f p - g p) ≤ 4 * secondModulus2D f r := by
      apply supNormI_le_of_forall_le; intro p hp
      rw [← hψ_eq hp]
      have h1 := abs_le_supNormI
        (isBoundedUniformContinuous_linear 1 1 hψ_cb hϕ₁).bounded hp
      have h2 := abs_le_supNormI
        (isBoundedUniformContinuous_linear 1 1 hϕ₁
          hg_isCB2.toIsBoundedUniformContinuous).bounded hp
      simp only [one_mul] at h1 h2
      have h3 := supNormI_sub_steklov2X_le (isBoundedUniformContinuous_swap hψ_cb) hr
      rw [← supNormI_swap2D (fun q ↦ swap2D ψ q - steklov2X r (swap2D ψ) q),
        secondModulus2D_swap2D, hψ_mod] at h3
      have h4 := le_trans (supNormI_sub_steklov2X_le hϕ₁ hr) (hgy_mod ψ hψ_cb)
      rw [hψ_mod] at h4
      have htri := abs_add_le (ψ p - steklov2Y r ψ p) (steklov2Y r ψ p - g p)
      rw [sub_add_sub_cancel] at htri
      change supNormI (fun q ↦ ψ q - steklov2Y r ψ q) ≤ secondModulus2D f r at h3
      linarith [le_trans h1 h3, le_trans h2 h4]
    have hg_norm_le : supNormI g ≤ 9 * supNormI f := by
      have h1 : supNormI g ≤ 3 * supNormI (steklov2Y r ψ) := supNormI_steklov2X_le hϕ₁ hr
      have h2 := supNormI_steklov2X_le (isBoundedUniformContinuous_swap hψ_cb) hr
      rw [← supNormI_swap2D (steklov2X r (swap2D ψ)), supNormI_swap2D ψ, hψ_norm] at h2
      change supNormI (steklov2Y r ψ) ≤ 3 * supNormI f at h2
      linarith
    have hxx_bound : ∀ ϕ : ℝ × ℝ → ℝ, IsBoundedUniformContinuous ϕ →
        δ * supNormI (partialDerivXX (steklov2X r (steklov2Y r ϕ))) ≤
          27 * secondModulus2D ϕ r := by
      intro ϕ hϕ
      have h1 := le_trans (supNormI_partialDerivXX_steklov2X_le (hgy_cb ϕ hϕ) hr)
        (mul_le_mul_of_nonneg_left (hgy_mod ϕ hϕ) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ)
      have h3 : δ * (9 * (r ^ 2)⁻¹ * (3 * secondModulus2D ϕ r)) = 27 * secondModulus2D ϕ r := by
        rw [← hr_sq]; have : r ^ 2 ≠ 0 := ne_of_gt (by positivity); field_simp; ring
      linarith
    have hg_xx_le : δ * supNormI (partialDerivXX g) ≤ 27 * secondModulus2D f r := by
      rw [← hψ_mod]; exact hxx_bound ψ hψ_cb
    have hg_yy_le : δ * supNormI (partialDerivYY g) ≤ 27 * secondModulus2D f r := by
      rw [hcomm, partialDerivYY_swap2D, supNormI_swap2D, ← hψ_mod, ← secondModulus2D_swap2D ψ r]
      exact hxx_bound (swap2D ψ) (isBoundedUniformContinuous_swap hψ_cb)
    have hK := peetreKFunctional_le_of_isCB2 f hg_isCB2 (le_of_lt hδ)
    have hcb2 : δ * normCB2 g ≤ 5 * (δ * supNormI g) +
        2 * (δ * supNormI (partialDerivXX g)) + 2 * (δ * supNormI (partialDerivYY g)) := by
      calc δ * normCB2 g
        _ ≤ δ * (5 * supNormI g + 2 * supNormI (partialDerivXX g) +
            2 * supNormI (partialDerivYY g)) :=
          mul_le_mul_of_nonneg_left (normCB2_le_of_isCB2 hg_isCB2) (le_of_lt hδ)
        _ = 5 * (δ * supNormI g) + 2 * (δ * supNormI (partialDerivXX g)) +
            2 * (δ * supNormI (partialDerivYY g)) := by ring
    have hgn : δ * supNormI g ≤ 9 * (δ * supNormI f) := by
      have := mul_le_mul_of_nonneg_left hg_norm_le (le_of_lt hδ)
      linarith
    have hδf : 0 ≤ δ * supNormI f := mul_nonneg (le_of_lt hδ) (supNormI_nonneg f)
    rw [hmin]
    change peetreKFunctional f δ ≤ 112 * (secondModulus2D f r + δ * supNormI f)
    linarith [secondModulus2D_nonneg f r]

end Papers.arxiv_1505_06071

end
