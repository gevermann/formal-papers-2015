module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Gittenberger, Zbigniew
   Gołębiewski, "On the number of lambda terms with prescribed size of their De Bruijn
   representation", arXiv:1509.06139 (v1), https://arxiv.org/abs/1509.06139. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_06139.Singularity

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Radii of Convergence of `L_m^{(h)}`, `K_m`, and `L_m`

This module proves the convergence-radius and analyticity properties from Section 2 of
Gittenberger and Gołębiewski (`arXiv:1509.06139v1`):

1. **Shift comparison helper (`radius_le_of_coeff_le_shift`)**: if `[z^n] f ≤ [z^{n+k}] g`, then
   `g.radius ≤ f.radius`.
2. **Bounded-successor characteristic polynomial (`charPolyBounded`) and root `rhoBounded w h`**:
   for `1 ≤ h`, `rho w < rhoBounded w h < 1`, strict decrease as `h` grows, and
   `Tendsto (rhoBounded w) atTop (𝓝 (rho w))`.
3. **Analyticity and Puiseux expansion of `L_m^{(h)}(z)`**: `L_m^{(h)}(z)` has exact radius
   `rhoBounded w h` for `1 ≤ h` (and vanishes for `h = 0`), satisfies `L_m^{(h)}(ρ) < a_∞`, and
   has trivial `(L_m^{(h)}(ρ), 0)` half-exponent Puiseux expansion across `ρ`.
4. **Lemmas 1, 2, and 3**: `(kSeries w m).radius = ENNReal.ofReal ρ`,
   `(lSeries w m).radius = (lSeries w (m + 1)).radius`, and
   `(lSeries w m).radius = ENNReal.ofReal ρ`.

## Source correspondence

- Bounded-successor series `L_m^{(h)}`, root `ρ^{(h)} > ρ`, and `lim_{h → ∞} ρ^{(h)} = ρ`
  (`arxiv_ver.tex:273-315`).
- Lemma 1 (`arxiv_ver.tex:321-341`), Lemma 2 (`arxiv_ver.tex:343-357`), and
  Lemma 3 (`arxiv_ver.tex:359-372`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Shift Radius Comparison and Degenerate `h = 0` Case -/

/-- If `‖[z^n] f‖ ≤ ‖[z^{n+k}] g‖` for all `n`, then `g.radius ≤ f.radius`. -/
theorem radius_le_of_coeff_le_shift {f g : PowerSeries ℝ} (k : ℕ)
    (hle : ∀ n : ℕ, ‖coeff n f‖ ≤ ‖coeff (n + k) g‖) : g.radius ≤ f.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_lt_of_le r.2 with hr0 | hr0
  · have hr_zero : r = 0 := Subtype.ext hr0.symm
    subst hr_zero
    simp
  · have hres : g.IsRestricted (r : ℝ) := isRestricted_of_lt_radius <| by
      simpa [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg r.2] using hr
    obtain ⟨A, _, hAbd⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
    have hrk : 0 < (r : ℝ) ^ k := pow_pos hr0 k
    refine le_radius_of_bound (A / (r : ℝ) ^ k) fun n ↦ ?_
    have h1 : ‖coeff n f‖ * (r : ℝ) ^ n ≤ ‖coeff (n + k) g‖ * (r : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (hle n) (pow_nonneg r.2 n)
    have h2 : ‖coeff (n + k) g‖ * (r : ℝ) ^ n =
        (‖coeff (n + k) g‖ * (r : ℝ) ^ (n + k)) / (r : ℝ) ^ k := by
      rw [pow_add]; field_simp [hrk.ne']
    have h3 := hAbd (n + k)
    simp only [abs_of_nonneg (NNReal.coe_nonneg r)] at h3
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hrk.le)

private lemma not_succBounded_zero (t : DeBruijnTerm) : ¬ SuccBounded 0 t := by
  induction t with
  | var k => simp
  | abs M ih => simpa using ih
  | app M N ihM _ => intro h; rw [succBounded_app] at h; exact ihM h.1

/-- For `h = 0`, no variable has `< 0` successors, so `L_m^{(0)}(z) = 0`. -/
theorem lBoundedSeries_zero (w : SizeWeights) (m : ℕ) : lBoundedSeries w 0 m = 0 := by
  ext n
  rw [coeff_lBoundedSeries, lBoundedCount_def, map_zero, Nat.cast_eq_zero,
    Combinatorics.countingSeq_def]
  have hem : Combinatorics.sizeFiber
      (fun t : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded 0 t} ↦
        weightedSize w t.1) n = ∅ :=
    Combinatorics.sizeFiber_eq_empty_iff.mpr fun t _ ↦ absurd t.2.2 (not_succBounded_zero t.1)
  rw [hem, Set.ncard_empty]

/-! ### Open-Disc Evaluation of `varBoundedSeries` -/

theorem varBoundedSeries_onOpenDisc (w : SizeWeights) (m : ℕ) (R₀ : ℝ) :
    (varBoundedSeries w m).OnOpenDisc R₀ := by
  rw [varBoundedSeries_eq_sum]
  exact OnOpenDisc.sum fun j _ ↦ onOpenDisc_X.pow (w.a + w.b * j)

theorem evalAt_varBoundedSeries {A : Type*} [NormedRing A] [Algebra ℝ A] [IsBoundedSMul ℝ A]
    [CompleteSpace A] (w : SizeWeights) (m : ℕ) (z : A) :
    (varBoundedSeries w m).evalAt z = ∑ j ∈ Finset.range m, z ^ (w.a + w.b * j) := by
  let R₀ : ℝ := ‖z‖ + 1
  have hz : ‖z‖ < R₀ := lt_add_one _
  rw [varBoundedSeries_eq_sum,
    OnOpenDisc.evalAt_sum (Finset.range m) (fun j _ ↦ onOpenDisc_X.pow (w.a + w.b * j)) hz]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [onOpenDisc_evalAt_pow onOpenDisc_X _ hz, evalAt_X]

/-! ### Bounded-Successor Characteristic Polynomial and `rhoBounded` -/

/-- Rescaled discriminant `(1 - x^c)^2 - 4 x^d ∑_{j=0}^{h-1} x^{a+bj}` of `L_h^{(h)}(x)`,
equal to `r_h(x) / (1 - x^b)` for `|x| < 1`. -/
@[expose]
def charPolyBounded (w : SizeWeights) (h : ℕ) (x : ℝ) : ℝ :=
  (1 - x ^ w.c) ^ 2 - 4 * x ^ w.d * ∑ j ∈ Finset.range h, x ^ (w.a + w.b * j)

theorem charPolyBounded_def (w : SizeWeights) (h : ℕ) (x : ℝ) :
    charPolyBounded w h x =
      (1 - x ^ w.c) ^ 2 - 4 * x ^ w.d * ∑ j ∈ Finset.range h, x ^ (w.a + w.b * j) := by rfl

theorem charPolyBounded_zero (w : SizeWeights) [hw : IsAdmissible w] (h : ℕ) :
    charPolyBounded w h 0 = 1 := by
  have hc : w.c ≠ 0 := Nat.ne_of_gt hw.abs_pos
  have hterm : ∀ j ∈ Finset.range h, (0 : ℝ) ^ w.d * (0 : ℝ) ^ (w.a + w.b * j) = 0 := by
    intro j _
    rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
    · have ha : w.a + w.b * j ≠ 0 := by have := hw.add_pos; omega
      simp [hd0, zero_pow ha]
    · simp [zero_pow hdpos.ne']
  rw [charPolyBounded_def, zero_pow hc, Finset.mul_sum]
  have hsum : (∑ j ∈ Finset.range h, 4 * (0 : ℝ) ^ w.d * (0 : ℝ) ^ (w.a + w.b * j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [mul_assoc, hterm j hj, mul_zero]
  rw [hsum]
  norm_num

theorem charPolyBounded_one (w : SizeWeights) (h : ℕ) :
    charPolyBounded w h 1 = -4 * (h : ℝ) := by
  simp [charPolyBounded_def]

theorem continuous_charPolyBounded (w : SizeWeights) (h : ℕ) :
    Continuous (charPolyBounded w h) := by
  unfold charPolyBounded; fun_prop

theorem strictAntiOn_charPolyBounded (w : SizeWeights) [hw : IsAdmissible w] {h : ℕ}
    (hh : 1 ≤ h) : StrictAntiOn (charPolyBounded w h) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1
  have hy1 : y ≤ 1 := hy.2
  have hc : 0 < w.c := hw.abs_pos
  have had : 0 < w.a + w.d := hw.add_pos
  have hyc_nn : 0 ≤ 1 - y ^ w.c := sub_nonneg.mpr (pow_le_one₀ (hx0.trans hxy.le) hy1)
  have hxc_pos : 0 < 1 - x ^ w.c := sub_pos.mpr (pow_lt_one₀ hx0 (hxy.trans_le hy1) hc.ne')
  have h1 : (1 - y ^ w.c) ^ 2 < (1 - x ^ w.c) ^ 2 := by
    have hlt : 1 - y ^ w.c < 1 - x ^ w.c := by
      linarith [pow_lt_pow_left₀ hxy hx0 hc.ne']
    nlinarith [hyc_nn, hxc_pos]
  have hsum_lt : (∑ j ∈ Finset.range h, x ^ (w.a + w.d + w.b * j)) <
      ∑ j ∈ Finset.range h, y ^ (w.a + w.d + w.b * j) := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr hh, ?_⟩
    · exact pow_le_pow_left₀ hx0 hxy.le _
    · have hexp : w.a + w.d + w.b * 0 ≠ 0 := by omega
      exact pow_lt_pow_left₀ hxy hx0 hexp
  have hrew : ∀ t : ℝ, 4 * t ^ w.d * ∑ j ∈ Finset.range h, t ^ (w.a + w.b * j) =
      4 * ∑ j ∈ Finset.range h, t ^ (w.a + w.d + w.b * j) := fun t ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show w.a + w.d + w.b * j = w.d + (w.a + w.b * j) by omega, pow_add]; ring
  dsimp only [charPolyBounded]
  rw [hrew x, hrew y]
  linarith

private lemma one_sub_pow_mul_sum_var (w : SizeWeights) (h : ℕ) (x : ℝ) :
    (1 - x ^ w.b) * ∑ j ∈ Finset.range h, x ^ (w.a + w.b * j) =
      x ^ w.a * (1 - x ^ (w.b * h)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]
    ring

theorem one_sub_pow_mul_charPolyBounded (w : SizeWeights) (h : ℕ) (x : ℝ) :
    (1 - x ^ w.b) * charPolyBounded w h x = charPoly w x + 4 * x ^ (w.a + w.d + w.b * h) := by
  calc (1 - x ^ w.b) * charPolyBounded w h x
      = (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 -
          4 * x ^ w.d * ((1 - x ^ w.b) * ∑ j ∈ Finset.range h, x ^ (w.a + w.b * j)) := by
          dsimp only [charPolyBounded]; ring
    _ = (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 -
          4 * x ^ w.d * (x ^ w.a * (1 - x ^ (w.b * h))) := by
          rw [one_sub_pow_mul_sum_var]
    _ = (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 - 4 * x ^ (w.a + w.d) +
          4 * x ^ (w.a + w.d + w.b * h) := by
          rw [pow_add, pow_add]; ring
    _ = charPoly w x + 4 * x ^ (w.a + w.d + w.b * h) := by
          rw [charPoly_def]

private lemma existsUnique_root_charPolyBounded (w : SizeWeights) [hw : IsAdmissible w]
    {h : ℕ} (hh : 1 ≤ h) :
    ∃! r : ℝ, r ∈ Set.Ioo (rho w) 1 ∧ charPolyBounded w h r = 0 := by
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hpos_at_rho : 0 < charPolyBounded w h (rho w) := by
    have hmul := one_sub_pow_mul_charPolyBounded w h (rho w)
    rw [charPoly_rho w, zero_add] at hmul
    have h1b : 0 < 1 - (rho w) ^ w.b :=
      sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))
    have hpow : 0 < 4 * (rho w) ^ (w.a + w.d + w.b * h) := by positivity
    nlinarith
  have hneg_at_one : charPolyBounded w h 1 < 0 := by
    rw [charPolyBounded_one]
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    linarith
  have hiv := intermediate_value_Icc' hr1.le (continuous_charPolyBounded w h).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (charPolyBounded w h 1) (charPolyBounded w h (rho w)) :=
    ⟨hneg_at_one.le, hpos_at_rho.le⟩
  obtain ⟨r, hr_Icc, hr_eq⟩ := hiv h0_mem
  have hr_gt : rho w < r := by
    rcases eq_or_lt_of_le hr_Icc.1 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  have hr_lt1 : r < 1 := by
    rcases eq_or_lt_of_le hr_Icc.2 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  refine ⟨r, ⟨⟨hr_gt, hr_lt1⟩, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_Ioo, hr'_eq⟩
  by_contra hne
  have hIcc : Set.Icc (rho w) 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hr0.le le_rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictAntiOn_charPolyBounded w hh (hIcc ⟨hr'_Ioo.1.le, hr'_Ioo.2.le⟩)
      (hIcc hr_Icc) hlt).ne (hr_eq.trans hr'_eq.symm)
  · exact (strictAntiOn_charPolyBounded w hh (hIcc hr_Icc)
      (hIcc ⟨hr'_Ioo.1.le, hr'_Ioo.2.le⟩) hgt).ne (hr'_eq.trans hr_eq.symm)

/-- Dominant singularity `ρ^{(h)} ∈ (ρ, 1)` of `L_m^{(h)}(z)` for `1 ≤ h` (defaulting to `1`
for `h = 0` where `L_m^{(0)} = 0`). -/
noncomputable def rhoBounded (w : SizeWeights) [IsAdmissible w] (h : ℕ) : ℝ :=
  if hh : 1 ≤ h then Classical.choose (existsUnique_root_charPolyBounded w hh).exists else 1

theorem rho_lt_rhoBounded (w : SizeWeights) [IsAdmissible w] {h : ℕ} (hh : 1 ≤ h) :
    rho w < rhoBounded w h := by
  rw [rhoBounded, dite_eq_left hh]
  exact (Classical.choose_spec (existsUnique_root_charPolyBounded w hh).exists).1.1

theorem rhoBounded_lt_one (w : SizeWeights) [IsAdmissible w] {h : ℕ} (hh : 1 ≤ h) :
    rhoBounded w h < 1 := by
  rw [rhoBounded, dite_eq_left hh]
  exact (Classical.choose_spec (existsUnique_root_charPolyBounded w hh).exists).1.2

theorem rhoBounded_pos (w : SizeWeights) [IsAdmissible w] (h : ℕ) : 0 < rhoBounded w h := by
  by_cases hh : 1 ≤ h
  · exact (rho_pos w).trans (rho_lt_rhoBounded w hh)
  · rw [rhoBounded, dite_eq_right hh]; exact zero_lt_one

theorem rhoBounded_zero (w : SizeWeights) [IsAdmissible w] : rhoBounded w 0 = 1 := by
  rw [rhoBounded, dite_eq_right (by omega)]

theorem rho_lt_rhoBounded_any (w : SizeWeights) [IsAdmissible w] (h : ℕ) :
    rho w < rhoBounded w h := by
  by_cases hh : 1 ≤ h
  · exact rho_lt_rhoBounded w hh
  · have h0 : h = 0 := by omega
    subst h0; rw [rhoBounded_zero]; exact rho_lt_one w

theorem rhoBounded_le_one (w : SizeWeights) [IsAdmissible w] (h : ℕ) :
    rhoBounded w h ≤ 1 := by
  by_cases hh : 1 ≤ h
  · exact (rhoBounded_lt_one w hh).le
  · have h0 : h = 0 := by omega
    subst h0; rw [rhoBounded_zero]

theorem charPolyBounded_rhoBounded (w : SizeWeights) [IsAdmissible w] {h : ℕ} (hh : 1 ≤ h) :
    charPolyBounded w h (rhoBounded w h) = 0 := by
  rw [rhoBounded, dite_eq_left hh]
  exact (Classical.choose_spec (existsUnique_root_charPolyBounded w hh).exists).2

theorem rhoBounded_eq_of_mem_Ioo (w : SizeWeights) [IsAdmissible w] {h : ℕ} (hh : 1 ≤ h)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hfx : charPolyBounded w h x = 0) :
    x = rhoBounded w h := by
  by_contra hne
  have h1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have h2 : rhoBounded w h ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(rhoBounded_pos w h).le, (rhoBounded_lt_one w hh).le⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictAntiOn_charPolyBounded w hh h1 h2 hlt).ne
      ((charPolyBounded_rhoBounded w hh).trans hfx.symm)
  · exact (strictAntiOn_charPolyBounded w hh h2 h1 hgt).ne
      (hfx.trans (charPolyBounded_rhoBounded w hh).symm)

theorem charPolyBounded_neg_of_rhoBounded_lt (w : SizeWeights) [IsAdmissible w] {h : ℕ}
    (hh : 1 ≤ h) {x : ℝ} (hx : rhoBounded w h < x) (hx1 : x ≤ 1) :
    charPolyBounded w h x < 0 := by
  rw [← charPolyBounded_rhoBounded w hh]
  exact strictAntiOn_charPolyBounded w hh ⟨(rhoBounded_pos w h).le, (rhoBounded_lt_one w hh).le⟩
    ⟨(rhoBounded_pos w h).le.trans hx.le, hx1⟩ hx

theorem rhoBounded_strictAnti (w : SizeWeights) [IsAdmissible w] {h₁ h₂ : ℕ}
    (hh1 : 1 ≤ h₁) (hlt : h₁ < h₂) : rhoBounded w h₂ < rhoBounded w h₁ := by
  have hh2 : 1 ≤ h₂ := hh1.trans hlt.le
  let r₁ := rhoBounded w h₁
  let r₂ := rhoBounded w h₂
  have hr1_pos : 0 < r₁ := rhoBounded_pos w h₁
  have hr1_lt1 : r₁ < 1 := rhoBounded_lt_one w hh1
  have hdiff : charPolyBounded w h₂ r₁ < charPolyBounded w h₁ r₁ := by
    have hsum : ∑ j ∈ Finset.range h₁, r₁ ^ (w.a + w.b * j) <
        ∑ j ∈ Finset.range h₂, r₁ ^ (w.a + w.b * j) := by
      refine Finset.sum_lt_sum_of_subset (Finset.range_mono hlt.le) (Finset.mem_range.mpr hlt)
        (Finset.notMem_range_self) (pow_pos hr1_pos _) fun _ _ _ ↦ pow_nonneg hr1_pos.le _
    dsimp only [charPolyBounded]
    nlinarith [pow_pos hr1_pos w.d]
  have hcr1 : charPolyBounded w h₁ r₁ = 0 := charPolyBounded_rhoBounded w hh1
  have hcr2 : charPolyBounded w h₂ r₂ = 0 := charPolyBounded_rhoBounded w hh2
  by_contra hle
  rw [not_lt] at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have hdiff' : charPolyBounded w h₂ r₁ < charPolyBounded w h₁ r₁ := hdiff
    rw [hcr1] at hdiff'
    change rhoBounded w h₁ = rhoBounded w h₂ at heq
    dsimp only [r₁] at hdiff'
    rw [heq, charPolyBounded_rhoBounded w hh2] at hdiff'
    exact lt_irrefl _ hdiff'
  · have := strictAntiOn_charPolyBounded w hh2 ⟨hr1_pos.le, hr1_lt1.le⟩
      ⟨(rhoBounded_pos w h₂).le, (rhoBounded_lt_one w hh2).le⟩ hgt
    linarith

theorem tendsto_rhoBounded (w : SizeWeights) [hw : IsAdmissible w] :
    Tendsto (rhoBounded w) atTop (𝓝 (rho w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r := min ((1 + rho w) / 2) (rho w + ε / 2)
  have hr_gt : rho w < r := lt_min (by linarith [rho_lt_one w]) (by linarith)
  have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by linarith [rho_lt_one w])
  have hr_pos : 0 < r := (rho_pos w).trans hr_gt
  have hr_eps : r < rho w + ε := (min_le_right _ _).trans_lt (by linarith)
  have hcp_neg : charPoly w r < 0 := charPoly_neg_of_rho_lt hr_gt hr_lt1.le
  have hlim : Tendsto (fun h : ℕ ↦ 4 * r ^ (w.a + w.d + w.b * h)) atTop (𝓝 0) := by
    have hbase : r ^ w.b < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (Nat.ne_of_gt hw.succ_pos)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr_pos.le w.b) hbase
    have hmul := (tendsto_const_nhds (x := 4 * r ^ (w.a + w.d))).mul hpow
    rw [mul_zero] at hmul
    refine hmul.congr fun h ↦ ?_
    rw [pow_add, pow_add, pow_mul]; ring
  obtain ⟨H₀, hH₀⟩ := Metric.tendsto_atTop.mp hlim (-charPoly w r) (neg_pos.mpr hcp_neg)
  refine ⟨max 1 H₀, fun h hh ↦ ?_⟩
  have hh1 : 1 ≤ h := (le_max_left 1 H₀).trans hh
  have hh0 : H₀ ≤ h := (le_max_right 1 H₀).trans hh
  have hsmall := hH₀ h hh0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have h1b : 0 < 1 - r ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt1 (Nat.ne_of_gt hw.succ_pos))
  have hcp_bd_neg : charPolyBounded w h r < 0 := by
    have hmul := one_sub_pow_mul_charPolyBounded w h r
    nlinarith
  have hbd_lt_r : rhoBounded w h < r := by
    by_contra hle
    rw [not_lt] at hle
    have hle_neg : charPolyBounded w h r ≤ 0 := hcp_bd_neg.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, charPolyBounded_rhoBounded w hh1] at hcp_bd_neg; exact lt_irrefl _ hcp_bd_neg
    · have hanti := strictAntiOn_charPolyBounded w hh1 ⟨hr_pos.le, hr_lt1.le⟩
        ⟨(rhoBounded_pos w h).le, (rhoBounded_lt_one w hh1).le⟩ hlt
      rw [charPolyBounded_rhoBounded w hh1] at hanti
      linarith
  have hgt_rho := rho_lt_rhoBounded w hh1
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt_rho)]
  linarith

/-! ### Convergence, Exact Radius, and Analyticity of `L_m^{(h)}(z)` -/

/-- Value `L_h^{(h)}(ρ^{(h)}) = (1 - (ρ^{(h)})^c) / (2 (ρ^{(h)})^d)` for `1 ≤ h`. -/
noncomputable def aBounded (w : SizeWeights) [IsAdmissible w] (h : ℕ) : ℝ :=
  (1 - (rhoBounded w h) ^ w.c) / (2 * (rhoBounded w h) ^ w.d)

theorem aBounded_def (w : SizeWeights) [IsAdmissible w] (h : ℕ) :
    aBounded w h = (1 - (rhoBounded w h) ^ w.c) / (2 * (rhoBounded w h) ^ w.d) := by rfl

private lemma sum_range_antidiag_eq (f : ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, ∑ ij ∈ Finset.antidiagonal k, f ij.1 ij.2 =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), f i j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ M, show M + 1 - M = 1 by omega,
      Finset.sum_range_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ,
      Finset.sum_range_succ _ M, Nat.sub_self]
    calc (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), f i j) +
          ((∑ x ∈ Finset.range M, f x (M - x)) + f M 0)
        = ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), f i j) +
            ∑ x ∈ Finset.range M, f x (M - x)) + f M 0 := by ring
      _ = (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M + 1 - i), f i j) + f M 0 := by
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hiM : i < M := Finset.mem_range.mp hi
            rw [show M + 1 - i = (M - i) + 1 by omega, Finset.sum_range_succ]

private lemma lBoundedSeries_hh_partial_sum_le (w : SizeWeights) [hw : IsAdmissible w]
    {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    ∑ n ∈ Finset.range N, coeff n (lBoundedSeries w h h) * (rhoBounded w h) ^ n ≤
      aBounded w h := by
  let r := rhoBounded w h
  have hr0 : 0 < r := rhoBounded_pos w h
  have hr1 : r < 1 := rhoBounded_lt_one w hh
  have ha_pos : 0 < aBounded w h := by
    rw [aBounded_def]
    have h1c : 0 < 1 - r ^ w.c := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.abs_pos))
    positivity
  have hvar_sum : HasSum (fun n : ℕ ↦ coeff n (varBoundedSeries w h) * r ^ n)
      (∑ j ∈ Finset.range h, r ^ (w.a + w.b * j)) := by
    have h1 := ((varBoundedSeries_onOpenDisc w h (r + 1)).hasSum_evalAt (b := r)
      (by rw [Real.norm_of_nonneg hr0.le]; exact lt_add_one r))
    have hev : (varBoundedSeries w h).evalAt r = ∑ j ∈ Finset.range h, r ^ (w.a + w.b * j) :=
      evalAt_varBoundedSeries w h r
    simpa only [smul_eq_mul, hev] using h1
  have hqd : (∑ j ∈ Finset.range h, r ^ (w.a + w.b * j)) +
      r ^ w.c * aBounded w h + r ^ w.d * (aBounded w h) ^ 2 = aBounded w h := by
    have hcp := charPolyBounded_rhoBounded w hh
    rw [charPolyBounded_def] at hcp
    have hsum_eq : ∑ j ∈ Finset.range h, r ^ (w.a + w.b * j) =
        (1 - r ^ w.c) ^ 2 / (4 * r ^ w.d) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [hsum_eq, aBounded_def]
    dsimp only [r]
    field_simp [(pow_pos hr0 w.d).ne']
    ring
  induction N with
  | zero => simp [ha_pos.le]
  | succ N ih =>
    let S := ∑ n ∈ Finset.range N, coeff n (lBoundedSeries w h h) * r ^ n
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hr0.le n)
    have h1 : ∑ n ∈ Finset.range (N + 1), coeff n (varBoundedSeries w h) * r ^ n ≤
        ∑ j ∈ Finset.range h, r ^ (w.a + w.b * j) :=
      (Summable.sum_le_tsum (Finset.range (N + 1)) (fun k _ ↦
        mul_nonneg (coeff_nonneg _ k) (pow_nonneg hr0.le k)) hvar_sum.summable).trans_eq
        hvar_sum.tsum_eq
    have h2 : ∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.c * lBoundedSeries w h h) * r ^ n ≤
        r ^ w.c * S := by
      let term : ℕ → ℝ := fun k ↦ r ^ w.c * (coeff k (lBoundedSeries w h h) * r ^ k)
      calc ∑ n ∈ Finset.range (N + 1),
              coeff n ((X : PowerSeries ℝ) ^ w.c * lBoundedSeries w h h) * r ^ n
          = ∑ n ∈ Finset.range (N + 1), if w.c ≤ n then term (n - w.c) else 0 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [coeff_X_pow_mul']
            split_ifs with hle
            · dsimp only [term]
              have hpow : r ^ n = r ^ w.c * r ^ (n - w.c) := by
                rw [← pow_add, Nat.add_sub_cancel' hle]
              rw [hpow]; ring
            · ring
        _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ w.c ≤ n), term (n - w.c) :=
            (Finset.sum_filter (fun n ↦ w.c ≤ n) (fun n ↦ term (n - w.c))).symm
        _ = ∑ k ∈ ((Finset.range (N + 1)).filter (fun n ↦ w.c ≤ n)).image (fun n ↦ n - w.c),
              term k :=
            (Finset.sum_image (f := term) (g := fun n ↦ n - w.c) fun n₁ hn₁ n₂ hn₂ heq ↦ by
              have h1' := (Finset.mem_filter.mp hn₁).2
              have h2' := (Finset.mem_filter.mp hn₂).2
              dsimp only at heq; omega).symm
        _ ≤ ∑ k ∈ Finset.range N, term k := by
            have hc_pos : 0 < w.c := hw.abs_pos
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              have hn1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
              have hn2 := (Finset.mem_filter.mp hn).2
              exact Finset.mem_range.mpr (by omega))
              fun k _ _ ↦ mul_nonneg (pow_nonneg hr0.le w.c)
                (mul_nonneg (coeff_nonneg _ k) (pow_nonneg hr0.le k))
        _ = r ^ w.c * S := by dsimp only [term]; rw [← Finset.mul_sum]
    have h3 : ∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.d * (lBoundedSeries w h h) ^ 2) * r ^ n ≤
        r ^ w.d * S ^ 2 := by
      let f : ℕ → ℕ → ℝ := fun i j ↦
        (coeff i (lBoundedSeries w h h) * r ^ i) * (coeff j (lBoundedSeries w h h) * r ^ j)
      have hf_nn : ∀ i j, 0 ≤ f i j := fun i j ↦
        mul_nonneg (mul_nonneg (coeff_nonneg _ i) (pow_nonneg hr0.le i))
          (mul_nonneg (coeff_nonneg _ j) (pow_nonneg hr0.le j))
      have hterm : ∀ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.d * (lBoundedSeries w h h) ^ 2) * r ^ n =
            r ^ w.d * (if w.d ≤ n then
              ∑ ij ∈ Finset.antidiagonal (n - w.d), f ij.1 ij.2 else 0) := by
        intro n _
        rw [coeff_X_pow_mul']
        split_ifs with hdn
        · rw [sq, coeff_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hadd := Finset.mem_antidiagonal.mp hij
          dsimp only [f]
          rw [show n = w.d + (ij.1 + ij.2) by omega, pow_add, pow_add]; ring
        · ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le w.d)
      have hsplit : (∑ n ∈ Finset.range (N + 1),
          if w.d ≤ n then ∑ ij ∈ Finset.antidiagonal (n - w.d), f ij.1 ij.2 else 0) =
          ∑ k ∈ Finset.range (N + 1 - w.d), ∑ ij ∈ Finset.antidiagonal k, f ij.1 ij.2 := by
        by_cases hdN : w.d ≤ N
        · rw [show N + 1 - w.d = (N + 1) - w.d by omega, ← Finset.sum_filter]
          refine Finset.sum_bij (fun n _ ↦ n - w.d)
            (fun n hn ↦ Finset.mem_range.mpr (by
              have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
              have := (Finset.mem_filter.mp hn).2; omega))
            (fun n₁ hn₁ n₂ hn₂ heq ↦ by
              have := (Finset.mem_filter.mp hn₁).2
              have := (Finset.mem_filter.mp hn₂).2; omega)
            (fun k hk ↦ ⟨k + w.d, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
                Nat.le_add_left _ _⟩, Nat.add_sub_cancel k w.d⟩)
            (fun _ _ ↦ rfl)
        · have h0 : N + 1 - w.d = 0 := by omega
          rw [h0, Finset.range_zero, Finset.sum_empty]
          exact Finset.sum_eq_zero fun n hn ↦ by
            split_ifs
            · have := Finset.mem_range.mp hn; omega
            · rfl
      rw [hsplit, sum_range_antidiag_eq, show S ^ 2 =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j by
        dsimp only [S]; rw [sq, Finset.sum_mul_sum]]
      rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
      · have ha : 0 < w.a := by have := hw.add_pos; omega
        have hc0 : coeff 0 (lBoundedSeries w h h) = 0 := by
          have := coeff_lBoundedSeries_le_lInf w h h 0
          have := coeff_zero_lInfSeries_of_a_pos ha
          have : 0 ≤ coeff 0 (lBoundedSeries w h h) := coeff_nonneg _ 0
          linarith
        have hf0l : ∀ j, f 0 j = 0 := fun j ↦ by dsimp only [f]; rw [hc0, zero_mul, zero_mul]
        have hf0r : ∀ i, f i 0 = 0 := fun i ↦ by dsimp only [f]; rw [hc0, zero_mul, mul_zero]
        rw [hd0, Nat.sub_zero, Finset.sum_range_succ _ N, show N + 1 - N = 1 by omega,
          Finset.sum_range_one, hf0r N, add_zero]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rcases eq_or_ne i 0 with rfl | hi0
        · simp only [hf0l, Finset.sum_const_zero, le_refl]
        · have hiN : i < N := Finset.mem_range.mp hi
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ hf_nn _ _
      · have hsub1 : (∑ i ∈ Finset.range (N + 1 - w.d),
            ∑ j ∈ Finset.range (N + 1 - w.d - i), f i j) ≤
            ∑ i ∈ Finset.range (N + 1 - w.d), ∑ j ∈ Finset.range N, f i j :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ hf_nn _ _
        have hsub2 : (∑ i ∈ Finset.range (N + 1 - w.d), ∑ j ∈ Finset.range N, f i j) ≤
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
        exact hsub1.trans hsub2
    have hsum_eq : ∑ n ∈ Finset.range (N + 1), coeff n (lBoundedSeries w h h) * r ^ n =
        (∑ n ∈ Finset.range (N + 1), coeff n (varBoundedSeries w h) * r ^ n) +
        (∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.c * lBoundedSeries w h h) * r ^ n) +
        (∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.d * (lBoundedSeries w h h) ^ 2) * r ^ n) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have heq := congrArg (coeff n) (lBoundedSeries_eq w h h)
      simp only [min_self, show min (h + 1) h = h by omega] at heq
      rw [map_add, map_add] at heq
      rw [heq]; ring
    have hmono : (∑ j ∈ Finset.range h, r ^ (w.a + w.b * j)) + r ^ w.c * S +
        r ^ w.d * S ^ 2 ≤ aBounded w h := by
      rw [← hqd]
      have hsq : S ^ 2 ≤ (aBounded w h) ^ 2 := pow_le_pow_left₀ hS_nn ih 2
      gcongr
    linarith

private lemma lBoundedSeries_hh_summable (w : SizeWeights) [IsAdmissible w]
    {h : ℕ} (hh : 1 ≤ h) :
    Summable (fun n : ℕ ↦ coeff n (lBoundedSeries w h h) * (rhoBounded w h) ^ n) :=
  summable_of_sum_range_le
    (fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg (rhoBounded_pos w h).le n))
    (lBoundedSeries_hh_partial_sum_le w hh)

theorem rhoBounded_le_radius_lBoundedSeries (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    ENNReal.ofReal (rhoBounded w h) ≤ (lBoundedSeries w h m).radius := by
  by_cases hh : 1 ≤ h
  · have h_hh : ENNReal.ofReal (rhoBounded w h) ≤ (lBoundedSeries w h h).radius := by
      rw [ENNReal.ofReal_eq_coe_nnreal (rhoBounded_pos w h).le]
      refine le_radius_of_bound (aBounded w h) (r := ⟨rhoBounded w h, (rhoBounded_pos w h).le⟩)
        fun n ↦ ?_
      rw [Real.norm_of_nonneg (coeff_nonneg _ n)]
      have h1 := (lBoundedSeries_hh_summable w hh).le_tsum n fun k _ ↦
        mul_nonneg (coeff_nonneg _ k) (pow_nonneg (rhoBounded_pos w h).le k)
      have h2 := Summable.tsum_le_of_sum_range_le (lBoundedSeries_hh_summable w hh)
        (lBoundedSeries_hh_partial_sum_le w hh)
      exact h1.trans h2
    rcases le_or_gt m h with hmh | hhm
    · refine h_hh.trans (radius_le_radius_of_norm_coeff_le fun n ↦ ?_)
      rw [Real.norm_of_nonneg (coeff_nonneg _ n), Real.norm_of_nonneg (coeff_nonneg _ n)]
      exact coeff_lBoundedSeries_mono_m w h hmh n
    · rw [lBoundedSeries_eq_of_le w hhm.le]
      exact h_hh
  · have hh0 : h = 0 := by omega
    subst hh0
    rw [lBoundedSeries_zero, radius_zero]
    exact le_top

theorem lBoundedSeries_onOpenDisc_rhoBounded (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    (lBoundedSeries w h m).OnOpenDisc (rhoBounded w h) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hrr
  exact isRestricted_of_lt_radius <| by
    rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hr0.le, ← ENNReal.ofReal_eq_coe_nnreal hr0.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (rhoBounded_pos w h)).mpr hrr).trans_le
      (rhoBounded_le_radius_lBoundedSeries w h m)

theorem lBoundedSeries_evalAt_eq (w : SizeWeights) [IsAdmissible w] (h m : ℕ) {z : ℂ}
    (hz : ‖z‖ < rhoBounded w h) :
    (lBoundedSeries w h m).evalAt z =
      (varBoundedSeries w (min m h)).evalAt z +
        z ^ w.c * (lBoundedSeries w h (min (m + 1) h)).evalAt z +
        z ^ w.d * ((lBoundedSeries w h m).evalAt z) ^ 2 := by
  have hdisc := lBoundedSeries_onOpenDisc_rhoBounded w h m
  have hdisc1 := lBoundedSeries_onOpenDisc_rhoBounded w h (min (m + 1) h)
  have hvar := varBoundedSeries_onOpenDisc w (min m h) (rhoBounded w h)
  have hX : (X : PowerSeries ℝ).OnOpenDisc (rhoBounded w h) := onOpenDisc_X
  have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) (lBoundedSeries_eq w h m)
  rw [OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hdisc1))
      ((hX.pow w.d).mul (hdisc.pow 2)) hz,
    OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hdisc1) hz,
    OnOpenDisc.evalAt_mul (hX.pow w.c) hdisc1 hz,
    OnOpenDisc.evalAt_mul (hX.pow w.d) (hdisc.pow 2) hz,
    onOpenDisc_evalAt_pow hX w.c hz, onOpenDisc_evalAt_pow hX w.d hz,
    onOpenDisc_evalAt_pow hdisc 2 hz, evalAt_X] at h1
  exact h1

theorem lBoundedSeries_evalAt_rho_lt_aInf (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    (lBoundedSeries w h m).evalAt (rho w) < aInf w := by
  by_cases hh : 1 ≤ h
  · have hdisc : (lBoundedSeries w h m).OnOpenDisc (rhoBounded w h) :=
      lBoundedSeries_onOpenDisc_rhoBounded w h m
    have hsum_bd := hdisc.hasSum_evalAt (b := rho w)
      (by rw [Real.norm_of_nonneg (rho_pos w).le]; exact rho_lt_rhoBounded w hh)
    have hle : ∀ n : ℕ, coeff n (lBoundedSeries w h m) * (rho w) ^ n ≤
        coeff n (lInfSeries w) * (rho w) ^ n := fun n ↦
      mul_le_mul_of_nonneg_right (coeff_lBoundedSeries_le_lInf w h m n)
        (pow_nonneg (rho_pos w).le n)
    have hlt : coeff (w.a + w.b * h) (lBoundedSeries w h m) * (rho w) ^ (w.a + w.b * h) <
        coeff (w.a + w.b * h) (lInfSeries w) * (rho w) ^ (w.a + w.b * h) :=
      mul_lt_mul_of_pos_right (coeff_lBoundedSeries_lt_lInf_at w h m)
        (pow_pos (rho_pos w) _)
    rw [← lInfSeries_evalAt_rho w, evalAt_def, evalAt_def]
    exact Summable.tsum_lt_tsum hle hlt
      (by simpa only [smul_eq_mul] using hsum_bd.summable) (lInfSeries_summable_rho w)
  · have hh0 : h = 0 := by omega
    subst hh0
    rw [lBoundedSeries_zero, evalAt_zero]
    exact aInf_pos w

theorem lBoundedSeries_evalAt_rho_nonneg (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    0 ≤ (lBoundedSeries w h m).evalAt (rho w) := by
  have hr_lt : rho w < rhoBounded w h := by
    by_cases hh : 1 ≤ h
    · exact rho_lt_rhoBounded w hh
    · have hh0 : h = 0 := by omega
      subst hh0; rw [rhoBounded, dite_eq_right (by omega)]; exact rho_lt_one w
  have hsum := (lBoundedSeries_onOpenDisc_rhoBounded w h m).hasSum_evalAt (b := rho w)
    (by rw [Real.norm_of_nonneg (rho_pos w).le]; exact hr_lt)
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun n ↦
    smul_nonneg (coeff_nonneg _ n) (pow_nonneg (rho_pos w).le n)

private theorem lBoundedSeries_radius_hh (w : SizeWeights) [hw : IsAdmissible w]
    {h : ℕ} (hh : 1 ≤ h) :
    (lBoundedSeries w h h).radius = ENNReal.ofReal (rhoBounded w h) := by
  refine le_antisymm ?_ (rhoBounded_le_radius_lBoundedSeries w h h)
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hρr, hr1, hr_rad⟩ :
      ∃ r : ℝ, rhoBounded w h < r ∧ r < 1 ∧ ENNReal.ofReal r < (lBoundedSeries w h h).radius := by
    have hmin : ENNReal.ofReal (rhoBounded w h) <
        min (ENNReal.ofReal 1) (lBoundedSeries w h h).radius :=
      lt_min ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (rhoBounded_lt_one w hh)) hlt
    obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hmin
    have hlt_min := lt_min_iff.mp hq2
    refine ⟨(q : ℝ), ?_, ?_, ?_⟩
    · rw [ENNReal.ofReal_eq_coe_nnreal (rhoBounded_pos w h).le, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe] at hq1
      exact hq1
    · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt_min
      exact hlt_min.1
    · rw [ENNReal.ofReal_coe_nnreal]; exact hlt_min.2
  have hdisc_r : (lBoundedSeries w h h).OnOpenDisc r := by
    rw [PowerSeries.onOpenDisc_iff]
    intro s hs0 hsr
    exact isRestricted_of_lt_radius <| by
      rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hs0.le, ← ENNReal.ofReal_eq_coe_nnreal hs0.le]
      exact ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsr)).mpr hsr).trans hr_rad
  obtain ⟨x, hxρ, hxr⟩ := exists_between hρr
  have hx0 : 0 < x := (rhoBounded_pos w h).trans hxρ
  have hx1 : x < 1 := hxr.trans hr1
  have hxc : ‖(x : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hxr
  have hvar : (varBoundedSeries w h).OnOpenDisc r := varBoundedSeries_onOpenDisc w h r
  have hX : (X : PowerSeries ℝ).OnOpenDisc r := onOpenDisc_X
  have heq_ps := lBoundedSeries_eq w h h
  simp only [min_self, show min (h + 1) h = h by omega] at heq_ps
  have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt (x : ℂ)) heq_ps
  rw [OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hdisc_r))
      ((hX.pow w.d).mul (hdisc_r.pow 2)) hxc,
    OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hdisc_r) hxc,
    OnOpenDisc.evalAt_mul (hX.pow w.c) hdisc_r hxc,
    OnOpenDisc.evalAt_mul (hX.pow w.d) (hdisc_r.pow 2) hxc,
    onOpenDisc_evalAt_pow hX w.c hxc, onOpenDisc_evalAt_pow hX w.d hxc,
    onOpenDisc_evalAt_pow hdisc_r 2 hxc, evalAt_X, evalAt_varBoundedSeries] at h1
  rw [evalAt_complex_ofReal] at h1
  have hreal : (lBoundedSeries w h h).evalAt x =
      (∑ j ∈ Finset.range h, x ^ (w.a + w.b * j)) +
        x ^ w.c * (lBoundedSeries w h h).evalAt x +
        x ^ w.d * ((lBoundedSeries w h h).evalAt x) ^ 2 := by
    apply Complex.ofReal_inj.mp
    exact_mod_cast h1
  have hsq : (1 - x ^ w.c - 2 * x ^ w.d * (lBoundedSeries w h h).evalAt x) ^ 2 =
      charPolyBounded w h x := by
    have hsub : (lBoundedSeries w h h).evalAt x - x ^ w.c * (lBoundedSeries w h h).evalAt x -
        x ^ w.d * ((lBoundedSeries w h h).evalAt x) ^ 2 =
        ∑ j ∈ Finset.range h, x ^ (w.a + w.b * j) := by linarith
    calc (1 - x ^ w.c - 2 * x ^ w.d * (lBoundedSeries w h h).evalAt x) ^ 2
        = (1 - x ^ w.c) ^ 2 - 4 * x ^ w.d *
            ((lBoundedSeries w h h).evalAt x - x ^ w.c * (lBoundedSeries w h h).evalAt x -
              x ^ w.d * ((lBoundedSeries w h h).evalAt x) ^ 2) := by ring
      _ = charPolyBounded w h x := by rw [hsub, charPolyBounded_def]
  have hneg := charPolyBounded_neg_of_rhoBounded_lt w hh hxρ hx1.le
  linarith [sq_nonneg (1 - x ^ w.c - 2 * x ^ w.d * (lBoundedSeries w h h).evalAt x)]

theorem lBoundedSeries_radius (w : SizeWeights) [IsAdmissible w] {h : ℕ} (hh : 1 ≤ h)
    (m : ℕ) : (lBoundedSeries w h m).radius = ENNReal.ofReal (rhoBounded w h) := by
  have h_le_succ : ∀ k : ℕ, k < h →
      (lBoundedSeries w h k).radius ≤ (lBoundedSeries w h (k + 1)).radius := by
    intro k hk
    refine radius_le_of_coeff_le_shift w.c fun n ↦ ?_
    rw [Real.norm_of_nonneg (coeff_nonneg _ n),
      Real.norm_of_nonneg (coeff_nonneg _ (n + w.c))]
    have heq := congrArg (coeff (n + w.c)) (lBoundedSeries_eq w h k)
    rw [show min k h = k by omega, show min (k + 1) h = k + 1 by omega,
      map_add, map_add, coeff_X_pow_mul'] at heq
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at heq
    have h1 : 0 ≤ coeff (n + w.c) (varBoundedSeries w k) := coeff_nonneg _ _
    have h2 : 0 ≤ coeff (n + w.c) ((X : PowerSeries ℝ) ^ w.d * (lBoundedSeries w h k) ^ 2) :=
      coeff_nonneg _ _
    linarith
  have h_eq_succ : ∀ k : ℕ, k < h →
      (lBoundedSeries w h k).radius = (lBoundedSeries w h (k + 1)).radius := by
    intro k hk
    refine le_antisymm (h_le_succ k hk) (radius_le_radius_of_norm_coeff_le fun n ↦ ?_)
    rw [Real.norm_of_nonneg (coeff_nonneg _ n), Real.norm_of_nonneg (coeff_nonneg _ n)]
    exact coeff_lBoundedSeries_mono_m w h (Nat.le_succ k) n
  have hdown : ∀ d : ℕ, m + d = h →
      (lBoundedSeries w h m).radius = (lBoundedSeries w h h).radius := by
    intro d
    induction d generalizing m with
    | zero => intro hd; simp only [add_zero] at hd; subst hd; rfl
    | succ d ih =>
      intro hd
      have hm_lt : m < h := by omega
      exact (h_eq_succ m hm_lt).trans (ih (m + 1) (by omega))
  rcases le_or_gt m h with hmh | hhm
  · exact (hdown (h - m) (by omega)).trans (lBoundedSeries_radius_hh w hh)
  · rw [lBoundedSeries_eq_of_le w hhm.le]
    exact lBoundedSeries_radius_hh w hh

/-- Every `L_m^{(h)}(z)` is analytic across `ρ` and satisfies `HasHalfExp` with constant
coefficient `L_m^{(h)}(ρ)` and zero square-root coefficient on any rescaled `Δ`-domain contained
inside `ball 0 (rhoBounded w h)`. -/
theorem lBoundedSeries_hasHalfExp (w : SizeWeights) [IsAdmissible w] (h m : ℕ)
    {φ R : ℝ} (hR : 1 < R) (hR_le : rho w * R ≤ rhoBounded w h) :
    HasHalfExp (rho w) φ R (fun z : ℂ ↦ (lBoundedSeries w h m).evalAt z)
      ((lBoundedSeries w h m).evalAt (rho w)) 0 := by
  have hdiff := differentiableOn_evalAt_ball (rhoBounded_pos w h)
    (rhoBounded_le_radius_lBoundedSeries w h m)
  exact hasHalfExp_of_differentiableOn_ball (rho_pos w) hR hR_le hdiff
    (evalAt_complex_ofReal (lBoundedSeries w h m) (rho w))

/-! ### Radii of Convergence of `K_m` and `L_m` (Lemmas 1, 2, and 3) -/

/-- Lemma 1 (`arxiv_ver.tex:321-341`): for all `m ≥ 0`, the radius of convergence of
`K_m(z)` equals `ρ`. -/
theorem kSeries_radius (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    (kSeries w m).radius = ENNReal.ofReal (rho w) := by
  refine le_antisymm ?_ ?_
  · rw [← lInfSeries_radius w]
    refine radius_le_of_coeff_le_shift (w.a + w.b * m + w.d) fun n ↦ ?_
    rw [Real.norm_of_nonneg (coeff_nonneg _ n),
      Real.norm_of_nonneg (coeff_nonneg _ (n + (w.a + w.b * m + w.d)))]
    rw [coeff_lInfSeries, coeff_kSeries, lInfCount_def, kCount_def, Nat.cast_le,
      Combinatorics.countingSeq_def, Combinatorics.countingSeq_def]
    let f : DeBruijnTerm → {t : DeBruijnTerm // ¬ IsMOpen m t} :=
      fun t ↦ ⟨.app t (.var m), by simp⟩
    have hf : Function.Injective f := fun t₁ t₂ h ↦ (DeBruijnTerm.app.inj (Subtype.mk.inj h)).1
    have hfin := Combinatorics.IsLocallyFiniteSize.finite
      (w := fun t : {t : DeBruijnTerm // ¬ IsMOpen m t} ↦ weightedSize w t.1)
      (n + (w.a + w.b * m + w.d))
    have himg : f '' Combinatorics.sizeFiber (weightedSize w) n ⊆
        Combinatorics.sizeFiber
          (fun t : {t : DeBruijnTerm // ¬ IsMOpen m t} ↦ weightedSize w t.1)
          (n + (w.a + w.b * m + w.d)) := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Combinatorics.mem_sizeFiber_iff] at ht ⊢
      change weightedSize w (.app t (.var m)) = n + (w.a + w.b * m + w.d)
      simp only [weightedSize_app, weightedSize_var]
      omega
    rw [← Set.ncard_image_of_injective _ hf]
    exact Set.ncard_le_ncard himg hfin
  · rw [← lInfSeries_radius w]
    refine radius_le_radius_of_norm_coeff_le fun n ↦ ?_
    rw [Real.norm_of_nonneg (coeff_nonneg _ n), Real.norm_of_nonneg (coeff_nonneg _ n)]
    exact coeff_kSeries_le_lInf w m n

/-- Lemma 2 (`arxiv_ver.tex:343-357`), step form: `L_m(z)` and `L_{m+1}(z)` have
the same radius of convergence. -/
theorem lSeries_radius_eq_succ (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    (lSeries w m).radius = (lSeries w (m + 1)).radius := by
  refine le_antisymm ?_ ?_
  · refine radius_le_of_coeff_le_shift w.c fun n ↦ ?_
    rw [Real.norm_of_nonneg (coeff_nonneg _ n),
      Real.norm_of_nonneg (coeff_nonneg _ (n + w.c))]
    exact coeff_lSeries_succ_le_shift w m n
  · refine radius_le_radius_of_norm_coeff_le fun n ↦ ?_
    rw [Real.norm_of_nonneg (coeff_nonneg _ n), Real.norm_of_nonneg (coeff_nonneg _ n)]
    exact coeff_lSeries_le_succ w m n

/-- Lemma 2 (`arxiv_ver.tex:343-357`): all `L_m(z)` (`m ≥ 0`) have the same radius
of convergence. -/
theorem lSeries_radius_eq (w : SizeWeights) [IsAdmissible w] (m₁ m₂ : ℕ) :
    (lSeries w m₁).radius = (lSeries w m₂).radius := by
  have h0 : ∀ m : ℕ, (lSeries w m).radius = (lSeries w 0).radius := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact (lSeries_radius_eq_succ w m).symm.trans ih
  exact (h0 m₁).trans (h0 m₂).symm

/-- Lemma 3 (`arxiv_ver.tex:359-372`): for all `m ≥ 0`, the radius of convergence of
`L_m(z)` equals `ρ`. -/
theorem lSeries_radius (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    (lSeries w m).radius = ENNReal.ofReal (rho w) := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    have hmin : ENNReal.ofReal (rho w) < min (ENNReal.ofReal 1) (lSeries w m).radius :=
      lt_min ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (rho_lt_one w)) hlt
    obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hmin
    have hq_gt : rho w < (q : ℝ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (rho_pos w).le, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe] at hq1
      exact hq1
    have hq_rad : ENNReal.ofReal (q : ℝ) < (lSeries w m).radius := by
      rw [ENNReal.ofReal_coe_nnreal]; exact (lt_min_iff.mp hq2).2
    have hlim := Metric.tendsto_atTop.mp (tendsto_rhoBounded w) ((q : ℝ) - rho w)
      (sub_pos.mpr hq_gt)
    obtain ⟨H, hH⟩ := hlim
    let h := max 1 H
    have hh1 : 1 ≤ h := le_max_left 1 H
    have hdist := hH h (le_max_right 1 H)
    have hrh_lt_q : rhoBounded w h < (q : ℝ) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (rho_lt_rhoBounded w hh1))] at hdist
      linarith
    have hle_bd : (lSeries w h).radius ≤ (lBoundedSeries w h h).radius := by
      refine radius_le_radius_of_norm_coeff_le fun n ↦ ?_
      rw [Real.norm_of_nonneg (coeff_nonneg _ n), Real.norm_of_nonneg (coeff_nonneg _ n)]
      exact coeff_lBoundedSeries_le_lSeries w h h n
    rw [lSeries_radius_eq w h m, lBoundedSeries_radius w hh1 h] at hle_bd
    have hle_q : ENNReal.ofReal (rhoBounded w h) < ENNReal.ofReal (q : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff ((rho_pos w).trans hq_gt)).mpr hrh_lt_q
    exact absurd (hq_rad.trans_le hle_bd) hle_q.not_gt
  · rw [← lInfSeries_radius w]
    refine radius_le_radius_of_norm_coeff_le fun n ↦ ?_
    rw [Real.norm_of_nonneg (coeff_nonneg _ n), Real.norm_of_nonneg (coeff_nonneg _ n)]
    exact coeff_lSeries_le_lInf w m n

end Papers.arxiv_1509_06139
