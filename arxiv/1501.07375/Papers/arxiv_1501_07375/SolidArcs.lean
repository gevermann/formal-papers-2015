module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.JohnAndLocal
public import Papers.arxiv_1501_07375.QuasihyperbolicBasic

/-!
# Diameter Bounds for Solid Curves in Uniform Domains and Short-to-Solid Preservation

Quantitative diameter estimates for $(\nu, h)$-solid arcs inside frontier $b$-uniform domains and
the preservation of short curves as solid arcs under coarsely quasihyperbolic homeomorphisms,
formalizing Sections 2.2–2.3 (`main.tex:667-797`) of Y. Li, M. Huang, X. Wang, and Q. Zhou,
*On the subinvariance of uniform domains in metric spaces* (`arXiv:1501.07375`).

## Main declarations

- **Diameter bound in sublevel sets**: `solidDiamConst`, `ll_12`.
- **Tail diameter bound**: `solidTailThreshold`, `solidTailConst`, `ll_13`.
- **Two-part solid-arc estimates**: `solidInnerConst`, `solidOuterConst`,
  `ll_15_part1`, `ll_15_part2`, `ll_15`.
- **Coarse length under CQH maps and short-to-solid preservation**:
  `homeoMapCurve`, `coarseQhLength_congr`, `IsSolidCurve.congr`,
  `coarseQhLength_le_of_isCoarselyQH`, `IsShortCurve.subcurve_of_connected`, `ll_001`.

## Source correspondence

Read against `main.tex`:

- `\label{ll-12}` (`main.tex:669-670`, Väisälä 1991 Lemma 6.10): `solidDiamConst`, `ll_12`.
- `\label{ll-13}` (`main.tex:674-677`, Väisälä 1991 Lemma 6.11): `solidTailThreshold`,
  `solidTailConst`, `ll_13`.
- `\label{ll-15}`, `\label{ma-0-2}` (`main.tex:683-755`): `solidInnerConst`,
  `solidOuterConst`, `ll_15_part1`, `ll_15_part2`, `ll_15`.
- `\label{ll-001}`, `\label{ma-4}` (`main.tex:779-796`,
  Väisälä 1991 Theorems 4.3 and 4.9): `coarseQhLength_le_of_isCoarselyQH`, `ll_001`
  (generalized to `0 ≤ ε ≤ 1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Diameter Bound for Solid Curves in Sublevel Sets -/

section LemmaLl12

variable {X : Type*} [MetricSpace X]

/-- Half-step constant in the proof of `\label{ll-12}`. -/
noncomputable def solidHalfStepConst (b ν h : ℝ) : ℝ :=
  max (2 * Real.exp h) ((32 * b ^ 2 * ν * Real.exp h / max h (Real.log 2)) ^ 2)

lemma solidHalfStepConst_pos (b ν h : ℝ) : 0 < solidHalfStepConst b ν h :=
  lt_max_of_lt_left (mul_pos zero_lt_two (Real.exp_pos h))

/-- Explicit diameter constant `M₁(b, ν, h)` for Lemma `\label{ll-12}`. -/
noncomputable def solidDiamConst (b ν h : ℝ) : ℝ := 6 * solidHalfStepConst b ν h

lemma solidDiamConst_def (b ν h : ℝ) :
    solidDiamConst b ν h = 6 * solidHalfStepConst b ν h := rfl

/-- Positivity of `solidDiamConst b ν h`. -/
theorem solidDiamConst_pos (b ν h : ℝ) : 0 < solidDiamConst b ν h :=
  mul_pos (by norm_num) (solidHalfStepConst_pos b ν h)

private lemma log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1x : 0 < 1 + x := by linarith
  have hsq : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have hlog : Real.log (Real.sqrt (1 + x)) ≤ Real.sqrt (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1x)
  have hsqrt_sq : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt h1x.le
  calc Real.log (1 + x) = Real.log ((Real.sqrt (1 + x)) ^ 2) := by rw [hsqrt_sq]
    _ = 2 * Real.log (Real.sqrt (1 + x)) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt (1 + x) - 1) := by linarith
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma exists_step_seq_of_dist_ge {γ : ℝ → X} (hcont : ContinuousOn γ (Icc 0 1))
    {step : ℝ} (hstep : 0 < step) :
    ∀ (N : ℕ) {a : ℝ}, a ∈ Icc (0 : ℝ) 1 → (N : ℝ) * step ≤ dist (γ a) (γ 1) →
      ∃ t : Fin (N + 1) → ℝ, t 0 = a ∧ (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ Monotone t ∧
        ∀ j : Fin N, dist (γ (t j.castSucc)) (γ (t j.succ)) = step
  | 0, a, ha, _ => ⟨fun _ ↦ a, rfl, fun _ ↦ ha, fun _ _ _ ↦ le_rfl, fun j ↦ j.elim0⟩
  | n + 1, a, ha, hdist => by
    have hcont_d : ContinuousOn (fun u ↦ dist (γ a) (γ u)) (Icc a 1) :=
      continuous_dist.comp_continuousOn
        (continuousOn_const.prodMk (hcont.mono (Icc_subset_Icc_left ha.1)))
    have hle_step : step ≤ dist (γ a) (γ 1) := by
      have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact (le_mul_of_one_le_left hstep.le hn).trans hdist
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := intermediate_value_Icc ha.2 hcont_d
      ⟨by rw [dist_self]; exact hstep.le, hle_step⟩
    dsimp only at ha₁_eq
    have ha₁_mem : a₁ ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ha₁.1, ha₁.2⟩
    have hrem : (n : ℝ) * step ≤ dist (γ a₁) (γ 1) := by
      have htri := dist_triangle (γ a) (γ a₁) (γ 1)
      push_cast at hdist
      linarith
    obtain ⟨t', ht'0, ht'_mem, ht'_mono, ht'_step⟩ :=
      exists_step_seq_of_dist_ge hcont hstep n ha₁_mem hrem
    let t : Fin (n + 2) → ℝ := Fin.cons a t'
    refine ⟨t, rfl, fun i ↦ Fin.cases ha ht'_mem i, fun i j hij ↦ ?_,
      fun j ↦ Fin.cases (by simpa [t, ht'0] using ha₁_eq) ht'_step j⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact le_rfl
    · exact ha₁.1.trans (ht'0 ▸ ht'_mono (Fin.zero_le _))
    · exact absurd hij (Fin.succ_pos i').not_ge
    · exact ht'_mono (Fin.succ_le_succ_iff.mp hij)

private lemma dist_endpoints_le_of_isSolidCurve_half [ConnectedSpace X] {G : Set X} {b ν h m : ℝ}
    (hG : IsProperDomain G) (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X}
    (hγ : IsSolidCurve G ν h γ) (hm : 0 < m)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ t) ≤ m)
    (hlow : m / 2 ≤ min (frontierDist G (γ 0)) (frontierDist G (γ 1))) :
    dist (γ 0) (γ 1) ≤ solidHalfStepConst b ν h * m := by
  obtain ⟨hν, hh, hcont, hmaps, hsol⟩ := isSolidCurve_iff.mp hγ
  have hb : 1 ≤ b := (isFrontierUniformDomain_iff.mp hunif).1
  set d := dist (γ 0) (γ 1); set u := d / m
  have hstep : 0 < m * Real.exp h := mul_pos hm (Real.exp_pos h)
  rcases lt_or_ge d (2 * (m * Real.exp h)) with hlt | hge
  · have hu_le : u ≤ 2 * Real.exp h := (div_le_iff₀ hm).mpr (by linarith)
    exact (div_le_iff₀ hm).mp (hu_le.trans (le_max_left _ _))
  · set N : ℕ := Nat.floor (d / (m * Real.exp h))
    have h2_le_div : 2 ≤ d / (m * Real.exp h) := (le_div_iff₀ hstep).mpr (by linarith)
    have h2_le_N : 2 ≤ N := Nat.le_floor h2_le_div
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge : u / (2 * Real.exp h) ≤ (N : ℝ) := by
      have h1 : d / (m * Real.exp h) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
      have h2 : d / (m * Real.exp h) / 2 ≤ d / (m * Real.exp h) - 1 := by linarith
      calc u / (2 * Real.exp h) = (d / (m * Real.exp h)) / 2 := by dsimp [u]; ring
        _ ≤ d / (m * Real.exp h) - 1 := h2
        _ ≤ (N : ℝ) := h1.le
    have hN_mul : (N : ℝ) * (m * Real.exp h) ≤ d :=
      (le_div_iff₀ hstep).mp (Nat.floor_le (by positivity))
    obtain ⟨t, _, ht_mem, ht_mono, ht_step⟩ :=
      exists_step_seq_of_dist_ge hcont hstep N ⟨le_rfl, zero_le_one⟩ hN_mul
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc_pos : 0 < max h (Real.log 2) := lt_max_of_lt_right hlog2
    have hstep_qh : ∀ j : Fin N,
        max h (Real.log 2) ≤ qhDist G (γ (t j.castSucc)) (γ (t j.succ)) := fun j ↦ by
      have hm1 := hmaps (ht_mem j.castSucc); have hm2 := hmaps (ht_mem j.succ)
      have hfin := qhEDist_ne_top_of_isFrontierUniformDomain hG hunif hm1 hm2
      have hmin_pos : 0 < min (frontierDist G (γ (t j.castSucc))) (frontierDist G (γ (t j.succ))) :=
        lt_min (frontierDist_pos_of_isProperDomain hG hm1)
          (frontierDist_pos_of_isProperDomain hG hm2)
      have hmin_le : min (frontierDist G (γ (t j.castSucc))) (frontierDist G (γ (t j.succ))) ≤ m :=
        (min_le_left _ _).trans (hup _ (ht_mem j.castSucc))
      have hge_exp : 1 + Real.exp h ≤ 1 + dist (γ (t j.castSucc)) (γ (t j.succ)) /
          min (frontierDist G (γ (t j.castSucc))) (frontierDist G (γ (t j.succ))) := by
        refine add_le_add_right ?_ 1
        rw [ht_step j, mul_comm m _, mul_div_assoc]
        exact le_mul_of_one_le_right (Real.exp_pos h).le ((one_le_div hmin_pos).mpr hmin_le)
      have hlog_ge : max h (Real.log 2) ≤ Real.log (1 + Real.exp h) := max_le
        ((Real.le_log_iff_exp_le (by positivity)).mpr (by linarith))
        (Real.log_le_log zero_lt_two (by linarith [Real.one_le_exp hh]))
      exact hlog_ge.trans ((Real.log_le_log (by positivity) hge_exp).trans
        (log_one_add_dist_div_le_qhDist hG hfin))
    have ht_cs : IsCoarseSeq G γ h N t :=
      isCoarseSeq_iff.mpr ⟨by omega, ht_mem, ht_mono, fun j ↦ (le_max_left _ _).trans (hstep_qh j)⟩
    have hcoarse : ENNReal.ofReal ((N : ℝ) * max h (Real.log 2)) ≤ coarseQhLength G γ h := by
      rw [coarseQhLength_def]
      refine le_iSup_of_le N (le_iSup_of_le t (le_iSup_of_le ht_cs ?_))
      have hsum : (N : ℝ) * max h (Real.log 2) = ∑ _j : Fin N, max h (Real.log 2) := by
        simp [nsmul_eq_mul]
      rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hc_pos.le)]
      exact Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal (hstep_qh j)
    have hsol01 : coarseQhLength G γ h ≤ ENNReal.ofReal (ν * qhDist G (γ 0) (γ 1)) := by
      simpa only [affineSubcurve_zero_one] using
        hsol 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hnu_k : (N : ℝ) * max h (Real.log 2) ≤ ν * qhDist G (γ 0) (γ 1) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hν)
        (qhDist_nonneg G _ _))).mp (hcoarse.trans hsol01)
    have hbhk := BHK_lem hG hunif (hmaps ⟨le_rfl, zero_le_one⟩) (hmaps ⟨zero_le_one, le_rfl⟩)
    have hmin_01_pos : 0 < min (frontierDist G (γ 0)) (frontierDist G (γ 1)) :=
      lt_min (frontierDist_pos_of_isProperDomain hG (hmaps ⟨le_rfl, zero_le_one⟩))
        (frontierDist_pos_of_isProperDomain hG (hmaps ⟨zero_le_one, le_rfl⟩))
    have hlog_bhk : Real.log (1 + d / min (frontierDist G (γ 0)) (frontierDist G (γ 1))) ≤
        Real.log (1 + 2 * u) := by
      refine Real.log_le_log (by positivity) (add_le_add_right ?_ 1)
      have hdiv : d / min (frontierDist G (γ 0)) (frontierDist G (γ 1)) ≤ d / (m / 2) :=
        div_le_div_of_nonneg_left dist_nonneg (by positivity) hlow
      exact hdiv.trans_eq (by dsimp [u]; ring)
    have hsqrt_le : Real.sqrt (2 * u) ≤ 2 * Real.sqrt u := by
      rw [Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left zero_le_two]; norm_num)
        (Real.sqrt_nonneg u)
    have hu_pos : 0 < u := by
      have : 0 < 2 * (m * Real.exp h) := by positivity
      exact div_pos (this.trans_le hge) hm
    have hcomb : (u / (2 * Real.exp h)) * max h (Real.log 2) ≤
        16 * b ^ 2 * ν * Real.sqrt u := by
      have h1 : (u / (2 * Real.exp h)) * max h (Real.log 2) ≤ (N : ℝ) * max h (Real.log 2) :=
        mul_le_mul_of_nonneg_right hN_ge hc_pos.le
      have h2 : ν * qhDist G (γ 0) (γ 1) ≤ 4 * b ^ 2 * ν * Real.log (1 + 2 * u) := by
        nlinarith [mul_le_mul_of_nonneg_left (hbhk.trans (mul_le_mul_of_nonneg_left hlog_bhk
          (by positivity))) (zero_le_one.trans hν)]
      have h3 : Real.log (1 + 2 * u) ≤ 4 * Real.sqrt u :=
        (log_one_add_le_two_sqrt (by positivity)).trans (by linarith)
      have h4 : 4 * b ^ 2 * ν * Real.log (1 + 2 * u) ≤ 16 * b ^ 2 * ν * Real.sqrt u := by
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * b ^ 2 * ν)]
      linarith
    have hsqrt_bound : Real.sqrt u ≤ 32 * b ^ 2 * ν * Real.exp h / max h (Real.log 2) := by
      have hpos_s : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hcomb' : Real.sqrt u * (Real.sqrt u * max h (Real.log 2) / (2 * Real.exp h)) ≤
          Real.sqrt u * (16 * b ^ 2 * ν) := by
        calc Real.sqrt u * (Real.sqrt u * max h (Real.log 2) / (2 * Real.exp h))
            = (Real.sqrt u * Real.sqrt u / (2 * Real.exp h)) * max h (Real.log 2) := by ring
          _ = (u / (2 * Real.exp h)) * max h (Real.log 2) := by rw [Real.mul_self_sqrt hu_pos.le]
          _ ≤ 16 * b ^ 2 * ν * Real.sqrt u := hcomb
          _ = Real.sqrt u * (16 * b ^ 2 * ν) := by ring
      have hdiv : Real.sqrt u * max h (Real.log 2) / (2 * Real.exp h) ≤ 16 * b ^ 2 * ν :=
        (mul_le_mul_iff_right₀ hpos_s).mp hcomb'
      exact (le_div_iff₀ hc_pos).mpr
        (((div_le_iff₀ (by positivity : 0 < 2 * Real.exp h)).mp hdiv).trans_eq (by ring))
    have hu_sq : u ≤ (32 * b ^ 2 * ν * Real.exp h / max h (Real.log 2)) ^ 2 := by
      calc u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu_pos.le).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg u) hsqrt_bound 2
    exact (div_le_iff₀ hm).mp (hu_sq.trans (le_max_right _ _))

private lemma dist_chain_le_range {Y : Type*} [PseudoMetricSpace Y] (f : ℕ → Y) :
    ∀ k : ℕ, dist (f k) (f 0) ≤ ∑ i ∈ Finset.range k, dist (f (i + 1)) (f i)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    exact (dist_triangle (f (n + 1)) (f n) (f 0)).trans (by linarith [dist_chain_le_range f n])

private lemma dist_endpoints_le_three_mul_of_isSolidCurve [ConnectedSpace X] {G : Set X}
    {b ν h m : ℝ} (hG : IsProperDomain G) (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X}
    (hγ : IsSolidCurve G ν h γ) (hm : 0 < m)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ t) ≤ m) (hend : m ≤ frontierDist G (γ 1)) :
    dist (γ 0) (γ 1) ≤ 3 * solidHalfStepConst b ν h * m := by
  obtain ⟨_, _, hcont, hmaps, _⟩ := isSolidCurve_iff.mp hγ
  have hcomp : ContinuousOn (fun t ↦ frontierDist G (γ t)) (Icc 0 1) :=
    (continuous_frontierDist G).continuousOn.comp hcont (fun _ _ ↦ mem_univ _)
  obtain ⟨_, ⟨t_min, _, rfl⟩, hmin_prop⟩ :=
    (isCompact_Icc.image_of_continuousOn hcomp).exists_isMinOn
      ⟨frontierDist G (γ 0), mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ continuousOn_id
  have hmin_pos : 0 < frontierDist G (γ t_min) :=
    frontierDist_pos_of_isProperDomain hG (hmaps (by assumption))
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hmin_pos hm) (by norm_num : (1 / 2 : ℝ) < 1)
  have hK_le : m / 2 ^ K ≤ frontierDist G (γ t_min) := by
    have h1 : (1 / 2 : ℝ) ^ K * m < frontierDist G (γ t_min) := by
      rwa [lt_div_iff₀ hm] at hK
    simpa [div_eq_mul_inv, one_div, inv_pow, mul_comm] using h1.le
  let S : ℕ → Set ℝ := fun k ↦ {t ∈ Icc (0 : ℝ) 1 | m / 2 ^ k ≤ frontierDist G (γ t)}
  let a : ℕ → ℝ := fun k ↦ sInf (S k)
  have h1_mem : ∀ k, (1 : ℝ) ∈ S k := fun k ↦ ⟨⟨zero_le_one, le_rfl⟩, by
    refine le_trans ?_ hend
    exact div_le_self hm.le (by exact_mod_cast Nat.one_le_two_pow)⟩
  have hS_closed : ∀ k, IsClosed (S k) := fun k ↦
    hcomp.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := m / 2 ^ k))
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ ⟨1, h1_mem k⟩
  have hS_bdd : ∀ k, BddBelow (S k) := fun _ ↦ ⟨0, fun _ ht ↦ ht.1.1⟩
  have ha_mem : ∀ k, a k ∈ S k := fun k ↦ (hS_closed k).csInf_mem (hS_ne k) (hS_bdd k)
  have ha_anti : Antitone a := fun i j hij ↦ csInf_le_csInf (hS_bdd j) (hS_ne i) fun t ht ↦
    ⟨ht.1, le_trans (div_le_div_of_nonneg_left hm.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij)) ht.2⟩
  have ha_K : a K = 0 := le_antisymm (csInf_le (hS_bdd K) ⟨⟨le_rfl, zero_le_one⟩,
    hK_le.trans (hmin_prop (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))⟩) (ha_mem K).1.1
  have ha_step : ∀ k, dist (γ (a (k + 1))) (γ (a k)) ≤
      solidHalfStepConst b ν h * (m / 2 ^ k) := fun k ↦ by
    rcases (ha_anti (Nat.le_succ k)).eq_or_lt with heq | hlt
    · rw [heq, dist_self]; exact mul_nonneg (solidHalfStepConst_pos b ν h).le (by positivity)
    · have ha01 : a (k + 1) ∈ Icc (0 : ℝ) 1 := (ha_mem (k + 1)).1
      have hak01 : a k ∈ Icc (0 : ℝ) 1 := (ha_mem k).1
      have hak_eq : frontierDist G (γ (a k)) = m / 2 ^ k := by
        refine le_antisymm ?_ (ha_mem k).2
        by_contra! hgt
        have ha_pos : 0 < a k := ha01.1.trans_lt hlt
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
          (hcomp (a k) hak01) (frontierDist G (γ (a k)) - m / 2 ^ k) (sub_pos.mpr hgt)
        set t' := max 0 (a k - δ / 2)
        have ht'_lt : t' < a k := max_lt ha_pos (by linarith)
        have ht'_mem : t' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht'_lt.le.trans hak01.2⟩
        have ht'_dist : dist t' (a k) < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
          have : a k - δ / 2 ≤ t' := le_max_right _ _
          linarith
        have hval := hδ_ball ht'_mem ht'_dist
        rw [Real.dist_eq, abs_lt] at hval
        exact ht'_lt.not_ge (csInf_le (hS_bdd k) ⟨ht'_mem, by linarith⟩)
      let β := affineSubcurve γ (a (k + 1)) (a k)
      have hβ : IsSolidCurve G ν h β := hγ.subcurve ha01 hak01 hlt.le
      have hm_pos : 0 < m / 2 ^ k := div_pos hm (by positivity)
      have hβ_up : ∀ s ∈ Icc (0 : ℝ) 1, frontierDist G (β s) ≤ m / 2 ^ k := fun s hs ↦ by
        have hs' : AffineMap.lineMap (a (k + 1)) (a k) s ∈ Icc (a (k + 1)) (a k) := by
          rw [AffineMap.lineMap_apply_ring']
          exact ⟨by nlinarith [hs.1, hlt.le], by nlinarith [hs.2, hlt.le]⟩
        rcases hs'.2.eq_or_lt with h_eq | h_lt
        · simpa only [β, affineSubcurve_apply, h_eq, hak_eq] using le_rfl
        · by_contra! hgt
          have hmem_Icc : AffineMap.lineMap (a (k + 1)) (a k) s ∈ Icc (0 : ℝ) 1 :=
            (convex_Icc (0 : ℝ) 1).lineMap_mem ha01 hak01 hs
          exact h_lt.not_ge (csInf_le (hS_bdd k) ⟨hmem_Icc, hgt.le⟩)
      have hβ_low : (m / 2 ^ k) / 2 ≤
          min (frontierDist G (β 0)) (frontierDist G (β 1)) := by
        simp only [β, affineSubcurve_apply, AffineMap.lineMap_apply_zero,
          AffineMap.lineMap_apply_one]
        refine le_min ?_ ?_
        · convert (ha_mem (k + 1)).2 using 1; rw [pow_succ]; ring
        · exact le_trans (half_le_self hm_pos.le) (ha_mem k).2
      simpa only [β, affineSubcurve_apply, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] using
        dist_endpoints_le_of_isSolidCurve_half hG hunif hβ hm_pos hβ_up hβ_low
  have ha0_end : dist (γ (a 0)) (γ 1) ≤ solidHalfStepConst b ν h * m := by
    rcases (ha_mem 0).1.2.eq_or_lt with heq | hlt
    · rw [heq, dist_self]; exact mul_nonneg (solidHalfStepConst_pos b ν h).le hm.le
    · let β := affineSubcurve γ (a 0) 1
      have hβ : IsSolidCurve G ν h β := hγ.subcurve (ha_mem 0).1 ⟨zero_le_one, le_rfl⟩ hlt.le
      have hβ_up : ∀ s ∈ Icc (0 : ℝ) 1, frontierDist G (β s) ≤ m := fun s hs ↦
        hup _ ((convex_Icc (0 : ℝ) 1).lineMap_mem (ha_mem 0).1 ⟨zero_le_one, le_rfl⟩ hs)
      have hβ_low : m / 2 ≤ min (frontierDist G (β 0)) (frontierDist G (β 1)) := by
        simp only [β, affineSubcurve_apply, AffineMap.lineMap_apply_zero,
          AffineMap.lineMap_apply_one]
        exact le_min (le_trans (half_le_self hm.le) (by simpa using (ha_mem 0).2))
          (le_trans (half_le_self hm.le) hend)
      simpa only [β, affineSubcurve_apply, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] using
        dist_endpoints_le_of_isSolidCurve_half hG hunif hβ hm hβ_up hβ_low
  have hchain : dist (γ (a K)) (γ (a 0)) ≤
      ∑ k ∈ Finset.range K, dist (γ (a (k + 1))) (γ (a k)) :=
    dist_chain_le_range (fun k ↦ γ (a k)) K
  have hsum_bound : ∑ k ∈ Finset.range K, dist (γ (a (k + 1))) (γ (a k)) ≤
      2 * solidHalfStepConst b ν h * m := by
    have h1 : ∑ k ∈ Finset.range K, dist (γ (a (k + 1))) (γ (a k)) ≤
        ∑ k ∈ Finset.range K, solidHalfStepConst b ν h * (m / 2 ^ k) :=
      Finset.sum_le_sum fun k _ ↦ ha_step k
    have hgeom : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
      have h_eq : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ K) := by
        rw [geom_sum_eq (by norm_num)]; ring
      rw [h_eq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
    have h2 : (∑ k ∈ Finset.range K, solidHalfStepConst b ν h * (m / 2 ^ k)) =
        solidHalfStepConst b ν h * m * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_div, inv_pow, div_eq_mul_inv]; ring
    rw [h2] at h1
    have hprod : solidHalfStepConst b ν h * m * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤
        solidHalfStepConst b ν h * m * 2 :=
      mul_le_mul_of_nonneg_left hgeom (mul_nonneg (solidHalfStepConst_pos b ν h).le hm.le)
    exact h1.trans (hprod.trans_eq (by ring))
  calc dist (γ 0) (γ 1) = dist (γ (a K)) (γ 1) := by rw [ha_K]
    _ ≤ dist (γ (a K)) (γ (a 0)) + dist (γ (a 0)) (γ 1) := dist_triangle _ _ _
    _ ≤ 2 * solidHalfStepConst b ν h * m + solidHalfStepConst b ν h * m :=
        add_le_add (hchain.trans hsum_bound) ha0_end
    _ = 3 * solidHalfStepConst b ν h * m := by ring

/-- Diameter bound for `(ν, h)`-solid arcs in sublevel sets `{x ∈ G | δ_G(x) ≤ r}` of a proper
frontier `b`-uniform domain (`\label{ll-12}`, `main.tex:669-670`, Väisälä 1991 Lemma 6.10). -/
theorem ll_12 [ConnectedSpace X] {G : Set X} {b ν h r : ℝ} (hG : IsProperDomain G)
    (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ t) ≤ r) :
    diam (γ '' Icc 0 1) ≤ solidDiamConst b ν h * r := by
  obtain ⟨_, _, hcont, hmaps, _⟩ := isSolidCurve_iff.mp hγ
  have hcomp : ContinuousOn (fun t ↦ frontierDist G (γ t)) (Icc 0 1) :=
    (continuous_frontierDist G).continuousOn.comp hcont (fun _ _ ↦ mem_univ _)
  obtain ⟨_, ⟨t_max, ht_max, rfl⟩, hmax_prop⟩ :=
    (isCompact_Icc.image_of_continuousOn hcomp).exists_isMaxOn
      ⟨frontierDist G (γ 0), mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ continuousOn_id
  set m := frontierDist G (γ t_max)
  have hm_pos : 0 < m := frontierDist_pos_of_isProperDomain hG (hmaps ht_max)
  have hm_le_r : m ≤ r := hr t_max ht_max
  have hto_max : ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ t) (γ t_max) ≤ 3 * solidHalfStepConst b ν h * m := fun t ht ↦ by
    rcases le_total t t_max with hle | hge
    · let α := affineSubcurve γ t t_max
      have hα := hγ.subcurve ht ht_max hle
      have hup : ∀ s ∈ Icc (0 : ℝ) 1, frontierDist G (α s) ≤ m := fun s hs ↦
        hmax_prop (mem_image_of_mem _ ((convex_Icc (0 : ℝ) 1).lineMap_mem ht ht_max hs))
      have hend : m ≤ frontierDist G (α 1) := by simp [α, m]
      simpa [α] using dist_endpoints_le_three_mul_of_isSolidCurve hG hunif hα hm_pos hup hend
    · let α := affineSubcurve (affineSubcurve γ t_max t) 1 0
      have hα := (hγ.subcurve ht_max ht hge).symm
      have hup : ∀ s ∈ Icc (0 : ℝ) 1, frontierDist G (α s) ≤ m := fun s hs ↦ by
        simp only [α, affineSubcurve_apply]
        exact hmax_prop (mem_image_of_mem _ ((convex_Icc (0 : ℝ) 1).lineMap_mem ht_max ht
          ((convex_Icc (0 : ℝ) 1).lineMap_mem ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hs)))
      have hend : m ≤ frontierDist G (α 1) := by simp [α, m]
      simpa [α] using dist_endpoints_le_three_mul_of_isSolidCurve hG hunif hα hm_pos hup hend
  have hC0 : 0 ≤ solidDiamConst b ν h := (solidDiamConst_pos b ν h).le
  refine diam_le_of_forall_dist_le (mul_nonneg hC0 (hm_pos.le.trans hm_le_r)) ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have h1 := hto_max s hs; have h2 := hto_max t ht
  have htri := dist_triangle_right (γ s) (γ t) (γ t_max)
  rw [solidDiamConst_def]
  nlinarith [solidHalfStepConst_pos b ν h]

end LemmaLl12

/-! ### 2. Tail Diameter Bound for Solid Curves -/

section LemmaLl13

variable {X : Type*} [MetricSpace X]

/-- Logarithmic threshold used to define `solidTailThreshold` in Lemma `\label{ll-13}`. -/
noncomputable def solidTailLogThresh (b ν h : ℝ) : ℝ :=
  max h (2 * b ^ 2 * ν * Real.log (1 + solidDiamConst b ν h)) + 1

/-- Exponential scaling factor `exp (solidTailLogThresh b ν h)` in Lemma `\label{ll-13}`. -/
noncomputable def solidTailFactor (b ν h : ℝ) : ℝ :=
  Real.exp (solidTailLogThresh b ν h)

/-- Explicit threshold `q₀(b, ν, h) ∈ (0, 1)` for Lemma `\label{ll-13}`. -/
noncomputable def solidTailThreshold (b ν h : ℝ) : ℝ := (solidTailFactor b ν h)⁻¹

lemma solidTailThreshold_def (b ν h : ℝ) :
    solidTailThreshold b ν h = (solidTailFactor b ν h)⁻¹ := rfl

/-- Explicit tail diameter constant `M₂(b, ν, h) ≥ 1` for Lemma `\label{ll-13}`. -/
noncomputable def solidTailConst (b ν h : ℝ) : ℝ :=
  max 1 (solidDiamConst b ν h * solidTailFactor b ν h)

lemma solidTailConst_def (b ν h : ℝ) :
    solidTailConst b ν h = max 1 (solidDiamConst b ν h * solidTailFactor b ν h) := rfl

/-- `0 < solidTailThreshold b ν h < 1` for `0 ≤ h` and `1 ≤ b, ν`. -/
theorem solidTailThreshold_pos {b ν h : ℝ} : 0 < solidTailThreshold b ν h :=
  inv_pos.mpr (Real.exp_pos _)

theorem solidTailThreshold_lt_one {b ν h : ℝ} (hh : 0 ≤ h) :
    solidTailThreshold b ν h < 1 := by
  rw [solidTailThreshold_def, inv_lt_one_iff₀]
  refine Or.inr (Real.one_lt_exp_iff.mpr ?_)
  dsimp [solidTailLogThresh]
  linarith [le_max_left h (2 * b ^ 2 * ν * Real.log (1 + solidDiamConst b ν h))]

theorem one_le_solidTailConst (b ν h : ℝ) : 1 ≤ solidTailConst b ν h :=
  le_max_left _ _

/-- Tail diameter bound for `(ν, h)`-solid arcs in a proper frontier `b`-uniform domain
(`\label{ll-13}`, `main.tex:674-677`, Väisälä 1991 Lemma 6.11). -/
theorem ll_13 [ConnectedSpace X] {G : Set X} {b ν h : ℝ} (hG : IsProperDomain G)
    (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hu : frontierDist G (γ t₀) ≤ solidTailThreshold b ν h * frontierDist G (γ 0)) :
    diam (γ '' Icc t₀ 1) ≤ solidTailConst b ν h * frontierDist G (γ t₀) := by
  obtain ⟨hν, hh, hcont, hmaps, hsol⟩ := isSolidCurve_iff.mp hγ
  have hb : 1 ≤ b := (isFrontierUniformDomain_iff.mp hunif).1
  set C₁ := solidTailFactor b ν h
  have hC1_gt1 : 1 < C₁ := Real.one_lt_exp_iff.mpr (by
    dsimp [solidTailLogThresh]; linarith [le_max_left h
      (2 * b ^ 2 * ν * Real.log (1 + solidDiamConst b ν h))])
  have hC1_pos : 0 < C₁ := zero_lt_one.trans hC1_gt1
  have hδ0 : 0 < frontierDist G (γ 0) :=
    frontierDist_pos_of_isProperDomain hG (hmaps ⟨le_rfl, zero_le_one⟩)
  have hδu : 0 < frontierDist G (γ t₀) := frontierDist_pos_of_isProperDomain hG (hmaps ht₀)
  have hC1_le_0 : C₁ * frontierDist G (γ t₀) ≤ frontierDist G (γ 0) := by
    rw [solidTailThreshold_def] at hu
    exact (le_inv_mul_iff₀ hC1_pos).mp hu
  have hcomp : ContinuousOn (fun t ↦ frontierDist G (γ t)) (Icc 0 1) :=
    (continuous_frontierDist G).continuousOn.comp hcont (fun _ _ ↦ mem_univ _)
  have hbound : ∀ t ∈ Icc t₀ 1, frontierDist G (γ t) ≤ C₁ * frontierDist G (γ t₀) := by
    intro t ht
    by_contra! hgt
    let S₂ := {s ∈ Icc t₀ 1 | C₁ * frontierDist G (γ t₀) ≤ frontierDist G (γ s)}
    let S₁ := {s ∈ Icc 0 t₀ | C₁ * frontierDist G (γ t₀) ≤ frontierDist G (γ s)}
    have hS2_closed : IsClosed S₂ :=
      (hcomp.mono (Icc_subset_Icc_left ht₀.1)).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := C₁ * frontierDist G (γ t₀)))
    have hS1_closed : IsClosed S₁ :=
      (hcomp.mono (Icc_subset_Icc_right ht₀.2)).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := C₁ * frontierDist G (γ t₀)))
    let t₂ := sInf S₂
    let t₁ := sSup S₁
    have ht2_mem : t₂ ∈ S₂ := hS2_closed.csInf_mem ⟨t, ht, hgt.le⟩ ⟨t₀, fun _ hs ↦ hs.1.1⟩
    have ht1_mem : t₁ ∈ S₁ :=
      hS1_closed.csSup_mem ⟨0, ⟨le_rfl, ht₀.1⟩, hC1_le_0⟩ ⟨t₀, fun _ hs ↦ hs.1.2⟩
    have ht1_lt : t₁ < t₀ := lt_of_le_of_ne ht1_mem.1.2 fun hEq ↦ by
      have h2 := ht1_mem.2; rw [hEq] at h2; linarith [lt_mul_of_one_lt_left hδu hC1_gt1]
    have ht0_lt : t₀ < t₂ := lt_of_le_of_ne ht2_mem.1.1 fun hEq ↦ by
      have h2 := ht2_mem.2; rw [← hEq] at h2; linarith [lt_mul_of_one_lt_left hδu hC1_gt1]
    have ht1_01 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht1_mem.1.1, ht1_mem.1.2.trans ht₀.2⟩
    have ht2_01 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans ht2_mem.1.1, ht2_mem.1.2⟩
    have ht2_eq : frontierDist G (γ t₂) = C₁ * frontierDist G (γ t₀) := by
      refine le_antisymm ?_ ht2_mem.2
      by_contra! hgt2
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hcomp t₂ ht2_01) (frontierDist G (γ t₂) - C₁ * frontierDist G (γ t₀)) (sub_pos.mpr hgt2)
      set s' := max t₀ (t₂ - δ / 2)
      have hs'_lt : s' < t₂ := max_lt ht0_lt (by linarith)
      have hs'_mem : s' ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans (le_max_left _ _), hs'_lt.le.trans ht2_01.2⟩
      have hval := hδ_ball hs'_mem (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt), neg_sub]
        have hs'_ge : t₂ - δ / 2 ≤ s' := le_max_right _ _
        linarith)
      rw [Real.dist_eq, abs_lt] at hval
      exact hs'_lt.not_ge (csInf_le ⟨t₀, fun _ hs ↦ hs.1.1⟩
        ⟨⟨le_max_left _ _, hs'_mem.2⟩, by linarith⟩)
    have ht1_eq : frontierDist G (γ t₁) = C₁ * frontierDist G (γ t₀) := by
      refine le_antisymm ?_ ht1_mem.2
      by_contra! hgt1
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hcomp t₁ ht1_01) (frontierDist G (γ t₁) - C₁ * frontierDist G (γ t₀)) (sub_pos.mpr hgt1)
      set s' := min t₀ (t₁ + δ / 2)
      have hs'_gt : t₁ < s' := lt_min ht1_lt (by linarith)
      have hs'_mem : s' ∈ Icc (0 : ℝ) 1 := ⟨ht1_01.1.trans hs'_gt.le, (min_le_left _ _).trans ht₀.2⟩
      have hval := hδ_ball hs'_mem (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
        have hs'_le : s' ≤ t₁ + δ / 2 := min_le_right _ _
        linarith)
      rw [Real.dist_eq, abs_lt] at hval
      exact hs'_gt.not_ge (le_csSup ⟨t₀, fun _ hs ↦ hs.1.2⟩
        ⟨⟨hs'_mem.1, min_le_left _ _⟩, by linarith⟩)
    let β := affineSubcurve γ t₁ t₂
    have hβ := hγ.subcurve ht1_01 ht2_01 (ht1_lt.trans ht0_lt).le
    have hβ_up : ∀ s ∈ Icc (0 : ℝ) 1, frontierDist G (β s) ≤ C₁ * frontierDist G (γ t₀) := by
      intro s hs
      set u := AffineMap.lineMap t₁ t₂ s
      change frontierDist G (γ u) ≤ C₁ * frontierDist G (γ t₀)
      have h12 : t₁ ≤ t₂ := (ht1_lt.trans ht0_lt).le
      have hu12 : u ∈ Icc t₁ t₂ :=
        (convex_Icc t₁ t₂).lineMap_mem ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ hs
      rcases le_or_gt u t₀ with hu_le | hu_gt
      · rcases eq_or_lt_of_le hu_le with heq | hu_lt
        · rw [heq]; exact (lt_mul_of_one_lt_left hδu hC1_gt1).le
        · rcases hu12.1.eq_or_lt with h_eq | ht1_u
          · exact h_eq ▸ ht1_eq.le
          · by_contra! hgt_u
            exact ht1_u.not_ge (le_csSup ⟨t₀, fun _ hs' ↦ hs'.1.2⟩
              ⟨⟨ht1_01.1.trans ht1_u.le, hu_le⟩, hgt_u.le⟩)
      · rcases hu12.2.eq_or_lt with h_eq | hu_t2
        · exact h_eq ▸ ht2_eq.le
        · by_contra! hgt_u
          exact hu_t2.not_ge (csInf_le ⟨t₀, fun _ hs' ↦ hs'.1.1⟩
            ⟨⟨hu_gt.le, hu_t2.le.trans ht2_01.2⟩, hgt_u.le⟩)
    have hdiam := ll_12 hG hunif hβ hβ_up
    have hdist12 : dist (γ t₁) (γ t₂) ≤ solidDiamConst b ν h * (C₁ * frontierDist G (γ t₀)) := by
      have hmem1 : γ t₁ ∈ β '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [β]⟩
      have hmem2 : γ t₂ ∈ β '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [β]⟩
      exact (dist_le_diam_of_mem (isCompact_Icc.image_of_continuousOn
        (isSolidCurve_iff.mp hβ).2.2.1).isBounded hmem1 hmem2).trans hdiam
    have hbhk := BHK_lem hG hunif (hmaps ht1_01) (hmaps ht2_01)
    have hk12_le : qhDist G (γ t₁) (γ t₂) ≤ 4 * b ^ 2 * Real.log (1 + solidDiamConst b ν h) := by
      have hmin12_pos : 0 < min (frontierDist G (γ t₁)) (frontierDist G (γ t₂)) :=
        lt_min (frontierDist_pos_of_isProperDomain hG (hmaps ht1_01))
          (frontierDist_pos_of_isProperDomain hG (hmaps ht2_01))
      refine hbhk.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (add_le_add_right ?_ 1)) (by positivity))
      rw [ht1_eq, ht2_eq, min_self]
      exact (div_le_iff₀ (mul_pos hC1_pos hδu)).mpr (by linarith)
    have hstep1 : solidTailLogThresh b ν h ≤ qhDist G (γ t₁) (γ t₀) := by
      have hfin := qhEDist_ne_top_of_isFrontierUniformDomain hG hunif (hmaps ht1_01) (hmaps ht₀)
      have hlog := abs_log_frontierDist_sub_le_qhDist hG hfin
      rw [ht1_eq, Real.log_mul hC1_pos.ne' hδu.ne', add_sub_cancel_right] at hlog
      dsimp only [C₁, solidTailFactor] at hlog
      rw [Real.log_exp] at hlog
      exact (le_abs_self _).trans hlog
    have hstep2 : solidTailLogThresh b ν h ≤ qhDist G (γ t₀) (γ t₂) := by
      have hfin := qhEDist_ne_top_of_isFrontierUniformDomain hG hunif (hmaps ht₀) (hmaps ht2_01)
      have hlog := abs_log_frontierDist_sub_le_qhDist hG hfin
      rw [ht2_eq, Real.log_mul hC1_pos.ne' hδu.ne', sub_add_cancel_right, abs_neg] at hlog
      dsimp only [C₁, solidTailFactor] at hlog
      rw [Real.log_exp] at hlog
      exact (le_abs_self _).trans hlog
    let s₀ : ℝ := (t₀ - t₁) / (t₂ - t₁)
    have hs₀_mem : s₀ ∈ Icc (0 : ℝ) 1 := by
      have hden : 0 < t₂ - t₁ := sub_pos.mpr (ht1_lt.trans ht0_lt)
      exact ⟨div_nonneg (sub_nonneg.mpr ht1_lt.le) hden.le,
        (div_le_one hden).mpr (by linarith)⟩
    have hβ_s₀ : β s₀ = γ t₀ := by
      dsimp [β, affineSubcurve, s₀]; rw [AffineMap.lineMap_apply_ring']
      have hne : t₂ - t₁ ≠ 0 := (sub_pos.mpr (ht1_lt.trans ht0_lt)).ne'
      congr 1; field_simp; ring
    have hβ_0 : β 0 = γ t₁ := by simp [β, affineSubcurve_apply]
    have hβ_1 : β 1 = γ t₂ := by simp [β, affineSubcurve_apply]
    have hhh : h ≤ solidTailLogThresh b ν h := by
      dsimp only [solidTailLogThresh]
      linarith [le_max_left h (2 * b ^ 2 * ν * Real.log (1 + solidDiamConst b ν h))]
    have hlog_nn : 0 ≤ solidTailLogThresh b ν h := hh.trans hhh
    let seq : Fin 3 → ℝ := ![0, s₀, 1]
    have hseq_cs : IsCoarseSeq G β h 2 seq := by
      refine isCoarseSeq_iff.mpr ⟨by omega, fun i ↦ by fin_cases i; exacts
        [⟨le_rfl, zero_le_one⟩, hs₀_mem, ⟨zero_le_one, le_rfl⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j; exacts [le_rfl, hs₀_mem.1, zero_le_one,
          absurd hij (by decide), le_rfl, hs₀_mem.2, absurd hij (by decide),
          absurd hij (by decide), le_rfl], fun j ↦ ?_⟩
      fin_cases j
      · change h ≤ qhDist G (β 0) (β s₀); rw [hβ_0, hβ_s₀]; exact hhh.trans hstep1
      · change h ≤ qhDist G (β s₀) (β 1); rw [hβ_s₀, hβ_1]; exact hhh.trans hstep2
    have hcoarse : ENNReal.ofReal (2 * solidTailLogThresh b ν h) ≤ coarseQhLength G β h := by
      rw [coarseQhLength_def]
      refine le_iSup_of_le 2 (le_iSup_of_le seq (le_iSup_of_le hseq_cs ?_))
      rw [Fin.sum_univ_two, show (2 : ℝ) * solidTailLogThresh b ν h =
        solidTailLogThresh b ν h + solidTailLogThresh b ν h by ring,
        ENNReal.ofReal_add hlog_nn hlog_nn]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
      · change solidTailLogThresh b ν h ≤ qhDist G (β 0) (β s₀)
        rw [hβ_0, hβ_s₀]; exact hstep1
      · change solidTailLogThresh b ν h ≤ qhDist G (β s₀) (β 1)
        rw [hβ_s₀, hβ_1]; exact hstep2
    have hsol12 := hsol t₁ ht1_01 t₂ ht2_01 (ht1_lt.trans ht0_lt).le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hν)
      (qhDist_nonneg G _ _))).mp (hcoarse.trans hsol12)
    have hcontra : 2 * solidTailLogThresh b ν h ≤
        4 * b ^ 2 * ν * Real.log (1 + solidDiamConst b ν h) :=
      hreal.trans (by nlinarith [mul_le_mul_of_nonneg_left hk12_le (zero_le_one.trans hν)])
    dsimp [solidTailLogThresh] at hcontra
    linarith [le_max_right h (2 * b ^ 2 * ν * Real.log (1 + solidDiamConst b ν h))]
  have himg : γ '' Icc t₀ 1 = affineSubcurve γ t₀ 1 '' Icc 0 1 := by
    ext z; simp only [mem_image, mem_Icc, affineSubcurve_apply, AffineMap.lineMap_apply_ring']
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases ht₀.2.eq_or_lt with rfl | hlt
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [show s = 1 by linarith]⟩
      · refine ⟨(s - t₀) / (1 - t₀), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        congr 1; field_simp; ring
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(1 - s) * t₀ + s * 1, ⟨by nlinarith [hs.1, ht₀.2], by nlinarith [hs.2, ht₀.2]⟩,
        by congr 1; ring⟩
  rw [himg]
  have hdiam_tail := ll_12 hG hunif (hγ.subcurve ht₀ ⟨zero_le_one, le_rfl⟩ ht₀.2) fun s hs ↦ by
    apply hbound
    rw [AffineMap.lineMap_apply_ring']
    exact ⟨by nlinarith [hs.1, ht₀.2], by nlinarith [hs.2, ht₀.2]⟩
  refine hdiam_tail.trans ?_
  rw [solidTailConst_def, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδu.le

end LemmaLl13

/-! ### 3. Two-Part Solid-Arc Bounds in Uniform Domains -/

section LemmaLl15

variable {X : Type*} [MetricSpace X]

/-- First constant `μ₂(b, ν, h) ≥ 1` for Lemma `\label{ll-15}` (`main.tex:691`). -/
noncomputable def solidInnerConst (b ν h : ℝ) : ℝ :=
  max (solidDiamConst b ν h / solidTailThreshold b ν h) (solidTailConst b ν h)

lemma solidInnerConst_def (b ν h : ℝ) : solidInnerConst b ν h =
    max (solidDiamConst b ν h / solidTailThreshold b ν h) (solidTailConst b ν h) := rfl

theorem one_le_solidInnerConst (b ν h : ℝ) : 1 ≤ solidInnerConst b ν h :=
  (one_le_solidTailConst b ν h).trans (le_max_right _ _)

/-- Second constant `μ₃(b, c, ν, h) ≥ 1` for Lemma `\label{ll-15}` (`main.tex:703`). -/
noncomputable def solidOuterConst (b c ν h : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 + 2 * (1 + 6 * c) *
    (Real.exp (h + 4 * b ^ 2 * ν * Real.log (1 + 4 * solidInnerConst b ν h)) - 1))

lemma solidOuterConst_def (b c ν h : ℝ) : solidOuterConst b c ν h = (3 / 4 : ℝ) *
    (1 + 2 * (1 + 6 * c) * (Real.exp (h + 4 * b ^ 2 * ν * Real.log
      (1 + 4 * solidInnerConst b ν h)) - 1)) := rfl

theorem solidDiam_ll14_le_solidOuterConst {b c ν h : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hν : 1 ≤ ν) (hh : 0 ≤ h) :
    6 * c * (Real.exp (2 * ν) - 1) < solidOuterConst b c ν h := by
  have hμ2 : 1 ≤ solidInnerConst b ν h := one_le_solidInnerConst b ν h
  have hlog5 : 3 / 2 < Real.log (1 + 4 * solidInnerConst b ν h) := by
    have h5 : (5 : ℝ) ≤ 1 + 4 * solidInnerConst b ν h := by linarith
    have hexp : Real.exp (3 / 2 : ℝ) < 5 := by
      have hneg : (7 / 8 : ℝ) < Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 8 : ℝ)) ≠ 0)]
      have h8 : Real.exp (1 / 8 : ℝ) < 8 / 7 := by
        rw [Real.exp_neg] at hneg
        have hinv : Real.exp (1 / 8 : ℝ) < (7 / 8 : ℝ)⁻¹ :=
          (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 7 / 8) (Real.exp_pos _)).mp hneg
        linarith [show ((7 / 8 : ℝ)⁻¹ : ℝ) = 8 / 7 by norm_num]
      have h32 : Real.exp (3 / 2 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 12 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h32]
      calc (Real.exp (1 / 8 : ℝ)) ^ 12 < (8 / 7 : ℝ) ^ 12 :=
            pow_lt_pow_left₀ h8 (Real.exp_pos _).le (by norm_num)
        _ < 5 := by norm_num
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp.trans_le h5)
  have h4b2 : 6 * ν ≤ h + 4 * b ^ 2 * ν * Real.log (1 + 4 * solidInnerConst b ν h) := by
    have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
    have hmul : 6 ≤ 4 * b ^ 2 * Real.log (1 + 4 * solidInnerConst b ν h) := by nlinarith
    nlinarith
  have hexp_ge : Real.exp (2 * ν) ^ 3 ≤
      Real.exp (h + 4 * b ^ 2 * ν * Real.log (1 + 4 * solidInnerConst b ν h)) := by
    rw [← Real.exp_nat_mul]; push_cast; exact Real.exp_le_exp.mpr (by linarith)
  set e := Real.exp (2 * ν)
  have he1 : 1 < e := Real.one_lt_exp_iff.mpr (by linarith)
  have hpoly : 8 * c * (e - 1) ≤ (3 / 4) * (1 + 2 * (1 + 6 * c) * (e ^ 3 - 1)) := by
    have he3 : e - 1 ≤ (e ^ 3 - 1) / 3 := by
      have : e ^ 3 - 1 = (e - 1) * (e ^ 2 + e + 1) := by ring
      rw [this]; nlinarith [sq_nonneg (e - 1)]
    nlinarith
  have hc_pos : 0 < 2 * c * (e - 1) := mul_pos (mul_pos zero_lt_two (zero_lt_one.trans_le hc))
    (sub_pos.mpr he1)
  calc 6 * c * (e - 1) < 8 * c * (e - 1) := by linarith
    _ ≤ (3 / 4) * (1 + 2 * (1 + 6 * c) * (e ^ 3 - 1)) := hpoly
    _ ≤ solidOuterConst b c ν h := by
        rw [solidOuterConst_def]
        gcongr

theorem two_le_solidOuterConst {b c ν h : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hν : 1 ≤ ν) (hh : 0 ≤ h) :
    2 ≤ solidOuterConst b c ν h := by
  have h1 := solidDiam_ll14_le_solidOuterConst hb hc hν hh
  have he : 3 < Real.exp (2 * ν) :=
    (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)] : (3 : ℝ) < Real.exp 2).trans_le
      (Real.exp_le_exp.mpr (by linarith))
  nlinarith [hc]

private lemma diam_image_Icc_tail_le_of_solid [ConnectedSpace X] {G : Set X} {b ν h : ℝ}
    (hG : IsProperDomain G) (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X}
    (hγ : IsSolidCurve G ν h γ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ t) ≤ frontierDist G (γ t₀))
    {v : ℝ} (hv : v ∈ Icc t₀ 1) :
    diam (γ '' Icc v 1) ≤ solidInnerConst b ν h * frontierDist G (γ v) := by
  obtain ⟨_, hh, hcont, hmaps, _⟩ := isSolidCurve_iff.mp hγ
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans hv.1, hv.2⟩
  have hδv_pos : 0 < frontierDist G (γ v) := frontierDist_pos_of_isProperDomain hG (hmaps hv01)
  have hδ0_pos : 0 < frontierDist G (γ t₀) := frontierDist_pos_of_isProperDomain hG (hmaps ht₀)
  rcases ht₀.2.eq_or_lt with rfl | ht₀_lt
  · have hv1 : v = 1 := le_antisymm hv.2 hv.1
    subst hv1
    simp only [Icc_self, image_singleton, diam_singleton]
    exact mul_nonneg ((one_le_solidInnerConst b ν h).trans' zero_le_one) hδv_pos.le
  · rcases le_or_gt (frontierDist G (γ v))
        (solidTailThreshold b ν h * frontierDist G (γ t₀)) with htail | hmain
    · let α := affineSubcurve γ t₀ 1
      have hα := hγ.subcurve ht₀ ⟨zero_le_one, le_rfl⟩ ht₀_lt.le
      set s := (v - t₀) / (1 - t₀)
      have hden : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hv.1) hden.le,
        (div_le_one hden).mpr (by linarith [hv.2])⟩
      have hα_s : α s = γ v := by
        simp only [α, affineSubcurve_apply, AffineMap.lineMap_apply_ring', s]
        congr 1; field_simp; ring
      have hα_0 : α 0 = γ t₀ := by simp [α, affineSubcurve_apply]
      have himg : γ '' Icc v 1 = α '' Icc s 1 := by
        ext z
        simp only [mem_image, mem_Icc, α, affineSubcurve_apply, AffineMap.lineMap_apply_ring']
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(w - t₀) / (1 - t₀), ⟨div_le_div_of_nonneg_right (by linarith [hw.1]) hden.le,
            (div_le_one hden).mpr (by linarith [hw.2])⟩, ?_⟩
          congr 1; field_simp; ring
        · rintro ⟨w, hw, rfl⟩
          have hw' : s ≤ w := hw.1
          have hwv : v ≤ (1 - w) * t₀ + w * 1 := by
            have h1 := (div_le_iff₀ hden).mp (show (v - t₀) / (1 - t₀) ≤ w from hw')
            linarith
          exact ⟨(1 - w) * t₀ + w * 1, ⟨hwv, by nlinarith [hw.2, ht₀_lt.le]⟩,
            by congr 1; ring⟩
      rw [himg]
      dsimp only [α] at hα_s hα_0
      rw [← hα_0, ← hα_s] at htail
      have h13 := ll_13 hG hunif hα hs htail
      rw [hα_s] at h13
      exact h13.trans (mul_le_mul_of_nonneg_right
        (by rw [solidInnerConst_def]; exact le_max_right _ _) hδv_pos.le)
    · let β := affineSubcurve γ v 1
      have hβ := hγ.subcurve hv01 ⟨zero_le_one, le_rfl⟩ hv.2
      have himg : γ '' Icc v 1 = β '' Icc 0 1 := by
        ext z
        simp only [mem_image, mem_Icc, β, affineSubcurve_apply, AffineMap.lineMap_apply_ring']
        rcases hv.2.eq_or_lt with rfl | hv_lt
        · exact ⟨fun ⟨w, hw, hzw⟩ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩,
              by simpa [show w = 1 by linarith] using hzw⟩,
            fun ⟨_, _, hzw⟩ ↦ ⟨1, ⟨le_rfl, le_rfl⟩, by simpa using hzw⟩⟩
        · have hden : 0 < 1 - v := sub_pos.mpr hv_lt
          constructor
          · rintro ⟨w, hw, rfl⟩
            refine ⟨(w - v) / (1 - v), ⟨div_nonneg (sub_nonneg.mpr hw.1) hden.le,
              (div_le_one hden).mpr (by linarith [hw.2])⟩, ?_⟩
            congr 1; field_simp; ring
          · rintro ⟨w, hw, rfl⟩
            exact ⟨(1 - w) * v + w * 1, ⟨by nlinarith [hw.1, hv.2], by nlinarith [hw.2, hv.2]⟩,
              by congr 1; ring⟩
      rw [himg]
      have h12 := ll_12 hG hunif hβ (r := frontierDist G (γ t₀)) fun w hw ↦
        hmax _ ((convex_Icc (0 : ℝ) 1).lineMap_mem hv01 ⟨zero_le_one, le_rfl⟩ hw)
      have hq_pos : 0 < solidTailThreshold b ν h := solidTailThreshold_pos
      have hdiv_le : frontierDist G (γ t₀) ≤
          frontierDist G (γ v) / solidTailThreshold b ν h :=
        (le_div_iff₀ hq_pos).mpr (by linarith)
      calc diam (β '' Icc 0 1) ≤ solidDiamConst b ν h * frontierDist G (γ t₀) := h12
        _ ≤ solidDiamConst b ν h * (frontierDist G (γ v) / solidTailThreshold b ν h) :=
            mul_le_mul_of_nonneg_left hdiv_le (solidDiamConst_pos b ν h).le
        _ = (solidDiamConst b ν h / solidTailThreshold b ν h) * frontierDist G (γ v) := by ring
        _ ≤ solidInnerConst b ν h * frontierDist G (γ v) :=
            mul_le_mul_of_nonneg_right (by rw [solidInnerConst_def]; exact le_max_left _ _)
              hδv_pos.le

/-- First part of Lemma `\label{ll-15}` (`\label{ma-0-1}`, `main.tex:686`): for a `(ν, h)`-solid
curve `γ` in a proper frontier `b`-uniform domain `G`, if `t₀ ∈ [0, 1]` maximizes `frontierDist G`
along `γ`, then every prefix `γ[0, u]` (`u ≤ t₀`) has `diam ≤ solidInnerConst * δ_G(γ u)` and
every suffix `γ[v, 1]` (`t₀ ≤ v`) has `diam ≤ solidInnerConst * δ_G(γ v)`. -/
theorem ll_15_part1 [ConnectedSpace X] {G : Set X} {b ν h : ℝ} (hG : IsProperDomain G)
    (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ t) ≤ frontierDist G (γ t₀)) :
    (∀ u ∈ Icc (0 : ℝ) t₀,
      diam (γ '' Icc 0 u) ≤ solidInnerConst b ν h * frontierDist G (γ u)) ∧
    (∀ v ∈ Icc t₀ 1,
      diam (γ '' Icc v 1) ≤ solidInnerConst b ν h * frontierDist G (γ v)) := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ diam_image_Icc_tail_le_of_solid hG hunif hγ ht₀ hmax hv⟩
  let γ' := affineSubcurve γ 1 0
  have hγ' : IsSolidCurve G ν h γ' := hγ.symm
  have ht₀' : 1 - t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
  have hmax' : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ' t) ≤ frontierDist G (γ' (1 - t₀)) := by
    intro t ht
    simp only [γ', affineSubcurve_one_zero, sub_sub_cancel]
    exact hmax (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hu' : 1 - u ∈ Icc (1 - t₀) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have himg : γ '' Icc 0 u = γ' '' Icc (1 - u) 1 := by
    ext z; simp only [mem_image, mem_Icc, γ', affineSubcurve_one_zero]
    exact ⟨fun ⟨w, hw, hzw⟩ ↦ ⟨1 - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩,
        by simpa only [sub_sub_cancel] using hzw⟩,
      fun ⟨w, hw, hzw⟩ ↦ ⟨1 - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, hzw⟩⟩
  rw [himg]
  simpa only [γ', affineSubcurve_one_zero, sub_sub_cancel] using
    diam_image_Icc_tail_le_of_solid hG hunif hγ' ht₀' hmax' hu'

private lemma diam_image_Icc_left_sub_le {γ : ℝ → X} (hcont : ContinuousOn γ (Icc 0 1))
    {ε : ℝ} (hε : 0 ≤ ε) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hosc : ∀ u ∈ Icc a b, dist (γ u) (γ a) ≤ ε) :
    diam (γ '' Icc 0 b) ≤ diam (γ '' Icc 0 a) + 2 * ε := by
  refine diam_le_of_forall_dist_le (add_nonneg diam_nonneg (by positivity)) ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hcomp_a : Bornology.IsBounded (γ '' Icc 0 a) := (isCompact_Icc.image_of_continuousOn
    (hcont.mono (Icc_subset_Icc_right ha.2))).isBounded
  rcases le_or_gt u a with hua | hau <;> rcases le_or_gt v a with hva | hav
  · exact (dist_le_diam_of_mem hcomp_a ⟨u, ⟨hu.1, hua⟩, rfl⟩ ⟨v, ⟨hv.1, hva⟩, rfl⟩).trans
      (le_add_of_nonneg_right (by positivity))
  · have h1 := dist_le_diam_of_mem hcomp_a ⟨u, ⟨hu.1, hua⟩, rfl⟩ ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩
    have h2 : dist (γ a) (γ v) ≤ ε := dist_comm (γ v) (γ a) ▸ hosc v ⟨hav.le, hv.2⟩
    linarith [dist_triangle (γ u) (γ a) (γ v)]
  · have h1 : dist (γ u) (γ a) ≤ ε := hosc u ⟨hau.le, hu.2⟩
    have h2 := dist_le_diam_of_mem hcomp_a ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩ ⟨v, ⟨hv.1, hva⟩, rfl⟩
    linarith [dist_triangle (γ u) (γ a) (γ v)]
  · have h1 : dist (γ u) (γ a) ≤ ε := hosc u ⟨hau.le, hu.2⟩
    have h2 : dist (γ a) (γ v) ≤ ε := dist_comm (γ v) (γ a) ▸ hosc v ⟨hav.le, hv.2⟩
    linarith [dist_triangle (γ u) (γ a) (γ v), diam_nonneg (s := γ '' Icc 0 a)]

private lemma continuousOn_diam_image_Icc_left {γ : ℝ → X} (hcont : ContinuousOn γ (Icc 0 1)) :
    ContinuousOn (fun s ↦ diam (γ '' Icc 0 s)) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total s s₀ with hle | hge
  · have hmono : diam (γ '' Icc 0 s) ≤ diam (γ '' Icc 0 s₀) :=
      diam_mono (image_mono (Icc_subset_Icc_right hle))
        (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_right hs₀.2))).isBounded
    have hsub := diam_image_Icc_left_sub_le hcont (by positivity : (0 : ℝ) ≤ ε / 3) hs
      fun u hu ↦ (hunif u ⟨hs.1.trans hu.1, hu.2.trans hs₀.2⟩ s hs (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        linarith [hu.2, abs_lt.mp hdist])).le
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  · have hmono : diam (γ '' Icc 0 s₀) ≤ diam (γ '' Icc 0 s) :=
      diam_mono (image_mono (Icc_subset_Icc_right hge))
        (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_right hs.2))).isBounded
    have hsub := diam_image_Icc_left_sub_le hcont (by positivity : (0 : ℝ) ≤ ε / 3) hs₀
      fun u hu ↦ (hunif u ⟨hs₀.1.trans hu.1, hu.2.trans hs.2⟩ s₀ hs₀ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        linarith [hu.2, abs_lt.mp hdist])).le
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma continuousOn_diam_image_Icc_right {γ : ℝ → X} (hcont : ContinuousOn γ (Icc 0 1)) :
    ContinuousOn (fun s ↦ diam (γ '' Icc s 1)) (Icc 0 1) := by
  let γ' := affineSubcurve γ 1 0
  have hcont' : ContinuousOn γ' (Icc 0 1) :=
    hcont.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩)
  have hmaps_sub : MapsTo (fun s : ℝ ↦ 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcomp := (continuousOn_diam_image_Icc_left hcont').comp
    ((continuous_const.sub continuous_id).continuousOn : ContinuousOn (fun s : ℝ ↦ 1 - s) _)
    hmaps_sub
  refine hcomp.congr fun s _ ↦ ?_
  congr 1; ext z
  simp only [Pi.sub_apply, id_eq, mem_image, mem_Icc, γ', affineSubcurve_one_zero]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ ⟨1 - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩,
      by simpa only [sub_sub_cancel] using hzw⟩,
    fun ⟨w, hw, hzw⟩ ↦ ⟨1 - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, hzw⟩⟩

/-- Second part of Lemma `\label{ll-15}` (`\label{ma-0-2}`, `main.tex:687`): global diameter bound
for `(ν, h)`-solid curves in a proper frontier `b`-uniform domain of a `c`-quasiconvex space. -/
theorem ll_15_part2 {c b ν h : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ) {x y : X}
    (hx : γ 0 = x) (hy : γ 1 = y) :
    diam (γ '' Icc 0 1) ≤
      max (solidOuterConst b c ν h * dist x y)
        (2 * min (frontierDist G x) (frontierDist G y) * (Real.exp h - 1)) := by
  wlog hxy_δ : frontierDist G x ≤ frontierDist G y generalizing γ x y
  · have himg : affineSubcurve γ 1 0 '' Icc 0 1 = γ '' Icc 0 1 := by
      ext z; simp only [mem_image, mem_Icc, affineSubcurve_one_zero]
      exact ⟨fun ⟨t, ht, htz⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, htz⟩,
        fun ⟨t, ht, htz⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using htz⟩⟩
    rw [← himg, dist_comm x y, min_comm (frontierDist G x) (frontierDist G y)]
    exact this hγ.symm (by simp [hy]) (by simp [hx]) (le_of_not_ge hxy_δ)
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  have hb : 1 ≤ b := (isFrontierUniformDomain_iff.mp hunif).1
  obtain ⟨hν, hh, hcont, hmaps, hsol⟩ := isSolidCurve_iff.mp hγ
  rw [min_eq_left hxy_δ]
  rcases le_or_gt (diam (γ '' Icc 0 1)) (2 * dist x y) with hsmall | hbig
  · exact le_max_of_le_left (hsmall.trans (mul_le_mul_of_nonneg_right
      (two_le_solidOuterConst hb hc hν hh) dist_nonneg))
  · rcases le_or_gt (3 * c * dist x y) (frontierDist G x) with hnear | hfar
    · have h14 := ll_14 hq hG hγ hx hy (le_min hnear (hnear.trans hxy_δ))
      rw [min_eq_left hxy_δ] at h14
      refine h14.trans (max_le_max ?_ le_rfl)
      exact mul_le_mul_of_nonneg_right (solidDiam_ll14_le_solidOuterConst hb hc hν hh).le
        dist_nonneg
    · have hxG : x ∈ G := hx ▸ hmaps ⟨le_rfl, zero_le_one⟩
      have hδx : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hxG
      have hd_pos : 0 < dist x y := by nlinarith
      have hcontL := continuousOn_diam_image_Icc_left hcont
      have hcontR := continuousOn_diam_image_Icc_right hcont
      have htargetL : dist x y / 2 ∈
          Icc (diam (γ '' Icc 0 0)) (diam (γ '' Icc 0 1)) := by
        simp only [Icc_self, image_singleton, diam_singleton]
        exact ⟨by linarith, by linarith⟩
      have htargetR : dist x y / 2 ∈
          Icc (diam (γ '' Icc 1 1)) (diam (γ '' Icc 0 1)) := by
        simp only [Icc_self, image_singleton, diam_singleton]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨t₁, ht₁, hdiam₁⟩ := intermediate_value_Icc zero_le_one hcontL htargetL
      obtain ⟨t₂, ht₂, hdiam₂⟩ := intermediate_value_Icc' zero_le_one hcontR htargetR
      dsimp only at hdiam₁ hdiam₂
      have ht12 : t₁ < t₂ := by
        by_contra! hle
        have hcomp₁ : Bornology.IsBounded (γ '' Icc 0 t₁) :=
          (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_right ht₁.2))).isBounded
        have hcomp₂ : Bornology.IsBounded (γ '' Icc t₂ 1) :=
          (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_left ht₂.1))).isBounded
        have hdiam_le : diam (γ '' Icc 0 1) ≤ diam (γ '' Icc 0 t₁) + diam (γ '' Icc t₂ 1) := by
          refine diam_le_of_forall_dist_le (add_nonneg diam_nonneg diam_nonneg) ?_
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          rcases le_or_gt u t₁ with hu1 | hu1 <;> rcases le_or_gt v t₁ with hv1 | hv1
          · exact (dist_le_diam_of_mem hcomp₁ ⟨u, ⟨hu.1, hu1⟩, rfl⟩
              ⟨v, ⟨hv.1, hv1⟩, rfl⟩).trans (le_add_of_nonneg_right diam_nonneg)
          · have h1 := dist_le_diam_of_mem hcomp₁ ⟨u, ⟨hu.1, hu1⟩, rfl⟩
              ⟨t₁, ⟨ht₁.1, le_rfl⟩, rfl⟩
            have h2 := dist_le_diam_of_mem hcomp₂ ⟨t₁, ⟨hle, ht₁.2⟩, rfl⟩
              ⟨v, ⟨hle.trans hv1.le, hv.2⟩, rfl⟩
            linarith [dist_triangle (γ u) (γ t₁) (γ v)]
          · have h1 := dist_le_diam_of_mem hcomp₂ ⟨u, ⟨hle.trans hu1.le, hu.2⟩, rfl⟩
              ⟨t₁, ⟨hle, ht₁.2⟩, rfl⟩
            have h2 := dist_le_diam_of_mem hcomp₁ ⟨t₁, ⟨ht₁.1, le_rfl⟩, rfl⟩
              ⟨v, ⟨hv.1, hv1⟩, rfl⟩
            linarith [dist_triangle (γ u) (γ t₁) (γ v)]
          · exact (dist_le_diam_of_mem hcomp₂ ⟨u, ⟨hle.trans hu1.le, hu.2⟩, rfl⟩
              ⟨v, ⟨hle.trans hv1.le, hv.2⟩, rfl⟩).trans (le_add_of_nonneg_left diam_nonneg)
        linarith
      have hfcont : ContinuousOn (fun t ↦ frontierDist G (γ t)) (Icc 0 1) :=
        (continuous_frontierDist G).continuousOn.comp hcont (fun _ _ ↦ mem_univ _)
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hmax_prop⟩ :=
        (isCompact_Icc.image_of_continuousOn hfcont).exists_isMaxOn
          ⟨frontierDist G (γ 0), mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ continuousOn_id
      have hmax : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ t) ≤ frontierDist G (γ t₀) :=
        fun t ht ↦ hmax_prop (mem_image_of_mem _ ht)
      obtain ⟨hp1, hp2⟩ := ll_15_part1 hG hunif hγ ht₀ hmax
      have hcomp₁ : Bornology.IsBounded (γ '' Icc 0 t₁) :=
        (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_right ht₁.2))).isBounded
      have hcomp₂ : Bornology.IsBounded (γ '' Icc t₂ 1) :=
        (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_left ht₂.1))).isBounded
      have hx_t₁ : dist x (γ t₁) ≤ dist x y / 2 := by
        rw [← hdiam₁]
        exact dist_le_diam_of_mem hcomp₁ ⟨0, ⟨le_rfl, ht₁.1⟩, hx⟩ ⟨t₁, ⟨ht₁.1, le_rfl⟩, rfl⟩
      have hy_t₂ : dist (γ t₂) y ≤ dist x y / 2 := by
        rw [← hdiam₂]
        exact dist_le_diam_of_mem hcomp₂ ⟨t₂, ⟨le_rfl, ht₂.2⟩, rfl⟩ ⟨1, ⟨ht₂.2, le_rfl⟩, hy⟩
      have hδt₁ : dist x y / 2 ≤ solidInnerConst b ν h * frontierDist G (γ t₁) := by
        rcases le_total t₁ t₀ with h10 | h01
        · rw [← hdiam₁]; exact hp1 t₁ ⟨ht₁.1, h10⟩
        · have hdist_y : dist x y / 2 ≤ dist (γ t₁) y := by
            have := dist_triangle x (γ t₁) y; linarith
          have hcomp_t₁1 : Bornology.IsBounded (γ '' Icc t₁ 1) :=
            (isCompact_Icc.image_of_continuousOn (hcont.mono (Icc_subset_Icc_left ht₁.1))).isBounded
          have hdiam_t₁1 := dist_le_diam_of_mem hcomp_t₁1 ⟨t₁, ⟨le_rfl, ht₁.2⟩, rfl⟩
            ⟨1, ⟨ht₁.2, le_rfl⟩, hy⟩
          exact (hdist_y.trans hdiam_t₁1).trans (hp2 t₁ ⟨h01, ht₁.2⟩)
      have hδt₂ : dist x y / 2 ≤ solidInnerConst b ν h * frontierDist G (γ t₂) := by
        rcases le_total t₀ t₂ with h02 | h20
        · rw [← hdiam₂]; exact hp2 t₂ ⟨h02, ht₂.2⟩
        · have hdist_x : dist x y / 2 ≤ dist x (γ t₂) := by
            have := dist_triangle x (γ t₂) y; linarith
          have hcomp_0t₂ : Bornology.IsBounded (γ '' Icc 0 t₂) :=
            (isCompact_Icc.image_of_continuousOn
              (hcont.mono (Icc_subset_Icc_right ht₂.2))).isBounded
          have hdiam_0t₂ := dist_le_diam_of_mem hcomp_0t₂ ⟨0, ⟨le_rfl, ht₂.1⟩, hx⟩
            ⟨t₂, ⟨ht₂.1, le_rfl⟩, rfl⟩
          exact (hdist_x.trans hdiam_0t₂).trans (hp1 t₂ ⟨ht₂.1, h20⟩)
      have hdist12 : dist (γ t₁) (γ t₂) ≤ 2 * dist x y := by
        linarith [dist_triangle (γ t₁) x y, dist_triangle (γ t₁) y (γ t₂),
          dist_comm (γ t₁) x, dist_comm y (γ t₂)]
      set μ₂ := solidInnerConst b ν h
      have hμ₂ : 1 ≤ μ₂ := one_le_solidInnerConst b ν h
      have hk12 : qhDist G (γ t₁) (γ t₂) ≤ 4 * b ^ 2 * Real.log (1 + 4 * μ₂) := by
        have hbhk := BHK_lem hG hunif (hmaps ht₁) (hmaps ht₂)
        have hmin_pos : 0 < min (frontierDist G (γ t₁)) (frontierDist G (γ t₂)) :=
          lt_min (frontierDist_pos_of_isProperDomain hG (hmaps ht₁))
            (frontierDist_pos_of_isProperDomain hG (hmaps ht₂))
        have hmin_ge : dist x y / (2 * μ₂) ≤ min (frontierDist G (γ t₁)) (frontierDist G (γ t₂)) :=
          le_min ((div_le_iff₀ (by positivity)).mpr (by linarith))
            ((div_le_iff₀ (by positivity)).mpr (by linarith))
        refine hbhk.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
          (add_le_add_right ?_ 1)) (by positivity))
        calc dist (γ t₁) (γ t₂) / min (frontierDist G (γ t₁)) (frontierDist G (γ t₂))
            ≤ (2 * dist x y) / (dist x y / (2 * μ₂)) :=
              div_le_div₀ (by positivity) hdist12 (by positivity) hmin_ge
          _ = 4 * μ₂ := by field_simp; norm_num
      set E := Real.exp (h + 4 * b ^ 2 * ν * Real.log (1 + 4 * μ₂))
      have hE_gt1 : 1 < E := by
        dsimp [E]
        refine Real.one_lt_exp_iff.mpr ?_
        have hlog_pos : 0 < Real.log (1 + 4 * μ₂) := Real.log_pos (by linarith)
        have hpos : 0 < 4 * b ^ 2 * ν * Real.log (1 + 4 * μ₂) := by positivity
        linarith
      have hmid_dist : ∀ s ∈ Icc t₁ t₂,
          dist (γ s) (γ t₁) ≤ (1 / 2) * (1 + 6 * c) * (E - 1) * dist x y := fun s hs ↦ by
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
        have hfin := qhEDist_ne_top_of_isFrontierUniformDomain hG hunif (hmaps ht₁) (hmaps hs01)
        have hd_exp := dist_le_exp_qhDist_sub_one_mul hG hfin
        have hk_s : qhDist G (γ t₁) (γ s) ≤ h + ν * qhDist G (γ t₁) (γ t₂) := by
          rcases le_or_gt (qhDist G (γ t₁) (γ s)) h with hle | hgt
          · exact hle.trans (le_add_of_nonneg_right
              (mul_nonneg (zero_le_one.trans hν) (qhDist_nonneg G _ _)))
          · let β := affineSubcurve γ t₁ t₂
            set r₀ := (s - t₁) / (t₂ - t₁)
            have hden : 0 < t₂ - t₁ := sub_pos.mpr ht12
            have hr₀ : r₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hs.1) hden.le,
              (div_le_one hden).mpr (by linarith [hs.2])⟩
            have hβ_r₀ : β r₀ = γ s := by
              simp only [β, affineSubcurve_apply, AffineMap.lineMap_apply_ring', r₀]
              congr 1; field_simp; ring
            have hβ_0 : β 0 = γ t₁ := by simp [β, affineSubcurve_apply]
            let seq : Fin 2 → ℝ := ![0, r₀]
            have hcs : IsCoarseSeq G β h 1 seq := isCoarseSeq_iff.mpr
              ⟨le_rfl, fun i ↦ by fin_cases i; exacts [⟨le_rfl, zero_le_one⟩, hr₀],
                fun i j hij ↦ by fin_cases i <;> fin_cases j; exacts
                  [le_rfl, hr₀.1, absurd hij (by decide), le_rfl],
                fun j ↦ by
                  fin_cases j; change h ≤ qhDist G (β 0) (β r₀); rw [hβ_0, hβ_r₀]; exact hgt.le⟩
            have hcoarse : ENNReal.ofReal (qhDist G (γ t₁) (γ s)) ≤ coarseQhLength G β h := by
              rw [coarseQhLength_def]
              refine le_iSup_of_le 1 (le_iSup_of_le seq (le_iSup_of_le hcs ?_))
              simp [seq, hβ_0, hβ_r₀]
            have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hν)
              (qhDist_nonneg G _ _))).mp (hcoarse.trans (hsol t₁ ht₁ t₂ ht₂ ht12.le))
            linarith
        have hhk_le : qhDist G (γ t₁) (γ s) ≤ h + 4 * b ^ 2 * ν * Real.log (1 + 4 * μ₂) :=
          hk_s.trans (add_le_add_right (by nlinarith) h)
        have hδt1_le : frontierDist G (γ t₁) ≤ (1 / 2) * (1 + 6 * c) * dist x y := by
          have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le G (γ t₁) x)
          rw [dist_comm] at hx_t₁
          linarith
        rw [dist_comm] at hd_exp
        calc dist (γ s) (γ t₁) ≤ (Real.exp (qhDist G (γ t₁) (γ s)) - 1) * frontierDist G (γ t₁) :=
              hd_exp
          _ ≤ (E - 1) * ((1 / 2) * (1 + 6 * c) * dist x y) :=
              mul_le_mul (sub_le_sub_right (Real.exp_le_exp.mpr hhk_le) 1) hδt1_le
                (frontierDist_nonneg G _) (sub_nonneg.mpr hE_gt1.le)
          _ = (1 / 2) * (1 + 6 * c) * (E - 1) * dist x y := by ring
      set K := (1 + 6 * c) * (E - 1)
      have hK_ge : 2 ≤ K := by
        have hlog5 : 3 / 2 < Real.log (1 + 4 * μ₂) := by
          have h5 : (5 : ℝ) ≤ 1 + 4 * μ₂ := by linarith
          have hexp : Real.exp (3 / 2 : ℝ) < 5 := by
            have hneg : (7 / 8 : ℝ) < Real.exp (-(1 / 8 : ℝ)) := by
              linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 8 : ℝ)) ≠ 0)]
            have h8 : Real.exp (1 / 8 : ℝ) < 8 / 7 := by
              rw [Real.exp_neg] at hneg
              have hinv : Real.exp (1 / 8 : ℝ) < (7 / 8 : ℝ)⁻¹ :=
                (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 7 / 8) (Real.exp_pos _)).mp hneg
              linarith [show ((7 / 8 : ℝ)⁻¹ : ℝ) = 8 / 7 by norm_num]
            have h32 : Real.exp (3 / 2 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 12 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [h32]
            calc (Real.exp (1 / 8 : ℝ)) ^ 12 < (8 / 7 : ℝ) ^ 12 :=
                  pow_lt_pow_left₀ h8 (Real.exp_pos _).le (by norm_num)
              _ < 5 := by norm_num
          exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp.trans_le h5)
        have h2_le_arg : 2 ≤ h + 4 * b ^ 2 * ν * Real.log (1 + 4 * μ₂) := by
          have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
          have h6 : (6 : ℝ) ≤ 4 * b ^ 2 * ν * Real.log (1 + 4 * μ₂) := by
            have h1 : 4 * (1 : ℝ) * 1 * (3 / 2) ≤ 4 * b ^ 2 * ν * Real.log (1 + 4 * μ₂) := by
              gcongr
            linarith
          linarith
        have hE_gt3 : 3 < E :=
          (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)] :
            (3 : ℝ) < Real.exp 2).trans_le (Real.exp_le_exp.mpr h2_le_arg)
        dsimp [K]; nlinarith
      have hmid_simp : ∀ s ∈ Icc t₁ t₂, dist (γ s) (γ t₁) ≤ (1 / 2) * K * dist x y := by
        intro s hs; exact (hmid_dist s hs).trans_eq (by dsimp [K]; ring)
      have hleft_diam : ∀ s ∈ Icc 0 t₁, dist (γ s) x ≤ dist x y / 2 := fun s hs ↦ by
        rw [← hdiam₁]
        exact dist_le_diam_of_mem hcomp₁ ⟨s, hs, rfl⟩ ⟨0, ⟨le_rfl, ht₁.1⟩, hx⟩
      have hright_diam : ∀ s ∈ Icc t₂ 1, dist (γ s) y ≤ dist x y / 2 := fun s hs ↦ by
        rw [← hdiam₂]
        exact dist_le_diam_of_mem hcomp₂ ⟨s, hs, rfl⟩ ⟨1, ⟨ht₂.2, le_rfl⟩, hy⟩
      have hpair : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
          dist (γ u) (γ v) ≤ solidOuterConst b c ν h * dist x y := by
        have houter_eq : solidOuterConst b c ν h = 3 / 4 + (3 / 2) * K := by
          rw [solidOuterConst_def]; dsimp [K, E, μ₂]; ring
        have hleft_mid : ∀ u ∈ Icc 0 t₁, ∀ v ∈ Icc t₁ t₂,
            dist (γ u) (γ v) ≤ solidOuterConst b c ν h * dist x y := fun u hu v hv ↦ by
          have h1 := dist_le_diam_of_mem hcomp₁ ⟨u, hu, rfl⟩ ⟨t₁, ⟨ht₁.1, le_rfl⟩, rfl⟩
          have h2 := hmid_simp v hv
          rw [hdiam₁] at h1
          have := dist_triangle_right (γ u) (γ v) (γ t₁)
          rw [houter_eq]
          nlinarith
        have hright_mid : ∀ u ∈ Icc t₂ 1, ∀ v ∈ Icc t₁ t₂,
            dist (γ u) (γ v) ≤ solidOuterConst b c ν h * dist x y := fun u hu v hv ↦ by
          have h1 := dist_le_diam_of_mem hcomp₂ ⟨u, hu, rfl⟩ ⟨t₂, ⟨le_rfl, ht₂.2⟩, rfl⟩
          have h2 := hmid_simp v hv
          have h3 := hmid_simp t₂ ⟨ht12.le, le_rfl⟩
          rw [hdiam₂] at h1
          have := dist_triangle (γ u) (γ t₂) (γ v)
          have := dist_triangle_right (γ t₂) (γ v) (γ t₁)
          rw [houter_eq]
          nlinarith
        have h_all : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v →
            dist (γ u) (γ v) ≤ solidOuterConst b c ν h * dist x y := fun u hu v hv huv ↦ by
          rcases le_or_gt u t₁ with hu1 | hu1 <;> rcases le_or_gt v t₁ with hv1 | hv1
          · exact ((dist_le_diam_of_mem hcomp₁ ⟨u, ⟨hu.1, hu1⟩, rfl⟩ ⟨v, ⟨hv.1, hv1⟩, rfl⟩).trans
              hdiam₁.le).trans (by rw [houter_eq]; nlinarith)
          · rcases le_or_gt v t₂ with hv2 | hv2
            · exact hleft_mid u ⟨hu.1, hu1⟩ v ⟨hv1.le, hv2⟩
            · have h1 := hleft_diam u ⟨hu.1, hu1⟩
              have h2 := hright_diam v ⟨hv2.le, hv.2⟩
              have := dist_triangle (γ u) x y
              have := dist_triangle (γ u) y (γ v)
              rw [dist_comm (γ v) y] at h2
              rw [houter_eq]; nlinarith
          · linarith
          · rcases le_or_gt u t₂ with hu2 | hu2
            · rcases le_or_gt v t₂ with hv2 | hv2
              · have h1 := hmid_simp u ⟨hu1.le, hu2⟩
                have h2 := hmid_simp v ⟨hv1.le, hv2⟩
                have := dist_triangle_right (γ u) (γ v) (γ t₁)
                rw [houter_eq]; nlinarith
              · rw [dist_comm]
                exact hright_mid v ⟨hv2.le, hv.2⟩ u ⟨hu1.le, hu2⟩
            · exact ((dist_le_diam_of_mem hcomp₂ ⟨u, ⟨hu2.le, hu.2⟩, rfl⟩
                ⟨v, ⟨(hu2.trans_le huv).le, hv.2⟩, rfl⟩).trans hdiam₂.le).trans
                (by rw [houter_eq]; nlinarith)
        intro u hu v hv
        rcases le_total u v with huv | hvu
        · exact h_all u hu v hv huv
        · rw [dist_comm]; exact h_all v hv u hu hvu
      refine le_max_of_le_left (diam_le_of_forall_dist_le
        (mul_nonneg (by linarith [two_le_solidOuterConst hb hc hν hh]) hd_pos.le) ?_)
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact hpair u hu v hv

/-- Combined Lemma `\label{ll-15}` (`main.tex:683-688`) bundling both subarc and global diameter
bounds for `(ν, h)`-solid curves in a proper frontier `b`-uniform domain. -/
theorem ll_15 {c b ν h : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    (hunif : IsFrontierUniformDomain G b) {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ) {x y : X}
    (hx : γ 0 = x) (hy : γ 1 = y) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist G (γ t) ≤ frontierDist G (γ t₀)) :
    ((∀ u ∈ Icc (0 : ℝ) t₀,
        diam (γ '' Icc 0 u) ≤ solidInnerConst b ν h * frontierDist G (γ u)) ∧
      (∀ v ∈ Icc t₀ 1,
        diam (γ '' Icc v 1) ≤ solidInnerConst b ν h * frontierDist G (γ v))) ∧
    diam (γ '' Icc 0 1) ≤
      max (solidOuterConst b c ν h * dist x y)
        (2 * min (frontierDist G x) (frontierDist G y) * (Real.exp h - 1)) := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  exact ⟨ll_15_part1 hG hunif hγ ht₀ hmax, ll_15_part2 hq hG hunif hγ hx hy⟩

end LemmaLl15

/-! ### 4. Coarse Length Under CQH Maps and Short-to-Solid Preservation -/

section LemmaLl001

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Pushforward of a curve `γ : ℝ → X` mapping `[0, 1]` into `G` along a homeomorphism
`f : G ≃ₜ G'`. -/
noncomputable def homeoMapCurve {G : Set X} {G' : Set Y} (f : G ≃ₜ G') {γ : ℝ → X}
    (hmaps : MapsTo γ (Icc 0 1) G) (t : ℝ) : Y :=
  if ht : t ∈ Icc (0 : ℝ) 1 then (f ⟨γ t, hmaps ht⟩ : Y)
  else (f ⟨γ 0, hmaps ⟨le_rfl, zero_le_one⟩⟩ : Y)

lemma homeoMapCurve_apply {G : Set X} {G' : Set Y} (f : G ≃ₜ G') {γ : ℝ → X}
    (hmaps : MapsTo γ (Icc 0 1) G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    homeoMapCurve f hmaps t = (f ⟨γ t, hmaps ht⟩ : Y) := by
  unfold homeoMapCurve; split_ifs; rfl

lemma continuousOn_homeoMapCurve {G : Set X} {G' : Set Y} (f : G ≃ₜ G') {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1)) (hmaps : MapsTo γ (Icc 0 1) G) :
    ContinuousOn (homeoMapCurve f hmaps) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun t : Icc (0 : ℝ) 1 ↦ (f ⟨γ t, hmaps t.2⟩ : Y)) :=
    continuous_subtype_val.comp (f.continuous.comp (Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp hcont) fun t ↦ hmaps t.2))
  exact h1.congr fun t ↦ (homeoMapCurve_apply f hmaps t.2).symm

lemma mapsTo_homeoMapCurve {G : Set X} {G' : Set Y} (f : G ≃ₜ G') {γ : ℝ → X}
    (hmaps : MapsTo γ (Icc 0 1) G) : MapsTo (homeoMapCurve f hmaps) (Icc 0 1) G' := by
  intro t ht
  rw [homeoMapCurve_apply f hmaps ht]
  exact (f ⟨γ t, hmaps ht⟩).2

/-- Congruence for `coarseQhLength` under `EqOn` on `[0, 1]`. -/
theorem coarseQhLength_congr {G : Set Y} {γ₁ γ₂ : ℝ → Y} (heq : EqOn γ₁ γ₂ (Icc 0 1)) (h : ℝ) :
    coarseQhLength G γ₁ h = coarseQhLength G γ₂ h := by
  have hle : ∀ {α β : ℝ → Y}, EqOn α β (Icc 0 1) → coarseQhLength G α h ≤ coarseQhLength G β h := by
    intro α β hαβ
    rw [coarseQhLength_def, coarseQhLength_def]
    refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun hcs ↦ ?_
    obtain ⟨hn, hmem, hmono, hstep⟩ := isCoarseSeq_iff.mp hcs
    have hcs' : IsCoarseSeq G β h n t := isCoarseSeq_iff.mpr ⟨hn, hmem, hmono, fun j ↦ by
      rw [← hαβ (hmem j.castSucc), ← hαβ (hmem j.succ)]; exact hstep j⟩
    refine le_iSup_of_le n (le_iSup_of_le t (le_iSup_of_le hcs' (Finset.sum_le_sum fun j _ ↦ ?_)))
    rw [hαβ (hmem j.castSucc), hαβ (hmem j.succ)]
  exact le_antisymm (hle heq) (hle heq.symm)

/-- Congruence for `IsSolidCurve` under `EqOn` on `[0, 1]`. -/
theorem IsSolidCurve.congr {G : Set Y} {ν h : ℝ} {γ₁ γ₂ : ℝ → Y} (hγ₁ : IsSolidCurve G ν h γ₁)
    (heq : EqOn γ₁ γ₂ (Icc 0 1)) : IsSolidCurve G ν h γ₂ := by
  obtain ⟨hν, hh, hcont, hmaps, hsol⟩ := isSolidCurve_iff.mp hγ₁
  refine isSolidCurve_iff.mpr ⟨hν, hh, hcont.congr heq.symm, fun t ht ↦ heq ht ▸ hmaps ht, ?_⟩
  intro a ha b hb hab
  have hsub_eq : EqOn (affineSubcurve γ₁ a b) (affineSubcurve γ₂ a b) (Icc 0 1) := fun s hs ↦
    heq ((convex_Icc (0 : ℝ) 1).lineMap_mem ha hb hs)
  rw [← coarseQhLength_congr hsub_eq h, ← heq ha, ← heq hb]
  exact hsol a ha b hb hab

private lemma sum_qhLength_subcurve_eq (G : Set X) {γ : ℝ → X} (hγ : IsRectifiableCurve γ) :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) → Monotone t →
      ∑ j : Fin n, qhLength G (affineSubcurve γ (t j.castSucc) (t j.succ)) =
        qhLength G (affineSubcurve γ (t 0) (t (Fin.last n)))
  | 0, t, _, _ => by simp [Fin.last, affineSubcurve_same, qhLength_const]
  | n + 1, t, hmem, hmono => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_qhLength_subcurve_eq G hγ n (t ∘ Fin.castSucc)
      (fun i ↦ hmem i.castSucc) (fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    have heq : ∑ i : Fin n, qhLength G (affineSubcurve γ (t i.castSucc.castSucc)
        (t i.castSucc.succ)) = qhLength G (affineSubcurve γ (t 0) (t (Fin.last n).castSucc)) :=
      (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]).trans ih
    rw [heq, Fin.succ_last]
    exact (qhLength_affineSubcurve_add G hγ (hmem 0) (hmem (Fin.last n).castSucc)
      (hmem (Fin.last (n + 1))) (hmono (Fin.zero_le _)) (hmono (Fin.castSucc_le_succ _))).symm

/-- Coarse quasihyperbolic length bound under `(M, C)`-coarsely quasihyperbolic homeomorphisms
(Väisälä 1991 Theorems 4.3 and 4.9, `main.tex:791-795`). -/
theorem coarseQhLength_le_of_isCoarselyQH [ConnectedSpace X] {G : Set X} {G' : Set Y}
    (hG : IsProperDomain G) {M C : ℝ} {f : G ≃ₜ G'} (hf : IsCoarselyQH M C f) {γ : ℝ → X}
    {x y : X} (hγ : IsRectifiableCurveIn G γ x y) {h : ℝ} (hh : (M + 1) * C ≤ h) :
    coarseQhLength G' (homeoMapCurve f hγ.mapsTo) h ≤ ENNReal.ofReal (M + 1) * qhLength G γ := by
  obtain ⟨hM, hC, hcqh⟩ := isCoarselyQH_iff.mp hf
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hrect := hγ.toIsRectifiableCurve
  rw [coarseQhLength_def]
  refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun hcs ↦ ?_
  obtain ⟨_, hmem, hmono, hstep⟩ := isCoarseSeq_iff.mp hcs
  have hterm : ∀ j : Fin n,
      ENNReal.ofReal (qhDist G' (homeoMapCurve f hγ.mapsTo (t j.castSucc))
        (homeoMapCurve f hγ.mapsTo (t j.succ))) ≤
      ENNReal.ofReal (M + 1) * qhLength G (affineSubcurve γ (t j.castSucc) (t j.succ)) := fun j ↦ by
    have h1 := hmem j.castSucc; have h2 := hmem j.succ
    rw [homeoMapCurve_apply f hγ.mapsTo h1, homeoMapCurve_apply f hγ.mapsTo h2]
    have hupp := (hcqh ⟨γ (t j.castSucc), hγ.mapsTo h1⟩ ⟨γ (t j.succ), hγ.mapsTo h2⟩).2
    have hlow : (M + 1) * C ≤ qhDist G' (f ⟨γ (t j.castSucc), hγ.mapsTo h1⟩)
        (f ⟨γ (t j.succ), hγ.mapsTo h2⟩) := by
      simpa only [homeoMapCurve_apply f hγ.mapsTo h1, homeoMapCurve_apply f hγ.mapsTo h2] using
        hh.trans (hstep j)
    have hMC : M * C ≤ M * qhDist G (γ (t j.castSucc)) (γ (t j.succ)) := by linarith
    have hC_le : C ≤ qhDist G (γ (t j.castSucc)) (γ (t j.succ)) :=
      (mul_le_mul_iff_right₀ hM_pos).mp hMC
    have hle_mul : qhDist G' (f ⟨γ (t j.castSucc), hγ.mapsTo h1⟩)
        (f ⟨γ (t j.succ), hγ.mapsTo h2⟩) ≤
        (M + 1) * qhDist G (γ (t j.castSucc)) (γ (t j.succ)) := by linarith
    have hk_le := qhDist_le_qhLength_subcurve hG hγ h1 h2
    have hfin := qhLength_ne_top hG (hγ.subcurve h1 h2)
    calc ENNReal.ofReal (qhDist G' _ _)
        ≤ ENNReal.ofReal
            ((M + 1) * (qhLength G (affineSubcurve γ (t j.castSucc) (t j.succ))).toReal) :=
          ENNReal.ofReal_le_ofReal (hle_mul.trans (mul_le_mul_of_nonneg_left hk_le (by linarith)))
      _ = ENNReal.ofReal (M + 1) * ENNReal.ofReal
            (qhLength G (affineSubcurve γ (t j.castSucc) (t j.succ))).toReal :=
          ENNReal.ofReal_mul (by linarith)
      _ = ENNReal.ofReal (M + 1) * qhLength G (affineSubcurve γ (t j.castSucc) (t j.succ)) := by
          rw [ENNReal.ofReal_toReal hfin]
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [← Finset.mul_sum, sum_qhLength_subcurve_eq G hrect n t hmem hmono]
  exact mul_le_mul_of_nonneg_left (qhLength_affineSubcurve_le hrect (hmem 0) (hmem (Fin.last n)))
    zero_le

/-- Subcurves of `ε`-short curves are `ε`-short in any connected metric space (without requiring
ambient quasiconvexity). -/
theorem IsShortCurve.subcurve_of_connected [ConnectedSpace X] {ε : ℝ} {G : Set X}
    (hG : IsProperDomain G) {γ : ℝ → X} {x y : X} (h : IsShortCurve G ε γ x y)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    IsShortCurve G ε (affineSubcurve γ a b) (γ a) (γ b) := by
  obtain ⟨hε, hγ, hlen⟩ := isShortCurve_iff.mp h
  have hrect := hγ.toIsRectifiableCurve
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine isShortCurve_iff.mpr ⟨hε, hγ.subcurve ha hb, ?_⟩
  have hsplit : qhLength G γ = qhLength G (affineSubcurve γ 0 a) +
      qhLength G (affineSubcurve γ a b) + qhLength G (affineSubcurve γ b 1) := by
    rw [← qhLength_affineSubcurve_add G hrect h0 ha hb ha.1 hab,
      ← qhLength_affineSubcurve_add G hrect h0 hb h1 hb.1 hb.2, affineSubcurve_zero_one]
  have hf_0a := qhLength_ne_top hG (hγ.subcurve h0 ha)
  have hf_ab := qhLength_ne_top hG (hγ.subcurve ha hb)
  have hf_b1 := qhLength_ne_top hG (hγ.subcurve hb h1)
  have htoReal := ENNReal.toReal_le_of_le_ofReal (add_nonneg (qhDist_nonneg G x y) hε) hlen
  rw [hsplit, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf_0a, hf_ab⟩) hf_b1,
    ENNReal.toReal_add hf_0a hf_ab] at htoReal
  have hk_0a : qhDist G x (γ a) ≤ (qhLength G (affineSubcurve γ 0 a)).toReal := by
    simpa only [hγ.isCurveJoining.source] using qhDist_le_qhLength_subcurve hG hγ h0 ha
  have hk_b1 : qhDist G (γ b) y ≤ (qhLength G (affineSubcurve γ b 1)).toReal := by
    simpa only [hγ.isCurveJoining.target] using qhDist_le_qhLength_subcurve hG hγ hb h1
  have he_0a : qhEDist G x (γ a) ≠ ⊤ := by
    have hle := qhEDist_le_qhLength (hγ.subcurve h0 ha)
    rw [hγ.isCurveJoining.source] at hle
    exact ne_top_of_le_ne_top hf_0a hle
  have he_ab : qhEDist G (γ a) (γ b) ≠ ⊤ :=
    ne_top_of_le_ne_top hf_ab (qhEDist_le_qhLength (hγ.subcurve ha hb))
  have he_b1 : qhEDist G (γ b) y ≠ ⊤ := by
    have hle := qhEDist_le_qhLength (hγ.subcurve hb h1)
    rw [hγ.isCurveJoining.target] at hle
    exact ne_top_of_le_ne_top hf_b1 hle
  have ht1 : qhDist G x y ≤ qhDist G x (γ a) + qhDist G (γ a) y := by
    rw [qhDist_def, qhDist_def, qhDist_def, ← ENNReal.toReal_add he_0a
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨he_ab, he_b1⟩) (qhEDist_triangle G _ _ _))]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨he_0a,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨he_ab, he_b1⟩) (qhEDist_triangle G _ _ _)⟩)
      (qhEDist_triangle G x (γ a) y)
  have ht2 : qhDist G (γ a) y ≤ qhDist G (γ a) (γ b) + qhDist G (γ b) y := by
    rw [qhDist_def, qhDist_def, qhDist_def, ← ENNReal.toReal_add he_ab he_b1]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨he_ab, he_b1⟩)
      (qhEDist_triangle G (γ a) (γ b) y)
  rw [← ENNReal.ofReal_toReal hf_ab]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Short-to-solid preservation (`\label{ll-001}`, `main.tex:779-796`): the image of an
`ε`-short curve (`0 ≤ ε ≤ 1`) under an `(M, C)`-CQH homeomorphism `f : G ≃ₜ G'` is `(ν, h)`-solid
with `ν = 4 * (C + 1) * M * (M + 1) / (2 * C + 1)` and `h = (2 * M + 1) * C + 2 * M`. -/
theorem ll_001 [ConnectedSpace X] {G : Set X} {G' : Set Y} (hG : IsProperDomain G) {M C ε : ℝ}
    {f : G ≃ₜ G'} (hf : IsCoarselyQH M C f) {γ : ℝ → X} {x y : X} (hγ : IsShortCurve G ε γ x y)
    (hε1 : ε ≤ 1) :
    IsSolidCurve G' (4 * (C + 1) * M * (M + 1) / (2 * C + 1)) ((2 * M + 1) * C + 2 * M)
      (homeoMapCurve f hγ.2.1.mapsTo) := by
  obtain ⟨hM, hC, hcqh⟩ := isCoarselyQH_iff.mp hf
  obtain ⟨hε_nn, hrect_in, _⟩ := isShortCurve_iff.mp hγ
  set ν := 4 * (C + 1) * M * (M + 1) / (2 * C + 1)
  set h := (2 * M + 1) * C + 2 * M
  have hν : 1 ≤ ν := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * C + 1)]
    have hMM : 2 ≤ M * (M + 1) := by nlinarith
    have hCM : (C + 1) * 2 ≤ (C + 1) * (M * (M + 1)) :=
      mul_le_mul_of_nonneg_left hMM (by linarith)
    linarith
  have hh : 0 ≤ h := by positivity
  refine isSolidCurve_iff.mpr ⟨hν, hh,
    continuousOn_homeoMapCurve f hrect_in.isCurveJoining.continuousOn hrect_in.mapsTo,
    mapsTo_homeoMapCurve f hrect_in.mapsTo, fun a ha b hb hab ↦ ?_⟩
  have hsub_short := hγ.subcurve_of_connected hG ha hb hab
  have hsub_in := (isShortCurve_iff.mp hsub_short).2.1
  have hsub_len := (isShortCurve_iff.mp hsub_short).2.2
  have hsub_eq : EqOn (affineSubcurve (homeoMapCurve f hrect_in.mapsTo) a b)
      (homeoMapCurve f hsub_in.mapsTo) (Icc 0 1) := fun s hs ↦ by
    have hs_ab : AffineMap.lineMap a b s ∈ Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1).lineMap_mem ha hb hs
    rw [affineSubcurve_apply, homeoMapCurve_apply f hrect_in.mapsTo hs_ab,
      homeoMapCurve_apply f hsub_in.mapsTo hs]
    rfl
  rw [coarseQhLength_congr hsub_eq h, homeoMapCurve_apply f hrect_in.mapsTo ha,
    homeoMapCurve_apply f hrect_in.mapsTo hb]
  set x₁ : G := ⟨γ a, hrect_in.mapsTo ha⟩
  set y₁ : G := ⟨γ b, hrect_in.mapsTo hb⟩
  rcases lt_or_ge (qhDist G x₁.1 y₁.1) (2 * C + 1) with hsmall | hlarge
  · have hzero : coarseQhLength G' (homeoMapCurve f hsub_in.mapsTo) h = 0 := by
      rw [coarseQhLength_def]
      refine le_antisymm (iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun hcs ↦ ?_) zero_le
      obtain ⟨hn, hmem, _, hstep⟩ := isCoarseSeq_iff.mp hcs
      have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
      let j0 : Fin n := ⟨0, hn_pos⟩
      have hstep0 := hstep j0
      have hfin := qhLength_ne_top hG hsub_in
      have h01 := qhDist_le_qhLength_subcurve hG hsub_in (hmem j0.castSucc) (hmem j0.succ)
      have hle_tot :
          qhLength G (affineSubcurve (affineSubcurve γ a b) (t j0.castSucc) (t j0.succ)) ≤
            qhLength G (affineSubcurve γ a b) :=
        qhLength_affineSubcurve_le hsub_in.toIsRectifiableCurve (hmem j0.castSucc) (hmem j0.succ)
      have htoReal_le :
          (qhLength G (affineSubcurve (affineSubcurve γ a b) (t j0.castSucc) (t j0.succ))).toReal ≤
            qhDist G x₁.1 y₁.1 + ε := by
        refine (ENNReal.toReal_mono hfin hle_tot).trans ?_
        exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (qhDist_nonneg G _ _) hε_nn) hsub_len
      have hmem1 := hmem j0.castSucc; have hmem2 := hmem j0.succ
      rw [homeoMapCurve_apply f hsub_in.mapsTo hmem1,
        homeoMapCurve_apply f hsub_in.mapsTo hmem2] at hstep0
      have hcqh0 := (hcqh ⟨affineSubcurve γ a b (t j0.castSucc), hsub_in.mapsTo hmem1⟩
        ⟨affineSubcurve γ a b (t j0.succ), hsub_in.mapsTo hmem2⟩).2
      have hlt_h : qhDist G' (f ⟨affineSubcurve γ a b (t j0.castSucc), hsub_in.mapsTo hmem1⟩)
          (f ⟨affineSubcurve γ a b (t j0.succ), hsub_in.mapsTo hmem2⟩) < h := by
        have hk_lt : qhDist G (affineSubcurve γ a b (t j0.castSucc))
            (affineSubcurve γ a b (t j0.succ)) < 2 * C + 2 := by
          have : qhDist G (affineSubcurve γ a b (t j0.castSucc))
              (affineSubcurve γ a b (t j0.succ)) ≤ qhDist G x₁.1 y₁.1 + ε := h01.trans htoReal_le
          linarith
        change qhDist G' _ _ ≤ M * qhDist G _ _ + C at hcqh0
        dsimp [h]
        nlinarith
      exact absurd (hstep0.trans_lt hlt_h) (lt_irrefl _)
    rw [hzero]
    exact zero_le
  · have hh_ge : (M + 1) * C ≤ h := by dsimp [h]; nlinarith
    have hcoarse := coarseQhLength_le_of_isCoarselyQH hG hf hsub_in hh_ge
    have hlow := (hcqh x₁ y₁).1
    have hk_pos : 0 < 2 * C + 1 := by positivity
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    have hlow_half : qhDist G x₁.1 y₁.1 / (2 * M) ≤ qhDist G' (f x₁) (f y₁) := by
      have h1 : qhDist G x₁.1 y₁.1 / 2 ≤ qhDist G x₁.1 y₁.1 - C := by linarith
      calc qhDist G x₁.1 y₁.1 / (2 * M) = (qhDist G x₁.1 y₁.1 / 2) / M := by ring
        _ ≤ (qhDist G x₁.1 y₁.1 - C) / M := div_le_div_of_nonneg_right h1 hM_pos.le
        _ ≤ qhDist G' (f x₁) (f y₁) := hlow
    have hstep1 : ENNReal.ofReal (M + 1) * qhLength G (affineSubcurve γ a b) ≤
        ENNReal.ofReal ((M + 1) * (qhDist G x₁.1 y₁.1 + ε)) := by
      refine (mul_le_mul_of_nonneg_left hsub_len zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (by linarith)]
    have hstep2 : (M + 1) * (qhDist G x₁.1 y₁.1 + ε) ≤ ν * qhDist G' (f x₁) (f y₁) := by
      have h_eps : qhDist G x₁.1 y₁.1 + ε ≤ (2 * C + 2) / (2 * C + 1) * qhDist G x₁.1 y₁.1 := by
        have : ε ≤ qhDist G x₁.1 y₁.1 / (2 * C + 1) :=
          hε1.trans ((one_le_div hk_pos).mpr hlarge)
        calc qhDist G x₁.1 y₁.1 + ε ≤ qhDist G x₁.1 y₁.1 + qhDist G x₁.1 y₁.1 / (2 * C + 1) :=
              by linarith
          _ = (2 * C + 2) / (2 * C + 1) * qhDist G x₁.1 y₁.1 := by field_simp; ring
      have h_mul : (M + 1) * ((2 * C + 2) / (2 * C + 1) * qhDist G x₁.1 y₁.1) =
          ν * (qhDist G x₁.1 y₁.1 / (2 * M)) := by
        dsimp [ν]; field_simp; ring
      have h_prod1 : (M + 1) * (qhDist G x₁.1 y₁.1 + ε) ≤
          (M + 1) * ((2 * C + 2) / (2 * C + 1) * qhDist G x₁.1 y₁.1) :=
        mul_le_mul_of_nonneg_left h_eps (by linarith)
      have h_prod2 : ν * (qhDist G x₁.1 y₁.1 / (2 * M)) ≤ ν * qhDist G' (f x₁) (f y₁) :=
        mul_le_mul_of_nonneg_left hlow_half (zero_le_one.trans hν)
      linarith
    exact hcoarse.trans (hstep1.trans (ENNReal.ofReal_le_ofReal hstep2))

end LemmaLl001

end Papers.arxiv_1501_07375
