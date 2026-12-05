module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.FqcToLocalQs
public import Papers.arxiv_1501_07375.CurvePartition
public import Papers.arxiv_1501_07375.SubinvarianceFQCCigar

/-!
# Subinvariance of Uniform Domains Under Freely Quasiconformal Mappings (Theorem 1.2)

Formalization of Section 4.2 (`\label{sec-5}`, `main.tex:1092-1445`) and Theorem 1.2
(`\label{thm1.2}`, `main.tex:434-439`) of Y. Li, M. Huang, X. Wang, and Q. Zhou,
*On the subinvariance of uniform domains in metric spaces* (`arXiv:1501.07375`): every frontier
$b_2$-uniform subdomain $D \subseteq G$ maps to a frontier-uniform domain $D' = f(D)$ under a
freely $\varphi$-quasiconformal homeomorphism $f : G \simeqₜ G'$, with quantitative uniformity
constant `thm1_2_const c b₁ b₂ φ`, plus the canonical `Metric.IsUniformDomain` corollary
`thm1_2_isUniformDomain`.

## Main declarations

- **Constants**: `fqcRho`, `thm1_2_const` (re-exporting `fqcQ`–`fqcLambda1` and `z_01`, `zz_01`,
  `zz_02` from `SubinvarianceFQCCigar`).
- **Cigar & turning verification**: `fqc_cigar_condition`, `thur_1`, `thur_2`, `thur_3`, `thur_4`,
  `zzz_003`, `zzz_004`, `fqc_turning_condition`.
- **Theorem 1.2**: `thm1_2`, `thm1_2_isUniformDomain`.

## Source correspondence

Read against `main.tex`:

- Cigar condition (`\label{zz-05}`, `main.tex:1292-1305`): `fqc_cigar_condition`.
- Turning verification (`\label{thur-1}`–`\label{thur-4}`,
  `main.tex:1308-1442`): `fqcRho` (incorporating `c`, `fqcC φ + 1`, and the unnested
  `distortionInv` denominators), `thur_1`, `thur_2`, `thur_3`, `thur_4`, `zzz_003`, `zzz_004`,
  `fqc_turning_condition`.
- Theorem 1.2 (`\label{thm1.2}`, `main.tex:434-439`): `thm1_2_const`, `thm1_2`,
  `thm1_2_isUniformDomain` (generalized by omitting the redundant completeness, non-point-cut,
  and locally John hypotheses).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Turning Constants and Elementary Bounds -/

section TurningConstants

/-- Turning-contradiction exponent `ρ(c, b₁, b₂, φ)`. -/
@[expose] noncomputable def fqcRho (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (96 * (c + 1) * (b₁ * b₂ * fqcM φ) ^ 2 * (fqcC φ + 1) /
      (fqcQ c * distortionInv φ (Real.log (3 / 2)) *
        distortionInv (hwzEta c φ) (fqcQ c / (12 * fqcLambda1 c b₁ b₂ φ ^ 2)))) *
      Real.log (1 + 4 * c * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / 6) +
    (24 * (c + 1) * fqcM φ * fqcC φ * b₂ ^ 2 /
      (fqcQ c * distortionInv φ (Real.log (3 / 2)) *
        distortionInv (hwzEta c φ) (fqcQ c / (12 * fqcLambda1 c b₁ b₂ φ ^ 2)))) +
    fqcC φ + 1

lemma fqcRho_def (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    fqcRho c b₁ b₂ φ =
      (96 * (c + 1) * (b₁ * b₂ * fqcM φ) ^ 2 * (fqcC φ + 1) /
          (fqcQ c * distortionInv φ (Real.log (3 / 2)) *
            distortionInv (hwzEta c φ) (fqcQ c / (12 * fqcLambda1 c b₁ b₂ φ ^ 2)))) *
          Real.log (1 + 4 * c * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / 6) +
        (24 * (c + 1) * fqcM φ * fqcC φ * b₂ ^ 2 /
          (fqcQ c * distortionInv φ (Real.log (3 / 2)) *
            distortionInv (hwzEta c φ) (fqcQ c / (12 * fqcLambda1 c b₁ b₂ φ ^ 2)))) +
        fqcC φ + 1 := rfl

/-- Quantitative frontier-uniformity constant `λ₀(c, b₁, b₂, φ)` for Theorem 1.2. -/
@[expose] noncomputable def thm1_2_const (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  max (2 * fqcLambda1 c b₁ b₂ φ ^ 2)
    (max (24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * Real.exp (1 + fqcC φ) *
        Real.exp (6 * fqcM φ * b₂ ^ 2 *
          (1 + fqcMu b₂ φ * hwzEta c φ (8 * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / (3 * c)))))
      (48 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * Real.exp (fqcRho c b₁ b₂ φ)))

lemma thm1_2_const_def (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    thm1_2_const c b₁ b₂ φ =
      max (2 * fqcLambda1 c b₁ b₂ φ ^ 2)
        (max (24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * Real.exp (1 + fqcC φ) *
            Real.exp (6 * fqcM φ * b₂ ^ 2 *
              (1 + fqcMu b₂ φ * hwzEta c φ (8 * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / (3 * c)))))
          (48 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * Real.exp (fqcRho c b₁ b₂ φ))) := rfl

private lemma one_le_hwzEta_one {c : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hφ : IsDistortionHomeo φ) :
    1 ≤ hwzEta c φ 1 := by
  have hqR : IsQuasiconvexSpace ℝ c := isQuasiconvexSpace_iff.mpr ⟨hc, fun x _ y _ ↦
    let hseg := TauCeti.isGeodesicSegment_lineMap x y
    have hvar : eVariationOn (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) =
        ENNReal.ofReal (dist x y) := by rw [hseg.eVariationOn_eq, edist_dist]
    ⟨AffineMap.lineMap x y, ⟨hseg.isCurveJoining,
      by rw [BoundedVariationOn, hvar]; exact ENNReal.ofReal_ne_top, fun _ _ ↦ mem_univ _⟩,
      hvar.le.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left dist_nonneg hc))⟩⟩
  have hG : IsProperDomain (Ioi (0 : ℝ)) := ⟨⟨isOpen_Ioi, isConnected_Ioi⟩,
    fun h ↦ by have : (0 : ℝ) ∈ Ioi (0 : ℝ) := h ▸ mem_univ 0; norm_num at this⟩
  have hf : IsFreelyQuasiconformal φ (Homeomorph.refl (Ioi (0 : ℝ))) := ⟨hφ, fun D hD _ ↦ by
    have himg : homeoImage (Homeomorph.refl (Ioi (0 : ℝ))) D = D := by
      ext y; simp only [mem_homeoImage_iff, Homeomorph.refl_apply]
      exact ⟨fun ⟨x, hxD, hxy⟩ ↦ hxy ▸ hxD, fun hyD ↦ ⟨⟨y, hD hyD⟩, hyD, rfl⟩⟩
    refine ⟨⟨hφ, fun x y ↦ ?_⟩, ⟨hφ, fun ⟨a, _⟩ ⟨b, _⟩ ↦ ?_⟩⟩
    · rw [restrictHomeo_coe_apply, restrictHomeo_coe_apply, himg]
      exact hφ.2 _ (qhDist_nonneg D x.1 y.1)
    · rw [restrictHomeo_symm_coe_apply, restrictHomeo_symm_coe_apply]
      change qhDist D a b ≤
        φ (qhDist (homeoImage (Homeomorph.refl (Ioi (0 : ℝ))) D) a b)
      rw [himg]; exact hφ.2 _ (qhDist_nonneg D a b)⟩
  have hqs := local_qs_fwd_ball_any hqR hqR hG hG hf (c₀ := (1 : ℝ)) zero_lt_one
  have hqδ : 0 < fqcQ c * frontierDist (Ioi (0 : ℝ)) 1 :=
    mul_pos (fqcQ_pos hc) (frontierDist_pos_of_isProperDomain hG zero_lt_one)
  set r := (fqcQ c * frontierDist (Ioi (0 : ℝ)) 1) / 2
  have hr : 0 < r := half_pos hqδ
  have hball1 : (1 + r : ℝ) ∈ ball 1 (fqcQ c * frontierDist (Ioi (0 : ℝ)) 1) := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
    dsimp [r]; linarith only [hqδ]
  have hbd := hqs.2 (mem_ball_self hqδ) hball1 hball1 zero_lt_one (hqs.1 hball1) (hqs.1 hball1)
    (ne_of_lt (lt_add_of_pos_right 1 hr)) 1 zero_lt_one (by rw [one_mul])
  simp only [Homeomorph.refl_apply, id_eq] at hbd
  change dist (1 : ℝ) (1 + r) ≤ hwzEta c φ 1 * dist (1 : ℝ) (1 + r) at hbd
  nlinarith only [hbd, dist_pos.mpr (ne_of_lt (lt_add_of_pos_right 1 hr))]

private lemma two_lambda1_sq_le_thm1_2_const (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    2 * fqcLambda1 c b₁ b₂ φ ^ 2 ≤ thm1_2_const c b₁ b₂ φ := by
  rw [thm1_2_const_def]; exact le_max_left _ _

private lemma one_le_thm1_2_const {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) : 1 ≤ thm1_2_const c b₁ b₂ φ :=
  (by nlinarith only [one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hφ] :
    (1 : ℝ) ≤ 2 * fqcLambda1 c b₁ b₂ φ ^ 2).trans (two_lambda1_sq_le_thm1_2_const c b₁ b₂ φ)

private lemma turning_const1_le_thm1_2_const (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * Real.exp (1 + fqcC φ) *
        Real.exp (6 * fqcM φ * b₂ ^ 2 *
          (1 + fqcMu b₂ φ * hwzEta c φ (8 * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / (3 * c)))) ≤
      thm1_2_const c b₁ b₂ φ := by
  rw [thm1_2_const_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)

private lemma turning_const2_le_thm1_2_const (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    48 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * Real.exp (fqcRho c b₁ b₂ φ) ≤ thm1_2_const c b₁ b₂ φ := by
  rw [thm1_2_const_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma twenty_four_c_lambda1_sq_lt_thm1_2_const {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) :
    24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 < thm1_2_const c b₁ b₂ φ := by
  have hlam1 := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hφ
  have hC := fqcC_nonneg hφ; have hM := one_le_fqcM φ; have hμ := one_le_fqcMu b₂ φ
  have hη := (isDistortionFun_hwzEta hc hφ).nonneg
    (by positivity : 0 ≤ 8 * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / (3 * c))
  have hexp1 : 1 < Real.exp (1 + fqcC φ) := Real.one_lt_exp_iff.mpr (by linarith only [hC])
  have hexp2 : 1 ≤ Real.exp (6 * fqcM φ * b₂ ^ 2 *
      (1 + fqcMu b₂ φ * hwzEta c φ (8 * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / (3 * c)))) :=
    Real.one_le_exp (by positivity)
  exact ((lt_mul_of_one_lt_right (by positivity) hexp1).trans_le
    (le_mul_of_one_le_right (by positivity) hexp2)).trans_le
    (turning_const1_le_thm1_2_const c b₁ b₂ φ)

private lemma nine_half_c_exp_lt_thm1_2_const {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) :
    (9 / 2 : ℝ) * c * Real.exp (3 / 2) < thm1_2_const c b₁ b₂ φ := by
  have hsq : 2 ≤ fqcLambda1 c b₁ b₂ φ ^ 2 := by
    nlinarith only [one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hφ]
  have hexp32 : Real.exp (3 / 2 : ℝ) < 9 :=
    (Real.exp_lt_exp.mpr (by norm_num : (3 / 2 : ℝ) < 2)).trans
      (by rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          nlinarith only [fqcExp_one_lt_three, Real.exp_pos 1])
  nlinarith only [hc, hexp32, hsq, twenty_four_c_lambda1_sq_lt_thm1_2_const hc hb₁ hb₂ hφ]

end TurningConstants

/-! ### 2. Completing the `2 * λ₁^2`-Cigar Condition -/

section CigarCompletion

private lemma fqc_cigar_half {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y') (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    (t_a t_u : ℝ) (ht_a : t_a ∈ Icc (0 : ℝ) 1) (ht_u : t_u ∈ Icc (0 : ℝ) 1) (hau : t_a ≤ t_u)
    (ha_len : (eVariationOn (affineSubcurve γ' 0 t_a) (Icc 0 1)).toReal ≤
      fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t_a))
    (hmax_u : ∀ t ∈ Icc t_a t_u,
      frontierDist (homeoImage f D) (γ' t) ≤ frontierDist (homeoImage f D) (γ' t_u))
    (hmid : ∀ t ∈ Icc t_a t_u,
      frontierDist G (γ t) ≤ fqcLambda2 c b₁ b₂ φ * frontierDist D (γ t)) :
    ∀ t ∈ Icc t_a t_u, (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal ≤
      2 * fqcLambda1 c b₁ b₂ φ ^ 2 * frontierDist (homeoImage f D) (γ' t) := by
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hb₁ : 1 ≤ b₁ := hunifG'.1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  obtain ⟨k, tp, htp0, htpk1, htp_mono, htp_val, hpart1, hpart2⟩ :=
    zz_02 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε1 hγ_eq ht_a ht_u hau hmax_u hmid
  have hrect := hγ'.2.1.toIsRectifiableCurve
  have hδa_pos := frontierDist_pos_of_isProperDomain
    (isProperDomain_homeoImage f hG' hDG hD_dom) (hγ'.2.1.mapsTo ht_a)
  set lam2 := fqcLambda2 c b₁ b₂ φ; set lam1 := fqcLambda1 c b₁ b₂ φ
  set Epow := (1 + lam2 ^ 4) ^ (32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * lam2)
  have htp_01 : ∀ i ≤ k + 1, tp i ∈ Icc (0 : ℝ) 1 := fun i hik ↦
    ⟨ht_a.1.trans (htp0 ▸ htp_mono (a := 0) ⟨Nat.zero_le _, by omega⟩
      (b := i) ⟨Nat.zero_le _, hik⟩ (Nat.zero_le i)),
      (htpk1 ▸ htp_mono (a := i) ⟨Nat.zero_le _, hik⟩ (b := k + 1)
        ⟨Nat.zero_le _, le_rfl⟩ hik).trans ht_u.2⟩
  intro t ht
  let J : Finset ℕ := (Finset.range (k + 1)).filter (fun i ↦ tp i ≤ t)
  have h0J : 0 ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos k), by rw [htp0]; exact ht.1⟩
  set j := J.max' ⟨0, h0J⟩
  have hj_mem := Finset.mem_filter.mp (J.max'_mem ⟨0, h0J⟩)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
  have ht_le_tpj1 : t ≤ tp (j + 1) := by
    by_contra! hgt
    have hj_lt_k : j < k := hj_le.eq_or_lt.elim
      (fun hj_eq ↦ by rw [hj_eq, htpk1] at hgt; exact absurd ht.2 hgt.not_ge) id
    exact absurd (J.le_max' (j + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.add_lt_add_right hj_lt_k 1), hgt.le⟩)) (by omega)
  have hadd0t := toReal_eVariationOn_affineSubcurve_add hrect ⟨le_rfl, zero_le_one⟩ ht_a
    ⟨ht_a.1.trans ht.1, ht.2.trans ht_u.2⟩ ht_a.1 ht.1
  have hmono_tail := toReal_eVariationOn_affineSubcurve_mono hrect ht_a
    (htp_01 (j + 1) (Nat.add_le_add_right hj_le 1)) le_rfl ht.1 ht_le_tpj1
  have hsum_eq : ∀ m ≤ k + 1, (eVariationOn (affineSubcurve γ' (tp 0) (tp m)) (Icc 0 1)).toReal =
      ∑ i ∈ Finset.range m,
        (eVariationOn (affineSubcurve γ' (tp i) (tp (i + 1))) (Icc 0 1)).toReal := fun m hm ↦ by
    induction m with
    | zero => rw [Finset.range_zero, Finset.sum_empty, fqc_eVariationOn_same_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      exact toReal_eVariationOn_affineSubcurve_add hrect (htp_01 0 (Nat.zero_le _))
        (htp_01 m (by omega)) (htp_01 (m + 1) hm) (htp_mono (a := 0) ⟨Nat.zero_le _, by omega⟩
          (b := m) ⟨Nat.zero_le _, by omega⟩ (Nat.zero_le _)) (htp_mono (a := m)
          ⟨Nat.zero_le _, by omega⟩ (b := m + 1) ⟨Nat.zero_le _, hm⟩ (Nat.le_succ m))
  have hlam2_ge := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hf.1
  have hsum_len : (eVariationOn (affineSubcurve γ' t_a (tp (j + 1))) (Icc 0 1)).toReal ≤
      2 * lam2 ^ 4 * frontierDist (homeoImage f D) (γ' (tp j)) := by
    rw [← htp0, hsum_eq (j + 1) (Nat.add_le_add_right hj_le 1)]
    have hgeom : ∑ i ∈ Finset.range (j + 1), (2 : ℝ) ^ i ≤ 2 * (2 : ℝ) ^ j := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ']; norm_num
    calc _ ≤ lam2 ^ 4 * frontierDist (homeoImage f D) (γ' t_a) *
            ∑ i ∈ Finset.range (j + 1), (2 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi ↦ by
            have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj_le
            exact (hpart1 i hik).trans_eq (by rw [htp_val i hik]; ring)
      _ ≤ lam2 ^ 4 * frontierDist (homeoImage f D) (γ' t_a) * (2 * (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * lam2 ^ 4 * frontierDist (homeoImage f D) (γ' (tp j)) := by
          rw [htp_val j hj_le]; ring
  have hδa_le_δj : frontierDist (homeoImage f D) (γ' t_a) ≤
      frontierDist (homeoImage f D) (γ' (tp j)) := by
    rw [htp_val j hj_le]; exact le_mul_of_one_le_left hδa_pos.le (one_le_pow₀ (by norm_num))
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hf.1
  have hlam1_nn : 0 ≤ lam1 := by linarith only [hlam1_ge]
  have h1 : (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal ≤
      (lam1 + 2 * lam2 ^ 4) * frontierDist (homeoImage f D) (γ' (tp j)) :=
    by linarith only [hadd0t, hmono_tail, hsum_len,
      ha_len.trans (mul_le_mul_of_nonneg_left hδa_le_δj hlam1_nn)]
  have hE_le : Epow ≤ lam1 := by
    change Epow ≤ fqcLambda1 c b₁ b₂ φ; rw [fqcLambda1_def]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _)
      (by nlinarith only [hlam2_ge])
  have hcoeff : (lam1 + 2 * lam2 ^ 4) * Epow ≤ 2 * lam1 ^ 2 := by
    have hA : lam1 * Epow ≤ lam1 ^ 2 :=
      (mul_le_mul_of_nonneg_left hE_le hlam1_nn).trans_eq (by ring)
    have hB : 2 * lam2 ^ 4 * Epow ≤ lam1 ^ 2 :=
      ((mul_le_mul_of_nonneg_right (two_mul_fqcLambda2_sq_le_fqcLambda1 hc hb₁ hb₂ hf.1)
        hlam1_nn).trans_eq' (by dsimp [lam1, lam2, Epow]; rw [fqcLambda1_def]; ring)).trans_eq
          (by ring)
    linarith only [hA, hB]
  exact ((h1.trans (mul_le_mul_of_nonneg_left (hpart2 j hj_le t ⟨hj_mem.2, ht_le_tpj1⟩).le
    (by positivity))).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hcoeff (frontierDist_nonneg _ _))

private lemma fqc_cigar_side_sel {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hb₁ : 1 ≤ b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    (t_z0 : ℝ) (ht_z0 : t_z0 ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist D (γ t) ≤ frontierDist D (γ t_z0)) :
    ∃ t_a ∈ Icc (0 : ℝ) t_z0,
      (∀ t ∈ Icc (0 : ℝ) t_a, (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal ≤
        fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t)) ∧
      (t_a = t_z0 ∨ ∀ t ∈ Icc t_a t_z0,
        frontierDist G (γ t) ≤ fqcLambda2 c b₁ b₂ φ * frontierDist D (γ t)) := by
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  set D' := homeoImage f D; set lam1 := fqcLambda1 c b₁ b₂ φ
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hf.1
  by_cases h : ∃ t ∈ Icc (0 : ℝ) t_z0,
      lam1 * frontierDist D' (γ' t) < (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal
  · obtain ⟨s₀, hs₀, hgt⟩ := h
    let g : ℝ → ℝ := fun t ↦
      (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal - lam1 * frontierDist D' (γ' t)
    have hg_cont : ContinuousOn g (Icc 0 t_z0) :=
      (continuousOn_toReal_eVariationOn_left hγ'.2.1.toIsRectifiableCurve ⟨le_rfl, zero_le_one⟩
        ht_z0).sub (continuousOn_const.mul ((continuous_frontierDist D').continuousOn.comp
        (hγ'.2.1.1.continuousOn.mono (Icc_subset_Icc_right ht_z0.2)) fun _ _ ↦ mem_univ _))
    have hg0 : g 0 < 0 := by
      have h0_pos := frontierDist_pos_of_isProperDomain hD'_prop
        (hγ'.2.1.mapsTo ⟨le_rfl, zero_le_one⟩)
      dsimp [g]; rw [fqc_eVariationOn_same_zero, zero_sub]; nlinarith only [hlam1_ge, h0_pos]
    obtain ⟨t_a, ht_a, _, _, hga_eq, hga_lt, hga_le⟩ :=
      exists_first_hitting_zero hg_cont hg0 hs₀ (by dsimp [g]; linarith only [hgt])
    exact ⟨t_a, ht_a, fun t ht ↦ by dsimp [g] at hga_le; linarith only [hga_le t ht],
      Or.inr (z_01 hqX hqY hG hG' hb₁ hf hDG hD_dom hD_unif hγ' hε0 hε1 hγ_eq ht_z0 hmax ht_a
        (by dsimp [g] at hga_eq; linarith only [hga_eq])
        (fun t ht ↦ by dsimp [g] at hga_lt; linarith only [hga_lt t ht]))⟩
  · push Not at h; exact ⟨t_z0, ⟨ht_z0.1, le_rfl⟩, h, Or.inl rfl⟩

/-- Cigar condition (`\label{zz-05}`, `main.tex:1292-1305`): every `ε`-short curve `γ'` in
`D' = f(D)` with `0 < ε ≤ 1` is a `2 * λ₁^2`-cone curve. -/
theorem fqc_cigar_condition {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsConeCurve (homeoImage f D) (2 * fqcLambda1 c b₁ b₂ φ ^ 2) γ' x' y' := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hb₁ : 1 ≤ b₁ := hunifG'.1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  set D' := homeoImage f D; set lam1 := fqcLambda1 c b₁ b₂ φ; set lam2 := fqcLambda2 c b₁ b₂ φ
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hf.1
  have h2lam1_ge1 : 1 ≤ 2 * lam1 ^ 2 := by nlinarith only [hlam1_ge]
  have hlam1_le_sq : lam1 ≤ 2 * lam1 ^ 2 := by nlinarith only [hlam1_ge]
  have hγ'_in := hγ'.2.1
  obtain ⟨γ, hγ_eq⟩ : ∃ γ : ℝ → X, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'_in.mapsTo ht)⟩ : X) :=
    ⟨fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
      (f.symm ⟨γ' t, homeoImage_subset f D (hγ'_in.mapsTo ht)⟩ : X) else (hG.nonempty).some,
      fun t ht ↦ by dsimp; split_ifs; rfl⟩
  have hγ_solid :=
    isSolidCurve_preimage_of_isShortCurve hqX hqY hG hG' hf hDG hD_dom hγ' hε1 hγ_eq
  obtain ⟨t_z0, ht_z0, hmax⟩ :=
    exists_isMaxOn_frontierDist (D := D) (isSolidCurve_iff.mp hγ_solid).2.2.1
  have hcont_d' : ContinuousOn (fun t ↦ frontierDist D' (γ' t)) (Icc 0 1) :=
    (continuous_frontierDist D').continuousOn.comp hγ'_in.1.continuousOn fun _ _ ↦ mem_univ _
  obtain ⟨t_a, ht_a, hleft_short, ha_alt⟩ := fqc_cigar_side_sel hqX hqY hG hG' hb₁ hf hDG
    hD_dom hD_unif hγ' hε0 hε1 hγ_eq t_z0 ht_z0 hmax
  let γ'_rev := affineSubcurve γ' 1 0; let γ_rev := affineSubcurve γ 1 0
  have hγ'_rev : IsShortCurve D' ε γ'_rev y' x' := isShortCurve_symm hγ'
  have hγ_rev_eq : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), γ_rev s =
      (f.symm ⟨γ'_rev s, homeoImage_subset f D (hγ'_rev.2.1.mapsTo hs)⟩ : X) := fun s hs ↦ by
    simp only [γ_rev, γ'_rev, affineSubcurve_one_zero]
    exact hγ_eq (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  have hrev_max : ∀ s ∈ Icc (0 : ℝ) 1,
      frontierDist D (γ_rev s) ≤ frontierDist D (γ_rev (1 - t_z0)) := fun s hs ↦ by
    simp only [γ_rev, affineSubcurve_one_zero, sub_sub_cancel]
    exact hmax (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  obtain ⟨s_b, hs_b, hrev_short, hsb_alt⟩ := fqc_cigar_side_sel hqX hqY hG hG' hb₁ hf hDG
    hD_dom hD_unif hγ'_rev hε0 hε1 hγ_rev_eq (1 - t_z0)
    ⟨by linarith only [ht_z0.2], by linarith only [ht_z0.1]⟩ hrev_max
  set t_b := 1 - s_b
  have ht_b : t_b ∈ Icc t_z0 (1 : ℝ) := ⟨by linarith only [hs_b.2], by linarith only [hs_b.1]⟩
  have hright_short : ∀ t ∈ Icc t_b (1 : ℝ),
      (eVariationOn (affineSubcurve γ' t 1) (Icc 0 1)).toReal ≤ lam1 * frontierDist D' (γ' t) :=
    fun t ht ↦ by
      have hr := hrev_short (1 - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      rw [toReal_eVariationOn_rev_left ⟨ht_z0.1.trans (ht_b.1.trans ht.1), ht.2⟩] at hr
      simpa only [γ'_rev, affineSubcurve_one_zero, sub_sub_cancel] using hr
  have hsplit : (t_a = t_z0 ∧ t_b = t_z0) ∨
      ∀ t ∈ Icc t_a t_b, frontierDist G (γ t) ≤ lam2 * frontierDist D (γ t) := by
    rcases ha_alt with hta_eq | hmid_a <;> rcases hsb_alt with hsb_eq | hmid_b
    · exact Or.inl ⟨hta_eq, by dsimp [t_b]; linarith only [hsb_eq]⟩
    · exact Or.inr fun t ht ↦ by
        simpa only [γ_rev, affineSubcurve_one_zero, sub_sub_cancel] using hmid_b (1 - t)
          ⟨by linarith only [ht.2], by linarith only [hta_eq, ht.1]⟩
    · exact Or.inr fun t ht ↦ hmid_a t ⟨ht.1, by dsimp [t_b] at ht; linarith only [hsb_eq, ht.2]⟩
    · exact Or.inr fun t ht ↦ (le_total t t_z0).elim (fun htz ↦ hmid_a t ⟨ht.1, htz⟩) fun htz ↦ by
        simpa only [γ_rev, affineSubcurve_one_zero, sub_sub_cancel] using
          hmid_b (1 - t) ⟨by linarith only [ht.2], by linarith only [htz]⟩
  rcases hsplit with ⟨hta_eq, htb_eq⟩ | hmid_ab
  · refine isConeCurve_of_double_side (t₀ := t_z0) h2lam1_ge1 hγ'_in ?_ ?_
    · intro t ht; rw [← hta_eq] at ht
      exact (hleft_short t ht).trans
        (mul_le_mul_of_nonneg_right hlam1_le_sq (frontierDist_nonneg _ _))
    · intro t ht; rw [← htb_eq] at ht
      exact (hright_short t ht).trans
        (mul_le_mul_of_nonneg_right hlam1_le_sq (frontierDist_nonneg _ _))
  · have ht_a_01 : t_a ∈ Icc (0 : ℝ) 1 := ⟨ht_a.1, ht_a.2.trans ht_z0.2⟩
    have ht_b_01 : t_b ∈ Icc (0 : ℝ) 1 := ⟨ht_z0.1.trans ht_b.1, ht_b.2⟩
    obtain ⟨t_u, ht_u, ht_u_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨t_a, le_rfl, ht_a.2.trans ht_b.1⟩ (hcont_d'.mono (Icc_subset_Icc ht_a_01.1 ht_b_01.2))
    have ht_u_01 : t_u ∈ Icc (0 : ℝ) 1 := ⟨ht_a_01.1.trans ht_u.1, ht_u.2.trans ht_b_01.2⟩
    have hhalf_left := fqc_cigar_half hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε1 hγ_eq
      t_a t_u ht_a_01 ht_u_01 ht_u.1 (hleft_short t_a ⟨ht_a.1, le_rfl⟩)
      (fun t ht ↦ ht_u_max ⟨ht.1, ht.2.trans ht_u.2⟩)
      (fun t ht ↦ hmid_ab t ⟨ht.1, ht.2.trans ht_u.2⟩)
    have hhalf_right := fqc_cigar_half hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ'_rev hε1
      hγ_rev_eq (1 - t_b) (1 - t_u) ⟨by linarith only [ht_b_01.2], by linarith only [ht_b_01.1]⟩
      ⟨by linarith only [ht_u_01.2], by linarith only [ht_u_01.1]⟩ (by linarith only [ht_u.2])
      (by rw [toReal_eVariationOn_rev_left ht_b_01]
          simpa only [γ'_rev, affineSubcurve_one_zero, sub_sub_cancel] using
            hright_short t_b ⟨le_rfl, ht_b.2⟩)
      (fun s hs ↦ by
        simp only [γ'_rev, affineSubcurve_one_zero, sub_sub_cancel]
        exact ht_u_max ⟨by linarith only [ht_u.1, hs.2], by linarith only [hs.1]⟩)
      (fun s hs ↦ by
        simp only [γ_rev, affineSubcurve_one_zero]
        exact hmid_ab (1 - s) ⟨by linarith only [ht_u.1, hs.2], by linarith only [hs.1]⟩)
    refine isConeCurve_of_double_side (t₀ := t_u) h2lam1_ge1 hγ'_in (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rcases le_total t t_a with hta | hta
      · exact (hleft_short t ⟨ht.1, hta⟩).trans
          (mul_le_mul_of_nonneg_right hlam1_le_sq (frontierDist_nonneg _ _))
      · exact hhalf_left t ⟨hta, ht.2⟩
    · rcases le_total t_b t with htb | htb
      · exact (hright_short t ⟨htb, ht.2⟩).trans
          (mul_le_mul_of_nonneg_right hlam1_le_sq (frontierDist_nonneg _ _))
      · have hr := hhalf_right (1 - t) ⟨by linarith only [htb], by linarith only [ht.1]⟩
        rw [toReal_eVariationOn_rev_left ⟨ht_u_01.1.trans ht.1, ht.2⟩] at hr
        simpa only [γ'_rev, affineSubcurve_one_zero, sub_sub_cancel] using hr

end CigarCompletion

/-! ### 3. Turning Verification: Claims `thur_1`–`thur_4`, `zzz_003`, `zzz_004` -/

section TurningVerification

private lemma mon_4_max {Y : Type*} [MetricSpace Y] {c ε : ℝ} (hq : IsQuasiconvexSpace Y c)
    {D' : Set Y} (hD' : IsProperDomain D') {x' y' : Y} (hx' : x' ∈ D') (hy' : y' ∈ D')
    {γ' : ℝ → Y} (hγ' : IsShortCurve D' ε γ' x' y') (hε : ε ≤ (1 / 2) * qhDist D' x' y')
    (hdist : dist x' y' ≤ (1 / (3 * c)) * max (frontierDist D' x') (frontierDist D' y')) :
    (eVariationOn γ' (Icc 0 1)).toReal ≤ (9 / 2) * c * Real.exp (3 / 2) * dist x' y' := by
  wlog hle : frontierDist D' y' ≤ frontierDist D' x' generalizing γ' x' y'
  · have hvar : eVariationOn (affineSubcurve γ' 1 0) (Icc 0 1) = eVariationOn γ' (Icc 0 1) := by
      rw [eVariationOn_affineSubcurve_eq, uIcc_comm, uIcc_of_le zero_le_one]
    rw [← hvar, dist_comm x' y']
    refine this hy' hx' (isShortCurve_symm hγ') (by rwa [qhDist_comm]) ?_ (le_of_not_ge hle)
    rwa [dist_comm y' x', max_comm]
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hq.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  obtain ⟨hε0, hrect_in, hlen⟩ := isShortCurve_iff.mp hγ'
  have hδx := frontierDist_pos_of_isProperDomain hD' hx'
  have hδy := frontierDist_pos_of_isProperDomain hD' hy'
  rw [max_eq_left hle] at hdist
  have hk_le : qhDist D' x' y' ≤ 3 * c * (dist x' y' / frontierDist D' x') :=
    (ll_11_le hq hD' hx' hy' (Or.inl (by simpa only [one_div_mul_eq_div] using hdist))).2
  set L := (eVariationOn γ' (Icc 0 1)).toReal
  have hlog_le : Real.log (1 + L / frontierDist D' y') ≤ qhDist D' x' y' + ε := by
    have hlog := log_one_add_length_div_le_qhLength hD' hrect_in
    rw [min_eq_right hle] at hlog
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (qhDist_nonneg D' x' y') hε0)).mp
      (hlog.trans hlen)
  have hlog_bound : Real.log (1 + L / frontierDist D' y') ≤
      (9 / 2) * c * (dist x' y' / frontierDist D' x') := by linarith only [hlog_le, hk_le, hε]
  have h32 : (9 / 2) * c * (dist x' y' / frontierDist D' x') ≤ 3 / 2 := by
    have hdiv : dist x' y' / frontierDist D' x' ≤ 1 / (3 * c) :=
      (div_le_iff₀ hδx).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (9 / 2 : ℝ) * c)
    linarith only [hmul, show (9 / 2 : ℝ) * c * (1 / (3 * c)) = 3 / 2 by field_simp; ring]
  have h1u_le : 1 + L / frontierDist D' y' ≤ Real.exp (3 / 2) :=
    (Real.log_le_iff_le_exp (by positivity)).mp (hlog_bound.trans h32)
  have hu_le_log : L / frontierDist D' y' ≤
      Real.exp (3 / 2) * Real.log (1 + L / frontierDist D' y') := by
    set u := L / frontierDist D' y'
    have hu : 0 ≤ u := div_nonneg ENNReal.toReal_nonneg hδy.le
    have hinv_log := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [hu] : 0 < 1 + u))
    rw [Real.log_inv] at hinv_log
    have hsub : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
    have hdiv_log : u / (1 + u) ≤ Real.log (1 + u) := by linarith only [hinv_log, hsub]
    have h1 := (div_le_iff₀ (by positivity : 0 < 1 + u)).mp hdiv_log
    nlinarith only [h1, h1u_le, Real.log_nonneg (by linarith only [hu] : 1 ≤ 1 + u)]
  have hL_y : L ≤ (9 / 2) * c * Real.exp (3 / 2) * dist x' y' *
      (frontierDist D' y' / frontierDist D' x') :=
    ((div_le_iff₀ hδy).mp (hu_le_log.trans (mul_le_mul_of_nonneg_left hlog_bound
      (Real.exp_pos _).le))).trans_eq (by field_simp [hδx.ne'])
  exact (hL_y.trans (mul_le_mul_of_nonneg_left ((div_le_one hδx).mpr hle)
    (by positivity))).trans_eq (mul_one _)

private lemma thur_left_side {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w1 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1)
    (hw1_len : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y') :
    6 * c * dist x' y' ≤ frontierDist (homeoImage f D) (γ' t_w1) ∧
      frontierDist (homeoImage f D) (γ' t_w1) / 2 ≤ dist x' (γ' t_w1) ∧
      frontierDist (homeoImage f D) (γ' t_w1) ≤
        24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y' := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hb₁ : 1 ≤ b₁ := hunifG'.1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  set D' := homeoImage f D; set lam1 := fqcLambda1 c b₁ b₂ φ
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hf.1
  have h24 : 24 * c * lam1 ^ 2 < thm1_2_const c b₁ b₂ φ :=
    twenty_four_c_lambda1_sq_lt_thm1_2_const hc hb₁ hb₂ hf.1
  have hd_pos : 0 < dist x' y' :=
    (mul_nonneg (by positivity) (le_max_of_le_left (frontierDist_nonneg D' x'))).trans_lt
      hmax_dist
  have hcone := fqc_cigar_condition hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
  have hadd := toReal_eVariationOn_affineSubcurve_add hγ'.2.1.toIsRectifiableCurve
    ⟨le_rfl, zero_le_one⟩ ht1 ⟨zero_le_one, le_rfl⟩ ht1.1 ht1.2
  rw [affineSubcurve_zero_one] at hadd
  have hright_gt : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal ≤
      (eVariationOn (affineSubcurve γ' t_w1 1) (Icc 0 1)).toReal := by
    have hmul := mul_lt_mul_of_pos_right h24 hd_pos
    linarith only [hlen_gt, hmul, hadd, hw1_len]
  have hcone_t1 := hcone.2.2 t_w1 ht1
  have hcone_le : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal ≤
      2 * lam1 ^ 2 * frontierDist D' (γ' t_w1) := by
    have heq_l : eVariationOn γ' (Icc 0 t_w1) =
        eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1) := by
      rw [eVariationOn_affineSubcurve_eq, uIcc_of_le ht1.1]
    have hle_min : eVariationOn γ' (Icc 0 t_w1) ≤ eVariationOn γ' (Icc t_w1 1) := by
      have hfin_l := ne_top_of_le_ne_top hγ'.2.1.boundedVariationOn
        (eVariationOn.mono γ' (Icc_subset_Icc_right ht1.2))
      have hfin_r := ne_top_of_le_ne_top hγ'.2.1.boundedVariationOn
        (eVariationOn.mono γ' (Icc_subset_Icc_left ht1.1))
      rw [← ENNReal.toReal_le_toReal hfin_l hfin_r, heq_l,
        ← uIcc_of_le ht1.2, ← eVariationOn_affineSubcurve_eq]
      exact hright_gt
    rw [min_eq_left hle_min, heq_l] at hcone_t1
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (frontierDist_nonneg _ _)) hcone_t1
  have h6c : 6 * c * dist x' y' ≤ frontierDist D' (γ' t_w1) :=
    le_of_mul_le_mul_left (by linarith only [hw1_len, hcone_le] :
      2 * lam1 ^ 2 * (6 * c * dist x' y') ≤ 2 * lam1 ^ 2 * frontierDist D' (γ' t_w1))
      (by positivity)
  have hδx_lt : frontierDist D' x' < 3 * c * dist x' y' := by
    have h1 : frontierDist D' x' / (3 * c) < dist x' y' :=
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans_lt hmax_dist).trans_eq'
        (by ring)
    exact ((div_lt_iff₀ (by positivity : 0 < 3 * c)).mp h1).trans_eq (by ring)
  have hdist_low : frontierDist D' (γ' t_w1) / 2 ≤ dist x' (γ' t_w1) := by
    have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le D' (γ' t_w1) x')
    rw [dist_comm (γ' t_w1) x'] at hlip
    linarith only [hlip, hδx_lt, h6c]
  have hdist_up : dist x' (γ' t_w1) ≤ 12 * c * lam1 ^ 2 * dist x' y' := by
    simpa only [hγ'.2.1.isCurveJoining.source, hw1_len] using
      dist_le_toReal_eVariationOn_affineSubcurve hγ'.2.1.toIsRectifiableCurve
        ⟨le_rfl, zero_le_one⟩ ht1
  exact ⟨h6c, hdist_low, by linarith only [hdist_low, hdist_up]⟩

private lemma thur_right_side {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w2 : ℝ} (ht2 : t_w2 ∈ Icc (0 : ℝ) 1)
    (hw2_len : (eVariationOn (affineSubcurve γ' t_w2 1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y') :
    6 * c * dist x' y' ≤ frontierDist (homeoImage f D) (γ' t_w2) ∧
      frontierDist (homeoImage f D) (γ' t_w2) / 2 ≤ dist y' (γ' t_w2) ∧
      frontierDist (homeoImage f D) (γ' t_w2) ≤
        24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y' := by
  have h2 := thur_left_side hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif (isShortCurve_symm hγ')
    hε0 hε1
    (by rw [eVariationOn_affineSubcurve_eq, uIcc_comm, uIcc_of_le zero_le_one, dist_comm]
        exact hlen_gt)
    (by rw [max_comm, dist_comm]; exact hmax_dist) (t_w1 := 1 - t_w2)
    ⟨by linarith only [ht2.2], by linarith only [ht2.1]⟩
    (by rw [toReal_eVariationOn_rev_left ht2, dist_comm, hw2_len])
  simpa only [affineSubcurve_one_zero, sub_sub_cancel, dist_comm y' x'] using h2

/-- Claim `\label{thur-1}` (`main.tex:1329-1332`): `|x' - w'₁| ≥ δ_{D'}(w'₁) / 2` and
`|y' - w'₂| ≥ δ_{D'}(w'₂) / 2`. -/
theorem thur_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w1 t_w2 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1) (ht2 : t_w2 ∈ Icc (0 : ℝ) 1)
    (hw1_len : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y')
    (hw2_len : (eVariationOn (affineSubcurve γ' t_w2 1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y') :
    frontierDist (homeoImage f D) (γ' t_w1) / 2 ≤ dist x' (γ' t_w1) ∧
      frontierDist (homeoImage f D) (γ' t_w2) / 2 ≤ dist y' (γ' t_w2) :=
  ⟨(thur_left_side hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
      hlen_gt hmax_dist ht1 hw1_len).2.1,
    (thur_right_side hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
      hlen_gt hmax_dist ht2 hw2_len).2.1⟩

/-- Claim `\label{thur-2}` (`main.tex:1334-1338`):
`6 c |x' - y'| ≤ min(δ_{D'}(w'₁), δ_{D'}(w'₂))` and
`max(δ_{D'}(w'₁), δ_{D'}(w'₂)) ≤ 24 c λ₁^2 |x' - y'|`. -/
theorem thur_2 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w1 t_w2 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1) (ht2 : t_w2 ∈ Icc (0 : ℝ) 1)
    (hw1_len : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y')
    (hw2_len : (eVariationOn (affineSubcurve γ' t_w2 1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y') :
    6 * c * dist x' y' ≤ min (frontierDist (homeoImage f D) (γ' t_w1))
        (frontierDist (homeoImage f D) (γ' t_w2)) ∧
      max (frontierDist (homeoImage f D) (γ' t_w1)) (frontierDist (homeoImage f D) (γ' t_w2)) ≤
        24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y' := by
  have h1 := thur_left_side hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
    hlen_gt hmax_dist ht1 hw1_len
  have h2 := thur_right_side hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
    hlen_gt hmax_dist ht2 hw2_len
  exact ⟨le_min h1.1 h2.1, max_le h1.2.2 h2.2.2⟩

private lemma mid_ratio_gt {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) {d L_mid m : ℝ} (hd : 0 < d)
    (hm_pos : 0 < m) (hm_le : m ≤ 24 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * d)
    (hL : (thm1_2_const c b₁ b₂ φ - 24 * c * fqcLambda1 c b₁ b₂ φ ^ 2) * d < L_mid) :
    thm1_2_const c b₁ b₂ φ / (24 * c * fqcLambda1 c b₁ b₂ φ ^ 2) < 1 + L_mid / m := by
  set lam1 := fqcLambda1 c b₁ b₂ φ; set lam0 := thm1_2_const c b₁ b₂ φ
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hφ
  have h1 : lam0 / (24 * c * lam1 ^ 2) - 1 =
      ((lam0 - 24 * c * lam1 ^ 2) * d) / (24 * c * lam1 ^ 2 * d) := by
    field_simp [(zero_lt_one.trans_le hc).ne',
      (by linarith only [hlam1_ge] : lam1 ≠ 0), hd.ne']
  have h24_lt := twenty_four_c_lambda1_sq_lt_thm1_2_const hc hb₁ hb₂ hφ
  have h2 := div_le_div_of_nonneg_left
    (mul_nonneg (by linarith only [h24_lt] : 0 ≤ lam0 - 24 * c * lam1 ^ 2) hd.le) hm_pos hm_le
  linarith only [h1, h2, div_lt_div_of_pos_right hL hm_pos]

private lemma log_mid_subcurve_le_qc {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c ε : ℝ} {φ : ℝ → ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f) {D : Set X} (hDG : D ⊆ G)
    (hD_dom : IsDomain D) {x' y' : Y} {γ' : ℝ → Y}
    (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y') (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    {t_w1 t_w2 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1) (ht2 : t_w2 ∈ Icc (0 : ℝ) 1)
    (ht12 : t_w1 ≤ t_w2) :
    Real.log (1 + (eVariationOn (affineSubcurve γ' t_w1 t_w2) (Icc 0 1)).toReal /
        min (frontierDist (homeoImage f D) (γ' t_w1))
          (frontierDist (homeoImage f D) (γ' t_w2))) ≤
      fqcM φ * qhDist D (γ t_w1) (γ t_w2) + fqcC φ + 1 := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  have hsub := hγ'.subcurve hqY hD'_prop ht1 ht2 ht12
  have hlen_real : (qhLength (homeoImage f D) (affineSubcurve γ' t_w1 t_w2)).toReal ≤
      qhDist (homeoImage f D) (γ' t_w1) (γ' t_w2) + 1 :=
    (ENNReal.toReal_le_of_le_ofReal (add_nonneg (qhDist_nonneg _ _ _) hε0.le) hsub.2.2).trans
      (by linarith only [hε1])
  have hlog_sub : Real.log (1 + (eVariationOn (affineSubcurve γ' t_w1 t_w2) (Icc 0 1)).toReal /
      min (frontierDist (homeoImage f D) (γ' t_w1))
        (frontierDist (homeoImage f D) (γ' t_w2))) ≤
      qhDist (homeoImage f D) (γ' t_w1) (γ' t_w2) + 1 :=
    ((ENNReal.ofReal_le_iff_le_toReal (qhLength_ne_top hD'_prop hsub.2.1)).mp
      (log_one_add_length_div_le_qhLength hD'_prop hsub.2.1)).trans hlen_real
  have hw1_D : γ t_w1 ∈ D := by
    rw [hγ_eq t_w1 ht1]; exact symm_mem_of_mem_homeoImage f ⟨γ' t_w1, hγ'.2.1.mapsTo ht1⟩
  have hw2_D : γ t_w2 ∈ D := by
    rw [hγ_eq t_w2 ht2]; exact symm_mem_of_mem_homeoImage f ⟨γ' t_w2, hγ'.2.1.mapsTo ht2⟩
  have hcqh := ((isCoarselyQH_restrictHomeo hqX hqY hG hG' hf hDG hD_dom).1.2.2
    ⟨γ t_w1, hw1_D⟩ ⟨γ t_w2, hw2_D⟩).2
  rw [restrictHomeo_coe_apply, restrictHomeo_coe_apply,
    homeo_coe_eq_of_symm f (hDG hw1_D) (homeoImage_subset f D (hγ'.2.1.mapsTo ht1))
      (hγ_eq t_w1 ht1),
    homeo_coe_eq_of_symm f (hDG hw2_D) (homeoImage_subset f D (hγ'.2.1.mapsTo ht2))
      (hγ_eq t_w2 ht2)] at hcqh
  linarith only [hlog_sub, hcqh]

/-- Claim `\label{thur-3}` (`main.tex:1340-1356`):
`|w₁ - w₂| > μ η(8 λ₁^2 + 1 / (3 c)) min(δ_D(w₁), δ_D(w₂))`. -/
theorem thur_3 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w1 t_w2 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1) (ht2 : t_w2 ∈ Icc (0 : ℝ) 1) (ht12 : t_w1 ≤ t_w2)
    (hw1_len : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y')
    (hw2_len : (eVariationOn (affineSubcurve γ' t_w2 1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y') :
    fqcMu b₂ φ * hwzEta c φ (8 * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / (3 * c)) *
        min (frontierDist D (γ t_w1)) (frontierDist D (γ t_w2)) <
      dist (γ t_w1) (γ t_w2) := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  set D' := homeoImage f D; set M := fqcM φ; set C := fqcC φ; set μ := fqcMu b₂ φ
  set lam1 := fqcLambda1 c b₁ b₂ φ; set lam0 := thm1_2_const c b₁ b₂ φ
  set ηval := hwzEta c φ (8 * lam1 ^ 2 + 1 / (3 * c))
  have hC := fqcC_nonneg hf.1; have hM := one_le_fqcM φ; have hμ := one_le_fqcMu b₂ φ
  have hη_nn := (isDistortionFun_hwzEta hc hf.1).nonneg
    (by positivity : 0 ≤ 8 * lam1 ^ 2 + 1 / (3 * c))
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hunifG'.1 hb₂ hf.1
  have hd_pos : 0 < dist x' y' :=
    (mul_nonneg (by positivity) (le_max_of_le_left (frontierDist_nonneg D' x'))).trans_lt
      hmax_dist
  have hthur2 := thur_2 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1 hlen_gt hmax_dist
    ht1 ht2 hw1_len hw2_len
  set w1 := γ t_w1; set w2 := γ t_w2; set w'1 := γ' t_w1; set w'2 := γ' t_w2
  have hw1_D : w1 ∈ D := by
    dsimp [w1]; rw [hγ_eq t_w1 ht1]; exact symm_mem_of_mem_homeoImage f ⟨w'1, hγ'.2.1.mapsTo ht1⟩
  have hw2_D : w2 ∈ D := by
    dsimp [w2]; rw [hγ_eq t_w2 ht2]; exact symm_mem_of_mem_homeoImage f ⟨w'2, hγ'.2.1.mapsTo ht2⟩
  have hδD_min_pos := lt_min (frontierDist_pos_of_isProperDomain hD_prop hw1_D)
    (frontierDist_pos_of_isProperDomain hD_prop hw2_D)
  have hδD'_min_pos := lt_min (frontierDist_pos_of_isProperDomain hD'_prop (hγ'.2.1.mapsTo ht1))
    (frontierDist_pos_of_isProperDomain hD'_prop (hγ'.2.1.mapsTo ht2))
  have hadd1 := toReal_eVariationOn_affineSubcurve_add hγ'.2.1.toIsRectifiableCurve
    ⟨le_rfl, zero_le_one⟩ ht1 ⟨zero_le_one, le_rfl⟩ ht1.1 ht1.2
  have hadd2 := toReal_eVariationOn_affineSubcurve_add hγ'.2.1.toIsRectifiableCurve
    ht1 ht2 ⟨zero_le_one, le_rfl⟩ ht12 ht2.2
  rw [affineSubcurve_zero_one] at hadd1
  have hlen12 : (lam0 - 24 * c * lam1 ^ 2) * dist x' y' <
      (eVariationOn (affineSubcurve γ' t_w1 t_w2) (Icc 0 1)).toReal := by
    linarith only [hlen_gt, hadd1, hadd2, hw1_len, hw2_len]
  have hδD'_min_le : min (frontierDist D' w'1) (frontierDist D' w'2) ≤
      24 * c * lam1 ^ 2 * dist x' y' :=
    (min_le_left _ _).trans ((le_max_left _ _).trans hthur2.2)
  have hratio_gt := mid_ratio_gt hc hunifG'.1 hb₂ hf.1 hd_pos hδD'_min_pos hδD'_min_le hlen12
  have hexp_le : Real.exp (1 + C + 6 * M * b₂ ^ 2 * (1 + μ * ηval)) ≤
      lam0 / (24 * c * lam1 ^ 2) := by
    rw [Real.exp_add, le_div_iff₀ (by positivity : 0 < 24 * c * lam1 ^ 2)]
    dsimp [M, C, μ, ηval, lam1, lam0]
    exact (turning_const1_le_thm1_2_const c b₁ b₂ φ).trans_eq' (by ring)
  have hlog_gt : 1 + C + 6 * M * b₂ ^ 2 * (1 + μ * ηval) <
      Real.log (1 + (eVariationOn (affineSubcurve γ' t_w1 t_w2) (Icc 0 1)).toReal /
        min (frontierDist D' w'1) (frontierDist D' w'2)) := by
    have hlt := Real.log_lt_log (Real.exp_pos _) (hexp_le.trans_lt hratio_gt)
    rwa [Real.log_exp] at hlt
  have hlog_sub :=
    log_mid_subcurve_le_qc hqX hqY hG hG' hf hDG hD_dom hγ' hε0 hε1 hγ_eq ht1 ht2 ht12
  have hbhk := mul_le_mul_of_nonneg_left (BHK_lem hD_prop hD_unif hw1_D hw2_D)
    (by positivity : 0 ≤ M)
  have hlog_D : 6 * M * b₂ ^ 2 * (1 + μ * ηval) <
      4 * M * b₂ ^ 2 * Real.log (1 + dist w1 w2 / min (frontierDist D w1) (frontierDist D w2)) :=
    by linarith only [hlog_gt, hlog_sub, hbhk]
  have hμ_lt_log : μ * ηval <
      Real.log (1 + dist w1 w2 / min (frontierDist D w1) (frontierDist D w2)) := by
    have h46 : 4 * M * b₂ ^ 2 * (1 + μ * ηval) < 6 * M * b₂ ^ 2 * (1 + μ * ηval) := by
      have hpos : 0 < M * b₂ ^ 2 * (1 + μ * ηval) := by positivity
      linarith only [hpos]
    linarith only [lt_of_mul_lt_mul_left (h46.trans hlog_D) (by positivity : 0 ≤ 4 * M * b₂ ^ 2)]
  have hexp_lt := Real.exp_lt_exp.mpr hμ_lt_log
  rw [Real.exp_log (by positivity)] at hexp_lt
  exact (lt_div_iff₀ hδD_min_pos).mp (by linarith only [Real.add_one_le_exp (μ * ηval), hexp_lt])

/-- Claim `\label{thur-4}` (`main.tex:1359-1360`): under the Section 4.2 minimum choice
`δ_D(w₁) ≤ δ_D(w₂)` (`main.tex:1343`), `|x - w₁| ≤ μ δ_D(w₁)`. -/
theorem thur_4 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w1 t_w2 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1) (ht2 : t_w2 ∈ Icc (0 : ℝ) 1) (ht12 : t_w1 ≤ t_w2)
    (hw1_len : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y')
    (hw2_len : (eVariationOn (affineSubcurve γ' t_w2 1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y')
    (hmin : frontierDist D (γ t_w1) ≤ frontierDist D (γ t_w2)) :
    dist (γ 0) (γ t_w1) ≤ fqcMu b₂ φ * frontierDist D (γ t_w1) := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  have hγ_solid :=
    isSolidCurve_preimage_of_isShortCurve hqX hqY hG hG' hf hDG hD_dom hγ' hε1 hγ_eq
  have hγ_cont := (isSolidCurve_iff.mp hγ_solid).2.2.1
  obtain ⟨t_z0, ht_z0, hmax⟩ := exists_isMaxOn_frontierDist (D := D) hγ_cont
  have hll15 := ll_15_part1 hD_prop hD_unif hγ_solid ht_z0 hmax
  rcases le_or_gt t_w1 t_z0 with h1z | hz1
  · have hcomp := (isCompact_Icc.image_of_continuousOn
      (hγ_cont.mono (Icc_subset_Icc_right (h1z.trans ht_z0.2)))).isBounded
    exact (dist_le_diam_of_mem hcomp ⟨0, ⟨le_rfl, ht1.1⟩, rfl⟩ ⟨t_w1, ⟨ht1.1, le_rfl⟩, rfl⟩).trans
      ((hll15.1 t_w1 ⟨ht1.1, h1z⟩).trans_eq (by rw [← fqcMu_def]))
  · have hthur3 := thur_3 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1 hγ_eq
      hlen_gt hmax_dist ht1 ht2 ht12 hw1_len hw2_len
    rw [min_eq_left hmin] at hthur3
    have hcomp := (isCompact_Icc.image_of_continuousOn
      (hγ_cont.mono (Icc_subset_Icc_left ht1.1))).isBounded
    have hdist_le : dist (γ t_w1) (γ t_w2) ≤ fqcMu b₂ φ * frontierDist D (γ t_w1) :=
      (dist_le_diam_of_mem hcomp ⟨t_w1, ⟨le_rfl, ht1.2⟩, rfl⟩
        ⟨t_w2, ⟨ht12, ht2.2⟩, rfl⟩).trans
        ((hll15.2 t_w1 ⟨hz1.le, ht1.2⟩).trans_eq (by rw [← fqcMu_def]))
    have hη_ge1 : 1 ≤ hwzEta c φ (8 * fqcLambda1 c b₁ b₂ φ ^ 2 + 1 / (3 * c)) :=
      (one_le_hwzEta_one hc hf.1).trans ((isDistortionFun_hwzEta hc hf.1).2.1.monotoneOn
        zero_le_one (Set.mem_Ici.mpr (by positivity))
        (by nlinarith only [one_two_eight_sq_le_fqcLambda1 hc hunifG'.1 hD_unif.1 hf.1,
          (by positivity : 0 ≤ 1 / (3 * c))]))
    have hmul := mul_le_mul_of_nonneg_left hη_ge1
      (mul_nonneg (by linarith only [one_le_fqcMu b₂ φ]) (frontierDist_nonneg D (γ t_w1)))
    linarith only [hthur3, hdist_le, hmul]

/-- Claim `\label{zzz-003}` (`main.tex:1364-1376`): along the middle subarc `γ'[w'₁, w'₂]`,
`δ_{G'}(w') ≤ (12 * λ₁^2 / q) * δ_{D'}(w')`. -/
theorem zzz_003 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w1 t_w2 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1) (ht2 : t_w2 ∈ Icc (0 : ℝ) 1) (ht12 : t_w1 ≤ t_w2)
    (hw1_len : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y')
    (hw2_len : (eVariationOn (affineSubcurve γ' t_w2 1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y') :
    ∀ t ∈ Icc t_w1 t_w2,
      frontierDist G' (γ' t) ≤ (12 * fqcLambda1 c b₁ b₂ φ ^ 2 / fqcQ c) *
        frontierDist (homeoImage f D) (γ' t) := by
  wlog hmin : frontierDist D (γ t_w1) ≤ frontierDist D (γ t_w2)
  · let γ'_rev := affineSubcurve γ' 1 0; let γ_rev := affineSubcurve γ 1 0
    have hγ'_rev := isShortCurve_symm hγ'
    have hγ_rev_eq : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), γ_rev s =
        (f.symm ⟨γ'_rev s, homeoImage_subset f D (hγ'_rev.2.1.mapsTo hs)⟩ : X) := fun s hs ↦ by
      simp only [γ_rev, γ'_rev, affineSubcurve_one_zero]
      exact hγ_eq (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
    have hlen_rev : thm1_2_const c b₁ b₂ φ * dist y' x' <
        (eVariationOn γ'_rev (Icc 0 1)).toReal := by
      rw [eVariationOn_affineSubcurve_eq, uIcc_comm, uIcc_of_le zero_le_one, dist_comm]
      exact hlen_gt
    have hres := this hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ'_rev hε0 hε1 hγ_rev_eq
      hlen_rev (by rw [max_comm, dist_comm]; exact hmax_dist)
      (t_w1 := 1 - t_w2) (t_w2 := 1 - t_w1)
      ⟨by linarith only [ht2.2], by linarith only [ht2.1]⟩
      ⟨by linarith only [ht1.2], by linarith only [ht1.1]⟩ (by linarith only [ht12])
      (by rw [toReal_eVariationOn_rev_left ht2, dist_comm, hw2_len])
      (by rw [toReal_eVariationOn_rev_right, dist_comm, hw1_len])
      (by simp only [γ_rev, affineSubcurve_one_zero, sub_sub_cancel]; exact le_of_not_ge hmin)
    intro t ht
    simpa only [γ'_rev, affineSubcurve_one_zero, sub_sub_cancel] using
      hres (1 - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  set D' := homeoImage f D; set q := fqcQ c; set lam1 := fqcLambda1 c b₁ b₂ φ
  set μ := fqcMu b₂ φ
  have hq_pos := fqcQ_pos hc
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hunifG'.1 hD_unif.1 hf.1
  have hcone := fqc_cigar_condition hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
  have hthur1 := thur_1 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
    hlen_gt hmax_dist ht1 ht2 hw1_len hw2_len
  have hthur2 := thur_2 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1
    hlen_gt hmax_dist ht1 ht2 hw1_len hw2_len
  have hthur3 := thur_3 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1 hγ_eq
    hlen_gt hmax_dist ht1 ht2 ht12 hw1_len hw2_len
  rw [min_eq_left hmin] at hthur3
  have hthur4 := thur_4 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1 hγ_eq
    hlen_gt hmax_dist ht1 ht2 ht12 hw1_len hw2_len hmin
  have hrect := hγ'.2.1.toIsRectifiableCurve
  intro t_w3 ht3
  by_contra! hgt
  have ht3_01 : t_w3 ∈ Icc (0 : ℝ) 1 := ⟨ht1.1.trans ht3.1, ht3.2.trans ht2.2⟩
  set w'3 := γ' t_w3; set w'1 := γ' t_w1; set w'2 := γ' t_w2
  set w1 := γ t_w1; set w2 := γ t_w2; set x := γ 0
  have hw'3_G' := homeoImage_subset f D (hγ'.2.1.mapsTo ht3_01)
  have hδG'_w3 := frontierDist_pos_of_isProperDomain hG' hw'3_G'
  have hcone_3 := hcone.2.2 t_w3 ht3_01
  set L₃ := min (eVariationOn (affineSubcurve γ' 0 t_w3) (Icc 0 1)).toReal
    (eVariationOn (affineSubcurve γ' t_w3 1) (Icc 0 1)).toReal
  have hL₃_lt : L₃ < (q / 6) * frontierDist G' w'3 := by
    have hmin_le : L₃ ≤ 2 * lam1 ^ 2 * frontierDist D' w'3 := by
      rcases le_total (eVariationOn γ' (Icc 0 t_w3)) (eVariationOn γ' (Icc t_w3 1)) with hlr | hrl
      · rw [min_eq_left hlr, ← uIcc_of_le ht3_01.1, ← eVariationOn_affineSubcurve_eq] at hcone_3
        exact (min_le_left _ _).trans (ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg (by positivity) (frontierDist_nonneg _ _)) hcone_3)
      · rw [min_eq_right hrl, ← uIcc_of_le ht3_01.2, ← eVariationOn_affineSubcurve_eq] at hcone_3
        exact (min_le_right _ _).trans (ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg (by positivity) (frontierDist_nonneg _ _)) hcone_3)
    have heq : (q / 6) * (12 * lam1 ^ 2 / q * frontierDist D' w'3) =
        2 * lam1 ^ 2 * frontierDist D' w'3 := by dsimp [q]; field_simp [hq_pos.ne']; ring
    linarith only [mul_lt_mul_of_pos_left hgt (by positivity : 0 < q / 6), heq, hmin_le]
  have hL₃_ge : 12 * c * lam1 ^ 2 * dist x' y' ≤ L₃ := le_min
    (hw1_len ▸ toReal_eVariationOn_affineSubcurve_mono hrect ⟨le_rfl, zero_le_one⟩ ht3_01
      le_rfl ht1.1 ht3.1)
    (hw2_len ▸ toReal_eVariationOn_affineSubcurve_mono hrect ht3_01 ⟨zero_le_one, le_rfl⟩
      ht3.2 ht2.2 le_rfl)
  have hd_le_L3 : dist x' y' ≤ L₃ :=
    (le_mul_of_one_le_left dist_nonneg (by nlinarith only [hc, hlam1_ge])).trans hL₃_ge
  have hd_x1 : dist x' w'1 ≤ 12 * c * lam1 ^ 2 * dist x' y' := by
    simpa only [hγ'.2.1.isCurveJoining.source, hw1_len] using
      dist_le_toReal_eVariationOn_affineSubcurve hrect ⟨le_rfl, zero_le_one⟩ ht1
  have hd_y2 : dist y' w'2 ≤ 12 * c * lam1 ^ 2 * dist x' y' := by
    rw [dist_comm]; simpa only [hγ'.2.1.isCurveJoining.target, hw2_len] using
      dist_le_toReal_eVariationOn_affineSubcurve hrect ht2 ⟨zero_le_one, le_rfl⟩
  have ⟨hx'_ball, hw'1_ball, hw'2_ball⟩ : x' ∈ ball w'3 (q * frontierDist G' w'3) ∧
      w'1 ∈ ball w'3 (q * frontierDist G' w'3) ∧ w'2 ∈ ball w'3 (q * frontierDist G' w'3) := by
    have hqδ := mul_pos hq_pos hδG'_w3
    rcases le_total (eVariationOn (affineSubcurve γ' 0 t_w3) (Icc 0 1)).toReal
        (eVariationOn (affineSubcurve γ' t_w3 1) (Icc 0 1)).toReal with hlr | hrl
    · have hL₃_eq : L₃ = (eVariationOn (affineSubcurve γ' 0 t_w3) (Icc 0 1)).toReal :=
        min_eq_left hlr
      have hd03 : dist w'3 x' ≤ L₃ := by
        rw [dist_comm, hL₃_eq]; simpa only [hγ'.2.1.isCurveJoining.source] using
          dist_le_toReal_eVariationOn_affineSubcurve hrect ⟨le_rfl, zero_le_one⟩ ht3_01
      have hd13 : dist w'3 w'1 ≤ L₃ := by
        rw [dist_comm, hL₃_eq]
        exact (dist_le_toReal_eVariationOn_affineSubcurve hrect ht1 ht3_01).trans
          (toReal_eVariationOn_affineSubcurve_mono hrect ⟨le_rfl, zero_le_one⟩ ht3_01
            ht1.1 ht3.1 le_rfl)
      have htri1 := dist_triangle w'3 x' y'; have htri2 := dist_triangle w'3 y' w'2
      refine ⟨by rw [mem_ball, dist_comm]; linarith only [hd03, hL₃_lt, hqδ],
        by rw [mem_ball, dist_comm]; linarith only [hd13, hL₃_lt, hqδ],
        by rw [mem_ball, dist_comm]; linarith only [htri1, htri2, hd03, hd_le_L3, hd_y2, hL₃_ge,
          hL₃_lt, hqδ]⟩
    · have hL₃_eq : L₃ = (eVariationOn (affineSubcurve γ' t_w3 1) (Icc 0 1)).toReal :=
        min_eq_right hrl
      have hd31 : dist w'3 y' ≤ L₃ := by
        rw [hL₃_eq]; simpa only [hγ'.2.1.isCurveJoining.target] using
          dist_le_toReal_eVariationOn_affineSubcurve hrect ht3_01 ⟨zero_le_one, le_rfl⟩
      have hd32 : dist w'3 w'2 ≤ L₃ := by
        rw [hL₃_eq]
        exact (dist_le_toReal_eVariationOn_affineSubcurve hrect ht3_01 ht2).trans
          (toReal_eVariationOn_affineSubcurve_mono hrect ht3_01 ⟨zero_le_one, le_rfl⟩
            le_rfl ht3.2 ht2.2)
      have htri1 := dist_triangle w'3 y' x'; rw [dist_comm y' x'] at htri1
      have htri2 := dist_triangle w'3 x' w'1
      refine ⟨by rw [mem_ball, dist_comm]; linarith only [htri1, hd31, hd_le_L3, hL₃_lt, hqδ],
        by rw [mem_ball, dist_comm]; linarith only [htri1, htri2, hd31, hd_le_L3, hd_x1, hL₃_ge,
          hL₃_lt, hqδ],
        by rw [mem_ball, dist_comm]; linarith only [hd32, hL₃_lt, hqδ]⟩
  have hqs_bwd := local_qs_bwd_ball_any hqX hqY hG hG' hf hw'3_G'
  have hx'_G' := hqs_bwd.1 hx'_ball; have hw'1_G' := hqs_bwd.1 hw'1_ball
  have hw'2_G' := hqs_bwd.1 hw'2_ball
  have h6c_w1 : 3 * c * dist x' y' ≤ dist w'1 x' := by
    rw [dist_comm w'1 x']
    linarith only [hthur2.1.trans (min_le_left _ _), hthur1.1]
  have hw'1_ne : w'1 ≠ x' := fun heq ↦ by
    have h0 : (0 : ℝ) < frontierDist D' w'1 / 2 :=
      half_pos (frontierDist_pos_of_isProperDomain hD'_prop (hγ'.2.1.mapsTo ht1))
    have hd0 : dist x' w'1 = 0 := by rw [heq, dist_self]
    linarith only [h0, hthur1.1, hd0]
  have hratio_w' : dist w'1 w'2 ≤ (8 * lam1 ^ 2 + 1 / (3 * c)) * dist w'1 x' := by
    rw [dist_comm x' w'1] at hd_x1
    have heq_mul : (8 * lam1 ^ 2 + 1 / (3 * c)) * (3 * c * dist x' y') =
        (24 * c * lam1 ^ 2 + 1) * dist x' y' := by
      have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
      field_simp [hc0]; ring
    have hmul := mul_le_mul_of_nonneg_left h6c_w1
      (by positivity : 0 ≤ 8 * lam1 ^ 2 + 1 / (3 * c))
    linarith only [dist_triangle w'1 x' w'2, dist_triangle x' y' w'2, hd_x1, hd_y2, heq_mul, hmul]
  have hqs_120 := hqs_bwd.2 hw'1_ball hw'2_ball hx'_ball hw'1_G' hw'2_G' hx'_G' hw'1_ne
    (8 * lam1 ^ 2 + 1 / (3 * c)) (by positivity) hratio_w'
  have hx_eq : (f.symm ⟨x', hx'_G'⟩ : X) = x :=
    (congrArg (fun p : G' ↦ (f.symm p : X))
      (Subtype.ext hγ'.2.1.isCurveJoining.source.symm)).trans
      (hγ_eq 0 ⟨le_rfl, zero_le_one⟩).symm
  rw [← hγ_eq t_w1 ht1, ← hγ_eq t_w2 ht2, hx_eq] at hqs_120
  have hη_nn := (isDistortionFun_hwzEta hc hf.1).nonneg
    (by positivity : 0 ≤ 8 * lam1 ^ 2 + 1 / (3 * c))
  have hup : dist w1 w2 ≤ hwzEta c φ (8 * lam1 ^ 2 + 1 / (3 * c)) * (μ * frontierDist D w1) :=
    hqs_120.trans (mul_le_mul_of_nonneg_left (by rw [dist_comm w1 x]; exact hthur4) hη_nn)
  linarith only [hthur3, hup]

private lemma turning_inv_bounds {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) :
    (0 < Real.log (3 / 2) ∧ Real.log (3 / 2) < 1) ∧
      (0 < distortionInv φ (Real.log (3 / 2)) ∧ distortionInv φ (Real.log (3 / 2)) < 1) ∧
      (0 < distortionInv (hwzEta c φ) (fqcQ c / (12 * fqcLambda1 c b₁ b₂ φ ^ 2)) ∧
        distortionInv (hwzEta c φ) (fqcQ c / (12 * fqcLambda1 c b₁ b₂ φ ^ 2)) < 1) := by
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog32_lt1 : Real.log (3 / 2) < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith only [Real.add_one_lt_exp one_ne_zero])
  have hη_fun := isDistortionFun_hwzEta hc hφ
  have hq_pos := fqcQ_pos hc; have hq_lt1 := fqcQ_lt_one hc
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hφ
  refine ⟨⟨hlog32_pos, hlog32_lt1⟩,
    ⟨distortionInv_pos hφ.1 hlog32_pos,
      (distortionInv_le_self_of_isDistortionHomeo hφ hlog32_pos.le).trans_lt hlog32_lt1⟩,
    ⟨distortionInv_pos hη_fun (by positivity),
      (distortionInv_lt_iff hη_fun zero_le_one (by positivity)).mpr <|
        ((div_lt_one (by positivity)).mpr (hq_lt1.trans
          (by nlinarith only [hlam1_ge] : 1 < 12 * fqcLambda1 c b₁ b₂ φ ^ 2))).trans_le
          (one_le_hwzEta_one hc hφ)⟩⟩

/-- Claim `\label{zzz-004}` (`main.tex:1382-1411`): along `γ[w₁, w₂]`,
`δ_G(w) ≤ (6 * (c + 1) / (q * φ⁻¹(log (3 / 2)) * η⁻¹(q / (12 * λ₁^2)))) * δ_D(w)`. -/
theorem zzz_004 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    (hlen_gt : thm1_2_const c b₁ b₂ φ * dist x' y' < (eVariationOn γ' (Icc 0 1)).toReal)
    (hmax_dist : (1 / (3 * c)) * max (frontierDist (homeoImage f D) x')
        (frontierDist (homeoImage f D) y') < dist x' y')
    {t_w1 t_w2 : ℝ} (ht1 : t_w1 ∈ Icc (0 : ℝ) 1) (ht2 : t_w2 ∈ Icc (0 : ℝ) 1) (ht12 : t_w1 ≤ t_w2)
    (hw1_len : (eVariationOn (affineSubcurve γ' 0 t_w1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y')
    (hw2_len : (eVariationOn (affineSubcurve γ' t_w2 1) (Icc 0 1)).toReal =
      12 * c * fqcLambda1 c b₁ b₂ φ ^ 2 * dist x' y') :
    ∀ t ∈ Icc t_w1 t_w2, frontierDist G (γ t) ≤
      (6 * (c + 1) / (fqcQ c * distortionInv φ (Real.log (3 / 2)) *
        distortionInv (hwzEta c φ) (fqcQ c / (12 * fqcLambda1 c b₁ b₂ φ ^ 2)))) *
        frontierDist D (γ t) := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  set D' := homeoImage f D; set q := fqcQ c; set η := hwzEta c φ; set lam1 := fqcLambda1 c b₁ b₂ φ
  set dφ := distortionInv φ (Real.log (3 / 2)); set dη := distortionInv η (q / (12 * lam1 ^ 2))
  have hη_fun := isDistortionFun_hwzEta hc hf.1
  have hq_pos := fqcQ_pos hc; have hq_lt1 := fqcQ_lt_one hc
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hunifG'.1 hD_unif.1 hf.1
  obtain ⟨⟨hlog32_pos, _⟩, ⟨hdφ_pos, hdφ_lt1⟩, ⟨hdη_pos, hdη_lt1⟩⟩ :=
    turning_inv_bounds hc hunifG'.1 hD_unif.1 hf.1
  have hzzz3 := zzz_003 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1 hγ_eq
    hlen_gt hmax_dist ht1 ht2 ht12 hw1_len hw2_len
  have hf_solid := hf.isSolidMap hG.isDomain
  intro t_u ht_u
  by_contra! hgt
  have ht_u_01 : t_u ∈ Icc (0 : ℝ) 1 := ⟨ht1.1.trans ht_u.1, ht_u.2.trans ht2.2⟩
  set u := γ t_u; set u' := γ' t_u
  have hu_D : u ∈ D := by
    dsimp [u]; rw [hγ_eq t_u ht_u_01]
    exact symm_mem_of_mem_homeoImage f ⟨u', hγ'.2.1.mapsTo ht_u_01⟩
  have hu_G : u ∈ G := hDG hu_D
  have hu'_G' : u' ∈ G' := homeoImage_subset f D (hγ'.2.1.mapsTo ht_u_01)
  have hδG_u := frontierDist_pos_of_isProperDomain hG hu_G
  have hδG'_u' := frontierDist_pos_of_isProperDomain hG' hu'_G'
  set α := q * dφ / (3 * (c + 1))
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := (div_lt_one (by positivity)).mpr
    ((by nlinarith only [hq_lt1, hdφ_lt1, hdφ_pos] : q * dφ < 1).trans (by linarith only [hc]))
  obtain ⟨u₁, hu1_G, hdist_u1⟩ := exists_mem_domain_dist_eq hqX hG hu_G hα0 hα1
  have hqs_fwd := local_qs_fwd_ball_any hqX hqY hG hG' hf hu_G
  have hu1_ball : u₁ ∈ ball u (q * frontierDist G u) := by
    rw [mem_ball, dist_comm, hdist_u1]; dsimp [α]; rw [mul_div_assoc]
    have hmul : dφ / (3 * (c + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith only [hdφ_lt1, hc])
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmul hq_pos) hδG_u).trans_eq (by ring)
  set u'₁ : Y := (f ⟨u₁, hu1_G⟩ : Y)
  have hkG_u1 : qhDist G u u₁ < dφ := by
    have hdx : dist u u₁ ≤ frontierDist G u / (3 * c) := by
      rw [hdist_u1]
      have h1 : q * dφ ≤ 1 := by nlinarith only [hq_lt1, hdφ_lt1, hdφ_pos]
      have hmul : q * dφ / (3 * (c + 1)) ≤ 1 / (3 * c) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [h1, hc])
      exact (mul_le_mul_of_nonneg_right hmul hδG_u.le).trans_eq (by ring)
    have hll := (ll_11_le hqX hG hu_G hu1_G (Or.inl hdx)).2
    have h3c : 3 * c * (dist u u₁ / frontierDist G u) = (q * (c / (c + 1))) * dφ := by
      rw [hdist_u1]; dsimp [α]; field_simp [hδG_u.ne', (by linarith only [hc] : c + 1 ≠ 0)]
    have hc1 : c / (c + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith only)
    have hqc_lt : q * (c / (c + 1)) < 1 := by nlinarith only [hc1, hq_lt1, hq_pos]
    exact hll.trans_lt (h3c ▸ by nlinarith only [hqc_lt, hdφ_pos])
  have hu'1_lt : dist u' u'₁ < (1 / 2) * frontierDist G' u' := by
    have hu'_eq : (f ⟨u, hu_G⟩ : Y) = u' := homeo_coe_eq_of_symm f hu_G hu'_G' (hγ_eq t_u ht_u_01)
    have hsol := hf_solid.1.2 ⟨u, hu_G⟩ ⟨u₁, hu1_G⟩
    rw [hu'_eq] at hsol
    have hφ_lt : φ (qhDist G u u₁) < Real.log (3 / 2) := by
      calc φ (qhDist G u u₁) < φ dφ := hf.1.1.2.1 (qhDist_nonneg G u u₁) hdφ_pos.le hkG_u1
        _ = Real.log (3 / 2) := apply_distortionInv hf.1.1 hlog32_pos.le
    have hkG' := hsol.trans_lt hφ_lt
    have hd := dist_le_exp_qhDist_sub_one_mul hG'
      (qhEDist_ne_top_of_isQuasiconvexSpace hqY hG' hu'_G' (f ⟨u₁, hu1_G⟩).2)
    have hexp : Real.exp (qhDist G' u' u'₁) - 1 < 1 / 2 :=
      by linarith only [(Real.exp_lt_exp.mpr hkG').trans_eq (Real.exp_log (by norm_num))]
    exact hd.trans_lt (mul_lt_mul_of_pos_right hexp hδG'_u')
  obtain ⟨u₂, hu2_fr, hu2_dist⟩ :=
    exists_mem_frontier_dist_lt hD_prop hu_D (by norm_num : 1 < (2 : ℝ))
  have hden_pos : 0 < q * dφ * dη := by positivity
  have hu2_lt_u1 : dist u u₂ < dη * dist u u₁ := by
    have hδD_lt : frontierDist D u < (q * dφ * dη / (6 * (c + 1))) * frontierDist G u := by
      have hgt' := hgt
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos, mul_comm (6 * (c + 1)) _,
        mul_comm (frontierDist G u) _] at hgt'
      exact ((lt_div_iff₀ (by positivity : 0 < 6 * (c + 1))).mpr hgt').trans_eq (by ring)
    have heq2 : 2 * (q * dφ * dη / (6 * (c + 1))) * frontierDist G u = dη * dist u u₁ := by
      rw [hdist_u1]; dsimp [α]; field_simp [(by linarith only [hc] : c + 1 ≠ 0)]; ring
    linarith only [hu2_dist, hδD_lt, heq2]
  have hu2_ball : u₂ ∈ ball u (q * frontierDist G u) := by
    rw [mem_ball, dist_comm]; refine hu2_lt_u1.trans ?_; rw [hdist_u1]; dsimp [α]
    have h2 : dφ / (3 * (c + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith only [hdφ_lt1, hc])
    have h1 := mul_lt_mul_of_pos_right (by nlinarith only [hdη_lt1, hdη_pos, h2] :
      dη * (dφ / (3 * (c + 1))) < 1) (mul_pos hq_pos hδG_u)
    rw [one_mul] at h1; exact h1.trans_eq' (by ring)
  have hu2_G := hqs_fwd.1 hu2_ball
  set u'₂ : Y := (f ⟨u₂, hu2_G⟩ : Y)
  have hu'2_fr : u'₂ ∈ frontier D' ∩ G' :=
    (frontier_homeoImage_inter f hG.isOpen hG'.isOpen D (f ⟨u₂, hu2_G⟩).2).mpr
      (by simpa only [f.symm_apply_apply] using ⟨hu2_fr, hu2_G⟩)
  have hu_ne_u1 : u ≠ u₁ := fun heq ↦ by
    linarith only [hdist_u1, (by rw [heq, dist_self] : dist u u₁ = 0), mul_pos hα0 hδG_u]
  have hqs_u := hqs_fwd.2 (mem_ball_self (mul_pos hq_pos hδG_u)) hu2_ball hu1_ball
    hu_G hu2_G hu1_G hu_ne_u1 dη hdη_pos hu2_lt_u1.le
  rw [homeo_coe_eq_of_symm f hu_G hu'_G' (hγ_eq t_u ht_u_01),
    apply_distortionInv hη_fun (by positivity)] at hqs_u
  have hu'2_low : (q / (12 * lam1 ^ 2)) * frontierDist G' u' ≤ dist u' u'₂ :=
    ((mul_le_mul_of_nonneg_left (hzzz3 t_u ht_u) (by positivity)).trans_eq (by
      dsimp [q, lam1, D', u']
      field_simp [hq_pos.ne', (by linarith only [hlam1_ge] : lam1 ≠ 0)])).trans
      (frontierDist_le_dist_of_mem_frontier (x := u') hu'2_fr.1)
  have hcontra : (q / (12 * lam1 ^ 2)) * (2 * dist u' u'₁) <
      (q / (12 * lam1 ^ 2)) * frontierDist G' u' :=
    mul_lt_mul_of_pos_left (by linarith only [hu'1_lt]) (by positivity)
  have hu'1_pos : 0 < dist u' u'₁ := dist_pos.mpr fun heq ↦ hu_ne_u1 <| congrArg Subtype.val
    (f.injective (Subtype.ext
      ((homeo_coe_eq_of_symm f hu_G hu'_G' (hγ_eq t_u ht_u_01)).trans heq)))
  linarith only [hcontra, hu'2_low, hqs_u,
    (by positivity : 0 < (q / (12 * lam1 ^ 2)) * dist u' u'₁)]

/-- Turning verification (`main.tex:1308-1442`): every `ε`-short curve `γ'` in `D' = f(D)` with
`0 < ε ≤ (1 / 2) * qhDist D' x' y'` and `ε ≤ 1` satisfies
`len(γ') ≤ thm1_2_const c b₁ b₂ φ * dist x' y'`. -/
theorem fqc_turning_condition {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε_half : ε ≤ (1 / 2) * qhDist (homeoImage f D) x' y') :
    eVariationOn γ' (Icc 0 1) ≤ ENNReal.ofReal (thm1_2_const c b₁ b₂ φ * dist x' y') := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hb₁ : 1 ≤ b₁ := hunifG'.1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  set D' := homeoImage f D; set q := fqcQ c; set M := fqcM φ; set C := fqcC φ
  set lam1 := fqcLambda1 c b₁ b₂ φ; set lam0 := thm1_2_const c b₁ b₂ φ
  set ρ := fqcRho c b₁ b₂ φ
  have hC := fqcC_nonneg hf.1; have hM := one_le_fqcM φ
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hf.1
  have hq_pos := fqcQ_pos hc; have hq_lt1 := fqcQ_lt_one hc
  set dφ := distortionInv φ (Real.log (3 / 2))
  set dη := distortionInv (hwzEta c φ) (q / (12 * lam1 ^ 2))
  obtain ⟨_, ⟨hdφ_pos, hdφ_lt1⟩, ⟨hdη_pos, hdη_lt1⟩⟩ := turning_inv_bounds hc hb₁ hb₂ hf.1
  rw [← ENNReal.ofReal_toReal hγ'.2.1.boundedVariationOn]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlen_gt
  have hx'_D' : x' ∈ D' := hγ'.2.1.isCurveJoining.source ▸ hγ'.2.1.mapsTo ⟨le_rfl, zero_le_one⟩
  have hy'_D' : y' ∈ D' := hγ'.2.1.isCurveJoining.target ▸ hγ'.2.1.mapsTo ⟨zero_le_one, le_rfl⟩
  have hmax_dist :
      (1 / (3 * c)) * max (frontierDist D' x') (frontierDist D' y') < dist x' y' := by
    by_contra! hle
    have hmon4 := mon_4_max hqY hD'_prop hx'_D' hy'_D' hγ' hε_half hle
    have hmul := mul_le_mul_of_nonneg_right
      (nine_half_c_exp_lt_thm1_2_const hc hb₁ hb₂ hf.1).le (dist_nonneg (x := x') (y := y'))
    linarith only [hlen_gt, hmon4, hmul]
  have hd_pos : 0 < dist x' y' :=
    (mul_nonneg (by positivity) (le_max_of_le_left (frontierDist_nonneg D' x'))).trans_lt
      hmax_dist
  set L₁ := 12 * c * lam1 ^ 2 * dist x' y'
  have hL₁_sum : L₁ + L₁ < (eVariationOn γ' (Icc 0 1)).toReal := by
    have hlt := mul_lt_mul_of_pos_right
      (twenty_four_c_lambda1_sq_lt_thm1_2_const hc hb₁ hb₂ hf.1) hd_pos
    dsimp [L₁]; linarith only [hlen_gt, hlt]
  obtain ⟨t_w1, t_w2, ht1, ht2, ht12, hw1_len, hw2_len, hlen12⟩ :=
    exists_two_cut_eVariationOn hγ'.2.1.toIsRectifiableCurve (by positivity) (by positivity)
      hL₁_sum
  obtain ⟨γ, hγ_eq⟩ : ∃ γ : ℝ → X, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X) :=
    ⟨fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
      (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X) else (hG.nonempty).some,
      fun t ht ↦ by dsimp; split_ifs; rfl⟩
  have hthur2 := thur_2 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1 hlen_gt hmax_dist
    ht1 ht2 hw1_len hw2_len
  have hzzz4 := zzz_004 hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0 hε1 hγ_eq
    hlen_gt hmax_dist ht1 ht2 ht12.le hw1_len hw2_len
  set w'1 := γ' t_w1; set w'2 := γ' t_w2; set w1 := γ t_w1; set w2 := γ t_w2
  have hw1_D : w1 ∈ D := by
    dsimp [w1]; rw [hγ_eq t_w1 ht1]; exact symm_mem_of_mem_homeoImage f ⟨w'1, hγ'.2.1.mapsTo ht1⟩
  have hw2_D : w2 ∈ D := by
    dsimp [w2]; rw [hγ_eq t_w2 ht2]; exact symm_mem_of_mem_homeoImage f ⟨w'2, hγ'.2.1.mapsTo ht2⟩
  have hw1_G := hDG hw1_D; have hw2_G := hDG hw2_D
  have hw'1_D' := hγ'.2.1.mapsTo ht1; have hw'2_D' := hγ'.2.1.mapsTo ht2
  have hw'1_G' := homeoImage_subset f D hw'1_D'; have hw'2_G' := homeoImage_subset f D hw'2_D'
  have hδD'_min_pos := lt_min (frontierDist_pos_of_isProperDomain hD'_prop hw'1_D')
    (frontierDist_pos_of_isProperDomain hD'_prop hw'2_D')
  have hδD'_min_le : min (frontierDist D' w'1) (frontierDist D' w'2) ≤
      24 * c * lam1 ^ 2 * dist x' y' :=
    (min_le_left _ _).trans ((le_max_left _ _).trans hthur2.2)
  have hlow_log :
      ρ < Real.log (1 + (eVariationOn (affineSubcurve γ' t_w1 t_w2) (Icc 0 1)).toReal /
        min (frontierDist D' w'1) (frontierDist D' w'2)) := by
    have h1 : Real.exp ρ < lam0 / (24 * c * lam1 ^ 2) := by
      have hdiv : 2 * Real.exp ρ ≤ lam0 / (24 * c * lam1 ^ 2) :=
        (le_div_iff₀ (by positivity : 0 < 24 * c * lam1 ^ 2)).mpr
          (by linarith only [turning_const2_le_thm1_2_const c b₁ b₂ φ])
      linarith only [Real.exp_pos ρ, hdiv]
    have hlen_gt' : (lam0 - 24 * c * lam1 ^ 2) * dist x' y' <
        (eVariationOn (affineSubcurve γ' t_w1 t_w2) (Icc 0 1)).toReal := by
      linarith only [hlen_gt, hlen12, hw1_len, hw2_len]
    rw [← Real.log_exp ρ]
    exact Real.log_lt_log (Real.exp_pos ρ)
      (h1.trans (mid_ratio_gt hc hb₁ hb₂ hf.1 hd_pos hδD'_min_pos hδD'_min_le hlen_gt'))
  have hlog_sub :=
    log_mid_subcurve_le_qc hqX hqY hG hG' hf hDG hD_dom hγ' hε0 hε1 hγ_eq ht1 ht2 ht12.le
  set den := q * dφ * dη; set K := 6 * (c + 1) / den
  have hden_pos : 0 < den := by positivity
  have hK_ge1 : 1 ≤ K := (one_le_div hden_pos).mpr <| by
    have hden_lt1 : den < 1 := ((mul_lt_of_lt_one_right (mul_pos hq_pos hdφ_pos) hdη_lt1).trans
      (mul_lt_of_lt_one_right hq_pos hdφ_lt1)).trans hq_lt1
    linarith only [hden_lt1, hc]
  have hδD_pos := lt_min (frontierDist_pos_of_isProperDomain hD_prop hw1_D)
    (frontierDist_pos_of_isProperDomain hD_prop hw2_D)
  have hδG_pos := lt_min (frontierDist_pos_of_isProperDomain hG hw1_G)
    (frontierDist_pos_of_isProperDomain hG hw2_G)
  have hratio_D : dist w1 w2 / min (frontierDist D w1) (frontierDist D w2) ≤
      K * (dist w1 w2 / min (frontierDist G w1) (frontierDist G w2)) := by
    have h1 := mul_le_mul_of_nonneg_left
      ((min_le_min (hzzz4 t_w1 ⟨le_rfl, ht12.le⟩) (hzzz4 t_w2 ⟨ht12.le, le_rfl⟩)).trans_eq
        (mul_min_of_nonneg _ _ (by positivity : 0 ≤ K)).symm)
      (div_nonneg (dist_nonneg (x := w1) (y := w2)) hδG_pos.le)
    rw [div_mul_cancel₀ _ hδG_pos.ne'] at h1
    exact (div_le_iff₀ hδD_pos).mpr (h1.trans_eq (by ring))
  have hlog_D : Real.log (1 + dist w1 w2 / min (frontierDist D w1) (frontierDist D w2)) ≤
      K * qhDist G w1 w2 :=
    ((Real.log_le_log (by positivity) (add_le_add_right hratio_D 1)).trans
      (log_one_add_mul_le hK_ge1 (div_nonneg dist_nonneg hδG_pos.le))).trans
      (mul_le_mul_of_nonneg_left (log_one_add_dist_div_le_qhDist hG
        (qhEDist_ne_top_of_isQuasiconvexSpace hqX hG hw1_G hw2_G)) (by linarith only [hK_ge1]))
  have hcqh_G : qhDist G w1 w2 ≤ M * qhDist G' w'1 w'2 + C := by
    have h1 := qhDist_symm_le_of_fqc hqX hqY hG hG' hf ⟨w'1, hw'1_G'⟩ ⟨w'2, hw'2_G'⟩
    rwa [← hγ_eq t_w1 ht1, ← hγ_eq t_w2 ht2] at h1
  have hδG'_min_ge : 6 * dist x' y' ≤ min (frontierDist G' w'1) (frontierDist G' w'2) := by
    have hmin_c := (min_le_min (frontierDist_le_mul_of_subset hqY hG' hD'_prop.isDomain
      (homeoImage_subset f D) hw'1_D') (frontierDist_le_mul_of_subset hqY hG' hD'_prop.isDomain
      (homeoImage_subset f D) hw'2_D')).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
    exact le_of_mul_le_mul_left (by linarith only [hthur2.1.trans hmin_c]) (by positivity : 0 < c)
  have hw'12_le : dist w'1 w'2 ≤ (24 * c * lam1 ^ 2 + 1) * dist x' y' := by
    have hd_x1 : dist w'1 x' ≤ L₁ := by
      rw [dist_comm]; simpa only [hγ'.2.1.isCurveJoining.source, hw1_len] using
        dist_le_toReal_eVariationOn_affineSubcurve hγ'.2.1.toIsRectifiableCurve
          ⟨le_rfl, zero_le_one⟩ ht1
    have hd_y2 : dist y' w'2 ≤ L₁ := by
      rw [dist_comm]; simpa only [hγ'.2.1.isCurveJoining.target, hw2_len] using
        dist_le_toReal_eVariationOn_affineSubcurve hγ'.2.1.toIsRectifiableCurve
          ht2 ⟨zero_le_one, le_rfl⟩
    dsimp [L₁] at hd_x1 hd_y2
    linarith only [dist_triangle w'1 x' w'2, dist_triangle x' y' w'2, hd_x1, hd_y2]
  have hratio_G' : dist w'1 w'2 / min (frontierDist G' w'1) (frontierDist G' w'2) ≤
      4 * c * lam1 ^ 2 + 1 / 6 :=
    (div_le_div₀ (by positivity) hw'12_le (by positivity) hδG'_min_ge).trans_eq
      (by field_simp [hd_pos.ne']; ring)
  have hk_G' : qhDist G' w'1 w'2 ≤ 4 * b₁ ^ 2 * Real.log (1 + 4 * c * lam1 ^ 2 + 1 / 6) :=
    (BHK_lem hG' hunifG' hw'1_G' hw'2_G').trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg dist_nonneg (le_min (frontierDist_nonneg _ _) (frontierDist_nonneg _ _))))
        (by linarith only [hratio_G'])) (by positivity))
  have hk_D : qhDist D w1 w2 ≤
      4 * b₂ ^ 2 * K * (4 * b₁ ^ 2 * M * Real.log (1 + 4 * c * lam1 ^ 2 + 1 / 6) + C) := by
    have hG_le : qhDist G w1 w2 ≤
        4 * b₁ ^ 2 * M * Real.log (1 + 4 * c * lam1 ^ 2 + 1 / 6) + C :=
      by linarith only [hcqh_G, mul_le_mul_of_nonneg_left hk_G' (by positivity : 0 ≤ M)]
    have h1 := hlog_D.trans (mul_le_mul_of_nonneg_left hG_le (by linarith only [hK_ge1]))
    exact ((BHK_lem hD_prop hD_unif hw1_D hw2_D).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * b₂ ^ 2))).trans_eq (by ring)
  have hupp_rho : M * qhDist D w1 w2 + C + 1 ≤ fqcRho c b₁ b₂ φ := by
    set lv := Real.log (1 + 4 * c * lam1 ^ 2 + 1 / 6)
    have hmul := mul_le_mul_of_nonneg_left hk_D (by positivity : 0 ≤ M)
    have heq : M * (4 * b₂ ^ 2 * K * (4 * b₁ ^ 2 * M * lv + C)) =
        (96 * (c + 1) * (b₁ * b₂ * M) ^ 2 / den) * lv + (24 * (c + 1) * M * C * b₂ ^ 2 / den) :=
      by dsimp [K]; ring
    have hC1 : 96 * (c + 1) * (b₁ * b₂ * M) ^ 2 / den * lv ≤
        96 * (c + 1) * (b₁ * b₂ * M) ^ 2 * (C + 1) / den * lv :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by linarith only [hC])) hden_pos.le)
        (Real.log_nonneg (by linarith only [show 0 ≤ 4 * c * lam1 ^ 2 by positivity]))
    rw [fqcRho_def]; linarith only [hmul, heq, hC1]
  linarith only [hlow_log, hlog_sub, hupp_rho]

end TurningVerification

/-! ### 4. Theorem 1.2 (`thm1_2` and `thm1_2_isUniformDomain`) -/

section MainTheorems

/-- Theorem 1.2 (`\label{thm1.2}`, `main.tex:434-439`, frontier-uniform version): if `X` and `Y`
are `c`-quasiconvex metric spaces, `G ⊊ X` is a proper domain, `G' ⊊ Y` is a proper frontier
`b₁`-uniform domain, `f : G ≃ₜ G'` is freely `φ`-quasiconformal, and `D ⊆ G` is a frontier
`b₂`-uniform subdomain, then `D' = f(D)` is frontier `thm1_2_const c b₁ b₂ φ`-uniform. -/
theorem thm1_2 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂) :
    IsFrontierUniformDomain (homeoImage f D) (thm1_2_const c b₁ b₂ φ) := by
  have hc := (isQuasiconvexSpace_iff.mp hqX).1; have hb₁ := hunifG'.1; have hb₂ := hD_unif.1
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  have : Nonempty Y := ⟨hD'_prop.nonempty.some⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hlam0_ge1 := one_le_thm1_2_const hc hb₁ hb₂ hf.1
  refine isFrontierUniformDomain_iff.mpr ⟨hlam0_ge1, fun x' hx' y' hy' ↦ ?_⟩
  rcases eq_or_ne x' y' with rfl | hne
  · have h0 (a b : ℝ) : eVariationOn (fun _ : ℝ ↦ x') (Icc a b) = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self x'
    exact ⟨fun _ ↦ x', ⟨hlam0_ge1, IsRectifiableCurveIn.refl hx', fun t _ ↦ by
      rw [h0, h0, min_self]; exact zero_le⟩, by rw [h0]; exact zero_le⟩
  · have hfin := qhEDist_ne_top_of_isQuasiconvexSpace hqY hD'_prop hx' hy'
    set ε := min 1 ((1 / 2) * qhDist (homeoImage f D) x' y')
    have hε0 : 0 < ε :=
      lt_min zero_lt_one (mul_pos (by norm_num) (qhDist_pos_of_ne hqY hD'_prop hx' hy' hne))
    obtain ⟨γ', hγ'⟩ := exists_isShortCurve hfin hε0
    exact ⟨γ',
      (fqc_cigar_condition hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0
        (min_le_left _ _)).mono (two_lambda1_sq_le_thm1_2_const c b₁ b₂ φ),
      fqc_turning_condition hqX hqY hG hG' hunifG' hf hDG hD_dom hD_unif hγ' hε0
        (min_le_left _ _) (min_le_right _ _)⟩

/-- Theorem 1.2 (`\label{thm1.2}`, `main.tex:434-439`) in terms of canonical
`Metric.IsUniformDomain`, allowing distinct ambient quasiconvexity constants `cX, cY`. -/
theorem thm1_2_isUniformDomain {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {cX cY b₁ b₂ : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X cX) (hqY : IsQuasiconvexSpace Y cY)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : Metric.IsUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : Metric.IsUniformDomain D b₂) :
    Metric.IsUniformDomain (homeoImage f D)
      (cY * thm1_2_const (max cX cY) b₁ b₂ φ) := by
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  have : Nonempty X := ⟨hD_prop.nonempty.some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨hD'_prop.nonempty.some⟩; have : ConnectedSpace Y := hqY.connectedSpace
  exact IsFrontierUniformDomain.isUniformDomain hqY hD'_prop <|
    thm1_2
      (isQuasiconvexSpace_iff.mpr ((isQuasiconvexSpace_iff.mp hqX).mono (le_max_left cX cY)))
      (isQuasiconvexSpace_iff.mpr ((isQuasiconvexSpace_iff.mp hqY).mono (le_max_right cX cY)))
      hG hG' (IsUniformDomain.isFrontierUniformDomain hG'.isOpen hG'.frontier_nonempty hunifG')
      hf hDG hD_dom
      (IsUniformDomain.isFrontierUniformDomain hD_dom.isOpen hD_prop.frontier_nonempty hD_unif)

end MainTheorems

end Papers.arxiv_1501_07375
