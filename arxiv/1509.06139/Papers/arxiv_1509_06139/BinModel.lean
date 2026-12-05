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

public import Papers.arxiv_1509_06139.IntervalBounds
public import Papers.arxiv_1509_06139.BinDP
public import Papers.arxiv_1509_06139.TailAnalytic

/-!
# Binary Lambda Calculus Model (`b = 1, a = c = d = 2`, Section 6.2)

This module formalizes the binary lambda calculus (`binWeights`) results from the abstract
(`arxiv_ver.tex:66-74`) and Section 6.2 (`arxiv_ver.tex:865-882`):

1. **Dominant singularity (`rho_binWeights_mem`, `binWeights_rho_approx`)**: certifies
   `ρ ≈ 0.509308127...` and `ρ⁻¹ ≈ 1.963448...`.
2. **Tail positivity (`binWeights_tail_coeff_nonneg_13`)**: proves
   `HasNonnegCoeffs (lInfSeries binWeights - kUpperLowerSeries binWeights 13 13 13)` via
   `BinDP` (`n < 65`) and `TailAnalytic` (`65 ≤ n`).
3. **Lemma 8 (`lemma_8_bin`)**: proves
   `bInf binWeights < dUpperLower binWeights 13 13 13` and certifies
   `0.01252417 < \underline{\underline{C}}^{(bin)} < 0.01252418` and
   `0.01254593 < \overline{\overline{C}}^{(bin)} < 0.01254594`.
4. **Disproof of the Grygiel–Lescanne conjecture (`grygiel_lescanne_conjecture_disproof`)**:
   proves that `[z^n] L_m^{(bin)}(z)` is not `o(n^{-3/2} ρ^{-n})` for any `m : ℕ`.
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Certified `ρ` for Binary Lambda Calculus (`binWeights`) -/

/-- Certified 60-bit dyadic enclosure for `rho binWeights` (`≈ 0.509308127024...`). -/
@[expose]
def rhoBinIv : DInt := ⟨587192292117278875, 587192292117278876⟩

theorem rhoBinIv_def : rhoBinIv = ⟨587192292117278875, 587192292117278876⟩ := rfl

theorem rho_binWeights_mem : rhoBinIv.Mem (rho binWeights) := by
  refine rho_mem_of_charPoly_signs binWeights (by norm_num) (by norm_num)
    (by rw [dScale_def]; norm_num) ?_ ?_
  · rw [charPoly_def, dScale_def]
    simp only [binWeights_a, binWeights_b, binWeights_c, binWeights_d]
    norm_num
  · rw [charPoly_def, dScale_def]
    simp only [binWeights_a, binWeights_b, binWeights_c, binWeights_d]
    norm_num

theorem binWeights_rho_charPoly_eq :
    (rho binWeights) ^ 5 + 3 * (rho binWeights) ^ 4 - 2 * (rho binWeights) ^ 3 +
      2 * (rho binWeights) ^ 2 + rho binWeights - 1 = 0 := by
  have h := charPoly_rho binWeights
  rw [charPoly_def] at h
  simp only [binWeights_a, binWeights_b, binWeights_c, binWeights_d] at h
  change (1 - (rho binWeights) ^ 1) * (1 - (rho binWeights) ^ 2) ^ 2 -
    4 * (rho binWeights) ^ (2 + 2) = 0 at h
  rw [pow_one] at h
  linear_combination -h

/-- Numerical approximations (`arxiv_ver.tex:68, 874`): `ρ ≈ 0.509308` and
`ρ⁻¹ ≈ 1.963448`. -/
theorem binWeights_rho_approx :
    |rho binWeights - 0.509308| < 1e-6 ∧ |(rho binWeights)⁻¹ - 1.963448| < 1e-6 := by
  have hmem := rho_binWeights_mem
  rw [DInt.mem_iff, rhoBinIv_def, dScale_def] at hmem
  norm_num at hmem
  have hinv_lo : 1.9634479 < (rho binWeights)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (rho_pos binWeights)]
    linarith
  have hinv_hi : (rho binWeights)⁻¹ < 1.9634481 := by
    rw [inv_lt_comm₀ (rho_pos binWeights) (by norm_num)]
    linarith
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-! ### Interval Helpers -/

private def checkBoundsDIntBin (loNum hiNum : ℤ) (den : ℕ) (iv : DInt) : Bool :=
  ((DInt.ofFrac loNum den).hi ≤ iv.lo) && (iv.hi ≤ (DInt.ofFrac hiNum den).lo)

private lemma mem_bounds_of_checkBoundsDIntBin {iv : DInt} {x : ℝ} (hmem : iv.Mem x)
    {loNum hiNum : ℤ} {den : ℕ} (hden : 0 < den)
    (hchk : checkBoundsDIntBin loNum hiNum den iv = true) :
    (loNum : ℝ) / (den : ℝ) ≤ x ∧ x ≤ (hiNum : ℝ) / (den : ℝ) := by
  dsimp only [checkBoundsDIntBin] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hofLo := DInt.ofFrac_mem loNum hden
  have hofHi := DInt.ofFrac_mem hiNum hden
  rw [DInt.mem_iff] at hofLo hofHi hmem
  have hs : (0 : ℝ) < (dScale : ℝ) := by rw [dScale_def]; norm_num
  have hmidLo : ((DInt.ofFrac loNum den).hi : ℝ) / (dScale : ℝ) ≤ (iv.lo : ℝ) / (dScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hchk.1) hs.le
  have hmidHi : (iv.hi : ℝ) / (dScale : ℝ) ≤ ((DInt.ofFrac hiNum den).lo : ℝ) / (dScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hchk.2) hs.le
  exact ⟨hofLo.2.trans (hmidLo.trans hmem.1), hmem.2.trans (hmidHi.trans hofHi.1)⟩

private lemma evalModelDInt_of_checkBin (a b c d : ℕ) (rhoIv piIv : DInt) (h H M : ℕ)
    (p : ModelResult → Bool)
    (hk : (match evalModelDInt a b c d rhoIv piIv h H M with
           | some res => p res
           | none => false) = true) :
    ∃ res, evalModelDInt a b c d rhoIv piIv h H M = some res ∧ p res = true := by
  cases he : evalModelDInt a b c d rhoIv piIv h H M with
  | none => simp [he] at hk
  | some res => exact ⟨res, rfl, by simpa [he] using hk⟩

/-! ### Tail Positivity (`M = h = H = 13`) and Lemma 8 (`binWeights`) -/

private def qrBinD : List DInt :=
  let r2 := rhoBinIv.pow 2
  let r3 := rhoBinIv.pow 3
  let r4 := rhoBinIv.pow 4
  let r5 := rhoBinIv.pow 5
  let c4 := ((DInt.ofNat 3).mul r4).add r5
  let c3 := c4.sub ((DInt.ofNat 2).mul r3)
  let c2 := ((DInt.ofNat 2).mul r2).add c3
  [DInt.ofNat 1, c2, c3, c4, r5]

private noncomputable def qrBinR : List ℝ :=
  let r := rho binWeights
  let c4 := 3 * r ^ 4 + r ^ 5
  let c3 := c4 - 2 * r ^ 3
  let c2 := 2 * r ^ 2 + c3
  [1, c2, c3, c4, r ^ 5]

private lemma qrBin_mem : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qrBinD qrBinR := by
  dsimp only [qrBinD, qrBinR]
  have h2 := DInt.pow_mem rho_binWeights_mem 2
  have h3 := DInt.pow_mem rho_binWeights_mem 3
  have h4 := DInt.pow_mem rho_binWeights_mem 4
  have h5 := DInt.pow_mem rho_binWeights_mem 5
  have hc4 := DInt.add_mem (DInt.mul_mem (by simpa using DInt.ofNat_mem 3) h4) h5
  have hc3 := DInt.sub_mem hc4 (DInt.mul_mem (by simpa using DInt.ofNat_mem 2) h3)
  have hc2 := DInt.add_mem (DInt.mul_mem (by simpa using DInt.ofNat_mem 2) h2) hc3
  refine List.Forall₂.cons (by simpa using DInt.ofNat_mem 1) ?_
  refine List.Forall₂.cons hc2 ?_
  refine List.Forall₂.cons hc3 ?_
  refine List.Forall₂.cons hc4 ?_
  exact List.Forall₂.cons h5 List.Forall₂.nil

private lemma qrBin_polyC (u : ℂ) :
    (1 - u) * evalCPoly qrBinR u = charPolyC binWeights ((rho binWeights : ℂ) * u) := by
  let r : ℂ := (rho binWeights : ℂ)
  have hr : r ^ 5 + 3 * r ^ 4 - 2 * r ^ 3 + 2 * r ^ 2 + r - 1 = 0 := by
    have h := congrArg (algebraMap ℝ ℂ) binWeights_rho_charPoly_eq
    simpa [r] using h
  have heval : evalCPoly qrBinR u =
      ((1 : ℝ) : ℂ) +
        u * (((2 * (rho binWeights) ^ 2 +
            (3 * (rho binWeights) ^ 4 + (rho binWeights) ^ 5 - 2 * (rho binWeights) ^ 3) : ℝ) :
          ℂ) +
        u * (((3 * (rho binWeights) ^ 4 + (rho binWeights) ^ 5 -
            2 * (rho binWeights) ^ 3 : ℝ) : ℂ) +
        u * (((3 * (rho binWeights) ^ 4 + (rho binWeights) ^ 5 : ℝ) : ℂ) +
        u * ((((rho binWeights) ^ 5 : ℝ) : ℂ) + u * 0)))) := rfl
  rw [charPolyC_def, binWeights_a, binWeights_b, binWeights_c, binWeights_d, heval]
  push_cast
  dsimp only [r] at hr
  linear_combination u * hr

private lemma hankel_bin_ok :
    hankelCheck piDInt 118 100 1 50 3 1 25 1 65 = true := by decide +kernel

private lemma cut_bin_ok :
    checkCut1D 2 1 2 2 13 rhoBinIv qrBinD 118 100 3 1 8 = true := by decide +kernel

private lemma quad_bin_ok :
    checkQuadTree 2 1 2 13 rhoBinIv qrBinD
      (DInt.ofFrac 120 100).sq.hi
      (DInt.ofFrac 118 100).sq.lo
      (DInt.ofFrac 118 100).sq.hi
      (DInt.ofFrac 100 1).sq.lo
      (DInt.ofFrac 25 1).sq.lo
      7 (upperHalfBox 120 100) = true := by decide +kernel

/-- Tail nonnegativity `HasNonnegCoeffs (L_∞ - K_{13}^{(13,13)})` for `binWeights`: combines
`binWeights_tail_coeff_nonneg_lt_65` (`n < 65`) and `slitModel_coeff_nonneg_ge` (`65 ≤ n`). -/
theorem binWeights_tail_coeff_nonneg_13 :
    HasNonnegCoeffs (lInfSeries binWeights - kUpperLowerSeries binWeights 13 13 13) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rcases lt_or_ge n 65 with hn | hn
  · exact binWeights_tail_coeff_nonneg_lt_65 hn
  · have hR0_rho : rho binWeights * ((120 : ℝ) / 100) < 1 := by
      have hmem := rho_binWeights_mem
      rw [DInt.mem_iff, rhoBinIv_def, dScale_def] at hmem
      norm_num at hmem
      linarith
    have hquad' : checkQuadTree binWeights.a binWeights.b binWeights.c 13 rhoBinIv qrBinD
        (DInt.ofFrac 120 (100 : ℤ).toNat).sq.hi
        (DInt.ofFrac 118 (100 : ℤ).toNat).sq.lo
        (DInt.ofFrac 118 (100 : ℤ).toNat).sq.hi
        (DInt.ofFrac 100 (1 : ℤ).toNat).sq.lo
        (DInt.ofFrac 25 (1 : ℤ).toNat).sq.lo
        7 (upperHalfBox 120 100) = true := by
      rw [binWeights_a, binWeights_b, binWeights_c,
        show (100 : ℤ).toNat = 100 from rfl, show (1 : ℤ).toNat = 1 from rfl]
      exact quad_bin_ok
    have hcut' : checkCut1D binWeights.a binWeights.b binWeights.c binWeights.d 13
        rhoBinIv qrBinD 118 100 3 1 8 = true := by
      rw [binWeights_a, binWeights_b, binWeights_c, binWeights_d]
      exact cut_bin_ok
    exact slitModel_coeff_nonneg_ge binWeights (h := 13) (H := 13) (M := 13) (le_refl 13)
      rho_binWeights_mem piDInt_mem qrBin_mem qrBin_polyC
      (R0Num := 120) (R0Den := 100) (R1Num := 118) (R1Den := 100)
      (deltaNum := 1) (deltaDen := 50) (mBdNum := 100) (mBdDen := 1)
      (mCircNum := 25) (mCircDen := 1) (cBranchNum := 3) (cBranchDen := 1)
      (depth := 7) (Ncut := 8) (N0 := 65)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0_rho
      hquad' hcut' hankel_bin_ok n hn

private def checkBin13 (res : ModelResult) : Bool :=
  checkBoundsDIntBin 1254593001 1254593002 100000000000 res.cImpBar &&
  checkBoundsDIntBin 12524171 12524179 1000000000 res.cImpUnder &&
  decide (res.bInf.hi < (res.dUL.getD 13 (DInt.ofNat 0)).lo)

private lemma bin13_ok :
    (match evalModelDInt 2 1 2 2 rhoBinIv piDInt 13 13 13 with
     | some res => checkBin13 res
     | none => false) = true := by decide +kernel

/-- Lemma 8 (`arxiv_ver.tex:867-882`): improved asymptotic bounds for closed
binary lambda terms using `M = h = H = 13`, proving
`bInf binWeights < dUpperLower binWeights 13 13 13`,
`0.01252417 < \underline{\underline{C}}^{(bin)} < 0.01252418`, and
`0.01254593 < \overline{\overline{C}}^{(bin)} < 0.01254594`. -/
theorem lemma_8_bin :
    bInf binWeights < dUpperLower binWeights 13 13 13 ∧
      0.01252417 < cImpUnder binWeights 13 13 13 0 ∧
      cImpUnder binWeights 13 13 13 0 < 0.01252418 ∧
      0.01254593 < cImpBar binWeights 13 13 0 ∧
      cImpBar binWeights 13 13 0 < 0.01254594 ∧
      1 ≤ atTop.liminf
          (fun n : ℕ ↦ (lCount binWeights 0 n : ℝ) /
            (cImpUnder binWeights 13 13 13 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              ((rho binWeights) ^ n)⁻¹)) ∧
        atTop.limsup
          (fun n : ℕ ↦ (lCount binWeights 0 n : ℝ) /
            (cImpBar binWeights 13 13 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              ((rho binWeights) ^ n)⁻¹)) ≤ 1 := by
  obtain ⟨res, heval, hchk⟩ := evalModelDInt_of_checkBin 2 1 2 2 rhoBinIv piDInt 13 13 13
    checkBin13 bin13_ok
  dsimp only [checkBin13] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hcB, hcU⟩, hbd⟩
  have heval' : evalModelDInt binWeights.a binWeights.b binWeights.c binWeights.d
      rhoBinIv piDInt 13 13 13 = some res := by
    rw [binWeights_a, binWeights_b, binWeights_c, binWeights_d]
    exact heval
  have hs := evalModelDInt_sound binWeights rho_binWeights_mem piDInt_mem res heval'
  obtain ⟨_, hb_mem, hlist, _, _, hcBar_mem, _, _, hcUnd_mem, _, _⟩ := hs
  have hdUL13_mem := (hlist 13 (le_refl 13)).2.2.2
  have h11_pos : (0 : ℕ) < 100000000000 := by norm_num
  have h9_pos : (0 : ℕ) < 1000000000 := by norm_num
  have hcB_b := mem_bounds_of_checkBoundsDIntBin hcBar_mem h11_pos hcB
  have hcU_b := mem_bounds_of_checkBoundsDIntBin hcUnd_mem h9_pos hcU
  norm_num at hcU_b hcB_b
  have hpos_d : bInf binWeights < dUpperLower binWeights 13 13 13 := by
    rw [DInt.mem_iff] at hb_mem hdUL13_mem
    have hs_pos : (0 : ℝ) < (dScale : ℝ) := by rw [dScale_def]; norm_num
    have hlt : (res.bInf.hi : ℝ) / (dScale : ℝ) <
        ((res.dUL.getD 13 (DInt.ofNat 0)).lo : ℝ) / (dScale : ℝ) :=
      div_lt_div_of_pos_right (Int.cast_lt.mpr hbd) hs_pos
    linarith
  exact ⟨hpos_d, by linarith, by linarith, by linarith, by linarith,
    lCount_liminf_ge_cImpUnder binWeights binWeights_tail_coeff_nonneg_13 hpos_d (Nat.zero_le 13),
    lCount_limsup_le_cImpBar binWeights 13 13 (Nat.zero_le 13)⟩

/-- Refutation of the Grygiel–Lescanne conjecture (`arxiv_ver.tex:66-73`): for every `m : ℕ`,
`[z^n] L_m^{(bin)}(z)` is not `o(n^{-3/2} ρ^{-n})`. -/
theorem grygiel_lescanne_conjecture_disproof (m : ℕ) :
    ¬ ((fun n : ℕ ↦ (lCount binWeights m n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho binWeights) ^ n)⁻¹)) := by
  intro ho
  obtain ⟨C₁, hC₁_pos, _, _, hliminf, _⟩ := lCount_lower_upper_asymp binWeights m
  have hdiv : Tendsto
      (fun n : ℕ ↦ (lCount binWeights m n : ℝ) /
        (C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho binWeights) ^ n)⁻¹))
      atTop (𝓝 0) := by
    have h0 := ho.tendsto_div_nhds_zero
    have hscale := (tendsto_const_nhds (x := C₁⁻¹)).mul h0
    rw [mul_zero] at hscale
    refine hscale.congr' (Eventually.of_forall fun n ↦ ?_)
    ring
  rw [hdiv.liminf_eq] at hliminf
  linarith

end Papers.arxiv_1509_06139
