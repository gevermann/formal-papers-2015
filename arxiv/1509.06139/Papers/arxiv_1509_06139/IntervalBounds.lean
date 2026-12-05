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

public import Papers.arxiv_1509_06139.DInt

/-!
# Certified Model Constant Evaluator (`evalModelDInt`)

This module implements and proves the soundness of `evalModelDInt`, computing certified `DInt`
enclosures (`ModelResult`) for `aInf`, `bInf`, `cBounded`, `dBounded`, `cUpperLower`,
`dUpperLower`, `cImpUpper`, `dImpUpper`, `cImpBar`, `cImpLower`, `dImpLower`, `cImpUnder`,
`cUpper`, and `cUnder` for any admissible `SizeWeights` and parameters `(h, H, M)`.

## Source correspondence

- Numerical evaluation of Table 1, Lemma 6, Lemma 7, and
  Lemma 8 (`arxiv_ver.tex:763-882`).
-/

public section

open Complex

namespace Papers.arxiv_1509_06139

/-- Certified dyadic enclosures for all Puiseux and asymptotic constants of a model. -/
structure ModelResult where
  /-- Enclosure for `aInf w`. -/
  aInf : DInt
  /-- Enclosure for `bInf w`. -/
  bInf : DInt
  /-- Enclosures for `cBounded w h m` (`0 ≤ m ≤ M`). -/
  cB : List DInt
  /-- Enclosures for `dBounded w h m` (`0 ≤ m ≤ M`). -/
  dB : List DInt
  /-- Enclosures for `cUpperLower w h H m` (`0 ≤ m ≤ M`). -/
  cUL : List DInt
  /-- Enclosures for `dUpperLower w h H m` (`0 ≤ m ≤ M`). -/
  dUL : List DInt
  /-- Enclosure for `cImpUpper w h M 0`. -/
  cImpU : DInt
  /-- Enclosure for `dImpUpper w h M 0`. -/
  dImpU : DInt
  /-- Enclosure for `cImpBar w h M 0`. -/
  cImpBar : DInt
  /-- Enclosure for `cImpLower w h H M 0`. -/
  cImpL : DInt
  /-- Enclosure for `dImpLower w h H M 0`. -/
  dImpL : DInt
  /-- Enclosure for `cImpUnder w h H M 0`. -/
  cImpUnder : DInt
  /-- Enclosure for `cUpper w h 0`. -/
  cUpper0 : DInt
  /-- Enclosure for `cUnder w h H 0`. -/
  cUnder0 : DInt
  deriving DecidableEq

/-- Helper step computing `c_m^{(h)}` enclosure in `evalModelDInt`. -/
@[expose]
def cBoundedItem (a b c : ℕ) (pows : ℕ → DInt) (h : ℕ)
    (inv1b invDenTB : DInt) (tCList : List DInt) (m : ℕ) : DInt :=
  if h ≤ m then
    ((pows (a + b * m)).mul inv1b).mul invDenTB
  else
    let tC := fun i ↦ tCList.getD i (DInt.ofNat 0)
    let pAll := prodIcoLen m (h - m) tC
    let remC := (((pows (a + b * h + c * (h - m))).mul inv1b).mul invDenTB).mul pAll
    let sC := sumIcoLen m (h - m) fun j ↦
      (pows (b * j + c * (j - m))).mul (prodIcoLen m (j + 1 - m) tC)
    (((pows a).mul inv1b).mul sC).add remC

/-- Helper step computing `d_m^{(h)}` enclosure in `evalModelDInt`. -/
@[expose]
def dBoundedItem (a b c d : ℕ) (pows : ℕ → DInt) (h : ℕ)
    (bInf inv1b invDenTB : DInt) (tCList : List DInt) (m : ℕ) : DInt :=
  if h ≤ m then
    (((bInf.mul (pows (a + b * m + d))).mul inv1b).mul invDenTB).mul invDenTB
  else
    let tC := fun i ↦ tCList.getD i (DInt.ofNat 0)
    let tDiv := fun i ↦ (bInf.mul (pows d)).mul (tC i)
    let pAll := prodIcoLen m (h - m) tC
    let sAll := sumIcoLen m (h - m) tC
    let remD := ((((bInf.mul (pows (a + b * h + c * (h - m) + d))).mul inv1b).mul
      invDenTB).mul pAll).mul (sAll.add invDenTB)
    let sD := sumIcoLen m (h - m) fun j ↦
      (pows (b * j + c * (j - m))).mul
        ((sumIcoLen m (j + 1 - m) tDiv).mul (prodIcoLen m (j + 1 - m) tC))
    (((pows a).mul inv1b).mul sD).add remD

/-- Helper step computing `c_m^{(h,H)}` enclosure in `evalModelDInt`. -/
@[expose]
def cUpperLowerItem (a b c : ℕ) (pows : ℕ → DInt) (H : ℕ)
    (inv1b invDenTL : DInt) (dCList : List DInt) (m : ℕ) : DInt :=
  if H ≤ m then
    ((pows (a + b * m)).mul inv1b).mul invDenTL
  else
    let dC := fun i ↦ dCList.getD i (DInt.ofNat 0)
    let pAll := prodIcoLen m (H - m) dC
    let remC := (((pows (a + b * H + c * (H - m))).mul inv1b).mul invDenTL).mul pAll
    let sC := sumIcoLen m (H - m) fun j ↦
      (pows (b * j + c * (j - m))).mul (prodIcoLen m (j + 1 - m) dC)
    (((pows a).mul inv1b).mul sC).add remC

/-- Helper step computing `d_m^{(h,H)}` enclosure in `evalModelDInt`. -/
@[expose]
def dUpperLowerItem (a b c d : ℕ) (pows : ℕ → DInt) (H : ℕ)
    (bInf inv1b invDenTL : DInt) (dBList dCList : List DInt) (m : ℕ) : DInt :=
  let two := DInt.ofNat 2
  if H ≤ m then
    ((((two.mul bInf).mul (pows (a + b * m + d))).mul inv1b).mul invDenTL).mul invDenTL
  else
    let dC := fun i ↦ dCList.getD i (DInt.ofNat 0)
    let dB := fun i ↦ dBList.getD i (DInt.ofNat 0)
    let dDiv := fun i ↦ ((pows d).mul ((two.mul bInf).sub (dB i))).mul (dC i)
    let pAll := prodIcoLen m (H - m) dC
    let remD := ((((pows (a + b * H + c * (H - m) + d)).mul inv1b).mul invDenTL).mul pAll).mul
      (((two.mul bInf).mul invDenTL).add
        (sumIcoLen m (H - m) fun i ↦ (((two.mul bInf).sub (dB i)).mul (dC i))))
    let sD := sumIcoLen m (H - m) fun j ↦
      (pows (b * j + c * (j - m))).mul
        ((sumIcoLen m (j + 1 - m) dDiv).mul (prodIcoLen m (j + 1 - m) dC))
    (((pows a).mul inv1b).mul sD).add remD

/-- Certified dyadic interval evaluator for a model `(a, b, c, d)` at `(h, H, M)`. -/
@[expose]
def evalModelDInt (a b c d : ℕ) (rhoIv piIv : DInt) (h H M : ℕ) : Option ModelResult := do
  if h = 0 then none
  else
    let nPows := a + (b + c) * max h (max H M) + b + c + d + 4
    let powsList := rhoPowsList rhoIv nPows
    let pows : ℕ → DInt := fun k ↦ powsList.getD k (DInt.ofNat 0)
    let one := DInt.ofNat 1
    let two := DInt.ofNat 2
    let four := DInt.ofNat 4
    let rd := pows d
    let twoRd := two.mul rd
    let fourRd := four.mul rd
    let oneMinusB := one.sub (pows b)
    let oneMinusC := one.sub (pows c)
    let aInfIv ← optDiv oneMinusC twoRd
    let t1 := (DInt.ofNat b).mul ((pows b).mul (oneMinusC.mul oneMinusC))
    let t2 := (DInt.ofNat (2 * c)).mul ((pows c).mul (oneMinusB.mul oneMinusC))
    let t3 := (DInt.ofNat (4 * (a + d))).mul (pows (a + d))
    let bArg ← optDiv ((t1.add t2).add t3) oneMinusB
    let bSqrt ← fastOptSqrt bArg
    let bInfIv ← optDiv bSqrt.neg twoRd
    let vh := sumIcoLen 0 h fun j ↦ pows (a + b * j)
    let discH := (oneMinusC.mul oneMinusC).sub (fourRd.mul vh)
    let sqH ← fastOptSqrt discH
    let lH ← optDiv (oneMinusC.sub sqH) twoRd
    let lList ← evalLBoundedAux a b c d pows h lH
    let inv1b ← optInv oneMinusB
    let tCList ← optRangeList h fun i ↦
      optInv (one.sub (rd.mul (aInfIv.add (lList.getD i (DInt.ofNat 0)))))
    let denTB := (one.sub (pows (b + c))).sub (rd.mul (aInfIv.add lH))
    let invDenTB ← optInv denTB
    let K := max H M + 1
    let cBList := (List.range K).map (cBoundedItem a b c pows h inv1b invDenTB tCList)
    let dBList := (List.range K).map (dBoundedItem a b c d pows h bInfIv inv1b invDenTB tCList)
    let dCList ← optRangeList H fun i ↦
      optInv (one.sub (rd.mul ((two.mul aInfIv).sub (cBList.getD i (DInt.ofNat 0)))))
    let denTL := (one.sub (pows (b + c))).sub (two.mul (rd.mul aInfIv))
    let invDenTL ← optInv denTL
    let cULList := (List.range (M + 1)).map
      (cUpperLowerItem a b c pows H inv1b invDenTL dCList)
    let dULList := (List.range (M + 1)).map
      (dUpperLowerItem a b c d pows H bInfIv inv1b invDenTL dBList dCList)
    let (cIU, dIU) ← impRun a b c d pows M
      (aInfIv.sub (cBList.getD M (DInt.ofNat 0)))
      (bInfIv.sub (dBList.getD M (DInt.ofNat 0))) M
    let (cIL, dIL) ← impRun a b c d pows M
      (aInfIv.sub (cULList.getD M (DInt.ofNat 0)))
      (bInfIv.sub (dULList.getD M (DInt.ofNat 0))) M
    let sqPi ← fastOptSqrt piIv
    let twoSqPi := two.mul sqPi
    let cImpBarIv ← optDiv dIU.neg twoSqPi
    let cImpUnderIv ← optDiv dIL.neg twoSqPi
    let cUpper0Iv ← optDiv ((dBList.getD 0 (DInt.ofNat 0)).sub bInfIv) twoSqPi
    let cUnder0Iv ← optDiv ((dULList.getD 0 (DInt.ofNat 0)).sub bInfIv) twoSqPi
    pure {
      aInf := aInfIv
      bInf := bInfIv
      cB := cBList
      dB := dBList
      cUL := cULList
      dUL := dULList
      cImpU := cIU
      dImpU := dIU
      cImpBar := cImpBarIv
      cImpL := cIL
      dImpL := dIL
      cImpUnder := cImpUnderIv
      cUpper0 := cUpper0Iv
      cUnder0 := cUnder0Iv
    }

private lemma bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp [Bind.bind] at h
  | some a => exact ⟨a, rfl, by simpa [Bind.bind] using h⟩

private lemma ico_add_one_eq_icc (m j : ℕ) : Finset.Ico m (j + 1) = Finset.Icc m j := by
  ext k; simp

/-- Soundness theorem for `evalModelDInt`: whenever `rho w ∈ rhoIv` and `Real.pi ∈ piIv`,
every component of `res` encloses the exact real constant of `w` at `(h, H, M)`. -/
theorem evalModelDInt_sound (w : SizeWeights) [hw : IsAdmissible w]
    {rhoIv piIv : DInt} (hrho : rhoIv.Mem (rho w)) (hpi : piIv.Mem Real.pi)
    {h H M : ℕ} (res : ModelResult)
    (heval : evalModelDInt w.a w.b w.c w.d rhoIv piIv h H M = some res) :
    res.aInf.Mem (aInf w) ∧ res.bInf.Mem (bInf w) ∧
      (∀ m ≤ M, (res.cB.getD m (DInt.ofNat 0)).Mem (cBounded w h m) ∧
        (res.dB.getD m (DInt.ofNat 0)).Mem (dBounded w h m) ∧
        (res.cUL.getD m (DInt.ofNat 0)).Mem (cUpperLower w h H m) ∧
        (res.dUL.getD m (DInt.ofNat 0)).Mem (dUpperLower w h H m)) ∧
      res.cImpU.Mem (cImpUpper w h M 0) ∧ res.dImpU.Mem (dImpUpper w h M 0) ∧
      res.cImpBar.Mem (cImpBar w h M 0) ∧
      res.cImpL.Mem (cImpLower w h H M 0) ∧ res.dImpL.Mem (dImpLower w h H M 0) ∧
      res.cImpUnder.Mem (cImpUnder w h H M 0) ∧
      res.cUpper0.Mem (cUpper w h 0) ∧ res.cUnder0.Mem (cUnder w h H 0) := by
  dsimp only [evalModelDInt] at heval
  by_cases hh0 : h = 0
  · simp [hh0] at heval
  simp only [hh0, ↓reduceIte] at heval
  let nPows := w.a + (w.b + w.c) * max h (max H M) + w.b + w.c + w.d + 4
  let powsList := rhoPowsList rhoIv nPows
  let pows : ℕ → DInt := fun k ↦ powsList.getD k (DInt.ofNat 0)
  have hpows : ∀ k < nPows, (pows k).Mem ((rho w) ^ k) := fun k hk ↦
    rhoPowsList_getD_mem hrho hk
  have hpows_le_h : ∀ k ≤ w.a + w.b * h + w.c + w.d + 2, (pows k).Mem ((rho w) ^ k) :=
    fun k hk ↦ hpows k (by
      have hm1 : w.b * h ≤ (w.b + w.c) * max h (max H M) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (le_max_left _ _)
      omega)
  have hpows_le_M : ∀ k ≤ w.a + w.b * M + w.c + w.d + 2, (pows k).Mem ((rho w) ^ k) :=
    fun k hk ↦ hpows k (by
      have hm1 : w.b * M ≤ (w.b + w.c) * max h (max H M) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) ((le_max_right _ _).trans (le_max_right _ _))
      omega)
  let one := DInt.ofNat 1
  let two := DInt.ofNat 2
  let four := DInt.ofNat 4
  have h1_mem : one.Mem (1 : ℝ) := by simpa [one] using DInt.ofNat_mem 1
  have h2_mem : two.Mem (2 : ℝ) := by simpa [two] using DInt.ofNat_mem 2
  have h4_mem : four.Mem (4 : ℝ) := by simpa [four] using DInt.ofNat_mem 4
  let rd := pows w.d
  let twoRd := two.mul rd
  let fourRd := four.mul rd
  let oneMinusB := one.sub (pows w.b)
  let oneMinusC := one.sub (pows w.c)
  have hrd : rd.Mem ((rho w) ^ w.d) := hpows w.d (by omega)
  have hrb : (pows w.b).Mem ((rho w) ^ w.b) := hpows w.b (by omega)
  have hrc : (pows w.c).Mem ((rho w) ^ w.c) := hpows w.c (by omega)
  have h1b : oneMinusB.Mem (1 - (rho w) ^ w.b) := DInt.sub_mem h1_mem hrb
  have h1c : oneMinusC.Mem (1 - (rho w) ^ w.c) := DInt.sub_mem h1_mem hrc
  have h2rd : twoRd.Mem (2 * (rho w) ^ w.d) := DInt.mul_mem h2_mem hrd
  have h4rd : fourRd.Mem (4 * (rho w) ^ w.d) := DInt.mul_mem h4_mem hrd
  obtain ⟨aInfIv, haInf, heval⟩ := bind_eq_some heval
  have haInf_mem : aInfIv.Mem (aInf w) := by
    rw [aInf_def]; exact (optDiv_mem haInf h1c h2rd).2
  let t1 := (DInt.ofNat w.b).mul ((pows w.b).mul (oneMinusC.mul oneMinusC))
  let t2 := (DInt.ofNat (2 * w.c)).mul ((pows w.c).mul (oneMinusB.mul oneMinusC))
  let t3 := (DInt.ofNat (4 * (w.a + w.d))).mul (pows (w.a + w.d))
  let bArgNum := (t1.add t2).add t3
  obtain ⟨bArg, hbArg, heval⟩ := bind_eq_some heval
  obtain ⟨bSqrt, hbSqrt, heval⟩ := bind_eq_some heval
  obtain ⟨bInfIv, hbInf, heval⟩ := bind_eq_some heval
  have hbInf_mem : bInfIv.Mem (bInf w) := by
    have hder_eq : -(rho w * (deriv (charPolyC w) (rho w : ℂ)).re) =
        (w.b : ℝ) * (rho w) ^ w.b * (1 - (rho w) ^ w.c) ^ 2 +
          ((2 * w.c : ℕ) : ℝ) * (rho w) ^ w.c * (1 - (rho w) ^ w.b) *
            (1 - (rho w) ^ w.c) +
          ((4 * (w.a + w.d) : ℕ) : ℝ) * (rho w) ^ (w.a + w.d) := by
      rw [deriv_charPolyC_rho_eq, Complex.ofReal_re]
      have hb_pos : 0 < w.b := hw.succ_pos
      have hc_pos : 0 < w.c := hw.abs_pos
      have had_pos : 0 < w.a + w.d := hw.add_pos
      have hpb : rho w * (rho w) ^ (w.b - 1) = (rho w) ^ w.b := by
        conv_rhs => rw [show w.b = (w.b - 1) + 1 by omega, pow_succ']
      have hpc : rho w * (rho w) ^ (w.c - 1) = (rho w) ^ w.c := by
        conv_rhs => rw [show w.c = (w.c - 1) + 1 by omega, pow_succ']
      have hpad : rho w * (rho w) ^ (w.a + w.d - 1) = (rho w) ^ (w.a + w.d) := by
        conv_rhs => rw [show w.a + w.d = (w.a + w.d - 1) + 1 by omega, pow_succ']
      push_cast
      linear_combination (w.b : ℝ) * (1 - (rho w) ^ w.c) ^ 2 * hpb +
        2 * (w.c : ℝ) * (1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c) * hpc +
        4 * ((w.a : ℝ) + (w.d : ℝ)) * hpad
    have hnum_mem : bArgNum.Mem (-(rho w * (deriv (charPolyC w) (rho w : ℂ)).re)) := by
      rw [hder_eq]
      have ht1 : t1.Mem ((w.b : ℝ) * (rho w) ^ w.b * (1 - (rho w) ^ w.c) ^ 2) := by
        rw [sq, mul_assoc]
        exact DInt.mul_mem (DInt.ofNat_mem w.b)
          (DInt.mul_mem hrb (DInt.mul_mem h1c h1c))
      have ht2 : t2.Mem (((2 * w.c : ℕ) : ℝ) * (rho w) ^ w.c *
          (1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c)) := by
        rw [show ((2 * w.c : ℕ) : ℝ) * (rho w) ^ w.c * (1 - (rho w) ^ w.b) *
            (1 - (rho w) ^ w.c) =
            ((2 * w.c : ℕ) : ℝ) * ((rho w) ^ w.c * ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c)))
          by ring]
        exact DInt.mul_mem (DInt.ofNat_mem (2 * w.c))
          (DInt.mul_mem hrc (DInt.mul_mem h1b h1c))
      have ht3 : t3.Mem (((4 * (w.a + w.d) : ℕ) : ℝ) * (rho w) ^ (w.a + w.d)) :=
        DInt.mul_mem (DInt.ofNat_mem (4 * (w.a + w.d))) (hpows (w.a + w.d) (by omega))
      exact DInt.add_mem (DInt.add_mem ht1 ht2) ht3
    have hbArg_mem := (optDiv_mem hbArg hnum_mem h1b).2
    have hbSqrt_mem := (fastOptSqrt_mem hbSqrt hbArg_mem).2
    rw [bInf_def]
    simpa [neg_div] using (optDiv_mem hbInf (DInt.neg_mem hbSqrt_mem) h2rd).2
  let vh := sumIcoLen 0 h fun j ↦ pows (w.a + w.b * j)
  let discH := (oneMinusC.mul oneMinusC).sub (fourRd.mul vh)
  obtain ⟨sqH, hsqH, heval⟩ := bind_eq_some heval
  obtain ⟨lH, hlH, heval⟩ := bind_eq_some heval
  have hlH_mem : lH.Mem ((lBoundedSeries w h h).evalAt (rho w)) := by
    have hvh : vh.Mem (∑ j ∈ Finset.range h, (rho w) ^ (w.a + w.b * j)) := by
      have h1 := sumIcoLen_mem (m := 0) (k := h)
        (f := fun j ↦ pows (w.a + w.b * j)) (g := fun j ↦ (rho w) ^ (w.a + w.b * j))
        fun i _ hi2 ↦ hpows _ (by
          have h1 : w.b * i ≤ w.b * max h (max H M) :=
            Nat.mul_le_mul_left w.b (by omega : i ≤ max h (max H M))
          have h2 : w.b * max h (max H M) ≤ (w.b + w.c) * max h (max H M) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          omega)
      simpa using h1
    have hdisc : discH.Mem ((1 - (rho w) ^ w.c) ^ 2 -
        4 * (rho w) ^ w.d * ∑ j ∈ Finset.range h, (rho w) ^ (w.a + w.b * j)) := by
      rw [sq]
      exact DInt.sub_mem (DInt.mul_mem h1c h1c) (DInt.mul_mem h4rd hvh)
    have hsq_mem := (fastOptSqrt_mem hsqH hdisc).2
    rw [(lBounded_evalAt_rho_hh w h).2]
    exact (optDiv_mem hlH (DInt.sub_mem h1c hsq_mem) h2rd).2
  obtain ⟨lList, hlList, heval⟩ := bind_eq_some heval
  obtain ⟨_, hlList_mem⟩ :=
    evalLBoundedAux_spec w h pows hpows_le_h (le_refl h) hlH_mem hlList
  obtain ⟨inv1b, hinv1b, heval⟩ := bind_eq_some heval
  have hinv1b_mem : inv1b.Mem (1 - (rho w) ^ w.b)⁻¹ :=
    (optInv_mem hinv1b h1b).2
  obtain ⟨tCList, htCList, heval⟩ := bind_eq_some heval
  obtain ⟨_, htC_spec⟩ := optRangeList_spec htCList
  have htC_mem : ∀ i < h, (tCList.getD i (DInt.ofNat 0)).Mem (tildeC w h i) := fun i hi ↦ by
    obtain ⟨x, hx, hget⟩ := htC_spec i hi
    have hden_mem := DInt.sub_mem h1_mem
      (DInt.mul_mem hrd (DInt.add_mem haInf_mem (hlList_mem i hi.le)))
    rw [hget, tildeC_def]
    exact (optInv_mem hx hden_mem).2
  let denTB := (one.sub (pows (w.b + w.c))).sub (rd.mul (aInfIv.add lH))
  obtain ⟨invDenTB, hinvDenTB, heval⟩ := bind_eq_some heval
  have hdenTB_mem : invDenTB.Mem (1 - (rho w) ^ (w.b + w.c) -
      (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹ :=
    (optInv_mem hinvDenTB (DInt.sub_mem
      (DInt.sub_mem h1_mem (hpows (w.b + w.c) (by omega)))
      (DInt.mul_mem hrd (DInt.add_mem haInf_mem hlH_mem)))).2
  let K := max H M + 1
  let cBList := (List.range K).map
    (cBoundedItem w.a w.b w.c pows h inv1b invDenTB tCList)
  let dBList := (List.range K).map
    (dBoundedItem w.a w.b w.c w.d pows h bInfIv inv1b invDenTB tCList)
  have hcB_mem : ∀ m < K, (cBList.getD m (DInt.ofNat 0)).Mem (cBounded w h m) := fun m hm ↦ by
    have hget : cBList.getD m (DInt.ofNat 0) =
        cBoundedItem w.a w.b w.c pows h inv1b invDenTB tCList m := by
      simp [cBList, List.getD_eq_getElem?_getD, hm]
    rw [hget]
    dsimp only [cBoundedItem]
    rw [cBounded_def]
    split_ifs with hhm
    · rw [show (rho w) ^ (w.a + w.b * m) / ((1 - (rho w) ^ w.b) *
          (1 - (rho w) ^ (w.b + w.c) -
            (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) =
          (rho w) ^ (w.a + w.b * m) * (1 - (rho w) ^ w.b)⁻¹ *
            (1 - (rho w) ^ (w.b + w.c) -
              (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹
        by rw [div_eq_mul_inv, mul_inv]; ring]
      exact DInt.mul_mem (DInt.mul_mem (hpows _ (by
        have h1 : w.b * m ≤ w.b * max h (max H M) :=
          Nat.mul_le_mul_left w.b (by omega : m ≤ max h (max H M))
        have h2 : w.b * max h (max H M) ≤ (w.b + w.c) * max h (max H M) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        omega)) hinv1b_mem) hdenTB_mem
    · have hm_lt : m < h := Nat.lt_of_not_ge hhm
      let tC := fun i ↦ tCList.getD i (DInt.ofNat 0)
      have hpAll : (prodIcoLen m (h - m) tC).Mem (∏ i ∈ Finset.Ico m h, tildeC w h i) := by
        have h1 := prodIcoLen_mem (m := m) (k := h - m) (fun i _ _ ↦ htC_mem i (by omega))
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      have hrem : (((pows (w.a + w.b * h + w.c * (h - m))).mul inv1b).mul invDenTB |>.mul
          (prodIcoLen m (h - m) tC)).Mem (remCBounded w h m) := by
        rw [remCBounded_def,
          show (rho w) ^ (w.a + w.b * h + w.c * (h - m)) / ((1 - (rho w) ^ w.b) *
              (1 - (rho w) ^ (w.b + w.c) -
                (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) *
              ∏ i ∈ Finset.Ico m h, tildeC w h i =
            (rho w) ^ (w.a + w.b * h + w.c * (h - m)) * (1 - (rho w) ^ w.b)⁻¹ *
              (1 - (rho w) ^ (w.b + w.c) -
                (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹ *
              ∏ i ∈ Finset.Ico m h, tildeC w h i
          by rw [div_eq_mul_inv, mul_inv]; ring]
        exact DInt.mul_mem (DInt.mul_mem (DInt.mul_mem (hpows _ (by
          have h1 : (w.b + w.c) * h ≤ (w.b + w.c) * max h (max H M) :=
            Nat.mul_le_mul_left (w.b + w.c) (le_max_left h (max H M))
          have h2 : w.b * h + w.c * (h - m) ≤ (w.b + w.c) * h := by
            rw [add_mul]; gcongr; exact Nat.sub_le h m
          omega)) hinv1b_mem) hdenTB_mem) hpAll
      have hsC : (sumIcoLen m (h - m) fun j ↦ (pows (w.b * j + w.c * (j - m))).mul
          (prodIcoLen m (j + 1 - m) tC)).Mem
          (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, tildeC w h i) := by
        have h1 := sumIcoLen_mem (m := m) (k := h - m)
          (f := fun j ↦ (pows (w.b * j + w.c * (j - m))).mul (prodIcoLen m (j + 1 - m) tC))
          (g := fun j ↦ (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, tildeC w h i)
          fun j _ hj2 ↦ by
            refine DInt.mul_mem (hpows _ (by
              have h1 : (w.b + w.c) * h ≤ (w.b + w.c) * max h (max H M) :=
                Nat.mul_le_mul_left (w.b + w.c) (le_max_left h (max H M))
              have h2 : w.b * j + w.c * (j - m) ≤ (w.b + w.c) * h := by
                rw [add_mul]; gcongr <;> omega
              omega)) ?_
            have hp := prodIcoLen_mem (m := m) (k := j + 1 - m)
              (fun i _ _ ↦ htC_mem i (by omega))
            rw [Nat.add_sub_cancel' (by omega : m ≤ j + 1),
              ico_add_one_eq_icc] at hp
            exact hp
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      rw [div_eq_mul_inv]
      exact DInt.add_mem (DInt.mul_mem
        (DInt.mul_mem (hpows w.a (by omega)) hinv1b_mem) hsC) hrem
  have hdB_mem : ∀ m < K, (dBList.getD m (DInt.ofNat 0)).Mem (dBounded w h m) := fun m hm ↦ by
    have hget : dBList.getD m (DInt.ofNat 0) =
        dBoundedItem w.a w.b w.c w.d pows h bInfIv inv1b invDenTB tCList m := by
      simp [dBList, List.getD_eq_getElem?_getD, hm]
    rw [hget]
    dsimp only [dBoundedItem]
    rw [dBounded_def]
    split_ifs with hhm
    · rw [show (bInf w * (rho w) ^ (w.a + w.b * m + w.d)) /
          ((1 - (rho w) ^ w.b) *
            (1 - (rho w) ^ (w.b + w.c) -
              (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w))) ^ 2) =
          bInf w * (rho w) ^ (w.a + w.b * m + w.d) * (1 - (rho w) ^ w.b)⁻¹ *
            (1 - (rho w) ^ (w.b + w.c) -
              (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹ *
            (1 - (rho w) ^ (w.b + w.c) -
              (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹
        by rw [div_eq_mul_inv, mul_inv, sq, mul_inv]; ring]
      exact DInt.mul_mem (DInt.mul_mem (DInt.mul_mem
        (DInt.mul_mem hbInf_mem (hpows _ (by
          have h1 : w.b * m ≤ w.b * max h (max H M) :=
            Nat.mul_le_mul_left w.b (by omega : m ≤ max h (max H M))
          have h2 : w.b * max h (max H M) ≤ (w.b + w.c) * max h (max H M) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          omega))) hinv1b_mem) hdenTB_mem) hdenTB_mem
    · have hm_lt : m < h := Nat.lt_of_not_ge hhm
      let tC := fun i ↦ tCList.getD i (DInt.ofNat 0)
      let tDiv := fun i ↦ (bInfIv.mul rd).mul (tC i)
      have htDiv : ∀ i < h, (tDiv i).Mem (tildeD w h i / tildeC w h i) := fun i hi ↦ by
        have heq : tildeD w h i / tildeC w h i = bInf w * (rho w) ^ w.d * tildeC w h i := by
          rw [tildeD_def, tildeC_def]
          have hne : 1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)) ≠ 0 :=
            (denomBounded_rho_pos w h i).ne'
          field_simp [hne]
        rw [heq]
        exact DInt.mul_mem (DInt.mul_mem hbInf_mem hrd) (htC_mem i hi)
      have hpAll : (prodIcoLen m (h - m) tC).Mem (∏ i ∈ Finset.Ico m h, tildeC w h i) := by
        have h1 := prodIcoLen_mem (m := m) (k := h - m) (fun i _ _ ↦ htC_mem i (by omega))
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      have hsAll : (sumIcoLen m (h - m) tC).Mem (∑ i ∈ Finset.Ico m h, tildeC w h i) := by
        have h1 := sumIcoLen_mem (m := m) (k := h - m) (fun i _ _ ↦ htC_mem i (by omega))
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      have hrem : (((((bInfIv.mul (pows (w.a + w.b * h + w.c * (h - m) + w.d))).mul
          inv1b).mul invDenTB).mul (prodIcoLen m (h - m) tC)).mul
          ((sumIcoLen m (h - m) tC).add invDenTB)).Mem (remDBounded w h m) := by
        rw [remDBounded_def,
          show (bInf w * (rho w) ^ (w.a + w.b * h + w.c * (h - m) + w.d)) /
              ((1 - (rho w) ^ w.b) *
                (1 - (rho w) ^ (w.b + w.c) -
                  (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) *
              (∏ i ∈ Finset.Ico m h, tildeC w h i) *
              ((∑ i ∈ Finset.Ico m h, tildeC w h i) +
                (1 - (rho w) ^ (w.b + w.c) -
                  (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹) =
            bInf w * (rho w) ^ (w.a + w.b * h + w.c * (h - m) + w.d) *
              (1 - (rho w) ^ w.b)⁻¹ *
              (1 - (rho w) ^ (w.b + w.c) -
                (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹ *
              (∏ i ∈ Finset.Ico m h, tildeC w h i) *
              ((∑ i ∈ Finset.Ico m h, tildeC w h i) +
                (1 - (rho w) ^ (w.b + w.c) -
                  (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹)
          by rw [div_eq_mul_inv, mul_inv]; ring]
        exact DInt.mul_mem (DInt.mul_mem (DInt.mul_mem (DInt.mul_mem
          (DInt.mul_mem hbInf_mem (hpows _ (by
            have h1 : (w.b + w.c) * h ≤ (w.b + w.c) * max h (max H M) :=
              Nat.mul_le_mul_left (w.b + w.c) (le_max_left h (max H M))
            have h2 : w.b * h + w.c * (h - m) ≤ (w.b + w.c) * h := by
              rw [add_mul]; gcongr; exact Nat.sub_le h m
            omega))) hinv1b_mem) hdenTB_mem) hpAll) (DInt.add_mem hsAll hdenTB_mem)
      have hsD : (sumIcoLen m (h - m) fun j ↦ (pows (w.b * j + w.c * (j - m))).mul
          ((sumIcoLen m (j + 1 - m) tDiv).mul (prodIcoLen m (j + 1 - m) tC))).Mem
          (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ((∑ i ∈ Finset.Icc m j, tildeD w h i / tildeC w h i) *
              ∏ k ∈ Finset.Icc m j, tildeC w h k)) := by
        have h1 := sumIcoLen_mem (m := m) (k := h - m)
          (f := fun j ↦ (pows (w.b * j + w.c * (j - m))).mul
            ((sumIcoLen m (j + 1 - m) tDiv).mul (prodIcoLen m (j + 1 - m) tC)))
          (g := fun j ↦ (rho w) ^ (w.b * j + w.c * (j - m)) *
            ((∑ i ∈ Finset.Icc m j, tildeD w h i / tildeC w h i) *
              ∏ k ∈ Finset.Icc m j, tildeC w h k))
          fun j _ hj2 ↦ by
            refine DInt.mul_mem (hpows _ (by
              have h1 : (w.b + w.c) * h ≤ (w.b + w.c) * max h (max H M) :=
                Nat.mul_le_mul_left (w.b + w.c) (le_max_left h (max H M))
              have h2 : w.b * j + w.c * (j - m) ≤ (w.b + w.c) * h := by
                rw [add_mul]; gcongr <;> omega
              omega)) (DInt.mul_mem ?_ ?_)
            · have hs := sumIcoLen_mem (m := m) (k := j + 1 - m)
                (fun i _ _ ↦ htDiv i (by omega))
              rw [Nat.add_sub_cancel' (by omega : m ≤ j + 1),
                ico_add_one_eq_icc] at hs
              exact hs
            · have hp := prodIcoLen_mem (m := m) (k := j + 1 - m)
                (fun i _ _ ↦ htC_mem i (by omega))
              rw [Nat.add_sub_cancel' (by omega : m ≤ j + 1),
                ico_add_one_eq_icc] at hp
              exact hp
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      rw [div_eq_mul_inv]
      exact DInt.add_mem (DInt.mul_mem
        (DInt.mul_mem (hpows w.a (by omega)) hinv1b_mem) hsD) hrem
  obtain ⟨dCList, hdCList, heval⟩ := bind_eq_some heval
  obtain ⟨_, hdC_spec⟩ := optRangeList_spec hdCList
  have hdC_mem : ∀ i < H, (dCList.getD i (DInt.ofNat 0)).Mem (dotC w h i) := fun i hi ↦ by
    obtain ⟨x, hx, hget⟩ := hdC_spec i hi
    have hcB_i := hcB_mem i (by omega)
    have hden_mem := DInt.sub_mem h1_mem
      (DInt.mul_mem hrd (DInt.sub_mem (DInt.mul_mem h2_mem haInf_mem) hcB_i))
    rw [hget, dotC_def]
    exact (optInv_mem hx hden_mem).2
  let denTL := (one.sub (pows (w.b + w.c))).sub (two.mul (rd.mul aInfIv))
  obtain ⟨invDenTL, hinvDenTL, heval⟩ := bind_eq_some heval
  have hdenTL_mem : invDenTL.Mem (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)⁻¹ := by
    have h2_mem' : (two.mul (rd.mul aInfIv)).Mem (2 * (rho w) ^ w.d * aInf w) := by
      rw [mul_assoc]
      exact DInt.mul_mem h2_mem (DInt.mul_mem hrd haInf_mem)
    exact (optInv_mem hinvDenTL (DInt.sub_mem
      (DInt.sub_mem h1_mem (hpows (w.b + w.c) (by omega))) h2_mem')).2
  let cULList := (List.range (M + 1)).map
    (cUpperLowerItem w.a w.b w.c pows H inv1b invDenTL dCList)
  let dULList := (List.range (M + 1)).map
    (dUpperLowerItem w.a w.b w.c w.d pows H bInfIv inv1b invDenTL dBList dCList)
  have hcUL_mem : ∀ m ≤ M,
      (cULList.getD m (DInt.ofNat 0)).Mem (cUpperLower w h H m) := fun m hm ↦ by
    have hm1 : m < M + 1 := Nat.lt_succ_of_le hm
    have hget : cULList.getD m (DInt.ofNat 0) =
        cUpperLowerItem w.a w.b w.c pows H inv1b invDenTL dCList m := by
      simp [cULList, List.getD_eq_getElem?_getD, hm1]
    rw [hget]
    dsimp only [cUpperLowerItem]
    rw [cUpperLower_def]
    split_ifs with hHm
    · rw [show (rho w) ^ (w.a + w.b * m) /
          ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) =
          (rho w) ^ (w.a + w.b * m) * (1 - (rho w) ^ w.b)⁻¹ *
            (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)⁻¹
        by rw [div_eq_mul_inv, mul_inv]; ring]
      exact DInt.mul_mem (DInt.mul_mem (hpows _ (by
        have h1 : w.b * m ≤ w.b * max h (max H M) :=
          Nat.mul_le_mul_left w.b (by omega : m ≤ max h (max H M))
        have h2 : w.b * max h (max H M) ≤ (w.b + w.c) * max h (max H M) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        omega)) hinv1b_mem) hdenTL_mem
    · have hm_lt : m < H := Nat.lt_of_not_ge hHm
      let dC := fun i ↦ dCList.getD i (DInt.ofNat 0)
      have hpAll : (prodIcoLen m (H - m) dC).Mem (∏ i ∈ Finset.Ico m H, dotC w h i) := by
        have h1 := prodIcoLen_mem (m := m) (k := H - m) (fun i _ _ ↦ hdC_mem i (by omega))
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      have hrem : (((pows (w.a + w.b * H + w.c * (H - m))).mul inv1b).mul invDenTL |>.mul
          (prodIcoLen m (H - m) dC)).Mem (remCUpperLower w h H m) := by
        rw [remCUpperLower_def,
          show (rho w) ^ (w.a + w.b * H + w.c * (H - m)) /
              ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
              ∏ i ∈ Finset.Ico m H, dotC w h i =
            (rho w) ^ (w.a + w.b * H + w.c * (H - m)) * (1 - (rho w) ^ w.b)⁻¹ *
              (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)⁻¹ *
              ∏ i ∈ Finset.Ico m H, dotC w h i
          by rw [div_eq_mul_inv, mul_inv]; ring]
        exact DInt.mul_mem (DInt.mul_mem (DInt.mul_mem (hpows _ (by
          have h1 : (w.b + w.c) * H ≤ (w.b + w.c) * max h (max H M) :=
            Nat.mul_le_mul_left (w.b + w.c)
              ((le_max_left H M).trans (le_max_right h (max H M)))
          have h2 : w.b * H + w.c * (H - m) ≤ (w.b + w.c) * H := by
            rw [add_mul]; gcongr; exact Nat.sub_le H m
          omega)) hinv1b_mem) hdenTL_mem) hpAll
      have hsC : (sumIcoLen m (H - m) fun j ↦ (pows (w.b * j + w.c * (j - m))).mul
          (prodIcoLen m (j + 1 - m) dC)).Mem
          (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, dotC w h i) := by
        have h1 := sumIcoLen_mem (m := m) (k := H - m)
          (f := fun j ↦ (pows (w.b * j + w.c * (j - m))).mul (prodIcoLen m (j + 1 - m) dC))
          (g := fun j ↦ (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, dotC w h i)
          fun j _ hj2 ↦ by
            refine DInt.mul_mem (hpows _ (by
              have h1 : (w.b + w.c) * H ≤ (w.b + w.c) * max h (max H M) :=
                Nat.mul_le_mul_left (w.b + w.c)
                  ((le_max_left H M).trans (le_max_right h (max H M)))
              have h2 : w.b * j + w.c * (j - m) ≤ (w.b + w.c) * H := by
                rw [add_mul]; gcongr <;> omega
              omega)) ?_
            have hp := prodIcoLen_mem (m := m) (k := j + 1 - m)
              (fun i _ _ ↦ hdC_mem i (by omega))
            rw [Nat.add_sub_cancel' (by omega : m ≤ j + 1),
              ico_add_one_eq_icc] at hp
            exact hp
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      rw [div_eq_mul_inv]
      exact DInt.add_mem (DInt.mul_mem
        (DInt.mul_mem (hpows w.a (by omega)) hinv1b_mem) hsC) hrem
  have hdUL_mem : ∀ m ≤ M,
      (dULList.getD m (DInt.ofNat 0)).Mem (dUpperLower w h H m) := fun m hm ↦ by
    have hm1 : m < M + 1 := Nat.lt_succ_of_le hm
    have hget : dULList.getD m (DInt.ofNat 0) =
        dUpperLowerItem w.a w.b w.c w.d pows H bInfIv inv1b invDenTL dBList dCList m := by
      simp [dULList, List.getD_eq_getElem?_getD, hm1]
    rw [hget]
    dsimp only [dUpperLowerItem]
    rw [dUpperLower_def]
    split_ifs with hHm
    · rw [show 2 * bInf w * (rho w) ^ (w.a + w.b * m + w.d) /
          ((1 - (rho w) ^ w.b) *
            (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w) ^ 2) =
          2 * bInf w * (rho w) ^ (w.a + w.b * m + w.d) * (1 - (rho w) ^ w.b)⁻¹ *
            (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)⁻¹ *
            (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)⁻¹
        by rw [div_eq_mul_inv, mul_inv, sq, mul_inv]; ring]
      exact DInt.mul_mem (DInt.mul_mem (DInt.mul_mem (DInt.mul_mem
        (DInt.mul_mem h2_mem hbInf_mem) (hpows _ (by
          have h1 : w.b * m ≤ w.b * max h (max H M) :=
            Nat.mul_le_mul_left w.b (by omega : m ≤ max h (max H M))
          have h2 : w.b * max h (max H M) ≤ (w.b + w.c) * max h (max H M) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          omega))) hinv1b_mem) hdenTL_mem) hdenTL_mem
    · have hm_lt : m < H := Nat.lt_of_not_ge hHm
      let dC := fun i ↦ dCList.getD i (DInt.ofNat 0)
      let dB := fun i ↦ dBList.getD i (DInt.ofNat 0)
      let dDiv := fun i ↦ ((pows w.d).mul ((two.mul bInfIv).sub (dB i))).mul (dC i)
      have hdDiv : ∀ i < H, (dDiv i).Mem (dotD w h i / dotC w h i) := fun i hi ↦ by
        have heq : dotD w h i / dotC w h i =
            (rho w) ^ w.d * (2 * bInf w - dBounded w h i) * dotC w h i := by
          rw [dotD_def, dotC_def]
          have hne : 1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i) ≠ 0 :=
            (denomUpperLower_rho_pos w h i).ne'
          field_simp [hne]
        rw [heq]
        exact DInt.mul_mem (DInt.mul_mem hrd (DInt.sub_mem
          (DInt.mul_mem h2_mem hbInf_mem) (hdB_mem i (by omega)))) (hdC_mem i hi)
      have hpAll : (prodIcoLen m (H - m) dC).Mem (∏ i ∈ Finset.Ico m H, dotC w h i) := by
        have h1 := prodIcoLen_mem (m := m) (k := H - m) (fun i _ _ ↦ hdC_mem i (by omega))
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      have hsum_rem : (sumIcoLen m (H - m) fun i ↦
          ((two.mul bInfIv).sub (dB i)).mul (dC i)).Mem
          (∑ i ∈ Finset.Ico m H, (2 * bInf w - dBounded w h i) * dotC w h i) := by
        have h1 := sumIcoLen_mem (m := m) (k := H - m)
          (f := fun i ↦ ((two.mul bInfIv).sub (dB i)).mul (dC i))
          (g := fun i ↦ (2 * bInf w - dBounded w h i) * dotC w h i)
          fun i _ _ ↦ DInt.mul_mem (DInt.sub_mem
            (DInt.mul_mem h2_mem hbInf_mem) (hdB_mem i (by omega))) (hdC_mem i (by omega))
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      have hrem : (((((pows (w.a + w.b * H + w.c * (H - m) + w.d)).mul inv1b).mul
          invDenTL).mul (prodIcoLen m (H - m) dC)).mul
          (((two.mul bInfIv).mul invDenTL).add (sumIcoLen m (H - m)
            fun i ↦ ((two.mul bInfIv).sub (dB i)).mul (dC i)))).Mem
          (remDUpperLower w h H m) := by
        rw [remDUpperLower_def,
          show (rho w) ^ (w.a + w.b * H + w.c * (H - m) + w.d) /
              ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
              (∏ i ∈ Finset.Ico m H, dotC w h i) *
              (2 * bInf w / (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w) +
                ∑ i ∈ Finset.Ico m H, (2 * bInf w - dBounded w h i) * dotC w h i) =
            (rho w) ^ (w.a + w.b * H + w.c * (H - m) + w.d) * (1 - (rho w) ^ w.b)⁻¹ *
              (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)⁻¹ *
              (∏ i ∈ Finset.Ico m H, dotC w h i) *
              (2 * bInf w * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)⁻¹ +
                ∑ i ∈ Finset.Ico m H, (2 * bInf w - dBounded w h i) * dotC w h i)
          by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv (2 * bInf w)]; ring]
        exact DInt.mul_mem (DInt.mul_mem (DInt.mul_mem (DInt.mul_mem (hpows _ (by
          have h1 : (w.b + w.c) * H ≤ (w.b + w.c) * max h (max H M) :=
            Nat.mul_le_mul_left (w.b + w.c)
              ((le_max_left H M).trans (le_max_right h (max H M)))
          have h2 : w.b * H + w.c * (H - m) ≤ (w.b + w.c) * H := by
            rw [add_mul]; gcongr; exact Nat.sub_le H m
          omega)) hinv1b_mem) hdenTL_mem) hpAll)
          (DInt.add_mem (DInt.mul_mem (DInt.mul_mem h2_mem hbInf_mem) hdenTL_mem) hsum_rem)
      have hsD : (sumIcoLen m (H - m) fun j ↦ (pows (w.b * j + w.c * (j - m))).mul
          ((sumIcoLen m (j + 1 - m) dDiv).mul (prodIcoLen m (j + 1 - m) dC))).Mem
          (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ((∑ i ∈ Finset.Icc m j, dotD w h i / dotC w h i) *
              ∏ k ∈ Finset.Icc m j, dotC w h k)) := by
        have h1 := sumIcoLen_mem (m := m) (k := H - m)
          (f := fun j ↦ (pows (w.b * j + w.c * (j - m))).mul
            ((sumIcoLen m (j + 1 - m) dDiv).mul (prodIcoLen m (j + 1 - m) dC)))
          (g := fun j ↦ (rho w) ^ (w.b * j + w.c * (j - m)) *
            ((∑ i ∈ Finset.Icc m j, dotD w h i / dotC w h i) *
              ∏ k ∈ Finset.Icc m j, dotC w h k))
          fun j _ hj2 ↦ by
            refine DInt.mul_mem (hpows _ (by
              have h1 : (w.b + w.c) * H ≤ (w.b + w.c) * max h (max H M) :=
                Nat.mul_le_mul_left (w.b + w.c)
                  ((le_max_left H M).trans (le_max_right h (max H M)))
              have h2 : w.b * j + w.c * (j - m) ≤ (w.b + w.c) * H := by
                rw [add_mul]; gcongr <;> omega
              omega)) (DInt.mul_mem ?_ ?_)
            · have hs := sumIcoLen_mem (m := m) (k := j + 1 - m)
                (fun i _ _ ↦ hdDiv i (by omega))
              rw [Nat.add_sub_cancel' (by omega : m ≤ j + 1),
                ico_add_one_eq_icc] at hs
              exact hs
            · have hp := prodIcoLen_mem (m := m) (k := j + 1 - m)
                (fun i _ _ ↦ hdC_mem i (by omega))
              rw [Nat.add_sub_cancel' (by omega : m ≤ j + 1),
                ico_add_one_eq_icc] at hp
              exact hp
        rw [Nat.add_sub_cancel' hm_lt.le] at h1
        exact h1
      rw [div_eq_mul_inv]
      exact DInt.add_mem (DInt.mul_mem
        (DInt.mul_mem (hpows w.a (by omega)) hinv1b_mem) hsD) hrem
  obtain ⟨pU, himpU, heval⟩ := bind_eq_some heval
  obtain ⟨hcIU, hdIU⟩ := impRun_spec w M pows hpows_le_M
    (cImpUpper w h M) (dImpUpper w h M)
    (fun m hm ↦ cImpUpper_lt w h hm) (fun m hm ↦ dImpUpper_lt w h hm)
    (by rw [cImpUpper_ge w h (le_refl M)]; exact DInt.sub_mem haInf_mem (hcB_mem M (by omega)))
    (by rw [dImpUpper_ge w h (le_refl M)]; exact DInt.sub_mem hbInf_mem (hdB_mem M (by omega)))
    M (le_refl M) pU himpU
  rw [Nat.sub_self] at hcIU hdIU
  obtain ⟨pL, himpL, heval⟩ := bind_eq_some heval
  obtain ⟨hcIL, hdIL⟩ := impRun_spec w M pows hpows_le_M
    (cImpLower w h H M) (dImpLower w h H M)
    (fun m hm ↦ cImpLower_lt w h H hm) (fun m hm ↦ dImpLower_lt w h H hm)
    (by rw [cImpLower_ge w h H (le_refl M)]
        exact DInt.sub_mem haInf_mem (hcUL_mem M (le_refl M)))
    (by rw [dImpLower_ge w h H (le_refl M)]
        exact DInt.sub_mem hbInf_mem (hdUL_mem M (le_refl M)))
    M (le_refl M) pL himpL
  rw [Nat.sub_self] at hcIL hdIL
  obtain ⟨sqPi, hsqPi, heval⟩ := bind_eq_some heval
  have htwoSqPi : (two.mul sqPi).Mem (2 * Real.sqrt Real.pi) :=
    DInt.mul_mem h2_mem (fastOptSqrt_mem hsqPi hpi).2
  obtain ⟨cImpBarIv, hcBar, heval⟩ := bind_eq_some heval
  obtain ⟨cImpUnderIv, hcUnd, heval⟩ := bind_eq_some heval
  obtain ⟨cUpper0Iv, hcU0, heval⟩ := bind_eq_some heval
  obtain ⟨cUnder0Iv, hcL0, heval⟩ := bind_eq_some heval
  have hres : res = {
      aInf := aInfIv
      bInf := bInfIv
      cB := cBList
      dB := dBList
      cUL := cULList
      dUL := dULList
      cImpU := pU.1
      dImpU := pU.2
      cImpBar := cImpBarIv
      cImpL := pL.1
      dImpL := pL.2
      cImpUnder := cImpUnderIv
      cUpper0 := cUpper0Iv
      cUnder0 := cUnder0Iv } := by
    dsimp only [cBList, dBList, cULList, dULList, K, nPows, powsList, pows]
    exact Option.some.inj heval.symm
  rw [hres]
  refine ⟨haInf_mem, hbInf_mem, fun m hm ↦ ?_, hcIU, hdIU, ?_, hcIL, hdIL, ?_, ?_, ?_⟩
  · exact ⟨hcB_mem m (by omega), hdB_mem m (by omega), hcUL_mem m hm, hdUL_mem m hm⟩
  · rw [cImpBar_eq]
    exact (optDiv_mem hcBar (DInt.neg_mem hdIU) htwoSqPi).2
  · rw [cImpUnder_eq]
    exact (optDiv_mem hcUnd (DInt.neg_mem hdIL) htwoSqPi).2
  · rw [cUpper_eq]
    exact (optDiv_mem hcU0 (DInt.sub_mem (hdB_mem 0 (by omega)) hbInf_mem) htwoSqPi).2
  · rw [cUnder_eq]
    exact (optDiv_mem hcL0 (DInt.sub_mem (hdUL_mem 0 (Nat.zero_le M)) hbInf_mem) htwoSqPi).2

end Papers.arxiv_1509_06139
