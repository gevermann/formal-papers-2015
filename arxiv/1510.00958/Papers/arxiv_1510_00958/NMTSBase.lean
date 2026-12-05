module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshar Varma, "Existence of k-ary Trees:
   Subtree Sizes, Heights and Depths", arXiv:1510.00958, https://arxiv.org/abs/1510.00958.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_00958.StrongNP
public import Papers.arxiv_1510_00958.ThreeDM
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
import Papers.arxiv_1510_00958.TreeNP

/-!
# Numerical Matching with Target Sums (`NMTS`): Definition, `NP` Membership, and Gadget Setup

This module defines the Numerical Matching with Target Sums (`NMTS`) problem of Theorem 3.1
(`arXiv:1510.00958`), proves `NMTS ∈ NP encNMTS`, and establishes the 6-digit base-`R` packing and
forward soundness of the `ThreeDM → NMTS` cycle-absorber reduction. The converse soundness and
Theorem 3.1 (`NMTS_stronglyNPComplete`) are completed in `NMTS.lean`.

## Main definitions

* `NMTSInstance`, `encNMTS`, `maxValNMTS`, `NMTS`: the `NMTS` problem and its binary encoding.
* `pack6`, `threeDMToNMTSCore`, `threeDMToNMTS`: the cycle-absorber reduction from `ThreeDM`.

## Main results

* `NMTS_mem_NP`: `NMTS ∈ NP encNMTS`.
* `threeDMToNMTSCore_forward`: forward soundness of the cycle-absorber gadget.
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Turing.MultiTapeTM

/-! ### `NMTS` definition, encoding, and membership in `NP` -/

/-- An instance of Numerical Matching with Target Sums (`NMTS`, Theorem 3.1). -/
@[ext]
structure NMTSInstance where
  /-- Size values of the first `m`-element set `X`. -/
  xs : List ℕ
  /-- Size values of the second `m`-element set `Y`. -/
  ys : List ℕ
  /-- Target sums `B = (b₁, ..., bₘ)`. -/
  targets : List ℕ
  deriving DecidableEq, Inhabited, Repr

/-- Underlying tuple encoding of `NMTSInstance` using binary natural numbers. -/
abbrev encNMTSTuple : (List ℕ × (List ℕ × List ℕ)) ↪ List Bool :=
  encPair encNatList (encPair encNatList encNatList)

/-- Canonical binary encoding of `NMTSInstance`. -/
@[expose] def encNMTS : NMTSInstance ↪ List Bool :=
  ⟨fun I => encNMTSTuple (I.xs, (I.ys, I.targets)), fun a b h => by
    have hp := encNMTSTuple.injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    rfl⟩

/-- Exact bit-length formula for `encNMTS`. -/
theorem length_encNMTS (I : NMTSInstance) :
    (encNMTS I).length = 2 * (encNatList I.xs).length + 1 +
      (2 * (encNatList I.ys).length + 1 + (encNatList I.targets).length) := by
  change (encPair encNatList (encPair encNatList encNatList) (I.xs, (I.ys, I.targets))).length = _
  rw [length_encPair, length_encPair]

/-- Projection `NMTSInstance.xs` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nmts_xs :
    ComputableInPolyTime NMTSInstance.xs encNMTS encNatList := by
  have h1 : ComputableInPolyTime (fun I : NMTSInstance => (I.xs, (I.ys, I.targets)))
      encNMTS encNMTSTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encNatList (encPair encNatList encNatList)).comp h1

/-- Projection `NMTSInstance.ys` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nmts_ys :
    ComputableInPolyTime NMTSInstance.ys encNMTS encNatList := by
  have h1 : ComputableInPolyTime (fun I : NMTSInstance => (I.xs, (I.ys, I.targets)))
      encNMTS encNMTSTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact ((ComputableInPolyTime.fst encNatList encNatList).comp
    (ComputableInPolyTime.snd encNatList (encPair encNatList encNatList))).comp h1

/-- Projection `NMTSInstance.targets` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nmts_targets :
    ComputableInPolyTime NMTSInstance.targets encNMTS encNatList := by
  have h1 : ComputableInPolyTime (fun I : NMTSInstance => (I.xs, (I.ys, I.targets)))
      encNMTS encNMTSTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact ((ComputableInPolyTime.snd encNatList encNatList).comp
    (ComputableInPolyTime.snd encNatList (encPair encNatList encNatList))).comp h1

/-- Constructor `NMTSInstance.mk` from a nested pair is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nmts_mk :
    ComputableInPolyTime (fun p : List ℕ × (List ℕ × List ℕ) => NMTSInstance.mk p.1 p.2.1 p.2.2)
      encNMTSTuple encNMTS :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Maximum integer parameter `Max(I)` of an `NMTS` instance. -/
@[expose] def maxValNMTS (I : NMTSInstance) : ℕ :=
  max (max (listMax I.xs) (listMax I.ys)) (listMax I.targets)

/-- Maximum-of-three-lists formula for `maxValNMTS`. -/
theorem maxValNMTS_eq_max (I : NMTSInstance) :
    maxValNMTS I = max (max (listMax I.xs) (listMax I.ys)) (listMax I.targets) := rfl

/-- `maxValNMTS` is computable in polynomial time (binary output). -/
@[fun_prop]
theorem computableInPolyTime_maxValNMTS :
    ComputableInPolyTime maxValNMTS encNMTS encNat := by
  unfold maxValNMTS
  have hx : ComputableInPolyTime (fun I : NMTSInstance => listMax I.xs) encNMTS encNat :=
    computableInPolyTime_listMax.comp computableInPolyTime_nmts_xs
  have hy : ComputableInPolyTime (fun I : NMTSInstance => listMax I.ys) encNMTS encNat :=
    computableInPolyTime_listMax.comp computableInPolyTime_nmts_ys
  have ht : ComputableInPolyTime (fun I : NMTSInstance => listMax I.targets) encNMTS encNat :=
    computableInPolyTime_listMax.comp computableInPolyTime_nmts_targets
  have hxy : ComputableInPolyTime (fun I : NMTSInstance => max (listMax I.xs) (listMax I.ys))
      encNMTS encNat := by
    have hlt := ComputableInPolyTime.binary_lt' hx hy
    have hite := ComputableInPolyTime.ite' hlt hy hx
    have heq : (fun I : NMTSInstance => if decide (listMax I.xs < listMax I.ys) then
        listMax I.ys else listMax I.xs) =
      (fun I : NMTSInstance => max (listMax I.xs) (listMax I.ys)) := by
      funext I
      by_cases h : listMax I.xs < listMax I.ys
      · simp [h, max_eq_right (le_of_lt h)]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
    rwa [← heq]
  have hlt2 := ComputableInPolyTime.binary_lt' hxy ht
  have hite2 := ComputableInPolyTime.ite' hlt2 ht hxy
  have heq2 : (fun I : NMTSInstance => if decide (max (listMax I.xs) (listMax I.ys) <
      listMax I.targets) then listMax I.targets else max (listMax I.xs) (listMax I.ys)) =
    (fun I : NMTSInstance => max (max (listMax I.xs) (listMax I.ys)) (listMax I.targets)) := by
    funext I
    by_cases h : max (listMax I.xs) (listMax I.ys) < listMax I.targets
    · simp [h, max_eq_right (le_of_lt h)]
    · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  rwa [← heq2]

/-- Numerical Matching with Target Sums (`NMTS`, Theorem 3.1). -/
@[expose] def NMTS : Set NMTSInstance :=
  {I | I.xs.length = I.targets.length ∧
    I.ys.length = I.targets.length ∧
    (∀ x ∈ I.xs, 0 < x) ∧
    (∀ y ∈ I.ys, 0 < y) ∧
    (∀ b ∈ I.targets, 0 < b) ∧
    ∃ xs' ys' : List ℕ, xs'.Perm I.xs ∧ ys'.Perm I.ys ∧ List.zipWith (· + ·) xs' ys' = I.targets}

/-- Permutation invariance of `encList` word length. -/
theorem length_encList_perm {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  rw [length_encList, length_encList]
  exact (h.map _).sum_eq

/-- Polynomial-time verifier for `NMTS`. -/
private def nmtsVerifier (p : NMTSInstance × (List ℕ × List ℕ)) : Bool :=
  let I := p.1
  let xs' := p.2.1
  let ys' := p.2.2
  (I.xs.length == I.targets.length) &&
  (I.ys.length == I.targets.length) &&
  (I.xs.all fun x => decide (0 < x)) &&
  (I.ys.all fun y => decide (0 < y)) &&
  (I.targets.all fun b => decide (0 < b)) &&
  checkPerm xs' I.xs &&
  checkPerm ys' I.ys &&
  (List.range I.targets.length).all fun i =>
    xs'.getD i 0 + ys'.getD i 0 == I.targets.getD i 0

private theorem nmtsVerifier_eq_true_iff (I : NMTSInstance) (w : List ℕ × List ℕ) :
    nmtsVerifier (I, w) = true ↔
      I.xs.length = I.targets.length ∧ I.ys.length = I.targets.length ∧
      (∀ x ∈ I.xs, 0 < x) ∧ (∀ y ∈ I.ys, 0 < y) ∧ (∀ b ∈ I.targets, 0 < b) ∧
      w.1.Perm I.xs ∧ w.2.Perm I.ys ∧ List.zipWith (· + ·) w.1 w.2 = I.targets := by
  unfold nmtsVerifier
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    checkPerm_eq_true_iff, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hlx, hly⟩, hpx⟩, hpy⟩, hpt⟩, hpmx⟩, hpmy⟩, hsum⟩
    refine ⟨hlx, hly, hpx, hpy, hpt, hpmx, hpmy, ?_⟩
    have hl1 : w.1.length = I.targets.length := hpmx.length_eq.trans hlx
    have hl2 : w.2.length = I.targets.length := hpmy.length_eq.trans hly
    apply List.ext_getElem
    · simp [hl1, hl2]
    · intro i hi _
      have hi' : i < I.targets.length := by simpa [hl1, hl2] using hi
      have hsi := hsum i hi'
      simp only [List.getElem_zipWith]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i < w.1.length),
        List.getElem?_eq_getElem (by omega : i < w.2.length),
        List.getElem?_eq_getElem hi'] at hsi
      exact hsi
  · rintro ⟨hlx, hly, hpx, hpy, hpt, hpmx, hpmy, hzip⟩
    refine ⟨⟨⟨⟨⟨⟨⟨hlx, hly⟩, hpx⟩, hpy⟩, hpt⟩, hpmx⟩, hpmy⟩, fun i hi => ?_⟩
    have hl1 : w.1.length = I.targets.length := hpmx.length_eq.trans hlx
    have hl2 : w.2.length = I.targets.length := hpmy.length_eq.trans hly
    have hget := congrArg (fun l : List ℕ => l.getD i 0) hzip
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < w.1.length),
      List.getElem?_eq_getElem (by omega : i < w.2.length),
      List.getElem?_eq_getElem hi]
    have hzip_get : (List.zipWith (· + ·) w.1 w.2)[i]? = some (w.1[i] + w.2[i]) := by
      rw [List.getElem?_eq_getElem (by simp [hl1, hl2, hi]), List.getElem_zipWith]
    rw [List.getD_eq_getElem?_getD, hzip_get, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi] at hget
    exact hget

/-- `NMTS` belongs to `NP` under the canonical binary encoding `encNMTS`. -/
theorem NMTS_mem_NP : NMTS ∈ NP encNMTS := by
  let q : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  refine mem_NP_of_check (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list Decoder.nat))
    (p := q) (check := nmtsVerifier) ?_ ?_ ?_
  · unfold nmtsVerifier
    have h1 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) => p.1.xs.length == p.1.targets.length)
        (encPair encNMTS (encPair encNatList encNatList)) encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) => p.1.ys.length == p.1.targets.length)
        (encPair encNMTS (encPair encNatList encNatList)) encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
    have h3 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) => p.1.xs.all fun x => decide (0 < x))
        (encPair encNMTS (encPair encNatList encNatList)) encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop)
        (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    have h4 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) => p.1.ys.all fun y => decide (0 < y))
        (encPair encNMTS (encPair encNatList encNatList)) encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop)
        (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    have h5 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) => p.1.targets.all fun b => decide (0 < b))
        (encPair encNMTS (encPair encNatList encNatList)) encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop)
        (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    have h6 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) => checkPerm p.2.1 p.1.xs)
        (encPair encNMTS (encPair encNatList encNatList)) encBool := by
      have hp : ComputableInPolyTime
          (fun p : NMTSInstance × (List ℕ × List ℕ) => (p.2.1, p.1.xs))
          (encPair encNMTS (encPair encNatList encNatList))
          (encPair (encList encNat) (encList encNat)) := by
        change ComputableInPolyTime _ _ (encPair encNatList encNatList)
        fun_prop
      exact (computableInPolyTime_checkPerm encNat).comp hp
    have h7 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) => checkPerm p.2.2 p.1.ys)
        (encPair encNMTS (encPair encNatList encNatList)) encBool := by
      have hp : ComputableInPolyTime
          (fun p : NMTSInstance × (List ℕ × List ℕ) => (p.2.2, p.1.ys))
          (encPair encNMTS (encPair encNatList encNatList))
          (encPair (encList encNat) (encList encNat)) := by
        change ComputableInPolyTime _ _ (encPair encNatList encNatList)
        fun_prop
      exact (computableInPolyTime_checkPerm encNat).comp hp
    have h8 : ComputableInPolyTime
        (fun p : NMTSInstance × (List ℕ × List ℕ) =>
          (List.range p.1.targets.length).all fun i =>
            p.2.1.getD i 0 + p.2.2.getD i 0 == p.1.targets.getD i 0)
        (encPair encNMTS (encPair encNatList encNatList)) encBool := by
      have hr : ComputableInPolyTime
          (fun p : NMTSInstance × (List ℕ × List ℕ) => List.range p.1.targets.length)
          (encPair encNMTS (encPair encNatList encNatList)) (encList encUnary) := by fun_prop
      refine ComputableInPolyTime.allWithInput hr ?_
      have hg1 : ComputableInPolyTime
          (fun q : (NMTSInstance × (List ℕ × List ℕ)) × ℕ => q.1.2.1.getD q.2 0)
          (encPair (encPair encNMTS (encPair encNatList encNatList)) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
      have hg2 : ComputableInPolyTime
          (fun q : (NMTSInstance × (List ℕ × List ℕ)) × ℕ => q.1.2.2.getD q.2 0)
          (encPair (encPair encNMTS (encPair encNatList encNatList)) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
      have hg3 : ComputableInPolyTime
          (fun q : (NMTSInstance × (List ℕ × List ℕ)) × ℕ => q.1.1.targets.getD q.2 0)
          (encPair (encPair encNMTS (encPair encNatList encNatList)) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
      exact ComputableInPolyTime.beq (ComputableInPolyTime.binary_add' hg1 hg2) hg3
    have ha := ComputableInPolyTime.bool_and.comp (h1.prod h2)
    have hb := ComputableInPolyTime.bool_and.comp (ha.prod h3)
    have hc := ComputableInPolyTime.bool_and.comp (hb.prod h4)
    have hd := ComputableInPolyTime.bool_and.comp (hc.prod h5)
    have he := ComputableInPolyTime.bool_and.comp (hd.prod h6)
    have hf := ComputableInPolyTime.bool_and.comp (he.prod h7)
    exact ComputableInPolyTime.bool_and.comp (hf.prod h8)
  · intro I w hw
    obtain ⟨hlx, hly, hpx, hpy, hpt, hpmx, hpmy, hzip⟩ :=
      (nmtsVerifier_eq_true_iff I w).mp hw
    exact ⟨hlx, hly, hpx, hpy, hpt, w.1, w.2, hpmx, hpmy, hzip⟩
  · rintro I ⟨hlx, hly, hpx, hpy, hpt, xs', ys', hpmx, hpmy, hzip⟩
    refine ⟨(xs', ys'), (nmtsVerifier_eq_true_iff I (xs', ys')).mpr
      ⟨hlx, hly, hpx, hpy, hpt, hpmx, hpmy, hzip⟩, ?_⟩
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_encPair, length_encNMTS]
    have hxlen : (encNatList xs').length = (encNatList I.xs).length :=
      length_encList_perm encNat hpmx
    have hylen : (encNatList ys').length = (encNatList I.ys).length :=
      length_encList_perm encNat hpmy
    rw [hxlen, hylen]
    omega

/-! ### 6-digit base-`R` packing and cycle-absorber definitions -/

/-- Pack six base-`R` digits `(role, typ, tid, tsq, eid, bit)` from most to least significant. -/
@[expose] def pack6 (R role typ tid tsq eid bit : ℕ) : ℕ :=
  bit + R * (eid + R * (tsq + R * (tid + R * (typ + R * role))))

/-- Horner-form arithmetic formula for `pack6`. -/
theorem pack6_eq_horner (R role typ tid tsq eid bit : ℕ) :
    pack6 R role typ tid tsq eid bit =
      bit + R * (eid + R * (tsq + R * (tid + R * (typ + R * role)))) := rfl

/-- Base-`R` single-digit uniqueness. -/
theorem pack6_digit_eq {R d₁ d₂ q₁ q₂ : ℕ} (h1 : d₁ < R) (h2 : d₂ < R)
    (heq : d₁ + R * q₁ = d₂ + R * q₂) : d₁ = d₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : R * q₁ + R ≤ R * q₂ := by nlinarith
      omega
    · have : R * q₂ + R ≤ R * q₁ := by nlinarith
      omega
  subst hq
  exact ⟨by omega, rfl⟩

/-- Digitwise addition identity for `pack6`. -/
theorem pack6_add (R a₅ a₄ a₃ a₂ a₁ a₀ c₅ c₄ c₃ c₂ c₁ c₀ : ℕ) :
    pack6 R a₅ a₄ a₃ a₂ a₁ a₀ + pack6 R c₅ c₄ c₃ c₂ c₁ c₀ =
      pack6 R (a₅ + c₅) (a₄ + c₄) (a₃ + c₃) (a₂ + c₂) (a₁ + c₁) (a₀ + c₀) := by
  unfold pack6; ring

/-- No-carry digitwise equality for sums of `pack6` values. -/
theorem pack6_add_eq {R a₅ a₄ a₃ a₂ a₁ a₀ c₅ c₄ c₃ c₂ c₁ c₀ b₅ b₄ b₃ b₂ b₁ b₀ : ℕ}
    (ha₀ : a₀ + c₀ < R) (ha₁ : a₁ + c₁ < R) (ha₂ : a₂ + c₂ < R)
    (ha₃ : a₃ + c₃ < R) (ha₄ : a₄ + c₄ < R)
    (hb₀ : b₀ < R) (hb₁ : b₁ < R) (hb₂ : b₂ < R) (hb₃ : b₃ < R) (hb₄ : b₄ < R)
    (heq : pack6 R a₅ a₄ a₃ a₂ a₁ a₀ + pack6 R c₅ c₄ c₃ c₂ c₁ c₀ =
      pack6 R b₅ b₄ b₃ b₂ b₁ b₀) :
    a₅ + c₅ = b₅ ∧ a₄ + c₄ = b₄ ∧ a₃ + c₃ = b₃ ∧
      a₂ + c₂ = b₂ ∧ a₁ + c₁ = b₁ ∧ a₀ + c₀ = b₀ := by
  have hpack : pack6 R a₅ a₄ a₃ a₂ a₁ a₀ + pack6 R c₅ c₄ c₃ c₂ c₁ c₀ =
      pack6 R (a₅ + c₅) (a₄ + c₄) (a₃ + c₃) (a₂ + c₂) (a₁ + c₁) (a₀ + c₀) := by
    unfold pack6; ring
  rw [hpack] at heq
  unfold pack6 at heq
  obtain ⟨e₀, q₀⟩ := pack6_digit_eq ha₀ hb₀ heq
  obtain ⟨e₁, q₁⟩ := pack6_digit_eq ha₁ hb₁ q₀
  obtain ⟨e₂, q₂⟩ := pack6_digit_eq ha₂ hb₂ q₁
  obtain ⟨e₃, q₃⟩ := pack6_digit_eq ha₃ hb₃ q₂
  obtain ⟨e₄, e₅⟩ := pack6_digit_eq ha₄ hb₄ q₃
  exact ⟨e₅, e₄, e₃, e₂, e₁, e₀⟩

/-- Injectivity of `pack6` on in-range base-`R` digits. -/
theorem pack6_inj {R a₅ a₄ a₃ a₂ a₁ a₀ b₅ b₄ b₃ b₂ b₁ b₀ : ℕ}
    (ha₀ : a₀ < R) (ha₁ : a₁ < R) (ha₂ : a₂ < R) (ha₃ : a₃ < R) (ha₄ : a₄ < R)
    (hb₀ : b₀ < R) (hb₁ : b₁ < R) (hb₂ : b₂ < R) (hb₃ : b₃ < R) (hb₄ : b₄ < R)
    (heq : pack6 R a₅ a₄ a₃ a₂ a₁ a₀ = pack6 R b₅ b₄ b₃ b₂ b₁ b₀) :
    a₅ = b₅ ∧ a₄ = b₄ ∧ a₃ = b₃ ∧ a₂ = b₂ ∧ a₁ = b₁ ∧ a₀ = b₀ := by
  unfold pack6 at heq
  obtain ⟨e₀, q₀⟩ := pack6_digit_eq ha₀ hb₀ heq
  obtain ⟨e₁, q₁⟩ := pack6_digit_eq ha₁ hb₁ q₀
  obtain ⟨e₂, q₂⟩ := pack6_digit_eq ha₂ hb₂ q₁
  obtain ⟨e₃, q₃⟩ := pack6_digit_eq ha₃ hb₃ q₂
  obtain ⟨e₄, e₅⟩ := pack6_digit_eq ha₄ hb₄ q₃
  exact ⟨e₅, e₄, e₃, e₂, e₁, e₀⟩

/-- Positivity of `pack6` when `1 ≤ typ`. -/
theorem pack6_pos_of_typ {R role typ tid tsq eid bit : ℕ}
    (hR : 1 ≤ R) (ht : 1 ≤ typ) : 0 < pack6 R role typ tid tsq eid bit := by
  unfold pack6
  have h1 : 1 ≤ typ + R * role := by omega
  have h2 : 1 ≤ tid + R * (typ + R * role) := by nlinarith
  have h3 : 1 ≤ tsq + R * (tid + R * (typ + R * role)) := by nlinarith
  have h4 : 1 ≤ eid + R * (tsq + R * (tid + R * (typ + R * role))) := by nlinarith
  nlinarith

/-- Positivity of `pack6` when `1 ≤ role`. -/
theorem pack6_pos_of_role {R role typ tid tsq eid bit : ℕ}
    (hR : 1 ≤ R) (hr : 1 ≤ role) : 0 < pack6 R role typ tid tsq eid bit := by
  unfold pack6
  have h1 : 1 ≤ typ + R * role := by nlinarith
  have h2 : 1 ≤ tid + R * (typ + R * role) := by nlinarith
  have h3 : 1 ≤ tsq + R * (tid + R * (typ + R * role)) := by nlinarith
  have h4 : 1 ≤ eid + R * (tsq + R * (tid + R * (typ + R * role))) := by nlinarith
  nlinarith

/-- Upper bound `pack6 R ... < 3 * R^5` when `role ≤ 2` and all lower digits are `< R`. -/
theorem pack6_lt_three_mul_pow {R role typ tid tsq eid bit : ℕ}
    (h5 : role ≤ 2) (h4 : typ < R) (h3 : tid < R) (h2 : tsq < R) (h1 : eid < R) (h0 : bit < R) :
    pack6 R role typ tid tsq eid bit < 3 * R ^ 5 := by
  unfold pack6
  have s1 : typ + R * role + 1 ≤ 3 * R := by nlinarith
  have s2 : tid + R * (typ + R * role) + 1 ≤ 3 * R ^ 2 := by nlinarith
  have s3 : tsq + R * (tid + R * (typ + R * role)) + 1 ≤ 3 * R ^ 3 := by nlinarith
  have s4 : eid + R * (tsq + R * (tid + R * (typ + R * role))) + 1 ≤ 3 * R ^ 4 := by nlinarith
  nlinarith

/-- Valid in-range triples of a `ThreeDMInstance`. -/
@[expose] def validTriples (I : ThreeDMInstance) : List (ℕ × (ℕ × ℕ)) :=
  I.triples.filter fun t => decide (t.1 < I.q) && decide (t.2.1 < I.q) && decide (t.2.2 < I.q)

/-- Filter formula for `validTriples`. -/
theorem validTriples_eq_filter (I : ThreeDMInstance) :
    validTriples I =
      (I.triples.filter fun t =>
        decide (t.1 < I.q) && decide (t.2.1 < I.q) && decide (t.2.2 < I.q)) := rfl

/-- Count of triples in `M` with first coordinate `w`. -/
@[expose] def countW (M : List (ℕ × (ℕ × ℕ))) (w : ℕ) : ℕ :=
  M.countP fun t => t.1 == w

/-- Count formula for `countW`. -/
theorem countW_eq_countP (M : List (ℕ × (ℕ × ℕ))) (w : ℕ) :
    countW M w = (M.countP fun t => t.1 == w) := rfl

/-- Count of triples in `M` with second coordinate `x`. -/
@[expose] def countX (M : List (ℕ × (ℕ × ℕ))) (x : ℕ) : ℕ :=
  M.countP fun t => t.2.1 == x

/-- Count formula for `countX`. -/
theorem countX_eq_countP (M : List (ℕ × (ℕ × ℕ))) (x : ℕ) :
    countX M x = (M.countP fun t => t.2.1 == x) := rfl

/-- Count of triples in `M` with third coordinate `y`. -/
@[expose] def countY (M : List (ℕ × (ℕ × ℕ))) (y : ℕ) : ℕ :=
  M.countP fun t => t.2.2 == y

/-- Count formula for `countY`. -/
theorem countY_eq_countP (M : List (ℕ × (ℕ × ℕ))) (y : ℕ) :
    countY M y = (M.countP fun t => t.2.2 == y) := rfl

/-- Check that every element of `[0, q)` occurs in each of the three coordinates of `M`. -/
@[expose] def allCoordsCovered (q : ℕ) (M : List (ℕ × (ℕ × ℕ))) : Bool :=
  (List.range q).all fun u =>
    decide (0 < countW M u) && decide (0 < countX M u) && decide (0 < countY M u)

/-- Explicit boolean formula for `allCoordsCovered`. -/
theorem allCoordsCovered_eq_all (q : ℕ) (M : List (ℕ × (ℕ × ℕ))) :
    allCoordsCovered q M =
      ((List.range q).all fun u =>
        decide (0 < countW M u) && decide (0 < countX M u) && decide (0 < countY M u)) := rfl

/-- Radix `R` for the 6-digit base-`R` packing. -/
@[expose] def nmtsRadix (q k : ℕ) : ℕ :=
  3 * k * k + 3 * k + 2 * q + 30

/-- Explicit polynomial formula for `nmtsRadix`. -/
theorem nmtsRadix_eq_poly (q k : ℕ) :
    nmtsRadix q k = 3 * k * k + 3 * k + 2 * q + 30 := rfl

/-- Core `NMTS` instance for a nonempty, coordinate-covered `3DM` instance `(q, M)`. -/
@[expose] def threeDMToNMTSCore (q : ℕ) (M : List (ℕ × (ℕ × ℕ))) : NMTSInstance :=
  let k := M.length
  let R := nmtsRadix q k
  let aW := (List.range q).flatMap fun w =>
    pack6 R 0 1 0 0 w 1 :: (List.range (countW M w - 1)).map fun _ => pack6 R 0 1 0 0 w 0
  let aX := (List.range q).flatMap fun x =>
    pack6 R 0 3 0 0 x 1 :: (List.range (countX M x - 1)).map fun _ => pack6 R 0 3 0 0 x 0
  let aY := (List.range q).flatMap fun y =>
    pack6 R 0 9 0 0 y 0 :: (List.range (countY M y - 1)).map fun _ => pack6 R 0 9 0 0 y 2
  let aAbs := (List.range k).flatMap fun r =>
    [pack6 R 1 2 r (r * r) q 2, pack6 R 1 6 r (r * r) q 1, pack6 R 1 18 r (r * r) q 2]
  let cConn := (List.range k).flatMap fun r =>
    let t := M.getD r default
    [pack6 R 2 1 (2 * r) (2 * r * r) (q - t.1) 2,
     pack6 R 2 3 (2 * r) (2 * r * r) (q - t.2.1) 2,
     pack6 R 2 9 (2 * r) (2 * r * r) (q - t.2.2) 2]
  let cSw := (List.range k).flatMap fun r =>
    [pack6 R 1 0 r (r * r) 0 0, pack6 R 1 0 r (r * r) 0 1, pack6 R 1 0 r (r * r) 0 2]
  let bTargets := (List.range k).flatMap fun r =>
    [pack6 R 2 2 (2 * r) (2 * r * r) q 2,
     pack6 R 2 2 (2 * r) (2 * r * r) q 3,
     pack6 R 2 6 (2 * r) (2 * r * r) q 2,
     pack6 R 2 6 (2 * r) (2 * r * r) q 3,
     pack6 R 2 18 (2 * r) (2 * r * r) q 4,
     pack6 R 2 18 (2 * r) (2 * r * r) q 2]
  ⟨aW ++ aX ++ aY ++ aAbs, cConn ++ cSw, bTargets⟩

/-- Field projection for `(threeDMToNMTSCore q M).xs`. -/
theorem threeDMToNMTSCore_xs (q : ℕ) (M : List (ℕ × (ℕ × ℕ))) :
    (threeDMToNMTSCore q M).xs =
      (let k := M.length
      let R := nmtsRadix q k
      let aW := (List.range q).flatMap fun w =>
        pack6 R 0 1 0 0 w 1 :: (List.range (countW M w - 1)).map fun _ => pack6 R 0 1 0 0 w 0
      let aX := (List.range q).flatMap fun x =>
        pack6 R 0 3 0 0 x 1 :: (List.range (countX M x - 1)).map fun _ => pack6 R 0 3 0 0 x 0
      let aY := (List.range q).flatMap fun y =>
        pack6 R 0 9 0 0 y 0 :: (List.range (countY M y - 1)).map fun _ => pack6 R 0 9 0 0 y 2
      let aAbs := (List.range k).flatMap fun r =>
        [pack6 R 1 2 r (r * r) q 2, pack6 R 1 6 r (r * r) q 1, pack6 R 1 18 r (r * r) q 2]
      aW ++ aX ++ aY ++ aAbs) := rfl

/-- Field projection for `(threeDMToNMTSCore q M).ys`. -/
theorem threeDMToNMTSCore_ys (q : ℕ) (M : List (ℕ × (ℕ × ℕ))) :
    (threeDMToNMTSCore q M).ys =
      (let k := M.length
      let R := nmtsRadix q k
      let cConn := (List.range k).flatMap fun r =>
        let t := M.getD r default
        [pack6 R 2 1 (2 * r) (2 * r * r) (q - t.1) 2,
         pack6 R 2 3 (2 * r) (2 * r * r) (q - t.2.1) 2,
         pack6 R 2 9 (2 * r) (2 * r * r) (q - t.2.2) 2]
      let cSw := (List.range k).flatMap fun r =>
        [pack6 R 1 0 r (r * r) 0 0, pack6 R 1 0 r (r * r) 0 1, pack6 R 1 0 r (r * r) 0 2]
      cConn ++ cSw) := rfl

/-- Field projection for `(threeDMToNMTSCore q M).targets`. -/
theorem threeDMToNMTSCore_targets (q : ℕ) (M : List (ℕ × (ℕ × ℕ))) :
    (threeDMToNMTSCore q M).targets =
      (let k := M.length
      let R := nmtsRadix q k
      (List.range k).flatMap fun r =>
        [pack6 R 2 2 (2 * r) (2 * r * r) q 2,
         pack6 R 2 2 (2 * r) (2 * r * r) q 3,
         pack6 R 2 6 (2 * r) (2 * r * r) q 2,
         pack6 R 2 6 (2 * r) (2 * r * r) q 3,
         pack6 R 2 18 (2 * r) (2 * r * r) q 4,
         pack6 R 2 18 (2 * r) (2 * r * r) q 2]) := rfl

/-- Reduction from `ThreeDM` to `NMTS`. -/
@[expose] def threeDMToNMTS (I : ThreeDMInstance) : NMTSInstance :=
  if I.q == 0 then
    ⟨[1], [1], [2]⟩
  else
    let M := validTriples I
    if allCoordsCovered I.q M then
      threeDMToNMTSCore I.q M
    else
      ⟨[1], [1], [1]⟩

/-- Branch equation for `threeDMToNMTS` when `I.q = 0`. -/
theorem threeDMToNMTS_of_q_zero {I : ThreeDMInstance} (h : I.q = 0) :
    threeDMToNMTS I = ⟨[1], [1], [2]⟩ := by
  simp [threeDMToNMTS, h]

/-- Branch equation for `threeDMToNMTS` when `I.q ≠ 0` and all coordinates are covered. -/
theorem threeDMToNMTS_of_covered {I : ThreeDMInstance} (hq : I.q ≠ 0)
    (hcov : allCoordsCovered I.q (validTriples I) = true) :
    threeDMToNMTS I = threeDMToNMTSCore I.q (validTriples I) := by
  have hqb : (I.q == 0) = false := beq_eq_false_iff_ne.mpr hq
  simp [threeDMToNMTS, hqb, hcov]

/-- Branch equation for `threeDMToNMTS` when `I.q ≠ 0` and some coordinate is uncovered. -/
theorem threeDMToNMTS_of_not_covered {I : ThreeDMInstance} (hq : I.q ≠ 0)
    (hcov : allCoordsCovered I.q (validTriples I) = false) :
    threeDMToNMTS I = ⟨[1], [1], [1]⟩ := by
  have hqb : (I.q == 0) = false := beq_eq_false_iff_ne.mpr hq
  simp [threeDMToNMTS, hqb, hcov]

/-- Explicit conditional equation for `threeDMToNMTS`. -/
theorem threeDMToNMTS_eq_ite (I : ThreeDMInstance) :
    threeDMToNMTS I =
      (if I.q == 0 then ⟨[1], [1], [2]⟩
      else if allCoordsCovered I.q (validTriples I) then
        threeDMToNMTSCore I.q (validTriples I)
      else ⟨[1], [1], [1]⟩) := rfl

/-! ### Reusable list and block helpers -/

/-- Sum of bucket counts over `List.range q` equals list length. -/
theorem sum_countP_range {α : Type*} (l : List α) (f : α → ℕ) (q : ℕ)
    (hlt : ∀ x ∈ l, f x < q) :
    ((List.range q).map fun u => l.countP fun x => f x == u).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : f a < q := hlt a List.mem_cons_self
    have hmap : (List.range q).map (fun u => (a :: t).countP fun x => f x == u) =
        (List.range q).map fun u =>
          (if f a = u then 1 else 0) + t.countP fun x => f x == u := by
      apply List.map_congr_left
      intro u _
      simp only [List.countP_cons, beq_iff_eq]
      split_ifs <;> omega
    rw [hmap, List.sum_map_add, ih fun x hx => hlt x (List.mem_cons_of_mem a hx)]
    have hone : ((List.range q).map fun u => if f a = u then 1 else 0).sum = 1 := by
      have hsw : (List.range q).map (fun u => if f a = u then 1 else 0) =
          (List.range q).map fun u => if u = f a then 1 else 0 :=
        List.map_congr_left fun u _ => by by_cases h : u = f a <;> simp [h, eq_comm]
      rw [hsw]
      have hcnt : ∀ (ls : List ℕ) (v : ℕ),
          (ls.map fun u => if u = v then 1 else 0).sum = ls.count v := by
        intro ls v
        induction ls with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, List.count_cons, ihx, beq_iff_eq]
          split_ifs <;> omega
      rw [hcnt, List.count_range]
      simp only [ha, ↓reduceIte]
    rw [hone, List.length_cons, Nat.add_comm]

/-- Coverage of `[0, q)` implies `q ≤ M.length`. -/
theorem q_le_length_of_covered {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    (hlt : ∀ t ∈ M, t.1 < q) (hcov : allCoordsCovered q M = true) : q ≤ M.length := by
  have hc : ∀ u < q, 0 < countW M u := by
    intro u hu
    have h := (List.all_eq_true.mp hcov) u (List.mem_range.mpr hu)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hsum := sum_countP_range M Prod.fst q hlt
  rw [← hsum]
  have hle : (List.range q).length ≤ ((List.range q).map fun u => countW M u).sum := by
    have haux : ∀ l : List ℕ, (∀ u ∈ l, 1 ≤ countW M u) → l.length ≤ (l.map (countW M)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ihx =>
        intro hall
        have h1 := hall x List.mem_cons_self
        have h2 := ihx fun y hy => hall y (List.mem_cons_of_mem x hy)
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact haux (List.range q) fun u hu => hc u (List.mem_range.mp hu)
  simpa only [List.length_range, countW] using hle

/-- Indexing into a constant-block-length `flatMap`. -/
theorem getD_flatMap_const_len {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (d : β) (hlen : ∀ x ∈ l, (f x).length = c) {r j : ℕ} (hr : r < l.length) (hj : j < c) :
    (l.flatMap f).getD (c * r + j) d = (f l[r]).getD j d := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    have hfa : (f a).length = c := hlen a List.mem_cons_self
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : j < (f a).length)]
    | succ r' =>
      have hr' : r' < t.length := by simp at hr; omega
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hfa]; nlinarith : (f a).length ≤ c * (r' + 1) + j)]
      have hsub : c * (r' + 1) + j - (f a).length = c * r' + j := by rw [hfa]; ring_nf; omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) hr'

/-- Length of a constant-block-length `flatMap`. -/
theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hlen : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = c * l.length := by
  rw [List.length_flatMap]
  have hmap : l.map (fun x => (f x).length) = List.replicate l.length c := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < l.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      exact hlen l[i] (List.getElem_mem hi')
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Count in a `flatMap` equals the sum of counts. -/
theorem count_flatMap_eq_sum {α β : Type*} [BEq β]
    (l : List α) (f : α → List β) (v : β) :
    (l.flatMap f).count v = (l.map fun x => (f x).count v).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]

/-- Sum of a function supported on at most one element of a `Nodup` list. -/
theorem sum_ite_eq_single {l : List ℕ} {a : ℕ} (hnd : l.Nodup)
    (f : ℕ → ℕ) (h0 : ∀ x ∈ l, x ≠ a → f x = 0) :
    (l.map f).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa
      have hrest : (xs.map f).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro k hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
        exact h0 y (List.mem_cons_of_mem x hy) (fun heq => hnd.1 (heq ▸ hy))
      rw [hrest, Nat.add_zero]
      simp
    · have hfx : f x = 0 := h0 x List.mem_cons_self hxa
      rw [hfx, Nat.zero_add, ih hnd.2 fun y hy hne => h0 y (List.mem_cons_of_mem x hy) hne]
      have hne' : ¬ a = x := Ne.symm hxa
      simp only [hne', false_or]

/-- Length and positivity invariants of `threeDMToNMTSCore`. -/
theorem threeDMToNMTSCore_lengths_pos {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    (hlt : ∀ t ∈ M, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hcov : allCoordsCovered q M = true) :
    let out := threeDMToNMTSCore q M
    out.xs.length = 6 * M.length ∧ out.ys.length = 6 * M.length ∧
      out.targets.length = 6 * M.length ∧
      (∀ x ∈ out.xs, 0 < x) ∧ (∀ y ∈ out.ys, 0 < y) ∧ (∀ b ∈ out.targets, 0 < b) := by
  dsimp only [threeDMToNMTSCore]
  have hR : 1 ≤ nmtsRadix q M.length := by unfold nmtsRadix; omega
  have hcov' : ∀ u < q, 0 < countW M u ∧ 0 < countX M u ∧ 0 < countY M u := by
    intro u hu
    have h := (List.all_eq_true.mp hcov) u (List.mem_range.mpr hu)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hlenW : ((List.range q).flatMap fun w =>
      pack6 (nmtsRadix q M.length) 0 1 0 0 w 1 ::
        (List.range (countW M w - 1)).map fun _ =>
          pack6 (nmtsRadix q M.length) 0 1 0 0 w 0).length = M.length := by
    rw [List.length_flatMap]
    have hmap : (List.range q).map (fun w =>
        (pack6 (nmtsRadix q M.length) 0 1 0 0 w 1 ::
          (List.range (countW M w - 1)).map fun _ =>
            pack6 (nmtsRadix q M.length) 0 1 0 0 w 0).length) =
      (List.range q).map (countW M) := by
      apply List.map_congr_left
      intro w hw
      have := (hcov' w (List.mem_range.mp hw)).1
      simp only [List.length_cons, List.length_map, List.length_range]
      omega
    rw [hmap]
    exact sum_countP_range M Prod.fst q fun t ht => (hlt t ht).1
  have hlenX : ((List.range q).flatMap fun x =>
      pack6 (nmtsRadix q M.length) 0 3 0 0 x 1 ::
        (List.range (countX M x - 1)).map fun _ =>
          pack6 (nmtsRadix q M.length) 0 3 0 0 x 0).length = M.length := by
    rw [List.length_flatMap]
    have hmap : (List.range q).map (fun x =>
        (pack6 (nmtsRadix q M.length) 0 3 0 0 x 1 ::
          (List.range (countX M x - 1)).map fun _ =>
            pack6 (nmtsRadix q M.length) 0 3 0 0 x 0).length) =
      (List.range q).map (countX M) := by
      apply List.map_congr_left
      intro x hx
      have := (hcov' x (List.mem_range.mp hx)).2.1
      simp only [List.length_cons, List.length_map, List.length_range]
      omega
    rw [hmap]
    exact sum_countP_range M (fun t => t.2.1) q fun t ht => (hlt t ht).2.1
  have hlenY : ((List.range q).flatMap fun y =>
      pack6 (nmtsRadix q M.length) 0 9 0 0 y 0 ::
        (List.range (countY M y - 1)).map fun _ =>
          pack6 (nmtsRadix q M.length) 0 9 0 0 y 2).length = M.length := by
    rw [List.length_flatMap]
    have hmap : (List.range q).map (fun y =>
        (pack6 (nmtsRadix q M.length) 0 9 0 0 y 0 ::
          (List.range (countY M y - 1)).map fun _ =>
            pack6 (nmtsRadix q M.length) 0 9 0 0 y 2).length) =
      (List.range q).map (countY M) := by
      apply List.map_congr_left
      intro y hy
      have := (hcov' y (List.mem_range.mp hy)).2.2
      simp only [List.length_cons, List.length_map, List.length_range]
      omega
    rw [hmap]
    exact sum_countP_range M (fun t => t.2.2) q fun t ht => (hlt t ht).2.2
  have hlenAbs : ((List.range M.length).flatMap fun r =>
      [pack6 (nmtsRadix q M.length) 1 2 r (r * r) q 2,
       pack6 (nmtsRadix q M.length) 1 6 r (r * r) q 1,
       pack6 (nmtsRadix q M.length) 1 18 r (r * r) q 2]).length = 3 * M.length := by
    rw [length_flatMap_const _ _ 3 (fun _ _ => rfl), List.length_range]
  have hlenConn : ((List.range M.length).flatMap fun r =>
      let t := M.getD r default
      [pack6 (nmtsRadix q M.length) 2 1 (2 * r) (2 * r * r) (q - t.1) 2,
       pack6 (nmtsRadix q M.length) 2 3 (2 * r) (2 * r * r) (q - t.2.1) 2,
       pack6 (nmtsRadix q M.length) 2 9 (2 * r) (2 * r * r) (q - t.2.2) 2]).length =
      3 * M.length := by
    rw [length_flatMap_const _ _ 3 (fun _ _ => rfl), List.length_range]
  have hlenSw : ((List.range M.length).flatMap fun r =>
      [pack6 (nmtsRadix q M.length) 1 0 r (r * r) 0 0,
       pack6 (nmtsRadix q M.length) 1 0 r (r * r) 0 1,
       pack6 (nmtsRadix q M.length) 1 0 r (r * r) 0 2]).length = 3 * M.length := by
    rw [length_flatMap_const _ _ 3 (fun _ _ => rfl), List.length_range]
  have hlenB : ((List.range M.length).flatMap fun r =>
      [pack6 (nmtsRadix q M.length) 2 2 (2 * r) (2 * r * r) q 2,
       pack6 (nmtsRadix q M.length) 2 2 (2 * r) (2 * r * r) q 3,
       pack6 (nmtsRadix q M.length) 2 6 (2 * r) (2 * r * r) q 2,
       pack6 (nmtsRadix q M.length) 2 6 (2 * r) (2 * r * r) q 3,
       pack6 (nmtsRadix q M.length) 2 18 (2 * r) (2 * r * r) q 4,
       pack6 (nmtsRadix q M.length) 2 18 (2 * r) (2 * r * r) q 2]).length = 6 * M.length := by
    rw [length_flatMap_const _ _ 6 (fun _ _ => rfl), List.length_range]
  refine ⟨by simp only [List.length_append, hlenW, hlenX, hlenY, hlenAbs]; omega,
    by simp only [List.length_append, hlenConn, hlenSw]; omega, hlenB, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hx
    rcases hx with (((⟨_, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) |
        ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl | rfl | rfl⟩) <;>
      exact pack6_pos_of_typ hR (by omega)
  · intro y hy
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨_, _, rfl | rfl | rfl⟩ | ⟨_, _, rfl | rfl | rfl⟩ <;>
      exact pack6_pos_of_role hR (by omega)
  · intro b hb
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      exact pack6_pos_of_role hR (by omega)

/-- Factored pool permutation lemma used for all three coordinate pools `W`, `X`, `Y`. -/
private theorem pool_perm_of_counts {R q k ty bIn bOut : ℕ}
    (hR : q < R ∧ ty < R ∧ bIn < R ∧ bOut < R ∧ bIn ≠ bOut)
    (coord : ℕ → ℕ) (inMatch : ℕ → Bool) (cnt : ℕ → ℕ)
    (hcoord_lt : ∀ r < k, coord r < q)
    (hcnt_tot : ∀ u < q, ((List.range k).filter fun r => coord r == u).length = cnt u)
    (hcnt_in : ∀ u < q, ((List.range k).filter fun r => inMatch r && (coord r == u)).length = 1) :
    ((List.range k).map fun r =>
        pack6 R 0 ty 0 0 (coord r) (if inMatch r then bIn else bOut)).Perm
      ((List.range q).flatMap fun u =>
        pack6 R 0 ty 0 0 u bIn :: (List.range (cnt u - 1)).map fun _ =>
          pack6 R 0 ty 0 0 u bOut) := by
  have hsplit : ∀ (l : List ℕ) (p : ℕ → Bool),
      (l.filter p).length + (l.filter fun r => !p r).length = l.length := by
    intro l p
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons]
      cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;> omega
  have hRpos : 0 < R := by omega
  rw [List.perm_iff_count]
  intro v
  rw [count_flatMap_eq_sum]
  by_cases hv : ∃ u < q, v = pack6 R 0 ty 0 0 u bIn ∨ v = pack6 R 0 ty 0 0 u bOut
  · obtain ⟨u, hu, rfl | rfl⟩ := hv
    · rw [sum_ite_eq_single (a := u) List.nodup_range]
      · simp only [List.mem_range.mpr hu, ↓reduceIte, List.count_cons_self]
        have hrest0 : ((List.range (cnt u - 1)).map fun _ =>
            pack6 R 0 ty 0 0 u bOut).count (pack6 R 0 ty 0 0 u bIn) = 0 := by
          rw [List.count_eq_zero]
          intro hm
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hm
          have hd := pack6_inj hR.2.2.2.1 (by omega) hRpos hRpos hR.2.1
            hR.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
          exact hR.2.2.2.2 hd.2.2.2.2.2.symm
        rw [hrest0, Nat.zero_add, List.count_eq_countP, List.countP_map,
          List.countP_eq_length_filter]
        have hfilt : (List.range k).filter
            (fun r => (pack6 R 0 ty 0 0 (coord r) (if inMatch r then bIn else bOut) ==
              pack6 R 0 ty 0 0 u bIn)) =
            (List.range k).filter fun r => inMatch r && (coord r == u) := by
          apply List.filter_congr
          intro r hr
          have hcr : coord r < q := hcoord_lt r (List.mem_range.mp hr)
          rw [Bool.eq_iff_iff]
          simp only [beq_iff_eq, Bool.and_eq_true]
          constructor
          · intro heq
            have hblt : (if inMatch r then bIn else bOut) < R := by split_ifs <;> omega
            have hd := pack6_inj hblt (by omega) hRpos hRpos hR.2.1
              hR.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
            have him : inMatch r = true := by
              cases h : inMatch r
              · simp only [h, Bool.false_eq_true, ↓reduceIte] at hd
                exact absurd hd.2.2.2.2.2.symm hR.2.2.2.2
              · rfl
            exact ⟨him, hd.2.2.2.2.1⟩
          · rintro ⟨him, hce⟩
            rw [him, hce]; rfl
        change ((List.range k).filter fun r =>
          (pack6 R 0 ty 0 0 (coord r) (if inMatch r then bIn else bOut) ==
            pack6 R 0 ty 0 0 u bIn)).length = 1
        rw [hfilt]
        exact hcnt_in u hu
      · intro u' hu' hne
        have hu'lt : u' < q := List.mem_range.mp hu'
        rw [List.count_eq_zero]
        intro hm
        rcases List.mem_cons.mp hm with heq | hmap
        · have hd := pack6_inj hR.2.2.1 (by omega) hRpos hRpos hR.2.1
            hR.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
          exact hne hd.2.2.2.2.1.symm
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hmap
          have hd := pack6_inj hR.2.2.2.1 (by omega) hRpos hRpos hR.2.1
            hR.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
          exact hR.2.2.2.2 hd.2.2.2.2.2.symm
    · rw [sum_ite_eq_single (a := u) List.nodup_range]
      · simp only [List.mem_range.mpr hu, ↓reduceIte]
        have hneq : (pack6 R 0 ty 0 0 u bIn == pack6 R 0 ty 0 0 u bOut) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hd := pack6_inj hR.2.2.1 (by omega) hRpos hRpos hR.2.1
            hR.2.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
          exact hR.2.2.2.2 hd.2.2.2.2.2
        simp only [List.count_cons, hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
          List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
        have hfr : ((List.range (cnt u - 1)).filter
            ((· == pack6 R 0 ty 0 0 u bOut) ∘ fun _ => pack6 R 0 ty 0 0 u bOut)).length =
            cnt u - 1 := by
          rw [List.filter_eq_self.mpr
                (fun _ _ => by simp only [Function.comp_def, beq_self_eq_true]),
            List.length_range]
        rw [hfr]
        have hfl : (List.range k).filter
            (fun r => (pack6 R 0 ty 0 0 (coord r) (if inMatch r then bIn else bOut) ==
              pack6 R 0 ty 0 0 u bOut)) =
            ((List.range k).filter fun r => coord r == u).filter fun r => !inMatch r := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro r hr
          have hcr : coord r < q := hcoord_lt r (List.mem_range.mp hr)
          rw [Bool.eq_iff_iff]
          simp only [beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · intro heq
            have hblt : (if inMatch r then bIn else bOut) < R := by split_ifs <;> omega
            have hd := pack6_inj hblt (by omega) hRpos hRpos hR.2.1
              hR.2.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
            have him : inMatch r = false := by
              cases h : inMatch r
              · rfl
              · simp only [h, ↓reduceIte] at hd
                exact absurd hd.2.2.2.2.2 hR.2.2.2.2
            exact ⟨him, hd.2.2.2.2.1⟩
          · rintro ⟨him, hce⟩
            rw [hce, him]; rfl
        have hsp := hsplit ((List.range k).filter fun r => coord r == u) inMatch
        have hin : (((List.range k).filter fun r => coord r == u).filter inMatch).length = 1 := by
          rw [List.filter_filter]
          simpa [Bool.and_comm] using hcnt_in u hu
        have htot := hcnt_tot u hu
        change ((List.range k).filter fun r =>
          (pack6 R 0 ty 0 0 (coord r) (if inMatch r then bIn else bOut) ==
            pack6 R 0 ty 0 0 u bOut)).length = cnt u - 1
        rw [hfl]
        omega
      · intro u' hu' hne
        have hu'lt : u' < q := List.mem_range.mp hu'
        rw [List.count_eq_zero]
        intro hm
        rcases List.mem_cons.mp hm with heq | hmap
        · have hd := pack6_inj hR.2.2.2.1 (by omega) hRpos hRpos hR.2.1
            hR.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
          exact hR.2.2.2.2 hd.2.2.2.2.2.symm
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hmap
          have hd := pack6_inj hR.2.2.2.1 (by omega) hRpos hRpos hR.2.1
            hR.2.2.2.1 (by omega) hRpos hRpos hR.2.1 heq
          exact hne hd.2.2.2.2.1
  · have hzero1 : ((List.range k).map fun r =>
        pack6 R 0 ty 0 0 (coord r) (if inMatch r then bIn else bOut)).count v = 0 := by
      rw [List.count_eq_zero]
      intro hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      have hcr := hcoord_lt r (List.mem_range.mp hr)
      cases h : inMatch r
      · exact hv ⟨coord r, hcr, Or.inr (by simp only [h, Bool.false_eq_true, ↓reduceIte])⟩
      · exact hv ⟨coord r, hcr, Or.inl (by simp only [h, ↓reduceIte])⟩
    have hzero2 : ((List.range q).map fun u =>
        (pack6 R 0 ty 0 0 u bIn :: (List.range (cnt u - 1)).map fun _ =>
          pack6 R 0 ty 0 0 u bOut).count v).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro c hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      rw [List.count_eq_zero]
      intro hm
      rcases List.mem_cons.mp hm with rfl | hmap
      · exact hv ⟨u, List.mem_range.mp hu, Or.inl rfl⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
        exact hv ⟨u, List.mem_range.mp hu, Or.inr rfl⟩
    rw [hzero1, hzero2]

private def xsBlockAux (R q : ℕ) (M : List (ℕ × (ℕ × ℕ))) (inMatch : ℕ → Bool) (r : ℕ) : List ℕ :=
  let t := M.getD r default
  if inMatch r then
    [pack6 R 1 2 r (r * r) q 2, pack6 R 0 1 0 0 t.1 1,
     pack6 R 1 6 r (r * r) q 1, pack6 R 0 3 0 0 t.2.1 1,
     pack6 R 1 18 r (r * r) q 2, pack6 R 0 9 0 0 t.2.2 0]
  else
    [pack6 R 0 1 0 0 t.1 0, pack6 R 1 2 r (r * r) q 2,
     pack6 R 0 3 0 0 t.2.1 0, pack6 R 1 6 r (r * r) q 1,
     pack6 R 0 9 0 0 t.2.2 2, pack6 R 1 18 r (r * r) q 2]

private def ysBlockAux (R q : ℕ) (M : List (ℕ × (ℕ × ℕ))) (inMatch : ℕ → Bool) (r : ℕ) : List ℕ :=
  let t := M.getD r default
  if inMatch r then
    [pack6 R 1 0 r (r * r) 0 0, pack6 R 2 1 (2 * r) (2 * r * r) (q - t.1) 2,
     pack6 R 1 0 r (r * r) 0 1, pack6 R 2 3 (2 * r) (2 * r * r) (q - t.2.1) 2,
     pack6 R 1 0 r (r * r) 0 2, pack6 R 2 9 (2 * r) (2 * r * r) (q - t.2.2) 2]
  else
    [pack6 R 2 1 (2 * r) (2 * r * r) (q - t.1) 2, pack6 R 1 0 r (r * r) 0 1,
     pack6 R 2 3 (2 * r) (2 * r * r) (q - t.2.1) 2, pack6 R 1 0 r (r * r) 0 2,
     pack6 R 2 9 (2 * r) (2 * r * r) (q - t.2.2) 2, pack6 R 1 0 r (r * r) 0 0]

private theorem zipWith_blocks_eq (R q : ℕ) (M : List (ℕ × (ℕ × ℕ))) (inMatch : ℕ → Bool)
    (r : ℕ) (ht : (M.getD r default).1 < q ∧ (M.getD r default).2.1 < q ∧
      (M.getD r default).2.2 < q) :
    List.zipWith (· + ·) (xsBlockAux R q M inMatch r) (ysBlockAux R q M inMatch r) =
      [pack6 R 2 2 (2 * r) (2 * r * r) q 2,
       pack6 R 2 2 (2 * r) (2 * r * r) q 3,
       pack6 R 2 6 (2 * r) (2 * r * r) q 2,
       pack6 R 2 6 (2 * r) (2 * r * r) q 3,
       pack6 R 2 18 (2 * r) (2 * r * r) q 4,
       pack6 R 2 18 (2 * r) (2 * r * r) q 2] := by
  dsimp only [xsBlockAux, ysBlockAux]
  have hw : (M.getD r default).1 + (q - (M.getD r default).1) = q := by omega
  have hx : (M.getD r default).2.1 + (q - (M.getD r default).2.1) = q := by omega
  have hy : (M.getD r default).2.2 + (q - (M.getD r default).2.2) = q := by omega
  cases inMatch r <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.cons.injEq, and_true] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [pack6_add]; (try simp only [hw, hx, hy]); unfold pack6; ring)

/-- Forward soundness: a `3DM` matching on `(q, M)` produces an `NMTS` solution for
`threeDMToNMTSCore q M`. -/
theorem threeDMToNMTSCore_forward {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    (hlt : ∀ t ∈ M, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hcov : allCoordsCovered q M = true)
    (S : List (ℕ × (ℕ × ℕ)))
    (hsub : ∀ t ∈ S, t ∈ M)
    (hW : (S.map Prod.fst).Perm (List.range q))
    (hX : (S.map fun t => t.2.1).Perm (List.range q))
    (hY : (S.map fun t => t.2.2).Perm (List.range q)) :
    threeDMToNMTSCore q M ∈ NMTS := by
  obtain ⟨hlx, hly, hltg, hpx, hpy, hpt⟩ := threeDMToNMTSCore_lengths_pos hlt hcov
  refine ⟨by omega, by omega, hpx, hpy, hpt, ?_⟩
  let R := nmtsRadix q M.length
  have hR_def : R = 3 * M.length * M.length + 3 * M.length + 2 * q + 30 := rfl
  let inMatch : ℕ → Bool := fun r =>
    decide (M.getD r default ∈ S ∧ M.idxOf (M.getD r default) = r)
  have hS_nodup : S.Nodup :=
    List.Nodup.of_map Prod.fst (hW.nodup_iff.mpr List.nodup_range)
  have hchosen_perm : (((List.range M.length).filter inMatch).map fun r =>
      M.getD r default).Perm S := by
    have hnd : (((List.range M.length).filter inMatch).map fun r => M.getD r default).Nodup := by
      rw [List.nodup_map_iff_inj_on (List.Nodup.filter _ List.nodup_range)]
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (decide_eq_true_eq.mp (List.mem_filter.mp hr₁).2).2
      have h2 := (decide_eq_true_eq.mp (List.mem_filter.mp hr₂).2).2
      rw [← h1, heq, h2]
    refine (List.perm_ext_iff_of_nodup hnd hS_nodup).mpr fun t => ?_
    constructor
    · intro ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      exact (decide_eq_true_eq.mp (List.mem_filter.mp hr).2).1
    · intro ht
      have htM : t ∈ M := hsub t ht
      set r := M.idxOf t
      have hrlt : r < M.length := List.idxOf_lt_length_of_mem htM
      have hget : M.getD r default = t := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlt]
        exact List.getElem_idxOf hrlt
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr hrlt,
        decide_eq_true ⟨hget ▸ ht, by rw [hget]⟩⟩, hget⟩
  have hcnt_in_proj : ∀ (proj : (ℕ × (ℕ × ℕ)) → ℕ),
      (S.map proj).Perm (List.range q) →
      ∀ u < q, ((List.range M.length).filter fun r =>
        inMatch r && (proj (M.getD r default) == u)).length = 1 := by
    intro proj hP u hu
    have h1 : (((List.range M.length).filter inMatch).map fun r =>
        proj (M.getD r default)).count u = 1 := by
      have hp := (hchosen_perm.map proj).trans hP
      rw [show (((List.range M.length).filter inMatch).map fun r => proj (M.getD r default)) =
          ((((List.range M.length).filter inMatch).map fun r => M.getD r default).map proj) by
        rw [List.map_map]; rfl]
      rw [hp.count_eq, List.count_range]
      simp only [hu, ↓reduceIte]
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      List.filter_filter] at h1
    simpa [Function.comp_def, Bool.and_comm] using h1
  have hrange_cnt : ∀ (f : (ℕ × (ℕ × ℕ)) → Bool),
      ((List.range M.length).filter fun r => f (M.getD r default)).length = M.countP f := by
    intro f
    rw [List.countP_eq_length_filter]
    have hmap : (List.range M.length).map (fun r => M.getD r default) = M := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < M.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    conv_rhs => rw [← hmap, List.filter_map, List.length_map]
    rfl
  refine ⟨(List.range M.length).flatMap (xsBlockAux R q M inMatch),
    (List.range M.length).flatMap (ysBlockAux R q M inMatch), ?_, ?_, ?_⟩
  · have hperm_step : ∀ l : List ℕ, (l.flatMap (xsBlockAux R q M inMatch)).Perm
        ((l.map fun r => pack6 R 0 1 0 0 (M.getD r default).1 (if inMatch r then 1 else 0)) ++
         (l.map fun r => pack6 R 0 3 0 0 (M.getD r default).2.1 (if inMatch r then 1 else 0)) ++
         (l.map fun r => pack6 R 0 9 0 0 (M.getD r default).2.2 (if inMatch r then 0 else 2)) ++
         (l.flatMap fun r =>
           [pack6 R 1 2 r (r * r) q 2, pack6 R 1 6 r (r * r) q 1,
            pack6 R 1 18 r (r * r) q 2])) := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.flatMap_cons, List.map_cons]
        have hblk : (xsBlockAux R q M inMatch r).Perm
            ([pack6 R 0 1 0 0 (M.getD r default).1 (if inMatch r then 1 else 0)] ++
             [pack6 R 0 3 0 0 (M.getD r default).2.1 (if inMatch r then 1 else 0)] ++
             [pack6 R 0 9 0 0 (M.getD r default).2.2 (if inMatch r then 0 else 2)] ++
             [pack6 R 1 2 r (r * r) q 2, pack6 R 1 6 r (r * r) q 1,
              pack6 R 1 18 r (r * r) q 2]) := by
          dsimp only [xsBlockAux]
          cases inMatch r <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.perm_iff_count, List.count_append,
              List.count_cons, List.count_nil] <;> intro v <;> omega
        refine (hblk.append ihr).trans ?_
        simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
        intro v; omega
    refine (hperm_step (List.range M.length)).trans ?_
    dsimp only [threeDMToNMTSCore]
    have hMlt : ∀ r < M.length, (M.getD r default).1 < q ∧ (M.getD r default).2.1 < q ∧
        (M.getD r default).2.2 < q := fun r hr => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      exact hlt M[r] (List.getElem_mem hr)
    refine List.Perm.append_right _ (List.Perm.append (List.Perm.append ?_ ?_) ?_)
    · exact pool_perm_of_counts (by omega) (fun r => (M.getD r default).1) inMatch (countW M)
        (fun r hr => (hMlt r hr).1) (fun u _ => hrange_cnt fun t => t.1 == u)
        (hcnt_in_proj Prod.fst hW)
    · exact pool_perm_of_counts (by omega) (fun r => (M.getD r default).2.1) inMatch (countX M)
        (fun r hr => (hMlt r hr).2.1) (fun u _ => hrange_cnt fun t => t.2.1 == u)
        (hcnt_in_proj (fun t => t.2.1) hX)
    · exact pool_perm_of_counts (by omega) (fun r => (M.getD r default).2.2) inMatch (countY M)
        (fun r hr => (hMlt r hr).2.2) (fun u _ => hrange_cnt fun t => t.2.2 == u)
        (hcnt_in_proj (fun t => t.2.2) hY)
  · dsimp only [threeDMToNMTSCore]
    have hgen : ∀ l : List ℕ, (l.flatMap (ysBlockAux R q M inMatch)).Perm
        ((l.flatMap fun r =>
          let t := M.getD r default
          [pack6 R 2 1 (2 * r) (2 * r * r) (q - t.1) 2,
           pack6 R 2 3 (2 * r) (2 * r * r) (q - t.2.1) 2,
           pack6 R 2 9 (2 * r) (2 * r * r) (q - t.2.2) 2]) ++
         (l.flatMap fun r =>
          [pack6 R 1 0 r (r * r) 0 0, pack6 R 1 0 r (r * r) 0 1,
           pack6 R 1 0 r (r * r) 0 2])) := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.flatMap_cons]
        have hblk : (ysBlockAux R q M inMatch r).Perm
            ([pack6 R 2 1 (2 * r) (2 * r * r) (q - (M.getD r default).1) 2,
              pack6 R 2 3 (2 * r) (2 * r * r) (q - (M.getD r default).2.1) 2,
              pack6 R 2 9 (2 * r) (2 * r * r) (q - (M.getD r default).2.2) 2] ++
             [pack6 R 1 0 r (r * r) 0 0, pack6 R 1 0 r (r * r) 0 1,
              pack6 R 1 0 r (r * r) 0 2]) := by
          dsimp only [ysBlockAux]
          cases inMatch r <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.perm_iff_count, List.count_append,
              List.count_cons, List.count_nil] <;> intro v <;> omega
        refine (hblk.append ihr).trans ?_
        simp only [List.perm_iff_count, List.count_append]
        intro v; omega
    exact hgen (List.range M.length)
  · dsimp only [threeDMToNMTSCore]
    have hzip_flat : ∀ l : List ℕ, (∀ r ∈ l, r < M.length) →
        List.zipWith (· + ·) (l.flatMap (xsBlockAux R q M inMatch))
          (l.flatMap (ysBlockAux R q M inMatch)) =
        l.flatMap fun r =>
          [pack6 R 2 2 (2 * r) (2 * r * r) q 2,
           pack6 R 2 2 (2 * r) (2 * r * r) q 3,
           pack6 R 2 6 (2 * r) (2 * r * r) q 2,
           pack6 R 2 6 (2 * r) (2 * r * r) q 3,
           pack6 R 2 18 (2 * r) (2 * r * r) q 4,
           pack6 R 2 18 (2 * r) (2 * r * r) q 2] := by
      intro l hl
      induction l with
      | nil => simp
      | cons r rs ihr =>
        have hr : r < M.length := hl r List.mem_cons_self
        have ht_lt : (M.getD r default).1 < q ∧ (M.getD r default).2.1 < q ∧
            (M.getD r default).2.2 < q := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
          exact hlt M[r] (List.getElem_mem hr)
        simp only [List.flatMap_cons]
        have hlen_eq : (xsBlockAux R q M inMatch r).length =
            (ysBlockAux R q M inMatch r).length := by
          unfold xsBlockAux ysBlockAux
          cases inMatch r <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        rw [List.zipWith_append hlen_eq, ihr fun x hx => hl x (List.mem_cons_of_mem r hx),
          zipWith_blocks_eq R q M inMatch r ht_lt]
    exact hzip_flat (List.range M.length) fun _ hr => List.mem_range.mp hr

end Papers.arxiv_1510_00958
