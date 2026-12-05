module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.MaxSATEval
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Tactic.Linarith

/-!
# Main Theorem (`mainthm`, Section 5.2) and Non-Vacuity Witnesses

This module completes the formalization of Jianer Chen and Chao Xu, *Dealing With 4-Variables by
Resolution: An Improved MaxSAT Algorithm* (`arXiv:1503.02920`), proving the headline complexity
theorem on multi-tape Turing machines unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Theorem `mainthm` (Main Theorem, Section 5.2)**: General parameterized unweighted MaxSAT
  (`Cslib.Complexity.MaxSATThreshold`) is decidable in time `O*(1.3248 ^ k)`
  (`(13248 / 10000 : ℝ) ^ k * (|enc| + 1) ^ e`).

It also provides concrete, non-degenerate joint non-vacuity witnesses for `IsSimplified`,
`IsIrreducible`, `IsSCReduced`, `Bounded4SetCover`, `SimplifiedMaxSAT`, and `MaxSATThreshold`.

## Main definitions

* `Papers.arxiv_1503_02920.maxSatRoot`: cleaned root node for `maxSatScheme`.
* `Papers.arxiv_1503_02920.maxSatEffK`, `Papers.arxiv_1503_02920.maxSatFuel`: capped effective
  parameter and polynomial-time binary fuel `10 * ((21705 ^ k) >>> (14 * k) + 1)`.

## Main results

* `Papers.arxiv_1503_02920.theorem_mainthm`: `O*((13248 / 10000) ^ k)` decision algorithm for
  `Cslib.Complexity.MaxSATThreshold`.
* `Papers.arxiv_1503_02920.witness_simplified_and_irreducible`: concrete 4-variable, 7-clause
  witness for `IsSimplified`, `IsIrreducible`, `SimplifiedMaxSAT`, and `MaxSATThreshold`.
* `Papers.arxiv_1503_02920.witness_reduced_setCover`: concrete 6-element, 6-set 3-uniform witness
  for `IsSCReduced` and `Bounded4SetCover`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoding-length bounds, root, binary fuel, and `theorem_mainthm` -/

private theorem length_encList_nat_le_mul {M : ℕ} {l : List ℕ}
    (hl : ∀ e ∈ l, (encNat e).length ≤ M) :
    (encList encNat l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a r ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hl a List.mem_cons_self
    have hr := ih fun e he => hl e (List.mem_cons_of_mem a he)
    have hmul : (r.length + 1) * (2 * M + 1) = r.length * (2 * M + 1) + (2 * M + 1) := by ring
    omega

private theorem length_encNatSetList_le_mul {M : ℕ} {ss : List (List ℕ)}
    (hs : ∀ A ∈ ss, (encList encNat A).length ≤ M) :
    (encNatSetList ss).length ≤ ss.length * (2 * M + 1) := by
  induction ss with
  | nil => simp [encNatSetList, encList_nil]
  | cons A R ih =>
    simp only [encNatSetList, encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hs A List.mem_cons_self
    have hr : (encList (encList encNat) R).length ≤ R.length * (2 * M + 1) :=
      ih fun B hB => hs B (List.mem_cons_of_mem A hB)
    have hmul : (R.length + 1) * (2 * M + 1) = R.length * (2 * M + 1) + (2 * M + 1) := by ring
    omega

private theorem maxSatInv_encoding_bounds (F₀ : CNF ℕ) (k₀ : ℕ) (hk₀ : k₀ ≤ F₀.length) :
    let B := 1000 * ((encCNF F₀).length + 1) ^ 3 + 50
    (∀ x, (maxSatInv F₀ k₀).node x →
      (encSum (encPair encCNF encNat) encSetSystem x).length ≤ B) ∧
    (∀ x f, (maxSatInv F₀ k₀).frame x f →
      (encPair (encSum (encPair encCNF encNat) encSetSystem)
        (encPair encNat (encOption encNat)) (x, f)).length ≤ B) ∧
    (∀ y, (maxSatInv F₀ k₀).value y → (encOption encNat y).length ≤ B) := by
  set L := (encCNF F₀).length
  have hF0_len : F₀.length ≤ L := length_le_length_encList (encClause encNat) F₀
  have hL1 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have hL_le : L ≤ (L + 1) ^ 3 := (Nat.le_succ L).trans (Nat.le_self_pow (by norm_num) _)
  have hL2_le : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hnat_le_L : ∀ n ≤ 2 * F₀.length + 2, (encNat n).length ≤ L + 4 := fun n hn => by
    have hlt : n < 2 ^ (L + 4) := by
      have h1 : L < 2 ^ L := Nat.lt_two_pow_self
      have h2 : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add]; ring
      omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hlt
  have hnode : ∀ x, (maxSatInv F₀ k₀).node x →
      (encSum (encPair encCNF encNat) encSetSystem x).length ≤ 60 * (L + 1) ^ 3 + 10 := by
    intro x hx
    cases x with
    | inl p =>
      rcases p with ⟨F, k⟩
      obtain ⟨hwf, hlen, hvars, hk⟩ := hx
      have hFlen : (encCNF F).length ≤ 25 * (L + 1) ^ 3 := length_encCNF_le_of_inv hwf hlen hvars
      have hklen : (encNat k).length ≤ L + 4 := hnat_le_L k (by omega)
      rw [length_encSum]; dsimp only [Sum.elim]
      rw [length_encPair]; dsimp only
      omega
    | inr S =>
      obtain ⟨hSnorm, hSg, hSs, hSmax⟩ := hx
      have he_len : ∀ e ∈ S.ground, (encNat e).length ≤ L + 4 := fun e he =>
        hnat_le_L e ((le_scMaxElem he).trans (by omega))
      have hgl : (encList encNat S.ground).length ≤ L * (2 * (L + 4) + 1) :=
        (length_encList_nat_le_mul he_len).trans (Nat.mul_le_mul_right _ (hSg.trans hF0_len))
      have hA_len : ∀ A ∈ S.sets, (encList encNat A).length ≤ 4 * (2 * (L + 4) + 1) :=
        fun A hA =>
          (length_encList_nat_le_mul fun e he => he_len e ((hSnorm.2 A hA).2.2 e he)).trans
            (Nat.mul_le_mul_right _ (hSnorm.2 A hA).2.1)
      have hsl : (encNatSetList S.sets).length ≤ L * (2 * (4 * (2 * (L + 4) + 1)) + 1) :=
        (length_encNatSetList_le_mul hA_len).trans (Nat.mul_le_mul_right _ (hSs.trans hF0_len))
      rw [length_encSum]; dsimp only [Sum.elim]
      rw [encSetSystem_apply, length_encPair]; dsimp only
      nlinarith
  refine ⟨fun x hx => (hnode x hx).trans (by omega), fun x f hf => ?_, fun y hy => ?_⟩
  · have hnx : (maxSatInv F₀ k₀).node x := by
      cases x with
      | inl p => exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
      | inr S => exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
    have hxl := hnode x hnx
    have hf1 : (encNat f.1).length ≤ 4 := by
      have hle8 : f.1 ≤ 8 := by
        cases x <;> [exact hf.2.2.2.2.1; exact hf.2.2.2.2.1.trans (by omega)]
      have hlt : f.1 < 2 ^ 4 := by omega
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hlt
    have hf2 : (encOption encNat f.2).length ≤ L + 5 := by
      cases h2 : f.2 with
      | none => simp [encOption_none]
      | some c =>
        simp only [encOption_some, List.length_cons]
        have hcle : c ≤ 2 * F₀.length + 2 := by
          cases x with
          | inl p => have := hf.2.2.2.2.2 c h2; omega
          | inr S => have := hf.2.2.2.2.2 c h2; omega
        have := hnat_le_L c hcle; omega
    rw [length_encPair, length_encPair]; dsimp only
    omega
  · cases y with
    | none => simp [encOption_none]
    | some c =>
      simp only [encOption_some, List.length_cons]
      have := hnat_le_L c (by have := hy c rfl; omega)
      omega

/-- Root node for `theorem_mainthm`: cleans `q.formula` and replaces trivial out-of-range targets
`q.target > (cleanCNF q.formula).length` with the empty formula and target `0`. -/
@[expose] def maxSatRoot (q : MaxSATQuery) : (CNF ℕ × ℕ) ⊕ SetSystem :=
  let F₀ := cleanCNF q.formula
  Sum.inl (if q.target ≤ F₀.length then (F₀, q.target) else ([], 0))

private theorem computableInPolyTime_maxSatRoot :
    ComputableInPolyTime maxSatRoot encMaxSATQuery
      (encSum (encPair encCNF encNat) encSetSystem) := by
  have hF : ComputableInPolyTime (fun q : MaxSATQuery => cleanCNF q.formula)
      encMaxSATQuery encCNF :=
    computableInPolyTime_cleanCNF.comp
      (encMaxSATQuery_formula_polyTime (id' (encIn := encMaxSATQuery)))
  have hk : ComputableInPolyTime (fun q : MaxSATQuery => q.target) encMaxSATQuery encNat :=
    encMaxSATQuery_target_polyTime (id' (encIn := encMaxSATQuery))
  have hlenB : ComputableInPolyTime (fun q : MaxSATQuery => (cleanCNF q.formula).length)
      encMaxSATQuery encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp hF)
  unfold maxSatRoot
  exact (sumInl (encPair encCNF encNat) encSetSystem).comp
    (ComputableInPolyTime.ite_decide (binary_le' hk hlenB) (hF.prod hk) (const ([], 0)))

/-- Effective parameter `k` capped at `(cleanCNF q.formula).length`, computable in unary. -/
@[expose] def maxSatEffK (q : MaxSATQuery) : ℕ :=
  if q.target ≤ (cleanCNF q.formula).length then q.target else 0

private theorem countP_range_lt_eq {m t : ℕ} (ht : t ≤ m) :
    (List.range (m + 1)).countP (fun j => decide (j < t)) = t := by
  rw [List.countP_eq_length_filter]
  have hfilt : (List.range (m + 1)).filter (fun j => decide (j < t)) = List.range t := by
    have hsplit : List.range (m + 1) = List.range t ++ (List.range (m + 1 - t)).map (· + t) := by
      have h1 : m + 1 = t + (m + 1 - t) := by omega
      conv_lhs => rw [h1, List.range_add]
      congr 1
      apply List.map_congr_left
      intro x _; omega
    rw [hsplit, List.filter_append]
    have hleft : (List.range t).filter (fun j => decide (j < t)) = List.range t :=
      List.filter_eq_self.mpr fun j hj => decide_eq_true (List.mem_range.mp hj)
    have hright :
        ((List.range (m + 1 - t)).map (· + t)).filter (fun j => decide (j < t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
      simp
    rw [hleft, hright, List.append_nil]
  rw [hfilt, List.length_range]

private theorem computableInPolyTime_maxSatEffK_unary :
    ComputableInPolyTime maxSatEffK encMaxSATQuery encUnary := by
  have hF : ComputableInPolyTime (fun q : MaxSATQuery => cleanCNF q.formula)
      encMaxSATQuery encCNF :=
    computableInPolyTime_cleanCNF.comp
      (encMaxSATQuery_formula_polyTime (id' (encIn := encMaxSATQuery)))
  have hk : ComputableInPolyTime (fun q : MaxSATQuery => q.target) encMaxSATQuery encNat :=
    encMaxSATQuery_target_polyTime (id' (encIn := encMaxSATQuery))
  have hlenU : ComputableInPolyTime (fun q : MaxSATQuery => (cleanCNF q.formula).length)
      encMaxSATQuery encUnary :=
    (length_list (encClause encNat)).comp hF
  have hlenB : ComputableInPolyTime (fun q : MaxSATQuery => (cleanCNF q.formula).length)
      encMaxSATQuery encNat :=
    unary_to_binary.comp hlenU
  have hrange : ComputableInPolyTime
      (fun q : MaxSATQuery => List.range ((cleanCNF q.formula).length + 1))
      encMaxSATQuery (encList encUnary) :=
    unary_range' (unary_add' hlenU (const 1))
  have hcnt : ComputableInPolyTime
      (fun q : MaxSATQuery =>
        (List.range ((cleanCNF q.formula).length + 1)).countP (fun j => decide (j < q.target)))
      encMaxSATQuery encUnary :=
    countPWithInput hrange
      (binary_lt' (unary_to_binary.comp (snd encMaxSATQuery encUnary))
        (hk.comp (fst encMaxSATQuery encUnary)))
  have h := ComputableInPolyTime.ite_decide (binary_le' hk hlenB) hcnt (const 0)
  refine h.of_enc_eq fun q => congrArg _ ?_
  unfold maxSatEffK
  split_ifs with hle
  · exact (countP_range_lt_eq hle).symm
  · rfl

/-- Exact polynomial-time binary fuel for `maxSatScheme`: `10 * ((21705 ^ k) >>> (14 * k) + 1)`. -/
@[expose] def maxSatFuel (q : MaxSATQuery) : ℕ :=
  let k := maxSatEffK q
  10 * ((21705 ^ k) >>> (14 * k) + 1)

private theorem computableInPolyTime_maxSatFuel :
    ComputableInPolyTime maxSatFuel encMaxSATQuery encNat := by
  unfold maxSatFuel
  have hkU := computableInPolyTime_maxSatEffK_unary
  have hpow := binary_pow' (const 21705) hkU
  have hsh := binary_shiftRight' hpow (unary_to_binary.comp (unary_mul' (const 14) hkU))
  exact binary_mul' (const 10) (binary_add' hsh (const 1))

private theorem maxSatFuel_ge (q : MaxSATQuery) :
    10 * mainBase ^ maxSatEffK q ≤ (maxSatFuel q : ℝ) := by
  set k := maxSatEffK q
  have hdiv : (21705 ^ k) >>> (14 * k) = 21705 ^ k / 2 ^ (14 * k) := Nat.shiftRight_eq_div_pow _ _
  have h16384 : (2 ^ (14 * k) : ℕ) = 16384 ^ k := by rw [pow_mul]; norm_num
  have hlt : 21705 ^ k < (21705 ^ k / 16384 ^ k + 1) * 16384 ^ k := by
    have hpos : 0 < 16384 ^ k := by positivity
    have := Nat.div_add_mod (21705 ^ k) (16384 ^ k)
    have := Nat.mod_lt (21705 ^ k) hpos
    nlinarith
  have hr : ((21705 ^ k : ℕ) : ℝ) <
      (((21705 ^ k / 16384 ^ k + 1 : ℕ) : ℝ)) * ((16384 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hposR : (0 : ℝ) < 16384 ^ k := by positivity
  have hbase : mainBase ^ k < ((21705 ^ k / 16384 ^ k + 1 : ℕ) : ℝ) := by
    rw [mainBase_eq_rat, div_pow, div_lt_iff₀ hposR]
    simpa [Nat.cast_pow] using hr
  have hfeq : maxSatFuel q = 10 * (21705 ^ k / 16384 ^ k + 1) := by
    change 10 * ((21705 ^ k) >>> (14 * k) + 1) = _
    rw [hdiv, h16384]
  rw [hfeq]
  push_cast at hbase ⊢
  linarith

private theorem maxSatFuel_le (q : MaxSATQuery) :
    (maxSatFuel q : ℝ) ≤ 20 * mainBase ^ maxSatEffK q := by
  set k := maxSatEffK q
  have hdiv : (21705 ^ k) >>> (14 * k) = 21705 ^ k / 2 ^ (14 * k) := Nat.shiftRight_eq_div_pow _ _
  have h16384 : (2 ^ (14 * k) : ℕ) = 16384 ^ k := by rw [pow_mul]; norm_num
  have hle : (21705 ^ k / 16384 ^ k) * 16384 ^ k ≤ 21705 ^ k :=
    Nat.div_mul_le_self (21705 ^ k) (16384 ^ k)
  have hr : ((21705 ^ k / 16384 ^ k : ℕ) : ℝ) * (16384 : ℝ) ^ k ≤ (21705 : ℝ) ^ k := by
    have : (((21705 ^ k / 16384 ^ k) * 16384 ^ k : ℕ) : ℝ) ≤ ((21705 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hle
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  have hposR : (0 : ℝ) < 16384 ^ k := by positivity
  have hq : ((21705 ^ k / 16384 ^ k : ℕ) : ℝ) ≤ mainBase ^ k := by
    rw [mainBase_eq_rat, div_pow, le_div_iff₀ hposR]
    exact hr
  have h1 : (1 : ℝ) ≤ mainBase ^ k := one_le_pow₀ one_lt_mainBase.le
  have hfeq : maxSatFuel q = 10 * (21705 ^ k / 16384 ^ k + 1) := by
    change 10 * ((21705 ^ k) >>> (14 * k) + 1) = _
    rw [hdiv, h16384]
  rw [hfeq]
  push_cast
  linarith

private theorem length_encNat_maxSatFuel_le (q : MaxSATQuery) :
    (encNat (maxSatFuel q)).length ≤ maxSatEffK q + 5 := by
  set k := maxSatEffK q
  have hdiv : (21705 ^ k) >>> (14 * k) = 21705 ^ k / 16384 ^ k := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
  have hle2 : 21705 ^ k / 16384 ^ k ≤ 2 ^ k := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity : 0 < 16384 ^ k)]
    have hpow : 21705 ^ k ≤ (2 * 16384) ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [mul_pow, Nat.mul_comm] at hpow
    omega
  have hfeq : maxSatFuel q = 10 * (21705 ^ k / 16384 ^ k + 1) := by
    change 10 * ((21705 ^ k) >>> (14 * k) + 1) = _
    rw [hdiv]
  have hlt : maxSatFuel q < 2 ^ (k + 5) := by
    rw [hfeq]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h2 : 2 ^ (k + 5) = 32 * 2 ^ k := by rw [pow_add]; ring
    omega
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr hlt

private theorem maxSatEffK_le_encLen (q : MaxSATQuery) :
    maxSatEffK q ≤ (encMaxSATQuery q).length := by
  have hclean : (cleanCNF q.formula).length ≤ (encCNF q.formula).length := by
    have h1 : (cleanCNF q.formula).length ≤ q.formula.length :=
      (List.length_filter_le _ _).trans (by simp [List.length_map])
    exact h1.trans (length_le_length_encList (encClause encNat) q.formula)
  have hqF : (encCNF q.formula).length ≤ (encMaxSATQuery q).length := by
    simp only [encMaxSATQuery_apply, encMaxSATQueryFields]
    exact length_le_encPair_left encCNF encNat (q.formula, q.target)
  unfold maxSatEffK
  split_ifs with hle
  · omega
  · exact Nat.zero_le _

/-- **Main Theorem (`mainthm`, Section 5.2)**: Parameterized unweighted MaxSAT
(`Cslib.Complexity.MaxSATThreshold`) is decidable in time `O*((13248 / 10000) ^ k)` on a
multi-tape Turing machine, unconditionally under standard Lean axioms. -/
theorem theorem_mainthm :
    ∃ e : ℕ, Cslib.Complexity.DecidableInTimeO MaxSATThreshold encMaxSATQuery
      (fun q => (13248 / 10000 : ℝ) ^ q.target * ((encMaxSATQuery q).length + 1) ^ e) := by
  let cfuel := NativeCertificate.ofPolyTime computableInPolyTime_maxSatFuel
  let croot := NativeCertificate.ofPolyTime computableInPolyTime_maxSatRoot
  let cleaf := NativeCertificate.ofPolyTime maxSatScheme_leaf_polyTime
  let cert := maxSatScheme.certificate maxSatScheme_polyTime cleaf cfuel croot
  obtain ⟨K, hK⟩ := Scheme.certificate_le maxSatScheme_polyTime cleaf
  obtain ⟨cLT, dLT, hLT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    maxSatScheme_leaf_polyTime).1.exists_le
  obtain ⟨cLS, dLS, hLS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    maxSatScheme_leaf_polyTime).2.exists_le
  obtain ⟨cFT, dFT, hFT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatFuel).1.exists_le
  obtain ⟨cFS, dFS, hFS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatFuel).2.exists_le
  obtain ⟨cRT, dRT, hRT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatRoot).1.exists_le
  obtain ⟨cRS, dRS, hRS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    computableInPolyTime_maxSatRoot).2.exists_le
  let Lq : MaxSATQuery → ℕ := fun q => (encMaxSATQuery q).length
  let Fb : MaxSATQuery → ℕ := fun q => 1000 * (Lq q + 1) ^ 3 + 50
  let Hb : MaxSATQuery → ℕ := fun q => 111 * Lq q + 2
  let TLb : MaxSATQuery → ℕ := fun q => cLT * (Fb q + 1) ^ dLT
  let SLb : MaxSATQuery → ℕ := fun q => cLS * (Fb q + 1) ^ dLS
  let clockB : MaxSATQuery → ℕ := fun q => Lq q + 5
  let Tpoly : MaxSATQuery → ℕ := fun q =>
    cFT * (Lq q + 1) ^ dFT + cRT * (Lq q + 1) ^ dRT + 2 * Lq q +
      (K * ((Hb q + 1) * (Fb q + 1)) ^ K + TLb q + (clockB q + 1) ^ 2)
  let Spoly : MaxSATQuery → ℕ := fun q =>
    cFS * (Lq q + 1) ^ dFS + cRS * (Lq q + 1) ^ dRS + 2 * Lq q +
      K * ((Hb q + 1) * (Fb q + 1)) ^ K + SLb q + clockB q
  have hTpoly : PolyBounded Lq Tpoly := by
    have hFb : PolyBounded Lq Fb :=
      ((PolyBounded.const 1000).mul ((PolyBounded.self.add (.const 1)).pow 3)).add (.const 50)
    have hHb : PolyBounded Lq Hb := ((PolyBounded.const 111).mul .self).add (.const 2)
    have hTLb : PolyBounded Lq TLb :=
      (PolyBounded.const cLT).mul ((hFb.add (.const 1)).pow dLT)
    have hclk : PolyBounded Lq clockB := PolyBounded.self.add (.const 5)
    exact ((((PolyBounded.of_forall_le cFT dFT fun _ => le_rfl).add
      (PolyBounded.of_forall_le cRT dRT fun _ => le_rfl)).add
      ((PolyBounded.const 2).mul .self)).add
      ((((PolyBounded.const K).mul (((hHb.add (.const 1)).mul (hFb.add (.const 1))).pow K)).add
        hTLb).add ((hclk.add (.const 1)).pow 2)))
  have hSpoly : PolyBounded Lq Spoly := by
    have hFb : PolyBounded Lq Fb :=
      ((PolyBounded.const 1000).mul ((PolyBounded.self.add (.const 1)).pow 3)).add (.const 50)
    have hHb : PolyBounded Lq Hb := ((PolyBounded.const 111).mul .self).add (.const 2)
    have hSLb : PolyBounded Lq SLb :=
      (PolyBounded.const cLS).mul ((hFb.add (.const 1)).pow dLS)
    have hclk : PolyBounded Lq clockB := PolyBounded.self.add (.const 5)
    exact (((((PolyBounded.of_forall_le cFS dFS fun _ => le_rfl).add
      (PolyBounded.of_forall_le cRS dRS fun _ => le_rfl)).add
      ((PolyBounded.const 2).mul .self)).add
      ((PolyBounded.const K).mul (((hHb.add (.const 1)).mul (hFb.add (.const 1))).pow K))).add
      hSLb).add hclk
  have hrootEval : ∀ q : MaxSATQuery,
      let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
      let k₀ := maxSatEffK q
      ∃ N H : ℕ,
        maxSatRoot q = Sum.inl (F₀, k₀) ∧
        (encCNF F₀).length ≤ Lq q ∧
        k₀ ≤ F₀.length ∧
        maxSatScheme.Eval (maxSatInv F₀ k₀) (Sum.inl (F₀, k₀)) (yesVal (F₀, k₀)) N H ∧
        (N : ℝ) ≤ 5 * mainBase ^ k₀ - 1 ∧
        H ≤ Hb q := fun q => by
    let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
    let k₀ := maxSatEffK q
    have hroot_eq : maxSatRoot q = Sum.inl (F₀, k₀) := by
      unfold maxSatRoot
      dsimp only [F₀, k₀, maxSatEffK]
      split_ifs <;> rfl
    have hwf₀ : WellFormedCNF F₀ := by
      dsimp only [F₀]; split_ifs
      · exact wellFormedCNF_cleanCNF q.formula
      · intro c hc; cases hc
    have hk₀_le : k₀ ≤ F₀.length := by
      dsimp only [F₀, k₀, maxSatEffK]; split_ifs with h <;> [exact h; exact le_rfl]
    have hF₀_enc : (encCNF F₀).length ≤ Lq q := by
      have hqF : (encCNF q.formula).length ≤ Lq q := by
        simp only [Lq, encMaxSATQuery_apply, encMaxSATQueryFields]
        exact length_le_encPair_left encCNF encNat (q.formula, q.target)
      have hclean_enc : (encCNF (cleanCNF q.formula)).length ≤ (encCNF q.formula).length := by
        change (encList (encClause encNat) (cleanCNF q.formula)).length ≤
          (encList (encClause encNat) q.formula).length
        rw [cleanCNF_eq_filter_map]
        exact (length_encList_sublist _ List.filter_sublist).trans
          (length_encList_map_le _ _ fun c _ => by
            rw [cleanClause_eq_eraseDups]
            exact length_encList_sublist _ (List.eraseDups_sublist c))
      dsimp only [F₀]; split_ifs
      · exact hclean_enc.trans hqF
      · simp [encCNF, encList_nil]
    obtain ⟨N, H, heval, hN, hH⟩ := maxSatScheme_eval (F₀ := F₀) (k₀ := k₀) k₀ (F₀, k₀) le_rfl
      ⟨hwf₀, le_rfl, fun _ hv => hv, le_rfl⟩
    have hkL := maxSatEffK_le_encLen q
    exact ⟨N, H, hroot_eq, hF₀_enc, hk₀_le, heval, hN, hH.trans (by dsimp only [Hb, Lq, k₀]; omega)⟩
  have hcertFT : cert.FactorTimePolySpace (fun q => maxSatFuel q + 1) := by
    have hSpace : PolyBounded Lq cert.space := by
      refine hSpoly.mono fun q => ?_
      let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
      let k₀ := maxSatEffK q
      obtain ⟨N, H, hroot_eq, hF₀_enc, hk₀_le, heval, _, hHle⟩ := hrootEval q
      obtain ⟨hb1, hb2, hb3⟩ := maxSatInv_encoding_bounds F₀ k₀ hk₀_le
      have hFb_ge : 1000 * ((encCNF F₀).length + 1) ^ 3 + 50 ≤ Fb q := by
        dsimp only [Fb, Lq, F₀] at hF₀_enc ⊢
        have := Nat.pow_le_pow_left (Nat.add_le_add_right hF₀_enc 1) 3
        omega
      have hnode : ∀ x, (maxSatInv F₀ k₀).node x →
          (encSum (encPair encCNF encNat) encSetSystem x).length ≤ Fb q ∧
          (maxSatScheme.isLeaf x = true → cleaf.time x ≤ TLb q ∧ cleaf.space x ≤ SLb q) :=
        fun x hx => by
          have hxl := (hb1 x hx).trans hFb_ge
          refine ⟨hxl, fun _ => ⟨(hLT x).trans ?_, (hLS x).trans ?_⟩⟩
          · exact Nat.mul_le_mul_left cLT (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLT)
          · exact Nat.mul_le_mul_left cLS (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLS)
      have heval' : maxSatScheme.Eval (maxSatInv F₀ k₀) (maxSatRoot q) (yesVal (F₀, k₀)) N H :=
        hroot_eq.symm ▸ heval
      have hres := (hK cfuel croot (maxSatInv F₀ k₀) (Fb q) (TLb q) (SLb q) hnode
        (fun x f hf => (hb2 x f hf).trans hFb_ge)
        (fun y hy => (hb3 y hy).trans hFb_ge) q (yesVal (F₀, k₀)) N H heval').2
      have hclk : (encNat (maxSatFuel q)).length ≤ clockB q :=
        (length_encNat_maxSatFuel_le q).trans (by
          have := maxSatEffK_le_encLen q; dsimp only [clockB, Lq]; omega)
      have hpowH : K * ((H + 1) * (Fb q + 1)) ^ K ≤ K * ((Hb q + 1) * (Fb q + 1)) ^ K :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right hHle 1)) K)
      have hfs := hFS q; have hrs := hRS q
      dsimp only [cert, Spoly, cfuel, croot, Lq] at hres hfs hrs ⊢
      omega
    refine NativeCertificate.FactorTimePolySpace.of_polyBounded hTpoly hSpace fun q => ?_
    let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
    let k₀ := maxSatEffK q
    obtain ⟨N, H, hroot_eq, hF₀_enc, hk₀_le, heval, _, hHle⟩ := hrootEval q
    obtain ⟨hb1, hb2, hb3⟩ := maxSatInv_encoding_bounds F₀ k₀ hk₀_le
    have hFb_ge : 1000 * ((encCNF F₀).length + 1) ^ 3 + 50 ≤ Fb q := by
      dsimp only [Fb, Lq, F₀] at hF₀_enc ⊢
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hF₀_enc 1) 3
      omega
    have hnode : ∀ x, (maxSatInv F₀ k₀).node x →
        (encSum (encPair encCNF encNat) encSetSystem x).length ≤ Fb q ∧
        (maxSatScheme.isLeaf x = true → cleaf.time x ≤ TLb q ∧ cleaf.space x ≤ SLb q) :=
      fun x hx => by
        have hxl := (hb1 x hx).trans hFb_ge
        refine ⟨hxl, fun _ => ⟨(hLT x).trans ?_, (hLS x).trans ?_⟩⟩
        · exact Nat.mul_le_mul_left cLT (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLT)
        · exact Nat.mul_le_mul_left cLS (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLS)
    have heval' : maxSatScheme.Eval (maxSatInv F₀ k₀) (maxSatRoot q) (yesVal (F₀, k₀)) N H :=
      hroot_eq.symm ▸ heval
    have hres := (hK cfuel croot (maxSatInv F₀ k₀) (Fb q) (TLb q) (SLb q) hnode
      (fun x f hf => (hb2 x f hf).trans hFb_ge)
      (fun y hy => (hb3 y hy).trans hFb_ge) q (yesVal (F₀, k₀)) N H heval').1
    have hclk : (encNat (maxSatFuel q)).length ≤ clockB q :=
      (length_encNat_maxSatFuel_le q).trans (by
        have := maxSatEffK_le_encLen q; dsimp only [clockB, Lq]; omega)
    have hpowH : K * ((H + 1) * (Fb q + 1)) ^ K ≤ K * ((Hb q + 1) * (Fb q + 1)) ^ K :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hHle 1)) K)
    have hclkSq : ((encNat (maxSatFuel q)).length + 1) ^ 2 ≤ (clockB q + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hclk 1) 2
    have hft := hFT q; have hrt := hRT q
    dsimp only [cert, cfuel, croot, Lq] at hres hft hrt ⊢
    set F1 := maxSatFuel q + 1
    have hF1_ge1 : 1 ≤ F1 := Nat.succ_pos _
    set A1 := cFT * ((encMaxSATQuery q).length + 1) ^ dFT +
      cRT * ((encMaxSATQuery q).length + 1) ^ dRT + 2 * (encMaxSATQuery q).length
    set A2 := K * ((Hb q + 1) * (Fb q + 1)) ^ K + TLb q + (clockB q + 1) ^ 2
    have hA1 : cfuel.time q + croot.time q + 2 * (encMaxSATQuery q).length ≤ A1 := by
      dsimp only [A1, cfuel, croot]; omega
    have hA2 : K * ((H + 1) * (Fb q + 1)) ^ K + TLb q +
        ((encNat (maxSatFuel q)).length + 1) ^ 2 ≤ A2 := by
      dsimp only [A2]; omega
    have hmul : F1 * (K * ((H + 1) * (Fb q + 1)) ^ K + TLb q +
        ((encNat (maxSatFuel q)).length + 1) ^ 2) ≤ F1 * A2 :=
      Nat.mul_le_mul_left F1 hA2
    have hA1_le : A1 ≤ F1 * A1 := Nat.le_mul_of_pos_left A1 hF1_ge1
    have hsum : A1 + F1 * A2 ≤ F1 * (A1 + A2) :=
      calc A1 + F1 * A2 ≤ F1 * A1 + F1 * A2 := Nat.add_le_add_right hA1_le _
        _ = F1 * (A1 + A2) := (Nat.mul_add F1 A1 A2).symm
    exact hres.trans ((Nat.add_le_add hA1 hmul).trans hsum)
  let post : MaxSATQuery × Option (Option ℕ) → Bool := fun p =>
    decide (p.1.target ≤ (cleanCNF p.1.formula).length) && (p.2 == some (some 1))
  have hpost : ComputableInPolyTime post
      (encPair encMaxSATQuery (encOption (encOption encNat))) encBool := by
    let eIn := encPair encMaxSATQuery (encOption (encOption encNat))
    have hF : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) => cleanCNF p.1.formula) eIn encCNF :=
      computableInPolyTime_cleanCNF.comp (encMaxSATQuery_formula_polyTime (fst encMaxSATQuery _))
    have hk : ComputableInPolyTime (fun p : MaxSATQuery × Option (Option ℕ) => p.1.target)
        eIn encNat :=
      encMaxSATQuery_target_polyTime (fst encMaxSATQuery _)
    have hlenB : ComputableInPolyTime
        (fun p : MaxSATQuery × Option (Option ℕ) => (cleanCNF p.1.formula).length) eIn encNat :=
      unary_to_binary.comp ((length_list (encClause encNat)).comp hF)
    unfold post
    exact bool_and' (binary_le' hk hlenB)
      (ComputableInPolyTime.beq (snd encMaxSATQuery _) (const (some (some 1))))
  let cPair :=
    (NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encMaxSATQuery))).prod cert
  have hPair : cPair.FactorTimePolySpace (fun q => maxSatFuel q + 1) := by
    have h1 := (NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encMaxSATQuery))).mono
      fun q => Nat.succ_pos (maxSatFuel q)
    exact h1.prod_same hcertFT
  let cDec := (NativeCertificate.ofPolyTime hpost).comp cPair
  have hDec : cDec.FactorTimePolySpace (fun q => maxSatFuel q + 1) :=
    hPair.comp_ofPolyTime (fun q => Nat.succ_pos _) hpost
  obtain ⟨e, hcomp⟩ := hDec.computableInO
  refine ⟨e, Cslib.Complexity.DecidableInTimeO.mono
    (Cslib.Complexity.DecidableInTimeO.of_computableInO hcomp
      (fun q => ?_)
      (fun q => le_rfl)) 21 (fun q => ?_) (fun q => by positivity)⟩
  · let F₀ := if q.target ≤ (cleanCNF q.formula).length then cleanCNF q.formula else []
    let k₀ := maxSatEffK q
    obtain ⟨N, H, hroot_eq, _, _, heval, hN, _⟩ := hrootEval q
    have heval' : maxSatScheme.Eval (maxSatInv F₀ k₀) (maxSatRoot q) (yesVal (F₀, k₀)) N H :=
      hroot_eq.symm ▸ heval
    have hrun : maxSatScheme.run maxSatFuel maxSatRoot q = some (yesVal (F₀, k₀)) := by
      apply Scheme.run_eq_some heval'
      have hfuel := maxSatFuel_ge q
      have h1 : 1 ≤ N := heval.one_le
      have hR : ((2 * N - 1 : ℕ) : ℝ) ≤ (maxSatFuel q : ℝ) := by
        have hsub : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
        rw [hsub]; linarith
      exact_mod_cast hR
    change q ∈ MaxSATThreshold ↔ post (q, maxSatScheme.run maxSatFuel maxSatRoot q) = true
    rw [hrun]
    rcases q with ⟨F, k⟩
    simp only [← yesInstance_iff_mem_maxSATThreshold, post, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    by_cases hkl : k ≤ (cleanCNF F).length
    · have hF₀ : F₀ = cleanCNF F := by simp only [F₀, hkl, ↓reduceIte]
      have hk₀ : k₀ = k := by simp [k₀, maxSatEffK, hkl]
      rw [hF₀, hk₀, Option.some.injEq, yesVal_eq_some_one_iff, yesInstance_cleanCNF_iff]
      simp [hkl]
    · have hlt : (cleanCNF F).length < k := by omega
      have hNo : ¬ YesInstance F k := fun hY =>
        not_yesInstance_of_length_lt hlt ((yesInstance_cleanCNF_iff F k).mpr hY)
      simp [hkl, hNo]
  · have hfuel_le := maxSatFuel_le q
    have hk_le : maxSatEffK q ≤ q.target := by
      unfold maxSatEffK; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hpow_le : mainBase ^ maxSatEffK q ≤ (13248 / 10000 : ℝ) ^ q.target := by
      calc mainBase ^ maxSatEffK q
          ≤ mainBase ^ q.target := pow_le_pow_right₀ one_lt_mainBase.le hk_le
        _ ≤ (13248 / 10000 : ℝ) ^ q.target :=
          pow_le_pow_left₀ (by linarith [one_lt_mainBase]) mainBase_le_13248 q.target
    have h1 : (1 : ℝ) ≤ mainBase ^ maxSatEffK q := one_le_pow₀ one_lt_mainBase.le
    have hK : ((maxSatFuel q + 1 : ℕ) : ℝ) ≤ 21 * (13248 / 10000 : ℝ) ^ q.target := by
      push_cast; linarith
    have hpoly_nn : (0 : ℝ) ≤ (((encMaxSATQuery q).length + 1 : ℕ) : ℝ) ^ e := by positivity
    have hmul := mul_le_mul_of_nonneg_right hK hpoly_nn
    push_cast at hmul ⊢
    linarith [show (0 : ℝ) ≤ 21 by norm_num]

/-! ### Concrete non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate 4-variable, 7-clause simplified and irreducible CNF formula: three identical
positive 4-clauses on `{0, 1, 2, 3}` together with one negative unit clause per variable. -/
private def witnessSimpCNF : CNF ℕ :=
  [ [(0, true), (1, true), (2, true), (3, true)],
    [(0, true), (1, true), (2, true), (3, true)],
    [(0, true), (1, true), (2, true), (3, true)],
    [(0, false)], [(1, false)], [(2, false)], [(3, false)] ]

/-- Non-vacuity witness: there exists a concrete 4-variable, 7-clause CNF formula that is
simultaneously `IsSimplified` and `IsIrreducible`, belongs to `SimplifiedMaxSAT` (and hence
`MaxSATThreshold`) at target `6`, and fails `MaxSATThreshold` at target `7`. -/
theorem witness_simplified_and_irreducible :
    ∃ F : CNF ℕ, F.length = 7 ∧
      IsSimplified F ∧
      IsIrreducible F ∧
      (⟨F, 6⟩ : MaxSATQuery) ∈ SimplifiedMaxSAT ∧
      (⟨F, 7⟩ : MaxSATQuery) ∉ MaxSATThreshold := by
  refine ⟨witnessSimpCNF, rfl, ?_, ?_, ?_, ?_⟩
  · exact (isSimplifiedBool_eq_true_iff witnessSimpCNF).mp (by decide)
  · have hred : reduceAll witnessSimpCNF 6 = (witnessSimpCNF, 6) := by decide
    have hspec := (reduceAll_spec witnessSimpCNF 6).2.2.2.2.2
    rw [hred] at hspec
    exact (hspec.resolve_left (by decide)).1
  · refine ⟨(isSimplifiedBool_eq_true_iff witnessSimpCNF).mp (by decide),
      (yesInstance_iff_mem_maxSATThreshold _ _).mp ?_⟩
    refine ⟨fun x => decide (x = 0), ?_⟩
    decide
  · intro h
    obtain ⟨σ, hσ⟩ := (yesInstance_iff_mem_maxSATThreshold _ _).mpr h
    have hcnt : satCount σ witnessSimpCNF ≤ 6 := by
      rw [satCount_eq_countP]
      unfold witnessSimpCNF
      simp only [List.countP_cons, List.countP_nil, Clause.eval_cons, Clause.eval_nil,
        Literal.eval, Bool.or_false]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> decide
    omega

/-- Non-degenerate reduced 3-uniform bounded-4 Set Cover instance (`|U| = 6`, `|𝒞| = 6`, cyclic
3-subsets so every element has frequency 3, component size is 6 > 5, and optimal cover size 2). -/
private def witnessReducedSC : SetSystem :=
  ⟨[0, 1, 2, 3, 4, 5],
   [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 0], [5, 0, 1]]⟩

/-- Non-vacuity witness: there exists a concrete 6-element, 6-set 3-uniform Set Cover instance that
is `IsSCReduced`, lies in `Bounded4SetCover` at budget `2`, and fails at budget `1`. -/
theorem witness_reduced_setCover :
    ∃ S : SetSystem, S.ground.length = 6 ∧
      IsSCReduced S ∧
      (S, 2) ∈ Bounded4SetCover ∧
      (S, 1) ∉ Bounded4SetCover := by
  refine ⟨witnessReducedSC, rfl, ?_, ?_, ?_⟩
  · have hnorm : NormalizedSC witnessReducedSC :=
      (isNormalizedSCBool_eq_true_iff witnessReducedSC).mp (by decide)
    have hstep : scReduceStep witnessReducedSC = none := by decide
    have hspec := scReduceStep_spec hnorm
    rw [hstep] at hspec
    exact hspec
  · refine ⟨by decide, ?_⟩
    rw [mem_SetCover_iff_optCoverSize]
    let C : Finset (Fin witnessReducedSC.sets.length) := {⟨0, by decide⟩, ⟨3, by decide⟩}
    have hC : witnessReducedSC.IsCover C := by
      intro u hu
      simp only [witnessReducedSC, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide⟩
    exact ⟨⟨C, hC⟩, (SetSystem.optCoverSize_le hC).trans (by decide)⟩
  · rintro ⟨_, h⟩
    rw [mem_SetCover_iff_optCoverSize] at h
    obtain ⟨hcov, hle⟩ := h
    obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
    have hcard1 : C.card ≤ 1 := hcard.symm ▸ hle
    by_cases hem : C = ∅
    · subst hem
      obtain ⟨i, hi, _⟩ := hC 0 (by decide)
      simp at hi
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hCe : C = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj =>
        Finset.card_le_one.mp hcard1 j hj i hi⟩
      subst hCe
      fin_cases i
      · obtain ⟨j, hj, h3⟩ := hC 3 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h3
      · obtain ⟨j, hj, h4⟩ := hC 4 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h4
      · obtain ⟨j, hj, h5⟩ := hC 5 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h5
      · obtain ⟨j, hj, h0⟩ := hC 0 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h0
      · obtain ⟨j, hj, h1⟩ := hC 1 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h1
      · obtain ⟨j, hj, h2⟩ := hC 2 (by decide)
        simp only [Finset.mem_singleton] at hj; subst hj; simp [witnessReducedSC] at h2

end Papers.arxiv_1503_02920
