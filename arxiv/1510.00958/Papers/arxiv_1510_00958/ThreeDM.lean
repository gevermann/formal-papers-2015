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

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# 3-Dimensional Matching (`3DM`) NP-Hardness (`arXiv:1510.00958`)

This module defines the 3-Dimensional Matching (`3DM`) decision problem with unary coordinates and
proves its NP-hardness unconditionally from `PositiveOneInExactThreeSATThree_npComplete` (from
`CslibFrontier`). This serves as the base NP-hard problem for proving the Strong NP-Completeness of
Numerical Matching with Target Sums (`NMTS`, Theorem 3.1 of `arXiv:1510.00958`).

## Main definitions

* `ThreeDMInstance`: an instance `(q, triples)` of 3-Dimensional Matching on `[0, q)^3`.
* `encThreeDM`: canonical unary-coordinate encoding of `ThreeDMInstance`.
* `ThreeDM`: the set of satisfiable 3-Dimensional Matching instances.

## Main results

* `ThreeDM_npHard`: `NPHard encThreeDM ThreeDM`.
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### 3-Dimensional Matching definition and encoding -/

/-- An instance of 3-Dimensional Matching (`3DM`) on three disjoint `q`-element sets indexed by
`0, ..., q - 1`, with candidate triples `(w, (x, y))`. -/
@[ext]
structure ThreeDMInstance where
  /-- Size `q` of each of the three ground sets `W`, `X`, `Y`. -/
  q : ℕ
  /-- Allowed triples `(w, (x, y)) ∈ W × X × Y`. -/
  triples : List (ℕ × (ℕ × ℕ))
  deriving DecidableEq, Inhabited, Repr

/-- Underlying tuple encoding for `ThreeDMInstance` with unary coordinates. -/
abbrev encThreeDMTuple : (ℕ × List (ℕ × (ℕ × ℕ))) ↪ List Bool :=
  encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary)))

/-- Canonical unary-coordinate encoding of `ThreeDMInstance`. -/
@[expose] def encThreeDM : ThreeDMInstance ↪ List Bool :=
  ⟨fun I => encThreeDMTuple (I.q, I.triples), fun a b h => by
    have hp := encThreeDMTuple.injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hp
    exact congrArg₂ ThreeDMInstance.mk hp.1 hp.2⟩

/-- Projection `ThreeDMInstance.q` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_threeDM_q :
    ComputableInPolyTime ThreeDMInstance.q encThreeDM encUnary := by
  have h1 : ComputableInPolyTime (fun I : ThreeDMInstance => (I.q, I.triples))
      encThreeDM encThreeDMTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encUnary
    (encList (encPair encUnary (encPair encUnary encUnary)))).comp h1

/-- Projection `ThreeDMInstance.triples` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_threeDM_triples :
    ComputableInPolyTime ThreeDMInstance.triples encThreeDM
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  have h1 : ComputableInPolyTime (fun I : ThreeDMInstance => (I.q, I.triples))
      encThreeDM encThreeDMTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encUnary
    (encList (encPair encUnary (encPair encUnary encUnary)))).comp h1

/-- Constructor `ThreeDMInstance.mk` from a pair is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_threeDM_mk :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => ThreeDMInstance.mk p.1 p.2)
      encThreeDMTuple encThreeDM :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The 3-Dimensional Matching (`3DM`) decision problem. -/
@[expose] def ThreeDM : Set ThreeDMInstance :=
  {I | ∃ S : List (ℕ × (ℕ × ℕ)),
    (∀ t ∈ S, t ∈ I.triples) ∧
    (S.map Prod.fst).Perm (List.range I.q) ∧
    (S.map fun t => t.2.1).Perm (List.range I.q) ∧
    (S.map fun t => t.2.2).Perm (List.range I.q)}

/-! ### Cyclic occurrence successor for `PositiveOneInExactThreeSATThree → ThreeDM` -/

/-- List of all occurrence indices in `occs` sharing the same variable as occurrence `p`. -/
private def sameVarIndices (occs : List (Occurrence ℕ)) (p : ℕ) : List ℕ :=
  (List.range occs.length).filter fun r =>
    (occs.getD r default).lit.1 == (occs.getD p default).lit.1

/-- Cyclic successor of occurrence `p` among all occurrences of its variable in `occs`. -/
private def nextOcc (occs : List (Occurrence ℕ)) (p : ℕ) : ℕ :=
  let same := sameVarIndices occs p
  let after := same.filter fun r => decide (p < r)
  (after ++ same).headD p

private theorem pairwise_lt_sameVarIndices (occs : List (Occurrence ℕ)) (p : ℕ) :
    (sameVarIndices occs p).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_sameVarIndices_iff {occs : List (Occurrence ℕ)} {p r : ℕ} :
    r ∈ sameVarIndices occs p ↔
      r < occs.length ∧ (occs.getD r default).lit.1 = (occs.getD p default).lit.1 := by
  simp only [sameVarIndices, List.mem_filter, List.mem_range, beq_iff_eq]

private theorem sameVarIndices_eq_of_same_var {occs : List (Occurrence ℕ)} {p q : ℕ}
    (h : (occs.getD q default).lit.1 = (occs.getD p default).lit.1) :
    sameVarIndices occs q = sameVarIndices occs p := by
  simp only [sameVarIndices, h]

private theorem self_mem_sameVarIndices {occs : List (Occurrence ℕ)} {p : ℕ}
    (hp : p < occs.length) : p ∈ sameVarIndices occs p :=
  mem_sameVarIndices_iff.mpr ⟨hp, rfl⟩

private theorem headD_mem_and_min {l : List ℕ} {d : ℕ} (hl : l ≠ [])
    (hsort : l.Pairwise (· < ·)) :
    l.headD d ∈ l ∧ ∀ r ∈ l, l.headD d ≤ r := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    simp only [List.headD_cons]
    refine ⟨List.mem_cons_self, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hrt
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hsort).1 r hrt)

private theorem nextOcc_spec {occs : List (Occurrence ℕ)} {p : ℕ} (hp : p < occs.length) :
    nextOcc occs p ∈ sameVarIndices occs p ∧
      ((∃ r ∈ sameVarIndices occs p, p < r) →
        p < nextOcc occs p ∧ ∀ r ∈ sameVarIndices occs p, p < r → nextOcc occs p ≤ r) ∧
      ((∀ r ∈ sameVarIndices occs p, r ≤ p) →
        ∀ r ∈ sameVarIndices occs p, nextOcc occs p ≤ r) := by
  dsimp only [nextOcc]
  set same := sameVarIndices occs p
  set after := same.filter fun r => decide (p < r)
  have hsame_sort : same.Pairwise (· < ·) := pairwise_lt_sameVarIndices occs p
  have hafter_sort : after.Pairwise (· < ·) := List.Pairwise.filter _ hsame_sort
  have hsame_ne : same ≠ [] := List.ne_nil_of_mem (self_mem_sameVarIndices hp)
  by_cases ha : after = []
  · have hno : ∀ r ∈ same, r ≤ p := by
      intro r hr
      by_contra hlt
      have hmem : r ∈ after :=
        List.mem_filter.mpr ⟨hr, decide_eq_true (Nat.lt_of_not_le hlt)⟩
      rw [ha] at hmem
      exact List.not_mem_nil hmem
    rw [ha, List.nil_append]
    obtain ⟨hmem, hmin⟩ := headD_mem_and_min (d := p) hsame_ne hsame_sort
    refine ⟨hmem, fun ⟨r, hr, hlt⟩ => absurd (hno r hr) (Nat.not_le.mpr hlt), fun _ => hmin⟩
  · have hget : (after ++ same).headD p = after.headD p := by
      cases h : after with
      | nil => exact absurd h ha
      | cons a t => rfl
    rw [hget]
    obtain ⟨hmem_a, hmin_a⟩ := headD_mem_and_min (d := p) ha hafter_sort
    have hmem_s : after.headD p ∈ same := (List.mem_filter.mp hmem_a).1
    have hlt_a : p < after.headD p := decide_eq_true_eq.mp (List.mem_filter.mp hmem_a).2
    refine ⟨hmem_s, fun _ => ⟨hlt_a, fun r hr hpr => ?_⟩, fun hall => ?_⟩
    · exact hmin_a r (List.mem_filter.mpr ⟨hr, decide_eq_true hpr⟩)
    · exact absurd (hall _ hmem_s) (Nat.not_le.mpr hlt_a)

private theorem nextOcc_lt {occs : List (Occurrence ℕ)} {p : ℕ} (hp : p < occs.length) :
    nextOcc occs p < occs.length :=
  (mem_sameVarIndices_iff.mp (nextOcc_spec hp).1).1

private theorem nextOcc_same_var {occs : List (Occurrence ℕ)} {p : ℕ} (hp : p < occs.length) :
    (occs.getD (nextOcc occs p) default).lit.1 = (occs.getD p default).lit.1 :=
  (mem_sameVarIndices_iff.mp (nextOcc_spec hp).1).2

private theorem nextOcc_injOn {occs : List (Occurrence ℕ)} {p₁ p₂ : ℕ}
    (hp₁ : p₁ < occs.length) (hp₂ : p₂ < occs.length)
    (heq : nextOcc occs p₁ = nextOcc occs p₂) : p₁ = p₂ := by
  have hvar : (occs.getD p₁ default).lit.1 = (occs.getD p₂ default).lit.1 := by
    rw [← nextOcc_same_var hp₁, heq, nextOcc_same_var hp₂]
  have hsame : sameVarIndices occs p₁ = sameVarIndices occs p₂ :=
    sameVarIndices_eq_of_same_var hvar
  have hp1_s : p₁ ∈ sameVarIndices occs p₁ := self_mem_sameVarIndices hp₁
  have hp2_s : p₂ ∈ sameVarIndices occs p₁ := hsame ▸ self_mem_sameVarIndices hp₂
  have hs1 := nextOcc_spec hp₁
  have hs2 := nextOcc_spec hp₂
  rw [← hsame] at hs2
  by_cases h1 : ∃ r ∈ sameVarIndices occs p₁, p₁ < r
  · obtain ⟨hlt1, hmin1⟩ := hs1.2.1 h1
    by_cases h2 : ∃ r ∈ sameVarIndices occs p₁, p₂ < r
    · obtain ⟨hlt2, hmin2⟩ := hs2.2.1 h2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := hmin1 p₂ hp2_s hlt
        omega
      · have := hmin2 p₁ hp1_s hgt
        omega
    · push Not at h2
      have hmin2 := hs2.2.2 h2 p₁ hp1_s
      omega
  · push Not at h1
    have hmin1 := hs1.2.2 h1 p₂ hp2_s
    by_cases h2 : ∃ r ∈ sameVarIndices occs p₁, p₂ < r
    · obtain ⟨hlt2, _⟩ := hs2.2.1 h2
      omega
    · push Not at h2
      have hle12 := h2 p₁ hp1_s
      have hle21 := h1 p₂ hp2_s
      omega

private theorem nextOcc_ne_self_of_exists_ne {occs : List (Occurrence ℕ)} {p q : ℕ}
    (hp : p < occs.length) (hq : q ∈ sameVarIndices occs p) (hne : q ≠ p) :
    nextOcc occs p ≠ p := by
  have hs := nextOcc_spec hp
  by_cases h : ∃ r ∈ sameVarIndices occs p, p < r
  · have := (hs.2.1 h).1
    omega
  · push Not at h
    have hle := h q hq
    have hmin := hs.2.2 h q hq
    omega

/-- Cycle lemma: if `π` is injective on `[0, occs.length)` and maps every occurrence `p` to either
`p` or `nextOcc occs p`, then the set of fixed points of `π` is a union of variable classes. -/
private theorem cycle_fixed_iff {occs : List (Occurrence ℕ)} {π : ℕ → ℕ}
    (hinj : ∀ a b, a < occs.length → b < occs.length → π a = π b → a = b)
    (hstep : ∀ p < occs.length, π p = p ∨ π p = nextOcc occs p)
    {p₁ p₂ : ℕ} (hp₁ : p₁ < occs.length) (hp₂ : p₂ < occs.length)
    (hvar : (occs.getD p₁ default).lit.1 = (occs.getD p₂ default).lit.1) :
    π p₁ = p₁ ↔ π p₂ = p₂ := by
  have hback_one : ∀ a < occs.length, π (nextOcc occs a) = nextOcc occs a → π a = a := by
    intro a ha hfix
    rcases hstep a ha with h | h
    · exact h
    · have hna : nextOcc occs a < occs.length := nextOcc_lt ha
      have heq : a = nextOcc occs a := hinj a (nextOcc occs a) ha hna (h.trans hfix.symm)
      rw [h, ← heq]
  have hback_lt : ∀ a b, a ∈ sameVarIndices occs p₁ → b ∈ sameVarIndices occs p₁ →
      a ≤ b → π b = b → π a = a := by
    intro a b ha hb hle hfix
    suffices ∀ d a, b - a = d → a ∈ sameVarIndices occs p₁ → a ≤ b → π a = a by
      exact this (b - a) a rfl ha hle
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a hd ha hle
      by_cases hab : a = b
      · rwa [hab]
      · have hlt : a < b := Nat.lt_of_le_of_ne hle hab
        have ha_lt : a < occs.length := (mem_sameVarIndices_iff.mp ha).1
        have hsame_a : sameVarIndices occs a = sameVarIndices occs p₁ :=
          sameVarIndices_eq_of_same_var (mem_sameVarIndices_iff.mp ha).2
        have hspec := nextOcc_spec ha_lt
        rw [hsame_a] at hspec
        obtain ⟨hlt_na, hle_na⟩ := hspec.2.1 ⟨b, hb, hlt⟩
        have hfix_na : π (nextOcc occs a) = nextOcc occs a :=
          ih (b - nextOcc occs a) (by omega) (nextOcc occs a) rfl hspec.1 (hle_na b hb hlt)
        exact hback_one a ha_lt hfix_na
  have hdir : ∀ x y, x ∈ sameVarIndices occs p₁ → y ∈ sameVarIndices occs p₁ →
      π x = x → π y = y := by
    intro x y hx hy hfix_x
    have hsame_ne : sameVarIndices occs p₁ ≠ [] := List.ne_nil_of_mem hx
    have hsort := pairwise_lt_sameVarIndices occs p₁
    obtain ⟨hmin_mem, hmin_le⟩ := headD_mem_and_min (d := 0) hsame_ne hsort
    set mMin := (sameVarIndices occs p₁).headD 0
    have hfix_min : π mMin = mMin := hback_lt mMin x hmin_mem hx (hmin_le x hx) hfix_x
    -- Let `mMax` be the last element of `sameVarIndices occs p₁`.
    set mMax := (sameVarIndices occs p₁).getLast hsame_ne
    have hmax_mem : mMax ∈ sameVarIndices occs p₁ := List.getLast_mem hsame_ne
    have hmax_lt : mMax < occs.length := (mem_sameVarIndices_iff.mp hmax_mem).1
    have hmax_ge : ∀ r ∈ sameVarIndices occs p₁, r ≤ mMax := by
      have haux : ∀ (l : List ℕ) (hne : l ≠ []), l.Pairwise (· < ·) →
          ∀ r ∈ l, r ≤ l.getLast hne := by
        intro l
        induction l with
        | nil => intro hne; exact absurd rfl hne
        | cons a t iht =>
          intro _ hpw r hr
          cases t with
          | nil =>
            simp only [List.getLast_singleton]
            rcases List.mem_cons.mp hr with rfl | hnil
            · exact le_rfl
            · exact absurd hnil List.not_mem_nil
          | cons b t' =>
            rw [List.getLast_cons (List.cons_ne_nil b t')]
            rcases List.mem_cons.mp hr with rfl | hrt
            · have hlt_last := (List.pairwise_cons.mp hpw).1 _
                (List.getLast_mem (List.cons_ne_nil b t'))
              exact le_of_lt hlt_last
            · exact iht (List.cons_ne_nil b t') (List.pairwise_cons.mp hpw).2 r hrt
      exact haux (sameVarIndices occs p₁) hsame_ne hsort
    have hnext_max : nextOcc occs mMax = mMin := by
      have hsame_m : sameVarIndices occs mMax = sameVarIndices occs p₁ :=
        sameVarIndices_eq_of_same_var (mem_sameVarIndices_iff.mp hmax_mem).2
      have hspec := nextOcc_spec hmax_lt
      rw [hsame_m] at hspec
      have hle1 : nextOcc occs mMax ≤ mMin := hspec.2.2 hmax_ge mMin hmin_mem
      have hle2 : mMin ≤ nextOcc occs mMax := hmin_le (nextOcc occs mMax) hspec.1
      omega
    have hfix_max : π mMax = mMax := hback_one mMax hmax_lt (by rw [hnext_max]; exact hfix_min)
    exact hback_lt y mMax hy hmax_mem (hmax_ge y hy) hfix_max
  have hp1_mem : p₁ ∈ sameVarIndices occs p₁ := self_mem_sameVarIndices hp₁
  have hp2_mem : p₂ ∈ sameVarIndices occs p₁ := mem_sameVarIndices_iff.mpr ⟨hp₂, hvar.symm⟩
  exact ⟨hdir p₁ p₂ hp1_mem hp2_mem, hdir p₂ p₁ hp2_mem hp1_mem⟩

/-! ### Reduction `PositiveOneInExactThreeSATThree → ThreeDM` -/

/-- The `3DM` instance produced from a valid nonempty `PositiveOneInExactThreeSATThree` formula. -/
private def satToThreeDMCore (φ : CNF ℕ) : ThreeDMInstance :=
  let m := φ.length
  let occs := occurrences φ
  let trueTriples := (List.range occs.length).map fun p =>
    (p, (p, (occs.getD p default).clause))
  let falseTriples := (List.range occs.length).flatMap fun p =>
    let nx := nextOcc occs p
    (List.range (2 * m)).map fun u => (p, (nx, m + u))
  ⟨occs.length, trueTriples ++ falseTriples⟩

/-- Many-one reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM`. -/
private def satToThreeDM (φ : CNF ℕ) : ThreeDMInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    if φ.isEmpty then ⟨1, [(0, (0, 0))]⟩ else satToThreeDMCore φ
  else
    ⟨1, []⟩

/-- Helper: in a valid `PositiveOneInExactThreeSATThree` formula, `occurrences φ` has length
`3 * φ.length`. -/
private theorem length_occurrences_eq_three_mul {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    (occurrences φ).length = 3 * φ.length := by
  have hcl := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hsyn |>.1
  rw [length_occurrences, CNF.length_vars]
  have hmap : φ.map List.length = List.replicate φ.length 3 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < φ.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      exact (hcl φ[i] (List.getElem_mem hi')).1
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Helper: every occurrence in `occurrences φ` has `clause < φ.length` and positive polarity
when `syntaxCheck φ = true`. -/
private theorem occurrence_valid {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {p : ℕ} (hp : p < (occurrences φ).length) :
    let o := (occurrences φ).getD p default
    o.clause < φ.length ∧ o.pos < (φ.getD o.clause []).length ∧
      o.lit = (φ.getD o.clause []).getD o.pos default ∧ o.lit.2 = true := by
  have hpos := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hsyn |>.2.1
  have hget_p : (occurrences φ).getD p default = (occurrences φ)[p] := by
    simp [List.getD_eq_getElem?_getD, hp]
  have hmem : (occurrences φ).getD p default ∈ occurrences φ := by
    rw [hget_p]
    exact List.getElem_mem hp
  obtain ⟨hc, hpo, hlit⟩ := mem_occurrences.mp hmem
  have hcl_get : φ.getD ((occurrences φ).getD p default).clause [] =
      φ[((occurrences φ).getD p default).clause] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  have hlit_get : (φ.getD ((occurrences φ).getD p default).clause []).getD
      ((occurrences φ).getD p default).pos default =
      φ[((occurrences φ).getD p default).clause][((occurrences φ).getD p default).pos] := by
    rw [hcl_get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpo]; rfl
  have hlit_mem : ((occurrences φ).getD p default).lit ∈
      φ[((occurrences φ).getD p default).clause] := by
    rw [hlit]
    exact List.getElem_mem hpo
  have hpol : ((occurrences φ).getD p default).lit.2 = true :=
    (OneSAT.positiveCheck_iff φ).mp hpos _ (List.getElem_mem hc) _ hlit_mem
  refine ⟨hc, by rwa [hcl_get], by rwa [hlit_get], hpol⟩

/-- Helper: for each clause `j < φ.length`, counting occurrences in `occurrences φ` with
`clause = j` and predicate `P o.lit` equals `φ[j].countP P`. -/
private theorem countP_occurrences_clause {φ : CNF ℕ} (j : ℕ) (hj : j < φ.length)
    (P : Literal ℕ → Bool) :
    ((List.range (occurrences φ).length).filter fun p =>
      decide (((occurrences φ).getD p default).clause = j) &&
      P ((occurrences φ).getD p default).lit).length =
    φ[j].countP P := by
  have hrange : ∀ (l : List (Occurrence ℕ)) (f : Occurrence ℕ → Bool),
      ((List.range l.length).filter fun p => f (l.getD p default)).length = l.countP f := by
    intro l f
    rw [List.countP_eq_length_filter]
    have hmap : (List.range l.length).map (fun p => l.getD p default) = l := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < l.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        simp [List.getD_eq_getElem?_getD, hi']
    conv_rhs => rw [← hmap, List.filter_map, List.length_map]
    rfl
  rw [hrange (occurrences φ) (fun o => decide (o.clause = j) && P o.lit)]
  unfold occurrences
  rw [List.countP_flatMap]
  have hsum : ∀ (cs : CNF ℕ) (s : ℕ) (j : ℕ) (hj : s ≤ j) (hjlt : j - s < cs.length),
      ((cs.zipIdx s).map fun c =>
        (c.1.zipIdx.map fun l => (⟨c.2, l.2, l.1⟩ : Occurrence ℕ)).countP
          fun o => decide (o.clause = j) && P o.lit).sum =
      cs[j - s].countP P := by
    intro cs
    induction cs with
    | nil => intro _ _ _ h; simp at h
    | cons c cs' ih =>
      intro s j hsj hjlt
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      by_cases heq : s = j
      · subst heq
        have hzero : ((cs'.zipIdx (s + 1)).map fun x =>
            (x.1.zipIdx.map fun l => (⟨x.2, l.2, l.1⟩ : Occurrence ℕ)).countP
              fun o => decide (o.clause = s) && P o.lit).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro k hk
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
          have hge : s + 1 ≤ x.2 := by
            have hmem_z : ∀ (l : CNF ℕ) (k : ℕ) (y : Clause ℕ × ℕ), y ∈ l.zipIdx k → k ≤ y.2 := by
              intro l
              induction l with
              | nil => intro _ _ h; simp at h
              | cons _ t iht =>
                intro k y hy
                rcases List.mem_cons.mp hy with rfl | hyt
                · exact le_rfl
                · have := iht (k + 1) y hyt; omega
            exact hmem_z cs' (s + 1) x hx
          rw [List.countP_eq_zero]
          intro o ho
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp ho
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          intro h; omega
        rw [hzero, Nat.add_zero]
        simp only [Nat.sub_self, List.getElem_cons_zero, List.countP_map]
        have hfun : ((fun o : Occurrence ℕ => decide (o.clause = s) && P o.lit) ∘
            fun l : Literal ℕ × ℕ => (⟨s, l.2, l.1⟩ : Occurrence ℕ)) = (P ∘ Prod.fst) := by
          funext l; simp
        rw [hfun, ← List.countP_map, List.zipIdx_map_fst]
      · have hzero1 : (c.zipIdx.map fun l => (⟨s, l.2, l.1⟩ : Occurrence ℕ)).countP
            (fun o => decide (o.clause = j) && P o.lit) = 0 := by
          rw [List.countP_eq_zero]
          intro o ho
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp ho
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          intro h; exact heq h.1
        rw [hzero1, Nat.zero_add]
        have hsub : j - s = (j - (s + 1)) + 1 := by omega
        have hjlt' : j - (s + 1) < cs'.length := by simp at hjlt; omega
        rw [ih (s + 1) j (by omega) hjlt']
        simp [hsub]
  simpa only [Function.comp_def, Nat.sub_zero] using hsum φ 0 j (Nat.zero_le j) (by simpa using hj)

/-- Helper: a list `l` of length `n` with `l.Nodup` and all elements `< n` is a permutation of
`List.range n`. -/
private theorem perm_range_of_nodup_lt {l : List ℕ} {n : ℕ}
    (hlen : l.length = n) (hnodup : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.Perm (List.range n) := by
  have hsub : l ⊆ List.range n := fun x hx => List.mem_range.mpr (hlt x hx)
  have hcard : (List.range n).length ≤ l.length := by rw [List.length_range, hlen]
  have hmem : ∀ x, x ∈ l ↔ x ∈ List.range n := by
    intro x
    refine ⟨fun hx => hsub hx, fun hx => ?_⟩
    by_contra hnx
    have hsub' : l.toFinset ⊆ (List.range n).toFinset.erase x := by
      intro y hy
      rw [Finset.mem_erase]
      have hyl : y ∈ l := List.mem_toFinset.mp hy
      exact ⟨fun h => hnx (h ▸ hyl), List.mem_toFinset.mpr (hsub hyl)⟩
    have hlt_c := Finset.card_le_card hsub'
    rw [List.toFinset_card_of_nodup hnodup,
      Finset.card_erase_of_mem (List.mem_toFinset.mpr hx),
      List.toFinset_card_of_nodup List.nodup_range, List.length_range, hlen] at hlt_c
    have hnpos : 0 < n := by have := List.mem_range.mp hx; omega
    omega
  exact (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr hmem

/-- Correctness of `satToThreeDM`. -/
private theorem satToThreeDM_mem_iff (φ : CNF ℕ) :
    φ ∈ PositiveOneInExactThreeSATThree ↔ satToThreeDM φ ∈ ThreeDM := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  unfold satToThreeDM
  by_cases hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceIte, true_and]
    by_cases hemp : φ.isEmpty = true
    · have hnil : φ = [] := List.isEmpty_iff.mp hemp
      subst hnil
      simp only [List.isEmpty_nil, ↓reduceIte]
      constructor
      · intro _
        refine ⟨[(0, (0, 0))], fun t ht => ht, ?_, ?_, ?_⟩ <;> simp [List.range_one]
      · intro _
        exact ⟨fun _ => false, rfl⟩
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      dsimp only [satToThreeDMCore]
      set m := φ.length
      set occs := occurrences φ
      have hm_pos : 0 < m := by
        cases hφ : φ with
        | nil => simp [hφ] at hemp
        | cons _ _ => simp [m, hφ]
      have hoccs_len : occs.length = 3 * m := length_occurrences_eq_three_mul hsyn
      constructor
      · -- Forward: 1-in-3 satisfying assignment `σ` → matching `S`
        rintro ⟨σ, hσ⟩
        have hcl_one : ∀ j < m,
            ((List.range occs.length).filter fun p =>
              decide ((occs.getD p default).clause = j) &&
              Literal.eval σ (occs.getD p default).lit).length = 1 := by
          intro j hj
          rw [countP_occurrences_clause j hj]
          exact (Clause.evalOne_eq_true_iff σ φ[j]).mp
            ((CNF.evalOne_eq_true_iff σ φ).mp hσ _ (List.getElem_mem hj))
        let isTrue : ℕ → Bool := fun p => σ (occs.getD p default).lit.1
        have hisTrue_eq : ∀ p < occs.length,
            Literal.eval σ (occs.getD p default).lit = isTrue p := by
          intro p hp
          have hpol : (occs.getD p default).lit.2 = true := (occurrence_valid hsyn hp).2.2.2
          simp only [Literal.eval, isTrue, hpol, beq_true]
        let trueIdx := (List.range occs.length).filter isTrue
        let falseIdx := (List.range occs.length).filter fun p => !isTrue p
        have htrue_len : trueIdx.length = m := by
          have hpart : ∀ j < m, (trueIdx.filter fun p =>
              decide ((occs.getD p default).clause = j)).length = 1 := by
            intro j hj
            rw [List.filter_filter]
            have hcongr : (List.range occs.length).filter
                (fun p => decide ((occs.getD p default).clause = j) && isTrue p) =
              (List.range occs.length).filter
                (fun p => decide ((occs.getD p default).clause = j) &&
                  Literal.eval σ (occs.getD p default).lit) := by
              apply List.filter_congr
              intro p hp
              rw [hisTrue_eq p (List.mem_range.mp hp)]
            rw [hcongr]
            exact hcl_one j hj
          have hsum_len : ∀ l : List ℕ, (∀ p ∈ l, (occs.getD p default).clause < m) →
              ((List.range m).map fun j =>
                (l.filter fun p => decide ((occs.getD p default).clause = j)).length).sum =
              l.length := by
            intro l
            induction l with
            | nil =>
              intro _
              simp [List.filter_nil]
            | cons p t iht =>
              intro hlt
              have hp_cl : (occs.getD p default).clause < m := hlt p List.mem_cons_self
              have hstep : ((List.range m).map fun j =>
                  ((p :: t).filter fun q => decide ((occs.getD q default).clause = j)).length) =
                (List.range m).map fun j =>
                  (if (occs.getD p default).clause = j then 1 else 0) +
                  (t.filter fun q => decide ((occs.getD q default).clause = j)).length := by
                apply List.map_congr_left
                intro j _
                simp only [List.filter_cons]
                by_cases he : (occs.getD p default).clause = j
                · simp only [he, decide_true, ↓reduceIte, List.length_cons, Nat.add_comm]
                · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              rw [hstep, List.sum_map_add, iht fun q hq => hlt q (List.mem_cons_of_mem p hq)]
              have hones : ((List.range m).map fun j =>
                  if (occs.getD p default).clause = j then 1 else 0).sum = 1 := by
                rw [show (List.range m).map (fun j =>
                    if (occs.getD p default).clause = j then 1 else 0) =
                  (List.range m).map (fun j =>
                    if j = (occs.getD p default).clause then 1 else 0) from
                  List.map_congr_left fun j _ => by
                    by_cases h : j = (occs.getD p default).clause <;> simp [h, eq_comm]]
                have hcount : ∀ l : List ℕ, ∀ a : ℕ,
                    (l.map fun j => if j = a then 1 else 0).sum = l.count a := by
                  intro ls a
                  induction ls with
                  | nil => simp
                  | cons x xs ihx =>
                    simp only [List.map_cons, List.sum_cons, List.count_cons, ihx, beq_iff_eq]
                    split_ifs <;> omega
                rw [hcount, List.count_range]
                simp only [hp_cl, ↓reduceIte]
              rw [hones, List.length_cons, Nat.add_comm]
          have htrue_cl : ∀ p ∈ trueIdx, (occs.getD p default).clause < m := by
            intro p hp
            exact (occurrence_valid hsyn (List.mem_range.mp (List.mem_filter.mp hp).1)).1
          rw [← hsum_len trueIdx htrue_cl]
          have hall1 : (List.range m).map (fun j =>
              (trueIdx.filter fun p => decide ((occs.getD p default).clause = j)).length) =
            List.replicate m 1 := by
            apply List.ext_getElem
            · simp
            · intro j hj _
              simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
              exact hpart j (by simpa using hj)
          rw [hall1, List.sum_replicate, smul_eq_mul, mul_one]
        have hfalse_len : falseIdx.length = 2 * m := by
          have hadd : ∀ l : List ℕ, (l.filter isTrue).length +
              (l.filter fun p => !isTrue p).length = l.length := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ihx =>
              simp only [List.filter_cons]
              cases isTrue x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                ↓reduceIte, List.length_cons] <;> omega
          have hteq : trueIdx.length + falseIdx.length = (List.range occs.length).length :=
            hadd (List.range occs.length)
          rw [List.length_range, hoccs_len] at hteq
          omega
        let STrue : List (ℕ × (ℕ × ℕ)) :=
          trueIdx.map fun p => (p, (p, (occs.getD p default).clause))
        let SFalse : List (ℕ × (ℕ × ℕ)) :=
          falseIdx.zipIdx.map fun pu => (pu.1, (nextOcc occs pu.1, m + pu.2))
        refine ⟨STrue ++ SFalse, ?_, ?_, ?_, ?_⟩
        · -- Every triple in `S` is in `(satToThreeDMCore φ).triples`
          intro t ht
          simp only [List.mem_append] at ht ⊢
          rcases ht with h1 | h2
          · left
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩
          · right
            obtain ⟨⟨p, u⟩, hpu, rfl⟩ := List.mem_map.mp h2
            have hget : falseIdx[u]? = some p := List.mem_zipIdx_iff_getElem?.mp hpu
            have hlt : u < falseIdx.length := (List.getElem?_eq_some_iff.mp hget).1
            have hpeq : falseIdx[u] = p := (List.getElem?_eq_some_iff.mp hget).2
            have hp_mem : p ∈ falseIdx := hpeq ▸ List.getElem_mem hlt
            have hu_lt : u < 2 * m := by omega
            exact List.mem_flatMap.mpr ⟨p, (List.mem_filter.mp hp_mem).1,
              List.mem_map.mpr ⟨u, List.mem_range.mpr hu_lt, rfl⟩⟩
        · -- W-projection is a permutation of `List.range occs.length`
          rw [List.map_append]
          have h1 : STrue.map Prod.fst = trueIdx := by
            simp [STrue, List.map_map, Function.comp_def]
          have h2 : SFalse.map Prod.fst = falseIdx := by
            simp only [SFalse, List.map_map, Function.comp_def]
            exact List.zipIdx_map_fst 0 falseIdx
          rw [h1, h2]
          exact perm_range_of_nodup_lt (by simp only [List.length_append]; omega)
            (List.nodup_append.mpr ⟨List.Nodup.filter _ List.nodup_range,
              List.Nodup.filter _ List.nodup_range, fun a ha b hb hab => by
                subst hab
                have h1' := (List.mem_filter.mp ha).2
                have h2' := (List.mem_filter.mp hb).2
                simp [h1'] at h2'⟩)
            (fun x hx => by
              rcases List.mem_append.mp hx with h | h <;>
                exact List.mem_range.mp (List.mem_filter.mp h).1)
        · -- X-projection is a permutation of `List.range occs.length`
          rw [List.map_append]
          have h1 : STrue.map (fun t => t.2.1) = trueIdx := by
            simp [STrue, List.map_map, Function.comp_def]
          have h2 : SFalse.map (fun t => t.2.1) = falseIdx.map (nextOcc occs) := by
            simp only [SFalse, List.map_map, Function.comp_def]
            conv_rhs => rw [← List.zipIdx_map_fst 0 falseIdx, List.map_map]
            rfl
          rw [h1, h2]
          apply perm_range_of_nodup_lt
          · simp only [List.length_append, List.length_map]; omega
          · rw [List.nodup_append]
            refine ⟨List.Nodup.filter _ List.nodup_range, ?_, ?_⟩
            · rw [List.nodup_map_iff_inj_on (List.Nodup.filter _ List.nodup_range)]
              intro a ha b hb heq
              exact nextOcc_injOn (List.mem_range.mp (List.mem_filter.mp ha).1)
                (List.mem_range.mp (List.mem_filter.mp hb).1) heq
            · intro a ha b hb hab
              subst hab
              obtain ⟨q, hq, hqa⟩ := List.mem_map.mp hb
              have hq_lt : q < occs.length := List.mem_range.mp (List.mem_filter.mp hq).1
              have hvar_eq : (occs.getD a default).lit.1 = (occs.getD q default).lit.1 := by
                rw [← hqa]; exact nextOcc_same_var hq_lt
              have ha_t : isTrue a = true := (List.mem_filter.mp ha).2
              have hq_f : isTrue q = false := by
                have := (List.mem_filter.mp hq).2; simpa using this
              dsimp only [isTrue] at ha_t hq_f
              rw [hvar_eq, hq_f] at ha_t
              exact Bool.false_ne_true ha_t
          · intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact List.mem_range.mp (List.mem_filter.mp h).1
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              exact nextOcc_lt (List.mem_range.mp (List.mem_filter.mp hq).1)
        · -- Y-projection is a permutation of `List.range occs.length`
          rw [List.map_append]
          have h1 : (STrue.map fun t => t.2.2).Perm (List.range m) := by
            apply perm_range_of_nodup_lt
            · simp [STrue, htrue_len]
            · rw [show STrue.map (fun t => t.2.2) =
                  trueIdx.map (fun p => (occs.getD p default).clause) by
                simp [STrue, List.map_map, Function.comp_def]]
              rw [List.nodup_map_iff_inj_on (List.Nodup.filter _ List.nodup_range)]
              intro a ha b hb hcl_eq
              by_contra hne
              set j := (occs.getD a default).clause
              have hj : j < m :=
                (occurrence_valid hsyn (List.mem_range.mp (List.mem_filter.mp ha).1)).1
              have hfilt := hcl_one j hj
              have ha_f : a ∈ (List.range occs.length).filter (fun p =>
                  decide ((occs.getD p default).clause = j) &&
                  Literal.eval σ (occs.getD p default).lit) := by
                rw [List.mem_filter]
                have ha_lt := List.mem_range.mp (List.mem_filter.mp ha).1
                have ha_t : isTrue a = true := (List.mem_filter.mp ha).2
                exact ⟨List.mem_range.mpr ha_lt, by
                  rw [hisTrue_eq a ha_lt, ha_t]
                  simp only [j, decide_true, Bool.and_self]⟩
              have hb_f : b ∈ (List.range occs.length).filter (fun p =>
                  decide ((occs.getD p default).clause = j) &&
                  Literal.eval σ (occs.getD p default).lit) := by
                rw [List.mem_filter]
                have hb_lt := List.mem_range.mp (List.mem_filter.mp hb).1
                have hb_t : isTrue b = true := (List.mem_filter.mp hb).2
                exact ⟨List.mem_range.mpr hb_lt, by
                  rw [hisTrue_eq b hb_lt, hb_t, ← hcl_eq]
                  simp only [decide_true, Bool.and_self]⟩
              set fl := (List.range occs.length).filter (fun p =>
                decide ((occs.getD p default).clause = j) &&
                Literal.eval σ (occs.getD p default).lit)
              have hlen1 : fl.length = 1 := hfilt
              obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
              rw [hx, List.mem_singleton] at ha_f hb_f
              exact hne (ha_f.trans hb_f.symm)
            · intro j hj
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
              obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hp
              rw [← hqp]
              exact (occurrence_valid hsyn (List.mem_range.mp (List.mem_filter.mp hq).1)).1
          have h2 : SFalse.map (fun t => t.2.2) = (List.range (2 * m)).map (m + ·) := by
            simp only [SFalse, List.map_map, Function.comp_def]
            have hzip : falseIdx.zipIdx.map (fun x => m + x.2) =
                (List.range falseIdx.length).map (m + ·) := by
              rw [show (fun x : ℕ × ℕ => m + x.2) = (m + ·) ∘ Prod.snd from rfl, ← List.map_map,
                List.zipIdx_map_snd, List.range_eq_range']
            rw [hzip, hfalse_len]
          rw [h2, hoccs_len, show 3 * m = m + 2 * m by omega, List.range_add]
          exact h1.append_right _
      · -- Converse: matching `S` for `satToThreeDMCore φ` → 1-in-3 assignment `σ`
        rintro ⟨S, hsub, hW, hX, hY⟩
        dsimp only at hsub hW hX hY
        have hlenS : S.length = occs.length := by
          have := hW.length_eq; simpa using this
        have hW_nodup : (S.map Prod.fst).Nodup := hW.nodup_iff.mpr List.nodup_range
        have hX_nodup : (S.map fun t => t.2.1).Nodup := hX.nodup_iff.mpr List.nodup_range
        have hY_nodup : (S.map fun t => t.2.2).Nodup := hY.nodup_iff.mpr List.nodup_range
        -- Unique triple in `S` with first coordinate `p < occs.length`.
        have hex_triple : ∀ p < occs.length, ∃ t ∈ S, t.1 = p := by
          intro p hp
          have hmem : p ∈ S.map Prod.fst := hW.mem_iff.mpr (List.mem_range.mpr hp)
          exact List.mem_map.mp hmem
        have huniq_W : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁ = t₂ := by
          intro t₁ ht₁ t₂ ht₂ h12
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
          have hij : i = j := by
            have := (List.nodup_iff_injective_getElem.mp hW_nodup)
              (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using h12)
            exact Fin.mk.inj this
          subst hij; rfl
        have huniq_X : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.2.1 = t₂.2.1 → t₁ = t₂ := by
          intro t₁ ht₁ t₂ ht₂ h12
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
          have hij : i = j := by
            have := (List.nodup_iff_injective_getElem.mp hX_nodup)
              (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using h12)
            exact Fin.mk.inj this
          subst hij; rfl
        have huniq_Y : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.2.2 = t₂.2.2 → t₁ = t₂ := by
          intro t₁ ht₁ t₂ ht₂ h12
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
          have hij : i = j := by
            have := (List.nodup_iff_injective_getElem.mp hY_nodup)
              (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using h12)
            exact Fin.mk.inj this
          subst hij; rfl
        -- Define `tr p`, `π p`, `y p` using `Classical.choose`.
        let tr : ℕ → ℕ × (ℕ × ℕ) := fun p =>
          if h : p < occs.length then Classical.choose (hex_triple p h) else (0, (0, 0))
        have htr_mem : ∀ {p}, p < occs.length → tr p ∈ S := fun {p} hp => by
          dsimp only [tr]; simp only [hp, ↓reduceDIte]
          exact (Classical.choose_spec (hex_triple p hp)).1
        have htr_fst : ∀ {p}, p < occs.length → (tr p).1 = p := fun {p} hp => by
          dsimp only [tr]; simp only [hp, ↓reduceDIte]
          exact (Classical.choose_spec (hex_triple p hp)).2
        let π : ℕ → ℕ := fun p => (tr p).2.1
        let y : ℕ → ℕ := fun p => (tr p).2.2
        have htr_class : ∀ {p}, p < occs.length →
            (π p = p ∧ y p = (occs.getD p default).clause) ∨
            (π p = nextOcc occs p ∧ m ≤ y p) := by
          intro p hp
          have hmS := hsub (tr p) (htr_mem hp)
          simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hmS
          rcases hmS with ⟨p', _, hEq⟩ | ⟨p', _, u, _, hEq⟩
          · have hp' : p' = p := by
              have := congrArg Prod.fst hEq; simpa [htr_fst hp] using this
            rw [hp'] at hEq
            left
            exact ⟨by have := congrArg (fun t => t.2.1) hEq; simpa [π] using this.symm,
              by have := congrArg (fun t => t.2.2) hEq; simpa [y] using this.symm⟩
          · have hp' : p' = p := by
              have := congrArg Prod.fst hEq; simpa [htr_fst hp] using this
            rw [hp'] at hEq
            right
            refine ⟨by have := congrArg (fun t => t.2.1) hEq; simpa [π] using this.symm, ?_⟩
            have hy : y p = m + u := by
              have := congrArg (fun t => t.2.2) hEq; simpa [y] using this.symm
            omega
        have hπ_inj : ∀ a b, a < occs.length → b < occs.length → π a = π b → a = b := by
          intro a b ha hb hab
          have heq := huniq_X (tr a) (htr_mem ha) (tr b) (htr_mem hb) hab
          rw [← htr_fst ha, ← htr_fst hb, heq]
        have hπ_step : ∀ p < occs.length, π p = p ∨ π p = nextOcc occs p := fun p hp =>
          (htr_class hp).imp And.left And.left
        -- Consistency of `y p < m` across occurrences of the same variable!
        have hcons : ∀ {p₁ p₂}, p₁ < occs.length → p₂ < occs.length →
            (occs.getD p₁ default).lit.1 = (occs.getD p₂ default).lit.1 →
            (y p₁ < m ↔ y p₂ < m) := by
          intro p₁ p₂ hp₁ hp₂ hvar
          by_cases heq : p₁ = p₂
          · subst heq; rfl
          · have hne1 : nextOcc occs p₁ ≠ p₁ :=
              nextOcc_ne_self_of_exists_ne hp₁
                (mem_sameVarIndices_iff.mpr ⟨hp₂, hvar.symm⟩) (Ne.symm heq)
            have hne2 : nextOcc occs p₂ ≠ p₂ :=
              nextOcc_ne_self_of_exists_ne hp₂
                (mem_sameVarIndices_iff.mpr ⟨hp₁, hvar⟩) heq
            have hiff1 : y p₁ < m ↔ π p₁ = p₁ := by
              rcases htr_class hp₁ with ⟨hπ1, hy1⟩ | ⟨hπ1, hy1⟩
              · exact ⟨fun _ => hπ1, fun _ => hy1 ▸ (occurrence_valid hsyn hp₁).1⟩
              · exact ⟨fun h => absurd h (Nat.not_lt.mpr hy1),
                  fun h => absurd (hπ1.symm.trans h) hne1⟩
            have hiff2 : y p₂ < m ↔ π p₂ = p₂ := by
              rcases htr_class hp₂ with ⟨hπ2, hy2⟩ | ⟨hπ2, hy2⟩
              · exact ⟨fun _ => hπ2, fun _ => hy2 ▸ (occurrence_valid hsyn hp₂).1⟩
              · exact ⟨fun h => absurd h (Nat.not_lt.mpr hy2),
                  fun h => absurd (hπ2.symm.trans h) hne2⟩
            rw [hiff1, hiff2]
            exact cycle_fixed_iff hπ_inj hπ_step hp₁ hp₂ hvar
        -- Define truth assignment `σ`.
        classical
        let σ : ℕ → Bool := fun v =>
          decide (∃ p, ∃ _ : p < occs.length, (occs.getD p default).lit.1 = v ∧ y p < m)
        have hσ_iff : ∀ {p}, p < occs.length →
            (σ (occs.getD p default).lit.1 = true ↔ y p < m) := by
          intro p hp
          simp only [σ, decide_eq_true_eq]
          constructor
          · rintro ⟨q, hq, hqv, hqy⟩
            exact (hcons hq hp hqv).mp hqy
          · intro hpy
            exact ⟨p, hp, rfl, hpy⟩
        refine ⟨σ, (CNF.evalOne_eq_true_iff σ φ).mpr fun c hc => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        rw [Clause.evalOne_eq_true_iff, ← countP_occurrences_clause j hj]
        -- Show the filtered occurrence list for clause `j` is a singleton `{p}`!
        have hj_mem : j ∈ S.map (fun t => t.2.2) :=
          hY.mem_iff.mpr (List.mem_range.mpr (by omega))
        obtain ⟨t₀, ht₀S, ht₀y⟩ := List.mem_map.mp hj_mem
        have hp₀_lt : t₀.1 < occs.length :=
          List.mem_range.mp (hW.mem_iff.mp (List.mem_map_of_mem ht₀S))
        set p₀ := t₀.1
        have htr_p0 : tr p₀ = t₀ := huniq_W (tr p₀) (htr_mem hp₀_lt) t₀ ht₀S (htr_fst hp₀_lt)
        have hyp0 : y p₀ = j := by dsimp only [y]; rw [htr_p0]; exact ht₀y
        have hcl_p0 : (occs.getD p₀ default).clause = j := by
          rcases htr_class hp₀_lt with ⟨_, hy⟩ | ⟨_, hy⟩
          · omega
          · omega
        have hfilt_eq : ((List.range occs.length).filter fun p =>
            decide ((occs.getD p default).clause = j) &&
            Literal.eval σ (occs.getD p default).lit) = [p₀] := by
          have hnodup : ((List.range occs.length).filter fun p =>
              decide ((occs.getD p default).clause = j) &&
              Literal.eval σ (occs.getD p default).lit).Nodup :=
            List.Nodup.filter _ List.nodup_range
          have hiff : ∀ p, p ∈ ((List.range occs.length).filter fun p =>
              decide ((occs.getD p default).clause = j) &&
              Literal.eval σ (occs.getD p default).lit) ↔ p = p₀ := by
            intro p
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hp, hcl_p, hev⟩
              have hpol : (occs.getD p default).lit.2 = true := (occurrence_valid hsyn hp).2.2.2
              simp only [Literal.eval, hpol, beq_true] at hev
              have hylt : y p < m := (hσ_iff hp).mp hev
              have hyp : y p = j := by
                rcases htr_class hp with ⟨_, hy⟩ | ⟨_, hy⟩
                · omega
                · omega
              have hteq := huniq_Y (tr p) (htr_mem hp) (tr p₀) (htr_mem hp₀_lt)
                (hyp.trans hyp0.symm)
              rw [← htr_fst hp, ← htr_fst hp₀_lt, hteq]
            · rintro rfl
              refine ⟨hp₀_lt, hcl_p0, ?_⟩
              have hpol : (occs.getD p₀ default).lit.2 = true :=
                (occurrence_valid hsyn hp₀_lt).2.2.2
              simp only [Literal.eval, hpol, beq_true]
              exact (hσ_iff hp₀_lt).mpr (by omega)
          have hperm := (List.perm_ext_iff_of_nodup hnodup (List.nodup_singleton p₀)).mpr
            (fun p => by rw [hiff, List.mem_singleton])
          exact List.Perm.eq_singleton hperm
        rw [hfilt_eq, List.length_singleton]
  · simp only [hsyn, Bool.false_eq_true, ↓reduceIte, false_and, false_iff]
    rintro ⟨S, hsub, hW, _, _⟩
    have hlen : S.length = 1 := by have := hW.length_eq; simpa using this
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlen
    have := hsub t (by rw [ht]; exact List.mem_singleton_self t)
    exact List.not_mem_nil this

/-! ### Polynomial-time computability of `satToThreeDM` -/

/-- `sameVarIndices` is computable in polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_sameVarIndices :
    ComputableInPolyTime (fun x : List (Occurrence ℕ) × ℕ => sameVarIndices x.1 x.2)
      (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary)
      (encList encUnary) := by
  unfold sameVarIndices
  have hrange0 : ComputableInPolyTime
      (fun x : List (Occurrence ℕ) × ℕ => List.range x.1.length)
      (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary)
      (encList encUnary) := by fun_prop
  refine ComputableInPolyTime.filterWithInput hrange0 ?_
  have h1 : ComputableInPolyTime
      (fun q : (List (Occurrence ℕ) × ℕ) × ℕ => (q.1.1.getD q.2 default).lit.1)
      (encPair (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary) encUnary)
      encNat := by fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (List (Occurrence ℕ) × ℕ) × ℕ => (q.1.1.getD q.1.2 default).lit.1)
      (encPair (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary) encUnary)
      encNat := by fun_prop
  exact ComputableInPolyTime.beq h1 h2

/-- `nextOcc` is computable in polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_nextOcc :
    ComputableInPolyTime (fun x : List (Occurrence ℕ) × ℕ => nextOcc x.1 x.2)
      (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary) encUnary := by
  unfold nextOcc
  have hafter : ComputableInPolyTime
      (fun x : List (Occurrence ℕ) × ℕ =>
        (sameVarIndices x.1 x.2).filter fun r => decide (x.2 < r))
      (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary)
      (encList encUnary) :=
    ComputableInPolyTime.filterWithInput computableInPolyTime_sameVarIndices (by fun_prop)
  have happ : ComputableInPolyTime
      (fun x : List (Occurrence ℕ) × ℕ =>
        ((sameVarIndices x.1 x.2).filter fun r => decide (x.2 < r)) ++ sameVarIndices x.1 x.2)
      (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary)
      (encList encUnary) :=
    (ComputableInPolyTime.listAppend encUnary).comp
      (hafter.prod computableInPolyTime_sameVarIndices)
  exact ComputableInPolyTime.listHeadDWithInput happ (by fun_prop)

/-- `satToThreeDMCore` is computable in polynomial time. -/
private theorem computableInPolyTime_satToThreeDMCore :
    ComputableInPolyTime satToThreeDMCore encCNF encThreeDM := by
  unfold satToThreeDMCore
  have hoccs : ComputableInPolyTime (occurrences (V := ℕ)) encCNF
      (encList (Cslib.Logic.PL.encOccurrence encNat)) :=
    Cslib.Logic.PL.computableInPolyTime_occurrences encNat
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ => (occurrences φ).length) encCNF encUnary := by
    fun_prop
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ => List.range (occurrences φ).length)
      encCNF (encList encUnary) := by fun_prop
  have htrue : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range (occurrences φ).length).map fun p =>
        (p, (p, ((occurrences φ).getD p default).clause)))
      encCNF (encList (encPair encUnary (encPair encUnary encUnary))) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hcl : ComputableInPolyTime
        (fun q : CNF ℕ × ℕ => ((occurrences q.1).getD q.2 default).clause)
        (encPair encCNF encUnary) encUnary := by fun_prop
    exact (ComputableInPolyTime.snd encCNF encUnary).prod
      ((ComputableInPolyTime.snd encCNF encUnary).prod hcl)
  have hfalse : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range (occurrences φ).length).flatMap fun p =>
        (List.range (2 * φ.length)).map fun u =>
          (p, (nextOcc (occurrences φ) p, φ.length + u)))
      encCNF (encList (encPair encUnary (encPair encUnary encUnary))) := by
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    have h2m : ComputableInPolyTime (fun q : CNF ℕ × ℕ => List.range (2 * q.1.length))
        (encPair encCNF encUnary) (encList encUnary) := by fun_prop
    refine ComputableInPolyTime.mapWithInput h2m ?_
    have harg : ComputableInPolyTime
        (fun r : (CNF ℕ × ℕ) × ℕ => (occurrences r.1.1, r.1.2))
        (encPair (encPair encCNF encUnary) encUnary)
        (encPair (encList (Cslib.Logic.PL.encOccurrence encNat)) encUnary) := by fun_prop
    have hnx : ComputableInPolyTime
        (fun r : (CNF ℕ × ℕ) × ℕ => nextOcc (occurrences r.1.1) r.1.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary :=
      computableInPolyTime_nextOcc.comp harg
    have hadd : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × ℕ => r.1.1.length + r.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary := by fun_prop
    have hp : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × ℕ => r.1.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary := by fun_prop
    exact hp.prod (hnx.prod hadd)
  have htriples : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        ((List.range (occurrences φ).length).map fun p =>
          (p, (p, ((occurrences φ).getD p default).clause))) ++
        ((List.range (occurrences φ).length).flatMap fun p =>
          (List.range (2 * φ.length)).map fun u =>
            (p, (nextOcc (occurrences φ) p, φ.length + u))))
      encCNF (encList (encPair encUnary (encPair encUnary encUnary))) :=
    (ComputableInPolyTime.listAppend (encPair encUnary (encPair encUnary encUnary))).comp
      (htrue.prod hfalse)
  exact computableInPolyTime_threeDM_mk.comp (ComputableInPolyTime.prod hlen htriples)

/-- `satToThreeDM` is computable in polynomial time. -/
private theorem computableInPolyTime_satToThreeDM :
    ComputableInPolyTime satToThreeDM encCNF encThreeDM := by
  unfold satToThreeDM
  refine ComputableInPolyTime.ite'
    PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck ?_
    (ComputableInPolyTime.const (⟨1, []⟩ : ThreeDMInstance))
  exact ComputableInPolyTime.ite' (by fun_prop)
    (ComputableInPolyTime.const (⟨1, [(0, (0, 0))]⟩ : ThreeDMInstance))
    computableInPolyTime_satToThreeDMCore

/-- `PositiveOneInExactThreeSATThree` polynomial-time reduces to `ThreeDM`. -/
private theorem polyTimeReducible_oneInThreeSAT_threeDM :
    PolyTimeReducible encCNF encThreeDM PositiveOneInExactThreeSATThree ThreeDM :=
  ⟨satToThreeDM, computableInPolyTime_satToThreeDM, satToThreeDM_mem_iff⟩

/-- 3-Dimensional Matching (`3DM`) with unary coordinates is NP-hard. -/
theorem ThreeDM_npHard : NPHard encThreeDM ThreeDM :=
  PositiveOneInExactThreeSATThree_npHard.trans polyTimeReducible_oneInThreeSAT_threeDM

end Papers.arxiv_1510_00958
