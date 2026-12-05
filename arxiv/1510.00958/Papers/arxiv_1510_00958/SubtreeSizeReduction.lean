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

public import Papers.arxiv_1510_00958.KPwT
public import Papers.arxiv_1510_00958.DepthPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
import Papers.arxiv_1510_00958.NMTSBase

/-!
# Unified Tree Reduction & Forward Correctness (`arXiv:1510.00958`, §3.1.3 & Cor. 3.2)

This module constructs the unified pseudo-polynomial transformation `kpwtToTreeSHD k full I`
from `KPwT k` to synchronized `(size, (height, depth))` triples for both general `k`-ary trees
(`full = false`, Section 3.1.3) and full `k`-ary trees (`full = true`, Corollary 3.2).

## Main definitions

* `ceilPowStep`, `ceilPowTriple`: unary-computable smallest `k`-power `≥ n`.
* `isValidKPwTForTree`: polynomial-time structural validity check for `KPwT` instances.
* `kpwtToTreeSHD`: unified pseudo-polynomial reduction outputting synchronized
  `(size, (height, depth))` triples.

## Main results

* `kpwtToTreeSHD_forward`: every YES-instance of `KPwT k` yields a realizing (`k`-ary / full
  `k`-ary) tree whose `sizeHeightDepths` permutes `kpwtToTreeSHD k full I`.
* `kpwtToTreeSHD_converse`: any `k`-ary tree whose `subtreeSizes` permutes the first projection of
  `kpwtToTreeSHD k full I` witnesses `I ∈ KPwT k`.
* `computableInPolyTime_kpwtToTreeSHD`, `length_encKPwT_le_kpwtToTreeSHD_sizes`,
  `tripleListMax_kpwtToTreeSHD_le`.
* `SubtreeSizeRealizable_stronglyNPComplete`, `SubtreeSizeRealizable_npComplete` (Section 3.1.3).
* `FullSubtreeSizeRealizable_stronglyNPComplete`, `FullSubtreeSizeRealizable_npComplete`
  (Corollary 3.2).
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Unary-computable smallest power of `k` above `n` -/

/-- One step of `ceilPowTriple`: while `p < bound`, increment exponent `e` and multiply `p` by
`k`. -/
@[expose] def ceilPowStep (k : ℕ) (st : ℕ × (ℕ × ℕ)) (_ : ℕ) : ℕ × (ℕ × ℕ) :=
  if st.2.2 < st.1 then (st.1, (st.2.1 + 1, k * st.2.2)) else st

/-- Compute `(n, (e, k^e))` where `e` is minimal with `n ≤ k^e` (for `k ≥ 2`, `n ≥ 1`). -/
@[expose] def ceilPowTriple (k n : ℕ) : ℕ × (ℕ × ℕ) :=
  (List.range n).foldl (ceilPowStep k) (n, (0, 1))

private theorem ceilPowStep_inv {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∀ t ≤ n,
      let st := (List.range t).foldl (ceilPowStep k) (n, (0, 1))
      st.1 = n ∧
      st.2.2 = k ^ st.2.1 ∧
      st.2.1 ≤ t ∧
      st.2.2 ≤ k * n ∧
      (st.2.2 < n → st.2.1 = t) ∧
      (st.2.1 = 0 ∨ k ^ (st.2.1 - 1) < n) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil, pow_zero]
    exact ⟨trivial, trivial, le_rfl, by nlinarith, fun _ => trivial, Or.inl trivial⟩
  | succ t iht =>
    intro ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := iht (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range t).foldl (ceilPowStep k) (n, (0, 1))
    unfold ceilPowStep
    by_cases hlt : st.2.2 < st.1
    · simp only [hlt, ↓reduceIte]
      have hst_lt : st.2.2 < n := by omega
      have heq_t : st.2.1 = t := h5 hst_lt
      refine ⟨h1, by rw [h2, pow_succ'], by omega, by nlinarith, fun _ => by omega,
        Or.inr (by simpa [h2] using hst_lt)⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨h1, h2, by omega, h4, fun h => absurd (by omega : st.2.2 < st.1) hlt, h6⟩

/-- Exact specification of `ceilPowTriple k n` for `k ≥ 2` and `n ≥ 1`. -/
theorem ceilPowTriple_spec {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let e := (ceilPowTriple k n).2.1
    let p := (ceilPowTriple k n).2.2
    p = k ^ e ∧ n ≤ p ∧ p ≤ k * n ∧ e ≤ n ∧ (e = 0 ∨ k ^ (e - 1) < n) := by
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := ceilPowStep_inv hk hn n le_rfl
  have hge : n ≤ (ceilPowTriple k n).2.2 := by
    by_contra hlt
    push Not at hlt
    change ((List.range n).foldl (ceilPowStep k) (n, (0, 1))).2.2 < n at hlt
    have heq : ((List.range n).foldl (ceilPowStep k) (n, (0, 1))).2.1 = n := h5 hlt
    have hpow : n < k ^ n := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hk n)
    rw [h2, heq] at hlt
    omega
  exact ⟨h2, hge, h4, h3, h6⟩

/-- `ceilPowTriple k` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_ceilPowTriple {k : ℕ} (hk : 2 ≤ k) :
    ComputableInPolyTime (ceilPowTriple k) encUnary
      (encPair encUnary (encPair encUnary encUnary)) := by
  let encSt : (ℕ × (ℕ × ℕ)) ↪ List Bool := encPair encUnary (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × ℕ => ceilPowStep k p.1 p.2)
      (encPair encSt encUnary) encSt := by
    unfold ceilPowStep
    have hst : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1)
        (encPair encSt encUnary) encSt := ComputableInPolyTime.fst encSt encUnary
    have hn : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.1)
        (encPair encSt encUnary) encUnary :=
      (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hst
    have hep : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.2)
        (encPair encSt encUnary) (encPair encUnary encUnary) :=
      (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hst
    have he : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.2.1)
        (encPair encSt encUnary) encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp hep
    have hp : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.2.2)
        (encPair encSt encUnary) encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp hep
    have hcond : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => decide (p.1.2.2 < p.1.1))
        (encPair encSt encUnary) encBool :=
      ComputableInPolyTime.unary_lt' hp hn
    have hnext : ComputableInPolyTime
        (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1.1, (p.1.2.1 + 1, k * p.1.2.2)))
        (encPair encSt encUnary) encSt :=
      hn.prod ((ComputableInPolyTime.unary_add' he (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hp))
    have hite := ComputableInPolyTime.ite' hcond hnext hst
    have heq : (fun p : (ℕ × (ℕ × ℕ)) × ℕ =>
          if decide (p.1.2.2 < p.1.1) = true then (p.1.1, (p.1.2.1 + 1, k * p.1.2.2)) else p.1) =
        (fun p : (ℕ × (ℕ × ℕ)) × ℕ =>
          if p.1.2.2 < p.1.1 then (p.1.1, (p.1.2.1 + 1, k * p.1.2.2)) else p.1) := by
      funext p; simp
    rwa [heq] at hite
  have hinit : ComputableInPolyTime (fun n : ℕ => (n, (0, 1))) encUnary encSt :=
    ComputableInPolyTime.id'.prod
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 1))
  have htake : ∀ (n i : ℕ), i ≤ n → (List.range n).take i = List.range i := by
    intro n i hi
    apply List.ext_getElem
    · simp [Nat.min_eq_left hi]
    · intro j hj _
      simp
  have hst_len : ∀ (n i : ℕ), i ≤ n →
      (encSt (((List.range n).take i).foldl (ceilPowStep k) (n, (0, 1)))).length ≤
        (k + 5) * n + 8 := by
    intro n i hi
    rw [htake n i hi]
    have hu : ∀ m : ℕ, (encUnary m).length = m := fun _ => List.length_replicate
    cases n with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.range_zero, List.foldl_nil]
      change (encPair encUnary (encPair encUnary encUnary) (0, (0, 1))).length ≤ 8
      rw [length_encPair, length_encPair]
      simp only [hu]
      omega
    | succ n' =>
      obtain ⟨h1, _, h3, h4, _, _⟩ := ceilPowStep_inv hk (Nat.succ_pos n') i hi
      set st := (List.range i).foldl (ceilPowStep k) (n' + 1, (0, 1))
      change (encPair encUnary (encPair encUnary encUnary) st).length ≤ _
      rw [length_encPair, length_encPair, hu, hu, hu]
      have hmul : k * (n' + 1) ≤ (k + 5) * (n' + 1) := by nlinarith
      nlinarith
  have hrange_len : ∀ n : ℕ, (encList encUnary (List.range n)).length ≤ 2 * n ^ 2 + n := by
    intro n
    have hb : ∀ x ∈ List.range n, (encUnary x).length ≤ n := fun x hx => by
      change (List.replicate x true).length ≤ n
      rw [List.length_replicate]
      exact (List.mem_range.mp hx).le
    have hle := length_encList_le encUnary (List.range n) hb
    rw [List.length_range] at hle
    calc (encList encUnary (List.range n)).length ≤ n * (2 * n + 1) := hle
      _ = 2 * n ^ 2 + n := by ring
  unfold ceilPowTriple
  exact ComputableInPolyTime.foldl (encA := encUnary) (encB := encSt)
    (encL := encList encUnary) (encBA := encPair encSt encUnary)
    (encS := encPair (encList encUnary) encSt)
    (encO := encOption (encPair (encList encUnary) encSt))
    (ComputableInPolyTime.unary_range' ComputableInPolyTime.id') hinit hstep
    (L := fun n => 4 * n ^ 2 + (2 * k + 15) * n + 25) (by fun_prop)
    (fun n => by
      have hu : (encUnary n).length = n := List.length_replicate
      rw [hu, List.length_range]; nlinarith)
    (fun n i hi => by
      have hu : (encUnary n).length = n := List.length_replicate
      rw [hu, length_encPair]
      have h1 := hst_len n i (by simp only [List.length_range] at hi; omega)
      have h2 : (encUnary ((List.range n)[i])).length ≤ n := by
        change (List.replicate (List.range n)[i] true).length ≤ n
        rw [List.length_replicate, List.getElem_range]
        simp only [List.length_range] at hi; omega
      nlinarith)
    (fun n i hi => by
      have hu : (encUnary n).length = n := List.length_replicate
      rw [hu, length_encPair]
      have h1 := hst_len n i (by simp only [List.length_range] at hi; omega)
      have h2 : (encList encUnary ((List.range n).drop i)).length ≤
          (encList encUnary (List.range n)).length :=
        length_encList_sublist encUnary (List.drop_sublist i _)
      have h3 := hrange_len n
      nlinarith)

/-! ### Unified `KPwT k` to `(size, (height, depth))` reduction (§3.1.3, Cor. 3.2, Cor. 5.1–5.3) -/

/-- Polynomial-time validity predicate for `KPwT` instances entering the tree reduction. -/
@[expose] def isValidKPwTForTree (k : ℕ) (I : KPwTInstance) : Bool :=
  (I.elems.length == k * I.targets.length) &&
  (I.elems.all fun x => decide (0 < x)) &&
  (I.targets.all fun b => decide (0 < b)) &&
  (I.elems.sum == I.targets.sum)

/-- Explicit boolean formula for `isValidKPwTForTree`. -/
theorem isValidKPwTForTree_eq_bool (k : ℕ) (I : KPwTInstance) :
    isValidKPwTForTree k I =
      ((I.elems.length == k * I.targets.length) &&
        (I.elems.all fun x => decide (0 < x)) &&
        (I.targets.all fun b => decide (0 < b)) &&
        (I.elems.sum == I.targets.sum)) := rfl

/-- Unfolding characterization of `isValidKPwTForTree`. -/
theorem isValidKPwTForTree_eq_true_iff (k : ℕ) (I : KPwTInstance) :
    isValidKPwTForTree k I = true ↔
      I.elems.length = k * I.targets.length ∧
      (∀ x ∈ I.elems, 0 < x) ∧
      (∀ b ∈ I.targets, 0 < b) ∧
      I.elems.sum = I.targets.sum := by
  simp only [isValidKPwTForTree, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  tauto

/-- Every YES-instance of `KPwT k` satisfies `isValidKPwTForTree k I = true`. -/
theorem isValidKPwTForTree_of_mem {k : ℕ} {I : KPwTInstance} (h : I ∈ KPwT k) :
    isValidKPwTForTree k I = true := by
  obtain ⟨hlen, hposE, hposT, groups, hgl, _, hpm, hsum⟩ := h
  rw [isValidKPwTForTree_eq_true_iff]
  refine ⟨hlen, hposE, hposT, ?_⟩
  rw [← hpm.sum_eq]
  have hfl_sum : ∀ gs : List (List ℕ), gs.flatten.sum = (gs.map List.sum).sum := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih => simp [List.flatten_cons, List.sum_append, ih]
  rw [hfl_sum]
  have heq : groups.map List.sum = I.targets := by
    apply List.ext_getElem
    · simp [hgl]
    · intro j hj _
      have hjm : j < I.targets.length := by simpa [hgl] using hj
      simp only [List.getElem_map]
      have h1 := hsum j hjm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < groups.length),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm] at h1
      exact h1
  rw [heq]

/-- Unified pseudo-polynomial reduction from `KPwT k` to synchronized `(size, (height, depth))`
triples for `k`-ary trees (`full = false`, Section 3.1.3) and full `k`-ary trees
(`full = true`, Corollary 3.2). -/
@[expose] def kpwtToTreeSHD (k : ℕ) (full : Bool) (I : KPwTInstance) : List (ℕ × (ℕ × ℕ)) :=
  if isValidKPwTForTree k I then
    if I.targets.length == 0 then
      [(1, (0, 0))]
    else
      let m := I.targets.length
      let scale := if full then k else 1
      let M₁ := maxValKPwT I
      let δ := scale * M₁
      let B := 4 * k * m * δ + 16
      let cpM := ceilPowTriple k B
      let h_base := cpM.2.1
      let M := cpM.2.2
      let h_c := if full then h_base + 1 else h_base
      let c_lo := if full then k * M + 1 else M
      let cpD := ceilPowTriple k m
      let d0 := cpD.2.1
      let P_pow := cpD.2.2
      let d := d0 + 1
      let m'' := P_pow - m
      let m' := k * m''
      let C_vals := I.elems.map (fun a => c_lo + scale * a) ++ List.replicate m' c_lo
      let P_vals := I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
        List.replicate m'' (k * c_lo + 1)
      let upper := (List.range d).flatMap fun t =>
        let q := d - 1 - t
        let step := min P_pow (k ^ q)
        let cnt := min P_pow (k ^ t)
        let gsum := ((List.range q).map fun j => k ^ j).sum
        (List.range cnt).map fun i =>
          (gsum + ((List.range step).map fun r => P_vals.getD (i * step + r) 0).sum,
            (d - t + h_c, t))
      let lower := C_vals.flatMap fun c =>
        (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
          (x.1, (x.2.1, x.2.2 + d))
      upper ++ lower
  else
    (0, (0, 0)) :: (I.elems ++ I.targets).map fun x => (x, (0, 0))

/-- Branch equation for `kpwtToTreeSHD` on invalid `KPwT` instances. -/
theorem kpwtToTreeSHD_of_invalid {k : ℕ} {full : Bool} {I : KPwTInstance}
    (h : isValidKPwTForTree k I = false) :
    kpwtToTreeSHD k full I = (0, (0, 0)) :: (I.elems ++ I.targets).map fun x => (x, (0, 0)) := by
  simp [kpwtToTreeSHD, h]

/-- Branch equation for `kpwtToTreeSHD` on valid empty `KPwT` instances. -/
theorem kpwtToTreeSHD_of_valid_empty {k : ℕ} {full : Bool} {I : KPwTInstance}
    (hv : isValidKPwTForTree k I = true) (hm : I.targets.length = 0) :
    kpwtToTreeSHD k full I = [(1, (0, 0))] := by
  simp [kpwtToTreeSHD, hv, hm]

/-- Branch equation for `kpwtToTreeSHD` on valid nonempty `KPwT` instances. -/
theorem kpwtToTreeSHD_of_valid_pos {k : ℕ} {full : Bool} {I : KPwTInstance}
    (hv : isValidKPwTForTree k I = true) (hm : I.targets.length ≠ 0) :
    kpwtToTreeSHD k full I =
      (let m := I.targets.length
      let scale := if full then k else 1
      let M₁ := maxValKPwT I
      let δ := scale * M₁
      let B := 4 * k * m * δ + 16
      let cpM := ceilPowTriple k B
      let h_base := cpM.2.1
      let M := cpM.2.2
      let h_c := if full then h_base + 1 else h_base
      let c_lo := if full then k * M + 1 else M
      let cpD := ceilPowTriple k m
      let d0 := cpD.2.1
      let P_pow := cpD.2.2
      let d := d0 + 1
      let m'' := P_pow - m
      let m' := k * m''
      let C_vals := I.elems.map (fun a => c_lo + scale * a) ++ List.replicate m' c_lo
      let P_vals := I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
        List.replicate m'' (k * c_lo + 1)
      let upper := (List.range d).flatMap fun t =>
        let q := d - 1 - t
        let step := min P_pow (k ^ q)
        let cnt := min P_pow (k ^ t)
        let gsum := ((List.range q).map fun j => k ^ j).sum
        (List.range cnt).map fun i =>
          (gsum + ((List.range step).map fun r => P_vals.getD (i * step + r) 0).sum,
            (d - t + h_c, t))
      let lower := C_vals.flatMap fun c =>
        (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
          (x.1, (x.2.1, x.2.2 + d))
      upper ++ lower) := by
  have hm0 : (I.targets.length == 0) = false := beq_eq_false_iff_ne.mpr hm
  simp [kpwtToTreeSHD, hv, hm0]

/-! ### Structural tree helpers for forward and converse proofs -/

/-- Shifting depths in `sizeHeightDepthsFrom d` equals mapping `d + ·` on the depth slot. -/
private theorem sizeHeightDepthsFrom_eq_map (d : ℕ) (t : RootedTree) :
    t.sizeHeightDepthsFrom d = t.sizeHeightDepths.map fun x => (x.1, (x.2.1, x.2.2 + d)) := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [RootedTree.sizeHeightDepths_eq_sizeHeightDepthsFrom,
      RootedTree.sizeHeightDepthsFrom_node, List.map_cons, List.map_flatMap, Nat.zero_add]
    congr 1
    apply List.flatMap_congr
    intro c hc
    rw [ih c hc (d + 1), ih c hc 1, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    omega

/-- Geometric sum equals the sum of `k ^ j` over `j ∈ List.range q`. -/
theorem sum_pow_range_eq_geomSum (k q : ℕ) :
    ((List.range q).map fun j => k ^ j).sum = geomSum k q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      geomSum_succ, ih]

/-- Build a full `k`-ary cap tree of height `q` whose leaves are `leafTree (i * k^q + r)`. -/
private def buildCap (k : ℕ) (leafTree : ℕ → RootedTree) : ℕ → ℕ → RootedTree
  | 0, i => leafTree i
  | q + 1, i => .node ((List.range k).map fun r => buildCap k leafTree q (k * i + r))

private theorem buildCap_spec {k : ℕ} (hk : 2 ≤ k) (leafTree : ℕ → RootedTree)
    (hH : ℕ) (full : Bool) (hleaf : ∀ i,
      (if full then (leafTree i).IsFullKary k else (leafTree i).IsKary k) ∧
      (leafTree i).height = hH) :
    ∀ (q i : ℕ),
      (if full then (buildCap k leafTree q i).IsFullKary k
        else (buildCap k leafTree q i).IsKary k) ∧
      (buildCap k leafTree q i).height = q + hH ∧
      (buildCap k leafTree q i).numNodes =
        geomSum k q + ((List.range (k ^ q)).map fun r => (leafTree (i * k ^ q +
          r)).numNodes).sum := by
  intro q
  induction q with
  | zero =>
    intro i
    simp only [buildCap, Nat.zero_add, geomSum_zero, pow_zero, Nat.mul_one, List.range_one,
      List.map_singleton, List.sum_singleton, Nat.add_zero]
    exact ⟨(hleaf i).1, (hleaf i).2, trivial⟩
  | succ q ih =>
    intro i
    have hne : ((List.range k).map fun r => buildCap k leafTree q (k * i + r)) ≠ [] := by
      simp; omega
    have hvalid_cap : if full then (buildCap k leafTree (q + 1) i).IsFullKary k
        else (buildCap k leafTree (q + 1) i).IsKary k := by
      cases full
      · simp only [Bool.false_eq_true, ↓reduceIte, buildCap, RootedTree.isKary_node,
          List.length_map, List.length_range]
        refine ⟨le_rfl, fun c hc => ?_⟩
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
        simpa using (ih (k * i + r)).1
      · simp only [↓reduceIte, buildCap, RootedTree.isFullKary_node,
          List.length_map, List.length_range]
        refine ⟨Or.inr trivial, fun c hc => ?_⟩
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
        simpa using (ih (k * i + r)).1
    have hht : (buildCap k leafTree (q + 1) i).height = q + 1 + hH := by
      rw [buildCap, RootedTree.height_node_of_ne_nil hne, List.map_map]
      have hconst : ((List.range k).map (RootedTree.height ∘ fun r =>
          buildCap k leafTree q (k * i + r))) = List.replicate k (q + hH) := by
        apply List.ext_getElem
        · simp
        · intro r hr _
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
            Function.comp_apply]
          exact (ih (k * i + r)).2.1
      rw [hconst]
      have hmax_rep : listMax (List.replicate k (q + hH)) = q + hH := by
        apply le_antisymm
        · rw [listMax_le_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]
        · exact le_listMax_of_mem (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      rw [hmax_rep]; omega
    have hnum : (buildCap k leafTree (q + 1) i).numNodes =
        geomSum k (q + 1) +
          ((List.range (k ^ (q + 1))).map fun r =>
            (leafTree (i * k ^ (q + 1) + r)).numNodes).sum := by
      rw [buildCap, RootedTree.numNodes_node, List.map_map]
      have hmap_eq : ((List.range k).map (RootedTree.numNodes ∘ fun r =>
          buildCap k leafTree q (k * i + r))) =
          (List.range k).map fun r =>
            geomSum k q + ((List.range (k ^ q)).map fun s =>
              (leafTree ((k * i + r) * k ^ q + s)).numNodes).sum := by
        apply List.map_congr_left
        intro r _
        exact (ih (k * i + r)).2.2
      rw [hmap_eq]
      have hadd_sum : ∀ l : List ℕ, ∀ f : ℕ → ℕ,
          (l.map fun r => geomSum k q + f r).sum = l.length * geomSum k q + (l.map f).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons a t ihl => simp [ihl, Nat.add_mul]; omega
      rw [hadd_sum, List.length_range]
      have hchunk : ∀ m : ℕ,
          ((List.range m).map fun r =>
            ((List.range (k ^ q)).map fun s =>
              (leafTree ((k * i + r) * k ^ q + s)).numNodes).sum).sum =
          ((List.range (m * k ^ q)).map fun s =>
            (leafTree (k * i * k ^ q + s)).numNodes).sum := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ihm]
          conv_rhs =>
            rw [Nat.add_mul, Nat.one_mul, List.range_add, List.map_append,
              List.sum_append, List.map_map]
          congr 1
          congr 1
          apply List.map_congr_left
          intro s _
          simp only [Function.comp_apply]
          congr 2; ring
      rw [hchunk k, geomSum_succ_eq_one_add_mul]
      have hpow : k * k ^ q = k ^ (q + 1) := (pow_succ' k q).symm
      rw [hpow]
      have hidx : ((List.range (k ^ (q + 1))).map fun s =>
          (leafTree (k * i * k ^ q + s)).numNodes) =
          (List.range (k ^ (q + 1))).map fun s => (leafTree (i * k ^ (q + 1) + s)).numNodes := by
        apply List.map_congr_left
        intro s _
        congr 2; rw [pow_succ']; ring
      rw [hidx]; omega
    exact ⟨hvalid_cap, hht, hnum⟩

private theorem buildCap_sizeHeightDepths_perm {k : ℕ} (hk : 2 ≤ k) (leafTree : ℕ → RootedTree)
    (hH : ℕ) (full : Bool) (hleaf : ∀ i,
      (if full then (leafTree i).IsFullKary k else (leafTree i).IsKary k) ∧
      (leafTree i).height = hH) :
    ∀ (q i t : ℕ),
      (buildCap k leafTree q i).sizeHeightDepthsFrom t |>.Perm
        (((List.range q).flatMap fun s =>
          (List.range (k ^ s)).map fun j =>
            (geomSum k (q - s) +
              ((List.range (k ^ (q - s))).map fun r =>
                (leafTree ((i * k ^ s + j) * k ^ (q - s) + r)).numNodes).sum,
              (q - s + hH, t + s))) ++
        ((List.range (k ^ q)).flatMap fun r =>
          (leafTree (i * k ^ q + r)).sizeHeightDepthsFrom (t + q))) := by
  intro q
  induction q with
  | zero =>
    intro i t
    simp [buildCap]
  | succ q ih =>
    intro i t
    have hsp := buildCap_spec hk leafTree hH full hleaf (q + 1) i
    rw [buildCap, RootedTree.sizeHeightDepthsFrom_node, List.flatMap_map]
    have hroot_n : (RootedTree.node ((List.range k).map fun r =>
        buildCap k leafTree q (k * i + r))).numNodes =
        geomSum k (q + 1) + ((List.range (k ^ (q + 1))).map fun r =>
          (leafTree (i * k ^ (q + 1) + r)).numNodes).sum := hsp.2.2
    have hroot_h : (RootedTree.node ((List.range k).map fun r =>
        buildCap k leafTree q (k * i + r))).height = q + 1 + hH := hsp.2.1
    rw [hroot_n, hroot_h]
    have hchild_perm : ((List.range k).flatMap fun r =>
        (buildCap k leafTree q (k * i + r)).sizeHeightDepthsFrom (t + 1)).Perm
        (((List.range k).flatMap fun r =>
          (List.range q).flatMap fun s =>
            (List.range (k ^ s)).map fun j =>
              (geomSum k (q - s) +
                ((List.range (k ^ (q - s))).map fun u =>
                  (leafTree (((k * i + r) * k ^ s + j) * k ^ (q - s) + u)).numNodes).sum,
                (q - s + hH, t + 1 + s))) ++
        ((List.range k).flatMap fun r =>
          (List.range (k ^ q)).flatMap fun u =>
            (leafTree ((k * i + r) * k ^ q + u)).sizeHeightDepthsFrom (t + 1 + q))) := by
      have haux : ∀ (rs : List ℕ),
          (rs.flatMap fun r =>
            (buildCap k leafTree q (k * i + r)).sizeHeightDepthsFrom (t + 1)).Perm
          ((rs.flatMap fun r =>
            (List.range q).flatMap fun s =>
              (List.range (k ^ s)).map fun j =>
                (geomSum k (q - s) +
                  ((List.range (k ^ (q - s))).map fun u =>
                    (leafTree (((k * i + r) * k ^ s + j) * k ^ (q - s) + u)).numNodes).sum,
                  (q - s + hH, t + 1 + s))) ++
          (rs.flatMap fun r =>
            (List.range (k ^ q)).flatMap fun u =>
              (leafTree ((k * i + r) * k ^ q + u)).sizeHeightDepthsFrom (t + 1 + q))) := by
        intro rs
        induction rs with
        | nil => simp
        | cons r rs ihr =>
          simp only [List.flatMap_cons]
          refine ((ih (k * i + r) (t + 1)).append ihr).trans ?_
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc, ← List.append_assoc]
          refine List.Perm.append_right _ List.perm_append_comm
      exact haux (List.range k)
    have hswap : ∀ (A B : List ℕ) (f : ℕ → ℕ → List (ℕ × (ℕ × ℕ))),
        (A.flatMap fun r => B.flatMap fun s => f r s).Perm
          (B.flatMap fun s => A.flatMap fun r => f r s) := by
      intro A
      induction A with
      | nil =>
        intro B f
        simp only [List.flatMap_nil]
        have hnil : (B.flatMap fun _ => ([] : List (ℕ × (ℕ × ℕ)))) = [] := by
          induction B with | nil => rfl | cons _ _ ihb => simp [ihb]
        rw [hnil]
      | cons a as iha =>
        intro B f
        simp only [List.flatMap_cons]
        refine (List.Perm.append_left _ (iha B f)).trans ?_
        clear iha
        induction B with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.flatMap_cons]
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left _ ?_
          refine (List.Perm.trans ?_ (List.Perm.append_left _ ihb))
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
    have hmerge_inner : ∀ (s : ℕ),
        ((List.range k).flatMap fun r =>
          (List.range (k ^ s)).map fun j =>
            (geomSum k (q - s) +
              ((List.range (k ^ (q - s))).map fun u =>
                (leafTree (((k * i + r) * k ^ s + j) * k ^ (q - s) + u)).numNodes).sum,
              (q - s + hH, t + 1 + s))) =
        (List.range (k ^ (s + 1))).map fun j =>
          (geomSum k (q - s) +
            ((List.range (k ^ (q - s))).map fun u =>
              (leafTree ((i * k ^ (s + 1) + j) * k ^ (q - s) + u)).numNodes).sum,
            (q - s + hH, t + (s + 1))) := by
      intro s
      have haux : ∀ m : ℕ,
          ((List.range m).flatMap fun r =>
            (List.range (k ^ s)).map fun j =>
              (geomSum k (q - s) +
                ((List.range (k ^ (q - s))).map fun u =>
                  (leafTree (((k * i + r) * k ^ s + j) * k ^ (q - s) + u)).numNodes).sum,
                (q - s + hH, t + 1 + s))) =
          (List.range (m * k ^ s)).map fun j =>
            (geomSum k (q - s) +
              ((List.range (k ^ (q - s))).map fun u =>
                (leafTree ((k * i * k ^ s + j) * k ^ (q - s) + u)).numNodes).sum,
              (q - s + hH, t + 1 + s)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihm]
          conv_rhs =>
            rw [Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.map_map]
          congr 1
          apply List.map_congr_left
          intro j _
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]
          congr 2; apply List.map_congr_left; intro u _; congr 2; ring
      rw [haux k, ← pow_succ']
      apply List.map_congr_left
      intro j _
      simp only [Prod.mk.injEq]
      refine ⟨?_, trivial, by omega⟩
      congr 2; apply List.map_congr_left; intro u _; congr 2; rw [pow_succ']; ring
    have hmerge_leaves :
        ((List.range k).flatMap fun r =>
          (List.range (k ^ q)).flatMap fun u =>
            (leafTree ((k * i + r) * k ^ q + u)).sizeHeightDepthsFrom (t + 1 + q)) =
        (List.range (k ^ (q + 1))).flatMap fun u =>
          (leafTree (i * k ^ (q + 1) + u)).sizeHeightDepthsFrom (t + (q + 1)) := by
      have haux : ∀ m : ℕ,
          ((List.range m).flatMap fun r =>
            (List.range (k ^ q)).flatMap fun u =>
              (leafTree ((k * i + r) * k ^ q + u)).sizeHeightDepthsFrom (t + 1 + q)) =
          (List.range (m * k ^ q)).flatMap fun u =>
            (leafTree (k * i * k ^ q + u)).sizeHeightDepthsFrom (t + 1 + q) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihm]
          conv_rhs =>
            rw [Nat.add_mul, Nat.one_mul, List.range_add, List.flatMap_append, List.flatMap_map]
          congr 1
          apply List.flatMap_congr
          intro u _
          congr 2; ring
      rw [haux k, ← pow_succ']
      apply List.flatMap_congr
      intro u _
      have heq1 : k * i * k ^ q + u = i * k ^ (q + 1) + u := by rw [pow_succ']; ring
      have heq2 : t + 1 + q = t + (q + 1) := by omega
      rw [heq1, heq2]
    refine (List.Perm.cons _ hchild_perm).trans ?_
    rw [hmerge_leaves]
    have hsw := hswap (List.range k) (List.range q) fun r s =>
      (List.range (k ^ s)).map fun j =>
        (geomSum k (q - s) +
          ((List.range (k ^ (q - s))).map fun u =>
            (leafTree (((k * i + r) * k ^ s + j) * k ^ (q - s) + u)).numNodes).sum,
          (q - s + hH, t + 1 + s))
    refine (List.Perm.cons _ (hsw.append_right _)).trans ?_
    have hcongr : ((List.range q).flatMap fun s =>
        (List.range k).flatMap fun r =>
          (List.range (k ^ s)).map fun j =>
            (geomSum k (q - s) +
              ((List.range (k ^ (q - s))).map fun u =>
                (leafTree (((k * i + r) * k ^ s + j) * k ^ (q - s) + u)).numNodes).sum,
              (q - s + hH, t + 1 + s))) =
        (List.range q).flatMap fun s =>
          (List.range (k ^ (s + 1))).map fun j =>
            (geomSum k (q - s) +
              ((List.range (k ^ (q - s))).map fun u =>
                (leafTree ((i * k ^ (s + 1) + j) * k ^ (q - s) + u)).numNodes).sum,
              (q - s + hH, t + (s + 1))) :=
      List.flatMap_congr fun s _ => hmerge_inner s
    rw [hcongr]
    have hrhs_split :
        ((List.range (q + 1)).flatMap fun s =>
          (List.range (k ^ s)).map fun j =>
            (geomSum k (q + 1 - s) +
              ((List.range (k ^ (q + 1 - s))).map fun r =>
                (leafTree ((i * k ^ s + j) * k ^ (q + 1 - s) + r)).numNodes).sum,
              (q + 1 - s + hH, t + s))) =
        (geomSum k (q + 1) +
          ((List.range (k ^ (q + 1))).map fun r =>
            (leafTree (i * k ^ (q + 1) + r)).numNodes).sum,
          (q + 1 + hH, t)) ::
        (List.range q).flatMap fun s =>
          (List.range (k ^ (s + 1))).map fun j =>
            (geomSum k (q - s) +
              ((List.range (k ^ (q - s))).map fun u =>
                (leafTree ((i * k ^ (s + 1) + j) * k ^ (q - s) + u)).numNodes).sum,
              (q - s + hH, t + (s + 1))) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [pow_zero, Nat.mul_one, Nat.sub_zero, Nat.add_zero, List.range_one,
        List.map_singleton, List.singleton_append]
      congr 1
      apply List.flatMap_congr
      intro s _
      simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right]
    rw [hrhs_split, List.cons_append]

/-! ### Forward direction: `I ∈ KPwT k → Realizable` -/

/-- **Forward correctness of `kpwtToTreeSHD`**: every YES-instance `I ∈ KPwT k` yields a
`k`-ary (or full `k`-ary when `full = true`) tree whose `sizeHeightDepths` permutes
`kpwtToTreeSHD k full I`. -/
theorem kpwtToTreeSHD_forward {k : ℕ} (hk : 2 ≤ k) (full : Bool) {I : KPwTInstance}
    (hI : I ∈ KPwT k) :
    ∃ t : RootedTree,
      (if full then t.IsFullKary k else t.IsKary k) ∧
      t.sizeHeightDepths.Perm (kpwtToTreeSHD k full I) := by
  have hval := isValidKPwTForTree_of_mem hI
  obtain ⟨hlenE, hposE, hposT, groups, hgl, hgk, hpmG, hsumG⟩ := hI
  unfold kpwtToTreeSHD
  simp only [hval, ↓reduceIte]
  by_cases hm0 : I.targets.length = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte]
    refine ⟨.node [], ?_, by simp [RootedTree.sizeHeightDepths_eq_sizeHeightDepthsFrom]⟩
    cases full <;> simp
  · have hm0b : (I.targets.length == 0) = false := beq_eq_false_iff_ne.mpr hm0
    simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
    set m := I.targets.length
    set scale := if full then k else 1
    set M₁ := maxValKPwT I
    set δ := scale * M₁
    set B := 4 * k * m * δ + 16
    set cpM := ceilPowTriple k B
    set h_base := cpM.2.1
    set M := cpM.2.2
    set h_c := if full then h_base + 1 else h_base
    set c_lo := if full then k * M + 1 else M
    set cpD := ceilPowTriple k m
    set d0 := cpD.2.1
    set P_pow := cpD.2.2
    set d := d0 + 1
    set m'' := P_pow - m
    set m' := k * m''
    have hm_pos : 1 ≤ m := by omega
    have hscale_pos : 1 ≤ scale := by dsimp only [scale]; split_ifs <;> omega
    have hM₁_pos : 1 ≤ M₁ := by
      have hne : I.targets ≠ [] := fun h => hm0 (by simp [m, h])
      have := hposT _ (listMax_mem_of_ne_nil hne)
      have : listMax I.targets ≤ M₁ := le_max_right _ _
      omega
    have hδ_pos : 1 ≤ δ := Nat.mul_pos hscale_pos hM₁_pos
    have hB_pos : 1 ≤ B := by dsimp only [B]; omega
    have hM_spec : M = k ^ h_base ∧ B ≤ M ∧ M ≤ k * B ∧ h_base ≤ B ∧
        (h_base = 0 ∨ k ^ (h_base - 1) < B) := ceilPowTriple_spec hk hB_pos
    obtain ⟨hM_pow, hB_le_M, _, _, _⟩ := hM_spec
    have hP_spec : P_pow = k ^ d0 ∧ m ≤ P_pow ∧ P_pow ≤ k * m ∧ d0 ≤ m ∧
        (d0 = 0 ∨ k ^ (d0 - 1) < m) := ceilPowTriple_spec hk hm_pos
    obtain ⟨hP_pow, hm_le_P, _, _, _⟩ := hP_spec
    have hbase_ge2 : 2 ≤ h_base := by
      by_contra hlt
      have hle1 : h_base ≤ 1 := by omega
      have hM_le_k : M ≤ k := by
        rw [hM_pow]
        exact (Nat.pow_le_pow_right (by omega) hle1).trans_eq (pow_one k)
      have hB_gt : k < B := by dsimp only [B]; nlinarith
      omega
    have hc_lo_bounds : k ^ h_c ≤ c_lo ∧ c_lo ≤ k ^ h_c + 1 := by
      dsimp only [h_c, c_lo]
      cases full
      · simp only [Bool.false_eq_true, ↓reduceIte, hM_pow]; omega
      · simp only [↓reduceIte, hM_pow, pow_succ']; omega
    have hhc_pos : 1 ≤ h_c := by dsimp only [h_c]; split_ifs <;> omega
    have hgeom_ge : δ + 1 ≤ geomSum k h_c := by
      have hid := mul_geomSum_add_one (k := k) (by omega) h_c
      have hpow_ge : B ≤ k ^ h_c := by
        have hle : M ≤ k ^ h_c := by
          dsimp only [h_c]; rw [hM_pow]; split_ifs
          · exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          · exact le_rfl
        omega
      have hmul : (k - 1) * (δ + 1) + 1 < B := by
        have h1 : (k - 1) * (δ + 1) ≤ k * δ + k := by
          have : k - 1 ≤ k := Nat.sub_le k 1
          nlinarith
        have h2a : k * δ ≤ k * m * δ := by
          have : k ≤ k * m := Nat.le_mul_of_pos_right k hm_pos
          exact Nat.mul_le_mul_right δ this
        have h2 : k * δ + k + 1 < 4 * k * m * δ + 16 := by nlinarith
        dsimp only [B]; omega
      have : (k - 1) * (δ + 1) < (k - 1) * geomSum k h_c := by omega
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hgeom_lt_clo : geomSum k h_c < c_lo := by
      have hid := mul_geomSum_add_one (k := k) (by omega) h_c
      have : geomSum k h_c ≤ (k - 1) * geomSum k h_c := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hcomplete_spec : ∀ c, c_lo ≤ c → c ≤ c_lo + δ →
        (full = true → ∃ a, c = k * a + 1) →
        (if full then (completeKaryTree k c).IsFullKary k else (completeKaryTree k c).IsKary k) ∧
        (completeKaryTree k c).numNodes = c ∧
        (completeKaryTree k c).height = h_c := by
      intro c hc1 hc2 hmod
      have hcpos : 1 ≤ c := by have : 1 ≤ k ^ h_c := Nat.one_le_pow _ _ (by omega); omega
      refine ⟨?_, numNodes_completeKaryTree (by omega) hcpos, ?_⟩
      · cases full
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact completeKaryTree_isKary k c
        · simp only [↓reduceIte]
          obtain ⟨a, rfl⟩ := hmod rfl
          exact completeKaryTree_full (k := k) (c := a) (by omega)
      · rw [height_completeKaryTree_eq_iff (by omega) hcpos]
        refine ⟨by omega, ?_⟩
        rw [geomSum_succ]
        omega
    let C_vals := I.elems.map (fun a => c_lo + scale * a) ++ List.replicate m' c_lo
    let P_vals := I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
      List.replicate m'' (k * c_lo + 1)
    let childSizes : ℕ → List ℕ := fun j =>
      if j < m then (groups.getD j []).map fun a => c_lo + scale * a
      else List.replicate k c_lo
    let pTree : ℕ → RootedTree := fun j =>
      .node ((childSizes j).map fun c => completeKaryTree k c)
    have hpTree_spec : ∀ j < P_pow,
        (if full then (pTree j).IsFullKary k else (pTree j).IsKary k) ∧
        (pTree j).height = h_c + 1 ∧
        (pTree j).numNodes = P_vals.getD j 0 := by
      intro j hj
      have hlen_cs : (childSizes j).length = k := by
        dsimp only [childSizes]
        split_ifs with hjm
        · rw [List.length_map]
          have hmem : groups.getD j [] ∈ groups := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : j < groups.length)]
            exact List.getElem_mem _
          exact hgk _ hmem
        · exact List.length_replicate
      have hmem_cs : ∀ c ∈ childSizes j,
          c_lo ≤ c ∧ c ≤ c_lo + δ ∧ (full = true → ∃ a, c = k * a + 1) := by
        intro c hc
        dsimp only [childSizes] at hc
        split_ifs at hc with hjm
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          have hmemG : groups.getD j [] ∈ groups := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : j < groups.length)]
            exact List.getElem_mem _
          have haE : a ∈ I.elems := hpmG.mem_iff.mp (List.mem_flatten.mpr ⟨_, hmemG, ha⟩)
          have ha_le : a ≤ M₁ := (le_listMax_of_mem haE).trans (le_max_left _ _)
          refine ⟨by omega, by have := Nat.mul_le_mul_left scale ha_le; omega, fun hf => ?_⟩
          exact ⟨M + a, by simp only [c_lo, scale, hf, ↓reduceIte]; ring⟩
        · rw [List.eq_of_mem_replicate hc]
          exact ⟨le_rfl, by omega, fun hf => ⟨M, by simp only [c_lo, hf, ↓reduceIte]⟩⟩
      have hvalid_p : if full then (pTree j).IsFullKary k else (pTree j).IsKary k := by
        cases full
        · simp only [Bool.false_eq_true, ↓reduceIte, pTree, RootedTree.isKary_node,
            List.length_map, hlen_cs]
          refine ⟨le_rfl, fun u hu => ?_⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
          exact completeKaryTree_isKary k c
        · simp only [↓reduceIte, pTree, RootedTree.isFullKary_node, List.length_map, hlen_cs]
          refine ⟨Or.inr trivial, fun u hu => ?_⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hc1, hc2, hmod⟩ := hmem_cs c hc
          simpa using (hcomplete_spec c hc1 hc2 hmod).1
      have hht_p : (pTree j).height = h_c + 1 := by
        have hne : ((childSizes j).map fun c => completeKaryTree k c) ≠ [] := by
          intro h; have := congrArg List.length h; simp [hlen_cs] at this; omega
        dsimp only [pTree]
        rw [RootedTree.height_node_of_ne_nil hne, List.map_map]
        have hconst : ((childSizes j).map (RootedTree.height ∘ fun c => completeKaryTree k c)) =
            List.replicate k h_c := by
          apply List.ext_getElem
          · simp [hlen_cs]
          · intro r hr _
            have hr' : r < (childSizes j).length := by simpa using hr
            simp only [List.getElem_map, List.getElem_replicate, Function.comp_apply]
            obtain ⟨hc1, hc2, hmod⟩ := hmem_cs _ (List.getElem_mem hr')
            exact (hcomplete_spec _ hc1 hc2 hmod).2.2
        rw [hconst]
        have hmax_rep : listMax (List.replicate k h_c) = h_c := by
          apply le_antisymm
          · rw [listMax_le_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]
          · exact le_listMax_of_mem (List.mem_replicate.mpr ⟨by omega, rfl⟩)
        rw [hmax_rep]; omega
      have hnum_p : (pTree j).numNodes = P_vals.getD j 0 := by
        dsimp only [pTree]
        rw [RootedTree.numNodes_node, List.map_map]
        have hmap_id : ((childSizes j).map (RootedTree.numNodes ∘ fun c => completeKaryTree k c)) =
            childSizes j := by
          conv_rhs => rw [← List.map_id (childSizes j)]
          apply List.map_congr_left
          intro c hc
          obtain ⟨hc1, hc2, hmod⟩ := hmem_cs c hc
          exact (hcomplete_spec c hc1 hc2 hmod).2.1
        rw [hmap_id]
        by_cases hjm : j < m
        · have hcs_eq : childSizes j = (groups.getD j []).map fun a => c_lo + scale * a := by
            simp [childSizes, hjm]
          rw [hcs_eq]
          have hsum_map : ∀ l : List ℕ,
              (l.map fun a => c_lo + scale * a).sum = l.length * c_lo + scale * l.sum := by
            intro l
            induction l with
            | nil => simp
            | cons a t ihl => simp [ihl, Nat.add_mul, Nat.mul_add]; omega
          rw [hsum_map]
          have hgl_j : (groups.getD j []).length = k := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < groups.length)]
            exact hgk _ (List.getElem_mem _)
          rw [hgl_j, hsumG j hjm]
          have hP_j : P_vals.getD j 0 = k * c_lo + 1 + scale * I.targets.getD j 0 := by
            dsimp only [P_vals]
            have hjm' : j < I.targets.length := hjm
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjm']),
              List.getElem?_eq_getElem (by simp [hjm']), List.getElem_map]
            simp only [Option.getD_some]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm']; rfl
          rw [hP_j]; omega
        · have hcs_eq : childSizes j = List.replicate k c_lo := by simp [childSizes, hjm]
          rw [hcs_eq, List.sum_replicate, smul_eq_mul]
          have hP_j : P_vals.getD j 0 = k * c_lo + 1 := by
            dsimp only [P_vals]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
            simp only [List.length_map]
            rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
              List.getElem_replicate]
            rfl
          rw [hP_j]; omega
      exact ⟨hvalid_p, hht_p, hnum_p⟩
    let leafTree : ℕ → RootedTree := fun j => if j < P_pow then pTree j else pTree 0
    have hleaf_spec : ∀ j,
        (if full then (leafTree j).IsFullKary k else (leafTree j).IsKary k) ∧
        (leafTree j).height = h_c + 1 := by
      intro j
      by_cases hj : j < P_pow
      · have hle : leafTree j = pTree j := by simp only [leafTree, hj, ↓reduceIte]
        rw [hle]
        exact ⟨(hpTree_spec j hj).1, (hpTree_spec j hj).2.1⟩
      · have hle : leafTree j = pTree 0 := by simp only [leafTree, hj, ↓reduceIte]
        rw [hle]
        exact ⟨(hpTree_spec 0 (by omega)).1, (hpTree_spec 0 (by omega)).2.1⟩
    let T := buildCap k leafTree d0 0
    have hT_valid := (buildCap_spec hk leafTree (h_c + 1) full hleaf_spec d0 0).1
    refine ⟨T, hT_valid, ?_⟩
    have hcap_perm := buildCap_sizeHeightDepths_perm hk leafTree (h_c + 1) full hleaf_spec d0 0 0
    have hleaf_shd : ((List.range (k ^ d0)).flatMap fun r =>
        (leafTree (0 * k ^ d0 + r)).sizeHeightDepthsFrom (0 + d0)).Perm
        (((List.range P_pow).map fun i => (P_vals.getD i 0, (h_c + 1, d0))) ++
        ((List.range P_pow).flatMap fun i =>
          (childSizes i).flatMap fun c => (completeKaryTree k c).sizeHeightDepthsFrom d)) := by
      rw [← hP_pow]
      have haux : ∀ rs : List ℕ, (∀ r ∈ rs, r < P_pow) →
          (rs.flatMap fun r => (leafTree (0 * P_pow + r)).sizeHeightDepthsFrom (0 + d0)).Perm
          ((rs.map fun i => (P_vals.getD i 0, (h_c + 1, d0))) ++
            (rs.flatMap fun i =>
              (childSizes i).flatMap fun c => (completeKaryTree k c).sizeHeightDepthsFrom d)) := by
        intro rs hrs
        induction rs with
        | nil => simp
        | cons r rs ihr =>
          have hr : r < P_pow := hrs r List.mem_cons_self
          have hrs' : ∀ x ∈ rs, x < P_pow := fun x hx => hrs x (List.mem_cons_of_mem r hx)
          simp only [List.flatMap_cons, List.map_cons, Nat.zero_mul, Nat.zero_add]
          have hlt_eq : leafTree r = pTree r := by simp [leafTree, hr]
          rw [hlt_eq]
          dsimp only [pTree]
          rw [RootedTree.sizeHeightDepthsFrom_node, List.flatMap_map]
          have hsp := hpTree_spec r hr
          change ((pTree r).numNodes, ((pTree r).height, d0)) :: _ |>.Perm _
          rw [hsp.2.1, hsp.2.2]
          simp only [List.cons_append]
          refine List.Perm.cons _ ?_
          have hstep := ihr hrs'
          simp only [Nat.zero_mul, Nat.zero_add] at hstep
          refine (List.Perm.append_left _ hstep).trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
      exact haux (List.range P_pow) fun _ hr => List.mem_range.mp hr
    have hupper_eq :
        (((List.range d0).flatMap fun s =>
          (List.range (k ^ s)).map fun j =>
            (geomSum k (d0 - s) +
              ((List.range (k ^ (d0 - s))).map fun r =>
                (leafTree ((0 * k ^ s + j) * k ^ (d0 - s) + r)).numNodes).sum,
              (d0 - s + (h_c + 1), 0 + s))) ++
        ((List.range P_pow).map fun i => (P_vals.getD i 0, (h_c + 1, d0)))) =
        (List.range d).flatMap fun t =>
          let q := d - 1 - t
          let step := min P_pow (k ^ q)
          let cnt := min P_pow (k ^ t)
          let gsum := ((List.range q).map fun j => k ^ j).sum
          (List.range cnt).map fun i =>
            (gsum + ((List.range step).map fun r => P_vals.getD (i * step + r) 0).sum,
              (d - t + h_c, t)) := by
      have hd_eq : d = d0 + 1 := rfl
      conv_rhs => rw [hd_eq, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      congr 1
      · apply List.flatMap_congr
        intro t ht
        have htd0 : t < d0 := List.mem_range.mp ht
        have hq : d0 + 1 - 1 - t = d0 - t := by omega
        have hstep_le : k ^ (d0 - t) ≤ P_pow := by
          rw [hP_pow]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hcnt_le : k ^ t ≤ P_pow := by
          rw [hP_pow]; exact Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only []
        simp only [hq, Nat.min_eq_right hstep_le, Nat.min_eq_right hcnt_le,
          sum_pow_range_eq_geomSum, Nat.zero_mul, Nat.zero_add]
        apply List.map_congr_left
        intro i hi
        have hik : i < k ^ t := List.mem_range.mp hi
        simp only [Prod.mk.injEq]
        refine ⟨?_, by omega, trivial⟩
        congr 2
        apply List.map_congr_left
        intro r hr
        have hrk : r < k ^ (d0 - t) := List.mem_range.mp hr
        have hidx_lt : i * k ^ (d0 - t) + r < P_pow := by
          have h1 : (i + 1) * k ^ (d0 - t) ≤ k ^ t * k ^ (d0 - t) :=
            Nat.mul_le_mul_right _ hik
          have h2 : k ^ t * k ^ (d0 - t) = P_pow := by
            rw [← pow_add, show t + (d0 - t) = d0 by omega, hP_pow]
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hlt_eq : leafTree (i * k ^ (d0 - t) + r) = pTree (i * k ^ (d0 - t) + r) := by
          simp [leafTree, hidx_lt]
        rw [hlt_eq, (hpTree_spec _ hidx_lt).2.2]
      · dsimp only []
        have hdsub : d - 1 - d0 = 0 := by omega
        rw [hdsub]
        simp only [pow_zero, List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add, ← hP_pow,
          Nat.min_self, Nat.min_eq_right (by omega : 1 ≤ P_pow), List.range_one,
          List.map_singleton, List.sum_singleton, Nat.mul_one, Nat.add_zero]
        apply List.map_congr_left
        intro i _
        simp only [Prod.mk.injEq, true_and]
        exact ⟨by omega, trivial⟩
    have hcs_perm_C : ((List.range P_pow).flatMap childSizes).Perm C_vals := by
      have hsplit : P_pow = m + m'' := by omega
      rw [hsplit, List.range_add, List.flatMap_append, List.flatMap_map]
      have hleft : ((List.range m).flatMap childSizes).Perm
          (I.elems.map fun a => c_lo + scale * a) := by
        have h1 : (List.range m).flatMap childSizes =
            groups.flatten.map fun a => c_lo + scale * a := by
          have hgs_eq : groups = (List.range m).map fun j => groups.getD j [] := by
            apply List.ext_getElem
            · simp [hgl, m]
            · intro j hj _
              have hjm : j < m := by simpa [hgl, m] using hj
              simp only [List.getElem_map, List.getElem_range]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          conv_rhs => rw [hgs_eq]
          have hfl : ∀ (f : ℕ → List ℕ) (l : List ℕ),
              ((l.map f).flatten).map (fun a => c_lo + scale * a) =
              l.flatMap fun j => (f j).map fun a => c_lo + scale * a := by
            intro f l
            induction l with
            | nil => rfl
            | cons j js ihj =>
              simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatMap_cons, ihj]
          rw [hfl]
          apply List.flatMap_congr
          intro j hj
          simp [childSizes, List.mem_range.mp hj]
        rw [h1]
        exact hpmG.map _
      have hright : ((List.range m'').flatMap fun r => childSizes (m + r)) =
          List.replicate m' c_lo := by
        have haux : ∀ n : ℕ, ((List.range n).flatMap fun _ => List.replicate k c_lo) =
            List.replicate (k * n) c_lo := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihn,
              ← List.replicate_add, Nat.mul_succ]
        have hcongr : ((List.range m'').flatMap fun r => childSizes (m + r)) =
            (List.range m'').flatMap fun _ => List.replicate k c_lo := by
          apply List.flatMap_congr
          intro r _
          simp only [childSizes, show ¬ (m + r < m) by omega, ↓reduceIte]
        rw [hcongr, haux]
      change (((List.range m).flatMap childSizes) ++
        ((List.range m'').flatMap fun r => childSizes (m + r))).Perm C_vals
      rw [hright]
      exact hleft.append_right _
    have hlower_perm :
        ((List.range P_pow).flatMap fun i =>
          (childSizes i).flatMap fun c => (completeKaryTree k c).sizeHeightDepthsFrom d).Perm
        (C_vals.flatMap fun c =>
          (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
            (x.1, (x.2.1, x.2.2 + d))) := by
      have hassoc : ((List.range P_pow).flatMap fun i =>
          (childSizes i).flatMap fun c => (completeKaryTree k c).sizeHeightDepthsFrom d) =
          ((List.range P_pow).flatMap childSizes).flatMap fun c =>
            (completeKaryTree k c).sizeHeightDepthsFrom d := by
        rw [List.flatMap_assoc]
      rw [hassoc]
      have hperm_flat : ∀ {l₁ l₂ : List ℕ} (f : ℕ → List (ℕ × (ℕ × ℕ))),
          l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
        intro l₁ l₂ f hp
        induction hp with
        | nil => exact .nil
        | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
        | swap x y l =>
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      refine (hperm_flat _ hcs_perm_C).trans ?_
      have hC_bounds : ∀ c ∈ C_vals, c_lo ≤ c ∧ c ≤ c_lo + δ := by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
          have hale : a ≤ M₁ := (le_listMax_of_mem ha).trans (le_max_left _ _)
          exact ⟨by omega, by have := Nat.mul_le_mul_left scale hale; omega⟩
        · rw [List.eq_of_mem_replicate h2]; exact ⟨le_rfl, by omega⟩
      have haux : ∀ cs : List ℕ, (∀ c ∈ cs, c_lo ≤ c ∧ c ≤ c_lo + δ) →
          (cs.flatMap fun c => (completeKaryTree k c).sizeHeightDepthsFrom d).Perm
          (cs.flatMap fun c =>
            (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
              (x.1, (x.2.1, x.2.2 + d))) := by
        intro cs hcs
        induction cs with
        | nil => simp
        | cons c cs' ihc =>
          obtain ⟨hc1, hc2⟩ := hcs c List.mem_cons_self
          have hcpos : 1 ≤ c := by have : 1 ≤ k ^ h_c := Nat.one_le_pow _ _ (by omega); omega
          simp only [List.flatMap_cons, Nat.min_eq_right hc2]
          have h1 : ((completeKaryTree k c).sizeHeightDepthsFrom d).Perm
              ((parentSizeHeightDepths (heapParents k c)).map fun x =>
                (x.1, (x.2.1, x.2.2 + d))) := by
            rw [sizeHeightDepthsFrom_eq_map]
            exact (parentSizeHeightDepths_heapParents_perm (by omega) hcpos).symm.map _
          exact h1.append (ihc fun x hx => hcs x (List.mem_cons_of_mem c hx))
      exact haux C_vals hC_bounds
    change (buildCap k leafTree d0 0).sizeHeightDepthsFrom 0 |>.Perm _
    refine hcap_perm.trans ?_
    refine (List.Perm.append_left _ hleaf_shd).trans ?_
    rw [← List.append_assoc, hupper_eq]
    exact List.Perm.append_left _ hlower_perm


end Papers.arxiv_1510_00958
