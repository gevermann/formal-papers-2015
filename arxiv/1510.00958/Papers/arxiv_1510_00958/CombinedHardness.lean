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

public import Papers.arxiv_1510_00958.SubtreeSizeHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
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
# Strong NP-Completeness for Subtree Sizes and Combined Sequences (`arXiv:1510.00958`)

This module proves unary-max polynomial-time computability, encoding-length preservation, and
polynomial value bounds for the unified reduction `kpwtToTreeSHD k full I`, and derives all 14
Strong NP-Completeness and NP-Completeness theorems of `arXiv:1510.00958`:

* **Section 3.1.3**: `SubtreeSizeRealizable k` (general `k`-ary trees)
* **Corollary 3.2**: `FullSubtreeSizeRealizable k` (full `k`-ary trees)
* **Corollary 5.1**: synchronized and asynchronized `(size, depth)` for `k`-ary and full `k`-ary
* **Corollary 5.2**: synchronized and asynchronized `(size, height)` for `k`-ary and full `k`-ary
* **Corollary 5.3**: synchronized and asynchronized `(size, height, depth)` for `k`-ary and full
  `k`-ary
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Max-value functions for asynchronized inputs -/

/-- Maximum natural number in an asynchronized pair of lists. -/
@[expose] def asyncPairMax (p : List ℕ × List ℕ) : ℕ :=
  max (listMax p.1) (listMax p.2)

/-- Maximum natural number in an asynchronized triple of lists. -/
@[expose] def asyncTripleMax (p : List ℕ × (List ℕ × List ℕ)) : ℕ :=
  max (listMax p.1) (asyncPairMax p.2)

/-- `asyncPairMax` is computable in polynomial time on `encAsyncPair`. -/
@[fun_prop]
theorem computableInPolyTime_asyncPairMax :
    ComputableInPolyTime asyncPairMax encAsyncPair encNat := by
  unfold asyncPairMax
  exact ComputableInPolyTime.binary_max'
    (computableInPolyTime_listMax.comp (ComputableInPolyTime.fst encNatList encNatList))
    (computableInPolyTime_listMax.comp (ComputableInPolyTime.snd encNatList encNatList))

/-- `asyncTripleMax` is computable in polynomial time on `encAsyncTriple`. -/
@[fun_prop]
theorem computableInPolyTime_asyncTripleMax :
    ComputableInPolyTime asyncTripleMax encAsyncTriple encNat := by
  unfold asyncTripleMax
  exact ComputableInPolyTime.binary_max'
    (computableInPolyTime_listMax.comp (ComputableInPolyTime.fst encNatList encAsyncPair))
    (computableInPolyTime_asyncPairMax.comp (ComputableInPolyTime.snd encNatList encAsyncPair))

/-! ### Unary-max polynomial-time computability of `kpwtToTreeSHD` -/

/-- `kpwtToTreeSHD k full` is computable in time polynomial in `Length[I]` and `Max[I]`
(`encWithUnaryMax encKPwT maxValKPwT`). -/
theorem computableInPolyTime_kpwtToTreeSHD {k : ℕ} (hk : 2 ≤ k) (full : Bool) :
    ComputableInPolyTime (kpwtToTreeSHD k full)
      (encWithUnaryMax encKPwT maxValKPwT) encTripleList := by
  let encU := encWithUnaryMax encKPwT maxValKPwT
  have hpair : ComputableInPolyTime (fun I : KPwTInstance => (I, maxValKPwT I))
      encU (encPair encKPwT encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hI : ComputableInPolyTime (fun I : KPwTInstance => I) encU encKPwT :=
    (ComputableInPolyTime.fst encKPwT encUnary).comp' hpair
  have hM₁_u : ComputableInPolyTime maxValKPwT encU encUnary :=
    (ComputableInPolyTime.snd encKPwT encUnary).comp' hpair
  have helems : ComputableInPolyTime KPwTInstance.elems encU encNatList :=
    computableInPolyTime_kpwt_elems.comp' hI
  have htargets : ComputableInPolyTime KPwTInstance.targets encU encNatList :=
    computableInPolyTime_kpwt_targets.comp' hI
  have hm_u : ComputableInPolyTime (fun I : KPwTInstance => I.targets.length) encU encUnary :=
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l.length) encNatList encUnary).comp'
      htargets
  have hval : ComputableInPolyTime (isValidKPwTForTree k) encU encBool := by
    rw [show isValidKPwTForTree k = fun I : KPwTInstance =>
        (I.elems.length == k * I.targets.length) &&
        (I.elems.all fun x => decide (0 < x)) &&
        (I.targets.all fun b => decide (0 < b)) &&
        (I.elems.sum == I.targets.sum) from funext (isValidKPwTForTree_eq_bool k)]
    have h1 : ComputableInPolyTime (fun I : KPwTInstance => I.elems.length == k * I.targets.length)
        encU encBool :=
      ComputableInPolyTime.unary_beq
        ((by fun_prop : ComputableInPolyTime (fun l : List ℕ => l.length)
            encNatList encUnary).comp' helems)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hm_u)
    have h2 : ComputableInPolyTime (fun I : KPwTInstance => I.elems.all fun x => decide (0 < x))
        encU encBool :=
      ComputableInPolyTime.allWithInput helems
        (ComputableInPolyTime.binary_pos.comp' (ComputableInPolyTime.snd encU encNat))
    have h3 : ComputableInPolyTime (fun I : KPwTInstance => I.targets.all fun b => decide (0 < b))
        encU encBool :=
      ComputableInPolyTime.allWithInput htargets
        (ComputableInPolyTime.binary_pos.comp' (ComputableInPolyTime.snd encU encNat))
    have h4 : ComputableInPolyTime (fun I : KPwTInstance => I.elems.sum == I.targets.sum)
        encU encBool :=
      ComputableInPolyTime.beq
        (ComputableInPolyTime.binary_sum.comp' helems)
        (ComputableInPolyTime.binary_sum.comp' htargets)
    exact ComputableInPolyTime.bool_and.comp'
      ((ComputableInPolyTime.bool_and.comp'
        ((ComputableInPolyTime.bool_and.comp' (h1.prod h2)).prod h3)).prod h4)
  have hinvalid : ComputableInPolyTime
      (fun I : KPwTInstance =>
        (0, (0, 0)) :: (I.elems ++ I.targets).map fun x => (x, (0, 0)))
      encU encTripleList := by
    have happ : ComputableInPolyTime (fun I : KPwTInstance => I.elems ++ I.targets)
        encU encNatList :=
      (ComputableInPolyTime.listAppend encNat).comp' (helems.prod htargets)
    have hmap : ComputableInPolyTime
        (fun I : KPwTInstance => (I.elems ++ I.targets).map fun x => (x, (0, 0)))
        encU encTripleList :=
      ComputableInPolyTime.mapWithInput happ
        ((ComputableInPolyTime.snd encU encNat).prod
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod
            (ComputableInPolyTime.const (encOut := encNat) 0)))
    have h000 : ComputableInPolyTime (fun _ : KPwTInstance => (0, (0, 0)))
        encU (encPair encNat (encPair encNat encNat)) :=
      ComputableInPolyTime.const (0, (0, 0))
    have hcons := (ComputableInPolyTime.cons (encPair encNat (encPair encNat encNat))).comp'
      (h000.prod hmap)
    exact hcons
  have hm0 : ComputableInPolyTime (fun I : KPwTInstance => I.targets.length == 0) encU encBool :=
    ComputableInPolyTime.unary_beq hm_u (ComputableInPolyTime.const 0)
  -- Unary parameters for the main branch.
  let scale := if full then k else 1
  have hδ_u : ComputableInPolyTime (fun I : KPwTInstance => scale * maxValKPwT I) encU encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const scale) hM₁_u
  have hB_u : ComputableInPolyTime
      (fun I : KPwTInstance => 4 * k * I.targets.length * (scale * maxValKPwT I) + 16)
      encU encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (4 * k)) hm_u) hδ_u)
      (ComputableInPolyTime.const 16)
  have hcpM : ComputableInPolyTime
      (fun I : KPwTInstance =>
        ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16))
      encU (encPair encUnary (encPair encUnary encUnary)) :=
    (computableInPolyTime_ceilPowTriple hk).comp' hB_u
  have hhbase_u : ComputableInPolyTime
      (fun I : KPwTInstance =>
        (ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16)).2.1)
      encU encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp'
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' hcpM)
  have hM_u : ComputableInPolyTime
      (fun I : KPwTInstance =>
        (ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16)).2.2)
      encU encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp'
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' hcpM)
  have hhc_u : ComputableInPolyTime
      (fun I : KPwTInstance =>
        let h_base := (ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16)).2.1
        if full then h_base + 1 else h_base)
      encU encUnary := by
    cases full
    · simpa using hhbase_u
    · simpa using ComputableInPolyTime.unary_add' hhbase_u (ComputableInPolyTime.const 1)
  have hclo_u : ComputableInPolyTime
      (fun I : KPwTInstance =>
        let M := (ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16)).2.2
        if full then k * M + 1 else M)
      encU encUnary := by
    cases full
    · simpa using hM_u
    · simpa using ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hM_u)
        (ComputableInPolyTime.const 1)
  have hcpD : ComputableInPolyTime
      (fun I : KPwTInstance => ceilPowTriple k I.targets.length)
      encU (encPair encUnary (encPair encUnary encUnary)) :=
    (computableInPolyTime_ceilPowTriple hk).comp' hm_u
  have hd0_u : ComputableInPolyTime
      (fun I : KPwTInstance => (ceilPowTriple k I.targets.length).2.1) encU encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp'
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' hcpD)
  have hPpow_u : ComputableInPolyTime
      (fun I : KPwTInstance => (ceilPowTriple k I.targets.length).2.2) encU encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp'
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' hcpD)
  have hd_u : ComputableInPolyTime
      (fun I : KPwTInstance => (ceilPowTriple k I.targets.length).2.1 + 1) encU encUnary :=
    ComputableInPolyTime.unary_add' hd0_u (ComputableInPolyTime.const 1)
  have hm''_u : ComputableInPolyTime
      (fun I : KPwTInstance => (ceilPowTriple k I.targets.length).2.2 - I.targets.length)
      encU encUnary :=
    ComputableInPolyTime.unary_sub' hPpow_u hm_u
  have hm'_u : ComputableInPolyTime
      (fun I : KPwTInstance => k * ((ceilPowTriple k I.targets.length).2.2 - I.targets.length))
      encU encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hm''_u
  have hclo_bin : ComputableInPolyTime
      (fun I : KPwTInstance =>
        let M := (ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16)).2.2
        if full then k * M + 1 else M)
      encU encNat :=
    ComputableInPolyTime.unary_to_binary.comp' hclo_u
  -- `C_vals` and `P_vals` in `encNatList`.
  let cLoFn : KPwTInstance → ℕ := fun I =>
    let M := (ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16)).2.2
    if full then k * M + 1 else M
  let dFn : KPwTInstance → ℕ := fun I => (ceilPowTriple k I.targets.length).2.1 + 1
  let pPowFn : KPwTInstance → ℕ := fun I => (ceilPowTriple k I.targets.length).2.2
  let hcFn : KPwTInstance → ℕ := fun I =>
    let h_base := (ceilPowTriple k (4 * k * I.targets.length * (scale * maxValKPwT I) + 16)).2.1
    if full then h_base + 1 else h_base
  let cValsFn : KPwTInstance → List ℕ := fun I =>
    I.elems.map (fun a => cLoFn I + scale * a) ++
      List.replicate (k * (pPowFn I - I.targets.length)) (cLoFn I)
  let pValsFn : KPwTInstance → List ℕ := fun I =>
    I.targets.map (fun b => k * cLoFn I + 1 + scale * b) ++
      List.replicate (pPowFn I - I.targets.length) (k * cLoFn I + 1)
  have hC_vals : ComputableInPolyTime cValsFn encU encNatList := by
    have h1 : ComputableInPolyTime
        (fun I : KPwTInstance => I.elems.map fun a => cLoFn I + scale * a) encU encNatList :=
      ComputableInPolyTime.mapWithInput helems
        (ComputableInPolyTime.binary_add'
          (hclo_bin.comp' (ComputableInPolyTime.fst encU encNat))
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const scale)
            (ComputableInPolyTime.snd encU encNat)))
    have h2 : ComputableInPolyTime
        (fun I : KPwTInstance => List.replicate (k * (pPowFn I - I.targets.length)) (cLoFn I))
        encU encNatList :=
      ComputableInPolyTime.replicate hm'_u hclo_bin
    exact (ComputableInPolyTime.listAppend encNat).comp' (h1.prod h2)
  have hP_vals : ComputableInPolyTime pValsFn encU encNatList := by
    have hkclo_bin : ComputableInPolyTime (fun I : KPwTInstance => k * cLoFn I + 1) encU encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const k) hclo_bin)
        (ComputableInPolyTime.const 1)
    have h1 : ComputableInPolyTime
        (fun I : KPwTInstance => I.targets.map fun b => k * cLoFn I + 1 + scale * b)
        encU encNatList :=
      ComputableInPolyTime.mapWithInput htargets
        (ComputableInPolyTime.binary_add'
          (hkclo_bin.comp' (ComputableInPolyTime.fst encU encNat))
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const scale)
            (ComputableInPolyTime.snd encU encNat)))
    have h2 : ComputableInPolyTime
        (fun I : KPwTInstance => List.replicate (pPowFn I - I.targets.length) (k * cLoFn I + 1))
        encU encNatList :=
      ComputableInPolyTime.replicate hm''_u hkclo_bin
    exact (ComputableInPolyTime.listAppend encNat).comp' (h1.prod h2)
  -- `upper` triples.
  let upperFn : KPwTInstance → List (ℕ × (ℕ × ℕ)) := fun I =>
    (List.range (dFn I)).flatMap fun t =>
      let q := dFn I - 1 - t
      let step := min (pPowFn I) (k ^ q)
      let cnt := min (pPowFn I) (k ^ t)
      let gsum := ((List.range q).map fun j => k ^ j).sum
      (List.range cnt).map fun i =>
        (gsum + ((List.range step).map fun r => (pValsFn I).getD (i * step + r) 0).sum,
          (dFn I - t + hcFn I, t))
  have hupper : ComputableInPolyTime upperFn encU encTripleList := by
    let encUt := encPair encU encUnary
    have hIt : ComputableInPolyTime (fun p : KPwTInstance × ℕ => p.1) encUt encU :=
      ComputableInPolyTime.fst encU encUnary
    have ht : ComputableInPolyTime (fun p : KPwTInstance × ℕ => p.2) encUt encUnary :=
      ComputableInPolyTime.snd encU encUnary
    have hq : ComputableInPolyTime (fun p : KPwTInstance × ℕ => dFn p.1 - 1 - p.2)
        encUt encUnary :=
      ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' (hd_u.comp' hIt) (ComputableInPolyTime.const 1)) ht
    have hstep : ComputableInPolyTime
        (fun p : KPwTInstance × ℕ => min (pPowFn p.1) (k ^ (dFn p.1 - 1 - p.2)))
        encUt encUnary :=
      ComputableInPolyTime.binary_min_unary' (hPpow_u.comp' hIt)
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const k) hq)
    have hcnt : ComputableInPolyTime
        (fun p : KPwTInstance × ℕ => min (pPowFn p.1) (k ^ p.2)) encUt encUnary :=
      ComputableInPolyTime.binary_min_unary' (hPpow_u.comp' hIt)
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const k) ht)
    have hgsum : ComputableInPolyTime
        (fun p : KPwTInstance × ℕ => ((List.range (dFn p.1 - 1 - p.2)).map fun j => k ^ j).sum)
        encUt encNat :=
      ComputableInPolyTime.binary_sum.comp'
        (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hq)
          (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const k)
            (ComputableInPolyTime.snd encUt encUnary)))
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hd_u) ?_
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hcnt) ?_
    let encUti := encPair encUt encUnary
    have hp1 : ComputableInPolyTime (fun x : (KPwTInstance × ℕ) × ℕ => x.1) encUti encUt :=
      ComputableInPolyTime.fst encUt encUnary
    have hi : ComputableInPolyTime (fun x : (KPwTInstance × ℕ) × ℕ => x.2) encUti encUnary :=
      ComputableInPolyTime.snd encUt encUnary
    have hstep_i := hstep.comp' hp1
    have hP_i := hP_vals.comp' (hIt.comp' hp1)
    have hinner_list : ComputableInPolyTime
        (fun x : (KPwTInstance × ℕ) × ℕ =>
          (List.range (min (pPowFn x.1.1) (k ^ (dFn x.1.1 - 1 - x.1.2)))).map fun r =>
            (pValsFn x.1.1).getD
              (x.2 * min (pPowFn x.1.1) (k ^ (dFn x.1.1 - 1 - x.1.2)) + r) 0)
        encUti encNatList := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hstep_i) ?_
      have hidx := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (hi.comp' (ComputableInPolyTime.fst encUti encUnary))
          (hstep_i.comp' (ComputableInPolyTime.fst encUti encUnary)))
        (ComputableInPolyTime.snd encUti encUnary)
      exact ComputableInPolyTime.listGetDWithInput
        (hP_i.comp' (ComputableInPolyTime.fst encUti encUnary)) hidx 0
    have hsz : ComputableInPolyTime
        (fun x : (KPwTInstance × ℕ) × ℕ =>
          ((List.range (dFn x.1.1 - 1 - x.1.2)).map fun j => k ^ j).sum +
            ((List.range (min (pPowFn x.1.1) (k ^ (dFn x.1.1 - 1 - x.1.2)))).map fun r =>
              (pValsFn x.1.1).getD
                (x.2 * min (pPowFn x.1.1) (k ^ (dFn x.1.1 - 1 - x.1.2)) + r) 0).sum)
        encUti encNat :=
      ComputableInPolyTime.binary_add' (hgsum.comp' hp1)
        (ComputableInPolyTime.binary_sum.comp' hinner_list)
    have hht : ComputableInPolyTime
        (fun x : (KPwTInstance × ℕ) × ℕ => dFn x.1.1 - x.1.2 + hcFn x.1.1) encUti encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_sub' (hd_u.comp' (hIt.comp' hp1)) (ht.comp' hp1))
          (hhc_u.comp' (hIt.comp' hp1)))
    have hdp : ComputableInPolyTime (fun x : (KPwTInstance × ℕ) × ℕ => x.1.2) encUti encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (ht.comp' hp1)
    exact hsz.prod (hht.prod hdp)
  -- `lower` triples.
  let lowerFn : KPwTInstance → List (ℕ × (ℕ × ℕ)) := fun I =>
    (cValsFn I).flatMap fun c =>
      (parentSizeHeightDepths (heapParents k (min (cLoFn I + scale * maxValKPwT I) c))).map fun x =>
        (x.1, (x.2.1, x.2.2 + dFn I))
  have hlower : ComputableInPolyTime lowerFn encU encTripleList := by
    let encUc := encPair encU encNat
    have hcap : ComputableInPolyTime (fun I : KPwTInstance => cLoFn I + scale * maxValKPwT I)
        encU encUnary :=
      ComputableInPolyTime.unary_add' hclo_u hδ_u
    refine ComputableInPolyTime.flatMapWithInput hC_vals ?_
    have hcu : ComputableInPolyTime
        (fun q : KPwTInstance × ℕ => min (cLoFn q.1 + scale * maxValKPwT q.1) q.2)
        encUc encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (hcap.comp' (ComputableInPolyTime.fst encU encNat))
        (ComputableInPolyTime.snd encU encNat)
    have hshd : ComputableInPolyTime
        (fun q : KPwTInstance × ℕ =>
          parentSizeHeightDepths (heapParents k (min (cLoFn q.1 + scale * maxValKPwT q.1) q.2)))
        encUc encTripleList :=
      computableInPolyTime_parentSizeHeightDepths.comp'
        ((computableInPolyTime_heapParents (by omega)).comp' hcu)
    refine ComputableInPolyTime.mapWithInput hshd ?_
    let encT := encPair encNat (encPair encNat encNat)
    let encUcx := encPair encUc encT
    have hx : ComputableInPolyTime (fun z : (KPwTInstance × ℕ) × (ℕ × (ℕ × ℕ)) => z.2)
        encUcx encT := ComputableInPolyTime.snd encUc encT
    have hx1 : ComputableInPolyTime (fun z : (KPwTInstance × ℕ) × (ℕ × (ℕ × ℕ)) => z.2.1)
        encUcx encNat := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp' hx
    have hx2 : ComputableInPolyTime (fun z : (KPwTInstance × ℕ) × (ℕ × (ℕ × ℕ)) => z.2.2)
        encUcx (encPair encNat encNat) :=
      (ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp' hx
    have hx21 : ComputableInPolyTime (fun z : (KPwTInstance × ℕ) × (ℕ × (ℕ × ℕ)) => z.2.2.1)
        encUcx encNat := (ComputableInPolyTime.fst encNat encNat).comp' hx2
    have hx22 : ComputableInPolyTime (fun z : (KPwTInstance × ℕ) × (ℕ × (ℕ × ℕ)) => z.2.2.2)
        encUcx encNat := (ComputableInPolyTime.snd encNat encNat).comp' hx2
    have hd_bin : ComputableInPolyTime
        (fun z : (KPwTInstance × ℕ) × (ℕ × (ℕ × ℕ)) => dFn z.1.1) encUcx encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (hd_u.comp' ((ComputableInPolyTime.fst encU encNat).comp'
          (ComputableInPolyTime.fst encUc encT)))
    exact hx1.prod (hx21.prod (ComputableInPolyTime.binary_add' hx22 hd_bin))
  have hmain : ComputableInPolyTime (fun I : KPwTInstance => upperFn I ++ lowerFn I)
      encU encTripleList :=
    (ComputableInPolyTime.listAppend (encPair encNat (encPair encNat encNat))).comp'
      (hupper.prod hlower)
  have hconst1 : ComputableInPolyTime (fun _ : KPwTInstance => [(1, (0, 0))])
      encU encTripleList :=
    ComputableInPolyTime.const [(1, (0, 0))]
  have hvalidBranch : ComputableInPolyTime
      (fun I : KPwTInstance =>
        if I.targets.length == 0 then [(1, (0, 0))] else upperFn I ++ lowerFn I)
      encU encTripleList :=
    ComputableInPolyTime.ite' hm0 hconst1 hmain
  have hcomb := ComputableInPolyTime.ite' hval hvalidBranch hinvalid
  have heq : (fun I : KPwTInstance =>
      if isValidKPwTForTree k I then
        if I.targets.length == 0 then [(1, (0, 0))] else upperFn I ++ lowerFn I
      else (0, (0, 0)) :: (I.elems ++ I.targets).map fun x => (x, (0, 0))) =
      kpwtToTreeSHD k full := by
    funext I; rfl
  rwa [heq] at hcomb

/-! ### Encoding-length preservation and polynomial value bound -/

/-- The size projection alone of `kpwtToTreeSHD k full I` preserves `(encKPwT I).length` up to a
linear polynomial. -/
theorem length_encKPwT_le_kpwtToTreeSHD_sizes {k : ℕ} (hk : 2 ≤ k) (full : Bool)
    (I : KPwTInstance) :
    (encKPwT I).length ≤
      2 * (encNatList ((kpwtToTreeSHD k full I).map Prod.fst)).length + 4 := by
  rw [length_encKPwT, length_encNatList_eq I.elems, length_encNatList_eq I.targets,
    length_encNatList_eq ((kpwtToTreeSHD k full I).map Prod.fst)]
  by_cases hval : isValidKPwTForTree k I = true
  · obtain ⟨hlenE, hposE, hposT, _⟩ := (isValidKPwTForTree_eq_true_iff k I).mp hval
    by_cases hm0 : I.targets.length = 0
    · rw [kpwtToTreeSHD_of_valid_empty hval hm0]
      have hE0 : I.elems = [] := by
        rw [hm0, Nat.mul_zero] at hlenE; exact List.eq_nil_of_length_eq_zero hlenE
      have hT0 : I.targets = [] := List.eq_nil_of_length_eq_zero hm0
      rw [hE0, hT0, length_encList, length_encList]
      simp
    · rw [kpwtToTreeSHD_of_valid_pos hval hm0]
      simp only [List.map_append, length_encList_append]
      set m := I.targets.length
      set scale := if full then k else 1
      set M₁ := maxValKPwT I
      set δ := scale * M₁
      set B := 4 * k * m * δ + 16
      set cpM := ceilPowTriple k B
      set M := cpM.2.2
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
      have hB_pos : 1 ≤ B := by dsimp only [B]; omega
      have hM_spec : M = k ^ cpM.2.1 ∧ B ≤ M ∧ M ≤ k * B ∧ cpM.2.1 ≤ B ∧
          (cpM.2.1 = 0 ∨ k ^ (cpM.2.1 - 1) < B) := ceilPowTriple_spec hk hB_pos
      obtain ⟨_, hB_le_M, _, _, _⟩ := hM_spec
      have hP_spec : P_pow = k ^ d0 ∧ m ≤ P_pow ∧ P_pow ≤ k * m ∧ d0 ≤ m ∧
          (d0 = 0 ∨ k ^ (d0 - 1) < m) := ceilPowTriple_spec hk hm_pos
      obtain ⟨hP_pow, hm_le_P, _, _, _⟩ := hP_spec
      have hclo_pos : 1 ≤ c_lo := by dsimp only [c_lo]; split_ifs <;> omega
      let C_vals := I.elems.map (fun a => c_lo + scale * a) ++ List.replicate m' c_lo
      let P_vals := I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
        List.replicate m'' (k * c_lo + 1)
      -- Level `t = d0` of `upper.map Prod.fst` is `P_vals`, which starts with `I.targets.map ...`.
      have htargets_le : (encList encNat I.targets).length ≤
          (encList encNat (((List.range d).flatMap fun t =>
            let q := d - 1 - t
            let step := min P_pow (k ^ q)
            let cnt := min P_pow (k ^ t)
            let gsum := ((List.range q).map fun j => k ^ j).sum
            (List.range cnt).map fun i =>
              (gsum + ((List.range step).map fun r => P_vals.getD (i * step + r) 0).sum,
                (d - t + (if full then cpM.2.1 + 1 else cpM.2.1), t))).map Prod.fst)).length := by
        have hsub1 : (I.targets.map fun b => k * c_lo + 1 + scale * b).Sublist P_vals :=
          List.sublist_append_left _ _
        have hP_eq : P_vals = (List.range P_pow).map fun i => P_vals.getD i 0 := by
          apply List.ext_getElem
          · simp [P_vals]; omega
          · intro i hi _
            have hi' : i < P_pow := by simp [P_vals] at hi; omega
            simp only [List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [P_vals]; omega)]
            rfl
        have hsub2 : P_vals.Sublist (((List.range d).flatMap fun t =>
            let q := d - 1 - t
            let step := min P_pow (k ^ q)
            let cnt := min P_pow (k ^ t)
            let gsum := ((List.range q).map fun j => k ^ j).sum
            (List.range cnt).map fun i =>
              (gsum + ((List.range step).map fun r => P_vals.getD (i * step + r) 0).sum,
                (d - t + (if full then cpM.2.1 + 1 else cpM.2.1), t))).map Prod.fst) := by
          have hd_eq : d = d0 + 1 := rfl
          rw [hd_eq, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append]
          refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
          simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, List.range_zero, List.map_nil,
            List.sum_nil, Nat.zero_add, ← hP_pow, Nat.min_self,
            Nat.min_eq_right (by omega : 1 ≤ P_pow), List.range_one, List.map_singleton,
            List.sum_singleton, Nat.mul_one, Nat.add_zero, List.map_map, Function.comp_def]
          rw [← hP_eq]
        exact (length_encNatList_map_le (f := fun b => k * c_lo + 1 + scale * b) fun b _ =>
          by have := Nat.le_mul_of_pos_left b hscale_pos; omega).trans
            (length_encList_sublist encNat (hsub1.trans hsub2))
      -- `I.elems.map ...` is a sublist of `lower.map Prod.fst` (vertex `0` of each complete tree).
      have helems_le : (encList encNat I.elems).length ≤
          (encList encNat ((C_vals.flatMap fun c =>
            (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
              (x.1, (x.2.1, x.2.2 + d))).map Prod.fst)).length := by
        have hhead_sub : ∀ c, 1 ≤ c → c ≤ c_lo + δ →
            [c].Sublist (((parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
              (x.1, (x.2.1, x.2.2 + d))).map Prod.fst) := by
          intro c hc1 hc2
          rw [Nat.min_eq_right hc2, List.map_map]
          have hmem : c ∈ ((parentSizeHeightDepths (heapParents k c)).map Prod.fst) := by
            have hp :=
              (parentSizeHeightDepths_heapParents_perm (k := k) (n := c) (by omega) hc1).map
                Prod.fst
            rw [RootedTree.map_fst_sizeHeightDepths] at hp
            refine hp.mem_iff.mpr ?_
            have hnum := numNodes_completeKaryTree (k := k) (n := c) (by omega) hc1
            cases ht : completeKaryTree k c with
            | node cs =>
              rw [ht] at hnum
              simp [RootedTree.subtreeSizes_node, hnum]
          exact List.singleton_sublist.mpr hmem
        have hsub_map : ∀ cs : List ℕ, (∀ c ∈ cs, 1 ≤ c ∧ c ≤ c_lo + δ) →
            cs.Sublist ((cs.flatMap fun c =>
              (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
                (x.1, (x.2.1, x.2.2 + d))).map Prod.fst) := by
          intro cs hcs
          induction cs with
          | nil => simp
          | cons c cs' ih =>
            obtain ⟨hc1, hc2⟩ := hcs c List.mem_cons_self
            simp only [List.flatMap_cons, List.map_append]
            have h1 := hhead_sub c hc1 hc2
            have h2 := ih fun x hx => hcs x (List.mem_cons_of_mem c hx)
            simpa only [List.singleton_append] using h1.append h2
        have hsub1 : (I.elems.map fun a => c_lo + scale * a).Sublist
            ((C_vals.flatMap fun c =>
              (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
                (x.1, (x.2.1, x.2.2 + d))).map Prod.fst) := by
          dsimp only [C_vals]
          rw [List.flatMap_append, List.map_append]
          refine (hsub_map _ fun c hc => ?_).trans (List.sublist_append_left _ _)
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          have hale : a ≤ M₁ := (le_listMax_of_mem ha).trans (le_max_left _ _)
          exact ⟨by omega, by have := Nat.mul_le_mul_left scale hale; omega⟩
        exact (length_encNatList_map_le (f := fun a => c_lo + scale * a) fun a _ =>
          by have := Nat.le_mul_of_pos_left a hscale_pos; omega).trans
            (length_encList_sublist encNat hsub1)
      dsimp only [P_vals] at htargets_le
      dsimp only [C_vals] at helems_le
      omega
  · have hvf : isValidKPwTForTree k I = false := Bool.eq_false_iff.mpr hval
    rw [kpwtToTreeSHD_of_invalid hvf]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.map_id']
    have hcons : (encList encNat (I.elems ++ I.targets)).length ≤
        (encList encNat (0 :: (I.elems ++ I.targets))).length :=
      length_encList_sublist encNat (List.sublist_cons_self 0 _)
    rw [length_encList_append] at hcons
    omega

/-- Polynomial upper bound on `tripleListMax (kpwtToTreeSHD k full I)` in
`maxValKPwT I + (encKPwT I).length`. -/
theorem tripleListMax_kpwtToTreeSHD_le {k : ℕ} (hk : 2 ≤ k) (full : Bool) (I : KPwTInstance) :
    tripleListMax (kpwtToTreeSHD k full I) ≤
      (Polynomial.C (24 * k ^ 6) * (Polynomial.X + 1) ^ 3).eval
        (maxValKPwT I + (encKPwT I).length) := by
  set S := maxValKPwT I + (encKPwT I).length
  have heval : (Polynomial.C (24 * k ^ 6) * (Polynomial.X + 1) ^ 3).eval S =
      24 * k ^ 6 * (S + 1) ^ 3 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
  rw [heval]
  have htriple_le : ∀ (L : List (ℕ × (ℕ × ℕ))) (B : ℕ),
      (∀ x ∈ L, x.1 ≤ B ∧ x.2.1 ≤ B ∧ x.2.2 ≤ B) → tripleListMax L ≤ B := by
    intro L B hB
    simp only [tripleListMax_eq_max, pairListMax_eq_max, max_le_iff, listMax_le_iff, List.mem_map]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (hB x hx).1
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hB x hx).2.1
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hB x hx).2.2
  apply htriple_le
  intro x hx
  by_cases hval : isValidKPwTForTree k I = true
  · obtain ⟨_, _, hposT, _⟩ := (isValidKPwTForTree_eq_true_iff k I).mp hval
    by_cases hm0 : I.targets.length = 0
    · rw [kpwtToTreeSHD_of_valid_empty hval hm0, List.mem_singleton] at hx
      subst hx
      have h1 : 1 ≤ k ^ 6 := Nat.one_le_pow 6 k (by omega)
      have h2 : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      exact ⟨by nlinarith, Nat.zero_le _, Nat.zero_le _⟩
    · rw [kpwtToTreeSHD_of_valid_pos hval hm0] at hx
      dsimp only [] at hx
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
      have hm_pos : 1 ≤ m := by omega
      have hB_pos : 1 ≤ B := by dsimp only [B]; omega
      have hM_spec : M = k ^ h_base ∧ B ≤ M ∧ M ≤ k * B ∧ h_base ≤ B ∧
          (h_base = 0 ∨ k ^ (h_base - 1) < B) := ceilPowTriple_spec hk hB_pos
      obtain ⟨_, _, hM_le, hhbase_le, _⟩ := hM_spec
      have hP_spec : P_pow = k ^ d0 ∧ m ≤ P_pow ∧ P_pow ≤ k * m ∧ d0 ≤ m ∧
          (d0 = 0 ∨ k ^ (d0 - 1) < m) := ceilPowTriple_spec hk hm_pos
      obtain ⟨hP_pow, _, hP_le, hd0_le, _⟩ := hP_spec
      have hm_le_S : m ≤ S := by
        have h1 := length_le_length_encList encNat I.targets
        have h2 := length_encKPwT I
        have h2t := length_encNatList_eq I.targets
        omega
      have hM₁_le_S : M₁ ≤ S := Nat.le_add_right _ _
      have hscale_le : scale ≤ k := by dsimp only [scale]; split_ifs <;> omega
      have hδ_le : δ ≤ k * (S + 1) := Nat.mul_le_mul hscale_le (by omega)
      have hB_le : B ≤ 20 * k ^ 2 * (S + 1) ^ 2 := by
        have h1 : m * δ ≤ (S + 1) * (k * (S + 1)) := Nat.mul_le_mul (by omega) hδ_le
        have h2 : 4 * k * m * δ ≤ 4 * k ^ 2 * (S + 1) ^ 2 := by
          calc 4 * k * m * δ = 4 * k * (m * δ) := by ring
            _ ≤ 4 * k * ((S + 1) * (k * (S + 1))) := Nat.mul_le_mul_left _ h1
            _ = 4 * k ^ 2 * (S + 1) ^ 2 := by ring
        have h3 : 16 ≤ 16 * k ^ 2 * (S + 1) ^ 2 := by
          have ha : 1 ≤ k ^ 2 * (S + 1) ^ 2 :=
            Nat.mul_pos (Nat.one_le_pow 2 k (by omega)) (Nat.one_le_pow 2 _ (by omega))
          calc 16 = 16 * 1 := by ring
            _ ≤ 16 * (k ^ 2 * (S + 1) ^ 2) := Nat.mul_le_mul_left 16 ha
            _ = 16 * k ^ 2 * (S + 1) ^ 2 := by ring
        have hadd : 4 * k ^ 2 * (S + 1) ^ 2 + 16 * k ^ 2 * (S + 1) ^ 2 =
            20 * k ^ 2 * (S + 1) ^ 2 := by ring
        dsimp only [B]; omega
      have hM_le2 : M ≤ 20 * k ^ 3 * (S + 1) ^ 2 := by
        calc M ≤ k * B := hM_le
          _ ≤ k * (20 * k ^ 2 * (S + 1) ^ 2) := Nat.mul_le_mul_left k hB_le
          _ = 20 * k ^ 3 * (S + 1) ^ 2 := by ring
      have hclo_le : c_lo ≤ 21 * k ^ 4 * (S + 1) ^ 2 := by
        have h1 : k * M + 1 ≤ 21 * k ^ 4 * (S + 1) ^ 2 := by
          have ha : 1 ≤ k ^ 4 * (S + 1) ^ 2 :=
            Nat.mul_pos (Nat.one_le_pow 4 k (by omega)) (Nat.one_le_pow 2 _ (by omega))
          have hb : k * M ≤ 20 * k ^ 4 * (S + 1) ^ 2 := by
            calc k * M ≤ k * (20 * k ^ 3 * (S + 1) ^ 2) := Nat.mul_le_mul_left k hM_le2
              _ = 20 * k ^ 4 * (S + 1) ^ 2 := by ring
          have hc : 20 * k ^ 4 * (S + 1) ^ 2 + k ^ 4 * (S + 1) ^ 2 =
              21 * k ^ 4 * (S + 1) ^ 2 := by ring
          omega
        dsimp only [c_lo]; split_ifs
        · exact h1
        · have hm_le_km : M ≤ k * M := Nat.le_mul_of_pos_left M (by omega)
          omega
      have hP_le2 : P_pow ≤ k * (S + 1) := by
        calc P_pow ≤ k * m := hP_le
          _ ≤ k * (S + 1) := Nat.mul_le_mul_left k (by omega)
      have hd_le : d ≤ S + 1 := by omega
      have hhc_le : h_c ≤ 21 * k ^ 2 * (S + 1) ^ 2 := by
        have ha : 1 ≤ k ^ 2 * (S + 1) ^ 2 :=
          Nat.mul_pos (Nat.one_le_pow 2 k (by omega)) (Nat.one_le_pow 2 _ (by omega))
        have hc : 20 * k ^ 2 * (S + 1) ^ 2 + k ^ 2 * (S + 1) ^ 2 =
            21 * k ^ 2 * (S + 1) ^ 2 := by ring
        dsimp only [h_c]; split_ifs <;> omega
      have hbound_le_big : ∀ a, a ≤ 22 * k ^ 5 * (S + 1) ^ 2 → a ≤ 24 * k ^ 6 * (S + 1) ^ 3 := by
        intro a ha
        have hstep : 22 * k ^ 5 * (S + 1) ^ 2 ≤ 24 * k ^ 6 * (S + 1) ^ 3 := by
          have h1 : k ^ 5 ≤ k ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : (S + 1) ^ 2 ≤ (S + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 := Nat.mul_le_mul h1 h2
          calc 22 * k ^ 5 * (S + 1) ^ 2 = 22 * (k ^ 5 * (S + 1) ^ 2) := by ring
            _ ≤ 24 * (k ^ 6 * (S + 1) ^ 3) := Nat.mul_le_mul (by omega) h3
            _ = 24 * k ^ 6 * (S + 1) ^ 3 := by ring
        omega
      have hkm_bound : k * c_lo ≤ 21 * k ^ 5 * (S + 1) ^ 2 := by
        calc k * c_lo ≤ k * (21 * k ^ 4 * (S + 1) ^ 2) := Nat.mul_le_mul_left k hclo_le
          _ = 21 * k ^ 5 * (S + 1) ^ 2 := by ring
      have hδ_small : 1 + δ ≤ k ^ 5 * (S + 1) ^ 2 := by
        have hk2 : 2 * k ≤ k ^ 5 := by
          have h4 : 2 ≤ k ^ 4 := le_trans (by omega) (Nat.pow_le_pow_left hk 4)
          calc 2 * k ≤ k ^ 4 * k := Nat.mul_le_mul_right k h4
            _ = k ^ 5 := by ring
        have hS2 : S + 1 ≤ (S + 1) ^ 2 := Nat.le_self_pow (by omega) (S + 1)
        have h1_le : 1 ≤ k * (S + 1) := Nat.mul_pos (by omega) (by omega)
        calc 1 + δ ≤ k * (S + 1) + k * (S + 1) := by omega
          _ = (2 * k) * (S + 1) := by ring
          _ ≤ k ^ 5 * (S + 1) ^ 2 := Nat.mul_le_mul hk2 hS2
      have h21_22 : 21 * k ^ 5 * (S + 1) ^ 2 + k ^ 5 * (S + 1) ^ 2 =
          22 * k ^ 5 * (S + 1) ^ 2 := by ring
      rcases List.mem_append.mp hx with hup | hlo
      · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hup
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hxt
        have htd : t < d := List.mem_range.mp ht
        set q := d - 1 - t
        set step := min P_pow (k ^ q)
        have hP_el_le : ∀ idx, (I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
            List.replicate (P_pow - m) (k * c_lo + 1)).getD idx 0 ≤ 22 * k ^ 5 * (S + 1) ^ 2 := by
          intro idx
          set P_vals := I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
            List.replicate (P_pow - m) (k * c_lo + 1)
          by_cases hidx : idx < P_vals.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            simp only [Option.getD_some]
            have hmem := List.getElem_mem hidx
            rcases List.mem_append.mp hmem with h1 | h2
            · obtain ⟨b, hb, heq⟩ := List.mem_map.mp h1
              have hble : b ≤ M₁ := (le_listMax_of_mem hb).trans (le_max_right _ _)
              have hsb : scale * b ≤ δ := Nat.mul_le_mul_left scale hble
              omega
            · have heq := List.eq_of_mem_replicate h2
              omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
        have hsum_le : ((List.range step).map fun r =>
            (I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
              List.replicate (P_pow - m) (k * c_lo + 1)).getD (i * step + r) 0).sum ≤
            22 * k ^ 6 * (S + 1) ^ 3 := by
          have haux : ∀ n : ℕ, ((List.range n).map fun r =>
              (I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
                List.replicate (P_pow - m) (k * c_lo + 1)).getD (i * step + r) 0).sum ≤
              n * (22 * k ^ 5 * (S + 1) ^ 2) := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, Nat.add_mul, Nat.one_mul]
              exact Nat.add_le_add ihn (hP_el_le _)
          have hst_le : step ≤ k * (S + 1) := (Nat.min_le_left _ _).trans hP_le2
          calc _ ≤ step * (22 * k ^ 5 * (S + 1) ^ 2) := haux step
            _ ≤ (k * (S + 1)) * (22 * k ^ 5 * (S + 1) ^ 2) := Nat.mul_le_mul_right _ hst_le
            _ = 22 * k ^ 6 * (S + 1) ^ 3 := by ring
        have hgsum_le : ((List.range q).map fun j => k ^ j).sum ≤ k * (S + 1) := by
          rw [sum_pow_range_eq_geomSum]
          have h1 : geomSum k q ≤ k ^ q := by
            have hid := mul_geomSum_add_one (k := k) (by omega) q
            have : geomSum k q ≤ (k - 1) * geomSum k q := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have h2 : k ^ q ≤ P_pow := by
            rw [hP_pow]; exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hkS_small : k * (S + 1) ≤ 2 * k ^ 6 * (S + 1) ^ 3 := by
          have h1 : k ≤ k ^ 6 := Nat.le_self_pow (by omega) k
          have h2 : S + 1 ≤ (S + 1) ^ 3 := Nat.le_self_pow (by omega) (S + 1)
          have h3 := Nat.mul_le_mul h1 h2
          calc k * (S + 1) ≤ k ^ 6 * (S + 1) ^ 3 := h3
            _ ≤ 2 * (k ^ 6 * (S + 1) ^ 3) := Nat.le_mul_of_pos_left _ (by omega)
            _ = 2 * k ^ 6 * (S + 1) ^ 3 := by ring
        have hht_le : d - t + h_c ≤ 24 * k ^ 6 * (S + 1) ^ 3 := by
          have h1 : d - t ≤ k ^ 6 * (S + 1) ^ 3 := by
            have ha : 1 ≤ k ^ 6 := Nat.one_le_pow 6 k (by omega)
            have hb : d - t ≤ (S + 1) ^ 3 :=
              (by omega : d - t ≤ S + 1).trans (Nat.le_self_pow (by omega) (S + 1))
            calc d - t = 1 * (d - t) := by ring
              _ ≤ k ^ 6 * (S + 1) ^ 3 := Nat.mul_le_mul ha hb
          have h2 : h_c ≤ 21 * k ^ 6 * (S + 1) ^ 3 := by
            have ha : k ^ 2 ≤ k ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
            have hb : (S + 1) ^ 2 ≤ (S + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            calc h_c ≤ 21 * (k ^ 2 * (S + 1) ^ 2) := by rw [← Nat.mul_assoc]; exact hhc_le
              _ ≤ 21 * (k ^ 6 * (S + 1) ^ 3) := Nat.mul_le_mul_left 21 (Nat.mul_le_mul ha hb)
              _ = 21 * k ^ 6 * (S + 1) ^ 3 := by ring
          have hsum24 : k ^ 6 * (S + 1) ^ 3 + 21 * k ^ 6 * (S + 1) ^ 3 ≤
              24 * k ^ 6 * (S + 1) ^ 3 := by
            have : k ^ 6 * (S + 1) ^ 3 + 21 * k ^ 6 * (S + 1) ^ 3 =
                22 * (k ^ 6 * (S + 1) ^ 3) := by ring
            have : 24 * k ^ 6 * (S + 1) ^ 3 = 24 * (k ^ 6 * (S + 1) ^ 3) := by ring
            omega
          omega
        have h22_2 : 22 * k ^ 6 * (S + 1) ^ 3 + 2 * k ^ 6 * (S + 1) ^ 3 =
            24 * k ^ 6 * (S + 1) ^ 3 := by ring
        have ht_le : t ≤ 24 * k ^ 6 * (S + 1) ^ 3 := by omega
        exact ⟨by omega, hht_le, ht_le⟩
      · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hlo
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxc
        set c' := min (c_lo + δ) c
        have hc'_le : c' ≤ c_lo + δ := Nat.min_le_left _ _
        have hc'_pos : 1 ≤ c' := by
          have hcp : 1 ≤ c := by
            rcases List.mem_append.mp hc with h1 | h2
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
              have : 1 ≤ c_lo := by dsimp only [c_lo]; split_ifs <;> omega
              omega
            · rw [List.eq_of_mem_replicate h2]
              dsimp only [c_lo]; split_ifs <;> omega
          have : 1 ≤ c_lo + δ := by dsimp only [c_lo]; split_ifs <;> omega
          omega
        have hy_mem : y ∈ (completeKaryTree k c').sizeHeightDepths :=
          (parentSizeHeightDepths_heapParents_perm (k := k) (n := c') (by omega) hc'_pos).subset hy
        have hnum_eq : (completeKaryTree k c').numNodes = c' :=
          numNodes_completeKaryTree (k := k) (n := c') (by omega) hc'_pos
        have hht_lt : ∀ t : RootedTree, t.height < t.numNodes := by
          intro t
          induction t using RootedTree.ind with
          | h cs ih =>
            cases cs with
            | nil => simp
            | cons u us =>
              rw [RootedTree.height_node_of_ne_nil (List.cons_ne_nil u us),
                RootedTree.numNodes_node]
              have hmem := listMax_mem_of_ne_nil (by simp : ((u :: us).map RootedTree.height) ≠ [])
              obtain ⟨v, hv, hve⟩ := List.mem_map.mp hmem
              have h1 := ih v hv
              have h2 := List.le_sum_of_mem (List.mem_map_of_mem hv (f := RootedTree.numNodes))
              omega
        have hy1 : y.1 ≤ c' := by
          have hm1 : y.1 ∈ (completeKaryTree k c').subtreeSizes := by
            rw [← RootedTree.map_fst_sizeHeightDepths]
            exact List.mem_map_of_mem hy_mem
          rw [← hnum_eq]
          exact (RootedTree.mem_subtreeSizes_bounds hm1).2
        have hy21 : y.2.1 ≤ c' := by
          have hm1 : y.2.1 ∈ (completeKaryTree k c').heights := by
            rw [← RootedTree.map_height_sizeHeightDepths]
            exact List.mem_map_of_mem hy_mem
          have h1 := RootedTree.mem_heights_le hm1
          have h2 := hht_lt (completeKaryTree k c')
          omega
        have hy22 : y.2.2 ≤ c' := by
          have hm1 : y.2.2 ∈ (completeKaryTree k c').depths := by
            rw [← RootedTree.map_depth_sizeHeightDepths]
            exact List.mem_map_of_mem hy_mem
          have h1 : y.2.2 ≤ listMax (completeKaryTree k c').depths := le_listMax_of_mem hm1
          rw [RootedTree.listMax_depths] at h1
          have h2 := hht_lt (completeKaryTree k c')
          omega
        have hc'd_le : c' + d ≤ 22 * k ^ 5 * (S + 1) ^ 2 := by
          have h1 : c_lo ≤ 21 * k ^ 5 * (S + 1) ^ 2 := by
            have hk45 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
            calc c_lo ≤ 21 * (k ^ 4 * (S + 1) ^ 2) := by rw [← Nat.mul_assoc]; exact hclo_le
              _ ≤ 21 * (k ^ 5 * (S + 1) ^ 2) :=
                Nat.mul_le_mul_left 21 (Nat.mul_le_mul_right _ hk45)
              _ = 21 * k ^ 5 * (S + 1) ^ 2 := by ring
          have h3 : δ + d ≤ k ^ 5 * (S + 1) ^ 2 := by
            have hk2 : 2 * k ≤ k ^ 5 := by
              have h4 : 2 ≤ k ^ 4 := le_trans (by omega) (Nat.pow_le_pow_left hk 4)
              calc 2 * k ≤ k ^ 4 * k := Nat.mul_le_mul_right k h4
                _ = k ^ 5 := by ring
            have hS2 : S + 1 ≤ (S + 1) ^ 2 := Nat.le_self_pow (by omega) (S + 1)
            have hd_k : d ≤ k * (S + 1) :=
              hd_le.trans (Nat.le_mul_of_pos_left (S + 1) (by omega))
            calc δ + d ≤ k * (S + 1) + k * (S + 1) := Nat.add_le_add hδ_le hd_k
              _ = (2 * k) * (S + 1) := by ring
              _ ≤ k ^ 5 * (S + 1) ^ 2 := Nat.mul_le_mul hk2 hS2
          omega
        dsimp only []
        exact ⟨hbound_le_big _ (by omega), hbound_le_big _ (by omega), hbound_le_big _ (by omega)⟩
  · have hvf : isValidKPwTForTree k I = false := Bool.eq_false_iff.mpr hval
    rw [kpwtToTreeSHD_of_invalid hvf] at hx
    simp only [List.mem_cons, List.mem_map, List.mem_append] at hx
    have hS_le : S ≤ 24 * k ^ 6 * (S + 1) ^ 3 := by
      have h1 : 1 ≤ 24 * k ^ 6 := Nat.mul_pos (by omega) (Nat.one_le_pow 6 k (by omega))
      have h2 : S ≤ (S + 1) ^ 3 := (Nat.le_succ S).trans (Nat.le_self_pow (by omega) (S + 1))
      calc S = 1 * S := by ring
        _ ≤ (24 * k ^ 6) * (S + 1) ^ 3 := Nat.mul_le_mul h1 h2
        _ = 24 * k ^ 6 * (S + 1) ^ 3 := by ring
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · have ha_le : a ≤ S := by
        rcases ha with h1 | h2
        · exact ((le_listMax_of_mem h1).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
        · exact ((le_listMax_of_mem h2).trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
      exact ⟨ha_le.trans hS_le, Nat.zero_le _, Nat.zero_le _⟩

/-! ### Encoding-length monotonicity helpers across projections -/

private theorem length_encList_fst_le_pair {α : Type} (encA : α ↪ List Bool) (L : List (ℕ × α)) :
    (encNatList (L.map Prod.fst)).length ≤ (encList (encPair encNat encA) L).length := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, length_encNatList_cons, length_encList_cons, length_encPair]
    omega

private theorem length_encList_fst_le_triple (L : List (ℕ × (ℕ × ℕ))) :
    (encNatList (L.map Prod.fst)).length ≤ (encTripleList L).length :=
  length_encList_fst_le_pair (encPair encNat encNat) L

private theorem length_encList_fst_le_pairProj {f : ℕ × (ℕ × ℕ) → ℕ} (L : List (ℕ × (ℕ × ℕ))) :
    (encNatList (L.map Prod.fst)).length ≤ (encPairList (L.map fun x => (x.1, f x))).length := by
  have h := length_encList_fst_le_pair encNat (L.map fun x => (x.1, f x))
  rw [List.map_map] at h
  exact h

/-! ### Unified lift from `kpwtToTreeSHD` to any projection problem -/

private theorem stronglyNPComplete_of_shd_proj {β : Type} (encB : β ↪ List Bool) (maxB : β → ℕ)
    (B : Set β) {k : ℕ} (hk : 2 ≤ k) (full : Bool)
    (proj : List (ℕ × (ℕ × ℕ)) → β)
    (hB_NP : B ∈ NP encB)
    (hmaxB : ComputableInPolyTime maxB encB encNat)
    (hno : ∃ y₀, y₀ ∉ B)
    (hproj_poly : ComputableInPolyTime proj encTripleList encB)
    (hmem_fwd : ∀ I, I ∈ KPwT k → proj (kpwtToTreeSHD k full I) ∈ B)
    (hmem_bwd : ∀ I, proj (kpwtToTreeSHD k full I) ∈ B →
      ∃ t : RootedTree, t.IsKary k ∧ t.subtreeSizes.Perm ((kpwtToTreeSHD k full I).map Prod.fst))
    (hlen_proj : ∀ L, (encNatList (L.map Prod.fst)).length ≤ (encB (proj L)).length)
    (hmax_proj : ∀ L, maxB (proj L) ≤ tripleListMax L) :
    StronglyNPComplete encB maxB B := by
  refine (KPwT_stronglyNPComplete hk).of_pseudoPolyTransformation
    hB_NP computableInPolyTime_maxValKPwT hmaxB hno ?_
  refine ⟨fun I => proj (kpwtToTreeSHD k full I), fun I => ?_,
    hproj_poly.comp' (computableInPolyTime_kpwtToTreeSHD hk full), ?_, ?_⟩
  · constructor
    · exact hmem_fwd I
    · intro hB
      obtain ⟨t, htK, hperm⟩ := hmem_bwd I hB
      exact kpwtToTreeSHD_converse hk full htK hperm
  · refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 4, fun I => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h1 := length_encKPwT_le_kpwtToTreeSHD_sizes hk full I
    have h2 := hlen_proj (kpwtToTreeSHD k full I)
    omega
  · refine ⟨Polynomial.C (24 * k ^ 6) * (Polynomial.X + 1) ^ 3, fun I => ?_⟩
    exact (hmax_proj (kpwtToTreeSHD k full I)).trans (tripleListMax_kpwtToTreeSHD_le hk full I)

/-! ### Section 3.1.3 & Corollary 3.2: Subtree Sizes (`k`-ary and Full `k`-ary) -/

/-- **Section 3.1.3**: Realizing a `k`-ary tree from its subtree-size multiset `I_S` is
Strongly NP-Complete for every fixed `k ≥ 2`. -/
theorem SubtreeSizeRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encNatList listMax (SubtreeSizeRealizable k) :=
  stronglyNPComplete_of_shd_proj encNatList listMax (SubtreeSizeRealizable k) hk false
    (List.map Prod.fst) (SubtreeSizeRealizable_mem_NP k) computableInPolyTime_listMax
    ⟨[0], fun ⟨t, _, hp⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encPair encNat encNat)))
    (fun _ hI => by
      obtain ⟨t, htK, hp⟩ := kpwtToTreeSHD_forward hk false hI
      exact ⟨t, by simpa using htK, by simpa using hp.map Prod.fst⟩)
    (fun _ ⟨t, htK, hp⟩ => ⟨t, htK, hp⟩)
    (fun _ => le_rfl)
    (fun L => le_max_left _ _)

/-- **Section 3.1.3 (NP-Completeness)**: `SubtreeSizeRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem SubtreeSizeRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encNatList (SubtreeSizeRealizable k) :=
  (SubtreeSizeRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_listMax
    ⟨[0], fun ⟨t, _, hp⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 3.2**: Realizing a full `k`-ary tree from its subtree-size multiset `I_S` is
Strongly NP-Complete for every fixed `k ≥ 2`. -/
theorem FullSubtreeSizeRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encNatList listMax (FullSubtreeSizeRealizable k) :=
  stronglyNPComplete_of_shd_proj encNatList listMax (FullSubtreeSizeRealizable k) hk true
    (List.map Prod.fst) (FullSubtreeSizeRealizable_mem_NP k) computableInPolyTime_listMax
    ⟨[0], fun ⟨t, _, hp⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encPair encNat encNat)))
    (fun _ hI => by
      obtain ⟨t, htF, hp⟩ := kpwtToTreeSHD_forward hk true hI
      exact ⟨t, by simpa using htF, by simpa using hp.map Prod.fst⟩)
    (fun _ ⟨t, htF, hp⟩ => ⟨t, RootedTree.IsFullKary.isKary htF, hp⟩)
    (fun _ => le_rfl)
    (fun L => le_max_left _ _)

/-- **Corollary 3.2 (NP-Completeness)**: `FullSubtreeSizeRealizable k` is NP-Complete for
`k ≥ 2`. -/
theorem FullSubtreeSizeRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encNatList (FullSubtreeSizeRealizable k) :=
  (FullSubtreeSizeRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_listMax
    ⟨[0], fun ⟨t, _, hp⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

/-! ### Corollary 5.1: Subtree Sizes and Depths (Sync & Async, `k`-ary & Full `k`-ary) -/

private theorem pairListMax_sizeDepth_le (L : List (ℕ × (ℕ × ℕ))) :
    pairListMax (L.map fun x => (x.1, x.2.2)) ≤ tripleListMax L := by
  simp only [pairListMax_eq_max, tripleListMax_eq_max, List.map_map, Function.comp_def]
  exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

private theorem pairListMax_sizeHeight_le (L : List (ℕ × (ℕ × ℕ))) :
    pairListMax (L.map fun x => (x.1, x.2.1)) ≤ tripleListMax L := by
  simp only [pairListMax_eq_max, tripleListMax_eq_max, List.map_map, Function.comp_def]
  exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

private theorem asyncPairMax_sizeDepth_le (L : List (ℕ × (ℕ × ℕ))) :
    asyncPairMax (L.map Prod.fst, L.map fun x => x.2.2) ≤ tripleListMax L := by
  simp only [asyncPairMax, tripleListMax_eq_max, pairListMax_eq_max, List.map_map,
    Function.comp_def]
  exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

private theorem asyncPairMax_sizeHeight_le (L : List (ℕ × (ℕ × ℕ))) :
    asyncPairMax (L.map Prod.fst, L.map fun x => x.2.1) ≤ tripleListMax L := by
  simp only [asyncPairMax, tripleListMax_eq_max, pairListMax_eq_max, List.map_map,
    Function.comp_def]
  exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

private theorem asyncTripleMax_proj_le (L : List (ℕ × (ℕ × ℕ))) :
    asyncTripleMax (L.map Prod.fst, (L.map fun x => x.2.1, L.map fun x => x.2.2)) ≤
      tripleListMax L := by
  simp only [asyncTripleMax, asyncPairMax, tripleListMax_eq_max, pairListMax_eq_max, List.map_map,
    Function.comp_def]
  exact le_rfl

private theorem computableInPolyTime_projSizeDepth :
    ComputableInPolyTime (fun L : List (ℕ × (ℕ × ℕ)) => L.map fun x => (x.1, x.2.2))
      encTripleList encPairList :=
  ComputableInPolyTime.map
    ((ComputableInPolyTime.fst encNat (encPair encNat encNat)).prod
      ((ComputableInPolyTime.snd encNat encNat).comp'
        (ComputableInPolyTime.snd encNat (encPair encNat encNat))))

private theorem computableInPolyTime_projSizeHeight :
    ComputableInPolyTime (fun L : List (ℕ × (ℕ × ℕ)) => L.map fun x => (x.1, x.2.1))
      encTripleList encPairList :=
  ComputableInPolyTime.map
    ((ComputableInPolyTime.fst encNat (encPair encNat encNat)).prod
      ((ComputableInPolyTime.fst encNat encNat).comp'
        (ComputableInPolyTime.snd encNat (encPair encNat encNat))))

private theorem computableInPolyTime_projAsyncSizeDepth :
    ComputableInPolyTime
      (fun L : List (ℕ × (ℕ × ℕ)) => (L.map Prod.fst, L.map fun x => x.2.2))
      encTripleList encAsyncPair :=
  (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encPair encNat encNat))).prod
    (ComputableInPolyTime.map
      ((ComputableInPolyTime.snd encNat encNat).comp'
        (ComputableInPolyTime.snd encNat (encPair encNat encNat))))

private theorem computableInPolyTime_projAsyncSizeHeight :
    ComputableInPolyTime
      (fun L : List (ℕ × (ℕ × ℕ)) => (L.map Prod.fst, L.map fun x => x.2.1))
      encTripleList encAsyncPair :=
  (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encPair encNat encNat))).prod
    (ComputableInPolyTime.map
      ((ComputableInPolyTime.fst encNat encNat).comp'
        (ComputableInPolyTime.snd encNat (encPair encNat encNat))))

private theorem computableInPolyTime_projAsyncSizeHeightDepth :
    ComputableInPolyTime
      (fun L : List (ℕ × (ℕ × ℕ)) =>
        (L.map Prod.fst, (L.map fun x => x.2.1, L.map fun x => x.2.2)))
      encTripleList encAsyncTriple :=
  (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encPair encNat encNat))).prod
    ((ComputableInPolyTime.map
        ((ComputableInPolyTime.fst encNat encNat).comp'
          (ComputableInPolyTime.snd encNat (encPair encNat encNat)))).prod
      (ComputableInPolyTime.map
        ((ComputableInPolyTime.snd encNat encNat).comp'
          (ComputableInPolyTime.snd encNat (encPair encNat encNat)))))

/-- **Corollary 5.1**: Synchronized `(size, depth)` realizability for `k`-ary trees is Strongly
NP-Complete for `k ≥ 2`. -/
theorem SyncSizeDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encPairList pairListMax (SyncSizeDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encPairList pairListMax (SyncSizeDepthRealizable k) hk false
    (fun L => L.map fun x => (x.1, x.2.2)) (SyncSizeDepthRealizable_mem_NP k)
    computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projSizeDepth
    (fun _ hI => by
      obtain ⟨t, htK, hp⟩ := kpwtToTreeSHD_forward hk false hI
      exact ⟨t, by simpa using htK, by
        simpa [RootedTree.map_sizeDepth_sizeHeightDepths] using hp.map fun x => (x.1, x.2.2)⟩)
    (fun _ ⟨t, htK, hp⟩ => ⟨t, htK, by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeDepths, List.map_map] at h1
      exact h1⟩)
    length_encList_fst_le_pairProj pairListMax_sizeDepth_le

/-- **Corollary 5.1**: `SyncSizeDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem SyncSizeDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encPairList (SyncSizeDepthRealizable k) :=
  (SyncSizeDepthRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.1**: Asynchronized `(size, depth)` realizability for `k`-ary trees is Strongly
NP-Complete for `k ≥ 2`. -/
theorem AsyncSizeDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encAsyncPair asyncPairMax (AsyncSizeDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encAsyncPair asyncPairMax (AsyncSizeDepthRealizable k) hk false
    (fun L => (L.map Prod.fst, L.map fun x => x.2.2)) (AsyncSizeDepthRealizable_mem_NP k)
    computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projAsyncSizeDepth
    (fun _ hI => by
      obtain ⟨t, htK, hp⟩ := kpwtToTreeSHD_forward hk false hI
      exact ⟨t, by simpa using htK, by simpa using hp.map Prod.fst,
        by simpa using hp.map fun x => x.2.2⟩)
    (fun _ ⟨t, htK, hp, _⟩ => ⟨t, htK, hp⟩)
    (fun L => by rw [length_encAsyncPair]; dsimp only []; omega) asyncPairMax_sizeDepth_le

/-- **Corollary 5.1**: `AsyncSizeDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem AsyncSizeDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encAsyncPair (AsyncSizeDepthRealizable k) :=
  (AsyncSizeDepthRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.1**: Synchronized `(size, depth)` realizability for full `k`-ary trees is
Strongly NP-Complete for `k ≥ 2`. -/
theorem FullSyncSizeDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encPairList pairListMax (FullSyncSizeDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encPairList pairListMax (FullSyncSizeDepthRealizable k) hk true
    (fun L => L.map fun x => (x.1, x.2.2)) (FullSyncSizeDepthRealizable_mem_NP k)
    computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projSizeDepth
    (fun _ hI => by
      obtain ⟨t, htF, hp⟩ := kpwtToTreeSHD_forward hk true hI
      exact ⟨t, by simpa using htF, by
        simpa [RootedTree.map_sizeDepth_sizeHeightDepths] using hp.map fun x => (x.1, x.2.2)⟩)
    (fun _ ⟨t, htF, hp⟩ => ⟨t, RootedTree.IsFullKary.isKary htF, by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeDepths, List.map_map] at h1
      exact h1⟩)
    length_encList_fst_le_pairProj pairListMax_sizeDepth_le

/-- **Corollary 5.1**: `FullSyncSizeDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem FullSyncSizeDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encPairList (FullSyncSizeDepthRealizable k) :=
  (FullSyncSizeDepthRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.1**: Asynchronized `(size, depth)` realizability for full `k`-ary trees is
Strongly NP-Complete for `k ≥ 2`. -/
theorem FullAsyncSizeDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encAsyncPair asyncPairMax (FullAsyncSizeDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encAsyncPair asyncPairMax (FullAsyncSizeDepthRealizable k) hk true
    (fun L => (L.map Prod.fst, L.map fun x => x.2.2)) (FullAsyncSizeDepthRealizable_mem_NP k)
    computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projAsyncSizeDepth
    (fun _ hI => by
      obtain ⟨t, htF, hp⟩ := kpwtToTreeSHD_forward hk true hI
      exact ⟨t, by simpa using htF, by simpa using hp.map Prod.fst,
        by simpa using hp.map fun x => x.2.2⟩)
    (fun _ ⟨t, htF, hp, _⟩ => ⟨t, RootedTree.IsFullKary.isKary htF, hp⟩)
    (fun L => by rw [length_encAsyncPair]; dsimp only []; omega) asyncPairMax_sizeDepth_le

/-- **Corollary 5.1**: `FullAsyncSizeDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem FullAsyncSizeDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encAsyncPair (FullAsyncSizeDepthRealizable k) :=
  (FullAsyncSizeDepthRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

/-! ### Corollary 5.2: Subtree Sizes and Heights (Sync & Async, `k`-ary & Full `k`-ary) -/

/-- **Corollary 5.2**: Synchronized `(size, height)` realizability for `k`-ary trees is Strongly
NP-Complete for `k ≥ 2`. -/
theorem SyncSizeHeightRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encPairList pairListMax (SyncSizeHeightRealizable k) :=
  stronglyNPComplete_of_shd_proj encPairList pairListMax (SyncSizeHeightRealizable k) hk false
    (fun L => L.map fun x => (x.1, x.2.1)) (SyncSizeHeightRealizable_mem_NP k)
    computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeights] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projSizeHeight
    (fun _ hI => by
      obtain ⟨t, htK, hp⟩ := kpwtToTreeSHD_forward hk false hI
      exact ⟨t, by simpa using htK, by
        simpa [RootedTree.map_sizeHeight_sizeHeightDepths] using hp.map fun x => (x.1, x.2.1)⟩)
    (fun _ ⟨t, htK, hp⟩ => ⟨t, htK, by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeights, List.map_map] at h1
      exact h1⟩)
    length_encList_fst_le_pairProj pairListMax_sizeHeight_le

/-- **Corollary 5.2**: `SyncSizeHeightRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem SyncSizeHeightRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encPairList (SyncSizeHeightRealizable k) :=
  (SyncSizeHeightRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeights] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.2**: Asynchronized `(size, height)` realizability for `k`-ary trees is Strongly
NP-Complete for `k ≥ 2`. -/
theorem AsyncSizeHeightRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encAsyncPair asyncPairMax (AsyncSizeHeightRealizable k) :=
  stronglyNPComplete_of_shd_proj encAsyncPair asyncPairMax (AsyncSizeHeightRealizable k) hk false
    (fun L => (L.map Prod.fst, L.map fun x => x.2.1)) (AsyncSizeHeightRealizable_mem_NP k)
    computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projAsyncSizeHeight
    (fun _ hI => by
      obtain ⟨t, htK, hp⟩ := kpwtToTreeSHD_forward hk false hI
      exact ⟨t, by simpa using htK, by simpa using hp.map Prod.fst,
        by simpa using hp.map fun x => x.2.1⟩)
    (fun _ ⟨t, htK, hp, _⟩ => ⟨t, htK, hp⟩)
    (fun L => by rw [length_encAsyncPair]; dsimp only []; omega) asyncPairMax_sizeHeight_le

/-- **Corollary 5.2**: `AsyncSizeHeightRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem AsyncSizeHeightRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encAsyncPair (AsyncSizeHeightRealizable k) :=
  (AsyncSizeHeightRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.2**: Synchronized `(size, height)` realizability for full `k`-ary trees is
Strongly NP-Complete for `k ≥ 2`. -/
theorem FullSyncSizeHeightRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encPairList pairListMax (FullSyncSizeHeightRealizable k) :=
  stronglyNPComplete_of_shd_proj encPairList pairListMax (FullSyncSizeHeightRealizable k) hk true
    (fun L => L.map fun x => (x.1, x.2.1)) (FullSyncSizeHeightRealizable_mem_NP k)
    computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeights] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projSizeHeight
    (fun _ hI => by
      obtain ⟨t, htF, hp⟩ := kpwtToTreeSHD_forward hk true hI
      exact ⟨t, by simpa using htF, by
        simpa [RootedTree.map_sizeHeight_sizeHeightDepths] using hp.map fun x => (x.1, x.2.1)⟩)
    (fun _ ⟨t, htF, hp⟩ => ⟨t, RootedTree.IsFullKary.isKary htF, by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeights, List.map_map] at h1
      exact h1⟩)
    length_encList_fst_le_pairProj pairListMax_sizeHeight_le

/-- **Corollary 5.2**: `FullSyncSizeHeightRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem FullSyncSizeHeightRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encPairList (FullSyncSizeHeightRealizable k) :=
  (FullSyncSizeHeightRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_pairListMax
    ⟨[(0, 0)], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeights] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.2**: Asynchronized `(size, height)` realizability for full `k`-ary trees is
Strongly NP-Complete for `k ≥ 2`. -/
theorem FullAsyncSizeHeightRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encAsyncPair asyncPairMax (FullAsyncSizeHeightRealizable k) :=
  stronglyNPComplete_of_shd_proj encAsyncPair asyncPairMax (FullAsyncSizeHeightRealizable k) hk true
    (fun L => (L.map Prod.fst, L.map fun x => x.2.1)) (FullAsyncSizeHeightRealizable_mem_NP k)
    computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projAsyncSizeHeight
    (fun _ hI => by
      obtain ⟨t, htF, hp⟩ := kpwtToTreeSHD_forward hk true hI
      exact ⟨t, by simpa using htF, by simpa using hp.map Prod.fst,
        by simpa using hp.map fun x => x.2.1⟩)
    (fun _ ⟨t, htF, hp, _⟩ => ⟨t, RootedTree.IsFullKary.isKary htF, hp⟩)
    (fun L => by rw [length_encAsyncPair]; dsimp only []; omega) asyncPairMax_sizeHeight_le

/-- **Corollary 5.2**: `FullAsyncSizeHeightRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem FullAsyncSizeHeightRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encAsyncPair (FullAsyncSizeHeightRealizable k) :=
  (FullAsyncSizeHeightRealizable_stronglyNPComplete hk).npComplete computableInPolyTime_asyncPairMax
    ⟨([0], [0]), fun ⟨t, _, hp, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

/-! ### Corollary 5.3: Subtree Sizes, Heights, and Depths (Sync & Async, `k`-ary & Full) -/

/-- **Corollary 5.3**: Synchronized `(size, (height, depth))` realizability for `k`-ary trees is
Strongly NP-Complete for `k ≥ 2`. -/
theorem SyncSizeHeightDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encTripleList tripleListMax (SyncSizeHeightDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encTripleList tripleListMax (SyncSizeHeightDepthRealizable k)
    hk false id (SyncSizeHeightDepthRealizable_mem_NP k) computableInPolyTime_tripleListMax
    ⟨[(0, (0, 0))], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeightDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩
    ComputableInPolyTime.id'
    (fun _ hI => by
      obtain ⟨t, htK, hp⟩ := kpwtToTreeSHD_forward hk false hI
      exact ⟨t, by simpa using htK, hp⟩)
    (fun _ ⟨t, htK, hp⟩ => ⟨t, htK, by simpa using hp.map Prod.fst⟩)
    length_encList_fst_le_triple (fun _ => le_rfl)

/-- **Corollary 5.3**: `SyncSizeHeightDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem SyncSizeHeightDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encTripleList (SyncSizeHeightDepthRealizable k) :=
  (SyncSizeHeightDepthRealizable_stronglyNPComplete hk).npComplete
    computableInPolyTime_tripleListMax
    ⟨[(0, (0, 0))], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeightDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.3**: Asynchronized `(size, height, depth)` realizability for `k`-ary trees is
Strongly NP-Complete for `k ≥ 2`. -/
theorem AsyncSizeHeightDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encAsyncTriple asyncTripleMax (AsyncSizeHeightDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encAsyncTriple asyncTripleMax (AsyncSizeHeightDepthRealizable k)
    hk false (fun L => (L.map Prod.fst, (L.map fun x => x.2.1, L.map fun x => x.2.2)))
    (AsyncSizeHeightDepthRealizable_mem_NP k) computableInPolyTime_asyncTripleMax
    ⟨([0], ([0], [0])), fun ⟨t, _, hp, _, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projAsyncSizeHeightDepth
    (fun _ hI => by
      obtain ⟨t, htK, hp⟩ := kpwtToTreeSHD_forward hk false hI
      exact ⟨t, by simpa using htK, by simpa using hp.map Prod.fst,
        by simpa using hp.map fun x => x.2.1, by simpa using hp.map fun x => x.2.2⟩)
    (fun _ ⟨t, htK, hp, _, _⟩ => ⟨t, htK, hp⟩)
    (fun L => by rw [length_encAsyncTriple]; dsimp only []; omega) asyncTripleMax_proj_le

/-- **Corollary 5.3**: `AsyncSizeHeightDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem AsyncSizeHeightDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encAsyncTriple (AsyncSizeHeightDepthRealizable k) :=
  (AsyncSizeHeightDepthRealizable_stronglyNPComplete hk).npComplete
    computableInPolyTime_asyncTripleMax
    ⟨([0], ([0], [0])), fun ⟨t, _, hp, _, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.3**: Synchronized `(size, (height, depth))` realizability for full `k`-ary trees
is Strongly NP-Complete for `k ≥ 2`. -/
theorem FullSyncSizeHeightDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encTripleList tripleListMax (FullSyncSizeHeightDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encTripleList tripleListMax (FullSyncSizeHeightDepthRealizable k)
    hk true id (FullSyncSizeHeightDepthRealizable_mem_NP k) computableInPolyTime_tripleListMax
    ⟨[(0, (0, 0))], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeightDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩
    ComputableInPolyTime.id'
    (fun _ hI => by
      obtain ⟨t, htF, hp⟩ := kpwtToTreeSHD_forward hk true hI
      exact ⟨t, by simpa using htF, hp⟩)
    (fun _ ⟨t, htF, hp⟩ => ⟨t, RootedTree.IsFullKary.isKary htF, by simpa using hp.map Prod.fst⟩)
    length_encList_fst_le_triple (fun _ => le_rfl)

/-- **Corollary 5.3**: `FullSyncSizeHeightDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem FullSyncSizeHeightDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encTripleList (FullSyncSizeHeightDepthRealizable k) :=
  (FullSyncSizeHeightDepthRealizable_stronglyNPComplete hk).npComplete
    computableInPolyTime_tripleListMax
    ⟨[(0, (0, 0))], fun ⟨t, _, hp⟩ => by
      have h1 := hp.map Prod.fst; rw [RootedTree.map_fst_sizeHeightDepths] at h1
      have := (RootedTree.mem_subtreeSizes_bounds (h1.symm.subset List.mem_cons_self)).1; omega⟩

/-- **Corollary 5.3**: Asynchronized `(size, height, depth)` realizability for full `k`-ary trees
is Strongly NP-Complete for `k ≥ 2`. -/
theorem FullAsyncSizeHeightDepthRealizable_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encAsyncTriple asyncTripleMax (FullAsyncSizeHeightDepthRealizable k) :=
  stronglyNPComplete_of_shd_proj encAsyncTriple asyncTripleMax
    (FullAsyncSizeHeightDepthRealizable k) hk true
    (fun L => (L.map Prod.fst, (L.map fun x => x.2.1, L.map fun x => x.2.2)))
    (FullAsyncSizeHeightDepthRealizable_mem_NP k) computableInPolyTime_asyncTripleMax
    ⟨([0], ([0], [0])), fun ⟨t, _, hp, _, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩
    computableInPolyTime_projAsyncSizeHeightDepth
    (fun _ hI => by
      obtain ⟨t, htF, hp⟩ := kpwtToTreeSHD_forward hk true hI
      exact ⟨t, by simpa using htF, by simpa using hp.map Prod.fst,
        by simpa using hp.map fun x => x.2.1, by simpa using hp.map fun x => x.2.2⟩)
    (fun _ ⟨t, htF, hp, _, _⟩ => ⟨t, RootedTree.IsFullKary.isKary htF, hp⟩)
    (fun L => by rw [length_encAsyncTriple]; dsimp only []; omega) asyncTripleMax_proj_le

/-- **Corollary 5.3**: `FullAsyncSizeHeightDepthRealizable k` is NP-Complete for `k ≥ 2`. -/
theorem FullAsyncSizeHeightDepthRealizable_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encAsyncTriple (FullAsyncSizeHeightDepthRealizable k) :=
  (FullAsyncSizeHeightDepthRealizable_stronglyNPComplete hk).npComplete
    computableInPolyTime_asyncTripleMax
    ⟨([0], ([0], [0])), fun ⟨t, _, hp, _, _⟩ => by
      have := (RootedTree.mem_subtreeSizes_bounds (hp.symm.subset List.mem_cons_self)).1; omega⟩

end Papers.arxiv_1510_00958
