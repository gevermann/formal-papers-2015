module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.Hardness
public import Papers.arxiv_1512_08168.SLT2LinearTime
public import Papers.arxiv_1512_08168.SLTToNFA
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Strictly Locally Testable Languages: `2-SLT` and `3-SLT` Hardness (Section 5)

Formalization of Section 5 of Kazuhiro Inaba, *Quick Brown Fox in Formal Languages*
(`arXiv:1512.08168`, `main.tex:331-406`):

* Polynomial-time conversions `slt2ToNFA` and `slt3ToNFA` live in `SLTToNFA.lean`
  (`main.tex:346-348`).
* **Proposition 5.1 (`main.tex:352-358`)**: `SLTPerfectPangram 2` is `NP`-hard (and
  `NP`-complete) via reduction from `DirHamPathAny`.
* **Theorem 5.2 (`main.tex:366-382`)**: proved in `SLT2LinearTime.lean`
  (`slt2Pangram_uniformLinearTime` and `slt2Pangram_mem_P`).
* **Theorem 5.3 (`main.tex:387-405`)**: `SLTPangram 3` (and `SLTPerfectPangram 3`, Table 1) are
  `NP`-hard and `NP`-complete via Inaba's alphabet `Σ = V ∪ {1, ..., |V|}` reduction from
  `DirHamPathAny`.

## Main definitions

* `hamPathToSLT2`: reduction from `DirHamPathAny` to `SLTPerfectPangram 2`.
* `hamPathToSLT3`: Inaba's reduction from `DirHamPathAny` to `SLTPangram 3` and
  `SLTPerfectPangram 3`.

## Main results

* `slt2PerfectPangram_npHard`, `slt2PerfectPangram_npComplete`: Proposition 5.1.
* `slt3Pangram_npHard`, `slt3Pangram_npComplete`, `slt3PerfectPangram_npHard`,
  `slt3PerfectPangram_npComplete`: Theorem 5.3 and Table 1.
-/

public section

namespace Papers.arxiv_1512_08168

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
open Cslib.Algorithms.Lean.DFS

private theorem nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)] at h
      have hle := List.toFinset_card_le xs
      simp only [List.length_cons] at h
      omega
    · rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using ha)] at h
      simp only [List.length_cons] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

/-! ### Proposition 5.1: `SLTPerfectPangram 2` is `NP`-Complete -/

/-- Reduction from `DirHamPathAny` to `SLTPerfectPangram 2` (`main.tex:352-358`):
`S = E = Σ` and `I = { [u, v] | (u, v) ∈ E }`. -/
@[expose] def hamPathToSLT2 (G : Graph) : SLTInstance :=
  let vs := G.distinctVertices
  let n := vs.length
  let allSingle := (List.range n).map fun i => [i]
  let edges := (List.range n).flatMap fun u =>
    (List.range n).flatMap fun v =>
      if G.arcBool (vs.getD u 0) (vs.getD v 0) then [[u, v]] else []
  { alphaSize := n
    startSet := allSingle
    interiorSet := edges
    endSet := allSingle }

/-- `hamPathToSLT2 G` has a perfect pangram iff `G ∈ DirHamPathAny`. -/
theorem hamPathToSLT2_mem_iff (G : Graph) :
    hamPathToSLT2 G ∈ SLTPerfectPangram 2 ↔ G ∈ DirHamPathAny := by
  rw [mem_sltPerfectPangram_iff]
  let vs := G.distinctVertices
  let n := vs.length
  have hα : (hamPathToSLT2 G).alphaSize = n := rfl
  have hnd_vs : vs.Nodup := G.nodup_distinctVertices
  have hmem_vs : ∀ v, v ∈ vs ↔ v ∈ G.vertices := fun _ => G.mem_distinctVertices
  have hlang : ∀ w : List (Fin (hamPathToSLT2 G).alphaSize),
      w ∈ (hamPathToSLT2 G).language 2 ↔
        w ≠ [] ∧ w.IsChain fun u v =>
          (vs[u.val]'(Nat.lt_of_lt_of_eq u.isLt hα),
           vs[v.val]'(Nat.lt_of_lt_of_eq v.isLt hα)) ∈ G.edges := by
    intro w
    rw [mem_slt2_language_iff]
    have hst : ∀ u : Fin (hamPathToSLT2 G).alphaSize, [u.val] ∈ (hamPathToSLT2 G).startSet :=
      fun u => List.mem_map.mpr ⟨u.val, List.mem_range.mpr (Nat.lt_of_lt_of_eq u.isLt hα), rfl⟩
    have hed : ∀ u : Fin (hamPathToSLT2 G).alphaSize, [u.val] ∈ (hamPathToSLT2 G).endSet := hst
    have hedge : ∀ u v : Fin (hamPathToSLT2 G).alphaSize, Edge (slt2Adj (hamPathToSLT2 G)) u v ↔
        (vs[u.val]'(Nat.lt_of_lt_of_eq u.isLt hα),
         vs[v.val]'(Nat.lt_of_lt_of_eq v.isLt hα)) ∈ G.edges := by
      intro u v
      rw [edge_slt2Adj_iff]
      simp only [hamPathToSLT2, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨x, hx, y, hy, hmem⟩
        split_ifs at hmem with harc
        · simp only [List.mem_singleton, List.cons.injEq, and_true] at hmem
          rcases hmem with ⟨hxu, hyv⟩
          rw [List.getD_eq_getElem _ 0 hx, List.getD_eq_getElem _ 0 hy] at harc
          have he : (vs[x]'hx, vs[y]'hy) ∈ G.edges := (G.arcBool_eq_true_iff _ _).mp harc
          have h1 : vs[x]'hx = vs[u.val]'(Nat.lt_of_lt_of_eq u.isLt hα) := by simp only [hxu]
          have h2 : vs[y]'hy = vs[v.val]'(Nat.lt_of_lt_of_eq v.isLt hα) := by simp only [hyv]
          rwa [h1, h2] at he
        · simp at hmem
      · intro h
        have hu : u.val < vs.length := Nat.lt_of_lt_of_eq u.isLt hα
        have hv : v.val < vs.length := Nat.lt_of_lt_of_eq v.isLt hα
        refine ⟨u.val, hu, v.val, hv, ?_⟩
        rw [List.getD_eq_getElem _ 0 hu, List.getD_eq_getElem _ 0 hv,
          (G.arcBool_eq_true_iff _ _).mpr h]
        simp
    constructor
    · rintro ⟨hd, tl, rfl, -, -, hch⟩
      exact ⟨List.cons_ne_nil _ _, hch.imp fun _ _ h => (hedge _ _).mp h⟩
    · rintro ⟨hne, hch⟩
      cases w with
      | nil => exact absurd rfl hne
      | cons hd tl =>
        exact ⟨hd, tl, rfl, hst hd, hed _, hch.imp fun _ _ h => (hedge _ _).mpr h⟩
  constructor
  · rintro ⟨w, hwL, hwE⟩
    rw [mem_perfectPangramLanguage_iff] at hwE
    obtain ⟨hne, hch⟩ := (hlang w).mp hwL
    let f : Fin (hamPathToSLT2 G).alphaSize → ℕ := fun i =>
      vs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hα)
    refine ⟨w.map f, ?_, ?_, by simp [hne], ?_⟩
    · refine (List.nodup_map_iff_inj_on hwE.1).mpr ?_
      intro i _ j _ hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_vs).mp hij)
    · intro v
      rw [← hmem_vs]
      constructor
      · intro hv; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv; exact List.getElem_mem _
      · intro hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        have hk' : k < (hamPathToSLT2 G).alphaSize := Nat.lt_of_lt_of_eq hk hα.symm
        exact List.mem_map.mpr ⟨⟨k, hk'⟩, hwE.2 ⟨k, hk'⟩, rfl⟩
    · rw [List.isChain_map]; exact hch
  · rintro ⟨p, hnd_p, hcov_p, hne_p, hch_p⟩
    have hp_mem : ∀ x ∈ p, x ∈ vs := fun x hx => (hmem_vs x).mpr ((hcov_p x).mp hx)
    let f : Fin (hamPathToSLT2 G).alphaSize → ℕ := fun i =>
      vs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hα)
    let toIdx : (x : ℕ) → x ∈ p → Fin (hamPathToSLT2 G).alphaSize := fun x hx =>
      ⟨vs.idxOf x, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr (hp_mem x hx)) hα.symm⟩
    let w : List (Fin (hamPathToSLT2 G).alphaSize) := p.pmap toIdx (fun _ hx => hx)
    have hw_map : w.map f = p := by
      have haux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ∈ p), (l.pmap toIdx hl).map f = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hl
          simp only [List.pmap, List.map_cons]
          congr 1
          · exact List.getElem_idxOf
              (List.idxOf_lt_length_iff.mpr (hp_mem x (hl x List.mem_cons_self)))
          · exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      exact haux p fun _ hx => hx
    refine ⟨w, (hlang w).mpr ⟨?_, ?_⟩, mem_perfectPangramLanguage_iff.mpr ⟨?_, ?_⟩⟩
    · intro hnil; rw [hnil] at hw_map; exact hne_p hw_map.symm
    · exact (List.isChain_map (f := f) (R := fun u v => (u, v) ∈ G.edges)).mp
        (hw_map.symm ▸ hch_p)
    · exact List.Nodup.of_map f (hw_map.symm ▸ hnd_p)
    · intro i
      have hv_in_p : vs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hα) ∈ p :=
        (hcov_p _).mpr ((hmem_vs _).mp (List.getElem_mem _))
      rw [← hw_map] at hv_in_p
      obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hv_in_p
      have : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd_vs).mp hjeq)
      exact this ▸ hj

/-- `hamPathToSLT2` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hamPathToSLT2 :
    ComputableInPolyTime hamPathToSLT2 encGraph encSLT := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by
    have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by
      unfold encGraph; fun_prop
    have hlen : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
      (length (enc := encNat) (encL := encList encNat)).comp hverts
    exact ((computableInPolyTime_selectDistinct encNat).comp
      (hverts.prod ((bitsReplicate true).comp hlen))).of_enc_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp hvs
  have hall : ComputableInPolyTime
      (fun G : Graph => (List.range G.distinctVertices.length).map fun i => [i])
      encGraph (encList (encList encNat)) :=
    ((map ((cons encNat).comp
      (unary_to_binary.prod (const (encOut := encList encNat) [])))).comp
      (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ =>
      congrArg (encList (encList encNat)) (by simp)
  have hedges : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun u =>
          (List.range G.distinctVertices.length).flatMap fun v =>
            if G.arcBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) then [[u, v]]
            else [])
      encGraph (encList (encList encNat)) := by
    let encPar1 := encPair encGraph (encPair (encList encNat) encUnary)
    let encPar2 := encPair encPar1 encUnary
    let encX := encPair encPar2 encUnary
    have hG : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.1)
        encX encGraph := (fst encPar2 encUnary).fst'.fst'
    have hvs' : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.1)
        encX (encList encNat) := (fst encPar2 encUnary).fst'.snd'.fst'
    have hu : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.2)
        encX encUnary := (fst encPar2 encUnary).snd'
    have hv : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.2)
        encX encUnary := snd encPar2 encUnary
    have hvu : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.1.getD x.1.2 0) encX encNat :=
      listGetDWithInput hvs' hu 0
    have hvv : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.1.getD x.2 0) encX encNat :=
      listGetDWithInput hvs' hv 0
    have harc : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ =>
          x.1.1.1.arcBool (x.1.1.2.1.getD x.1.2 0) (x.1.1.2.1.getD x.2 0)) encX encBool := by
      have hGedges : ComputableInPolyTime (fun G : Graph => G.edges) encGraph
          (encList (encPair encNat encNat)) := by unfold encGraph; fun_prop
      let encE := encPair encNat encNat
      have heqPair : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => decide (q.2 = q.1)) (encPair encE encE) encBool :=
        (bool_and'
          (ComputableInPolyTime.beq (snd encE encE).fst' (fst encE encE).fst')
          (ComputableInPolyTime.beq (snd encE encE).snd' (fst encE encE).snd')).of_enc_eq
          fun q => congrArg encBool (by
            rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
            cases ha : (c == a) <;> cases hb : (d == b) <;> simp_all)
      have hmem : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2.any fun e => decide (e = p.1))
          (encPair encE (encList encE)) encBool :=
        anyWith heqPair (fst encE (encList encE)) (snd encE (encList encE))
      exact (hmem.comp ((hvu.prod hvv).prod (hGedges.comp hG))).of_enc_eq fun x =>
        congrArg encBool (by simp [Graph.arcBool])
    have hpair : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => [[x.1.2, x.2]])
        encX (encList (encList encNat)) :=
      (cons (encList encNat)).comp
        (((cons encNat).comp ((unary_to_binary.comp hu).prod
          ((cons encNat).comp ((unary_to_binary.comp hv).prod
            (const (encOut := encList encNat) []))))).prod
          (const (encOut := encList (encList encNat)) []))
    have hinner2 : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ =>
          if x.1.1.1.arcBool (x.1.1.2.1.getD x.1.2 0) (x.1.1.2.1.getD x.2 0) then [[x.1.2, x.2]]
          else []) encX (encList (encList encNat)) :=
      ComputableInPolyTime.ite' harc hpair (const (encOut := encList (encList encNat)) [])
    have hinner1 : ComputableInPolyTime
        (fun y : (Graph × List ℕ × ℕ) × ℕ =>
          (List.range y.1.2.2).flatMap fun v =>
            if y.1.1.arcBool (y.1.2.1.getD y.2 0) (y.1.2.1.getD v 0) then [[y.2, v]] else [])
        encPar2 (encList (encList encNat)) :=
      (flatMapWith hinner2 (id' (encIn := encPar2))
        (ComputableInPolyTime.range.comp (fst encPar1 encUnary).snd'.snd')).of_enc_eq fun _ => rfl
    exact (flatMapWith hinner1 (id'.prod (hvs.prod hn))
      (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_slt_mk hn hall hedges hall).of_enc_eq fun _ => rfl

/-- **Proposition 5.1 (`main.tex:352-358`)**: `SLTPerfectPangram 2` is `NP`-hard. -/
theorem slt2PerfectPangram_npHard :
    NPHard encSLT (SLTPerfectPangram 2) :=
  DirHamPathAny_npHard.trans
    ⟨hamPathToSLT2, computableInPolyTime_hamPathToSLT2,
      fun G => (hamPathToSLT2_mem_iff G).symm⟩

/-- **Proposition 5.1 / Table 1 (`main.tex:352, 535`)**: `SLTPerfectPangram 2` is `NP`-complete. -/
theorem slt2PerfectPangram_npComplete :
    NPComplete encSLT (SLTPerfectPangram 2) := by
  refine ⟨?_, slt2PerfectPangram_npHard⟩
  refine PolyTimeReducible.mem_NP
    ⟨slt2ToNFA, computableInPolyTime_slt2ToNFA, fun s => ?_⟩ nfaPerfectPangram_npComplete.1
  rw [mem_sltPerfectPangram_iff, mem_nfaPerfectPangram_iff]
  change (s.language 2 ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty ↔
    ((slt2ToNFA s).language ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty
  rw [slt2ToNFA_language]
  rfl

/-! ### Theorem 5.3: `SLTPangram 3` and `SLTPerfectPangram 3` are `NP`-Complete -/

/-- Inaba's reduction (`main.tex:391-405`) from `DirHamPathAny` to `SLTPangram 3` (and
`SLTPerfectPangram 3`): alphabet `Σ = V ∪ {1, ..., |V|}` (`Fin (2 * n)`), with
`S = { [v, n] }`, `E = { [v, 2n - 1] }`, and
`I = { [v, n + k, u] | (v, u) ∈ E } ∪ { [n + k, v, n + k + 1] }`. -/
@[expose] def hamPathToSLT3 (G : Graph) : SLTInstance :=
  let vs := G.distinctVertices
  let n := vs.length
  let st := (List.range n).map fun v => [v, n]
  let ed := (List.range n).map fun v => [v, n + (n - 1)]
  let edgeTriples := (List.range n).flatMap fun v =>
    (List.range n).flatMap fun u =>
      if G.arcBool (vs.getD v 0) (vs.getD u 0) then
        (List.range n).map fun k => [v, n + k, u]
      else []
  let stepTriples := (List.range (n - 1)).flatMap fun k =>
    (List.range n).map fun v => [n + k, v, n + k + 1]
  { alphaSize := n + n
    startSet := st
    interiorSet := edgeTriples ++ stepTriples
    endSet := ed }

/-- Every pangram in `(hamPathToSLT3 G).language 3` has exact length `2 * n`, alternating
vertices and counters `n, n+1, ..., 2n-1`, yielding a Hamiltonian path; conversely every
Hamiltonian path yields a perfect pangram in `(hamPathToSLT3 G).language 3`. -/
theorem hamPathToSLT3_mem_pangram_iff (G : Graph) :
    hamPathToSLT3 G ∈ SLTPangram 3 ↔ G ∈ DirHamPathAny := by
  let vs := G.distinctVertices
  let n := vs.length
  let s := hamPathToSLT3 G
  have hα : s.alphaSize = n + n := rfl
  have hn_eq : n = G.distinctVertices.length := rfl
  have hvs_len : vs.length = n := rfl
  have hnd_vs : vs.Nodup := G.nodup_distinctVertices
  have hmem_vs : ∀ v, v ∈ vs ↔ v ∈ G.vertices := fun _ => G.mem_distinctVertices
  by_cases hn0 : n = 0
  · have hno_s : s ∉ SLTPangram 3 := by
      rw [mem_sltPangram_iff]
      rintro ⟨w, hwL, -⟩
      rw [SLTInstance.mem_language_iff] at hwL
      have hlen : 3 - 1 ≤ w.length := hwL.1
      cases w with
      | nil => simp at hlen
      | cons c _ =>
        have : c.val < n + n := hα ▸ c.isLt
        omega
    have hno_G : G ∉ DirHamPathAny := by
      rintro ⟨p, -, hcov, hne, -⟩
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil p hne
      have hv_vs : v ∈ vs := (hmem_vs v).mpr ((hcov v).mp hv)
      have hlen : vs.length = 0 := hn0
      rw [List.eq_nil_of_length_eq_zero hlen] at hv_vs
      simp at hv_vs
    exact ⟨fun h => absurd h hno_s, fun h => absurd h hno_G⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hint_iff : ∀ a b c : ℕ, [a, b, c] ∈ s.interiorSet ↔
        (a < n ∧ c < n ∧ (vs[a]?, vs[c]?) = (some (vs.getD a 0), some (vs.getD c 0)) ∧
          (vs.getD a 0, vs.getD c 0) ∈ G.edges ∧ ∃ k < n, b = n + k) ∨
        (b < n ∧ ∃ k, k + 1 < n ∧ a = n + k ∧ c = n + k + 1) := by
      intro a b c
      simp only [s, hamPathToSLT3, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro (⟨v, hv, u, hu, hmem⟩ | ⟨k, hk, v, hv, heq⟩)
        · split_ifs at hmem with harc
          · simp only [List.mem_map, List.mem_range, List.cons.injEq, and_true] at hmem
            obtain ⟨k, hk, rfl, rfl, rfl⟩ := hmem
            left
            refine ⟨hv, hu, ?_, (G.arcBool_eq_true_iff _ _).mp harc, k, hk, rfl⟩
            simp only [vs, List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hu,
              List.getD_eq_getElem _ 0 hv, List.getD_eq_getElem _ 0 hu]
          · simp at hmem
        · simp only [List.cons.injEq, and_true] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          right
          exact ⟨hv, k, by omega, rfl, rfl⟩
      · rintro (⟨ha, hc, -, hedge, k, hk, rfl⟩ | ⟨hb, k, hk, rfl, rfl⟩)
        · left
          refine ⟨a, ha, c, hc, ?_⟩
          rw [(G.arcBool_eq_true_iff _ _).mpr hedge]
          simp only [↓reduceIte, List.mem_map, List.mem_range]
          exact ⟨k, hk, rfl⟩
        · right
          exact ⟨k, by omega, b, hb, rfl⟩
    rw [mem_sltPangram_iff]
    constructor
    · rintro ⟨w, hwL, hwP⟩
      rw [SLTInstance.mem_language_iff] at hwL
      rw [mem_pangramLanguage_iff] at hwP
      obtain ⟨hlen2, hst, hed, hint⟩ := hwL
      have hw01 : (w[0]'(by omega)).val < n ∧ (w[1]'(by omega)).val = n := by
        have ht : (w.take 2).map Fin.val = [(w[0]'(by omega)).val, (w[1]'(by omega)).val] := by
          apply List.ext_getElem
          · simp; omega
          · intro j hj1 hj2
            have : j = 0 ∨ j = 1 := by simp at hj2; omega
            rcases this with rfl | rfl <;> simp
        rw [ht] at hst
        simp only [hamPathToSLT3, List.mem_map, List.mem_range, List.cons.injEq, and_true] at hst
        obtain ⟨v, hv, h1, h2⟩ := hst
        exact ⟨h1 ▸ hv, h2.symm⟩
      have halt : ∀ j (hj : j < w.length),
          (j % 2 = 0 → (w[j]'hj).val < n) ∧
          (j % 2 = 1 → (w[j]'hj).val = n + j / 2 ∧ j / 2 < n) ∧
          (j % 2 = 0 → 2 ≤ j →
            (vs.getD (w[j - 2]'(by omega)).val 0, vs.getD (w[j]'hj).val 0) ∈ G.edges) := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hj
          by_cases hj0 : j = 0
          · subst hj0; exact ⟨fun _ => hw01.1, fun h => by omega, fun _ h => by omega⟩
          · by_cases hj1 : j = 1
            · subst hj1; exact ⟨fun h => by omega, fun _ => ⟨hw01.2, hn_pos⟩, fun h => by omega⟩
            · have hj2 : 2 ≤ j := by omega
              have hfac := hint (j - 2) (by omega)
              have hslice : ((w.drop (j - 2)).take 3).map Fin.val =
                  [(w[j - 2]'(by omega)).val, (w[j - 1]'(by omega)).val, (w[j]'hj).val] := by
                apply List.ext_getElem
                · simp; omega
                · intro t ht1 ht2
                  have : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht2; omega
                  rcases this with rfl | rfl | rfl <;>
                    simp [show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega]
              rw [hslice, hint_iff] at hfac
              have ih1 := ih (j - 1) (by omega) (by omega)
              have ih2 := ih (j - 2) (by omega) (by omega)
              by_cases heven : j % 2 = 0
              · have h1odd : (j - 1) % 2 = 1 := by omega
                have h2even : (j - 2) % 2 = 0 := by omega
                have hprev_lt : (w[j - 2]'(by omega)).val < n := ih2.1 h2even
                have hmid_eq : (w[j - 1]'(by omega)).val = n + (j - 1) / 2 := (ih1.2.1 h1odd).1
                rcases hfac with ⟨ha, hc, -, hedge, _, _, _⟩ | ⟨hb, _, _, hne, _⟩
                · exact ⟨fun _ => hc, fun h => by omega, fun _ _ => hedge⟩
                · omega
              · have h1even : (j - 1) % 2 = 0 := by omega
                have h2odd : (j - 2) % 2 = 1 := by omega
                have hprev_eq : (w[j - 2]'(by omega)).val = n + (j - 2) / 2 := (ih2.2.1 h2odd).1
                have hmid_lt : (w[j - 1]'(by omega)).val < n := ih1.1 h1even
                rcases hfac with ⟨ha, _, _, _, _, _, _⟩ | ⟨_, k, hk, hka, hkc⟩
                · omega
                · have hk_eq : k = (j - 2) / 2 := by omega
                  have hjdiv : j / 2 = k + 1 := by omega
                  exact ⟨fun h => by omega, fun _ => ⟨by omega, by omega⟩, fun h => by omega⟩
      have hdrop_eq : (w.drop (w.length - 2)).map Fin.val =
          [(w[w.length - 2]'(by omega)).val, (w[w.length - 1]'(by omega)).val] := by
        apply List.ext_getElem
        · simp; omega
        · intro t ht1 ht2
          have : t = 0 ∨ t = 1 := by simp at ht2; omega
          rcases this with rfl | rfl <;> simp [show w.length - 2 + 1 = w.length - 1 by omega]
      rw [hdrop_eq] at hed
      simp only [hamPathToSLT3, List.mem_map, List.mem_range, List.cons.injEq, and_true] at hed
      obtain ⟨vEnd, hvEnd, hlast2, hlast1⟩ := hed
      have hlast_odd : (w.length - 1) % 2 = 1 := by
        by_contra hne
        have hev : (w.length - 1) % 2 = 0 := by omega
        have h1 : G.distinctVertices.length + (G.distinctVertices.length - 1) < n :=
          hlast1.trans_lt ((halt (w.length - 1) (by omega)).1 hev)
        rw [← hn_eq] at h1
        omega
      have hlast_div := (halt (w.length - 1) (by omega)).2.1 hlast_odd
      have hw_len : w.length = 2 * n := by
        have h2 : G.distinctVertices.length + (G.distinctVertices.length - 1) =
            n + (w.length - 1) / 2 := hlast1.trans hlast_div.1
        rw [← hn_eq] at h2
        omega
      let pIdx : List (Fin n) := (List.finRange n).map fun k =>
        ⟨(w[2 * k.val]'(by omega)).val, (halt (2 * k.val) (by omega)).1 (by omega)⟩
      have hpIdx_cov : ∀ v : Fin n, v ∈ pIdx := by
        intro v
        have hv_in : (⟨v.val, hα.symm ▸ by omega⟩ : Fin s.alphaSize) ∈ w :=
          hwP ⟨v.val, hα.symm ▸ by omega⟩
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hv_in
        have hj_even : j % 2 = 0 := by
          by_contra hne
          have hodd : j % 2 = 1 := by omega
          have := (halt j hj).2.1 hodd
          have hval : (w[j]'hj).val = v.val := congrArg Fin.val hjeq
          have := v.isLt
          omega
        refine List.mem_map.mpr ⟨⟨j / 2, by omega⟩, List.mem_finRange _, ?_⟩
        ext
        have h2 : 2 * (j / 2) = j := by omega
        simp only [h2]
        exact congrArg Fin.val hjeq
      have hpIdx_nd : pIdx.Nodup := by
        have hlen_p : pIdx.length = Fintype.card (Fin n) := by simp [pIdx]
        have hfin : pIdx.toFinset = Finset.univ := by ext v; simp [hpIdx_cov v]
        have hcard : pIdx.toFinset.card = pIdx.length := by rw [hfin, Finset.card_univ, hlen_p]
        exact nodup_of_toFinset_card_eq hcard
      refine ⟨pIdx.map fun i : Fin n => vs[i.val], ?_, ?_, by simp [pIdx, hn0], ?_⟩
      · refine (List.nodup_map_iff_inj_on hpIdx_nd).mpr ?_
        intro i _ j _ hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_vs).mp hij)
      · intro v
        rw [← hmem_vs]
        constructor
        · intro hv; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv; exact List.getElem_mem _
        · intro hv
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
          exact List.mem_map.mpr ⟨⟨k, hk⟩, hpIdx_cov ⟨k, hk⟩, rfl⟩
      · rw [List.isChain_map, List.isChain_iff_getElem]
        intro k hk
        have hk_lt : k + 1 < n := by simpa [pIdx] using hk
        have h1 : pIdx[k]'(by simp [pIdx]; omega) =
            ⟨(w[2 * k]'(by omega)).val, (halt (2 * k) (by omega)).1 (by omega)⟩ := by simp [pIdx]
        have h2 : pIdx[k + 1]'hk =
            ⟨(w[2 * (k + 1)]'(by omega)).val, (halt (2 * (k + 1)) (by omega)).1 (by omega)⟩ := by
          simp [pIdx]
        rw [h1, h2]
        have hedge := (halt (2 * (k + 1)) (by omega)).2.2 (by omega) (by omega)
        have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
        have hlt1 : (w[2 * k]'(by omega)).val < vs.length := (halt (2 * k) (by omega)).1 (by omega)
        have hlt2 : (w[2 * (k + 1)]'(by omega)).val < vs.length :=
          (halt (2 * (k + 1)) (by omega)).1 (by omega)
        simp only [hsub] at hedge
        rwa [List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2] at hedge
    · rintro ⟨p, hnd_p, hcov_p, hne_p, hch_p⟩
      have hp_mem : ∀ x ∈ p, x ∈ vs := fun x hx => (hmem_vs x).mpr ((hcov_p x).mp hx)
      let toIdx : (x : ℕ) → x ∈ p → Fin n := fun x hx =>
        ⟨vs.idxOf x, List.idxOf_lt_length_iff.mpr (hp_mem x hx)⟩
      let vIdx : List (Fin n) := p.pmap toIdx (fun _ hx => hx)
      have hv_map : vIdx.map (fun i : Fin n => vs[i.val]) = p := by
        have haux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ∈ p),
            (l.pmap toIdx hl).map (fun i : Fin n => vs[i.val]) = l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hl
            simp only [List.pmap, List.map_cons]
            congr 1
            · exact List.getElem_idxOf
                (List.idxOf_lt_length_iff.mpr (hp_mem x (hl x List.mem_cons_self)))
            · exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        exact haux p fun _ hx => hx
      have hv_nd : vIdx.Nodup :=
        List.Nodup.of_map (fun i : Fin n => vs[i.val]) (hv_map.symm ▸ hnd_p)
      have hv_cov : ∀ i : Fin n, i ∈ vIdx := fun i => by
        have hv_in : vs[i.val] ∈ p := (hcov_p _).mpr ((hmem_vs _).mp (List.getElem_mem _))
        rw [← hv_map] at hv_in
        obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hv_in
        exact (Fin.ext ((List.Nodup.getElem_inj_iff hnd_vs).mp hjeq)) ▸ hj
      have hv_len : vIdx.length = n := by
        have hfin : vIdx.toFinset = Finset.univ := by ext i; simp [hv_cov i]
        rw [← List.toFinset_card_of_nodup hv_nd, hfin, Finset.card_univ, Fintype.card_fin]
      have hv_ch : vIdx.IsChain fun a b => (vs[a.val], vs[b.val]) ∈ G.edges :=
        (List.isChain_map (f := fun i : Fin n => vs[i.val])
          (R := fun u v => (u, v) ∈ G.edges)).mp (hv_map.symm ▸ hch_p)
      let mkPair : Fin n → List (Fin s.alphaSize) := fun k =>
        [⟨(vIdx[k.val]'(hv_len.symm ▸ k.isLt)).val, hα.symm ▸ by omega⟩,
         ⟨n + k.val, hα.symm ▸ by omega⟩]
      let w : List (Fin s.alphaSize) := (List.finRange n).flatMap mkPair
      have hfl_len : ∀ l : List (Fin n), (l.flatMap mkPair).length = 2 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons _ _ ih => simp [mkPair, ih]; omega
      have hw_len : w.length = 2 * n := by simpa [w] using hfl_len (List.finRange n)
      have hw_get : ∀ (j : ℕ) (hj : j < w.length),
          (j % 2 = 0 → (w[j]'hj).val = (vIdx[j / 2]'(by omega)).val) ∧
          (j % 2 = 1 → (w[j]'hj).val = n + j / 2) := by
        have haux : ∀ (l : List (Fin n)) (j : ℕ) (hj : j < 2 * l.length),
            (j % 2 = 0 → ((l.flatMap mkPair)[j]'((hfl_len l).symm ▸ hj)).val =
              (vIdx[(l[j / 2]'(by omega)).val]'(by omega)).val) ∧
            (j % 2 = 1 → ((l.flatMap mkPair)[j]'((hfl_len l).symm ▸ hj)).val =
              n + (l[j / 2]'(by omega)).val) := by
          intro l
          induction l with
          | nil => intro j hj; simp at hj
          | cons a l ih =>
            intro j hj
            cases j with
            | zero => simp [mkPair]
            | succ j' =>
              cases j' with
              | zero => simp [mkPair]
              | succ j'' =>
                have hj'' : j'' < 2 * l.length := by simp at hj; omega
                have h := ih j'' hj''
                have hd1 : (j'' + 2) / 2 = j'' / 2 + 1 := by omega
                have hm1 : (j'' + 2) % 2 = j'' % 2 := by omega
                simpa [List.flatMap_cons, mkPair, hd1, hm1] using h
        intro j hj
        have h := haux (List.finRange n) j (by simpa [hw_len] using hj)
        simpa [w] using h
      refine ⟨w, (SLTInstance.mem_language_iff 3 s w).mpr ⟨by omega, ?_, ?_, ?_⟩,
        mem_pangramLanguage_iff.mpr ?_⟩
      · have ht : (w.take (3 - 1)).map Fin.val =
            [(w[0]'(by omega)).val, (w[1]'(by omega)).val] := by
          apply List.ext_getElem
          · simp; omega
          · intro t ht1 ht2
            have : t = 0 ∨ t = 1 := by simp at ht2; omega
            rcases this with rfl | rfl <;> simp
        rw [ht, (hw_get 0 (by omega)).1 rfl, (hw_get 1 (by omega)).2 rfl]
        simp only [s, hamPathToSLT3, List.mem_map, List.mem_range,
          Nat.div_eq_of_lt (by omega : 1 < 2), Nat.add_zero]
        exact ⟨(vIdx[0]'(by omega)).val, (vIdx[0]'(by omega)).isLt, rfl⟩
      · have hd : (w.drop (w.length - (3 - 1))).map Fin.val =
            [(w[2 * n - 2]'(by omega)).val, (w[2 * n - 1]'(by omega)).val] := by
          apply List.ext_getElem
          · simp; omega
          · intro t ht1 ht2
            have : t = 0 ∨ t = 1 := by simp at ht2; omega
            rcases this with rfl | rfl <;> simp [hw_len, show 2 * n - 2 + 1 = 2 * n - 1 by omega]
        rw [hd, (hw_get (2 * n - 2) (by omega)).1 (by omega),
          (hw_get (2 * n - 1) (by omega)).2 (by omega)]
        simp only [s, hamPathToSLT3, List.mem_map, List.mem_range]
        refine ⟨(vIdx[(2 * n - 2) / 2]'(by omega)).val, (vIdx[(2 * n - 2) / 2]'(by omega)).isLt, ?_⟩
        have hdiv : (2 * n - 1) / 2 = n - 1 := by omega
        rw [hdiv]
      · intro i hi
        have hslice : ((w.drop i).take 3).map Fin.val =
            [(w[i]'(by omega)).val, (w[i + 1]'(by omega)).val, (w[i + 2]'(by omega)).val] := by
          apply List.ext_getElem
          · simp; omega
          · intro t ht1 ht2
            have : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht2; omega
            rcases this with rfl | rfl | rfl <;> simp
        rw [hslice, hint_iff]
        by_cases hev : i % 2 = 0
        · left
          rw [(hw_get i (by omega)).1 hev, (hw_get (i + 1) (by omega)).2 (by omega),
            (hw_get (i + 2) (by omega)).1 (by omega)]
          set k := i / 2
          have hk1 : k + 1 < n := by omega
          have hdiv1 : (i + 1) / 2 = k := by omega
          have hdiv2 : (i + 2) / 2 = k + 1 := by omega
          simp only [hdiv1, hdiv2]
          have hedge := (List.isChain_iff_getElem.mp hv_ch) k (by omega)
          have hlt1 : (vIdx[i / 2]'(by omega)).val < vs.length := (vIdx[i / 2]'(by omega)).isLt
          have hlt2 : (vIdx[k + 1]'(by omega)).val < vs.length := (vIdx[k + 1]'(by omega)).isLt
          refine ⟨hlt1, hlt2, ?_, ?_, k, by omega, rfl⟩
          · simp only [vs, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
              List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2]
          · rwa [List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2]
        · right
          have hodd : i % 2 = 1 := by omega
          rw [(hw_get i (by omega)).2 hodd, (hw_get (i + 1) (by omega)).1 (by omega),
            (hw_get (i + 2) (by omega)).2 (by omega)]
          set k := i / 2
          have hdiv2 : (i + 2) / 2 = k + 1 := by omega
          rw [hdiv2]
          exact ⟨(vIdx[(i + 1) / 2]'(by omega)).isLt, k, by omega, rfl, by omega⟩
      · intro c
        by_cases hc : c.val < n
        · obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp (hv_cov ⟨c.val, hc⟩)
          have hk_lt : k < n := hv_len ▸ hk
          refine List.mem_flatMap.mpr ⟨⟨k, hk_lt⟩, List.mem_finRange _, ?_⟩
          exact List.mem_cons.mpr (Or.inl (Fin.ext (by simpa using (congrArg Fin.val hvk).symm)))
        · have hc_lt : c.val < n + n := Nat.lt_of_lt_of_eq c.isLt hα
          refine List.mem_flatMap.mpr ⟨⟨c.val - n, by omega⟩, List.mem_finRange _, ?_⟩
          exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext (by dsimp; omega)))))

/-- Every pangram in `(hamPathToSLT3 G).language 3` is automatically a perfect pangram, so the
same reduction also reduces `DirHamPathAny` to `SLTPerfectPangram 3` (Table 1). -/
theorem hamPathToSLT3_mem_perfectPangram_iff (G : Graph) :
    hamPathToSLT3 G ∈ SLTPerfectPangram 3 ↔ G ∈ DirHamPathAny := by
  rw [← hamPathToSLT3_mem_pangram_iff, mem_sltPerfectPangram_iff, mem_sltPangram_iff]
  constructor
  · rintro ⟨w, hwL, hwE⟩
    exact ⟨w, hwL, perfectPangramLanguage_subset_pangramLanguage _ hwE⟩
  · rintro ⟨w, hwL, hwP⟩
    rw [SLTInstance.mem_language_iff] at hwL
    rw [mem_pangramLanguage_iff] at hwP
    let n := G.distinctVertices.length
    have hn_eq : n = G.distinctVertices.length := rfl
    have hα : (hamPathToSLT3 G).alphaSize = n + n := rfl
    by_cases hn0 : n = 0
    · exfalso
      have hlen : 3 - 1 ≤ w.length := hwL.1
      cases w with
      | nil => simp at hlen
      | cons c _ => have := Nat.lt_of_lt_of_eq c.isLt hα; omega
    · have hlen_w : w.length = n + n := by
        obtain ⟨hlen2, hst, hed, hint⟩ := hwL
        have hw01 : (w[0]'(by omega)).val < n ∧ (w[1]'(by omega)).val = n := by
          have ht : (w.take 2).map Fin.val = [(w[0]'(by omega)).val, (w[1]'(by omega)).val] := by
            apply List.ext_getElem
            · simp; omega
            · intro j hj1 hj2
              have : j = 0 ∨ j = 1 := by simp at hj2; omega
              rcases this with rfl | rfl <;> simp
          rw [ht] at hst
          simp only [hamPathToSLT3, List.mem_map, List.mem_range, List.cons.injEq, and_true] at hst
          obtain ⟨v, hv, h1, h2⟩ := hst
          exact ⟨h1 ▸ hv, h2.symm⟩
        have halt : ∀ j (hj : j < w.length),
            (j % 2 = 0 → (w[j]'hj).val < n) ∧
            (j % 2 = 1 → (w[j]'hj).val = n + j / 2) := by
          intro j
          induction j using Nat.strong_induction_on with
          | ind j ih =>
            intro hj
            by_cases hj0 : j = 0
            · subst hj0; exact ⟨fun _ => hw01.1, fun h => by omega⟩
            · by_cases hj1 : j = 1
              · subst hj1; exact ⟨fun h => by omega, fun _ => hw01.2⟩
              · have hfac := hint (j - 2) (by omega)
                have hslice : ((w.drop (j - 2)).take 3).map Fin.val =
                    [(w[j - 2]'(by omega)).val, (w[j - 1]'(by omega)).val, (w[j]'hj).val] := by
                  apply List.ext_getElem
                  · simp; omega
                  · intro t ht1 ht2
                    have : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht2; omega
                    rcases this with rfl | rfl | rfl <;>
                      simp [show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega]
                rw [hslice] at hfac
                simp only [hamPathToSLT3, List.mem_append, List.mem_flatMap, List.mem_range,
                  List.mem_map] at hfac
                have ih1 := ih (j - 1) (by omega) (by omega)
                have ih2 := ih (j - 2) (by omega) (by omega)
                rcases hfac with ⟨v, hv, u, hu, hmem⟩ | ⟨k, hk, v, hv, heq⟩
                · split_ifs at hmem with harc
                  · simp only [List.mem_map, List.mem_range, List.cons.injEq, and_true] at hmem
                    obtain ⟨k, _, ha, hb, hc⟩ := hmem
                    have hodd1 : (j - 1) % 2 = 1 := by
                      by_contra h
                      have h1 : G.distinctVertices.length + k < n :=
                        hb.trans_lt (ih1.1 (by omega))
                      rw [← hn_eq] at h1
                      omega
                    exact ⟨fun _ => hc ▸ hu, fun h => by omega⟩
                  · simp at hmem
                · simp only [List.cons.injEq, and_true] at heq
                  obtain ⟨ha, hb, hc⟩ := heq
                  have hodd2 : (j - 2) % 2 = 1 := by
                    by_contra h
                    have h2 : G.distinctVertices.length + k < n :=
                      ha.trans_lt (ih2.1 (by omega))
                    rw [← hn_eq] at h2
                    omega
                  have h2eq : G.distinctVertices.length + k = n + (j - 2) / 2 :=
                    ha.trans (ih2.2 hodd2)
                  rw [← hn_eq] at h2eq
                  exact ⟨fun h => by omega, fun _ => hc.symm.trans (by rw [← hn_eq]; omega)⟩
        have hdrop_eq : (w.drop (w.length - 2)).map Fin.val =
            [(w[w.length - 2]'(by omega)).val, (w[w.length - 1]'(by omega)).val] := by
          apply List.ext_getElem
          · simp; omega
          · intro t ht1 ht2
            have : t = 0 ∨ t = 1 := by simp at ht2; omega
            rcases this with rfl | rfl <;> simp [show w.length - 2 + 1 = w.length - 1 by omega]
        rw [hdrop_eq] at hed
        simp only [hamPathToSLT3, List.mem_map, List.mem_range, List.cons.injEq, and_true] at hed
        obtain ⟨_, _, _, hlast1⟩ := hed
        have hlast_odd : (w.length - 1) % 2 = 1 := by
          by_contra hne
          have h1 : G.distinctVertices.length + (G.distinctVertices.length - 1) < n :=
            hlast1.trans_lt ((halt (w.length - 1) (by omega)).1 (by omega))
          rw [← hn_eq] at h1
          omega
        have hlast_div := (halt (w.length - 1) (by omega)).2 hlast_odd
        have h2 : G.distinctVertices.length + (G.distinctVertices.length - 1) =
            n + (w.length - 1) / 2 := hlast1.trans hlast_div
        rw [← hn_eq] at h2
        omega
      have hw_nd : w.Nodup := by
        have hfin : w.toFinset = Finset.univ := by ext c; simp [hwP c]
        have hcard : w.toFinset.card = w.length := by
          rw [hfin, Finset.card_univ, Fintype.card_fin]; exact hlen_w.symm
        exact nodup_of_toFinset_card_eq hcard
      exact ⟨w, (SLTInstance.mem_language_iff 3 _ w).mpr hwL,
        mem_perfectPangramLanguage_iff.mpr ⟨hw_nd, hwP⟩⟩

private theorem computableInPolyTime_mkTriple3 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => [p.1.1, p.2, p.1.2])
      (encPair (encPair encNat encNat) encUnary) (encList encNat) :=
  (cons encNat).comp ((fst (encPair encNat encNat) encUnary).fst'.prod
    ((cons encNat).comp ((unary_to_binary.comp (snd (encPair encNat encNat) encUnary)).prod
      ((cons encNat).comp ((fst (encPair encNat encNat) encUnary).snd'.prod
        (const (encOut := encList encNat) []))))))

private theorem computableInPolyTime_hamPathToSLT3_stepT_inner :
    ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range q.1).map fun v => [q.1 + q.2, v, q.1 + q.2 + 1])
      (encPair encUnary encUnary) (encList (encList encNat)) := by
  have hsum : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
      (encPair encUnary encUnary) encUnary :=
    unary_add' (fst encUnary encUnary) (snd encUnary encUnary)
  have hpar : ComputableInPolyTime (fun q : ℕ × ℕ => (q.1 + q.2, q.1 + q.2 + 1))
      (encPair encUnary encUnary) (encPair encNat encNat) :=
    (unary_to_binary.comp hsum).prod
      (unary_to_binary.comp (unary_add' hsum (const (encOut := encUnary) 1)))
  exact (mapWith computableInPolyTime_mkTriple3 hpar
    (ComputableInPolyTime.range.comp (fst encUnary encUnary))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_hamPathToSLT3_stepT :
    ComputableInPolyTime
      (fun n : ℕ =>
        (List.range (n - 1)).flatMap fun k =>
          (List.range n).map fun v => [n + k, v, n + k + 1])
      encUnary (encList (encList encNat)) :=
  (flatMapWith computableInPolyTime_hamPathToSLT3_stepT_inner (id' (encIn := encUnary))
    (ComputableInPolyTime.range.comp
      (unary_sub' (id' (encIn := encUnary)) (const (encOut := encUnary) 1)))).of_enc_eq
    fun _ => rfl

/-- `hamPathToSLT3` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hamPathToSLT3 :
    ComputableInPolyTime hamPathToSLT3 encGraph encSLT := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by
    have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by
      unfold encGraph; fun_prop
    have hlen : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
      (length (enc := encNat) (encL := encList encNat)).comp hverts
    exact ((computableInPolyTime_selectDistinct encNat).comp
      (hverts.prod ((bitsReplicate true).comp hlen))).of_enc_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp hvs
  have hnb := unary_to_binary.comp hn
  have hmkPair : ComputableInPolyTime (fun p : ℕ × ℕ => [p.2, p.1])
      (encPair encNat encUnary) (encList encNat) :=
    (cons encNat).comp ((unary_to_binary.comp (snd encNat encUnary)).prod
      ((cons encNat).comp ((fst encNat encUnary).prod (const (encOut := encList encNat) []))))
  have hst : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).map fun v => [v, G.distinctVertices.length])
      encGraph (encList (encList encNat)) :=
    (mapWith hmkPair hnb (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ => rfl
  have hed : ComputableInPolyTime
      (fun G : Graph => (List.range G.distinctVertices.length).map fun v =>
        [v, G.distinctVertices.length + (G.distinctVertices.length - 1)])
      encGraph (encList (encList encNat)) :=
    (mapWith hmkPair
      (unary_to_binary.comp (unary_add' hn (unary_sub' hn (const (encOut := encUnary) 1))))
      (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ => rfl
  have hedgeT : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun v =>
          (List.range G.distinctVertices.length).flatMap fun u =>
            if G.arcBool (G.distinctVertices.getD v 0) (G.distinctVertices.getD u 0) then
              (List.range G.distinctVertices.length).map fun k =>
                [v, G.distinctVertices.length + k, u]
            else [])
      encGraph (encList (encList encNat)) := by
    let encPar1 := encPair encGraph (encPair (encList encNat) encUnary)
    let encPar2 := encPair encPar1 encUnary
    let encX := encPair encPar2 encUnary
    have hG : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.1)
        encX encGraph := (fst encPar2 encUnary).fst'.fst'
    have hvs' : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.1)
        encX (encList encNat) := (fst encPar2 encUnary).fst'.snd'.fst'
    have hn' : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.2)
        encX encUnary := (fst encPar2 encUnary).fst'.snd'.snd'
    have hv : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.2)
        encX encUnary := (fst encPar2 encUnary).snd'
    have hu : ComputableInPolyTime (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.2)
        encX encUnary := snd encPar2 encUnary
    have hvv := listGetDWithInput hvs' hv 0
    have hvu := listGetDWithInput hvs' hu 0
    have harc : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ =>
          x.1.1.1.arcBool (x.1.1.2.1.getD x.1.2 0) (x.1.1.2.1.getD x.2 0)) encX encBool := by
      have hGedges : ComputableInPolyTime (fun G : Graph => G.edges) encGraph
          (encList (encPair encNat encNat)) := by unfold encGraph; fun_prop
      let encE := encPair encNat encNat
      have heqPair : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => decide (q.2 = q.1)) (encPair encE encE) encBool :=
        (bool_and'
          (ComputableInPolyTime.beq (snd encE encE).fst' (fst encE encE).fst')
          (ComputableInPolyTime.beq (snd encE encE).snd' (fst encE encE).snd')).of_enc_eq
          fun q => congrArg encBool (by
            rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
            cases ha : (c == a) <;> cases hb : (d == b) <;> simp_all)
      have hmem : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2.any fun e => decide (e = p.1))
          (encPair encE (encList encE)) encBool :=
        anyWith heqPair (fst encE (encList encE)) (snd encE (encList encE))
      exact (hmem.comp ((hvv.prod hvu).prod (hGedges.comp hG))).of_enc_eq fun x =>
        congrArg encBool (by simp [Graph.arcBool])
    have htriples : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ =>
          (List.range x.1.1.2.2).map fun k => [x.1.2, x.1.1.2.2 + k, x.2])
        encX (encList (encList encNat)) := by
      let encTPar := encPair encNat (encPair encUnary encNat)
      let encTK := encPair encTPar encUnary
      have hmkT : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => [q.1.1, q.1.2.1 + q.2, q.1.2.2])
          encTK (encList encNat) :=
        (cons encNat).comp ((fst encTPar encUnary).fst'.prod
          ((cons encNat).comp
            ((unary_to_binary.comp
              (unary_add' (fst encTPar encUnary).snd'.fst' (snd encTPar encUnary))).prod
              ((cons encNat).comp
                ((fst encTPar encUnary).snd'.snd'.prod (const (encOut := encList encNat) []))))))
      exact (mapWith hmkT ((unary_to_binary.comp hv).prod (hn'.prod (unary_to_binary.comp hu)))
        (ComputableInPolyTime.range.comp hn')).of_enc_eq fun _ => rfl
    have hinner2 : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ =>
          if x.1.1.1.arcBool (x.1.1.2.1.getD x.1.2 0) (x.1.1.2.1.getD x.2 0) then
            (List.range x.1.1.2.2).map fun k => [x.1.2, x.1.1.2.2 + k, x.2]
          else []) encX (encList (encList encNat)) :=
      ComputableInPolyTime.ite' harc htriples (const (encOut := encList (encList encNat)) [])
    have hinner1 : ComputableInPolyTime
        (fun y : (Graph × List ℕ × ℕ) × ℕ =>
          (List.range y.1.2.2).flatMap fun u =>
            if y.1.1.arcBool (y.1.2.1.getD y.2 0) (y.1.2.1.getD u 0) then
              (List.range y.1.2.2).map fun k => [y.2, y.1.2.2 + k, u]
            else []) encPar2 (encList (encList encNat)) :=
      (flatMapWith hinner2 (id' (encIn := encPar2))
        (ComputableInPolyTime.range.comp (fst encPar1 encUnary).snd'.snd')).of_enc_eq fun _ => rfl
    exact (flatMapWith hinner1 (id'.prod (hvs.prod hn))
      (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ => rfl
  have hstepT := computableInPolyTime_hamPathToSLT3_stepT.comp hn
  exact (computableInPolyTime_slt_mk (unary_add' hn hn) hst
    ((listAppend (encList encNat)).comp (hedgeT.prod hstepT)) hed).of_enc_eq fun _ => rfl

/-- **Theorem 5.3 (`main.tex:387-405`)**: `SLTPangram 3` is `NP`-hard. -/
theorem slt3Pangram_npHard :
    NPHard encSLT (SLTPangram 3) :=
  DirHamPathAny_npHard.trans
    ⟨hamPathToSLT3, computableInPolyTime_hamPathToSLT3,
      fun G => (hamPathToSLT3_mem_pangram_iff G).symm⟩

/-- **Theorem 5.3 / Table 1 (`main.tex:387, 537`)**: `SLTPangram 3` is `NP`-complete. -/
theorem slt3Pangram_npComplete :
    NPComplete encSLT (SLTPangram 3) := by
  refine ⟨?_, slt3Pangram_npHard⟩
  refine PolyTimeReducible.mem_NP
    ⟨slt3ToNFA, computableInPolyTime_slt3ToNFA, fun s => ?_⟩ nfaPangram_npComplete.1
  rw [mem_sltPangram_iff, mem_nfaPangram_iff]
  change (s.language 3 ∩ pangramLanguage (Fin s.alphaSize)).Nonempty ↔
    ((slt3ToNFA s).language ∩ pangramLanguage (Fin s.alphaSize)).Nonempty
  rw [slt3ToNFA_language]
  rfl

/-- **Table 1 (`main.tex:537`)**: `SLTPerfectPangram 3` is `NP`-hard. -/
theorem slt3PerfectPangram_npHard :
    NPHard encSLT (SLTPerfectPangram 3) :=
  DirHamPathAny_npHard.trans
    ⟨hamPathToSLT3, computableInPolyTime_hamPathToSLT3,
      fun G => (hamPathToSLT3_mem_perfectPangram_iff G).symm⟩

/-- **Table 1 (`main.tex:537`)**: `SLTPerfectPangram 3` is `NP`-complete. -/
theorem slt3PerfectPangram_npComplete :
    NPComplete encSLT (SLTPerfectPangram 3) := by
  refine ⟨?_, slt3PerfectPangram_npHard⟩
  refine PolyTimeReducible.mem_NP
    ⟨slt3ToNFA, computableInPolyTime_slt3ToNFA, fun s => ?_⟩ nfaPerfectPangram_npComplete.1
  rw [mem_sltPerfectPangram_iff, mem_nfaPerfectPangram_iff]
  change (s.language 3 ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty ↔
    ((slt3ToNFA s).language ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty
  rw [slt3ToNFA_language]
  rfl

end Papers.arxiv_1512_08168
