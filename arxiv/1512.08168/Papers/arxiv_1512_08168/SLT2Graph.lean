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
public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.Computability.WordRAM.Time

import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# 2-SLT Graph Characterization, Word-RAM Encoding, and Linear-Time Program

SCC-condensation characterization (`slt2Pangram_iff_sccCondensation`), linear-size Word-RAM
encoding (`encodeSLT2WordRAM`), and standard-basis Word-RAM program (`slt2PangramCode`) for
**Theorem 5.2** (`main.tex:366-382`).
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.DFS.Reg Cslib.WordRAM

/-! ### Graph Representation and SCC Condensation Characterization -/

/-- Valid start letters `[u] ∈ s.startSet` (`u < s.alphaSize`). -/
@[expose] def slt2StartVerts (s : SLTInstance) : List ℕ :=
  s.startSet.flatMap fun w =>
    match w with
    | [x] => if decide (x < s.alphaSize) then [x] else []
    | _ => []

/-- Valid end letters `[v] ∈ s.endSet` (`v < s.alphaSize`). -/
@[expose] def slt2EndVerts (s : SLTInstance) : List ℕ :=
  s.endSet.flatMap fun w =>
    match w with
    | [x] => if decide (x < s.alphaSize) then [x] else []
    | _ => []

/-- Directed adjacency list on `Fin s.alphaSize` induced by length-2 factors in `s.interiorSet`. -/
@[expose] def slt2Adj (s : SLTInstance) (u : Fin s.alphaSize) : List (Fin s.alphaSize) :=
  s.interiorSet.flatMap fun f =>
    match f with
    | [x, y] =>
      if x = u.val then
        if hy : y < s.alphaSize then [⟨y, hy⟩] else []
      else []
    | _ => []

/-- Raw adjacency list of `u : ℕ` (for polynomial-time CSR encoding). -/
@[expose] def slt2AdjRaw (s : SLTInstance) (u : ℕ) : List ℕ :=
  s.interiorSet.flatMap fun f =>
    match f with
    | [x, y] => if decide (x = u) && decide (y < s.alphaSize) then [y] else []
    | _ => []

theorem slt2AdjRaw_eq_map (s : SLTInstance) (u : Fin s.alphaSize) :
    slt2AdjRaw s u.val = (slt2Adj s u).map Fin.val := by
  simp only [slt2AdjRaw, slt2Adj, List.map_flatMap]
  congr 1
  funext f
  cases f with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons y rest' =>
      cases rest' with
      | nil =>
        by_cases hx : x = u.val <;> by_cases hy : y < s.alphaSize <;> simp [hx, hy]
      | cons _ _ => rfl

theorem lt_alphaSize_of_mem_slt2StartVerts {s : SLTInstance} {x : ℕ}
    (hx : x ∈ slt2StartVerts s) : x < s.alphaSize := by
  simp only [slt2StartVerts, List.mem_flatMap] at hx
  obtain ⟨w, -, hw⟩ := hx
  cases w with
  | nil => simp at hw
  | cons y rest =>
    cases rest with
    | nil =>
      dsimp only at hw
      split_ifs at hw with hy
      · simp only [List.mem_singleton] at hw
        simp only [decide_eq_true_eq] at hy
        exact hw.symm ▸ hy
      · simp at hw
    | cons _ _ => simp at hw

theorem lt_alphaSize_of_mem_slt2EndVerts {s : SLTInstance} {x : ℕ}
    (hx : x ∈ slt2EndVerts s) : x < s.alphaSize := by
  simp only [slt2EndVerts, List.mem_flatMap] at hx
  obtain ⟨w, -, hw⟩ := hx
  cases w with
  | nil => simp at hw
  | cons y rest =>
    cases rest with
    | nil =>
      dsimp only at hw
      split_ifs at hw with hy
      · simp only [List.mem_singleton] at hw
        simp only [decide_eq_true_eq] at hy
        exact hw.symm ▸ hy
      · simp at hw
    | cons _ _ => simp at hw

theorem mem_slt2StartVerts_iff {s : SLTInstance} {u : Fin s.alphaSize} :
    u.val ∈ slt2StartVerts s ↔ [u.val] ∈ s.startSet := by
  simp only [slt2StartVerts, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, hmem⟩
    cases w with
    | nil => simp at hmem
    | cons x rest =>
      cases rest with
      | nil =>
        dsimp only at hmem
        split_ifs at hmem with hx
        · simp only [List.mem_singleton] at hmem
          rwa [hmem]
        · simp at hmem
      | cons _ _ => simp at hmem
  · intro hmem
    exact ⟨[u.val], hmem, by simp [u.isLt]⟩

theorem mem_slt2EndVerts_iff {s : SLTInstance} {v : Fin s.alphaSize} :
    v.val ∈ slt2EndVerts s ↔ [v.val] ∈ s.endSet := by
  simp only [slt2EndVerts, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, hmem⟩
    cases w with
    | nil => simp at hmem
    | cons x rest =>
      cases rest with
      | nil =>
        dsimp only at hmem
        split_ifs at hmem with hx
        · simp only [List.mem_singleton] at hmem
          rwa [hmem]
        · simp at hmem
      | cons _ _ => simp at hmem
  · intro hmem
    exact ⟨[v.val], hmem, by simp [v.isLt]⟩

theorem edge_slt2Adj_iff {s : SLTInstance} {u v : Fin s.alphaSize} :
    Edge (slt2Adj s) u v ↔ [u.val, v.val] ∈ s.interiorSet := by
  simp only [Edge, slt2Adj, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hmem⟩
    cases f with
    | nil => simp at hmem
    | cons x rest =>
      cases rest with
      | nil => simp at hmem
      | cons y rest' =>
        cases rest' with
        | nil =>
          dsimp only at hmem
          split_ifs at hmem with hx hy
          · simp only [List.mem_singleton] at hmem
            have hy' : y = v.val := congrArg Fin.val hmem.symm
            rwa [← hx, ← hy']
          · simp at hmem
          · simp at hmem
        | cons _ _ => simp at hmem
  · intro hf
    exact ⟨[u.val, v.val], hf, by simp [v.isLt]⟩

/-- Membership in `s.language 2` is equivalent to a nonempty edge-chain from `startSet` to
`endSet`. -/
theorem mem_slt2_language_iff {s : SLTInstance} {w : List (Fin s.alphaSize)} :
    w ∈ s.language 2 ↔
      ∃ (hd : Fin s.alphaSize) (tl : List (Fin s.alphaSize)),
        w = hd :: tl ∧
        [hd.val] ∈ s.startSet ∧
        [((hd :: tl).getLast (List.cons_ne_nil _ _)).val] ∈ s.endSet ∧
        (hd :: tl).IsChain (Edge (slt2Adj s)) := by
  rw [SLTInstance.mem_language_iff]
  constructor
  · rintro ⟨hlen, hst, hed, hint⟩
    cases w with
    | nil => simp at hlen
    | cons hd tl =>
      refine ⟨hd, tl, rfl, by simpa using hst, ?_, ?_⟩
      · have hdrop : (hd :: tl).drop ((hd :: tl).length - 1) =
            [(hd :: tl).getLast (List.cons_ne_nil _ _)] := by
          have hlast := List.getLast_eq_getElem (List.cons_ne_nil hd tl)
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi2; omega
            subst hi0
            simp [hlast]
        rw [hdrop] at hed
        simpa using hed
      · rw [List.isChain_iff_getElem]
        intro i hi
        have h2 := hint i (by omega)
        have hslice : ((hd :: tl).drop i).take 2 =
            [(hd :: tl)[i]'(by omega), (hd :: tl)[i + 1]'hi] := by
          apply List.ext_getElem
          · simp [List.length_cons] at hi ⊢; omega
          · intro j hj1 hj2
            have hj : j = 0 ∨ j = 1 := by simp at hj2; omega
            rcases hj with rfl | rfl <;> simp
        rw [hslice] at h2
        exact edge_slt2Adj_iff.mpr (by simpa using h2)
  · rintro ⟨hd, tl, rfl, hst, hed, hch⟩
    refine ⟨by simp, by simpa using hst, ?_, ?_⟩
    · have hdrop : (hd :: tl).drop ((hd :: tl).length - 1) =
          [(hd :: tl).getLast (List.cons_ne_nil _ _)] := by
        have hlast := List.getLast_eq_getElem (List.cons_ne_nil hd tl)
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0
          simp [hlast]
      rw [hdrop]
      simpa using hed
    · intro i hi
      have hslice : ((hd :: tl).drop i).take 2 =
          [(hd :: tl)[i]'(by omega), (hd :: tl)[i + 1]'(by omega)] := by
        apply List.ext_getElem
        · simp [List.length_cons] at hi ⊢; omega
        · intro j hj1 hj2
          have hj : j = 0 ∨ j = 1 := by simp at hj2; omega
          rcases hj with rfl | rfl <;> simp
      rw [hslice]
      have hedge := (List.isChain_iff_getElem.mp hch) i (by omega)
      simpa using edge_slt2Adj_iff.mp hedge

/-- Helper: reachability `ReflTransGen (Edge adj) u v` yields a nonempty chain from `u` to `v`. -/
private theorem exists_chain_of_reflTransGen {V : Type*} {adj : V → List V} {u v : V}
    (h : Relation.ReflTransGen (Edge adj) u v) :
    ∃ p : List V, (u :: p).IsChain (Edge adj) ∧ (u :: p).getLast (List.cons_ne_nil _ _) = v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.isChain_singleton _, rfl⟩
  | head hab _ ih =>
    obtain ⟨p, hch, hlast⟩ := ih
    exact ⟨_ :: p, List.isChain_cons_cons.mpr ⟨hab, hch⟩, by simpa using hlast⟩

/-- Helper: inside an SCC, any start `x` and end `y` can be connected by a walk visiting every
member of `targets`. -/
private theorem exists_walk_visiting_scc {V : Type*} {adj : V → List V}
    (targets : List V) (x y : V)
    (hxy : StronglyConnected adj x y)
    (ht : ∀ v ∈ targets, StronglyConnected adj x v) :
    ∃ p : List V, (x :: p).IsChain (Edge adj) ∧
      (x :: p).getLast (List.cons_ne_nil _ _) = y ∧
      ∀ v ∈ targets, v ∈ x :: p := by
  induction targets generalizing x with
  | nil =>
    obtain ⟨p, hch, hlast⟩ := exists_chain_of_reflTransGen hxy.1
    exact ⟨p, hch, hlast, fun _ h => absurd h List.not_mem_nil⟩
  | cons z zs ih =>
    have hxz : StronglyConnected adj x z := ht z List.mem_cons_self
    have hzy : StronglyConnected adj z y := ⟨hxz.2.trans hxy.1, hxy.2.trans hxz.1⟩
    have hzs : ∀ v ∈ zs, StronglyConnected adj z v := fun v hv =>
      have hxv := ht v (List.mem_cons_of_mem _ hv)
      ⟨hxz.2.trans hxv.1, hxv.2.trans hxz.1⟩
    obtain ⟨p₁, hch₁, hlast₁⟩ := exists_chain_of_reflTransGen hxz.1
    obtain ⟨p₂, hch₂, hlast₂, hvis₂⟩ := ih z hzy hzs
    refine ⟨p₁ ++ p₂, ?_, ?_, ?_⟩
    · have hcat : ((x :: p₁) ++ p₂).IsChain (Edge adj) := by
        cases p₂ with
        | nil => simpa using hch₁
        | cons b bs =>
          rw [List.isChain_append]
          refine ⟨hch₁, hch₂.tail, fun a ha b' hb' => ?_⟩
          have ha_eq : a = z := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ha
            exact (Option.some.inj ha).symm.trans hlast₁
          have hb_eq : b' = b := by simpa using hb'.symm
          rw [ha_eq, hb_eq]
          exact (List.isChain_cons_cons.mp hch₂).1
      simpa using hcat
    · cases p₂ with
      | nil => simpa using hlast₁.trans hlast₂
      | cons b bs =>
        have : ((x :: p₁) ++ (b :: bs)).getLast (by simp) = (b :: bs).getLast (by simp) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        simpa [this] using hlast₂
    · intro v hv
      rcases List.mem_cons.mp hv with hvz | hv'
      · subst hvz
        have hv_in : v ∈ x :: p₁ := hlast₁ ▸ List.getLast_mem (List.cons_ne_nil _ _)
        exact List.mem_append_left p₂ hv_in
      · rcases List.mem_cons.mp (hvis₂ v hv') with hvz | hv''
        · subst hvz
          have hv_in : v ∈ x :: p₁ := hlast₁ ▸ List.getLast_mem (List.cons_ne_nil _ _)
          exact List.mem_append_left p₂ hv_in
        · exact List.mem_append_right (x :: p₁) hv''

/-- **SCC condensation characterization of `SLTPangram 2` (`main.tex:370-382`)**:
for `0 < s.alphaSize`, letting `comps := sccs (slt2Adj s) (List.finRange s.alphaSize)` and
`comp := indexComponents comps`, `s ∈ SLTPangram 2` iff there is a start letter in component `0`,
an end letter in component `comps.length - 1`, and for every `j < comps.length - 1` an edge from
component `j` to component `j + 1`. -/
theorem slt2Pangram_iff_sccCondensation (s : SLTInstance) (hpos : 0 < s.alphaSize) :
    let comps := sccs (slt2Adj s) (List.finRange s.alphaSize)
    let comp := indexComponents comps
    s ∈ SLTPangram 2 ↔
      (∃ u : Fin s.alphaSize, [u.val] ∈ s.startSet ∧ comp u = 0) ∧
      (∃ v : Fin s.alphaSize, [v.val] ∈ s.endSet ∧ comp v = comps.length - 1) ∧
      (∀ j, j + 1 < comps.length →
        ∃ u v : Fin s.alphaSize, Edge (slt2Adj s) u v ∧ comp u = j ∧ comp v = j + 1) := by
  dsimp only
  rw [mem_sltPangram_iff]
  set comps := sccs (slt2Adj s) (List.finRange s.alphaSize)
  set comp := indexComponents comps
  have hcond : IsSCCCondensation (slt2Adj s) comps :=
    isSCCCondensation_sccs (adj := slt2Adj s) List.mem_finRange
  have hCpos : 0 < comps.length := by
    have h0 := hcond.indexComponents_lt ⟨0, hpos⟩
    omega
  constructor
  · rintro ⟨w, hwL, hwP⟩
    rw [mem_pangramLanguage_iff] at hwP
    obtain ⟨hd, tl, rfl, hst, hed, hch⟩ := mem_slt2_language_iff.mp hwL
    set l := hd :: tl
    -- `comp` is monotonically non-decreasing along `l`.
    have hmono : ∀ {i j : ℕ} (hi : i ≤ j) (hj : j < l.length),
        comp (l[i]'(by omega)) ≤ comp (l[j]'hj) := by
      intro i j hij hj
      induction j with
      | zero =>
        have : i = 0 := by omega
        subst this; exact le_rfl
      | succ j ih =>
        by_cases hlt : i ≤ j
        · exact (ih hlt (by omega)).trans
            (hcond.indexComponents_le_of_edge ((List.isChain_iff_getElem.mp hch) j hj))
        · have : i = j + 1 := by omega
          subst this; exact le_rfl
    -- Every component index `k < comps.length` occurs in `l`.
    have hsurj : ∀ k (hk : k < comps.length),
        ∃ (i : ℕ) (hi : i < l.length), comp (l[i]'hi) = k := by
      intro k hk
      have hne : comps[k]'hk ≠ [] := hcond.ne_nil _ (List.getElem_mem hk)
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      have hv_in : v ∈ l := hwP v
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_in
      exact ⟨i, hi, indexComponents_eq_of_mem hcond.nodup_flatten hk hv⟩
    have hhd0 : comp hd = 0 := by
      obtain ⟨i, hi, hci⟩ := hsurj 0 hCpos
      have hle := hmono (Nat.zero_le i) hi
      have h0 : l[0]'(by simp [l]) = hd := rfl
      rw [h0, hci] at hle
      omega
    have hlastC : comp (l.getLast (List.cons_ne_nil _ _)) = comps.length - 1 := by
      obtain ⟨i, hi, hci⟩ := hsurj (comps.length - 1) (by omega)
      have hle := hmono (show i ≤ l.length - 1 by omega) (by simp [l])
      have hlt : comp (l.getLast (List.cons_ne_nil _ _)) < comps.length :=
        hcond.indexComponents_lt _
      rw [List.getLast_eq_getElem] at hlt ⊢
      omega
    refine ⟨⟨hd, hst, hhd0⟩, ⟨l.getLast (List.cons_ne_nil _ _), hed, hlastC⟩, fun j hj => ?_⟩
    -- Take the first index `m` in `l` with `comp (l[m]) ≥ j + 1`.
    have hex : ∃ m : ℕ, ∃ hm : m < l.length, j + 1 ≤ comp (l[m]'hm) := by
      obtain ⟨i, hi, hci⟩ := hsurj (j + 1) hj
      exact ⟨i, hi, by omega⟩
    classical
    set m := Nat.find hex
    have hm_spec : ∃ hm : m < l.length, j + 1 ≤ comp (l[m]'hm) := Nat.find_spec hex
    obtain ⟨hm_lt, hm_ge⟩ := hm_spec
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have h0eq : l[m]'hm_lt = hd := by simp [l, hm0]
      rw [h0eq, hhd0] at hm_ge
      omega
    have hprev_lt : comp (l[m - 1]'(by omega)) ≤ j := by
      by_contra hgt
      exact Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, by omega⟩
    have hprev_eq : comp (l[m - 1]'(by omega)) = j := by
      by_contra hne
      have hstrict : comp (l[m - 1]'(by omega)) < j := by omega
      obtain ⟨i, hi, hci⟩ := hsurj j (by omega)
      by_cases him : i ≤ m - 1
      · have := hmono him (by omega : m - 1 < l.length)
        omega
      · have := hmono (show m ≤ i by omega) hi
        omega
    have hcur_eq : comp (l[m]'hm_lt) = j + 1 := by
      by_contra hne
      have hstrict : j + 1 < comp (l[m]'hm_lt) := by omega
      obtain ⟨i, hi, hci⟩ := hsurj (j + 1) hj
      by_cases him : i < m
      · have := hmono (show i ≤ m - 1 by omega) (by omega : m - 1 < l.length)
        omega
      · have := hmono (show m ≤ i by omega) hi
        omega
    have hedge : Edge (slt2Adj s) (l[m - 1]'(by omega)) (l[m]'hm_lt) := by
      have := (List.isChain_iff_getElem.mp hch) (m - 1) (by omega)
      have hsub : m - 1 + 1 = m := by omega
      simpa [hsub] using this
    exact ⟨l[m - 1]'(by omega), l[m]'hm_lt, hedge, hprev_eq, hcur_eq⟩
  · rintro ⟨⟨u₀, hu₀S, hu₀C⟩, ⟨vEnd, hvEndE, hvEndC⟩, hbridge⟩
    -- Build walk through components `0, 1, ..., k` inductively.
    have hbuild : ∀ (k : ℕ) (hk : k < comps.length) (y : Fin s.alphaSize), comp y = k →
        ∃ p : List (Fin s.alphaSize),
          (u₀ :: p).IsChain (Edge (slt2Adj s)) ∧
          (u₀ :: p).getLast (List.cons_ne_nil _ _) = y ∧
          ∀ v : Fin s.alphaSize, comp v ≤ k → v ∈ u₀ :: p := by
      intro k
      induction k with
      | zero =>
        intro hk y hy
        have hxy : StronglyConnected (slt2Adj s) u₀ y :=
          (hcond.indexComponents_eq_iff u₀ y).mp (hu₀C.trans hy.symm)
        have ht : ∀ v ∈ comps[0]'hk, StronglyConnected (slt2Adj s) u₀ v := fun v hv =>
          (hcond.indexComponents_eq_iff u₀ v).mp
            (hu₀C.trans (indexComponents_eq_of_mem hcond.nodup_flatten hk hv).symm)
        obtain ⟨p, hch, hlast, hvis⟩ := exists_walk_visiting_scc (comps[0]'hk) u₀ y hxy ht
        refine ⟨p, hch, hlast, fun v hv => hvis v ?_⟩
        have hv0 : comp v = 0 := by omega
        have hmem := hcond.mem_getElem_indexComponents v
        simpa [comp, hv0] using hmem
      | succ k ih =>
        intro hk y hy
        obtain ⟨a, b, hab, haC, hbC⟩ := hbridge k hk
        obtain ⟨p₁, hch₁, hlast₁, hvis₁⟩ := ih (by omega) a haC
        have hby : StronglyConnected (slt2Adj s) b y :=
          (hcond.indexComponents_eq_iff b y).mp (hbC.trans hy.symm)
        have ht : ∀ v ∈ comps[k + 1]'hk, StronglyConnected (slt2Adj s) b v := fun v hv =>
          (hcond.indexComponents_eq_iff b v).mp
            (hbC.trans (indexComponents_eq_of_mem hcond.nodup_flatten hk hv).symm)
        obtain ⟨p₂, hch₂, hlast₂, hvis₂⟩ := exists_walk_visiting_scc (comps[k + 1]'hk) b y hby ht
        refine ⟨p₁ ++ (b :: p₂), ?_, ?_, ?_⟩
        · have hcat : ((u₀ :: p₁) ++ (b :: p₂)).IsChain (Edge (slt2Adj s)) := by
            rw [List.isChain_append]
            refine ⟨hch₁, hch₂, fun x hx y' hy' => ?_⟩
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
            have hx_eq : x = a := (Option.some.inj hx).symm.trans hlast₁
            have hy_eq : y' = b := by simpa using hy'.symm
            rw [hx_eq, hy_eq]; exact hab
          simpa using hcat
        · have hgl : ((u₀ :: p₁) ++ (b :: p₂)).getLast (by simp) = (b :: p₂).getLast (by simp) :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
          simpa [hgl] using hlast₂
        · intro v hv
          by_cases hvle : comp v ≤ k
          · exact List.mem_append_left (b :: p₂) (hvis₁ v hvle)
          · have hveq : comp v = k + 1 := by omega
            have hmem := hcond.mem_getElem_indexComponents v
            have hv_in : v ∈ comps[k + 1]'hk := by simpa [comp, hveq] using hmem
            exact List.mem_append_right (u₀ :: p₁) (hvis₂ v hv_in)
    obtain ⟨p, hch, hlast, hvis⟩ := hbuild (comps.length - 1) (by omega) vEnd hvEndC
    refine ⟨u₀ :: p, mem_slt2_language_iff.mpr ⟨u₀, p, rfl, hu₀S, hlast ▸ hvEndE, hch⟩,
      mem_pangramLanguage_iff.mpr fun v => ?_⟩
    exact hvis v (Nat.le_sub_one_of_lt (hcond.indexComponents_lt v))

/-! ### Linear-Size Word-RAM Input Encoding -/

/-- Natural input size `|Σ| + |S| + |I| + |E|` of a `2-SLT` instance (`main.tex:95-96, 345-346`). -/
@[expose] def slt2Size (s : SLTInstance) : ℕ :=
  s.alphaSize + s.startSet.length + s.interiorSet.length + s.endSet.length

/-- Flat list of valid directed edges `[u₀, v₀, u₁, v₁, ...]` for linear post-SCC scanning. -/
@[expose] def slt2FlatEdges (s : SLTInstance) : List ℕ :=
  (List.finRange s.alphaSize).flatMap fun u =>
    (slt2Adj s u).flatMap fun v => [u.val, v.val]

/-- Base address `wb` of the CSR arrays inside `encodeSLT2WordRAM s`. -/
@[expose] def slt2WorkBase (s : SLTInstance) : ℕ :=
  5 + (slt2StartVerts s).length + (slt2EndVerts s).length + 2 * csrOffset (slt2Adj s) s.alphaSize

/-- Word-RAM input word list for a `2-SLT` instance `s`:
`[n, m, sLen, eLen] ++ startVerts ++ endVerts ++ flatEdges ++ csrOffsets ++ csrArcs`.
All lists read after Kosaraju SCC sit below `slt2WorkBase s`, where `sccIndexCode_spec`
guarantees memory preservation. -/
@[expose] def encodeSLT2WordRAM (s : SLTInstance) : List ℕ :=
  let n := s.alphaSize
  let m := csrOffset (slt2Adj s) n
  let sv := slt2StartVerts s
  let ev := slt2EndVerts s
  n :: m :: sv.length :: ev.length ::
    (sv ++ ev ++ slt2FlatEdges s ++
      (List.range (n + 1)).map (csrOffset (slt2Adj s)) ++
      (List.finRange n).flatMap fun u => (slt2Adj s u).map Fin.val)

theorem length_slt2StartVerts_le (s : SLTInstance) :
    (slt2StartVerts s).length ≤ s.startSet.length := by
  unfold slt2StartVerts
  induction s.startSet with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    cases w with
    | nil => simp only [List.length_nil]; omega
    | cons x rest =>
      cases rest with
      | nil =>
        dsimp only
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      | cons _ _ => simp only [List.length_nil]; omega

theorem length_slt2EndVerts_le (s : SLTInstance) :
    (slt2EndVerts s).length ≤ s.endSet.length := by
  unfold slt2EndVerts
  induction s.endSet with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    cases w with
    | nil => simp only [List.length_nil]; omega
    | cons x rest =>
      cases rest with
      | nil =>
        dsimp only
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      | cons _ _ => simp only [List.length_nil]; omega

theorem csrOffset_slt2Adj_le (s : SLTInstance) :
    csrOffset (slt2Adj s) s.alphaSize ≤ s.interiorSet.length := by
  have hsum : csrOffset (slt2Adj s) s.alphaSize =
      ((List.finRange s.alphaSize).map fun u => (slt2Adj s u).length).sum := by
    simp [csrOffset, List.take_of_length_le]
  rw [hsum]
  have haux : ∀ (fs : List (List ℕ)),
      ((List.finRange s.alphaSize).map fun u =>
        (fs.flatMap fun f => match f with
          | [x, y] => if x = u.val then
              if hy : y < s.alphaSize then ([⟨y, hy⟩] : List (Fin s.alphaSize)) else []
            else []
          | _ => []).length).sum ≤ fs.length := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have hsplit : ((List.finRange s.alphaSize).map fun u =>
          ((f :: fs).flatMap fun g => match g with
            | [x, y] => if x = u.val then
                if hy : y < s.alphaSize then ([⟨y, hy⟩] : List (Fin s.alphaSize)) else []
              else []
            | _ => []).length).sum =
          ((List.finRange s.alphaSize).map fun u =>
            (match f with
              | [x, y] => if x = u.val then
                  if hy : y < s.alphaSize then ([⟨y, hy⟩] : List (Fin s.alphaSize)) else []
                else []
              | _ => []).length).sum +
          ((List.finRange s.alphaSize).map fun u =>
            (fs.flatMap fun g => match g with
              | [x, y] => if x = u.val then
                  if hy : y < s.alphaSize then ([⟨y, hy⟩] : List (Fin s.alphaSize)) else []
                else []
              | _ => []).length).sum := by
        have hsum_add : ∀ (l : List (Fin s.alphaSize)) (g₁ g₂ : Fin s.alphaSize → ℕ),
            (l.map fun u => g₁ u + g₂ u).sum = (l.map g₁).sum + (l.map g₂).sum := by
          intro l g₁ g₂
          induction l with
          | nil => simp
          | cons u us ihu => simp only [List.map_cons, List.sum_cons, ihu]; omega
        simpa only [List.flatMap_cons, List.length_append] using
          hsum_add (List.finRange s.alphaSize) _ _
      have hone : ((List.finRange s.alphaSize).map fun u =>
          (match f with
            | [x, y] => if x = u.val then
                if hy : y < s.alphaSize then ([⟨y, hy⟩] : List (Fin s.alphaSize)) else []
              else []
            | _ => []).length).sum ≤ 1 := by
        cases f with
        | nil => simp
        | cons x rest =>
          cases rest with
          | nil => simp
          | cons y rest' =>
            cases rest' with
            | nil =>
              have hnodup : (List.finRange s.alphaSize).Nodup := List.nodup_finRange _
              have hle : ∀ (l : List (Fin s.alphaSize)), l.Nodup →
                  (l.map fun u => (if x = u.val then
                    if hy : y < s.alphaSize then ([⟨y, hy⟩] : List (Fin s.alphaSize)) else []
                    else []).length).sum ≤ 1 := by
                intro l
                induction l with
                | nil => intro _; simp
                | cons u us ihu =>
                  intro hnd
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, List.sum_cons]
                  by_cases hxu : x = u.val
                  · have hrest0 : (us.map fun v => (if x = v.val then
                        if hy : y < s.alphaSize then ([⟨y, hy⟩] : List (Fin s.alphaSize)) else []
                        else []).length).sum = 0 := by
                      apply List.sum_eq_zero
                      intro k hk
                      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
                      have hne : x ≠ v.val :=
                        fun h => hnd.1 ((Fin.ext (hxu.symm.trans h)) ▸ hv)
                      simp [hne]
                    rw [hrest0]
                    split_ifs <;> simp
                  · simp only [hxu, ↓reduceIte, List.length_nil, Nat.zero_add]
                    exact ihu hnd.2
              exact hle _ hnodup
            | cons _ _ => simp
      rw [hsplit, List.length_cons]
      omega
  exact haux s.interiorSet

theorem length_slt2FlatEdges (s : SLTInstance) :
    (slt2FlatEdges s).length = 2 * csrOffset (slt2Adj s) s.alphaSize := by
  have htake : (List.finRange s.alphaSize).take s.alphaSize = List.finRange s.alphaSize :=
    List.take_of_length_le (by simp)
  simp only [slt2FlatEdges, List.length_flatMap, csrOffset, htake]
  induction List.finRange s.alphaSize with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have h2 : ((slt2Adj s u).map fun v => [u.val, v.val].length).sum =
        2 * (slt2Adj s u).length := by
      induction slt2Adj s u with
      | nil => simp
      | cons _ xs ihx =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ihx ⊢
        omega
    rw [h2, ih]; omega

private theorem length_slt2Arcs (s : SLTInstance) :
    ((List.finRange s.alphaSize).flatMap fun u => (slt2Adj s u).map Fin.val).length =
      csrOffset (slt2Adj s) s.alphaSize := by
  simp [csrOffset, List.length_flatMap, List.take_of_length_le]

/-- Linear word bound covering input encoding and Kosaraju scratch space. -/
@[expose] def slt2WordBound (s : SLTInstance) : ℕ :=
  16 * (slt2Size s + 1)

theorem fits_slt2WordBound_of_logWidth (s : SLTInstance) {w : ℕ}
    (hw : logWidth 6 (slt2Size s) ≤ w) : Fits w (slt2WordBound s) := by
  rw [fits_iff]
  unfold slt2WordBound
  have hmono : 2 ^ logWidth 6 (slt2Size s) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  by_cases h0 : slt2Size s = 0
  · rw [h0] at hmono ⊢
    simp only [logWidth, Nat.log_zero_right] at hmono
    omega
  · have h1 : 1 ≤ slt2Size s := Nat.pos_of_ne_zero h0
    have hpow := fits_of_lt_pow (k := 6) (n := slt2Size s) (v := 16 * (slt2Size s + 1)) ?_
    · rw [fits_iff] at hpow
      exact lt_of_lt_of_le hpow hmono
    · have h2 : 2 ≤ slt2Size s + 1 := by omega
      have h32 : 32 ≤ (slt2Size s + 1) ^ 5 := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ (slt2Size s + 1) ^ 5 := Nat.pow_le_pow_left h2 5
      calc 16 * (slt2Size s + 1) < 32 * (slt2Size s + 1) := by omega
        _ ≤ (slt2Size s + 1) ^ 5 * (slt2Size s + 1) := Nat.mul_le_mul_right _ h32
        _ = (slt2Size s + 1) ^ 6 := by ring

theorem inputFits_encodeSLT2WordRAM (s : SLTInstance) {w : ℕ}
    (hfit : Fits w (slt2WordBound s)) : InputFits w (encodeSLT2WordRAM s) := by
  have hs := length_slt2StartVerts_le s
  have he := length_slt2EndVerts_le s
  have hm := csrOffset_slt2Adj_le s
  refine ⟨hfit.of_le ?_, fun v hv => hfit.of_le ?_⟩
  · simp only [encodeSLT2WordRAM, List.length_cons, List.length_append, length_slt2FlatEdges,
      List.length_map, List.length_range, length_slt2Arcs, slt2WordBound, slt2Size]
    omega
  · simp only [encodeSLT2WordRAM, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, slt2FlatEdges] at hv
    rcases hv with rfl | rfl | rfl | rfl |
        ((((hv | hv) | ⟨u, -, w', -, hv⟩) | ⟨k, hk, rfl⟩) | ⟨u, -, w', -, rfl⟩)
    · unfold slt2WordBound slt2Size; omega
    · unfold slt2WordBound slt2Size; omega
    · unfold slt2WordBound slt2Size; omega
    · unfold slt2WordBound slt2Size; omega
    · simp only [slt2StartVerts, List.mem_flatMap] at hv
      obtain ⟨l, -, hl⟩ := hv
      cases l with
      | nil => simp at hl
      | cons x rest =>
        cases rest with
        | nil =>
          dsimp only at hl
          split_ifs at hl with hx
          · simp only [List.mem_singleton] at hl
            simp only [decide_eq_true_eq] at hx
            unfold slt2WordBound slt2Size; omega
          · simp at hl
        | cons _ _ => simp at hl
    · simp only [slt2EndVerts, List.mem_flatMap] at hv
      obtain ⟨l, -, hl⟩ := hv
      cases l with
      | nil => simp at hl
      | cons x rest =>
        cases rest with
        | nil =>
          dsimp only at hl
          split_ifs at hl with hx
          · simp only [List.mem_singleton] at hl
            simp only [decide_eq_true_eq] at hx
            unfold slt2WordBound slt2Size; omega
          · simp at hl
        | cons _ _ => simp at hl
    · simp only [List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have := u.isLt; unfold slt2WordBound slt2Size; omega
      · have := w'.isLt; unfold slt2WordBound slt2Size; omega
    · have := csrOffset_mono (slt2Adj s) (by omega : k ≤ s.alphaSize)
      unfold slt2WordBound slt2Size; omega
    · have := w'.isLt; unfold slt2WordBound slt2Size; omega

/-! ### Standard-Basis Word-RAM Program for `2-SLT` Pangram (`O(|Σ| + |S| + |I| + |E|)`) -/

/-- Register holding the arc count `m` of the `2-SLT` digraph. -/
abbrev rMArcs : Fin 28 := ⟨2, by decide⟩
/-- Register holding the start-set length `|S|` in `encodeSLT2WordRAM`. -/
abbrev rSLen : Fin 28 := ⟨4, by decide⟩
/-- Register holding the end-set length `|E|` in `encodeSLT2WordRAM`. -/
abbrev rELen : Fin 28 := ⟨5, by decide⟩
/-- Register holding the scratch workspace base address `wb`. -/
abbrev rWB : Fin 28 := ⟨7, by decide⟩

/-- Setup registers from `encodeSLT2WordRAM`: loads `n, m, sLen, eLen, wb` and DFS bases. -/
@[expose] def slt2SetupCode : Code .standard 28 := ram[
  cZero ← #0; cOne ← #1; cThree ← #3;
  nVerts ← *cOne;
  addr ← cOne + cOne; rMArcs ← *addr;
  rSLen ← *cThree;
  addr ← cThree + cOne; rELen ← *addr;
  rWB ← cThree + cOne; rWB ← rWB + cOne;
  rWB ← rWB + rSLen; rWB ← rWB + rELen;
  rWB ← rWB + rMArcs; rWB ← rWB + rMArcs;
  offB ← rWB;
  edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  revOffB ← edgeB + rMArcs;
  revEdgeB ← revOffB + nVerts; revEdgeB ← revEdgeB + cOne;
  curB ← revEdgeB + rMArcs;
  visB ← curB + nVerts; visB ← visB + cOne;
  ordB ← visB + nVerts;
  finB ← ordB;
  stkB ← ordB + nVerts; stkB ← stkB + nVerts;
  compB ← stkB + nVerts; compB ← compB + nVerts; compB ← compB + nVerts ]

/-- Loop 1 body: `maxC := max maxC comp[i]`. -/
@[expose] def maxCompBody : Code .standard 28 :=
  (ram[ addr ← compB + iReg; uReg ← *addr ]).seq
    ((Code.branch (.lt finCnt uReg) (ram[ finCnt ← uReg ]) (ram[ iReg ← iReg ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Loop 2 body: check if `comp[mem[pReg + i]] == 0`. -/
@[expose] def hasStartBody : Code .standard 28 :=
  (ram[ addr ← pReg + iReg; uReg ← *addr; addr ← compB + uReg; vReg ← *addr ]).seq
    ((Code.branch (.eq vReg cZero) (ram[ oldFinReg ← cOne ]) (ram[ iReg ← iReg ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Loop 3 body: check if `comp[mem[pReg + i]] == maxC`. -/
@[expose] def hasEndBody : Code .standard 28 :=
  (ram[ addr ← pReg + iReg; uReg ← *addr; addr ← compB + uReg; vReg ← *addr ]).seq
    ((Code.branch (.eq vReg finCnt) (ram[ compIdxReg ← cOne ]) (ram[ iReg ← iReg ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Loop 4 body: zero `visB[i] := 0`. -/
@[expose] def zeroVisBody : Code .standard 28 := ram[
  addr ← visB + iReg; *addr ← cZero; iReg ← iReg + cOne ]

/-- Loop 5 body: scan flat edge `(u, v)` at `pReg`; if `comp[v] == comp[u] + 1` set
`visB[comp[u]] := 1`. -/
@[expose] def markBridgeBody : Code .standard 28 :=
  (ram[ uReg ← *pReg; pReg ← pReg + cOne; vReg ← *pReg; pReg ← pReg + cOne;
        addr ← compB + uReg; jReg ← *addr;
        addr ← compB + vReg; jEndReg ← *addr;
        uReg ← jReg + cOne ]).seq
    ((Code.branch (.eq jEndReg uReg)
      (ram[ addr ← visB + jReg; *addr ← cOne ])
      (ram[ iReg ← iReg ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Loop 6 body: check `visB[i] == 1` for all `i < maxC`. -/
@[expose] def checkBridgeBody : Code .standard 28 :=
  (ram[ addr ← visB + iReg; uReg ← *addr ]).seq
    ((Code.branch (.eq uReg cZero) (ram[ pReg ← cZero ]) (ram[ iReg ← iReg ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Post-SCC linear scans verifying the SCC-condensation Hamiltonian-path condition and writing
the `0`/`1` answer to `outReg` (`= rWB = 7`). -/
@[expose] def slt2PostSCCCode : Code .standard 28 :=
  -- Loop 1: `finCnt := max_{u < n} comp[u]`
  (ram[ finCnt ← cZero; iReg ← cZero ]).seq
  ((Code.loop (.lt iReg nVerts) maxCompBody).seq
  -- Loop 2: `oldFinReg := hasStart` (`startVerts` at address `5`)
  ((ram[ pReg ← cThree + cOne; pReg ← pReg + cOne; oldFinReg ← cZero; iReg ← cZero ]).seq
  ((Code.loop (.lt iReg rSLen) hasStartBody).seq
  -- Loop 3: `compIdxReg := hasEnd` (`endVerts` at address `5 + sLen`)
  ((ram[ pReg ← pReg + rSLen; compIdxReg ← cZero; iReg ← cZero ]).seq
  ((Code.loop (.lt iReg rELen) hasEndBody).seq
  -- Loop 4: zero `visB[0..n-1]`
  ((ram[ iReg ← cZero ]).seq
  ((Code.loop (.lt iReg nVerts) zeroVisBody).seq
  -- Loop 5: mark `visB[comp[u]] := 1` for every bridge `(u, v)` (`flatEdges` at `5 + sLen + eLen`)
  ((ram[ pReg ← pReg + rELen; iReg ← cZero ]).seq
  ((Code.loop (.lt iReg rMArcs) markBridgeBody).seq
  -- Loop 6: check `visB[j] = 1` for all `j < finCnt` (`pReg` becomes `allBridges ∈ {0, 1}`)
  ((ram[ pReg ← cOne; iReg ← cZero ]).seq
  ((Code.loop (.lt iReg finCnt) checkBridgeBody).seq
  -- Combine `hasStart ∧ hasEnd ∧ allBridges` into `outReg`
  (ram[ outReg ← cZero ].seq
    (Code.branch (.eq oldFinReg cOne)
      (Code.branch (.eq compIdxReg cOne)
        (Code.branch (.eq pReg cOne) (ram[ outReg ← cOne ]) (ram[ outReg ← cZero ]))
        (ram[ outReg ← cZero ]))
      (ram[ outReg ← cZero ]))))))))))))))

/-- Full structured Word-RAM program for the `2-SLT` pangram problem. -/
@[expose] def slt2PangramCode : Code .standard 28 :=
  slt2SetupCode.seq
    (Code.branch (.eq nVerts cZero)
      (ram[ outReg ← cZero ])
      (sccIndexCode.seq slt2PostSCCCode))

/-- Flat Word-RAM program deciding `SLTPangram 2` in linear time. -/
@[expose] def slt2PangramProgram : Program .standard 28 :=
  slt2PangramCode.program outReg

/-! ### Semantic Layout, Memory, and Setup API for `encodeSLT2WordRAM` -/

theorem slt2WorkBase_eq_header_add (s : SLTInstance) :
    slt2WorkBase s =
      5 + (slt2StartVerts s).length + (slt2EndVerts s).length +
        2 * csrOffset (slt2Adj s) s.alphaSize := rfl

theorem slt2Size_eq_sum (s : SLTInstance) :
    slt2Size s = s.alphaSize + s.startSet.length + s.interiorSet.length + s.endSet.length := rfl

theorem slt2WordBound_eq_mul (s : SLTInstance) :
    slt2WordBound s = 16 * (slt2Size s + 1) := rfl

theorem slt2FlatEdges_eq_range_flatMap (s : SLTInstance) :
    slt2FlatEdges s =
      (List.range s.alphaSize).flatMap fun u => (slt2AdjRaw s u).flatMap fun v => [u, v] := by
  unfold slt2FlatEdges
  have hr : List.range s.alphaSize = (List.finRange s.alphaSize).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hr, List.flatMap_map]
  congr 1; funext u
  rw [slt2AdjRaw_eq_map s u, List.flatMap_map]

theorem slt2_csrAt_init (s : SLTInstance) :
    CSRAt (slt2Adj s) (kOffAddr (slt2WorkBase s)) (kEdgeAddr (slt2WorkBase s) s.alphaSize)
      (Data.init (encodeSLT2WordRAM s) : Data 28).mem := by
  set n := s.alphaSize
  set m := csrOffset (slt2Adj s) n
  set sv := slt2StartVerts s
  set ev := slt2EndVerts s
  set fe := slt2FlatEdges s
  set offs := (List.range (n + 1)).map (csrOffset (slt2Adj s))
  set arcs := (List.finRange n).flatMap fun u => (slt2Adj s u).map Fin.val
  have hfe_len : fe.length = 2 * m := length_slt2FlatEdges s
  have hoffs_len : offs.length = n + 1 := by simp [offs]
  have hpre_len : (sv ++ ev ++ fe).length = sv.length + ev.length + 2 * m := by
    simp [hfe_len, Nat.add_assoc]
  have hget_arcs : ∀ (u : Fin n) (k : ℕ) (hk : k < (slt2Adj s u).length),
      arcs[csrOffset (slt2Adj s) u.val + k]? = some ((slt2Adj s u)[k]).val := by
    intro u k hk
    have htake :
        (((List.finRange n).take u.val).flatMap fun v => (slt2Adj s v).map Fin.val).length =
        csrOffset (slt2Adj s) u.val := by
      simp [csrOffset, List.length_flatMap, n]
    have hsplit : List.finRange n =
        (List.finRange n).take u.val ++ u :: (List.finRange n).drop (u.val + 1) := by
      conv_lhs => rw [← List.take_append_drop u.val (List.finRange n)]
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    dsimp only [arcs]
    rw [hsplit, List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htake]; omega), htake, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
  · have hadr : kOffAddr (slt2WorkBase s) + u = (sv.length + ev.length + 2 * m + u) + 5 := by
      simp only [kOffAddr, slt2WorkBase, sv, ev, m, n]; omega
    rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeSLT2WordRAM, List.getElem?_cons_succ]
    change ((sv ++ ev ++ fe) ++ offs ++ arcs)[sv.length + ev.length + 2 * m + u]?.getD 0 = _
    rw [List.append_assoc, List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hoffs_len]; omega)]
    have hu' : u < n + 1 := by omega
    simp [offs, hu']
  · have hadr : kEdgeAddr (slt2WorkBase s) n + csrOffset (slt2Adj s) u.val + k =
        (sv.length + ev.length + 2 * m + (n + 1) + (csrOffset (slt2Adj s) u.val + k)) + 5 := by
      simp only [kEdgeAddr, slt2WorkBase, sv, ev, m, n]; omega
    rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeSLT2WordRAM, List.getElem?_cons_succ]
    change ((sv ++ ev ++ fe) ++ offs ++ arcs)[sv.length + ev.length + 2 * m + (n + 1) +
        (csrOffset (slt2Adj s) u.val + k)]?.getD 0 = _
    rw [List.append_assoc, List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len,
      Nat.add_assoc, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [hoffs_len]; omega), hoffs_len, Nat.add_sub_cancel_left,
      hget_arcs u k hk]
    rfl

theorem slt2_mem_startVert (s : SLTInstance) {i : ℕ} (hi : i < (slt2StartVerts s).length) :
    (Data.init (encodeSLT2WordRAM s) : Data 28).mem (5 + i) = (slt2StartVerts s)[i]'hi := by
  have _ := s.startSet
  have hadr : 5 + i = i + 5 := by omega
  rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  simp only [encodeSLT2WordRAM, List.getElem?_cons_succ, List.append_assoc]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem slt2_mem_endVert (s : SLTInstance) {i : ℕ} (hi : i < (slt2EndVerts s).length) :
    (Data.init (encodeSLT2WordRAM s) : Data 28).mem (5 + (slt2StartVerts s).length + i) =
      (slt2EndVerts s)[i]'hi := by
  have hadr : 5 + (slt2StartVerts s).length + i = ((slt2StartVerts s).length + i) + 5 := by omega
  rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  simp only [encodeSLT2WordRAM, List.getElem?_cons_succ, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem slt2_mem_flatEdges (s : SLTInstance) {k : ℕ}
    (hk : k < 2 * csrOffset (slt2Adj s) s.alphaSize) :
    (Data.init (encodeSLT2WordRAM s) : Data 28).mem
        (5 + (slt2StartVerts s).length + (slt2EndVerts s).length + k) =
      (slt2FlatEdges s)[k]'(length_slt2FlatEdges s ▸ hk) := by
  have hadr : 5 + (slt2StartVerts s).length + (slt2EndVerts s).length + k =
      ((slt2StartVerts s).length + (slt2EndVerts s).length + k) + 5 := by omega
  rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  simp only [encodeSLT2WordRAM, List.getElem?_cons_succ, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (length_slt2FlatEdges s ▸ hk),
    List.getElem?_eq_getElem (length_slt2FlatEdges s ▸ hk)]
  rfl

theorem slt2FlatEdges_pairs_iff (s : SLTInstance) :
    (∀ i (hi : i < csrOffset (slt2Adj s) s.alphaSize),
      ∃ u v : Fin s.alphaSize,
        (slt2FlatEdges s)[2 * i]'(by rw [length_slt2FlatEdges]; omega) = u.val ∧
        (slt2FlatEdges s)[2 * i + 1]'(by rw [length_slt2FlatEdges]; omega) = v.val ∧
        Edge (slt2Adj s) u v) ∧
    (∀ u v : Fin s.alphaSize, Edge (slt2Adj s) u v →
      ∃ (i : ℕ) (hi : i < csrOffset (slt2Adj s) s.alphaSize),
        (slt2FlatEdges s)[2 * i]'(by rw [length_slt2FlatEdges]; omega) = u.val ∧
        (slt2FlatEdges s)[2 * i + 1]'(by rw [length_slt2FlatEdges]; omega) = v.val) := by
  let pairs : List (Fin s.alphaSize × Fin s.alphaSize) :=
    (List.finRange s.alphaSize).flatMap fun u => (slt2Adj s u).map fun v => (u, v)
  have hpairs_len : pairs.length = csrOffset (slt2Adj s) s.alphaSize := by
    simp [pairs, csrOffset, List.length_flatMap, List.take_of_length_le]
  have hflat : slt2FlatEdges s = pairs.flatMap fun p => [p.1.val, p.2.val] := by
    simp only [slt2FlatEdges, pairs]
    induction List.finRange s.alphaSize with
    | nil => rfl
    | cons u us ih =>
      simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_map, ih]
  have hpair_len : ∀ l : List (Fin s.alphaSize × Fin s.alphaSize),
      (l.flatMap fun p => [p.1.val, p.2.val]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  have hpair_get : ∀ (l : List (Fin s.alphaSize × Fin s.alphaSize)) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun p => [p.1.val, p.2.val])[2 * i]'(by rw [hpair_len]; omega) = (l[i]'hi).1.val ∧
      (l.flatMap fun p => [p.1.val, p.2.val])[2 * i + 1]'(by rw [hpair_len]; omega) =
        (l[i]'hi).2.val := by
    intro l
    induction l with
    | nil => intro _ hi; simp at hi
    | cons p ps ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i' =>
        have hi' : i' < ps.length := by simpa using hi
        have h := ih i' hi'
        have h1 : 2 * (i' + 1) = (2 * i') + 2 := by omega
        have h2 : 2 * (i' + 1) + 1 = (2 * i' + 1) + 2 := by omega
        constructor
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, h1,
            List.getElem_cons_succ]
          exact h.1
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, h2,
            List.getElem_cons_succ]
          exact h.2
  have hmem_pairs : ∀ u v : Fin s.alphaSize, (u, v) ∈ pairs ↔ Edge (slt2Adj s) u v := by
    intro u v
    simp only [pairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq,
      Edge]
    constructor
    · rintro ⟨u', v', hv', rfl, rfl⟩; exact hv'
    · intro h; exact ⟨u, v, h, rfl, rfl⟩
  constructor
  · intro i hi
    have hi' : i < pairs.length := hpairs_len.symm ▸ hi
    obtain ⟨h1, h2⟩ := hpair_get pairs i hi'
    refine ⟨(pairs[i]'hi').1, (pairs[i]'hi').2, ?_, ?_, (hmem_pairs _ _).mp (List.getElem_mem hi')⟩
    · simpa [hflat] using h1
    · simpa [hflat] using h2
  · intro u v huv
    obtain ⟨i, hi', hpi⟩ := List.mem_iff_getElem.mp ((hmem_pairs u v).mpr huv)
    obtain ⟨h1, h2⟩ := hpair_get pairs i hi'
    refine ⟨i, hpairs_len ▸ hi', ?_, ?_⟩
    · simpa [hflat, hpi] using h1
    · simpa [hflat, hpi] using h2

theorem slt2SetupCode_spec (s : SLTInstance) {w : ℕ} (hfit : Fits w (slt2WordBound s)) :
    let n := s.alphaSize
    let m := csrOffset (slt2Adj s) n
    let wb := slt2WorkBase s
    ∃ st, ExecWithin w slt2SetupCode (Data.init (encodeSLT2WordRAM s)) st 31 ∧
      st.mem = (Data.init (encodeSLT2WordRAM s) : Data 28).mem ∧
      st.regs nVerts = n ∧ st.regs rMArcs = m ∧
      st.regs rSLen = (slt2StartVerts s).length ∧
      st.regs rELen = (slt2EndVerts s).length ∧
      st.regs rWB = wb ∧
      DfsRegs (kOffAddr wb) (kEdgeAddr wb n) (kVisAddr wb n m) (kOrdAddr wb n m)
        (kStkAddr wb n m) st ∧
      st.regs curB = kCurAddr wb n m ∧ st.regs revOffB = kRevOffAddr wb n m ∧
      st.regs revEdgeB = kRevEdgeAddr wb n m ∧ st.regs ordB = kOrdAddr wb n m ∧
      st.regs compB = kCompAddr wb n m := by
  dsimp only
  have hm1 : (Data.init (encodeSLT2WordRAM s) : Data 28).mem 1 = s.alphaSize := rfl
  have hm2 : (Data.init (encodeSLT2WordRAM s) : Data 28).mem 2 =
      csrOffset (slt2Adj s) s.alphaSize := rfl
  have hm3 : (Data.init (encodeSLT2WordRAM s) : Data 28).mem 3 = (slt2StartVerts s).length := rfl
  have hm4 : (Data.init (encodeSLT2WordRAM s) : Data 28).mem 4 = (slt2EndVerts s).length := rfl
  have hs := length_slt2StartVerts_le s
  have he := length_slt2EndVerts_le s
  have hm := csrOffset_slt2Adj_le s
  unfold slt2SetupCode
  wram_exec [Data.init_regs, hm1, hm2, hm3, hm4]
  · refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; unfold slt2WorkBase; omega,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;>
      dsimp only [slt2WorkBase, kOffAddr, kEdgeAddr, kRevOffAddr, kRevEdgeAddr, kCurAddr, kVisAddr,
        kOrdAddr, kStkAddr, kCompAddr] <;> omega
  all_goals exact hfit.of_le (by unfold slt2WordBound slt2Size; omega)

theorem zeroVisBody_exec {w V k : ℕ} (x : Data 28)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hV : x.regs visB = V) (hi : x.regs iReg = k)
    (hfit_vk : Fits w (V + k)) (hfit_k1 : Fits w (k + 1)) :
    ExecWithin (B := .standard) w zeroVisBody x
      (((x.set addr (V + k)).write (V + k) 0).set iReg (k + 1)) 3 := by
  unfold zeroVisBody
  wram_exec [hc0, hc1, hV, hi, hfit_vk, hfit_k1]

end Papers.arxiv_1512_08168
