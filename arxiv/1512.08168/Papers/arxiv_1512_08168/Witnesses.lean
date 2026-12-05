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
public import Papers.arxiv_1512_08168.StateComplexity
public import Papers.arxiv_1512_08168.Hardness
public import Papers.arxiv_1512_08168.PangramCover
public import Papers.arxiv_1512_08168.StrictlyLocallyTestable
public import Papers.arxiv_1512_08168.StrictlyPiecewiseTestable
public import Papers.arxiv_1512_08168.SLT2LinearTime
public import Papers.arxiv_1512_08168.SPT2LinearTime
public import Papers.arxiv_1512_08168.AlwaysPerfectPangram
public import Papers.arxiv_1512_08168.CFGPerfectWordRAM

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Remaining Table 1 Trivial-Cell Characterizations & Non-Degenerate Witnesses

Completes the remaining `-` ("almost trivial") cells of **Table 1** (`tbl:summary`,
`main.tex:524-555`) and provides unconditional non-degenerate positive and negative witnesses on
the 3-letter alphabet `Fin 3` (`k = 2, 3`) demonstrating joint non-vacuity and separation across
all language acceptor classes, problems, and reductions of `arXiv:1512.08168`.

## Main results

* `sptAlwaysPerfectPangram_iff_nil_mem`, `cofinDFAAlwaysPangram_false_of_two_le`,
  `sptCoversPangrams_iff_no_valid_forbidden`, `sptCoversPerfectPangrams_iff_no_nodup_forbidden`,
  `sltCoversPangrams_of_all_factors`, `sltCoversPerfectPangrams_of_nodup_factors`: remaining
  Table 1 trivial-cell characterizations.
* Concrete `Fin 3` positive and negative instances for `pangramLanguage`, `perfectPangramLanguage`,
  `DFAInstance`, `FinDFA`, `CofinDFA`, `NFAInstance`, `CFGInstance`, `SLTInstance` (`2-SLT`,
  `3-SLT`), `SPTInstance` (`2-SPT`, `3-SPT`), `Betweenness`, and `encodeCFGWordRAM`.
-/

public section

namespace Papers.arxiv_1512_08168

/-! ### Remaining Table 1 (`tbl:summary`, `main.tex:524-555`) Trivial-Cell Characterizations -/

/-- **Table 1 (`main.tex:539, 541`)**: over any nonempty alphabet, a `k-SPT` language satisfies
`L(s) ⊆ E_Σ` iff `[] ∈ s.forbidden` (i.e., `L(s) = ∅`). -/
theorem sptAlwaysPerfectPangram_iff_nil_mem (k : ℕ) (s : SPTInstance) (hpos : 0 < s.alphaSize) :
    s.language k ⊆ perfectPangramLanguage (Fin s.alphaSize) ↔ [] ∈ s.forbidden := by
  constructor
  · intro hsub
    exact (sptAlwaysPangram_iff_nil_mem k s hpos).mp
      (hsub.trans (perfectPangramLanguage_subset_pangramLanguage (Fin s.alphaSize)))
  · intro hnil w hw
    rw [SPTInstance.mem_language_iff] at hw
    exact absurd (List.nil_sublist _) (hw [] hnil (Nat.zero_le k))

/-- **Table 1 (`main.tex:543`)**: over any alphabet with `|Σ| ≥ 2`, no cofinite language satisfies
`L(d) ⊆ P_Σ`, because `Σ* \ P_Σ` contains the infinite family `{(0 : Fin |Σ|)^n | n ∈ ℕ}`. -/
theorem cofinDFAAlwaysPangram_false_of_two_le (d : CofinDFA) (h2 : 2 ≤ d.val.alphaSize) :
    ¬ (d.val.language ⊆ pangramLanguage (Fin d.val.alphaSize)) := by
  intro hsub
  let a0 : Fin d.val.alphaSize := ⟨0, by omega⟩
  let a1 : Fin d.val.alphaSize := ⟨1, by omega⟩
  have hne : a1 ≠ a0 := by
    intro h; have := congrArg Fin.val h; dsimp only [a0, a1] at this; omega
  let fam : ℕ → List (Fin d.val.alphaSize) := fun n => List.replicate n a0
  have hinj : Function.Injective fam := fun m n h => by
    have := congrArg List.length h
    simpa [fam] using this
  have hinf : (Set.range fam).Infinite := Set.infinite_range_of_injective hinj
  have hsubC : Set.range fam ⊆ (d.val.language)ᶜ := by
    rintro _ ⟨n, rfl⟩ hmem
    have hpan := (mem_pangramLanguage_iff).mp (hsub hmem) a1
    have := List.mem_replicate.mp hpan
    exact hne this.2
  exact hinf (d.property.subset hsubC)

/-- **Table 1 (`main.tex:539, 541`)**: a `k-SPT` language covers all pangrams `P_Σ` iff
`s.forbidden` contains no valid length-`≤ k` string over `Fin s.alphaSize`. -/
theorem sptCoversPangrams_iff_no_valid_forbidden (k : ℕ) (s : SPTInstance) :
    pangramLanguage (Fin s.alphaSize) ⊆ s.language k ↔
      ∀ u ∈ s.forbidden, u.length ≤ k → ∃ c ∈ u, s.alphaSize ≤ c := by
  constructor
  · intro hcov u hu hlen
    by_contra hnot
    push Not at hnot
    let uFin : List (Fin s.alphaSize) := u.pmap (fun c hc => ⟨c, hc⟩) hnot
    let w : List (Fin s.alphaSize) := uFin ++ List.finRange s.alphaSize
    have hwP : w ∈ pangramLanguage (Fin s.alphaSize) := by
      rw [mem_pangramLanguage_iff]
      intro c; exact List.mem_append_right _ (List.mem_finRange c)
    have hsub : u.Sublist (w.map Fin.val) := by
      have hu_eq : uFin.map Fin.val = u := by
        dsimp only [uFin]
        clear hwP w hcov hu hlen
        induction u with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.pmap, List.map_cons]
          exact congrArg (x :: ·) (ih fun c hc => hnot c (List.mem_cons_of_mem _ hc))
      rw [← hu_eq]
      dsimp only [w]
      rw [List.map_append]
      exact List.sublist_append_left _ _
    exact ((SPTInstance.mem_language_iff k s w).mp (hcov hwP)) u hu hlen hsub
  · intro hall w _
    rw [SPTInstance.mem_language_iff]
    intro u hu hlen hsub
    obtain ⟨c, hc, hge⟩ := hall u hu hlen
    have hcm := hsub.subset hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcm
    exact absurd x.isLt (Nat.not_lt.mpr hge)

/-- **Table 1 (`main.tex:539, 541`)**: a `k-SPT` language covers all perfect pangrams `E_Σ` iff
every forbidden string `u ∈ s.forbidden` of length `≤ k` either contains a repeated letter or an
out-of-range letter. -/
theorem sptCoversPerfectPangrams_iff_no_nodup_forbidden (k : ℕ) (s : SPTInstance) :
    perfectPangramLanguage (Fin s.alphaSize) ⊆ s.language k ↔
      ∀ u ∈ s.forbidden, u.length ≤ k → ¬ u.Nodup ∨ ∃ c ∈ u, s.alphaSize ≤ c := by
  constructor
  · intro hcov u hu hlen
    by_contra hnot
    push Not at hnot
    obtain ⟨hnd, hlt⟩ := hnot
    let uFin : List (Fin s.alphaSize) := u.pmap (fun c hc => ⟨c, hc⟩) hlt
    have hu_eq : uFin.map Fin.val = u := by
      dsimp only [uFin]
      clear hcov hu hlen hnd
      induction u with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.pmap, List.map_cons]
        exact congrArg (x :: ·) (ih fun c hc => hlt c (List.mem_cons_of_mem _ hc))
    have huFin_nd : uFin.Nodup := List.Nodup.of_map Fin.val (hu_eq.symm ▸ hnd)
    let rest : List (Fin s.alphaSize) :=
      (List.finRange s.alphaSize).filter fun c => decide (c ∉ uFin)
    let w : List (Fin s.alphaSize) := uFin ++ rest
    have hw_nd : w.Nodup := by
      rw [List.nodup_append]
      refine ⟨huFin_nd, (List.nodup_finRange _).filter _, fun a ha b hb hab => ?_⟩
      subst hab
      simp only [rest, List.mem_filter, decide_eq_true_eq] at hb
      exact hb.2 ha
    have hw_mem : ∀ c : Fin s.alphaSize, c ∈ w := fun c => by
      by_cases hc : c ∈ uFin
      · exact List.mem_append_left _ hc
      · exact List.mem_append_right _
          (List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hc⟩)
    have hwE : w ∈ perfectPangramLanguage (Fin s.alphaSize) :=
      (mem_perfectPangramLanguage_iff).mpr ⟨hw_nd, hw_mem⟩
    have hsub : u.Sublist (w.map Fin.val) := by
      rw [← hu_eq]; dsimp only [w]; rw [List.map_append]; exact List.sublist_append_left _ _
    exact ((SPTInstance.mem_language_iff k s w).mp (hcov hwE)) u hu hlen hsub
  · intro hall w hwE
    rw [SPTInstance.mem_language_iff]
    intro u hu hlen hsub
    rcases hall u hu hlen with hdup | ⟨c, hc, hge⟩
    · have hndW : (w.map Fin.val).Nodup :=
        ((mem_perfectPangramLanguage_iff).mp hwE).1.map Fin.val_injective
      exact hdup (hndW.sublist hsub)
    · have hcm := hsub.subset hc
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcm
      exact absurd x.isLt (Nat.not_lt.mpr hge)

/-- **Table 1 (`main.tex:535, 537`)**: for `|Σ| ≥ k - 1`, a `k-SLT` language covers `P_Σ` whenever
every `(k - 1)`-tuple over `Σ` is in `S ∩ E` and every `k`-tuple over `Σ` is in `I`. -/
theorem sltCoversPangrams_of_all_factors (k : ℕ) (s : SLTInstance) (hk : k - 1 ≤ s.alphaSize)
    (hS : ∀ u : List (Fin s.alphaSize), u.length = k - 1 → u.map Fin.val ∈ s.startSet)
    (hE : ∀ u : List (Fin s.alphaSize), u.length = k - 1 → u.map Fin.val ∈ s.endSet)
    (hI : ∀ u : List (Fin s.alphaSize), u.length = k → u.map Fin.val ∈ s.interiorSet) :
    pangramLanguage (Fin s.alphaSize) ⊆ s.language k := by
  intro w hwP
  have hw_len : s.alphaSize ≤ w.length := by
    simpa [Fintype.card_fin] using card_le_length_of_mem_pangramLanguage hwP
  rw [SLTInstance.mem_language_iff]
  refine ⟨le_trans hk hw_len,
    hS _ (by rw [List.length_take]; omega),
    hE _ (by rw [List.length_drop]; omega),
    fun i hi => hI _ (by rw [List.length_take, List.length_drop]; omega)⟩

/-- **Table 1 (`main.tex:535, 537`)**: for `|Σ| ≥ k - 1`, a `k-SLT` language covers `E_Σ` whenever
every duplicate-free `(k - 1)`-tuple over `Σ` is in `S ∩ E` and every duplicate-free `k`-tuple
over `Σ` is in `I`. -/
theorem sltCoversPerfectPangrams_of_nodup_factors (k : ℕ) (s : SLTInstance)
    (hk : k - 1 ≤ s.alphaSize)
    (hS : ∀ u : List (Fin s.alphaSize), u.Nodup → u.length = k - 1 → u.map Fin.val ∈ s.startSet)
    (hE : ∀ u : List (Fin s.alphaSize), u.Nodup → u.length = k - 1 → u.map Fin.val ∈ s.endSet)
    (hI : ∀ u : List (Fin s.alphaSize), u.Nodup → u.length = k → u.map Fin.val ∈ s.interiorSet) :
    perfectPangramLanguage (Fin s.alphaSize) ⊆ s.language k := by
  intro w hwE
  have hw_len : w.length = s.alphaSize := by
    simpa [Fintype.card_fin] using length_eq_card_of_mem_perfectPangramLanguage hwE
  have hw_nd : w.Nodup := ((mem_perfectPangramLanguage_iff).mp hwE).1
  rw [SLTInstance.mem_language_iff]
  refine ⟨by omega,
    hS _ (hw_nd.sublist (List.take_sublist _ _)) (by rw [List.length_take]; omega),
    hE _ (hw_nd.sublist (List.drop_sublist _ _)) (by rw [List.length_drop]; omega),
    fun i hi => hI _ ((hw_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _))
      (by rw [List.length_take, List.length_drop]; omega)⟩

/-! ### Unconditional Non-Degenerate Witnesses on `Fin 3` -/

theorem fin3_w012_mem_perfectPangram :
    ([0, 1, 2] : List (Fin 3)) ∈ perfectPangramLanguage (Fin 3) := by
  rw [mem_perfectPangramLanguage_iff]
  refine ⟨by decide, fun c => by fin_cases c <;> simp⟩

theorem fin3_w0120_mem_pangram_not_perfect :
    ([0, 1, 2, 0] : List (Fin 3)) ∈ pangramLanguage (Fin 3) ∧
    ([0, 1, 2, 0] : List (Fin 3)) ∉ perfectPangramLanguage (Fin 3) := by
  refine ⟨(mem_pangramLanguage_iff).mpr fun c => by fin_cases c <;> simp, ?_⟩
  intro h
  have := length_eq_card_of_mem_perfectPangramLanguage h
  simp at this

theorem fin3_w010_not_mem_pangram :
    ([0, 1, 0] : List (Fin 3)) ∉ pangramLanguage (Fin 3) := by
  intro h
  have := (mem_pangramLanguage_iff).mp h 2
  simp at this

/-- 5-state DFA over `Fin 3` recognizing the singleton `{[0, 1, 2]}` (states `0 → 1 → 2 → 3`,
sink `4`). -/
abbrev fin3ExampleDFA : DFAInstance :=
  { alphaSize := 3
    numStates := 4
    start := 0
    accept := [false, false, false, true, false]
    trans := [[1, 4, 4], [4, 2, 4], [4, 4, 3], [4, 4, 4], [4, 4, 4]] }

/-- 1-state universal DFA over `Fin 3` recognizing `(Fin 3)*`. -/
abbrev fin3UnivDFA : DFAInstance :=
  { alphaSize := 3, numStates := 0, start := 0, accept := [true], trans := [[0, 0, 0]] }

private theorem fin3ExampleDFA_step_val (q : Fin 5) (c : Fin 3) :
    (fin3ExampleDFA.toDFA.step q c).val =
      ((fin3ExampleDFA.trans.getD q.val []).getD c.val 0) % 5 :=
  (congrArg Fin.val (DFAInstance.toDFA_step fin3ExampleDFA q c)).trans
    (DFAInstance.stepVal_eq fin3ExampleDFA q.val c.val)

private theorem fin3ExampleDFA_evalFrom_sink (w : List (Fin 3)) :
    fin3ExampleDFA.toDFA.evalFrom ⟨4, by decide⟩ w = ⟨4, by decide⟩ := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change fin3ExampleDFA.toDFA.evalFrom (fin3ExampleDFA.toDFA.step ⟨4, by decide⟩ c) cs = _
    have hstep : fin3ExampleDFA.toDFA.step ⟨4, by decide⟩ c = ⟨4, by decide⟩ := by
      apply Fin.ext
      rw [fin3ExampleDFA_step_val]
      fin_cases c <;> decide
    rw [hstep]; exact ih

private theorem fin3ExampleDFA_language :
    fin3ExampleDFA.language = {([0, 1, 2] : List (Fin 3))} := by
  have hacc : ∀ q : Fin 5, q ∈ fin3ExampleDFA.toDFA.accept ↔ q.val = 3 := fun q => by
    have ha := DFAInstance.mem_toDFA_accept fin3ExampleDFA q
    rw [ha]; fin_cases q <;> decide
  have hstep : ∀ (q : Fin 5) (c : Fin 3) (q' : Fin 5),
      ((fin3ExampleDFA.trans.getD q.val []).getD c.val 0) % 5 = q'.val →
      fin3ExampleDFA.toDFA.step q c = q' := fun q c q' h =>
    Fin.ext ((fin3ExampleDFA_step_val q c).trans h)
  ext w
  rw [DFAInstance.mem_language_iff, DFA.mem_accepts, Set.mem_singleton_iff]
  change fin3ExampleDFA.toDFA.evalFrom fin3ExampleDFA.toDFA.start w ∈ fin3ExampleDFA.toDFA.accept ↔
    w = [0, 1, 2]
  have hst : fin3ExampleDFA.toDFA.start = ⟨0, by decide⟩ :=
    DFAInstance.toDFA_start fin3ExampleDFA
  rw [hst]
  constructor
  · intro hw
    cases w with
    | nil => exact absurd ((hacc _).mp hw) (by decide)
    | cons c0 w1 =>
      change fin3ExampleDFA.toDFA.evalFrom (fin3ExampleDFA.toDFA.step ⟨0, by decide⟩ c0) w1 ∈ _
        at hw
      fin_cases c0
      · rw [hstep _ _ ⟨1, by decide⟩ rfl] at hw
        cases w1 with
        | nil => exact absurd ((hacc _).mp hw) (by decide)
        | cons c1 w2 =>
          change fin3ExampleDFA.toDFA.evalFrom (fin3ExampleDFA.toDFA.step ⟨1, by decide⟩ c1) w2 ∈ _
            at hw
          fin_cases c1
          · rw [hstep _ _ ⟨4, by decide⟩ rfl, fin3ExampleDFA_evalFrom_sink] at hw
            exact absurd ((hacc _).mp hw) (by decide)
          · rw [hstep _ _ ⟨2, by decide⟩ rfl] at hw
            cases w2 with
            | nil => exact absurd ((hacc _).mp hw) (by decide)
            | cons c2 w3 =>
              change fin3ExampleDFA.toDFA.evalFrom
                (fin3ExampleDFA.toDFA.step ⟨2, by decide⟩ c2) w3 ∈ _ at hw
              fin_cases c2
              · rw [hstep _ _ ⟨4, by decide⟩ rfl, fin3ExampleDFA_evalFrom_sink] at hw
                exact absurd ((hacc _).mp hw) (by decide)
              · rw [hstep _ _ ⟨4, by decide⟩ rfl, fin3ExampleDFA_evalFrom_sink] at hw
                exact absurd ((hacc _).mp hw) (by decide)
              · rw [hstep _ _ ⟨3, by decide⟩ rfl] at hw
                cases w3 with
                | nil => rfl
                | cons c3 w4 =>
                  change fin3ExampleDFA.toDFA.evalFrom
                    (fin3ExampleDFA.toDFA.step ⟨3, by decide⟩ c3) w4 ∈ _ at hw
                  have hs : fin3ExampleDFA.toDFA.step ⟨3, by decide⟩ c3 = ⟨4, by decide⟩ :=
                    hstep _ _ ⟨4, by decide⟩ (by fin_cases c3 <;> rfl)
                  rw [hs, fin3ExampleDFA_evalFrom_sink] at hw
                  exact absurd ((hacc _).mp hw) (by decide)
          · rw [hstep _ _ ⟨4, by decide⟩ rfl, fin3ExampleDFA_evalFrom_sink] at hw
            exact absurd ((hacc _).mp hw) (by decide)
      · rw [hstep _ _ ⟨4, by decide⟩ rfl, fin3ExampleDFA_evalFrom_sink] at hw
        exact absurd ((hacc _).mp hw) (by decide)
      · rw [hstep _ _ ⟨4, by decide⟩ rfl, fin3ExampleDFA_evalFrom_sink] at hw
        exact absurd ((hacc _).mp hw) (by decide)
  · rintro rfl
    change fin3ExampleDFA.toDFA.evalFrom (fin3ExampleDFA.toDFA.step
      (fin3ExampleDFA.toDFA.step (fin3ExampleDFA.toDFA.step ⟨0, by decide⟩ 0) 1) 2) [] ∈ _
    rw [hstep ⟨0, by decide⟩ 0 ⟨1, by decide⟩ rfl, hstep ⟨1, by decide⟩ 1 ⟨2, by decide⟩ rfl,
      hstep ⟨2, by decide⟩ 2 ⟨3, by decide⟩ rfl]
    exact (hacc ⟨3, by decide⟩).mpr rfl

private theorem fin3UnivDFA_language : fin3UnivDFA.language = Set.univ := by
  ext w
  rw [DFAInstance.mem_language_iff, DFA.mem_accepts]
  simp only [Set.mem_univ, iff_true]
  rw [DFAInstance.mem_toDFA_accept]
  have h0 : (fin3UnivDFA.toDFA.eval w).val = 0 := Nat.lt_one_iff.mp (fin3UnivDFA.toDFA.eval w).isLt
  rw [h0]; rfl

/-- Non-degenerate `Fin 3` positive and negative witnesses for `DFA`, `FinDFA`, `CofinDFA`, and
`NFA` pangram, perfect-pangram, cover, and always-pangram decision problems. -/
theorem fin3_automata_nonvacuity :
    ∃ (f : FinDFA) (c : CofinDFA),
      f.val = fin3ExampleDFA ∧ c.val = fin3UnivDFA ∧
      fin3ExampleDFA ∈ DFAPangram ∧ fin3ExampleDFA ∈ DFAPerfectPangram ∧
      fin3ExampleDFA ∈ DFAAlwaysPangram ∧ fin3ExampleDFA ∈ DFAAlwaysPerfectPangram ∧
      fin3ExampleDFA ∉ DFAPangramCover ∧ fin3ExampleDFA ∉ DFAPerfectPangramCover ∧
      f ∈ FinDFAPangram ∧ f ∈ FinDFAPerfectPangram ∧
      f ∈ FinDFAAlwaysPangram ∧ f ∈ FinDFAAlwaysPerfectPangram ∧
      c ∈ CofinDFAPangram ∧ c ∈ CofinDFAPerfectPangram ∧
      c ∈ CofinDFAPangramCover ∧ c ∈ CofinDFAPerfectPangramCover ∧
      fin3UnivDFA ∈ DFAPangramCover ∧ fin3UnivDFA ∈ DFAPerfectPangramCover ∧
      fin3ExampleDFA.toNFAInstance ∈ NFAPangram ∧
      fin3ExampleDFA.toNFAInstance ∈ NFAPerfectPangram ∧
      fin3ExampleDFA.toNFAInstance ∈ NFAAlwaysPangram ∧
      fin3ExampleDFA.toNFAInstance ∈ NFAAlwaysPerfectPangram ∧
      fin3UnivDFA.toNFAInstance ∈ NFAPangramCover ∧
      fin3UnivDFA.toNFAInstance ∈ NFAPerfectPangramCover ∧
      fin3UnivDFA.toNFAInstance ∈ NFAUniversality := by
  let f : FinDFA := ⟨fin3ExampleDFA, by rw [fin3ExampleDFA_language]; exact Set.finite_singleton _⟩
  let c : CofinDFA := ⟨fin3UnivDFA, by rw [fin3UnivDFA_language]; simp⟩
  have hE : ([0, 1, 2] : List (Fin 3)) ∈ perfectPangramLanguage (Fin 3) :=
    fin3_w012_mem_perfectPangram
  have hP : ([0, 1, 2] : List (Fin 3)) ∈ pangramLanguage (Fin 3) :=
    perfectPangramLanguage_subset_pangramLanguage _ hE
  have h021E : ([0, 2, 1] : List (Fin 3)) ∈ perfectPangramLanguage (Fin 3) := by
    rw [mem_perfectPangramLanguage_iff]
    refine ⟨by decide, fun x => by fin_cases x <;> decide⟩
  have h021ne : ([0, 2, 1] : List (Fin 3)) ≠ [0, 1, 2] := by decide
  refine ⟨f, c, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_dfaPangram_iff, fin3ExampleDFA_language]; exact ⟨[0, 1, 2], rfl, hP⟩
  · rw [mem_dfaPerfectPangram_iff, fin3ExampleDFA_language]; exact ⟨[0, 1, 2], rfl, hE⟩
  · rw [mem_dfaAlwaysPangram_iff, fin3ExampleDFA_language]; rintro _ rfl; exact hP
  · rw [mem_dfaAlwaysPerfectPangram_iff, fin3ExampleDFA_language]; rintro _ rfl; exact hE
  · rw [mem_dfaPangramCover_iff, fin3ExampleDFA_language]
    intro h; exact h021ne (h (perfectPangramLanguage_subset_pangramLanguage _ h021E))
  · rw [mem_dfaPerfectPangramCover_iff, fin3ExampleDFA_language]
    intro h; exact h021ne (h h021E)
  · rw [mem_finDFAPangram_iff, mem_dfaPangram_iff]
    exact ⟨[0, 1, 2], by simp [f, fin3ExampleDFA_language], hP⟩
  · rw [mem_finDFAPerfectPangram_iff, mem_dfaPerfectPangram_iff]
    exact ⟨[0, 1, 2], by simp [f, fin3ExampleDFA_language], hE⟩
  · rw [mem_finDFAAlwaysPangram_iff, mem_dfaAlwaysPangram_iff]
    simp only [f, fin3ExampleDFA_language]; rintro _ rfl; exact hP
  · rw [mem_finDFAAlwaysPerfectPangram_iff, mem_dfaAlwaysPerfectPangram_iff]
    simp only [f, fin3ExampleDFA_language]; rintro _ rfl; exact hE
  · rw [mem_cofinDFAPangram_iff, mem_dfaPangram_iff]
    exact ⟨[0, 1, 2], by simp [c, fin3UnivDFA_language], hP⟩
  · rw [mem_cofinDFAPerfectPangram_iff, mem_dfaPerfectPangram_iff]
    exact ⟨[0, 1, 2], by simp [c, fin3UnivDFA_language], hE⟩
  · rw [mem_cofinDFAPangramCover_iff, mem_dfaPangramCover_iff]
    simp only [c, fin3UnivDFA_language]; exact Set.subset_univ _
  · rw [mem_cofinDFAPerfectPangramCover_iff, mem_dfaPerfectPangramCover_iff]
    simp only [c, fin3UnivDFA_language]; exact Set.subset_univ _
  · rw [mem_dfaPangramCover_iff, fin3UnivDFA_language]; exact Set.subset_univ _
  · rw [mem_dfaPerfectPangramCover_iff, fin3UnivDFA_language]; exact Set.subset_univ _
  · rw [mem_nfaPangram_iff, DFAInstance.toNFAInstance_language, fin3ExampleDFA_language]
    exact ⟨([0, 1, 2] : List (Fin 3)), rfl, hP⟩
  · rw [mem_nfaPerfectPangram_iff, DFAInstance.toNFAInstance_language, fin3ExampleDFA_language]
    exact ⟨([0, 1, 2] : List (Fin 3)), rfl, hE⟩
  · rw [mem_nfaAlwaysPangram_iff, DFAInstance.toNFAInstance_language, fin3ExampleDFA_language]
    rintro _ rfl; exact hP
  · rw [mem_nfaAlwaysPerfectPangram_iff, DFAInstance.toNFAInstance_language,
      fin3ExampleDFA_language]
    rintro _ rfl; exact hE
  · rw [mem_nfaPangramCover_iff, DFAInstance.toNFAInstance_language, fin3UnivDFA_language]
    exact Set.subset_univ _
  · rw [mem_nfaPerfectPangramCover_iff, DFAInstance.toNFAInstance_language, fin3UnivDFA_language]
    exact Set.subset_univ _
  · rw [mem_nfaUniversality_iff, DFAInstance.toNFAInstance_language, fin3UnivDFA_language]
    rfl

/-- Concrete 1-nonterminal CFG over `Fin 3` generating `{[0, 1, 2]}`: always-perfect-pangram. -/
abbrev fin3AlwaysPerfectCFG : CFGInstance :=
  { alphaSize := 3
    numNT := 0
    initial := 0
    rules := [(0, [(false, 0), (false, 1), (false, 2)])] }

/-- Concrete 1-nonterminal CFG over `Fin 3` generating `{[0, 1, 2], [0, 1, 2, 0]}`: always-pangram
but NOT always-perfect-pangram (sharp separation between Theorem 7.1 and Corollary 7.2). -/
abbrev fin3AlwaysNotPerfectCFG : CFGInstance :=
  { alphaSize := 3
    numNT := 0
    initial := 0
    rules := [(0, [(false, 0), (false, 1), (false, 2)]),
              (0, [(false, 0), (false, 1), (false, 2), (false, 0)])] }

private theorem fin3AlwaysPerfectCFG_mem_w012 :
    ([0, 1, 2] : List (Fin 3)) ∈ fin3AlwaysPerfectCFG.language := by
  rw [fin3AlwaysPerfectCFG.mem_language_iff]
  have hrm : ({ input := ⟨0, by decide⟩
                output := [.terminal 0, .terminal 1, .terminal 2] } :
      ContextFreeRule (Fin 3) (Fin 1)) ∈ fin3AlwaysPerfectCFG.toCFG.rules := by
    rw [CFGInstance.mem_toCFG_rules_iff]
    simp [CFGInstance.encodeSymbol_terminal]
  exact Relation.ReflTransGen.single ⟨_, hrm, ContextFreeRule.Rewrites.input_output⟩

private theorem fin3AlwaysNotPerfectCFG_mem_w0120 :
    ([0, 1, 2, 0] : List (Fin 3)) ∈ fin3AlwaysNotPerfectCFG.language := by
  rw [fin3AlwaysNotPerfectCFG.mem_language_iff]
  have hrm : ({ input := ⟨0, by decide⟩
                output := [.terminal 0, .terminal 1, .terminal 2, .terminal 0] } :
      ContextFreeRule (Fin 3) (Fin 1)) ∈ fin3AlwaysNotPerfectCFG.toCFG.rules := by
    rw [CFGInstance.mem_toCFG_rules_iff]
    simp [CFGInstance.encodeSymbol_terminal]
  exact Relation.ReflTransGen.single ⟨_, hrm, ContextFreeRule.Rewrites.input_output⟩

private theorem eq_map_terminal_of_encodeSymbol_eq {n m : ℕ}
    {out : List (Symbol (Fin n) (Fin (m + 1)))} {ts : List (Fin n)}
    (h : out.map CFGInstance.encodeSymbol = ts.map (fun c => (false, c.val))) :
    out = ts.map Symbol.terminal := by
  induction out generalizing ts with
  | nil => cases ts <;> simp at h ⊢
  | cons s rest ih =>
    cases ts with
    | nil => simp at h
    | cons t ts' =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      cases s with
      | nonterminal B => simp [CFGInstance.encodeSymbol_nonterminal] at h
      | terminal c =>
        simp only [CFGInstance.encodeSymbol_terminal, Prod.mk.injEq, true_and] at h
        exact ⟨congrArg Symbol.terminal (Fin.ext h.1), ih h.2⟩

/-- Non-degenerate `Fin 3` CFG witnesses separating `CFGAlwaysPangram` from
`CFGAlwaysPerfectPangram`, together with a positive `CFGPangram`/`CFGPerfectPangram` witness and
nonempty `encodeCFGWordRAM`. -/
theorem fin3_cfg_nonvacuity :
    fin3AlwaysPerfectCFG ∈ CFGPangram ∧ fin3AlwaysPerfectCFG ∈ CFGPerfectPangram ∧
    fin3AlwaysPerfectCFG ∈ CFGAlwaysPangram ∧ fin3AlwaysPerfectCFG ∈ CFGAlwaysPerfectPangram ∧
    fin3AlwaysNotPerfectCFG ∈ CFGAlwaysPangram ∧
    fin3AlwaysNotPerfectCFG ∉ CFGAlwaysPerfectPangram ∧
    0 < (encodeCFGWordRAM fin3AlwaysPerfectCFG).length := by
  have hterm_eq : ∀ (g : CFGInstance) {u v : List (Fin g.alphaSize)},
      g.toCFG.Derives (u.map Symbol.terminal) (v.map Symbol.terminal) → u = v := by
    intro g u v hder
    rcases Relation.ReflTransGen.cases_head hder with hEq | ⟨β, hprod, _⟩
    · exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hEq
    · obtain ⟨r', _, hrw'⟩ := hprod
      obtain ⟨p', q', hpq', _⟩ := hrw'.exists_parts
      have hmem : Symbol.nonterminal r'.input ∈ u.map Symbol.terminal := by rw [hpq']; simp
      obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem
      cases hc
  have hAP_lang : ∀ w ∈ fin3AlwaysPerfectCFG.language, w = [0, 1, 2] := by
    intro w hw
    rw [fin3AlwaysPerfectCFG.mem_language_iff] at hw
    rcases Relation.ReflTransGen.cases_head hw with hEq | ⟨β, hprod, hrest⟩
    · exfalso
      have hmem : Symbol.nonterminal fin3AlwaysPerfectCFG.toCFG.initial ∈ w.map Symbol.terminal :=
        by rw [← hEq]; simp
      obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem
      cases hc
    · obtain ⟨r, hr, hrw⟩ := hprod
      have hr' := (CFGInstance.mem_toCFG_rules_iff fin3AlwaysPerfectCFG).mp hr
      simp only [fin3AlwaysPerfectCFG, List.mem_singleton, Prod.mk.injEq] at hr'
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      have hp0 : p = [] ∧ q = [] := by
        cases p with
        | nil => cases q with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at hpq
        | cons _ _ => simp at hpq
      rcases hp0 with ⟨rfl, rfl⟩
      have hout : r.output = ([0, 1, 2] : List (Fin 3)).map Symbol.terminal :=
        eq_map_terminal_of_encodeSymbol_eq hr'.2
      rw [List.nil_append, List.append_nil, hout] at hrest
      exact (hterm_eq fin3AlwaysPerfectCFG hrest).symm
  have hANP_lang : ∀ w ∈ fin3AlwaysNotPerfectCFG.language, w = [0, 1, 2] ∨ w = [0, 1, 2, 0] := by
    intro w hw
    rw [fin3AlwaysNotPerfectCFG.mem_language_iff] at hw
    rcases Relation.ReflTransGen.cases_head hw with hEq | ⟨β, hprod, hrest⟩
    · exfalso
      have hmem :
          Symbol.nonterminal fin3AlwaysNotPerfectCFG.toCFG.initial ∈ w.map Symbol.terminal :=
        by rw [← hEq]; simp
      obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem
      cases hc
    · obtain ⟨r, hr, hrw⟩ := hprod
      have hr' := (CFGInstance.mem_toCFG_rules_iff fin3AlwaysNotPerfectCFG).mp hr
      simp only [fin3AlwaysNotPerfectCFG, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        at hr'
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      have hp0 : p = [] ∧ q = [] := by
        cases p with
        | nil => cases q with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at hpq
        | cons _ _ => simp at hpq
      rcases hp0 with ⟨rfl, rfl⟩
      rcases hr' with ⟨_, hr1⟩ | ⟨_, hr2⟩
      · have hout : r.output = ([0, 1, 2] : List (Fin 3)).map Symbol.terminal :=
          eq_map_terminal_of_encodeSymbol_eq hr1
        rw [List.nil_append, List.append_nil, hout] at hrest
        exact Or.inl (hterm_eq fin3AlwaysNotPerfectCFG hrest).symm
      · have hout : r.output = ([0, 1, 2, 0] : List (Fin 3)).map Symbol.terminal :=
          eq_map_terminal_of_encodeSymbol_eq hr2
        rw [List.nil_append, List.append_nil, hout] at hrest
        exact Or.inr (hterm_eq fin3AlwaysNotPerfectCFG hrest).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_cfgPangram_iff]
    exact ⟨[0, 1, 2], fin3AlwaysPerfectCFG_mem_w012,
      perfectPangramLanguage_subset_pangramLanguage _ fin3_w012_mem_perfectPangram⟩
  · rw [mem_cfgPerfectPangram_iff]
    exact ⟨[0, 1, 2], fin3AlwaysPerfectCFG_mem_w012, fin3_w012_mem_perfectPangram⟩
  · rw [mem_cfgAlwaysPangram_iff]
    intro w hw; rw [hAP_lang w hw]
    exact perfectPangramLanguage_subset_pangramLanguage _ fin3_w012_mem_perfectPangram
  · rw [mem_cfgAlwaysPerfectPangram_iff]
    intro w hw; rw [hAP_lang w hw]; exact fin3_w012_mem_perfectPangram
  · rw [mem_cfgAlwaysPangram_iff]
    intro w hw
    rcases hANP_lang w hw with rfl | rfl
    · exact perfectPangramLanguage_subset_pangramLanguage _ fin3_w012_mem_perfectPangram
    · exact fin3_w0120_mem_pangram_not_perfect.1
  · rw [mem_cfgAlwaysPerfectPangram_iff]
    intro h
    exact fin3_w0120_mem_pangram_not_perfect.2 (h fin3AlwaysNotPerfectCFG_mem_w0120)
  · rw [length_encodeCFGWordRAM_eq]; omega

/-- Non-degenerate `Fin 3` positive and negative witnesses for `2-SLT`, `3-SLT`, `2-SPT`, `3-SPT`,
and `Betweenness`. -/
theorem fin3_subregular_and_betweenness_nonvacuity :
    let s2Pos : SLTInstance := ⟨3, [[0]], [[0, 1], [1, 2]], [[2]]⟩
    let s2Neg : SLTInstance := ⟨3, [[0]], [[0, 1]], [[1]]⟩
    let s3Pos : SLTInstance := ⟨3, [[0, 1]], [[0, 1, 2]], [[1, 2]]⟩
    let p2Pos : SPTInstance := ⟨3, [[2, 1], [1, 0]]⟩
    let p2Neg : SPTInstance := ⟨3, [[0, 1], [1, 0]]⟩
    let p3Pos : SPTInstance := ⟨3, [[0, 2, 1], [2, 0, 1], [1, 0, 2], [1, 2, 0]]⟩
    let bPos : BetweennessInstance := ⟨3, [(0, 1, 2)]⟩
    let bNeg : BetweennessInstance := ⟨3, [(0, 1, 2), (1, 0, 2)]⟩
    s2Pos ∈ SLTPangram 2 ∧ s2Pos ∈ SLTPerfectPangram 2 ∧
    s2Neg ∉ SLTPangram 2 ∧
    s3Pos ∈ SLTPangram 3 ∧ s3Pos ∈ SLTPerfectPangram 3 ∧
    p2Pos ∈ SPTPangram 2 ∧ p2Pos ∈ SPTPerfectPangram 2 ∧
    p2Neg ∉ SPTPangram 2 ∧
    p3Pos ∈ SPTPangram 3 ∧ p3Pos ∈ SPTPerfectPangram 3 ∧
    bPos ∈ Betweenness ∧ bNeg ∉ Betweenness := by
  dsimp only
  have hE := fin3_w012_mem_perfectPangram
  have hP := perfectPangramLanguage_subset_pangramLanguage _ hE
  have hs2Pos :
      ([0, 1, 2] : List (Fin 3)) ∈ (⟨3, [[0]], [[0, 1], [1, 2]], [[2]]⟩ : SLTInstance).language 2 :=
    by
      rw [SLTInstance.mem_language_iff]
      refine ⟨by decide, by decide, by decide, fun i hi => ?_⟩
      have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl <;> decide
  have hs3Pos :
      ([0, 1, 2] : List (Fin 3)) ∈
        (⟨3, [[0, 1]], [[0, 1, 2]], [[1, 2]]⟩ : SLTInstance).language 3 := by
    rw [SLTInstance.mem_language_iff]
    refine ⟨by decide, by decide, by decide, fun i hi => ?_⟩
    have : i = 0 := by simp at hi; omega
    subst this; decide
  have hp2Pos :
      ([0, 1, 2] : List (Fin 3)) ∈ (⟨3, [[2, 1], [1, 0]]⟩ : SPTInstance).language 2 := by
    rw [SPTInstance.mem_language_iff]
    intro u hu _ hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact absurd hsub (by decide)
  have hp3Pos :
      ([0, 1, 2] : List (Fin 3)) ∈
        (⟨3, [[0, 2, 1], [2, 0, 1], [1, 0, 2], [1, 2, 0]]⟩ : SPTInstance).language 3 := by
    rw [SPTInstance.mem_language_iff]
    intro u hu _ hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)
  refine ⟨mem_sltPangram_iff.mpr ⟨[0, 1, 2], hs2Pos, hP⟩,
    mem_sltPerfectPangram_iff.mpr ⟨[0, 1, 2], hs2Pos, hE⟩, ?_,
    mem_sltPangram_iff.mpr ⟨[0, 1, 2], hs3Pos, hP⟩,
    mem_sltPerfectPangram_iff.mpr ⟨[0, 1, 2], hs3Pos, hE⟩,
    mem_sptPangram_iff.mpr ⟨[0, 1, 2], hp2Pos, hP⟩,
    mem_sptPerfectPangram_iff.mpr ⟨[0, 1, 2], hp2Pos, hE⟩, ?_,
    mem_sptPangram_iff.mpr ⟨[0, 1, 2], hp3Pos, hP⟩,
    mem_sptPerfectPangram_iff.mpr ⟨[0, 1, 2], hp3Pos, hE⟩, ?_, ?_⟩
  · intro hmem
    obtain ⟨w, hwL, hwP⟩ := mem_sltPangram_iff.mp hmem
    rw [SLTInstance.mem_language_iff] at hwL
    have h2mem := (mem_pangramLanguage_iff).mp hwP 2
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h2mem
    have hlen : 3 ≤ w.length := by
      simpa [Fintype.card_fin] using card_le_length_of_mem_pangramLanguage hwP
    by_cases hi0 : i = 0
    · subst hi0
      have htake : (w.take 1).map Fin.val = [2] := by
        cases w with
        | nil => exact absurd hi (by simp)
        | cons a rest => simp at hget; simp [hget]
      rw [htake] at hwL; simp at hwL
    · have hfac := hwL.2.2.2 (i - 1) (by omega)
      have hpair : ((w.drop (i - 1)).take 2).map Fin.val = [(w[i - 1]'(by omega)).val, 2] := by
        have hd : (w.drop (i - 1)).take 2 = [w[i - 1]'(by omega), w[i]'hi] := by
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            simp only [List.length_cons, List.length_nil] at hk2
            have hk01 : k = 0 ∨ k = 1 := by omega
            rcases hk01 with rfl | rfl
            · simp
            · simp [show i - 1 + 1 = i by omega]
        rw [hd, hget]; rfl
      rw [hpair] at hfac
      simp at hfac
  · intro hmem
    obtain ⟨w, hwL, hwP⟩ := mem_sptPangram_iff.mp hmem
    rw [SPTInstance.mem_language_iff] at hwL
    have h0 := (mem_pangramLanguage_iff).mp hwP 0
    have h1 := (mem_pangramLanguage_iff).mp hwP 1
    obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h0
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp h1
    have hij : i ≠ j := fun h => by subst h; rw [hgi] at hgj; exact absurd hgj (by decide)
    have hsub2 : ∀ {a b : ℕ} (ha : a < w.length) (hb : b < w.length), a < b →
        [(w[a]'ha).val, (w[b]'hb).val].Sublist (w.map Fin.val) := by
      intro a b ha hb hab
      have hw1 : w = w.take a ++ w[a] :: (w.drop (a + 1)) := by
        rw [← List.drop_eq_getElem_cons ha, List.take_append_drop]
      have hbin : w[b] ∈ w.drop (a + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨b - (a + 1), by simp; omega, by simp [show a + 1 + (b - (a + 1)) = b by omega]⟩
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hbin
      have hfull : w = w.take a ++ [w[a]] ++ p ++ [w[b]] ++ q := by
        conv_lhs => rw [hw1, hpq]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      conv_rhs => rw [hfull]
      simp only [List.map_append, List.map_cons, List.map_nil]
      have h1 : [(w[a]'ha).val].Sublist
          ((w.take a).map Fin.val ++ [(w[a]'ha).val] ++ p.map Fin.val) :=
        (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      have h2 : [(w[b]'hb).val].Sublist ([(w[b]'hb).val] ++ q.map Fin.val) :=
        List.sublist_append_left _ _
      have h12 := List.Sublist.append h1 h2
      simp only [List.cons_append, List.nil_append, List.append_assoc] at h12 ⊢
      exact h12
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have hs := hsub2 hi hj hlt
      rw [hgi, hgj] at hs
      exact hwL [0, 1] (by simp) (by decide) hs
    · have hs := hsub2 hj hi hgt
      rw [hgi, hgj] at hs
      exact hwL [1, 0] (by simp) (by decide) hs
  · rw [mem_betweenness_iff]
    refine ⟨Fin.val, Fin.val_injective, fun t ht => ?_⟩
    simp only [List.mem_singleton] at ht; subst ht
    exact ⟨by decide, by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
  · rw [mem_betweenness_iff]
    rintro ⟨rank, _, hall⟩
    obtain ⟨_, _, _, h1⟩ := hall (0, 1, 2) (by simp)
    obtain ⟨_, _, _, h2⟩ := hall (1, 0, 2) (by simp)
    dsimp only at h1 h2
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega

end Papers.arxiv_1512_08168
