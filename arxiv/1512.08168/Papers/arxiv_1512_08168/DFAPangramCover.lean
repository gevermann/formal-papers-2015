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
public import Papers.arxiv_1512_08168.CFGMembership
public import Papers.arxiv_1512_08168.Hardness
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# coNP-Completeness of Perfect Pangram-Cover (Cor. 4.1) and DFA/CofinDFA Pangram-Cover (Thm. 4.2)

Formalization of Corollary 4.1 (`cor:e-conp`, `main.tex:268-282`) and the `DFA`/`CofinDFA`
`coNP`-completeness cases (plus `FinDFA` triviality) of Theorem 4.2 (`main.tex:287-327`).
-/

public section

namespace Papers.arxiv_1512_08168

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Corollary 4.1: Perfect Pangram-Cover (`L(g) ⊇ E_Σ`) is `coNP`-Complete -/

private theorem encList_unary_length_le {B : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, (encUnary x).length ≤ B) →
      (encList encUnary l).length ≤ l.length * (2 * B + 1)
  | [], _ => by simp [encList_nil]
  | x :: xs, hb => by
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hx := hb x List.mem_cons_self
    have hxs := encList_unary_length_le xs fun y hy => hb y (List.mem_cons_of_mem _ hy)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- `CFGPerfectPangramCover ∈ coNP encCFG`: a non-member perfect pangram has length `|Σ|`
(`main.tex:275-276`). -/
theorem cfgPerfectPangramCover_mem_coNP :
    CFGPerfectPangramCover ∈ coNP encCFG := by
  change CFGPerfectPangramCoverᶜ ∈ NP encCFG
  let check : CFGInstance × List ℕ → Bool := fun p =>
    isPerfectPangramRaw p.1.alphaSize p.2 && !cfgMemBool p.1 p.2
  have hcheck : ComputableInPolyTime check (encPair encCFG (encList encUnary)) encBool :=
    bool_and'
      (computableInPolyTime_isPerfectPangramRaw.comp
        ((computableInPolyTime_cfg_alphaSize.comp (fst _ _)).prod (snd _ _)))
      (bool_not.comp computableInPolyTime_cfgMemBool)
  let p : Polynomial ℕ := 2 * Polynomial.X ^ 2 + 2 * Polynomial.X
  refine mem_NP_of_check (p := p) (Decoder.list Decoder.unary) hcheck ?_ ?_
  · intro g w h
    simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨w', rfl, hw'E⟩ := isPerfectPangramRaw_eq_true_iff.mp h.1
    intro hcov
    have hmem : cfgMemBool g (w'.map Fin.val) = true :=
      (cfgMemBool_eq_true_iff g w').mpr ((mem_cfgPerfectPangramCover_iff.mp hcov) hw'E)
    rw [h.2] at hmem
    cases hmem
  · intro g hnot
    rw [Set.mem_compl_iff, mem_cfgPerfectPangramCover_iff, Set.not_subset] at hnot
    obtain ⟨w', hw'E, hw'L⟩ := hnot
    refine ⟨w'.map Fin.val, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨isPerfectPangramRaw_eq_true_iff.mpr ⟨w', rfl, hw'E⟩, ?_⟩
      cases hb : cfgMemBool g (w'.map Fin.val) with
      | false => rfl
      | true => exact absurd ((cfgMemBool_eq_true_iff g w').mp hb) hw'L
    · have hlen_w' : w'.length = g.alphaSize := by
        simpa using length_eq_card_of_mem_perfectPangramLanguage hw'E
      have hbound : ∀ x ∈ w'.map Fin.val, (encUnary x).length ≤ g.alphaSize := by
        intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        simp only [encUnary_apply, List.length_replicate]
        exact Nat.le_of_lt c.isLt
      have hle1 := encList_unary_length_le (w'.map Fin.val) hbound
      rw [List.length_map, hlen_w'] at hle1
      have ha : g.alphaSize ≤ (encCFG g).length := g.alphaSize_le_encCFG
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      nlinarith

/-- `DFAInstance.complement` turns `FinDFA` into `CofinDFA`. -/
private def finToCofinComplement (d : FinDFA) : CofinDFA :=
  ⟨d.val.complement, by
    have h : (d.val.complement.language)ᶜ = d.val.language :=
      (congrArg (fun s : Set (List (Fin d.val.alphaSize)) => sᶜ)
        d.val.complement_language).trans (compl_compl d.val.language)
    exact h.symm ▸ d.property⟩

/-- `DFAInstance.complement` turns `CofinDFA` into `FinDFA`. -/
private def cofinToFinComplement (d : CofinDFA) : FinDFA :=
  ⟨d.val.complement, by
    rw [d.val.complement_language]
    exact d.property⟩

private theorem dfa_complement_mem_perfectPangramCover_iff (d : DFAInstance) :
    d.complement ∈ DFAPerfectPangramCover ↔ d ∉ DFAPerfectPangram := by
  rw [mem_dfaPerfectPangramCover_iff, mem_dfaPerfectPangram_iff]
  change perfectPangramLanguage (Fin d.alphaSize) ⊆ d.complement.language ↔
    ¬ (d.language ∩ perfectPangramLanguage (Fin d.alphaSize)).Nonempty
  rw [d.complement_language]
  constructor
  · rintro hsub ⟨w, hwL, hwE⟩
    exact hsub hwE hwL
  · intro hnot w hwE hwL
    exact hnot ⟨w, hwL, hwE⟩

private theorem dfa_complement_mem_pangramCover_iff (d : DFAInstance) :
    d.complement ∈ DFAPangramCover ↔ d ∉ DFAPangram := by
  rw [mem_dfaPangramCover_iff, mem_dfaPangram_iff]
  change pangramLanguage (Fin d.alphaSize) ⊆ d.complement.language ↔
    ¬ (d.language ∩ pangramLanguage (Fin d.alphaSize)).Nonempty
  rw [d.complement_language]
  constructor
  · rintro hsub ⟨w, hwL, hwP⟩
    exact hsub hwP hwL
  · intro hnot w hwP hwL
    exact hnot ⟨w, hwL, hwP⟩

/-- `FinDFAPerfectPangramCover` reduces to `DFAPerfectPangramCover` via `Subtype.val`. -/
theorem polyTimeReducible_finDFAPerfectPangramCover_dfa :
    PolyTimeReducible encFinDFA encDFA FinDFAPerfectPangramCover DFAPerfectPangramCover :=
  ⟨Subtype.val, computableInPolyTime_finDFA_val, fun _ => mem_finDFAPerfectPangramCover_iff⟩

/-- `CofinDFAPerfectPangramCover` reduces to `DFAPerfectPangramCover` via `Subtype.val`. -/
theorem polyTimeReducible_cofinDFAPerfectPangramCover_dfa :
    PolyTimeReducible encCofinDFA encDFA CofinDFAPerfectPangramCover DFAPerfectPangramCover :=
  ⟨Subtype.val, computableInPolyTime_cofinDFA_val, fun _ => mem_cofinDFAPerfectPangramCover_iff⟩

/-- `DFAPerfectPangramCover` reduces to `NFAPerfectPangramCover`. -/
theorem polyTimeReducible_dfaPerfectPangramCover_nfa :
    PolyTimeReducible encDFA encNFA DFAPerfectPangramCover NFAPerfectPangramCover :=
  ⟨DFAInstance.toNFAInstance, computableInPolyTime_dfa_toNFAInstance, fun d => by
    rw [mem_dfaPerfectPangramCover_iff, mem_nfaPerfectPangramCover_iff]
    change perfectPangramLanguage (Fin d.alphaSize) ⊆ d.language ↔
      perfectPangramLanguage (Fin d.alphaSize) ⊆ d.toNFAInstance.language
    rw [d.toNFAInstance_language]⟩

/-- `NFAPerfectPangramCover` reduces to `CFGPerfectPangramCover`. -/
theorem polyTimeReducible_nfaPerfectPangramCover_cfg :
    PolyTimeReducible encNFA encCFG NFAPerfectPangramCover CFGPerfectPangramCover :=
  ⟨NFAInstance.toCFGInstance, computableInPolyTime_nfa_toCFGInstance, fun n => by
    rw [mem_nfaPerfectPangramCover_iff, mem_cfgPerfectPangramCover_iff]
    change perfectPangramLanguage (Fin n.alphaSize) ⊆ n.language ↔
      perfectPangramLanguage (Fin n.alphaSize) ⊆ n.toCFGInstance.language
    rw [n.toCFGInstance_language]⟩

/-- `coNP` membership transfers backwards along polynomial-time reductions. -/
private theorem polyTimeReducible_mem_coNP {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} (hAB : PolyTimeReducible encA encB A B)
    (hB : B ∈ coNP encB) : A ∈ coNP encA :=
  PolyTimeReducible.mem_NP hAB.compl hB

/-- **Corollary 4.1 (`cor:e-conp`, `main.tex:268-282`)**: Perfect pangram-cover `L(g) ⊇ E_Σ`
is `coNP`-complete for `FinDFA`. -/
theorem finDFAPerfectPangramCover_coNPComplete :
    coNPComplete encFinDFA FinDFAPerfectPangramCover := by
  have hmem : FinDFAPerfectPangramCover ∈ coNP encFinDFA :=
    polyTimeReducible_mem_coNP
      (polyTimeReducible_finDFAPerfectPangramCover_dfa.trans
        (polyTimeReducible_dfaPerfectPangramCover_nfa.trans
          polyTimeReducible_nfaPerfectPangramCover_cfg))
      cfgPerfectPangramCover_mem_coNP
  have hhard : coNPHard encFinDFA FinDFAPerfectPangramCover :=
    cofinDFAPerfectPangram_npHard.compl.trans
      ⟨cofinToFinComplement,
        computableInPolyTime_finDFA_mk
          (computableInPolyTime_dfa_complement.comp computableInPolyTime_cofinDFA_val)
          (fun d => (cofinToFinComplement d).property),
        fun d => by
          rw [Set.mem_compl_iff, mem_cofinDFAPerfectPangram_iff, mem_finDFAPerfectPangramCover_iff]
          exact (dfa_complement_mem_perfectPangramCover_iff d.val).symm⟩
  exact ⟨hmem, hhard⟩

/-- **Corollary 4.1 (`cor:e-conp`, `main.tex:268-282`)**: Perfect pangram-cover `L(g) ⊇ E_Σ`
is `coNP`-complete for `CofinDFA`. -/
theorem cofinDFAPerfectPangramCover_coNPComplete :
    coNPComplete encCofinDFA CofinDFAPerfectPangramCover := by
  have hmem : CofinDFAPerfectPangramCover ∈ coNP encCofinDFA :=
    polyTimeReducible_mem_coNP
      (polyTimeReducible_cofinDFAPerfectPangramCover_dfa.trans
        (polyTimeReducible_dfaPerfectPangramCover_nfa.trans
          polyTimeReducible_nfaPerfectPangramCover_cfg))
      cfgPerfectPangramCover_mem_coNP
  have hhard : coNPHard encCofinDFA CofinDFAPerfectPangramCover :=
    finDFAPerfectPangram_npHard.compl.trans
      ⟨finToCofinComplement,
        computableInPolyTime_cofinDFA_mk
          (computableInPolyTime_dfa_complement.comp computableInPolyTime_finDFA_val)
          (fun d => (finToCofinComplement d).property),
        fun d => by
          rw [Set.mem_compl_iff, mem_finDFAPerfectPangram_iff, mem_cofinDFAPerfectPangramCover_iff]
          exact (dfa_complement_mem_perfectPangramCover_iff d.val).symm⟩
  exact ⟨hmem, hhard⟩

/-- **Corollary 4.1 (`cor:e-conp`, `main.tex:268-282`)**: Perfect pangram-cover `L(g) ⊇ E_Σ`
is `coNP`-complete for `DFA`. -/
theorem dfaPerfectPangramCover_coNPComplete :
    coNPComplete encDFA DFAPerfectPangramCover :=
  ⟨polyTimeReducible_mem_coNP
      (polyTimeReducible_dfaPerfectPangramCover_nfa.trans
        polyTimeReducible_nfaPerfectPangramCover_cfg)
      cfgPerfectPangramCover_mem_coNP,
    finDFAPerfectPangramCover_coNPComplete.2.trans
      polyTimeReducible_finDFAPerfectPangramCover_dfa⟩

/-- **Corollary 4.1 (`cor:e-conp`, `main.tex:268-282`)**: Perfect pangram-cover `L(g) ⊇ E_Σ`
is `coNP`-complete for `NFA`. -/
theorem nfaPerfectPangramCover_coNPComplete :
    coNPComplete encNFA NFAPerfectPangramCover :=
  ⟨polyTimeReducible_mem_coNP polyTimeReducible_nfaPerfectPangramCover_cfg
      cfgPerfectPangramCover_mem_coNP,
    dfaPerfectPangramCover_coNPComplete.2.trans
      polyTimeReducible_dfaPerfectPangramCover_nfa⟩

/-- **Corollary 4.1 (`cor:e-conp`, `main.tex:268-282`)**: Perfect pangram-cover `L(g) ⊇ E_Σ`
is `coNP`-complete for `CFG`. -/
theorem cfgPerfectPangramCover_coNPComplete :
    coNPComplete encCFG CFGPerfectPangramCover :=
  ⟨cfgPerfectPangramCover_mem_coNP,
    nfaPerfectPangramCover_coNPComplete.2.trans
      polyTimeReducible_nfaPerfectPangramCover_cfg⟩

/-! ### Theorem 4.2 (`DFA` and `CofinDFA` Cases): `coNP`-Completeness of `L(d) ⊇ P_Σ` -/

/-- Pumping lemma for rejected pangrams (`main.tex:295-297`): if a DFA rejects some pangram, it
rejects a pangram of length at most `(|Σ| + 1) · |Q|`. -/
theorem exists_short_rejected_pangram (d : DFAInstance)
    (h : ∃ w ∈ pangramLanguage (Fin d.alphaSize), w ∉ d.language) :
    ∃ w ∈ pangramLanguage (Fin d.alphaSize), w ∉ d.language ∧
      w.length ≤ (d.alphaSize + 1) * (d.numStates + 1) := by
  classical
  obtain ⟨w, hwP, hwN⟩ := h
  suffices ∀ n (w : List (Fin d.alphaSize)), w.length = n →
      w ∈ pangramLanguage (Fin d.alphaSize) → w ∉ d.language →
      ∃ w' ∈ pangramLanguage (Fin d.alphaSize), w' ∉ d.language ∧
        w'.length ≤ (d.alphaSize + 1) * (d.numStates + 1) from
    this w.length w rfl hwP hwN
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hwP hwN
    by_cases hle : w.length ≤ (d.alphaSize + 1) * (d.numStates + 1)
    · exact ⟨w, hwP, hwN, hle⟩
    · have hlt : (d.alphaSize + 1) * (d.numStates + 1) < w.length := Nat.lt_of_not_ge hle
      let f : Fin (w.length + 1) → Fin (d.alphaSize + 1) × Fin (d.numStates + 1) := fun k =>
        (⟨(w.take k.val).toFinset.card,
          Nat.lt_succ_of_le (by
            have := Finset.card_le_univ (w.take k.val).toFinset
            simpa using this)⟩,
          d.toDFA.eval (w.take k.val))
      have hcard : Fintype.card (Fin (d.alphaSize + 1) × Fin (d.numStates + 1)) <
          Fintype.card (Fin (w.length + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega
      obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hlt_k : k₁.val < k₂.val generalizing k₁ k₂
      · exact this k₂ k₁ hne.symm hfeq.symm (by omega)
      have hcard_eq : (w.take k₁.val).toFinset.card = (w.take k₂.val).toFinset.card :=
        congrArg (fun p => p.1.val) hfeq
      have heval_eq : d.toDFA.eval (w.take k₁.val) = d.toDFA.eval (w.take k₂.val) :=
        congrArg Prod.snd hfeq
      have hsub_fin : (w.take k₁.val).toFinset ⊆ (w.take k₂.val).toFinset := by
        intro c hc
        rw [List.mem_toFinset] at hc ⊢
        have hpref : w.take k₁.val <+: w.take k₂.val := by
          have htake : w.take k₁.val = (w.take k₂.val).take k₁.val := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt_k)]
          rw [htake]
          exact List.take_prefix k₁.val (w.take k₂.val)
        exact hpref.subset hc
      have hfin_eq : (w.take k₁.val).toFinset = (w.take k₂.val).toFinset :=
        Finset.eq_of_subset_of_card_le hsub_fin (by omega)
      let w' : List (Fin d.alphaSize) := w.take k₁.val ++ w.drop k₂.val
      have hw'_len : w'.length < n := by
        simp only [w', List.length_append, List.length_take, List.length_drop]
        omega
      have hw'_pan : w' ∈ pangramLanguage (Fin d.alphaSize) := by
        rw [mem_pangramLanguage_iff]
        intro a
        have ha : a ∈ w.take k₂.val ++ w.drop k₂.val := by
          rw [List.take_append_drop]
          exact (mem_pangramLanguage_iff.mp hwP) a
        rcases List.mem_append.mp ha with h1 | h2
        · apply List.mem_append_left
          rw [← List.mem_toFinset, hfin_eq, List.mem_toFinset]
          exact h1
        · exact List.mem_append_right _ h2
      have hw'_not : w' ∉ d.language := by
        intro hmem
        apply hwN
        rw [DFAInstance.mem_language_iff, DFA.mem_accepts] at hmem ⊢
        have hev : d.toDFA.eval w' = d.toDFA.eval w := by
          calc d.toDFA.eval w'
              = d.toDFA.evalFrom (d.toDFA.eval (w.take k₁.val)) (w.drop k₂.val) := by
                  simp [w', DFA.eval, DFA.evalFrom_of_append]
            _ = d.toDFA.evalFrom (d.toDFA.eval (w.take k₂.val)) (w.drop k₂.val) := by
                  rw [heval_eq]
            _ = d.toDFA.eval (w.take k₂.val ++ w.drop k₂.val) :=
                  (DFA.evalFrom_of_append d.toDFA d.toDFA.start
                    (w.take k₂.val) (w.drop k₂.val)).symm
            _ = d.toDFA.eval w := by rw [List.take_append_drop]
        rwa [← hev]
      exact ih w'.length hw'_len w' rfl hw'_pan hw'_not

/-- Raw check that `w : List ℕ` represents a pangram over `Fin a`. -/
private def isPangramRaw (a : ℕ) (w : List ℕ) : Bool :=
  w.all (fun c => decide (c < a)) &&
    (List.range a).all (fun c => w.any (· == c))

private theorem isPangramRaw_eq_true_iff {a : ℕ} {w : List ℕ} :
    isPangramRaw a w = true ↔
      ∃ w' : List (Fin a), w'.map Fin.val = w ∧ w' ∈ pangramLanguage (Fin a) := by
  simp only [isPangramRaw, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hlt, hcov⟩
    refine ⟨w.pmap (fun x hx => ⟨x, hx⟩) hlt,
      by rw [List.map_pmap]; exact List.pmap_eq_self.mpr fun _ _ => rfl,
      mem_pangramLanguage_iff.mpr fun c => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hcov c.val c.isLt
    exact List.mem_pmap.mpr ⟨c.val, hx, rfl⟩
  · rintro ⟨w', rfl, hw'⟩
    refine ⟨fun x hx => ?_, fun c hc => ?_⟩
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.isLt
    · exact ⟨c, List.mem_map.mpr ⟨⟨c, hc⟩, (mem_pangramLanguage_iff.mp hw') ⟨c, hc⟩, rfl⟩, rfl⟩

private theorem computableInPolyTime_isPangramRaw :
    ComputableInPolyTime (fun p : ℕ × List ℕ => isPangramRaw p.1 p.2)
      (encPair encUnary (encList encUnary)) encBool := by
  unfold isPangramRaw
  refine bool_and'
    (allWith (unary_lt' (snd _ _) (fst _ _)) (fst _ _) (snd _ _))
    ?_
  have hr : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range p.1)
      (encPair encUnary (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.range.comp (fst _ _)
  refine allWith (test := fun x : List ℕ × ℕ => x.1.any fun y => y == x.2)
    (par := Prod.snd) ?_ (snd _ _) hr
  exact anyWith (unary_beq (snd _ _) (fst _ _)) (snd _ _) (fst _ _)

/-- Executable DFA evaluation on a unary word `w : List ℕ`. -/
private def dfaEvalUnary (d : DFAInstance) (w : List ℕ) : ℕ :=
  w.foldl (fun q a => d.stepVal q a) (d.start % (d.numStates + 1))

/-- Executable DFA acceptance test on a unary word `w : List ℕ`. -/
private def dfaAcceptsUnary (d : DFAInstance) (w : List ℕ) : Bool :=
  d.accept.getD (dfaEvalUnary d w) false

private theorem dfaAcceptsUnary_eq_true_iff (d : DFAInstance) (w : List (Fin d.alphaSize)) :
    dfaAcceptsUnary d (w.map Fin.val) = true ↔ w ∈ d.language := by
  have hev : ∀ (q : Fin (d.numStates + 1)) (u : List (Fin d.alphaSize)),
      (u.map Fin.val).foldl (fun s a => d.stepVal s a) q.val = (d.toDFA.evalFrom q u).val := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih =>
      have hstep : d.stepVal q.val a.val = (d.toDFA.step q a).val :=
        (congrArg Fin.val (d.toDFA_step q a)).symm
      simp only [List.map_cons, List.foldl_cons, DFA.evalFrom_cons, hstep]
      exact ih (d.toDFA.step q a)
  have h1 : dfaEvalUnary d (w.map Fin.val) = (d.toDFA.eval w).val := by
    have hst : d.start % (d.numStates + 1) = d.toDFA.start.val := by simp [DFAInstance.toDFA_start]
    rw [dfaEvalUnary, hst, hev d.toDFA.start w]; rfl
  rw [dfaAcceptsUnary, h1, ← d.mem_toDFA_accept, ← DFA.mem_accepts, ← d.mem_language_iff]

/-- `dfaAcceptsUnary` is polynomial-time on unary-encoded words. -/
private theorem computableInPolyTime_dfaAcceptsUnary :
    ComputableInPolyTime (fun p : DFAInstance × List ℕ => dfaAcceptsUnary p.1 p.2)
      (encPair encDFA (encList encUnary)) encBool := by
  unfold dfaAcceptsUnary
  have hQ1 : ComputableInPolyTime (fun p : DFAInstance × List ℕ => p.1.numStates + 1)
      (encPair encDFA (encList encUnary)) encUnary :=
    unary_add' (computableInPolyTime_dfa_numStates.comp (fst _ _)) (const 1)
  have hmod : ComputableInPolyTime
      (fun p : DFAInstance × List ℕ => p.1.start % (p.1.numStates + 1))
      (encPair encDFA (encList encUnary)) encNat :=
    binary_mod.comp (pairEnc (computableInPolyTime_dfa_start.comp (fst _ _))
      (unary_to_binary.comp hQ1))
  have hinit : ComputableInPolyTime
      (fun p : DFAInstance × List ℕ => p.1.start % (p.1.numStates + 1))
      (encPair encDFA (encList encUnary)) encUnary :=
    (binary_min_unary' hQ1 hmod).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)))).symm
  have hstep : ComputableInPolyTime
      (fun x : (DFAInstance × ℕ) × ℕ => x.1.1.stepVal x.1.2 x.2)
      (encPair (encPair encDFA encUnary) encUnary) encUnary :=
    (binary_min_unary'
      (unary_add' (computableInPolyTime_dfa_numStates.comp (fst _ _).fst') (const 1))
      computableInPolyTime_dfa_stepVal).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_eq_right (Nat.le_of_lt (x.1.1.stepVal_lt _ _))).symm
  have heval : ComputableInPolyTime (fun p : DFAInstance × List ℕ => dfaEvalUnary p.1 p.2)
      (encPair encDFA (encList encUnary)) encUnary := by
    unfold dfaEvalUnary
    refine foldlWith_of_bounded_growth (fst _ _) (snd _ _) hinit hstep
      (growth := fun p => p.1.numStates + 1) hQ1.polyBounded ?_
    intro p q a _
    simp only [encUnary_apply, List.length_replicate]
    exact Nat.le_trans (Nat.le_of_lt (p.1.stepVal_lt _ _)) (Nat.le_add_left _ _)
  exact bitsGetDWithInput (computableInPolyTime_dfa_accept.comp (fst _ _)) heval false

/-- `DFAPangramCover ∈ coNP encDFA` (`main.tex:295-297`). -/
theorem dfaPangramCover_mem_coNP :
    DFAPangramCover ∈ coNP encDFA := by
  change DFAPangramCoverᶜ ∈ NP encDFA
  let check : DFAInstance × List ℕ → Bool := fun p =>
    isPangramRaw p.1.alphaSize p.2 && !dfaAcceptsUnary p.1 p.2
  have hcheck : ComputableInPolyTime check (encPair encDFA (encList encUnary)) encBool :=
    bool_and'
      (computableInPolyTime_isPangramRaw.comp
        ((computableInPolyTime_dfa_alphaSize.comp (fst _ _)).prod (snd _ _)))
      (bool_not.comp computableInPolyTime_dfaAcceptsUnary)
  let p : Polynomial ℕ := 2 * (Polynomial.X + 1) ^ 3 + (Polynomial.X + 1) ^ 2
  refine mem_NP_of_check (p := p) (Decoder.list Decoder.unary) hcheck ?_ ?_
  · intro d w h
    simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨w', rfl, hw'P⟩ := isPangramRaw_eq_true_iff.mp h.1
    intro hcov
    have hacc : dfaAcceptsUnary d (w'.map Fin.val) = true :=
      (dfaAcceptsUnary_eq_true_iff d w').mpr ((mem_dfaPangramCover_iff.mp hcov) hw'P)
    rw [h.2] at hacc
    cases hacc
  · intro d hnot
    rw [Set.mem_compl_iff, mem_dfaPangramCover_iff, Set.not_subset] at hnot
    obtain ⟨w', hw'P, hw'N, hlen⟩ := exists_short_rejected_pangram d hnot
    refine ⟨w'.map Fin.val, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨isPangramRaw_eq_true_iff.mpr ⟨w', rfl, hw'P⟩, ?_⟩
      cases hb : dfaAcceptsUnary d (w'.map Fin.val) with
      | false => rfl
      | true => exact absurd ((dfaAcceptsUnary_eq_true_iff d w').mp hb) hw'N
    · have hbound : ∀ x ∈ w'.map Fin.val, (encUnary x).length ≤ d.alphaSize := by
        intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        simp only [encUnary_apply, List.length_replicate]
        exact Nat.le_of_lt c.isLt
      have hle1 := encList_unary_length_le (w'.map Fin.val) hbound
      rw [List.length_map] at hle1
      have ha : d.alphaSize ≤ (encDFA d).length := d.alphaSize_le_encDFA
      have hq : d.numStates ≤ (encDFA d).length := d.numStates_le_encDFA
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      have hprod : w'.length ≤ ((encDFA d).length + 1) ^ 2 := by
        calc w'.length ≤ (d.alphaSize + 1) * (d.numStates + 1) := hlen
          _ ≤ ((encDFA d).length + 1) * ((encDFA d).length + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = ((encDFA d).length + 1) ^ 2 := by ring
      calc (encList encUnary (w'.map Fin.val)).length
          ≤ w'.length * (2 * d.alphaSize + 1) := hle1
        _ ≤ ((encDFA d).length + 1) ^ 2 * (2 * ((encDFA d).length + 1) + 1) :=
            Nat.mul_le_mul hprod (by omega)
        _ = 2 * ((encDFA d).length + 1) ^ 3 + ((encDFA d).length + 1) ^ 2 := by ring

/-- **Theorem 4.2 (`CofinDFA` part, `main.tex:287-298`)**: the pangram-cover problem
`L(d) ⊇ P_Σ` for `CofinDFA` is `coNP`-complete. -/
theorem cofinDFAPangramCover_coNPComplete :
    coNPComplete encCofinDFA CofinDFAPangramCover := by
  have hmem : CofinDFAPangramCover ∈ coNP encCofinDFA :=
    polyTimeReducible_mem_coNP
      ⟨Subtype.val, computableInPolyTime_cofinDFA_val, fun _ => mem_cofinDFAPangramCover_iff⟩
      dfaPangramCover_mem_coNP
  have hhard : coNPHard encCofinDFA CofinDFAPangramCover :=
    finDFAPangram_npHard.compl.trans
      ⟨finToCofinComplement,
        computableInPolyTime_cofinDFA_mk
          (computableInPolyTime_dfa_complement.comp computableInPolyTime_finDFA_val)
          (fun d => (finToCofinComplement d).property),
        fun d => by
          rw [Set.mem_compl_iff, mem_finDFAPangram_iff, mem_cofinDFAPangramCover_iff]
          exact (dfa_complement_mem_pangramCover_iff d.val).symm⟩
  exact ⟨hmem, hhard⟩

/-- **Theorem 4.2 (`DFA` part, `main.tex:287-298`)**: the pangram-cover problem
`L(d) ⊇ P_Σ` for `DFA` is `coNP`-complete. -/
theorem dfaPangramCover_coNPComplete :
    coNPComplete encDFA DFAPangramCover :=
  ⟨dfaPangramCover_mem_coNP,
    cofinDFAPangramCover_coNPComplete.2.trans
      ⟨Subtype.val, computableInPolyTime_cofinDFA_val, fun _ => mem_cofinDFAPangramCover_iff⟩⟩

/-- Table 1 remark (`main.tex:545`): over a nonempty alphabet, no finite language can cover
all pangrams `P_Σ`. -/
theorem finDFAPangramCover_empty_of_pos (d : FinDFA) (hpos : 0 < d.val.alphaSize) :
    ¬ (pangramLanguage (Fin d.val.alphaSize) ⊆ d.val.language) := by
  intro hsub
  have : Nonempty (Fin d.val.alphaSize) := ⟨⟨0, hpos⟩⟩
  exact infinite_pangramLanguage (Fin d.val.alphaSize) (d.property.subset hsub)

end Papers.arxiv_1512_08168
