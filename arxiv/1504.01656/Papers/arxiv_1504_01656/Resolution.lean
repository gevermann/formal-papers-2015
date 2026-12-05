module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Lauria, Jakob Nordström, "Tight
   Size-Degree Bounds for Sums-of-Squares Proofs", arXiv:1504.01656,
   https://arxiv.org/abs/1504.01656. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Papers.arxiv_1504_01656.SosProof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolution with Weakening, SOS Simulation, and Brute-Force Refutations

This module formalizes resolution with weakening, weakening elimination, proof weakening
(Fact 2.5, `fact:proofweakening`), the sums-of-squares simulation of resolution (Lemma 2.6,
`lmm:simulation`), and the brute-force resolution refutation subroutine (Lemma 2.7,
`lmm:bruteforce`) from Section 2 (`sec:preliminaries`) of Massimo Lauria and Jakob Nordström,
*Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`).

## Main definitions

* `Papers.arxiv_1504_01656.ResProof`, `ResRefutableInSizeWidth`: propositional resolution with
  weakening, bridged to `Cslib.Logic.PL.CNF.IsProof`.
* `Papers.arxiv_1504_01656.BruteforceVar`, `bruteforceFormula`: the formula family of Lemma 2.7
  (`lmm:bruteforce`).

## Main results

* `Papers.arxiv_1504_01656.ResProof.toCslibProof`: weakening elimination preserving width and
  size.
* `Papers.arxiv_1504_01656.resolution_proof_weakening` (Fact 2.5, `fact:proofweakening`).
* `Papers.arxiv_1504_01656.sos_simulation_of_resolution` (Lemma 2.6, `lmm:simulation`).
* `Papers.arxiv_1504_01656.bruteforce_resolution_refutation` and
  `bruteforce_resolution_refutation_ge_two` (Lemma 2.7, `lmm:bruteforce`), together with edge-case
  counterexamples `bruteforce_width_counterexample_k1` and
  `bruteforce_size_counterexample_ones`.
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

/-! ### Resolution with Weakening, Elimination, and Fact 2.5 -/

/-- Propositional resolution with weakening (Section 2, lines 3838-3870), listed from last line
to first line matching `Cslib.Logic.PL.CNF.IsProof`. -/
inductive ResProof {V : Type*} [DecidableEq V] (φ : CNF V) : List (Clause V) → Prop
  /-- The empty proof. -/
  | nil : ResProof φ []
  /-- An axiom clause `c ∈ φ`. -/
  | mem {ls : List (Clause V)} {c : Clause V} (h : ResProof φ ls) (hc : c ∈ φ) :
      ResProof φ (c :: ls)
  /-- Weakening: deriving a superclause `c` from an earlier clause `c' ∈ ls`. -/
  | weaken {ls : List (Clause V)} {c' c : Clause V} (h : ResProof φ ls) (hc' : c' ∈ ls)
      (hsub : ∀ l ∈ c', l ∈ c) : ResProof φ (c :: ls)
  /-- Resolution on variable `v` appearing positively in `c₁` and negatively in `c₂`. -/
  | resolvent {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V) (h : ResProof φ ls)
      (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      ResProof φ (c₁.resolvent c₂ v :: ls)

/-- `φ` has a resolution refutation (with weakening) of size at most `s` and width at most `w`. -/
@[expose] def ResRefutableInSizeWidth {V : Type*} [DecidableEq V]
    (φ : CNF V) (s w : ℕ) : Prop :=
  ∃ ls, ResProof φ ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧ ∀ c ∈ ls, c.width ≤ w

namespace ResProof

variable {V W : Type*} [DecidableEq V] {φ ψ : CNF V} {ls ls' : List (Clause V)}

theorem ofCslibProof (h : φ.IsProof ls) : ResProof φ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem hc
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih => exact ih.resolvent v h₁ h₂ hv₁ hv₂

theorem append (h : ResProof φ ls) (h' : ResProof φ ls') : ResProof φ (ls ++ ls') := by
  induction h with
  | nil => exact h'
  | mem _ hc ih => exact ih.mem hc
  | weaken _ hc' hsub ih => exact ih.weaken (List.mem_append_left ls' hc') hsub
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    exact ih.resolvent v (List.mem_append_left ls' h₁) (List.mem_append_left ls' h₂) hv₁ hv₂

theorem flatMap {α : Type*} {L : List α} {f : α → List (Clause V)}
    (h : ∀ a ∈ L, ResProof φ (f a)) : ResProof φ (L.flatMap f) := by
  induction L with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

theorem mono (h : ResProof φ ls) (hsub : ∀ c ∈ φ, c ∈ ψ) : ResProof ψ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem (hsub _ hc)
  | weaken _ hc' hsub' ih => exact ih.weaken hc' hsub'
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih => exact ih.resolvent v h₁ h₂ hv₁ hv₂

theorem filter_of_mem (h : ResProof φ ls) {p : Clause V → Bool}
    (hp : ∀ c ∈ ls, p c = true) : ResProof (φ.filter p) ls := by
  induction h with
  | nil => exact .nil
  | @mem ks c _ hc ih =>
    exact (ih fun d hd ↦ hp d (List.mem_cons_of_mem c hd)).mem
      (List.mem_filter.2 ⟨hc, hp c List.mem_cons_self⟩)
  | @weaken ks c' c _ hc' hsub ih =>
    exact (ih fun d hd ↦ hp d (List.mem_cons_of_mem c hd)).weaken hc' hsub
  | @resolvent ks c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    exact (ih fun d hd ↦ hp d (List.mem_cons_of_mem _ hd)).resolvent v h₁ h₂ hv₁ hv₂

theorem eval_eq_true (h : ResProof φ ls) {σ : V → Bool} (hσ : φ.eval σ = true)
    {c : Clause V} (hc : c ∈ ls) : c.eval σ = true := by
  induction h generalizing c with
  | nil => simp at hc
  | mem _ hc' ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact (CNF.eval_eq_true_iff σ φ).1 hσ _ hc'
    · exact ih hc
  | weaken _ hc' hsub ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).1 (ih hc')
      exact (Clause.eval_eq_true_iff σ _).2 ⟨l, hsub l hl, hσl⟩
    · exact ih hc
  | resolvent v _ h₁ h₂ _ _ ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Clause.eval_resolvent v (ih h₁) (ih h₂)
    · exact ih hc

theorem relabel [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (h : ResProof φ ls) : ResProof (φ.relabel f) (ls.map (Clause.relabel f)) := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem (List.mem_map_of_mem hc)
  | weaken _ hc' hsub ih =>
    refine ih.weaken (List.mem_map_of_mem hc') fun l hl ↦ ?_
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact List.mem_map_of_mem (hsub l' hl')
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    rw [List.map_cons, Clause.relabel_resolvent hf]
    exact ih.resolvent (f v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (List.mem_map.2 ⟨(v, true), hv₁, rfl⟩) (List.mem_map.2 ⟨(v, false), hv₂, rfl⟩)

/-- **Weakening elimination**: every `ResProof` can be transformed into a weakening-free
`Cslib.Logic.PL.CNF.IsProof` whose lines are subclauses of the original lines, with at most the
same length and width. In particular, every refutation yields a `Cslib.Logic.PL.CNF.IsProof`
refutation of at most the same size and width. -/
theorem toCslibProof (h : ResProof φ ls) :
    ∃ ls', φ.IsProof ls' ∧ ls'.length ≤ ls.length ∧
      (∀ c ∈ ls, ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c) ∧
      ∀ c' ∈ ls', ∃ c ∈ ls, ∀ l ∈ c', l ∈ c := by
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, by simp, by simp⟩
  | @mem ls c _ hc ih =>
    obtain ⟨ls', h', hlen, hup, hdown⟩ := ih
    refine ⟨c :: ls', h'.mem hc, by simp [hlen], ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨d, List.mem_cons_self, fun _ hl ↦ hl⟩
      · obtain ⟨d', hd', hsub⟩ := hup d hd
        exact ⟨d', List.mem_cons_of_mem c hd', hsub⟩
    · intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact ⟨d', List.mem_cons_self, fun _ hl ↦ hl⟩
      · obtain ⟨d, hd, hsub⟩ := hdown d' hd'
        exact ⟨d, List.mem_cons_of_mem c hd, hsub⟩
  | @weaken ls c' c _ hc' hsub ih =>
    obtain ⟨ls', h', hlen, hup, hdown⟩ := ih
    obtain ⟨d', hd', hd'sub⟩ := hup c' hc'
    refine ⟨ls', h', hlen.trans (Nat.le_succ _), ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨d', hd', fun l hl ↦ hsub l (hd'sub l hl)⟩
      · exact hup e he
    · intro e' he'
      obtain ⟨e, he, hsube⟩ := hdown e' he'
      exact ⟨e, List.mem_cons_of_mem c he, hsube⟩
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨ls', h', hlen, hup, hdown⟩ := ih
    obtain ⟨d₁, hd₁, hsub₁⟩ := hup c₁ h₁
    obtain ⟨d₂, hd₂, hsub₂⟩ := hup c₂ h₂
    by_cases hv₁' : (v, true) ∈ d₁
    · by_cases hv₂' : (v, false) ∈ d₂
      · refine ⟨d₁.resolvent d₂ v :: ls', h'.resolvent v hd₁ hd₂ hv₁' hv₂',
            by simp [hlen], ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact ⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂⟩
          · obtain ⟨e', he', hsube⟩ := hup e he
            exact ⟨e', List.mem_cons_of_mem _ he', hsube⟩
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂⟩
          · obtain ⟨e, he, hsube⟩ := hdown e' he'
            exact ⟨e, List.mem_cons_of_mem _ he, hsube⟩
      · refine ⟨ls', h', hlen.trans (Nat.le_succ _), ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact ⟨d₂, hd₂, Clause.subset_resolvent_right hsub₂ hv₂'⟩
          · exact hup e he
        · intro e' he'
          obtain ⟨e, he, hsube⟩ := hdown e' he'
          exact ⟨e, List.mem_cons_of_mem _ he, hsube⟩
    · refine ⟨ls', h', hlen.trans (Nat.le_succ _), ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨d₁, hd₁, Clause.subset_resolvent_left hsub₁ hv₁'⟩
        · exact hup e he
      · intro e' he'
        obtain ⟨e, he, hsube⟩ := hdown e' he'
        exact ⟨e, List.mem_cons_of_mem _ he, hsube⟩

end ResProof

theorem ResRefutableInSizeWidth.toCslib {V : Type*} [DecidableEq V] {φ : CNF V} {s w : ℕ}
    (h : ResRefutableInSizeWidth φ s w) :
    ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧ ∀ c ∈ ls, c.width ≤ w := by
  obtain ⟨ls, hproof, hnil, hlen, hw⟩ := h
  obtain ⟨ls', h', hlen', hup, hdown⟩ := hproof.toCslibProof
  obtain ⟨c', hc', hsub⟩ := hup [] hnil
  have hc'nil : c' = [] := by
    cases c' with
    | nil => rfl
    | cons l _ => exact absurd (hsub l List.mem_cons_self) (by simp)
  subst hc'nil
  refine ⟨ls', h', hc', hlen'.trans hlen, fun c hc ↦ ?_⟩
  obtain ⟨d, hd, hcd⟩ := hdown c hc
  exact (Clause.width_le_width hcd).trans (hw d hd)

/-- **Fact 2.5 (`fact:proofweakening`)**: Given a partial assignment `ρ` fixing a finite set `dom`
of `ℓ` variables and the unique clause `A` of width `ℓ` falsified by `ρ`, if resolution derives
`C` from `φ.restrictBy ρ` in size `S` and width `w`, then resolution derives `A ++ C` from `φ`
in size at most `S + 1` and width at most `w + ℓ`. -/
theorem resolution_proof_weakening {V : Type*} [DecidableEq V] {φ : CNF V}
    {ρ : V → Option Bool} {dom : Finset V} {A C : Clause V} {S w : ℕ}
    (hA : ∀ l : Literal V, l ∈ A ↔ ∃ b, ρ l.1 = some b ∧ l.2 = !b)
    (hAwidth : A.width ≤ dom.card)
    {ls' : List (Clause V)} (hproof : ResProof (φ.restrictBy ρ) ls')
    (hC : C ∈ ls') (hS : ls'.length ≤ S) (hw : ∀ c ∈ ls', c.width ≤ w) :
    ∃ ls, ResProof φ ls ∧ (A ++ C) ∈ ls ∧ ls.length ≤ S + 1 ∧
      ∀ c ∈ ls, c.width ≤ w + dom.card := by
  have hlift : ∀ {ks : List (Clause V)}, ResProof (φ.restrictBy ρ) ks →
      ∃ ls, ResProof φ ls ∧ ls.length = ks.length ∧
        (∀ c' ∈ ks, ∃ c ∈ ls, (∀ l ∈ c', l ∈ c) ∧ ∀ l ∈ c, l ∈ c' ∨ l ∈ A) ∧
        ∀ c ∈ ls, ∃ c' ∈ ks, ∀ l ∈ c, l ∈ c' ∨ l ∈ A := by
    intro ks hk
    induction hk with
    | nil => exact ⟨[], .nil, rfl, by simp, by simp⟩
    | @mem ks c' _ hc' ih =>
      obtain ⟨ls, h, hlen, hup, hdown⟩ := ih
      obtain ⟨d, hd, hnsat, rfl⟩ := CNF.mem_restrictBy.1 hc'
      have hsub : ∀ l ∈ d.filter (fun l ↦ decide (ρ l.1 = none)), l ∈ d :=
        fun l hl ↦ (List.mem_filter.1 hl).1
      have hsup : ∀ l ∈ d, l ∈ d.filter (fun l ↦ decide (ρ l.1 = none)) ∨ l ∈ A := by
        intro l hl
        cases hρ : ρ l.1 with
        | none => exact Or.inl (List.mem_filter.2 ⟨hl, by simp [hρ]⟩)
        | some b =>
          have hne : b ≠ l.2 := fun heq ↦ hnsat l hl (heq ▸ hρ)
          have hlb : l.2 = !b := by cases b <;> cases h2 : l.2 <;> simp_all
          exact Or.inr ((hA l).2 ⟨b, hρ, hlb⟩)
      refine ⟨d :: ls, h.mem hd, by simp [hlen], ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨d, List.mem_cons_self, hsub, hsup⟩
        · obtain ⟨e', he', hs1, hs2⟩ := hup e he
          exact ⟨e', List.mem_cons_of_mem d he', hs1, hs2⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, List.mem_cons_self, hsup⟩
        · obtain ⟨e', he', hs⟩ := hdown e he
          exact ⟨e', List.mem_cons_of_mem _ he', hs⟩
    | @weaken ks c₁' c₂' _ hc₁' hsub ih =>
      obtain ⟨ls, h, hlen, hup, hdown⟩ := ih
      obtain ⟨d₁, hd₁, _, hd₁sup⟩ := hup c₁' hc₁'
      refine ⟨(A ++ c₂') :: ls, h.weaken hd₁ (fun l hl ↦ by
        rcases hd₁sup l hl with h1 | h2
        · exact List.mem_append_right A (hsub l h1)
        · exact List.mem_append_left c₂' h2), by simp [hlen], ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨A ++ e, List.mem_cons_self, fun l hl ↦ List.mem_append_right A hl,
            fun l hl ↦ (List.mem_append.1 hl).symm⟩
        · obtain ⟨e', he', hs1, hs2⟩ := hup e he
          exact ⟨e', List.mem_cons_of_mem _ he', hs1, hs2⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨c₂', List.mem_cons_self, fun l hl ↦ (List.mem_append.1 hl).symm⟩
        · obtain ⟨e', he', hs⟩ := hdown e he
          exact ⟨e', List.mem_cons_of_mem c₂' he', hs⟩
    | @resolvent ks c₁' c₂' v _ h₁ h₂ hv₁ hv₂ ih =>
      obtain ⟨ls, h, hlen, hup, hdown⟩ := ih
      obtain ⟨d₁, hd₁, hsub₁, hsup₁⟩ := hup c₁' h₁
      obtain ⟨d₂, hd₂, hsub₂, hsup₂⟩ := hup c₂' h₂
      have hsup : ∀ l ∈ d₁.resolvent d₂ v, l ∈ c₁'.resolvent c₂' v ∨ l ∈ A := by
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
        · rcases hsup₁ l hl1 with h' | hA'
          · exact Or.inl (Clause.mem_resolvent.2 (Or.inl ⟨h', hne1⟩))
          · exact Or.inr hA'
        · rcases hsup₂ l hl2 with h' | hA'
          · exact Or.inl (Clause.mem_resolvent.2 (Or.inr ⟨h', hne2⟩))
          · exact Or.inr hA'
      refine ⟨d₁.resolvent d₂ v :: ls, h.resolvent v hd₁ hd₂ (hsub₁ _ hv₁) (hsub₂ _ hv₂),
          by simp [hlen], ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂, hsup⟩
        · obtain ⟨e', he', hs1, hs2⟩ := hup e he
          exact ⟨e', List.mem_cons_of_mem _ he', hs1, hs2⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, List.mem_cons_self, hsup⟩
        · obtain ⟨e', he', hs⟩ := hdown e he
          exact ⟨e', List.mem_cons_of_mem _ he', hs⟩
  obtain ⟨ls, hls, hlen, hup, hdown⟩ := hlift hproof
  obtain ⟨d, hd, _, hdsup⟩ := hup C hC
  have hsubAC : ∀ l ∈ d, l ∈ A ++ C := fun l hl ↦ (hdsup l hl).elim
    (List.mem_append_right A) (List.mem_append_left C)
  have hwidth_union : ∀ c c' : Clause V, (∀ l ∈ c, l ∈ c' ∨ l ∈ A) →
      c.width ≤ c'.width + dom.card := fun c c' hsub ↦ by
    have hcard : c.toFinset ⊆ c'.toFinset ∪ A.toFinset := fun l hl ↦ by
      rcases hsub l (List.mem_toFinset.1 hl) with h1 | h2
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 h1)
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 h2)
    calc c.width ≤ (c'.toFinset ∪ A.toFinset).card := Finset.card_le_card hcard
      _ ≤ c'.toFinset.card + A.toFinset.card := Finset.card_union_le _ _
      _ ≤ c'.width + dom.card := Nat.add_le_add_left hAwidth _
  refine ⟨(A ++ C) :: ls, hls.weaken hd hsubAC, List.mem_cons_self, by simp [hlen]; omega, ?_⟩
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact (hwidth_union (A ++ C) C fun l hl ↦ (List.mem_append.1 hl).symm).trans
      (Nat.add_le_add_right (hw C hC) _)
  · obtain ⟨c', hc', hsub'⟩ := hdown c hc
    exact (hwidth_union c c' hsub').trans (Nat.add_le_add_right (hw c' hc') _)

/-! ### Lemma 2.6: SOS Simulation of Resolution (`lmm:simulation`) -/

private theorem clauseFalsifyPoly_sub_cons {V : Type*} [DecidableEq V]
    (l : Literal V) (c : Clause V) :
    ∃ L : List (SosSummand V),
      L.length ≤ 1 ∧
      (∀ s ∈ L, s.weight = 1 ∧ s.q = 1 ∧ s.ineq = none ∧ s.boxDom.card ≤ c.width + 1) ∧
      (L.map SosSummand.toPoly).sum = clauseFalsifyPoly c - clauseFalsifyPoly (l :: c) := by
  classical
  by_cases hc : clauseIsTaut c
  · have hlc : clauseIsTaut (l :: c) := by
      obtain ⟨v, ht, hf⟩ := hc
      exact ⟨v, List.mem_cons_of_mem l ht, List.mem_cons_of_mem l hf⟩
    refine ⟨[], by simp, by simp, ?_⟩
    simp [clauseFalsifyPoly_of_isTaut hc, clauseFalsifyPoly_of_isTaut hlc]
  · by_cases hmem : l ∈ c
    · have heq : clauseFalsifyPoly c = clauseFalsifyPoly (l :: c) := by
        apply ext_eval_of_arbitrary
        intro α
        rw [eval_clauseFalsifyPoly, eval_clauseFalsifyPoly]
        have heval : Clause.eval α (l :: c) = c.eval α := by
          rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
          constructor
          · rintro ⟨x, hx, hα⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨x, hmem, hα⟩
            · exact ⟨x, hx, hα⟩
          · rintro ⟨x, hx, hα⟩
            exact ⟨x, List.mem_cons_of_mem l hx, hα⟩
        rw [heval]
      refine ⟨[], by simp, by simp, by rw [heq, sub_self]; simp⟩
    · by_cases hneg : (l.1, !l.2) ∈ c
      · have hlc : clauseIsTaut (l :: c) := by
          rcases l with ⟨v, _ | _⟩
          · exact ⟨v, List.mem_cons_of_mem _ hneg, List.mem_cons_self⟩
          · exact ⟨v, List.mem_cons_self, List.mem_cons_of_mem _ hneg⟩
        refine ⟨[⟨1, 1, clauseVars c, clauseFalsifyAssign c, none⟩], by simp, ?_, ?_⟩
        · simp only [List.mem_singleton, forall_eq, true_and]
          exact (card_clauseVars_le_width c).trans (Nat.le_succ _)
        · simp only [List.map_singleton, List.sum_singleton, SosSummand.toPoly_mk, one_pow,
            one_mul, Option.getD_none, mul_one, one_smul, clauseFalsifyPoly_of_not_isTaut hc,
            clauseFalsifyPoly_of_isTaut hlc, sub_zero]
      · have hlc : ¬ clauseIsTaut (l :: c) := by
          rintro ⟨v, ht, hf⟩
          rcases List.mem_cons.1 ht with h1 | h1 <;> rcases List.mem_cons.1 hf with h2 | h2
          · exact Bool.noConfusion (congrArg Prod.snd (h1.trans h2.symm))
          · exact hneg (by rcases l with ⟨u, b⟩; cases h1; exact h2)
          · exact hneg (by rcases l with ⟨u, b⟩; cases h2; exact h1)
          · exact hc ⟨v, h1, h2⟩
        let s : Finset V := insert l.1 (clauseVars c)
        let β : V → Bool := fun v ↦ if v = l.1 then l.2 else clauseFalsifyAssign c v
        refine ⟨[⟨1, 1, s, β, none⟩], by simp, ?_, ?_⟩
        · simp only [List.mem_singleton, forall_eq, true_and]
          exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (card_clauseVars_le_width c) 1)
        · simp only [List.map_singleton, List.sum_singleton, SosSummand.toPoly_mk, one_pow,
            one_mul, Option.getD_none, mul_one, one_smul]
          apply ext_eval_of_arbitrary
          intro α
          rw [map_sub, eval_clauseFalsifyPoly, eval_clauseFalsifyPoly, eval_indicator]
          have hnotv : l.1 ∉ clauseVars c := by
            intro hv
            obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.1 hv
            have hm := List.mem_toFinset.1 hub
            rcases l with ⟨u', b'⟩
            dsimp only at *
            cases b <;> cases b'
            · exact hmem hm
            · exact hneg hm
            · exact hneg hm
            · exact hmem hm
          have hiff : (∀ v ∈ s, α v = β v) ↔ c.eval α = false ∧ α l.1 = l.2 := by
            constructor
            · intro hall
              have hl : α l.1 = l.2 := by
                have := hall l.1 (Finset.mem_insert_self l.1 _)
                simpa [β] using this
              refine ⟨?_, hl⟩
              by_contra hne
              have ht : c.eval α = true := by cases h : c.eval α <;> simp_all
              obtain ⟨⟨v, b⟩, hvc, hαv⟩ := (Clause.eval_eq_true_iff α c).1 ht
              have hvs : v ∈ clauseVars c :=
                Finset.mem_image.2 ⟨(v, b), List.mem_toFinset.2 hvc, rfl⟩
              have hvne : v ≠ l.1 := fun heq ↦ hnotv (heq ▸ hvs)
              have hval := hall v (Finset.mem_insert_of_mem hvs)
              simp only [β, hvne, ↓reduceIte, clauseFalsifyAssign_eq_decide] at hval
              cases b with
              | true =>
                have hnf : (v, false) ∉ c := fun hf ↦ hc ⟨v, hvc, hf⟩
                simp [hnf, hαv] at hval
              | false =>
                simp [hvc, hαv] at hval
            · rintro ⟨hcf, hαl⟩ v hv
              rcases Finset.mem_insert.1 hv with rfl | hvc
              · simp [β, hαl]
              · have hvne : v ≠ l.1 := fun heq ↦ hnotv (heq ▸ hvc)
                simp only [β, hvne, ↓reduceIte, clauseFalsifyAssign_eq_decide]
                obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.1 hvc
                have hm := List.mem_toFinset.1 hub
                have hne : α u ≠ b := fun heq ↦ by
                  have ht : c.eval α = true :=
                    (Clause.eval_eq_true_iff α c).2 ⟨(u, b), hm, heq⟩
                  rw [ht] at hcf; exact Bool.noConfusion hcf
                cases b with
                | true =>
                  have hnf : (u, false) ∉ c := fun hf ↦ hc ⟨u, hm, hf⟩
                  cases hu : α u <;> simp_all
                | false =>
                  cases hu : α u <;> simp_all
          rw [Clause.eval_cons, Literal.eval]
          cases hce : c.eval α <;> cases hαl : (α l.1 == l.2)
          · have hneq : α l.1 ≠ l.2 := by simpa using hαl
            have hnot : ¬ ∀ v ∈ s, α v = β v := fun hall ↦ hneq (hiff.1 hall).2
            simp [hnot]
          · have heq : α l.1 = l.2 := by simpa using hαl
            have hyes : ∀ v ∈ s, α v = β v := hiff.2 ⟨hce, heq⟩
            simpa using hyes
          · have hnot : ¬ ∀ v ∈ s, α v = β v := fun hall ↦ by
              have := (hiff.1 hall).1; rw [hce] at this; exact Bool.noConfusion this
            simp [hnot]
          · have hnot : ¬ ∀ v ∈ s, α v = β v := fun hall ↦ by
              have := (hiff.1 hall).1; rw [hce] at this; exact Bool.noConfusion this
            simp [hnot]

private theorem clauseFalsifyPoly_sub_of_subset {V : Type*} [DecidableEq V]
    {c₁ c₂ : Clause V} (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    ∃ L : List (SosSummand V),
      L.length ≤ c₂.width ∧
      (∀ s ∈ L, s.weight = 1 ∧ s.q = 1 ∧ s.ineq = none ∧ s.boxDom.card ≤ c₂.width) ∧
      (L.map SosSummand.toPoly).sum = clauseFalsifyPoly c₁ - clauseFalsifyPoly c₂ := by
  let extra : List (Literal V) := (c₂.toFinset \ c₁.toFinset).toList
  have hextra_len : extra.length ≤ c₂.width := by
    calc extra.length = (c₂.toFinset \ c₁.toFinset).card := Finset.length_toList _
      _ ≤ c₂.toFinset.card := Finset.card_le_card Finset.sdiff_subset
  have hgen : ∀ (es : List (Literal V)) (base : Clause V),
      (∀ l ∈ es, l ∈ c₂) → (∀ l ∈ base, l ∈ c₂) →
      ∃ L : List (SosSummand V),
        L.length ≤ es.length ∧
        (∀ s ∈ L, s.weight = 1 ∧ s.q = 1 ∧ s.ineq = none ∧ s.boxDom.card ≤ c₂.width) ∧
        (L.map SosSummand.toPoly).sum =
          clauseFalsifyPoly base - clauseFalsifyPoly (es ++ base) := by
    intro es
    induction es with
    | nil => intro base _ _; exact ⟨[], by simp, by simp, by simp⟩
    | cons l es ih =>
      intro base hes hbase
      obtain ⟨L₁, hL₁len, hL₁, hL₁eq⟩ := ih base
        (fun x hx ↦ hes x (List.mem_cons_of_mem l hx)) hbase
      have hl_mem : l ∈ c₂ := hes l List.mem_cons_self
      have hsub_es : ∀ x ∈ es ++ base, x ∈ c₂ := fun x hx ↦
        (List.mem_append.1 hx).elim (fun h ↦ hes x (List.mem_cons_of_mem l h)) (hbase x)
      by_cases hlin : l ∈ es ++ base
      · have heq : clauseFalsifyPoly (es ++ base) = clauseFalsifyPoly (l :: (es ++ base)) := by
          apply ext_eval_of_arbitrary; intro α
          rw [eval_clauseFalsifyPoly, eval_clauseFalsifyPoly]
          have : Clause.eval α (l :: (es ++ base)) = Clause.eval α (es ++ base) := by
            rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
            exact ⟨fun ⟨x, hx, hα⟩ ↦ (List.mem_cons.1 hx).elim (fun h ↦ ⟨l, hlin, h ▸ hα⟩)
              (fun h ↦ ⟨x, h, hα⟩), fun ⟨x, hx, hα⟩ ↦ ⟨x, List.mem_cons_of_mem l hx, hα⟩⟩
          rw [this]
        exact ⟨L₁, hL₁len.trans (Nat.le_succ _), hL₁, by rw [List.cons_append, ← heq, hL₁eq]⟩
      · obtain ⟨L₂, hL₂len, hL₂, hL₂eq⟩ := clauseFalsifyPoly_sub_cons l (es ++ base)
        have hlt : Clause.width (es ++ base) + 1 ≤ c₂.width := by
          have hss : (es ++ base).toFinset ⊂ c₂.toFinset := by
            rw [Finset.ssubset_iff_of_subset fun x hx ↦
              List.mem_toFinset.2 (hsub_es x (List.mem_toFinset.1 hx))]
            exact ⟨l, List.mem_toFinset.2 hl_mem, fun h ↦ hlin (List.mem_toFinset.1 h)⟩
          exact Finset.card_lt_card hss
        refine ⟨L₁ ++ L₂, by simp; omega, ?_, ?_⟩
        · intro s hs
          rcases List.mem_append.1 hs with h1 | h2
          · exact hL₁ s h1
          · obtain ⟨hw, hq, hi, hbd⟩ := hL₂ s h2
            exact ⟨hw, hq, hi, hbd.trans hlt⟩
        · rw [List.map_append, List.sum_append, hL₁eq, hL₂eq, List.cons_append]
          ring
  obtain ⟨L, hLlen, hL, hLeq⟩ := hgen extra c₁
    (fun l hl ↦ List.mem_toFinset.1 (Finset.mem_sdiff.1 (Finset.mem_toList.1 hl)).1) hsub
  have heq_end : clauseFalsifyPoly (extra ++ c₁) = clauseFalsifyPoly c₂ := by
    apply ext_eval_of_arbitrary; intro α
    rw [eval_clauseFalsifyPoly, eval_clauseFalsifyPoly]
    have : Clause.eval α (extra ++ c₁) = c₂.eval α := by
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
      constructor
      · rintro ⟨x, hx, hα⟩
        rcases List.mem_append.1 hx with h1 | h2
        · exact ⟨x, List.mem_toFinset.1 (Finset.mem_sdiff.1 (Finset.mem_toList.1 h1)).1, hα⟩
        · exact ⟨x, hsub x h2, hα⟩
      · rintro ⟨x, hx, hα⟩
        by_cases hx1 : x ∈ c₁
        · exact ⟨x, List.mem_append_right extra hx1, hα⟩
        · exact ⟨x, List.mem_append_left c₁ (Finset.mem_toList.2
            (Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hx, fun h ↦ hx1 (List.mem_toFinset.1 h)⟩)),
            hα⟩
    rw [this]
  exact ⟨L, hLlen.trans hextra_len, hL, by rw [hLeq, heq_end]⟩

private theorem clauseFalsifyPoly_resolvent_step {V : Type*} [DecidableEq V]
    (v : V) (c₁ c₂ : Clause V) :
    ∃ L : List (SosSummand V),
      L.length ≤ 2 * ((c₁.resolvent c₂ v).width + 1) ∧
      (∀ s ∈ L, s.weight = 1 ∧ s.q = 1 ∧ s.ineq = none ∧
        s.boxDom.card ≤ (c₁.resolvent c₂ v).width + 1) ∧
      (L.map SosSummand.toPoly).sum =
        clauseFalsifyPoly c₁ + clauseFalsifyPoly c₂ - clauseFalsifyPoly (c₁.resolvent c₂ v) := by
  let r := c₁.resolvent c₂ v
  have hsub₁ : ∀ l ∈ c₁, l ∈ (v, true) :: r := fun l hl ↦ by
    by_cases h : l = (v, true)
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Clause.mem_resolvent.2 (Or.inl ⟨hl, h⟩))
  have hsub₂ : ∀ l ∈ c₂, l ∈ (v, false) :: r := fun l hl ↦ by
    by_cases h : l = (v, false)
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Clause.mem_resolvent.2 (Or.inr ⟨hl, h⟩))
  have hw₁ : Clause.width ((v, true) :: r) ≤ r.width + 1 :=
    Clause.width_le_width_add_one fun l hl ↦ (List.mem_cons.1 hl).symm
  have hw₂ : Clause.width ((v, false) :: r) ≤ r.width + 1 :=
    Clause.width_le_width_add_one fun l hl ↦ (List.mem_cons.1 hl).symm
  obtain ⟨L₁, hL₁len, hL₁, hL₁eq⟩ := clauseFalsifyPoly_sub_of_subset hsub₁
  obtain ⟨L₂, hL₂len, hL₂, hL₂eq⟩ := clauseFalsifyPoly_sub_of_subset hsub₂
  have hsplit : clauseFalsifyPoly ((v, true) :: r) + clauseFalsifyPoly ((v, false) :: r) =
      clauseFalsifyPoly r := by
    apply ext_eval_of_arbitrary; intro α
    rw [map_add, eval_clauseFalsifyPoly, eval_clauseFalsifyPoly, eval_clauseFalsifyPoly,
      Clause.eval_cons, Clause.eval_cons, Literal.eval, Literal.eval]
    cases h : r.eval α <;> cases hv : α v <;> simp
  refine ⟨L₁ ++ L₂, by dsimp only [r] at hw₁ hw₂ hL₁len hL₂len; simp; omega, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.1 hs with h1 | h2
    · obtain ⟨hw, hq, hi, hbd⟩ := hL₁ s h1
      exact ⟨hw, hq, hi, hbd.trans hw₁⟩
    · obtain ⟨hw, hq, hi, hbd⟩ := hL₂ s h2
      exact ⟨hw, hq, hi, hbd.trans hw₂⟩
  · rw [List.map_append, List.sum_append, hL₁eq, hL₂eq]
    change _ = clauseFalsifyPoly c₁ + clauseFalsifyPoly c₂ - clauseFalsifyPoly r
    rw [← hsplit]
    abel

private def scaleSummand {V : Type*} (w : ℝ) (s : SosSummand V) : SosSummand V :=
  { s with weight := w * s.weight }

private theorem scaleSummand_toPoly {V : Type*} [DecidableEq V] (w : ℝ) (s : SosSummand V) :
    (scaleSummand w s).toPoly = w • s.toPoly := by
  simp [scaleSummand, SosSummand.toPoly_eq, mul_smul]

/-- **Lemma 2.6 (`lmm:simulation`, SOS simulation of resolution)**: If a CNF formula `φ` has a
resolution refutation of size `S` and width `w`, then the polynomial constraints `{S(C) ≥ 1}`
have an SOS refutation of degree at most `w + 1` and size at most
`(2 * w + 2) * (2 ^ (w + 1) + 1) * S` (which is `O(w · 2^w · S)` for `w ≥ 1`). -/
theorem sos_simulation_of_resolution {V : Type*} [DecidableEq V] {φ : CNF V} {S w : ℕ}
    (h : ResRefutableInSizeWidth φ S w) :
    ∃ r : SosRefutation ∅ (cnfIneqPolys φ),
      r.degree ≤ w + 1 ∧ r.size ≤ (2 * w + 2) * (2 ^ (w + 1) + 1) * S := by
  obtain ⟨ls, hproof, hnil, hlen, hw⟩ := h
  have hmain : ∀ {ks : List (Clause V)}, ResProof φ ks → (∀ c ∈ ks, c.width ≤ w) →
      ∀ (W : Fin ks.length → ℝ), (∀ i, 0 ≤ W i) →
      ∃ L : List (SosSummand V),
        L.length ≤ (2 * w + 2) * ks.length ∧
        (∀ s ∈ L, 0 ≤ s.weight ∧ (∀ h, s.ineq = some h → h ∈ cnfIneqPolys φ) ∧
          s.degree ≤ w + 1 ∧ s.size ≤ 2 ^ (w + 1) + 1) ∧
        (L.map SosSummand.toPoly).sum =
          - ∑ i : Fin ks.length, W i • clauseFalsifyPoly (ks.get i) := by
    intro ks hk
    induction hk with
    | nil =>
      intro _ _ _
      exact ⟨[], by simp, by simp, by simp⟩
    | @mem ks c _ hc ih =>
      intro hwk W hW
      obtain ⟨L', hL'len, hL', hL'eq⟩ := ih (fun d hd ↦ hwk d (List.mem_cons_of_mem c hd))
        (fun i ↦ W i.succ) (fun i ↦ hW i.succ)
      have hcw : c.width ≤ w := hwk c List.mem_cons_self
      classical
      by_cases htaut : clauseIsTaut c
      · have hzero : clauseFalsifyPoly c = 0 := clauseFalsifyPoly_of_isTaut htaut
        refine ⟨L', hL'len.trans (by rw [List.length_cons, Nat.mul_succ]; omega), hL', ?_⟩
        rw [hL'eq]
        change -(∑ i : Fin ks.length, W i.succ • clauseFalsifyPoly (ks.get i)) =
          -(∑ i : Fin (ks.length + 1), W i • clauseFalsifyPoly ((c :: ks).get i))
        rw [Fin.sum_univ_succ]
        simp [hzero]
      · let s₀ : SosSummand V :=
          ⟨W 0, 1, clauseVars c, clauseFalsifyAssign c, some (clauseIneqPoly c)⟩
        have hs₀_toPoly : s₀.toPoly = -(W 0 • clauseFalsifyPoly c) := by
          simp only [s₀, SosSummand.toPoly_mk, one_pow, one_mul, Option.getD_some]
          rw [← clauseFalsifyPoly_of_not_isTaut htaut, clauseFalsifyPoly_mul_clauseIneqPoly,
            smul_neg]
        have hs₀_deg : s₀.degree ≤ w + 1 := by
          simp only [s₀, SosSummand.degree_mk, degree_one, mul_zero, zero_add, Option.map_some,
            Option.getD_some]
          exact Nat.add_le_add ((card_clauseVars_le_width c).trans hcw) (degree_clauseIneqPoly_le c)
        have hs₀_size : s₀.size ≤ 2 ^ (w + 1) + 1 := by
          simp only [s₀, SosSummand.size_mk]
          have h1 : monomialCount (1 : MultilinPoly V) ≤ 1 := by
            rw [one_eq_monomial]; exact monomialCount_monomial_le ∅ 1
          have h2 : monomialCount (indicator (clauseVars c) (clauseFalsifyAssign c)) ≤
              2 ^ (w + 1) :=
            (monomialCount_indicator_le _ _).trans
              (Nat.pow_le_pow_right (by omega)
                ((card_clauseVars_le_width c).trans (hcw.trans (Nat.le_succ w))))
          omega
        refine ⟨s₀ :: L', by rw [List.length_cons, List.length_cons, Nat.mul_succ]; omega, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact ⟨hW 0, fun h hh ↦ ⟨c, hc, Option.some.inj hh⟩, hs₀_deg, hs₀_size⟩
          · exact hL' s hs
        · rw [List.map_cons, List.sum_cons, hs₀_toPoly, hL'eq]
          change -(W 0 • clauseFalsifyPoly c) +
              -(∑ i : Fin ks.length, W i.succ • clauseFalsifyPoly (ks.get i)) =
            -(∑ i : Fin (ks.length + 1), W i • clauseFalsifyPoly ((c :: ks).get i))
          rw [Fin.sum_univ_succ]
          simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
            List.getElem_cons_succ, neg_add]
    | @weaken ks c' c _ hc' hsub ih =>
      intro hwk W hW
      obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.1 hc'
      let W' : Fin ks.length → ℝ := fun j ↦ W j.succ + if j = j₀ then W 0 else 0
      have hW' : ∀ j, 0 ≤ W' j := fun j ↦
        add_nonneg (hW j.succ) (by split_ifs <;> [exact hW 0; rfl])
      obtain ⟨L', hL'len, hL', hL'eq⟩ := ih (fun d hd ↦ hwk d (List.mem_cons_of_mem c hd)) W' hW'
      obtain ⟨L₀, hL₀len, hL₀, hL₀eq⟩ := clauseFalsifyPoly_sub_of_subset hsub
      have hcw : c.width ≤ w := hwk c List.mem_cons_self
      let L₀' := L₀.map (scaleSummand (W 0))
      refine ⟨L₀' ++ L', by
        rw [List.length_append, List.length_map, List.length_cons, Nat.mul_succ]; omega, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.1 hs with h1 | h2
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
          obtain ⟨htw, htq, hti, htb⟩ := hL₀ t ht
          refine ⟨by simp [scaleSummand, htw, hW 0], fun h hh ↦ by simp [scaleSummand, hti] at hh,
            ?_, ?_⟩
          · rw [SosSummand.degree_none (by simp [scaleSummand, hti])]
            simp only [scaleSummand, htq, degree_one, mul_zero, zero_add]
            exact htb.trans (hcw.trans (Nat.le_succ w))
          · simp only [SosSummand.size_eq_add, scaleSummand, htq]
            have h1' : monomialCount (1 : MultilinPoly V) ≤ 1 := by
              rw [one_eq_monomial]; exact monomialCount_monomial_le ∅ 1
            have h2' : monomialCount (indicator t.boxDom t.boxAssign) ≤ 2 ^ (w + 1) :=
              (monomialCount_indicator_le _ _).trans
                (Nat.pow_le_pow_right (by omega) (htb.trans (hcw.trans (Nat.le_succ w))))
            omega
        · exact hL' s h2
      · rw [List.map_append, List.sum_append, List.map_map]
        have hscale : (L₀.map (SosSummand.toPoly ∘ scaleSummand (W 0))).sum =
            W 0 • (L₀.map SosSummand.toPoly).sum := by
          clear hL'eq hL' hL'len hL₀ hL₀eq hL₀len
          induction L₀ with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, scaleSummand_toPoly,
              smul_add, ih]
        rw [hscale, hL₀eq, hL'eq]
        have hW'sum : ∑ j : Fin ks.length, W' j • clauseFalsifyPoly (ks.get j) =
            (∑ j : Fin ks.length, W j.succ • clauseFalsifyPoly (ks.get j)) +
              W 0 • clauseFalsifyPoly c' := by
          simp_rw [W', add_smul, Finset.sum_add_distrib]
          congr 1
          have hite : ∀ j : Fin ks.length,
              (if j = j₀ then W 0 else 0) • clauseFalsifyPoly (ks.get j) =
              if j = j₀ then W 0 • clauseFalsifyPoly c' else 0 := fun j ↦ by
            split_ifs with h
            · subst h; rw [hj₀]
            · simp
          rw [Finset.sum_congr rfl fun j _ ↦ hite j]
          simp
        rw [hW'sum, smul_sub]
        change W 0 • clauseFalsifyPoly c' - W 0 • clauseFalsifyPoly c +
            -((∑ j : Fin ks.length, W j.succ • clauseFalsifyPoly (ks.get j)) +
              W 0 • clauseFalsifyPoly c') =
          -(∑ i : Fin (ks.length + 1), W i • clauseFalsifyPoly ((c :: ks).get i))
        rw [Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        abel
    | @resolvent ks c₁ c₂ v _ h₁ h₂ _ _ ih =>
      intro hwk W hW
      obtain ⟨j₁, hj₁⟩ := List.mem_iff_get.1 h₁
      obtain ⟨j₂, hj₂⟩ := List.mem_iff_get.1 h₂
      let W' : Fin ks.length → ℝ :=
        fun j ↦ W j.succ + (if j = j₁ then W 0 else 0) + (if j = j₂ then W 0 else 0)
      have hW' : ∀ j, 0 ≤ W' j := fun j ↦
        add_nonneg (add_nonneg (hW j.succ) (by split_ifs <;> [exact hW 0; rfl]))
          (by split_ifs <;> [exact hW 0; rfl])
      obtain ⟨L', hL'len, hL', hL'eq⟩ :=
        ih (fun d hd ↦ hwk d (List.mem_cons_of_mem _ hd)) W' hW'
      obtain ⟨L₀, hL₀len, hL₀, hL₀eq⟩ := clauseFalsifyPoly_resolvent_step v c₁ c₂
      have hrw : (c₁.resolvent c₂ v).width ≤ w := hwk _ List.mem_cons_self
      let L₀' := L₀.map (scaleSummand (W 0))
      refine ⟨L₀' ++ L', by
        rw [List.length_append, List.length_map, List.length_cons, Nat.mul_succ]; omega, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.1 hs with h1 | h2
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
          obtain ⟨htw, htq, hti, htb⟩ := hL₀ t ht
          refine ⟨by simp [scaleSummand, htw, hW 0], fun h hh ↦ by simp [scaleSummand, hti] at hh,
            ?_, ?_⟩
          · rw [SosSummand.degree_none (by simp [scaleSummand, hti])]
            simp only [scaleSummand, htq, degree_one, mul_zero, zero_add]
            exact htb.trans (Nat.add_le_add_right hrw 1)
          · simp only [SosSummand.size_eq_add, scaleSummand, htq]
            have h1' : monomialCount (1 : MultilinPoly V) ≤ 1 := by
              rw [one_eq_monomial]; exact monomialCount_monomial_le ∅ 1
            have h2' : monomialCount (indicator t.boxDom t.boxAssign) ≤ 2 ^ (w + 1) :=
              (monomialCount_indicator_le _ _).trans
                (Nat.pow_le_pow_right (by omega) (htb.trans (Nat.add_le_add_right hrw 1)))
            omega
        · exact hL' s h2
      · rw [List.map_append, List.sum_append, List.map_map]
        have hscale : (L₀.map (SosSummand.toPoly ∘ scaleSummand (W 0))).sum =
            W 0 • (L₀.map SosSummand.toPoly).sum := by
          clear hL'eq hL' hL'len hL₀ hL₀eq hL₀len
          induction L₀ with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, scaleSummand_toPoly,
              smul_add, ih]
        rw [hscale, hL₀eq, hL'eq]
        have hW'sum : ∑ j : Fin ks.length, W' j • clauseFalsifyPoly (ks.get j) =
            (∑ j : Fin ks.length, W j.succ • clauseFalsifyPoly (ks.get j)) +
              W 0 • clauseFalsifyPoly c₁ + W 0 • clauseFalsifyPoly c₂ := by
          simp_rw [W', add_smul, Finset.sum_add_distrib]
          congr 1
          · congr 1
            have hite₁ : ∀ j : Fin ks.length,
                (if j = j₁ then W 0 else 0) • clauseFalsifyPoly (ks.get j) =
                if j = j₁ then W 0 • clauseFalsifyPoly c₁ else 0 := fun j ↦ by
              split_ifs with h
              · subst h; rw [hj₁]
              · simp
            rw [Finset.sum_congr rfl fun j _ ↦ hite₁ j]
            simp
          · have hite₂ : ∀ j : Fin ks.length,
                (if j = j₂ then W 0 else 0) • clauseFalsifyPoly (ks.get j) =
                if j = j₂ then W 0 • clauseFalsifyPoly c₂ else 0 := fun j ↦ by
              split_ifs with h
              · subst h; rw [hj₂]
              · simp
            rw [Finset.sum_congr rfl fun j _ ↦ hite₂ j]
            simp
        rw [hW'sum, smul_sub, smul_add]
        change W 0 • clauseFalsifyPoly c₁ + W 0 • clauseFalsifyPoly c₂ -
              W 0 • clauseFalsifyPoly (c₁.resolvent c₂ v) +
            -((∑ j : Fin ks.length, W j.succ • clauseFalsifyPoly (ks.get j)) +
              W 0 • clauseFalsifyPoly c₁ + W 0 • clauseFalsifyPoly c₂) =
          -(∑ i : Fin (ks.length + 1),
              W i • clauseFalsifyPoly ((c₁.resolvent c₂ v :: ks).get i))
        rw [Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        abel
  obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 hnil
  let W : Fin ls.length → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hW : ∀ i, 0 ≤ W i := fun i ↦ by dsimp [W]; split_ifs <;> norm_num
  obtain ⟨L, hLlen, hL, hLeq⟩ := hmain hproof hw W hW
  have hsum_target : - ∑ i : Fin ls.length, W i • clauseFalsifyPoly (ls.get i) = -1 := by
    have hite : ∀ i : Fin ls.length,
        W i • clauseFalsifyPoly (ls.get i) = if i = i₀ then 1 else 0 := fun i ↦ by
      dsimp only [W]
      split_ifs with h
      · subst h; rw [hi₀, clauseFalsifyPoly_nil, one_smul]
      · simp
    rw [Finset.sum_congr rfl fun i _ ↦ hite i]
    simp
  refine ⟨{
    eqTerms := []
    summands := L
    eqTerm_mem := by simp
    weight_nonneg := fun s hs ↦ (hL s hs).1
    ineq_mem := fun s hs ↦ (hL s hs).2.1
    eq := by rw [List.map_nil, List.sum_nil, zero_add, hLeq, hsum_target] }, ?_, ?_⟩
  · rw [SosDerivation.degree_le_iff]
    exact ⟨by simp, fun s hs ↦ (hL s hs).2.2.1⟩
  · rw [SosDerivation.size_eq_sum]
    simp only [List.map_nil, List.sum_nil, zero_add]
    have hLsize : (L.map SosSummand.size).sum ≤ L.length * (2 ^ (w + 1) + 1) := by
      have hle : ∀ s ∈ L, s.size ≤ 2 ^ (w + 1) + 1 := fun s hs ↦ (hL s hs).2.2.2
      clear hL hLeq hLlen
      induction L with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := ih fun s hs ↦ hle s (List.mem_cons_of_mem a hs)
        have := hle a List.mem_cons_self
        omega
    calc (L.map SosSummand.size).sum ≤ L.length * (2 ^ (w + 1) + 1) := hLsize
      _ ≤ (2 * w + 2) * ls.length * (2 ^ (w + 1) + 1) := Nat.mul_le_mul_right _ hLlen
      _ = (2 * w + 2) * (2 ^ (w + 1) + 1) * ls.length := by ring
      _ ≤ (2 * w + 2) * (2 ^ (w + 1) + 1) * S := Nat.mul_le_mul_left _ hlen

/-! ### Lemma 2.7: Brute-Force Resolution Subroutine (`lmm:bruteforce`) -/

/-- Variables of the brute-force CNF formula in Lemma 2.7 (`lmm:bruteforce`):
`x i j` for `i : Fin k, j : Fin (m i)` and extension variables `y i j` for `j : Fin (m i + 1)`. -/
inductive BruteforceVar (k : ℕ) (m : Fin k → ℕ) : Type
  /-- Main variable `x_{i, j}`. -/
  | x (i : Fin k) (j : Fin (m i)) : BruteforceVar k m
  /-- Extension variable `y_{i, j}` (`0 ≤ j ≤ m i`). -/
  | y (i : Fin k) (j : Fin (m i + 1)) : BruteforceVar k m
  deriving DecidableEq

/-- The brute-force CNF formula of Lemma 2.7 (`lmm:bruteforce`, equations `(2.7a)`–`(2.7d)`). -/
@[expose] noncomputable def bruteforceFormula (k : ℕ) (m : Fin k → ℕ) : CNF (BruteforceVar k m) :=
  ((List.finRange k).map fun i ↦ [(BruteforceVar.y i 0, true)]) ++
  ((List.finRange k).flatMap fun i ↦
    (List.finRange (m i)).map fun j ↦
      [(BruteforceVar.y i j.castSucc, false), (BruteforceVar.x i j, true),
        (BruteforceVar.y i j.succ, true)]) ++
  ((List.finRange k).map fun i ↦ [(BruteforceVar.y i (Fin.last (m i)), false)]) ++
  ((Finset.univ : Finset (∀ i : Fin k, Fin (m i))).toList.map fun t ↦
    (List.finRange k).map fun i ↦ (BruteforceVar.x i (t i), false))

private theorem mem_bruteforceFormula_y0 {k : ℕ} {m : Fin k → ℕ} (i : Fin k) :
    [(BruteforceVar.y i 0, true)] ∈ bruteforceFormula k m := by
  unfold bruteforceFormula
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)))

private theorem mem_bruteforceFormula_step {k : ℕ} {m : Fin k → ℕ} (i : Fin k) (j : Fin (m i)) :
    [(BruteforceVar.y i j.castSucc, false), (BruteforceVar.x i j, true),
      (BruteforceVar.y i j.succ, true)] ∈ bruteforceFormula k m := by
  unfold bruteforceFormula
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩

private theorem mem_bruteforceFormula_ylast {k : ℕ} {m : Fin k → ℕ} (i : Fin k) :
    [(BruteforceVar.y i (Fin.last (m i)), false)] ∈ bruteforceFormula k m := by
  unfold bruteforceFormula
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))

private theorem mem_bruteforceFormula_tuple {k : ℕ} {m : Fin k → ℕ}
    (t : ∀ i : Fin k, Fin (m i)) :
    ((List.finRange k).map fun i ↦ (BruteforceVar.x i (t i), false)) ∈
      bruteforceFormula k m := by
  unfold bruteforceFormula
  exact List.mem_append_right _
    (List.mem_map.2 ⟨t, Finset.mem_toList.2 (Finset.mem_univ t), rfl⟩)

/-- Characterization of clause membership in `bruteforceFormula k m`. -/
theorem mem_bruteforceFormula_iff {k : ℕ} {m : Fin k → ℕ} {c : Clause (BruteforceVar k m)} :
    c ∈ bruteforceFormula k m ↔
      (∃ i : Fin k, c = [(BruteforceVar.y i 0, true)]) ∨
      (∃ (i : Fin k) (j : Fin (m i)),
        c = [(BruteforceVar.y i j.castSucc, false), (BruteforceVar.x i j, true),
          (BruteforceVar.y i j.succ, true)]) ∨
      (∃ i : Fin k, c = [(BruteforceVar.y i (Fin.last (m i)), false)]) ∨
      (∃ t : ∀ i : Fin k, Fin (m i),
        c = (List.finRange k).map fun i ↦ (BruteforceVar.x i (t i), false)) := by
  unfold bruteforceFormula
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
    Finset.mem_toList, Finset.mem_univ, eq_comm, or_assoc]

/-- Chain resolution step: given derivations of `A ++ [(x j, false)]` for every `j : Fin m`
(where `A` mentions no `x j` or `y j` variables and has width `≤ r`), derives `A` using the
extension chain in at most `4 * m + 5` additional lines of width at most `max 3 (r + 2)`. -/
theorem resolve_extension_chain {V : Type*} [DecidableEq V] {φ : CNF V}
    {m : ℕ} (x : Fin m → V) (y : Fin (m + 1) → V)
    (hy0 : [(y 0, true)] ∈ φ)
    (hstep : ∀ j : Fin m, [(y j.castSucc, false), (x j, true), (y j.succ, true)] ∈ φ)
    (hylast : [(y (Fin.last m), false)] ∈ φ)
    (A : Clause V) {r : ℕ} (hAw : A.width ≤ r)
    (hA_no_y : ∀ l ∈ A, ∀ j, l.1 ≠ y j)
    (hxy : ∀ j j', x j ≠ y j')
    (hy_inj : Function.Injective y)
    {ls₀ : List (Clause V)} (hproof₀ : ResProof φ ls₀)
    (hchildren : ∀ j : Fin m, (A ++ [(x j, false)]) ∈ ls₀) :
    ∃ ls₁, ResProof φ (ls₁ ++ ls₀) ∧ A ∈ (ls₁ ++ ls₀) ∧
      ls₁.length ≤ 4 * m + 5 ∧ ∀ c ∈ ls₁, c.width ≤ max 3 (r + 2) := by
  have hchain : ∀ (t : ℕ) (ht : t ≤ m),
      ∃ ls, ResProof φ (ls ++ ls₀) ∧ (A ++ [(y ⟨t, by omega⟩, true)]) ∈ (ls ++ ls₀) ∧
        ls.length ≤ 4 * t + 2 ∧ ∀ c ∈ ls, c.width ≤ max 3 (r + 2) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨[A ++ [(y 0, true)], [(y 0, true)]], ?_, List.mem_cons_self, by simp, ?_⟩
      · exact (hproof₀.mem hy0).weaken List.mem_cons_self
          (fun l hl ↦ List.mem_append_right A hl)
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · have hw : (A ++ [(y 0, true)]).width ≤ A.width + 1 :=
            Clause.width_le_width_add_one fun l hl ↦ by
              rcases List.mem_append.1 hl with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_singleton.1 h2)
          omega
        · rcases List.mem_singleton.1 hc with rfl
          have : Clause.width ([(y 0, true)] : Clause V) = 1 := by simp [Clause.width]
          omega
    | succ t ih =>
      intro ht
      obtain ⟨ls, hls, hprev, hlen, hwl⟩ := ih (by omega)
      let j : Fin m := ⟨t, by omega⟩
      let c_ax : Clause V := [(y j.castSucc, false), (x j, true), (y j.succ, true)]
      let c_mid : Clause V := (A ++ [(y j.castSucc, true)]).resolvent c_ax (y j.castSucc)
      let c_next : Clause V := c_mid.resolvent (A ++ [(x j, false)]) (x j)
      let c_tgt : Clause V := A ++ [(y j.succ, true)]
      have hmid_eq : ∀ l, l ∈ c_mid ↔ l ∈ A ∨ l = (x j, true) ∨ l = (y j.succ, true) := by
        intro l
        simp only [c_mid, c_ax, Clause.mem_resolvent, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro (⟨h1 | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩)
          · exact Or.inl h1
          · exact absurd rfl hne
          · exact absurd rfl hne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (hA | rfl | rfl)
          · exact Or.inl ⟨Or.inl hA, fun heq ↦ hA_no_y l hA j.castSucc (congrArg Prod.fst heq)⟩
          · exact Or.inr ⟨Or.inr (Or.inl rfl), fun heq ↦ hxy j j.castSucc (congrArg Prod.fst heq)⟩
          · exact Or.inr ⟨Or.inr (Or.inr rfl), fun heq ↦
              (Fin.castSucc_lt_succ (i := j)).ne' (hy_inj (congrArg Prod.fst heq))⟩
      have hnext_sub : ∀ l ∈ c_next, l ∈ c_tgt := by
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
        · rcases (hmid_eq l).1 h1 with hA | rfl | rfl
          · exact List.mem_append_left _ hA
          · exact absurd rfl hne1
          · exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.1 h2 with hA | hx
          · exact List.mem_append_left _ hA
          · exact absurd (List.mem_singleton.1 hx) hne2
      have hmid_w : c_mid.width ≤ r + 2 := by
        have hsub : c_mid.toFinset ⊆ insert (x j, true) (insert (y j.succ, true) A.toFinset) := by
          intro l hl
          rcases (hmid_eq l).1 (List.mem_toFinset.1 hl) with hA | rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.2 hA))
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        calc c_mid.width ≤ (insert (x j, true) (insert (y j.succ, true) A.toFinset)).card :=
              Finset.card_le_card hsub
          _ ≤ (insert (y j.succ, true) A.toFinset).card + 1 := Finset.card_insert_le _ _
          _ ≤ A.width + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ r + 2 := by omega
      have hax_w : c_ax.width ≤ 3 := by
        calc c_ax.width ≤ c_ax.length := List.toFinset_card_le _
          _ = 3 := rfl
      have htgt_w : c_tgt.width ≤ r + 1 := by
        have hw := Clause.width_le_width_add_one (c := c_tgt) (d := A)
          (x := (y j.succ, true)) fun l hl ↦ by
            rcases List.mem_append.1 hl with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_singleton.1 h2)
        omega
      have hnext_w : c_next.width ≤ r + 1 := (Clause.width_le_width hnext_sub).trans htgt_w
      have hp1 : ResProof φ (c_ax :: (ls ++ ls₀)) := hls.mem (hstep j)
      have hp2 : ResProof φ (c_mid :: c_ax :: (ls ++ ls₀)) :=
        hp1.resolvent (y j.castSucc) (List.mem_cons_of_mem c_ax hprev) List.mem_cons_self
          (List.mem_append_right A List.mem_cons_self) List.mem_cons_self
      have hp3 : ResProof φ (c_next :: c_mid :: c_ax :: (ls ++ ls₀)) :=
        hp2.resolvent (x j) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right ls (hchildren j))))
          ((hmid_eq _).2 (Or.inr (Or.inl rfl))) (List.mem_append_right A List.mem_cons_self)
      have hp4 : ResProof φ (c_tgt :: c_next :: c_mid :: c_ax :: (ls ++ ls₀)) :=
        hp3.weaken List.mem_cons_self hnext_sub
      refine ⟨c_tgt :: c_next :: c_mid :: c_ax :: ls, hp4, List.mem_cons_self,
        by simp; omega, ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · rcases List.mem_cons.1 hc with rfl | hc
        · omega
        · rcases List.mem_cons.1 hc with rfl | hc
          · omega
          · rcases List.mem_cons.1 hc with rfl | hc
            · omega
            · exact hwl c hc
  obtain ⟨ls, hls, hlast, hlen, hwl⟩ := hchain m le_rfl
  let c_fin : Clause V := [(y (Fin.last m), false)]
  let c_end : Clause V := (A ++ [(y (Fin.last m), true)]).resolvent c_fin (y (Fin.last m))
  have hend_sub : ∀ l ∈ c_end, l ∈ A := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
    · rcases List.mem_append.1 h1 with hA | hy
      · exact hA
      · exact absurd (List.mem_singleton.1 hy) hne1
    · exact absurd (List.mem_singleton.1 h2) hne2
  have hp1 : ResProof φ (c_fin :: (ls ++ ls₀)) := hls.mem hylast
  have hp2 : ResProof φ (c_end :: c_fin :: (ls ++ ls₀)) :=
    hp1.resolvent (y (Fin.last m)) (List.mem_cons_of_mem c_fin hlast) List.mem_cons_self
      (List.mem_append_right A List.mem_cons_self) List.mem_cons_self
  have hp3 : ResProof φ (A :: c_end :: c_fin :: (ls ++ ls₀)) :=
    hp2.weaken List.mem_cons_self hend_sub
  refine ⟨A :: c_end :: c_fin :: ls, hp3, List.mem_cons_self, by simp; omega, ?_⟩
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · omega
  · rcases List.mem_cons.1 hc with rfl | hc
    · have : c_end.width ≤ r := (Clause.width_le_width hend_sub).trans hAw
      omega
    · rcases List.mem_cons.1 hc with rfl | hc
      · have : c_fin.width = 1 := by simp [c_fin, Clause.width]
        omega
      · exact hwl c hc

private def bfPrefixClause (k : ℕ) (m : Fin k → ℕ) (r : ℕ) (hr : r ≤ k)
    (p : (i : Fin r) → Fin (m (i.castLE hr))) : Clause (BruteforceVar k m) :=
  (List.finRange r).map fun i ↦ (BruteforceVar.x (i.castLE hr) (p i), false)

private def bfTailProd (k : ℕ) (m : Fin k → ℕ) (r : ℕ) : ℕ :=
  ∏ i : Fin k, if r ≤ i.1 then m i else 1

private theorem bfTailProd_self (k : ℕ) (m : Fin k → ℕ) : bfTailProd k m k = 1 :=
  Finset.prod_eq_one fun i _ ↦ by simp [Nat.not_le.2 i.2]

private theorem bfTailProd_zero (k : ℕ) (m : Fin k → ℕ) :
    bfTailProd k m 0 = ∏ i : Fin k, m i := by
  simp [bfTailProd]

private theorem bfTailProd_step {k : ℕ} (m : Fin k → ℕ) {r : ℕ} (hr : r < k) :
    bfTailProd k m r = m ⟨r, hr⟩ * bfTailProd k m (r + 1) := by
  unfold bfTailProd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨r, hr⟩ : Fin k))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨r, hr⟩ : Fin k))]
  simp only [le_refl, ↓reduceIte, show ¬ (r + 1 ≤ r) by omega, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ r := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
  have hiff : r ≤ i.1 ↔ r + 1 ≤ i.1 := by omega
  simp [hiff]

private theorem bruteforce_prefix_derivation (k : ℕ) (m : Fin k → ℕ) (bound : ℕ → ℕ)
    (hbase : 1 ≤ bound k)
    (hstep : ∀ (r : ℕ) (hr : r < k),
      m ⟨r, hr⟩ * bound (r + 1) + (4 * m ⟨r, hr⟩ + 5) ≤ bound r) :
    ∀ (d r : ℕ) (hr : r ≤ k), k - r = d →
      ∀ (p : (i : Fin r) → Fin (m (i.castLE hr))),
        ∃ ls, ResProof (bruteforceFormula k m) ls ∧
          bfPrefixClause k m r hr p ∈ ls ∧
          ls.length ≤ bound r ∧
          ∀ c ∈ ls, c.width ≤ max 3 (k + 1) := by
  intro d
  induction d with
  | zero =>
    intro r hr hd p
    have hrk : r = k := by omega
    subst hrk
    refine ⟨[bfPrefixClause r m r le_rfl p],
      ResProof.nil.mem (mem_bruteforceFormula_tuple p), List.mem_cons_self, by simpa using hbase,
      ?_⟩
    intro c hc
    rcases List.mem_singleton.1 hc with rfl
    have hw : (bfPrefixClause r m r le_rfl p).width ≤ r := by
      calc (bfPrefixClause r m r le_rfl p).width ≤ (bfPrefixClause r m r le_rfl p).length :=
            List.toFinset_card_le _
        _ = r := by simp [bfPrefixClause]
    omega
  | succ d ih =>
    intro r hr hd p
    have hrlt : r < k := by omega
    let i₀ : Fin k := ⟨r, hrlt⟩
    let ext : Fin (m i₀) → (i : Fin (r + 1)) → Fin (m (i.castLE (by omega))) := fun j i ↦
      if h : i.1 < r then p ⟨i.1, h⟩
      else by
        have hi : i.1 = r := by omega
        have heq : i.castLE (by omega) = i₀ := Fin.ext (by simp [i₀, hi])
        exact heq ▸ j
    have hext_clause : ∀ j : Fin (m i₀),
        bfPrefixClause k m (r + 1) (by omega) (ext j) =
          bfPrefixClause k m r hr p ++ [(BruteforceVar.x i₀ j, false)] := fun j ↦ by
      simp only [bfPrefixClause, List.finRange_succ_last, List.map_append, List.map_map,
        List.map_singleton]
      congr 1
      · refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply, ext, Fin.val_castSucc, i.2, ↓reduceDIte]
        rfl
      · simp only [ext, Fin.val_last, lt_irrefl, ↓reduceDIte]
        rfl
    have hchild : ∀ j : Fin (m i₀),
        ∃ ls, ResProof (bruteforceFormula k m) ls ∧
          (bfPrefixClause k m r hr p ++ [(BruteforceVar.x i₀ j, false)]) ∈ ls ∧
          ls.length ≤ bound (r + 1) ∧ ∀ c ∈ ls, c.width ≤ max 3 (k + 1) := fun j ↦ by
      obtain ⟨ls, hls, hmem, hlen, hw⟩ := ih (r + 1) (by omega) (by omega) (ext j)
      exact ⟨ls, hls, hext_clause j ▸ hmem, hlen, hw⟩
    choose f hf_proof hf_mem hf_len hf_w using hchild
    let ls₀ : List (Clause (BruteforceVar k m)) := (List.finRange (m i₀)).flatMap f
    have hls₀_proof : ResProof (bruteforceFormula k m) ls₀ :=
      ResProof.flatMap fun j _ ↦ hf_proof j
    have hls₀_len : ls₀.length ≤ m i₀ * bound (r + 1) := by
      rw [List.length_flatMap]
      have hsum : ∀ (L : List (Fin (m i₀))),
          (L.map (fun j ↦ (f j).length)).sum ≤ L.length * bound (r + 1) := fun L ↦ by
        induction L with
        | nil => simp
        | cons a l ihL =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hf_len a
          omega
      simpa using hsum (List.finRange (m i₀))
    have hls₀_w : ∀ c ∈ ls₀, c.width ≤ max 3 (k + 1) := by
      intro c hc
      obtain ⟨j, _, hcj⟩ := List.mem_flatMap.1 hc
      exact hf_w j c hcj
    have hAw : (bfPrefixClause k m r hr p).width ≤ r := by
      calc (bfPrefixClause k m r hr p).width ≤ (bfPrefixClause k m r hr p).length :=
            List.toFinset_card_le _
        _ = r := by simp [bfPrefixClause]
    obtain ⟨ls₁, hls₁_proof, hls₁_mem, hls₁_len, hls₁_w⟩ :=
      resolve_extension_chain (BruteforceVar.x i₀) (BruteforceVar.y i₀)
        (mem_bruteforceFormula_y0 i₀)
        (mem_bruteforceFormula_step i₀)
        (mem_bruteforceFormula_ylast i₀)
        (bfPrefixClause k m r hr p) hAw
        (fun l hl j ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
          simp)
        (fun _ _ ↦ by simp)
        (fun _ _ h ↦ by cases h; rfl)
        hls₀_proof
        (fun j ↦ List.mem_flatMap.2 ⟨j, List.mem_finRange j, hf_mem j⟩)
    refine ⟨ls₁ ++ ls₀, hls₁_proof, hls₁_mem, ?_, ?_⟩
    · rw [List.length_append]
      have hs := hstep r hrlt
      dsimp only [i₀] at hls₀_len hls₁_len
      omega
    · intro c hc
      rcases List.mem_append.1 hc with h1 | h2
      · exact (hls₁_w c h1).trans (max_le_max_left 3 (by omega))
      · exact hls₀_w c h2

/-- **Lemma 2.7 (`lmm:bruteforce`)**: For any `k : ℕ` and positive integers `m : Fin k → ℕ`,
`bruteforceFormula k m` has a resolution refutation of width at most `max 3 (k + 1)` (equal to
`k + 1` whenever `k ≥ 2`) and size at most `(9 * k + 1) * ∏ i, m i`. -/
theorem bruteforce_resolution_refutation (k : ℕ) (m : Fin k → ℕ)
    (hm : ∀ i, 1 ≤ m i) :
    ResRefutableInSizeWidth (bruteforceFormula k m)
      ((9 * k + 1) * ∏ i : Fin k, m i) (max 3 (k + 1)) := by
  let bound : ℕ → ℕ := fun r ↦ (9 * (k - r) + 1) * bfTailProd k m r
  have hprod_pos : ∀ r, 1 ≤ bfTailProd k m r := fun r ↦
    Finset.one_le_prod fun i _ ↦ by split_ifs <;> [exact hm i; exact le_rfl]
  have hbase : 1 ≤ bound k := by simp [bound, bfTailProd_self]
  have hstep : ∀ (r : ℕ) (hr : r < k),
      m ⟨r, hr⟩ * bound (r + 1) + (4 * m ⟨r, hr⟩ + 5) ≤ bound r := by
    intro r hr
    dsimp only [bound]
    have hprod := bfTailProd_step m hr
    have hpos1 := hprod_pos (r + 1)
    have hmr := hm ⟨r, hr⟩
    have hsub : k - r = (k - (r + 1)) + 1 := by omega
    rw [hsub, hprod]
    nlinarith
  obtain ⟨ls, hls, hmem, hlen, hw⟩ :=
    bruteforce_prefix_derivation k m bound hbase hstep k 0 (Nat.zero_le k) (by omega)
      (fun i ↦ Fin.elim0 i)
  refine ⟨ls, hls, ?_, ?_, hw⟩
  · simpa [bfPrefixClause] using hmem
  · simpa [bound, bfTailProd_zero] using hlen

/-- **Lemma 2.7 (`lmm:bruteforce`, `m_i ≥ 2` regime)**: When every block has size `m i ≥ 2`, the
size is strictly `O(∏ i, m i)` with no extra factor of `k` (at most `14 * ∏ i, m i`). -/
theorem bruteforce_resolution_refutation_ge_two (k : ℕ) (m : Fin k → ℕ)
    (hm : ∀ i, 2 ≤ m i) :
    ResRefutableInSizeWidth (bruteforceFormula k m)
      (14 * ∏ i : Fin k, m i) (max 3 (k + 1)) := by
  let bound : ℕ → ℕ := fun r ↦ 14 * bfTailProd k m r - 13
  have hprod_pos : ∀ r, 1 ≤ bfTailProd k m r := fun r ↦
    Finset.one_le_prod fun i _ ↦ by
      split_ifs
      · have := hm i; omega
      · exact le_rfl
  have hbase : 1 ≤ bound k := by simp [bound, bfTailProd_self]
  have hstep : ∀ (r : ℕ) (hr : r < k),
      m ⟨r, hr⟩ * bound (r + 1) + (4 * m ⟨r, hr⟩ + 5) ≤ bound r := by
    intro r hr
    dsimp only [bound]
    have hprod := bfTailProd_step m hr
    have hpos1 := hprod_pos (r + 1)
    have hmr := hm ⟨r, hr⟩
    have hle1 : 13 ≤ 14 * bfTailProd k m (r + 1) := by omega
    have hle2 : 13 * m ⟨r, hr⟩ ≤ 14 * (m ⟨r, hr⟩ * bfTailProd k m (r + 1)) := by nlinarith
    have hmul : m ⟨r, hr⟩ * (14 * bfTailProd k m (r + 1) - 13) =
        14 * (m ⟨r, hr⟩ * bfTailProd k m (r + 1)) - 13 * m ⟨r, hr⟩ := by
      zify [hle1, hle2]
      ring
    rw [hmul, ← hprod]
    rw [hprod]
    omega
  obtain ⟨ls, hls, hmem, hlen, hw⟩ :=
    bruteforce_prefix_derivation k m bound hbase hstep k 0 (Nat.zero_le k) (by omega)
      (fun i ↦ Fin.elim0 i)
  refine ⟨ls, hls, ?_, ?_, hw⟩
  · simpa [bfPrefixClause] using hmem
  · exact hlen.trans (by simp [bound, bfTailProd_zero])

/-! ### Formalization Note Edge-Case Witnesses for Lemma 2.7 (`lmm:bruteforce`) -/

/-- **Width edge-case counterexample for Lemma 2.7 (`k = 1`)**: For `k = 1, m = (1)`, the formula
contains a width-3 axiom whose removal leaves a satisfiable formula, so no resolution refutation
of width `≤ k + 1 = 2` exists (for any size `S`). -/
theorem bruteforce_width_counterexample_k1 (S : ℕ) :
    ¬ ResRefutableInSizeWidth (bruteforceFormula 1 (fun _ ↦ 1)) S 2 := by
  rintro ⟨ls, hproof, hnil, _, hw⟩
  have hfilt : ResProof ((bruteforceFormula 1 (fun _ ↦ 1)).filter fun c ↦ decide (c.width ≤ 2))
      ls := hproof.filter_of_mem fun c hc ↦ decide_eq_true (hw c hc)
  let σ : BruteforceVar 1 (fun _ ↦ 1) → Bool
    | .x _ _ => false
    | .y _ j => decide (j.1 = 0)
  have hsat : CNF.eval σ ((bruteforceFormula 1 (fun _ ↦ 1)).filter fun c ↦ decide (c.width ≤ 2)) =
      true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨hcφ, hcw⟩ := List.mem_filter.1 hc
    have hw2 : c.width ≤ 2 := of_decide_eq_true hcw
    unfold bruteforceFormula at hcφ
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hcφ
    rcases hcφ with ((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨t, _, rfl⟩
    · simp [σ]
    · exfalso
      have hcard : Clause.width ([(BruteforceVar.y i j.castSucc, false),
          (BruteforceVar.x i j, true), (BruteforceVar.y i j.succ, true)] :
            Clause (BruteforceVar 1 (fun _ ↦ 1))) = 3 := by
        simp only [Clause.width, List.toFinset_cons, List.toFinset_nil]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
        · simp
        · simp
        · simp [(Fin.castSucc_lt_succ (i := j)).ne]
      omega
    · simp [σ]
    · refine (Clause.eval_eq_true_iff σ _).2 ⟨(BruteforceVar.x 0 (t 0), false), ?_, rfl⟩
      exact List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩
  have hnil_t := hfilt.eval_eq_true hsat hnil
  simp at hnil_t

/-- **Size edge-case counterexample for Lemma 2.7 (`m_i = 1`)**: For every `k : ℕ`, the formula
`bruteforceFormula k (fun _ ↦ 1)` has `∏ i, m i = 1`, yet every resolution refutation requires at
least `3 * k + 1` lines (minimal unsatisfiability). -/
theorem bruteforce_size_counterexample_ones (k : ℕ)
    {ls : List (Clause (BruteforceVar k (fun _ ↦ 1)))}
    (hproof : ResProof (bruteforceFormula k (fun _ ↦ 1)) ls) (hnil : [] ∈ ls) :
    3 * k + 1 ≤ ls.length := by
  let φ := bruteforceFormula k (fun _ ↦ 1)
  have hmem_of_drop : ∀ c₀ ∈ φ, CNF.Satisfiable (φ.filter (· ≠ c₀)) → c₀ ∈ ls := by
    intro c₀ _ ⟨σ, hσ⟩
    by_contra hnot
    have hfilt : ResProof (φ.filter (· ≠ c₀)) ls :=
      hproof.filter_of_mem fun c hc ↦ decide_eq_true (fun h ↦ hnot (h ▸ hc))
    have hnil_t := hfilt.eval_eq_true hσ hnil
    simp at hnil_t
  have hdrop_sat : ∀ c₀ ∈ φ, CNF.Satisfiable (φ.filter (· ≠ c₀)) := by
    intro c₀ hc₀
    have hc₀' := hc₀
    unfold φ bruteforceFormula at hc₀'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hc₀'
    rcases hc₀' with ((⟨i₀, rfl⟩ | ⟨i₀, j₀, rfl⟩) | ⟨i₀, rfl⟩) | ⟨t₀, _, rfl⟩
    · refine ⟨fun
        | .x i _ => decide (i ≠ i₀)
        | .y i j => decide (i ≠ i₀ ∧ j.1 = 0), ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨hcφ, hne⟩ := List.mem_filter.1 hc
      have hne' : c ≠ [(BruteforceVar.y i₀ 0, true)] := of_decide_eq_true hne
      unfold φ bruteforceFormula at hcφ
      simp only [List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_finRange, true_and] at hcφ
      rcases hcφ with ((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨t, _, rfl⟩
      · have hii₀ : i ≠ i₀ := fun h ↦ hne' (by subst h; rfl)
        simp [hii₀]
      · by_cases hi : i = i₀
        · subst hi
          refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.y i j.castSucc, false),
            List.mem_cons_self, by simp⟩
        · refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.x i j, true),
            List.mem_cons_of_mem _ List.mem_cons_self, by simp [hi]⟩
      · simp
      · refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.x i₀ (t i₀), false),
          List.mem_map.2 ⟨i₀, List.mem_finRange i₀, rfl⟩, by simp⟩
    · refine ⟨fun
        | .x i _ => decide (i ≠ i₀)
        | .y i j => decide (j.1 = 0), ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨hcφ, hne⟩ := List.mem_filter.1 hc
      have hne' : c ≠ [(BruteforceVar.y i₀ j₀.castSucc, false), (BruteforceVar.x i₀ j₀, true),
          (BruteforceVar.y i₀ j₀.succ, true)] := of_decide_eq_true hne
      unfold φ bruteforceFormula at hcφ
      simp only [List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_finRange, true_and] at hcφ
      rcases hcφ with ((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨t, _, rfl⟩
      · simp
      · have hii₀ : i ≠ i₀ := fun h ↦ hne' (by
          subst h; have : j = j₀ := Subsingleton.elim j j₀; subst this; rfl)
        refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.x i j, true),
          List.mem_cons_of_mem _ List.mem_cons_self, by simp [hii₀]⟩
      · simp
      · refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.x i₀ (t i₀), false),
          List.mem_map.2 ⟨i₀, List.mem_finRange i₀, rfl⟩, by simp⟩
    · refine ⟨fun
        | .x i _ => decide (i ≠ i₀)
        | .y i j => decide (i = i₀ ∨ j.1 = 0), ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨hcφ, hne⟩ := List.mem_filter.1 hc
      have hne' : c ≠ [(BruteforceVar.y i₀ (Fin.last 1), false)] := of_decide_eq_true hne
      unfold φ bruteforceFormula at hcφ
      simp only [List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_finRange, true_and] at hcφ
      rcases hcφ with ((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨t, _, rfl⟩
      · simp
      · by_cases hi : i = i₀
        · subst hi
          refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.y i j.succ, true),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.x i j, true),
            List.mem_cons_of_mem _ List.mem_cons_self, by simp [hi]⟩
      · have hii₀ : i ≠ i₀ := fun h ↦ hne' (by subst h; rfl)
        simp [hii₀]
      · refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.x i₀ (t i₀), false),
          List.mem_map.2 ⟨i₀, List.mem_finRange i₀, rfl⟩, by simp⟩
    · refine ⟨fun
        | .x _ _ => true
        | .y _ j => decide (j.1 = 0), ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨hcφ, hne⟩ := List.mem_filter.1 hc
      have hne' : c ≠ (List.finRange k).map fun i ↦ (BruteforceVar.x i (t₀ i), false) :=
        of_decide_eq_true hne
      unfold φ bruteforceFormula at hcφ
      simp only [List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_finRange, true_and] at hcφ
      rcases hcφ with ((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨t, _, rfl⟩
      · simp
      · refine (Clause.eval_eq_true_iff _ _).2 ⟨(BruteforceVar.x i j, true),
          List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · simp
      · exfalso
        exact hne' (by
          have : t = t₀ := funext fun i ↦ Subsingleton.elim (t i) (t₀ i)
          subst this; rfl)
  have hsub : φ.toFinset ⊆ ls.toFinset := fun c hc ↦
    List.mem_toFinset.2 (hmem_of_drop c (List.mem_toFinset.1 hc)
      (hdrop_sat c (List.mem_toFinset.1 hc)))
  let S₁ : Finset (Clause (BruteforceVar k (fun _ ↦ 1))) :=
    Finset.univ.image fun i : Fin k ↦ [(BruteforceVar.y i 0, true)]
  let S₂ : Finset (Clause (BruteforceVar k (fun _ ↦ 1))) :=
    Finset.univ.image fun i : Fin k ↦
      [(BruteforceVar.y i (0 : Fin 1).castSucc, false), (BruteforceVar.x i 0, true),
        (BruteforceVar.y i (0 : Fin 1).succ, true)]
  let S₃ : Finset (Clause (BruteforceVar k (fun _ ↦ 1))) :=
    Finset.univ.image fun i : Fin k ↦ [(BruteforceVar.y i (Fin.last 1), false)]
  let c₄ : Clause (BruteforceVar k (fun _ ↦ 1)) :=
    (List.finRange k).map fun i ↦ (BruteforceVar.x i 0, false)
  have hS₁ : S₁.card = k := by
    rw [Finset.card_image_of_injective _ fun i j h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hS₂ : S₂.card = k := by
    rw [Finset.card_image_of_injective _ fun i j h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hS₃ : S₃.card = k := by
    rw [Finset.card_image_of_injective _ fun i j h ↦ by cases h; rfl, Finset.card_univ,
      Fintype.card_fin]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun c h1 h2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h2
    cases hj
  have hd13 : Disjoint S₁ S₃ := Finset.disjoint_left.2 fun c h1 h3 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h3
    cases hj
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.2 fun c h2 h3 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h3
    cases hj
  have hc4_not : c₄ ∉ S₁ ∪ S₂ ∪ S₃ := by
    simp only [Finset.mem_union, not_or, S₁, S₂, S₃, Finset.mem_image, Finset.mem_univ, true_and,
      not_exists]
    refine ⟨⟨fun i h ↦ ?_, fun i h ↦ ?_⟩, fun i h ↦ ?_⟩
    · have hm : (BruteforceVar.y i 0, true) ∈ c₄ := h ▸ List.mem_cons_self
      obtain ⟨j, _, hj⟩ := List.mem_map.1 hm
      cases hj
    · have hm : (BruteforceVar.y i (0 : Fin 1).castSucc, false) ∈ c₄ := h ▸ List.mem_cons_self
      obtain ⟨j, _, hj⟩ := List.mem_map.1 hm
      cases hj
    · have hm : (BruteforceVar.y i (Fin.last 1), false) ∈ c₄ := h ▸ List.mem_cons_self
      obtain ⟨j, _, hj⟩ := List.mem_map.1 hm
      cases hj
  have hU_sub : insert c₄ (S₁ ∪ S₂ ∪ S₃) ⊆ φ.toFinset := by
    intro c hc
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact mem_bruteforceFormula_tuple (fun _ ↦ 0)
    · rcases Finset.mem_union.1 hc with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
          exact mem_bruteforceFormula_y0 i
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h2
          exact mem_bruteforceFormula_step i 0
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h3
        exact mem_bruteforceFormula_ylast i
  have hcardU : (insert c₄ (S₁ ∪ S₂ ∪ S₃)).card = 3 * k + 1 := by
    rw [Finset.card_insert_of_notMem hc4_not,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hS₁, hS₂, hS₃]
    omega
  calc 3 * k + 1 = (insert c₄ (S₁ ∪ S₂ ∪ S₃)).card := hcardU.symm
    _ ≤ φ.toFinset.card := Finset.card_le_card hU_sub
    _ ≤ ls.toFinset.card := Finset.card_le_card hsub
    _ ≤ ls.length := List.toFinset_card_le ls

end Papers.arxiv_1504_01656
