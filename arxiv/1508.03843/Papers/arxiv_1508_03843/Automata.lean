module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko A. Rodriguez, "The Gremlin Graph
   Traversal Machine and Language", arXiv:1508.03843, https://arxiv.org/abs/1508.03843, DOI:
   https://doi.org/10.1145/2815072.2815073. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Automata.DPDA.Basic
public import CslibFrontier.Computability.Languages.DeterministicContextFree
public import Mathlib.Computability.DFA
public import Papers.arxiv_1508_03843.TuringComplete

/-!
# Minimal Gremlin Machine Hierarchy: Finite-State (Regular) and Pushdown Automata

This module formalizes the minimal machine hierarchy table in Section 6 of Marko A. Rodriguez,
*The Gremlin Graph Traversal Machine and Language* (`arXiv:1508.03843`, `main.tex:526-535`):

* **FiniteState (`Ψ \ {property, in}` ↔ Regular Languages, `main.tex:530`)**: Read-only
  forward-only Gremlin traversals (`ReadOnlyForwardStep`) simulate any Mathlib `DFA`
  (`gremlin_simulates_dfa`), and any single-pass finite-sack read-only forward traversal
  recognizes a `Language.IsRegular` language (`finiteStateGremlin_isRegular`).
* **Pushdown (`Ψ \ {in}` with stack-valued sack `U_ς` simulates DPDA / DCFL, `main.tex:531`)**:
  One-way (`in()`-free) Gremlin machines simulate any `Cslib.Automata.DPDA`
  (`gremlin_simulates_dpda`), capturing every `Cslib.Language.IsDeterministicContextFree` language.
-/

public section

namespace Papers.arxiv_1508_03843

/-! ## Finite-State Gremlin Machines (`Ψ \ {property, in}`) and Regular Languages -/

/-- Read-only forward-only Gremlin step (`Ψ \ {property, in}`, `main.tex:530`): permits reading
vertex symbols, reading/writing the sack, branching, and moving right (`out()`), forbidding both
`property()` and `in()`. -/
inductive ReadOnlyForwardStep (Q Sym : Type*)
  /-- Write state `q` to the sack. -/
  | writeSack : Q → ReadOnlyForwardStep Q Sym
  /-- Move right along the input chain (`out()`). -/
  | outStep : ReadOnlyForwardStep Q Sym
  /-- Branch on the current vertex's `"symbol"` property (`choose(values("symbol"))`). -/
  | chooseSymbol : (Option Sym → ReadOnlyForwardStep Q Sym) → ReadOnlyForwardStep Q Sym
  /-- Branch on the current sack (`choose(sack())`). -/
  | chooseSack : (Q → ReadOnlyForwardStep Q Sym) → ReadOnlyForwardStep Q Sym
  /-- Sequential composition. -/
  | seq : ReadOnlyForwardStep Q Sym → ReadOnlyForwardStep Q Sym → ReadOnlyForwardStep Q Sym

/-- Embed any read-only forward-only step into `MinimalStep`, witnessing that it uses neither
`propertySymbol` nor `inStep`. -/
@[expose] def ReadOnlyForwardStep.toMinimal {Q Sym : Type*} :
    ReadOnlyForwardStep Q Sym → MinimalStep Q (Option Sym)
  | .writeSack q => .writeSack q
  | .outStep => .outStep
  | .chooseSymbol br => .chooseSymbol fun a ↦ (br a).toMinimal
  | .chooseSack br => .chooseSack fun q ↦ (br q).toMinimal
  | .seq s₁ s₂ => .seq s₁.toMinimal s₂.toMinimal

/-- Encode an input word `w : List Sym` as a read-only line graph (`some w[i]` on
`0 ≤ i < w.length` and end-marker `none` elsewhere). -/
@[expose] def wordTape {Sym : Type*} (w : List Sym) : ℤ → Option Sym
  | .ofNat n => w[n]?
  | .negSucc _ => none

/-- Compile any Mathlib `DFA Sym σ` into a read-only forward-only Gremlin program (using neither
`property()` nor `in()`, `main.tex:530`). -/
@[expose] def compileDFA {Sym σ : Type*} (M : DFA Sym σ) :
    MinimalProgram (σ × Bool) (Option Sym) where
  body :=
    (ReadOnlyForwardStep.chooseSymbol fun sym? ↦
      ReadOnlyForwardStep.chooseSack fun ⟨q, _⟩ ↦
        match sym? with
        | none => .writeSack (q, true)
        | some a => .seq (.writeSack (M.step q a, false)) .outStep).toMinimal
  haltPred st := st.2

/-- Initial Gremlin configuration for simulating `M : DFA Sym σ` on input word `w`. -/
@[expose] def initDFAGremlin {Sym σ : Type*} (M : DFA Sym σ) (w : List Sym) :
    MinimalMachineCfg ℤ ℤ (σ × Bool) (Option Sym) where
  graph := tapeLineGraph (wordTape w)
  traversers := [Traverser.init 0 (some ()) (M.start, false)]

private theorem compileDFA_eval_steps {Sym σ : Type*} (M : DFA Sym σ) (w : List Sym) :
    ∀ (k : ℕ), k ≤ w.length → ∀ (t : Traverser ℤ Unit Unit (σ × Bool)),
      t.loc = (k : ℤ) → t.sack = (M.eval (w.take k), false) →
      ∃ t_f,
        Relation.RelatesInSteps
          (fun a b ↦ b ∈ (compileDFA M).step lineOut lineIn a)
          ⟨tapeLineGraph (wordTape w), [t]⟩
          ⟨tapeLineGraph (wordTape w), [t_f]⟩
          (w.length - k + 1) ∧
        (compileDFA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t_f]⟩ = none ∧
        t_f.sack = (M.eval w, true) := by
  intro k
  suffices hrem : ∀ (r : ℕ) (k : ℕ), k + r = w.length →
      ∀ (t : Traverser ℤ Unit Unit (σ × Bool)),
        t.loc = (k : ℤ) → t.sack = (M.eval (w.take k), false) →
        ∃ t_f,
          Relation.RelatesInSteps
            (fun a b ↦ b ∈ (compileDFA M).step lineOut lineIn a)
            ⟨tapeLineGraph (wordTape w), [t]⟩
            ⟨tapeLineGraph (wordTape w), [t_f]⟩
            (r + 1) ∧
          (compileDFA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t_f]⟩ = none ∧
          t_f.sack = (M.eval w, true) by
    intro hk t hloc hsack
    exact hrem (w.length - k) k (Nat.add_sub_of_le hk) t hloc hsack
  intro r
  induction r with
  | zero =>
    intro k hk t hloc hsack
    have hkw : k = w.length := by omega
    subst hkw
    have hnone : wordTape w (w.length : ℤ) = none := by
      simp [wordTape]
    have htake : w.take w.length = w := List.take_length
    refine ⟨t.incLoops.withSack (M.eval w, true), ?_, ?_, rfl⟩
    · refine Relation.RelatesInSteps.head _ _ _ _ ?_ (Relation.RelatesInSteps.refl _)
      rw [Option.mem_def, MinimalProgram.step_singleton_of_not_halt _ _ _ _ _
        (by simp [compileDFA, hsack])]
      have hloc' : t.incLoops.loc = (w.length : ℤ) := hloc
      have hsack' : t.incLoops.sack = (M.eval (w.take w.length), false) := hsack
      simp only [compileDFA, ReadOnlyForwardStep.toMinimal,
        MinimalStep.evalOne_chooseSymbol, vertexProp_tapeLineGraph, hloc', hnone,
        MinimalStep.evalOne_chooseSack, hsack', htake, MinimalStep.evalOne_writeSack]
    · exact MinimalProgram.step_singleton_of_halt _ _ _ _ _ (by simp [compileDFA])
  | succ r ih =>
    intro k hk t hloc hsack
    have hlt : k < w.length := by omega
    have hget : wordTape w (k : ℤ) = some w[k] := by
      simp [wordTape, List.getElem?_eq_getElem hlt]
    let t₁ := (t.incLoops.withSack (M.step (M.eval (w.take k)) w[k], false)).moveTo ((k : ℤ) + 1)
    have hstep1 :
        (compileDFA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t]⟩ =
        some ⟨tapeLineGraph (wordTape w), [t₁]⟩ := by
      rw [MinimalProgram.step_singleton_of_not_halt _ _ _ _ _ (by simp [compileDFA, hsack])]
      have hloc' : t.incLoops.loc = (k : ℤ) := hloc
      have hsack' : t.incLoops.sack = (M.eval (w.take k), false) := hsack
      simp only [compileDFA, ReadOnlyForwardStep.toMinimal,
        MinimalStep.evalOne_chooseSymbol, vertexProp_tapeLineGraph, hloc', hget,
        MinimalStep.evalOne_chooseSack, hsack', MinimalStep.evalOne_seq,
        MinimalStep.evalOne_writeSack, statefulFlatMap_cons, statefulFlatMap_nil,
        List.append_nil, MinimalStep.evalOne_outStep, lineOut_apply]
      have hloc'' :
          (t.incLoops.withSack (M.step (M.eval (w.take k)) w[k], false)).loc = (k : ℤ) := hloc
      rw [hloc'']
      rfl
    have htakeSucc : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem hlt
    have hsack₁ : t₁.sack = (M.eval (w.take (k + 1)), false) := by
      rw [htakeSucc, DFA.eval_append_singleton]
      rfl
    have hloc₁ : t₁.loc = ((k + 1 : ℕ) : ℤ) := by
      simp [t₁]
    obtain ⟨t_f, hrest, hstop, hsack_f⟩ := ih (k + 1) (by omega) t₁ hloc₁ hsack₁
    exact ⟨t_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hstep1) hrest,
      hstop, hsack_f⟩

/-- **Finite-State Gremlin = Regular Languages (Forward, `main.tex:530`)**: Every Mathlib
`DFA Sym σ` is simulated by the read-only forward-only Gremlin machine `compileDFA M` (without
`property()` or `in()`), halting in `w.length + 1` steps with final state `M.eval w`. -/
theorem gremlin_simulates_dfa {Sym σ : Type*} (M : DFA Sym σ) (w : List Sym) :
    ∃ t_f,
      Relation.RelatesInSteps
        (fun a b ↦ b ∈ (compileDFA M).step lineOut lineIn a)
        (initDFAGremlin M w)
        ⟨tapeLineGraph (wordTape w), [t_f]⟩
        (w.length + 1) ∧
      (compileDFA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t_f]⟩ = none ∧
      (t_f.sack.1 ∈ M.accept ↔ w ∈ M.accepts) := by
  obtain ⟨t_f, hrel, hstop, hsack⟩ :=
    compileDFA_eval_steps M w 0 (Nat.zero_le _) (Traverser.init 0 (some ()) (M.start, false))
      rfl rfl
  refine ⟨t_f, hrel, hstop, ?_⟩
  rw [hsack, DFA.mem_accepts]

/-- **Finite-State Gremlin = Regular Languages (Converse, `main.tex:530`)**: Any single-pass
read-only forward-only Gremlin automaton with finite sack `Q` and transition `δ : Q → Sym → Q`
recognizes a regular language (`Language.IsRegular`). -/
theorem finiteStateGremlin_isRegular {Sym Q : Type*} [Finite Q]
    (q₀ : Q) (accept : Set Q) (δ : Q → Sym → Q) :
    Language.IsRegular {w : List Sym | (w.foldl δ q₀) ∈ accept} := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let M : DFA Sym (Fin (Fintype.card Q)) :=
    { step := fun s a ↦ e (δ (e.symm s) a)
      start := e q₀
      accept := e '' accept }
  refine ⟨Fin (Fintype.card Q), inferInstance, M, ?_⟩
  ext w
  have heval : ∀ (q : Q) (u : List Sym), M.evalFrom (e q) u = e (u.foldl δ q) := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a as ih =>
      simp only [DFA.evalFrom_cons, List.foldl_cons]
      change M.evalFrom (e (δ (e.symm (e q)) a)) as = e (as.foldl δ (δ q a))
      rw [e.symm_apply_apply]
      exact ih (δ q a)
  change M.evalFrom (e q₀) w ∈ e '' accept ↔ w.foldl δ q₀ ∈ accept
  rw [heval q₀ w]
  exact e.injective.mem_set_image

/-! ## Pushdown Gremlin Machines (`Ψ \ {in}`) and Deterministic Context-Free Languages -/

/-- Compile any deterministic pushdown automaton `M : Cslib.Automata.DPDA State Symbol Γ` into a
one-way Gremlin transition system without `in()` (`Ψ \ {in}`, `main.tex:531`) where the traverser's
sack `U_ς` stores `(controlState, stack)` and `out()` advances along the read-only input chain. -/
@[expose] def dpdaGremlinStep {State Symbol Γ : Type*}
    (M : Cslib.Automata.DPDA State Symbol Γ) (w : List Symbol)
    (t : Traverser ℤ Unit Unit (State × List Γ)) :
    Option (Traverser ℤ Unit Unit (State × List Γ)) :=
  match t.sack.2 with
  | [] => none
  | γ :: tail =>
    match M.transition t.sack.1 γ none with
    | some move =>
      some (t.withSack (move.state, move.replacement ++ tail))
    | none =>
      match (tapeLineGraph (wordTape w)).vertexProp t.loc () with
      | some (some a) =>
        (M.transition t.sack.1 γ (some a)).map fun move ↦
          (t.withSack (move.state, move.replacement ++ tail)).moveTo (t.loc + 1)
      | _ => none

/-- Initial one-way Gremlin traverser for `M : Cslib.Automata.DPDA State Symbol Γ`. -/
@[expose] def initDPDAGremlin {State Symbol Γ : Type*}
    (M : Cslib.Automata.DPDA State Symbol Γ) : Traverser ℤ Unit Unit (State × List Γ) :=
  Traverser.init 0 (some ()) (M.start, [M.bottom])

/-- **Pushdown Gremlin simulates DPDA / DCFL (`main.tex:531`)**: For every
`M : Cslib.Automata.DPDA State Symbol Γ` and word `w`, the one-way (`in()`-free) Gremlin
traverser with stack-valued sack `U_ς = State × List Γ` reaches the end of `w` (`loc = w.length`)
with an accepting control state in `sack.1` iff `Cslib.Automata.Acceptor.Accepts M w`. -/
theorem gremlin_simulates_dpda {State Symbol Γ : Type*}
    (M : Cslib.Automata.DPDA State Symbol Γ) (w : List Symbol) :
    Cslib.Automata.Acceptor.Accepts M w ↔
      ∃ t_f,
        Relation.ReflTransGen (fun a b ↦ dpdaGremlinStep M w a = some b)
          (initDPDAGremlin M) t_f ∧
        t_f.loc = (w.length : ℤ) ∧
        t_f.sack.1 ∈ M.accept := by
  let toCfg : Traverser ℤ Unit Unit (State × List Γ) → Cslib.Automata.DPDA.Config State Symbol Γ :=
    fun t ↦ ⟨t.sack.1, w.drop t.loc.toNat, t.sack.2⟩
  have hstep_fwd : ∀ t₁ t₂,
      dpdaGremlinStep M w t₁ = some t₂ → 0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) →
      M.Step (toCfg t₁) (toCfg t₂) ∧ 0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
    intro t₁ t₂ hst h0 hle
    unfold dpdaGremlinStep at hst
    cases hstk : t₁.sack.2 with
    | nil => simp [hstk] at hst
    | cons γ tail =>
      simp only [hstk] at hst
      cases heps : M.transition t₁.sack.1 γ none with
      | some move =>
        simp only [heps, Option.some.injEq] at hst
        subst hst
        refine ⟨?_, h0, hle⟩
        simp only [toCfg, Cslib.Automata.DPDA.Step, Cslib.Automata.DPDA.step?, hstk, heps]
        rfl
      | none =>
        simp only [heps] at hst
        have hlocNat : (t₁.loc.toNat : ℤ) = t₁.loc := Int.toNat_of_nonneg h0
        have hvp : (tapeLineGraph (wordTape w)).vertexProp t₁.loc () = some w[t₁.loc.toNat]? := by
          rw [← hlocNat]
          rfl
        rw [hvp] at hst
        cases hget : w[t₁.loc.toNat]? with
        | none => simp [hget] at hst
        | some a =>
          simp only [hget] at hst
          cases htr : M.transition t₁.sack.1 γ (some a) with
          | none => simp [htr] at hst
          | some move =>
            simp only [htr, Option.map_some, Option.some.injEq] at hst
            subst hst
            have hlt : t₁.loc.toNat < w.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
              cases hget
            have hdrop : w.drop t₁.loc.toNat = a :: w.drop (t₁.loc.toNat + 1) := by
              have ha : w[t₁.loc.toNat] = a := by
                have := List.getElem?_eq_getElem hlt
                rw [hget] at this
                exact Option.some.inj this.symm
              rw [← ha]
              exact List.drop_eq_getElem_cons hlt
            have htoNat : (t₁.loc + 1).toNat = t₁.loc.toNat + 1 := by omega
            refine ⟨?_, by simp; omega, by simp; omega⟩
            simp only [toCfg, Cslib.Automata.DPDA.Step, Cslib.Automata.DPDA.step?, hstk, heps,
              hdrop, htr, Option.map_some, Traverser.loc_moveTo, htoNat]
            rfl
  have hstep_bwd : ∀ t₁ c₂,
      0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) → M.Step (toCfg t₁) c₂ →
      ∃ t₂, dpdaGremlinStep M w t₁ = some t₂ ∧ toCfg t₂ = c₂ ∧
        0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
    intro t₁ c₂ h0 hle hst
    simp only [toCfg, Cslib.Automata.DPDA.Step, Cslib.Automata.DPDA.step?] at hst
    cases hstk : t₁.sack.2 with
    | nil => simp [hstk] at hst
    | cons γ tail =>
      simp only [hstk] at hst
      cases heps : M.transition t₁.sack.1 γ none with
      | some move =>
        simp only [heps, Option.some.injEq] at hst
        subst hst
        refine ⟨t₁.withSack (move.state, move.replacement ++ tail), ?_, rfl, h0, hle⟩
        simp [dpdaGremlinStep, hstk, heps]
      | none =>
        simp only [heps] at hst
        cases hdrop : w.drop t₁.loc.toNat with
        | nil => simp [hdrop] at hst
        | cons a rest =>
          simp only [hdrop] at hst
          cases htr : M.transition t₁.sack.1 γ (some a) with
          | none => simp [htr] at hst
          | some move =>
            simp only [htr, Option.map_some, Option.some.injEq] at hst
            subst hst
            have hlt : t₁.loc.toNat < w.length := by
              by_contra hge
              rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop
              cases hdrop
            have hget : w[t₁.loc.toNat]? = some a := by
              have hcons := List.drop_eq_getElem_cons hlt
              rw [hdrop] at hcons
              have ha := (List.cons.inj hcons).1
              rw [List.getElem?_eq_getElem hlt, ha]
            have hrest : w.drop (t₁.loc.toNat + 1) = rest := by
              have hcons := List.drop_eq_getElem_cons hlt
              rw [hdrop] at hcons
              exact (List.cons.inj hcons).2.symm
            have hlocNat : (t₁.loc.toNat : ℤ) = t₁.loc := Int.toNat_of_nonneg h0
            have hvp : (tapeLineGraph (wordTape w)).vertexProp t₁.loc () = some (some a) := by
              rw [← hlocNat]; change some w[t₁.loc.toNat]? = some (some a); rw [hget]
            have htoNat : (t₁.loc + 1).toNat = t₁.loc.toNat + 1 := by omega
            refine ⟨(t₁.withSack (move.state, move.replacement ++ tail)).moveTo (t₁.loc + 1),
              ?_, ?_, by simp; omega, by simp; omega⟩
            · simp [dpdaGremlinStep, hstk, heps, hvp, htr]
            · simp [toCfg, htoNat, hrest]
  rw [Cslib.Automata.DPDA.accepts_iff]
  constructor
  · rintro ⟨q, hq, stk, hreach⟩
    have hlift : ∀ c₁ c₂, Relation.ReflTransGen M.Step c₁ c₂ →
        ∀ t₁, toCfg t₁ = c₁ → 0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) →
          ∃ t₂, Relation.ReflTransGen (fun a b ↦ dpdaGremlinStep M w a = some b) t₁ t₂ ∧
            toCfg t₂ = c₂ ∧ 0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
      intro c₁ c₂ hr
      induction hr with
      | refl => intro t₁ hEq h0 hle; exact ⟨t₁, .refl, hEq, h0, hle⟩
      | @tail b c _ hbc ih =>
        intro t₁ hEq h0 hle
        obtain ⟨t_b, hrb, hEq_b, h0b, hleb⟩ := ih t₁ hEq h0 hle
        rw [← hEq_b] at hbc
        obtain ⟨t_c, hstc, hEq_c, h0c, hlec⟩ := hstep_bwd t_b c h0b hleb hbc
        exact ⟨t_c, hrb.tail hstc, hEq_c, h0c, hlec⟩
    obtain ⟨t_f, hrf, hEq_f, h0f, hlef⟩ :=
      hlift (M.initial w) ⟨q, [], stk⟩ hreach (initDPDAGremlin M) rfl (le_refl 0)
        (Int.natCast_nonneg _)
    have hdropNil : w.drop t_f.loc.toNat = [] := congrArg Cslib.Automata.DPDA.Config.input hEq_f
    have hstateEq : t_f.sack.1 = q := congrArg Cslib.Automata.DPDA.Config.state hEq_f
    have hge : w.length ≤ t_f.loc.toNat := List.drop_eq_nil_iff.mp hdropNil
    refine ⟨t_f, hrf, by omega, hstateEq ▸ hq⟩
  · rintro ⟨t_f, hrf, hloc_f, hacc_f⟩
    have hproj : ∀ t₁ t₂,
        Relation.ReflTransGen (fun a b ↦ dpdaGremlinStep M w a = some b) t₁ t₂ →
        0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) →
        Relation.ReflTransGen M.Step (toCfg t₁) (toCfg t₂) ∧
          0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
      intro t₁ t₂ hr
      induction hr with
      | refl => intro h0 hle; exact ⟨.refl, h0, hle⟩
      | @tail b c _ hbc ih =>
        intro h0 hle
        obtain ⟨hrb, h0b, hleb⟩ := ih h0 hle
        obtain ⟨hstc, h0c, hlec⟩ := hstep_fwd b c hbc h0b hleb
        exact ⟨hrb.tail hstc, h0c, hlec⟩
    obtain ⟨hreach, _, _⟩ :=
      hproj (initDPDAGremlin M) t_f hrf (le_refl 0) (Int.natCast_nonneg _)
    have hdropNil : w.drop t_f.loc.toNat = [] := by
      rw [hloc_f, Int.toNat_natCast, List.drop_length]
    exact ⟨t_f.sack.1, hacc_f, t_f.sack.2,
      by simpa [toCfg, initDPDAGremlin, Cslib.Automata.DPDA.initial, hdropNil]
        using hreach⟩

/-- Every deterministic context-free language (`Cslib.Language.IsDeterministicContextFree`) is
recognized by an `in()`-free Pushdown Gremlin traversal machine (`main.tex:531`). -/
theorem gremlin_recognizes_dcfl {Symbol : Type*} {L : Language Symbol}
    (hL : Cslib.Language.IsDeterministicContextFree L) :
    ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ)
      (M : Cslib.Automata.DPDA State Symbol Γ),
      ∀ w : List Symbol, w ∈ L ↔
        ∃ t_f,
          Relation.ReflTransGen (fun a b ↦ dpdaGremlinStep M w a = some b)
            (initDPDAGremlin M) t_f ∧
          t_f.loc = (w.length : ℤ) ∧
          t_f.sack.1 ∈ M.accept := by
  rcases hL with ⟨_, State, Γ, hFinS, hFinΓ, M, hlang⟩
  refine ⟨State, Γ, hFinS, hFinΓ, M, fun w ↦ ?_⟩
  rw [← hlang]
  exact gremlin_simulates_dpda M w

end Papers.arxiv_1508_03843

end
