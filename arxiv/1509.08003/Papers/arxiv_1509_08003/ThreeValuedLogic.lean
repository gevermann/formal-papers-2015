module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Armstrong, "Avoiding
   Contradictions in the Paradoxes, the Halting Problem, and Diagonalization", arXiv:1509.08003
   (revised 2015-09-26), https://arxiv.org/abs/1509.08003. Original paper copyright (c) 2015
   Timothy J. Armstrong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Cslib.Logics.Propositional.Defs

/-!
# Three-Valued Logic, Prolog Recursion, and Fitting's Kripke-Kleene Semantics

This module formalizes the three-valued logic foundations, circular biconditional rules, and
Prolog goal-reduction examples from Sections 1 (`sec:intro`, `main.tex:82-130`) and 3
(`sec:tautologies`, `main.tex:185-226`) of Timothy J. Armstrong, *Avoiding Contradictions in the
Paradoxes, the Halting Problem, and Diagonalization* (`arXiv:1509.08003`).

## Main definitions

- `kleeneImp`, `kleeneIff`: strong Kleene implication and biconditional on
  `Cslib.Logic.Kleene.Value` (`false < unknown < true`).
- `evalBool`, `evalKleene`: two-valued (`Bool`) and strong Kleene three-valued (`Value`)
  valuations of `Cslib.Logic.PL.Proposition`.
- `Literal`, `Clause`, `NormalProgram`: ground normal logic programs (Prolog rules with negation
  as failure) and their strong Kleene Clark-completion evaluation `evalBody`.
- `fittingOp`, `fittingIter`, `kripkeKleeneModel`: Fitting's (1985) Kripke-Kleene immediate
  consequence operator `Φ_P`, its finite step-indexed approximations (operational depth-bounded
  goal evaluation), and its least fixed point in the information order `⊑`.
- `IntroAtom`, `introProgram`: the six Prolog rules from Section 1 (`main.tex:87-94`,
  equations (1)-(6)) together with grounded fact/failure atoms for non-degenerate behavior.

## Main results

- `classical_tautology_trule`, `classical_contradiction_frule`: in two-valued logic, `t ↔ t` is
  a tautology and `f ↔ ¬ f` is a contradiction.
- `kleene_trule_not_tautology`, `kleene_frule_not_contradiction`: in strong Kleene three-valued
  logic, neither `t ↔ t` is a tautology nor `f ↔ ¬ f` is identically false.
- `kleene_frule_eq_iff_unknown`: the fixed-point equation `f = fᶜ` has the unique solution
  `f = .unknown`.
- `twoValued_frule_contradiction`: whenever `f` is known to be two-valued (`Value.ofBool b`),
  `f = fᶜ` is still impossible (`main.tex:208`).
- `kleene_conj_neg_ne_true`: `p ⊓ pᶜ` is never `.true`, preserving contradictions of the form
  `p ∧ ¬ p` (`main.tex:223`).
- `fittingOp_infoLE_mono`, `kripkeKleeneModel_isFixedPoint`, `kripkeKleeneModel_le_fixedPoint`:
  Fitting's operator is monotone in `⊑`, and `kripkeKleeneModel P` is its least three-valued
  Clark-completion fixed point.
- `introProgram_queries_diverge` and `introProgram_kripkeKleene_unknown`: all six circular
  Section 1 queries (`t`, `f`, `a(z)`, `b(z)`, `elementOf(c, c)`, `elementOf(r, r)`) remain
  `.unknown` at every finite operational step bound and in the Kripke-Kleene least fixed point,
  while grounded atoms receive definite `.true`/`.false` values.
-/

public section

namespace Papers.arxiv_1509_08003

open Cslib.Logic.Kleene
open scoped Cslib.Logic.Kleene.Value
open Cslib.Logic.PL

/-! ### Strong Kleene implication, biconditional, and propositional semantics -/

/-- Strong Kleene implication `a →₃ b := aᶜ ⊔ b` on `Cslib.Logic.Kleene.Value`. -/
def kleeneImp (a b : Value) : Value := aᶜ ⊔ b

/-- Strong Kleene biconditional `a ↔₃ b := (a →₃ b) ⊓ (b →₃ a)`. -/
def kleeneIff (a b : Value) : Value := kleeneImp a b ⊓ kleeneImp b a

@[simp]
theorem kleeneImp_ofBool (a b : Bool) :
    kleeneImp (Value.ofBool a) (Value.ofBool b) = Value.ofBool (!a || b) := by
  cases a <;> cases b <;> rfl

@[simp]
theorem kleeneImp_unknown_unknown : kleeneImp .unknown .unknown = .unknown := by rfl

@[simp]
theorem kleeneIff_ofBool (a b : Bool) :
    kleeneIff (Value.ofBool a) (Value.ofBool b) = Value.ofBool (a == b) := by
  cases a <;> cases b <;> rfl

@[simp]
theorem kleeneIff_unknown_unknown : kleeneIff .unknown .unknown = .unknown := by rfl

/-- Strong Kleene implication is monotone in the information order `⊑`. -/
theorem kleeneImp_infoLE {a a' b b' : Value} (ha : a ⊑ a') (hb : b ⊑ b') :
    kleeneImp a b ⊑ kleeneImp a' b' :=
  Value.InfoLE.sup (Value.InfoLE.compl ha) hb

/-- Strong Kleene biconditional is monotone in the information order `⊑`. -/
theorem kleeneIff_infoLE {a a' b b' : Value} (ha : a ⊑ a') (hb : b ⊑ b') :
    kleeneIff a b ⊑ kleeneIff a' b' :=
  Value.InfoLE.inf (kleeneImp_infoLE ha hb) (kleeneImp_infoLE hb ha)

/-- Propositional biconditional `(A → B) ∧ (B → A)` in `Cslib.Logic.PL.Proposition`. -/
def propIff {Atom : Type*} (A B : Proposition Atom) : Proposition Atom :=
  .and (.imp A B) (.imp B A)

/-- Classical Boolean evaluation of a propositional formula in `Cslib.Logic.PL.Proposition`. -/
def evalBool {Atom : Type*} (v : Atom → Bool) : Proposition Atom → Bool
  | .atom x => v x
  | .falsum => false
  | .and A B => evalBool v A && evalBool v B
  | .or A B => evalBool v A || evalBool v B
  | .imp A B => !(evalBool v A) || evalBool v B

/-- Strong Kleene three-valued evaluation of a formula in `Cslib.Logic.PL.Proposition`. -/
def evalKleene {Atom : Type*} (v : Atom → Value) : Proposition Atom → Value
  | .atom x => v x
  | .falsum => .false
  | .and A B => evalKleene v A ⊓ evalKleene v B
  | .or A B => evalKleene v A ⊔ evalKleene v B
  | .imp A B => kleeneImp (evalKleene v A) (evalKleene v B)

@[simp]
theorem evalBool_atom {Atom : Type*} (v : Atom → Bool) (x : Atom) :
    evalBool v (.atom x) = v x := by rfl

@[simp]
theorem evalBool_falsum {Atom : Type*} (v : Atom → Bool) :
    evalBool v .falsum = false := by rfl

@[simp]
theorem evalBool_bot {Atom : Type*} (v : Atom → Bool) :
    evalBool v ⊥ = false := by rfl

@[simp]
theorem evalBool_and {Atom : Type*} (v : Atom → Bool) (A B : Proposition Atom) :
    evalBool v (.and A B) = (evalBool v A && evalBool v B) := by rfl

@[simp]
theorem evalBool_or {Atom : Type*} (v : Atom → Bool) (A B : Proposition Atom) :
    evalBool v (.or A B) = (evalBool v A || evalBool v B) := by rfl

@[simp]
theorem evalBool_imp {Atom : Type*} (v : Atom → Bool) (A B : Proposition Atom) :
    evalBool v (.imp A B) = (!(evalBool v A) || evalBool v B) := by rfl

@[simp]
theorem evalKleene_atom {Atom : Type*} (v : Atom → Value) (x : Atom) :
    evalKleene v (.atom x) = v x := by rfl

@[simp]
theorem evalKleene_falsum {Atom : Type*} (v : Atom → Value) :
    evalKleene v .falsum = .false := by rfl

@[simp]
theorem evalKleene_bot {Atom : Type*} (v : Atom → Value) :
    evalKleene v ⊥ = .false := by rfl

@[simp]
theorem evalKleene_and {Atom : Type*} (v : Atom → Value) (A B : Proposition Atom) :
    evalKleene v (.and A B) = evalKleene v A ⊓ evalKleene v B := by rfl

@[simp]
theorem evalKleene_or {Atom : Type*} (v : Atom → Value) (A B : Proposition Atom) :
    evalKleene v (.or A B) = evalKleene v A ⊔ evalKleene v B := by rfl

@[simp]
theorem evalKleene_imp {Atom : Type*} (v : Atom → Value) (A B : Proposition Atom) :
    evalKleene v (.imp A B) = kleeneImp (evalKleene v A) (evalKleene v B) := by rfl

/-- On Boolean valuations, strong Kleene evaluation agrees with classical Boolean evaluation. -/
theorem evalKleene_ofBool {Atom : Type*} (v : Atom → Bool) (A : Proposition Atom) :
    evalKleene (fun x ↦ Value.ofBool (v x)) A = Value.ofBool (evalBool v A) := by
  induction A with
  | atom x => rfl
  | falsum => rfl
  | and A B ihA ihB => simp [ihA, ihB]
  | or A B ihA ihB => simp [ihA, ihB]
  | imp A B ihA ihB => simp [ihA, ihB]

/-- Strong Kleene evaluation is monotone in the information order `⊑`. -/
theorem evalKleene_infoLE_mono {Atom : Type*} {v w : Atom → Value}
    (h : ∀ x, v x ⊑ w x) (A : Proposition Atom) :
    evalKleene v A ⊑ evalKleene w A := by
  induction A with
  | atom x => exact h x
  | falsum => exact Value.InfoLE.refl .false
  | and A B ihA ihB => exact Value.InfoLE.inf ihA ihB
  | or A B ihA ihB => exact Value.InfoLE.sup ihA ihB
  | imp A B ihA ihB => exact kleeneImp_infoLE ihA ihB

/-! ### Section 3: Tautologies, contradictions, and the recursive truth value -/

/-- Classical two-valued tautology for `(t ↔ t)` (`main.tex:99, 219`). -/
theorem classical_tautology_trule {Atom : Type*} (v : Atom → Bool) (t : Atom) :
    evalBool v (propIff (.atom t) (.atom t)) = true := by
  unfold propIff
  cases hv : v t <;> simp [hv]

/-- Classical two-valued contradiction for `(f ↔ ¬ f)` (`main.tex:100, 219`). -/
theorem classical_contradiction_frule {Atom : Type*} (v : Atom → Bool) (f : Atom) :
    evalBool v (propIff (.atom f) (Proposition.neg (.atom f))) = false := by
  unfold propIff
  cases hv : v f <;> simp [hv]

/-- In strong Kleene three-valued logic, `(t ↔ t)` is not a tautology: when `t` has the third
truth value `.unknown`, `evalKleene` returns `.unknown ≠ .true` (`main.tex:75, 219`). -/
theorem kleene_trule_not_tautology {Atom : Type*} (t : Atom) :
    ∃ v : Atom → Value, evalKleene v (propIff (.atom t) (.atom t)) = .unknown ∧
      evalKleene v (propIff (.atom t) (.atom t)) ≠ .true := by
  have heq : evalKleene (fun _ : Atom ↦ .unknown) (propIff (.atom t) (.atom t)) = .unknown := by
    simp [propIff]
  refine ⟨fun _ ↦ .unknown, heq, ?_⟩
  rw [heq]
  decide

/-- In strong Kleene three-valued logic, `(f ↔ ¬ f)` is not identically false: when `f` has the
third truth value `.unknown`, `evalKleene` returns `.unknown ≠ .false` (`main.tex:75, 219`). -/
theorem kleene_frule_not_contradiction {Atom : Type*} (f : Atom) :
    ∃ v : Atom → Value,
      evalKleene v (propIff (.atom f) (Proposition.neg (.atom f))) = .unknown ∧
      evalKleene v (propIff (.atom f) (Proposition.neg (.atom f))) ≠ .false := by
  have heq : evalKleene (fun _ : Atom ↦ .unknown)
      (propIff (.atom f) (Proposition.neg (.atom f))) = .unknown := by
    change evalKleene (fun _ : Atom ↦ .unknown)
      (.and (.imp (.atom f) (.imp (.atom f) ⊥)) (.imp (.imp (.atom f) ⊥) (.atom f))) = .unknown
    simp only [evalKleene_and, evalKleene_imp, evalKleene_atom, evalKleene_bot, kleeneImp,
      Value.compl_unknown, Value.sup_false]
    rfl
  refine ⟨fun _ ↦ .unknown, heq, ?_⟩
  rw [heq]
  decide

/-- As a three-valued fixed-point equation, `f = fᶜ` is satisfiable and uniquely forces
`f = .unknown` (`main.tex:75, 219`). -/
theorem kleene_frule_eq_iff_unknown (f : Value) : f = fᶜ ↔ f = .unknown := by
  cases f <;> decide

/-- Armstrong's conditional observation (`main.tex:208`): if `f` is known to be two-valued
(`Value.ofBool b`), then `f = fᶜ` is impossible. -/
theorem twoValued_frule_contradiction (b : Bool) :
    Value.ofBool b ≠ (Value.ofBool b)ᶜ := by
  cases b <;> decide

/-- In strong Kleene logic, `p ∧ ¬ p` can never evaluate to `.true` (`main.tex:223`), so
simultaneous contradictions remain impossible. -/
theorem kleene_conj_neg_ne_true (p : Value) : p ⊓ pᶜ ≠ .true := by
  cases p <;> decide

/-- No single valuation assigns both `.true` and `.false` to a proposition (`main.tex:223`). -/
theorem kleene_not_true_and_false (p : Value) : ¬ (p = .true ∧ p = .false) := by
  cases p <;> decide

/-! ### Normal logic programs and Fitting's (1985) Kripke-Kleene semantics -/

/-- A ground literal in a Prolog / normal logic program (`p` or `\+ p`). -/
inductive Literal (Atom : Type*) where
  /-- Positive atomic subgoal `a`. -/
  | pos (a : Atom)
  /-- Negation-as-failure subgoal `\+ a`. -/
  | neg (a : Atom)
  deriving DecidableEq, Repr

/-- A clause body is a finite conjunction of literals. -/
abbrev Clause (Atom : Type*) : Type _ := List (Literal Atom)

/-- A ground normal logic program assigns to each ground atom a finite disjunction of clause
bodies (its Clark-completion defining rules). -/
abbrev NormalProgram (Atom : Type*) : Type _ := Atom → List (Clause Atom)

/-- Strong Kleene evaluation of a literal under a three-valued interpretation `I`. -/
def evalLiteral {Atom : Type*} (I : Atom → Value) : Literal Atom → Value
  | .pos a => I a
  | .neg a => (I a)ᶜ

/-- Strong Kleene evaluation of a clause (conjunction of literals; empty clause is `.true`). -/
def evalClause {Atom : Type*} (I : Atom → Value) : Clause Atom → Value
  | [] => .true
  | l :: ls => evalLiteral I l ⊓ evalClause I ls

/-- Strong Kleene evaluation of a rule body (disjunction of clauses; empty body is `.false`). -/
def evalBody {Atom : Type*} (I : Atom → Value) : List (Clause Atom) → Value
  | [] => .false
  | c :: cs => evalClause I c ⊔ evalBody I cs

@[simp]
theorem evalLiteral_pos {Atom : Type*} (I : Atom → Value) (a : Atom) :
    evalLiteral I (.pos a) = I a := by rfl

@[simp]
theorem evalLiteral_neg {Atom : Type*} (I : Atom → Value) (a : Atom) :
    evalLiteral I (.neg a) = (I a)ᶜ := by rfl

@[simp]
theorem evalClause_nil {Atom : Type*} (I : Atom → Value) :
    evalClause I [] = .true := by rfl

@[simp]
theorem evalClause_cons {Atom : Type*} (I : Atom → Value) (l : Literal Atom)
    (ls : Clause Atom) :
    evalClause I (l :: ls) = evalLiteral I l ⊓ evalClause I ls := by rfl

@[simp]
theorem evalBody_nil {Atom : Type*} (I : Atom → Value) :
    evalBody I [] = .false := by rfl

@[simp]
theorem evalBody_cons {Atom : Type*} (I : Atom → Value) (c : Clause Atom)
    (cs : List (Clause Atom)) :
    evalBody I (c :: cs) = evalClause I c ⊔ evalBody I cs := by rfl

/-- Fitting's (1985) three-valued immediate consequence operator `Φ_P`. -/
def fittingOp {Atom : Type*} (P : NormalProgram Atom) (I : Atom → Value) (a : Atom) : Value :=
  evalBody I (P a)

/-- Semantic evaluation equation for `fittingOp`. -/
theorem fittingOp_eq_evalBody {Atom : Type*} (P : NormalProgram Atom) (I : Atom → Value)
    (a : Atom) : fittingOp P I a = evalBody I (P a) := by rfl

/-- Evaluation of `fittingOp` on a single positive-literal rule `a :- b.`. -/
theorem fittingOp_pos_singleton {Atom : Type*} {P : NormalProgram Atom} {a b : Atom}
    (h : P a = [[.pos b]]) (I : Atom → Value) : fittingOp P I a = I b := by
  rw [fittingOp_eq_evalBody, h]
  simp

/-- Evaluation of `fittingOp` on a single negated-literal rule `a :- \+ b.`. -/
theorem fittingOp_neg_singleton {Atom : Type*} {P : NormalProgram Atom} {a b : Atom}
    (h : P a = [[.neg b]]) (I : Atom → Value) : fittingOp P I a = (I b)ᶜ := by
  rw [fittingOp_eq_evalBody, h]
  simp

/-- Evaluation of `fittingOp` on a grounded fact `a.`. -/
theorem fittingOp_fact {Atom : Type*} {P : NormalProgram Atom} {a : Atom}
    (h : P a = [[]]) (I : Atom → Value) : fittingOp P I a = .true := by
  rw [fittingOp_eq_evalBody, h]
  simp

/-- Evaluation of `fittingOp` on an atom with no defining clauses (finite failure). -/
theorem fittingOp_empty {Atom : Type*} {P : NormalProgram Atom} {a : Atom}
    (h : P a = []) (I : Atom → Value) : fittingOp P I a = .false := by
  rw [fittingOp_eq_evalBody, h]
  simp

/-- Bottom three-valued interpretation assigning `.unknown` to every atom. -/
def botInterp (Atom : Type*) : Atom → Value := fun _ ↦ .unknown

/-- Depth-`n` iteration `Φ_P^[n] (⊥_info)`, modeling `n` steps of complete operational
goal-reduction (SLDNF) from unresolved queries. -/
def fittingIter {Atom : Type*} (P : NormalProgram Atom) : ℕ → Atom → Value
  | 0 => botInterp Atom
  | n + 1 => fittingOp P (fittingIter P n)

@[simp]
theorem fittingIter_zero {Atom : Type*} (P : NormalProgram Atom) (a : Atom) :
    fittingIter P 0 a = .unknown := by rfl

@[simp]
theorem fittingIter_succ {Atom : Type*} (P : NormalProgram Atom) (n : ℕ) (a : Atom) :
    fittingIter P (n + 1) a = evalBody (fittingIter P n) (P a) := by rfl

/-- Literal evaluation is monotone in the information order `⊑`. -/
theorem evalLiteral_infoLE_mono {Atom : Type*} {I J : Atom → Value}
    (h : ∀ a, I a ⊑ J a) (l : Literal Atom) :
    evalLiteral I l ⊑ evalLiteral J l := by
  cases l with
  | pos a => exact h a
  | neg a => exact Value.InfoLE.compl (h a)

/-- Clause evaluation is monotone in the information order `⊑`. -/
theorem evalClause_infoLE_mono {Atom : Type*} {I J : Atom → Value}
    (h : ∀ a, I a ⊑ J a) (c : Clause Atom) :
    evalClause I c ⊑ evalClause J c := by
  induction c with
  | nil => exact Value.InfoLE.refl .true
  | cons l ls ih => exact Value.InfoLE.inf (evalLiteral_infoLE_mono h l) ih

/-- Rule-body evaluation is monotone in the information order `⊑`. -/
theorem evalBody_infoLE_mono {Atom : Type*} {I J : Atom → Value}
    (h : ∀ a, I a ⊑ J a) (b : List (Clause Atom)) :
    evalBody I b ⊑ evalBody J b := by
  induction b with
  | nil => exact Value.InfoLE.refl .false
  | cons c cs ih => exact Value.InfoLE.sup (evalClause_infoLE_mono h c) ih

/-- Fitting's immediate consequence operator `Φ_P` is monotone in the information order `⊑`. -/
theorem fittingOp_infoLE_mono {Atom : Type*} (P : NormalProgram Atom) {I J : Atom → Value}
    (h : ∀ a, I a ⊑ J a) (a : Atom) :
    fittingOp P I a ⊑ fittingOp P J a :=
  evalBody_infoLE_mono h (P a)

/-- The sequence `fittingIter P n` is ascending in the information order `⊑`. -/
theorem fittingIter_mono_succ {Atom : Type*} (P : NormalProgram Atom) (n : ℕ) (a : Atom) :
    fittingIter P n a ⊑ fittingIter P (n + 1) a := by
  induction n generalizing a with
  | zero => exact Value.unknown_infoLE _
  | succ n ih => exact fittingOp_infoLE_mono P ih a

/-- For `m ≤ n`, `fittingIter P m a ⊑ fittingIter P n a`. -/
theorem fittingIter_mono {Atom : Type*} (P : NormalProgram Atom) {m n : ℕ} (h : m ≤ n)
    (a : Atom) : fittingIter P m a ⊑ fittingIter P n a := by
  induction h with
  | refl => exact Value.InfoLE.refl _
  | step _ ih => exact Value.InfoLE.trans ih (fittingIter_mono_succ P _ a)

/-- Once `fittingIter P m a` reaches a definite Boolean value, it stabilizes forever. -/
theorem fittingIter_eq_of_ofBool {Atom : Type*} (P : NormalProgram Atom) {m n : ℕ}
    (hmn : m ≤ n) {a : Atom} {b : Bool} (hm : fittingIter P m a = Value.ofBool b) :
    fittingIter P n a = Value.ofBool b := by
  have hle : Value.ofBool b ⊑ fittingIter P n a := hm ▸ fittingIter_mono P hmn a
  exact Value.ofBool_infoLE_iff.mp hle

/-- Definite truth values in the iteration chain are mutually consistent across all steps. -/
theorem fittingIter_consistent {Atom : Type*} (P : NormalProgram Atom) {m n : ℕ} {a : Atom}
    {b₁ b₂ : Bool} (h₁ : fittingIter P m a = Value.ofBool b₁)
    (h₂ : fittingIter P n a = Value.ofBool b₂) : b₁ = b₂ := by
  have hmax : Value.ofBool b₁ = Value.ofBool b₂ := by
    rw [← fittingIter_eq_of_ofBool P (le_max_left m n) h₁,
      fittingIter_eq_of_ofBool P (le_max_right m n) h₂]
  exact Value.ofBool_injective hmax

/-- Fitting's Kripke-Kleene model `M_P = ⨆_⊑ Φ_P^[n] (⊥_info)` (`main.tex:127`). -/
noncomputable def kripkeKleeneModel {Atom : Type*} (P : NormalProgram Atom) (a : Atom) : Value := by
  classical
  exact if ∃ n, fittingIter P n a = .true then .true
    else if ∃ n, fittingIter P n a = .false then .false
    else .unknown

/-- Characterization of when `kripkeKleeneModel P a = .true`. -/
theorem kripkeKleeneModel_eq_true_iff {Atom : Type*} (P : NormalProgram Atom) (a : Atom) :
    kripkeKleeneModel P a = .true ↔ ∃ n, fittingIter P n a = .true := by
  classical
  unfold kripkeKleeneModel
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact (h1 h).elim
  · constructor
    · intro h; cases h
    · intro h; exact (h1 h).elim

/-- Characterization of when `kripkeKleeneModel P a = .false`. -/
theorem kripkeKleeneModel_eq_false_iff {Atom : Type*} (P : NormalProgram Atom) (a : Atom) :
    kripkeKleeneModel P a = .false ↔ ∃ n, fittingIter P n a = .false := by
  classical
  unfold kripkeKleeneModel
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · rintro ⟨n, hn⟩
      rcases h1 with ⟨m, hm⟩
      have hcontra := fittingIter_consistent P (b₁ := true) (b₂ := false) hm hn
      cases hcontra
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact (h2 h).elim

/-- Characterization of when `kripkeKleeneModel P a = .unknown`. -/
theorem kripkeKleeneModel_eq_unknown_iff {Atom : Type*} (P : NormalProgram Atom) (a : Atom) :
    kripkeKleeneModel P a = .unknown ↔ ∀ n, fittingIter P n a = .unknown := by
  classical
  unfold kripkeKleeneModel
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro hall
      rcases h1 with ⟨n, hn⟩
      rw [hall n] at hn
      cases hn
  · constructor
    · intro h; cases h
    · intro hall
      rcases h2 with ⟨n, hn⟩
      rw [hall n] at hn
      cases hn
  · constructor
    · intro _ n
      cases h : fittingIter P n a
      · exact (h1 ⟨n, h⟩).elim
      · exact (h2 ⟨n, h⟩).elim
      · rfl
    · intro _; rfl

/-- Every finite iterate approximates the Kripke-Kleene model in `⊑`. -/
theorem fittingIter_infoLE_kripkeKleeneModel {Atom : Type*} (P : NormalProgram Atom)
    (n : ℕ) (a : Atom) :
    fittingIter P n a ⊑ kripkeKleeneModel P a := by
  cases h : fittingIter P n a
  · rw [(kripkeKleeneModel_eq_true_iff P a).mpr ⟨n, h⟩]
    exact Value.InfoLE.refl .true
  · rw [(kripkeKleeneModel_eq_false_iff P a).mpr ⟨n, h⟩]
    exact Value.InfoLE.refl .false
  · exact Value.unknown_infoLE _

private theorem evalLiteral_kripkeKleene_stabilizes {Atom : Type*} (P : NormalProgram Atom)
    (l : Literal Atom) :
    ∃ N : ℕ, ∀ n ≥ N, evalLiteral (fittingIter P n) l = evalLiteral (kripkeKleeneModel P) l := by
  cases l with
  | pos a =>
    cases h : kripkeKleeneModel P a with
    | true =>
      obtain ⟨N, hN⟩ := (kripkeKleeneModel_eq_true_iff P a).mp h
      refine ⟨N, fun n hn ↦ ?_⟩
      simp only [evalLiteral_pos, h]
      exact fittingIter_eq_of_ofBool P hn (b := true) hN
    | false =>
      obtain ⟨N, hN⟩ := (kripkeKleeneModel_eq_false_iff P a).mp h
      refine ⟨N, fun n hn ↦ ?_⟩
      simp only [evalLiteral_pos, h]
      exact fittingIter_eq_of_ofBool P hn (b := false) hN
    | unknown =>
      have hall := (kripkeKleeneModel_eq_unknown_iff P a).mp h
      refine ⟨0, fun n _ ↦ ?_⟩
      simp only [evalLiteral_pos, h]
      exact hall n
  | neg a =>
    cases h : kripkeKleeneModel P a with
    | true =>
      obtain ⟨N, hN⟩ := (kripkeKleeneModel_eq_true_iff P a).mp h
      refine ⟨N, fun n hn ↦ ?_⟩
      simp only [evalLiteral_neg, h]
      rw [fittingIter_eq_of_ofBool P hn (b := true) hN]
      rfl
    | false =>
      obtain ⟨N, hN⟩ := (kripkeKleeneModel_eq_false_iff P a).mp h
      refine ⟨N, fun n hn ↦ ?_⟩
      simp only [evalLiteral_neg, h]
      rw [fittingIter_eq_of_ofBool P hn (b := false) hN]
      rfl
    | unknown =>
      have hall := (kripkeKleeneModel_eq_unknown_iff P a).mp h
      refine ⟨0, fun n _ ↦ ?_⟩
      simp only [evalLiteral_neg, h, hall n]

private theorem evalClause_kripkeKleene_stabilizes {Atom : Type*} (P : NormalProgram Atom)
    (c : Clause Atom) :
    ∃ N : ℕ, ∀ n ≥ N, evalClause (fittingIter P n) c = evalClause (kripkeKleeneModel P) c := by
  induction c with
  | nil => exact ⟨0, fun _ _ ↦ rfl⟩
  | cons l ls ih =>
    obtain ⟨N₁, h₁⟩ := evalLiteral_kripkeKleene_stabilizes P l
    obtain ⟨N₂, h₂⟩ := ih
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp [h₁ n (le_trans (le_max_left N₁ N₂) hn), h₂ n (le_trans (le_max_right N₁ N₂) hn)]

private theorem evalBody_kripkeKleene_stabilizes {Atom : Type*} (P : NormalProgram Atom)
    (b : List (Clause Atom)) :
    ∃ N : ℕ, ∀ n ≥ N, evalBody (fittingIter P n) b = evalBody (kripkeKleeneModel P) b := by
  induction b with
  | nil => exact ⟨0, fun _ _ ↦ rfl⟩
  | cons c cs ih =>
    obtain ⟨N₁, h₁⟩ := evalClause_kripkeKleene_stabilizes P c
    obtain ⟨N₂, h₂⟩ := ih
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp [h₁ n (le_trans (le_max_left N₁ N₂) hn), h₂ n (le_trans (le_max_right N₁ N₂) hn)]

/-- **Fitting's Kripke-Kleene Fixed-Point Theorem** (Fitting 1985, cited at `main.tex:127`):
`kripkeKleeneModel P` is a three-valued fixed point of `fittingOp P`. -/
theorem kripkeKleeneModel_isFixedPoint {Atom : Type*} (P : NormalProgram Atom) :
    fittingOp P (kripkeKleeneModel P) = kripkeKleeneModel P := by
  funext a
  obtain ⟨N, hN⟩ := evalBody_kripkeKleene_stabilizes P (P a)
  have hstep : fittingIter P (N + 1) a = fittingOp P (kripkeKleeneModel P) a := hN N le_rfl
  have hle₁ : fittingOp P (kripkeKleeneModel P) a ⊑ kripkeKleeneModel P a := by
    rw [← hstep]
    exact fittingIter_infoLE_kripkeKleeneModel P (N + 1) a
  have hle₂ : kripkeKleeneModel P a ⊑ fittingOp P (kripkeKleeneModel P) a := by
    cases h : kripkeKleeneModel P a with
    | unknown => exact Value.unknown_infoLE _
    | true =>
      obtain ⟨k, hk⟩ := (kripkeKleeneModel_eq_true_iff P a).mp h
      have hbig : fittingIter P (max k N + 1) a = .true :=
        fittingIter_eq_of_ofBool P (le_trans (le_max_left k N) (Nat.le_succ _)) (b := true) hk
      have hst : fittingIter P (max k N + 1) a = fittingOp P (kripkeKleeneModel P) a :=
        hN (max k N) (le_max_right k N)
      rw [← hst, hbig]
      exact Value.InfoLE.refl .true
    | false =>
      obtain ⟨k, hk⟩ := (kripkeKleeneModel_eq_false_iff P a).mp h
      have hbig : fittingIter P (max k N + 1) a = .false :=
        fittingIter_eq_of_ofBool P (le_trans (le_max_left k N) (Nat.le_succ _)) (b := false) hk
      have hst : fittingIter P (max k N + 1) a = fittingOp P (kripkeKleeneModel P) a :=
        hN (max k N) (le_max_right k N)
      rw [← hst, hbig]
      exact Value.InfoLE.refl .false
  exact Value.InfoLE.antisymm hle₁ hle₂

/-- `kripkeKleeneModel P` is the **least** pre-fixed point (hence least fixed point) of
`fittingOp P` in the information order `⊑`. -/
theorem kripkeKleeneModel_le_prefixedPoint {Atom : Type*} (P : NormalProgram Atom)
    {M : Atom → Value} (hM : ∀ a, fittingOp P M a ⊑ M a) (a : Atom) :
    kripkeKleeneModel P a ⊑ M a := by
  have hiter : ∀ n b, fittingIter P n b ⊑ M b := by
    intro n
    induction n with
    | zero => intro b; exact Value.unknown_infoLE (M b)
    | succ n ih =>
      intro b
      exact Value.InfoLE.trans (fittingOp_infoLE_mono P ih b) (hM b)
  cases h : kripkeKleeneModel P a with
  | unknown => exact Value.unknown_infoLE (M a)
  | true =>
    obtain ⟨n, hn⟩ := (kripkeKleeneModel_eq_true_iff P a).mp h
    simpa [hn] using hiter n a
  | false =>
    obtain ⟨n, hn⟩ := (kripkeKleeneModel_eq_false_iff P a).mp h
    simpa [hn] using hiter n a

/-- `kripkeKleeneModel P` lies below every fixed point of `fittingOp P` in `⊑`. -/
theorem kripkeKleeneModel_le_fixedPoint {Atom : Type*} (P : NormalProgram Atom)
    {M : Atom → Value} (hM : fittingOp P M = M) (a : Atom) :
    kripkeKleeneModel P a ⊑ M a :=
  kripkeKleeneModel_le_prefixedPoint P (fun b ↦ by rw [hM]; exact Value.InfoLE.refl (M b)) a

/-- Pointwise Clark-completion fixed-point equation for `kripkeKleeneModel P`. -/
theorem kripkeKleeneModel_eq_evalBody {Atom : Type*} (P : NormalProgram Atom) (a : Atom) :
    kripkeKleeneModel P a = evalBody (kripkeKleeneModel P) (P a) :=
  (congr_fun (kripkeKleeneModel_isFixedPoint P) a).symm

/-- A directly self-referential positive rule `a :- a.` diverges at every finite step. -/
theorem fittingIter_pos_self_unknown {Atom : Type*} {P : NormalProgram Atom} {a : Atom}
    (h : P a = [[.pos a]]) (n : ℕ) : fittingIter P n a = .unknown := by
  induction n with
  | zero => rfl
  | succ n ih => simp [h, ih]

/-- A directly self-referential negated rule `a :- \+ a.` diverges at every finite step. -/
theorem fittingIter_neg_self_unknown {Atom : Type*} {P : NormalProgram Atom} {a : Atom}
    (h : P a = [[.neg a]]) (n : ℕ) : fittingIter P n a = .unknown := by
  induction n with
  | zero => rfl
  | succ n ih => simp [h, ih]

/-- Any three-valued Clark-completion fixed point of a rule `a :- \+ a.` assigns `.unknown`
to `a`. -/
theorem fixedPoint_neg_self_unknown {Atom : Type*} {P : NormalProgram Atom} {a : Atom}
    (h : P a = [[.neg a]]) {M : Atom → Value} (hM : fittingOp P M = M) :
    M a = .unknown := by
  have heq : M a = (M a)ᶜ := by
    have := congr_fun hM a
    rw [fittingOp_neg_singleton h] at this
    exact this.symm
  exact (kleene_frule_eq_iff_unknown (M a)).mp heq

/-! ### Section 1 Prolog programs (main.tex:87-118, equations (1)-(6)) -/

/-- Ground atoms for the six Prolog rules of Section 1 (`main.tex:87-94`) over an entity domain
`U` with distinguished entities `c` and `r`, plus grounded fact/failure atoms. -/
inductive IntroAtom (U : Type*) where
  /-- Propositional atom `t` (`t :- t.`, eq. (1)). -/
  | t
  /-- Propositional atom `f` (`f :- \+ f.`, eq. (2)). -/
  | f
  /-- Unary predicate `a(x)` (`a(X) :- a(X).`, eq. (3)). -/
  | a (x : U)
  /-- Unary predicate `b(x)` (`b(X) :- \+ b(X).`, eq. (4)). -/
  | b (x : U)
  /-- Binary predicate `elementOf(x, y)` (eqs. (5)-(6)). -/
  | elementOf (x y : U)
  /-- Grounded fact atom (for non-degenerate witnesses). -/
  | groundedFact
  /-- Grounded failure atom (no defining clauses). -/
  | groundedFail
  deriving DecidableEq, Repr

/-- The Section 1 Prolog program (`main.tex:87-94`) over a domain `U` with distinct elements
`c r : U` (representing the sets `C = {x | x ∈ x}` and `R = {x | x ∉ x}`). All other pairs
`(x, y)` with `y ≠ c, r` have no defining clauses (default finite failure in Prolog). -/
def introProgram {U : Type*} [DecidableEq U] (c r : U) : NormalProgram (IntroAtom U)
  | .t => [[.pos .t]]
  | .f => [[.neg .f]]
  | .a x => [[.pos (.a x)]]
  | .b x => [[.neg (.b x)]]
  | .elementOf x y =>
    if y = c then [[.pos (.elementOf x x)]]
    else if y = r then [[.neg (.elementOf x x)]]
    else []
  | .groundedFact => [[]]
  | .groundedFail => []

/-- Every finite step of operational evaluation leaves all six Section 1 queries
(`main.tex:112-117`) at `.unknown` (infinite recursion). -/
theorem introProgram_queries_diverge {U : Type*} [DecidableEq U] {c r : U} (hcr : c ≠ r)
    (z : U) (n : ℕ) :
    fittingIter (introProgram c r) n .t = .unknown ∧
    fittingIter (introProgram c r) n .f = .unknown ∧
    fittingIter (introProgram c r) n (.a z) = .unknown ∧
    fittingIter (introProgram c r) n (.b z) = .unknown ∧
    fittingIter (introProgram c r) n (.elementOf c c) = .unknown ∧
    fittingIter (introProgram c r) n (.elementOf r r) = .unknown := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ht, hf, ha, hb, hcc, hrr⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [introProgram, ht]
    · simp [introProgram, hf]
    · simp [introProgram, ha]
    · simp [introProgram, hb]
    · simp [introProgram, hcc]
    · simp [introProgram, hcr.symm, hrr]

/-- Fitting's Kripke-Kleene least fixed point assigns `.unknown` to all six Section 1 queries
(`main.tex:112-123`). -/
theorem introProgram_kripkeKleene_unknown {U : Type*} [DecidableEq U] {c r : U} (hcr : c ≠ r)
    (z : U) :
    kripkeKleeneModel (introProgram c r) .t = .unknown ∧
    kripkeKleeneModel (introProgram c r) .f = .unknown ∧
    kripkeKleeneModel (introProgram c r) (.a z) = .unknown ∧
    kripkeKleeneModel (introProgram c r) (.b z) = .unknown ∧
    kripkeKleeneModel (introProgram c r) (.elementOf c c) = .unknown ∧
    kripkeKleeneModel (introProgram c r) (.elementOf r r) = .unknown := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦
      (introProgram_queries_diverge hcr z n).1
  · exact (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦
      (introProgram_queries_diverge hcr z n).2.1
  · exact (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦
      (introProgram_queries_diverge hcr z n).2.2.1
  · exact (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦
      (introProgram_queries_diverge hcr z n).2.2.2.1
  · exact (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦
      (introProgram_queries_diverge hcr z n).2.2.2.2.1
  · exact (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦
      (introProgram_queries_diverge hcr z n).2.2.2.2.2

/-- For the three negated circular queries (`f`, `b(z)`, `elementOf(r, r)`), EVERY three-valued
Clark-completion fixed point of `introProgram c r` is forced to assign `.unknown`. -/
theorem introProgram_negated_unique_fixedPoint {U : Type*} [DecidableEq U] {c r : U}
    (hcr : c ≠ r) (z : U) {M : IntroAtom U → Value}
    (hM : fittingOp (introProgram c r) M = M) :
    M .f = .unknown ∧ M (.b z) = .unknown ∧ M (.elementOf r r) = .unknown := by
  have hf : M .f = (M .f)ᶜ := by
    have := congr_fun hM .f
    simpa [fittingOp, introProgram] using this.symm
  have hb : M (.b z) = (M (.b z))ᶜ := by
    have := congr_fun hM (.b z)
    simpa [fittingOp, introProgram] using this.symm
  have hrr : M (.elementOf r r) = (M (.elementOf r r))ᶜ := by
    have := congr_fun hM (.elementOf r r)
    simpa [fittingOp, introProgram, hcr.symm] using this.symm
  exact ⟨(kleene_frule_eq_iff_unknown _).mp hf, (kleene_frule_eq_iff_unknown _).mp hb,
    (kleene_frule_eq_iff_unknown _).mp hrr⟩

/-- Non-degenerate grounded behavior of `introProgram`: grounded facts evaluate to `.true`,
grounded failures evaluate to `.false`, and an urelement `u` distinct from `c` and `r` satisfies
`elementOf(u, c) = .false` and `elementOf(u, r) = .true`. -/
theorem introProgram_grounded_values {U : Type*} [DecidableEq U] {c r u : U}
    (hcr : c ≠ r) (huc : u ≠ c) (hur : u ≠ r) :
    kripkeKleeneModel (introProgram c r) .groundedFact = .true ∧
    kripkeKleeneModel (introProgram c r) .groundedFail = .false ∧
    kripkeKleeneModel (introProgram c r) (.elementOf u u) = .false ∧
    kripkeKleeneModel (introProgram c r) (.elementOf u c) = .false ∧
    kripkeKleeneModel (introProgram c r) (.elementOf u r) = .true := by
  have hfact : fittingIter (introProgram c r) 1 .groundedFact = .true := by
    simp [introProgram]
  have hfail : fittingIter (introProgram c r) 1 .groundedFail = .false := by
    simp [introProgram]
  have huu : fittingIter (introProgram c r) 1 (.elementOf u u) = .false := by
    simp [introProgram, huc, hur]
  have huc2 : fittingIter (introProgram c r) 2 (.elementOf u c) = .false := by
    rw [fittingIter_succ, introProgram]
    simp only [↓reduceIte, evalBody_cons, evalBody_nil, evalClause_cons, evalClause_nil,
      evalLiteral_pos, Value.inf_true, Value.sup_false, huu]
  have hur2 : fittingIter (introProgram c r) 2 (.elementOf u r) = .true := by
    rw [fittingIter_succ, introProgram]
    simp only [hcr.symm, ↓reduceIte, evalBody_cons, evalBody_nil, evalClause_cons, evalClause_nil,
      evalLiteral_neg, Value.inf_true, Value.sup_false, huu, Value.compl_false]
  exact ⟨(kripkeKleeneModel_eq_true_iff _ _).mpr ⟨1, hfact⟩,
    (kripkeKleeneModel_eq_false_iff _ _).mpr ⟨1, hfail⟩,
    (kripkeKleeneModel_eq_false_iff _ _).mpr ⟨1, huu⟩,
    (kripkeKleeneModel_eq_false_iff _ _).mpr ⟨2, huc2⟩,
    (kripkeKleeneModel_eq_true_iff _ _).mpr ⟨2, hur2⟩⟩

/-- Concrete unconditional non-vacuity witness on a 3-element universe `Fin 3` exhibiting
simultaneously definite `.true`, definite `.false`, and recursive `.unknown` truth values. -/
theorem introProgram_nonvacuity_fin3 :
    kripkeKleeneModel (introProgram (0 : Fin 3) 1) .groundedFact = .true ∧
    kripkeKleeneModel (introProgram (0 : Fin 3) 1) .groundedFail = .false ∧
    kripkeKleeneModel (introProgram (0 : Fin 3) 1) (.elementOf 2 1) = .true ∧
    kripkeKleeneModel (introProgram (0 : Fin 3) 1) (.elementOf 2 0) = .false ∧
    kripkeKleeneModel (introProgram (0 : Fin 3) 1) (.elementOf 1 1) = .unknown ∧
    kripkeKleeneModel (introProgram (0 : Fin 3) 1) (.elementOf 0 0) = .unknown := by
  have h1 := introProgram_grounded_values (c := (0 : Fin 3)) (r := 1) (u := 2)
    (by decide) (by decide) (by decide)
  have h2 := introProgram_kripkeKleene_unknown (c := (0 : Fin 3)) (r := 1) (by decide) 2
  exact ⟨h1.1, h1.2.1, h1.2.2.2.2, h1.2.2.2.1, h2.2.2.2.2.2, h2.2.2.2.2.1⟩

end Papers.arxiv_1509_08003
