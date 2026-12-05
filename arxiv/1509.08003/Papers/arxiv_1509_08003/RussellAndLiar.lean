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
public import Papers.arxiv_1509_08003.ThreeValuedLogic

/-!
# Russell's Paradox and the Liar Paradox in Three-Valued Logic

This module formalizes Sections 2 (`sec:russell`, `main.tex:133-183`, equations (7)-(9) and
(10)-(13)) and 4 (`sec:liar`, `main.tex:228-266`, Tarski's Convention T and equations (14)-(15))
of Timothy J. Armstrong, *Avoiding Contradictions in the Paradoxes, the Halting Problem, and
Diagonalization* (`arXiv:1509.08003`).

## Main definitions

- `russellProgram`: ground normal logic program combining arbitrary base membership relations
  with the defining rules for `C = {x | x ∈ x}` (eq. (8)) and `R = {x | x ∉ x}` (eq. (7)).
- `TruthFormula`: propositional object language with a self-referential truth predicate
  `truthOf n` (`True(n)`).
- `evalTruthFormula`, `tarskiJump`, `SatisfiesConventionT`, `kripkeTruthPredicate`: strong
  Kleene semantics of Tarski's Convention T (`main.tex:238`) and its least (grounded)
  Kripke-Kleene three-valued truth predicate.

## Main results

- `classical_russell_paradox`, `classical_russell_paradox_bool`: classical two-valued naive
  comprehension for `R = {x | x ∉ x}` is inconsistent.
- `russell_threeValued_mem_self_unknown`, `russell_threeValued_consistent`: three-valued
  comprehension consistently admits both `R` and `C`, forcing `mem R R = .unknown` in every
  model and `mem C C = .unknown` in Fitting's Kripke-Kleene least fixed point.
- `classical_liar_paradox`, `classical_liar_paradox_bool`: classical two-valued truth
  predicates cannot satisfy Convention T for the Liar sentence.
- `kripkeTruthPredicate_satisfiesConventionT`, `kripkeTruthPredicate_le_conventionT`:
  existence and minimality of the three-valued Kripke-Kleene truth predicate satisfying Tarski's
  Convention T for every named sentence.
- `conventionT_liar_eq_unknown`, `kripkeTruthPredicate_truthTeller_unknown`: the Liar sentence
  `True(s) ↔ ¬ True(s)` (eq. (14)) receives `.unknown` in every Convention-T model, while the
  truth-teller `True(u) ↔ True(u)` (eq. (15)) receives `.unknown` in the least fixed point
  (while admitting non-minimal `.true`/`.false` fixed points).
-/

public section

namespace Papers.arxiv_1509_08003

open Cslib.Logic.Kleene
open scoped Cslib.Logic.Kleene.Value

/-! ### Section 2: Russell's paradox (`main.tex:133-183`) -/

/-- Classical two-valued Russell's paradox in `Prop`: no element `R` satisfies
`∀ x, mem x R ↔ ¬ mem x x` (`main.tex:139, 175`). -/
theorem classical_russell_paradox {U : Type*} (mem : U → U → Prop) :
    ¬ ∃ R : U, ∀ x, mem x R ↔ ¬ mem x x := by
  rintro ⟨R, hR⟩
  have h := hR R
  exact (fun h1 ↦ h.mp h1 h1) (h.mpr fun h1 ↦ h.mp h1 h1)

/-- Classical two-valued Russell's paradox in `Bool`: no element `R` satisfies
`∀ x, mem x R = !(mem x x)` (`main.tex:139, 175`). -/
theorem classical_russell_paradox_bool {U : Type*} (mem : U → U → Bool) :
    ¬ ∃ R : U, ∀ x, mem x R = !(mem x x) := by
  rintro ⟨R, hR⟩
  have h := hR R
  cases hb : mem R R <;> simp [hb] at h

/-- In three-valued comprehension (`mem : U → U → Value`), any set `R` satisfying
`∀ x, mem x R = (mem x x)ᶜ` (eq. (6)-(7), `main.tex:139, 159`) necessarily satisfies
`mem R R = .unknown`, avoiding contradiction (`main.tex:182`). -/
theorem russell_threeValued_mem_self_unknown {U : Type*} {mem : U → U → Value} {R : U}
    (hR : ∀ x, mem x R = (mem x x)ᶜ) :
    mem R R = .unknown ∧ mem R R ≠ .true ∧ mem R R ≠ .false := by
  have h : mem R R = .unknown := (kleene_frule_eq_iff_unknown (mem R R)).mp (hR R)
  exact ⟨h, by rw [h]; decide, by rw [h]; decide⟩

/-- Normal logic program encoding arbitrary base membership `base` off `{c, r}`, together with
Armstrong's Prolog rules `elementOf(X, c) :- elementOf(X, X)` and
`elementOf(X, r) :- \+ elementOf(X, X)` (`main.tex:151-154`). -/
def russellProgram {U : Type*} [DecidableEq U] (c r : U)
    (base : U → U → Option Bool) : NormalProgram (U × U)
  | (x, y) =>
    if y = c then [[.pos (x, x)]]
    else if y = r then [[.neg (x, x)]]
    else match base x y with
      | some true => [[]]
      | some false => []
      | none => [[.pos (x, y)]]

/-- Under `russellProgram`, both `elementOf(c, c)` and `elementOf(r, r)` remain `.unknown` at
every finite operational depth (`main.tex:165-168, 210-217`). -/
theorem russellProgram_self_diverge {U : Type*} [DecidableEq U] {c r : U} (hcr : c ≠ r)
    (base : U → U → Option Bool) (n : ℕ) :
    fittingIter (russellProgram c r base) n (c, c) = .unknown ∧
    fittingIter (russellProgram c r base) n (r, r) = .unknown := by
  have hc : russellProgram c r base (c, c) = [[.pos (c, c)]] := by
    simp [russellProgram]
  have hr : russellProgram c r base (r, r) = [[.neg (r, r)]] := by
    simp [russellProgram, hcr.symm]
  exact ⟨fittingIter_pos_self_unknown hc n, fittingIter_neg_self_unknown hr n⟩

/-- Fitting's Kripke-Kleene model of `russellProgram` satisfies the defining equations for `C`
(eq. (5)/(8)) and `R` (eq. (6)/(7)), assigns `.unknown` to `(c, c)` and `(r, r)`, and preserves
all grounded base memberships off `{c, r}` (`main.tex:139-182`). -/
theorem russellProgram_kripkeKleene_spec {U : Type*} [DecidableEq U] {c r : U} (hcr : c ≠ r)
    (base : U → U → Option Bool) :
    (∀ x, kripkeKleeneModel (russellProgram c r base) (x, c) =
      kripkeKleeneModel (russellProgram c r base) (x, x)) ∧
    (∀ x, kripkeKleeneModel (russellProgram c r base) (x, r) =
      (kripkeKleeneModel (russellProgram c r base) (x, x))ᶜ) ∧
    kripkeKleeneModel (russellProgram c r base) (c, c) = .unknown ∧
    kripkeKleeneModel (russellProgram c r base) (r, r) = .unknown ∧
    (∀ x y, y ≠ c → y ≠ r →
      kripkeKleeneModel (russellProgram c r base) (x, y) = Value.toOption.symm (base x y)) := by
  have hcc : kripkeKleeneModel (russellProgram c r base) (c, c) = .unknown :=
    (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦ (russellProgram_self_diverge hcr base n).1
  have hrr : kripkeKleeneModel (russellProgram c r base) (r, r) = .unknown :=
    (kripkeKleeneModel_eq_unknown_iff _ _).mpr fun n ↦ (russellProgram_self_diverge hcr base n).2
  refine ⟨?_, ?_, hcc, hrr, ?_⟩
  · intro x
    have h := kripkeKleeneModel_eq_evalBody (russellProgram c r base) (x, c)
    simpa [russellProgram] using h
  · intro x
    have h := kripkeKleeneModel_eq_evalBody (russellProgram c r base) (x, r)
    simpa [russellProgram, hcr.symm] using h
  · intro x y hyc hyr
    cases hb : base x y with
    | none =>
      have hrule : russellProgram c r base (x, y) = [[.pos (x, y)]] := by
        simp [russellProgram, hyc, hyr, hb]
      have hiter : ∀ n, fittingIter (russellProgram c r base) n (x, y) = .unknown :=
        fittingIter_pos_self_unknown hrule
      exact (kripkeKleeneModel_eq_unknown_iff _ _).mpr hiter
    | some b =>
      cases b with
      | false =>
        have hstep : fittingIter (russellProgram c r base) 1 (x, y) = .false := by
          simp [russellProgram, hyc, hyr, hb]
        exact (kripkeKleeneModel_eq_false_iff _ _).mpr ⟨1, hstep⟩
      | true =>
        have hstep : fittingIter (russellProgram c r base) 1 (x, y) = .true := by
          simp [russellProgram, hyc, hyr, hb]
        exact (kripkeKleeneModel_eq_true_iff _ _).mpr ⟨1, hstep⟩

/-- Consistency of three-valued comprehension for `R = {x | x ∉ x}` and `C = {x | x ∈ x}` on
any universe `U` with two distinct elements `c ≠ r`, extending an arbitrary base membership
relation off `{c, r}` (`main.tex:139-182`). -/
theorem russell_threeValued_consistent {U : Type*} {c r : U} (hcr : c ≠ r)
    (base : U → U → Option Bool) :
    ∃ mem : U → U → Value,
      (∀ x, mem x c = mem x x) ∧
      (∀ x, mem x r = (mem x x)ᶜ) ∧
      mem c c = .unknown ∧
      mem r r = .unknown ∧
      (∀ x y, y ≠ c → y ≠ r → mem x y = Value.toOption.symm (base x y)) := by
  classical
  refine ⟨fun x y ↦ kripkeKleeneModel (russellProgram c r base) (x, y), ?_⟩
  exact russellProgram_kripkeKleene_spec hcr base

/-- Non-vacuity witness on `Fin 4` (`c = 0`, `r = 1`, non-self-member `u₀ = 2`, self-member
`u₁ = 3`): both `R` and `C` realize all three truth values `.true`, `.false`, and `.unknown`. -/
theorem russell_nonvacuity_fin4 :
    ∃ mem : Fin 4 → Fin 4 → Value,
      (∀ x, mem x 0 = mem x x) ∧
      (∀ x, mem x 1 = (mem x x)ᶜ) ∧
      mem 0 0 = .unknown ∧ mem 1 1 = .unknown ∧
      mem 2 0 = .false ∧ mem 2 1 = .true ∧
      mem 3 0 = .true ∧ mem 3 1 = .false := by
  let base : Fin 4 → Fin 4 → Option Bool := fun x y ↦
    if x = 3 ∧ y = 3 then some true else some false
  obtain ⟨mem, hc, hr, hcc, hrr, hbase⟩ :=
    russell_threeValued_consistent (c := (0 : Fin 4)) (r := 1) (by decide) base
  have h22 : mem 2 2 = .false := by
    have := hbase 2 2 (by decide) (by decide)
    simpa [base] using this
  have h33 : mem 3 3 = .true := by
    have := hbase 3 3 (by decide) (by decide)
    simpa [base] using this
  refine ⟨mem, hc, hr, hcc, hrr, ?_, ?_, ?_, ?_⟩
  · rw [hc 2, h22]
  · rw [hr 2, h22]; rfl
  · rw [hc 3, h33]
  · rw [hr 3, h33]; rfl

/-! ### Section 4: The Liar paradox and Tarski's Convention T (`main.tex:228-266`) -/

/-- Classical two-valued Liar paradox in `Prop`: no predicate `isTrue` satisfies
`isTrue s ↔ ¬ isTrue s` (`main.tex:250`). -/
theorem classical_liar_paradox {S : Type*} (isTrue : S → Prop) (s : S) :
    ¬ (isTrue s ↔ ¬ isTrue s) := by
  intro h
  exact (fun h1 ↦ h.mp h1 h1) (h.mpr fun h1 ↦ h.mp h1 h1)

/-- Classical two-valued Liar paradox in `Bool`: no Boolean truth predicate satisfies
`isTrue s = !(isTrue s)` (`main.tex:250`). -/
theorem classical_liar_paradox_bool {S : Type*} (isTrue : S → Bool) (s : S) :
    isTrue s ≠ !(isTrue s) := by
  cases h : isTrue s <;> simp

/-- Object-language formulas for Tarski's Convention T (`main.tex:234-265`), containing grounded
atomic propositions and a self-referential truth predicate `truthOf n` (`True(n)`). -/
inductive TruthFormula (Atom Name : Type*) where
  /-- Grounded empirical/object-level sentence (e.g., "snow is white"). -/
  | atom (a : Atom)
  /-- Truth attribution `True(n)` for a named sentence `n`. -/
  | truthOf (n : Name)
  /-- Negation `¬ φ`. -/
  | not (φ : TruthFormula Atom Name)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : TruthFormula Atom Name)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : TruthFormula Atom Name)
  deriving DecidableEq, Repr

/-- Strong Kleene three-valued evaluation of a `TruthFormula` given a world valuation `w` for
atomic sentences and a candidate three-valued truth predicate `T` for named sentences. -/
def evalTruthFormula {Atom Name : Type*} (w : Atom → Value) (T : Name → Value) :
    TruthFormula Atom Name → Value
  | .atom a => w a
  | .truthOf n => T n
  | .not φ => (evalTruthFormula w T φ)ᶜ
  | .and φ ψ => evalTruthFormula w T φ ⊓ evalTruthFormula w T ψ
  | .or φ ψ => evalTruthFormula w T φ ⊔ evalTruthFormula w T ψ

@[simp]
theorem evalTruthFormula_atom {Atom Name : Type*} (w : Atom → Value) (T : Name → Value)
    (a : Atom) : evalTruthFormula w T (.atom a) = w a := by rfl

@[simp]
theorem evalTruthFormula_truthOf {Atom Name : Type*} (w : Atom → Value) (T : Name → Value)
    (n : Name) : evalTruthFormula w T (.truthOf n) = T n := by rfl

@[simp]
theorem evalTruthFormula_not {Atom Name : Type*} (w : Atom → Value) (T : Name → Value)
    (φ : TruthFormula Atom Name) :
    evalTruthFormula w T (.not φ) = (evalTruthFormula w T φ)ᶜ := by rfl

@[simp]
theorem evalTruthFormula_and {Atom Name : Type*} (w : Atom → Value) (T : Name → Value)
    (φ ψ : TruthFormula Atom Name) :
    evalTruthFormula w T (.and φ ψ) = evalTruthFormula w T φ ⊓ evalTruthFormula w T ψ := by rfl

@[simp]
theorem evalTruthFormula_or {Atom Name : Type*} (w : Atom → Value) (T : Name → Value)
    (φ ψ : TruthFormula Atom Name) :
    evalTruthFormula w T (.or φ ψ) = evalTruthFormula w T φ ⊔ evalTruthFormula w T ψ := by rfl

/-- Strong Kleene evaluation of `TruthFormula` is monotone in `T` under `⊑`. -/
theorem evalTruthFormula_infoLE_mono {Atom Name : Type*} (w : Atom → Value)
    {T₁ T₂ : Name → Value} (h : ∀ n, T₁ n ⊑ T₂ n) (φ : TruthFormula Atom Name) :
    evalTruthFormula w T₁ φ ⊑ evalTruthFormula w T₂ φ := by
  induction φ with
  | atom a => exact Value.InfoLE.refl (w a)
  | truthOf n => exact h n
  | not φ ih => exact Value.InfoLE.compl ih
  | and φ ψ ih₁ ih₂ => exact Value.InfoLE.inf ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact Value.InfoLE.sup ih₁ ih₂

/-- Tarski's Convention T (`main.tex:238`): for every named sentence `n` denoting `p = denote n`,
`True(n)` has the same three-valued truth value as `p`. -/
def SatisfiesConventionT {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (T : Name → Value) : Prop :=
  ∀ n : Name, T n = evalTruthFormula w T (denote n)

/-- Kripke's jump operator associated with Tarski's Convention T. -/
def tarskiJump {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (T : Name → Value) (n : Name) : Value :=
  evalTruthFormula w T (denote n)

/-- Step-`k` approximation of the Kripke-Kleene truth predicate starting from `.unknown`. -/
def tarskiIter {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) : ℕ → Name → Value
  | 0 => fun _ ↦ .unknown
  | k + 1 => tarskiJump w denote (tarskiIter w denote k)

@[simp]
theorem tarskiIter_zero {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (n : Name) :
    tarskiIter w denote 0 n = .unknown := by rfl

@[simp]
theorem tarskiIter_succ {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (k : ℕ) (n : Name) :
    tarskiIter w denote (k + 1) n = evalTruthFormula w (tarskiIter w denote k) (denote n) := by rfl

/-- `tarskiIter` is ascending in the information order `⊑`. -/
theorem tarskiIter_mono_succ {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (k : ℕ) (n : Name) :
    tarskiIter w denote k n ⊑ tarskiIter w denote (k + 1) n := by
  induction k generalizing n with
  | zero => exact Value.unknown_infoLE _
  | succ k ih => exact evalTruthFormula_infoLE_mono w ih (denote n)

/-- For `j ≤ k`, `tarskiIter w denote j n ⊑ tarskiIter w denote k n`. -/
theorem tarskiIter_mono {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) {j k : ℕ} (hjk : j ≤ k) (n : Name) :
    tarskiIter w denote j n ⊑ tarskiIter w denote k n := by
  induction hjk with
  | refl => exact Value.InfoLE.refl _
  | step _ ih => exact Value.InfoLE.trans ih (tarskiIter_mono_succ w denote _ n)

/-- Once `tarskiIter` reaches a definite Boolean value, it stabilizes forever. -/
theorem tarskiIter_eq_of_ofBool {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) {j k : ℕ} (hjk : j ≤ k) {n : Name} {b : Bool}
    (hj : tarskiIter w denote j n = Value.ofBool b) :
    tarskiIter w denote k n = Value.ofBool b :=
  Value.ofBool_infoLE_iff.mp (hj ▸ tarskiIter_mono w denote hjk n)

private theorem tarskiIter_consistent {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) {j k : ℕ} {n : Name} {b₁ b₂ : Bool}
    (h₁ : tarskiIter w denote j n = Value.ofBool b₁)
    (h₂ : tarskiIter w denote k n = Value.ofBool b₂) : b₁ = b₂ := by
  have hmax : Value.ofBool b₁ = Value.ofBool b₂ := by
    rw [← tarskiIter_eq_of_ofBool w denote (le_max_left j k) h₁,
      tarskiIter_eq_of_ofBool w denote (le_max_right j k) h₂]
  exact Value.ofBool_injective hmax

/-- Kripke's grounded three-valued truth predicate `⨆_⊑ tarskiIter w denote k`. -/
noncomputable def kripkeTruthPredicate {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (n : Name) : Value := by
  classical
  exact if ∃ k, tarskiIter w denote k n = .true then .true
    else if ∃ k, tarskiIter w denote k n = .false then .false
    else .unknown

/-- Characterization of when `kripkeTruthPredicate w denote n = .true`. -/
theorem kripkeTruthPredicate_eq_true_iff {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (n : Name) :
    kripkeTruthPredicate w denote n = .true ↔ ∃ k, tarskiIter w denote k n = .true := by
  classical
  unfold kripkeTruthPredicate
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact (h1 h).elim
  · constructor
    · intro h; cases h
    · intro h; exact (h1 h).elim

/-- Characterization of when `kripkeTruthPredicate w denote n = .false`. -/
theorem kripkeTruthPredicate_eq_false_iff {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (n : Name) :
    kripkeTruthPredicate w denote n = .false ↔ ∃ k, tarskiIter w denote k n = .false := by
  classical
  unfold kripkeTruthPredicate
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · rintro ⟨k, hk⟩
      rcases h1 with ⟨j, hj⟩
      have hcontra := tarskiIter_consistent w denote (b₁ := true) (b₂ := false) hj hk
      cases hcontra
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact (h2 h).elim

/-- Characterization of when `kripkeTruthPredicate w denote n = .unknown`. -/
theorem kripkeTruthPredicate_eq_unknown_iff {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (n : Name) :
    kripkeTruthPredicate w denote n = .unknown ↔ ∀ k, tarskiIter w denote k n = .unknown := by
  classical
  unfold kripkeTruthPredicate
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro hall; rcases h1 with ⟨k, hk⟩; rw [hall k] at hk; cases hk
  · constructor
    · intro h; cases h
    · intro hall; rcases h2 with ⟨k, hk⟩; rw [hall k] at hk; cases hk
  · constructor
    · intro _ k
      cases h : tarskiIter w denote k n
      · exact (h1 ⟨k, h⟩).elim
      · exact (h2 ⟨k, h⟩).elim
      · rfl
    · intro _; rfl

private theorem tarskiIter_infoLE_kripke {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (k : ℕ) (n : Name) :
    tarskiIter w denote k n ⊑ kripkeTruthPredicate w denote n := by
  cases h : tarskiIter w denote k n
  · rw [(kripkeTruthPredicate_eq_true_iff w denote n).mpr ⟨k, h⟩]; exact Value.InfoLE.refl .true
  · rw [(kripkeTruthPredicate_eq_false_iff w denote n).mpr ⟨k, h⟩]; exact Value.InfoLE.refl .false
  · exact Value.unknown_infoLE _

private theorem evalTruthFormula_kripke_stabilizes {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) (φ : TruthFormula Atom Name) :
    ∃ K : ℕ, ∀ k ≥ K,
      evalTruthFormula w (tarskiIter w denote k) φ =
      evalTruthFormula w (kripkeTruthPredicate w denote) φ := by
  induction φ with
  | atom a => exact ⟨0, fun _ _ ↦ rfl⟩
  | truthOf n =>
    cases h : kripkeTruthPredicate w denote n with
    | true =>
      obtain ⟨K, hK⟩ := (kripkeTruthPredicate_eq_true_iff w denote n).mp h
      refine ⟨K, fun k hk ↦ ?_⟩
      simp only [evalTruthFormula_truthOf, h]
      exact tarskiIter_eq_of_ofBool w denote hk (b := true) hK
    | false =>
      obtain ⟨K, hK⟩ := (kripkeTruthPredicate_eq_false_iff w denote n).mp h
      refine ⟨K, fun k hk ↦ ?_⟩
      simp only [evalTruthFormula_truthOf, h]
      exact tarskiIter_eq_of_ofBool w denote hk (b := false) hK
    | unknown =>
      have hall := (kripkeTruthPredicate_eq_unknown_iff w denote n).mp h
      refine ⟨0, fun k _ ↦ ?_⟩
      simp only [evalTruthFormula_truthOf, h]
      exact hall k
  | not φ ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨K, fun k hk ↦ by simp [hK k hk]⟩
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨K₁, h₁⟩ := ih₁
    obtain ⟨K₂, h₂⟩ := ih₂
    exact ⟨max K₁ K₂, fun k hk ↦ by
      simp [h₁ k (le_trans (le_max_left K₁ K₂) hk), h₂ k (le_trans (le_max_right K₁ K₂) hk)]⟩
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨K₁, h₁⟩ := ih₁
    obtain ⟨K₂, h₂⟩ := ih₂
    exact ⟨max K₁ K₂, fun k hk ↦ by
      simp [h₁ k (le_trans (le_max_left K₁ K₂) hk), h₂ k (le_trans (le_max_right K₁ K₂) hk)]⟩

/-- **Three-Valued Convention T Fixed-Point Theorem** (`main.tex:238-265`):
`kripkeTruthPredicate w denote` satisfies Tarski's Convention T for every named sentence,
including arbitrary self-referential sentences such as the Liar and the truth-teller. -/
theorem kripkeTruthPredicate_satisfiesConventionT {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) :
    SatisfiesConventionT w denote (kripkeTruthPredicate w denote) := by
  intro n
  obtain ⟨K, hK⟩ := evalTruthFormula_kripke_stabilizes w denote (denote n)
  have hstep : tarskiIter w denote (K + 1) n =
      evalTruthFormula w (kripkeTruthPredicate w denote) (denote n) := hK K le_rfl
  have hle₁ : evalTruthFormula w (kripkeTruthPredicate w denote) (denote n) ⊑
      kripkeTruthPredicate w denote n := by
    rw [← hstep]
    exact tarskiIter_infoLE_kripke w denote (K + 1) n
  have hle₂ : kripkeTruthPredicate w denote n ⊑
      evalTruthFormula w (kripkeTruthPredicate w denote) (denote n) := by
    cases h : kripkeTruthPredicate w denote n with
    | unknown => exact Value.unknown_infoLE _
    | true =>
      obtain ⟨j, hj⟩ := (kripkeTruthPredicate_eq_true_iff w denote n).mp h
      have hbig : tarskiIter w denote (max j K + 1) n = .true :=
        tarskiIter_eq_of_ofBool w denote (le_trans (le_max_left j K) (Nat.le_succ _))
          (b := true) hj
      have hst : tarskiIter w denote (max j K + 1) n =
          evalTruthFormula w (kripkeTruthPredicate w denote) (denote n) :=
        hK (max j K) (le_max_right j K)
      rw [← hst, hbig]
      exact Value.InfoLE.refl .true
    | false =>
      obtain ⟨j, hj⟩ := (kripkeTruthPredicate_eq_false_iff w denote n).mp h
      have hbig : tarskiIter w denote (max j K + 1) n = .false :=
        tarskiIter_eq_of_ofBool w denote (le_trans (le_max_left j K) (Nat.le_succ _))
          (b := false) hj
      have hst : tarskiIter w denote (max j K + 1) n =
          evalTruthFormula w (kripkeTruthPredicate w denote) (denote n) :=
        hK (max j K) (le_max_right j K)
      rw [← hst, hbig]
      exact Value.InfoLE.refl .false
  exact Value.InfoLE.antisymm hle₂ hle₁

/-- `kripkeTruthPredicate w denote` is the least Convention-T truth predicate in `⊑`. -/
theorem kripkeTruthPredicate_le_conventionT {Atom Name : Type*} (w : Atom → Value)
    (denote : Name → TruthFormula Atom Name) {T : Name → Value}
    (hT : SatisfiesConventionT w denote T) (n : Name) :
    kripkeTruthPredicate w denote n ⊑ T n := by
  have hiter : ∀ k m, tarskiIter w denote k m ⊑ T m := by
    intro k
    induction k with
    | zero => intro m; exact Value.unknown_infoLE (T m)
    | succ k ih =>
      intro m
      have hm := hT m
      rw [tarskiIter_succ, hm]
      exact evalTruthFormula_infoLE_mono w ih (denote m)
  cases h : kripkeTruthPredicate w denote n with
  | unknown => exact Value.unknown_infoLE (T n)
  | true =>
    obtain ⟨k, hk⟩ := (kripkeTruthPredicate_eq_true_iff w denote n).mp h
    simpa [hk] using hiter k n
  | false =>
    obtain ⟨k, hk⟩ := (kripkeTruthPredicate_eq_false_iff w denote n).mp h
    simpa [hk] using hiter k n

/-- **The Liar Paradox in Three-Valued Convention T** (eq. (14), `main.tex:247-258`):
for any sentence `s` denoting `¬ True(s)`, EVERY three-valued truth predicate `T` satisfying
Convention T assigns `T s = .unknown`. -/
theorem conventionT_liar_eq_unknown {Atom Name : Type*} {w : Atom → Value}
    {denote : Name → TruthFormula Atom Name} {T : Name → Value}
    (hT : SatisfiesConventionT w denote T) {s : Name}
    (hs : denote s = .not (.truthOf s)) :
    T s = .unknown := by
  have heq : T s = (T s)ᶜ := by
    have := hT s
    simpa [hs] using this
  exact (kleene_frule_eq_iff_unknown (T s)).mp heq

/-- **The Truth-Teller in Kripke-Kleene Semantics** (eq. (15), `main.tex:259-265`):
for any sentence `u` denoting `True(u)`, every finite iteration leaves `u` at `.unknown`,
and the grounded Kripke-Kleene truth predicate assigns `kripkeTruthPredicate w denote u = .unknown`.
-/
theorem kripkeTruthPredicate_truthTeller_unknown {Atom Name : Type*} {w : Atom → Value}
    {denote : Name → TruthFormula Atom Name} {u : Name}
    (hu : denote u = .truthOf u) :
    (∀ k, tarskiIter w denote k u = .unknown) ∧
    kripkeTruthPredicate w denote u = .unknown := by
  have hall : ∀ k, tarskiIter w denote k u = .unknown := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [hu, ih]
  exact ⟨hall, (kripkeTruthPredicate_eq_unknown_iff w denote u).mpr hall⟩

/-- Grounded empirical sentences (such as "snow is white", `main.tex:244`) inherit their exact
world truth value under Convention T. -/
theorem conventionT_grounded_atom {Atom Name : Type*} {w : Atom → Value}
    {denote : Name → TruthFormula Atom Name} {T : Name → Value}
    (hT : SatisfiesConventionT w denote T) {x : Name} {a : Atom}
    (hx : denote x = .atom a) :
    T x = w a := by
  simpa [hx] using hT x

/-- Sample four-sentence language for Section 4 (`main.tex:241-265`):
`0` is "snow is white" (`.atom true`), `1` is "snow is black" (`.atom false`),
`2` is the Liar sentence `s` (`¬ True(s)`), and `3` is the truth-teller `u` (`True(u)`). -/
def sampleTarskiDenote : Fin 4 → TruthFormula Bool (Fin 4)
  | ⟨0, _⟩ => .atom true
  | ⟨1, _⟩ => .atom false
  | ⟨2, _⟩ => .not (.truthOf 2)
  | ⟨3, _⟩ => .truthOf 3

/-- Concrete unconditional non-vacuity witness for Section 4 (`main.tex:241-265`):
`kripkeTruthPredicate Value.ofBool sampleTarskiDenote` satisfies Convention T with `.true` on
"snow is white", `.false` on "snow is black", and `.unknown` on both the Liar and truth-teller;
moreover, the truth-teller also admits non-minimal `.true` and `.false` Convention-T models
while the Liar remains `.unknown` in all of them. -/
theorem tarski_snow_liar_truthTeller_witness :
    SatisfiesConventionT Value.ofBool sampleTarskiDenote
      (kripkeTruthPredicate Value.ofBool sampleTarskiDenote) ∧
    kripkeTruthPredicate Value.ofBool sampleTarskiDenote 0 = .true ∧
    kripkeTruthPredicate Value.ofBool sampleTarskiDenote 1 = .false ∧
    kripkeTruthPredicate Value.ofBool sampleTarskiDenote 2 = .unknown ∧
    kripkeTruthPredicate Value.ofBool sampleTarskiDenote 3 = .unknown ∧
    (∃ T' : Fin 4 → Value, SatisfiesConventionT Value.ofBool sampleTarskiDenote T' ∧
      T' 3 = .true ∧ T' 2 = .unknown) ∧
    (∃ T'' : Fin 4 → Value, SatisfiesConventionT Value.ofBool sampleTarskiDenote T'' ∧
      T'' 3 = .false ∧ T'' 2 = .unknown) := by
  have hT : SatisfiesConventionT Value.ofBool sampleTarskiDenote
      (kripkeTruthPredicate Value.ofBool sampleTarskiDenote) :=
    kripkeTruthPredicate_satisfiesConventionT Value.ofBool sampleTarskiDenote
  have h0 : kripkeTruthPredicate Value.ofBool sampleTarskiDenote 0 = .true :=
    conventionT_grounded_atom hT (x := 0) (a := true) rfl
  have h1 : kripkeTruthPredicate Value.ofBool sampleTarskiDenote 1 = .false :=
    conventionT_grounded_atom hT (x := 1) (a := false) rfl
  have h2 : kripkeTruthPredicate Value.ofBool sampleTarskiDenote 2 = .unknown :=
    conventionT_liar_eq_unknown hT (s := 2) rfl
  have h3 : kripkeTruthPredicate Value.ofBool sampleTarskiDenote 3 = .unknown :=
    (kripkeTruthPredicate_truthTeller_unknown (w := Value.ofBool)
      (denote := sampleTarskiDenote) (u := 3) rfl).2
  refine ⟨hT, h0, h1, h2, h3, ?_, ?_⟩
  · refine ⟨fun n ↦ match n with
      | ⟨0, _⟩ => .true | ⟨1, _⟩ => .false | ⟨2, _⟩ => .unknown | ⟨3, _⟩ => .true,
      ?_, rfl, rfl⟩
    intro ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  · refine ⟨fun n ↦ match n with
      | ⟨0, _⟩ => .true | ⟨1, _⟩ => .false | ⟨2, _⟩ => .unknown | ⟨3, _⟩ => .false,
      ?_, rfl, rfl⟩
    intro ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

end Papers.arxiv_1509_08003
