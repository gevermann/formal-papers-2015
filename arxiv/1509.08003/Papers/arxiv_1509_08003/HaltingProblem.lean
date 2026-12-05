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
public import Mathlib.Computability.Halting

/-!
# The Halting Problem: Refutation of Section 5 and Three-Valued Analyzers

This module formalizes Section 5 (`sec:halting`, `main.tex:268-319`, equations (16)-(17) and
Listing 1) of Timothy J. Armstrong, *Avoiding Contradictions in the Paradoxes, the Halting
Problem, and Diagonalization* (`arXiv:1509.08003`).

## Formalization scope (refutation of Section 5 and sound three-valued analysis)

In Section 5 (`main.tex:271-318`), the paper considers Davis, Sigal, and Weyuker's (1994) proof
by contradiction that no total `{0, 1}`-valued computable program `HALT(x, y)` satisfies eq. (17)
(`main.tex:284-291`) and asserts (`main.tex:318`) that this proof is invalid because eq. (16)
(`HALT(y₀, y₀) ↔ ¬ HALT(y₀, y₀)`) has the form `f ↔ ¬ f`.

Under the paper's own specification eq. (17), `HALT` is assumed to be a **total** `{0, 1}`-valued
computable function. As already noted in Section 3 (`main.tex:208`), `f ↔ ¬ f` IS a genuine
contradiction whenever `f` is restricted to two definite values. This module:

1. **Formally refutes the Section 5 invalidity claim** (`not_exists_totalHaltingDecider`),
   executing Davis-Sigal-Weyuker's exact diagonal program `P` (Listing 1, `main.tex:295-307`) on
   `Mathlib`'s canonical `Nat.Partrec.Code` model, and also recalls upstream halting uncomputability
   from `Mathlib.Computability.Halting`.
2. **Formalizes the valid three-valued / partial content of Section 5**: any sound *partial*
   computable halting analyzer (`IsSoundPartialHaltingAnalyzer`) diverges (takes the Kleene
   `.unknown` / recursive truth value) on its own diagonal program `y₀`, and any sound *total
   three-valued* computable analyzer (`IsSoundThreeValuedHaltingAnalyzer`, outputting `.true`,
   `.false`, or `.unknown`) is forced to output `.unknown` on both a genuinely halting program
   and a genuinely non-halting program.

## Main definitions

- `IsTotalHaltingDecider`: exact formalization of eq. (17) (`main.tex:284-291`) on
  `Nat.Partrec.Code`.
- `dswDiagonalProg`: Davis-Sigal-Weyuker's program `P` from Listing 1 (`main.tex:295-307`).
- `IsSoundPartialHaltingAnalyzer`, `dswPartialDiag`: sound partial computable halting analyzers
  and their self-diagonalizing program.
- `IsSoundThreeValuedHaltingAnalyzer`: sound total computable analyzers returning
  `Cslib.Logic.Kleene.Value`.
- `divergingCode`, `samplePartialHalting`, `sampleThreeValuedHalting`: concrete non-degenerate
  witnesses inhabiting all three output behaviors.

## Main results

- `dsw_self_application_biconditional`: derives eq. (16) (`halt y₀ y₀ = 1 ↔ halt y₀ y₀ ≠ 1`)
  from `IsTotalHaltingDecider halt`.
- `not_exists_totalHaltingDecider`: formal refutation of `main.tex:318`, proving under
  standard Lean axioms that no total `{0, 1}`-valued computable halting decider exists.
- `halting_problem_uncomputable`: upstream uncomputability recall from
  `Mathlib.Computability.Halting`.
- `partialHaltingAnalyzer_diverges_on_diag`: every sound partial halting analyzer diverges on
  its own diagonal program `y₀` (and `P(y₀)` itself does not halt).
- `threeValuedHaltingAnalyzer_unknown_on_halting_program`,
  `threeValuedHaltingAnalyzer_unknown_on_diverging_program`: every sound total three-valued
  halting analyzer is forced to output `.unknown` on definite halting and non-halting programs.
-/

public section

namespace Papers.arxiv_1509_08003

open Cslib.Logic.Kleene
open scoped Cslib.Logic.Kleene.Value
open Nat.Partrec (Code)

/-! ### Exact formalization of eq. (17), Listing 1, and refutation of Section 5
(`main.tex:271-319`) -/

/-- Exact specification of `HALT(x, y)` from eq. (17) (`main.tex:284-291`): a total computable
function returning `1` if program `y` (encoded as `Nat.Partrec.Code`) halts on input `x`, and
`0` otherwise. -/
def IsTotalHaltingDecider (halt : ℕ → ℕ → ℕ) : Prop :=
  Computable₂ halt ∧
  (∀ x y, halt x y = 0 ∨ halt x y = 1) ∧
  ∀ x (c : Code), halt x (Encodable.encode c) = 1 ↔ (c.eval x).Dom

/-- Davis, Sigal, and Weyuker's diagonal program `P` (Listing 1, `main.tex:295-307`):
`A: if (HALT(x, x)) goto A; return 0;`. -/
def dswDiagonalProg (halt : ℕ → ℕ → ℕ) (x : ℕ) : Part ℕ :=
  cond (halt x x == 1) Part.none (Part.some 0)

/-- The halting condition of `dswDiagonalProg`: it halts on `x` iff `halt x x ≠ 1`. -/
theorem dswDiagonalProg_dom_iff (halt : ℕ → ℕ → ℕ) (x : ℕ) :
    (dswDiagonalProg halt x).Dom ↔ halt x x ≠ 1 := by
  unfold dswDiagonalProg
  by_cases h : halt x x = 1
  · simp [h]
  · simp [h]

/-- Whenever `halt` is computable, `dswDiagonalProg halt` is partial recursive (`Nat.Partrec`). -/
theorem dswDiagonalProg_partrec {halt : ℕ → ℕ → ℕ} (hhalt : Computable₂ halt) :
    Nat.Partrec (dswDiagonalProg halt) := by
  have hdiag : Computable (fun x : ℕ ↦ halt x x) :=
    hhalt.comp Computable.id Computable.id
  have hcond : Computable (fun x : ℕ ↦ (halt x x == 1)) :=
    Primrec.beq.to_comp.comp hdiag (Computable.const 1)
  have hpart : Partrec (dswDiagonalProg halt) :=
    Partrec.cond hcond Partrec.none (Computable.const 0).partrec
  exact Partrec.nat_iff.mp hpart

/-- Derivation of eq. (16) (`main.tex:274, 312`): from any `IsTotalHaltingDecider halt`, there
exists a program code `c₀` computing `dswDiagonalProg halt` such that its program number
`y₀ = encode c₀` satisfies `halt y₀ y₀ = 1 ↔ halt y₀ y₀ ≠ 1`. -/
theorem dsw_self_application_biconditional {halt : ℕ → ℕ → ℕ}
    (h : IsTotalHaltingDecider halt) :
    ∃ c₀ : Code, c₀.eval = dswDiagonalProg halt ∧
      (halt (Encodable.encode c₀) (Encodable.encode c₀) = 1 ↔
        halt (Encodable.encode c₀) (Encodable.encode c₀) ≠ 1) := by
  rcases h with ⟨hcomp, _, hspec⟩
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.mp (dswDiagonalProg_partrec hcomp)
  refine ⟨c₀, hc₀, ?_⟩
  rw [hspec (Encodable.encode c₀) c₀, hc₀, dswDiagonalProg_dom_iff]

/-- **Refutation of Section 5 (`main.tex:271-319`, eqs. (16)-(17), line 318)**:
Under the paper's own specification eq. (17), Davis-Sigal-Weyuker's proof by contradiction via
eq. (16) IS valid: no total `{0, 1}`-valued computable halting decider exists. -/
theorem not_exists_totalHaltingDecider :
    ¬ ∃ halt : ℕ → ℕ → ℕ, IsTotalHaltingDecider halt := by
  rintro ⟨halt, h⟩
  obtain ⟨c₀, _, hiff⟩ := dsw_self_application_biconditional h
  exact (fun h1 ↦ hiff.mp h1 h1) (hiff.mpr fun h1 ↦ hiff.mp h1 h1)

/-- Upstream recall from `Mathlib.Computability.Halting`: the halting predicate on
`Nat.Partrec.Code` is not computable for any fixed input `n`. -/
theorem halting_problem_uncomputable (n : ℕ) :
    ¬ ComputablePred fun c : Code ↦ (c.eval n).Dom :=
  ComputablePred.halting_problem n

/-! ### Concrete halting and diverging program codes (for non-vacuity witnesses) -/

/-- Concrete diverging program code (`rfind'` searching for `0` in constant `1`). -/
def divergingCode : Code := Code.rfind' (Code.const 1)

/-- `divergingCode` never halts on any input `x : ℕ`. -/
theorem divergingCode_not_dom (x : ℕ) : ¬ (divergingCode.eval x).Dom := by
  intro hdom
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
  unfold divergingCode at hv
  rw [Code.eval, Nat.unpaired] at hv
  rw [Part.mem_map_iff] at hv
  rcases hv with ⟨n, hn, _⟩
  have htrue := Nat.rfind_spec hn
  rw [Code.eval_const] at htrue
  simp at htrue

/-- `Code.zero` halts on every input `x : ℕ`. -/
private theorem zeroCode_dom (x : ℕ) : (Code.zero.eval x).Dom :=
  trivial

/-- `Code.zero` and `divergingCode` are distinct program codes. -/
private theorem zeroCode_ne_divergingCode : Code.zero ≠ divergingCode := by
  intro h
  have := divergingCode_not_dom 0
  rw [← h] at this
  exact this (zeroCode_dom 0)

private theorem idCode_ne_zero : Code.id ≠ Code.zero := by
  intro h
  have h1 : (1 : ℕ) ∈ Code.id.eval 1 := by simp [Code.eval_id]
  rw [h, Code.eval] at h1
  have h0 : (1 : ℕ) = 0 := Part.mem_some_iff.mp h1
  omega

private theorem idCode_ne_divergingCode : Code.id ≠ divergingCode := by
  intro h
  have hdom : (Code.id.eval 0).Dom := by simp [Code.eval_id]
  rw [h] at hdom
  exact divergingCode_not_dom 0 hdom

/-! ### Sound partial halting analyzers (valid 3-valued / recursive insight of Section 5) -/

/-- A sound partial computable halting analyzer `halt : ℕ → ℕ →. Bool`: whenever it terminates
with `true`, the program halts; whenever it terminates with `false`, the program diverges; and
it is permitted to diverge (Kleene `.unknown` / recursive behavior) on hard inputs. -/
def IsSoundPartialHaltingAnalyzer (halt : ℕ → ℕ →. Bool) : Prop :=
  Partrec₂ halt ∧
  ∀ x (c : Code),
    (true ∈ halt x (Encodable.encode c) → (c.eval x).Dom) ∧
    (false ∈ halt x (Encodable.encode c) → ¬ (c.eval x).Dom)

/-- Partial-analyzer version of Davis-Sigal-Weyuker's diagonal program `P` (`main.tex:314-316`):
it calls `halt(x, x)`, loops if `halt(x, x)` returns `true`, and returns `0` if `halt(x, x)`
returns `false` (diverging if `halt(x, x)` itself diverges). -/
def dswPartialDiag (halt : ℕ → ℕ →. Bool) (x : ℕ) : Part ℕ :=
  (halt x x).bind fun b ↦ cond b Part.none (Part.some 0)

/-- `dswPartialDiag halt` is partial recursive whenever `halt` is `Partrec₂`. -/
theorem dswPartialDiag_partrec {halt : ℕ → ℕ →. Bool} (hhalt : Partrec₂ halt) :
    Nat.Partrec (dswPartialDiag halt) := by
  have hdiag : Partrec (fun x : ℕ ↦ halt x x) :=
    hhalt.comp Computable.id Computable.id
  have hbranch : Partrec₂ (fun (_ : ℕ) (b : Bool) ↦ cond b (Part.none : Part ℕ) (Part.some 0)) :=
    Partrec.cond Computable.snd Partrec.none (Computable.const 0).partrec
  exact Partrec.nat_iff.mp (Partrec.bind hdiag hbranch)

/-- **Soundness of Armstrong's divergence observation for partial analyzers (`main.tex:314-316`)**:
for every sound partial computable halting analyzer `halt`, its Davis-Sigal-Weyuker diagonal
program `c₀` (`y₀ = encode c₀`) forces `halt(y₀, y₀)` to diverge (corresponding to the recursive
truth value `.unknown`), and consequently `c₀(y₀)` itself does not halt. -/
theorem partialHaltingAnalyzer_diverges_on_diag {halt : ℕ → ℕ →. Bool}
    (h : IsSoundPartialHaltingAnalyzer halt) :
    ∃ c₀ : Code, c₀.eval = dswPartialDiag halt ∧
      ¬ (halt (Encodable.encode c₀) (Encodable.encode c₀)).Dom ∧
      ¬ (c₀.eval (Encodable.encode c₀)).Dom := by
  rcases h with ⟨hpart, hsound⟩
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.mp (dswPartialDiag_partrec hpart)
  have hnotdom : ¬ (halt (Encodable.encode c₀) (Encodable.encode c₀)).Dom := by
    intro hdom
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
    cases b with
    | true =>
      have hc0dom : (c₀.eval (Encodable.encode c₀)).Dom := (hsound _ c₀).1 hb
      rw [hc₀, dswPartialDiag] at hc0dom
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hc0dom
      rw [Part.mem_bind_iff] at hv
      rcases hv with ⟨b', hb', hcond⟩
      have hb'eq : b' = true := Part.mem_unique hb' hb
      subst hb'eq
      simp at hcond
    | false =>
      have hc0ndom : ¬ (c₀.eval (Encodable.encode c₀)).Dom := (hsound _ c₀).2 hb
      apply hc0ndom
      rw [hc₀, dswPartialDiag]
      refine Part.dom_iff_mem.mpr ⟨0, Part.mem_bind_iff.mpr ⟨false, hb, by simp⟩⟩
  refine ⟨c₀, hc₀, hnotdom, ?_⟩
  intro hc0dom
  rw [hc₀, dswPartialDiag] at hc0dom
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hc0dom
  rw [Part.mem_bind_iff] at hv
  rcases hv with ⟨b, hb, _⟩
  exact hnotdom (Part.dom_iff_mem.mpr ⟨b, hb⟩)

/-- Concrete non-degenerate partial halting analyzer deciding `Code.zero` (`true`),
`divergingCode` (`false`), and diverging elsewhere. -/
def samplePartialHalting (_x y : ℕ) : Part Bool :=
  cond (y == Encodable.encode Code.zero) (Part.some true)
    (cond (y == Encodable.encode divergingCode) (Part.some false) Part.none)

/-- Unconditional non-vacuity witness for `IsSoundPartialHaltingAnalyzer` realizing `true`,
`false`, and divergence (`¬ Dom`). -/
theorem partialHaltingAnalyzer_nonvacuity :
    IsSoundPartialHaltingAnalyzer samplePartialHalting ∧
    true ∈ samplePartialHalting 0 (Encodable.encode Code.zero) ∧
    false ∈ samplePartialHalting 0 (Encodable.encode divergingCode) ∧
    ¬ (samplePartialHalting 0 (Encodable.encode Code.id)).Dom := by
  have hpart : Partrec₂ samplePartialHalting := by
    have hc1 : Computable (fun p : ℕ × ℕ ↦ p.2 == Encodable.encode Code.zero) :=
      Primrec.beq.to_comp.comp Computable.snd (Computable.const (Encodable.encode Code.zero))
    have hc2 : Computable (fun p : ℕ × ℕ ↦ p.2 == Encodable.encode divergingCode) :=
      Primrec.beq.to_comp.comp Computable.snd (Computable.const (Encodable.encode divergingCode))
    exact Partrec.cond hc1 (Computable.const true).partrec
      (Partrec.cond hc2 (Computable.const false).partrec Partrec.none)
  have hsound : IsSoundPartialHaltingAnalyzer samplePartialHalting := by
    refine ⟨hpart, fun x c ↦ ⟨?_, ?_⟩⟩
    · intro hmem
      unfold samplePartialHalting at hmem
      by_cases h0 : c = Code.zero
      · rw [h0]; exact zeroCode_dom x
      · have hb0 : (Encodable.encode c == Encodable.encode Code.zero) = false :=
          beq_eq_false_iff_ne.mpr fun h ↦ h0 (Encodable.encode_injective h)
        rw [hb0, Bool.cond_false] at hmem
        by_cases h1 : c = divergingCode
        · simp [h1] at hmem
        · have hb1 : (Encodable.encode c == Encodable.encode divergingCode) = false :=
            beq_eq_false_iff_ne.mpr fun h ↦ h1 (Encodable.encode_injective h)
          simp [hb1] at hmem
    · intro hmem
      unfold samplePartialHalting at hmem
      by_cases h0 : c = Code.zero
      · simp [h0] at hmem
      · have hb0 : (Encodable.encode c == Encodable.encode Code.zero) = false :=
          beq_eq_false_iff_ne.mpr fun h ↦ h0 (Encodable.encode_injective h)
        rw [hb0, Bool.cond_false] at hmem
        by_cases h1 : c = divergingCode
        · rw [h1]; exact divergingCode_not_dom x
        · have hb1 : (Encodable.encode c == Encodable.encode divergingCode) = false :=
            beq_eq_false_iff_ne.mpr fun h ↦ h1 (Encodable.encode_injective h)
          simp [hb1] at hmem
  refine ⟨hsound, ?_, ?_, ?_⟩
  · simp [samplePartialHalting]
  · simp [samplePartialHalting, beq_iff_eq, zeroCode_ne_divergingCode.symm]
  · simp [samplePartialHalting, beq_iff_eq, idCode_ne_zero, idCode_ne_divergingCode]

/-! ### Sound total three-valued halting analyzers (`main.tex:125, 316-318`) -/

/-- A sound total computable three-valued halting analyzer returning `Cslib.Logic.Kleene.Value`
(computed via the canonical equivalence `Value.toOption : Value ≃ Option Bool`): `.true` implies
halting, `.false` implies non-halting, and `.unknown` marks abstention ("recursive"). -/
def IsSoundThreeValuedHaltingAnalyzer (halt : ℕ → ℕ → Value) : Prop :=
  Computable₂ (fun x y ↦ Value.toOption (halt x y)) ∧
  ∀ x (c : Code),
    (halt x (Encodable.encode c) = .true → (c.eval x).Dom) ∧
    (halt x (Encodable.encode c) = .false → ¬ (c.eval x).Dom)

/-- Even if a total computable halting analyzer may output a third value `.unknown` ("recursive"),
any sound analyzer is forced to output `.unknown` on a genuinely **halting** diagonal program. -/
theorem threeValuedHaltingAnalyzer_unknown_on_halting_program {halt : ℕ → ℕ → Value}
    (h : IsSoundThreeValuedHaltingAnalyzer halt) :
    ∃ c₁ : Code,
      halt (Encodable.encode c₁) (Encodable.encode c₁) = .unknown ∧
      (c₁.eval (Encodable.encode c₁)).Dom := by
  rcases h with ⟨hcomp, hsound⟩
  let f : ℕ →. ℕ := fun x ↦ cond (Value.toOption (halt x x) == some true) Part.none (Part.some 0)
  have hf : Nat.Partrec f := by
    have hdiag : Computable (fun x : ℕ ↦ Value.toOption (halt x x)) :=
      hcomp.comp Computable.id Computable.id
    have hcRaw : Computable (fun x : ℕ ↦
        @BEq.beq (Option Bool) instBEqOfDecidableEq (Value.toOption (halt x x)) (some true)) :=
      Primrec.beq.to_comp.comp hdiag (Computable.const (some true))
    have hc : Computable (fun x : ℕ ↦ Value.toOption (halt x x) == some true) :=
      hcRaw.of_eq fun x ↦ by cases halt x x <;> rfl
    exact Partrec.nat_iff.mp (Partrec.cond hc Partrec.none (Computable.const 0).partrec)
  obtain ⟨c₁, hc₁⟩ := Code.exists_code.mp hf
  refine ⟨c₁, ?_, ?_⟩
  · cases hv : halt (Encodable.encode c₁) (Encodable.encode c₁) with
    | unknown => rfl
    | true =>
      have hdom : (c₁.eval (Encodable.encode c₁)).Dom := (hsound _ c₁).1 hv
      rw [hc₁] at hdom
      simp [f, hv] at hdom
    | false =>
      exfalso
      have hndom : ¬ (c₁.eval (Encodable.encode c₁)).Dom := (hsound _ c₁).2 hv
      apply hndom
      rw [hc₁]
      simp [f, hv]
  · cases hv : halt (Encodable.encode c₁) (Encodable.encode c₁) with
    | true => exact (hsound _ c₁).1 hv
    | false =>
      rw [hc₁]
      simp [f, hv]
    | unknown =>
      rw [hc₁]
      simp [f, hv]

/-- Symmetrically, every sound total computable three-valued halting analyzer is forced to output
`.unknown` on a genuinely **non-halting** diagonal program. -/
theorem threeValuedHaltingAnalyzer_unknown_on_diverging_program {halt : ℕ → ℕ → Value}
    (h : IsSoundThreeValuedHaltingAnalyzer halt) :
    ∃ c₂ : Code,
      halt (Encodable.encode c₂) (Encodable.encode c₂) = .unknown ∧
      ¬ (c₂.eval (Encodable.encode c₂)).Dom := by
  rcases h with ⟨hcomp, hsound⟩
  let g : ℕ →. ℕ := fun x ↦ cond (Value.toOption (halt x x) == some false) (Part.some 0) Part.none
  have hg : Nat.Partrec g := by
    have hdiag : Computable (fun x : ℕ ↦ Value.toOption (halt x x)) :=
      hcomp.comp Computable.id Computable.id
    have hcRaw : Computable (fun x : ℕ ↦
        @BEq.beq (Option Bool) instBEqOfDecidableEq (Value.toOption (halt x x)) (some false)) :=
      Primrec.beq.to_comp.comp hdiag (Computable.const (some false))
    have hc : Computable (fun x : ℕ ↦ Value.toOption (halt x x) == some false) :=
      hcRaw.of_eq fun x ↦ by cases halt x x <;> rfl
    exact Partrec.nat_iff.mp (Partrec.cond hc (Computable.const 0).partrec Partrec.none)
  obtain ⟨c₂, hc₂⟩ := Code.exists_code.mp hg
  refine ⟨c₂, ?_, ?_⟩
  · cases hv : halt (Encodable.encode c₂) (Encodable.encode c₂) with
    | unknown => rfl
    | true =>
      have hdom : (c₂.eval (Encodable.encode c₂)).Dom := (hsound _ c₂).1 hv
      rw [hc₂] at hdom
      simp [g, hv] at hdom
    | false =>
      exfalso
      have hndom : ¬ (c₂.eval (Encodable.encode c₂)).Dom := (hsound _ c₂).2 hv
      apply hndom
      rw [hc₂]
      simp [g, hv]
  · cases hv : halt (Encodable.encode c₂) (Encodable.encode c₂) with
    | true =>
      rw [hc₂]
      simp [g, hv]
    | false => exact (hsound _ c₂).2 hv
    | unknown =>
      rw [hc₂]
      simp [g, hv]

/-- Concrete non-degenerate total three-valued halting analyzer returning `.true` on `Code.zero`,
`.false` on `divergingCode`, and `.unknown` elsewhere. -/
def sampleThreeValuedHalting (_x y : ℕ) : Value :=
  if y = Encodable.encode Code.zero then .true
  else if y = Encodable.encode divergingCode then .false
  else .unknown

/-- Unconditional non-vacuity witness for `IsSoundThreeValuedHaltingAnalyzer` hitting all three
truth values `.true`, `.false`, and `.unknown`. -/
theorem threeValuedHaltingAnalyzer_nonvacuity :
    IsSoundThreeValuedHaltingAnalyzer sampleThreeValuedHalting ∧
    sampleThreeValuedHalting 0 (Encodable.encode Code.zero) = .true ∧
    sampleThreeValuedHalting 0 (Encodable.encode divergingCode) = .false ∧
    sampleThreeValuedHalting 0 (Encodable.encode Code.id) = .unknown := by
  have hcomp : Computable₂ (fun x y ↦ Value.toOption (sampleThreeValuedHalting x y)) := by
    have hc1 : Computable (fun p : ℕ × ℕ ↦ p.2 == Encodable.encode Code.zero) :=
      Primrec.beq.to_comp.comp Computable.snd (Computable.const (Encodable.encode Code.zero))
    have hc2 : Computable (fun p : ℕ × ℕ ↦ p.2 == Encodable.encode divergingCode) :=
      Primrec.beq.to_comp.comp Computable.snd (Computable.const (Encodable.encode divergingCode))
    have hraw : Computable (fun p : ℕ × ℕ ↦
        cond (p.2 == Encodable.encode Code.zero) (some true)
          (cond (p.2 == Encodable.encode divergingCode) (some false) none)) :=
      Computable.cond hc1 (Computable.const (some true))
        (Computable.cond hc2 (Computable.const (some false)) (Computable.const none))
    refine hraw.of_eq fun p ↦ ?_
    dsimp only
    unfold sampleThreeValuedHalting
    by_cases h0 : p.2 = Encodable.encode Code.zero
    · simp [h0]
    · have hb0 : (p.2 == Encodable.encode Code.zero) = false := beq_eq_false_iff_ne.mpr h0
      rw [hb0, Bool.cond_false, ite_eq_right h0]
      by_cases h1 : p.2 = Encodable.encode divergingCode
      · simp [h1]
      · have hb1 : (p.2 == Encodable.encode divergingCode) = false := beq_eq_false_iff_ne.mpr h1
        rw [hb1, Bool.cond_false, ite_eq_right h1]
        rfl
  have hsound : IsSoundThreeValuedHaltingAnalyzer sampleThreeValuedHalting := by
    refine ⟨hcomp, fun x c ↦ ⟨?_, ?_⟩⟩
    · intro hval
      unfold sampleThreeValuedHalting at hval
      by_cases h0 : Encodable.encode c = Encodable.encode Code.zero
      · rw [Encodable.encode_injective h0]; exact zeroCode_dom x
      · rw [ite_eq_right h0] at hval
        by_cases h1 : Encodable.encode c = Encodable.encode divergingCode
        · rw [ite_eq_left h1] at hval; cases hval
        · rw [ite_eq_right h1] at hval; cases hval
    · intro hval
      unfold sampleThreeValuedHalting at hval
      by_cases h0 : Encodable.encode c = Encodable.encode Code.zero
      · rw [ite_eq_left h0] at hval; cases hval
      · rw [ite_eq_right h0] at hval
        by_cases h1 : Encodable.encode c = Encodable.encode divergingCode
        · rw [Encodable.encode_injective h1]; exact divergingCode_not_dom x
        · rw [ite_eq_right h1] at hval; cases hval
  refine ⟨hsound, ?_, ?_, ?_⟩
  · simp [sampleThreeValuedHalting]
  · simp [sampleThreeValuedHalting, zeroCode_ne_divergingCode.symm]
  · simp [sampleThreeValuedHalting, idCode_ne_zero, idCode_ne_divergingCode]

end Papers.arxiv_1509_08003
