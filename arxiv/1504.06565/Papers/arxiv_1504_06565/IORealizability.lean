module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Frey, "Realizability Toposes from
   Specifications", arXiv:1504.06565 (v1), https://arxiv.org/abs/1504.06565. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Papers.arxiv_1504_06565.Bisimulation
public import Papers.arxiv_1504_06565.Expressivity
public import Papers.arxiv_1504_06565.Realizability
public import Papers.arxiv_1504_06565.Syntax

import Mathlib.Computability.Halting
import Mathlib.Computability.RE
import Mathlib.Tactic
import Papers.arxiv_1504_06565.EffectiveSimulation

/-!
# I/O Krivine Realizability, Specification Poles, and Computability

This module formalizes Section 5.2 ("Krivine realizability with I/O", `arXiv:1504.06565v1`) of
Jonas Frey, *Realizability Toposes from Specifications*:

1. I/O poles `IsIOPole`, conversion `toKProcessSet` to Krivine process sets, the associated
   strict Boolean tripos `ioTriposOf` (Theorem 25), and its entailment order `ioTriposOf_le_iff`.
2. Characterization of consistent I/O poles (Lemma 26, `IsConsistentIOPole`,
   `isConsistentIOPole_iff_forall_hasIOConst`): an I/O pole is consistent iff every non-`.top`
   process in it contains an I/O constant (`HasIOConstProc`).
3. Poles from specifications (Lemma 27: `isIOPole_of_weakBisim_closed`,
   `isIOPole_of_weakBisim_pair_closed`, `isIOPole_iUnion`) and the specification examples:
   - `poleCp` (`cpProc_mem_poleCp`, `cpProc_reverses_false_true`, `cp'Proc_not_mem_poleCp`);
   - `poleCp'` (`cp'Proc_not_mem_poleCp'` on `[false]`) and repaired `poleCp'Bin`
     (`cp'Proc_mem_poleCp'Bin`);
   - `poleOf f` and `poleUnion F`.
4. Analysis of Theorem 28 (consistency, counterexample, and characterizations):
   - Consistency criterion `isConsistentIOPole_poleOf_iff`: `poleOf f` is consistent iff `f` is
     not totally undefined.
   - Disproof `theo_f_com_con_nonempty_counterexample` (`drainZeroProc`): `(poleOf f).Nonempty`
     does not imply `Nat.Partrec f` under weak implementation (`Implements`).
   - Characterizations: `nonempty_poleOf_iff` (extends to partial recursive `g`),
     `nonempty_poleOf_total_iff` (`Computable` for total `f`), and `strongPoleOf`
     (`nonempty_strongPoleOf_iff`).

All definitions and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1504_06565

universe u

/-! ## 1. I/O Poles and Triposes -/

/-- An I/O pole is a set of I/O processes backward-saturated under effect-free Krivine
reduction `KRed`. -/
def IsIOPole (pole : Set IOProc) : Prop :=
  ∀ ⦃t u : ClosedIOTerm⦄ ⦃π ρ : ClosedIOStack⦄,
    IOProc.pair u ρ ∈ pole → KRed (t, π) (u, ρ) → IOProc.pair t π ∈ pole

/-- Definitional expansion of `IsIOPole`. -/
theorem isIOPole_def (pole : Set IOProc) :
    IsIOPole pole =
      ∀ ⦃t u : ClosedIOTerm⦄ ⦃π ρ : ClosedIOStack⦄,
        IOProc.pair u ρ ∈ pole → KRed (t, π) (u, ρ) → IOProc.pair t π ∈ pole := by
  rfl

/-- Characterization of `IsIOPole`. -/
theorem isIOPole_iff (pole : Set IOProc) :
    IsIOPole pole ↔
      ∀ ⦃t u : ClosedIOTerm⦄ ⦃π ρ : ClosedIOStack⦄,
        IOProc.pair u ρ ∈ pole → KRed (t, π) (u, ρ) → IOProc.pair t π ∈ pole :=
  Iff.rfl

/-- Convert a set of I/O processes into a set of paired Krivine processes
`ClosedIOTerm × ClosedIOStack`. -/
def toKProcessSet (pole : Set IOProc) : Set (ClosedIOTerm × ClosedIOStack) :=
  { p | .pair p.1 p.2 ∈ pole }

/-- Definitional expansion of `toKProcessSet`. -/
theorem toKProcessSet_def (pole : Set IOProc) :
    toKProcessSet pole = { p : ClosedIOTerm × ClosedIOStack | IOProc.pair p.1 p.2 ∈ pole } := by
  rfl

/-- Membership characterization of `toKProcessSet`. -/
@[simp] theorem mem_toKProcessSet_iff (pole : Set IOProc) (p : ClosedIOTerm × ClosedIOStack) :
    p ∈ toKProcessSet pole ↔ IOProc.pair p.1 p.2 ∈ pole :=
  Iff.rfl

/-- Every I/O pole induces a Krivine `IsPole` on `ClosedIOTerm × ClosedIOStack`. -/
theorem IsIOPole.isPole {pole : Set IOProc} (hp : IsIOPole pole) :
    IsPole (toKProcessSet pole) := by
  rw [isPole_iff]
  rintro ⟨t, π⟩ ⟨u, ρ⟩ hq hred
  exact hp hq hred

/-- Backward closure of an I/O pole under multi-step Krivine reduction. -/
theorem IsIOPole.of_kreds {pole : Set IOProc} (hp : IsIOPole pole)
    {t u : ClosedIOTerm} {π ρ : ClosedIOStack}
    (hq : IOProc.pair u ρ ∈ pole) (hred : Relation.ReflTransGen KRed (t, π) (u, ρ)) :
    IOProc.pair t π ∈ pole :=
  hp.isPole.of_kreds hq hred

/-- The strict Boolean tripos associated with an I/O pole `pole`. -/
@[expose] noncomputable def ioTriposOf (pole : Set IOProc) (hp : IsIOPole pole) :
    CategoryTheory.StrictBooleanTripos.{u, u} :=
  ioTripos.{u} (toKProcessSet pole) hp.isPole

/-- Definitional expansion of `ioTriposOf`. -/
theorem ioTriposOf_def (pole : Set IOProc) (hp : IsIOPole pole) :
    ioTriposOf.{u} pole hp = ioTripos.{u} (toKProcessSet pole) hp.isPole := by
  rfl

/-- Characterization of the entailment preorder in `ioTriposOf`. -/
theorem ioTriposOf_le_iff (pole : Set IOProc) (hp : IsIOPole pole) {I : Type u}
    (φ ψ : (ioTriposOf.{u} pole hp).fiber I) :
    φ ≤ ψ ↔ Entails (toKProcessSet pole) IOProofLike I [φ] ψ :=
  ioTripos_le_iff (toKProcessSet pole) hp.isPole φ ψ

/-! ## 2. Consistency Criterion (Lemma 26) -/

/-- A process contains an I/O constant if it is `.pair t π` and either `t` or `π` contains at
least one of `read`, `writeZero`, `writeOne`, or `stop`. -/
def HasIOConstProc : IOProc → Prop
  | .pair t π => t.1.HasNoIO = false ∨ π.1.HasNoIO = false
  | .top => False

/-- Definitional expansion of `HasIOConstProc`. -/
theorem hasIOConstProc_def :
    HasIOConstProc = fun
      | .pair t π => t.1.HasNoIO = false ∨ π.1.HasNoIO = false
      | .top => False := by
  funext p; cases p <;> rfl

/-- Characterization of `HasIOConstProc` on `.pair`. -/
@[simp] theorem hasIOConstProc_pair (t : ClosedIOTerm) (π : ClosedIOStack) :
    HasIOConstProc (.pair t π) ↔ t.1.HasNoIO = false ∨ π.1.HasNoIO = false :=
  Iff.rfl

/-- `.top` has no I/O constants as a `.pair`. -/
@[simp] theorem hasIOConstProc_top : HasIOConstProc .top ↔ False :=
  Iff.rfl

/-- An I/O pole is consistent when no proof-like term (`IOProofLike`, i.e. free of I/O constants)
realizes falsity `⊥`. -/
def IsConsistentIOPole (pole : Set IOProc) : Prop :=
  IsConsistentPole (toKProcessSet pole) IOProofLike

/-- Definitional expansion of `IsConsistentIOPole`. -/
theorem isConsistentIOPole_def (pole : Set IOProc) :
    IsConsistentIOPole pole = IsConsistentPole (toKProcessSet pole) IOProofLike := by
  rfl

/-- Characterization of `IsConsistentIOPole`. -/
theorem isConsistentIOPole_iff (pole : Set IOProc) :
    IsConsistentIOPole pole ↔ IsConsistentPole (toKProcessSet pole) IOProofLike :=
  Iff.rfl

/-- In any consistent I/O pole, `⊤ ≰ ⊥` in `ioTriposOf` over any nonempty index set. -/
theorem not_top_le_bot_of_isConsistentIOPole {pole : Set IOProc} (hp : IsIOPole pole)
    (hcon : IsConsistentIOPole pole) {I : Type u} [Nonempty I] :
    ¬ @LE.le _ ((ioTriposOf.{u} pole hp).instBooleanPrealgebra I).toLE
      (predTop (toKProcessSet pole)) predBot := by
  have hcon' : IsConsistentPole (toKProcessSet pole)
      (fun t : ClosedIOTerm ↦ t.1.HasNoIO = true) := by
    rw [isConsistentPole_iff]
    intro t ht
    exact (isConsistentPole_iff _ _).mp ((isConsistentIOPole_iff _).mp hcon) t
      ((ioProofLike_iff t).mpr ht)
  exact not_top_le_bot_of_isConsistentPole hp.isPole isPureFragment_hasNoIO hcon'

/-- Lemma (consistency criterion): an I/O pole `pole` is consistent iff every process
`p ∈ pole` with `p ≠ .top` contains a primitive I/O constant (`HasIOConstProc p`). -/
theorem isConsistentIOPole_iff_forall_hasIOConst {pole : Set IOProc} (hp : IsIOPole pole) :
    IsConsistentIOPole pole ↔ ∀ p ∈ pole, p ≠ .top → HasIOConstProc p := by
  constructor
  · intro hcon p hmem hpne
    cases p with
    | top => exact absurd rfl hpne
    | pair t π =>
      by_contra hno
      simp only [hasIOConstProc_pair, not_or, Bool.not_eq_false] at hno
      obtain ⟨ht, hπ⟩ := hno
      have hpl : IOProofLike (ClosedTerm.app (.k π) t) := by
        rw [ioProofLike_iff]
        simp [ht, hπ]
      have hreal : Realizes (toKProcessSet pole) (ClosedTerm.app (.k π) t) tvBot := by
        rw [realizes_iff]
        intro ρ _
        rw [mem_toKProcessSet_iff]
        exact hp (hp hmem (.restore π t ρ)) (.push (.k π) t ρ)
      obtain ⟨ρ, hρ⟩ := (isConsistentPole_iff _ _).mp ((isConsistentIOPole_iff _).mp hcon) _ hpl
      exact hρ ((realizes_iff _ _ _).mp hreal ρ ((mem_tvBot ρ).mpr trivial))
  · intro h
    rw [isConsistentIOPole_iff, isConsistentPole_iff]
    intro t ht
    refine ⟨.nil (), fun hmem ↦ ?_⟩
    rw [mem_toKProcessSet_iff] at hmem
    have hconst := h (.pair t (.nil ())) hmem (by simp)
    rw [hasIOConstProc_pair, ClosedStack.nil_val, RawStack.hasNoIO_nil] at hconst
    rw [ioProofLike_iff] at ht
    rcases hconst with htf | hnil
    · simp [ht] at htf
    · simp at hnil

/-! ## 3. Poles from Specifications and Example Poles -/

/-- Any set of I/O processes closed under weak bisimilarity is an I/O pole. -/
theorem isIOPole_of_weakBisim_closed {pole : Set IOProc}
    (h : ∀ p q, p ∈ pole → WeakBisimProc p q → q ∈ pole) : IsIOPole pole := by
  intro t u π ρ hq hred
  exact h (.pair u ρ) (.pair t π) hq (weakBisimProc_symm (WeakBisimProc.of_kred hred))

/-- Paired-process variant of `isIOPole_of_weakBisim_closed`: closure under weak bisimilarity on
non-`.top` processes suffices to form an I/O pole. -/
theorem isIOPole_of_weakBisim_pair_closed {pole : Set IOProc}
    (h : ∀ p q : ClosedIOTerm × ClosedIOStack,
      .pair p.1 p.2 ∈ pole → WeakBisimProc (.pair p.1 p.2) (.pair q.1 q.2) →
      .pair q.1 q.2 ∈ pole) :
    IsIOPole pole := by
  intro t u π ρ hq hred
  exact h (u, ρ) (t, π) hq (weakBisimProc_symm (WeakBisimProc.of_kred hred))

/-- Arbitrary indexed unions of I/O poles are I/O poles. -/
theorem isIOPole_iUnion {ι : Sort*} (P : ι → Set IOProc) (h : ∀ i, IsIOPole (P i)) :
    IsIOPole (⋃ i, P i) := by
  intro t u π ρ hmem hred
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  exact Set.mem_iUnion.mpr ⟨i, h i hi hred⟩

/-! ### Invariance of having no I/O constants under execution -/

private def ProcHasNoIO : IOProc → Prop
  | .pair t π => t.1.HasNoIO = true ∧ π.1.HasNoIO = true
  | .top => False

private lemma procHasNoIO_of_kred {t u : ClosedIOTerm} {π ρ : ClosedIOStack}
    (ht : t.1.HasNoIO = true) (hπ : π.1.HasNoIO = true) (hk : KRed (t, π) (u, ρ)) :
    u.1.HasNoIO = true ∧ ρ.1.HasNoIO = true := by
  cases hk with
  | push t₁ u₁ π₁ =>
    simp only [ClosedTerm.app_val, RawTerm.hasNoIO_app, Bool.and_eq_true] at ht
    simp [ht.1, ht.2, hπ]
  | pop t₁ u₁ π₁ =>
    simp only [ClosedTerm.lam_val, RawTerm.hasNoIO_lam] at ht
    simp only [ClosedStack.cons_val, RawStack.hasNoIO_cons, Bool.and_eq_true] at hπ
    exact ⟨by simpa [ClosedTerm.betaApp_val] using RawTerm.hasNoIO_subst 0 ht hπ.1, hπ.2⟩
  | save u₁ π₁ =>
    simp only [ClosedStack.cons_val, RawStack.hasNoIO_cons, Bool.and_eq_true] at hπ
    simp [hπ.1, hπ.2]
  | restore σ₁ u₁ ρ₁ =>
    simp only [ClosedTerm.k_val, RawTerm.hasNoIO_k] at ht
    simp only [ClosedStack.cons_val, RawStack.hasNoIO_cons, Bool.and_eq_true] at hπ
    exact ⟨hπ.1, ht⟩

private lemma procHasNoIO_of_ioExecStep {c₁ c₂ : IOExecCtx}
    (h1 : ProcHasNoIO c₁.1) (hstep : IOExecStep c₁ c₂) : ProcHasNoIO c₂.1 := by
  cases hstep with
  | tau hk => exact procHasNoIO_of_kred h1.1 h1.2 hk
  | r0 | r1 | re | w0 | w1 | endStep =>
    have ht := h1.1
    simp at ht

private lemma not_reaches_top_of_procHasNoIO {c : IOExecCtx} (hc : ProcHasNoIO c.1)
    {ι' o' : List Bool} (hrun : Relation.ReflTransGen IOExecStep c (.top, ι', o')) : False := by
  induction hrun using Relation.ReflTransGen.head_induction_on with
  | refl => exact hc
  | head hstep _ ih => exact ih (procHasNoIO_of_ioExecStep hc hstep)

/-! ### Example 1: Bit-by-bit copier pole `poleCp` -/

private lemma ioExecSteps_top_unique {c : IOExecCtx} {ι₁ o₁ ι₂ o₂ : List Bool}
    (h₁ : Relation.ReflTransGen IOExecStep c (.top, ι₁, o₁))
    (h₂ : Relation.ReflTransGen IOExecStep c (.top, ι₂, o₂)) :
    ι₁ = ι₂ ∧ o₁ = o₂ := by
  have heq := (topEquiv_iff.mp (TopEquiv.of_ioExecSteps h₁) ι₂ o₂).mp h₂
  rcases Relation.ReflTransGen.cases_head heq with h | ⟨_, hs, _⟩
  · exact Prod.mk.inj (Prod.mk.inj h).2
  · exact absurd hs (not_ioExecStep_top _ _ _)

private lemma ioExecSteps_of_kreds_inv_aux {p₁ p₂ : ClosedIOTerm × ClosedIOStack}
    (hk : Relation.ReflTransGen KRed p₁ p₂)
    {ι o : List Bool} {c : IOExecCtx}
    (hrun : Relation.ReflTransGen IOExecStep (.pair p₁.1 p₁.2, ι, o) c) :
    (c.2.1 = ι ∧ c.2.2 = o) ∨ Relation.ReflTransGen IOExecStep (.pair p₂.1 p₂.2, ι, o) c := by
  induction hk using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr hrun
  | head hs _ ih =>
    rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨c', hc', hrest⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [ioExecStep_deterministic hc' (.tau hs)] at hrest
      exact ih hrest

private lemma ioExecSteps_of_kreds_inv {t₁ t₂ : ClosedIOTerm} {π₁ π₂ : ClosedIOStack}
    (hk : Relation.ReflTransGen KRed (t₁, π₁) (t₂, π₂))
    {ι o : List Bool} {c : IOExecCtx}
    (hrun : Relation.ReflTransGen IOExecStep (.pair t₁ π₁, ι, o) c) :
    (c.2.1 = ι ∧ c.2.2 = o) ∨ Relation.ReflTransGen IOExecStep (.pair t₂ π₂, ι, o) c :=
  ioExecSteps_of_kreds_inv_aux hk hrun

private lemma ioExecSteps_step_or {a b c : IOExecCtx}
    (hs : IOExecStep a b) (hrun : Relation.ReflTransGen IOExecStep a c) :
    c = a ∨ Relation.ReflTransGen IOExecStep b c := by
  rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨c', hc', hrest⟩
  · exact Or.inl rfl
  · rw [ioExecStep_deterministic hc' hs] at hrest
    exact Or.inr hrest

private lemma ioExecSteps_of_kreds {p₁ p₂ : ClosedIOTerm × ClosedIOStack}
    (hk : Relation.ReflTransGen KRed p₁ p₂) (ι o : List Bool) :
    Relation.ReflTransGen IOExecStep (.pair p₁.1 p₁.2, ι, o) (.pair p₂.1 p₂.2, ι, o) := by
  induction hk using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hs _ ih => exact .head (.tau hs) ih

private def fixHalfIO (H : ClosedIOTerm) : ClosedIOTerm :=
  ⟨(embTerm LambdaCalculus.combYBody).subst 0 H.1,
    RawTerm.closed_subst_zero ((embTerm_closedAt _ 1).mp LambdaCalculus.combYBody_closedAt) H.2⟩

private def fixAppIO (H : ClosedIOTerm) : ClosedIOTerm :=
  (fixHalfIO H).app (fixHalfIO H)

/-- Specification pole `poleCp`: processes that read every input bit, copy each bit immediately to
the output (so at every reachable state, the number of read input bits exceeds the output length by
at most `1` and the accumulated output matches the reversed prefix of input bits copied so far),
and terminate at `.top` with `(.top, [], ι.reverse)`. -/
def poleCp : Set IOProc :=
  { p | ∀ ι : List Bool,
      Relation.ReflTransGen IOExecStep (p, ι, []) (.top, [], ι.reverse) ∧
      ∀ q ι' o', Relation.ReflTransGen IOExecStep (p, ι, []) (q, ι', o') →
        o'.length ≤ ι.length - ι'.length ∧
        ι.length - ι'.length ≤ o'.length + 1 ∧
        o' = (ι.take o'.length).reverse }

/-- Definitional expansion of `poleCp`. -/
theorem poleCp_def :
    poleCp =
      { p | ∀ ι : List Bool,
          Relation.ReflTransGen IOExecStep (p, ι, []) (.top, [], ι.reverse) ∧
          ∀ q ι' o', Relation.ReflTransGen IOExecStep (p, ι, []) (q, ι', o') →
            o'.length ≤ ι.length - ι'.length ∧
            ι.length - ι'.length ≤ o'.length + 1 ∧
            o' = (ι.take o'.length).reverse } := by
  rfl

/-- Membership characterization of `poleCp`. -/
@[simp] theorem mem_poleCp_iff (p : IOProc) :
    p ∈ poleCp ↔
      ∀ ι : List Bool,
        Relation.ReflTransGen IOExecStep (p, ι, []) (.top, [], ι.reverse) ∧
        ∀ q ι' o', Relation.ReflTransGen IOExecStep (p, ι, []) (q, ι', o') →
          o'.length ≤ ι.length - ι'.length ∧
          ι.length - ι'.length ≤ o'.length + 1 ∧
          o' = (ι.take o'.length).reverse :=
  Iff.rfl

/-- `poleCp` is an I/O pole. -/
theorem isIOPole_poleCp : IsIOPole poleCp := by
  intro t u π ρ hq hred ι
  obtain ⟨hfin, hinv⟩ := (mem_poleCp_iff _).mp hq ι
  refine ⟨Relation.ReflTransGen.head (.tau hred) hfin, fun q ι' o' hreach ↦ ?_⟩
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c', hc', hrest⟩
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq
    simp
  · rw [ioExecStep_deterministic hc' (.tau hred)] at hrest
    exact hinv q ι' o' hrest

/-- `poleCp` is a consistent I/O pole. -/
theorem isConsistentIOPole_poleCp : IsConsistentIOPole poleCp := by
  refine (isConsistentIOPole_iff_forall_hasIOConst isIOPole_poleCp).mpr fun p hp hpne ↦ ?_
  cases p with
  | top => exact absurd rfl hpne
  | pair t π =>
    by_contra hno
    simp only [hasIOConstProc_pair, not_or, Bool.not_eq_false] at hno
    exact not_reaches_top_of_procHasNoIO (c := (.pair t π, [], [])) hno
      ((mem_poleCp_iff _).mp hp []).1

/-- Canonical bit-by-bit copier process `Y ⋆ (λ x. r (w0 x) (w1 x) end)`. -/
def cpProc : IOProc :=
  .pair fixCombTerm (.cons (ClosedTerm.lam
    ⟨.app (.app (.app (.const .read) (.app (.const .writeZero) (.var 0)))
      (.app (.const .writeOne) (.var 0))) (.const .stop), by simp⟩) (.nil ()))

/-- Definitional expansion of `cpProc`. -/
theorem cpProc_def :
    cpProc =
      .pair fixCombTerm (.cons (ClosedTerm.lam
        ⟨.app (.app (.app (.const .read) (.app (.const .writeZero) (.var 0)))
          (.app (.const .writeOne) (.var 0))) (.const .stop), by simp⟩) (.nil ())) := by
  rfl

private def cpStepTerm : ClosedIOTerm :=
  ClosedTerm.lam
    ⟨.app (.app (.app (.const .read) (.app (.const .writeZero) (.var 0)))
      (.app (.const .writeOne) (.var 0))) (.const .stop), by simp⟩

private lemma kreds_cpProc_to_fixApp :
    Relation.ReflTransGen KRed (fixCombTerm, .cons cpStepTerm (.nil ()))
      (fixAppIO cpStepTerm, .nil ()) := by
  let yBody : { t : IOTerm // t.ClosedAt 1 = true } :=
    ⟨.app (embTerm LambdaCalculus.combYBody) (embTerm LambdaCalculus.combYBody), by
      simp [(embTerm_closedAt _ 1).mp LambdaCalculus.combYBody_closedAt]⟩
  have hlam : fixCombTerm = ClosedTerm.lam yBody := Subtype.ext (by
    simp [fixCombTerm_def, LambdaCalculus.combY_def, yBody])
  have hbeta : ClosedTerm.betaApp yBody cpStepTerm = fixAppIO cpStepTerm :=
    Subtype.ext (by simp [yBody, fixAppIO, fixHalfIO])
  have hk : KRed (fixCombTerm, .cons cpStepTerm (.nil ())) (fixAppIO cpStepTerm, .nil ()) := by
    rw [hlam, ← hbeta]
    exact .pop yBody cpStepTerm (.nil ())
  exact .single hk

private lemma kreds_cpStep_unfold :
    let x := fixAppIO cpStepTerm
    let w0x := (ClosedTerm.const .writeZero).app x
    let w1x := (ClosedTerm.const .writeOne).app x
    Relation.ReflTransGen KRed (x, .nil ())
      (.const .read, .cons w0x (.cons w1x (.cons (.const .stop) (.nil ())))) := by
  let x := fixAppIO cpStepTerm
  let w0x := (ClosedTerm.const .writeZero).app x
  let w1x := (ClosedTerm.const .writeOne).app x
  have h1 : KRed (x, .nil ()) (fixHalfIO cpStepTerm, .cons (fixHalfIO cpStepTerm) (.nil ())) := by
    rw [show x = (fixHalfIO cpStepTerm).app (fixHalfIO cpStepTerm) from rfl]
    exact .push _ _ _
  let halfBody : { t : IOTerm // t.ClosedAt 1 = true } :=
    ⟨.app cpStepTerm.1 (.app (.var 0) (.var 0)), by
      simp [RawTerm.closedAt_mono 0 1 (by omega) cpStepTerm.2]⟩
  have hlam : fixHalfIO cpStepTerm = ClosedTerm.lam halfBody := Subtype.ext (by
    simp [fixHalfIO, LambdaCalculus.combYBody_def, RawTerm.shift_closed 0 1 cpStepTerm.2, halfBody])
  have hbeta : ClosedTerm.betaApp halfBody (fixHalfIO cpStepTerm) = cpStepTerm.app x :=
    Subtype.ext (by simp [halfBody, x, fixAppIO, RawTerm.subst_closed 0 _ cpStepTerm.2])
  have h2 : KRed (fixHalfIO cpStepTerm, .cons (fixHalfIO cpStepTerm) (.nil ()))
      (cpStepTerm.app x, .nil ()) := by
    have hk := KRed.pop halfBody (fixHalfIO cpStepTerm) (.nil ())
    rwa [← hlam, hbeta] at hk
  have h3 : KRed (cpStepTerm.app x, .nil ()) (cpStepTerm, .cons x (.nil ())) := .push _ _ _
  let body : { t : IOTerm // t.ClosedAt 1 = true } :=
    ⟨.app (.app (.app (.const .read) (.app (.const .writeZero) (.var 0)))
      (.app (.const .writeOne) (.var 0))) (.const .stop), by simp⟩
  have hcp : cpStepTerm = ClosedTerm.lam body := Subtype.ext rfl
  have hbeta2 : ClosedTerm.betaApp body x =
      (((ClosedTerm.const .read).app w0x).app w1x).app (.const .stop) :=
    Subtype.ext (by simp [body, w0x, w1x, RawTerm.shift_zero])
  have h4 : KRed (cpStepTerm, .cons x (.nil ()))
      ((((ClosedTerm.const .read).app w0x).app w1x).app (.const .stop), .nil ()) := by
    rw [hcp, ← hbeta2]
    exact .pop body x (.nil ())
  have h5 : KRed ((((ClosedTerm.const .read).app w0x).app w1x).app (.const .stop), .nil ())
      (((ClosedTerm.const .read).app w0x).app w1x, .cons (.const .stop) (.nil ())) := .push _ _ _
  have h6 : KRed (((ClosedTerm.const .read).app w0x).app w1x, .cons (.const .stop) (.nil ()))
      ((ClosedTerm.const .read).app w0x, .cons w1x (.cons (.const .stop) (.nil ()))) :=
    .push _ _ _
  have h7 : KRed ((ClosedTerm.const .read).app w0x, .cons w1x (.cons (.const .stop) (.nil ())))
      (.const .read, .cons w0x (.cons w1x (.cons (.const .stop) (.nil ())))) := .push _ _ _
  exact .head h1 (.head h2 (.head h3 (.head h4 (.head h5 (.head h6 (.single h7))))))

private lemma cpFix_run_spec (rest pfx : List Bool) :
    let x := fixAppIO cpStepTerm
    let ι₀ := pfx ++ rest
    Relation.ReflTransGen IOExecStep (.pair x (.nil ()), rest, pfx.reverse)
      (.top, [], ι₀.reverse) ∧
    ∀ q ι' o',
      Relation.ReflTransGen IOExecStep (.pair x (.nil ()), rest, pfx.reverse) (q, ι', o') →
      o'.length ≤ ι₀.length - ι'.length ∧
      ι₀.length - ι'.length ≤ o'.length + 1 ∧
      o' = (ι₀.take o'.length).reverse := by
  induction rest generalizing pfx with
  | nil =>
    let x := fixAppIO cpStepTerm
    let w0x := (ClosedTerm.const .writeZero).app x
    let w1x := (ClosedTerm.const .writeOne).app x
    have hunfold := ioExecSteps_of_kreds kreds_cpStep_unfold ([] : List Bool) pfx.reverse
    have hre : IOExecStep
        (.pair (.const .read) (.cons w0x (.cons w1x (.cons (.const .stop) (.nil ())))),
          [], pfx.reverse)
        (.pair (.const .stop) (.nil ()), [], pfx.reverse) :=
      .re w0x w1x (.const .stop) (.nil ()) pfx.reverse
    have hend : IOExecStep (.pair (.const .stop) (.nil ()), [], pfx.reverse)
        (.top, [], pfx.reverse) :=
      .endStep (.nil ()) [] pfx.reverse
    refine ⟨?_, ?_⟩
    · simpa using hunfold.trans (.head hre (.single hend))
    · intro q ι' o' hreach
      rcases ioExecSteps_of_kreds_inv kreds_cpStep_unfold hreach with ⟨rfl, rfl⟩ | h1
      · simp
      · rcases ioExecSteps_step_or hre h1 with heq1 | h2
        · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq1
          simp
        · rcases ioExecSteps_step_or hend h2 with heq2 | h3
          · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq2
            simp
          · rcases Relation.ReflTransGen.cases_head h3 with heq3 | ⟨_, hbad, _⟩
            · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq3
              simp
            · exact absurd hbad (not_ioExecStep_top _ _ _)
  | cons b rest ih =>
    let x := fixAppIO cpStepTerm
    let w0x := (ClosedTerm.const .writeZero).app x
    let w1x := (ClosedTerm.const .writeOne).app x
    have hunfold := ioExecSteps_of_kreds kreds_cpStep_unfold (b :: rest) pfx.reverse
    obtain ⟨ihFin, ihInv⟩ := ih (pfx ++ [b])
    have hinvPfx : pfx.reverse.length ≤ (pfx ++ b :: rest).length - (b :: rest).length ∧
        (pfx ++ b :: rest).length - (b :: rest).length ≤ pfx.reverse.length + 1 ∧
        pfx.reverse = ((pfx ++ b :: rest).take pfx.reverse.length).reverse := by
      simp
    have hinvStep : pfx.reverse.length ≤ (pfx ++ b :: rest).length - rest.length ∧
        (pfx ++ b :: rest).length - rest.length ≤ pfx.reverse.length + 1 ∧
        pfx.reverse = ((pfx ++ b :: rest).take pfx.reverse.length).reverse := by
      simp only [List.length_reverse, List.length_append, List.length_cons]
      refine ⟨by omega, by omega, ?_⟩
      simp
    cases b with
    | false =>
      have hr : IOExecStep
          (.pair (.const .read) (.cons w0x (.cons w1x (.cons (.const .stop) (.nil ())))),
            false :: rest, pfx.reverse)
          (.pair w0x (.nil ()), rest, pfx.reverse) :=
        .r0 w0x w1x (.const .stop) (.nil ()) rest pfx.reverse
      have hpush : KRed (w0x, .nil ()) (.const .writeZero, .cons x (.nil ())) := .push _ _ _
      have hw : IOExecStep (.pair (.const .writeZero) (.cons x (.nil ())), rest, pfx.reverse)
          (.pair x (.nil ()), rest, false :: pfx.reverse) := .w0 x (.nil ()) rest pfx.reverse
      have hnext := hunfold.trans (.head hr (.head (.tau hpush) (.single hw)))
      refine ⟨?_, ?_⟩
      · have hfin' : Relation.ReflTransGen IOExecStep
            (.pair x (.nil ()), rest, false :: pfx.reverse)
            (.top, [], (pfx ++ false :: rest).reverse) := by
          simpa [List.reverse_cons, List.append_assoc] using ihFin
        exact hnext.trans hfin'
      · intro q ι' o' hreach
        rcases ioExecSteps_of_kreds_inv kreds_cpStep_unfold hreach with ⟨hι, ho⟩ | h1
        · change ι' = false :: rest at hι
          change o' = pfx.reverse at ho
          subst hι; subst ho
          exact hinvPfx
        · rcases ioExecSteps_step_or hr h1 with heq1 | h2
          · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq1
            exact hinvPfx
          · rcases ioExecSteps_of_kreds_inv (.single hpush) h2 with ⟨hι, ho⟩ | h3
            · change ι' = rest at hι
              change o' = pfx.reverse at ho
              subst hι; subst ho
              exact hinvStep
            · rcases ioExecSteps_step_or hw h3 with heq2 | h4
              · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq2
                exact hinvStep
              · simpa [List.reverse_cons, List.append_assoc] using ihInv q ι' o' (by
                  simpa [List.reverse_cons] using h4)
    | true =>
      have hr : IOExecStep
          (.pair (.const .read) (.cons w0x (.cons w1x (.cons (.const .stop) (.nil ())))),
            true :: rest, pfx.reverse)
          (.pair w1x (.nil ()), rest, pfx.reverse) :=
        .r1 w0x w1x (.const .stop) (.nil ()) rest pfx.reverse
      have hpush : KRed (w1x, .nil ()) (.const .writeOne, .cons x (.nil ())) := .push _ _ _
      have hw : IOExecStep (.pair (.const .writeOne) (.cons x (.nil ())), rest, pfx.reverse)
          (.pair x (.nil ()), rest, true :: pfx.reverse) := .w1 x (.nil ()) rest pfx.reverse
      have hnext := hunfold.trans (.head hr (.head (.tau hpush) (.single hw)))
      refine ⟨?_, ?_⟩
      · have hfin' : Relation.ReflTransGen IOExecStep
            (.pair x (.nil ()), rest, true :: pfx.reverse)
            (.top, [], (pfx ++ true :: rest).reverse) := by
          simpa [List.reverse_cons, List.append_assoc] using ihFin
        exact hnext.trans hfin'
      · intro q ι' o' hreach
        rcases ioExecSteps_of_kreds_inv kreds_cpStep_unfold hreach with ⟨hι, ho⟩ | h1
        · change ι' = true :: rest at hι
          change o' = pfx.reverse at ho
          subst hι; subst ho
          exact hinvPfx
        · rcases ioExecSteps_step_or hr h1 with heq1 | h2
          · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq1
            exact hinvPfx
          · rcases ioExecSteps_of_kreds_inv (.single hpush) h2 with ⟨hι, ho⟩ | h3
            · change ι' = rest at hι
              change o' = pfx.reverse at ho
              subst hι; subst ho
              exact hinvStep
            · rcases ioExecSteps_step_or hw h3 with heq2 | h4
              · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj heq2
                exact hinvStep
              · simpa [List.reverse_cons, List.append_assoc] using ihInv q ι' o' (by
                  simpa [List.reverse_cons] using h4)

/-- The copier process `cpProc` belongs to `poleCp`. -/
theorem cpProc_mem_poleCp : cpProc ∈ poleCp := by
  rw [mem_poleCp_iff]
  intro ι
  obtain ⟨hfin, hinv⟩ := cpFix_run_spec ι []
  have hinit : Relation.ReflTransGen IOExecStep (cpProc, ι, [])
      (.pair (fixAppIO cpStepTerm) (.nil ()), ι, []) := by
    rw [cpProc_def]
    exact ioExecSteps_of_kreds kreds_cpProc_to_fixApp ι []
  refine ⟨hinit.trans hfin, fun q ι' o' hreach ↦ ?_⟩
  have hreach' : Relation.ReflTransGen IOExecStep
      (.pair fixCombTerm (.cons cpStepTerm (.nil ())), ι, []) (q, ι', o') := by
    simpa [cpProc_def, cpStepTerm] using hreach
  rcases ioExecSteps_of_kreds_inv kreds_cpProc_to_fixApp hreach' with ⟨hι, ho⟩ | hrest
  · change ι' = ι at hι
    change o' = [] at ho
    subst hι; subst ho
    simp
  · simpa using hinv q ι' o' hrest

/-- Output reversal witness for `cpProc`: because `w0` and `w1` prepend bits to the output list,
running `cpProc` on `[false, true]` produces `[true, false]` rather than `[false, true]`. -/
theorem cpProc_reverses_false_true :
    Relation.ReflTransGen IOExecStep (cpProc, [false, true], []) (.top, [], [true, false]) ∧
      ¬ Relation.ReflTransGen IOExecStep (cpProc, [false, true], []) (.top, [], [false, true]) := by
  have hrun := ((mem_poleCp_iff cpProc).mp cpProc_mem_poleCp [false, true]).1
  refine ⟨by simpa using hrun, fun hbad ↦ ?_⟩
  have heq := (ioExecSteps_top_unique hrun hbad).2
  simp at heq

/-! ### Example 2: Batch read-then-write copier pole `poleCp'` and `poleCp'Bin` -/

/-- Specification pole `poleCp'`: processes that first read the entire input string `ι` without
writing and then write out `ι` and terminate at `.top`. -/
def poleCp' : Set IOProc :=
  { p | ∀ ι : List Bool, ∃ q : IOProc,
      Relation.ReflTransGen IOExecStep (p, ι, []) (q, [], []) ∧
      Relation.ReflTransGen IOExecStep (q, [], []) (.top, [], ι) }

/-- Definitional expansion of `poleCp'`. -/
theorem poleCp'_def :
    poleCp' =
      { p | ∀ ι : List Bool, ∃ q : IOProc,
          Relation.ReflTransGen IOExecStep (p, ι, []) (q, [], []) ∧
          Relation.ReflTransGen IOExecStep (q, [], []) (.top, [], ι) } := by
  rfl

/-- Membership characterization of `poleCp'`. -/
@[simp] theorem mem_poleCp'_iff (p : IOProc) :
    p ∈ poleCp' ↔
      ∀ ι : List Bool, ∃ q : IOProc,
        Relation.ReflTransGen IOExecStep (p, ι, []) (q, [], []) ∧
        Relation.ReflTransGen IOExecStep (q, [], []) (.top, [], ι) :=
  Iff.rfl

/-- `poleCp'` is an I/O pole. -/
theorem isIOPole_poleCp' : IsIOPole poleCp' := by
  intro t u π ρ hq hred ι
  obtain ⟨q, h1, h2⟩ := (mem_poleCp'_iff _).mp hq ι
  exact ⟨q, Relation.ReflTransGen.head (.tau hred) h1, h2⟩

/-- `poleCp'` is a consistent I/O pole. -/
theorem isConsistentIOPole_poleCp' : IsConsistentIOPole poleCp' := by
  refine (isConsistentIOPole_iff_forall_hasIOConst isIOPole_poleCp').mpr fun p hp hpne ↦ ?_
  cases p with
  | top => exact absurd rfl hpne
  | pair t π =>
    by_contra hno
    simp only [hasIOConstProc_pair, not_or, Bool.not_eq_false] at hno
    obtain ⟨q, h1, h2⟩ := (mem_poleCp'_iff _).mp hp []
    exact not_reaches_top_of_procHasNoIO (c := (.pair t π, [], [])) hno (h1.trans h2)

/-- Canonical batch read-then-write copier `R ⋆ F · W · 0̄`. -/
def cp'Proc : IOProc :=
  .pair readOpR (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ()))))

/-- Definitional expansion of `cp'Proc`. -/
theorem cp'Proc_def :
    cp'Proc =
      .pair readOpR (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))) := by
  rfl

/-- Separation witness: the batch copier `cp'Proc` does not belong to the immediate copier pole
`poleCp`, since on `[true, false]` (`bin 2`) it reads the entire input before writing. -/
theorem cp'Proc_not_mem_poleCp : cp'Proc ∉ poleCp := by
  intro hmem
  let π₁ : ClosedIOStack := .cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))
  obtain ⟨qₜ, _, hread⟩ := ioExecSteps_readOpR 2 π₁ []
  have hread' : Relation.ReflTransGen IOExecStep (cp'Proc, [true, false], [])
      (.pair qₜ π₁, [], []) := by
    have hbin2 : bin 2 = [true, false] := by
      rw [show (2 : ℕ) = 2 * 1 from rfl, bin_two_mul Nat.one_pos, bin_one]; rfl
    simpa [cp'Proc_def, π₁, hbin2] using hread
  have hinv := ((mem_poleCp_iff cp'Proc).mp hmem [true, false]).2 (.pair qₜ π₁) [] [] hread'
  simp at hinv

/-- Counterexample showing `cp'Proc ∉ poleCp'` on arbitrary bit strings: on `[false]`, `readOpR`
decodes leading zeros to `0`, so `cp'Proc` terminates outputting `[]` (`bin 0`) rather than
`[false]`. -/
theorem cp'Proc_not_mem_poleCp' :
    Relation.ReflTransGen IOExecStep (cp'Proc, [false], []) (.top, [], []) ∧
      cp'Proc ∉ poleCp' := by
  let π₁ : ClosedIOStack := .cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))
  have h1 : TopEquiv (cp'Proc, [false], []) (.pair (churchIO 0) π₁, [], []) := by
    simpa [cp'Proc_def, π₁, readOpR_def] using topEquiv_readStep 0 [false] π₁ []
  have h2 := topEquiv_storageOpF_stack 0 writeOpW (.nil ()) [] []
  have h3 : TopEquiv (.pair (writeOpW.app (churchIO 0)) (.nil ()), [], []) (.top, [], []) := by
    simpa [bin_zero] using topEquiv_writeOpW 0 (.nil ()) []
  have hrun : Relation.ReflTransGen IOExecStep (cp'Proc, [false], []) (.top, [], []) :=
    TopEquiv.of_top (topEquiv_trans h1 (topEquiv_trans h2 h3))
  refine ⟨hrun, fun hmem ↦ ?_⟩
  obtain ⟨q, hq1, hq2⟩ := (mem_poleCp'_iff cp'Proc).mp hmem [false]
  have heq := (ioExecSteps_top_unique hrun (hq1.trans hq2)).2
  simp at heq

/-- Repaired batch copier pole `poleCp'Bin`: processes that first read a canonical binary numeral
`bin n` without writing and then write out `bin n` and terminate at `.top`. -/
def poleCp'Bin : Set IOProc :=
  { p | ∀ n : ℕ, ∃ q : IOProc,
      Relation.ReflTransGen IOExecStep (p, bin n, []) (q, [], []) ∧
      Relation.ReflTransGen IOExecStep (q, [], []) (.top, [], bin n) }

/-- Definitional expansion of `poleCp'Bin`. -/
theorem poleCp'Bin_def :
    poleCp'Bin =
      { p | ∀ n : ℕ, ∃ q : IOProc,
          Relation.ReflTransGen IOExecStep (p, bin n, []) (q, [], []) ∧
          Relation.ReflTransGen IOExecStep (q, [], []) (.top, [], bin n) } := by
  rfl

/-- Membership characterization of `poleCp'Bin`. -/
@[simp] theorem mem_poleCp'Bin_iff (p : IOProc) :
    p ∈ poleCp'Bin ↔
      ∀ n : ℕ, ∃ q : IOProc,
        Relation.ReflTransGen IOExecStep (p, bin n, []) (q, [], []) ∧
        Relation.ReflTransGen IOExecStep (q, [], []) (.top, [], bin n) :=
  Iff.rfl

/-- `poleCp'Bin` is an I/O pole. -/
theorem isIOPole_poleCp'Bin : IsIOPole poleCp'Bin := by
  intro t u π ρ hq hred n
  obtain ⟨q, h1, h2⟩ := (mem_poleCp'Bin_iff _).mp hq n
  exact ⟨q, Relation.ReflTransGen.head (.tau hred) h1, h2⟩

/-- `poleCp'Bin` is a consistent I/O pole. -/
theorem isConsistentIOPole_poleCp'Bin : IsConsistentIOPole poleCp'Bin := by
  refine (isConsistentIOPole_iff_forall_hasIOConst isIOPole_poleCp'Bin).mpr fun p hp hpne ↦ ?_
  cases p with
  | top => exact absurd rfl hpne
  | pair t π =>
    by_contra hno
    simp only [hasIOConstProc_pair, not_or, Bool.not_eq_false] at hno
    obtain ⟨q, h1, h2⟩ := (mem_poleCp'Bin_iff _).mp hp 0
    rw [bin_zero] at h1 h2
    exact not_reaches_top_of_procHasNoIO (c := (.pair t π, [], [])) hno (h1.trans h2)

/-- `cp'Proc` belongs to the canonical binary batch copier pole `poleCp'Bin`. -/
theorem cp'Proc_mem_poleCp'Bin : cp'Proc ∈ poleCp'Bin := by
  rw [mem_poleCp'Bin_iff]
  intro n
  let π₁ : ClosedIOStack := .cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))
  obtain ⟨qₜ, hqβ, hread⟩ := ioExecSteps_readOpR n π₁ []
  refine ⟨.pair qₜ π₁, ?_, ?_⟩
  · simpa [cp'Proc_def, π₁] using hread
  · have h1 := TopEquiv.of_betaEquivTerm (π := π₁) hqβ [] []
    have h2 := topEquiv_storageOpF_stack n writeOpW (.nil ()) [] []
    have h3 := topEquiv_writeOpW n (.nil ()) []
    exact TopEquiv.of_top (topEquiv_trans h1 (topEquiv_trans h2 h3))

/-! ### Example 3 & 4: Function-implementation poles `poleOf` and union poles `poleUnion` -/

/-- The pole `poleOf f` of all I/O processes weakly implementing `f : ℕ →. ℕ`. -/
def poleOf (f : ℕ →. ℕ) : Set IOProc :=
  { p | Implements p f }

/-- Definitional expansion of `poleOf`. -/
theorem poleOf_def (f : ℕ →. ℕ) : poleOf f = { p | Implements p f } := by rfl

/-- Membership characterization of `poleOf`. -/
@[simp] theorem mem_poleOf_iff (f : ℕ →. ℕ) (p : IOProc) :
    p ∈ poleOf f ↔ Implements p f :=
  Iff.rfl

/-- `poleOf f` is closed under weak bisimilarity on paired (non-`.top`) processes. -/
theorem poleOf_closed_weakBisim_pair (f : ℕ →. ℕ) {p q : ClosedIOTerm × ClosedIOStack}
    (hp : IOProc.pair p.1 p.2 ∈ poleOf f)
    (hwb : WeakBisimProc (.pair p.1 p.2) (.pair q.1 q.2)) :
    IOProc.pair q.1 q.2 ∈ poleOf f := by
  rw [mem_poleOf_iff, implements_iff] at hp ⊢
  intro n y hy
  exact (topEquiv_iff.mp (TopEquiv.of_weakBisimProc_pair hwb (bin n) []) [] (bin y)).mp
    (hp n y hy)

/-- `poleOf f` is an I/O pole for every partial function `f : ℕ →. ℕ`. -/
theorem isIOPole_poleOf (f : ℕ →. ℕ) : IsIOPole (poleOf f) :=
  isIOPole_of_weakBisim_pair_closed fun _ _ hp hwb ↦ poleOf_closed_weakBisim_pair f hp hwb

/-- Union pole `poleUnion F = ⋃ f ∈ F, poleOf f` for a family `F : Set (ℕ →. ℕ)`. -/
def poleUnion (F : Set (ℕ →. ℕ)) : Set IOProc :=
  ⋃ f ∈ F, poleOf f

/-- Definitional expansion of `poleUnion`. -/
theorem poleUnion_def (F : Set (ℕ →. ℕ)) : poleUnion F = ⋃ f ∈ F, poleOf f := by rfl

/-- Membership characterization of `poleUnion`. -/
@[simp] theorem mem_poleUnion_iff (F : Set (ℕ →. ℕ)) (p : IOProc) :
    p ∈ poleUnion F ↔ ∃ f ∈ F, Implements p f := by
  simp [poleUnion]

/-- `poleUnion F` is an I/O pole for every set `F : Set (ℕ →. ℕ)`. -/
theorem isIOPole_poleUnion (F : Set (ℕ →. ℕ)) : IsIOPole (poleUnion F) :=
  isIOPole_iUnion (fun f : ℕ →. ℕ ↦ ⋃ (_ : f ∈ F), poleOf f) fun _ ↦
    isIOPole_iUnion _ fun _ ↦ isIOPole_poleOf _

/-! ## 4. Consistency & Computability for `poleOf f` (Theorem 28) -/

/-- Consistency of function specification poles: `poleOf f` is consistent iff `f` is not totally
undefined (`∃ n, (f n).Dom`). -/
theorem isConsistentIOPole_poleOf_iff (f : ℕ →. ℕ) :
    IsConsistentIOPole (poleOf f) ↔ ∃ n : ℕ, (f n).Dom := by
  constructor
  · intro hcon
    by_contra hundef
    push Not at hundef
    let p₀ : IOProc := .pair (ClosedTerm.lam ⟨.var 0, by simp⟩) (.nil ())
    have hmem : p₀ ∈ poleOf f := by
      rw [mem_poleOf_iff, implements_iff]
      intro n y hy
      exact False.elim (hundef n (Part.dom_iff_mem.mpr ⟨y, hy⟩))
    have hconst := (isConsistentIOPole_iff_forall_hasIOConst (isIOPole_poleOf f)).mp hcon p₀ hmem
      (by simp [p₀])
    simp [p₀] at hconst
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hn
    refine (isConsistentIOPole_iff_forall_hasIOConst (isIOPole_poleOf f)).mpr fun p hp hpne ↦ ?_
    cases p with
    | top => exact absurd rfl hpne
    | pair t π =>
      by_contra hno
      simp only [hasIOConstProc_pair, not_or, Bool.not_eq_false] at hno
      exact not_reaches_top_of_procHasNoIO (c := (.pair t π, bin n, [])) hno
        ((implements_iff _ _).mp ((mem_poleOf_iff f _).mp hp) n y hy)

/-- Canonical input-draining process `Y ⋆ (λ x. r x x end)` that consumes every input bit,
writes nothing, and terminates at `.top`. -/
def drainZeroProc : IOProc :=
  .pair fixCombTerm (.cons (ClosedTerm.lam
    ⟨.app (.app (.app (.const .read) (.var 0)) (.var 0)) (.const .stop), by simp⟩) (.nil ()))

/-- Definitional expansion of `drainZeroProc`. -/
theorem drainZeroProc_def :
    drainZeroProc =
      .pair fixCombTerm (.cons (ClosedTerm.lam
        ⟨.app (.app (.app (.const .read) (.var 0)) (.var 0)) (.const .stop), by simp⟩)
        (.nil ())) := by
  rfl

private lemma topEquiv_drainStep_loop (ι : List Bool) :
    let drainStep : ClosedIOTerm := ClosedTerm.lam
      ⟨.app (.app (.app (.const .read) (.var 0)) (.var 0)) (.const .stop), by simp⟩
    TopEquiv (.pair (fixCombTerm.app drainStep) (.nil ()), ι, []) (.top, [], []) := by
  intro drainStep
  let x : ClosedIOTerm := fixCombTerm.app drainStep
  let rterm : ClosedIOTerm := (((ClosedTerm.const .read).app x).app x).app (.const .stop)
  have hbeta : BetaEquivTerm x.1 rterm.1 := by
    have h1 := betaEquivTerm_fixCombTerm drainStep
    have h2 : BetaStepTerm (drainStep.app x).1 rterm.1 := by
      have hraw := BetaStepTerm.beta
        (.app (.app (.app (.const .read) (.var 0)) (.var 0)) (.const .stop)) x.1
      simpa [drainStep, rterm, RawTerm.shift_zero] using hraw
    exact .trans _ _ _ h1 (.rel _ _ h2)
  induction ι with
  | nil =>
    have hteq1 := TopEquiv.of_betaEquivTerm (π := .nil ()) hbeta [] []
    have hp1 : TopEquiv (.pair rterm (.nil ()), [], [])
        (.pair (((ClosedTerm.const .read).app x).app x) (.cons (.const .stop) (.nil ())),
          [], []) :=
      TopEquiv.of_kred (.push _ _ _) [] []
    have hp2 : TopEquiv
        (.pair (((ClosedTerm.const .read).app x).app x) (.cons (.const .stop) (.nil ())),
          [], [])
        (.pair ((ClosedTerm.const .read).app x) (.cons x (.cons (.const .stop) (.nil ()))),
          [], []) :=
      TopEquiv.of_kred (.push _ _ _) [] []
    have hp3 : TopEquiv
        (.pair ((ClosedTerm.const .read).app x) (.cons x (.cons (.const .stop) (.nil ()))),
          [], [])
        (.pair (.const .read) (.cons x (.cons x (.cons (.const .stop) (.nil ())))), [], []) :=
      TopEquiv.of_kred (.push _ _ _) [] []
    have hre : TopEquiv
        (.pair (.const .read) (.cons x (.cons x (.cons (.const .stop) (.nil ())))), [], [])
        (.top, [], []) :=
      TopEquiv.of_ioExecSteps
        (Relation.ReflTransGen.head (.re x x (.const .stop) (.nil ()) [])
          (Relation.ReflTransGen.single (.endStep (.nil ()) [] [])))
    exact topEquiv_trans hteq1 (topEquiv_trans hp1 (topEquiv_trans hp2 (topEquiv_trans hp3 hre)))
  | cons b ι ih =>
    have hteq1 := TopEquiv.of_betaEquivTerm (π := .nil ()) hbeta (b :: ι) []
    have hp1 : TopEquiv (.pair rterm (.nil ()), b :: ι, [])
        (.pair (((ClosedTerm.const .read).app x).app x) (.cons (.const .stop) (.nil ())),
          b :: ι, []) :=
      TopEquiv.of_kred (.push _ _ _) (b :: ι) []
    have hp2 : TopEquiv
        (.pair (((ClosedTerm.const .read).app x).app x) (.cons (.const .stop) (.nil ())),
          b :: ι, [])
        (.pair ((ClosedTerm.const .read).app x) (.cons x (.cons (.const .stop) (.nil ()))),
          b :: ι, []) :=
      TopEquiv.of_kred (.push _ _ _) (b :: ι) []
    have hp3 : TopEquiv
        (.pair ((ClosedTerm.const .read).app x) (.cons x (.cons (.const .stop) (.nil ()))),
          b :: ι, [])
        (.pair (.const .read) (.cons x (.cons x (.cons (.const .stop) (.nil ())))),
          b :: ι, []) :=
      TopEquiv.of_kred (.push _ _ _) (b :: ι) []
    have hhead := topEquiv_trans hteq1 (topEquiv_trans hp1 (topEquiv_trans hp2 hp3))
    cases b with
    | false =>
      have hr : TopEquiv
          (.pair (.const .read) (.cons x (.cons x (.cons (.const .stop) (.nil ())))),
            false :: ι, [])
          (.pair x (.nil ()), ι, []) :=
        TopEquiv.of_ioExecSteps (Relation.ReflTransGen.single
          (.r0 x x (.const .stop) (.nil ()) ι []))
      exact topEquiv_trans hhead (topEquiv_trans hr ih)
    | true =>
      have hr : TopEquiv
          (.pair (.const .read) (.cons x (.cons x (.cons (.const .stop) (.nil ())))),
            true :: ι, [])
          (.pair x (.nil ()), ι, []) :=
        TopEquiv.of_ioExecSteps (Relation.ReflTransGen.single
          (.r1 x x (.const .stop) (.nil ()) ι []))
      exact topEquiv_trans hhead (topEquiv_trans hr ih)

/-- `drainZeroProc` consumes every input list `ι` and terminates at `(.top, [], [])`. -/
theorem ioExecSteps_drainZeroProc (ι : List Bool) :
    Relation.ReflTransGen IOExecStep (drainZeroProc, ι, []) (.top, [], []) := by
  rw [drainZeroProc_def]
  have hpush := topEquiv_symm (TopEquiv.of_kred (KRed.push fixCombTerm
    (ClosedTerm.lam ⟨.app (.app (.app (.const .read) (.var 0)) (.var 0)) (.const .stop),
      by simp⟩) (.nil ())) ι [])
  exact TopEquiv.of_top (topEquiv_trans hpush (topEquiv_drainStep_loop ι))

/-- Counterexample showing that `(poleOf f).Nonempty` does not imply `Nat.Partrec f`: the
partial function `f` taking value `0` on the complement of the halting problem is weakly
implemented by `drainZeroProc` (so `(poleOf f).Nonempty`), yet `¬ Nat.Partrec f`. -/
theorem theo_f_com_con_nonempty_counterexample :
    ∃ f : ℕ →. ℕ, (poleOf f).Nonempty ∧ ¬ Nat.Partrec f := by
  let f : ℕ →. ℕ := fun n ↦
    Part.assert (¬ (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom)
      fun _ ↦ Part.some 0
  refine ⟨f, ⟨drainZeroProc, ?_⟩, ?_⟩
  · rw [mem_poleOf_iff, implements_iff]
    intro n y hy
    have hy0 : y = 0 := by
      simp only [f, Part.mem_assert_iff, Part.mem_some_iff] at hy
      exact hy.2
    subst hy0
    simpa [bin_zero] using ioExecSteps_drainZeroProc (bin n)
  · intro hf
    have hre_nat : REPred fun c : Nat.Partrec.Code ↦ (f (Encodable.encode c)).Dom :=
      ((Partrec.nat_iff.mpr hf).comp Computable.encode).dom_re
    have hre : REPred fun c : Nat.Partrec.Code ↦ ¬ (Nat.Partrec.Code.eval c 0).Dom := by
      refine hre_nat.of_eq fun c ↦ ?_
      simp only [f, Part.dom_iff_mem, Part.mem_assert_iff, Part.mem_some_iff,
        Denumerable.ofNat_encode]
      simp
    exact ComputablePred.halting_problem_not_re 0 hre

/-- Sharp repair 1 for bullet 2: `poleOf f` is nonempty iff `f` extends to a partial recursive
function `g`. -/
theorem nonempty_poleOf_iff (f : ℕ →. ℕ) :
    (poleOf f).Nonempty ↔ ∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ n y, y ∈ f n → y ∈ g n := by
  constructor
  · rintro ⟨p, hp⟩
    exact exists_partrec_extends_of_implements ((mem_poleOf_iff f p).mp hp)
  · rintro ⟨g, hg, hfg⟩
    obtain ⟨p, hp⟩ := turing_complete hg
    exact ⟨p, (mem_poleOf_iff f p).mpr
      ((implements_iff p f).mpr fun n y hy ↦ (implements_iff p g).mp hp n y (hfg n y hy))⟩

/-- Sharp repair 2 for bullet 2: for total functions `f : ℕ → ℕ`, `poleOf f` is nonempty iff `f`
is `Computable`. -/
theorem nonempty_poleOf_total_iff (f : ℕ → ℕ) :
    (poleOf (f : ℕ →. ℕ)).Nonempty ↔ Computable f := by
  constructor
  · rintro ⟨p, hp⟩
    exact computable_of_implements_total ((mem_poleOf_iff _ p).mp hp)
  · intro hf
    obtain ⟨p, hp⟩ := turing_complete_computable hf
    exact ⟨p, (mem_poleOf_iff _ p).mpr ((implementsStrong_iff p _).mp hp).1⟩

/-- The strong-implementation pole `strongPoleOf f` of processes strongly implementing `f`. -/
def strongPoleOf (f : ℕ →. ℕ) : Set IOProc :=
  { p | ImplementsStrong p f }

/-- Definitional expansion of `strongPoleOf`. -/
theorem strongPoleOf_def (f : ℕ →. ℕ) : strongPoleOf f = { p | ImplementsStrong p f } := by
  rfl

/-- Membership characterization of `strongPoleOf`. -/
@[simp] theorem mem_strongPoleOf_iff (f : ℕ →. ℕ) (p : IOProc) :
    p ∈ strongPoleOf f ↔ ImplementsStrong p f :=
  Iff.rfl

/-- `strongPoleOf f` is closed under weak bisimilarity on paired (non-`.top`) processes. -/
theorem strongPoleOf_closed_weakBisim_pair (f : ℕ →. ℕ) {p q : ClosedIOTerm × ClosedIOStack}
    (hp : IOProc.pair p.1 p.2 ∈ strongPoleOf f)
    (hwb : WeakBisimProc (.pair p.1 p.2) (.pair q.1 q.2)) :
    IOProc.pair q.1 q.2 ∈ strongPoleOf f := by
  rw [mem_strongPoleOf_iff, implementsStrong_iff, implements_iff] at hp ⊢
  refine ⟨fun n y hy ↦ ?_, fun n hnd ι' o' hreach ↦ ?_⟩
  · exact (topEquiv_iff.mp (TopEquiv.of_weakBisimProc_pair hwb (bin n) []) [] (bin y)).mp
      (hp.1 n y hy)
  · exact hp.2 n hnd ι' o'
      ((topEquiv_iff.mp (TopEquiv.of_weakBisimProc_pair hwb (bin n) []) ι' o').mpr hreach)

/-- `strongPoleOf f` is an I/O pole for every partial function `f : ℕ →. ℕ`. -/
theorem isIOPole_strongPoleOf (f : ℕ →. ℕ) : IsIOPole (strongPoleOf f) :=
  isIOPole_of_weakBisim_pair_closed fun _ _ hp hwb ↦
    strongPoleOf_closed_weakBisim_pair f hp hwb

/-- Consistency of `strongPoleOf f`: `strongPoleOf f` is consistent iff `f` is not totally
undefined (`∃ n, (f n).Dom`). -/
theorem isConsistentIOPole_strongPoleOf_iff (f : ℕ →. ℕ) :
    IsConsistentIOPole (strongPoleOf f) ↔ ∃ n : ℕ, (f n).Dom := by
  constructor
  · intro hcon
    by_contra hundef
    push Not at hundef
    let p₀ : IOProc := .pair (ClosedTerm.lam ⟨.var 0, by simp⟩) (.nil ())
    have hmem : p₀ ∈ strongPoleOf f := by
      rw [mem_strongPoleOf_iff, implementsStrong_iff, implements_iff]
      refine ⟨fun n y hy ↦ False.elim (hundef n (Part.dom_iff_mem.mpr ⟨y, hy⟩)),
        fun n _ ι' o' hreach ↦ ?_⟩
      exact not_reaches_top_of_procHasNoIO (c := (p₀, bin n, []))
        (by simp [p₀, ProcHasNoIO]) hreach
    have hconst := (isConsistentIOPole_iff_forall_hasIOConst (isIOPole_strongPoleOf f)).mp
      hcon p₀ hmem (by simp [p₀])
    simp [p₀] at hconst
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hn
    refine (isConsistentIOPole_iff_forall_hasIOConst (isIOPole_strongPoleOf f)).mpr
      fun p hp hpne ↦ ?_
    cases p with
    | top => exact absurd rfl hpne
    | pair t π =>
      by_contra hno
      simp only [hasIOConstProc_pair, not_or, Bool.not_eq_false] at hno
      have hw := ((implementsStrong_iff _ _).mp ((mem_strongPoleOf_iff f _).mp hp)).1
      exact not_reaches_top_of_procHasNoIO (c := (.pair t π, bin n, [])) hno
        ((implements_iff _ _).mp hw n y hy)

/-- Sharp repair 3 for bullet 2: under strong implementation, `strongPoleOf f` is nonempty iff
`f` is partial recursive (`Nat.Partrec f`). -/
theorem nonempty_strongPoleOf_iff (f : ℕ →. ℕ) :
    (strongPoleOf f).Nonempty ↔ Nat.Partrec f :=
  ⟨fun ⟨_, hp⟩ ↦ nat_partrec_of_implementsStrong ((mem_strongPoleOf_iff f _).mp hp),
    fun hf ↦ turing_complete_strong hf⟩

end Papers.arxiv_1504_06565
