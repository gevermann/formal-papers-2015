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

public import Papers.arxiv_1504_06565.Syntax
public import Papers.arxiv_1504_06565.Bisimulation
public import PaperLib.Computability.LambdaCalculus.PartrecDefinability
import Mathlib.Tactic

/-!
# Expressivity and Turing Completeness of the Krivine I/O Machine

This module formalizes Section 4 ("Expressivity") and the strengthened non-termination remark
of Section 2.3 (`arXiv:1504.06565v1`) of Jonas Frey, *Realizability Toposes from Specifications*:

1. Embedding `LambdaCalculus.Term` into `IOTerm` (`embTerm`, `embClosed`), preservation of
   closedness, shifting, substitution, `BetaStep`/`BetaSteps`/`BetaEquiv`, and proof that
   terms with no weak head normal form (`LambdaCalculus.Term.NoWhnf`) never terminate at `.top`
   (`not_reaches_top_of_noWhnf`).
2. Lifting arithmetic and fixed-point combinators (`churchIO`, `succCombTerm`, `zeroTestTerm`,
   `doubleCombTerm`, `succDoubleCombTerm`, `evenTestTerm`, `halfCombTerm`, `fixCombTerm`),
   storage operator `storageOpF`, and I/O operators `readStepQ`, `readOpR`, `writeStepV`,
   `writeOpW`.
3. Expressivity lemmas (Lemmas 9–11) for reading (`ioExecSteps_readOpR`, `topEquiv_readOpR`),
   storage (`betaEquivTerm_storageOpF`, `topEquiv_storageOpF_stack`), and writing
   (`topEquiv_writeOpW_append`, `topEquiv_writeOpW`).
4. Turing completeness (Theorem 12: `turingProc`, `turingProc_topEquiv_app`,
   `turing_complete_strong`, `turing_complete`, `turing_complete_computable`).

All definitions and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1504_06565

/-! ## 1. Embedding Pure λ-Terms and Non-Termination -/

/-- Embed an untyped `LambdaCalculus.Term` into the I/O Krivine syntax `IOTerm`. -/
def embTerm : LambdaCalculus.Term → IOTerm
  | .var n => .var n
  | .lam t => .lam (embTerm t)
  | .app t u => .app (embTerm t) (embTerm u)

@[simp] theorem embTerm_var (n : ℕ) : embTerm (.var n) = .var n := by rfl

@[simp] theorem embTerm_lam (t : LambdaCalculus.Term) :
    embTerm (.lam t) = .lam (embTerm t) := by rfl

@[simp] theorem embTerm_app (t u : LambdaCalculus.Term) :
    embTerm (.app t u) = .app (embTerm t) (embTerm u) := by rfl

/-- `embTerm` is injective. -/
theorem embTerm_injective : Function.Injective embTerm := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var n =>
    cases t₂ with
    | var m => simp only [embTerm_var, RawTerm.var.injEq] at h; rw [h]
    | lam _ | app _ _ => simp at h
  | lam t₁ ih =>
    cases t₂ with
    | lam t₂ => simp only [embTerm_lam, RawTerm.lam.injEq] at h; rw [ih h]
    | var _ | app _ _ => simp at h
  | app t₁ u₁ ih₁ ih₂ =>
    cases t₂ with
    | app t₂ u₂ =>
      simp only [embTerm_app, RawTerm.app.injEq] at h; rw [ih₁ h.1, ih₂ h.2]
    | var _ | lam _ => simp at h

/-- `embTerm` preserves closedness at depth `n`. -/
theorem embTerm_closedAt (t : LambdaCalculus.Term) (n : ℕ) :
    t.ClosedAt n ↔ (embTerm t).ClosedAt n = true := by
  induction t generalizing n with
  | var i => simp [LambdaCalculus.Term.closedAt_var]
  | lam t ih => simp [LambdaCalculus.Term.closedAt_lam, ih (n + 1)]
  | app t u iht ihu => simp [LambdaCalculus.Term.closedAt_app, iht n, ihu n]

/-- `embTerm` preserves closedness at depth `0`. -/
theorem embTerm_closed (t : LambdaCalculus.Term) :
    t.Closed ↔ (embTerm t).ClosedAt 0 = true :=
  embTerm_closedAt t 0

/-- Embedded pure λ-terms contain no primitive I/O constants. -/
@[simp] theorem embTerm_hasNoIO (t : LambdaCalculus.Term) : (embTerm t).HasNoIO = true := by
  induction t with
  | var _ => simp
  | lam _ ih => simp [ih]
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Embedded pure λ-terms contain no continuation terms `k_π`. -/
@[simp] theorem embTerm_hasNoK (t : LambdaCalculus.Term) : (embTerm t).HasNoK = true := by
  induction t with
  | var _ => simp
  | lam _ ih => simp [ih]
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `embTerm` commutes with de Bruijn shifting. -/
theorem embTerm_shift (d c : ℕ) (t : LambdaCalculus.Term) :
    embTerm (t.shift d c) = (embTerm t).shift d c := by
  induction t generalizing c with
  | var i =>
    simp only [LambdaCalculus.Term.shift_var, embTerm_var, RawTerm.shift_var]
    by_cases h : i < c
    · simp [h, show ¬ c ≤ i by omega]
    · simp [h, show c ≤ i by omega]
  | lam t ih => simp [ih (c + 1)]
  | app t u iht ihu => simp [iht c, ihu c]

/-- `embTerm` relates `LambdaCalculus.Term.subst` (with shifted argument) to `RawTerm.subst`. -/
theorem embTerm_subst_shift (t : LambdaCalculus.Term) (k : ℕ) (u : LambdaCalculus.Term) :
    embTerm (t.subst k (u.shift k 0)) = (embTerm t).subst k (embTerm u) := by
  induction t generalizing k u with
  | var i =>
    simp only [LambdaCalculus.Term.subst_var, embTerm_var, RawTerm.subst_var]
    split_ifs
    · rfl
    · exact embTerm_shift k 0 u
    · rfl
  | lam body ih =>
    simp only [LambdaCalculus.Term.subst_lam, embTerm_lam, RawTerm.subst_lam]
    have hshift : (u.shift k 0).shift 1 0 = u.shift (k + 1) 0 :=
      LambdaCalculus.Term.shift_add k 1 0 u
    rw [hshift, ih (k + 1) u]
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁ k u, ih₂ k u]

/-- `embTerm` commutes with index-`0` substitution for arbitrary terms. -/
theorem embTerm_subst_zero (t u : LambdaCalculus.Term) :
    embTerm (t.subst 0 u) = (embTerm t).subst 0 (embTerm u) := by
  simpa [LambdaCalculus.Term.shift_zero] using embTerm_subst_shift t 0 u

/-- `embTerm` commutes with substitution at any index when `u` is closed. -/
theorem embTerm_subst (t : LambdaCalculus.Term) (k : ℕ) {u : LambdaCalculus.Term}
    (hu : u.Closed) :
    embTerm (t.subst k u) = (embTerm t).subst k (embTerm u) := by
  have h := embTerm_subst_shift t k u
  rwa [LambdaCalculus.Term.shift_of_closed k 0 hu] at h

/-- `embTerm` preserves single-step β-reduction. -/
theorem embTerm_betaStep {t t' : LambdaCalculus.Term} (h : LambdaCalculus.BetaStep t t') :
    BetaStepTerm (embTerm t) (embTerm t') := by
  induction h with
  | beta =>
    simp only [embTerm_app, embTerm_lam]
    rw [embTerm_subst_zero]
    exact .beta _ _
  | lam _ ih => exact .lam ih
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih

/-- `embTerm` preserves multi-step β-reduction. -/
theorem embTerm_betaSteps {t t' : LambdaCalculus.Term} (h : LambdaCalculus.BetaSteps t t') :
    BetaStepsTerm (embTerm t) (embTerm t') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (embTerm_betaStep hs)

/-- `embTerm` preserves β-equivalence. -/
theorem embTerm_betaEquiv {t t' : LambdaCalculus.Term} (h : LambdaCalculus.BetaEquiv t t') :
    BetaEquivTerm (embTerm t) (embTerm t') := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (embTerm_betaStep hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Closed embedding of a closed `LambdaCalculus.Term` into `ClosedIOTerm`. -/
def embClosed (t : LambdaCalculus.Term) (ht : t.Closed) : ClosedIOTerm :=
  ⟨embTerm t, (embTerm_closedAt t 0).mp ht⟩

@[simp] theorem embClosed_val (t : LambdaCalculus.Term) (ht : t.Closed) :
    (embClosed t ht).1 = embTerm t := by rfl

/-- `embClosed` on a closed abstraction equals `ClosedTerm.lam`. -/
theorem embClosed_lam (t : LambdaCalculus.Term) (ht : (LambdaCalculus.Term.lam t).Closed) :
    embClosed (.lam t) ht =
      ClosedTerm.lam ⟨embTerm t,
        (embTerm_closedAt t 1).mp ((LambdaCalculus.Term.closedAt_lam 0 t).mp ht)⟩ :=
  Subtype.ext (by simp)

/-- `embClosed` on a closed application equals `ClosedTerm.app`. -/
theorem embClosed_app (t u : LambdaCalculus.Term) (ht : t.Closed) (hu : u.Closed)
    (htu : (LambdaCalculus.Term.app t u).Closed) :
    embClosed (.app t u) htu = (embClosed t ht).app (embClosed u hu) :=
  Subtype.ext (by simp)

/-- Closed embedded pure λ-terms contain no primitive I/O constants. -/
theorem embClosed_hasNoIO (t : LambdaCalculus.Term) (ht : t.Closed) :
    (embClosed t ht).1.HasNoIO = true :=
  embTerm_hasNoIO t

/-- Closed embedded pure λ-terms contain no continuation terms. -/
theorem embClosed_hasNoK (t : LambdaCalculus.Term) (ht : t.Closed) :
    (embClosed t ht).1.HasNoK = true :=
  embTerm_hasNoK t

private lemma whnfStep_foldl_app {f f' : LambdaCalculus.Term}
    (h : LambdaCalculus.WhnfStep f f')
    (args : List { a : LambdaCalculus.Term // a.Closed }) :
    LambdaCalculus.WhnfStep
      (args.foldl (fun acc a => .app acc a.1) f)
      (args.foldl (fun acc a => .app acc a.1) f') := by
  induction args generalizing f f' with
  | nil => exact h
  | cons a rest ih => simp only [List.foldl_cons]; exact ih (.appLeft h)

private def NoWhnfState (π₀ : ClosedIOStack) (p : IOProc) : Prop :=
  ∃ (u : LambdaCalculus.Term) (hu : u.Closed)
    (args : List { a : LambdaCalculus.Term // a.Closed }),
    p = .pair (embClosed u hu)
      (args.foldr (fun a acc => .cons (embClosed a.1 a.2) acc) π₀) ∧
    (args.foldl (fun acc a => .app acc a.1) u).NoWhnf

private lemma noWhnfState_step {π₀ : ClosedIOStack} {p q : IOProc} {ι o ι₁ o₁ : List Bool}
    (hp : NoWhnfState π₀ p) (hstep : IOExecStep (p, ι, o) (q, ι₁, o₁)) :
    NoWhnfState π₀ q := by
  obtain ⟨u, hu, args, hpeq, hno⟩ := hp
  have hnotconst : ∀ c : IOConst, embClosed u hu ≠ .const c := by
    intro c hc
    have hv := congrArg Subtype.val hc
    cases u <;> simp [ClosedTerm.const_val] at hv
  generalize hp0 : p = p0 at hstep
  rw [hpeq] at hp0
  cases hstep with
  | r0 | r1 | re | w0 | w1 | endStep =>
    exact absurd (IOProc.pair.inj hp0).1 (hnotconst _)
  | tau hk =>
    obtain ⟨htp, hπp⟩ := IOProc.pair.inj hp0
    rw [← htp, ← hπp] at hk
    cases u with
    | var i =>
      have hlt : i < 0 := (LambdaCalculus.Term.closedAt_var 0 i).mp hu
      omega
    | app u₁ u₂ =>
      obtain ⟨hu₁, hu₂⟩ := (LambdaCalculus.Term.closedAt_app 0 u₁ u₂).mp hu
      have hk' : KRed (embClosed (.app u₁ u₂) hu,
          args.foldr (fun a acc => .cons (embClosed a.1 a.2) acc) π₀)
          (embClosed u₁ hu₁,
            .cons (embClosed u₂ hu₂)
              (args.foldr (fun a acc => .cons (embClosed a.1 a.2) acc) π₀)) := by
        rw [embClosed_app u₁ u₂ hu₁ hu₂ hu]; exact .push _ _ _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (KRed.deterministic hk hk')
      refine ⟨u₁, hu₁, ⟨u₂, hu₂⟩ :: args, rfl, ?_⟩
      simpa [List.foldl_cons] using hno
    | lam body =>
      cases args with
      | nil =>
        simp only [List.foldl_nil] at hno
        exact absurd (LambdaCalculus.WhnfSteps.refl (.lam body))
          ((LambdaCalculus.Term.noWhnf_iff _).mp hno body)
      | cons a rest =>
        simp only [List.foldr_cons] at hk
        let bodyTerm : { t : IOTerm // t.ClosedAt 1 = true } :=
          ⟨embTerm body,
            (embTerm_closedAt body 1).mp ((LambdaCalculus.Term.closedAt_lam 0 body).mp hu)⟩
        have hlam : embClosed (.lam body) hu = ClosedTerm.lam bodyTerm :=
          Subtype.ext (by simp [bodyTerm])
        have hk' : KRed (embClosed (.lam body) hu,
            .cons (embClosed a.1 a.2)
              (rest.foldr (fun x acc => .cons (embClosed x.1 x.2) acc) π₀))
            (.betaApp bodyTerm (embClosed a.1 a.2),
              rest.foldr (fun x acc => .cons (embClosed x.1 x.2) acc) π₀) := by
          rw [hlam]; exact .pop bodyTerm _ _
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (KRed.deterministic hk hk')
        have hsubc : (body.subst 0 a.1).Closed :=
          LambdaCalculus.Term.closed_subst ((LambdaCalculus.Term.closedAt_lam 0 body).mp hu) a.2
        have hsubeq : ClosedTerm.betaApp bodyTerm (embClosed a.1 a.2) =
            embClosed (body.subst 0 a.1) hsubc :=
          Subtype.ext (by simp [bodyTerm, embTerm_subst_zero])
        rw [hsubeq]
        refine ⟨body.subst 0 a.1, hsubc, rest, rfl, ?_⟩
        simp only [List.foldl_cons] at hno
        exact hno.whnfSteps (LambdaCalculus.WhnfSteps.single (whnfStep_foldl_app .beta rest))

private lemma not_reaches_top_of_noWhnfState {π₀ : ClosedIOStack} {c : IOExecCtx}
    (hinv : NoWhnfState π₀ c.1) {ι' o' : List Bool}
    (hrun : Relation.ReflTransGen IOExecStep c (.top, ι', o')) : False := by
  induction hrun using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨u, hu, args, htop, _⟩ := hinv
    cases htop
  | head hstep _ ih =>
    exact ih (noWhnfState_step hinv hstep)

/-- A closed `LambdaCalculus.Term` with no weak head normal form never reaches `.top` on the
extended Krivine I/O machine, regardless of the stack or I/O streams. -/
theorem not_reaches_top_of_noWhnf {u : LambdaCalculus.Term} (hu : u.Closed)
    (hno : u.NoWhnf) (π : ClosedIOStack) (ι o ι' o' : List Bool) :
    ¬ Relation.ReflTransGen IOExecStep (.pair (embClosed u hu) π, ι, o) (.top, ι', o') :=
  fun hrun => not_reaches_top_of_noWhnfState ⟨u, hu, [], rfl, hno⟩ hrun

/-! ## 2. Combinators, β-Equivalence Laws, and Storage / I/O Operators -/

/-- Church numeral `churchIO n` in the I/O syntax (`embClosed (LambdaCalculus.church n)`). -/
def churchIO (n : ℕ) : ClosedIOTerm :=
  embClosed (LambdaCalculus.church n) (LambdaCalculus.church_closed n)

theorem churchIO_def (n : ℕ) :
    churchIO n = embClosed (LambdaCalculus.church n) (LambdaCalculus.church_closed n) := by rfl

theorem churchIO_val (n : ℕ) :
    (churchIO n).1 = embTerm (LambdaCalculus.church n) := by rfl

theorem churchIO_hasNoIO (n : ℕ) : (churchIO n).1.HasNoIO = true :=
  embTerm_hasNoIO _

/-- Successor combinator `S` lifted to `ClosedIOTerm`. -/
def succCombTerm : ClosedIOTerm :=
  embClosed LambdaCalculus.succTerm LambdaCalculus.succTerm_closed

theorem succCombTerm_def :
    succCombTerm = embClosed LambdaCalculus.succTerm LambdaCalculus.succTerm_closed := by rfl

theorem succCombTerm_hasNoIO : succCombTerm.1.HasNoIO = true :=
  embTerm_hasNoIO _

/-- Zero-test combinator `Z` lifted to `ClosedIOTerm`. -/
def zeroTestTerm : ClosedIOTerm :=
  embClosed LambdaCalculus.zeroTest LambdaCalculus.zeroTest_closed

theorem zeroTestTerm_def :
    zeroTestTerm = embClosed LambdaCalculus.zeroTest LambdaCalculus.zeroTest_closed := by rfl

theorem zeroTestTerm_hasNoIO : zeroTestTerm.1.HasNoIO = true :=
  embTerm_hasNoIO _

/-- Doubling combinator `B` (`n ↦ 2 * n`) lifted to `ClosedIOTerm`. -/
def doubleCombTerm : ClosedIOTerm :=
  embClosed LambdaCalculus.doubleTerm LambdaCalculus.doubleTerm_closed

theorem doubleCombTerm_def :
    doubleCombTerm = embClosed LambdaCalculus.doubleTerm LambdaCalculus.doubleTerm_closed := by rfl

theorem doubleCombTerm_hasNoIO : doubleCombTerm.1.HasNoIO = true :=
  embTerm_hasNoIO _

/-- Successor-doubling combinator `C` (`n ↦ 2 * n + 1`) lifted to `ClosedIOTerm`. -/
def succDoubleCombTerm : ClosedIOTerm :=
  embClosed LambdaCalculus.succDoubleTerm LambdaCalculus.succDoubleTerm_closed

theorem succDoubleCombTerm_def :
    succDoubleCombTerm =
      embClosed LambdaCalculus.succDoubleTerm LambdaCalculus.succDoubleTerm_closed := by
  rfl

theorem succDoubleCombTerm_hasNoIO : succDoubleCombTerm.1.HasNoIO = true :=
  embTerm_hasNoIO _

/-- Parity-test combinator `E` lifted to `ClosedIOTerm`. -/
def evenTestTerm : ClosedIOTerm :=
  embClosed LambdaCalculus.evenTest LambdaCalculus.evenTest_closed

theorem evenTestTerm_def :
    evenTestTerm = embClosed LambdaCalculus.evenTest LambdaCalculus.evenTest_closed := by rfl

theorem evenTestTerm_hasNoIO : evenTestTerm.1.HasNoIO = true :=
  embTerm_hasNoIO _

/-- Halving combinator `H` (`n ↦ n / 2`) lifted to `ClosedIOTerm`. -/
def halfCombTerm : ClosedIOTerm :=
  embClosed LambdaCalculus.halfTerm LambdaCalculus.halfTerm_closed

theorem halfCombTerm_def :
    halfCombTerm = embClosed LambdaCalculus.halfTerm LambdaCalculus.halfTerm_closed := by rfl

theorem halfCombTerm_hasNoIO : halfCombTerm.1.HasNoIO = true :=
  embTerm_hasNoIO _

/-- Curry fixed-point combinator `Y` lifted to `ClosedIOTerm`. -/
def fixCombTerm : ClosedIOTerm :=
  embClosed LambdaCalculus.combY LambdaCalculus.combY_closed

theorem fixCombTerm_def :
    fixCombTerm = embClosed LambdaCalculus.combY LambdaCalculus.combY_closed := by rfl

theorem fixCombTerm_hasNoIO : fixCombTerm.1.HasNoIO = true :=
  embTerm_hasNoIO _

private def iterAppIO : ℕ → IOTerm → IOTerm → IOTerm
  | 0, _, x => x
  | n + 1, f, x => .app f (iterAppIO n f x)

private lemma embTerm_iterApp (n : ℕ) (f x : LambdaCalculus.Term) :
    embTerm (LambdaCalculus.iterApp n f x) = iterAppIO n (embTerm f) (embTerm x) := by
  induction n with
  | zero => simp [LambdaCalculus.iterApp_zero, iterAppIO]
  | succ n ih => simp [LambdaCalculus.iterApp_succ, iterAppIO, ih]

private lemma iterAppIO_subst (n m : ℕ) (f x u : IOTerm) :
    (iterAppIO n f x).subst m u = iterAppIO n (f.subst m u) (x.subst m u) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterAppIO, ih]

private lemma subst_iterAppIO_church (f x : IOTerm) :
    ∀ n : ℕ, ((iterAppIO n (.var 1) (.var 0)).subst 1 f).subst 0 x = iterAppIO n f x
  | 0 => by simp [iterAppIO]
  | n + 1 => by
    have hf : (f.shift 1 0).subst 0 x = f := by
      simpa using RawTerm.subst_shift_cancel f x 0 0 1 (le_refl 0) (by omega)
    rw [iterAppIO, RawTerm.subst_app, RawTerm.subst_app]
    simp only [RawTerm.subst_var, show ¬ (1 : ℕ) < 1 by omega, ↓reduceIte, hf]
    rw [subst_iterAppIO_church f x n, iterAppIO]

private lemma betaEquivTerm_of_betaStepsTerm {a b : IOTerm} (h : BetaStepsTerm a b) :
    BetaEquivTerm a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hr ih => exact .trans _ _ _ ih (.rel _ _ hr)

private lemma betaStepsTerm_beta_eq {t u r : IOTerm} (hr : t.subst 0 u = r) :
    BetaStepsTerm (.app (.lam t) u) r :=
  hr ▸ Relation.ReflTransGen.single (.beta t u)

private lemma betaStepsTerm_lam2_eq {body a b r : IOTerm}
    (hr : (body.subst 1 a).subst 0 b = r) :
    BetaStepsTerm (.app (.app (.lam (.lam body)) a) b) r :=
  (BetaStepsTerm.appLeft (betaStepsTerm_beta_eq (r := .lam (body.subst 1 a)) (by simp))).trans
    (betaStepsTerm_beta_eq hr)

private lemma betaStepsTerm_lam3_eq {body a b c r : IOTerm}
    (hr : ((body.subst 2 a).subst 1 b).subst 0 c = r) :
    BetaStepsTerm (.app (.app (.app (.lam (.lam (.lam body))) a) b) c) r :=
  (BetaStepsTerm.appLeft (BetaStepsTerm.appLeft
    (betaStepsTerm_beta_eq (r := .lam (.lam (body.subst 2 a))) (by simp)))).trans
    (betaStepsTerm_lam2_eq hr)

private lemma betaStepsTerm_church (n : ℕ) (f x : IOTerm) :
    BetaStepsTerm (.app (.app (churchIO n).1 f) x) (iterAppIO n f x) := by
  rw [churchIO_val, LambdaCalculus.church_def, embTerm_lam, embTerm_lam, embTerm_iterApp]
  exact betaStepsTerm_lam2_eq (subst_iterAppIO_church f x n)

/-- Doubling combinator law: `B (churchIO n) ≡β churchIO (2 * n)`. -/
theorem betaEquivTerm_doubleCombTerm (n : ℕ) :
    BetaEquivTerm (doubleCombTerm.app (churchIO n)).1 (churchIO (2 * n)).1 := by
  simpa [doubleCombTerm_def, churchIO_val] using
    embTerm_betaEquiv (LambdaCalculus.betaEquiv_doubleTerm n)

/-- Successor-doubling combinator law: `C (churchIO n) ≡β churchIO (2 * n + 1)`. -/
theorem betaEquivTerm_succDoubleCombTerm (n : ℕ) :
    BetaEquivTerm (succDoubleCombTerm.app (churchIO n)).1 (churchIO (2 * n + 1)).1 := by
  simpa [succDoubleCombTerm_def, churchIO_val] using
    embTerm_betaEquiv (LambdaCalculus.betaEquiv_succDoubleTerm n)

/-- Halving combinator law: `H (churchIO n) ≡β churchIO (n / 2)`. -/
theorem betaEquivTerm_halfCombTerm (n : ℕ) :
    BetaEquivTerm (halfCombTerm.app (churchIO n)).1 (churchIO (n / 2)).1 := by
  simpa [halfCombTerm_def, churchIO_val] using
    embTerm_betaEquiv (LambdaCalculus.betaEquiv_halfTerm n)

/-- Successor combinator law: `S (churchIO n) ≡β churchIO (n + 1)`. -/
theorem betaEquivTerm_succCombTerm (n : ℕ) :
    BetaEquivTerm (succCombTerm.app (churchIO n)).1 (churchIO (n + 1)).1 := by
  simpa [succCombTerm_def, churchIO_val] using
    embTerm_betaEquiv (LambdaCalculus.betaEquiv_succTerm n)

private lemma betaStepsTerm_iterApp_notTerm (k : ℕ) (s t : IOTerm) :
    BetaStepsTerm (.app (.app (embTerm (LambdaCalculus.iterApp k LambdaCalculus.notTerm
      LambdaCalculus.combK)) s) t) (if k % 2 = 0 then s else t) := by
  induction k generalizing s t with
  | zero =>
    simp only [Nat.zero_mod, ↓reduceIte, LambdaCalculus.iterApp_zero, LambdaCalculus.combK_def,
      embTerm_lam, embTerm_var]
    refine betaStepsTerm_lam2_eq ?_
    simp only [RawTerm.subst_var, ↓reduceIte, show ¬ (1 : ℕ) < 1 by omega]
    simpa using RawTerm.subst_shift_cancel s t 0 0 1 (le_refl 0) (by omega)
  | succ k ih =>
    have hnot : embTerm LambdaCalculus.notTerm =
        .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))) := by
      rw [LambdaCalculus.notTerm_def]; simp
    rw [LambdaCalculus.iterApp_succ, embTerm_app, hnot]
    have hstep : BetaStepsTerm (.app (.app (.app (.lam (.lam (.lam
        (.app (.app (.var 2) (.var 0)) (.var 1)))))
        (embTerm (LambdaCalculus.iterApp k LambdaCalculus.notTerm LambdaCalculus.combK))) s) t)
        (.app (.app (embTerm (LambdaCalculus.iterApp k LambdaCalculus.notTerm
          LambdaCalculus.combK)) t) s) := by
      refine betaStepsTerm_lam3_eq ?_
      let a := embTerm (LambdaCalculus.iterApp k LambdaCalculus.notTerm LambdaCalculus.combK)
      have ha2 : (a.shift 2 0).subst 1 s = a.shift 1 0 :=
        RawTerm.subst_shift_cancel a s 1 0 2 (Nat.zero_le 1) (by omega)
      have ha1 : (a.shift 1 0).subst 0 t = a := by
        simpa using RawTerm.subst_shift_cancel a t 0 0 1 (le_refl 0) (by omega)
      have hs1 : (s.shift 1 0).subst 0 t = s := by
        simpa using RawTerm.subst_shift_cancel s t 0 0 1 (le_refl 0) (by omega)
      simp [a, ha2, ha1, hs1]
    by_cases hk : k % 2 = 0
    · simpa [hk, show (k + 1) % 2 ≠ 0 by omega] using hstep.trans (ih t s)
    · simpa [hk, show (k + 1) % 2 = 0 by omega] using hstep.trans (ih t s)

private lemma subst_of_closedAt0 {P₀ : Type*} {C : Type*} {t u : RawTerm P₀ C}
    (m : ℕ) (ht : t.ClosedAt 0 = true) : t.subst m u = t :=
  RawTerm.subst_closed m u (RawTerm.closedAt_mono 0 m (Nat.zero_le m) ht)

private lemma shift_of_closedAt0 {P₀ : Type*} {C : Type*} {t : RawTerm P₀ C}
    (d c : ℕ) (ht : t.ClosedAt 0 = true) : t.shift d c = t :=
  RawTerm.shift_closed c d (RawTerm.closedAt_mono 0 c (Nat.zero_le c) ht)

private lemma betaStepsTerm_evenTest (k : ℕ) (s t : IOTerm) :
    BetaStepsTerm (.app (.app (.app evenTestTerm.1 (churchIO k).1) s) t)
      (if k % 2 = 0 then s else t) := by
  have heven : evenTestTerm.1 = .lam (.lam (.lam
      (.app (.app (.app (.app (.var 2) (embTerm LambdaCalculus.notTerm))
        (embTerm LambdaCalculus.combK)) (.var 1)) (.var 0)))) := by
    rw [evenTestTerm_def, embClosed_val, LambdaCalculus.evenTest_def]; simp
  have hhead : BetaStepsTerm (.app (.app (.app evenTestTerm.1 (churchIO k).1) s) t)
      (.app (.app (.app (.app (churchIO k).1 (embTerm LambdaCalculus.notTerm))
        (embTerm LambdaCalculus.combK)) s) t) := by
    rw [heven]
    refine betaStepsTerm_lam3_eq ?_
    have hs1 : (s.shift 1 0).subst 0 t = s := by
      simpa using RawTerm.subst_shift_cancel s t 0 0 1 (le_refl 0) (by omega)
    simp only [RawTerm.subst_app, RawTerm.subst_var, show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte,
      show (1 : ℕ) < 2 by omega, show (0 : ℕ) < 2 by omega,
      show ¬ (1 : ℕ) < 1 by omega, show (0 : ℕ) < 1 by omega,
      show ¬ (0 : ℕ) < 0 by omega, RawTerm.shift_zero,
      shift_of_closedAt0 _ _ (churchIO k).2, subst_of_closedAt0 _ (churchIO k).2,
      subst_of_closedAt0 _ ((embTerm_closedAt _ 0).mp LambdaCalculus.notTerm_closed),
      subst_of_closedAt0 _ ((embTerm_closedAt _ 0).mp LambdaCalculus.combK_closed), hs1]
  have hmid : BetaStepsTerm (.app (.app (.app (.app (churchIO k).1
      (embTerm LambdaCalculus.notTerm)) (embTerm LambdaCalculus.combK)) s) t)
      (.app (.app (embTerm (LambdaCalculus.iterApp k LambdaCalculus.notTerm
        LambdaCalculus.combK)) s) t) := by
    refine BetaStepsTerm.appLeft (BetaStepsTerm.appLeft ?_)
    have hlc := LambdaCalculus.betaSteps_church k LambdaCalculus.notTerm LambdaCalculus.combK
    simpa only [churchIO_val, embTerm_app] using embTerm_betaSteps hlc
  exact hhead.trans (hmid.trans (betaStepsTerm_iterApp_notTerm k s t))

/-- Even parity-test law: `E (churchIO (2 * n)) s t ≡β s` for all `s, t : ClosedIOTerm`. -/
theorem betaEquivTerm_evenTestTerm_even (n : ℕ) (s t : ClosedIOTerm) :
    BetaEquivTerm (((evenTestTerm.app (churchIO (2 * n))).app s).app t).1 s.1 := by
  have h := betaStepsTerm_evenTest (2 * n) s.1 t.1
  simp only [Nat.mul_mod_right, ↓reduceIte] at h
  simp only [ClosedTerm.app_val]
  exact betaEquivTerm_of_betaStepsTerm h

/-- Odd parity-test law: `E (churchIO (2 * n + 1)) s t ≡β t` for `s, t : ClosedIOTerm`. -/
theorem betaEquivTerm_evenTestTerm_odd (n : ℕ) (s t : ClosedIOTerm) :
    BetaEquivTerm (((evenTestTerm.app (churchIO (2 * n + 1))).app s).app t).1 t.1 := by
  have h := betaStepsTerm_evenTest (2 * n + 1) s.1 t.1
  simp only [show (2 * n + 1) % 2 ≠ 0 by omega, ↓reduceIte] at h
  simp only [ClosedTerm.app_val]
  exact betaEquivTerm_of_betaStepsTerm h

private lemma betaStepsTerm_zeroTest_head (n : ℕ) (s t : IOTerm) :
    BetaStepsTerm (.app (.app (.app zeroTestTerm.1 (churchIO n).1) s) t)
      (.app (.app (churchIO n).1 (.lam (t.shift 1 0))) s) := by
  have hzero : zeroTestTerm.1 =
      .lam (.lam (.lam (.app (.app (.var 2) (.lam (.var 1))) (.var 1)))) := by
    rw [zeroTestTerm_def, embClosed_val, LambdaCalculus.zeroTest_def]; simp
  rw [hzero]
  refine betaStepsTerm_lam3_eq ?_
  have hs1 : (s.shift 1 0).subst 0 t = s := by
    simpa using RawTerm.subst_shift_cancel s t 0 0 1 (le_refl 0) (by omega)
  simp only [RawTerm.subst_app, RawTerm.subst_lam, RawTerm.subst_var,
    show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte,
    show (1 : ℕ) < 3 by omega, show (1 : ℕ) < 2 by omega,
    show ¬ (1 : ℕ) < 1 by omega,
    shift_of_closedAt0 _ _ (churchIO n).2,
    subst_of_closedAt0 _ (churchIO n).2, hs1]

/-- Zero-test base law: `Z (churchIO 0) s t ≡β s` for all `s, t : ClosedIOTerm`. -/
theorem betaEquivTerm_zeroTestTerm_zero (s t : ClosedIOTerm) :
    BetaEquivTerm (((zeroTestTerm.app (churchIO 0)).app s).app t).1 s.1 := by
  simp only [ClosedTerm.app_val]
  exact betaEquivTerm_of_betaStepsTerm
    ((betaStepsTerm_zeroTest_head 0 s.1 t.1).trans
      (betaStepsTerm_church 0 (.lam (t.1.shift 1 0)) s.1))

/-- Zero-test successor law: `Z (churchIO (n + 1)) s t ≡β t` for all `s, t : ClosedIOTerm`. -/
theorem betaEquivTerm_zeroTestTerm_succ (n : ℕ) (s t : ClosedIOTerm) :
    BetaEquivTerm (((zeroTestTerm.app (churchIO (n + 1))).app s).app t).1 t.1 := by
  simp only [ClosedTerm.app_val]
  refine betaEquivTerm_of_betaStepsTerm
    ((betaStepsTerm_zeroTest_head (n + 1) s.1 t.1).trans
      ((betaStepsTerm_church (n + 1) (.lam (t.1.shift 1 0)) s.1).trans ?_))
  simp only [iterAppIO]
  refine betaStepsTerm_beta_eq ?_
  simpa using RawTerm.subst_shift_cancel t.1 (iterAppIO n (.lam (t.1.shift 1 0)) s.1)
    0 0 1 (le_refl 0) (by omega)

/-- Fixed-point combinator unfolding law: `Y t ≡β t (Y t)` for every `t : ClosedIOTerm`. -/
theorem betaEquivTerm_fixCombTerm (t : ClosedIOTerm) :
    BetaEquivTerm (fixCombTerm.app t).1 (t.app (fixCombTerm.app t)).1 := by
  have hY : fixCombTerm.1 = .lam (.app (embTerm LambdaCalculus.combYBody)
      (embTerm LambdaCalculus.combYBody)) := by
    rw [fixCombTerm_def, embClosed_val, LambdaCalculus.combY_def, embTerm_lam, embTerm_app]
  let w : IOTerm := (embTerm LambdaCalculus.combYBody).subst 0 t.1
  have h1 : BetaStepsTerm (fixCombTerm.app t).1 (.app w w) := by
    rw [ClosedTerm.app_val, hY]
    exact betaStepsTerm_beta_eq (by simp [w])
  have hw : w = .lam (.app (t.1.shift 1 0) (.app (.var 0) (.var 0))) := by
    simp [w, LambdaCalculus.combYBody_def]
  have h2 : BetaStepsTerm (.app w w) (.app t.1 (.app w w)) := by
    rw [hw]
    refine betaStepsTerm_beta_eq ?_
    have hcan : (t.1.shift 1 0).subst 0 (.lam (.app (t.1.shift 1 0) (.app (.var 0) (.var 0)))) =
        t.1 := by
      simpa using RawTerm.subst_shift_cancel t.1
        (.lam (.app (t.1.shift 1 0) (.app (.var 0) (.var 0)))) 0 0 1 (le_refl 0) (by omega)
    simp [hcan]
  have h12 : BetaEquivTerm (fixCombTerm.app t).1 (.app t.1 (.app w w)) :=
    betaEquivTerm_of_betaStepsTerm (h1.trans h2)
  have hback : BetaEquivTerm (.app t.1 (.app w w)) (t.app (fixCombTerm.app t)).1 := by
    rw [ClosedTerm.app_val]
    exact BetaEquivTerm.appRight (.symm _ _ (betaEquivTerm_of_betaStepsTerm h1))
  exact .trans _ _ _ h12 hback

private lemma closedAt_of_closedAt0 {P₀ : Type*} {C : Type*} {t : RawTerm P₀ C}
    (n : ℕ) (ht : t.ClosedAt 0 = true) : t.ClosedAt n = true :=
  RawTerm.closedAt_mono 0 n (Nat.zero_le n) ht

/-- Storage operator `F = λ h y. h (S y)` for Church numerals. -/
def storageOpF : ClosedIOTerm :=
  ⟨.lam (.lam (.app (.var 1) (.app succCombTerm.1 (.var 0)))), by
    simp [closedAt_of_closedAt0 2 succCombTerm.2]⟩

theorem storageOpF_def :
    storageOpF =
      ⟨.lam (.lam (.app (.var 1) (.app succCombTerm.1 (.var 0)))), by
        simp [closedAt_of_closedAt0 2 succCombTerm.2]⟩ := by
  rfl

@[simp] theorem storageOpF_val :
    storageOpF.1 = .lam (.lam (.app (.var 1) (.app succCombTerm.1 (.var 0)))) := by rfl

/-- `storageOpF` is free of primitive I/O instructions (`HasNoIO = true`). -/
theorem storageOpF_hasNoIO : storageOpF.1.HasNoIO = true := by
  simp [succCombTerm_hasNoIO]

/-- `storageOpF` contains no continuation terms (`HasNoK = true`). -/
theorem storageOpF_hasNoK : storageOpF.1.HasNoK = true := by
  simp [succCombTerm_def]

/-- Step body `Q = λ x n. r (x (B n)) (x (C n)) n` of the binary reader `R`. -/
def readStepQ : ClosedIOTerm :=
  ⟨.lam (.lam (.app (.app (.app (.const .read)
    (.app (.var 1) (.app doubleCombTerm.1 (.var 0))))
    (.app (.var 1) (.app succDoubleCombTerm.1 (.var 0)))) (.var 0))), by
    simp [closedAt_of_closedAt0 2 doubleCombTerm.2,
      closedAt_of_closedAt0 2 succDoubleCombTerm.2]⟩

theorem readStepQ_def :
    readStepQ =
      ⟨.lam (.lam (.app (.app (.app (.const .read)
        (.app (.var 1) (.app doubleCombTerm.1 (.var 0))))
        (.app (.var 1) (.app succDoubleCombTerm.1 (.var 0)))) (.var 0))), by
        simp [closedAt_of_closedAt0 2 doubleCombTerm.2,
          closedAt_of_closedAt0 2 succDoubleCombTerm.2]⟩ := by
  rfl

@[simp] theorem readStepQ_val :
    readStepQ.1 = .lam (.lam (.app (.app (.app (.const .read)
      (.app (.var 1) (.app doubleCombTerm.1 (.var 0))))
      (.app (.var 1) (.app succDoubleCombTerm.1 (.var 0)))) (.var 0))) := by
  rfl

theorem readStepQ_hasNoIO : readStepQ.1.HasNoIO = false := by simp

theorem readStepQ_hasNoK : readStepQ.1.HasNoK = true := by
  simp [doubleCombTerm_def, succDoubleCombTerm_def]

/-- Binary reading combinator `R = Y Q 0̄`. -/
def readOpR : ClosedIOTerm :=
  (fixCombTerm.app readStepQ).app (churchIO 0)

theorem readOpR_def :
    readOpR = (fixCombTerm.app readStepQ).app (churchIO 0) := by rfl

theorem readOpR_hasNoIO : readOpR.1.HasNoIO = false := by
  simp [readOpR_def]

/-- Step body `V = λ x n. Z n end (E n (w0 x (H n)) (w1 x (H n)))` of `W`. -/
def writeStepV : ClosedIOTerm :=
  ⟨.lam (.lam (.app (.app (.app zeroTestTerm.1 (.var 0)) (.const .stop))
    (.app (.app (.app evenTestTerm.1 (.var 0))
      (.app (.app (.const .writeZero) (.var 1)) (.app halfCombTerm.1 (.var 0))))
      (.app (.app (.const .writeOne) (.var 1)) (.app halfCombTerm.1 (.var 0)))))), by
    simp [closedAt_of_closedAt0 2 zeroTestTerm.2, closedAt_of_closedAt0 2 evenTestTerm.2,
      closedAt_of_closedAt0 2 halfCombTerm.2]⟩

theorem writeStepV_def :
    writeStepV =
      ⟨.lam (.lam (.app (.app (.app zeroTestTerm.1 (.var 0)) (.const .stop))
        (.app (.app (.app evenTestTerm.1 (.var 0))
          (.app (.app (.const .writeZero) (.var 1)) (.app halfCombTerm.1 (.var 0))))
          (.app (.app (.const .writeOne) (.var 1)) (.app halfCombTerm.1 (.var 0)))))), by
        simp [closedAt_of_closedAt0 2 zeroTestTerm.2, closedAt_of_closedAt0 2 evenTestTerm.2,
          closedAt_of_closedAt0 2 halfCombTerm.2]⟩ := by
  rfl

@[simp] theorem writeStepV_val :
    writeStepV.1 = .lam (.lam (.app (.app (.app zeroTestTerm.1 (.var 0)) (.const .stop))
      (.app (.app (.app evenTestTerm.1 (.var 0))
        (.app (.app (.const .writeZero) (.var 1)) (.app halfCombTerm.1 (.var 0))))
        (.app (.app (.const .writeOne) (.var 1)) (.app halfCombTerm.1 (.var 0)))))) := by
  rfl

theorem writeStepV_hasNoIO : writeStepV.1.HasNoIO = false := by simp

theorem writeStepV_hasNoK : writeStepV.1.HasNoK = true := by
  simp [zeroTestTerm_def, evenTestTerm_def, halfCombTerm_def]

/-- Binary writing combinator `W = Y V`. -/
def writeOpW : ClosedIOTerm :=
  fixCombTerm.app writeStepV

theorem writeOpW_def : writeOpW = fixCombTerm.app writeStepV := by rfl

theorem writeOpW_hasNoIO : writeOpW.1.HasNoIO = false := by
  simp [writeOpW_def]

/-! ## 3. The Three Expressivity Lemmas -/

private def fixHalfIO (H : ClosedIOTerm) : ClosedIOTerm :=
  ⟨(embTerm LambdaCalculus.combYBody).subst 0 H.1,
    RawTerm.closed_subst_zero ((embTerm_closedAt _ 1).mp LambdaCalculus.combYBody_closedAt) H.2⟩

private def fixAppIO (H : ClosedIOTerm) : ClosedIOTerm :=
  (fixHalfIO H).app (fixHalfIO H)

private lemma ioExecSteps_of_kred (ι o : List Bool) {t u : ClosedIOTerm} {π ρ : ClosedIOStack}
    (h : KRed (t, π) (u, ρ)) :
    Relation.ReflTransGen IOExecStep (.pair t π, ι, o) (.pair u ρ, ι, o) :=
  Relation.ReflTransGen.single (.tau h)

private lemma ioExecSteps_fixComb_fixApp (H : ClosedIOTerm) (π : ClosedIOStack)
    (ι o : List Bool) :
    Relation.ReflTransGen IOExecStep
      (.pair (fixCombTerm.app H) π, ι, o) (.pair (fixAppIO H) π, ι, o) := by
  have h1 : KRed (fixCombTerm.app H, π) (fixCombTerm, .cons H π) := .push _ _ _
  let yBody : { t : IOTerm // t.ClosedAt 1 = true } :=
    ⟨.app (embTerm LambdaCalculus.combYBody) (embTerm LambdaCalculus.combYBody), by
      simp [(embTerm_closedAt _ 1).mp LambdaCalculus.combYBody_closedAt]⟩
  have hlam : fixCombTerm = ClosedTerm.lam yBody := Subtype.ext (by
    simp [fixCombTerm_def, LambdaCalculus.combY_def, yBody])
  have hbeta : ClosedTerm.betaApp yBody H = fixAppIO H :=
    Subtype.ext (by simp [yBody, fixAppIO, fixHalfIO])
  have h2 : KRed (fixCombTerm, .cons H π) (fixAppIO H, π) := by
    rw [hlam, ← hbeta]; exact .pop yBody H π
  exact (ioExecSteps_of_kred ι o h1).trans (ioExecSteps_of_kred ι o h2)

private lemma ioExecSteps_fixApp_unroll (H : ClosedIOTerm) (π : ClosedIOStack)
    (ι o : List Bool) :
    Relation.ReflTransGen IOExecStep
      (.pair (fixAppIO H) π, ι, o) (.pair (H.app (fixAppIO H)) π, ι, o) := by
  have h1 : KRed (fixAppIO H, π) (fixHalfIO H, .cons (fixHalfIO H) π) := by
    rw [fixAppIO]; exact .push _ _ _
  let halfBody : { t : IOTerm // t.ClosedAt 1 = true } :=
    ⟨.app H.1 (.app (.var 0) (.var 0)), by simp [RawTerm.closedAt_mono 0 1 (by omega) H.2]⟩
  have hlam : fixHalfIO H = ClosedTerm.lam halfBody := Subtype.ext (by
    simp [fixHalfIO, LambdaCalculus.combYBody_def, RawTerm.shift_closed 0 1 H.2, halfBody])
  have hbeta : ClosedTerm.betaApp halfBody (fixHalfIO H) = H.app (fixAppIO H) :=
    Subtype.ext (by simp [halfBody, fixAppIO, RawTerm.subst_closed 0 _ H.2])
  have h2 : KRed (fixHalfIO H, .cons (fixHalfIO H) π) (H.app (fixAppIO H), π) := by
    have hk := KRed.pop halfBody (fixHalfIO H) π
    rwa [← hlam, hbeta] at hk
  exact (ioExecSteps_of_kred ι o h1).trans (ioExecSteps_of_kred ι o h2)

private lemma ioExecSteps_readStep_unfold (acc : ClosedIOTerm) (π : ClosedIOStack)
    (bs o : List Bool) :
    Relation.ReflTransGen IOExecStep
      (.pair (fixAppIO readStepQ) (.cons acc π), bs, o)
      (.pair (.const .read)
        (.cons ((fixAppIO readStepQ).app (doubleCombTerm.app acc))
          (.cons ((fixAppIO readStepQ).app (succDoubleCombTerm.app acc))
            (.cons acc π))), bs, o) := by
  let x := fixAppIO readStepQ
  have h1 := ioExecSteps_fixApp_unroll readStepQ (.cons acc π) bs o
  have h2 : KRed (readStepQ.app x, .cons acc π) (readStepQ, .cons x (.cons acc π)) :=
    .push _ _ _
  let qBody : { t : IOTerm // t.ClosedAt 1 = true } :=
    ⟨.lam (.app (.app (.app (.const .read)
      (.app (.var 1) (.app doubleCombTerm.1 (.var 0))))
      (.app (.var 1) (.app succDoubleCombTerm.1 (.var 0)))) (.var 0)), by
      simp [closedAt_of_closedAt0 2 doubleCombTerm.2,
        closedAt_of_closedAt0 2 succDoubleCombTerm.2]⟩
  have hq : readStepQ = ClosedTerm.lam qBody := Subtype.ext (by simp [qBody])
  have h3 : KRed (readStepQ, .cons x (.cons acc π)) (.betaApp qBody x, .cons acc π) := by
    rw [hq]; exact .pop qBody x (.cons acc π)
  let q1Body : { t : IOTerm // t.ClosedAt 1 = true } :=
    ⟨.app (.app (.app (.const .read)
      (.app x.1 (.app doubleCombTerm.1 (.var 0))))
      (.app x.1 (.app succDoubleCombTerm.1 (.var 0)))) (.var 0), by
      simp [closedAt_of_closedAt0 1 x.2, closedAt_of_closedAt0 1 doubleCombTerm.2,
        closedAt_of_closedAt0 1 succDoubleCombTerm.2]⟩
  have hq1 : ClosedTerm.betaApp qBody x = ClosedTerm.lam q1Body := Subtype.ext (by
    simp [qBody, q1Body, shift_of_closedAt0 _ _ x.2, subst_of_closedAt0 _ doubleCombTerm.2,
      subst_of_closedAt0 _ succDoubleCombTerm.2])
  have h4 : KRed (.betaApp qBody x, .cons acc π) (.betaApp q1Body acc, π) := by
    rw [hq1]; exact .pop q1Body acc π
  let t0 := x.app (doubleCombTerm.app acc)
  let t1 := x.app (succDoubleCombTerm.app acc)
  have hres : ClosedTerm.betaApp q1Body acc =
      ((ClosedTerm.const .read |>.app t0).app t1).app acc := Subtype.ext (by
    simp [q1Body, t0, t1, subst_of_closedAt0 _ x.2, subst_of_closedAt0 _ doubleCombTerm.2,
      subst_of_closedAt0 _ succDoubleCombTerm.2, shift_of_closedAt0 _ _ acc.2])
  have h5 : KRed (.betaApp q1Body acc, π)
      (((ClosedTerm.const .read).app t0).app t1, .cons acc π) := by
    rw [hres]; exact .push _ _ _
  have h6 : KRed (((ClosedTerm.const .read).app t0).app t1, .cons acc π)
      ((ClosedTerm.const .read).app t0, .cons t1 (.cons acc π)) := .push _ _ _
  have h7 : KRed ((ClosedTerm.const .read).app t0, .cons t1 (.cons acc π))
      (.const .read, .cons t0 (.cons t1 (.cons acc π))) := .push _ _ _
  exact h1.trans ((ioExecSteps_of_kred bs o h2).trans ((ioExecSteps_of_kred bs o h3).trans
    ((ioExecSteps_of_kred bs o h4).trans ((ioExecSteps_of_kred bs o h5).trans
      ((ioExecSteps_of_kred bs o h6).trans (ioExecSteps_of_kred bs o h7))))))

private def binAccum (a : ℕ) (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) a

private lemma binAccum_bin_zero (n : ℕ) : binAccum 0 (bin n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [binAccum, bin_zero]
    | succ m =>
      let k := m + 1
      have hdiv : k / 2 < k := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · have hpos : 0 < k / 2 := by omega
        have hbin : bin k = bin (k / 2) ++ [false] := by
          have hk : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk]
          exact bin_two_mul hpos
        change binAccum 0 (bin k) = k
        rw [hbin]
        simp only [binAccum, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        change 2 * binAccum 0 (bin (k / 2)) = k
        rw [ih (k / 2) hdiv]; omega
      · have hbin : bin k = bin (k / 2) ++ [true] := by
          have hk : k = 2 * (k / 2) + 1 := by omega
          conv_lhs => rw [hk]
          exact bin_two_mul_add_one (k / 2)
        change binAccum 0 (bin k) = k
        rw [hbin]
        simp only [binAccum, List.foldl_append, List.foldl_cons, List.foldl_nil, ↓reduceIte]
        change 2 * binAccum 0 (bin (k / 2)) + 1 = k
        rw [ih (k / 2) hdiv]; omega

private lemma ioExecSteps_readStep_stack :
    ∀ (bs : List Bool) (a : ℕ) (acc : ClosedIOTerm) (π : ClosedIOStack) (o : List Bool),
      BetaEquivTerm acc.1 (churchIO a).1 →
      ∃ q : ClosedIOTerm, BetaEquivTerm q.1 (churchIO (binAccum a bs)).1 ∧
        Relation.ReflTransGen IOExecStep
          (.pair (fixAppIO readStepQ) (.cons acc π), bs, o) (.pair q π, [], o)
  | [], a, acc, π, o, hacc => by
    refine ⟨acc, hacc, (ioExecSteps_readStep_unfold acc π [] o).trans
      (Relation.ReflTransGen.single (.re _ _ _ π o))⟩
  | false :: bs, a, acc, π, o, hacc => by
    let acc' := doubleCombTerm.app acc
    have hacc' : BetaEquivTerm acc'.1 (churchIO (2 * a)).1 := by
      refine .trans _ _ _ ?_ (betaEquivTerm_doubleCombTerm a)
      simpa only [acc', ClosedTerm.app_val] using BetaEquivTerm.appRight hacc
    obtain ⟨q, hq, hsteps⟩ := ioExecSteps_readStep_stack bs (2 * a) acc' π o hacc'
    have h0 := ioExecSteps_readStep_unfold acc π (false :: bs) o
    have hr := Relation.ReflTransGen.single (IOExecStep.r0
      ((fixAppIO readStepQ).app acc')
      ((fixAppIO readStepQ).app (succDoubleCombTerm.app acc)) acc π bs o)
    have hpush := ioExecSteps_of_kred bs o (KRed.push (fixAppIO readStepQ) acc' π)
    refine ⟨q, ?_, h0.trans (hr.trans (hpush.trans hsteps))⟩
    simpa [binAccum, List.foldl_cons] using hq
  | true :: bs, a, acc, π, o, hacc => by
    let acc' := succDoubleCombTerm.app acc
    have hacc' : BetaEquivTerm acc'.1 (churchIO (2 * a + 1)).1 := by
      refine .trans _ _ _ ?_ (betaEquivTerm_succDoubleCombTerm a)
      simpa only [acc', ClosedTerm.app_val] using BetaEquivTerm.appRight hacc
    obtain ⟨q, hq, hsteps⟩ := ioExecSteps_readStep_stack bs (2 * a + 1) acc' π o hacc'
    have h0 := ioExecSteps_readStep_unfold acc π (true :: bs) o
    have hr := Relation.ReflTransGen.single (IOExecStep.r1
      ((fixAppIO readStepQ).app (doubleCombTerm.app acc))
      ((fixAppIO readStepQ).app acc') acc π bs o)
    have hpush := ioExecSteps_of_kred bs o (KRed.push (fixAppIO readStepQ) acc' π)
    refine ⟨q, ?_, h0.trans (hr.trans (hpush.trans hsteps))⟩
    simpa [binAccum, List.foldl_cons] using hq

/-- Generalized operational reachability for the binary reader loop `(Y Q churchIO a) ⋆ π`. -/
theorem ioExecSteps_readStep (a : ℕ) (bs : List Bool) (π : ClosedIOStack) (o : List Bool) :
    ∃ q : ClosedIOTerm,
      BetaEquivTerm q.1 (churchIO (bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) a)).1 ∧
      Relation.ReflTransGen IOExecStep
        (.pair ((fixCombTerm.app readStepQ).app (churchIO a)) π, bs, o) (.pair q π, [], o) := by
  have h1 := ioExecSteps_of_kred bs o (KRed.push (fixCombTerm.app readStepQ) (churchIO a) π)
  have h2 := ioExecSteps_fixComb_fixApp readStepQ (.cons (churchIO a) π) bs o
  obtain ⟨q, hq, h3⟩ := ioExecSteps_readStep_stack bs a (churchIO a) π o (.refl _)
  exact ⟨q, hq, h1.trans (h2.trans h3)⟩

/-- Generalized `⊤`-equivalence for the binary reader loop `(Y Q churchIO a) ⋆ π`. -/
theorem topEquiv_readStep (a : ℕ) (bs : List Bool) (π : ClosedIOStack) (o : List Bool) :
    TopEquiv
      (.pair ((fixCombTerm.app readStepQ).app (churchIO a)) π, bs, o)
      (.pair (churchIO (bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) a)) π, [], o) := by
  obtain ⟨q, hq, hsteps⟩ := ioExecSteps_readStep a bs π o
  exact topEquiv_trans (TopEquiv.of_ioExecSteps hsteps) (TopEquiv.of_betaEquivTerm hq [] o)

/-- Operational reachability for the binary reader `readOpR`: `(R ⋆ π, bin n, o)` steps directly
via `KRed` (`tau`) and `r0`/`r1`/`re` to `(q ⋆ π, [], o)` with `q ≡β churchIO n`. -/
theorem ioExecSteps_readOpR (n : ℕ) (π : ClosedIOStack) (o : List Bool) :
    ∃ q : ClosedIOTerm, BetaEquivTerm q.1 (churchIO n).1 ∧
      Relation.ReflTransGen IOExecStep (.pair readOpR π, bin n, o) (.pair q π, [], o) := by
  obtain ⟨q, hq, hsteps⟩ := ioExecSteps_readStep 0 (bin n) π o
  have hacc : binAccum 0 (bin n) = n := binAccum_bin_zero n
  change BetaEquivTerm q.1 (churchIO (binAccum 0 (bin n))).1 at hq
  rw [hacc] at hq
  exact ⟨q, hq, by simpa [readOpR_def] using hsteps⟩

/-- Reading `⊤`-equivalence for `readOpR`: `(R ⋆ π, bin n, o) ~⊤ (churchIO n ⋆ π, [], o)`. -/
theorem topEquiv_readOpR (n : ℕ) (π : ClosedIOStack) (o : List Bool) :
    TopEquiv (.pair readOpR π, bin n, o) (.pair (churchIO n) π, [], o) := by
  obtain ⟨q, hq, hsteps⟩ := ioExecSteps_readOpR n π o
  exact topEquiv_trans (TopEquiv.of_ioExecSteps hsteps) (TopEquiv.of_betaEquivTerm hq [] o)

private lemma betaStepsTerm_storageOpF_step {h y : IOTerm} (hh : h.ClosedAt 0 = true) :
    BetaStepsTerm (.app (.app storageOpF.1 h) y) (.app h (.app succCombTerm.1 y)) := by
  rw [storageOpF_val]
  refine betaStepsTerm_lam2_eq ?_
  simp [shift_of_closedAt0 _ _ hh, subst_of_closedAt0 _ hh,
    subst_of_closedAt0 _ succCombTerm.2]

private lemma closedAt_iterAppIO {n : ℕ} {f x : IOTerm}
    (hf : f.ClosedAt 0 = true) (hx : x.ClosedAt 0 = true) :
    (iterAppIO n f x).ClosedAt 0 = true := by
  induction n with
  | zero => exact hx
  | succ n ih => simp [iterAppIO, hf, ih]

private lemma betaEquivTerm_storageOpF_iter (k m : ℕ) (t : ClosedIOTerm) :
    BetaEquivTerm ((iterAppIO k storageOpF.1 t.1).app (churchIO m).1)
      (t.1.app (churchIO (k + m)).1) := by
  induction k generalizing m with
  | zero => simp only [iterAppIO, Nat.zero_add]; exact .refl _
  | succ k ih =>
    simp only [iterAppIO]
    have hclosed : (iterAppIO k storageOpF.1 t.1).ClosedAt 0 = true :=
      closedAt_iterAppIO storageOpF.2 t.2
    have hstep := betaEquivTerm_of_betaStepsTerm
      (betaStepsTerm_storageOpF_step (y := (churchIO m).1) hclosed)
    have hsucc : BetaEquivTerm
        (.app (iterAppIO k storageOpF.1 t.1) (.app succCombTerm.1 (churchIO m).1))
        (.app (iterAppIO k storageOpF.1 t.1) (churchIO (m + 1)).1) := by
      refine BetaEquivTerm.appRight ?_
      simpa only [ClosedTerm.app_val] using betaEquivTerm_succCombTerm m
    have hrec := ih (m + 1)
    rw [show k + (m + 1) = k + 1 + m by omega] at hrec
    exact .trans _ _ _ hstep (.trans _ _ _ hsucc hrec)

/-- Storage operator β-equivalence:
`churchIO n · F · t · churchIO 0 ≡β t · churchIO n` for every closed term `t`. -/
theorem betaEquivTerm_storageOpF (n : ℕ) (t : ClosedIOTerm) :
    BetaEquivTerm
      ((ClosedTerm.app (.app (churchIO n) storageOpF) t).app (churchIO 0)).1
      (t.app (churchIO n)).1 := by
  simp only [ClosedTerm.app_val]
  have h1 : BetaEquivTerm
      (((churchIO n).1.app storageOpF.1).app t.1 |>.app (churchIO 0).1)
      ((iterAppIO n storageOpF.1 t.1).app (churchIO 0).1) :=
    BetaEquivTerm.appLeft (betaEquivTerm_of_betaStepsTerm
      (betaStepsTerm_church n storageOpF.1 t.1))
  have h2 := betaEquivTerm_storageOpF_iter n 0 t
  simp only [Nat.add_zero] at h2
  exact .trans _ _ _ h1 h2

/-- Storage operator `⊤`-equivalence on arbitrary stacks. -/
theorem topEquiv_storageOpF (n : ℕ) (t : ClosedIOTerm) (π : ClosedIOStack)
    (ι o : List Bool) :
    TopEquiv
      (.pair ((ClosedTerm.app (.app (churchIO n) storageOpF) t).app (churchIO 0)) π, ι, o)
      (.pair (t.app (churchIO n)) π, ι, o) :=
  TopEquiv.of_betaEquivTerm (betaEquivTerm_storageOpF n t) ι o

/-- Stack-push form of storage operator `⊤`-equivalence:
`(churchIO n ⋆ F · t · 0̄ · π, ι, o) ~⊤ (t · churchIO n ⋆ π, ι, o)`. -/
theorem topEquiv_storageOpF_stack (n : ℕ) (t : ClosedIOTerm) (π : ClosedIOStack)
    (ι o : List Bool) :
    TopEquiv
      (.pair (churchIO n) (.cons storageOpF (.cons t (.cons (churchIO 0) π))), ι, o)
      (.pair (t.app (churchIO n)) π, ι, o) := by
  have hk1 : TopEquiv
      (.pair (((churchIO n).app storageOpF).app t |>.app (churchIO 0)) π, ι, o)
      (.pair (((churchIO n).app storageOpF).app t) (.cons (churchIO 0) π), ι, o) :=
    TopEquiv.of_kred (.push _ _ _) ι o
  have hk2 : TopEquiv
      (.pair (((churchIO n).app storageOpF).app t) (.cons (churchIO 0) π), ι, o)
      (.pair ((churchIO n).app storageOpF) (.cons t (.cons (churchIO 0) π)), ι, o) :=
    TopEquiv.of_kred (.push _ _ _) ι o
  have hk3 : TopEquiv
      (.pair ((churchIO n).app storageOpF) (.cons t (.cons (churchIO 0) π)), ι, o)
      (.pair (churchIO n) (.cons storageOpF (.cons t (.cons (churchIO 0) π))), ι, o) :=
    TopEquiv.of_kred (.push _ _ _) ι o
  exact topEquiv_trans (topEquiv_symm (topEquiv_trans hk1 (topEquiv_trans hk2 hk3)))
    (topEquiv_storageOpF n t π ι o)

private lemma betaEquivTerm_writeOpW_unfold (n : ℕ) :
    BetaEquivTerm (writeOpW.app (churchIO n)).1
      (.app (.app (.app zeroTestTerm.1 (churchIO n).1) (.const .stop))
        (.app (.app (.app evenTestTerm.1 (churchIO n).1)
          (.app (.app (.const .writeZero) writeOpW.1) (.app halfCombTerm.1 (churchIO n).1)))
          (.app (.app (.const .writeOne) writeOpW.1) (.app halfCombTerm.1 (churchIO n).1)))) := by
  have hY : BetaEquivTerm (writeOpW.app (churchIO n)).1
      ((writeStepV.app writeOpW).app (churchIO n)).1 := by
    simp only [ClosedTerm.app_val, writeOpW_def]
    refine BetaEquivTerm.appLeft ?_
    simpa only [ClosedTerm.app_val] using betaEquivTerm_fixCombTerm writeStepV
  have hV : BetaStepsTerm ((writeStepV.app writeOpW).app (churchIO n)).1
      (.app (.app (.app zeroTestTerm.1 (churchIO n).1) (.const .stop))
        (.app (.app (.app evenTestTerm.1 (churchIO n).1)
          (.app (.app (.const .writeZero) writeOpW.1) (.app halfCombTerm.1 (churchIO n).1)))
          (.app (.app (.const .writeOne) writeOpW.1) (.app halfCombTerm.1 (churchIO n).1)))) := by
    simp only [ClosedTerm.app_val, writeStepV_val]
    refine betaStepsTerm_lam2_eq ?_
    simp [subst_of_closedAt0 _ zeroTestTerm.2, subst_of_closedAt0 _ evenTestTerm.2,
      subst_of_closedAt0 _ halfCombTerm.2, shift_of_closedAt0 _ _ writeOpW.2,
      subst_of_closedAt0 _ writeOpW.2, shift_of_closedAt0 _ _ (churchIO n).2]
  exact .trans _ _ _ hY (betaEquivTerm_of_betaStepsTerm hV)

/-- Generalized writing `⊤`-equivalence:
`(W (churchIO n) ⋆ π, ι, o) ~⊤ (⊤, ι, bin n ++ o)`. -/
theorem topEquiv_writeOpW_append (n : ℕ) (π : ClosedIOStack) (ι o : List Bool) :
    TopEquiv (.pair (writeOpW.app (churchIO n)) π, ι, o) (.top, ι, bin n ++ o) := by
  induction n using Nat.strong_induction_on generalizing π o with
  | ind n ih =>
    cases n with
    | zero =>
      let b0 : ClosedIOTerm := ((evenTestTerm.app (churchIO 0)).app
        (((ClosedTerm.const .writeZero).app writeOpW).app
          (halfCombTerm.app (churchIO 0)))).app
        (((ClosedTerm.const .writeOne).app writeOpW).app (halfCombTerm.app (churchIO 0)))
      have hunf := betaEquivTerm_writeOpW_unfold 0
      have hz := betaEquivTerm_zeroTestTerm_zero (.const .stop) b0
      have hbeta : BetaEquivTerm (writeOpW.app (churchIO 0)).1
          (ClosedTerm.const .stop : ClosedIOTerm).1 := by
        refine .trans _ _ _ hunf ?_
        simpa [ClosedTerm.app_val, ClosedTerm.const_val, b0] using hz
      have hteq1 : TopEquiv (.pair (writeOpW.app (churchIO 0)) π, ι, o)
          (.pair (.const .stop) π, ι, o) := TopEquiv.of_betaEquivTerm hbeta ι o
      have hteq2 : TopEquiv (.pair (.const .stop) π, ι, o) (.top, ι, o) :=
        TopEquiv.of_ioExecSteps (Relation.ReflTransGen.single (.endStep π ι o))
      simpa [bin_zero] using topEquiv_trans hteq1 hteq2
    | succ m =>
      let k := m + 1
      let branch0 : ClosedIOTerm :=
        ((ClosedTerm.const .writeZero).app writeOpW).app (halfCombTerm.app (churchIO k))
      let branch1 : ClosedIOTerm :=
        ((ClosedTerm.const .writeOne).app writeOpW).app (halfCombTerm.app (churchIO k))
      have hunf := betaEquivTerm_writeOpW_unfold k
      have hz := betaEquivTerm_zeroTestTerm_succ m (.const .stop)
        (((evenTestTerm.app (churchIO k)).app branch0).app branch1)
      have hzeq : BetaEquivTerm (writeOpW.app (churchIO k)).1
          (((evenTestTerm.app (churchIO k)).app branch0).app branch1).1 := by
        refine .trans _ _ _ hunf ?_
        simpa [k, ClosedTerm.app_val, ClosedTerm.const_val, branch0, branch1] using hz
      have hkpos : 0 < k := Nat.succ_pos m
      have hdiv : k / 2 < k := Nat.div_lt_self hkpos (by decide)
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · let q := k / 2
        have hqpos : 0 < q := by omega
        have hk_eq : k = 2 * q := by omega
        have heven : BetaEquivTerm
            (((evenTestTerm.app (churchIO k)).app branch0).app branch1).1 branch0.1 := by
          simpa [hk_eq] using betaEquivTerm_evenTestTerm_even q branch0 branch1
        have h1 : TopEquiv (.pair (writeOpW.app (churchIO k)) π, ι, o) (.pair branch0 π, ι, o) :=
          TopEquiv.of_betaEquivTerm (.trans _ _ _ hzeq heven) ι o
        have hp1 : TopEquiv (.pair branch0 π, ι, o)
            (.pair ((ClosedTerm.const .writeZero).app writeOpW)
              (.cons (halfCombTerm.app (churchIO k)) π), ι, o) :=
          TopEquiv.of_kred (.push _ _ _) ι o
        have hp2 : TopEquiv
            (.pair ((ClosedTerm.const .writeZero).app writeOpW)
              (.cons (halfCombTerm.app (churchIO k)) π), ι, o)
            (.pair (.const .writeZero)
              (.cons writeOpW (.cons (halfCombTerm.app (churchIO k)) π)), ι, o) :=
          TopEquiv.of_kred (.push _ _ _) ι o
        have hw0 : TopEquiv
            (.pair (.const .writeZero)
              (.cons writeOpW (.cons (halfCombTerm.app (churchIO k)) π)), ι, o)
            (.pair writeOpW (.cons (halfCombTerm.app (churchIO k)) π), ι, false :: o) :=
          TopEquiv.of_ioExecSteps (Relation.ReflTransGen.single (.w0 _ _ ι o))
        have hp3 : TopEquiv
            (.pair writeOpW (.cons (halfCombTerm.app (churchIO k)) π), ι, false :: o)
            (.pair (writeOpW.app (halfCombTerm.app (churchIO k))) π, ι, false :: o) :=
          topEquiv_symm (TopEquiv.of_kred (.push _ _ _) ι (false :: o))
        have hhalf : BetaEquivTerm (writeOpW.app (halfCombTerm.app (churchIO k))).1
            (writeOpW.app (churchIO q)).1 := by
          simp only [ClosedTerm.app_val]
          refine BetaEquivTerm.appRight ?_
          simpa only [ClosedTerm.app_val, show k / 2 = q from rfl] using
            betaEquivTerm_halfCombTerm k
        have h4 : TopEquiv
            (.pair (writeOpW.app (halfCombTerm.app (churchIO k))) π, ι, false :: o)
            (.pair (writeOpW.app (churchIO q)) π, ι, false :: o) :=
          TopEquiv.of_betaEquivTerm hhalf ι (false :: o)
        have h5 := ih q hdiv π (false :: o)
        have hbin : bin q ++ false :: o = bin k ++ o := by
          conv_rhs => rw [hk_eq]
          rw [bin_two_mul hqpos, List.append_assoc]; rfl
        rw [hbin] at h5
        exact topEquiv_trans h1 (topEquiv_trans hp1 (topEquiv_trans hp2
          (topEquiv_trans hw0 (topEquiv_trans hp3 (topEquiv_trans h4 h5)))))
      · let q := k / 2
        have hk_eq : k = 2 * q + 1 := by omega
        have hodd : BetaEquivTerm
            (((evenTestTerm.app (churchIO k)).app branch0).app branch1).1 branch1.1 := by
          simpa [hk_eq] using betaEquivTerm_evenTestTerm_odd q branch0 branch1
        have h1 : TopEquiv (.pair (writeOpW.app (churchIO k)) π, ι, o) (.pair branch1 π, ι, o) :=
          TopEquiv.of_betaEquivTerm (.trans _ _ _ hzeq hodd) ι o
        have hp1 : TopEquiv (.pair branch1 π, ι, o)
            (.pair ((ClosedTerm.const .writeOne).app writeOpW)
              (.cons (halfCombTerm.app (churchIO k)) π), ι, o) :=
          TopEquiv.of_kred (.push _ _ _) ι o
        have hp2 : TopEquiv
            (.pair ((ClosedTerm.const .writeOne).app writeOpW)
              (.cons (halfCombTerm.app (churchIO k)) π), ι, o)
            (.pair (.const .writeOne)
              (.cons writeOpW (.cons (halfCombTerm.app (churchIO k)) π)), ι, o) :=
          TopEquiv.of_kred (.push _ _ _) ι o
        have hw1 : TopEquiv
            (.pair (.const .writeOne)
              (.cons writeOpW (.cons (halfCombTerm.app (churchIO k)) π)), ι, o)
            (.pair writeOpW (.cons (halfCombTerm.app (churchIO k)) π), ι, true :: o) :=
          TopEquiv.of_ioExecSteps (Relation.ReflTransGen.single (.w1 _ _ ι o))
        have hp3 : TopEquiv
            (.pair writeOpW (.cons (halfCombTerm.app (churchIO k)) π), ι, true :: o)
            (.pair (writeOpW.app (halfCombTerm.app (churchIO k))) π, ι, true :: o) :=
          topEquiv_symm (TopEquiv.of_kred (.push _ _ _) ι (true :: o))
        have hhalf : BetaEquivTerm (writeOpW.app (halfCombTerm.app (churchIO k))).1
            (writeOpW.app (churchIO q)).1 := by
          simp only [ClosedTerm.app_val]
          refine BetaEquivTerm.appRight ?_
          simpa only [ClosedTerm.app_val, show k / 2 = q from rfl] using
            betaEquivTerm_halfCombTerm k
        have h4 : TopEquiv
            (.pair (writeOpW.app (halfCombTerm.app (churchIO k))) π, ι, true :: o)
            (.pair (writeOpW.app (churchIO q)) π, ι, true :: o) :=
          TopEquiv.of_betaEquivTerm hhalf ι (true :: o)
        have h5 := ih q hdiv π (true :: o)
        have hbin : bin q ++ true :: o = bin k ++ o := by
          conv_rhs => rw [hk_eq]
          rw [bin_two_mul_add_one q, List.append_assoc]; rfl
        rw [hbin] at h5
        exact topEquiv_trans h1 (topEquiv_trans hp1 (topEquiv_trans hp2
          (topEquiv_trans hw1 (topEquiv_trans hp3 (topEquiv_trans h4 h5)))))

/-- Writing `⊤`-equivalence for `writeOpW`: `(W (churchIO n) ⋆ π, ι, []) ~⊤ (⊤, ι, bin n)`. -/
theorem topEquiv_writeOpW (n : ℕ) (π : ClosedIOStack) (ι : List Bool) :
    TopEquiv (.pair (writeOpW.app (churchIO n)) π, ι, []) (.top, ι, bin n) := by
  simpa using topEquiv_writeOpW_append n π ι []

/-! ## 4. Turing Completeness (Theorem 12) -/

/-- Canonical I/O process `R ⋆ F · t · 0̄ · F · W · 0̄` implementing a closed λ-term `t`. -/
def turingProc (t : LambdaCalculus.Term) (ht : t.Closed) : IOProc :=
  .pair readOpR
    (.cons storageOpF (.cons (embClosed t ht) (.cons (churchIO 0)
      (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))))))

theorem turingProc_def (t : LambdaCalculus.Term) (ht : t.Closed) :
    turingProc t ht =
      .pair readOpR
        (.cons storageOpF (.cons (embClosed t ht) (.cons (churchIO 0)
          (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ()))))))) := by
  rfl

/-- Reduction of `turingProc t ht` on `bin n` to evaluating `t (churchIO n)` before writing. -/
theorem turingProc_topEquiv_app (t : LambdaCalculus.Term) (ht : t.Closed) (n : ℕ) :
    TopEquiv (turingProc t ht, bin n, [])
      (.pair (.app (embClosed t ht) (churchIO n))
        (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))), [], []) := by
  rw [turingProc_def]
  have h1 := topEquiv_readOpR n
    (.cons storageOpF (.cons (embClosed t ht) (.cons (churchIO 0)
      (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ()))))))) []
  have h2 := topEquiv_storageOpF_stack n (embClosed t ht)
    (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))) [] []
  exact topEquiv_trans h1 h2

/-- Strong Turing completeness: every partial recursive function `f : ℕ →. ℕ` admits an I/O
process `p` with `ImplementsStrong p f`, terminating with `bin y` when `y ∈ f n` and never reaching
`.top` when `¬ (f n).Dom`. -/
theorem turing_complete_strong {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ p : IOProc, ImplementsStrong p f := by
  obtain ⟨t, ht, hconv, hdiv⟩ := LambdaCalculus.nat_partrec_lambda_definable_strict hf
  refine ⟨turingProc t ht, (implementsStrong_iff (turingProc t ht) f).mpr ⟨?_, ?_⟩⟩
  · rw [implements_iff]
    intro n y hy
    have h1 := turingProc_topEquiv_app t ht n
    have hbeta : BetaEquivTerm ((embClosed t ht).app (churchIO n)).1 (churchIO y).1 := by
      simpa [ClosedTerm.app_val, embClosed_val, churchIO_val] using
        embTerm_betaEquiv (hconv n y hy)
    have h2 : TopEquiv
        (.pair (.app (embClosed t ht) (churchIO n))
          (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))), [], [])
        (.pair (churchIO y)
          (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))), [], []) :=
      TopEquiv.of_betaEquivTerm hbeta [] []
    have h3 := topEquiv_storageOpF_stack y writeOpW (.nil ()) [] []
    have h4 := topEquiv_writeOpW y (.nil ()) []
    exact TopEquiv.of_top
      (topEquiv_trans h1 (topEquiv_trans h2 (topEquiv_trans h3 h4)))
  · intro n hnd ι' o' hreach
    have hrun := (topEquiv_iff.mp (turingProc_topEquiv_app t ht n) ι' o').mp hreach
    have htc : (LambdaCalculus.Term.app t (LambdaCalculus.church n)).Closed :=
      (LambdaCalculus.Term.closedAt_app 0 t (LambdaCalculus.church n)).mpr
        ⟨ht, LambdaCalculus.church_closed n⟩
    have happ : (embClosed t ht).app (churchIO n) =
        embClosed (.app t (LambdaCalculus.church n)) htc :=
      (embClosed_app t (LambdaCalculus.church n) ht (LambdaCalculus.church_closed n) htc).symm
    rw [happ] at hrun
    exact not_reaches_top_of_noWhnf htc (hdiv n hnd)
      (.cons storageOpF (.cons writeOpW (.cons (churchIO 0) (.nil ())))) [] [] ι' o' hrun

/-- Weak Turing completeness: every partial recursive function `f : ℕ →. ℕ` can be weakly
implemented by an I/O process `p`. -/
theorem turing_complete {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ p : IOProc, Implements p f := by
  obtain ⟨p, hp⟩ := turing_complete_strong hf
  exact ⟨p, ((implementsStrong_iff p f).mp hp).1⟩

/-- Every total `Computable` function `f : ℕ → ℕ` is strongly implemented by an I/O process. -/
theorem turing_complete_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ p : IOProc, ImplementsStrong p (f : ℕ →. ℕ) :=
  turing_complete_strong (Partrec.nat_iff.mp hf.partrec)

end Papers.arxiv_1504_06565
