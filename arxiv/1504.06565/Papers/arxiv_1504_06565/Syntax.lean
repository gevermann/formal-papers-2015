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

public import Mathlib.Data.PFun
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Krivine Machine Syntax, I/O Semantics, and Contextual β-Reduction

This module formalizes Section 2 ("Syntax and machine", `arXiv:1504.06565v1`) of Jonas Frey,
*Realizability Toposes from Specifications*:
1. Parameterized Krivine terms `RawTerm P₀ C`, stacks `RawStack P₀ C`, closedness predicates,
   de Bruijn shifting and substitution, and closed subtypes `ClosedTerm` / `ClosedStack`.
2. Krivine's weak head evaluation relation `KRed` with `call/cc` and continuation terms, and
   its determinism.
3. The extended I/O machine `IOConst`, `IOProc`, `IOExecStep` with determinism, binary
   representation `bin` with injectivity, and weak/strong function implementation `Implements`
   and `ImplementsStrong`.
4. Term, stack, and process contexts `TermCtx`, `StackCtx`, `ProcCtx`, single-step contextual
   β-reduction, and β-equivalence `BetaEquivTerm`, `BetaEquivProc`.

All definitions and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1504_06565

universe u v

/-! ## 1. Parameterized Krivine Syntax -/

/-- Primitive I/O instruction constants for the extended Krivine machine. -/
inductive IOConst : Type
  | read
  | writeZero
  | writeOne
  | stop
  deriving DecidableEq, Repr

mutual
  /-- Raw de Bruijn Krivine terms parameterized by stack constants `P₀` and term constants `C`. -/
  inductive RawTerm (P₀ : Type u) (C : Type v) : Type (max u v)
    | var (n : ℕ) : RawTerm P₀ C
    | lam (t : RawTerm P₀ C) : RawTerm P₀ C
    | app (t u : RawTerm P₀ C) : RawTerm P₀ C
    | cc : RawTerm P₀ C
    | k (π : RawStack P₀ C) : RawTerm P₀ C
    | const (c : C) : RawTerm P₀ C
    deriving DecidableEq, Repr

  /-- Raw Krivine stacks terminated by a stack constant `π₀ : P₀`. -/
  inductive RawStack (P₀ : Type u) (C : Type v) : Type (max u v)
    | nil (π₀ : P₀) : RawStack P₀ C
    | cons (t : RawTerm P₀ C) (π : RawStack P₀ C) : RawStack P₀ C
    deriving DecidableEq, Repr
end

instance instInhabitedRawTerm {P₀ : Type u} {C : Type v} : Inhabited (RawTerm P₀ C) :=
  ⟨.cc⟩

instance instInhabitedRawStack {P₀ : Type u} {C : Type v} [Inhabited P₀] :
    Inhabited (RawStack P₀ C) :=
  ⟨.nil default⟩

mutual
  /-- Decidable check that all free de Bruijn indices in `t` are `< n` and all stacks are
  closed. -/
  def RawTerm.ClosedAt {P₀ : Type u} {C : Type v} (n : ℕ) : RawTerm P₀ C → Bool
    | .var i => decide (i < n)
    | .lam t => RawTerm.ClosedAt (n + 1) t
    | .app t u => RawTerm.ClosedAt n t && RawTerm.ClosedAt n u
    | .cc => true
    | .k π => RawStack.Closed π
    | .const _ => true

  /-- Decidable check that every term in the stack `π` is closed at depth `0`. -/
  def RawStack.Closed {P₀ : Type u} {C : Type v} : RawStack P₀ C → Bool
    | .nil _ => true
    | .cons t π => RawTerm.ClosedAt 0 t && RawStack.Closed π
end

/-- Alias for `RawTerm.ClosedAt`. -/
abbrev ClosedTermAt {P₀ : Type u} {C : Type v} := @RawTerm.ClosedAt P₀ C

@[simp] theorem RawTerm.closedAt_var {P₀ : Type u} {C : Type v} (n i : ℕ) :
    (RawTerm.var i : RawTerm P₀ C).ClosedAt n = decide (i < n) := by rfl
@[simp] theorem RawTerm.closedAt_lam {P₀ : Type u} {C : Type v} (n : ℕ) (t : RawTerm P₀ C) :
    t.lam.ClosedAt n = t.ClosedAt (n + 1) := by rfl
@[simp] theorem RawTerm.closedAt_app {P₀ : Type u} {C : Type v} (n : ℕ) (t u : RawTerm P₀ C) :
    (t.app u).ClosedAt n = (t.ClosedAt n && u.ClosedAt n) := by rfl
@[simp] theorem RawTerm.closedAt_cc {P₀ : Type u} {C : Type v} (n : ℕ) :
    (RawTerm.cc : RawTerm P₀ C).ClosedAt n = true := by rfl
@[simp] theorem RawTerm.closedAt_k {P₀ : Type u} {C : Type v} (n : ℕ) (π : RawStack P₀ C) :
    (RawTerm.k π).ClosedAt n = π.Closed := by rfl
@[simp] theorem RawTerm.closedAt_const {P₀ : Type u} {C : Type v} (n : ℕ) (c : C) :
    (RawTerm.const c : RawTerm P₀ C).ClosedAt n = true := by rfl
@[simp] theorem RawStack.closed_nil {P₀ : Type u} {C : Type v} (π₀ : P₀) :
    (RawStack.nil π₀ : RawStack P₀ C).Closed = true := by rfl
@[simp] theorem RawStack.closed_cons {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (π : RawStack P₀ C) :
    (RawStack.cons t π).Closed = (t.ClosedAt 0 && π.Closed) := by rfl

theorem RawTerm.closedAt_mono {P₀ : Type u} {C : Type v} :
    ∀ {t : RawTerm P₀ C} (n m : ℕ), n ≤ m → t.ClosedAt n = true → t.ClosedAt m = true
  | .var i, n, m, hnm, h => by
    simp only [closedAt_var, decide_eq_true_eq] at h ⊢; exact Nat.lt_of_lt_of_le h hnm
  | .lam t, n, m, hnm, h => RawTerm.closedAt_mono (t := t) (n + 1) (m + 1) (Nat.succ_le_succ hnm) h
  | .app t u, n, m, hnm, h => by
    simp only [closedAt_app, Bool.and_eq_true] at h ⊢
    exact ⟨RawTerm.closedAt_mono n m hnm h.1, RawTerm.closedAt_mono n m hnm h.2⟩
  | .cc, _, _, _, _ => rfl
  | .k _, _, _, _, h => h
  | .const _, _, _, _, _ => rfl

/-- De Bruijn shift by `d` for indices `≥ c`. Stacks inside `.k` are closed and left unchanged. -/
def RawTerm.shift {P₀ : Type u} {C : Type v} (d c : ℕ) (t : RawTerm P₀ C) : RawTerm P₀ C :=
  match t with
  | .var i => if c ≤ i then .var (i + d) else .var i
  | .lam body => .lam (body.shift d (c + 1))
  | .app t₁ t₂ => .app (t₁.shift d c) (t₂.shift d c)
  | .cc => .cc
  | .k π => .k π
  | .const c₀ => .const c₀

@[simp] theorem RawTerm.shift_var {P₀ : Type u} {C : Type v} (d c i : ℕ) :
    (RawTerm.var i : RawTerm P₀ C).shift d c = if c ≤ i then .var (i + d) else .var i := by rfl
@[simp] theorem RawTerm.shift_lam {P₀ : Type u} {C : Type v} (d c : ℕ) (t : RawTerm P₀ C) :
    t.lam.shift d c = (t.shift d (c + 1)).lam := by rfl
@[simp] theorem RawTerm.shift_app {P₀ : Type u} {C : Type v} (d c : ℕ) (t u : RawTerm P₀ C) :
    (t.app u).shift d c = (t.shift d c).app (u.shift d c) := by rfl
@[simp] theorem RawTerm.shift_cc {P₀ : Type u} {C : Type v} (d c : ℕ) :
    (RawTerm.cc : RawTerm P₀ C).shift d c = .cc := by rfl
@[simp] theorem RawTerm.shift_k {P₀ : Type u} {C : Type v} (d c : ℕ) (π : RawStack P₀ C) :
    (RawTerm.k π).shift d c = .k π := by rfl
@[simp] theorem RawTerm.shift_const {P₀ : Type u} {C : Type v} (d c : ℕ) (c₀ : C) :
    (RawTerm.const c₀ : RawTerm P₀ C).shift d c = .const c₀ := by rfl

/-- Capture-avoiding de Bruijn substitution of `u` at index `m`. -/
def RawTerm.subst {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (m : ℕ) (u : RawTerm P₀ C) : RawTerm P₀ C :=
  match t with
  | .var i => if i < m then .var i else if i = m then u.shift m 0 else .var (i - 1)
  | .lam body => .lam (body.subst (m + 1) u)
  | .app t₁ t₂ => .app (t₁.subst m u) (t₂.subst m u)
  | .cc => .cc
  | .k π => .k π
  | .const c₀ => .const c₀

@[simp] theorem RawTerm.subst_var {P₀ : Type u} {C : Type v} (m i : ℕ) (u : RawTerm P₀ C) :
    (RawTerm.var i).subst m u =
      if i < m then .var i else if i = m then u.shift m 0 else .var (i - 1) := by rfl
@[simp] theorem RawTerm.subst_lam {P₀ : Type u} {C : Type v} (m : ℕ) (u t : RawTerm P₀ C) :
    t.lam.subst m u = (t.subst (m + 1) u).lam := by rfl
@[simp] theorem RawTerm.subst_app {P₀ : Type u} {C : Type v} (m : ℕ) (u t v : RawTerm P₀ C) :
    (t.app v).subst m u = (t.subst m u).app (v.subst m u) := by rfl
@[simp] theorem RawTerm.subst_cc {P₀ : Type u} {C : Type v} (m : ℕ) (u : RawTerm P₀ C) :
    (RawTerm.cc : RawTerm P₀ C).subst m u = .cc := by rfl
@[simp] theorem RawTerm.subst_k {P₀ : Type u} {C : Type v} (m : ℕ) (u : RawTerm P₀ C)
    (π : RawStack P₀ C) : (RawTerm.k π).subst m u = .k π := by rfl
@[simp] theorem RawTerm.subst_const {P₀ : Type u} {C : Type v} (m : ℕ) (u : RawTerm P₀ C) (c₀ : C) :
    (RawTerm.const c₀).subst m u = .const c₀ := by rfl

@[simp] theorem RawTerm.shift_zero {P₀ : Type u} {C : Type v} :
    ∀ (c : ℕ) (t : RawTerm P₀ C), t.shift 0 c = t
  | c, .var i => by simp
  | c, .lam t => by simp [RawTerm.shift_zero (c + 1) t]
  | c, .app t u => by simp [RawTerm.shift_zero c t, RawTerm.shift_zero c u]
  | _, .cc | _, .k _ | _, .const _ => rfl

theorem RawTerm.shift_shift {P₀ : Type u} {C : Type v} :
    ∀ (d₁ d₂ c₁ c₂ : ℕ) (t : RawTerm P₀ C), c₁ ≤ c₂ → c₂ ≤ c₁ + d₁ →
      (t.shift d₁ c₁).shift d₂ c₂ = t.shift (d₁ + d₂) c₁
  | d₁, d₂, c₁, c₂, .var i, h₁, h₂ => by
    simp only [shift_var]; split_ifs <;> simp only [shift_var] <;> split_ifs <;>
      first | rfl | (congr 1; omega)
  | d₁, d₂, c₁, c₂, .lam t, h₁, h₂ => by
    simp [RawTerm.shift_shift d₁ d₂ (c₁ + 1) (c₂ + 1) t (by omega) (by omega)]
  | d₁, d₂, c₁, c₂, .app t u, h₁, h₂ => by
    simp [RawTerm.shift_shift d₁ d₂ c₁ c₂ t h₁ h₂, RawTerm.shift_shift d₁ d₂ c₁ c₂ u h₁ h₂]
  | _, _, _, _, .cc, _, _ | _, _, _, _, .k _, _, _ | _, _, _, _, .const _, _, _ => rfl

theorem RawTerm.shift_shift_add {P₀ : Type u} {C : Type v}
    (d₁ d₂ c : ℕ) (t : RawTerm P₀ C) :
    (t.shift d₁ c).shift d₂ c = t.shift (d₁ + d₂) c :=
  RawTerm.shift_shift d₁ d₂ c c t le_rfl (Nat.le_add_right _ _)

theorem RawTerm.shift_shift_comm {P₀ : Type u} {C : Type v} :
    ∀ (d₁ d₂ c₁ c₂ : ℕ) (t : RawTerm P₀ C), c₁ ≤ c₂ →
      (t.shift d₁ c₁).shift d₂ (c₂ + d₁) = (t.shift d₂ c₂).shift d₁ c₁
  | d₁, d₂, c₁, c₂, .var i, h => by
    simp only [shift_var]; split_ifs <;> simp only [shift_var] <;> split_ifs <;>
      first | rfl | (congr 1; omega)
  | d₁, d₂, c₁, c₂, .lam t, h => by
    simp only [shift_lam, RawTerm.lam.injEq]
    simpa [Nat.add_right_comm] using RawTerm.shift_shift_comm d₁ d₂ (c₁ + 1) (c₂ + 1) t (by omega)
  | d₁, d₂, c₁, c₂, .app t u, h => by
    simp [RawTerm.shift_shift_comm d₁ d₂ c₁ c₂ t h, RawTerm.shift_shift_comm d₁ d₂ c₁ c₂ u h]
  | _, _, _, _, .cc, _ | _, _, _, _, .k _, _ | _, _, _, _, .const _, _ => rfl

theorem RawTerm.shift_closed {P₀ : Type u} {C : Type v} :
    ∀ {t : RawTerm P₀ C} (c d : ℕ), t.ClosedAt c = true → t.shift d c = t
  | .var i, c, d, h => by
    simp only [closedAt_var, decide_eq_true_eq] at h; simp [Nat.not_le_of_lt h]
  | .lam t, c, d, h => by
    simp only [closedAt_lam] at h; simp [RawTerm.shift_closed (t := t) (c + 1) d h]
  | .app t u, c, d, h => by
    simp only [closedAt_app, Bool.and_eq_true] at h
    simp [RawTerm.shift_closed (t := t) c d h.1, RawTerm.shift_closed (t := u) c d h.2]
  | .cc, _, _, _ | .k _, _, _, _ | .const _, _, _, _ => rfl

theorem RawTerm.subst_closed {P₀ : Type u} {C : Type v} :
    ∀ {t : RawTerm P₀ C} (m : ℕ) (u : RawTerm P₀ C), t.ClosedAt m = true → t.subst m u = t
  | .var i, m, u, h => by simp only [closedAt_var, decide_eq_true_eq] at h; simp [h]
  | .lam t, m, u, h => by
    simp only [closedAt_lam] at h; simp [RawTerm.subst_closed (t := t) (m + 1) u h]
  | .app t v, m, u, h => by
    simp only [closedAt_app, Bool.and_eq_true] at h
    simp [RawTerm.subst_closed (t := t) m u h.1, RawTerm.subst_closed (t := v) m u h.2]
  | .cc, _, _, _ | .k _, _, _, _ | .const _, _, _, _ => rfl

theorem RawTerm.closed_shift {P₀ : Type u} {C : Type v} :
    ∀ {t : RawTerm P₀ C} (n d c : ℕ), t.ClosedAt n = true → (t.shift d c).ClosedAt (n + d) = true
  | .var i, n, d, c, h => by
    simp only [closedAt_var, decide_eq_true_eq] at h
    simp only [shift_var]; split_ifs <;> simp only [closedAt_var, decide_eq_true_eq] <;> omega
  | .lam t, n, d, c, h => by
    simp only [closedAt_lam, shift_lam] at h ⊢
    simpa [Nat.add_right_comm] using RawTerm.closed_shift (t := t) (n + 1) d (c + 1) h
  | .app t u, n, d, c, h => by
    simp only [closedAt_app, shift_app, Bool.and_eq_true] at h ⊢
    exact ⟨RawTerm.closed_shift (t := t) n d c h.1, RawTerm.closed_shift (t := u) n d c h.2⟩
  | .cc, _, _, _, _ => rfl
  | .k _, _, _, _, h => h
  | .const _, _, _, _, _ => rfl

theorem RawTerm.closed_subst {P₀ : Type u} {C : Type v} :
    ∀ {t u : RawTerm P₀ C} (n m : ℕ), m ≤ n →
      t.ClosedAt (n + 1) = true → u.ClosedAt (n - m) = true → (t.subst m u).ClosedAt n = true
  | .var i, u, n, m, hmn, ht, hu => by
    simp only [closedAt_var, decide_eq_true_eq] at ht; simp only [subst_var]
    split_ifs
    · simp only [closedAt_var, decide_eq_true_eq]; omega
    · have hs := RawTerm.closed_shift (t := u) (n - m) m 0 hu; rwa [Nat.sub_add_cancel hmn] at hs
    · simp only [closedAt_var, decide_eq_true_eq]; omega
  | .lam t, u, n, m, hmn, ht, hu => by
    simp only [closedAt_lam, subst_lam] at ht ⊢
    exact RawTerm.closed_subst (t := t) (n + 1) (m + 1) (Nat.succ_le_succ hmn) ht
      (by simpa [Nat.succ_sub_succ] using hu)
  | .app t v, u, n, m, hmn, ht, hu => by
    simp only [closedAt_app, subst_app, Bool.and_eq_true] at ht ⊢
    exact ⟨RawTerm.closed_subst (t := t) n m hmn ht.1 hu,
      RawTerm.closed_subst (t := v) n m hmn ht.2 hu⟩
  | .cc, _, _, _, _, _, _ => rfl
  | .k _, _, _, _, _, ht, _ => ht
  | .const _, _, _, _, _, _, _ => rfl

theorem RawTerm.closed_subst_zero {P₀ : Type u} {C : Type v}
    {t u : RawTerm P₀ C} {n : ℕ}
    (ht : t.ClosedAt (n + 1) = true) (hu : u.ClosedAt n = true) :
    (t.subst 0 u).ClosedAt n = true :=
  RawTerm.closed_subst n 0 (Nat.zero_le n) ht (by simpa using hu)

theorem RawTerm.shift_subst {P₀ : Type u} {C : Type v} :
    ∀ (t u : RawTerm P₀ C) (d c m : ℕ), c ≤ m →
      (t.shift d c).subst (m + d) u = (t.subst m u).shift d c
  | .var i, u, d, c, m, hcm => by
    rcases lt_trichotomy i m with him | rfl | hmi
    · by_cases hci : c ≤ i <;>
        simp [hci, him, show i + d < m + d by omega, show i < m + d by omega]
    · simp only [shift_var, hcm, ↓reduceIte, subst_var, lt_self_iff_false]
      rw [RawTerm.shift_shift i d 0 c u (Nat.zero_le c) (by omega), Nat.add_comm i d]
    · have hci : c ≤ i := by omega
      simp only [shift_var, hci, ↓reduceIte, subst_var,
        show ¬ i + d < m + d by omega, show i + d ≠ m + d by omega,
        show ¬ i < m by omega, show i ≠ m by omega, show c ≤ i - 1 by omega]
      congr 1; omega
  | .lam t, u, d, c, m, hcm => by
    simp only [shift_lam, subst_lam, RawTerm.lam.injEq]
    simpa [Nat.add_right_comm] using RawTerm.shift_subst t u d (c + 1) (m + 1) (by omega)
  | .app t v, u, d, c, m, hcm => by
    simp [RawTerm.shift_subst t u d c m hcm, RawTerm.shift_subst v u d c m hcm]
  | .cc, _, _, _, _, _ | .k _, _, _, _, _, _ | .const _, _, _, _, _, _ => rfl

theorem RawTerm.shift_subst_above {P₀ : Type u} {C : Type v} :
    ∀ (t u : RawTerm P₀ C) (d c m : ℕ), m ≤ c →
      (t.shift d (c + 1)).subst m (u.shift d (c - m)) = (t.subst m u).shift d c
  | .var i, u, d, c, m, hmc => by
    rcases lt_trichotomy i m with hlt | rfl | hgt
    · simp [hlt, show ¬ c + 1 ≤ i by omega, show ¬ c ≤ i by omega]
    · simp only [shift_var, show ¬ c + 1 ≤ i by omega, ↓reduceIte, subst_var, lt_self_iff_false]
      have hcomm := RawTerm.shift_shift_comm i d 0 (c - i) u (Nat.zero_le _)
      rw [Nat.sub_add_cancel hmc] at hcomm
      exact hcomm.symm
    · by_cases hci : c + 1 ≤ i
      · simp only [shift_var, hci, ↓reduceIte, subst_var,
          show ¬ i + d < m by omega, show i + d ≠ m by omega,
          show ¬ i < m by omega, show i ≠ m by omega, show c ≤ i - 1 by omega]
        congr 1; omega
      · simp [hci, show ¬ i < m by omega, show i ≠ m by omega, show ¬ c ≤ i - 1 by omega]
  | .lam t, u, d, c, m, hmc => by
    simp only [shift_lam, subst_lam, RawTerm.lam.injEq]
    simpa [Nat.succ_sub_succ] using RawTerm.shift_subst_above t u d (c + 1) (m + 1) (by omega)
  | .app t v, u, d, c, m, hmc => by
    simp [RawTerm.shift_subst_above t u d c m hmc, RawTerm.shift_subst_above v u d c m hmc]
  | .cc, _, _, _, _, _ | .k _, _, _, _, _, _ | .const _, _, _, _, _, _ => rfl

theorem RawTerm.subst_shift_cancel {P₀ : Type u} {C : Type v} :
    ∀ (v w : RawTerm P₀ C) (m c d : ℕ), c ≤ m → m < c + d →
      (v.shift d c).subst m w = v.shift (d - 1) c
  | .var i, w, m, c, d, hcm, hmd => by
    by_cases hci : c ≤ i
    · simp only [shift_var, hci, ↓reduceIte, subst_var,
        show ¬ i + d < m by omega, show i + d ≠ m by omega]
      congr 1; omega
    · simp [hci, show i < m by omega]
  | .lam v, w, m, c, d, hcm, hmd => by
    simp only [shift_lam, subst_lam, RawTerm.lam.injEq]
    exact RawTerm.subst_shift_cancel v w (m + 1) (c + 1) d (by omega) (by omega)
  | .app v₁ v₂, w, m, c, d, hcm, hmd => by
    simp [RawTerm.subst_shift_cancel v₁ w m c d hcm hmd,
      RawTerm.subst_shift_cancel v₂ w m c d hcm hmd]
  | .cc, _, _, _, _, _, _ | .k _, _, _, _, _, _, _ | .const _, _, _, _, _, _, _ => rfl

theorem RawTerm.subst_subst_le {P₀ : Type u} {C : Type v} :
    ∀ (t u v : RawTerm P₀ C) (m j : ℕ), m ≤ j →
      (t.subst m u).subst j v = (t.subst (j + 1) v).subst m (u.subst (j - m) v)
  | .var i, u, v, m, j, hmj => by
    rcases lt_trichotomy i m with him | rfl | hmi
    · simp [him, show i < j by omega, show i < j + 1 by omega]
    · simp only [subst_var, lt_self_iff_false, ↓reduceIte, Nat.lt_succ_of_le hmj]
      have hs := RawTerm.shift_subst u v i 0 (j - i) (Nat.zero_le _)
      rwa [Nat.sub_add_cancel hmj] at hs
    · rcases lt_trichotomy i (j + 1) with hij1 | rfl | hj1i
      · simp [show ¬ i < m by omega, show i ≠ m by omega, show i - 1 < j by omega, hij1]
      · simp only [subst_var, show ¬ j + 1 < m by omega, ↓reduceIte,
          show j + 1 ≠ m by omega, Nat.add_sub_cancel, lt_self_iff_false]
        exact (RawTerm.subst_shift_cancel v (u.subst (j - m) v) m 0 (j + 1)
          (Nat.zero_le m) (by omega)).symm.trans (by simp)
      · simp [show ¬ i < m by omega, show i ≠ m by omega, show ¬ i - 1 < j by omega,
          show i - 1 ≠ j by omega, show ¬ i < j + 1 by omega, show i ≠ j + 1 by omega,
          show ¬ i - 1 < m by omega, show i - 1 ≠ m by omega]
  | .lam t, u, v, m, j, hmj => by
    simp only [subst_lam, RawTerm.lam.injEq]
    simpa [Nat.succ_sub_succ] using
      RawTerm.subst_subst_le t u v (m + 1) (j + 1) (Nat.succ_le_succ hmj)
  | .app t₁ t₂, u, v, m, j, hmj => by
    simp [RawTerm.subst_subst_le t₁ u v m j hmj, RawTerm.subst_subst_le t₂ u v m j hmj]
  | .cc, _, _, _, _, _ | .k _, _, _, _, _, _ | .const _, _, _, _, _, _ => rfl

theorem RawTerm.subst_subst {P₀ : Type u} {C : Type v}
    (t u v : RawTerm P₀ C) (j : ℕ) :
    (t.subst 0 u).subst j v = (t.subst (j + 1) v).subst 0 (u.subst j v) := by
  simpa using RawTerm.subst_subst_le t u v 0 j (Nat.zero_le j)

/-- Closed Krivine terms (`t.ClosedAt 0 = true`). -/
abbrev ClosedTerm (P₀ : Type u) (C : Type v) :=
  { t : RawTerm P₀ C // t.ClosedAt 0 = true }

/-- Closed Krivine stacks (`π.Closed = true`). -/
abbrev ClosedStack (P₀ : Type u) (C : Type v) :=
  { π : RawStack P₀ C // π.Closed = true }

namespace ClosedTerm

/-- Construct a closed abstraction from a term closed at depth `1`. -/
def lam {P₀ : Type u} {C : Type v}
    (t : { t : RawTerm P₀ C // t.ClosedAt 1 = true }) : ClosedTerm P₀ C :=
  ⟨.lam t.1, t.2⟩

/-- Application of closed terms. -/
def app {P₀ : Type u} {C : Type v} (t u : ClosedTerm P₀ C) : ClosedTerm P₀ C :=
  ⟨.app t.1 u.1, by simp [t.2, u.2]⟩

/-- The `call/cc` closed term. -/
def cc {P₀ : Type u} {C : Type v} : ClosedTerm P₀ C :=
  ⟨.cc, rfl⟩

/-- Continuation term `k_π` from a closed stack `π`. -/
def k {P₀ : Type u} {C : Type v} (π : ClosedStack P₀ C) : ClosedTerm P₀ C :=
  ⟨.k π.1, π.2⟩

/-- Term constant `const c`. -/
def const {P₀ : Type u} {C : Type v} (c : C) : ClosedTerm P₀ C :=
  ⟨.const c, rfl⟩

/-- Closed β-contraction `t[u/0]` of a `ClosedAt 1` term `t` and a closed term `u`. -/
def betaApp {P₀ : Type u} {C : Type v}
    (t : { t : RawTerm P₀ C // t.ClosedAt 1 = true }) (u : ClosedTerm P₀ C) :
    ClosedTerm P₀ C :=
  ⟨t.1.subst 0 u.1, RawTerm.closed_subst_zero t.2 u.2⟩

@[simp] theorem lam_val {P₀ : Type u} {C : Type v}
    (t : { t : RawTerm P₀ C // t.ClosedAt 1 = true }) : (lam t).1 = .lam t.1 := by rfl
@[simp] theorem app_val {P₀ : Type u} {C : Type v} (t u : ClosedTerm P₀ C) :
    (t.app u).1 = .app t.1 u.1 := by rfl
@[simp] theorem cc_val {P₀ : Type u} {C : Type v} : (cc : ClosedTerm P₀ C).1 = .cc := by rfl
@[simp] theorem k_val {P₀ : Type u} {C : Type v} (π : ClosedStack P₀ C) :
    (k π).1 = .k π.1 := by rfl
@[simp] theorem const_val {P₀ : Type u} {C : Type v} (c : C) :
    (const c : ClosedTerm P₀ C).1 = .const c := by rfl
@[simp] theorem betaApp_val {P₀ : Type u} {C : Type v}
    (t : { t : RawTerm P₀ C // t.ClosedAt 1 = true }) (u : ClosedTerm P₀ C) :
    (betaApp t u).1 = t.1.subst 0 u.1 := by rfl

end ClosedTerm

namespace ClosedStack

/-- Empty stack terminated by stack constant `π₀`. -/
def nil {P₀ : Type u} {C : Type v} (π₀ : P₀) : ClosedStack P₀ C := ⟨.nil π₀, rfl⟩
/-- Pushing a closed term onto a closed stack. -/
def cons {P₀ : Type u} {C : Type v} (t : ClosedTerm P₀ C) (π : ClosedStack P₀ C) :
    ClosedStack P₀ C := ⟨.cons t.1 π.1, by simp [t.2, π.2]⟩

@[simp] theorem nil_val {P₀ : Type u} {C : Type v} (π₀ : P₀) :
    (nil π₀ : ClosedStack P₀ C).1 = .nil π₀ := by rfl
@[simp] theorem cons_val {P₀ : Type u} {C : Type v} (t : ClosedTerm P₀ C) (π : ClosedStack P₀ C) :
    (cons t π).1 = .cons t.1 π.1 := by rfl

end ClosedStack

/-! ## 2. Krivine Evaluation Relation `KRed` -/

/-- One-step Krivine machine weak-head evaluation `t ⋆ π ≻ t' ⋆ π'`. -/
inductive KRed {P₀ : Type u} {C : Type v} :
    (ClosedTerm P₀ C × ClosedStack P₀ C) →
    (ClosedTerm P₀ C × ClosedStack P₀ C) → Prop
  | push (t u : ClosedTerm P₀ C) (π : ClosedStack P₀ C) :
      KRed (t.app u, π) (t, .cons u π)
  | pop (t : { t : RawTerm P₀ C // t.ClosedAt 1 = true })
      (u : ClosedTerm P₀ C) (π : ClosedStack P₀ C) :
      KRed (.lam t, .cons u π) (.betaApp t u, π)
  | save (t : ClosedTerm P₀ C) (π : ClosedStack P₀ C) :
      KRed (.cc, .cons t π) (t, .cons (.k π) π)
  | restore (π : ClosedStack P₀ C) (t : ClosedTerm P₀ C) (ρ : ClosedStack P₀ C) :
      KRed (.k π, .cons t ρ) (t, π)

/-- Weak head evaluation `KRed` is deterministic. -/
theorem KRed.deterministic {P₀ : Type u} {C : Type v}
    {p q₁ q₂ : ClosedTerm P₀ C × ClosedStack P₀ C}
    (h₁ : KRed p q₁) (h₂ : KRed p q₂) : q₁ = q₂ := by
  rcases h₁ with ⟨t₁, u₁, π₁⟩ | ⟨t₁, u₁, π₁⟩ | ⟨t₁, π₁⟩ | ⟨π₁, t₁, ρ₁⟩
  · generalize hp : (t₁.app u₁, π₁) = p' at h₂
    cases h₂ with
    | push t₂ u₂ π₂ =>
      obtain ⟨ht, hπ⟩ := Prod.mk.inj hp
      have htv := congrArg Subtype.val ht
      simp only [ClosedTerm.app_val, RawTerm.app.injEq] at htv
      simp [Subtype.ext htv.1, Subtype.ext htv.2, hπ]
    | _ => have htv := congrArg Subtype.val (Prod.mk.inj hp).1; simp at htv
  · generalize hp : (ClosedTerm.lam t₁, ClosedStack.cons u₁ π₁) = p' at h₂
    cases h₂ with
    | pop t₂ u₂ π₂ =>
      obtain ⟨ht, hπ⟩ := Prod.mk.inj hp
      have htv := congrArg Subtype.val ht; simp only [ClosedTerm.lam_val, RawTerm.lam.injEq] at htv
      have hπv := congrArg Subtype.val hπ
      simp only [ClosedStack.cons_val, RawStack.cons.injEq] at hπv
      simp [Subtype.ext htv, Subtype.ext hπv.1, Subtype.ext hπv.2]
    | _ => have htv := congrArg Subtype.val (Prod.mk.inj hp).1; simp at htv
  · generalize hp : (ClosedTerm.cc, ClosedStack.cons t₁ π₁) = p' at h₂
    cases h₂ with
    | save t₂ π₂ =>
      have hπv := congrArg Subtype.val (Prod.mk.inj hp).2
      simp only [ClosedStack.cons_val, RawStack.cons.injEq] at hπv
      simp [Subtype.ext hπv.1, Subtype.ext hπv.2]
    | _ => have htv := congrArg Subtype.val (Prod.mk.inj hp).1; simp at htv
  · generalize hp : (ClosedTerm.k π₁, ClosedStack.cons t₁ ρ₁) = p' at h₂
    cases h₂ with
    | restore π₂ t₂ ρ₂ =>
      obtain ⟨ht, hπ⟩ := Prod.mk.inj hp
      have htv := congrArg Subtype.val ht; simp only [ClosedTerm.k_val, RawTerm.k.injEq] at htv
      have hπv := congrArg Subtype.val hπ
      simp only [ClosedStack.cons_val, RawStack.cons.injEq] at hπv
      simp [Subtype.ext htv, Subtype.ext hπv.1]
    | _ => have htv := congrArg Subtype.val (Prod.mk.inj hp).1; simp at htv

/-! ## 3. I/O Machine, Binary Encoding, and Function Implementation -/

/-- Extended terms with unit stack constant and primitive I/O constants. -/
abbrev IOTerm := RawTerm PUnit IOConst
/-- Extended stacks with unit stack constant and primitive I/O constants. -/
abbrev IOStack := RawStack PUnit IOConst
/-- Closed extended terms. -/
abbrev ClosedIOTerm := ClosedTerm PUnit IOConst
/-- Closed extended stacks. -/
abbrev ClosedIOStack := ClosedStack PUnit IOConst
/-- Pure Krivine terms without term constants (for basic Krivine realizability). -/
abbrev PureKTerm (P₀ : Type u) := RawTerm P₀ Empty
/-- Pure Krivine stacks without term constants. -/
abbrev PureKStack (P₀ : Type u) := RawStack P₀ Empty
/-- Closed pure Krivine terms without term constants. -/
abbrev ClosedPureKTerm (P₀ : Type u) := ClosedTerm P₀ Empty
/-- Closed pure Krivine stacks without term constants. -/
abbrev ClosedPureKStack (P₀ : Type u) := ClosedStack P₀ Empty

mutual
  /-- Decidable check that an I/O term contains no primitive I/O constants. -/
  def RawTerm.HasNoIO {P₀ : Type u} : RawTerm P₀ IOConst → Bool
    | .var _ => true
    | .lam t => RawTerm.HasNoIO t
    | .app t u => RawTerm.HasNoIO t && RawTerm.HasNoIO u
    | .cc => true
    | .k π => RawStack.HasNoIO π
    | .const _ => false

  /-- Decidable check that an I/O stack contains no primitive I/O constants. -/
  def RawStack.HasNoIO {P₀ : Type u} : RawStack P₀ IOConst → Bool
    | .nil _ => true
    | .cons t π => RawTerm.HasNoIO t && RawStack.HasNoIO π
end

@[simp] theorem RawTerm.hasNoIO_var {P₀ : Type u} (i : ℕ) :
    (RawTerm.var i : RawTerm P₀ IOConst).HasNoIO = true := by rfl
@[simp] theorem RawTerm.hasNoIO_lam {P₀ : Type u} (t : RawTerm P₀ IOConst) :
    t.lam.HasNoIO = t.HasNoIO := by rfl
@[simp] theorem RawTerm.hasNoIO_app {P₀ : Type u} (t u : RawTerm P₀ IOConst) :
    (t.app u).HasNoIO = (t.HasNoIO && u.HasNoIO) := by rfl
@[simp] theorem RawTerm.hasNoIO_cc {P₀ : Type u} :
    (RawTerm.cc : RawTerm P₀ IOConst).HasNoIO = true := by rfl
@[simp] theorem RawTerm.hasNoIO_k {P₀ : Type u} (π : RawStack P₀ IOConst) :
    (RawTerm.k π).HasNoIO = π.HasNoIO := by rfl
@[simp] theorem RawTerm.hasNoIO_const {P₀ : Type u} (c : IOConst) :
    (RawTerm.const c : RawTerm P₀ IOConst).HasNoIO = false := by rfl
@[simp] theorem RawStack.hasNoIO_nil {P₀ : Type u} (π₀ : P₀) :
    (RawStack.nil π₀ : RawStack P₀ IOConst).HasNoIO = true := by rfl
@[simp] theorem RawStack.hasNoIO_cons {P₀ : Type u}
    (t : RawTerm P₀ IOConst) (π : RawStack P₀ IOConst) :
    (RawStack.cons t π).HasNoIO = (t.HasNoIO && π.HasNoIO) := by rfl

theorem RawTerm.hasNoIO_shift {P₀ : Type u} :
    ∀ {t : RawTerm P₀ IOConst} (d c : ℕ), t.HasNoIO = true → (t.shift d c).HasNoIO = true
  | .var _, _, _, _ => by simp only [shift_var]; split_ifs <;> rfl
  | .lam t, d, c, h => RawTerm.hasNoIO_shift (t := t) d (c + 1) h
  | .app t u, d, c, h => by
    simp only [hasNoIO_app, shift_app, Bool.and_eq_true] at h ⊢
    exact ⟨RawTerm.hasNoIO_shift (t := t) d c h.1, RawTerm.hasNoIO_shift (t := u) d c h.2⟩
  | .cc, _, _, _ => rfl
  | .k _, _, _, h => h
  | .const _, _, _, h => by simp at h

theorem RawTerm.hasNoIO_subst {P₀ : Type u} :
    ∀ {t u : RawTerm P₀ IOConst} (m : ℕ),
      t.HasNoIO = true → u.HasNoIO = true → (t.subst m u).HasNoIO = true
  | .var _, _, _, _, hu => by
    simp only [subst_var]
    split_ifs <;> first | rfl | exact RawTerm.hasNoIO_shift _ 0 hu
  | .lam t, u, m, ht, hu => RawTerm.hasNoIO_subst (t := t) (m + 1) ht hu
  | .app t v, u, m, ht, hu => by
    simp only [hasNoIO_app, subst_app, Bool.and_eq_true] at ht ⊢
    exact ⟨RawTerm.hasNoIO_subst (t := t) m ht.1 hu, RawTerm.hasNoIO_subst (t := v) m ht.2 hu⟩
  | .cc, _, _, _, _ => rfl
  | .k _, _, _, ht, _ => ht
  | .const _, _, _, ht, _ => by simp at ht

mutual
  /-- Decidable check that a term contains no continuation terms `k_π`. -/
  def RawTerm.HasNoK {P₀ : Type u} {C : Type v} : RawTerm P₀ C → Bool
    | .var _ => true
    | .lam t => RawTerm.HasNoK t
    | .app t u => RawTerm.HasNoK t && RawTerm.HasNoK u
    | .cc => true
    | .k _ => false
    | .const _ => true

  /-- Decidable check that a stack contains no continuation terms `k_π`. -/
  def RawStack.HasNoK {P₀ : Type u} {C : Type v} : RawStack P₀ C → Bool
    | .nil _ => true
    | .cons t π => RawTerm.HasNoK t && RawStack.HasNoK π
end

@[simp] theorem RawTerm.hasNoK_var {P₀ : Type u} {C : Type v} (i : ℕ) :
    (RawTerm.var i : RawTerm P₀ C).HasNoK = true := by rfl
@[simp] theorem RawTerm.hasNoK_lam {P₀ : Type u} {C : Type v} (t : RawTerm P₀ C) :
    t.lam.HasNoK = t.HasNoK := by rfl
@[simp] theorem RawTerm.hasNoK_app {P₀ : Type u} {C : Type v} (t u : RawTerm P₀ C) :
    (t.app u).HasNoK = (t.HasNoK && u.HasNoK) := by rfl
@[simp] theorem RawTerm.hasNoK_cc {P₀ : Type u} {C : Type v} :
    (RawTerm.cc : RawTerm P₀ C).HasNoK = true := by rfl
@[simp] theorem RawTerm.hasNoK_k {P₀ : Type u} {C : Type v} (π : RawStack P₀ C) :
    (RawTerm.k π).HasNoK = false := by rfl
@[simp] theorem RawTerm.hasNoK_const {P₀ : Type u} {C : Type v} (c : C) :
    (RawTerm.const c : RawTerm P₀ C).HasNoK = true := by rfl
@[simp] theorem RawStack.hasNoK_nil {P₀ : Type u} {C : Type v} (π₀ : P₀) :
    (RawStack.nil π₀ : RawStack P₀ C).HasNoK = true := by rfl
@[simp] theorem RawStack.hasNoK_cons {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (π : RawStack P₀ C) :
    (RawStack.cons t π).HasNoK = (t.HasNoK && π.HasNoK) := by rfl

theorem RawTerm.hasNoK_shift {P₀ : Type u} {C : Type v} :
    ∀ {t : RawTerm P₀ C} (d c : ℕ), t.HasNoK = true → (t.shift d c).HasNoK = true
  | .var _, _, _, _ => by simp only [shift_var]; split_ifs <;> rfl
  | .lam t, d, c, h => RawTerm.hasNoK_shift (t := t) d (c + 1) h
  | .app t u, d, c, h => by
    simp only [hasNoK_app, shift_app, Bool.and_eq_true] at h ⊢
    exact ⟨RawTerm.hasNoK_shift (t := t) d c h.1, RawTerm.hasNoK_shift (t := u) d c h.2⟩
  | .cc, _, _, _ | .const _, _, _, _ => rfl
  | .k _, _, _, h => by simp at h

theorem RawTerm.hasNoK_subst {P₀ : Type u} {C : Type v} :
    ∀ {t u : RawTerm P₀ C} (m : ℕ),
      t.HasNoK = true → u.HasNoK = true → (t.subst m u).HasNoK = true
  | .var _, _, _, _, hu => by
    simp only [subst_var]
    split_ifs <;> first | rfl | exact RawTerm.hasNoK_shift _ 0 hu
  | .lam t, u, m, ht, hu => RawTerm.hasNoK_subst (t := t) (m + 1) ht hu
  | .app t v, u, m, ht, hu => by
    simp only [hasNoK_app, subst_app, Bool.and_eq_true] at ht ⊢
    exact ⟨RawTerm.hasNoK_subst (t := t) m ht.1 hu, RawTerm.hasNoK_subst (t := v) m ht.2 hu⟩
  | .cc, _, _, _, _ | .const _, _, _, _, _ => rfl
  | .k _, _, _, ht, _ => by simp at ht

/-- Proof-like closed I/O terms (free of primitive I/O instructions). -/
abbrev PureIOTerm := { t : ClosedIOTerm // t.1.HasNoIO = true }

/-- Processes of the extended Krivine machine with I/O. -/
inductive IOProc : Type
  | pair (t : ClosedIOTerm) (π : ClosedIOStack)
  | top
  deriving DecidableEq

/-- Execution contexts `(p, ι, o)` consisting of a process, input stream, and output stream. -/
abbrev IOExecCtx := IOProc × List Bool × List Bool

/-- Operational execution relation `⇝` on I/O execution contexts. -/
inductive IOExecStep : IOExecCtx → IOExecCtx → Prop
  | tau {t u : ClosedIOTerm} {π ρ : ClosedIOStack} {ι o : List Bool} :
      KRed (t, π) (u, ρ) →
      IOExecStep (.pair t π, ι, o) (.pair u ρ, ι, o)
  | r0 (t u v : ClosedIOTerm) (π : ClosedIOStack) (ι o : List Bool) :
      IOExecStep (.pair (.const .read) (.cons t (.cons u (.cons v π))), false :: ι, o)
        (.pair t π, ι, o)
  | r1 (t u v : ClosedIOTerm) (π : ClosedIOStack) (ι o : List Bool) :
      IOExecStep (.pair (.const .read) (.cons t (.cons u (.cons v π))), true :: ι, o)
        (.pair u π, ι, o)
  | re (t u v : ClosedIOTerm) (π : ClosedIOStack) (o : List Bool) :
      IOExecStep (.pair (.const .read) (.cons t (.cons u (.cons v π))), [], o)
        (.pair v π, [], o)
  | w0 (t : ClosedIOTerm) (π : ClosedIOStack) (ι o : List Bool) :
      IOExecStep (.pair (.const .writeZero) (.cons t π), ι, o)
        (.pair t π, ι, false :: o)
  | w1 (t : ClosedIOTerm) (π : ClosedIOStack) (ι o : List Bool) :
      IOExecStep (.pair (.const .writeOne) (.cons t π), ι, o)
        (.pair t π, ι, true :: o)
  | endStep (π : ClosedIOStack) (ι o : List Bool) :
      IOExecStep (.pair (.const .stop) π, ι, o) (.top, ι, o)

private theorem not_kred_const {P₀ : Type u} {C : Type v} (c : C) (π : ClosedStack P₀ C)
    (q : ClosedTerm P₀ C × ClosedStack P₀ C) : ¬ KRed (.const c, π) q := by
  intro h; generalize hp : (ClosedTerm.const c, π) = p at h
  cases h <;> have hval := congrArg Subtype.val (Prod.mk.inj hp).1 <;> simp at hval

private theorem closedStack_cons_inj {P₀ : Type u} {C : Type v}
    {t₁ t₂ : ClosedTerm P₀ C} {π₁ π₂ : ClosedStack P₀ C}
    (h : ClosedStack.cons t₁ π₁ = ClosedStack.cons t₂ π₂) : t₁ = t₂ ∧ π₁ = π₂ := by
  have hv := congrArg Subtype.val h
  simp only [ClosedStack.cons_val, RawStack.cons.injEq] at hv
  exact ⟨Subtype.ext hv.1, Subtype.ext hv.2⟩

private theorem closedStack_cons3_inj {P₀ : Type u} {C : Type v}
    {t₁ u₁ v₁ t₂ u₂ v₂ : ClosedTerm P₀ C} {π₁ π₂ : ClosedStack P₀ C}
    (h : ClosedStack.cons t₁ (.cons u₁ (.cons v₁ π₁)) =
      ClosedStack.cons t₂ (.cons u₂ (.cons v₂ π₂))) :
    t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂ ∧ π₁ = π₂ := by
  obtain ⟨ht, h1⟩ := closedStack_cons_inj h; obtain ⟨hu, h2⟩ := closedStack_cons_inj h1
  obtain ⟨hv, hπ⟩ := closedStack_cons_inj h2; exact ⟨ht, hu, hv, hπ⟩

private theorem closedTerm_const_inj {P₀ : Type u} {C : Type v} {c₁ c₂ : C}
    (h : (ClosedTerm.const c₁ : ClosedTerm P₀ C) = ClosedTerm.const c₂) : c₁ = c₂ := by
  have hv := congrArg Subtype.val h; simp only [ClosedTerm.const_val, RawTerm.const.injEq] at hv
  exact hv

private theorem not_kred_of_eq_const {t : ClosedIOTerm} {π ρ : ClosedIOStack}
    {q : ClosedIOTerm × ClosedIOStack} {c : IOConst}
    (hp : IOProc.pair (.const c) π = IOProc.pair t ρ) (hk : KRed (t, ρ) q) : False := by
  obtain ⟨ht, _⟩ := IOProc.pair.inj hp; rw [← ht] at hk; exact not_kred_const c ρ q hk

private theorem ioExecCtx_const_inj {c₁ c₂ : IOConst} {π₁ π₂ : ClosedIOStack}
    {ι₁ ι₂ o₁ o₂ : List Bool}
    (h : (IOProc.pair (.const c₁) π₁, ι₁, o₁) = (IOProc.pair (.const c₂) π₂, ι₂, o₂)) :
    c₁ = c₂ ∧ π₁ = π₂ ∧ ι₁ = ι₂ ∧ o₁ = o₂ := by
  simp only [Prod.mk.injEq, IOProc.pair.injEq] at h
  exact ⟨closedTerm_const_inj h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- Operational execution `IOExecStep` on execution contexts is deterministic. -/
theorem ioExecStep_deterministic {c c₁ c₂ : IOExecCtx}
    (h₁ : IOExecStep c c₁) (h₂ : IOExecStep c c₂) : c₁ = c₂ := by
  cases h₁ with
  | tau hk₁ =>
    cases h₂ with
    | tau hk₂ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (KRed.deterministic hk₁ hk₂); rfl
    | _ => exact absurd hk₁ (not_kred_const _ _ _)
  | r0 t₁ u₁ v₁ π₁ ι₁ o₁ =>
    generalize hc :
      (IOProc.pair (.const .read) (.cons t₁ (.cons u₁ (.cons v₁ π₁))), false :: ι₁, o₁) =
      c' at h₂
    cases h₂ with
    | tau hk₂ => exact (not_kred_of_eq_const (Prod.mk.inj hc).1 hk₂).elim
    | r0 =>
      obtain ⟨_, hπ, hι, ho⟩ := ioExecCtx_const_inj hc
      obtain ⟨ht, _, _, hπ'⟩ := closedStack_cons3_inj hπ
      simp [ht, hπ', (List.cons.inj hι).2, ho]
    | r1 | re => simp at hc
    | _ => exact absurd (ioExecCtx_const_inj hc).1 (by decide)
  | r1 t₁ u₁ v₁ π₁ ι₁ o₁ =>
    generalize hc :
      (IOProc.pair (.const .read) (.cons t₁ (.cons u₁ (.cons v₁ π₁))), true :: ι₁, o₁) =
      c' at h₂
    cases h₂ with
    | tau hk₂ => exact (not_kred_of_eq_const (Prod.mk.inj hc).1 hk₂).elim
    | r1 =>
      obtain ⟨_, hπ, hι, ho⟩ := ioExecCtx_const_inj hc
      obtain ⟨_, hu, _, hπ'⟩ := closedStack_cons3_inj hπ
      simp [hu, hπ', (List.cons.inj hι).2, ho]
    | r0 | re => simp at hc
    | _ => exact absurd (ioExecCtx_const_inj hc).1 (by decide)
  | re t₁ u₁ v₁ π₁ o₁ =>
    generalize hc :
      (IOProc.pair (.const .read) (.cons t₁ (.cons u₁ (.cons v₁ π₁))), ([] : List Bool), o₁) =
      c' at h₂
    cases h₂ with
    | tau hk₂ => exact (not_kred_of_eq_const (Prod.mk.inj hc).1 hk₂).elim
    | re =>
      obtain ⟨_, hπ, _, ho⟩ := ioExecCtx_const_inj hc
      obtain ⟨_, _, hv, hπ'⟩ := closedStack_cons3_inj hπ
      simp [hv, hπ', ho]
    | r0 | r1 => simp at hc
    | _ => exact absurd (ioExecCtx_const_inj hc).1 (by decide)
  | w0 t₁ π₁ ι₁ o₁ =>
    generalize hc : (IOProc.pair (.const .writeZero) (.cons t₁ π₁), ι₁, o₁) = c' at h₂
    cases h₂ with
    | tau hk₂ => exact (not_kred_of_eq_const (Prod.mk.inj hc).1 hk₂).elim
    | w0 =>
      obtain ⟨_, hπ, hι, ho⟩ := ioExecCtx_const_inj hc
      obtain ⟨ht, hπ'⟩ := closedStack_cons_inj hπ
      simp [ht, hπ', hι, ho]
    | _ => exact absurd (ioExecCtx_const_inj hc).1 (by decide)
  | w1 t₁ π₁ ι₁ o₁ =>
    generalize hc : (IOProc.pair (.const .writeOne) (.cons t₁ π₁), ι₁, o₁) = c' at h₂
    cases h₂ with
    | tau hk₂ => exact (not_kred_of_eq_const (Prod.mk.inj hc).1 hk₂).elim
    | w1 =>
      obtain ⟨_, hπ, hι, ho⟩ := ioExecCtx_const_inj hc
      obtain ⟨ht, hπ'⟩ := closedStack_cons_inj hπ
      simp [ht, hπ', hι, ho]
    | _ => exact absurd (ioExecCtx_const_inj hc).1 (by decide)
  | endStep π₁ ι₁ o₁ =>
    generalize hc : (IOProc.pair (.const .stop) π₁, ι₁, o₁) = c' at h₂
    cases h₂ with
    | tau hk₂ => exact (not_kred_of_eq_const (Prod.mk.inj hc).1 hk₂).elim
    | endStep => obtain ⟨_, _, hι, ho⟩ := ioExecCtx_const_inj hc; simp [hι, ho]
    | _ => exact absurd (ioExecCtx_const_inj hc).1 (by decide)

@[simp] theorem not_ioExecStep_top (ι o : List Bool) (c : IOExecCtx) :
    ¬ IOExecStep (.top, ι, o) c := by
  intro h; cases h

/-- Base-2 binary encoding `bin : ℕ → List Bool` with `bin 0 = []` and MSB first. -/
def bin : ℕ → List Bool
  | 0 => []
  | n + 1 => bin ((n + 1) / 2) ++ [decide ((n + 1) % 2 = 1)]

@[simp] theorem bin_zero : bin 0 = [] := by rw [bin]
@[simp] theorem bin_one : bin 1 = [true] := by rw [bin, bin_zero]; rfl

theorem bin_succ (n : ℕ) : bin (n + 1) = bin ((n + 1) / 2) ++ [decide ((n + 1) % 2 = 1)] := by
  rw [bin]

theorem bin_two_mul {n : ℕ} (hn : 0 < n) : bin (2 * n) = bin n ++ [false] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, bin_succ]
  simp [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega]

theorem bin_two_mul_add_one (n : ℕ) : bin (2 * n + 1) = bin n ++ [true] := by
  rw [bin_succ]
  simp [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]

theorem bin_eq_nil_iff (n : ℕ) : bin n = [] ↔ n = 0 := by
  cases n with | zero => simp | succ _ => rw [bin_succ]; simp

/-- Binary encoding `bin : ℕ → List Bool` is injective. -/
theorem bin_injective : Function.Injective bin := by
  intro m n h
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    cases m with
    | zero => rw [bin_zero] at h; exact ((bin_eq_nil_iff n).mp h.symm).symm
    | succ m' =>
      cases n with
      | zero => rw [bin_zero] at h; exact absurd h (by simp [bin_eq_nil_iff])
      | succ n' =>
        rw [bin_succ, bin_succ] at h
        have hrev := congrArg List.reverse h
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append, List.cons.injEq] at hrev
        have hdiv : (m' + 1) / 2 = (n' + 1) / 2 :=
          ih _ (by omega) (by simpa using congrArg List.reverse hrev.2)
        have hmod : (m' + 1) % 2 = (n' + 1) % 2 := by
          rcases Nat.mod_two_eq_zero_or_one (m' + 1) with hm | hm <;>
            rcases Nat.mod_two_eq_zero_or_one (n' + 1) with hn | hn <;> simp_all
        omega

/-- Weak implementation of a partial function `f : ℕ →. ℕ` by an I/O process `p`. -/
def Implements (p : IOProc) (f : ℕ →. ℕ) : Prop :=
  ∀ n y, y ∈ f n → Relation.ReflTransGen IOExecStep (p, bin n, []) (.top, [], bin y)

theorem implements_def :
    Implements = fun p f =>
      ∀ n y, y ∈ f n → Relation.ReflTransGen IOExecStep (p, bin n, []) (.top, [], bin y) := by
  rfl

theorem implements_iff (p : IOProc) (f : ℕ →. ℕ) :
    Implements p f ↔
      ∀ n y, y ∈ f n → Relation.ReflTransGen IOExecStep (p, bin n, []) (.top, [], bin y) :=
  Iff.rfl

/-- Strong implementation of `f : ℕ →. ℕ`, additionally requiring divergence or blocking outside
the domain of `f`. -/
def ImplementsStrong (p : IOProc) (f : ℕ →. ℕ) : Prop :=
  Implements p f ∧
    ∀ n, ¬ (f n).Dom → ∀ ι' o', ¬ Relation.ReflTransGen IOExecStep (p, bin n, []) (.top, ι', o')

theorem implementsStrong_def :
    ImplementsStrong = fun p f =>
      Implements p f ∧
        ∀ n, ¬ (f n).Dom →
          ∀ ι' o', ¬ Relation.ReflTransGen IOExecStep (p, bin n, []) (.top, ι', o') := by
  rfl

theorem implementsStrong_iff (p : IOProc) (f : ℕ →. ℕ) :
    ImplementsStrong p f ↔
      Implements p f ∧
        ∀ n, ¬ (f n).Dom →
          ∀ ι' o', ¬ Relation.ReflTransGen IOExecStep (p, bin n, []) (.top, ι', o') :=
  Iff.rfl

/-! ## 4. Contexts, Single-Step β-Reduction, and β-Equivalence -/

mutual
  /-- Term contexts `t[·]` with a single designated hole in term position. -/
  inductive TermCtx (P₀ : Type u) (C : Type v) : Type (max u v)
    | hole : TermCtx P₀ C
    | lam (tc : TermCtx P₀ C) : TermCtx P₀ C
    | appLeft (tc : TermCtx P₀ C) (u : RawTerm P₀ C) : TermCtx P₀ C
    | appRight (t : RawTerm P₀ C) (uc : TermCtx P₀ C) : TermCtx P₀ C
    | k (πc : StackCtx P₀ C) : TermCtx P₀ C
    deriving DecidableEq, Repr

  /-- Stack contexts `π[·]` with a single designated hole in term position. -/
  inductive StackCtx (P₀ : Type u) (C : Type v) : Type (max u v)
    | tail (t : RawTerm P₀ C) (πc : StackCtx P₀ C) : StackCtx P₀ C
    | head (tc : TermCtx P₀ C) (π : RawStack P₀ C) : StackCtx P₀ C
    deriving DecidableEq, Repr
end

/-- Process contexts `p[·]` with a single designated hole in term position. -/
inductive ProcCtx (P₀ : Type u) (C : Type v) : Type (max u v)
  | left (tc : TermCtx P₀ C) (π : RawStack P₀ C) : ProcCtx P₀ C
  | right (t : RawTerm P₀ C) (πc : StackCtx P₀ C) : ProcCtx P₀ C
  deriving DecidableEq, Repr

mutual
  /-- Plug a term `u` into a term context `tc` (allowing variable capture). -/
  def plugTerm {P₀ : Type u} {C : Type v} : TermCtx P₀ C → RawTerm P₀ C → RawTerm P₀ C
    | .hole, u => u
    | .lam tc, u => .lam (plugTerm tc u)
    | .appLeft tc r, u => .app (plugTerm tc u) r
    | .appRight t uc, u => .app t (plugTerm uc u)
    | .k πc, u => .k (plugStack πc u)

  /-- Plug a term `u` into a stack context `πc`. -/
  def plugStack {P₀ : Type u} {C : Type v} : StackCtx P₀ C → RawTerm P₀ C → RawStack P₀ C
    | .tail t πc, u => .cons t (plugStack πc u)
    | .head tc π, u => .cons (plugTerm tc u) π
end

/-- Plug a term `u` into a process context `pc`. -/
def plugProc {P₀ : Type u} {C : Type v} :
    ProcCtx P₀ C → RawTerm P₀ C → RawTerm P₀ C × RawStack P₀ C
  | .left tc π, u => (plugTerm tc u, π)
  | .right t πc, u => (t, plugStack πc u)

@[simp] theorem plugTerm_hole {P₀ : Type u} {C : Type v} (u : RawTerm P₀ C) :
    plugTerm (.hole : TermCtx P₀ C) u = u := by rfl
@[simp] theorem plugTerm_lam {P₀ : Type u} {C : Type v} (tc : TermCtx P₀ C) (u : RawTerm P₀ C) :
    plugTerm (.lam tc) u = .lam (plugTerm tc u) := by rfl
@[simp] theorem plugTerm_appLeft {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (r u : RawTerm P₀ C) :
    plugTerm (.appLeft tc r) u = .app (plugTerm tc u) r := by rfl
@[simp] theorem plugTerm_appRight {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (uc : TermCtx P₀ C) (u : RawTerm P₀ C) :
    plugTerm (.appRight t uc) u = .app t (plugTerm uc u) := by rfl
@[simp] theorem plugTerm_k {P₀ : Type u} {C : Type v} (πc : StackCtx P₀ C) (u : RawTerm P₀ C) :
    plugTerm (.k πc) u = .k (plugStack πc u) := by rfl
@[simp] theorem plugStack_tail {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (πc : StackCtx P₀ C) (u : RawTerm P₀ C) :
    plugStack (.tail t πc) u = .cons t (plugStack πc u) := by rfl
@[simp] theorem plugStack_head {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (π : RawStack P₀ C) (u : RawTerm P₀ C) :
    plugStack (.head tc π) u = .cons (plugTerm tc u) π := by rfl
@[simp] theorem plugProc_left {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (π : RawStack P₀ C) (u : RawTerm P₀ C) :
    plugProc (.left tc π) u = (plugTerm tc u, π) := by rfl
@[simp] theorem plugProc_right {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (πc : StackCtx P₀ C) (u : RawTerm P₀ C) :
    plugProc (.right t πc) u = (t, plugStack πc u) := by rfl

mutual
  /-- Binder depth of the hole inside `tc` starting at ambient depth `d` (resets at `.k`). -/
  def holeDepthTermAt {P₀ : Type u} {C : Type v} (d : ℕ) : TermCtx P₀ C → ℕ
    | .hole => d
    | .lam tc => holeDepthTermAt (d + 1) tc
    | .appLeft tc _ => holeDepthTermAt d tc
    | .appRight _ uc => holeDepthTermAt d uc
    | .k πc => holeDepthStack πc

  /-- Binder depth of the hole inside a stack context `πc`. -/
  def holeDepthStack {P₀ : Type u} {C : Type v} : StackCtx P₀ C → ℕ
    | .tail _ πc => holeDepthStack πc
    | .head tc _ => holeDepthTermAt 0 tc
end

/-- Binder depth of the hole inside a term context `tc`. -/
abbrev holeDepthTerm {P₀ : Type u} {C : Type v} (tc : TermCtx P₀ C) : ℕ :=
  holeDepthTermAt 0 tc

/-- Binder depth of the hole inside a process context `pc`. -/
def holeDepthProc {P₀ : Type u} {C : Type v} : ProcCtx P₀ C → ℕ
  | .left tc _ => holeDepthTerm tc
  | .right _ πc => holeDepthStack πc

mutual
  /-- Admissibility of plugging `u` into term context `tc` (stack components remain closed). -/
  def TermCtx.Admissible {P₀ : Type u} {C : Type v} : TermCtx P₀ C → RawTerm P₀ C → Prop
    | .hole, _ => True
    | .lam tc, u => TermCtx.Admissible tc u
    | .appLeft tc _, u => TermCtx.Admissible tc u
    | .appRight _ uc, u => TermCtx.Admissible uc u
    | .k πc, u => StackCtx.Admissible πc u

  /-- Admissibility of plugging `u` into stack context `πc`. -/
  def StackCtx.Admissible {P₀ : Type u} {C : Type v} : StackCtx P₀ C → RawTerm P₀ C → Prop
    | .tail t πc, u => t.ClosedAt 0 = true ∧ StackCtx.Admissible πc u
    | .head tc π, u => (plugTerm tc u).ClosedAt 0 = true ∧ π.Closed = true
end

/-- Admissibility of plugging `u` into process context `pc`. -/
def ProcCtx.Admissible {P₀ : Type u} {C : Type v} : ProcCtx P₀ C → RawTerm P₀ C → Prop
  | .left tc π, u => (plugTerm tc u).ClosedAt 0 = true ∧ π.Closed = true
  | .right t πc, u => t.ClosedAt 0 = true ∧ StackCtx.Admissible πc u

@[simp] theorem TermCtx.admissible_hole {P₀ : Type u} {C : Type v} (u : RawTerm P₀ C) :
    (TermCtx.hole : TermCtx P₀ C).Admissible u ↔ True := by rfl
@[simp] theorem TermCtx.admissible_lam {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (u : RawTerm P₀ C) :
    tc.lam.Admissible u ↔ tc.Admissible u := by rfl
@[simp] theorem TermCtx.admissible_appLeft {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (r u : RawTerm P₀ C) :
    (tc.appLeft r).Admissible u ↔ tc.Admissible u := by rfl
@[simp] theorem TermCtx.admissible_appRight {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (uc : TermCtx P₀ C) (u : RawTerm P₀ C) :
    (TermCtx.appRight t uc).Admissible u ↔ uc.Admissible u := by rfl
@[simp] theorem TermCtx.admissible_k {P₀ : Type u} {C : Type v}
    (πc : StackCtx P₀ C) (u : RawTerm P₀ C) :
    (TermCtx.k πc).Admissible u ↔ πc.Admissible u := by rfl
@[simp] theorem StackCtx.admissible_tail {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (πc : StackCtx P₀ C) (u : RawTerm P₀ C) :
    (StackCtx.tail t πc).Admissible u ↔ t.ClosedAt 0 = true ∧ πc.Admissible u := by rfl
@[simp] theorem StackCtx.admissible_head {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (π : RawStack P₀ C) (u : RawTerm P₀ C) :
    (StackCtx.head tc π).Admissible u ↔ (plugTerm tc u).ClosedAt 0 = true ∧ π.Closed = true := by
  rfl
@[simp] theorem ProcCtx.admissible_left {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (π : RawStack P₀ C) (u : RawTerm P₀ C) :
    (ProcCtx.left tc π).Admissible u ↔ (plugTerm tc u).ClosedAt 0 = true ∧ π.Closed = true := by
  rfl
@[simp] theorem ProcCtx.admissible_right {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) (πc : StackCtx P₀ C) (u : RawTerm P₀ C) :
    (ProcCtx.right t πc).Admissible u ↔ t.ClosedAt 0 = true ∧ πc.Admissible u := by rfl

theorem stackCtx_admissible_iff {P₀ : Type u} {C : Type v} :
    ∀ (πc : StackCtx P₀ C) (u : RawTerm P₀ C),
      πc.Admissible u ↔ (plugStack πc u).Closed = true
  | .tail t πc, u => by simp [stackCtx_admissible_iff πc u]
  | .head tc π, u => by simp

theorem procCtx_admissible_iff {P₀ : Type u} {C : Type v}
    (pc : ProcCtx P₀ C) (u : RawTerm P₀ C) :
    pc.Admissible u ↔
      (plugProc pc u).1.ClosedAt 0 = true ∧ (plugProc pc u).2.Closed = true := by
  cases pc with
  | left tc π => simp
  | right t πc => simp [stackCtx_admissible_iff]

/-- A β-redex `(λ s) t` closed at depth `d` together with its contraction `s[t/0]`. -/
def BetaRedexAt {P₀ : Type u} {C : Type v} (d : ℕ) (r c : RawTerm P₀ C) : Prop :=
  ∃ s t, s.ClosedAt (d + 1) = true ∧ t.ClosedAt d = true ∧
    r = .app (.lam s) t ∧ c = s.subst 0 t

mutual
  /-- Single-step structural β-reduction on raw terms. -/
  inductive BetaStepTerm {P₀ : Type u} {C : Type v} : RawTerm P₀ C → RawTerm P₀ C → Prop
    | beta (s t : RawTerm P₀ C) : BetaStepTerm (.app (.lam s) t) (s.subst 0 t)
    | lam {t t' : RawTerm P₀ C} : BetaStepTerm t t' → BetaStepTerm (.lam t) (.lam t')
    | appLeft {t t' u : RawTerm P₀ C} :
        BetaStepTerm t t' → BetaStepTerm (.app t u) (.app t' u)
    | appRight {t u u' : RawTerm P₀ C} :
        BetaStepTerm u u' → BetaStepTerm (.app t u) (.app t u')
    | k {π π' : RawStack P₀ C} :
        BetaStepStack π π' → BetaStepTerm (.k π) (.k π')

  /-- Single-step β-reduction inside a stack, preserving stack closedness. -/
  inductive BetaStepStack {P₀ : Type u} {C : Type v} : RawStack P₀ C → RawStack P₀ C → Prop
    | head {t t' : RawTerm P₀ C} {π : RawStack P₀ C} :
        t.ClosedAt 0 = true → π.Closed = true → BetaStepTerm t t' →
        BetaStepStack (.cons t π) (.cons t' π)
    | tail {t : RawTerm P₀ C} {π π' : RawStack P₀ C} :
        t.ClosedAt 0 = true → BetaStepStack π π' →
        BetaStepStack (.cons t π) (.cons t π')
end

theorem BetaStepTerm.closedAt {P₀ : Type u} {C : Type v}
    {t t' : RawTerm P₀ C} (h : BetaStepTerm t t') :
    ∀ n, t.ClosedAt n = true → t'.ClosedAt n = true :=
  @BetaStepTerm.rec P₀ C
    (fun t t' _ => ∀ n, t.ClosedAt n = true → t'.ClosedAt n = true)
    (fun π π' _ => π.Closed = true ∧ π'.Closed = true)
    (fun s t n hc => by
      simp only [RawTerm.closedAt_app, RawTerm.closedAt_lam, Bool.and_eq_true] at hc
      exact RawTerm.closed_subst_zero hc.1 hc.2)
    (fun _ ih n hc => ih (n + 1) hc)
    (fun _ ih n hc => by
      simp only [RawTerm.closedAt_app, Bool.and_eq_true] at hc ⊢; exact ⟨ih n hc.1, hc.2⟩)
    (fun _ ih n hc => by
      simp only [RawTerm.closedAt_app, Bool.and_eq_true] at hc ⊢; exact ⟨hc.1, ih n hc.2⟩)
    (fun _ ih _ _ => ih.2)
    (fun ht hπ _ ih => ⟨by simp [ht, hπ], by simp [ih 0 ht, hπ]⟩)
    (fun ht _ ih => ⟨by simp [ht, ih.1], by simp [ht, ih.2]⟩)
    t t' h

theorem BetaStepStack.closed {P₀ : Type u} {C : Type v}
    {π π' : RawStack P₀ C} (h : BetaStepStack π π') :
    π.Closed = true ∧ π'.Closed = true := by
  cases h with
  | head ht hπ hstep => exact ⟨by simp [ht, hπ], by simp [hstep.closedAt 0 ht, hπ]⟩
  | tail ht hπ =>
    have ih := hπ.closed
    exact ⟨by simp [ht, ih.1], by simp [ht, ih.2]⟩

private theorem termCtx_admissible_of_closedAt {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) (r : RawTerm P₀ C) :
    ∀ n, (plugTerm tc r).ClosedAt n = true → tc.Admissible r :=
  @TermCtx.rec P₀ C
    (fun tc => ∀ n, (plugTerm tc r).ClosedAt n = true → tc.Admissible r)
    (fun πc => (plugStack πc r).Closed = true → πc.Admissible r)
    (fun _ _ => trivial) (fun _ ih n h => ih (n + 1) h)
    (fun _ _ ih n h => by
      simp only [plugTerm_appLeft, RawTerm.closedAt_app, Bool.and_eq_true] at h; exact ih n h.1)
    (fun _ _ ih n h => by
      simp only [plugTerm_appRight, RawTerm.closedAt_app, Bool.and_eq_true] at h; exact ih n h.2)
    (fun _ ih _ h => ih h)
    (fun _ _ ih h => by
      simp only [plugStack_tail, RawStack.closed_cons, Bool.and_eq_true] at h
      exact ⟨h.1, ih h.2⟩)
    (fun _ _ _ h => by
      simp only [plugStack_head, RawStack.closed_cons, Bool.and_eq_true] at h; exact h)
    tc

theorem BetaStepTerm.of_plug {P₀ : Type u} {C : Type v}
    (tc : TermCtx P₀ C) {r c : RawTerm P₀ C} (hadm : tc.Admissible r) (hrc : BetaStepTerm r c) :
    BetaStepTerm (plugTerm tc r) (plugTerm tc c) :=
  @TermCtx.rec P₀ C
    (fun tc => tc.Admissible r → BetaStepTerm (plugTerm tc r) (plugTerm tc c))
    (fun πc => πc.Admissible r → BetaStepStack (plugStack πc r) (plugStack πc c))
    (fun _ => hrc) (fun _ ih h => .lam (ih h)) (fun _ _ ih h => .appLeft (ih h))
    (fun _ _ ih h => .appRight (ih h)) (fun _ ih h => .k (ih h))
    (fun _ _ ih h => .tail h.1 (ih h.2))
    (fun tc _ ih h => .head h.1 h.2 (ih (termCtx_admissible_of_closedAt tc r 0 h.1)))
    tc hadm

theorem BetaStepStack.of_plug {P₀ : Type u} {C : Type v}
    (πc : StackCtx P₀ C) {r c : RawTerm P₀ C} (hadm : πc.Admissible r) (hrc : BetaStepTerm r c) :
    BetaStepStack (plugStack πc r) (plugStack πc c) := by
  cases πc with
  | tail t πc' => exact .tail hadm.1 (BetaStepStack.of_plug πc' hadm.2 hrc)
  | head tc π =>
    exact .head hadm.1 hadm.2
      (BetaStepTerm.of_plug tc (termCtx_admissible_of_closedAt tc r 0 hadm.1) hrc)

theorem betaStepTerm_iff_contextual {P₀ : Type u} {C : Type v} (r c : RawTerm P₀ C) :
    BetaStepTerm r c ↔
      ∃ (tc : TermCtx P₀ C) (s t : RawTerm P₀ C),
        tc.Admissible (.app (.lam s) t) ∧
          r = plugTerm tc (.app (.lam s) t) ∧ c = plugTerm tc (s.subst 0 t) := by
  constructor
  · intro h
    refine @BetaStepTerm.rec P₀ C
      (fun r c _ => ∃ (tc : TermCtx P₀ C) (s t : RawTerm P₀ C),
        tc.Admissible (.app (.lam s) t) ∧
          r = plugTerm tc (.app (.lam s) t) ∧ c = plugTerm tc (s.subst 0 t))
      (fun π π' _ => ∃ (πc : StackCtx P₀ C) (s t : RawTerm P₀ C),
        πc.Admissible (.app (.lam s) t) ∧
          π = plugStack πc (.app (.lam s) t) ∧ π' = plugStack πc (s.subst 0 t))
      (fun s t => ⟨.hole, s, t, trivial, rfl, rfl⟩)
      (fun _ ih => by
        obtain ⟨tc, s, t, hadm, rfl, rfl⟩ := ih; exact ⟨.lam tc, s, t, hadm, rfl, rfl⟩)
      (fun _ ih => by
        obtain ⟨tc, s, t, hadm, rfl, rfl⟩ := ih; exact ⟨.appLeft tc _, s, t, hadm, rfl, rfl⟩)
      (fun _ ih => by
        obtain ⟨uc, s, t, hadm, rfl, rfl⟩ := ih; exact ⟨.appRight _ uc, s, t, hadm, rfl, rfl⟩)
      (fun _ ih => by
        obtain ⟨πc, s, t, hadm, rfl, rfl⟩ := ih; exact ⟨.k πc, s, t, hadm, rfl, rfl⟩)
      (fun ht hπ _ ih => by
        obtain ⟨tc, s, t, _, h1, h2⟩ := ih
        exact ⟨.head tc _, s, t, ⟨h1 ▸ ht, hπ⟩, by rw [h1]; rfl, by rw [h2]; rfl⟩)
      (fun ht _ ih => by
        obtain ⟨πc, s, t, hadm, rfl, rfl⟩ := ih; exact ⟨.tail _ πc, s, t, ⟨ht, hadm⟩, rfl, rfl⟩)
      r c h
  · rintro ⟨tc, s, t, hadm, rfl, rfl⟩
    exact BetaStepTerm.of_plug tc hadm (.beta s t)

theorem betaStepStack_iff_contextual {P₀ : Type u} {C : Type v} (π π' : RawStack P₀ C) :
    BetaStepStack π π' ↔
      ∃ (πc : StackCtx P₀ C) (s t : RawTerm P₀ C),
        πc.Admissible (.app (.lam s) t) ∧
          π = plugStack πc (.app (.lam s) t) ∧ π' = plugStack πc (s.subst 0 t) := by
  constructor
  · intro h
    cases h with
    | head ht hπ hstep =>
      obtain ⟨tc, s, t, _, h1, h2⟩ := (betaStepTerm_iff_contextual _ _).mp hstep
      exact ⟨.head tc _, s, t, ⟨h1 ▸ ht, hπ⟩, by rw [h1]; rfl, by rw [h2]; rfl⟩
    | tail ht hπ =>
      obtain ⟨πc, s, t, hadm, rfl, rfl⟩ := (betaStepStack_iff_contextual _ _).mp hπ
      exact ⟨.tail _ πc, s, t, ⟨ht, hadm⟩, rfl, rfl⟩
  · rintro ⟨πc, s, t, hadm, rfl, rfl⟩
    exact BetaStepStack.of_plug πc hadm (.beta s t)

/-- Single-step contextual β-reduction on closed processes. -/
def BetaStepProc {P₀ : Type u} {C : Type v}
    (p q : ClosedTerm P₀ C × ClosedStack P₀ C) : Prop :=
  ∃ (pc : ProcCtx P₀ C) (s t : RawTerm P₀ C),
    pc.Admissible (.app (.lam s) t) ∧
      (p.1.1, p.2.1) = plugProc pc (.app (.lam s) t) ∧
      (q.1.1, q.2.1) = plugProc pc (s.subst 0 t)

theorem BetaStepProc.of_plug {P₀ : Type u} {C : Type v}
    (pc : ProcCtx P₀ C) (s t : RawTerm P₀ C) (hadm : pc.Admissible (.app (.lam s) t)) :
    let p₁ := plugProc pc (.app (.lam s) t)
    let p₂ := plugProc pc (s.subst 0 t)
    have h₁ : p₁.1.ClosedAt 0 = true ∧ p₁.2.Closed = true :=
      (procCtx_admissible_iff pc (.app (.lam s) t)).mp hadm
    have h₂ : p₂.1.ClosedAt 0 = true ∧ p₂.2.Closed = true := by
      cases pc with
      | left tc π =>
        obtain ⟨htc, hπ⟩ := hadm
        exact ⟨(BetaStepTerm.of_plug tc
          (termCtx_admissible_of_closedAt tc _ 0 htc) (.beta s t)).closedAt 0 htc, hπ⟩
      | right r πc => exact ⟨hadm.1, (BetaStepStack.of_plug πc hadm.2 (.beta s t)).closed.2⟩
    BetaStepProc (⟨p₁.1, h₁.1⟩, ⟨p₁.2, h₁.2⟩) (⟨p₂.1, h₂.1⟩, ⟨p₂.2, h₂.2⟩) :=
  ⟨pc, s, t, hadm, rfl, rfl⟩

theorem betaStepProc_iff {P₀ : Type u} {C : Type v}
    (t t' : ClosedTerm P₀ C) (π π' : ClosedStack P₀ C) :
    BetaStepProc (t, π) (t', π') ↔
      (BetaStepTerm t.1 t'.1 ∧ π = π') ∨ (t = t' ∧ BetaStepStack π.1 π'.1) := by
  constructor
  · rintro ⟨pc, s, t₀, hadm, hp, hq⟩
    cases pc with
    | left tc ρ =>
      simp only [plugProc_left, Prod.mk.injEq] at hp hq
      left; refine ⟨?_, Subtype.ext (hp.2.trans hq.2.symm)⟩
      rw [hp.1, hq.1]
      exact BetaStepTerm.of_plug tc (termCtx_admissible_of_closedAt tc _ 0 hadm.1) (.beta s t₀)
    | right r πc =>
      simp only [plugProc_right, Prod.mk.injEq] at hp hq
      right; refine ⟨Subtype.ext (hp.1.trans hq.1.symm), ?_⟩
      rw [hp.2, hq.2]; exact BetaStepStack.of_plug πc hadm.2 (.beta s t₀)
  · rintro (⟨ht, rfl⟩ | ⟨rfl, hπ⟩)
    · obtain ⟨tc, s, t₀, _, h1, h2⟩ := (betaStepTerm_iff_contextual t.1 t'.1).mp ht
      exact ⟨.left tc π.1, s, t₀, ⟨h1 ▸ t.2, π.2⟩, by simp [h1], by simp [h2]⟩
    · obtain ⟨πc, s, t₀, hadm, h1, h2⟩ := (betaStepStack_iff_contextual π.1 π'.1).mp hπ
      exact ⟨.right t.1 πc, s, t₀, ⟨t.2, hadm⟩, by simp [h1], by simp [h2]⟩

/-- Reflexive-transitive closure of single-step β-reduction on raw terms. -/
abbrev BetaStepsTerm {P₀ : Type u} {C : Type v} := Relation.ReflTransGen (@BetaStepTerm P₀ C)

/-- β-equivalence on raw terms, generated by `BetaStepTerm`. -/
abbrev BetaEquivTerm {P₀ : Type u} {C : Type v} := Relation.EqvGen (@BetaStepTerm P₀ C)

/-- β-equivalence on raw stacks, generated by `BetaStepStack`. -/
abbrev BetaEquivStack {P₀ : Type u} {C : Type v} := Relation.EqvGen (@BetaStepStack P₀ C)

/-- β-equivalence on closed processes, generated by `BetaStepProc`. -/
abbrev BetaEquivProc {P₀ : Type u} {C : Type v} := Relation.EqvGen (@BetaStepProc P₀ C)

private theorem eqvGen_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.EqvGen r a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

private theorem betaStepsTerm_map {P₀ : Type u} {C : Type v} (f : RawTerm P₀ C → RawTerm P₀ C)
    (hf : ∀ {a b}, BetaStepTerm a b → BetaStepTerm (f a) (f b))
    {t t' : RawTerm P₀ C} (h : BetaStepsTerm t t') : BetaStepsTerm (f t) (f t') := by
  induction h with
  | refl => exact .refl
  | tail _ hr ih => exact .tail ih (hf hr)

private theorem betaEquivTerm_map {P₀ : Type u} {C : Type v} (f : RawTerm P₀ C → RawTerm P₀ C)
    (hf : ∀ {a b}, BetaStepTerm a b → BetaStepTerm (f a) (f b))
    {t t' : RawTerm P₀ C} (h : BetaEquivTerm t t') : BetaEquivTerm (f t) (f t') := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (hf hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem BetaStepsTerm.lam {P₀ : Type u} {C : Type v} {t t' : RawTerm P₀ C}
    (h : BetaStepsTerm t t') : BetaStepsTerm (.lam t) (.lam t') :=
  betaStepsTerm_map .lam (fun h => .lam h) h

theorem BetaStepsTerm.appLeft {P₀ : Type u} {C : Type v} {t t' u : RawTerm P₀ C}
    (h : BetaStepsTerm t t') : BetaStepsTerm (.app t u) (.app t' u) :=
  betaStepsTerm_map (·.app u) (fun h => .appLeft h) h

theorem BetaStepsTerm.appRight {P₀ : Type u} {C : Type v} {t u u' : RawTerm P₀ C}
    (h : BetaStepsTerm u u') : BetaStepsTerm (.app t u) (.app t u') :=
  betaStepsTerm_map (.app t) (fun h => .appRight h) h

theorem BetaStepsTerm.app {P₀ : Type u} {C : Type v} {t t' u u' : RawTerm P₀ C}
    (ht : BetaStepsTerm t t') (hu : BetaStepsTerm u u') :
    BetaStepsTerm (.app t u) (.app t' u') :=
  (BetaStepsTerm.appLeft ht).trans (BetaStepsTerm.appRight hu)

theorem BetaEquivTerm.lam {P₀ : Type u} {C : Type v} {t t' : RawTerm P₀ C}
    (h : BetaEquivTerm t t') : BetaEquivTerm (.lam t) (.lam t') :=
  betaEquivTerm_map .lam (fun h => .lam h) h

theorem BetaEquivTerm.appLeft {P₀ : Type u} {C : Type v} {t t' u : RawTerm P₀ C}
    (h : BetaEquivTerm t t') : BetaEquivTerm (.app t u) (.app t' u) :=
  betaEquivTerm_map (·.app u) (fun h => .appLeft h) h

theorem BetaEquivTerm.appRight {P₀ : Type u} {C : Type v} {t u u' : RawTerm P₀ C}
    (h : BetaEquivTerm u u') : BetaEquivTerm (.app t u) (.app t u') :=
  betaEquivTerm_map (.app t) (fun h => .appRight h) h

theorem BetaEquivTerm.app {P₀ : Type u} {C : Type v} {t t' u u' : RawTerm P₀ C}
    (ht : BetaEquivTerm t t') (hu : BetaEquivTerm u u') :
    BetaEquivTerm (.app t u) (.app t' u') :=
  .trans _ _ _ (BetaEquivTerm.appLeft ht) (BetaEquivTerm.appRight hu)

theorem BetaStepTerm.shift {P₀ : Type u} {C : Type v} {t t' : RawTerm P₀ C}
    (d c : ℕ) (h : BetaStepTerm t t') : BetaStepTerm (t.shift d c) (t'.shift d c) :=
  @BetaStepTerm.rec P₀ C
    (fun t t' _ => ∀ d c, BetaStepTerm (t.shift d c) (t'.shift d c))
    (fun π π' _ => BetaStepStack π π')
    (fun s t d c => by
      simp only [RawTerm.shift_app, RawTerm.shift_lam]
      have hss := RawTerm.shift_subst_above s t d c 0 (Nat.zero_le c)
      simp only [Nat.sub_zero] at hss; rw [← hss]; exact .beta _ _)
    (fun _ ih d c => .lam (ih d (c + 1))) (fun _ ih d c => .appLeft (ih d c))
    (fun _ ih d c => .appRight (ih d c)) (fun hπ _ _ _ => .k hπ)
    (fun ht hπ hstep _ => .head ht hπ hstep) (fun ht hπ _ => .tail ht hπ)
    t t' h d c

theorem BetaStepTerm.subst_left {P₀ : Type u} {C : Type v} {t t' : RawTerm P₀ C}
    (m : ℕ) (u : RawTerm P₀ C) (h : BetaStepTerm t t') :
    BetaStepTerm (t.subst m u) (t'.subst m u) :=
  @BetaStepTerm.rec P₀ C
    (fun t t' _ => ∀ m, BetaStepTerm (t.subst m u) (t'.subst m u))
    (fun π π' _ => BetaStepStack π π')
    (fun s v m => by
      simp only [RawTerm.subst_app, RawTerm.subst_lam]
      have hss := RawTerm.subst_subst_le s v u 0 m (Nat.zero_le m)
      simp only [Nat.sub_zero] at hss; rw [hss]; exact .beta _ _)
    (fun _ ih m => .lam (ih (m + 1))) (fun _ ih m => .appLeft (ih m))
    (fun _ ih m => .appRight (ih m)) (fun hπ _ _ => .k hπ)
    (fun ht hπ hstep _ => .head ht hπ hstep) (fun ht hπ _ => .tail ht hπ)
    t t' h m

theorem BetaStepTerm.subst_right {P₀ : Type u} {C : Type v} :
    ∀ (t : RawTerm P₀ C) {u u' : RawTerm P₀ C} (m : ℕ),
      BetaStepTerm u u' → BetaStepsTerm (t.subst m u) (t.subst m u')
  | .var i, u, u', m, hu => by
    simp only [RawTerm.subst_var]
    split_ifs <;> first | exact .refl | exact .single (BetaStepTerm.shift m 0 hu)
  | .lam body, u, u', m, hu => BetaStepsTerm.lam (BetaStepTerm.subst_right body (m + 1) hu)
  | .app t₁ t₂, u, u', m, hu =>
    BetaStepsTerm.app
      (BetaStepTerm.subst_right t₁ m hu) (BetaStepTerm.subst_right t₂ m hu)
  | .cc, _, _, _, _ | .k _, _, _, _, _ | .const _, _, _, _, _ => .refl

theorem BetaEquivTerm.subst_left {P₀ : Type u} {C : Type v} {t t' : RawTerm P₀ C}
    (m : ℕ) (u : RawTerm P₀ C) (h : BetaEquivTerm t t') :
    BetaEquivTerm (t.subst m u) (t'.subst m u) :=
  betaEquivTerm_map (·.subst m u) (BetaStepTerm.subst_left m u) h

theorem BetaEquivTerm.subst_right {P₀ : Type u} {C : Type v}
    (t : RawTerm P₀ C) {u u' : RawTerm P₀ C} (m : ℕ) (h : BetaEquivTerm u u') :
    BetaEquivTerm (t.subst m u) (t.subst m u') := by
  induction h with
  | rel _ _ hr => exact eqvGen_of_reflTransGen (BetaStepTerm.subst_right t m hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem BetaEquivTerm.subst {P₀ : Type u} {C : Type v} {t t' u u' : RawTerm P₀ C}
    (m : ℕ) (ht : BetaEquivTerm t t') (hu : BetaEquivTerm u u') :
    BetaEquivTerm (t.subst m u) (t'.subst m u') :=
  .trans _ _ _ (BetaEquivTerm.subst_left m u ht) (BetaEquivTerm.subst_right t' m hu)

/-- Sanitize a raw term by replacing free variables `≥ d` and non-closed stacks with `.cc`,
producing a term closed at depth `d` while leaving already-closed terms unchanged. -/
def RawTerm.sanitize {P₀ : Type u} {C : Type v} (d : ℕ) : RawTerm P₀ C → RawTerm P₀ C
  | .var i => if i < d then .var i else .cc
  | .lam t => .lam (t.sanitize (d + 1))
  | .app t u => .app (t.sanitize d) (u.sanitize d)
  | .cc => .cc
  | .k π => if π.Closed then .k π else .cc
  | .const c => .const c

theorem RawTerm.closedAt_sanitize {P₀ : Type u} {C : Type v} :
    ∀ (t : RawTerm P₀ C) (d : ℕ), (t.sanitize d).ClosedAt d = true
  | .var i, d => by dsimp [RawTerm.sanitize]; split_ifs with h <;> simp [h]
  | .lam t, d => RawTerm.closedAt_sanitize t (d + 1)
  | .app t u, d => by
    simp [RawTerm.sanitize, RawTerm.closedAt_sanitize t d, RawTerm.closedAt_sanitize u d]
  | .cc, _ | .const _, _ => rfl
  | .k π, d => by dsimp [RawTerm.sanitize]; split_ifs with h <;> simp [h]

theorem RawTerm.sanitize_closed {P₀ : Type u} {C : Type v} :
    ∀ {t : RawTerm P₀ C} (d : ℕ), t.ClosedAt d = true → t.sanitize d = t
  | .var i, d, h => by
    simp only [closedAt_var, decide_eq_true_eq] at h; simp [RawTerm.sanitize, h]
  | .lam t, d, h => by
    simp only [closedAt_lam] at h
    simp [RawTerm.sanitize, RawTerm.sanitize_closed (t := t) (d + 1) h]
  | .app t u, d, h => by
    simp only [closedAt_app, Bool.and_eq_true] at h
    simp [RawTerm.sanitize, RawTerm.sanitize_closed (t := t) d h.1,
      RawTerm.sanitize_closed (t := u) d h.2]
  | .cc, _, _ | .const _, _, _ => rfl
  | .k π, d, h => by simp only [closedAt_k] at h; simp [RawTerm.sanitize, h]

private theorem RawTerm.sanitize_shift {P₀ : Type u} {C : Type v} :
    ∀ (u : RawTerm P₀ C) (m d₀ c : ℕ), c ≤ d₀ →
      (u.shift m c).sanitize (d₀ + m) = (u.sanitize d₀).shift m c
  | .var i, m, d₀, c, hcd => by
    simp only [RawTerm.shift_var]
    split_ifs with hci
    · by_cases hid : i < d₀
      · simp [RawTerm.sanitize, hid, hci, show i + m < d₀ + m by omega]
      · simp [RawTerm.sanitize, hid, show ¬ i + m < d₀ + m by omega]
    · simp [RawTerm.sanitize, hci, show i < d₀ by omega, show i < d₀ + m by omega]
  | .lam u, m, d₀, c, hcd => by
    simp only [RawTerm.shift_lam, RawTerm.sanitize, RawTerm.lam.injEq]
    simpa [Nat.add_right_comm] using RawTerm.sanitize_shift u m (d₀ + 1) (c + 1) (by omega)
  | .app u₁ u₂, m, d₀, c, hcd => by
    simp [RawTerm.sanitize, RawTerm.sanitize_shift u₁ m d₀ c hcd,
      RawTerm.sanitize_shift u₂ m d₀ c hcd]
  | .cc, _, _, _, _ | .const _, _, _, _, _ => rfl
  | .k π, m, d₀, c, _ => by
    simp only [RawTerm.shift_k, RawTerm.sanitize]
    split_ifs <;> simp [RawTerm.shift_k, RawTerm.shift_cc]

private theorem RawTerm.sanitize_subst {P₀ : Type u} {C : Type v} :
    ∀ (s u : RawTerm P₀ C) (m d : ℕ), m ≤ d →
      (s.subst m u).sanitize d = (s.sanitize (d + 1)).subst m (u.sanitize (d - m))
  | .var i, u, m, d, hmd => by
    rcases lt_trichotomy i m with him | rfl | hmi
    · simp [RawTerm.sanitize, him, show i < d by omega, show i < d + 1 by omega]
    · simp only [RawTerm.subst_var, lt_self_iff_false, ↓reduceIte, RawTerm.sanitize,
        Nat.lt_succ_of_le hmd]
      have hs := RawTerm.sanitize_shift u i (d - i) 0 (Nat.zero_le _)
      rwa [Nat.sub_add_cancel hmd] at hs
    · by_cases hid1 : i < d + 1
      · simp [RawTerm.sanitize, show ¬ i < m by omega, show i ≠ m by omega,
          show i - 1 < d by omega, hid1]
      · simp [RawTerm.sanitize, show ¬ i < m by omega, show i ≠ m by omega,
          show ¬ i - 1 < d by omega, hid1]
  | .lam s, u, m, d, hmd => by
    simp only [RawTerm.subst_lam, RawTerm.sanitize, RawTerm.lam.injEq]
    simpa [Nat.succ_sub_succ] using RawTerm.sanitize_subst s u (m + 1) (d + 1) (by omega)
  | .app s₁ s₂, u, m, d, hmd => by
    simp [RawTerm.sanitize, RawTerm.sanitize_subst s₁ u m d hmd,
      RawTerm.sanitize_subst s₂ u m d hmd]
  | .cc, _, _, _, _ | .const _, _, _, _, _ => rfl
  | .k π, u, m, d, _ => by
    simp only [RawTerm.subst_k, RawTerm.sanitize]
    split_ifs <;> simp [RawTerm.subst_k, RawTerm.subst_cc]

private theorem BetaStepTerm.sanitize {P₀ : Type u} {C : Type v} {t t' : RawTerm P₀ C}
    (d : ℕ) (h : BetaStepTerm t t') : BetaStepTerm (t.sanitize d) (t'.sanitize d) :=
  @BetaStepTerm.rec P₀ C
    (fun t t' _ => ∀ d, BetaStepTerm (t.sanitize d) (t'.sanitize d))
    (fun π π' _ => BetaStepStack π π')
    (fun s t d => by
      dsimp [RawTerm.sanitize]
      have hs := RawTerm.sanitize_subst s t 0 d (Nat.zero_le d)
      simp only [Nat.sub_zero] at hs; rw [hs]; exact .beta _ _)
    (fun _ ih d => .lam (ih (d + 1))) (fun _ ih d => .appLeft (ih d))
    (fun _ ih d => .appRight (ih d))
    (fun hπ _ d => by
      have hc := hπ.closed; simp [RawTerm.sanitize, hc.1, hc.2, BetaStepTerm.k hπ])
    (fun ht hπ hstep _ => .head ht hπ hstep) (fun ht hπ _ => .tail ht hπ)
    t t' h d

theorem BetaEquivProc.of_betaEquivTerm {P₀ : Type u} {C : Type v}
    {t t' : ClosedTerm P₀ C} {π : ClosedStack P₀ C}
    (h : BetaEquivTerm t.1 t'.1) : BetaEquivProc (t, π) (t', π) := by
  have hsan : ∀ a b : RawTerm P₀ C, BetaEquivTerm a b →
      BetaEquivProc (⟨a.sanitize 0, RawTerm.closedAt_sanitize a 0⟩, π)
        (⟨b.sanitize 0, RawTerm.closedAt_sanitize b 0⟩, π) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      exact .rel _ _ ((betaStepProc_iff _ _ _ _).mpr (.inl ⟨BetaStepTerm.sanitize 0 hr, rfl⟩))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have ht : (⟨t.1.sanitize 0, RawTerm.closedAt_sanitize t.1 0⟩ : ClosedTerm P₀ C) = t :=
    Subtype.ext (RawTerm.sanitize_closed 0 t.2)
  have ht' : (⟨t'.1.sanitize 0, RawTerm.closedAt_sanitize t'.1 0⟩ : ClosedTerm P₀ C) = t' :=
    Subtype.ext (RawTerm.sanitize_closed 0 t'.2)
  simpa [ht, ht'] using hsan t.1 t'.1 h

/-- Sanitize a raw stack so every term inside it is closed at depth `0`. -/
def RawStack.sanitize {P₀ : Type u} {C : Type v} : RawStack P₀ C → RawStack P₀ C
  | .nil π₀ => .nil π₀
  | .cons t π => .cons (t.sanitize 0) π.sanitize

theorem RawStack.closed_sanitize {P₀ : Type u} {C : Type v} :
    ∀ (π : RawStack P₀ C), π.sanitize.Closed = true
  | .nil _ => rfl
  | .cons t π => by simp [RawStack.sanitize, RawTerm.closedAt_sanitize, RawStack.closed_sanitize π]

theorem RawStack.sanitize_closed {P₀ : Type u} {C : Type v} :
    ∀ {π : RawStack P₀ C}, π.Closed = true → π.sanitize = π
  | .nil _, _ => rfl
  | .cons t π, h => by
    simp only [RawStack.closed_cons, Bool.and_eq_true] at h
    simp [RawStack.sanitize, RawTerm.sanitize_closed 0 h.1, RawStack.sanitize_closed h.2]

theorem BetaEquivProc.of_betaEquivStack {P₀ : Type u} {C : Type v}
    {t : ClosedTerm P₀ C} {π π' : ClosedStack P₀ C}
    (h : BetaEquivStack π.1 π'.1) : BetaEquivProc (t, π) (t, π') := by
  have hsan : ∀ a b : RawStack P₀ C, BetaEquivStack a b →
      BetaEquivProc (t, ⟨a.sanitize, RawStack.closed_sanitize a⟩)
        (t, ⟨b.sanitize, RawStack.closed_sanitize b⟩) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      have hc := hr.closed
      have hstep : BetaStepStack a.sanitize b.sanitize := by
        rwa [RawStack.sanitize_closed hc.1, RawStack.sanitize_closed hc.2]
      exact .rel _ _ ((betaStepProc_iff _ _ _ _).mpr (.inr ⟨rfl, hstep⟩))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have hπ : (⟨π.1.sanitize, RawStack.closed_sanitize π.1⟩ : ClosedStack P₀ C) = π :=
    Subtype.ext (RawStack.sanitize_closed π.2)
  have hπ' : (⟨π'.1.sanitize, RawStack.closed_sanitize π'.1⟩ : ClosedStack P₀ C) = π' :=
    Subtype.ext (RawStack.sanitize_closed π'.2)
  simpa [hπ, hπ'] using hsan π.1 π'.1 h

theorem BetaEquivProc.subst {P₀ : Type u} {C : Type v}
    (u : { u : RawTerm P₀ C // u.ClosedAt 1 = true })
    {v₁ v₂ : ClosedTerm P₀ C} (π : ClosedStack P₀ C)
    (h : BetaEquivTerm v₁.1 v₂.1) :
    BetaEquivProc (.betaApp u v₁, π) (.betaApp u v₂, π) :=
  BetaEquivProc.of_betaEquivTerm (BetaEquivTerm.subst_right u.1 0 h)

end Papers.arxiv_1504_06565
