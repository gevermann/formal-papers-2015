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
public import Papers.arxiv_1504_06565.Syntax
import Mathlib.Tactic

/-!
# Effective Simulation of the Krivine I/O Machine

This module proves that the extended Krivine machine with I/O is an effective model of
computation (Section 2.3 and Theorem 28 of Section 5.2.2, `arXiv:1504.06565v1`, of Jonas Frey,
*Realizability Toposes from Specifications*):
1. Binary decoding `decodeBin : List Bool → Option ℕ`, proving `decodeBin (bin n) = some n`,
   `decodeBin o = some n ↔ o = bin n`, and `Primrec decodeBin` (together with `Primrec bin`).
2. Deterministic single-step and multi-step execution `nextExecCtx` and `runExec` on `IOExecCtx`,
   equivalent to `IOExecStep` and `Relation.ReflTransGen IOExecStep`.
3. Primitive recursive Gödel numbering of `IOConst`, `IOTerm`, and `IOStack` (kept strictly
   local to this module), primitive recursiveness of closed term substitution and raw machine
   stepping, and the partial evaluator `procEval : IOProc → ℕ →. ℕ`.
4. Computability results:
   - `nat_partrec_procEval`: `Nat.Partrec (procEval p)` for every I/O process `p`.
   - `exists_partrec_extends_of_implements`: every weakly implemented partial function extends to
     a partial recursive function.
   - `computable_of_implements_total`: every weakly implemented total function is `Computable`.
   - `nat_partrec_of_implementsStrong`: every strongly implemented partial function is
     `Nat.Partrec`.

All definitions and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1504_06565

/-! ## 1. Binary Decoding and Primitive Recursiveness of `bin` -/

/-- Auxiliary base-2 bit accumulator starting from `acc`. -/
private def decodeBinAux (acc : ℕ) (bs : List Bool) : ℕ :=
  bs.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc

private theorem decodeBinAux_nil (acc : ℕ) : decodeBinAux acc [] = acc := by rfl

private theorem decodeBinAux_concat (acc : ℕ) (bs : List Bool) (b : Bool) :
    decodeBinAux acc (bs ++ [b]) = 2 * decodeBinAux acc bs + if b then 1 else 0 := by
  simp [decodeBinAux]

private theorem one_le_decodeBinAux {acc : ℕ} (h : 1 ≤ acc) (bs : List Bool) :
    1 ≤ decodeBinAux acc bs := by
  induction bs generalizing acc with
  | nil => exact h
  | cons b bs ih =>
    simpa [decodeBinAux, List.foldl_cons] using ih (by omega)

/-- Decode a big-endian binary bit-string (with `[]` representing `0` and no leading `false`)
back to a natural number, returning `none` on leading `false`. -/
def decodeBin : List Bool → Option ℕ
  | [] => some 0
  | false :: _ => none
  | true :: bs => some (decodeBinAux 1 bs)

/-- Definitional expansion of `decodeBin`. -/
theorem decodeBin_def :
    decodeBin = fun
      | [] => some 0
      | false :: _ => none
      | true :: bs => some (bs.foldl (fun a b ↦ 2 * a + if b then 1 else 0) 1) := by
  funext o; rcases o with - | ⟨_ | _, bs⟩ <;> rfl

@[simp] theorem decodeBin_nil : decodeBin [] = some 0 := by rfl

@[simp] theorem decodeBin_false_cons (bs : List Bool) : decodeBin (false :: bs) = none := by rfl

@[simp] theorem decodeBin_true_cons (bs : List Bool) :
    decodeBin (true :: bs) =
      some (bs.foldl (fun a b ↦ 2 * a + if b then 1 else 0) 1) := by
  rfl

private theorem bin_pos_spec :
    ∀ n : ℕ, 0 < n → ∃ bs, bin n = true :: bs ∧ decodeBinAux 1 bs = n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · exact ⟨[], bin_one, rfl⟩
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := Nat.div_lt_self hn (by decide)
      obtain ⟨bs, hbs_bin, hbs_val⟩ := ih (n / 2) hhalf_lt hhalf_pos
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · refine ⟨bs ++ [false], ?_, ?_⟩
        · have hn_eq : n = 2 * (n / 2) := by omega
          conv_lhs => rw [hn_eq]
          rw [bin_two_mul hhalf_pos, hbs_bin, List.cons_append]
        · rw [decodeBinAux_concat, hbs_val]; simp; omega
      · refine ⟨bs ++ [true], ?_, ?_⟩
        · have hn_eq : n = 2 * (n / 2) + 1 := by omega
          conv_lhs => rw [hn_eq]
          rw [bin_two_mul_add_one, hbs_bin, List.cons_append]
        · rw [decodeBinAux_concat, hbs_val]; simp; omega

/-- Decoding the canonical binary encoding `bin n` recovers `some n`. -/
@[simp] theorem decodeBin_bin (n : ℕ) : decodeBin (bin n) = some n := by
  cases n with
  | zero => simp [bin_zero]
  | succ m =>
    obtain ⟨bs, hbin, hval⟩ := bin_pos_spec (m + 1) (Nat.succ_pos m)
    rw [hbin]
    exact congrArg some hval

private theorem true_cons_eq_bin_decodeBinAux (bs : List Bool) :
    true :: bs = bin (decodeBinAux 1 bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp [decodeBinAux_nil, bin_one]
  | append_singleton bs b ih =>
    have hpos : 0 < decodeBinAux 1 bs := one_le_decodeBinAux le_rfl bs
    rw [← List.cons_append, ih, decodeBinAux_concat]
    cases b
    · simpa using (bin_two_mul hpos).symm
    · simpa using (bin_two_mul_add_one (decodeBinAux 1 bs)).symm

/-- A bit-string decodes to `some n` if and only if it equals `bin n`. -/
theorem decodeBin_eq_some_iff {o : List Bool} {n : ℕ} : decodeBin o = some n ↔ o = bin n := by
  constructor
  · intro h
    cases o with
    | nil =>
      simp only [decodeBin_nil, Option.some.injEq] at h; subst h; exact bin_zero.symm
    | cons b bs =>
      cases b
      · simp only [decodeBin_false_cons] at h; cases h
      · simp only [decodeBin_true_cons, Option.some.injEq] at h
        rw [← h]; exact true_cons_eq_bin_decodeBinAux bs
  · rintro rfl; exact decodeBin_bin n

/-- `decodeBin` is primitive recursive. -/
theorem primrec_decodeBin : Primrec decodeBin := by
  have hbit : Primrec₂ fun (_ : Bool × List Bool) (p : ℕ × Bool) ↦
      if p.2 = true then 1 else 0 :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have hstep : Primrec₂ fun (a : Bool × List Bool) (p : ℕ × Bool) ↦
      2 * p.1 + if p.2 then 1 else 0 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)) hbit
  have hfold : Primrec fun p : Bool × List Bool ↦
      p.2.foldl (fun a b ↦ 2 * a + if b then 1 else 0) 1 :=
    Primrec.list_foldl Primrec.snd (Primrec.const 1) hstep
  have hcons : Primrec₂ fun (_ : List Bool) (p : Bool × List Bool) ↦
      if p.1 = true then some (p.2.foldl (fun a b ↦ 2 * a + if b then 1 else 0) 1) else none :=
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      (Primrec.option_some.comp hfold) (Primrec.const none)).comp Primrec.snd
  refine (Primrec.list_casesOn Primrec.id (Primrec.const (some 0)) hcons).of_eq fun o ↦ ?_
  rcases o with - | ⟨_ | _, bs⟩ <;> rfl

/-- The canonical base-2 encoding `bin : ℕ → List Bool` is primitive recursive. -/
theorem primrec_bin : Primrec bin := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ L ↦
    if L.length = 0 then some []
    else (L[L.length / 2]?).map fun bs ↦ bs ++ [decide (L.length % 2 = 1)]
  have hg : Primrec₂ g := by
    have hlen : Primrec (List.length : List (List Bool) → ℕ) := Primrec.list_length
    have hidx : Primrec fun L : List (List Bool) ↦ L[L.length / 2]? :=
      Primrec.list_getElem?.comp Primrec.id (Primrec.nat_div.comp hlen (Primrec.const 2))
    have hbit : Primrec fun L : List (List Bool) ↦ decide (L.length % 2 = 1) :=
      Primrec.eq.decide.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 1)
    have hmap : Primrec fun L : List (List Bool) ↦
        (L[L.length / 2]?).map fun bs ↦ bs ++ [decide (L.length % 2 = 1)] :=
      Primrec.option_map hidx (Primrec.list_concat.comp Primrec.snd (hbit.comp Primrec.fst))
    exact (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
      (Primrec.const (some [])) hmap).comp Primrec.snd
  have H : ∀ (_ : Unit) (n : ℕ), g () ((List.range n).map bin) = some (bin n) := by
    intro _ n
    cases n with
    | zero => simp [g, bin_zero]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      simp [g, hlt, bin_succ]
  exact (Primrec.nat_strong_rec (fun (_ : Unit) n ↦ bin n) hg H).comp
    (Primrec.const ()) Primrec.id

/-! ## 2. Deterministic Execution on `IOExecCtx` -/

private abbrev IOTerm0 := RawTerm Unit IOConst
private abbrev IOStack0 := RawStack Unit IOConst

private theorem closedAt_app_elim {t₁ t₂ : IOTerm0}
    (h : (RawTerm.app t₁ t₂).ClosedAt 0 = true) :
    t₁.ClosedAt 0 = true ∧ t₂.ClosedAt 0 = true := by simpa using h

private theorem closedAt_lam_elim {body : IOTerm0}
    (h : (RawTerm.lam body).ClosedAt 0 = true) : body.ClosedAt 1 = true := by simpa using h

private theorem closedAt_k_elim {σ : IOStack0}
    (h : (RawTerm.k σ).ClosedAt 0 = true) : σ.Closed = true := by simpa using h

private theorem closed_cons_elim {t : IOTerm0} {π : IOStack0}
    (h : (RawStack.cons t π).Closed = true) : t.ClosedAt 0 = true ∧ π.Closed = true := by
  simpa using h

private def nextPairAux :
    (t : IOTerm0) → t.ClosedAt 0 = true → (π : IOStack0) → π.Closed = true →
    List Bool → List Bool → Option IOExecCtx
  | .var _, _, _, _, _, _ => none
  | .app t₁ t₂, ht, π, hπ, ι, o =>
    have h := closedAt_app_elim ht
    some (.pair ⟨t₁, h.1⟩ (.cons ⟨t₂, h.2⟩ ⟨π, hπ⟩), ι, o)
  | .lam body, ht, .cons u ρ, hπ, ι, o =>
    have h := closed_cons_elim hπ
    some (.pair (.betaApp ⟨body, closedAt_lam_elim ht⟩ ⟨u, h.1⟩) ⟨ρ, h.2⟩, ι, o)
  | .lam _, _, .nil _, _, _, _ => none
  | .cc, _, .cons u ρ, hπ, ι, o =>
    have h := closed_cons_elim hπ
    some (.pair ⟨u, h.1⟩ (.cons (.k ⟨ρ, h.2⟩) ⟨ρ, h.2⟩), ι, o)
  | .cc, _, .nil _, _, _, _ => none
  | .k σ, ht, .cons u _, hπ, ι, o =>
    have h := closed_cons_elim hπ
    some (.pair ⟨u, h.1⟩ ⟨σ, closedAt_k_elim ht⟩, ι, o)
  | .k _, _, .nil _, _, _, _ => none
  | .const .read, _, .cons t₀ (.cons u₀ (.cons v₀ ρ)), hπ, ι, o =>
    have h1 := closed_cons_elim hπ
    have h2 := closed_cons_elim h1.2
    have h3 := closed_cons_elim h2.2
    match ι with
    | [] => some (.pair ⟨v₀, h3.1⟩ ⟨ρ, h3.2⟩, [], o)
    | false :: ι' => some (.pair ⟨t₀, h1.1⟩ ⟨ρ, h3.2⟩, ι', o)
    | true :: ι' => some (.pair ⟨u₀, h2.1⟩ ⟨ρ, h3.2⟩, ι', o)
  | .const .read, _, _, _, _, _ => none
  | .const .writeZero, _, .cons t₀ ρ, hπ, ι, o =>
    have h := closed_cons_elim hπ
    some (.pair ⟨t₀, h.1⟩ ⟨ρ, h.2⟩, ι, false :: o)
  | .const .writeZero, _, .nil _, _, _, _ => none
  | .const .writeOne, _, .cons t₀ ρ, hπ, ι, o =>
    have h := closed_cons_elim hπ
    some (.pair ⟨t₀, h.1⟩ ⟨ρ, h.2⟩, ι, true :: o)
  | .const .writeOne, _, .nil _, _, _, _ => none
  | .const .stop, _, _, _, ι, o => some (.top, ι, o)

/-- Deterministic single-step transition function on `IOExecCtx`. -/
def nextExecCtx : IOExecCtx → Option IOExecCtx
  | (.top, _, _) => none
  | (.pair t π, ι, o) => nextPairAux t.1 t.2 π.1 π.2 ι o

/-- Definitional expansion of `nextExecCtx` at `.top`. -/
@[simp] theorem nextExecCtx_top (ι o : List Bool) : nextExecCtx (.top, ι, o) = none := by rfl

private theorem nextPairAux_eq {t₁ t₂ : IOTerm0} {ht₁ : t₁.ClosedAt 0 = true}
    {π₁ π₂ : IOStack0} {hπ₁ : π₁.Closed = true}
    (ht : t₁ = t₂) (hπ : π₁ = π₂) (ι o : List Bool) :
    nextPairAux t₁ ht₁ π₁ hπ₁ ι o = nextPairAux t₂ (ht ▸ ht₁) π₂ (hπ ▸ hπ₁) ι o := by
  subst ht; subst hπ; rfl

private theorem ioExecStep_of_nextPairAux {t : IOTerm0} {ht : t.ClosedAt 0 = true}
    {π : IOStack0} {hπ : π.Closed = true} {ι o : List Bool} {c₂ : IOExecCtx}
    (h : nextPairAux t ht π hπ ι o = some c₂) :
    IOExecStep (.pair ⟨t, ht⟩ ⟨π, hπ⟩, ι, o) c₂ := by
  cases t with
  | var _ => simp [nextPairAux] at h
  | app t₁ t₂ =>
    simp only [nextPairAux, Option.some.injEq] at h; subst h
    have h' := closedAt_app_elim ht
    rw [show (⟨.app t₁ t₂, ht⟩ : ClosedIOTerm) = ClosedTerm.app ⟨t₁, h'.1⟩ ⟨t₂, h'.2⟩ from
      Subtype.ext (by simp)]
    exact .tau (.push ⟨t₁, h'.1⟩ ⟨t₂, h'.2⟩ ⟨π, hπ⟩)
  | lam body =>
    cases π with
    | nil _ => simp [nextPairAux] at h
    | cons u ρ =>
      simp only [nextPairAux, Option.some.injEq] at h; subst h
      have h' := closed_cons_elim hπ
      rw [show (⟨.lam body, ht⟩ : ClosedIOTerm) = ClosedTerm.lam ⟨body, closedAt_lam_elim ht⟩ from
        Subtype.ext (by simp),
        show (⟨.cons u ρ, hπ⟩ : ClosedIOStack) = ClosedStack.cons ⟨u, h'.1⟩ ⟨ρ, h'.2⟩ from
        Subtype.ext (by simp)]
      exact .tau (.pop ⟨body, closedAt_lam_elim ht⟩ ⟨u, h'.1⟩ ⟨ρ, h'.2⟩)
  | cc =>
    cases π with
    | nil _ => simp [nextPairAux] at h
    | cons u ρ =>
      simp only [nextPairAux, Option.some.injEq] at h; subst h
      have h' := closed_cons_elim hπ
      rw [show (⟨.cc, ht⟩ : ClosedIOTerm) = ClosedTerm.cc from Subtype.ext (by simp),
        show (⟨.cons u ρ, hπ⟩ : ClosedIOStack) = ClosedStack.cons ⟨u, h'.1⟩ ⟨ρ, h'.2⟩ from
        Subtype.ext (by simp)]
      exact .tau (.save ⟨u, h'.1⟩ ⟨ρ, h'.2⟩)
  | k σ =>
    cases π with
    | nil _ => simp [nextPairAux] at h
    | cons u ρ =>
      simp only [nextPairAux, Option.some.injEq] at h; subst h
      have h' := closed_cons_elim hπ
      rw [show (⟨.k σ, ht⟩ : ClosedIOTerm) = ClosedTerm.k ⟨σ, closedAt_k_elim ht⟩ from
        Subtype.ext (by simp),
        show (⟨.cons u ρ, hπ⟩ : ClosedIOStack) = ClosedStack.cons ⟨u, h'.1⟩ ⟨ρ, h'.2⟩ from
        Subtype.ext (by simp)]
      exact .tau (.restore ⟨σ, closedAt_k_elim ht⟩ ⟨u, h'.1⟩ ⟨ρ, h'.2⟩)
  | const c₀ =>
    cases c₀ with
    | read =>
      rcases π with _ | ⟨t₀, _ | ⟨u₀, _ | ⟨v₀, ρ⟩⟩⟩
      · simp [nextPairAux] at h
      · simp [nextPairAux] at h
      · simp [nextPairAux] at h
      · have h1 := closed_cons_elim hπ; have h2 := closed_cons_elim h1.2
        have h3 := closed_cons_elim h2.2
        rw [show (⟨.const .read, ht⟩ : ClosedIOTerm) = ClosedTerm.const .read from
          Subtype.ext (by simp),
          show (⟨.cons t₀ (.cons u₀ (.cons v₀ ρ)), hπ⟩ : ClosedIOStack) =
            ClosedStack.cons ⟨t₀, h1.1⟩
              (ClosedStack.cons ⟨u₀, h2.1⟩ (ClosedStack.cons ⟨v₀, h3.1⟩ ⟨ρ, h3.2⟩)) from
          Subtype.ext (by simp)]
        rcases ι with - | ⟨_ | _, ι'⟩ <;>
          simp only [nextPairAux, Option.some.injEq] at h <;> subst h
        · exact .re ⟨t₀, h1.1⟩ ⟨u₀, h2.1⟩ ⟨v₀, h3.1⟩ ⟨ρ, h3.2⟩ o
        · exact .r0 ⟨t₀, h1.1⟩ ⟨u₀, h2.1⟩ ⟨v₀, h3.1⟩ ⟨ρ, h3.2⟩ ι' o
        · exact .r1 ⟨t₀, h1.1⟩ ⟨u₀, h2.1⟩ ⟨v₀, h3.1⟩ ⟨ρ, h3.2⟩ ι' o
    | writeZero =>
      cases π with
      | nil _ => simp [nextPairAux] at h
      | cons t₀ ρ =>
        simp only [nextPairAux, Option.some.injEq] at h; subst h
        have h' := closed_cons_elim hπ
        rw [show (⟨.const .writeZero, ht⟩ : ClosedIOTerm) = ClosedTerm.const .writeZero from
          Subtype.ext (by simp),
          show (⟨.cons t₀ ρ, hπ⟩ : ClosedIOStack) = ClosedStack.cons ⟨t₀, h'.1⟩ ⟨ρ, h'.2⟩ from
          Subtype.ext (by simp)]
        exact .w0 ⟨t₀, h'.1⟩ ⟨ρ, h'.2⟩ ι o
    | writeOne =>
      cases π with
      | nil _ => simp [nextPairAux] at h
      | cons t₀ ρ =>
        simp only [nextPairAux, Option.some.injEq] at h; subst h
        have h' := closed_cons_elim hπ
        rw [show (⟨.const .writeOne, ht⟩ : ClosedIOTerm) = ClosedTerm.const .writeOne from
          Subtype.ext (by simp),
          show (⟨.cons t₀ ρ, hπ⟩ : ClosedIOStack) = ClosedStack.cons ⟨t₀, h'.1⟩ ⟨ρ, h'.2⟩ from
          Subtype.ext (by simp)]
        exact .w1 ⟨t₀, h'.1⟩ ⟨ρ, h'.2⟩ ι o
    | stop =>
      simp only [nextPairAux, Option.some.injEq] at h; subst h
      rw [show (⟨.const .stop, ht⟩ : ClosedIOTerm) = ClosedTerm.const .stop from
        Subtype.ext (by simp)]
      exact .endStep ⟨π, hπ⟩ ι o

private theorem nextExecCtx_of_kred {p q : ClosedIOTerm × ClosedIOStack}
    (h : KRed p q) (ι o : List Bool) :
    nextExecCtx (.pair p.1 p.2, ι, o) = some (.pair q.1 q.2, ι, o) := by
  cases h with
  | push t u π =>
    change nextPairAux _ _ _ _ _ _ = _
    rw [nextPairAux_eq (ClosedTerm.app_val t u) rfl]
    simp [nextPairAux]
  | pop t u π =>
    change nextPairAux _ _ _ _ _ _ = _
    rw [nextPairAux_eq (ClosedTerm.lam_val t) (ClosedStack.cons_val u π)]
    simp [nextPairAux]
  | save t π =>
    change nextPairAux _ _ _ _ _ _ = _
    rw [nextPairAux_eq ClosedTerm.cc_val (ClosedStack.cons_val t π)]
    simp [nextPairAux]
  | restore π t ρ =>
    change nextPairAux _ _ _ _ _ _ = _
    rw [nextPairAux_eq (ClosedTerm.k_val π) (ClosedStack.cons_val t ρ)]
    simp [nextPairAux]

/-- Exact characterization of `IOExecStep` via `nextExecCtx`. -/
theorem ioExecStep_iff_nextExecCtx {c₁ c₂ : IOExecCtx} :
    IOExecStep c₁ c₂ ↔ nextExecCtx c₁ = some c₂ := by
  constructor
  · intro h
    cases h with
    | tau hk => exact nextExecCtx_of_kred hk _ _
    | r0 t u v π ι o =>
      change nextPairAux _ _ _ _ _ _ = _
      rw [nextPairAux_eq (ClosedTerm.const_val .read)
        (by simp : (ClosedStack.cons t (.cons u (.cons v π))).1 =
          .cons t.1 (.cons u.1 (.cons v.1 π.1)))]
      simp [nextPairAux]
    | r1 t u v π ι o =>
      change nextPairAux _ _ _ _ _ _ = _
      rw [nextPairAux_eq (ClosedTerm.const_val .read)
        (by simp : (ClosedStack.cons t (.cons u (.cons v π))).1 =
          .cons t.1 (.cons u.1 (.cons v.1 π.1)))]
      simp [nextPairAux]
    | re t u v π o =>
      change nextPairAux _ _ _ _ _ _ = _
      rw [nextPairAux_eq (ClosedTerm.const_val .read)
        (by simp : (ClosedStack.cons t (.cons u (.cons v π))).1 =
          .cons t.1 (.cons u.1 (.cons v.1 π.1)))]
      simp [nextPairAux]
    | w0 t π ι o =>
      change nextPairAux _ _ _ _ _ _ = _
      rw [nextPairAux_eq (ClosedTerm.const_val .writeZero) (ClosedStack.cons_val t π)]
      simp [nextPairAux]
    | w1 t π ι o =>
      change nextPairAux _ _ _ _ _ _ = _
      rw [nextPairAux_eq (ClosedTerm.const_val .writeOne) (ClosedStack.cons_val t π)]
      simp [nextPairAux]
    | endStep π ι o =>
      change nextPairAux _ _ _ _ _ _ = _
      rw [nextPairAux_eq (ClosedTerm.const_val .stop) rfl]
      simp [nextPairAux]
  · intro h
    rcases c₁ with ⟨p, ι, o⟩
    cases p with
    | top => rw [nextExecCtx_top] at h; cases h
    | pair t π => exact ioExecStep_of_nextPairAux h

/-- Multi-step execution running `nextExecCtx` for `k` steps. -/
def runExec (c : IOExecCtx) (k : ℕ) : Option IOExecCtx :=
  (fun o : Option IOExecCtx ↦ o.bind nextExecCtx)^[k] (some c)

/-- Definitional expansion of `runExec`. -/
theorem runExec_def :
    runExec = fun c k ↦ (fun o : Option IOExecCtx ↦ o.bind nextExecCtx)^[k] (some c) := by
  rfl

@[simp] theorem runExec_zero (c : IOExecCtx) : runExec c 0 = some c := by rfl

@[simp] theorem runExec_succ (c : IOExecCtx) (k : ℕ) :
    runExec c (k + 1) = (runExec c k).bind nextExecCtx := by
  simp [runExec, Function.iterate_succ_apply']

/-- Reachability under `IOExecStep` is equivalent to finite iteration of `nextExecCtx`. -/
theorem reflTransGen_ioExecStep_iff_runExec {c₁ c₂ : IOExecCtx} :
    Relation.ReflTransGen IOExecStep c₁ c₂ ↔ ∃ k, runExec c₁ k = some c₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by simp [hk, ioExecStep_iff_nextExecCtx.mp hstep]⟩
  · rintro ⟨k, hk⟩
    induction k generalizing c₂ with
    | zero =>
      simp only [runExec_zero, Option.some.injEq] at hk; subst hk; exact .refl
    | succ k ih =>
      simp only [runExec_succ, Option.bind_eq_some_iff] at hk
      obtain ⟨c', hc', hnext⟩ := hk
      exact .tail (ih hc') (ioExecStep_iff_nextExecCtx.mpr hnext)

private theorem ioExecStep_top_unique {c : IOExecCtx} {ι₁ o₁ ι₂ o₂ : List Bool}
    (h₁ : Relation.ReflTransGen IOExecStep c (.top, ι₁, o₁))
    (h₂ : Relation.ReflTransGen IOExecStep c (.top, ι₂, o₂)) :
    (ι₁, o₁) = (ι₂, o₂) := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact False.elim (not_ioExecStep_top _ _ _ hstep)
  | head hstep₁ _ ih =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim (not_ioExecStep_top _ _ _ hstep₁)
    | head hstep₂ htail₂ =>
      obtain rfl := ioExecStep_deterministic hstep₁ hstep₂
      exact ih htail₂

/-! ## 3. Local `Primcodable` Encodings and Primitive Recursive Simulation -/

section Coding

private def encodeIOConst : IOConst → ℕ
  | .read => 0 | .writeZero => 1 | .writeOne => 2 | .stop => 3

private def decodeIOConst : ℕ → Option IOConst
  | 0 => some .read | 1 => some .writeZero | 2 => some .writeOne | 3 => some .stop | _ => none

private local instance instPrimcodableIOConst : Primcodable IOConst where
  encode := encodeIOConst
  decode := decodeIOConst
  encodek c := by cases c <;> rfl
  prim := by
    refine Primrec.nat_iff.1 ((Primrec.ite (Primrec.nat_le.comp Primrec.id (Primrec.const 3))
      (Primrec.succ.comp Primrec.id) (Primrec.const 0)).of_eq fun n ↦ ?_)
    rcases n with _ | _ | _ | _ | n <;> rfl

mutual
  private def encodeTerm : IOTerm0 → ℕ
    | .var i => 5 * i + 6
    | .lam t => 5 * encodeTerm t + 7
    | .app t₁ t₂ => 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 9
    | .cc => 0
    | .k π => 5 * encodeStack π + 8
    | .const .read => 2
    | .const .writeZero => 3
    | .const .writeOne => 4
    | .const .stop => 5

  private def encodeStack : IOStack0 → ℕ
    | .nil _ => 1
    | .cons t π => 5 * Nat.pair (encodeTerm t) (encodeStack π) + 10
end

private def decodeSum (n : ℕ) : Option (IOTerm0 ⊕ IOStack0) :=
  match n with
  | 0 => some (.inl .cc) | 1 => some (.inr (.nil ()))
  | 2 => some (.inl (.const .read)) | 3 => some (.inl (.const .writeZero))
  | 4 => some (.inl (.const .writeOne)) | 5 => some (.inl (.const .stop))
  | m + 6 =>
    match m % 5 with
    | 0 => some (.inl (.var (m / 5)))
    | 1 => match decodeSum (m / 5) with | some (.inl t) => some (.inl (.lam t)) | _ => none
    | 2 => match decodeSum (m / 5) with | some (.inr π) => some (.inl (.k π)) | _ => none
    | 3 =>
      match decodeSum (m / 5).unpair.1, decodeSum (m / 5).unpair.2 with
      | some (.inl t₁), some (.inl t₂) => some (.inl (.app t₁ t₂)) | _, _ => none
    | _ =>
      match decodeSum (m / 5).unpair.1, decodeSum (m / 5).unpair.2 with
      | some (.inl t), some (.inr π) => some (.inr (.cons t π)) | _, _ => none
termination_by n
decreasing_by
  all_goals first
    | omega
    | exact Nat.lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
    | exact Nat.lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

private theorem decodeSum_encode :
    (∀ t : IOTerm0, decodeSum (encodeTerm t) = some (.inl t)) ∧
    (∀ π : IOStack0, decodeSum (encodeStack π) = some (.inr π)) := by
  have hvar (i : ℕ) : decodeSum (encodeTerm (.var i)) = some (.inl (.var i)) := by
    change decodeSum (5 * i + 6) = _; rw [decodeSum.eq_def]
    simp [show (5 * i) / 5 = i by omega, show (5 * i) % 5 = 0 by omega]
  have hlam {t : IOTerm0} (ih : decodeSum (encodeTerm t) = some (.inl t)) :
      decodeSum (encodeTerm (.lam t)) = some (.inl (.lam t)) := by
    change decodeSum ((5 * encodeTerm t + 1) + 6) = _; rw [decodeSum.eq_def]
    simp [show (5 * encodeTerm t + 1) / 5 = encodeTerm t by omega,
      show (5 * encodeTerm t + 1) % 5 = 1 by omega, ih]
  have happ {t₁ t₂ : IOTerm0} (ih₁ : decodeSum (encodeTerm t₁) = some (.inl t₁))
      (ih₂ : decodeSum (encodeTerm t₂) = some (.inl t₂)) :
      decodeSum (encodeTerm (.app t₁ t₂)) = some (.inl (.app t₁ t₂)) := by
    change decodeSum ((5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 3) + 6) = _
    rw [decodeSum.eq_def]
    simp [show (5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 3) / 5 =
        Nat.pair (encodeTerm t₁) (encodeTerm t₂) by omega,
      show (5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 3) % 5 = 3 by omega, ih₁, ih₂]
  have hcc : decodeSum (encodeTerm .cc) = some (.inl .cc) := by
    rw [encodeTerm, decodeSum.eq_def]
  have hk {π : IOStack0} (ih : decodeSum (encodeStack π) = some (.inr π)) :
      decodeSum (encodeTerm (.k π)) = some (.inl (.k π)) := by
    change decodeSum ((5 * encodeStack π + 2) + 6) = _; rw [decodeSum.eq_def]
    simp [show (5 * encodeStack π + 2) / 5 = encodeStack π by omega,
      show (5 * encodeStack π + 2) % 5 = 2 by omega, ih]
  have hconst (c : IOConst) : decodeSum (encodeTerm (.const c)) = some (.inl (.const c)) := by
    cases c <;> rw [encodeTerm, decodeSum.eq_def]
  have hnil (u : Unit) : decodeSum (encodeStack (.nil u)) = some (.inr (.nil u)) := by
    rw [encodeStack, decodeSum.eq_def]
  have hcons {t : IOTerm0} {π : IOStack0} (iht : decodeSum (encodeTerm t) = some (.inl t))
      (ihπ : decodeSum (encodeStack π) = some (.inr π)) :
      decodeSum (encodeStack (.cons t π)) = some (.inr (.cons t π)) := by
    change decodeSum ((5 * Nat.pair (encodeTerm t) (encodeStack π) + 4) + 6) = _
    rw [decodeSum.eq_def]
    simp [show (5 * Nat.pair (encodeTerm t) (encodeStack π) + 4) / 5 =
        Nat.pair (encodeTerm t) (encodeStack π) by omega,
      show (5 * Nat.pair (encodeTerm t) (encodeStack π) + 4) % 5 = 4 by omega, iht, ihπ]
  exact ⟨fun t ↦ @RawTerm.rec Unit IOConst (fun t ↦ decodeSum (encodeTerm t) = some (.inl t))
      (fun π ↦ decodeSum (encodeStack π) = some (.inr π))
      hvar (fun _ ↦ hlam) (fun _ _ ↦ happ) hcc (fun _ ↦ hk) hconst hnil (fun _ _ ↦ hcons) t,
    fun π ↦ @RawStack.rec Unit IOConst (fun t ↦ decodeSum (encodeTerm t) = some (.inl t))
      (fun π ↦ decodeSum (encodeStack π) = some (.inr π))
      hvar (fun _ ↦ hlam) (fun _ _ ↦ happ) hcc (fun _ ↦ hk) hconst hnil (fun _ _ ↦ hcons) π⟩

private theorem encodeSum_of_decodeSum {n : ℕ} {x : IOTerm0 ⊕ IOStack0}
    (h : decodeSum n = some x) : Sum.elim encodeTerm encodeStack x = n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | m
    · rw [decodeSum.eq_def] at h; cases h; rfl
    · rw [decodeSum.eq_def] at h; cases h; rfl
    · rw [decodeSum.eq_def] at h; cases h; rfl
    · rw [decodeSum.eq_def] at h; cases h; rfl
    · rw [decodeSum.eq_def] at h; cases h; rfl
    · rw [decodeSum.eq_def] at h; cases h; rfl
    · have hq : m / 5 < m + 6 := by omega
      have hq1 : (m / 5).unpair.1 < m + 6 := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq
      have hq2 : (m / 5).unpair.2 < m + 6 := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq
      have hdiv : 5 * (m / 5) + m % 5 = m := Nat.div_add_mod m 5
      have hmod : m % 5 < 5 := Nat.mod_lt m (by decide)
      rw [decodeSum.eq_def] at h
      rcases hm0 : m % 5 with _ | _ | _ | _ | r
      · simp only [hm0] at h; cases h; simp [encodeTerm]; omega
      · simp only [hm0] at h
        rcases hd : decodeSum (m / 5) with - | ⟨t | π⟩ <;> (simp only [hd] at h; cases h)
        have ht := ih _ hq hd; simp only [Sum.elim_inl, encodeTerm] at ht ⊢; omega
      · simp only [hm0] at h
        rcases hd : decodeSum (m / 5) with - | ⟨t | π⟩ <;> (simp only [hd] at h; cases h)
        have hπ := ih _ hq hd
        simp only [Sum.elim_inl, Sum.elim_inr, encodeTerm] at hπ ⊢; omega
      · simp only [hm0] at h
        rcases hd1 : decodeSum (m / 5).unpair.1 with - | ⟨t₁ | π₁⟩ <;>
          rcases hd2 : decodeSum (m / 5).unpair.2 with - | ⟨t₂ | π₂⟩ <;>
          (simp only [hd1, hd2] at h; cases h)
        have ht₁ := ih _ hq1 hd1; have ht₂ := ih _ hq2 hd2
        simp only [Sum.elim_inl, encodeTerm] at ht₁ ht₂ ⊢
        rw [ht₁, ht₂, Nat.pair_unpair]; omega
      · have hr : r = 0 := by omega
        subst hr; simp only [hm0] at h
        rcases hd1 : decodeSum (m / 5).unpair.1 with - | ⟨t | π₁⟩ <;>
          rcases hd2 : decodeSum (m / 5).unpair.2 with - | ⟨t₂ | π⟩ <;>
          (simp only [hd1, hd2] at h; cases h)
        have ht := ih _ hq1 hd1; have hπ := ih _ hq2 hd2
        simp only [Sum.elim_inl, Sum.elim_inr, encodeStack] at ht hπ ⊢
        rw [ht, hπ, Nat.pair_unpair]; omega

private def tagOfCode : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1
  | m + 6 =>
    match m % 5 with
    | 0 => 1
    | 1 => if tagOfCode (m / 5) = 1 then 1 else 0
    | 2 => if tagOfCode (m / 5) = 2 then 1 else 0
    | 3 =>
      if tagOfCode (m / 5).unpair.1 = 1 ∧ tagOfCode (m / 5).unpair.2 = 1 then 1 else 0
    | _ =>
      if tagOfCode (m / 5).unpair.1 = 1 ∧ tagOfCode (m / 5).unpair.2 = 2 then 2 else 0
termination_by n => n
decreasing_by
  all_goals first
    | omega
    | exact Nat.lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
    | exact Nat.lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

private theorem tagOfCode_eq (n : ℕ) :
    tagOfCode n =
      match decodeSum n with | none => 0 | some (.inl _) => 1 | some (.inr _) => 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | m
    · rw [tagOfCode.eq_def, decodeSum.eq_def]
    · rw [tagOfCode.eq_def, decodeSum.eq_def]
    · rw [tagOfCode.eq_def, decodeSum.eq_def]
    · rw [tagOfCode.eq_def, decodeSum.eq_def]
    · rw [tagOfCode.eq_def, decodeSum.eq_def]
    · rw [tagOfCode.eq_def, decodeSum.eq_def]
    · have hq : m / 5 < m + 6 := by omega
      have hq1 : (m / 5).unpair.1 < m + 6 := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq
      have hq2 : (m / 5).unpair.2 < m + 6 := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq
      have hmod : m % 5 < 5 := Nat.mod_lt m (by decide)
      conv_lhs => rw [tagOfCode.eq_def]
      conv_rhs => rw [decodeSum.eq_def]
      rcases hm0 : m % 5 with _ | _ | _ | _ | r
      · simp [hm0]
      · simp only [hm0, ih _ hq]; rcases decodeSum (m / 5) with - | ⟨t | π⟩ <;> simp
      · simp only [hm0, ih _ hq]; rcases decodeSum (m / 5) with - | ⟨t | π⟩ <;> simp
      · simp only [hm0, ih _ hq1, ih _ hq2]
        rcases decodeSum (m / 5).unpair.1 with - | ⟨t₁ | π₁⟩ <;>
          rcases decodeSum (m / 5).unpair.2 with - | ⟨t₂ | π₂⟩ <;> simp
      · have hr : r = 0 := by omega
        subst hr; simp only [hm0, ih _ hq1, ih _ hq2]
        rcases decodeSum (m / 5).unpair.1 with - | ⟨t₁ | π₁⟩ <;>
          rcases decodeSum (m / 5).unpair.2 with - | ⟨t₂ | π₂⟩ <;> simp

private theorem primrec_tagOfCode : Primrec tagOfCode := by
  let qf : List ℕ → ℕ := fun L ↦ (L.length - 6) / 5
  let rf : List ℕ → ℕ := fun L ↦ (L.length - 6) % 5
  let t0 : List ℕ → ℕ := fun L ↦ (L[qf L]?).getD 0
  let t1 : List ℕ → ℕ := fun L ↦ (L[(qf L).unpair.1]?).getD 0
  let t2 : List ℕ → ℕ := fun L ↦ (L[(qf L).unpair.2]?).getD 0
  have hlen : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hq : Primrec qf := Primrec.nat_div.comp (Primrec.nat_sub.comp hlen (Primrec.const 6))
    (Primrec.const 5)
  have hr : Primrec rf := Primrec.nat_mod.comp (Primrec.nat_sub.comp hlen (Primrec.const 6))
    (Primrec.const 5)
  have ht0 : Primrec t0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hq) (Primrec.const 0)
  have ht1 : Primrec t1 := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq)))
    (Primrec.const 0)
  have ht2 : Primrec t2 := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq)))
    (Primrec.const 0)
  let body : List ℕ → ℕ := fun L ↦
    if L.length = 0 then 1 else if L.length = 1 then 2 else if L.length ≤ 5 then 1
    else if rf L = 0 then 1
    else if rf L = 1 then if t0 L = 1 then 1 else 0
    else if rf L = 2 then if t0 L = 2 then 1 else 0
    else if rf L = 3 then if t1 L = 1 ∧ t2 L = 1 then 1 else 0
    else if t1 L = 1 ∧ t2 L = 2 then 2 else 0
  have hbody : Primrec body :=
    Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const 1) <|
    Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const 2) <|
    Primrec.ite (Primrec.nat_le.comp hlen (Primrec.const 5)) (Primrec.const 1) <|
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const 1) <|
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp ht0 (Primrec.const 1)) (Primrec.const 1) (Primrec.const 0)) <|
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
      (Primrec.ite (Primrec.eq.comp ht0 (Primrec.const 2)) (Primrec.const 1) (Primrec.const 0)) <|
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 3))
      (Primrec.ite
        ((Primrec.eq.comp ht1 (Primrec.const 1)).and (Primrec.eq.comp ht2 (Primrec.const 1)))
        (Primrec.const 1) (Primrec.const 0)) <|
      Primrec.ite
        ((Primrec.eq.comp ht1 (Primrec.const 1)).and (Primrec.eq.comp ht2 (Primrec.const 2)))
        (Primrec.const 2) (Primrec.const 0)
  let g : Unit → List ℕ → Option ℕ := fun _ L ↦ some (body L)
  have hg : Primrec₂ g := (Primrec.option_some.comp hbody).comp Primrec.snd
  have H : ∀ (_ : Unit) (n : ℕ), g () ((List.range n).map tagOfCode) = some (tagOfCode n) := by
    intro _ n; dsimp [g]; congr 1
    rcases n with _ | _ | _ | _ | _ | _ | m
    · rw [tagOfCode.eq_def]; simp [body]
    · rw [tagOfCode.eq_def]; simp [body]
    · rw [tagOfCode.eq_def]; simp [body]
    · rw [tagOfCode.eq_def]; simp [body]
    · rw [tagOfCode.eq_def]; simp [body]
    · rw [tagOfCode.eq_def]; simp [body]
    · have hq_lt : m / 5 < m + 6 := by omega
      have hq1_lt : (m / 5).unpair.1 < m + 6 := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq_lt
      have hq2_lt : (m / 5).unpair.2 < m + 6 := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq_lt
      have ht0_eq : t0 ((List.range (m + 6)).map tagOfCode) = tagOfCode (m / 5) := by
        simp [t0, qf, hq_lt]
      have ht1_eq : t1 ((List.range (m + 6)).map tagOfCode) = tagOfCode (m / 5).unpair.1 := by
        simp [t1, qf, hq1_lt]
      have ht2_eq : t2 ((List.range (m + 6)).map tagOfCode) = tagOfCode (m / 5).unpair.2 := by
        simp [t2, qf, hq2_lt]
      have hmod : m % 5 < 5 := Nat.mod_lt m (by decide)
      dsimp only [body]
      simp only [List.length_map, List.length_range, ↓reduceIte,
        show m + 6 ≠ 0 by omega, show m + 6 ≠ 1 by omega, show ¬ m + 6 ≤ 5 by omega, rf,
        show m + 6 - 6 = m by omega, ht0_eq, ht1_eq, ht2_eq]
      conv_rhs => rw [tagOfCode.eq_def]
      rcases hm0 : m % 5 with _ | _ | _ | _ | r
      · simp [hm0]
      · simp [hm0]
      · simp [hm0]
      · simp [hm0]
      · have hr0 : r = 0 := by omega
        subst hr0; simp [hm0]
  exact (Primrec.nat_strong_rec (fun _ n ↦ tagOfCode n) hg H).comp (Primrec.const ()) Primrec.id

private def decodeTerm (n : ℕ) : Option IOTerm0 :=
  (decodeSum n).bind fun | .inl t => some t | .inr _ => none

private def decodeStack (n : ℕ) : Option IOStack0 :=
  (decodeSum n).bind fun | .inl _ => none | .inr π => some π

private local instance instPrimcodableIOTerm : Primcodable IOTerm0 where
  encode := encodeTerm
  decode := decodeTerm
  encodek t := by simp [decodeTerm, decodeSum_encode.1]
  prim := by
    refine Primrec.nat_iff.1 ((Primrec.ite (Primrec.eq.comp primrec_tagOfCode (Primrec.const 1))
      (Primrec.succ.comp Primrec.id) (Primrec.const 0)).of_eq fun n ↦ ?_)
    have htag := tagOfCode_eq n
    rcases hd : decodeSum n with - | ⟨t | π⟩
    · simp [hd] at htag; simp [decodeTerm, hd, htag]
    · have henc := encodeSum_of_decodeSum hd
      simp only [hd] at htag; simp only [Sum.elim_inl] at henc
      simp [decodeTerm, hd, htag, henc]
    · simp [hd] at htag; simp [decodeTerm, hd, htag]

private local instance instPrimcodableIOStack : Primcodable IOStack0 where
  encode := encodeStack
  decode := decodeStack
  encodek π := by simp [decodeStack, decodeSum_encode.2]
  prim := by
    refine Primrec.nat_iff.1 ((Primrec.ite (Primrec.eq.comp primrec_tagOfCode (Primrec.const 2))
      (Primrec.succ.comp Primrec.id) (Primrec.const 0)).of_eq fun n ↦ ?_)
    have htag := tagOfCode_eq n
    rcases hd : decodeSum n with - | ⟨t | π⟩
    · simp [hd] at htag; simp [decodeStack, hd, htag]
    · simp [hd] at htag; simp [decodeStack, hd, htag]
    · have henc := encodeSum_of_decodeSum hd
      simp only [hd] at htag; simp only [Sum.elim_inr] at henc
      simp [decodeStack, hd, htag, henc]

private theorem encode_ioConst_eq (c : IOConst) : Encodable.encode c = encodeIOConst c := rfl
private theorem encode_ioTerm_eq (t : IOTerm0) : Encodable.encode t = encodeTerm t := rfl
private theorem encode_ioStack_eq (π : IOStack0) : Encodable.encode π = encodeStack π := rfl

private theorem primrec_var : Primrec (RawTerm.var : ℕ → IOTerm0) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)
      (Primrec.const 6)).of_eq fun _ ↦ rfl

private theorem primrec_lam : Primrec (RawTerm.lam : IOTerm0 → IOTerm0) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode)
      (Primrec.const 7)).of_eq fun _ ↦ rfl

private theorem primrec_app : Primrec₂ (RawTerm.app : IOTerm0 → IOTerm0 → IOTerm0) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 9)).of_eq fun ⟨_, _⟩ ↦ rfl

private theorem primrec_k : Primrec (RawTerm.k : IOStack0 → IOTerm0) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode)
      (Primrec.const 8)).of_eq fun _ ↦ rfl

private theorem primrec_const : Primrec (RawTerm.const : IOConst → IOTerm0) :=
  Primrec.encode_iff.1 <|
    (Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0)) (Primrec.const 2)
      (Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 1)) (Primrec.const 3)
        (Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 2)) (Primrec.const 4)
          (Primrec.const 5)))).of_eq fun c ↦ by cases c <;> rfl

private theorem primrec_cons : Primrec₂ (RawStack.cons : IOTerm0 → IOStack0 → IOStack0) :=
  Primrec.encode_iff.1 <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 10)).of_eq fun ⟨_, _⟩ ↦ rfl

private theorem primrec_ioConst_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fc : α → IOConst} (hfc : Primrec fc)
    {fr fw0 fw1 fs : α → σ}
    (hfr : Primrec fr) (hfw0 : Primrec fw0) (hfw1 : Primrec fw1) (hfs : Primrec fs) :
    Primrec fun a ↦ match fc a with
      | .read => fr a | .writeZero => fw0 a | .writeOne => fw1 a | .stop => fs a := by
  let enc : α → ℕ := fun a ↦ Encodable.encode (fc a)
  have henc : Primrec enc := Primrec.encode.comp hfc
  refine (Primrec.ite (Primrec.eq.comp henc (Primrec.const 0)) hfr
    (Primrec.ite (Primrec.eq.comp henc (Primrec.const 1)) hfw0
      (Primrec.ite (Primrec.eq.comp henc (Primrec.const 2)) hfw1 hfs))).of_eq fun a ↦ ?_
  cases h : fc a <;> simp [enc, h, encode_ioConst_eq, encodeIOConst]

private theorem primrec_ioStack_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fπ : α → IOStack0} (hfπ : Primrec fπ)
    {fnil : α → σ} (hfnil : Primrec fnil)
    {fcons : α → IOTerm0 × IOStack0 → σ} (hfcons : Primrec₂ fcons) :
    Primrec fun a ↦ match fπ a with | .nil _ => fnil a | .cons t ρ => fcons a (t, ρ) := by
  let enc : α → ℕ := fun a ↦ Encodable.encode (fπ a)
  let q : α → ℕ := fun a ↦ (enc a - 6) / 5
  have henc : Primrec enc := Primrec.encode.comp hfπ
  have hq : Primrec q :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp henc (Primrec.const 6)) (Primrec.const 5)
  have hopt : Primrec fun a ↦
      ((Encodable.decode (q a).unpair.1 : Option IOTerm0).bind fun t ↦
        (Encodable.decode (q a).unpair.2 : Option IOStack0).map fun ρ ↦
          fcons a (t, ρ)).getD (fnil a) := by
    have hd1 : Primrec fun a ↦ (Encodable.decode (q a).unpair.1 : Option IOTerm0) :=
      Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp hq))
    have hd2 : Primrec₂ fun (p : α × IOTerm0) (ρ : IOStack0) ↦ fcons p.1 (p.2, ρ) :=
      hfcons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have hmap : Primrec₂ fun (a : α) (t : IOTerm0) ↦
        (Encodable.decode (q a).unpair.2 : Option IOStack0).map fun ρ ↦ fcons a (t, ρ) :=
      Primrec.option_map
        (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp (hq.comp Primrec.fst)))) hd2
    exact Primrec.option_getD.comp (Primrec.option_bind hd1 hmap) hfnil
  refine (Primrec.ite (Primrec.eq.comp henc (Primrec.const 1)) hfnil hopt).of_eq fun a ↦ ?_
  cases h : fπ a with
  | nil _ => simp [enc, h, encode_ioStack_eq, encodeStack]
  | cons t ρ =>
    have heq : enc a = 5 * Nat.pair (encodeTerm t) (encodeStack ρ) + 10 := by
      simp [enc, h, encode_ioStack_eq, encodeStack]
    have hne : enc a ≠ 1 := by omega
    have hq_eq : q a = Nat.pair (encodeTerm t) (encodeStack ρ) := by dsimp [q]; rw [heq]; omega
    simp only [hne, ↓reduceIte, hq_eq, Nat.unpair_pair]
    change ((Encodable.decode (Encodable.encode t) : Option IOTerm0).bind fun t' ↦
      (Encodable.decode (Encodable.encode ρ) : Option IOStack0).map fun ρ' ↦
        fcons a (t', ρ')).getD (fnil a) = fcons a (t, ρ)
    simp [Encodable.encodek]

private theorem primrec_ioTerm_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {ft : α → IOTerm0} (hft : Primrec ft)
    {fvar : α → ℕ → σ} (hfvar : Primrec₂ fvar)
    {flam : α → IOTerm0 → σ} (hflam : Primrec₂ flam)
    {fapp : α → IOTerm0 × IOTerm0 → σ} (hfapp : Primrec₂ fapp)
    {fcc : α → σ} (hfcc : Primrec fcc)
    {fk : α → IOStack0 → σ} (hfk : Primrec₂ fk)
    {fconst : α → IOConst → σ} (hfconst : Primrec₂ fconst) :
    Primrec fun a ↦ match ft a with
      | .var i => fvar a i | .lam body => flam a body | .app t₁ t₂ => fapp a (t₁, t₂)
      | .cc => fcc a | .k π => fk a π | .const c => fconst a c := by
  let enc : α → ℕ := fun a ↦ Encodable.encode (ft a)
  let q : α → ℕ := fun a ↦ (enc a - 6) / 5
  let r : α → ℕ := fun a ↦ (enc a - 6) % 5
  have henc : Primrec enc := Primrec.encode.comp hft
  have hq : Primrec q :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp henc (Primrec.const 6)) (Primrec.const 5)
  have hr : Primrec r :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp henc (Primrec.const 6)) (Primrec.const 5)
  have h_lam : Primrec fun a ↦
      ((Encodable.decode (q a) : Option IOTerm0).map (flam a)).getD (fcc a) :=
    Primrec.option_getD.comp (Primrec.option_map (Primrec.decode.comp hq) hflam) hfcc
  have h_k : Primrec fun a ↦
      ((Encodable.decode (q a) : Option IOStack0).map (fk a)).getD (fcc a) :=
    Primrec.option_getD.comp (Primrec.option_map (Primrec.decode.comp hq) hfk) hfcc
  have h_app : Primrec fun a ↦
      ((Encodable.decode (q a).unpair.1 : Option IOTerm0).bind fun t₁ ↦
        (Encodable.decode (q a).unpair.2 : Option IOTerm0).map fun t₂ ↦
          fapp a (t₁, t₂)).getD (fcc a) := by
    have hd1 : Primrec fun a ↦ (Encodable.decode (q a).unpair.1 : Option IOTerm0) :=
      Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp hq))
    have hd2 : Primrec₂ fun (p : α × IOTerm0) (t₂ : IOTerm0) ↦ fapp p.1 (p.2, t₂) :=
      hfapp.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have hmap : Primrec₂ fun (a : α) (t₁ : IOTerm0) ↦
        (Encodable.decode (q a).unpair.2 : Option IOTerm0).map fun t₂ ↦ fapp a (t₁, t₂) :=
      Primrec.option_map
        (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp (hq.comp Primrec.fst)))) hd2
    exact Primrec.option_getD.comp (Primrec.option_bind hd1 hmap) hfcc
  have hprim : Primrec fun a ↦
      if enc a = 0 then fcc a
      else if enc a = 2 then fconst a .read else if enc a = 3 then fconst a .writeZero
      else if enc a = 4 then fconst a .writeOne else if enc a = 5 then fconst a .stop
      else if r a = 0 then fvar a (q a)
      else if r a = 1 then ((Encodable.decode (q a) : Option IOTerm0).map (flam a)).getD (fcc a)
      else if r a = 2 then ((Encodable.decode (q a) : Option IOStack0).map (fk a)).getD (fcc a)
      else ((Encodable.decode (q a).unpair.1 : Option IOTerm0).bind fun t₁ ↦
        (Encodable.decode (q a).unpair.2 : Option IOTerm0).map fun t₂ ↦
          fapp a (t₁, t₂)).getD (fcc a) :=
    Primrec.ite (Primrec.eq.comp henc (Primrec.const 0)) hfcc <|
      Primrec.ite (Primrec.eq.comp henc (Primrec.const 2))
        (hfconst.comp Primrec.id (Primrec.const IOConst.read)) <|
      Primrec.ite (Primrec.eq.comp henc (Primrec.const 3))
        (hfconst.comp Primrec.id (Primrec.const IOConst.writeZero)) <|
      Primrec.ite (Primrec.eq.comp henc (Primrec.const 4))
        (hfconst.comp Primrec.id (Primrec.const IOConst.writeOne)) <|
      Primrec.ite (Primrec.eq.comp henc (Primrec.const 5))
        (hfconst.comp Primrec.id (Primrec.const IOConst.stop)) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (hfvar.comp Primrec.id hq) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) h_lam <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) h_k h_app
  refine hprim.of_eq fun a ↦ ?_
  cases h : ft a with
  | cc => simp [enc, h, encode_ioTerm_eq, encodeTerm]
  | const c => cases c <;> simp [enc, h, encode_ioTerm_eq, encodeTerm]
  | var i =>
    have heq : enc a = 5 * i + 6 := by simp [enc, h, encode_ioTerm_eq, encodeTerm]
    simp [heq, q, r]
  | lam body =>
    have heq : enc a = 5 * encodeTerm body + 7 := by simp [enc, h, encode_ioTerm_eq, encodeTerm]
    have hq_eq : q a = encodeTerm body := by dsimp [q]; omega
    have hr_eq : r a = 1 := by dsimp [r]; omega
    simp only [heq, show 5 * encodeTerm body + 7 ≠ 0 by omega,
      show 5 * encodeTerm body + 7 ≠ 2 by omega, show 5 * encodeTerm body + 7 ≠ 3 by omega,
      show 5 * encodeTerm body + 7 ≠ 4 by omega, show 5 * encodeTerm body + 7 ≠ 5 by omega,
      hr_eq, ↓reduceIte, hq_eq]
    change ((Encodable.decode (Encodable.encode body) : Option IOTerm0).map (flam a)).getD
      (fcc a) = flam a body
    simp [Encodable.encodek]
  | k π =>
    have heq : enc a = 5 * encodeStack π + 8 := by simp [enc, h, encode_ioTerm_eq, encodeTerm]
    have hq_eq : q a = encodeStack π := by dsimp [q]; omega
    have hr_eq : r a = 2 := by dsimp [r]; omega
    simp only [heq, show 5 * encodeStack π + 8 ≠ 0 by omega,
      show 5 * encodeStack π + 8 ≠ 2 by omega, show 5 * encodeStack π + 8 ≠ 3 by omega,
      show 5 * encodeStack π + 8 ≠ 4 by omega, show 5 * encodeStack π + 8 ≠ 5 by omega,
      hr_eq, ↓reduceIte, hq_eq]
    change ((Encodable.decode (Encodable.encode π) : Option IOStack0).map (fk a)).getD (fcc a) =
      fk a π
    simp [Encodable.encodek]
  | app t₁ t₂ =>
    have heq : enc a = 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 9 := by
      simp [enc, h, encode_ioTerm_eq, encodeTerm]
    have hq_eq : q a = Nat.pair (encodeTerm t₁) (encodeTerm t₂) := by dsimp [q]; omega
    have hr_eq : r a = 3 := by dsimp [r]; omega
    simp only [heq, show 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 9 ≠ 0 by omega,
      show 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 9 ≠ 2 by omega,
      show 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 9 ≠ 3 by omega,
      show 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 9 ≠ 4 by omega,
      show 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 9 ≠ 5 by omega,
      hr_eq, ↓reduceIte, hq_eq, Nat.unpair_pair]
    change ((Encodable.decode (Encodable.encode t₁) : Option IOTerm0).bind fun r₁ ↦
      (Encodable.decode (Encodable.encode t₂) : Option IOTerm0).map fun r₂ ↦
        fapp a (r₁, r₂)).getD (fcc a) = fapp a (t₁, t₂)
    simp [Encodable.encodek]

/-- Substitution of a closed term `u` into `t` at de Bruijn index `m` (avoiding shifting `u`). -/
private def substClosed (t : IOTerm0) (m : ℕ) (u : IOTerm0) : IOTerm0 :=
  match t with
  | .var i => if i < m then .var i else if i = m then u else .var (i - 1)
  | .lam body => .lam (substClosed body (m + 1) u)
  | .app t₁ t₂ => .app (substClosed t₁ m u) (substClosed t₂ m u)
  | .cc => .cc | .k π => .k π | .const c => .const c

private theorem substClosed_eq_subst {t u : IOTerm0} (hu : u.ClosedAt 0 = true) :
    ∀ m : ℕ, substClosed t m u = t.subst m u :=
  @RawTerm.rec Unit IOConst
    (fun t ↦ ∀ m : ℕ, substClosed t m u = t.subst m u) (fun _ ↦ True)
    (fun i m ↦ by simp [substClosed, RawTerm.shift_closed 0 m hu])
    (fun _ ih m ↦ by simp [substClosed, ih (m + 1)])
    (fun _ _ ih₁ ih₂ m ↦ by simp [substClosed, ih₁ m, ih₂ m])
    (fun _ ↦ by simp [substClosed]) (fun _ _ _ ↦ by simp [substClosed])
    (fun _ _ ↦ by simp [substClosed]) (fun _ ↦ trivial) (fun _ _ _ _ ↦ trivial) t

private theorem primrec_substClosed :
    Primrec fun p : IOTerm0 × ℕ × IOTerm0 ↦ substClosed p.1 p.2.1 p.2.2 := by
  let children : IOTerm0 → (IOTerm0 × ℕ) → List (IOTerm0 × ℕ) := fun _ p ↦
    match p.1 with
    | .lam body => [(body, p.2 + 1)]
    | .app t₁ t₂ => [(t₁, p.2), (t₂, p.2)]
    | _ => []
  have hchildren : Primrec₂ children := by
    let cLam : IOTerm0 × (IOTerm0 × ℕ) → IOTerm0 → List (IOTerm0 × ℕ) :=
      fun a body ↦ [(body, a.2.2 + 1)]
    let cApp : IOTerm0 × (IOTerm0 × ℕ) → IOTerm0 × IOTerm0 → List (IOTerm0 × ℕ) :=
      fun a ts ↦ [(ts.1, a.2.2), (ts.2, a.2.2)]
    have hcLam : Primrec₂ cLam :=
      Primrec.list_cons.comp
        (Primrec.pair Primrec.snd
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.const [])
    have hcApp : Primrec₂ cApp :=
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.snd.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.const []))
    refine (primrec_ioTerm_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const []).to₂ hcLam
      hcApp (Primrec.const []) (Primrec.const []).to₂ (Primrec.const []).to₂).of_eq ?_
    rintro ⟨_, ⟨t, _⟩⟩; cases t <;> rfl
  let step : IOTerm0 → (IOTerm0 × ℕ) × List IOTerm0 → Option IOTerm0 := fun u p ↦
    match p.1.1 with
    | .var i => some (if i < p.1.2 then .var i else if i = p.1.2 then u else .var (i - 1))
    | .lam _ => p.2[0]?.map .lam
    | .app _ _ => p.2[0]?.bind fun r₁ ↦ p.2[1]?.map fun r₂ ↦ .app r₁ r₂
    | .cc => some .cc | .k π => some (.k π) | .const c => some (.const c)
  have hstep : Primrec₂ step := by
    let sVar : IOTerm0 × (IOTerm0 × ℕ) × List IOTerm0 → ℕ → Option IOTerm0 := fun a i ↦
      some (if i < a.2.1.2 then .var i else if i = a.2.1.2 then a.1 else .var (i - 1))
    let sLam : IOTerm0 × (IOTerm0 × ℕ) × List IOTerm0 → IOTerm0 → Option IOTerm0 := fun a _ ↦
      a.2.2[0]?.map .lam
    let sApp : IOTerm0 × (IOTerm0 × ℕ) × List IOTerm0 → IOTerm0 × IOTerm0 → Option IOTerm0 :=
      fun a _ ↦ a.2.2[0]?.bind fun r₁ ↦ a.2.2[1]?.map fun r₂ ↦ .app r₁ r₂
    have hsVar : Primrec₂ sVar :=
      Primrec.option_some.comp <|
        Primrec.ite
          (Primrec.nat_lt.comp Primrec.snd
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (primrec_var.comp Primrec.snd)
          (Primrec.ite
            (Primrec.eq.comp Primrec.snd
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.fst.comp Primrec.fst)
            (primrec_var.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))))
    have hsLam : Primrec₂ sLam :=
      Primrec.option_map
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const 0))
        (primrec_lam.comp Primrec.snd).to₂
    have hsApp : Primrec₂ sApp := by
      have hg0 : Primrec fun a : IOTerm0 × (IOTerm0 × ℕ) × List IOTerm0 ↦ a.2.2[0]? :=
        Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
      have hg1 : Primrec fun a : IOTerm0 × (IOTerm0 × ℕ) × List IOTerm0 ↦ a.2.2[1]? :=
        Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
      have hmap : Primrec₂ fun (a : IOTerm0 × (IOTerm0 × ℕ) × List IOTerm0) (r₁ : IOTerm0) ↦
          a.2.2[1]?.map fun r₂ ↦ RawTerm.app r₁ r₂ :=
        Primrec.option_map (hg1.comp Primrec.fst)
          (primrec_app.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      exact (Primrec.option_bind hg0 hmap).comp Primrec.fst
    refine (primrec_ioTerm_casesOn (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      hsVar hsLam hsApp (Primrec.const (some RawTerm.cc))
      (Primrec.option_some.comp (primrec_k.comp Primrec.snd)).to₂
      (Primrec.option_some.comp (primrec_const.comp Primrec.snd)).to₂).of_eq ?_
    rintro ⟨_, ⟨t, _⟩, _⟩; cases t <;> rfl
  have hord : ∀ (u : IOTerm0) (b : IOTerm0 × ℕ), ∀ b' ∈ children u b,
      Encodable.encode b'.1 < Encodable.encode b.1 := by
    intro _ ⟨t, k⟩ ⟨t', k'⟩ hb'
    cases t with
    | lam body =>
      simp only [children, List.mem_singleton, Prod.mk.injEq] at hb'
      obtain ⟨rfl, _⟩ := hb'; simp [encode_ioTerm_eq, encodeTerm]; omega
    | app t₁ t₂ =>
      simp only [children, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb'
      rcases hb' with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have hle := Nat.left_le_pair (encodeTerm t') (encodeTerm t₂)
        simp [encode_ioTerm_eq, encodeTerm]; omega
      · have hle := Nat.right_le_pair (encodeTerm t₁) (encodeTerm t')
        simp [encode_ioTerm_eq, encodeTerm]; omega
    | var _ | cc | k _ | const _ => simp [children] at hb'
  have hm : Primrec₂ fun (_ : IOTerm0) (p : IOTerm0 × ℕ) ↦ Encodable.encode p.1 :=
    Primrec.encode.comp (Primrec.fst.comp Primrec.snd)
  have hrec_fn : Primrec₂ fun u (p : IOTerm0 × ℕ) ↦ substClosed p.1 p.2 u :=
    Primrec.nat_omega_rec (fun u p ↦ substClosed p.1 p.2 u) hm hchildren hstep hord
      (fun u ⟨t, k⟩ ↦ by cases t <;> rfl)
  exact hrec_fn.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))

private abbrev RawIOExecCtx := Option (IOTerm0 × IOStack0) × List Bool × List Bool

private def toRawProc : IOProc → Option (IOTerm0 × IOStack0)
  | .top => none | .pair t π => some (t.1, π.1)

private def toRaw (c : IOExecCtx) : RawIOExecCtx := (toRawProc c.1, c.2.1, c.2.2)

private def nextRawExec : RawIOExecCtx → Option RawIOExecCtx
  | (none, _, _) => none
  | (some (t, π), ι, o) =>
    match t with
    | .var _ => none
    | .app t₁ t₂ => some (some (t₁, .cons t₂ π), ι, o)
    | .lam body =>
      match π with | .nil _ => none | .cons u ρ => some (some (substClosed body 0 u, ρ), ι, o)
    | .cc =>
      match π with | .nil _ => none | .cons u ρ => some (some (u, .cons (.k ρ) ρ), ι, o)
    | .k σ =>
      match π with | .nil _ => none | .cons u _ => some (some (u, σ), ι, o)
    | .const .read =>
      match π with
      | .cons t₀ (.cons u₀ (.cons v₀ ρ)) =>
        match ι with
        | [] => some (some (v₀, ρ), [], o)
        | false :: ι' => some (some (t₀, ρ), ι', o)
        | true :: ι' => some (some (u₀, ρ), ι', o)
      | _ => none
    | .const .writeZero =>
      match π with | .nil _ => none | .cons t₀ ρ => some (some (t₀, ρ), ι, false :: o)
    | .const .writeOne =>
      match π with | .nil _ => none | .cons t₀ ρ => some (some (t₀, ρ), ι, true :: o)
    | .const .stop => some (none, ι, o)

private theorem nextRawExec_toRaw (c : IOExecCtx) :
    nextRawExec (toRaw c) = (nextExecCtx c).map toRaw := by
  rcases c with ⟨p, ι, o⟩
  cases p with
  | top => rfl
  | pair t π =>
    rcases t with ⟨tval, ht⟩; rcases π with ⟨πval, hπ⟩
    cases tval with
    | var _ => simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
    | app _ _ => simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
    | lam _ =>
      cases πval with
      | nil _ => simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
      | cons u _ =>
        have hu := (closed_cons_elim hπ).1
        simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux, substClosed_eq_subst hu 0]
    | cc => cases πval <;> simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
    | k _ => cases πval <;> simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
    | const c₀ =>
      cases c₀ with
      | read =>
        rcases πval with _ | ⟨t₀, _ | ⟨u₀, _ | ⟨v₀, ρ⟩⟩⟩
        · simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
        · simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
        · simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
        · rcases ι with - | ⟨_ | _, ι'⟩ <;>
            simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
      | writeZero => cases πval <;> simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
      | writeOne => cases πval <;> simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]
      | stop => simp [toRaw, toRawProc, nextRawExec, nextExecCtx, nextPairAux]

private def runRawExec (r : RawIOExecCtx) (k : ℕ) : Option RawIOExecCtx :=
  (fun o : Option RawIOExecCtx ↦ o.bind nextRawExec)^[k] (some r)

private theorem runRawExec_toRaw (c : IOExecCtx) (k : ℕ) :
    runRawExec (toRaw c) k = (runExec c k).map toRaw := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runRawExec, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, runExec_succ]
    cases h : runExec c k with
    | none => simp
    | some c' => simp [nextRawExec_toRaw]

private def readStep (q : List Bool × List Bool × IOTerm0 × IOTerm0 × IOTerm0 × IOStack0) :
    Option RawIOExecCtx :=
  match q.1 with
  | [] => some (some (q.2.2.2.2.1, q.2.2.2.2.2), [], q.2.1)
  | false :: ι' => some (some (q.2.2.1, q.2.2.2.2.2), ι', q.2.1)
  | true :: ι' => some (some (q.2.2.2.1, q.2.2.2.2.2), ι', q.2.1)

private theorem primrec_readStep : Primrec readStep := by
  let onNil : List Bool × List Bool × IOTerm0 × IOTerm0 × IOTerm0 × IOStack0 →
      Option RawIOExecCtx := fun q ↦ some (some (q.2.2.2.2.1, q.2.2.2.2.2), [], q.2.1)
  let onCons : (List Bool × List Bool × IOTerm0 × IOTerm0 × IOTerm0 × IOStack0) →
      Bool × List Bool → Option RawIOExecCtx := fun q bι ↦
    if bι.1 = true then some (some (q.2.2.2.1, q.2.2.2.2.2), bι.2, q.2.1)
    else some (some (q.2.2.1, q.2.2.2.2.2), bι.2, q.2.1)
  have hNil : Primrec onNil :=
    Primrec.option_some.comp <| Primrec.pair
      (Primrec.option_some.comp <| Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.pair (Primrec.const []) (Primrec.fst.comp Primrec.snd))
  have hCons : Primrec₂ onCons :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.option_some.comp <| Primrec.pair
        (Primrec.option_some.comp <| Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.snd.comp Primrec.fst))))))
        (Primrec.pair (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.option_some.comp <| Primrec.pair
        (Primrec.option_some.comp <| Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.snd.comp Primrec.fst))))))
        (Primrec.pair (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  refine (Primrec.list_casesOn Primrec.fst hNil hCons).of_eq fun q ↦ ?_
  rcases q with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> rfl

private theorem primrec_nextRawExec : Primrec nextRawExec := by
  let P := (IOTerm0 × IOStack0) × List Bool × List Bool
  let fLam : P → IOTerm0 → Option RawIOExecCtx := fun a body ↦
    match a.1.2 with
    | .nil _ => none | .cons u ρ => some (some (substClosed body 0 u, ρ), a.2.1, a.2.2)
  let fApp : P → IOTerm0 × IOTerm0 → Option RawIOExecCtx := fun a ts ↦
    some (some (ts.1, .cons ts.2 a.1.2), a.2.1, a.2.2)
  let fCC : P → Option RawIOExecCtx := fun a ↦
    match a.1.2 with | .nil _ => none | .cons u ρ => some (some (u, .cons (.k ρ) ρ), a.2.1, a.2.2)
  let fK : P → IOStack0 → Option RawIOExecCtx := fun a σ ↦
    match a.1.2 with | .nil _ => none | .cons u _ => some (some (u, σ), a.2.1, a.2.2)
  let fRead : P → Option RawIOExecCtx := fun a ↦
    match a.1.2 with
    | .cons t₀ (.cons u₀ (.cons v₀ ρ)) => readStep (a.2.1, a.2.2, t₀, u₀, v₀, ρ)
    | _ => none
  let fW (b : Bool) : P → Option RawIOExecCtx := fun a ↦
    match a.1.2 with | .nil _ => none | .cons t₀ ρ => some (some (t₀, ρ), a.2.1, b :: a.2.2)
  have hfLam : Primrec₂ fLam := by
    let fc : P × IOTerm0 → IOTerm0 × IOStack0 → Option RawIOExecCtx := fun x p ↦
      some (some (substClosed x.2 0 p.1, p.2), x.1.2.1, x.1.2.2)
    have hfc : Primrec₂ fc := Primrec.option_some.comp <|
      Primrec.pair (Primrec.option_some.comp <| Primrec.pair
        (primrec_substClosed.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair (Primrec.const 0) (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    refine (primrec_ioStack_casesOn (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.const none) hfc).of_eq ?_
    rintro ⟨⟨⟨_, π'⟩, _, _⟩, _⟩; cases π' <;> rfl
  have hfApp : Primrec₂ fApp := Primrec.option_some.comp <|
    Primrec.pair (Primrec.option_some.comp <| Primrec.pair (Primrec.fst.comp Primrec.snd)
      (primrec_cons.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp Primrec.fst)
  have hfCC : Primrec fCC := by
    let fc : P → IOTerm0 × IOStack0 → Option RawIOExecCtx := fun a p ↦
      some (some (p.1, .cons (.k p.2) p.2), a.2.1, a.2.2)
    have hfc : Primrec₂ fc := Primrec.option_some.comp <|
      Primrec.pair (Primrec.option_some.comp <| Primrec.pair (Primrec.fst.comp Primrec.snd)
        (primrec_cons.comp (primrec_k.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp Primrec.fst)
    refine (primrec_ioStack_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.const none) hfc).of_eq ?_
    rintro ⟨⟨_, π'⟩, _, _⟩; cases π' <;> rfl
  have hfK : Primrec₂ fK := by
    let fc : P × IOStack0 → IOTerm0 × IOStack0 → Option RawIOExecCtx := fun x p ↦
      some (some (p.1, x.2), x.1.2.1, x.1.2.2)
    have hfc : Primrec₂ fc := Primrec.option_some.comp <|
      Primrec.pair (Primrec.option_some.comp <| Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    refine (primrec_ioStack_casesOn (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.const none) hfc).of_eq ?_
    rintro ⟨⟨⟨_, π'⟩, _, _⟩, _⟩; cases π' <;> rfl
  have hfRead : Primrec fRead := by
    let fc3 : (P × IOTerm0 × IOStack0) × IOTerm0 × IOStack0 → IOTerm0 × IOStack0 →
        Option RawIOExecCtx := fun x p ↦
      readStep (x.1.1.2.1, x.1.1.2.2, x.1.2.1, x.2.1, p.1, p.2)
    have hfc3 : Primrec₂ fc3 := primrec_readStep.comp <|
      Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
    let fc2 : P × IOTerm0 × IOStack0 → IOTerm0 × IOStack0 → Option RawIOExecCtx := fun x p ↦
      match p.2 with
      | .nil _ => none | .cons v₀ ρ => readStep (x.1.2.1, x.1.2.2, x.2.1, p.1, v₀, ρ)
    have hfc2 : Primrec₂ fc2 :=
      (primrec_ioStack_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none) hfc3).of_eq
        fun ⟨_, _, s⟩ ↦ by cases s <;> rfl
    let fc1 : P → IOTerm0 × IOStack0 → Option RawIOExecCtx := fun a p ↦
      match p.2 with
      | .cons u₀ (.cons v₀ ρ) => readStep (a.2.1, a.2.2, p.1, u₀, v₀, ρ) | _ => none
    have hfc1 : Primrec₂ fc1 :=
      (primrec_ioStack_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none) hfc2).of_eq
        fun ⟨_, _, s⟩ ↦ by rcases s with - | ⟨u₀, - | ⟨v₀, ρ⟩⟩ <;> rfl
    refine (primrec_ioStack_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.const none) hfc1).of_eq ?_
    rintro ⟨⟨_, π'⟩, _, _⟩; rcases π' with - | ⟨t₀, - | ⟨u₀, - | ⟨v₀, ρ⟩⟩⟩ <;> rfl
  have hfW (b : Bool) : Primrec (fW b) := by
    let fc : P → IOTerm0 × IOStack0 → Option RawIOExecCtx := fun a p ↦
      some (some (p.1, p.2), a.2.1, b :: a.2.2)
    have hfc : Primrec₂ fc := Primrec.option_some.comp <|
      Primrec.pair (Primrec.option_some.comp Primrec.snd)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.const b)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    refine (primrec_ioStack_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.const none) hfc).of_eq ?_
    rintro ⟨⟨_, π'⟩, _, _⟩; cases π' <;> rfl
  let fConst : P → IOConst → Option RawIOExecCtx := fun a c ↦
    match c with
    | .read => fRead a | .writeZero => fW false a | .writeOne => fW true a
    | .stop => some (none, a.2.1, a.2.2)
  have hfConst : Primrec₂ fConst :=
    primrec_ioConst_casesOn Primrec.snd (hfRead.comp Primrec.fst) ((hfW false).comp Primrec.fst)
      ((hfW true).comp Primrec.fst)
      (Primrec.option_some.comp <|
        Primrec.pair (Primrec.const none) (Primrec.snd.comp Primrec.fst))
  let onPair : P → Option RawIOExecCtx := fun a ↦
    match a.1.1 with
    | .var _ => none | .lam body => fLam a body | .app t₁ t₂ => fApp a (t₁, t₂)
    | .cc => fCC a | .k σ => fK a σ | .const c => fConst a c
  have hPair : Primrec onPair :=
    primrec_ioTerm_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const none).to₂
      hfLam hfApp hfCC hfK hfConst
  let gOpt : RawIOExecCtx → IOTerm0 × IOStack0 → Option RawIOExecCtx :=
    fun r tp ↦ onPair (tp, r.2.1, r.2.2)
  have hgOpt : Primrec₂ gOpt :=
    hPair.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))
  refine (Primrec.option_casesOn Primrec.fst (Primrec.const none) hgOpt).of_eq fun r ↦ ?_
  rcases r with ⟨_ | ⟨t, π⟩, ι, o⟩
  · rfl
  · cases t with
    | var _ | app _ _ | lam _ | cc | k _ => rfl
    | const c =>
      cases c with
      | read => rcases π with - | ⟨t₀, - | ⟨u₀, - | ⟨v₀, ρ⟩⟩⟩ <;> rfl
      | writeZero | writeOne | stop => rfl

private theorem primrec₂_runRawExec : Primrec₂ runRawExec := by
  have hstep : Primrec₂ fun (_ : RawIOExecCtx × ℕ) (o : Option RawIOExecCtx) ↦
      o.bind nextRawExec :=
    Primrec.option_bind Primrec.snd (primrec_nextRawExec.comp Primrec.snd).to₂
  exact Primrec.nat_iterate Primrec.snd (Primrec.option_some.comp Primrec.fst) hstep

/-! ## 4. Partial Evaluator `procEval` and Computability Theorems -/

/-- Bounded `k`-step search yielding the decoded output when process `p` reaches
`(.top, [], bin y)` on input `bin n` in `k` steps. -/
def stepSearch (p : IOProc) (n k : ℕ) : Option ℕ :=
  match runExec (p, bin n, []) k with
  | some (.top, [], o) => decodeBin o
  | _ => none

/-- Definitional expansion of `stepSearch`. -/
theorem stepSearch_def :
    stepSearch = fun p n k ↦
      match runExec (p, bin n, []) k with
      | some (.top, [], o) => decodeBin o
      | _ => none := by
  funext p n k; rfl

theorem stepSearch_eq_some_iff {p : IOProc} {n k y : ℕ} :
    stepSearch p n k = some y ↔ runExec (p, bin n, []) k = some (.top, [], bin y) := by
  dsimp [stepSearch]
  cases hr : runExec (p, bin n, []) k with
  | none => simp
  | some c =>
    rcases c with ⟨p', ι', o⟩
    cases p' with
    | pair t π => simp
    | top =>
      cases ι' with
      | nil => simp [decodeBin_eq_some_iff]
      | cons b ι'' => simp

private theorem computable₂_stepSearch (p : IOProc) : Computable₂ (stepSearch p) := by
  have hprim : Primrec₂ (stepSearch p) := by
    let rawSearch : ℕ → ℕ → Option ℕ := fun n k ↦
      (runRawExec (toRawProc p, bin n, []) k).bind fun r ↦
        match r.1, r.2.1 with | none, [] => decodeBin r.2.2 | _, _ => none
    have hraw : Primrec₂ rawSearch := by
      have hrun : Primrec fun nk : ℕ × ℕ ↦ runRawExec (toRawProc p, bin nk.1, []) nk.2 :=
        primrec₂_runRawExec.comp
          (Primrec.pair (Primrec.const (toRawProc p))
            (Primrec.pair (primrec_bin.comp Primrec.fst) (Primrec.const [])))
          Primrec.snd
      have hcheck : Primrec fun r : RawIOExecCtx ↦
          match r.1, r.2.1 with | none, [] => decodeBin r.2.2 | _, _ => none := by
        refine (Primrec.option_casesOn Primrec.fst
          (Primrec.list_casesOn (Primrec.fst.comp Primrec.snd)
            (primrec_decodeBin.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const (none : Option ℕ)).to₂)
          (Primrec.const (none : Option ℕ)).to₂).of_eq fun r ↦ ?_
        rcases r with ⟨_ | _, _ | _, _⟩ <;> rfl
      exact Primrec.option_bind hrun (hcheck.comp Primrec.snd).to₂
    refine hraw.of_eq fun n k ↦ ?_
    dsimp [rawSearch, stepSearch]
    have hrun := runRawExec_toRaw (p, bin n, []) k
    change (runRawExec (toRaw (p, bin n, [])) k).bind _ = _
    rw [hrun]
    cases runExec (p, bin n, []) k with
    | none => rfl
    | some c =>
      rcases c with ⟨p', ι', o⟩
      cases p' <;> cases ι' <;> rfl
  exact hprim.to_comp

end Coding

/-- Partial function `ℕ →. ℕ` simulated by running an I/O process `p` from `(p, bin n, [])`. -/
def procEval (p : IOProc) : ℕ →. ℕ :=
  fun n ↦ Nat.rfindOpt (stepSearch p n)

/-- Definitional expansion of `procEval`. -/
theorem procEval_def : procEval = fun p n ↦ Nat.rfindOpt (stepSearch p n) := by
  funext p n; rfl

@[simp] theorem procEval_apply (p : IOProc) (n : ℕ) :
    procEval p n = Nat.rfindOpt (stepSearch p n) := by rfl

/-- Characterization of the graph of `procEval p` via `IOExecStep` reachability. -/
theorem mem_procEval_iff {p : IOProc} {n y : ℕ} :
    y ∈ procEval p n ↔ Relation.ReflTransGen IOExecStep (p, bin n, []) (.top, [], bin y) := by
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hy
    exact reflTransGen_ioExecStep_iff_runExec.mpr ⟨k, stepSearch_eq_some_iff.mp hk⟩
  · intro hreach
    obtain ⟨k, hk⟩ := reflTransGen_ioExecStep_iff_runExec.mp hreach
    have hsearch : stepSearch p n k = some y := stepSearch_eq_some_iff.mpr hk
    have hdom : (procEval p n).Dom := Nat.rfindOpt_dom.mpr ⟨k, y, hsearch⟩
    set y' := (procEval p n).get hdom
    have hy' : y' ∈ procEval p n := Part.get_mem hdom
    obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec hy'
    have hreach' := reflTransGen_ioExecStep_iff_runExec.mpr ⟨k', stepSearch_eq_some_iff.mp hk'⟩
    have hio := ioExecStep_top_unique hreach hreach'
    have hy_eq : y = y' := bin_injective (Prod.mk.inj hio).2
    rwa [hy_eq]

/-- For every I/O process `p`, `procEval p` is partial recursive. -/
theorem nat_partrec_procEval (p : IOProc) : Nat.Partrec (procEval p) :=
  Partrec.nat_iff.mp (Partrec.rfindOpt (computable₂_stepSearch p))

/-- Every partial function weakly implemented by `p` extends to a partial recursive function
(namely `procEval p`). -/
theorem exists_partrec_extends_of_implements {p : IOProc} {f : ℕ →. ℕ} (h : Implements p f) :
    ∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ n y, y ∈ f n → y ∈ g n := by
  refine ⟨procEval p, nat_partrec_procEval p, fun n y hy ↦ ?_⟩
  exact mem_procEval_iff.mpr ((implements_iff p f).mp h n y hy)

/-- Every total function weakly implemented by an I/O process `p` is `Computable`. -/
theorem computable_of_implements_total {p : IOProc} {f : ℕ → ℕ}
    (h : Implements p (f : ℕ →. ℕ)) : Computable f := by
  refine Partrec.nat_iff.mpr ((nat_partrec_procEval p).of_eq_tot fun n ↦ ?_)
  exact mem_procEval_iff.mpr ((implements_iff p (f : ℕ →. ℕ)).mp h n (f n) (Part.mem_some (f n)))

/-- Any partial function strongly implemented by `p` equals `procEval p`. -/
theorem eq_procEval_of_implementsStrong {p : IOProc} {f : ℕ →. ℕ}
    (h : ImplementsStrong p f) : f = procEval p := by
  obtain ⟨hw, hdom⟩ := (implementsStrong_iff p f).mp h
  funext n
  refine Part.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · exact mem_procEval_iff.mpr ((implements_iff p f).mp hw n y hy)
  · have hreach := mem_procEval_iff.mp hy
    have hfn_dom : (f n).Dom := by
      by_contra hnot
      exact hdom n hnot [] (bin y) hreach
    obtain ⟨y', hy'⟩ := Part.dom_iff_mem.mp hfn_dom
    have hreach' := (implements_iff p f).mp hw n y' hy'
    have hio := ioExecStep_top_unique hreach hreach'
    have hy_eq : y = y' := bin_injective (Prod.mk.inj hio).2
    rwa [hy_eq]

/-- Every partial function strongly implemented by an I/O process `p` is partial recursive. -/
theorem nat_partrec_of_implementsStrong {p : IOProc} {f : ℕ →. ℕ}
    (h : ImplementsStrong p f) : Nat.Partrec f := by
  rw [eq_procEval_of_implementsStrong h]
  exact nat_partrec_procEval p

end Papers.arxiv_1504_06565
