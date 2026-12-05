module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Czarnetzki, Andreas Krebs, "Using
   Duality in Circuit Complexity", arXiv:1510.04849, https://arxiv.org/abs/1510.04849. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Papers.arxiv_1510_04849.Varieties

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic

/-!
# Constant-Size Circuit Families and the Circuit Lemma

This module formalizes Sections 2.2 and 3 of Czarnetzki and Krebs, *Using Duality in Circuit
Complexity* (`arXiv:1510.04849`).

## Main definitions

* `BoolFun`, `BoolFunFamily`, `GateOp`, `Base`, `BaseOp`: Boolean functions, families, gate bases,
  and arity-instantiated base operations (`paper_long.tex:241-249`).
* `langToBoolFunFamily` and `baseOfVariety`: Boolean function families and bases induced by a
  variety of regular languages (`paper_long.tex:488-508`).
* `WordCircuit`, `WordCircuitFamily`, `InConstSizeCircuits`, `InConstSizeLayeredCircuits`:
  constant-size and layered circuit families built on `Cslib.Circuits.Circuit`
  (`paper_long.tex:251-271, 538-540`).

## Main results

* `lem_circuitlemma_mp`: unconditional forward direction of `lem:circuitlemma` for every
  commutative variety (`paper_long.tex:538-540`).
* `lem_circuitlemma_counterexample_ab2`: counterexample to the literal converse on `Ab₂`.
* `lem_circuitlemma_iff`: sharp equivalence under `HasNonInvolution`.
-/

public section

namespace Papers.arxiv_1510_04849

open Set Cslib.Circuits FreeMonoid

section BooleanBases

/-- A `k`-ary Boolean function `{0, 1}^k → {0, 1}` (`paper_long.tex:241-243`). -/
abbrev BoolFun (k : ℕ) := (Fin k → Bool) → Bool

/-- A family `(f_i)_{i ∈ ℕ}` of `i`-ary Boolean functions (`paper_long.tex:242`). -/
abbrev BoolFunFamily := ∀ k : ℕ, BoolFun k

/-- Symmetry of a `k`-ary Boolean function (`paper_long.tex:245`). -/
def BoolFun.IsSymmetric {k : ℕ} (f : BoolFun k) : Prop :=
  ∀ (x : Fin k → Bool) (σ : Equiv.Perm (Fin k)), f (x ∘ σ) = f x

/-- Symmetry of a family of Boolean functions (`paper_long.tex:245`). -/
def BoolFunFamily.IsSymmetric (f : BoolFunFamily) : Prop :=
  ∀ k : ℕ, (f k).IsSymmetric

/-- An element of a circuit base: either a fixed `k`-ary Boolean function or a family of Boolean
functions (`paper_long.tex:247-249`). -/
inductive GateOp : Type
  /-- A fixed `k`-ary Boolean function. -/
  | fixed (k : ℕ) (f : BoolFun k)
  /-- A family `(f_k)_{k ∈ ℕ}` of unbounded-fan-in Boolean functions. -/
  | family (f : BoolFunFamily)

/-- A base is a set of Boolean functions and families of Boolean functions
(`paper_long.tex:248`). -/
abbrev Base := Set GateOp

/-- Binary `∧₂` gate operation. -/
@[expose]
def and2GateOp : GateOp := .fixed 2 fun x ↦ x 0 && x 1

/-- Binary `∨₂` gate operation. -/
@[expose]
def or2GateOp : GateOp := .fixed 2 fun x ↦ x 0 || x 1

/-- Family of Boolean functions defined by a language `L ⊆ {0, 1}*` (`paper_long.tex:488-490`). -/
noncomputable def langToBoolFunFamily (L : Set (List Bool)) : BoolFunFamily := by
  classical
  exact fun _ x ↦ decide (List.ofFn x ∈ L)

/-- Evaluation of `langToBoolFunFamily L`. -/
theorem langToBoolFunFamily_eq_true_iff (L : Set (List Bool)) {k : ℕ} (x : Fin k → Bool) :
    langToBoolFunFamily L k x = true ↔ List.ofFn x ∈ L := by
  classical
  simp [langToBoolFunFamily]

/-- A commutative language over `Bool` induces a symmetric family of Boolean functions. -/
theorem isSymmetric_langToBoolFunFamily {L : Set (List Bool)}
    (hcomm : ∀ u v : List Bool, u.Perm v → (u ∈ L ↔ v ∈ L)) :
    (langToBoolFunFamily L).IsSymmetric := by
  intro k x σ
  have hperm : (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := by
    rw [List.perm_iff_count]
    intro b
    have hcount : ∀ f : Fin k → Bool, (List.ofFn f).count b =
        (Finset.univ.filter fun i : Fin k ↦ f i = b).card := fun f ↦ by
      rw [List.count_eq_length_filter]
      have h1 : (List.ofFn f).filter (fun c ↦ c == b) =
          ((List.finRange k).filter (fun i ↦ f i == b)).map f := by
        rw [List.ofFn_eq_map, List.filter_map]
        rfl
      rw [h1, List.length_map]
      have hnd : ((List.finRange k).filter (fun i ↦ f i == b)).Nodup :=
        (List.nodup_finRange k).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext i
      simp
    rw [hcount, hcount]
    exact Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩)
  classical
  simp only [langToBoolFunFamily, decide_eq_decide]
  exact hcomm _ _ hperm

/-- Base defined by a variety of regular languages `𝒱` (`paper_long.tex:506-508`). -/
def baseOfVariety (𝒱 : LanguageVariety) : Base :=
  {g | ∃ L ∈ 𝒱.langs Bool, g = GateOp.family (langToBoolFunFamily L)}

/-- Membership characterization for `baseOfVariety 𝒱`. -/
theorem mem_baseOfVariety_iff {𝒱 : LanguageVariety} {g : GateOp} :
    g ∈ baseOfVariety 𝒱 ↔ ∃ L ∈ 𝒱.langs Bool, g = GateOp.family (langToBoolFunFamily L) :=
  Iff.rfl

/-- An arity-instantiated gate operation drawn from a base `B`. -/
inductive BaseOp (B : Base) : Type
  /-- A fixed `k`-ary Boolean function in `B`. -/
  | fixed (k : ℕ) (f : BoolFun k) (h : GateOp.fixed k f ∈ B)
  /-- A `k`-ary instance of a Boolean function family in `B`. -/
  | family (f : BoolFunFamily) (h : GateOp.family f ∈ B) (k : ℕ)

/-- Underlying `GateOp` of a `BaseOp`. -/
@[expose]
def BaseOp.gateOp {B : Base} : BaseOp B → GateOp
  | .fixed k f _ => .fixed k f
  | .family f _ _ => .family f

/-- Every `BaseOp B` comes from an element of `B`. -/
theorem BaseOp.gateOp_mem {B : Base} (op : BaseOp B) : op.gateOp ∈ B := by
  cases op with
  | fixed _ _ h => exact h
  | family _ h _ => exact h

/-- The `Cslib.Circuits.Signature` generated by a base `B`. -/
@[expose]
def baseSignature (B : Base) : Signature where
  Op := BaseOp B
  Arity
    | .fixed k _ _ => k
    | .family _ _ k => k

/-- Standard Boolean interpretation of `baseSignature B`. -/
@[expose]
def baseInterp (B : Base) : Interpretation (baseSignature B) Bool
  | .fixed _ f _, a => f a
  | .family f _ k, a => f k a

/-- Evaluation of `baseInterp` on a fixed operation. -/
theorem baseInterp_fixed {B : Base} (k : ℕ) (f : BoolFun k) (h : GateOp.fixed k f ∈ B)
    (a : Fin k → Bool) :
    baseInterp B (BaseOp.fixed k f h) a = f a := rfl

/-- Evaluation of `baseInterp` on a family operation. -/
theorem baseInterp_family {B : Base} (f : BoolFunFamily) (h : GateOp.family f ∈ B) (k : ℕ)
    (a : Fin k → Bool) :
    baseInterp B (BaseOp.family f h k) a = f k a := rfl

end BooleanBases

section WordCircuits

/-- Input node labels for circuits over words in `A^n` (`paper_long.tex:253, 259`): constants `0`
and `1`, or character membership queries `x_i ∈ S`. -/
inductive InputLabel (A : Type) (n : ℕ) : Type
  /-- Constant Boolean input `0` or `1`. -/
  | const (b : Bool)
  /-- Input query `x_i ∈ S` for `i < n` and `S ⊆ A`. -/
  | mem (i : Fin n) (S : Set A)

/-- Evaluation of an input label on a word `w : Fin n → A` (`paper_long.tex:259`). -/
noncomputable def InputLabel.eval {A : Type} {n : ℕ} (lbl : InputLabel A n)
    (w : Fin n → A) : Bool := by
  classical
  exact match lbl with
    | .const b => b
    | .mem i S => decide (w i ∈ S)

/-- Evaluation of a constant input label. -/
@[simp]
theorem InputLabel.eval_const {A : Type} {n : ℕ} (b : Bool) (w : Fin n → A) :
    (InputLabel.const b).eval w = b := by rfl

/-- Evaluation of a character-membership input label. -/
theorem InputLabel.eval_mem {A : Type} {n : ℕ} (i : Fin n) (S : Set A) (w : Fin n → A) :
    (InputLabel.mem i S).eval w = true ↔ w i ∈ S := by
  classical
  simp [InputLabel.eval]

/-- A circuit over a base `B` for words in `A^n`, built on `Cslib.Circuits.Circuit`
(`paper_long.tex:251-255`). Its size is the number of gates (`circuit.size`, excluding inputs),
and its designated output is a gate wire. -/
structure WordCircuit (A : Type) (B : Base) (n : ℕ) where
  /-- Number of input nodes. -/
  inputCount : ℕ
  /-- Label of each input node. -/
  inputLabels : Fin inputCount → InputLabel A n
  /-- Underlying single-output `Cslib.Circuits.Circuit` over `baseSignature B`. -/
  circuit : Circuit (baseSignature B) inputCount 1
  /-- The designated output is a gate node (unique fan-out 0 output gate). -/
  outputIsGate : ∃ g : Fin circuit.size, circuit.outputs 0 = Wire.gate g

/-- Number of gates in a `WordCircuit` (`paper_long.tex:257`). -/
@[expose]
def WordCircuit.size {A : Type} {B : Base} {n : ℕ} (C : WordCircuit A B n) : ℕ :=
  C.circuit.size

/-- Depth of a `WordCircuit` (`paper_long.tex:257`). -/
def WordCircuit.depth {A : Type} {B : Base} {n : ℕ} (C : WordCircuit A B n) : ℕ :=
  C.circuit.depth

/-- Evaluation of a `WordCircuit` on a length-`n` word `w : Fin n → A`
(`paper_long.tex:259-260`). -/
@[expose]
noncomputable def WordCircuit.eval {A : Type} {B : Base} {n : ℕ}
    (C : WordCircuit A B n) (w : Fin n → A) : Bool :=
  C.circuit.eval (baseInterp B) (fun j ↦ (C.inputLabels j).eval w) 0

/-- Evaluating a `WordCircuit` whose output wire is `Wire.gate gOut` equals evaluating its program
at gate `gOut`. -/
theorem WordCircuit.eval_eq_program_eval {A : Type} {B : Base} {n : ℕ}
    (C : WordCircuit A B n) {gOut : Fin C.circuit.size}
    (hgOut : C.circuit.outputs 0 = Wire.gate gOut) (x : Fin n → A) :
    C.eval x = C.circuit.program.eval (baseInterp B) (fun j ↦ (C.inputLabels j).eval x) gOut := by
  change C.circuit.program.trace (baseInterp B) (fun j ↦ (C.inputLabels j).eval x)
    (C.circuit.outputs 0) = _
  rw [hgOut, Program.trace_gateWire, Program.gateFunction_apply]

/-- A circuit family over a base `B` for words in `A*`, restricted to a finite subbase `F ⊆ B`
(`paper_long.tex:268-271`). -/
structure WordCircuitFamily (A : Type) (B : Base) where
  /-- Finite subbase `F ⊆ B` used by the family. -/
  subbase : Base
  /-- `subbase` is finite. -/
  subbase_finite : subbase.Finite
  /-- `subbase ⊆ B`. -/
  subbase_subset : subbase ⊆ B
  /-- Circuit `C_n` for words of length `n`. -/
  circuits : ∀ n : ℕ, WordCircuit A subbase n

/-- A circuit family recognizes a language `L ⊆ A*` (`paper_long.tex:260`). -/
def WordCircuitFamily.Recognizes {A : Type} {B : Base}
    (C : WordCircuitFamily A B) (L : Set (List A)) : Prop :=
  ∀ w : List A, (C.circuits w.length).eval (fun i ↦ w[i.1]) = true ↔ w ∈ L

/-- A circuit family has constant size if there is a uniform bound on `(C_n).size`. -/
def WordCircuitFamily.HasConstSize {A : Type} {B : Base} (C : WordCircuitFamily A B) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, (C.circuits n).size ≤ k

/-- Language class recognized by constant-size circuit families over a base `B`. -/
def InConstSizeCircuits (A : Type) (B : Base) : Set (Set (List A)) :=
  {L | ∃ C : WordCircuitFamily A B, C.HasConstSize ∧ C.Recognizes L}

/-- Layered condition of `lem:circuitlemma` (`paper_long.tex:539`): every gate in the circuit
either uses an operation from `B` and reads only input wires, or uses `∧₂` / `∨₂` and reads
only gate wires. -/
def IsLayeredLine {B : Base} {inputCount gateCount : ℕ}
    (line : Line (baseSignature (B ∪ {and2GateOp, or2GateOp})) inputCount gateCount) : Prop :=
  (line.op.gateOp ∈ B ∧ ∀ j, ∃ inp, line.wires j = Wire.input inp) ∨
  ((line.op.gateOp = and2GateOp ∨ line.op.gateOp = or2GateOp) ∧
    ∀ j, ∃ prev, line.wires j = Wire.gate prev)

/-- All lines in a straight-line program are layered with bottom layer in `B` and upper gates in
`{∧₂, ∨₂}`. -/
def IsLayeredProgram {B : Base} {inputCount : ℕ} :
    ∀ {gateCount : ℕ}, Program (baseSignature (B ∪ {and2GateOp, or2GateOp})) inputCount gateCount →
      Prop
  | _, .empty => True
  | _, .gate p line => IsLayeredProgram p ∧ IsLayeredLine line

/-- Unfolding of `IsLayeredProgram` on `Program.empty`. -/
@[simp]
theorem isLayeredProgram_empty {B : Base} {inputCount : ℕ} :
    IsLayeredProgram (B := B) (inputCount := inputCount) Program.empty :=
  trivial

/-- Unfolding of `IsLayeredProgram` on `Program.gate`. -/
@[simp]
theorem isLayeredProgram_gate {B : Base} {inputCount gateCount : ℕ}
    (p : Program (baseSignature (B ∪ {and2GateOp, or2GateOp})) inputCount gateCount)
    (line : Line (baseSignature (B ∪ {and2GateOp, or2GateOp})) inputCount gateCount) :
    IsLayeredProgram (p.gate line) ↔ IsLayeredProgram p ∧ IsLayeredLine line :=
  Iff.rfl

/-- Unfolding of `IsLayeredLine`. -/
theorem isLayeredLine_iff {B : Base} {inputCount gateCount : ℕ}
    (line : Line (baseSignature (B ∪ {and2GateOp, or2GateOp})) inputCount gateCount) :
    IsLayeredLine line ↔
      (line.op.gateOp ∈ B ∧ ∀ j, ∃ inp, line.wires j = Wire.input inp) ∨
      ((line.op.gateOp = and2GateOp ∨ line.op.gateOp = or2GateOp) ∧
        ∀ j, ∃ prev, line.wires j = Wire.gate prev) :=
  Iff.rfl

/-- Language class recognized by constant-size layered circuit families (bottom layer from a
finite subbase of `B`, upper gates `∧₂` or `∨₂`, `paper_long.tex:539`). -/
def InConstSizeLayeredCircuits (A : Type) (B : Base) : Set (Set (List A)) :=
  {L | ∃ F : Base, F.Finite ∧ F ⊆ B ∧ ∃ k : ℕ,
    ∃ circuits : ∀ n : ℕ, WordCircuit A (F ∪ {and2GateOp, or2GateOp}) n,
      (∀ n, (circuits n).size ≤ k) ∧
      (∀ n, IsLayeredProgram (circuits n).circuit.program) ∧
      (∀ w : List A, (circuits w.length).eval (fun i ↦ w[i.1]) = true ↔ w ∈ L)}

/-- Membership characterization for `InConstSizeLayeredCircuits`. -/
theorem mem_inConstSizeLayeredCircuits_iff {A : Type} {B : Base} {L : Set (List A)} :
    L ∈ InConstSizeLayeredCircuits A B ↔
      ∃ F : Base, F.Finite ∧ F ⊆ B ∧ ∃ k : ℕ,
        ∃ circuits : ∀ n : ℕ, WordCircuit A (F ∪ {and2GateOp, or2GateOp}) n,
          (∀ n, (circuits n).size ≤ k) ∧
          (∀ n, IsLayeredProgram (circuits n).circuit.program) ∧
          (∀ w : List A, (circuits w.length).eval (fun i ↦ w[i.1]) = true ↔ w ∈ L) :=
  Iff.rfl

end WordCircuits

section CircuitLemma

private def and2BaseOp (F : Base) : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
  BaseOp.fixed 2 (fun x ↦ x 0 && x 1) (Or.inr (Or.inl rfl))

private def or2BaseOp (F : Base) : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
  BaseOp.fixed 2 (fun x ↦ x 0 || x 1) (Or.inr (Or.inr rfl))

/-- Monotone (`∧₂`, `∨₂`) Shannon-expansion lemma: given a layered program already containing
constant wires `zeroWire`, `oneWire` and positive/negative literal wires for `r` variables,
extends the program by at most `3 * (2 ^ r - 1)` gates from `{∧₂, ∨₂}` to compute an arbitrary
`r`-ary Boolean function `f`. -/
private theorem exists_layeredShannon {F : Base} {inputCount : ℕ} :
    ∀ (r : ℕ) {g : ℕ}
      (p : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g)
      (_ : IsLayeredProgram p)
      (zeroWire oneWire : Fin g)
      (pos neg : Fin r → Fin g)
      (f : BoolFun r),
      ∃ (g' : ℕ) (q : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g')
        (out : Fin g') (emb : Fin g → Fin g'),
        g' ≤ g + 3 * (2 ^ r - 1) ∧
        IsLayeredProgram q ∧
        ∀ (x : Fin inputCount → Bool),
          (∀ j : Fin g, q.eval (baseInterp _) x (emb j) = p.eval (baseInterp _) x j) ∧
          ((p.eval (baseInterp _) x zeroWire = false ∧
            p.eval (baseInterp _) x oneWire = true ∧
            ∀ i : Fin r, p.eval (baseInterp _) x (neg i) = !p.eval (baseInterp _) x (pos i)) →
            q.eval (baseInterp _) x out = f (fun i ↦ p.eval (baseInterp _) x (pos i))) := by
  intro r
  induction r with
  | zero =>
    intro g p hp zeroWire oneWire pos _ f
    refine ⟨g, p, if f Fin.elim0 then oneWire else zeroWire, id, by simp, hp,
      fun x ↦ ⟨fun _ ↦ rfl, fun ⟨hz, ho, _⟩ ↦ ?_⟩⟩
    have hfun : (fun i : Fin 0 ↦ p.eval (baseInterp _) x (pos i)) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [hfun]
    split_ifs with hf
    · exact ho.trans hf.symm
    · simp only [Bool.not_eq_true] at hf
      exact hz.trans hf.symm
  | succ r ih =>
    intro g p hp zeroWire oneWire pos neg f
    let fTrue : BoolFun r := fun y ↦ f (Fin.cons true y)
    let fFalse : BoolFun r := fun y ↦ f (Fin.cons false y)
    obtain ⟨g₁, p₁, out₁, emb₁, hb1, hlay1, hev1⟩ :=
      ih p hp zeroWire oneWire (pos ∘ Fin.succ) (neg ∘ Fin.succ) fTrue
    obtain ⟨g₂, p₂, out₂, emb₂, hb2, hlay2, hev2⟩ :=
      ih p₁ hlay1 (emb₁ zeroWire) (emb₁ oneWire)
        (emb₁ ∘ pos ∘ Fin.succ) (emb₁ ∘ neg ∘ Fin.succ) fFalse
    let l₁ : Line (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g₂ :=
      ⟨and2BaseOp F, fun j ↦ match j with
        | ⟨0, _⟩ => Wire.gate (emb₂ (emb₁ (pos 0)))
        | ⟨1, _⟩ => Wire.gate (emb₂ out₁)⟩
    let p₃ := p₂.gate l₁
    let l₂ : Line (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount (g₂ + 1) :=
      ⟨and2BaseOp F, fun j ↦ match j with
        | ⟨0, _⟩ => Wire.gate (emb₂ (emb₁ (neg 0))).castSucc
        | ⟨1, _⟩ => Wire.gate out₂.castSucc⟩
    let p₄ := p₃.gate l₂
    let l₃ : Line (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount (g₂ + 2) :=
      ⟨or2BaseOp F, fun j ↦ match j with
        | ⟨0, _⟩ => Wire.gate (Fin.last g₂).castSucc
        | ⟨1, _⟩ => Wire.gate (Fin.last (g₂ + 1))⟩
    let p₅ := p₄.gate l₃
    let emb : Fin g → Fin (g₂ + 3) := fun j ↦ (((emb₂ (emb₁ j)).castSucc).castSucc).castSucc
    have hbound : g₂ + 3 ≤ g + 3 * (2 ^ (r + 1) - 1) := by
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    refine ⟨g₂ + 3, p₅, Fin.last (g₂ + 2), emb, hbound,
      ⟨⟨⟨hlay2, Or.inr ⟨Or.inl rfl, fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩⟩⟩,
        Or.inr ⟨Or.inl rfl, fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩⟩⟩,
        Or.inr ⟨Or.inr rfl, fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩⟩⟩,
      fun x ↦ ⟨fun j ↦ ?_, fun ⟨hz, ho, hneg⟩ ↦ ?_⟩⟩
    · simp only [p₅, p₄, p₃, emb, Program.eval_gate_castSucc]
      exact ((hev2 x).1 (emb₁ j)).trans ((hev1 x).1 j)
    · have hv1 : p₁.eval (baseInterp _) x out₁ =
          fTrue (fun i ↦ p.eval (baseInterp _) x (pos i.succ)) :=
        (hev1 x).2 ⟨hz, ho, fun i ↦ hneg i.succ⟩
      have hv2 : p₂.eval (baseInterp _) x out₂ =
          fFalse (fun i ↦ p.eval (baseInterp _) x (pos i.succ)) := by
        have hbase2 : p₁.eval (baseInterp _) x (emb₁ zeroWire) = false ∧
            p₁.eval (baseInterp _) x (emb₁ oneWire) = true ∧
            ∀ i : Fin r, p₁.eval (baseInterp _) x (emb₁ (neg i.succ)) =
              !p₁.eval (baseInterp _) x (emb₁ (pos i.succ)) := by
          refine ⟨((hev1 x).1 zeroWire).trans hz, ((hev1 x).1 oneWire).trans ho, fun i ↦ ?_⟩
          rw [(hev1 x).1 (neg i.succ), (hev1 x).1 (pos i.succ)]
          exact hneg i.succ
        have hres := (hev2 x).2 hbase2
        refine hres.trans ?_
        congr 1
        funext i
        exact (hev1 x).1 (pos i.succ)
      have hp0 : p₂.eval (baseInterp _) x (emb₂ (emb₁ (pos 0))) =
          p.eval (baseInterp _) x (pos 0) :=
        ((hev2 x).1 _).trans ((hev1 x).1 _)
      have hn0 : p₂.eval (baseInterp _) x (emb₂ (emb₁ (neg 0))) =
          !p.eval (baseInterp _) x (pos 0) :=
        (((hev2 x).1 _).trans ((hev1 x).1 _)).trans (hneg 0)
      have hout1 : p₂.eval (baseInterp _) x (emb₂ out₁) =
          fTrue (fun i ↦ p.eval (baseInterp _) x (pos i.succ)) :=
        ((hev2 x).1 out₁).trans hv1
      have h3 : p₃.eval (baseInterp _) x (Fin.last g₂) =
          (p.eval (baseInterp _) x (pos 0) &&
            fTrue (fun i ↦ p.eval (baseInterp _) x (pos i.succ))) := by
        simp only [p₃, l₁, Program.eval_gate_last, Line.eval, and2BaseOp, baseInterp]
        exact congrArg₂ (· && ·) hp0 hout1
      have h4 : p₄.eval (baseInterp _) x (Fin.last (g₂ + 1)) =
          (!p.eval (baseInterp _) x (pos 0) &&
            fFalse (fun i ↦ p.eval (baseInterp _) x (pos i.succ))) := by
        simp only [p₄, l₂, Program.eval_gate_last, Line.eval, and2BaseOp, baseInterp]
        exact congrArg₂ (· && ·)
          ((Program.eval_gate_castSucc ..).trans hn0) ((Program.eval_gate_castSucc ..).trans hv2)
      have heval5 : p₅.eval (baseInterp _) x (Fin.last (g₂ + 2)) =
          ((p.eval (baseInterp _) x (pos 0) &&
              fTrue (fun i ↦ p.eval (baseInterp _) x (pos i.succ))) ||
            (!p.eval (baseInterp _) x (pos 0) &&
              fFalse (fun i ↦ p.eval (baseInterp _) x (pos i.succ)))) := by
        simp only [p₅, l₃, Program.eval_gate_last, Line.eval, or2BaseOp, baseInterp]
        exact congrArg₂ (· || ·) ((Program.eval_gate_castSucc ..).trans h3) h4
      rw [heval5]
      have hcons : (fun i : Fin (r + 1) ↦ p.eval (baseInterp _) x (pos i)) =
          Fin.cons (p.eval (baseInterp _) x (pos 0))
            (fun i : Fin r ↦ p.eval (baseInterp _) x (pos i.succ)) := by
        funext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcons]
      cases p.eval (baseInterp _) x (pos 0) <;> simp [fTrue, fFalse]

/-- Forward direction of `lem:circuitlemma` (`paper_long.tex:538-540`), valid unconditionally for
every variety of commutative regular languages: any constant-size circuit family over
`baseOfVariety (monoidsToLanguages V)` can be transformed into a constant-size layered circuit
family whose bottom gates are in `baseOfVariety (monoidsToLanguages V)` and whose upper gates
are `∧₂` and `∨₂`. -/
theorem lem_circuitlemma_mp {V : FiniteMonoidVariety} (hcomm : V.IsCommutative)
    {A : Type} :
    InConstSizeCircuits A (baseOfVariety (monoidsToLanguages V)) ⊆
      InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) := by
  classical
  rintro L ⟨C, ⟨K, hK⟩, hrec⟩
  choose langOf hlangMem hlangEq using fun g : C.subbase ↦ C.subbase_subset g.2
  have hlangFin : ∀ g : C.subbase, Finite (Language.SyntacticMonoid (langOf g)) := fun g ↦
    (Language.IsRegular.iff_finite_syntacticMonoid (langOf g)).mp
      ((monoidsToLanguages V).isRegular (hlangMem g))
  let fiberLang (g : C.subbase) (m : Language.SyntacticMonoid (langOf g)) :
      Set (List Bool) :=
    (Language.homSyntacticMonoid (langOf g) ∘ ofList) ⁻¹' {m}
  have hfiberMem : ∀ (g : C.subbase) (m : Language.SyntacticMonoid (langOf g)),
      fiberLang g m ∈ (monoidsToLanguages V).langs Bool := fun g m ↦ by
    have _ : Finite (Language.SyntacticMonoid (langOf g)) := hlangFin g
    have hSyn := V.syntacticMonoid_mem_of_recognized (mem_monoidsToLanguages_langs.mp (hlangMem g))
    exact mem_monoidsToLanguages_langs.mpr
      (FiniteMonoidVariety.recognizedBy_iff.mpr
        ⟨Language.SyntacticMonoid (langOf g), inferInstance, inferInstance, hSyn,
          Language.homSyntacticMonoid (langOf g), {m}, rfl⟩)
  let F : Base :=
    {GateOp.family (langToBoolFunFamily ∅), GateOp.family (langToBoolFunFamily univ)} ∪
      ⋃ g : C.subbase, ⋃ m : Language.SyntacticMonoid (langOf g),
        {GateOp.family (langToBoolFunFamily (fiberLang g m)),
         GateOp.family (langToBoolFunFamily (fiberLang g m)ᶜ)}
  have hFfin : F.Finite := by
    have _ : Finite C.subbase := C.subbase_finite.to_subtype
    have _ : ∀ g : C.subbase, Finite (Language.SyntacticMonoid (langOf g)) := hlangFin
    refine (Set.toFinite _).union (Set.finite_iUnion fun g ↦ Set.finite_iUnion fun m ↦ ?_)
    exact Set.toFinite _
  have hFsub : F ⊆ baseOfVariety (monoidsToLanguages V) := by
    rintro x (hx | hx)
    · rcases hx with rfl | rfl
      · exact ⟨∅, (monoidsToLanguages V).langs Bool |>.bot_mem, rfl⟩
      · exact ⟨univ, (monoidsToLanguages V).langs Bool |>.top_mem, rfl⟩
    · obtain ⟨g, hg⟩ := mem_iUnion.mp hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hg
      rcases hm with rfl | rfl
      · exact ⟨fiberLang g m, hfiberMem g m, rfl⟩
      · exact ⟨(fiberLang g m)ᶜ,
          (monoidsToLanguages V).langs Bool |>.compl_mem (hfiberMem g m), rfl⟩
  have _ : Fintype C.subbase := C.subbase_finite.fintype
  have _ : ∀ g : C.subbase, Fintype (Language.SyntacticMonoid (langOf g)) :=
    fun g ↦ Fintype.ofFinite _
  let Mmax : ℕ := Finset.univ.sup fun g : C.subbase ↦
    Fintype.card (Language.SyntacticMonoid (langOf g))
  let stepBound : ℕ := 2 * Mmax + 8 * 2 ^ (Mmax + K)
  let totalBound : ℕ := 2 + K * stepBound
  have hcompile : ∀ (inputCount : ℕ) {s : ℕ}
      (p : Program (baseSignature C.subbase) inputCount s),
      s ≤ K →
      ∃ (g' : ℕ) (q : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g')
        (pos neg : Fin s → Fin g'),
        g' ≤ 2 + s * stepBound ∧
        IsLayeredProgram q ∧
        ∀ (x : Fin inputCount → Bool) (j : Fin s),
          q.eval (baseInterp _) x (pos j) = p.eval (baseInterp _) x j ∧
          q.eval (baseInterp _) x (neg j) = !p.eval (baseInterp _) x j := by
    intro inputCount s p hsK
    have hcompile_aux : ∀ {s : ℕ} (p : Program (baseSignature C.subbase) inputCount s),
        s ≤ K →
        ∃ (g' : ℕ) (q : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g')
          (zWire oWire : Fin g') (pos neg : Fin s → Fin g'),
          g' ≤ 2 + s * stepBound ∧
          IsLayeredProgram q ∧
          ∀ (x : Fin inputCount → Bool),
            q.eval (baseInterp _) x zWire = false ∧
            q.eval (baseInterp _) x oWire = true ∧
            ∀ j : Fin s,
              q.eval (baseInterp _) x (pos j) = p.eval (baseInterp _) x j ∧
              q.eval (baseInterp _) x (neg j) = !p.eval (baseInterp _) x j := by
      intro s p
      induction p with
      | empty =>
        intro _
        let zeroOp : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
          BaseOp.family (langToBoolFunFamily ∅) (Or.inl (Or.inl (Or.inl rfl))) 0
        let oneOp : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
          BaseOp.family (langToBoolFunFamily univ) (Or.inl (Or.inl (Or.inr rfl))) 0
        let p0 : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount 2 :=
          Program.empty |>.gate ⟨zeroOp, Fin.elim0⟩ |>.gate ⟨oneOp, Fin.elim0⟩
        refine ⟨2, p0, ⟨0, by omega⟩, ⟨1, by omega⟩, Fin.elim0, Fin.elim0, by simp,
          ⟨⟨trivial, Or.inl ⟨Or.inl (Or.inl rfl), fun j ↦ Fin.elim0 j⟩⟩,
            Or.inl ⟨Or.inl (Or.inr rfl), fun j ↦ Fin.elim0 j⟩⟩,
          fun x ↦ ⟨?_, ?_, fun j ↦ Fin.elim0 j⟩⟩
        · change langToBoolFunFamily ∅ 0 Fin.elim0 = false
          simp [langToBoolFunFamily]
        · change langToBoolFunFamily univ 0 Fin.elim0 = true
          simp [langToBoolFunFamily]
      | @gate s p line ih =>
        intro hsK'
        obtain ⟨g₀, q₀, z₀, o₀, pos₀, neg₀, hg₀, hlay₀, heval₀⟩ := ih (Nat.le_of_succ_le hsK')
        let gOp : C.subbase := ⟨line.op.gateOp, line.op.gateOp_mem⟩
        let k : ℕ := (baseSignature C.subbase).Arity line.op
        let L_g : Language Bool := langOf gOp
        let M := Language.SyntacticMonoid L_g
        let φ : FreeMonoid Bool →* M := Language.homSyntacticMonoid L_g
        have hMcard : Fintype.card M ≤ Mmax :=
          Finset.le_sup (f := fun g : C.subbase ↦
            Fintype.card (Language.SyntacticMonoid (langOf g))) (Finset.mem_univ gOp)
        let inpIdx : List (Fin k) := (List.finRange k).filter fun i ↦
          match line.wires i with | Wire.input _ => true | Wire.gate _ => false
        let gateIdx : List (Fin k) := (List.finRange k).filter fun i ↦
          match line.wires i with | Wire.input _ => false | Wire.gate _ => true
        let enumM : Fin (Fintype.card M) ≃ M := (Fintype.equivFin M).symm
        have haddBottom : ∀ (t : ℕ) (ht : t ≤ Fintype.card M),
            ∃ (gt : ℕ) (qt : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount gt)
              (em : Fin g₀ → Fin gt) (pm nm : Fin t → Fin gt),
              gt = g₀ + 2 * t ∧
              IsLayeredProgram qt ∧
              ∀ (x : Fin inputCount → Bool),
                (∀ j : Fin g₀, qt.eval (baseInterp _) x (em j) = q₀.eval (baseInterp _) x j) ∧
                ∀ (i : Fin t),
                  (qt.eval (baseInterp _) x (pm i) = true ↔
                    φ (ofList (List.ofFn fun j : Fin inpIdx.length ↦
                      match line.wires (inpIdx[j.1]) with
                      | Wire.input inp => x inp
                      | Wire.gate _ => false)) = enumM ⟨i.1, lt_of_lt_of_le i.2 ht⟩) ∧
                  qt.eval (baseInterp _) x (nm i) = !qt.eval (baseInterp _) x (pm i) := by
          intro t
          induction t with
          | zero =>
            intro _
            exact ⟨g₀, q₀, id, Fin.elim0, Fin.elim0, by simp, hlay₀,
              fun _ ↦ ⟨fun _ ↦ rfl, fun i ↦ Fin.elim0 i⟩⟩
          | succ t iht =>
            intro ht
            obtain ⟨gt, qt, em, pm, nm, hgt, hlayt, hevt⟩ := iht (Nat.le_of_succ_le ht)
            let m : M := enumM ⟨t, ht⟩
            have hmemP : GateOp.family (langToBoolFunFamily (fiberLang gOp m)) ∈ F :=
              Or.inr (mem_iUnion.mpr ⟨gOp, mem_iUnion.mpr ⟨m, Or.inl rfl⟩⟩)
            have hmemN : GateOp.family (langToBoolFunFamily (fiberLang gOp m)ᶜ) ∈ F :=
              Or.inr (mem_iUnion.mpr ⟨gOp, mem_iUnion.mpr ⟨m, Or.inr rfl⟩⟩)
            let opP : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
              BaseOp.family (langToBoolFunFamily (fiberLang gOp m)) (Or.inl hmemP) inpIdx.length
            let opN : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
              BaseOp.family (langToBoolFunFamily (fiberLang gOp m)ᶜ) (Or.inl hmemN) inpIdx.length
            let inpWiresT (g' : ℕ) : Fin inpIdx.length → Wire inputCount g' := fun j ↦
              match h : line.wires (inpIdx[j.1]) with
              | Wire.input inp => Wire.input inp
              | Wire.gate _ => False.elim (by
                  have hmem : inpIdx[j.1] ∈ inpIdx := List.getElem_mem _
                  have hfilt := (List.mem_filter.mp hmem).2
                  rw [h] at hfilt
                  exact Bool.noConfusion hfilt)
            let qt1 := qt.gate ⟨opP, inpWiresT gt⟩
            let qt2 := qt1.gate ⟨opN, inpWiresT (gt + 1)⟩
            have hlayP : IsLayeredLine (B := F) ⟨opP, inpWiresT gt⟩ :=
              Or.inl ⟨hmemP, fun j ↦ by
                dsimp only [inpWiresT]
                split
                · exact ⟨_, rfl⟩
                · rename_i hEq
                  exfalso
                  have hmem : inpIdx[j.1] ∈ inpIdx := List.getElem_mem _
                  have hfilt := (List.mem_filter.mp hmem).2
                  rw [hEq] at hfilt
                  exact Bool.noConfusion hfilt⟩
            have hlayN : IsLayeredLine (B := F) ⟨opN, inpWiresT (gt + 1)⟩ :=
              Or.inl ⟨hmemN, fun j ↦ by
                dsimp only [inpWiresT]
                split
                · exact ⟨_, rfl⟩
                · rename_i hEq
                  exfalso
                  have hmem : inpIdx[j.1] ∈ inpIdx := List.getElem_mem _
                  have hfilt := (List.mem_filter.mp hmem).2
                  rw [hEq] at hfilt
                  exact Bool.noConfusion hfilt⟩
            refine ⟨gt + 2, qt2, fun j ↦ ((em j).castSucc).castSucc,
              Fin.lastCases (Fin.last gt).castSucc (fun i ↦ ((pm i).castSucc).castSucc),
              Fin.lastCases (Fin.last (gt + 1)) (fun i ↦ ((nm i).castSucc).castSucc),
              by omega, ⟨⟨hlayt, hlayP⟩, hlayN⟩, fun x ↦ ⟨fun j ↦ by
                simp only [qt2, qt1, Program.eval_gate_castSucc]
                exact (hevt x).1 j, fun i ↦ ?_⟩⟩
            refine Fin.lastCases ?_ (fun i ↦ ?_) i
            · simp only [Fin.lastCases_last, qt2, qt1, Program.eval_gate_castSucc,
                Program.eval_gate_last, Line.eval, opP, opN, baseInterp]
              have harg : ∀ j : Fin inpIdx.length,
                  Wire.elim x (qt.eval (baseInterp _) x) (inpWiresT gt j) =
                    match line.wires (inpIdx[j.1]) with
                    | Wire.input inp => x inp
                    | Wire.gate _ => false := by
                intro j
                simp only [inpWiresT]
                split
                · rename_i inp hEq
                  simp only [hEq, Wire.elim]
                · exfalso
                  have hmem : inpIdx[j.1] ∈ inpIdx := List.getElem_mem _
                  have hfilt := (List.mem_filter.mp hmem).2
                  rename_i hEq
                  rw [hEq] at hfilt
                  exact Bool.noConfusion hfilt
              have harg2 : ∀ j : Fin inpIdx.length,
                  Wire.elim x (qt1.eval (baseInterp _) x) (inpWiresT (gt + 1) j) =
                    match line.wires (inpIdx[j.1]) with
                    | Wire.input inp => x inp
                    | Wire.gate _ => false := by
                intro j
                simp only [inpWiresT]
                split
                · rename_i inp hEq
                  simp only [hEq, Wire.elim]
                · exfalso
                  have hmem : inpIdx[j.1] ∈ inpIdx := List.getElem_mem _
                  have hfilt := (List.mem_filter.mp hmem).2
                  rename_i hEq
                  rw [hEq] at hfilt
                  exact Bool.noConfusion hfilt
              have hargFun1 : (Wire.elim x (qt.eval (baseInterp _) x) ∘ inpWiresT gt) =
                  (fun j : Fin inpIdx.length ↦
                    match line.wires (inpIdx[j.1]) with
                    | Wire.input inp => x inp
                    | Wire.gate _ => false) := funext harg
              have hargFun2 : (Wire.elim x (qt1.eval (baseInterp _) x) ∘ inpWiresT (gt + 1)) =
                  (fun j : Fin inpIdx.length ↦
                    match line.wires (inpIdx[j.1]) with
                    | Wire.input inp => x inp
                    | Wire.gate _ => false) := funext harg2
              constructor
              · change langToBoolFunFamily (fiberLang gOp m) inpIdx.length
                  (Wire.elim x (qt.eval (baseInterp _) x) ∘ inpWiresT gt) = true ↔ _
                rw [hargFun1, langToBoolFunFamily_eq_true_iff]
                rfl
              · change langToBoolFunFamily (fiberLang gOp m)ᶜ inpIdx.length
                  (Wire.elim x (qt1.eval (baseInterp _) x) ∘ inpWiresT (gt + 1)) =
                  !langToBoolFunFamily (fiberLang gOp m) inpIdx.length
                    (Wire.elim x (qt.eval (baseInterp _) x) ∘ inpWiresT gt)
                rw [hargFun1, hargFun2]
                simp [langToBoolFunFamily]
            · simp only [Fin.lastCases_castSucc, qt2, qt1, Program.eval_gate_castSucc]
              exact (hevt x).2 i
        obtain ⟨g₁, q₁, emb₁, botP, botN, hbot1, hbotLay, hbotEv⟩ :=
          haddBottom (Fintype.card M) le_rfl
        let r : ℕ := Fintype.card M + s
        let varPos : Fin r → Fin g₁ := Fin.addCases botP (emb₁ ∘ pos₀)
        let varNeg : Fin r → Fin g₁ := Fin.addCases botN (emb₁ ∘ neg₀)
        let gateWord (v : Fin s → Bool) : List Bool :=
          List.ofFn fun j : Fin gateIdx.length ↦
            match line.wires (gateIdx[j.1]) with
            | Wire.gate gprev => v gprev
            | Wire.input _ => false
        let targetF : BoolFun r := fun y ↦
          let mOpt : Option M :=
            (List.finRange (Fintype.card M)).find? (fun i ↦ y (Fin.castAdd s i))
              |>.map enumM
          let mInp : M := mOpt.getD 1
          let v : Fin s → Bool := fun j ↦ y (Fin.natAdd (Fintype.card M) j)
          decide (mInp * φ (ofList (gateWord v)) ∈ (φ ∘ ofList) '' L_g)
        obtain ⟨g₂, q₂, outP, emb₂, hresP1, hresPLay, hresPEv⟩ :=
          exists_layeredShannon r q₁ hbotLay (emb₁ z₀) (emb₁ o₀) varPos varNeg targetF
        obtain ⟨g₃, q₃, outN, emb₃, hresN1, hresNLay, hresNEv⟩ :=
          exists_layeredShannon r q₂ hresPLay (emb₂ (emb₁ z₀)) (emb₂ (emb₁ o₀))
            (emb₂ ∘ varPos) (emb₂ ∘ varNeg) (fun y ↦ !targetF y)
        have hr_le : r ≤ Mmax + K := Nat.add_le_add hMcard (Nat.le_of_succ_le hsK')
        have hg₃_le : g₃ ≤ 2 + (s + 1) * stepBound := by
          have hpow : 2 ^ r ≤ 2 ^ (Mmax + K) := Nat.pow_le_pow_right (by omega) hr_le
          have hstep : 2 * Fintype.card M + 3 * (2 ^ r - 1) + 3 * (2 ^ r - 1) ≤ stepBound := by
            dsimp only [stepBound]
            omega
          have hmul : (s + 1) * stepBound = s * stepBound + stepBound := Nat.succ_mul _ _
          omega
        refine ⟨g₃, q₃, emb₃ (emb₂ (emb₁ z₀)), emb₃ (emb₂ (emb₁ o₀)),
          Fin.lastCases (emb₃ outP) (fun j ↦ emb₃ (emb₂ (emb₁ (pos₀ j)))),
          Fin.lastCases outN (fun j ↦ emb₃ (emb₂ (emb₁ (neg₀ j)))),
          hg₃_le, hresNLay, fun x ↦ ?_⟩
        have hemb123 : ∀ j : Fin g₀,
            q₃.eval (baseInterp _) x (emb₃ (emb₂ (emb₁ j))) = q₀.eval (baseInterp _) x j :=
          fun j ↦ ((hresNEv x).1 _).trans (((hresPEv x).1 _).trans ((hbotEv x).1 j))
        have hbase₁ : q₁.eval (baseInterp _) x (emb₁ z₀) = false ∧
            q₁.eval (baseInterp _) x (emb₁ o₀) = true ∧
            ∀ i : Fin r, q₁.eval (baseInterp _) x (varNeg i) =
              !q₁.eval (baseInterp _) x (varPos i) := by
          refine ⟨((hbotEv x).1 z₀).trans (heval₀ x).1,
            ((hbotEv x).1 o₀).trans (heval₀ x).2.1, fun i ↦ ?_⟩
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
          · simp only [varPos, varNeg, Fin.addCases_left]
            exact ((hbotEv x).2 a).2
          · simp only [varPos, varNeg, Fin.addCases_right, Function.comp_apply]
            rw [(hbotEv x).1 (neg₀ b), (hbotEv x).1 (pos₀ b)]
            exact ((heval₀ x).2.2 b).2.trans (congrArg not ((heval₀ x).2.2 b).1.symm)
        have hbase₂ : q₂.eval (baseInterp _) x (emb₂ (emb₁ z₀)) = false ∧
            q₂.eval (baseInterp _) x (emb₂ (emb₁ o₀)) = true ∧
            ∀ i : Fin r, q₂.eval (baseInterp _) x (emb₂ (varNeg i)) =
              !q₂.eval (baseInterp _) x (emb₂ (varPos i)) := by
          refine ⟨((hresPEv x).1 _).trans hbase₁.1, ((hresPEv x).1 _).trans hbase₁.2.1,
            fun i ↦ ?_⟩
          rw [(hresPEv x).1 (varNeg i), (hresPEv x).1 (varPos i)]
          exact hbase₁.2.2 i
        have houtP_eq : q₃.eval (baseInterp _) x (emb₃ outP) =
            targetF (fun i ↦ q₁.eval (baseInterp _) x (varPos i)) :=
          ((hresNEv x).1 outP).trans ((hresPEv x).2 hbase₁)
        have houtN_eq : q₃.eval (baseInterp _) x outN =
            !targetF (fun i ↦ q₁.eval (baseInterp _) x (varPos i)) :=
          ((hresNEv x).2 hbase₂).trans
            (congrArg (fun g ↦ !targetF g) (funext fun i ↦ (hresPEv x).1 (varPos i)))
        have htarget : targetF (fun i ↦ q₁.eval (baseInterp _) x (varPos i)) =
            line.eval (baseInterp C.subbase) x (p.eval (baseInterp C.subbase) x) := by
          let inpWord : List Bool := List.ofFn fun j : Fin inpIdx.length ↦
            match line.wires (inpIdx[j.1]) with
            | Wire.input inp => x inp
            | Wire.gate _ => false
          let mTrue : M := φ (ofList inpWord)
          have hfind : (List.finRange (Fintype.card M)).find?
              (fun i ↦ q₁.eval (baseInterp _) x (varPos (Fin.castAdd s i))) =
              some (enumM.symm mTrue) := by
            rw [List.find?_eq_some_iff_append]
            refine ⟨?_, (List.finRange (Fintype.card M)).take (enumM.symm mTrue).1,
              (List.finRange (Fintype.card M)).drop ((enumM.symm mTrue).1 + 1), ?_, ?_⟩
            · simp only [varPos, Fin.addCases_left]
              exact ((hbotEv x).2 (enumM.symm mTrue)).1.mpr (by simp [mTrue, inpWord])
            · have hlt : (enumM.symm mTrue).1 < (List.finRange (Fintype.card M)).length := by
                simp
              have h1 := List.take_append_drop (enumM.symm mTrue).1
                (List.finRange (Fintype.card M))
              have h2 : (List.finRange (Fintype.card M))[(enumM.symm mTrue).1] ::
                  (List.finRange (Fintype.card M)).drop ((enumM.symm mTrue).1 + 1) =
                  (List.finRange (Fintype.card M)).drop (enumM.symm mTrue).1 :=
                List.cons_getElem_drop_succ
              rw [← h1]
              conv_lhs => rw [← h2]
              simp
            · intro b hb
              rw [List.mem_iff_getElem] at hb
              obtain ⟨j, hj, rfl⟩ := hb
              have hjlt : j < (enumM.symm mTrue).1 := by
                have := List.length_take_le (enumM.symm mTrue).1 (List.finRange (Fintype.card M))
                omega
              simp only [List.getElem_take, List.getElem_finRange, varPos, Fin.addCases_left]
              change !q₁.eval (baseInterp _) x (botP ⟨j, by omega⟩) = true
              cases hval : q₁.eval (baseInterp _) x (botP ⟨j, by omega⟩) with
              | false => rfl
              | true =>
                exfalso
                have heq := ((hbotEv x).2 ⟨j, by omega⟩).1.mp hval
                have heq' : enumM ⟨j, by omega⟩ = mTrue := heq.symm
                have hfin : (⟨j, by omega⟩ : Fin (Fintype.card M)) = enumM.symm mTrue :=
                  enumM.injective (by simpa using heq')
                have : j = (enumM.symm mTrue).1 := congrArg Fin.val hfin
                omega
          have hgv : (fun j : Fin s ↦ q₁.eval (baseInterp _) x
              (varPos (Fin.natAdd (Fintype.card M) j))) = p.eval (baseInterp C.subbase) x := by
            funext j
            simp only [varPos, Fin.addCases_right, Function.comp_apply]
            exact ((hbotEv x).1 (pos₀ j)).trans ((heval₀ x).2.2 j).1
          have hline_eval : line.eval (baseInterp C.subbase) x (p.eval (baseInterp C.subbase) x) =
              decide (List.ofFn (Wire.elim x (p.eval (baseInterp C.subbase) x) ∘ line.wires) ∈
                L_g) := by
            have heqOp := hlangEq gOp
            rcases line with ⟨op, wires⟩
            cases op with
            | fixed _ _ _ => exact GateOp.noConfusion heqOp
            | family f _ m =>
              simp only [Line.eval, baseInterp, GateOp.family.inj heqOp, langToBoolFunFamily, L_g]
              rfl
          let fullArg : Fin k → Bool :=
            Wire.elim x (p.eval (baseInterp C.subbase) x) ∘ line.wires
          have hperm : (List.ofFn fullArg).Perm
              (inpWord ++ gateWord (p.eval (baseInterp C.subbase) x)) := by
            have hfiltPerm : ∀ (l : List (Fin k)) (q : Fin k → Bool),
                l.Perm (l.filter q ++ l.filter (fun i ↦ !q i)) := by
              intro l q
              induction l with
              | nil => simp
              | cons a tl ih =>
                cases hqa : q a <;> simp only [List.filter_cons, hqa, Bool.not_false,
                  Bool.not_true, ↓reduceIte, List.cons_append]
                · exact (ih.cons a).trans List.perm_middle.symm
                · exact ih.cons a
            have h1 : (List.finRange k).Perm (inpIdx ++ gateIdx) := by
              have hp := hfiltPerm (List.finRange k) (fun i ↦ match line.wires i with
                | Wire.input _ => true | Wire.gate _ => false)
              have hnot : (List.finRange k).filter (fun i ↦ !match line.wires i with
                  | Wire.input _ => true | Wire.gate _ => false) = gateIdx := by
                congr 1; funext i; cases line.wires i <;> rfl
              rwa [hnot] at hp
            have h2 := h1.map fullArg
            rw [← List.ofFn_eq_map, List.map_append] at h2
            have hinp_eq : inpIdx.map fullArg = inpWord := by
              apply List.ext_getElem (by simp [inpWord])
              intro j hj1 hj2
              have hj : j < inpIdx.length := by simpa using hj1
              simp only [List.getElem_map, inpWord, List.getElem_ofFn, fullArg,
                Function.comp_apply]
              cases h : line.wires (inpIdx[j]'hj) with
              | input inp => rfl
              | gate _ =>
                have hmem : inpIdx[j]'hj ∈ inpIdx := List.getElem_mem hj
                have hfilt := (List.mem_filter.mp hmem).2
                rw [h] at hfilt
                exact Bool.noConfusion hfilt
            have hgate_eq : gateIdx.map fullArg = gateWord (p.eval (baseInterp C.subbase) x) := by
              apply List.ext_getElem (by simp [gateWord])
              intro j hj1 hj2
              have hj : j < gateIdx.length := by simpa using hj1
              simp only [List.getElem_map, gateWord, List.getElem_ofFn, fullArg,
                Function.comp_apply]
              cases h : line.wires (gateIdx[j]'hj) with
              | gate gp => rfl
              | input _ =>
                have hmem : gateIdx[j]'hj ∈ gateIdx := List.getElem_mem hj
                have hfilt := (List.mem_filter.mp hmem).2
                rw [h] at hfilt
                exact Bool.noConfusion hfilt
            rw [hinp_eq, hgate_eq] at h2
            exact h2
          have _ : Finite M := hlangFin gOp
          have hMcomm : ∀ a b : M, a * b = b * a :=
            hcomm.mul_comm
              (V.syntacticMonoid_mem_of_recognized (mem_monoidsToLanguages_langs.mp (hlangMem gOp)))
          have hφperm : ∀ {u v : List Bool}, u.Perm v → φ (ofList u) = φ (ofList v) := by
            intro u v hp
            induction hp with
            | nil => rfl
            | cons a _ ih =>
              change φ (of a * ofList _) = φ (of a * ofList _)
              rw [map_mul, map_mul, ih]
            | swap a b l =>
              change φ (of b * (of a * ofList l)) = φ (of a * (of b * ofList l))
              simp only [map_mul, ← mul_assoc, hMcomm (φ (of b)) (φ (of a))]
            | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          have hmem_iff : ∀ w : List Bool, w ∈ L_g ↔ φ (ofList w) ∈ (φ ∘ ofList) '' L_g := by
            intro w
            constructor
            · intro hw; exact ⟨w, hw, rfl⟩
            · rintro ⟨u, hu, heq⟩
              simp only [Function.comp_apply] at heq
              have hmyh := Language.homSyntacticMonoid_iff_myhillCongruence.mp heq
              have h0 := hmyh [] []
              simp only [List.nil_append, List.append_nil] at h0
              exact h0.mp hu
          rw [hline_eval]
          simp only [targetF, hfind, Option.map_some, Equiv.apply_symm_apply, Option.getD_some,
            hgv, decide_eq_decide]
          rw [hmem_iff, hφperm hperm, ofList_append, map_mul]
        refine ⟨(hemb123 z₀).trans (heval₀ x).1, (hemb123 o₀).trans (heval₀ x).2.1, fun j ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simp only [Fin.lastCases_last, Program.eval_gate_last]
          exact ⟨houtP_eq.trans htarget, houtN_eq.trans (congrArg not htarget)⟩
        · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
          exact ⟨(hemb123 (pos₀ j)).trans ((heval₀ x).2.2 j).1,
            (hemb123 (neg₀ j)).trans ((heval₀ x).2.2 j).2⟩
    obtain ⟨g', q, _, _, pos, neg, hg', hlay, heval⟩ := hcompile_aux p hsK
    exact ⟨g', q, pos, neg, hg', hlay, fun x j ↦ (heval x).2.2 j⟩
  refine ⟨F, hFfin, hFsub, totalBound, ?_⟩
  have hbuild : ∀ n : ℕ, ∃ C' : WordCircuit A (F ∪ {and2GateOp, or2GateOp}) n,
      C'.size ≤ totalBound ∧ IsLayeredProgram C'.circuit.program ∧
      ∀ w : Fin n → A, C'.eval w = (C.circuits n).eval w := by
    intro n
    let Cn := C.circuits n
    obtain ⟨gOut, hgOut⟩ := Cn.outputIsGate
    obtain ⟨g', q, pos, _, hg', hlay, heval⟩ := hcompile Cn.inputCount Cn.circuit.program (hK n)
    let C' : WordCircuit A (F ∪ {and2GateOp, or2GateOp}) n :=
      { inputCount := Cn.inputCount
        inputLabels := Cn.inputLabels
        circuit := ⟨q, fun _ ↦ Wire.gate (pos gOut)⟩
        outputIsGate := ⟨pos gOut, rfl⟩ }
    refine ⟨C', hg'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hK n)) 2), hlay,
      fun w ↦ ?_⟩
    change q.eval (baseInterp _) (fun j ↦ (Cn.inputLabels j).eval w) (pos gOut) =
      Cn.circuit.program.trace (baseInterp _) (fun j ↦ (Cn.inputLabels j).eval w)
        (Cn.circuit.outputs 0)
    rw [hgOut]
    exact (heval _ gOut).1
  choose C' hC'size hC'lay hC'eval using hbuild
  refine ⟨C', hC'size, hC'lay, fun w ↦ ?_⟩
  rw [hC'eval w.length]
  exact hrec w

/-- If `V` has a non-involution (`∃ M ∈ V, ∃ x : M, x ^ 2 ≠ 1`), then
`baseOfVariety (monoidsToLanguages V)` contains families computing `∧₂` and `∨₂` at arity `2`. -/
theorem exists_and2_or2_in_baseOfVariety {V : FiniteMonoidVariety}
    (hni : V.HasNonInvolution) :
    (∃ L_and ∈ (monoidsToLanguages V).langs Bool,
      langToBoolFunFamily L_and 2 = fun x ↦ x 0 && x 1) ∧
    (∃ L_or ∈ (monoidsToLanguages V).langs Bool,
      langToBoolFunFamily L_or 2 = fun x ↦ x 0 || x 1) := by
  obtain ⟨M, _, _, hMV, x, hx2⟩ := FiniteMonoidVariety.hasNonInvolution_iff.mp hni
  have hx1 : x ≠ 1 := fun h ↦ hx2 (by simp [h])
  by_cases hidem : x ^ 2 = x
  · let φAnd : FreeMonoid Bool →* M := FreeMonoid.lift fun b ↦ if b then 1 else x
    let L_and : Set (List Bool) := (φAnd ∘ ofList) ⁻¹' {1}
    let φOr : FreeMonoid Bool →* M := FreeMonoid.lift fun b ↦ if b then x else 1
    let L_or : Set (List Bool) := (φOr ∘ ofList) ⁻¹' {x}
    refine ⟨⟨L_and, mem_monoidsToLanguages_langs.mpr
          (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hMV, φAnd, {1}, rfl⟩), ?_⟩,
      ⟨L_or, mem_monoidsToLanguages_langs.mpr
          (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hMV, φOr, {x}, rfl⟩), ?_⟩⟩
    · funext v
      have hv : List.ofFn v = [v 0, v 1] := by simp [List.ofFn_succ]
      rw [Bool.eq_iff_iff, langToBoolFunFamily_eq_true_iff, hv]
      change φAnd (of (v 0) * of (v 1)) = 1 ↔ (v 0 && v 1) = true
      rw [map_mul]
      cases h0 : v 0 <;> cases h1 : v 1 <;>
        simp [φAnd, show x * x = x by simpa [sq] using hidem, hx1]
    · funext v
      have hv : List.ofFn v = [v 0, v 1] := by simp [List.ofFn_succ]
      rw [Bool.eq_iff_iff, langToBoolFunFamily_eq_true_iff, hv]
      change φOr (of (v 0) * of (v 1)) = x ↔ (v 0 || v 1) = true
      rw [map_mul]
      cases h0 : v 0 <;> cases h1 : v 1 <;>
        simp [φOr, show x * x = x by simpa [sq] using hidem, hx1.symm]
  · let φ : FreeMonoid Bool →* M := FreeMonoid.lift fun b ↦ if b then x else 1
    let L_and : Set (List Bool) := (φ ∘ ofList) ⁻¹' {x ^ 2}
    let L_or : Set (List Bool) := (φ ∘ ofList) ⁻¹' ({1}ᶜ)
    refine ⟨⟨L_and, mem_monoidsToLanguages_langs.mpr
          (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hMV, φ, {x ^ 2}, rfl⟩), ?_⟩,
      ⟨L_or, mem_monoidsToLanguages_langs.mpr
          (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hMV, φ, {1}ᶜ, rfl⟩), ?_⟩⟩
    · funext v
      have hv : List.ofFn v = [v 0, v 1] := by simp [List.ofFn_succ]
      rw [Bool.eq_iff_iff, langToBoolFunFamily_eq_true_iff, hv]
      change φ (of (v 0) * of (v 1)) = x ^ 2 ↔ (v 0 && v 1) = true
      rw [map_mul]
      cases h0 : v 0 <;> cases h1 : v 1 <;>
        simp [φ, sq, show x * x ≠ 1 by simpa [sq] using hx2,
          show x * x ≠ x by simpa [sq] using hidem, Ne.symm]
    · funext v
      have hv : List.ofFn v = [v 0, v 1] := by simp [List.ofFn_succ]
      rw [Bool.eq_iff_iff, langToBoolFunFamily_eq_true_iff, hv]
      change φ (of (v 0) * of (v 1)) ≠ 1 ↔ (v 0 || v 1) = true
      rw [map_mul]
      cases h0 : v 0 <;> cases h1 : v 1 <;>
        simp [φ, hx1, show x * x ≠ 1 by simpa [sq] using hx2]

private noncomputable def replaceAndOrLine {F : Base} {fAnd fOr : BoolFunFamily}
    {inputCount gateCount : ℕ}
    (line : Line (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount gateCount) :
    Line (baseSignature (F ∪ {GateOp.family fAnd, GateOp.family fOr})) inputCount gateCount := by
  classical
  rcases line with ⟨op, wires⟩
  cases op with
  | family f h k =>
    have hF : GateOp.family f ∈ F := by
      rcases h with h1 | h1 | h1
      · exact h1
      · exact GateOp.noConfusion h1
      · exact GateOp.noConfusion h1
    exact ⟨BaseOp.family f (Or.inl hF) k, wires⟩
  | fixed k f h =>
    by_cases hF : GateOp.fixed k f ∈ F
    · exact ⟨BaseOp.fixed k f (Or.inl hF), wires⟩
    · by_cases hA : GateOp.fixed k f = and2GateOp
      · exact ⟨BaseOp.family fAnd (Or.inr (Or.inl rfl)) k, wires⟩
      · exact ⟨BaseOp.family fOr (Or.inr (Or.inr rfl)) k, wires⟩

private noncomputable def replaceAndOrProg {F : Base} {fAnd fOr : BoolFunFamily}
    {inputCount : ℕ} :
    ∀ {g : ℕ}, Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g →
      Program (baseSignature (F ∪ {GateOp.family fAnd, GateOp.family fOr})) inputCount g
  | _, .empty => .empty
  | _, .gate p line => (replaceAndOrProg p).gate (replaceAndOrLine line)

private theorem replaceAndOrProg_eval {F : Base} {fAnd fOr : BoolFunFamily}
    (hfAnd : fAnd 2 = fun x ↦ x 0 && x 1) (hfOr : fOr 2 = fun x ↦ x 0 || x 1)
    {inputCount g : ℕ}
    (p : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g)
    (x : Fin inputCount → Bool) :
    (replaceAndOrProg (fAnd := fAnd) (fOr := fOr) p).eval (baseInterp _) x =
      p.eval (baseInterp _) x := by
  induction p with
  | empty => exact Subsingleton.elim _ _
  | gate p line ih =>
    funext idx
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · simp only [replaceAndOrProg, Program.eval_gate_last, ih]
      rcases line with ⟨op, wires⟩
      cases op with
      | family f h k =>
        rfl
      | fixed k f h =>
        unfold replaceAndOrLine
        by_cases hF : GateOp.fixed k f ∈ F
        · simp only [hF, ↓reduceDIte]
          rfl
        · simp only [hF, ↓reduceDIte]
          by_cases hA : GateOp.fixed k f = and2GateOp
          · simp only [hA, ↓reduceDIte]
            rcases GateOp.fixed.inj hA with ⟨rfl, hfeq⟩
            have hfeq' : f = fun y ↦ y 0 && y 1 := eq_of_heq hfeq
            subst hfeq'
            change fAnd 2 _ = _
            rw [hfAnd]
            rfl
          · simp only [hA, ↓reduceDIte]
            have hO : GateOp.fixed k f = or2GateOp := by
              rcases h with h1 | h1 | h1
              · exact (hF h1).elim
              · exact (hA h1).elim
              · exact h1
            rcases GateOp.fixed.inj hO with ⟨rfl, hfeq⟩
            have hfeq' : f = fun y ↦ y 0 || y 1 := eq_of_heq hfeq
            subst hfeq'
            change fOr 2 _ = _
            rw [hfOr]
            rfl
    · simp only [replaceAndOrProg, Program.eval_gate_castSucc, ih]

/-- Sharp repaired `lem:circuitlemma` (`paper_long.tex:538-540`): when `V` is commutative and
satisfies `HasNonInvolution`, constant-size circuits over `baseOfVariety` recognize the exact
same languages as constant-size layered circuits with bottom `baseOfVariety` gates and upper
`∧₂`/`∨₂` gates. -/
theorem lem_circuitlemma_iff {V : FiniteMonoidVariety} (hcomm : V.IsCommutative)
    (hni : V.HasNonInvolution) {A : Type} :
    InConstSizeCircuits A (baseOfVariety (monoidsToLanguages V)) =
      InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) := by
  apply subset_antisymm (lem_circuitlemma_mp hcomm)
  classical
  rintro L ⟨F, hFfin, hFsub, K, circuits, hsize, _, hrec⟩
  obtain ⟨⟨L_and, hLand, hfAnd⟩, ⟨L_or, hLor, hfOr⟩⟩ := exists_and2_or2_in_baseOfVariety hni
  let fAnd := langToBoolFunFamily L_and
  let fOr := langToBoolFunFamily L_or
  let F' : Base := F ∪ {GateOp.family fAnd, GateOp.family fOr}
  have hF'fin : F'.Finite := hFfin.union (Set.toFinite _)
  have hF'sub : F' ⊆ baseOfVariety (monoidsToLanguages V) := by
    rintro g (hg | rfl | rfl)
    · exact hFsub hg
    · exact ⟨L_and, hLand, rfl⟩
    · exact ⟨L_or, hLor, rfl⟩
  refine ⟨⟨F', hF'fin, hF'sub, fun n ↦
    { inputCount := (circuits n).inputCount
      inputLabels := (circuits n).inputLabels
      circuit := ⟨replaceAndOrProg (fAnd := fAnd) (fOr := fOr) (circuits n).circuit.program,
        (circuits n).circuit.outputs⟩
      outputIsGate := (circuits n).outputIsGate }⟩, ⟨K, fun n ↦ hsize n⟩, fun w ↦ ?_⟩
  have hev : (WordCircuit.eval
      { inputCount := (circuits w.length).inputCount
        inputLabels := (circuits w.length).inputLabels
        circuit := ⟨replaceAndOrProg (fAnd := fAnd) (fOr := fOr)
          (circuits w.length).circuit.program, (circuits w.length).circuit.outputs⟩
        outputIsGate := (circuits w.length).outputIsGate }
      (fun i ↦ w[i.1])) = (circuits w.length).eval (fun i ↦ w[i.1]) := by
    obtain ⟨gOut, hgOut⟩ := (circuits w.length).outputIsGate
    change (replaceAndOrProg (fAnd := fAnd) (fOr := fOr)
        (circuits w.length).circuit.program).trace (baseInterp _)
        (fun j ↦ ((circuits w.length).inputLabels j).eval fun i ↦ w[i.1])
        ((circuits w.length).circuit.outputs 0) =
      (circuits w.length).circuit.program.trace (baseInterp _)
        (fun j ↦ ((circuits w.length).inputLabels j).eval fun i ↦ w[i.1])
        ((circuits w.length).circuit.outputs 0)
    rw [hgOut, Program.trace_gateWire, Program.trace_gateWire,
      Program.gateFunction_apply, Program.gateFunction_apply]
    exact congrFun (replaceAndOrProg_eval hfAnd hfOr (circuits w.length).circuit.program _) gOut
  rw [hev]
  exact hrec w

end CircuitLemma

section Ab2Counterexample

/-- Counterexample language `L = {w ∈ Bool* | |w| ≥ 2 ∧ w[0] = true ∧ w[1] = true}` showing
that the literal converses of `lem:circuitlemma` (`paper_long.tex:538-540`) and `lem:taucircuit`
(`paper_long.tex:580-582`) fail on the nontrivial commutative variety `Ab₂`. -/
def langFirstTwoTrue : Set (List Bool) :=
  {w | 2 ≤ w.length ∧ w[0]? = some true ∧ w[1]? = some true}

/-- Membership characterization for `langFirstTwoTrue`. -/
theorem mem_langFirstTwoTrue_iff {w : List Bool} :
    w ∈ langFirstTwoTrue ↔ 2 ≤ w.length ∧ w[0]? = some true ∧ w[1]? = some true :=
  Iff.rfl

/-- Parity-sum invariant on 2-bit Boolean functions: a function `f : (Fin 2 → Bool) → Bool` is
`𝔽₂`-affine iff the XOR of its values on all 4 inputs is `false`. -/
private def IsAffine2 (f : (Fin 2 → Bool) → Bool) : Prop :=
  xor (xor (f ![false, false]) (f ![false, true]))
    (xor (f ![true, false]) (f ![true, true])) = false

private theorem isAffine2_const (b : Bool) : IsAffine2 (fun _ ↦ b) := by
  cases b <;> rfl

private theorem isAffine2_not {f : (Fin 2 → Bool) → Bool} (hf : IsAffine2 f) :
    IsAffine2 (fun w ↦ !f w) := by
  dsimp only [IsAffine2] at hf ⊢
  revert hf
  generalize f ![false, false] = a
  generalize f ![false, true] = b
  generalize f ![true, false] = c
  generalize f ![true, true] = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem isAffine2_xor {f g : (Fin 2 → Bool) → Bool}
    (hf : IsAffine2 f) (hg : IsAffine2 g) :
    IsAffine2 (fun w ↦ xor (f w) (g w)) := by
  dsimp only [IsAffine2] at hf hg ⊢
  revert hf hg
  generalize f ![false, false] = a1
  generalize f ![false, true] = b1
  generalize f ![true, false] = c1
  generalize f ![true, true] = d1
  generalize g ![false, false] = a2
  generalize g ![false, true] = b2
  generalize g ![true, false] = c2
  generalize g ![true, true] = d2
  cases a1 <;> cases b1 <;> cases c1 <;> cases d1 <;>
    cases a2 <;> cases b2 <;> cases c2 <;> cases d2 <;> decide

private theorem isAffine2_listXor : ∀ (l : List ((Fin 2 → Bool) → Bool)),
    (∀ f ∈ l, IsAffine2 f) → IsAffine2 (fun w ↦ l.foldr (fun f acc ↦ xor (f w) acc) false)
  | [], _ => isAffine2_const false
  | f :: tl, h =>
    isAffine2_xor (h f List.mem_cons_self)
      (isAffine2_listXor tl fun g hg ↦ h g (List.mem_cons_of_mem f hg))

/-- `langFirstTwoTrue` is not recognized by any constant-size circuit family over
`baseOfVariety (monoidsToLanguages varAb2)`. -/
theorem langFirstTwoTrue_not_in_constSize_ab2 :
    langFirstTwoTrue ∉ InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varAb2)) := by
  classical
  rintro ⟨C, _, hrec⟩
  let C2 := C.circuits 2
  have hinp : ∀ j : Fin C2.inputCount,
      IsAffine2 (fun w : Fin 2 → Bool ↦ (C2.inputLabels j).eval w) := by
    intro j
    cases hlbl : C2.inputLabels j with
    | const b => exact isAffine2_const b
    | mem i S =>
      have hxor4 : ∀ a b : Bool, (a ^^ a ^^ (b ^^ b)) = false := by decide
      have hxor4' : ∀ a b : Bool, (a ^^ b ^^ (a ^^ b)) = false := by decide
      fin_cases i
      · change IsAffine2 (fun w ↦ decide (w 0 ∈ S))
        unfold IsAffine2
        simp only [Matrix.cons_val_zero]
        exact hxor4 _ _
      · change IsAffine2 (fun w ↦ decide (w 1 ∈ S))
        unfold IsAffine2
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hxor4' _ _
  have hgate_affine : ∀ (L : Set (List Bool)), L ∈ (monoidsToLanguages varAb2).langs Bool →
      ∀ (k : ℕ) (args : Fin k → (Fin 2 → Bool) → Bool),
        (∀ i, IsAffine2 (args i)) →
        IsAffine2 (fun w ↦ langToBoolFunFamily L k (fun i ↦ args i w)) := by
    intro L hL k args hargs
    obtain ⟨M, _, _, hMab2', φ, S, rfl⟩ :=
      FiniteMonoidVariety.recognizedBy_iff.mp (mem_monoidsToLanguages_langs.mp hL)
    have hMab2 := mem_varAb2_iff.mp hMab2'
    have hφ_eval : ∀ (v : Fin k → Bool),
        φ (ofList (List.ofFn v)) =
          φ (of false) ^ k * (φ (of false) * φ (of true)) ^
            ((List.finRange k).foldr (fun i acc ↦ xor (v i) acc) false).toNat := by
      intro v
      have hcomm := hMab2.1
      have hsq := hMab2.2
      have hprod : ∀ {k' : ℕ} (v' : Fin k' → Bool),
          φ (ofList (List.ofFn v')) =
            φ (of false) ^ k' *
              (if (List.finRange k').foldr (fun i acc ↦ xor (v' i) acc) false then
                φ (of false) * φ (of true) else 1) := by
        intro k' v'
        induction k' with
        | zero => simp
        | succ k' ih =>
          rw [List.ofFn_succ]
          change φ (of (v' 0) * ofList (List.ofFn (v' ∘ Fin.succ))) = _
          rw [map_mul, ih (v' ∘ Fin.succ), List.finRange_succ, List.foldr_cons, List.foldr_map]
          dsimp only [Function.comp_apply]
          have h0sq : φ (of false) * φ (of false) = 1 := by simpa [sq] using hsq (φ (of false))
          have h1sq : φ (of true) * φ (of true) = 1 := by simpa [sq] using hsq (φ (of true))
          have hstep : ∀ (b p : Bool),
              φ (of b) * (φ (of false) ^ k' * (if p then φ (of false) * φ (of true) else 1)) =
                φ (of false) ^ (k' + 1) *
                  (if b ^^ p then φ (of false) * φ (of true) else 1) := by
            intro b p
            cases b <;> cases p
            · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, mul_one, pow_succ']
            · simp only [Bool.false_xor, ↓reduceIte, pow_succ', mul_assoc]
            · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one,
                pow_succ']
              calc
                φ (of true) * φ (of false) ^ k'
                    = 1 * (φ (of true) * φ (of false) ^ k') := (one_mul _).symm
                _ = (φ (of false) * φ (of false)) * (φ (of true) * φ (of false) ^ k') := by
                    rw [h0sq]
                _ = φ (of false) * φ (of false) ^ k' * (φ (of false) * φ (of true)) := by
                    simp only [mul_assoc]
                    congr 1
                    rw [hcomm (φ (of false)) (φ (of true) * φ (of false) ^ k'),
                      hcomm (φ (of true)) (φ (of false) ^ k'), mul_assoc,
                      hcomm (φ (of true)) (φ (of false))]
            · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one,
                pow_succ']
              rw [← mul_assoc (φ (of true)), hcomm (φ (of true)) (φ (of false) ^ k'),
                mul_assoc, ← mul_assoc (φ (of true)) (φ (of false)),
                hcomm (φ (of true)) (φ (of false)), mul_assoc (φ (of false)),
                h1sq, mul_one, hcomm (φ (of false) ^ k') (φ (of false))]
          exact hstep (v' 0) ((List.finRange k').foldr (fun i acc ↦ v' i.succ ^^ acc) false)
      rw [hprod v]
      cases (List.finRange k).foldr (fun i acc ↦ xor (v i) acc) false <;> simp
    let parFun : (Fin 2 → Bool) → Bool :=
      fun w ↦ ((List.finRange k).map args).foldr (fun f acc ↦ xor (f w) acc) false
    have hparAff : IsAffine2 parFun :=
      isAffine2_listXor _ (fun f hf ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        exact hargs i)
    have hpar_eq : ∀ w : Fin 2 → Bool,
        parFun w = (List.finRange k).foldr (fun i acc ↦ xor (args i w) acc) false := fun w ↦ by
      simp [parFun, List.foldr_map]
    let b0 : Bool := decide (φ (of false) ^ k ∈ S)
    let b1 : Bool := decide (φ (of false) ^ k * (φ (of false) * φ (of true)) ∈ S)
    have hval : (fun w ↦ langToBoolFunFamily ((φ ∘ ofList) ⁻¹' S) k (fun i ↦ args i w)) =
        fun w ↦ if parFun w then b1 else b0 := by
      funext w
      simp only [langToBoolFunFamily, mem_preimage, Function.comp_apply, hφ_eval, ← hpar_eq w]
      cases parFun w <;> simp [b0, b1]
    rw [hval]
    cases hb0 : b0 <;> cases hb1 : b1
    · simpa using isAffine2_const false
    · simpa using hparAff
    · simpa using isAffine2_not hparAff
    · simpa using isAffine2_const true
  have hprog : ∀ {g : ℕ} (p : Program (baseSignature C.subbase) C2.inputCount g),
      ∀ i : Fin g, IsAffine2 (fun w ↦ p.eval (baseInterp C.subbase)
        (fun j ↦ (C2.inputLabels j).eval w) i) := by
    intro g p
    induction p with
    | empty => intro i; exact Fin.elim0 i
    | gate p line ih =>
      intro i
      refine Fin.lastCases ?_ (fun j ↦ by simpa only [Program.eval_gate_castSucc] using ih j) i
      simp only [Program.eval_gate_last]
      have hsub := C.subbase_subset line.op.gateOp_mem
      obtain ⟨L_op, hLopMem, hLopEq⟩ := hsub
      rcases line with ⟨op, wires⟩
      cases op with
      | fixed _ _ _ => exact GateOp.noConfusion hLopEq
      | family f _ k =>
        cases GateOp.family.inj hLopEq
        refine hgate_affine L_op hLopMem k _ fun a ↦ ?_
        cases hw : wires a with
        | input inp =>
          convert hinp inp using 1
          funext w
          change Wire.elim _ _ (wires a) = _
          rw [hw]; rfl
        | gate gp =>
          convert ih gp using 1
          funext w
          change Wire.elim _ _ (wires a) = _
          rw [hw]; rfl
  obtain ⟨gOut, hgOut⟩ := C2.outputIsGate
  have hC2aff : IsAffine2 C2.eval := by
    have h := hprog C2.circuit.program gOut
    have hEq : C2.eval = fun w ↦ C2.circuit.program.eval (baseInterp C.subbase)
        (fun j ↦ (C2.inputLabels j).eval w) gOut := by
      funext w
      change C2.circuit.program.trace (baseInterp C.subbase)
        (fun j ↦ (C2.inputLabels j).eval w) (C2.circuit.outputs 0) = _
      rw [hgOut, Program.trace_gateWire, Program.gateFunction_apply]
    rwa [hEq]
  have hval : ∀ b0 b1 : Bool, C2.eval ![b0, b1] = (b0 && b1) := by
    intro b0 b1
    have hr := hrec [b0, b1]
    have hvec : (fun i : Fin [b0, b1].length ↦ ([b0, b1])[i.1]) = ![b0, b1] := by
      funext i; fin_cases i <;> rfl
    rw [hvec] at hr
    change C2.eval ![b0, b1] = true ↔ [b0, b1] ∈ langFirstTwoTrue at hr
    rw [Bool.eq_iff_iff, hr]
    cases b0 <;> cases b1 <;> simp [langFirstTwoTrue]
  unfold IsAffine2 at hC2aff
  simp only [hval] at hC2aff
  exact Bool.noConfusion hC2aff

/-- Counterexample to the literal converse of `lem:circuitlemma` (`paper_long.tex:538-540`)
on the nontrivial commutative variety `Ab₂`. -/
theorem lem_circuitlemma_counterexample_ab2 :
    langFirstTwoTrue ∈ InConstSizeLayeredCircuits Bool (baseOfVariety (monoidsToLanguages varAb2)) ∧
    langFirstTwoTrue ∉ InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varAb2)) := by
  refine ⟨?_, langFirstTwoTrue_not_in_constSize_ab2⟩
  have _ : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  let φ2 : FreeMonoid Bool →* Multiplicative (ZMod 2) :=
    FreeMonoid.lift fun b ↦ if b then Multiplicative.ofAdd (1 : ZMod 2) else 1
  have hZ2 : varAb2.mem (Multiplicative (ZMod 2)) :=
    mem_varAb2_iff.mpr ⟨fun x y ↦ mul_comm x y, fun x ↦ by
      have : ∀ a : ZMod 2, a + a = 0 := by decide
      rw [sq]
      change Multiplicative.ofAdd (Multiplicative.toAdd x + Multiplicative.toAdd x) = 1
      rw [this]; rfl⟩
  let L_id : Set (List Bool) := (φ2 ∘ ofList) ⁻¹' {Multiplicative.ofAdd (1 : ZMod 2)}
  have hLid : L_id ∈ (monoidsToLanguages varAb2).langs Bool :=
    mem_monoidsToLanguages_langs.mpr
      (FiniteMonoidVariety.recognizedBy_iff.mpr
        ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, hZ2, φ2, _, rfl⟩)
  let gId : GateOp := GateOp.family (langToBoolFunFamily L_id)
  let F : Base := {gId}
  have hFfin : F.Finite := Set.finite_singleton gId
  have hFsub : F ⊆ baseOfVariety (monoidsToLanguages varAb2) := by
    rintro _ rfl; exact ⟨L_id, hLid, rfl⟩
  let opId : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
    BaseOp.family (langToBoolFunFamily L_id) (Or.inl rfl) 1
  let circGe2 : ∀ (n : ℕ), 2 ≤ n → WordCircuit Bool (F ∪ {and2GateOp, or2GateOp}) n := fun n h2 ↦
    let p : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) 2 3 :=
      Program.empty
        |>.gate ⟨opId, fun _ ↦ Wire.input ⟨0, by omega⟩⟩
        |>.gate ⟨opId, fun _ ↦ Wire.input ⟨1, by omega⟩⟩
        |>.gate ⟨and2BaseOp F, fun j ↦ match j with
          | ⟨0, _⟩ => Wire.gate ⟨0, by omega⟩
          | ⟨1, _⟩ => Wire.gate ⟨1, by omega⟩⟩
    { inputCount := 2
      inputLabels := fun j ↦ match j with
        | ⟨0, _⟩ => InputLabel.mem ⟨0, by omega⟩ {true}
        | ⟨1, _⟩ => InputLabel.mem ⟨1, by omega⟩ {true}
      circuit := ⟨p, fun _ ↦ Wire.gate ⟨2, Nat.lt_succ_self 2⟩⟩
      outputIsGate := ⟨⟨2, Nat.lt_succ_self 2⟩, rfl⟩ }
  let circLt2 : ∀ (n : ℕ), WordCircuit Bool (F ∪ {and2GateOp, or2GateOp}) n := fun _ ↦
    let p : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) 1 1 :=
      Program.empty |>.gate ⟨opId, fun _ ↦ Wire.input ⟨0, by omega⟩⟩
    { inputCount := 1
      inputLabels := fun _ ↦ InputLabel.const false
      circuit := ⟨p, fun _ ↦ Wire.gate ⟨0, Nat.lt_succ_self 0⟩⟩
      outputIsGate := ⟨⟨0, Nat.lt_succ_self 0⟩, rfl⟩ }
  let mkCirc : ∀ n : ℕ, WordCircuit Bool (F ∪ {and2GateOp, or2GateOp}) n := fun n ↦
    if h2 : 2 ≤ n then circGe2 n h2 else circLt2 n
  refine ⟨F, hFfin, hFsub, 3, mkCirc, fun n ↦ ?_, fun n ↦ ?_, fun w ↦ ?_⟩
  · by_cases h2 : 2 ≤ n
    · have hmk : mkCirc n = circGe2 n h2 := by simp [mkCirc, h2]
      rw [hmk]
      exact le_rfl
    · have hmk : mkCirc n = circLt2 n := by simp [mkCirc, h2]
      rw [hmk]
      change 1 ≤ 3
      decide
  · by_cases h2 : 2 ≤ n
    · have hmk : mkCirc n = circGe2 n h2 := by simp [mkCirc, h2]
      rw [hmk]
      exact ⟨⟨⟨trivial, Or.inl ⟨rfl, fun _ ↦ ⟨_, rfl⟩⟩⟩,
        Or.inl ⟨rfl, fun _ ↦ ⟨_, rfl⟩⟩⟩,
        Or.inr ⟨Or.inl rfl, fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩⟩⟩
    · have hmk : mkCirc n = circLt2 n := by simp [mkCirc, h2]
      rw [hmk]
      exact ⟨trivial, Or.inl ⟨rfl, fun _ ↦ ⟨_, rfl⟩⟩⟩
  · have hid1 : ∀ b : Bool, langToBoolFunFamily L_id 1 (fun _ ↦ b) = b := by
      intro b
      rw [Bool.eq_iff_iff, langToBoolFunFamily_eq_true_iff]
      change φ2 (of b) = Multiplicative.ofAdd (1 : ZMod 2) ↔ b = true
      cases b <;> decide
    by_cases h2 : 2 ≤ w.length
    · have hmk : mkCirc w.length = circGe2 w.length h2 := by simp [mkCirc, h2]
      rw [hmk]
      change (langToBoolFunFamily L_id 1 (fun _ ↦ (InputLabel.mem ⟨0, by omega⟩ {true}).eval _) &&
        langToBoolFunFamily L_id 1 (fun _ ↦ (InputLabel.mem ⟨1, by omega⟩ {true}).eval _)) = true ↔
        w ∈ langFirstTwoTrue
      rw [hid1, hid1]
      cases w with
      | nil => simp at h2
      | cons a tl =>
        cases tl with
        | nil => simp at h2
        | cons b tl' =>
          cases a <;> cases b <;> simp [InputLabel.eval, langFirstTwoTrue]
    · have hmk : mkCirc w.length = circLt2 w.length := by simp [mkCirc, h2]
      rw [hmk]
      change langToBoolFunFamily L_id 1 (fun _ ↦ false) = true ↔ w ∈ langFirstTwoTrue
      rw [hid1]
      simp [langFirstTwoTrue, h2]

end Ab2Counterexample

end Papers.arxiv_1510_04849
