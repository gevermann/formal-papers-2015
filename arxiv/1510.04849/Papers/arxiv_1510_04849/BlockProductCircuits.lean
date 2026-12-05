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

public import Papers.arxiv_1510_04849.BlockProduct

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Backward Inclusion of `lem:taucircuit` and Exact Circuit–Block-Product Equivalence

This module completes Section 4 of Czarnetzki and Krebs, *Using Duality in Circuit Complexity*
(`arXiv:1510.04849`), proving that `(𝒱 ⊡ P_arb)_A` is contained in constant-size layered circuits
and establishing the sharp equivalence `lem_taucircuit_iff` under `HasNonInvolution`.

## Main results

* `blockProduct_subset_layeredCircuits`: backward inclusion of `lem:taucircuit` into layered
  circuits (`paper_long.tex:587-588`).
* `lem_taucircuit_iff`: sharp equivalence between constant-size circuits over `baseOfVariety` and
  `(monoidsToLanguages V ⊡ P_arb)_A` for commutative `V` with `HasNonInvolution`
  (`paper_long.tex:580-582`).
-/

public section

namespace Papers.arxiv_1510_04849

open Set Cslib.Circuits FreeMonoid

section BackwardTauCircuit

private noncomputable def dualLine {F : Base} (langOf : F → Set (List Bool))
    {inputCount gateCount : ℕ} :
    Line (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount gateCount →
    Line (baseSignature (Set.range (fun g : F ↦ GateOp.family (langToBoolFunFamily (langOf g)ᶜ)) ∪
      {and2GateOp, or2GateOp})) inputCount gateCount
  | ⟨.family f h k, wires⟩ =>
    have hF : GateOp.family f ∈ F := by
      rcases h with h1 | h1 | h1
      · exact h1
      · exact GateOp.noConfusion h1
      · exact GateOp.noConfusion h1
    ⟨BaseOp.family (langToBoolFunFamily (langOf ⟨GateOp.family f, hF⟩)ᶜ)
      (Or.inl ⟨⟨GateOp.family f, hF⟩, rfl⟩) k, wires⟩
  | ⟨.fixed 2 f h, wires⟩ => by
    classical
    exact if hA : GateOp.fixed 2 f = and2GateOp then
      ⟨BaseOp.fixed 2 (fun x ↦ x 0 || x 1) (Or.inr (Or.inr rfl)), wires⟩
    else if hO : GateOp.fixed 2 f = or2GateOp then
      ⟨BaseOp.fixed 2 (fun x ↦ x 0 && x 1) (Or.inr (Or.inl rfl)), wires⟩
    else
      have hF : GateOp.fixed 2 f ∈ F := by
        rcases h with h1 | h1 | h1
        · exact h1
        · exact (hA h1).elim
        · exact (hO h1).elim
      ⟨BaseOp.family (langToBoolFunFamily (langOf ⟨GateOp.fixed 2 f, hF⟩)ᶜ)
        (Or.inl ⟨⟨GateOp.fixed 2 f, hF⟩, rfl⟩) 2, wires⟩
  | ⟨.fixed 0 f h, wires⟩ =>
    have hF : GateOp.fixed 0 f ∈ F := by
      rcases h with h1 | h1 | h1
      · exact h1
      · exact absurd (GateOp.fixed.inj h1).1 (by omega)
      · exact absurd (GateOp.fixed.inj h1).1 (by omega)
    ⟨BaseOp.family (langToBoolFunFamily (langOf ⟨GateOp.fixed 0 f, hF⟩)ᶜ)
      (Or.inl ⟨⟨GateOp.fixed 0 f, hF⟩, rfl⟩) 0, wires⟩
  | ⟨.fixed 1 f h, wires⟩ =>
    have hF : GateOp.fixed 1 f ∈ F := by
      rcases h with h1 | h1 | h1
      · exact h1
      · exact absurd (GateOp.fixed.inj h1).1 (by omega)
      · exact absurd (GateOp.fixed.inj h1).1 (by omega)
    ⟨BaseOp.family (langToBoolFunFamily (langOf ⟨GateOp.fixed 1 f, hF⟩)ᶜ)
      (Or.inl ⟨⟨GateOp.fixed 1 f, hF⟩, rfl⟩) 1, wires⟩
  | ⟨.fixed (k + 3) f h, wires⟩ =>
    have hF : GateOp.fixed (k + 3) f ∈ F := by
      rcases h with h1 | h1 | h1
      · exact h1
      · exact absurd (GateOp.fixed.inj h1).1 (by omega)
      · exact absurd (GateOp.fixed.inj h1).1 (by omega)
    ⟨BaseOp.family (langToBoolFunFamily (langOf ⟨GateOp.fixed (k + 3) f, hF⟩)ᶜ)
      (Or.inl ⟨⟨GateOp.fixed (k + 3) f, hF⟩, rfl⟩) (k + 3), wires⟩

private theorem dualLine_and2 {F : Base} (langOf : F → Set (List Bool)) {inC gC : ℕ}
    {f : BoolFun 2} {h : GateOp.fixed 2 f ∈ F ∪ {and2GateOp, or2GateOp}}
    (hA : GateOp.fixed 2 f = and2GateOp) (wires : Fin 2 → Wire inC gC) :
    dualLine langOf ⟨BaseOp.fixed 2 f h, wires⟩ =
      ⟨BaseOp.fixed 2 (fun x ↦ x 0 || x 1) (Or.inr (Or.inr rfl)), wires⟩ := by
  simp only [dualLine, hA, ↓reduceDIte]

private theorem dualLine_or2 {F : Base} (langOf : F → Set (List Bool)) {inC gC : ℕ}
    {f : BoolFun 2} {h : GateOp.fixed 2 f ∈ F ∪ {and2GateOp, or2GateOp}}
    (hO : GateOp.fixed 2 f = or2GateOp) (wires : Fin 2 → Wire inC gC) :
    dualLine langOf ⟨BaseOp.fixed 2 f h, wires⟩ =
      ⟨BaseOp.fixed 2 (fun x ↦ x 0 && x 1) (Or.inr (Or.inl rfl)), wires⟩ := by
  have hne : or2GateOp ≠ and2GateOp := fun heq ↦
    Bool.noConfusion (congrFun (eq_of_heq (GateOp.fixed.inj heq).2) ![true, false])
  simp only [dualLine, hO, hne, ↓reduceDIte]

private noncomputable def dualProg {F : Base} (langOf : F → Set (List Bool)) {inputCount : ℕ} :
    ∀ {g : ℕ}, Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g →
      Program (baseSignature (Set.range
        (fun g : F ↦ GateOp.family (langToBoolFunFamily (langOf g)ᶜ)) ∪
        {and2GateOp, or2GateOp})) inputCount g
  | _, .empty => .empty
  | _, .gate p line => (dualProg langOf p).gate (dualLine langOf line)

private def liftLine {Fi F : Base} (hsub : Fi ⊆ F) {in1 in2 g1 g2 : ℕ}
    (wMap : Wire in1 g1 → Wire in2 g2) :
    Line (baseSignature (Fi ∪ {and2GateOp, or2GateOp})) in1 g1 →
    Line (baseSignature (F ∪ {and2GateOp, or2GateOp})) in2 g2
  | ⟨.fixed k f h, wires⟩ =>
    ⟨.fixed k f (h.elim (fun h1 ↦ Or.inl (hsub h1)) Or.inr), wMap ∘ wires⟩
  | ⟨.family f h k, wires⟩ =>
    ⟨.family f (h.elim (fun h1 ↦ Or.inl (hsub h1)) Or.inr) k, wMap ∘ wires⟩

private def liftProg {Fi F : Base} (hsub : Fi ⊆ F) {in1 in2 : ℕ}
    (inMap : Fin in1 → Fin in2) :
    ∀ {g : ℕ}, Program (baseSignature (Fi ∪ {and2GateOp, or2GateOp})) in1 g →
      Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) in2 g
  | _, .empty => .empty
  | _, .gate p line => (liftProg hsub inMap p).gate (liftLine hsub (Wire.mapInputs inMap) line)

private def appendProg {Fi F : Base} (hsub : Fi ⊆ F) {in1 in2 g1 : ℕ}
    (inMap : Fin in1 → Fin in2)
    (base : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) in2 g1) :
    ∀ {g2 : ℕ}, Program (baseSignature (Fi ∪ {and2GateOp, or2GateOp})) in1 g2 →
      Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) in2 (g1 + g2)
  | _, .empty => base
  | _, .gate p line =>
    (appendProg hsub inMap base p).gate
      (liftLine hsub (fun w ↦ match w with
        | Wire.input i => Wire.input (inMap i)
        | Wire.gate j => Wire.gate (Fin.natAdd g1 j)) line)

/-- Closure of `InConstSizeLayeredCircuits A (baseOfVariety 𝒱)` under Boolean operations
(complement, union, intersection, `∅`). -/
private theorem inConstSizeLayeredCircuits_boolean_closure {V : FiniteMonoidVariety}
    {A : Type} :
    ∃ B : BooleanSubalgebra (Set (List A)),
      (B : Set (Set (List A))) =
        InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) := by
  classical
  have hbot : (∅ : Set (List A)) ∈
      InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) := by
    let g0 : GateOp := GateOp.family (langToBoolFunFamily ∅)
    let F : Base := {g0}
    let op0 : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
      BaseOp.family (langToBoolFunFamily ∅) (Or.inl rfl) 0
    rw [mem_inConstSizeLayeredCircuits_iff]
    refine ⟨F, Set.finite_singleton g0,
      (by
        rintro _ rfl
        exact mem_baseOfVariety_iff.mpr ⟨∅, ((monoidsToLanguages V).langs Bool).bot_mem, rfl⟩),
      1, fun n ↦
        { inputCount := 0
          inputLabels := Fin.elim0
          circuit := ⟨Program.empty.gate ⟨op0, Fin.elim0⟩,
            fun _ ↦ Wire.gate (Fin.last 0)⟩
          outputIsGate := ⟨Fin.last 0, rfl⟩ },
      fun _ ↦ le_rfl,
      fun _ ↦ (isLayeredProgram_gate ..).mpr
        ⟨isLayeredProgram_empty, (isLayeredLine_iff _).mpr (Or.inl ⟨rfl, fun j ↦ Fin.elim0 j⟩)⟩,
      fun w ↦ by
        change (Program.empty.gate ⟨op0, Fin.elim0⟩).eval (baseInterp _) _ (Fin.last 0) = true ↔ _
        rw [Program.eval_gate_last]
        change langToBoolFunFamily ∅ 0 _ = true ↔ w ∈ (∅ : Set (List A))
        exact (langToBoolFunFamily_eq_true_iff ∅ _).trans (by simp)⟩
  have hcompl : ∀ L ∈ InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)),
      Lᶜ ∈ InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) := by
    intro L hL
    obtain ⟨F, hFfin, hFsub, K, circuits, hsize, hlay, hrec⟩ :=
      mem_inConstSizeLayeredCircuits_iff.mp hL
    choose langOf hlangMem hlangEq using fun g : F ↦ mem_baseOfVariety_iff.mp (hFsub g.2)
    let F' : Base := Set.range (fun g : F ↦ GateOp.family (langToBoolFunFamily (langOf g)ᶜ))
    have _ : Finite F := hFfin.to_subtype
    have hF'fin : F'.Finite := Set.finite_range _
    have hF'sub : F' ⊆ baseOfVariety (monoidsToLanguages V) := by
      rintro _ ⟨g, rfl⟩
      exact mem_baseOfVariety_iff.mpr
        ⟨(langOf g)ᶜ, (monoidsToLanguages V).langs Bool |>.compl_mem (hlangMem g), rfl⟩
    have hdual_lay : ∀ {inputCount g : ℕ}
        (p : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g),
        IsLayeredProgram p → IsLayeredProgram (dualProg langOf p) := by
      intro inputCount g p hp
      induction p with
      | empty => exact isLayeredProgram_empty
      | gate p line ih =>
        rw [isLayeredProgram_gate] at hp
        rw [dualProg, isLayeredProgram_gate]
        refine ⟨ih hp.1, (isLayeredLine_iff _).mpr ?_⟩
        rcases line with ⟨op, wires⟩
        rcases (isLayeredLine_iff _).mp hp.2 with ⟨hF, hw⟩ | ⟨hor, hw⟩
        · cases op with
          | family f h k =>
            exact Or.inl ⟨⟨⟨GateOp.family f, hF⟩, rfl⟩, hw⟩
          | fixed k f h =>
            have hEq := hlangEq ⟨GateOp.fixed k f, hF⟩
            exact GateOp.noConfusion hEq
        · cases op with
          | family f h k =>
            rcases hor with h1 | h1 <;> exact GateOp.noConfusion h1
          | fixed k f h =>
            rcases hor with hA | hO
            · change GateOp.fixed k f = and2GateOp at hA
              rcases GateOp.fixed.inj hA with ⟨rfl, _⟩
              rw [dualLine_and2 langOf hA wires]
              exact Or.inr ⟨Or.inr rfl, fun j ↦ hw j⟩
            · change GateOp.fixed k f = or2GateOp at hO
              rcases GateOp.fixed.inj hO with ⟨rfl, _⟩
              rw [dualLine_or2 langOf hO wires]
              exact Or.inr ⟨Or.inl rfl, fun j ↦ hw j⟩
    have hdual_eval : ∀ {inputCount g : ℕ}
        (p : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) inputCount g),
        IsLayeredProgram p → ∀ (x : Fin inputCount → Bool) (i : Fin g),
          (dualProg langOf p).eval (baseInterp _) x i = !p.eval (baseInterp _) x i := by
      intro inputCount g p hp x
      induction p with
      | empty => intro i; exact Fin.elim0 i
      | gate p line ih =>
        intro i
        rw [isLayeredProgram_gate] at hp
        refine Fin.lastCases ?_ (fun j ↦ by
          simp only [dualProg, Program.eval_gate_castSucc]; exact ih hp.1 j) i
        simp only [dualProg, Program.eval_gate_last]
        rcases line with ⟨op, wires⟩
        rcases (isLayeredLine_iff _).mp hp.2 with ⟨hF, hw⟩ | ⟨hor, hw⟩
        · cases op with
          | family f h k =>
            have hfeq : f = langToBoolFunFamily (langOf ⟨GateOp.family f, hF⟩) :=
              GateOp.family.inj (hlangEq ⟨GateOp.family f, hF⟩)
            have harg : (Wire.elim x ((dualProg langOf p).eval (baseInterp _) x) ∘ wires) =
                (Wire.elim x (p.eval (baseInterp _) x) ∘ wires) := by
              funext j
              obtain ⟨inp, hinp⟩ := hw j
              change wires j = Wire.input inp at hinp
              simp only [Function.comp_apply, hinp, Wire.elim]
            change langToBoolFunFamily (langOf ⟨GateOp.family f, hF⟩)ᶜ k
                (Wire.elim x ((dualProg langOf p).eval (baseInterp _) x) ∘ wires) =
              !(f k (Wire.elim x (p.eval (baseInterp _) x) ∘ wires))
            have harg_rw : langToBoolFunFamily (langOf ⟨GateOp.family f, hF⟩)ᶜ k
                (Wire.elim x ((dualProg langOf p).eval (baseInterp _) x) ∘ wires) =
                langToBoolFunFamily (langOf ⟨GateOp.family f, hF⟩)ᶜ k
                  (Wire.elim x (p.eval (baseInterp _) x) ∘ wires) :=
              congrArg _ harg
            rw [harg_rw, show f k (Wire.elim x (p.eval (baseInterp _) x) ∘ wires) =
              langToBoolFunFamily (langOf ⟨GateOp.family f, hF⟩) k
                (Wire.elim x (p.eval (baseInterp _) x) ∘ wires) from
              congrFun (congrFun hfeq k) _]
            rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff]
            exact (langToBoolFunFamily_eq_true_iff _ _).trans
              (not_congr (langToBoolFunFamily_eq_true_iff _ _)).symm
          | fixed k f h =>
            exact GateOp.noConfusion (hlangEq ⟨GateOp.fixed k f, hF⟩)
        · cases op with
          | family f h k =>
            rcases hor with h1 | h1 <;> exact GateOp.noConfusion h1
          | fixed k f h =>
            rcases hor with hA | hO
            · change GateOp.fixed k f = and2GateOp at hA
              rcases GateOp.fixed.inj hA with ⟨rfl, hfeq⟩
              have hfeq' : f = fun y ↦ y 0 && y 1 := eq_of_heq hfeq
              rw [dualLine_and2 langOf hA wires]
              obtain ⟨gp0, hgp0⟩ := hw ⟨0, Nat.zero_lt_two⟩
              obtain ⟨gp1, hgp1⟩ := hw ⟨1, Nat.one_lt_two⟩
              change wires ⟨0, Nat.zero_lt_two⟩ = Wire.gate gp0 at hgp0
              change wires ⟨1, Nat.one_lt_two⟩ = Wire.gate gp1 at hgp1
              change (Wire.elim x _ (wires ⟨0, Nat.zero_lt_two⟩) ||
                  Wire.elim x _ (wires ⟨1, Nat.one_lt_two⟩)) =
                !(f (Wire.elim x _ ∘ wires))
              rw [show f (Wire.elim x _ ∘ wires) =
                (Wire.elim x _ (wires ⟨0, Nat.zero_lt_two⟩) &&
                  Wire.elim x _ (wires ⟨1, Nat.one_lt_two⟩)) from congrFun hfeq' _]
              simp only [hgp0, hgp1, Wire.elim, ih hp.1 gp0, ih hp.1 gp1, Bool.not_and]
            · change GateOp.fixed k f = or2GateOp at hO
              rcases GateOp.fixed.inj hO with ⟨rfl, hfeq⟩
              have hfeq' : f = fun y ↦ y 0 || y 1 := eq_of_heq hfeq
              rw [dualLine_or2 langOf hO wires]
              obtain ⟨gp0, hgp0⟩ := hw ⟨0, Nat.zero_lt_two⟩
              obtain ⟨gp1, hgp1⟩ := hw ⟨1, Nat.one_lt_two⟩
              change wires ⟨0, Nat.zero_lt_two⟩ = Wire.gate gp0 at hgp0
              change wires ⟨1, Nat.one_lt_two⟩ = Wire.gate gp1 at hgp1
              change (Wire.elim x _ (wires ⟨0, Nat.zero_lt_two⟩) &&
                  Wire.elim x _ (wires ⟨1, Nat.one_lt_two⟩)) =
                !(f (Wire.elim x _ ∘ wires))
              rw [show f (Wire.elim x _ ∘ wires) =
                (Wire.elim x _ (wires ⟨0, Nat.zero_lt_two⟩) ||
                  Wire.elim x _ (wires ⟨1, Nat.one_lt_two⟩)) from congrFun hfeq' _]
              simp only [hgp0, hgp1, Wire.elim, ih hp.1 gp0, ih hp.1 gp1, Bool.not_or]
    rw [mem_inConstSizeLayeredCircuits_iff]
    refine ⟨F', hF'fin, hF'sub, K, fun n ↦
      { inputCount := (circuits n).inputCount
        inputLabels := (circuits n).inputLabels
        circuit := ⟨dualProg langOf (circuits n).circuit.program, (circuits n).circuit.outputs⟩
        outputIsGate := (circuits n).outputIsGate },
      fun n ↦ hsize n, fun n ↦ hdual_lay _ (hlay n), fun w ↦ ?_⟩
    obtain ⟨gOut, hgOut⟩ := (circuits w.length).outputIsGate
    let C' : WordCircuit A (F' ∪ {and2GateOp, or2GateOp}) w.length :=
      { inputCount := (circuits w.length).inputCount
        inputLabels := (circuits w.length).inputLabels
        circuit := ⟨dualProg langOf (circuits w.length).circuit.program,
          (circuits w.length).circuit.outputs⟩
        outputIsGate := (circuits w.length).outputIsGate }
    have hev : C'.eval (fun i ↦ w[i.1]) = !(circuits w.length).eval (fun i ↦ w[i.1]) := by
      rw [WordCircuit.eval_eq_program_eval C' hgOut,
        WordCircuit.eval_eq_program_eval (circuits w.length) hgOut]
      exact hdual_eval _ (hlay w.length) _ gOut
    rw [hev, Bool.not_eq_true', Bool.eq_false_iff, mem_compl_iff]
    exact not_congr (hrec w)
  have hbin : ∀ (isAnd : Bool) {L₁ L₂ : Set (List A)},
      L₁ ∈ InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) →
      L₂ ∈ InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) →
      {w : List A | (if isAnd then decide (w ∈ L₁) && decide (w ∈ L₂)
        else decide (w ∈ L₁) || decide (w ∈ L₂)) = true} ∈
        InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) := by
    intro isAnd L₁ L₂ hL₁ hL₂
    obtain ⟨F₁, hF₁fin, hF₁sub, K₁, C₁, hs₁, hl₁, hr₁⟩ :=
      mem_inConstSizeLayeredCircuits_iff.mp hL₁
    obtain ⟨F₂, hF₂fin, hF₂sub, K₂, C₂, hs₂, hl₂, hr₂⟩ :=
      mem_inConstSizeLayeredCircuits_iff.mp hL₂
    let F : Base := F₁ ∪ F₂
    have hFfin : F.Finite := hF₁fin.union hF₂fin
    have hFsub : F ⊆ baseOfVariety (monoidsToLanguages V) := Set.union_subset hF₁sub hF₂sub
    have hlift_lay : ∀ {Fi : Base} (hsub : Fi ⊆ F) {in1 in2 g : ℕ} (inMap : Fin in1 → Fin in2)
        (p : Program (baseSignature (Fi ∪ {and2GateOp, or2GateOp})) in1 g),
        IsLayeredProgram p → IsLayeredProgram (liftProg hsub inMap p) := by
      intro Fi hsub in1 in2 g inMap p hp
      induction p with
      | empty => exact isLayeredProgram_empty
      | gate p line ih =>
        rw [isLayeredProgram_gate] at hp
        rw [liftProg, isLayeredProgram_gate]
        refine ⟨ih hp.1, (isLayeredLine_iff _).mpr ?_⟩
        rcases line with ⟨op, wires⟩
        rcases (isLayeredLine_iff _).mp hp.2 with ⟨hFi, hw⟩ | ⟨hor, hw⟩
        · refine Or.inl ⟨?_, fun j ↦ ?_⟩
          · cases op <;> exact hsub hFi
          · cases op with
            | fixed _ _ _ =>
              obtain ⟨inp, hinp⟩ := hw j
              change wires j = Wire.input inp at hinp
              refine ⟨inMap inp, ?_⟩
              change Wire.mapInputs inMap (wires j) = Wire.input (inMap inp)
              rw [hinp]; rfl
            | family _ _ _ =>
              obtain ⟨inp, hinp⟩ := hw j
              change wires j = Wire.input inp at hinp
              refine ⟨inMap inp, ?_⟩
              change Wire.mapInputs inMap (wires j) = Wire.input (inMap inp)
              rw [hinp]; rfl
        · refine Or.inr ⟨?_, fun j ↦ ?_⟩
          · cases op <;> exact hor
          · cases op with
            | fixed _ _ _ =>
              obtain ⟨gp, hgp⟩ := hw j
              change wires j = Wire.gate gp at hgp
              refine ⟨gp, ?_⟩
              change Wire.mapInputs inMap (wires j) = Wire.gate gp
              rw [hgp]; rfl
            | family _ _ _ =>
              obtain ⟨gp, hgp⟩ := hw j
              change wires j = Wire.gate gp at hgp
              refine ⟨gp, ?_⟩
              change Wire.mapInputs inMap (wires j) = Wire.gate gp
              rw [hgp]; rfl
    have happend_lay : ∀ {Fi : Base} (hsub : Fi ⊆ F) {in1 in2 g1 g2 : ℕ}
        (inMap : Fin in1 → Fin in2)
        (base : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) in2 g1)
        (hbase : IsLayeredProgram base)
        (p : Program (baseSignature (Fi ∪ {and2GateOp, or2GateOp})) in1 g2),
        IsLayeredProgram p → IsLayeredProgram (appendProg hsub inMap base p) := by
      intro Fi hsub in1 in2 g1 g2 inMap base hbase p hp
      induction p with
      | empty => exact hbase
      | gate p line ih =>
        rw [isLayeredProgram_gate] at hp
        rw [appendProg, isLayeredProgram_gate]
        refine ⟨ih hp.1, (isLayeredLine_iff _).mpr ?_⟩
        rcases line with ⟨op, wires⟩
        rcases (isLayeredLine_iff _).mp hp.2 with ⟨hFi, hw⟩ | ⟨hor, hw⟩
        · refine Or.inl ⟨?_, fun j ↦ ?_⟩
          · cases op <;> exact hsub hFi
          · cases op with
            | fixed _ _ _ =>
              obtain ⟨inp, hinp⟩ := hw j
              change wires j = Wire.input inp at hinp
              refine ⟨inMap inp, ?_⟩
              change (match wires j with
                | Wire.input i => Wire.input (inMap i)
                | Wire.gate j => Wire.gate (Fin.natAdd g1 j)) = Wire.input (inMap inp)
              rw [hinp]
            | family _ _ _ =>
              obtain ⟨inp, hinp⟩ := hw j
              change wires j = Wire.input inp at hinp
              refine ⟨inMap inp, ?_⟩
              change (match wires j with
                | Wire.input i => Wire.input (inMap i)
                | Wire.gate j => Wire.gate (Fin.natAdd g1 j)) = Wire.input (inMap inp)
              rw [hinp]
        · refine Or.inr ⟨?_, fun j ↦ ?_⟩
          · cases op <;> exact hor
          · cases op with
            | fixed _ _ _ =>
              obtain ⟨gp, hgp⟩ := hw j
              change wires j = Wire.gate gp at hgp
              refine ⟨Fin.natAdd g1 gp, ?_⟩
              change (match wires j with
                | Wire.input i => Wire.input (inMap i)
                | Wire.gate j => Wire.gate (Fin.natAdd g1 j)) = Wire.gate (Fin.natAdd g1 gp)
              rw [hgp]
            | family _ _ _ =>
              obtain ⟨gp, hgp⟩ := hw j
              change wires j = Wire.gate gp at hgp
              refine ⟨Fin.natAdd g1 gp, ?_⟩
              change (match wires j with
                | Wire.input i => Wire.input (inMap i)
                | Wire.gate j => Wire.gate (Fin.natAdd g1 j)) = Wire.gate (Fin.natAdd g1 gp)
              rw [hgp]
    have hlift_eval : ∀ {Fi : Base} (hsub : Fi ⊆ F) {in1 in2 g : ℕ} (inMap : Fin in1 → Fin in2)
        (p : Program (baseSignature (Fi ∪ {and2GateOp, or2GateOp})) in1 g)
        (x : Fin in2 → Bool),
        (liftProg hsub inMap p).eval (baseInterp _) x = p.eval (baseInterp _) (x ∘ inMap) := by
      intro Fi hsub in1 in2 g inMap p x
      induction p with
      | empty => exact Subsingleton.elim _ _
      | gate p line ih =>
        funext i
        refine Fin.lastCases ?_ (fun j ↦ by simp [liftProg, ih]) i
        simp only [liftProg, Program.eval_gate_last, ih]
        rcases line with ⟨op, wires⟩
        cases op <;> (
          simp only [liftLine, Line.eval]
          congr 1; funext j
          change Wire.elim x _ (Wire.mapInputs inMap (wires j)) = Wire.elim (x ∘ inMap) _ (wires j)
          cases wires j <;> rfl)
    have happend_eval : ∀ {Fi : Base} (hsub : Fi ⊆ F) {in1 in2 g1 g2 : ℕ}
        (inMap : Fin in1 → Fin in2)
        (base : Program (baseSignature (F ∪ {and2GateOp, or2GateOp})) in2 g1)
        (p : Program (baseSignature (Fi ∪ {and2GateOp, or2GateOp})) in1 g2)
        (x : Fin in2 → Bool),
        (∀ j : Fin g1, (appendProg hsub inMap base p).eval (baseInterp _) x (Fin.castAdd g2 j) =
          base.eval (baseInterp _) x j) ∧
        (∀ j : Fin g2, (appendProg hsub inMap base p).eval (baseInterp _) x (Fin.natAdd g1 j) =
          p.eval (baseInterp _) (x ∘ inMap) j) := by
      intro Fi hsub in1 in2 g1 g2 inMap base p x
      induction p with
      | empty => exact ⟨fun _ ↦ rfl, fun j ↦ Fin.elim0 j⟩
      | @gate g2 p line ih =>
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hcast : Fin.castAdd (g2 + 1) j = (Fin.castAdd g2 j).castSucc := rfl
          rw [hcast, appendProg, Program.eval_gate_castSucc]
          exact ih.1 j
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · have hlast : Fin.natAdd g1 (Fin.last g2) = Fin.last (g1 + g2) := by ext; simp
            rw [hlast, appendProg, Program.eval_gate_last, Program.eval_gate_last]
            rcases line with ⟨op, wires⟩
            cases op <;> (
              simp only [liftLine, Line.eval]
              congr 1; funext a
              change Wire.elim x _ (match wires a with
                | Wire.input i => Wire.input (inMap i)
                | Wire.gate j => Wire.gate (Fin.natAdd g1 j)) =
                Wire.elim (x ∘ inMap) _ (wires a)
              cases wires a with
              | input inp => rfl
              | gate gp => exact ih.2 gp)
          · have hcs : Fin.natAdd g1 j'.castSucc = (Fin.natAdd g1 j').castSucc := by ext; simp
            rw [hcs, appendProg, Program.eval_gate_castSucc, Program.eval_gate_castSucc]
            exact ih.2 j'
    let mkComb (n : ℕ) : WordCircuit A (F ∪ {and2GateOp, or2GateOp}) n :=
      let c1 := C₁ n
      let c2 := C₂ n
      let g1Out : Fin c1.size := Classical.choose c1.outputIsGate
      let g2Out : Fin c2.size := Classical.choose c2.outputIsGate
      let p1 := liftProg Set.subset_union_left (Fin.castAdd c2.inputCount) c1.circuit.program
      let p12 := appendProg Set.subset_union_right (Fin.natAdd c1.inputCount) p1 c2.circuit.program
      let outLine : Line (baseSignature (F ∪ {and2GateOp, or2GateOp}))
          (c1.inputCount + c2.inputCount) (c1.size + c2.size) :=
        if isAnd then
          ⟨BaseOp.fixed 2 (fun x ↦ x 0 && x 1) (Or.inr (Or.inl rfl)), fun j ↦ match j with
            | ⟨0, _⟩ => Wire.gate (Fin.castAdd c2.size g1Out)
            | ⟨1, _⟩ => Wire.gate (Fin.natAdd c1.size g2Out)⟩
        else
          ⟨BaseOp.fixed 2 (fun x ↦ x 0 || x 1) (Or.inr (Or.inr rfl)), fun j ↦ match j with
            | ⟨0, _⟩ => Wire.gate (Fin.castAdd c2.size g1Out)
            | ⟨1, _⟩ => Wire.gate (Fin.natAdd c1.size g2Out)⟩
      { inputCount := c1.inputCount + c2.inputCount
        inputLabels := Fin.addCases (motive := fun _ ↦ InputLabel A n) c1.inputLabels c2.inputLabels
        circuit := ⟨p12.gate outLine, fun _ ↦ Wire.gate (Fin.last (c1.size + c2.size))⟩
        outputIsGate := ⟨Fin.last (c1.size + c2.size), rfl⟩ }
    rw [mem_inConstSizeLayeredCircuits_iff]
    refine ⟨F, hFfin, hFsub, K₁ + K₂ + 1, mkComb, fun n ↦ ?_, fun n ↦ ?_, fun w ↦ ?_⟩
    · have h1 := hs₁ n; have h2 := hs₂ n
      change (C₁ n).size + (C₂ n).size + 1 ≤ K₁ + K₂ + 1
      omega
    · refine (isLayeredProgram_gate ..).mpr
        ⟨happend_lay _ _ _ (hlift_lay _ _ _ (hl₁ n)) _ (hl₂ n), (isLayeredLine_iff _).mpr ?_⟩
      cases isAnd
      · exact Or.inr ⟨Or.inr rfl, fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩⟩
      · exact Or.inr ⟨Or.inl rfl, fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩⟩
    · let c1 := C₁ w.length
      let c2 := C₂ w.length
      let x : Fin (c1.inputCount + c2.inputCount) → Bool :=
        fun j ↦ (Fin.addCases (motive := fun _ ↦ InputLabel A w.length)
          c1.inputLabels c2.inputLabels j).eval (fun i ↦ w[i.1])
      have hx1 : x ∘ Fin.castAdd c2.inputCount =
          fun j ↦ (c1.inputLabels j).eval (fun i ↦ w[i.1]) := by
        funext j; simp [x]
      have hx2 : x ∘ Fin.natAdd c1.inputCount =
          fun j ↦ (c2.inputLabels j).eval (fun i ↦ w[i.1]) := by
        funext j; simp [x]
      have he1 : c1.eval (fun i ↦ w[i.1]) = decide (w ∈ L₁) := by
        rw [Bool.eq_iff_iff, hr₁ w]; simp
      have he2 : c2.eval (fun i ↦ w[i.1]) = decide (w ∈ L₂) := by
        rw [Bool.eq_iff_iff, hr₂ w]; simp
      have hg1 : c1.circuit.program.eval (baseInterp _) (x ∘ Fin.castAdd c2.inputCount)
          (Classical.choose c1.outputIsGate) = decide (w ∈ L₁) := by
        rw [hx1, ← he1]
        have hspec := Classical.choose_spec c1.outputIsGate
        have htr : c1.circuit.program.trace (baseInterp _)
              (fun j ↦ (c1.inputLabels j).eval (fun i ↦ w[i.1])) (c1.circuit.outputs 0) =
            c1.circuit.program.trace (baseInterp _)
              (fun j ↦ (c1.inputLabels j).eval (fun i ↦ w[i.1]))
              (Wire.gate (Classical.choose c1.outputIsGate)) :=
          congrArg _ hspec
        change _ = c1.circuit.program.trace (baseInterp _) _ (c1.circuit.outputs 0)
        rw [htr, Program.trace_gateWire, Program.gateFunction_apply]
      have hg2 : c2.circuit.program.eval (baseInterp _) (x ∘ Fin.natAdd c1.inputCount)
          (Classical.choose c2.outputIsGate) = decide (w ∈ L₂) := by
        rw [hx2, ← he2]
        have hspec := Classical.choose_spec c2.outputIsGate
        have htr : c2.circuit.program.trace (baseInterp _)
              (fun j ↦ (c2.inputLabels j).eval (fun i ↦ w[i.1])) (c2.circuit.outputs 0) =
            c2.circuit.program.trace (baseInterp _)
              (fun j ↦ (c2.inputLabels j).eval (fun i ↦ w[i.1]))
              (Wire.gate (Classical.choose c2.outputIsGate)) :=
          congrArg _ hspec
        change _ = c2.circuit.program.trace (baseInterp _) _ (c2.circuit.outputs 0)
        rw [htr, Program.trace_gateWire, Program.gateFunction_apply]
      have hv1 := (happend_eval Set.subset_union_right (Fin.natAdd c1.inputCount)
        (liftProg Set.subset_union_left (Fin.castAdd c2.inputCount) c1.circuit.program)
        c2.circuit.program x).1 (Classical.choose c1.outputIsGate)
      rw [hlift_eval, hg1] at hv1
      have hv2 := (happend_eval Set.subset_union_right (Fin.natAdd c1.inputCount)
        (liftProg Set.subset_union_left (Fin.castAdd c2.inputCount) c1.circuit.program)
        c2.circuit.program x).2 (Classical.choose c2.outputIsGate)
      rw [hg2] at hv2
      cases isAnd
      · let lineOr : Line (baseSignature (F ∪ {and2GateOp, or2GateOp}))
            (c1.inputCount + c2.inputCount) (c1.circuit.size + c2.circuit.size) :=
          ⟨BaseOp.fixed 2 (fun y ↦ y 0 || y 1) (Or.inr (Or.inr rfl)), fun j ↦ match j with
            | ⟨0, _⟩ => Wire.gate (Fin.castAdd c2.circuit.size (Classical.choose c1.outputIsGate))
            | ⟨1, _⟩ => Wire.gate (Fin.natAdd c1.circuit.size (Classical.choose c2.outputIsGate))⟩
        have hlast := Program.eval_gate_last
          (appendProg Set.subset_union_right (Fin.natAdd c1.inputCount)
            (liftProg Set.subset_union_left (Fin.castAdd c2.inputCount) c1.circuit.program)
            c2.circuit.program) lineOr (baseInterp (F ∪ {and2GateOp, or2GateOp})) x
        change ((appendProg Set.subset_union_right (Fin.natAdd c1.inputCount)
            (liftProg Set.subset_union_left (Fin.castAdd c2.inputCount) c1.circuit.program)
            c2.circuit.program).gate lineOr).eval (baseInterp _) x
            (Fin.last (c1.circuit.size + c2.circuit.size)) = true ↔ _
        rw [hlast]
        change ((appendProg ..).eval (baseInterp _) x (Fin.castAdd c2.circuit.size _) ||
          (appendProg ..).eval (baseInterp _) x (Fin.natAdd c1.circuit.size _)) = true ↔ _
        rw [hv1, hv2]
        rfl
      · let lineAnd : Line (baseSignature (F ∪ {and2GateOp, or2GateOp}))
            (c1.inputCount + c2.inputCount) (c1.circuit.size + c2.circuit.size) :=
          ⟨BaseOp.fixed 2 (fun y ↦ y 0 && y 1) (Or.inr (Or.inl rfl)), fun j ↦ match j with
            | ⟨0, _⟩ => Wire.gate (Fin.castAdd c2.circuit.size (Classical.choose c1.outputIsGate))
            | ⟨1, _⟩ => Wire.gate (Fin.natAdd c1.circuit.size (Classical.choose c2.outputIsGate))⟩
        have hlast := Program.eval_gate_last
          (appendProg Set.subset_union_right (Fin.natAdd c1.inputCount)
            (liftProg Set.subset_union_left (Fin.castAdd c2.inputCount) c1.circuit.program)
            c2.circuit.program) lineAnd (baseInterp (F ∪ {and2GateOp, or2GateOp})) x
        change ((appendProg Set.subset_union_right (Fin.natAdd c1.inputCount)
            (liftProg Set.subset_union_left (Fin.castAdd c2.inputCount) c1.circuit.program)
            c2.circuit.program).gate lineAnd).eval (baseInterp _) x
            (Fin.last (c1.circuit.size + c2.circuit.size)) = true ↔ _
        rw [hlast]
        change ((appendProg ..).eval (baseInterp _) x (Fin.castAdd c2.circuit.size _) &&
          (appendProg ..).eval (baseInterp _) x (Fin.natAdd c1.circuit.size _)) = true ↔ _
        rw [hv1, hv2]
        rfl
  refine ⟨{ carrier := InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V))
            supClosed' := fun L₁ h₁ L₂ h₂ ↦ by
              have h := hbin false h₁ h₂
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hEq : {w : List A | (decide (w ∈ L₁) || decide (w ∈ L₂)) = true} = L₁ ∪ L₂ := by
                ext w; simp
              rwa [hEq] at h
            infClosed' := fun L₁ h₁ L₂ h₂ ↦ by
              have h := hbin true h₁ h₂
              simp only [↓reduceIte] at h
              have hEq : {w : List A | (decide (w ∈ L₁) && decide (w ∈ L₂)) = true} = L₁ ∩ L₂ := by
                ext w; simp
              rwa [hEq] at h
            compl_mem' := fun hL ↦ hcompl _ hL
            bot_mem' := hbot }, rfl⟩

/-- Backward inclusion of `lem:taucircuit` into layered circuits (`paper_long.tex:587-588`), valid
for every commutative variety `V`. -/
theorem blockProduct_subset_layeredCircuits {V : FiniteMonoidVariety}
    (hcomm : V.IsCommutative) {A : Type} [Finite A] :
    (blockProduct (monoidsToLanguages V) A : Set (Set (List A))) ⊆
      InConstSizeLayeredCircuits A (baseOfVariety (monoidsToLanguages V)) := by
  classical
  obtain ⟨BLay, hBLay⟩ := inConstSizeLayeredCircuits_boolean_closure (V := V) (A := A)
  rw [← hBLay]
  change blockProduct (monoidsToLanguages V) A ≤ BLay
  rw [blockProduct_le_iff]
  intro D S hS
  obtain ⟨M, _, _, hMV, φ, K, rfl⟩ :=
    FiniteMonoidVariety.recognizedBy_iff.mp (mem_monoidsToLanguages_langs.mp hS)
  have hMcomm : ∀ x y : M, x * y = y * x := hcomm.mul_comm hMV
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype M := Fintype.ofFinite M
  have hletter_mem : ∀ (b : A × Fin D.numParts) (m : M),
      {w : List A | φ (of b) ^ (natTransduction D w).count b = m} ∈ BLay := by
    intro b m
    let ψ_b : FreeMonoid Bool →* M := FreeMonoid.lift fun bit ↦ if bit then φ (of b) else 1
    let L'' : Set (List Bool) := (ψ_b ∘ ofList) ⁻¹' {m}
    have hL'' : L'' ∈ (monoidsToLanguages V).langs Bool :=
      mem_monoidsToLanguages_langs.mpr
        (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hMV, ψ_b, {m}, rfl⟩)
    let gOp : GateOp := GateOp.family (langToBoolFunFamily L'')
    let F : Base := {gOp}
    let mkC (n : ℕ) : WordCircuit A (F ∪ {and2GateOp, or2GateOp}) n :=
      let posList : List (Fin n) :=
        (List.finRange n).filter fun i ↦ decide (D.partOf (i.1, n - 1 - i.1) = b.2)
      let op : BaseOp (F ∪ {and2GateOp, or2GateOp}) :=
        BaseOp.family (langToBoolFunFamily L'') (Or.inl rfl) posList.length
      { inputCount := posList.length
        inputLabels := fun j ↦ InputLabel.mem (posList[j.1]) {b.1}
        circuit := ⟨Program.empty.gate ⟨op, fun j ↦ Wire.input j⟩,
          fun _ ↦ Wire.gate ⟨0, Nat.lt_succ_self 0⟩⟩
        outputIsGate := ⟨⟨0, Nat.lt_succ_self 0⟩, rfl⟩ }
    rw [← SetLike.mem_coe, hBLay, mem_inConstSizeLayeredCircuits_iff]
    refine ⟨F, Set.finite_singleton gOp,
      by rintro _ rfl; exact mem_baseOfVariety_iff.mpr ⟨L'', hL'', rfl⟩,
      1, mkC, fun _ ↦ le_rfl,
      fun _ ↦ (isLayeredProgram_gate ..).mpr
        ⟨isLayeredProgram_empty, (isLayeredLine_iff _).mpr (Or.inl ⟨rfl, fun j ↦ ⟨j, rfl⟩⟩)⟩,
      fun w ↦ ?_⟩
    let posList := (List.finRange w.length).filter fun i ↦
      decide (D.partOf (i.1, w.length - 1 - i.1) = b.2)
    change langToBoolFunFamily L'' posList.length
        (fun j ↦ (InputLabel.mem (posList[j.1]) {b.1}).eval (fun i ↦ w[i.1])) = true ↔
      φ (of b) ^ (natTransduction D w).count b = m
    rw [langToBoolFunFamily_eq_true_iff]
    change ψ_b (ofList _) = m ↔ φ (of b) ^ (natTransduction D w).count b = m
    have hψ_count : ∀ l : List Bool, ψ_b (ofList l) = φ (of b) ^ l.count true := by
      intro l
      induction l with
      | nil => simp
      | cons c tl ih =>
        rw [show ofList (c :: tl) = of c * ofList tl from rfl, map_mul, ih]
        cases c
        · simp [ψ_b]
        · simp [ψ_b, pow_succ']
    rw [hψ_count]
    have hcnt1 : (List.ofFn fun j : Fin posList.length ↦
        (InputLabel.mem (posList[j.1]) {b.1}).eval (fun i ↦ w[i.1])).count true =
        (posList.filter fun i ↦ decide (w[i.1] = b.1)).length := by
      rw [List.count_eq_length_filter]
      have hmap : (List.ofFn fun j : Fin posList.length ↦
          (InputLabel.mem (posList[j.1]) {b.1}).eval (fun i ↦ w[i.1])) =
          posList.map (fun i ↦ decide (w[i.1] = b.1)) := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        rw [List.getElem_ofFn, List.getElem_map, Bool.eq_iff_iff, InputLabel.eval_mem,
          decide_eq_true_iff]
        rfl
      rw [hmap, List.filter_map, List.length_map]
      apply congrArg List.length
      apply List.filter_congr
      intro i _
      simp [Function.comp_apply]
    have hcnt2 : (natTransduction D w).count b =
        (posList.filter fun i ↦ decide (w[i.1] = b.1)).length := by
      have hnat_eq : natTransduction D w =
          (List.finRange w.length).map (fun i ↦ (w[i.1], D.partOf (i.1, w.length - 1 - i.1))) := by
        apply List.ext_getElem (by simp [length_natTransduction])
        intro j hj1 hj2
        rw [getElem_natTransduction, List.getElem_map]
        simp only [List.getElem_finRange, Fin.val_cast]
      rw [List.count_eq_length_filter, hnat_eq, List.filter_map, List.length_map,
        List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro i _
      rcases b with ⟨b1, b2⟩
      simp only [Function.comp_apply, Bool.and_comm]
      by_cases h1 : w[i.1] = b1 <;>
        by_cases h2 : D.partOf (i.1, w.length - 1 - i.1) = b2 <;>
        simp [h1, h2]
    rw [hcnt1, hcnt2]
  have hφ_prod : ∀ l : List (A × Fin D.numParts),
      φ (ofList l) = (List.finRange (Fintype.card (A × Fin D.numParts))).foldr
        (fun i acc ↦ φ (of ((Fintype.equivFin _).symm i)) ^
          l.count ((Fintype.equivFin _).symm i) * acc) 1 := by
    let e := Fintype.equivFin (A × Fin D.numParts)
    intro l
    induction l with
    | nil =>
      have h1 : ∀ r : List (Fin (Fintype.card (A × Fin D.numParts))),
          r.foldr (fun i acc ↦ φ (of (e.symm i)) ^ (0 : ℕ) * acc) 1 = 1 := by
        intro r
        induction r with
        | nil => rfl
        | cons _ _ ih => rw [List.foldr_cons, pow_zero, one_mul, ih]
      simp only [ofList_nil, map_one, List.count_nil]
      exact (h1 _).symm
    | cons hd tl ih =>
      rw [show ofList (hd :: tl) = of hd * ofList tl from rfl, map_mul, ih]
      have hpull : ∀ (r : List (Fin (Fintype.card (A × Fin D.numParts)))), r.Nodup →
          ∀ (f g : Fin (Fintype.card (A × Fin D.numParts)) → M),
            (∀ i ∈ r, i ≠ e hd → f i = g i) →
            (e hd ∈ r → f (e hd) = φ (of hd) * g (e hd)) →
            r.foldr (fun i acc ↦ f i * acc) 1 =
              (if e hd ∈ r then φ (of hd) else 1) * r.foldr (fun i acc ↦ g i * acc) 1 := by
        intro r hnd f g hneq hpos
        induction r with
        | nil => simp
        | cons a r' ihr =>
          rw [List.nodup_cons] at hnd
          simp only [List.foldr_cons]
          by_cases ha : a = e hd
          · subst ha
            have hr'eq : r'.foldr (fun i acc ↦ f i * acc) 1 =
                r'.foldr (fun i acc ↦ g i * acc) 1 := by
              have hsub := ihr hnd.2 (fun i hi hne ↦ hneq i (List.mem_cons_of_mem _ hi) hne)
                (fun h ↦ (hnd.1 h).elim)
              simpa [hnd.1] using hsub
            have hhdMem : e hd ∈ e hd :: r' := List.mem_cons_self
            simp only [hhdMem, ↓reduceIte, hpos hhdMem, hr'eq, mul_assoc]
          · have hfa : f a = g a := hneq a List.mem_cons_self ha
            have hr' := ihr hnd.2 (fun i hi hne ↦ hneq i (List.mem_cons_of_mem _ hi) hne)
              (fun h ↦ hpos (List.mem_cons_of_mem _ h))
            rw [hfa, hr']
            by_cases hpr : e hd ∈ r'
            · have hpa : e hd ∈ a :: r' := List.mem_cons_of_mem a hpr
              simp only [hpr, hpa, ↓reduceIte]
              rw [← mul_assoc (g a), hMcomm (g a), mul_assoc]
            · have hpa : e hd ∉ a :: r' := by simp [Ne.symm ha, hpr]
              simp only [hpr, hpa, ↓reduceIte, one_mul]
      have hres := hpull (List.finRange _) (List.nodup_finRange _)
        (fun i ↦ φ (of (e.symm i)) ^ (hd :: tl).count (e.symm i))
        (fun i ↦ φ (of (e.symm i)) ^ tl.count (e.symm i))
        (fun i _ hne ↦ by
          have hne' : e.symm i ≠ hd := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
          simp [Ne.symm hne'])
        (fun _ ↦ by simp [pow_succ'])
      have hfinMem : e hd ∈ List.finRange (Fintype.card (A × Fin D.numParts)) := List.mem_finRange _
      rw [hres]
      simp only [hfinMem, ↓reduceIte]
      rfl
  let e := Fintype.equivFin (A × Fin D.numParts)
  let tupleProd (m : (A × Fin D.numParts) → M) : M :=
    (List.finRange (Fintype.card (A × Fin D.numParts))).foldr
      (fun i acc ↦ m (e.symm i) * acc) 1
  have hEq : (natTransduction D) ⁻¹' ((φ ∘ ofList) ⁻¹' K) =
      ⋃ m ∈ {m : (A × Fin D.numParts) → M | tupleProd m ∈ K},
        ⋂ b : A × Fin D.numParts,
          {w : List A | φ (of b) ^ (natTransduction D w).count b = m b} := by
    ext w
    simp only [mem_preimage, Function.comp_apply, mem_iUnion, mem_iInter]
    constructor
    · intro hw
      refine ⟨fun b ↦ φ (of b) ^ (natTransduction D w).count b, ?_, fun _ ↦ rfl⟩
      rw [show (fun b ↦ φ (of b) ^ (natTransduction D w).count b) ∈ {m | tupleProd m ∈ K} ↔
        tupleProd (fun b ↦ φ (of b) ^ (natTransduction D w).count b) ∈ K from Iff.rfl]
      dsimp only [tupleProd, e]
      rw [← hφ_prod (natTransduction D w)]
      exact hw
    · rintro ⟨m, hmK, hall⟩
      rw [hφ_prod (natTransduction D w)]
      have hfold : (List.finRange (Fintype.card (A × Fin D.numParts))).foldr
          (fun i acc ↦ φ (of (e.symm i)) ^ (natTransduction D w).count (e.symm i) * acc) 1 =
          tupleProd m := by
        congr 1; funext i acc; rw [hall (e.symm i)]
      rwa [hfold]
  rw [hEq]
  have hinner : ∀ m ∈ {m : (A × Fin D.numParts) → M | tupleProd m ∈ K},
      (⋂ b : A × Fin D.numParts,
        {w : List A | φ (of b) ^ (natTransduction D w).count b = m b}) ∈ BLay := fun m _ ↦ by
    have := BLay.iInf_mem fun b ↦ hletter_mem b (m b)
    simpa only [Set.iInf_eq_iInter] using this
  have := BLay.biSup_mem (Set.toFinite _) hinner
  simpa only [Set.iSup_eq_iUnion] using this

/-- Sharp repaired `lem:taucircuit` (`paper_long.tex:580-582`): when `V` is commutative and
satisfies `HasNonInvolution`, the languages recognized by constant-size circuit families over
`baseOfVariety (monoidsToLanguages V)` are exactly `(monoidsToLanguages V ⊡ P_arb)_A`. -/
theorem lem_taucircuit_iff {V : FiniteMonoidVariety} (hcomm : V.IsCommutative)
    (hni : V.HasNonInvolution) {A : Type} [Finite A] :
    InConstSizeCircuits A (baseOfVariety (monoidsToLanguages V)) =
      (blockProduct (monoidsToLanguages V) A : Set (Set (List A))) := by
  apply subset_antisymm
  · exact constSize_subset_blockProduct hcomm
      (FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution hni)
  · rw [lem_circuitlemma_iff hcomm hni]
    exact blockProduct_subset_layeredCircuits hcomm

end BackwardTauCircuit

end Papers.arxiv_1510_04849
