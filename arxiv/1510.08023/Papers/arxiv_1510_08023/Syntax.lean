module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Decio Krause, Jonas R. B. Arenhart, "A
   logical account of quantum superpositions", arXiv:1510.08023 (v1),
   https://arxiv.org/abs/1510.08023, DOI: https://doi.org/10.1142/9789813146280_0002. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice

/-!
# Syntax of the Modal Logic of Superpositions, Sasaki Implication, and Hilbert Choice Negation

Formalizes the two-tiered object language of superpositions and measurements from
`arXiv:1510.08023v1` (§2.1), its Sasaki-hook implication and ortholattice/Boolean evaluation
bridges, the choice-negation pairing for orthogonal pure states, and the Hilbert-space subspace
motivation for choice negation (§3).

## Main declarations

- `Papers.arxiv_1510_08023.RawBasicFormula`: unrestricted binary superposition trees over state
  variables `V`, with `atoms`, `atomsList`, `subformulas`, `properSubformulas`, and
  `IsWellFormed`.
- `Papers.arxiv_1510_08023.BasicFormula`: well-formed basic formulas $\mathcal{B}$ forbidding
  repeated component subformulas/states (`atom`, `sup`, `atomSup`).
- `Papers.arxiv_1510_08023.Formula`: full modal superposition formulas with `basic`, measurement
  `meas` (restricted to basic formulas), `neg`, `conj`, `disj`, `dia`, and defined connectives
  `sasakiImp`, `bicond`, `box`, and `paraconsistentNeg`.
- `Papers.arxiv_1510_08023.OrthogonalPairing`: involutive fixed-point-free choice-negation map
  $|\psi\rangle \mapsto |\psi\rangle^\perp$ on state variables, instantiated on `CatState`.
- `Papers.arxiv_1510_08023.Formula.evalOrtholattice`: algebraic interpretation into any
  `Ortholattice`, identifying `Formula.sasakiImp` with `Ortholattice.sasakiHook` and with classical
  material implication $a^c \sqcup b$ in any `BooleanAlgebra`.
- `Papers.arxiv_1510_08023.hilbert_superposition_not_mem_subspace_or_orthogonal`: in any inner
  product space, the sum of nonzero vectors $u \in S$ and $v \in S^\perp$ is nonzero and lies in
  neither $S$ nor $S^\perp$.

## Source correspondence

- `main.tex` (lines 77–90, basic formulas $\mathcal{B}$):
  `RawBasicFormula`, `RawBasicFormula.IsWellFormed`, `BasicFormula`, `BasicFormula.atom`,
  `BasicFormula.sup`, `BasicFormula.atomSup`.
- `main.tex` (lines 91–100, molecular and general formulas):
  `Formula`, `Formula.IsMolecular`.
- `main.tex` (lines 119–121, Definition 2.1, Sasaki implication and orthomodular/classical bridge;
  line 235, $\square$; line 312, $\neg_3$): `Formula.sasakiImp`, `Formula.bicond`, `Formula.box`,
  `Formula.paraconsistentNeg`, `Formula.evalOrtholattice`, `Formula.evalOrtholattice_sasakiImp`,
  `Formula.evalOrtholattice_sasakiImp_boolean`.
- `main.tex` (lines 206–214, Hilbert-space choice negation vs exclusion negation; lines 226–228,
  $|\psi\rangle^\perp$): `OrthogonalPairing`, `CatState`,
  `hilbert_superposition_not_mem_subspace_or_orthogonal`,
  `qubit_superposition_not_mem_axis_or_orthogonal`.

## Formalization notes

- `main.tex` (line 85 vs line 89): Clause (ii) of basic formulas writes "share no proper
  subformula", whereas line 89 states that this proviso is introduced specifically to exclude
  self-superpositions such as $|\psi\rangle \star |\psi\rangle$ (and line 143 confirms that "proper
  subformula" excludes the formula itself). Since an atomic formula $|\psi\rangle$ has empty set of
  proper subformulas (`RawBasicFormula.properSubformulas_atom`), literal disjointness of proper
  subformulas fails to exclude $|\psi\rangle \star |\psi\rangle$
  (`RawBasicFormula.disjoint_properSubformulas_atom_self`). Using disjointness of reflexive
  `subformulas` (equivalently `atoms`) in `RawBasicFormula.IsWellFormed` excludes
  $|\psi\rangle \star |\psi\rangle$ and all repeated component states as intended
  (`RawBasicFormula.not_isWellFormed_sup_self`).
-/

public section

namespace Papers.arxiv_1510_08023

universe u v

/-! ### Pre-basic and well-formed basic formulas ($\mathcal{B}$) -/

/-- Unrestricted binary trees generated from state variables `V` by the superposition symbol `⋆`,
prior to imposing the disjoint-subformula well-formedness proviso. -/
inductive RawBasicFormula (V : Type u) : Type u
  /-- An atomic pure-state variable $|\psi\rangle$. -/
  | atom (ψ : V) : RawBasicFormula V
  /-- Formal binary superposition $(\alpha \star \beta)$ of two raw basic trees. -/
  | sup (α β : RawBasicFormula V) : RawBasicFormula V
  deriving DecidableEq

namespace RawBasicFormula

variable {V : Type u}

/-- The set of atomic state variables occurring in a raw basic formula. -/
def atoms : RawBasicFormula V → Set V
  | atom ψ => {ψ}
  | sup α β => α.atoms ∪ β.atoms

lemma atoms_def (b : RawBasicFormula V) :
    b.atoms = RawBasicFormula.casesOn b (fun ψ ↦ {ψ}) (fun α β ↦ α.atoms ∪ β.atoms) := by
  cases b <;> rfl

@[simp] theorem atoms_atom (ψ : V) : (atom ψ).atoms = {ψ} := by rfl

@[simp] theorem atoms_sup (α β : RawBasicFormula V) :
    (sup α β).atoms = α.atoms ∪ β.atoms := by rfl

/-- Every raw basic formula contains at least one atomic state variable. -/
theorem atoms_nonempty (b : RawBasicFormula V) : b.atoms.Nonempty := by
  induction b with
  | atom ψ => exact ⟨ψ, Set.mem_singleton ψ⟩
  | sup α _ ih => exact ih.mono Set.subset_union_left

/-- Ordered left-to-right list of leaf state variables occurring in a raw basic formula. -/
def atomsList : RawBasicFormula V → List V
  | atom ψ => [ψ]
  | sup α β => α.atomsList ++ β.atomsList

@[simp] theorem atomsList_atom (ψ : V) : (atom ψ).atomsList = [ψ] := by rfl

@[simp] theorem atomsList_sup (α β : RawBasicFormula V) :
    (sup α β).atomsList = α.atomsList ++ β.atomsList := by rfl

@[simp] theorem mem_atomsList_iff {b : RawBasicFormula V} {ψ : V} :
    ψ ∈ b.atomsList ↔ ψ ∈ b.atoms := by
  induction b with
  | atom φ => simp
  | sup α β ihα ihβ => simp [ihα, ihβ]

/-- The set of reflexive subformulas of a raw basic formula (including the formula itself). -/
def subformulas : RawBasicFormula V → Set (RawBasicFormula V)
  | atom ψ => {atom ψ}
  | sup α β => insert (sup α β) (α.subformulas ∪ β.subformulas)

@[simp] theorem subformulas_atom (ψ : V) : (atom ψ).subformulas = {atom ψ} := by rfl

@[simp] theorem subformulas_sup (α β : RawBasicFormula V) :
    (sup α β).subformulas = insert (sup α β) (α.subformulas ∪ β.subformulas) := by rfl

/-- Every raw basic formula is a subformula of itself. -/
@[simp] theorem self_mem_subformulas (b : RawBasicFormula V) : b ∈ b.subformulas := by
  cases b <;> simp

/-- The set of proper subformulas of a raw basic formula (excluding the formula itself). -/
def properSubformulas : RawBasicFormula V → Set (RawBasicFormula V)
  | atom _ => ∅
  | sup α β => α.subformulas ∪ β.subformulas

@[simp] theorem properSubformulas_atom (ψ : V) : (atom ψ).properSubformulas = ∅ := by rfl

@[simp] theorem properSubformulas_sup (α β : RawBasicFormula V) :
    (sup α β).properSubformulas = α.subformulas ∪ β.subformulas := by rfl

/-- Counterexample witnessing that literal disjointness of *proper* subformulas fails to exclude
self-superposition $|\psi\rangle \star |\psi\rangle$: an atomic formula has no proper subformulas,
so its set of proper subformulas is disjoint from itself. -/
theorem disjoint_properSubformulas_atom_self (ψ : V) :
    Disjoint (atom ψ).properSubformulas (atom ψ).properSubformulas := by
  simp

/-- The reflexive subformulas of `b` are `b` itself together with its proper subformulas. -/
theorem subformulas_eq_insert_properSubformulas (b : RawBasicFormula V) :
    b.subformulas = insert b b.properSubformulas := by
  cases b <;> simp

private lemma atom_mem_subformulas_iff {b : RawBasicFormula V} {ψ : V} :
    atom ψ ∈ b.subformulas ↔ ψ ∈ b.atoms := by
  induction b with
  | atom φ => simp
  | sup α β ihα ihβ => simp [ihα, ihβ]

private lemma atoms_subset_of_mem_subformulas {b γ : RawBasicFormula V}
    (h : γ ∈ b.subformulas) : γ.atoms ⊆ b.atoms := by
  induction b with
  | atom φ =>
    simp only [subformulas_atom, Set.mem_singleton_iff] at h
    subst h
    exact Set.Subset.rfl
  | sup α β ihα ihβ =>
    simp only [subformulas_sup, Set.mem_insert_iff, Set.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Set.Subset.rfl
    · exact (ihα hα).trans Set.subset_union_left
    · exact (ihβ hβ).trans Set.subset_union_right

/-- Two raw basic formulas have disjoint reflexive subformula sets if and only if they share no
atomic state variables. -/
theorem disjoint_subformulas_iff_disjoint_atoms {α β : RawBasicFormula V} :
    Disjoint α.subformulas β.subformulas ↔ Disjoint α.atoms β.atoms := by
  rw [Set.disjoint_iff, Set.disjoint_iff]
  constructor
  · intro h ψ ⟨hα, hβ⟩
    exact h ⟨atom_mem_subformulas_iff.mpr hα, atom_mem_subformulas_iff.mpr hβ⟩
  · intro h γ ⟨hα, hβ⟩
    obtain ⟨ψ, hψ⟩ := γ.atoms_nonempty
    exact h ⟨atoms_subset_of_mem_subformulas hα hψ, atoms_subset_of_mem_subformulas hβ hψ⟩

/-- Well-formedness predicate on raw basic formulas requiring at each superposition node `α ⋆ β`
that `α` and `β` are well-formed and share no reflexive subformulas. -/
def IsWellFormed : RawBasicFormula V → Prop
  | atom _ => True
  | sup α β => α.IsWellFormed ∧ β.IsWellFormed ∧ Disjoint α.subformulas β.subformulas

@[simp] theorem isWellFormed_atom (ψ : V) : (atom ψ).IsWellFormed := by trivial

@[simp] theorem isWellFormed_sup_iff {α β : RawBasicFormula V} :
    (sup α β).IsWellFormed ↔
      α.IsWellFormed ∧ β.IsWellFormed ∧ Disjoint α.subformulas β.subformulas := by rfl

/-- Self-superposition `α ⋆ α` is never well-formed. -/
theorem not_isWellFormed_sup_self (α : RawBasicFormula V) : ¬ (sup α α).IsWellFormed := by
  rintro ⟨_, _, hdisj⟩
  exact Set.disjoint_left.mp hdisj α.self_mem_subformulas α.self_mem_subformulas

/-- A raw basic formula is well-formed if and only if its leaf state variables are pairwise
distinct (`List.Nodup`). -/
theorem isWellFormed_iff_nodup_atomsList {b : RawBasicFormula V} :
    b.IsWellFormed ↔ b.atomsList.Nodup := by
  induction b with
  | atom ψ => simp
  | sup α β ihα ihβ =>
    rw [isWellFormed_sup_iff, atomsList_sup, List.nodup_append, ihα, ihβ,
      disjoint_subformulas_iff_disjoint_atoms, Set.disjoint_iff]
    refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun x hxα y hyβ hxy ↦ ?_⟩,
      fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun x ⟨hxα, hxβ⟩ ↦ ?_⟩⟩
    · exact h₃ ⟨mem_atomsList_iff.mp hxα, hxy ▸ mem_atomsList_iff.mp hyβ⟩
    · exact h₃ x (mem_atomsList_iff.mpr hxα) x (mem_atomsList_iff.mpr hxβ) rfl

end RawBasicFormula

/-- The class $\mathcal{B}$ of well-formed *basic formulas* over state variables `V`: atomic pure
states and iterated superpositions `α ⋆ β` of component basic formulas sharing no subformulas. -/
@[ext]
structure BasicFormula (V : Type u) : Type u where
  /-- Underlying binary superposition tree. -/
  raw : RawBasicFormula V
  /-- Proof that no superposition node shares subformulas between its left and right branches. -/
  isWellFormed : raw.IsWellFormed
  deriving DecidableEq

namespace BasicFormula

variable {V : Type u}

/-- Atomic pure-state basic formula $|\psi\rangle \in \mathcal{B}$. -/
def atom (ψ : V) : BasicFormula V :=
  ⟨RawBasicFormula.atom ψ, RawBasicFormula.isWellFormed_atom ψ⟩

@[simp] theorem raw_atom (ψ : V) : (atom ψ).raw = RawBasicFormula.atom ψ := by rfl

@[simp] theorem atom_inj {ψ₁ ψ₂ : V} : atom ψ₁ = atom ψ₂ ↔ ψ₁ = ψ₂ := by
  simp [BasicFormula.ext_iff]

/-- The set of atomic state variables occurring in a basic formula. -/
def atoms (b : BasicFormula V) : Set V := b.raw.atoms

lemma atoms_def (b : BasicFormula V) : b.atoms = b.raw.atoms := by rfl

@[simp] theorem atoms_atom (ψ : V) : (atom ψ).atoms = {ψ} := by rfl

/-- Superposition $(\alpha \star \beta) \in \mathcal{B}$ of two basic formulas with disjoint sets
of state variables (equivalently, sharing no subformulas). -/
def sup (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) : BasicFormula V :=
  ⟨RawBasicFormula.sup α.raw β.raw, RawBasicFormula.isWellFormed_sup_iff.mpr
    ⟨α.isWellFormed, β.isWellFormed, RawBasicFormula.disjoint_subformulas_iff_disjoint_atoms.mpr h⟩⟩

@[simp] theorem raw_sup (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) :
    (sup α β h).raw = RawBasicFormula.sup α.raw β.raw := by rfl

@[simp] theorem atoms_sup (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) :
    (sup α β h).atoms = α.atoms ∪ β.atoms := by rfl

@[simp] theorem atom_ne_sup (ψ : V) (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) :
    atom ψ ≠ sup α β h := by
  intro heq
  have hraw := congrArg BasicFormula.raw heq
  simp at hraw

@[simp] theorem sup_ne_atom (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (ψ : V) :
    sup α β h ≠ atom ψ :=
  (atom_ne_sup ψ α β h).symm

@[simp] theorem sup_inj {α₁ β₁ α₂ β₂ : BasicFormula V}
    {h₁ : Disjoint α₁.atoms β₁.atoms} {h₂ : Disjoint α₂.atoms β₂.atoms} :
    sup α₁ β₁ h₁ = sup α₂ β₂ h₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  simp [BasicFormula.ext_iff]

/-- Binary superposition $|\psi_1\rangle \star |\psi_2\rangle \in \mathcal{B}$ of two distinct
atomic state variables $\psi_1 \neq \psi_2$. -/
def atomSup {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) : BasicFormula V :=
  sup (atom ψ₁) (atom ψ₂) (by simpa [atoms_atom] using h)

lemma atomSup_def {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    atomSup h = sup (atom ψ₁) (atom ψ₂) (by simpa [atoms_atom] using h) := by rfl

@[simp] theorem atoms_atomSup {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    (atomSup h).atoms = {ψ₁, ψ₂} := by
  ext x
  simp [atomSup_def, or_comm]

/-- The set of reflexive subformulas (as well-formed basic formulas) of `b`. -/
def subformulas (b : BasicFormula V) : Set (BasicFormula V) :=
  { γ : BasicFormula V | γ.raw ∈ b.raw.subformulas }

lemma subformulas_def (b : BasicFormula V) :
    b.subformulas = { γ : BasicFormula V | γ.raw ∈ b.raw.subformulas } := by rfl

@[simp] theorem mem_subformulas_atom {γ : BasicFormula V} {ψ : V} :
    γ ∈ (atom ψ).subformulas ↔ γ = atom ψ := by
  simp [subformulas_def, BasicFormula.ext_iff]

@[simp] theorem mem_subformulas_sup {γ α β : BasicFormula V} {h : Disjoint α.atoms β.atoms} :
    γ ∈ (sup α β h).subformulas ↔
      γ = sup α β h ∨ γ ∈ α.subformulas ∨ γ ∈ β.subformulas := by
  simp [subformulas_def, BasicFormula.ext_iff]

@[simp] theorem self_mem_subformulas (b : BasicFormula V) : b ∈ b.subformulas :=
  b.raw.self_mem_subformulas

/-- The set of proper subformulas (as well-formed basic formulas) of `b`. -/
def properSubformulas (b : BasicFormula V) : Set (BasicFormula V) :=
  { γ : BasicFormula V | γ.raw ∈ b.raw.properSubformulas }

lemma properSubformulas_def (b : BasicFormula V) :
    b.properSubformulas = { γ : BasicFormula V | γ.raw ∈ b.raw.properSubformulas } := by rfl

@[simp] theorem properSubformulas_atom (ψ : V) : (atom ψ).properSubformulas = ∅ := by
  ext γ
  simp [properSubformulas_def]

@[simp] theorem mem_properSubformulas_sup {γ α β : BasicFormula V}
    {h : Disjoint α.atoms β.atoms} :
    γ ∈ (sup α β h).properSubformulas ↔ γ ∈ α.subformulas ∨ γ ∈ β.subformulas := by
  simp [properSubformulas_def, subformulas_def]

private def recRaw {motive : BasicFormula V → Sort v}
    (hAtom : ∀ ψ : V, motive (BasicFormula.atom ψ))
    (hSup : ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms),
      motive α → motive β → motive (BasicFormula.sup α β h)) :
    (raw : RawBasicFormula V) → (hwf : raw.IsWellFormed) → motive ⟨raw, hwf⟩
  | RawBasicFormula.atom ψ, _ => hAtom ψ
  | RawBasicFormula.sup αraw βraw, hwf =>
    let α' : BasicFormula V := ⟨αraw, hwf.1⟩
    let β' : BasicFormula V := ⟨βraw, hwf.2.1⟩
    have hdisjAtoms : Disjoint α'.atoms β'.atoms :=
      RawBasicFormula.disjoint_subformulas_iff_disjoint_atoms.mp hwf.2.2
    hSup α' β' hdisjAtoms (recRaw hAtom hSup αraw hwf.1) (recRaw hAtom hSup βraw hwf.2.1)

/-- Structural recursion and induction principle for well-formed basic formulas `BasicFormula V`. -/
def recOnWellFormed {motive : BasicFormula V → Sort v} (b : BasicFormula V)
    (hAtom : ∀ ψ : V, motive (BasicFormula.atom ψ))
    (hSup : ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms),
      motive α → motive β → motive (BasicFormula.sup α β h)) : motive b :=
  recRaw hAtom hSup b.raw b.isWellFormed

@[simp] theorem recOnWellFormed_atom {motive : BasicFormula V → Sort v} (ψ : V)
    (hAtom : ∀ ψ : V, motive (atom ψ))
    (hSup : ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms),
      motive α → motive β → motive (sup α β h)) :
    recOnWellFormed (atom ψ) hAtom hSup = hAtom ψ := by rfl

@[simp] theorem recOnWellFormed_sup {motive : BasicFormula V → Sort v}
    (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms)
    (hAtom : ∀ ψ : V, motive (atom ψ))
    (hSup : ∀ (α' β' : BasicFormula V) (h' : Disjoint α'.atoms β'.atoms),
      motive α' → motive β' → motive (sup α' β' h')) :
    recOnWellFormed (sup α β h) hAtom hSup =
      hSup α β h (recOnWellFormed α hAtom hSup) (recOnWellFormed β hAtom hSup) := by
  rcases α with ⟨αraw, hα⟩
  rcases β with ⟨βraw, hβ⟩
  rfl

end BasicFormula

/-! ### Full modal superposition formulas and defined connectives -/

/-- Formulas of the modal logic of superpositions over state variables `V`. Measurement `meas`
applies solely to basic formulas `b : BasicFormula V`, while `neg`, `conj`, `disj`, and `dia`
generate molecular formulas over all formulas. -/
inductive Formula (V : Type u) : Type u
  /-- Inclusion of a basic formula $\alpha \in \mathcal{B}$ into the language. -/
  | basic (b : BasicFormula V) : Formula V
  /-- Measurement formula $M\alpha$ for a basic formula $\alpha \in \mathcal{B}$. -/
  | meas (b : BasicFormula V) : Formula V
  /-- Classical (standard/exclusion) negation $\neg \varphi$ ($\neg_1 \varphi$). -/
  | neg (φ : Formula V) : Formula V
  /-- Conjunction $(\varphi \wedge \psi)$. -/
  | conj (φ ψ : Formula V) : Formula V
  /-- Disjunction $(\varphi \vee \psi)$. -/
  | disj (φ ψ : Formula V) : Formula V
  /-- Modal possibility $\Diamond \varphi$ ("$\varphi$ is a state *in potentia*"). -/
  | dia (φ : Formula V) : Formula V
  deriving DecidableEq

namespace Formula

variable {V : Type u}

/-- Atomic state formula $|\psi\rangle$ regarded as a `Formula V`. -/
def state (ψ : V) : Formula V :=
  basic (BasicFormula.atom ψ)

lemma state_def (ψ : V) : state ψ = basic (BasicFormula.atom ψ) := by rfl

/-- Binary atomic superposition formula $|\psi_1\rangle \star |\psi_2\rangle$ for $\psi_1 \neq
\psi_2$, regarded as a `Formula V`. -/
def stateSup {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) : Formula V :=
  basic (BasicFormula.atomSup h)

lemma stateSup_def {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    stateSup h = basic (BasicFormula.atomSup h) := by rfl

/-- Predicate distinguishing molecular formulas from basic formulas. -/
def IsMolecular : Formula V → Prop
  | basic _ => False
  | _ => True

@[simp] theorem not_isMolecular_basic (b : BasicFormula V) : ¬ (basic b).IsMolecular := by
  intro h; exact h
@[simp] theorem isMolecular_meas (b : BasicFormula V) : (meas b).IsMolecular := by trivial
@[simp] theorem isMolecular_neg (φ : Formula V) : (neg φ).IsMolecular := by trivial
@[simp] theorem isMolecular_conj (φ ψ : Formula V) : (conj φ ψ).IsMolecular := by trivial
@[simp] theorem isMolecular_disj (φ ψ : Formula V) : (disj φ ψ).IsMolecular := by trivial
@[simp] theorem isMolecular_dia (φ : Formula V) : (dia φ).IsMolecular := by trivial

/-- Sasaki-hook implication $\varphi \to \psi := \neg \varphi \vee (\varphi \wedge \psi)$. -/
def sasakiImp (φ ψ : Formula V) : Formula V :=
  disj (neg φ) (conj φ ψ)

lemma sasakiImp_def (φ ψ : Formula V) :
    sasakiImp φ ψ = disj (neg φ) (conj φ ψ) := by rfl

/-- Biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \wedge (\psi \to \varphi)$. -/
def bicond (φ ψ : Formula V) : Formula V :=
  conj (sasakiImp φ ψ) (sasakiImp ψ φ)

lemma bicond_def (φ ψ : Formula V) :
    bicond φ ψ = conj (sasakiImp φ ψ) (sasakiImp ψ φ) := by rfl

/-- Modal necessity $\square \varphi := \neg \Diamond \neg \varphi$. -/
def box (φ : Formula V) : Formula V :=
  neg (dia (neg φ))

lemma box_def (φ : Formula V) : box φ = neg (dia (neg φ)) := by rfl

/-- Modal paraconsistent (subcontrary) negation $\neg_3 \varphi := \neg \square \varphi$. -/
def paraconsistentNeg (φ : Formula V) : Formula V :=
  neg (box φ)

lemma paraconsistentNeg_def (φ : Formula V) :
    paraconsistentNeg φ = neg (box φ) := by rfl

/-- Propositional homomorphic evaluation of `Formula V` into any `Ortholattice L`, given
assignments for `basic`, `meas`, and `dia` nodes. -/
def evalOrtholattice {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) : Formula V → L
  | basic b => vBasic b
  | meas b => vMeas b
  | neg φ => (evalOrtholattice vBasic vMeas vDia φ)ᶜ
  | conj φ ψ => evalOrtholattice vBasic vMeas vDia φ ⊓ evalOrtholattice vBasic vMeas vDia ψ
  | disj φ ψ => evalOrtholattice vBasic vMeas vDia φ ⊔ evalOrtholattice vBasic vMeas vDia ψ
  | dia φ => vDia φ

@[simp] theorem evalOrtholattice_basic {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) (b : BasicFormula V) :
    evalOrtholattice vBasic vMeas vDia (basic b) = vBasic b := by rfl

@[simp] theorem evalOrtholattice_meas {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) (b : BasicFormula V) :
    evalOrtholattice vBasic vMeas vDia (meas b) = vMeas b := by rfl

@[simp] theorem evalOrtholattice_neg {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) (φ : Formula V) :
    evalOrtholattice vBasic vMeas vDia (neg φ) = (evalOrtholattice vBasic vMeas vDia φ)ᶜ := by rfl

@[simp] theorem evalOrtholattice_conj {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) (φ ψ : Formula V) :
    evalOrtholattice vBasic vMeas vDia (conj φ ψ) =
      evalOrtholattice vBasic vMeas vDia φ ⊓ evalOrtholattice vBasic vMeas vDia ψ := by rfl

@[simp] theorem evalOrtholattice_disj {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) (φ ψ : Formula V) :
    evalOrtholattice vBasic vMeas vDia (disj φ ψ) =
      evalOrtholattice vBasic vMeas vDia φ ⊔ evalOrtholattice vBasic vMeas vDia ψ := by rfl

@[simp] theorem evalOrtholattice_dia {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) (φ : Formula V) :
    evalOrtholattice vBasic vMeas vDia (dia φ) = vDia φ := by rfl

/-- Under ortholattice evaluation, `Formula.sasakiImp` interprets as `Ortholattice.sasakiHook`. -/
theorem evalOrtholattice_sasakiImp {L : Type v} [Ortholattice L]
    (vBasic vMeas : BasicFormula V → L) (vDia : Formula V → L) (φ ψ : Formula V) :
    evalOrtholattice vBasic vMeas vDia (sasakiImp φ ψ) =
      Ortholattice.sasakiHook (evalOrtholattice vBasic vMeas vDia φ)
        (evalOrtholattice vBasic vMeas vDia ψ) := by
  rw [sasakiImp_def, Ortholattice.sasakiHook_def]
  simp

/-- In any `BooleanAlgebra`, `Formula.sasakiImp` reduces to classical material implication
$a^c \sqcup b$. -/
theorem evalOrtholattice_sasakiImp_boolean {B : Type v} [BooleanAlgebra B]
    (vBasic vMeas : BasicFormula V → B) (vDia : Formula V → B) (φ ψ : Formula V) :
    evalOrtholattice vBasic vMeas vDia (sasakiImp φ ψ) =
      (evalOrtholattice vBasic vMeas vDia φ)ᶜ ⊔ evalOrtholattice vBasic vMeas vDia ψ := by
  simp [sasakiImp_def, sup_inf_left]

end Formula

/-! ### Choice-negation pairing ($|\psi\rangle^\perp$) and concrete Schrödinger's cat states -/

/-- An involutive fixed-point-free pairing on state variables `V` assigning to each pure state
$|\psi\rangle$ a distinct orthogonal/contrary partner $|\psi\rangle^\perp$ ($\neg_2 |\psi\rangle$).
-/
structure OrthogonalPairing (V : Type u) where
  /-- Choice-negation / orthogonal partner state $|\psi\rangle^\perp$. -/
  perp : V → V
  /-- Orthogonal complementation on paired states is involutive. -/
  perp_involutive : Function.Involutive perp
  /-- Every state variable is distinct from its orthogonal partner, so $|\psi\rangle \star
  |\psi\rangle^\perp$ is a well-formed basic formula. -/
  perp_ne_self : ∀ ψ : V, perp ψ ≠ ψ

namespace OrthogonalPairing

variable {V : Type u} (P : OrthogonalPairing V)

@[simp] theorem perp_perp (ψ : V) : P.perp (P.perp ψ) = ψ := P.perp_involutive ψ

theorem self_ne_perp (ψ : V) : ψ ≠ P.perp ψ := (P.perp_ne_self ψ).symm

/-- The well-formed basic formula $|\psi\rangle \star |\psi\rangle^\perp \in \mathcal{B}$. -/
def orthSupBasic (ψ : V) : BasicFormula V :=
  BasicFormula.atomSup (P.self_ne_perp ψ)

lemma orthSupBasic_def (ψ : V) :
    P.orthSupBasic ψ = BasicFormula.atomSup (P.self_ne_perp ψ) := by rfl

/-- The superposition formula $|\psi\rangle \star |\psi\rangle^\perp$ in `Formula V`. -/
def orthSup (ψ : V) : Formula V :=
  Formula.stateSup (P.self_ne_perp ψ)

lemma orthSup_def (ψ : V) : P.orthSup ψ = Formula.stateSup (P.self_ne_perp ψ) := by rfl

end OrthogonalPairing

/-- Two-state basis (`alive` vs `dead`) for the Schrödinger's cat system. -/
inductive CatState : Type
  /-- The state $|\mathrm{cat\ alive}\rangle$. -/
  | alive : CatState
  /-- The orthogonal state $|\mathrm{cat\ dead}\rangle = |\mathrm{cat\ alive}\rangle^\perp$. -/
  | dead : CatState
  deriving DecidableEq

namespace CatState

/-- Orthogonal choice-negation pairing swapping `alive` and `dead`. -/
def pairing : OrthogonalPairing CatState where
  perp
    | alive => dead
    | dead => alive
  perp_involutive s := by cases s <;> rfl
  perp_ne_self s := by cases s <;> decide

@[simp] theorem pairing_perp_alive : pairing.perp alive = dead := by rfl
@[simp] theorem pairing_perp_dead : pairing.perp dead = alive := by rfl

end CatState

/-! ### Hilbert-space subspace motivation for choice negation (§3) -/

/-- In any inner product space, if $u \in S$ and $v \in S^\perp$ are both nonzero vectors, then
their superposition $u + v$ is nonzero and belongs neither to $S$ nor to $S^\perp$, witnessing that
subspace membership and orthogonal-complement membership do not exhaust nonzero pure states. -/
theorem hilbert_superposition_not_mem_subspace_or_orthogonal
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (S : Submodule 𝕜 E) {u v : E} (huS : u ∈ S) (hu0 : u ≠ 0) (hvS : v ∈ Sᗮ) (hv0 : v ≠ 0) :
    u + v ≠ 0 ∧ u + v ∉ S ∧ u + v ∉ Sᗮ := by
  have hdisj : Disjoint S Sᗮ := Submodule.orthogonal_disjoint S
  refine ⟨?_, ?_, ?_⟩
  · intro hsum
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left hsum
    have hu_orth : u ∈ Sᗮ := hu_eq ▸ Sᗮ.neg_mem hvS
    exact hu0 (Submodule.disjoint_def.mp hdisj u huS hu_orth)
  · intro hmem
    have hv_in_S : v ∈ S := by
      have hsub : u + v - u ∈ S := S.sub_mem hmem huS
      simpa using hsub
    exact hv0 (Submodule.disjoint_def.mp hdisj v hv_in_S hvS)
  · intro hmem
    have hu_in_orth : u ∈ Sᗮ := by
      have hsub : u + v - v ∈ Sᗮ := Sᗮ.sub_mem hmem hvS
      simpa using hsub
    exact hu0 (Submodule.disjoint_def.mp hdisj u huS hu_in_orth)

/-- Concrete two-dimensional complex Hilbert-space (`EuclideanSpace ℂ (Fin 2)`) witness of a
superposition vector $|0\rangle + |1\rangle$ lying outside both $S = \mathbb{C}|0\rangle$ and its
orthogonal complement $S^\perp = \mathbb{C}|1\rangle$ despite $S \sqcup S^\perp = \top$. -/
theorem qubit_superposition_not_mem_axis_or_orthogonal :
    ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (u v : EuclideanSpace ℂ (Fin 2)),
      S ⊔ Sᗮ = ⊤ ∧ u ∈ S ∧ u ≠ 0 ∧ v ∈ Sᗮ ∧ v ≠ 0 ∧
        u + v ≠ 0 ∧ u + v ∉ S ∧ u + v ∉ Sᗮ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  have he₀S : e₀ ∈ S := Submodule.subset_span (Set.mem_singleton e₀)
  have he₀0 : e₀ ≠ 0 := by
    intro h
    have h0 : e₀.ofLp 0 = 0 := by simp [h]
    simp [e₀] at h0
  have he₁0 : e₁ ≠ 0 := by
    intro h
    have h1 : e₁.ofLp 1 = 0 := by simp [h]
    simp [e₁] at h1
  have he₀e₁_orth : inner ℂ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁S : e₁ ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    simp [inner_smul_left, he₀e₁_orth]
  have htop : S ⊔ Sᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  obtain ⟨hsum0, hnotS, hnotOrth⟩ :=
    hilbert_superposition_not_mem_subspace_or_orthogonal S he₀S he₀0 he₁S he₁0
  exact ⟨S, e₀, e₁, htop, he₀S, he₀0, he₁S, he₁0, hsum0, hnotS, hnotOrth⟩

end Papers.arxiv_1510_08023
