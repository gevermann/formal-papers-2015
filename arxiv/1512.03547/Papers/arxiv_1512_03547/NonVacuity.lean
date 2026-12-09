module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Babai, "Graph Isomorphism in
   Quasipolynomial Time", arXiv:1512.03547 (v2), https://arxiv.org/abs/1512.03547. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_03547.Digraph
public import Papers.arxiv_1512_03547.Hypergraph
public import Papers.arxiv_1512_03547.Quotients
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Non-Vacuity Witnesses

The joint hypotheses of the headline theorems with custom predicates are satisfiable by
non-degenerate examples:

- `prop_alt_sym_hyps`: a unary structure on 4 points (`k = 1`) whose automorphism group is
  `Sym{1, 2, 3}`; `Ψ = {1, 2, 3}` has `|Ψ| = k + 2` and is weakly symmetrical.
- `cor_reg_defect_hyps`: the perfect matching `u ↔ u + 3` on 6 vertices is nontrivial,
  irreflexive and biregular, and `T = {1, 2, 4, 5}` is a defect set (`{0, 3}` is symmetrical).
- `prop_digraph_indep_hyps`: the counterexample digraph `cexE` is nonempty and biregular, with
  the independent set `{0, 3}`.
- `prop_weak_is_strong_hyps`: in the nontrivial single-edge hypergraph `{{0, 1, 2}}` on `Fin 4`,
  `0` and `1` are weak twins via the 3-cycle `(0 1 2)`.
- `prop_proportion_hyps`: the hypergraph `{V}` on 2 points is nonempty, regular and 2-uniform.
- `lem_topfactor_hyps`: `G = S = A₅` (simple and nonabelian), with the trivial subdirect
  decomposition.
- `cor_affected_hyps`: `G = Sym(Fin 5)` acting on `Fin 5` via the identity homomorphism; `φ` is a
  giant representation and `0` is affected.
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

/-- The unary relation "`= 0`" on `Fin 4`. -/
def unaryZero : Unit → Set (Fin 1 → Fin 4) := fun _ ↦ {v | v 0 = 0}

/-- **Non-vacuity of `prop_alt_sym`.** -/
theorem prop_alt_sym_hyps :
    1 + 2 ≤ #({1, 2, 3} : Finset (Fin 4)) ∧ WeaklySymmetrical (relAut unaryZero) {1, 2, 3} := by
  refine ⟨by decide, weaklySymmetrical_of_cyc3_mem (by decide) (by decide) (by decide) ?_⟩
  rw [mem_relAut]
  intro _ v
  have h0 : cyc3 (1 : Fin 4) 2 3 0 = 0 := by decide
  simp only [unaryZero, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · intro h
    rw [← h0] at h
    exact (cyc3 (1 : Fin 4) 2 3).injective h
  · intro h
    rw [h, h0]

/-- The perfect matching `u ↔ u + 3` on `Fin 6`. -/
def matchE (u v : Fin 6) : Prop := v = u + 3

instance : DecidableRel matchE := fun u v ↦ inferInstanceAs (Decidable (v = u + 3))

/-- **Non-vacuity of `cor_reg_defect`.** -/
theorem cor_reg_defect_hyps :
    (∀ v, ¬matchE v v) ∧ IsBiregular matchE ∧ digraphAut matchE ≠ ⊤ ∧
      4 ≤ Fintype.card (Fin 6) ∧ Fintype.card (Fin 6) ≠ 5 ∧
      IsDefectSet (digraphAut matchE) {1, 2, 4, 5} := by
  have hswap : swap (0 : Fin 6) 3 ∈ digraphAut matchE := by
    rw [mem_digraphAut]; decide
  refine ⟨by decide, isBiregular_iff.mpr ⟨1, 1, by decide, by decide⟩, fun h ↦ ?_, by decide,
    by decide, ?_⟩
  · have := mem_digraphAut.mp (h ▸ Subgroup.mem_top (swap (0 : Fin 6) 1)) 0 3
    revert this
    decide
  · have hc : ({1, 2, 4, 5} : Finset (Fin 6))ᶜ = {0, 3} := by decide
    rw [isDefectSet_def, hc, weaklySymmetrical_def]
    refine ⟨by decide, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact (strongTwins_iff.mpr ⟨by decide, hswap⟩).weakTwins
    · exact (strongTwins_iff.mpr ⟨by decide, by rw [swap_comm]; exact hswap⟩).weakTwins
    · exact absurd rfl hxy

/-- **Non-vacuity of `prop_digraph_indep`.** -/
theorem prop_digraph_indep_hyps :
    (∃ u v, cexE u v) ∧ IsBiregular cexE ∧ IsIndependent cexE {0, 3} :=
  ⟨⟨0, 1, by decide⟩, isBiregular_iff.mpr ⟨1, 1, by decide, by decide⟩,
    isIndependent_iff.mpr (by decide)⟩

/-- The nontrivial single-edge hypergraph `{{0, 1, 2}}` on `Fin 4`. -/
@[expose] def singleEdgeHyp : Finset (Finset (Fin 4)) := {{0, 1, 2}}

/-- **Non-vacuity of `prop_weak_is_strong`.** -/
theorem prop_weak_is_strong_hyps :
    singleEdgeHyp.Nonempty ∧ hypAut singleEdgeHyp ≠ ⊤ ∧
      WeakTwins (hypAut singleEdgeHyp) 0 1 := by
  refine ⟨by decide, fun h ↦ ?_,
    weakTwins_iff.mpr ⟨by decide, Or.inr ⟨2, by decide, by decide, ?_⟩⟩⟩
  · have hmem := mem_hypAut.mp (h ▸ Subgroup.mem_top (swap (0 : Fin 4) 3)) {0, 1, 2}
    revert hmem
    decide
  · rw [mem_hypAut]
    intro E
    simp only [singleEdgeHyp, mem_singleton]
    constructor
    · intro hE
      have himg : ({0, 1, 2} : Finset (Fin 4)).image (cyc3 0 1 2) = {0, 1, 2} := by decide
      exact image_injective (cyc3 (0 : Fin 4) 1 2).injective (hE.trans himg.symm)
    · rintro rfl
      decide

/-- **Non-vacuity of `prop_proportion`.** -/
theorem prop_proportion_hyps :
    ({univ} : Finset (Finset (Fin 2))).Nonempty ∧
      (∀ E ∈ ({univ} : Finset (Finset (Fin 2))), #E = 2) ∧
      ∀ x : Fin 2, #{E ∈ ({univ} : Finset (Finset (Fin 2))) | x ∈ E} = 1 := by
  refine ⟨by simp, by simp, by decide⟩

/-- **Non-vacuity of `lem_topfactor`.** `A₅` is a nonabelian simple group, and it is a subdirect
product of the single factor `A₅`. -/
theorem lem_topfactor_hyps :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp), ?_⟩
  have h1 : cyc3 (0 : Fin 5) 1 2 ∈ alternatingGroup (Fin 5) :=
    (isThreeCycle_cyc3 (by decide) (by decide) (by decide)).mem_alternatingGroup
  have h2 : cyc3 (0 : Fin 5) 1 3 ∈ alternatingGroup (Fin 5) :=
    (isThreeCycle_cyc3 (by decide) (by decide) (by decide)).mem_alternatingGroup
  have hne : cyc3 (0 : Fin 5) 1 2 * cyc3 0 1 3 ≠ cyc3 0 1 3 * cyc3 0 1 2 := by decide
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- **Non-vacuity of `cor_affected`.** -/
theorem cor_affected_hyps :
    IsGiantRep (MonoidHom.id (Perm (Fin 5))) ∧
      IsAffected (MonoidHom.id (Perm (Fin 5))) (0 : Fin 5) ∧
      (1 : Fin 5) ∈ MulAction.orbit (Perm (Fin 5)) (0 : Fin 5) := by
  refine ⟨isGiantRep_iff.mpr fun σ _ ↦ ⟨σ, rfl⟩, isAffected_iff.mpr fun hle ↦ ?_,
    ⟨swap (0 : Fin 5) 1, by decide⟩⟩
  have hmem : cyc3 (0 : Fin 5) 1 2 ∈
      (MulAction.stabilizer (Perm (Fin 5)) (0 : Fin 5)).map (MonoidHom.id (Perm (Fin 5))) :=
    hle (isThreeCycle_cyc3 (by decide) (by decide) (by decide)).mem_alternatingGroup
  rcases hmem with ⟨σ, hσ, hσeq⟩
  have hfix : cyc3 (0 : Fin 5) 1 2 0 = 0 := by
    rw [← hσeq]
    exact MulAction.mem_stabilizer_iff.mp hσ
  revert hfix
  decide

end Papers.arxiv_1512_03547
