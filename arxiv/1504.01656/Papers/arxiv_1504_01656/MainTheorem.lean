module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Lauria, Jakob Nordström, "Tight
   Size-Degree Bounds for Sums-of-Squares Proofs", arXiv:1504.01656,
   https://arxiv.org/abs/1504.01656. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1504_01656.CliqueDegree
public import Papers.arxiv_1504_01656.SizeLowerBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Size-Degree Trade-off Theorem for Sums-of-Squares Proofs

This module formalizes Section 4.3 and Theorem 1.1 of Massimo Lauria and Jakob Nordström,
*Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`): combining the
`k`-clique SOS domain-degree lower bound (Theorem 3.9, `thm:degreelowerbound`) with the
relativization resolution upper bound (Proposition 4.7, `stm:relupperbound`) and the relativized
SOS size lower bound (Theorem 4.11, `thm:size-lower-bounds`) to establish the main size-degree
lower bound (Theorem 4.12, `thm:main-results`) and its asymptotic regime (Theorem 1.1,
`th:main-result-informal`).

## Main definitions

* `Papers.arxiv_1504_01656.exampleDegreeFn`: explicit monotone unbounded degree schedule
  `m ↦ max 1 (Nat.log 2 m / 8)` witnessing non-vacuity of the main theorem's hypotheses.

## Main results

* `Papers.arxiv_1504_01656.relativize_cliqueFormulaPair_width_le_four`: every relativized
  `k`-clique formula is a 4-CNF.
* `Papers.arxiv_1504_01656.relativized_clique_sos_size_linear`: unconditional linear SOS size
  lower bound `m - k < 2 * r.size` handling the constant-`k` regime without fudge factors.
* `Papers.arxiv_1504_01656.main_size_degree_tradeoff`: **Theorem 4.12 (`thm:main-results`)**.
* `Papers.arxiv_1504_01656.main_result_informal_regime`: **Theorem 1.1
  (`th:main-result-informal`)** in the `k(m) ≤ m ^ δ` (`0 < δ < α₀ / 2`) regime.
* `Papers.arxiv_1504_01656.main_theorem_witness`: unconditional non-degenerate instantiation
  of `main_size_degree_tradeoff` on `exampleDegreeFn`.
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

/-! ### Structural Properties of `cliqueFormulaPair` and Its Relativization -/

/-- Every clause `c` of `cliqueFormulaPair k N G` satisfies
`c.width + (clauseDomIndices c).card ≤ 4`
(edge clauses have width `≤ 2` and `≤ 2` domain indices; all other clauses have width `≤ 3` and
`1` domain index). -/
theorem cliqueFormulaPair_width_add_domWidth_le_four {k N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {c : Clause (Fin k × (Fin N ⊕ Fin (N + 1)))}
    (hc : c ∈ cliqueFormulaPair k N G) :
    c.width + (clauseDomIndices c).card ≤ 4 := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  rw [mem_cliqueFormula_iff] at hc₀
  rcases hc₀ with h1 | h2 | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i, i', u, v, _, _, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    have hw : (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]).width ≤ 2 :=
      (List.toFinset_card_le _).trans (by simp [Clause.relabel])
    have hd : (clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)])).card ≤ 2 := by
      have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
          [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]) ⊆ {i, i'} := by
        intro x hx
        simpa [Clause.relabel] using hx
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · obtain ⟨i, u, v, _, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    have hw : (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x i u, false), (CliqueVar.x i v, false)]).width ≤ 2 :=
      (List.toFinset_card_le _).trans (by simp [Clause.relabel])
    have hd : (clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x i u, false), (CliqueVar.x i v, false)])).card ≤ 1 := by
      have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
          [(CliqueVar.x i u, false), (CliqueVar.x i v, false)]) ⊆ {i} := by
        intro x hx
        simpa [Clause.relabel] using hx
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · have hw : (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z i (0 : Fin (N + 1)), true)]).width ≤ 1 :=
      (List.toFinset_card_le _).trans (by simp [Clause.relabel])
    have hd : (clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z i (0 : Fin (N + 1)), true)])).card ≤ 1 := by
      have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
          [(CliqueVar.z i (0 : Fin (N + 1)), true)]) ⊆ {i} := by
        intro x hx
        simpa [Clause.relabel] using hx
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · have hw : (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
          (CliqueVar.z i j.succ, true)]).width ≤ 3 :=
      (List.toFinset_card_le _).trans (by simp [Clause.relabel])
    have hd : (clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
          (CliqueVar.z i j.succ, true)])).card ≤ 1 := by
      have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
          [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
            (CliqueVar.z i j.succ, true)]) ⊆ {i} := by
        intro x hx
        simpa [Clause.relabel] using hx
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · have hw : (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z i (Fin.last N), false)]).width ≤ 1 :=
      (List.toFinset_card_le _).trans (by simp [Clause.relabel])
    have hd : (clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z i (Fin.last N), false)])).card ≤ 1 := by
      have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair k N)
          [(CliqueVar.z i (Fin.last N), false)]) ⊆ {i} := by
        intro x hx
        simpa [Clause.relabel] using hx
      exact (Finset.card_le_card hsub).trans (by simp)
    omega

/-- The relativized `k`-clique formula `relativize k m (cliqueFormulaPair m N G)` is a 4-CNF. -/
theorem relativize_cliqueFormulaPair_width_le_four {k m N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {c : Clause (RelVar k m (Fin N ⊕ Fin (N + 1)))}
    (hc : c ∈ relativize k m (cliqueFormulaPair m N G)) :
    c.width ≤ 4 := by
  rw [mem_relativize_iff] at hc
  rcases hc with h1 | h2
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h1
    have hfin : (c₀.relabel (RelVar.thr (Aux := Fin N ⊕ Fin (N + 1)))).toFinset =
        c₀.toFinset.image (Prod.map (RelVar.thr (Aux := Fin N ⊕ Fin (N + 1))) id) := by
      ext ⟨v, b⟩; simp [Clause.relabel]
    calc (c₀.relabel (RelVar.thr (Aux := Fin N ⊕ Fin (N + 1)))).width
        = (c₀.toFinset.image (Prod.map (RelVar.thr (Aux := Fin N ⊕ Fin (N + 1))) id)).card := by
            rw [Clause.width, hfin]
      _ ≤ c₀.toFinset.card := Finset.card_image_le
      _ ≤ 3 := thresholdFormula_width_le_three hc₀
      _ ≤ 4 := by norm_num
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h2
    rw [guardClause_eq_append, Clause.width, List.toFinset_append]
    refine (Finset.card_union_le _ _).trans ?_
    have hguard : (((clauseDomIndices c₀).toList.map fun i ↦
        (RelVar.thr (k := k) (Aux := Fin N ⊕ Fin (N + 1)) (.guard i), false)).toFinset).card ≤
        (clauseDomIndices c₀).card :=
      (List.toFinset_card_le _).trans (by simp)
    have hfin : (c₀.relabel (fun v ↦ RelVar.base (k := k) v.1 v.2)).toFinset =
        c₀.toFinset.image (Prod.map (fun v ↦ RelVar.base (k := k) v.1 v.2) id) := by
      ext ⟨v, b⟩; simp [Clause.relabel]
    have hbase : (c₀.relabel (fun v ↦ RelVar.base (k := k) v.1 v.2)).toFinset.card ≤ c₀.width := by
      rw [hfin]; exact Finset.card_image_le
    have hsum := cliqueFormulaPair_width_add_domWidth_le_four G hc₀
    omega

/-- Every clause of `cliqueFormulaPair m N G` mentions at least `1` and at most `2` domain
indices. -/
theorem cliqueFormulaPair_domIndices_bounds {m N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {c : Clause (Fin m × (Fin N ⊕ Fin (N + 1)))}
    (hc : c ∈ cliqueFormulaPair m N G) :
    (clauseDomIndices c).Nonempty ∧ (clauseDomIndices c).card ≤ 2 := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  rw [mem_cliqueFormula_iff] at hc₀
  rcases hc₀ with h1 | h2 | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i, i', u, v, _, _, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    refine ⟨⟨i, by simp [Clause.relabel]⟩, ?_⟩
    have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair m N)
        [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]) ⊆ {i, i'} := by
      intro x hx; simpa [Clause.relabel] using hx
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · obtain ⟨i, u, v, _, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    refine ⟨⟨i, by simp [Clause.relabel]⟩, ?_⟩
    have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair m N)
        [(CliqueVar.x i u, false), (CliqueVar.x i v, false)]) ⊆ {i} := by
      intro x hx; simpa [Clause.relabel] using hx
    exact (Finset.card_le_card hsub).trans (by simp)
  · refine ⟨⟨i, by simp [Clause.relabel]⟩, ?_⟩
    have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair m N)
        [(CliqueVar.z i (0 : Fin (N + 1)), true)]) ⊆ {i} := by
      intro x hx; simpa [Clause.relabel] using hx
    exact (Finset.card_le_card hsub).trans (by simp)
  · refine ⟨⟨i, by simp [Clause.relabel]⟩, ?_⟩
    have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair m N)
        [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
          (CliqueVar.z i j.succ, true)]) ⊆ {i} := by
      intro x hx; simpa [Clause.relabel] using hx
    exact (Finset.card_le_card hsub).trans (by simp)
  · refine ⟨⟨i, by simp [Clause.relabel]⟩, ?_⟩
    have hsub : clauseDomIndices (Clause.relabel (cliqueVarEquivPair m N)
        [(CliqueVar.z i (Fin.last N), false)]) ⊆ {i} := by
      intro x hx; simpa [Clause.relabel] using hx
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Pullback property of `cliqueFormulaPair`: any clause of `cliqueFormulaPair m N G` whose domain
indices all lie inside a `k`-subset `D ⊆ Fin m` is the image under `canonEmb D` of a clause of
`cliqueFormulaPair k N G`. -/
theorem cliqueFormulaPair_pull {k m N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : { D : Finset (Fin m) // D.card = k })
    {c₁ : Clause (Fin m × (Fin N ⊕ Fin (N + 1)))}
    (hc₁ : c₁ ∈ cliqueFormulaPair m N G) (hsub : clauseDomIndices c₁ ⊆ D.1) :
    ∃ c₀ ∈ cliqueFormulaPair k N G,
      (c₀.relabel (Prod.map (canonEmb D) id)).toFinset = c₁.toFinset := by
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc₁
  rw [mem_cliqueFormula_iff] at hc'
  rcases hc' with h1 | h2 | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i, i', u, v, hii', hadj, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    have hiD : i ∈ D.1 := hsub (by simp [Clause.relabel])
    have hi'D : i' ∈ D.1 := hsub (by simp [Clause.relabel])
    obtain ⟨r, hr⟩ := canonEmb_surj D hiD
    obtain ⟨r', hr'⟩ := canonEmb_surj D hi'D
    have hrr' : r ≠ r' := fun h ↦ hii' (by rw [← hr, ← hr', h])
    refine ⟨Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x r u, false), (CliqueVar.x r' v, false)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_edge hrr' hadj, rfl⟩, ?_⟩
    simp [Clause.relabel, hr, hr']
  · obtain ⟨i, u, v, huv, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    have hiD : i ∈ D.1 := hsub (by simp [Clause.relabel])
    obtain ⟨r, hr⟩ := canonEmb_surj D hiD
    refine ⟨Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x r u, false), (CliqueVar.x r v, false)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_func G huv, rfl⟩, ?_⟩
    simp [Clause.relabel, hr]
  · have hiD : i ∈ D.1 := hsub (by simp [Clause.relabel])
    obtain ⟨r, hr⟩ := canonEmb_surj D hiD
    refine ⟨Clause.relabel (cliqueVarEquivPair k N) [(CliqueVar.z r (0 : Fin (N + 1)), true)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_z0 G r, rfl⟩, ?_⟩
    simp [Clause.relabel, hr]
  · have hiD : i ∈ D.1 := hsub (by simp [Clause.relabel])
    obtain ⟨r, hr⟩ := canonEmb_surj D hiD
    refine ⟨Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z r j.castSucc, false), (CliqueVar.x r j, true),
          (CliqueVar.z r j.succ, true)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_step G r j, rfl⟩, ?_⟩
    simp [Clause.relabel, hr]
  · have hiD : i ∈ D.1 := hsub (by simp [Clause.relabel])
    obtain ⟨r, hr⟩ := canonEmb_surj D hiD
    refine ⟨Clause.relabel (cliqueVarEquivPair k N) [(CliqueVar.z r (Fin.last N), false)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_zLast G r, rfl⟩, ?_⟩
    simp [Clause.relabel, hr]

/-- Equivalence of SOS domain-degree refutability between `cliqueFormulaPair k N G` (under
`pairDom`) and `cliqueFormula k N G` (under `cliqueDom`). -/
theorem cliqueFormulaPair_sos_domDegree_iff {k N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    SosRefutableInDomDegree pairDom ∅ (cnfIneqPolys (cliqueFormulaPair k N G)) d ↔
      SosRefutableInDomDegree cliqueDom ∅ (cnfIneqPolys (cliqueFormula k N G)) d := by
  let e := cliqueVarEquivPair k N
  constructor
  · intro hr
    refine SosDerivation.relabel_equiv_domDegree e.symm pairDom cliqueDom
      (fun p ↦ by rcases p with ⟨i, u | j⟩ <;> rfl) (by simp) ?_ hr
    rintro h ⟨c, hc, rfl⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    refine ⟨c₀, hc₀, ?_⟩
    rw [clauseIneqPoly_relabel e.symm.injective]
    congr 1
    change c₀ = (c₀.map _).map _
    rw [List.map_map]
    conv_lhs => rw [← List.map_id c₀]
    congr 1
    funext ⟨v, b⟩
    simp [e]
  · intro hr
    refine SosDerivation.relabel_equiv_domDegree e cliqueDom pairDom
      (fun v ↦ by cases v <;> rfl) (by simp) ?_ hr
    rintro h ⟨c₀, hc₀, rfl⟩
    exact ⟨c₀.relabel e, List.mem_map.2 ⟨c₀, hc₀, rfl⟩,
      (clauseIneqPoly_relabel e.injective c₀).symm⟩

/-! ### Unconditional Linear SOS Size Lower Bound (Small-`k` Regime) -/

/-- Any SOS refutation of `relativize k m (cliqueFormulaPair m N G)` (`k ≤ m`) satisfies the
linear size lower bound `m - k < 2 * r.size`. In particular, when `16 * k ≤ m`, every refutation
must have size strictly exceeding `m / 4`. -/
theorem relativized_clique_sos_size_linear {k m N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hkm : k ≤ m)
    (r : SosRefutation ∅ (cnfIneqPolys (relativize k m (cliqueFormulaPair m N G)))) :
    m - k < 2 * r.size := by
  classical
  let domOf : SosSummand (RelVar k m (Fin N ⊕ Fin (N + 1))) → Finset (Fin m) := fun s ↦
    if h : ∃ c ∈ cliqueFormulaPair m N G, s.ineq = some (clauseIneqPoly (guardClause (k := k) c))
    then clauseDomIndices (Classical.choose h)
    else ∅
  have hdomOf_card : ∀ s, (domOf s).card ≤ 2 := fun s ↦ by
    dsimp only [domOf]
    split_ifs with h
    · exact (cliqueFormulaPair_domIndices_bounds G (Classical.choose_spec h).1).2
    · simp
  let S_used : Finset (Fin m) := r.summands.toFinset.biUnion domOf
  have hS_le : S_used.card ≤ 2 * r.size := by
    have h1 : S_used.card ≤ ∑ s ∈ r.summands.toFinset, (domOf s).card := Finset.card_biUnion_le
    have h2 : ∑ s ∈ r.summands.toFinset, (domOf s).card ≤ 2 * r.summands.toFinset.card := by
      calc ∑ s ∈ r.summands.toFinset, (domOf s).card
          ≤ ∑ _s ∈ r.summands.toFinset, 2 := Finset.sum_le_sum fun s _ ↦ hdomOf_card s
        _ = 2 * r.summands.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : r.summands.toFinset.card ≤ r.summands.length := List.toFinset_card_le _
    have h4 : r.summands.length ≤ r.size := by
      have hlen : ∀ (L : List (SosSummand (RelVar k m (Fin N ⊕ Fin (N + 1))))),
          L.length ≤ (L.map SosSummand.size).sum := fun L ↦ by
        induction L with
        | nil => simp
        | cons s l ih =>
          rw [List.length_cons, List.map_cons, List.sum_cons]
          have := s.q_monomialCount_add_one_le_size
          omega
      exact (hlen r.summands).trans r.summands_size_le_size
    omega
  by_contra hnot
  push Not at hnot
  have hcompl_ge : k ≤ (Finset.univ \ S_used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_used), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcompl_ge
  let D' : { D : Finset (Fin m) // D.card = k } := ⟨D, hDcard⟩
  let α : RelVar k m (Fin N ⊕ Fin (N + 1)) → Bool
    | .thr tv => thresholdWitness (fun i ↦ decide (i ∈ D)) (canonEmb D') tv
    | .base _ _ => false
  have heq0 : r.eqTerms = [] := by
    cases he : r.eqTerms with
    | nil => rfl
    | cons t _ => exact False.elim (r.eqTerm_mem t (by simp [he]))
  have hsum_nonneg : 0 ≤ (r.summands.map fun s ↦ eval α s.toPoly).sum := by
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    refine s.eval_toPoly_nonneg (r.weight_nonneg s hs) α fun h hh ↦ ?_
    obtain ⟨c, hc, rfl⟩ := r.ineq_mem s hs h hh
    rw [mem_relativize_iff] at hc
    rcases hc with hthr | hguard
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hthr
      rw [eval_clauseIneqPoly_nonneg_iff]
      have hsat : CNF.eval (thresholdWitness (fun i ↦ decide (i ∈ D)) (canonEmb D'))
          (thresholdFormula k m) = true :=
        thresholdFormula_eval_witness (fun i ↦ decide (i ∈ D)) (canonEmb D')
          (fun ℓ ↦ decide_eq_true (canonEmb_mem D' ℓ))
      have hc₀_t : c₀.eval (thresholdWitness (fun i ↦ decide (i ∈ D)) (canonEmb D')) = true :=
        (CNF.eval_eq_true_iff _ _).1 hsat c₀ hc₀
      obtain ⟨⟨v, b⟩, hv_mem, hv_eq⟩ := (Clause.eval_eq_true_iff _ _).1 hc₀_t
      exact (Clause.eval_eq_true_iff _ _).2
        ⟨(RelVar.thr v, b), List.mem_map.2 ⟨(v, b), hv_mem, rfl⟩, hv_eq⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hguard
      have hex : ∃ c ∈ cliqueFormulaPair m N G,
          s.ineq = some (clauseIneqPoly (guardClause (k := k) c)) := ⟨c₀, hc₀, hh⟩
      let c₁ := Classical.choose hex
      have hc₁_mem : c₁ ∈ cliqueFormulaPair m N G := (Classical.choose_spec hex).1
      have hc₁_eq : clauseIneqPoly (guardClause (k := k) c₁) =
          clauseIneqPoly (guardClause (k := k) c₀) :=
        Option.some.inj ((Classical.choose_spec hex).2.symm.trans hh)
      rw [← hc₁_eq, eval_clauseIneqPoly_nonneg_iff]
      obtain ⟨i₀, hi₀⟩ := (cliqueFormulaPair_domIndices_bounds G hc₁_mem).1
      have hi₀_S : i₀ ∈ S_used := by
        refine Finset.mem_biUnion.2 ⟨s, List.mem_toFinset.2 hs, ?_⟩
        simp only [domOf, hex, ↓reduceDIte]
        exact hi₀
      have hi₀_notD : i₀ ∉ D := fun hiD ↦ (Finset.mem_sdiff.1 (hDsub hiD)).2 hi₀_S
      refine (Clause.eval_eq_true_iff _ _).2
        ⟨(RelVar.thr (.guard i₀), false), ?_, by simp [α, hi₀_notD]⟩
      exact List.mem_append_left _ (List.mem_map.2 ⟨i₀, Finset.mem_toList.2 hi₀, rfl⟩)
  have hev := congrArg (eval α) r.eq
  rw [heq0, List.map_nil, List.sum_nil, zero_add, map_list_sum, List.map_map, map_neg,
    map_one] at hev
  change (r.summands.map fun s ↦ eval α s.toPoly).sum = -1 at hev
  linarith

/-! ### Theorem 4.12 (`thm:main-results`): Main Size-Degree Trade-off -/

private theorem choose_le_pow (m k : ℕ) : m.choose k ≤ m ^ k := by
  calc m.choose k ≤ m.descFactorial k := by
        have h := Nat.descFactorial_eq_factorial_mul_choose m k
        have hpos : 1 ≤ k.factorial := Nat.factorial_pos k
        nlinarith
    _ ≤ m ^ k := Nat.descFactorial_le_pow m k

/-- **Theorem 4.12 (`thm:main-results`)**: There exist universal constants `C_cl, C_var, C_res ≥ 1`
and `α₀ ∈ (0, 1)` such that for every degree schedule `k : ℕ → ℕ` satisfying
`1 ≤ k m ≤ m / (4 log₂ m)` for all `m ≥ 16`, there is a family of 4-CNF formulas `F m` over finite
variable sets `V m` (`m ≥ 16`) with:
* at most `C_cl * k m * m ^ 2` clauses and at most `C_var * k m * m` variables;
* a resolution refutation of size at most `(C_res * k m) ^ (k m) * m ^ (k m)` and width at most
  `2 * k m + 1`;
* every multilinear sums-of-squares refutation requiring monomial size strictly greater than
  `m ^ (α₀ * k m) / (4 * k m * log₂ m) ^ (k m)`. -/
theorem main_size_degree_tradeoff :
    ∃ (C_cl C_var C_res : ℕ) (α₀ : ℝ),
      1 ≤ C_cl ∧ 1 ≤ C_var ∧ 1 ≤ C_res ∧ 0 < α₀ ∧ α₀ < 1 ∧
      ∀ (k : ℕ → ℕ),
        (∀ m : ℕ, 16 ≤ m → 1 ≤ k m ∧ (k m : ℝ) ≤ (m : ℝ) / (4 * log2 (m : ℝ))) →
        ∀ m : ℕ, 16 ≤ m →
          ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : CNF V),
            (∀ c ∈ F, c.width ≤ 4) ∧
            F.length ≤ C_cl * k m * m ^ 2 ∧
            Fintype.card V ≤ C_var * k m * m ∧
            ResRefutableInSizeWidth F
              ((C_res * k m) ^ (k m) * m ^ (k m)) (2 * k m + 1) ∧
            (∀ r : SosRefutation ∅ (cnfIneqPolys F),
              (m : ℝ) ^ (α₀ * (k m : ℝ)) /
                (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) < (r.size : ℝ)) := by
  obtain ⟨N₀, C_ne, α₃, hN₀1, hCne1, hα₃_pos, hα₃_lt1, hclique⟩ := clique_sos_degree_lower_bound
  let C_cl : ℕ := C_ne + N₀ ^ 2 + N₀ + 7
  let C_var : ℕ := 2 * N₀ + 5
  let C_res : ℕ := 43 * N₀
  let α₀ : ℝ := α₃ / 6
  refine ⟨C_cl, C_var, C_res, α₀, by omega, by omega, by omega,
    by dsimp only [α₀]; linarith, by dsimp only [α₀]; linarith, ?_⟩
  intro k hk m hm16
  obtain ⟨hk1, hkm⟩ := hk m hm16
  have hlog4 : 4 ≤ log2 (m : ℝ) := four_le_log2_of_ge_sixteen hm16
  have hlog_pos : 0 < log2 (m : ℝ) := by linarith
  have h16k_le_m : 16 * k m ≤ m := by
    have h1 : (k m : ℝ) * (4 * log2 (m : ℝ)) ≤ (m : ℝ) := (le_div_iff₀ (by positivity)).1 hkm
    have h2 : (16 : ℝ) * (k m : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast h2
  have hk_le_m : k m ≤ m := by omega
  obtain ⟨N, G, hdec, hN_le, hnonAdj_le, _, hres_clique, hsos_clique⟩ := hclique (k m) hk1
  let : DecidableRel G.Adj := hdec
  let Aux := Fin N ⊕ Fin (N + 1)
  let V := RelVar (k m) m Aux
  let F : CNF V := relativize (k m) m (cliqueFormulaPair m N G)
  refine ⟨V, inferInstance, inferInstance, F, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. 4-CNF
    exact fun c hc ↦ relativize_cliqueFormulaPair_width_le_four G hc
  · -- 2. Clause count `≤ C_cl * k m * m ^ 2`
    have hrel_len := relativize_length_le (k := k m) (m := m) (cliqueFormulaPair m N G)
    have hcp_len : (cliqueFormulaPair m N G).length ≤
        m * m * nonAdjPairCount G + m * N * N + m * (N + 2) := by
      rw [cliqueFormulaPair_length]
      exact cliqueFormula_length_le m N G
    have h1 : (k m) ^ 2 * m ≤ k m * m ^ 2 := by
      calc (k m) ^ 2 * m = k m * (k m * m) := by ring
        _ ≤ k m * (m * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk_le_m)
        _ = k m * m ^ 2 := by ring
    have h2 : 2 * k m * m ≤ 2 * k m * m ^ 2 := by
      calc 2 * k m * m = 2 * k m * m * 1 := (mul_one _).symm
        _ ≤ 2 * k m * m * m := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * k m * m ^ 2 := by ring
    have h3 : 2 * k m ≤ 2 * k m * m ^ 2 := by
      have hm2 : 1 ≤ m ^ 2 := by nlinarith
      calc 2 * k m = 2 * k m * 1 := (mul_one _).symm
        _ ≤ 2 * k m * m ^ 2 := Nat.mul_le_mul_left _ hm2
    have h4 : m * m * nonAdjPairCount G ≤ C_ne * k m * m ^ 2 := by
      calc m * m * nonAdjPairCount G ≤ m * m * (C_ne * k m) := Nat.mul_le_mul_left _ hnonAdj_le
        _ = C_ne * k m * m ^ 2 := by ring
    have h5 : m * N * N ≤ N₀ ^ 2 * k m * m ^ 2 := by
      have hNsq : N * N ≤ N₀ ^ 2 * (k m) ^ 2 := by
        calc N * N ≤ (k m * N₀) * (k m * N₀) := Nat.mul_le_mul hN_le hN_le
          _ = N₀ ^ 2 * (k m) ^ 2 := by ring
      calc m * N * N = m * (N * N) := by ring
        _ ≤ m * (N₀ ^ 2 * (k m) ^ 2) := Nat.mul_le_mul_left m hNsq
        _ = N₀ ^ 2 * ((k m) ^ 2 * m) := by ring
        _ ≤ N₀ ^ 2 * (k m * m ^ 2) := Nat.mul_le_mul_left (N₀ ^ 2) h1
        _ = N₀ ^ 2 * k m * m ^ 2 := by ring
    have h6 : m * (N + 2) ≤ (N₀ + 2) * k m * m ^ 2 := by
      have hN2 : N + 2 ≤ (N₀ + 2) * k m := by
        calc N + 2 ≤ k m * N₀ + 2 * k m := Nat.add_le_add hN_le (by omega)
          _ = (N₀ + 2) * k m := by ring
      calc m * (N + 2) ≤ m * ((N₀ + 2) * k m) := Nat.mul_le_mul_left m hN2
        _ = (N₀ + 2) * k m * m * 1 := by ring
        _ ≤ (N₀ + 2) * k m * m * m := Nat.mul_le_mul_left _ (by omega)
        _ = (N₀ + 2) * k m * m ^ 2 := by ring
    have hkm_sq : k m * k m * m = (k m) ^ 2 * m := by ring
    calc F.length
        ≤ k m * k m * m + 2 * k m * m + 2 * k m + (cliqueFormulaPair m N G).length := hrel_len
      _ ≤ (k m) ^ 2 * m + 2 * k m * m + 2 * k m +
            (m * m * nonAdjPairCount G + m * N * N + m * (N + 2)) := by
          rw [hkm_sq]
          exact Nat.add_le_add_left hcp_len _
      _ ≤ k m * m ^ 2 + 2 * k m * m ^ 2 + 2 * k m * m ^ 2 +
            (C_ne * k m * m ^ 2 + N₀ ^ 2 * k m * m ^ 2 + (N₀ + 2) * k m * m ^ 2) := by
          omega
      _ = C_cl * k m * m ^ 2 := by dsimp only [C_cl]; ring
  · -- 3. Variable count `≤ C_var * k m * m`
    have hcard : Fintype.card V = m + k m * (2 * m + 1) + m * (2 * N + 1) := by
      dsimp only [V, Aux]
      rw [RelVar.card_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      ring
    have hm_le : m ≤ k m * m := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ k m * m := Nat.mul_le_mul_right m hk1
    have hmid_le : k m * (2 * m + 1) ≤ 3 * k m * m := by
      calc k m * (2 * m + 1) ≤ k m * (2 * m + m) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * k m * m := by ring
    have hbase_le : m * (2 * N + 1) ≤ (2 * N₀ + 1) * k m * m := by
      have h2N : 2 * N + 1 ≤ (2 * N₀ + 1) * k m := by
        calc 2 * N + 1 ≤ 2 * (k m * N₀) + k m :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 hN_le) hk1
          _ = (2 * N₀ + 1) * k m := by ring
      calc m * (2 * N + 1) ≤ m * ((2 * N₀ + 1) * k m) := Nat.mul_le_mul_left m h2N
        _ = (2 * N₀ + 1) * k m * m := by ring
    calc Fintype.card V = m + k m * (2 * m + 1) + m * (2 * N + 1) := hcard
      _ ≤ k m * m + 3 * k m * m + (2 * N₀ + 1) * k m * m := by omega
      _ = C_var * k m * m := by dsimp only [C_var]; ring
  · -- 4. Resolution upper bound: size `≤ (C_res * k m) ^ (k m) * m ^ (k m)`, width `≤ 2 * k m + 1`
    have hres_pair : ResRefutableInSizeWidth (cliqueFormulaPair (k m) N G)
        (16 * N ^ (k m) + 11) (k m + 1) := by
      obtain ⟨ls, hproof, hnil, hlen, hw⟩ := hres_clique
      let e := cliqueVarEquivPair (k m) N
      refine ⟨ls.map (Clause.relabel e), hproof.relabel e.injective,
        List.mem_map.2 ⟨[], hnil, rfl⟩, by simpa using hlen, fun c hc ↦ ?_⟩
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      have hfin : (c₀.relabel e).toFinset = c₀.toFinset.image (Prod.map e id) := by
        ext ⟨v, b⟩; simp [Clause.relabel]
      calc (c₀.relabel e).width = (c₀.toFinset.image (Prod.map e id)).card := by
            rw [Clause.width, hfin]
        _ ≤ c₀.toFinset.card := Finset.card_image_le
        _ ≤ k m + 1 := hw c₀ hc₀
    have hrel_res := relativized_resolution_upper_bound hk1 (by omega : 1 ≤ m)
      (fun ι _ hc ↦ cliqueFormulaPair_copy_mem G ι hc) hres_pair
    obtain ⟨ls, hproof, hnil, hlen, hw⟩ := hrel_res
    refine ⟨ls, hproof, hnil, ?_, fun c hc ↦ (hw c hc).trans (by omega)⟩
    have hpow_ge : 1 ≤ (k m * N₀) ^ (k m) := Nat.one_le_pow _ _ (by nlinarith)
    have hkm_le_pow : k m ≤ (k m * N₀) ^ (k m) := by
      calc k m = k m ^ 1 := (pow_one _).symm
        _ ≤ (k m) ^ (k m) := Nat.pow_le_pow_right hk1 hk1
        _ ≤ (k m * N₀) ^ (k m) := Nat.pow_le_pow_left (by nlinarith) (k m)
    have hNpow : N ^ (k m) ≤ (k m * N₀) ^ (k m) := Nat.pow_le_pow_left hN_le (k m)
    have h43_le : 43 ≤ 43 ^ (k m) := by
      calc 43 = 43 ^ 1 := (pow_one 43).symm
        _ ≤ 43 ^ (k m) := Nat.pow_le_pow_right (by norm_num) hk1
    have hch : m.choose (k m) ≤ m ^ (k m) := choose_le_pow m (k m)
    have hcoef : (16 * N ^ (k m) + 11 + 1) + (12 * k m + 3) ≤ (C_res * k m) ^ (k m) := by
      calc (16 * N ^ (k m) + 11 + 1) + (12 * k m + 3)
          ≤ 43 * (k m * N₀) ^ (k m) := by omega
        _ ≤ 43 ^ (k m) * (k m * N₀) ^ (k m) := Nat.mul_le_mul_right _ h43_le
        _ = (43 * (k m * N₀)) ^ (k m) := (mul_pow 43 (k m * N₀) (k m)).symm
        _ = (C_res * k m) ^ (k m) := by dsimp only [C_res]; ring_nf
    calc ls.length
        ≤ (16 * N ^ (k m) + 11 + 1) * m.choose (k m) + (12 * k m + 3) * m ^ (k m) := hlen
      _ ≤ (16 * N ^ (k m) + 11 + 1) * m ^ (k m) + (12 * k m + 3) * m ^ (k m) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hch) _
      _ = ((16 * N ^ (k m) + 11 + 1) + (12 * k m + 3)) * m ^ (k m) := (add_mul _ _ _).symm
      _ ≤ (C_res * k m) ^ (k m) * m ^ (k m) := Nat.mul_le_mul_right _ hcoef
  · -- 5. SOS size lower bound
    intro r
    have h4kl_ge16 : (16 : ℝ) ≤ 4 * (k m : ℝ) * log2 (m : ℝ) := by
      have : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hk1
      nlinarith
    have h4kl_pos : (0 : ℝ) < (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) := by
      have : (0 : ℝ) < 4 * (k m : ℝ) * log2 (m : ℝ) := by linarith
      positivity
    by_cases hsmall : α₃ * (k m : ℝ) < 2
    · -- Small `k` (`α₃ * k m < 2`): linear bound `m - k m < 2 * r.size` beats `m / 16`
      have hlin := relativized_clique_sos_size_linear G hk_le_m r
      have hlin_r : ((m - k m : ℕ) : ℝ) < 2 * (r.size : ℝ) := by exact_mod_cast hlin
      have hsub_r : (m : ℝ) - (k m : ℝ) = ((m - k m : ℕ) : ℝ) := (Nat.cast_sub hk_le_m).symm
      have h16k_r : (16 : ℝ) * (k m : ℝ) ≤ (m : ℝ) := by exact_mod_cast h16k_le_m
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hexp_le1 : α₀ * (k m : ℝ) ≤ 1 := by dsimp only [α₀]; linarith
      have hnum_le : (m : ℝ) ^ (α₀ * (k m : ℝ)) ≤ (m : ℝ) := by
        calc (m : ℝ) ^ (α₀ * (k m : ℝ)) ≤ (m : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp_le1
          _ = (m : ℝ) := Real.rpow_one _
      have hden_ge16 : (16 : ℝ) ≤ (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) := by
        calc (16 : ℝ) = (16 : ℝ) ^ (1 : ℕ) := (pow_one 16).symm
          _ ≤ (16 : ℝ) ^ (k m) := pow_le_pow_right₀ (by norm_num) hk1
          _ ≤ (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) :=
              pow_le_pow_left₀ (by norm_num) h4kl_ge16 (k m)
      have hfrac_le : (m : ℝ) ^ (α₀ * (k m : ℝ)) /
          (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) ≤ (m : ℝ) / 16 := by
        rw [div_le_div_iff₀ h4kl_pos (by norm_num)]
        have : (0 : ℝ) ≤ (m : ℝ) ^ (α₀ * (k m : ℝ)) := by positivity
        nlinarith
      linarith
    · -- Large `k` (`2 ≤ α₃ * k m`): Theorem 4.11 with `ℓ = ⌊α₃ * k m⌋`
      push Not at hsmall
      let ℓ : ℕ := Nat.floor (α₃ * (k m : ℝ))
      have hℓ_le_r : (ℓ : ℝ) ≤ α₃ * (k m : ℝ) := Nat.floor_le (by positivity)
      have hℓ_gt_r : α₃ * (k m : ℝ) - 1 < (ℓ : ℝ) := by
        have := Nat.lt_floor_add_one (α₃ * (k m : ℝ))
        linarith
      have hℓ_ge2 : 2 ≤ ℓ := by
        have h1 : (2 : ℝ) ≤ α₃ * (k m : ℝ) := hsmall
        exact Nat.le_floor h1
      have hℓ1 : 1 ≤ ℓ := by omega
      have hℓk : ℓ ≤ k m := by
        have hlt : (ℓ : ℝ) < (k m : ℝ) := by
          have : (0 : ℝ) < (k m : ℝ) := by positivity
          nlinarith
        exact_mod_cast hlt.le
      have hdeg_pair : ¬ SosRefutableInDomDegree pairDom ∅
          (cnfIneqPolys (cliqueFormulaPair (k m) N G)) ℓ := by
        rw [cliqueFormulaPair_sos_domDegree_iff]
        exact hsos_clique ℓ hℓ_le_r
      have hbound := relativized_sos_size_lower_bound hm16 hℓ1 hℓk hkm
        (fun D c₁ hc₁ hsub ↦ cliqueFormulaPair_pull G D hc₁ hsub) hdeg_pair r
      have hexp_le : α₀ * (k m : ℝ) ≤ (((ℓ + 2) / 3 : ℕ) : ℝ) := by
        have hnat : ℓ ≤ 3 * ((ℓ + 2) / 3) := by omega
        have hnat_r : (ℓ : ℝ) ≤ 3 * (((ℓ + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        dsimp only [α₀]
        linarith
      have hpow_le : (m : ℝ) ^ (α₀ * (k m : ℝ)) ≤ (m : ℝ) ^ ((ℓ + 2) / 3) := by
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [← Real.rpow_natCast (m : ℝ) ((ℓ + 2) / 3)]
        exact Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp_le
      exact (div_le_div_of_nonneg_right hpow_le h4kl_pos.le).trans_lt hbound

/-! ### Informal Theorem 1.1 / Section 4.3 Asymptotic Regime -/

private theorem pow_four_le_two_pow {j : ℕ} (hj : 16 ≤ j) : j ^ 4 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : (t + 1) ^ 4 ≤ 2 * t ^ 4 := by
      have h1 : 16 * t ≤ t ^ 2 := by nlinarith
      have h2 : 16 * t ^ 2 ≤ t ^ 3 := by nlinarith
      have h3 : 16 * t ^ 3 ≤ t ^ 4 := by nlinarith
      nlinarith
    calc (t + 1) ^ 4 ≤ 2 * t ^ 4 := hstep
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by ring

private theorem sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    calc (t + 1) ^ 2 ≤ 2 * t ^ 2 := hstep
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) := by ring

/-- **Theorem 1.1 (`th:main-result-informal`)**: For any universal-constant exponent
`0 < δ < α₀ / 2` and degree schedule `1 ≤ k(m) ≤ m ^ δ`, setting `n = k(m) * m`, there is a
family of 4-CNF formulas `F m` (`m ≥ m₀`) with `≤ C_cl * n ^ 2` clauses over `≤ C_var * n`
variables that admit sums-of-squares refutations of degree `≤ 2 * k(m) + 2` (via resolution of
width `≤ 2 * k(m) + 1`), while every sums-of-squares refutation requires size strictly greater than
`n ^ (((α₀ - 2 * δ) / (1 + δ)) * k(m))`. -/
theorem main_result_informal_regime :
    ∃ (C_cl C_var : ℕ) (α₀ : ℝ),
      1 ≤ C_cl ∧ 1 ≤ C_var ∧ 0 < α₀ ∧ α₀ < 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < α₀ / 2 →
        ∃ m₀ : ℕ, 16 ≤ m₀ ∧
          ∀ (k : ℕ → ℕ),
            (∀ m : ℕ, m₀ ≤ m → 1 ≤ k m ∧ (k m : ℝ) ≤ (m : ℝ) ^ δ) →
            ∀ m : ℕ, m₀ ≤ m →
              ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : CNF V),
                (∀ c ∈ F, c.width ≤ 4) ∧
                F.length ≤ C_cl * (k m * m) ^ 2 ∧
                Fintype.card V ≤ C_var * (k m * m) ∧
                SosRefutableInDegree ∅ (cnfIneqPolys F) (2 * k m + 2) ∧
                (∀ r : SosRefutation ∅ (cnfIneqPolys F),
                  ((k m * m : ℕ) : ℝ) ^ (((α₀ - 2 * δ) / (1 + δ)) * (k m : ℝ)) <
                    (r.size : ℝ)) := by
  obtain ⟨C_cl, C_var, C_res, α₀, hCcl, hCvar, _, hα₀_pos, hα₀_lt1, hmain⟩ :=
    main_size_degree_tradeoff
  refine ⟨C_cl, C_var, α₀, hCcl, hCvar, hα₀_pos, hα₀_lt1, fun δ hδ_pos hδ_lt ↦ ?_⟩
  let A : ℝ := 8 / (δ * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let m₀ : ℕ := max 16 (Nat.ceil (A ^ (2 / δ)))
  have hm₀16 : 16 ≤ m₀ := le_max_left _ _
  refine ⟨m₀, hm₀16, fun k hk m hm ↦ ?_⟩
  have hm16 : 16 ≤ m := le_trans hm₀16 hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨hk1, hk_rpow⟩ := hk m hm
  have h4log_le : 4 * log2 (m : ℝ) ≤ (m : ℝ) ^ δ := by
    have hm_geA : A ≤ (m : ℝ) ^ (δ / 2) := by
      have hceil : A ^ (2 / δ) ≤ (m : ℝ) := by
        have h1 : A ^ (2 / δ) ≤ (Nat.ceil (A ^ (2 / δ)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (A ^ (2 / δ)) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (le_trans (le_max_right 16 _) hm)
        exact h1.trans h2
      calc A = (A ^ (2 / δ)) ^ (δ / 2) := by
            rw [← Real.rpow_mul hA_pos.le]
            have h1 : (2 / δ) * (δ / 2) = 1 := by field_simp
            rw [h1, Real.rpow_one]
        _ ≤ (m : ℝ) ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hceil (by positivity)
    have hlog_bound : Real.log (m : ℝ) ≤ (2 / δ) * (m : ℝ) ^ (δ / 2) := by
      have h1 : Real.log ((m : ℝ) ^ (δ / 2)) ≤ (m : ℝ) ^ (δ / 2) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hm_pos] at h1
      have h2 : (δ / 2) * Real.log (m : ℝ) ≤ (m : ℝ) ^ (δ / 2) := by linarith
      have h3 : Real.log (m : ℝ) ≤ (m : ℝ) ^ (δ / 2) / (δ / 2) :=
        (le_div_iff₀' (by positivity)).2 h2
      calc Real.log (m : ℝ) ≤ (m : ℝ) ^ (δ / 2) / (δ / 2) := h3
        _ = (2 / δ) * (m : ℝ) ^ (δ / 2) := by field_simp
    calc 4 * log2 (m : ℝ) = (4 / Real.log 2) * Real.log (m : ℝ) := by rw [log2_eq_div]; ring
      _ ≤ (4 / Real.log 2) * ((2 / δ) * (m : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hlog_bound (by positivity)
      _ = A * (m : ℝ) ^ (δ / 2) := by dsimp only [A]; field_simp; ring
      _ ≤ (m : ℝ) ^ (δ / 2) * (m : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right hm_geA (by positivity)
      _ = (m : ℝ) ^ δ := by
          rw [← Real.rpow_add hm_pos]
          congr 1; ring
  have h4klog_le : 4 * (k m : ℝ) * log2 (m : ℝ) ≤ (m : ℝ) ^ (2 * δ) := by
    calc 4 * (k m : ℝ) * log2 (m : ℝ) = (k m : ℝ) * (4 * log2 (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ δ * (m : ℝ) ^ δ :=
          mul_le_mul hk_rpow h4log_le (by have := four_le_log2_of_ge_sixteen hm16; linarith)
            (by positivity)
      _ = (m : ℝ) ^ (2 * δ) := by
          rw [← Real.rpow_add hm_pos]; congr 1; ring
  let k' : ℕ → ℕ := fun j ↦ if j = m then k m else 1
  have hk'_ok : ∀ j : ℕ, 16 ≤ j → 1 ≤ k' j ∧ (k' j : ℝ) ≤ (j : ℝ) / (4 * log2 (j : ℝ)) := by
    intro j hj
    by_cases hjm : j = m
    · subst hjm
      refine ⟨by simp [k', hk1], ?_⟩
      simp only [k', ↓reduceIte]
      have hlog_pos : 0 < log2 (j : ℝ) := by have := four_le_log2_of_ge_sixteen hj; linarith
      rw [le_div_iff₀ (by positivity)]
      have h2δ_le1 : 2 * δ ≤ 1 := by linarith
      calc (k j : ℝ) * (4 * log2 (j : ℝ)) = 4 * (k j : ℝ) * log2 (j : ℝ) := by ring
        _ ≤ (j : ℝ) ^ (2 * δ) := h4klog_le
        _ ≤ (j : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 h2δ_le1
        _ = (j : ℝ) := Real.rpow_one _
    · simp only [k', hjm, ↓reduceIte, le_refl, Nat.cast_one, true_and]
      have hlog_pos : 0 < log2 (j : ℝ) := by have := four_le_log2_of_ge_sixteen hj; linarith
      rw [le_div_iff₀ (by positivity), one_mul]
      -- `4 * log2 j ≤ j` for all `j ≥ 16`, i.e. `j ^ 4 ≤ 2 ^ j`
      have hcast : (j : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ j := by exact_mod_cast pow_four_le_two_pow hj
      rw [log2_eq_div, mul_div_assoc', div_le_iff₀ hlog2_pos]
      have hlog_le := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow, Real.log_pow] at hlog_le
      push_cast at hlog_le ⊢
      linarith
  obtain ⟨V, hfin, hdec, F, h4cnf, hcl, hvar, hres, hsos⟩ := hmain k' hk'_ok m hm16
  simp only [k', ↓reduceIte] at hcl hvar hres hsos
  refine ⟨V, hfin, hdec, F, h4cnf, ?_, by simpa [mul_assoc] using hvar, ?_, ?_⟩
  · -- Clause count `≤ C_cl * (k m * m) ^ 2`
    calc F.length ≤ C_cl * k m * m ^ 2 := hcl
      _ ≤ C_cl * (k m) ^ 2 * m ^ 2 := by nlinarith
      _ = C_cl * (k m * m) ^ 2 := by ring
  · -- SOS degree upper bound `≤ 2 * k m + 2` from Lemma 2.6
    obtain ⟨r_up, hdeg_up, _⟩ := sos_simulation_of_resolution hres
    exact ⟨r_up, hdeg_up⟩
  · -- SOS size lower bound in terms of `n = k m * m`
    intro r
    have hr := hsos r
    have h4kl_pos : (0 : ℝ) < (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) := by
      have : (0 : ℝ) < (k m : ℝ) := by positivity
      have : (0 : ℝ) < log2 (m : ℝ) := by have := four_le_log2_of_ge_sixteen hm16; linarith
      positivity
    have hden_le : (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) ≤ (m : ℝ) ^ (2 * δ * (k m : ℝ)) := by
      have h1 : (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) ≤ ((m : ℝ) ^ (2 * δ)) ^ (k m) :=
        pow_le_pow_left₀ (by have := four_le_log2_of_ge_sixteen hm16; positivity) h4klog_le (k m)
      rw [← Real.rpow_natCast ((m : ℝ) ^ (2 * δ)) (k m), ← Real.rpow_mul hm_pos.le] at h1
      exact h1
    have hmid : (m : ℝ) ^ ((α₀ - 2 * δ) * (k m : ℝ)) ≤
        (m : ℝ) ^ (α₀ * (k m : ℝ)) / (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m) := by
      rw [le_div_iff₀ h4kl_pos]
      calc (m : ℝ) ^ ((α₀ - 2 * δ) * (k m : ℝ)) * (4 * (k m : ℝ) * log2 (m : ℝ)) ^ (k m)
          ≤ (m : ℝ) ^ ((α₀ - 2 * δ) * (k m : ℝ)) * (m : ℝ) ^ (2 * δ * (k m : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (m : ℝ) ^ (α₀ * (k m : ℝ)) := by
            rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hn_le : ((k m * m : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 + δ) := by
      push_cast
      calc (k m : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ δ * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hk_rpow hm_pos.le
        _ = (m : ℝ) ^ (1 + δ) := by
            rw [Real.rpow_add hm_pos, Real.rpow_one, mul_comm]
    have hn_rpow : ((k m * m : ℕ) : ℝ) ^ (((α₀ - 2 * δ) / (1 + δ)) * (k m : ℝ)) ≤
        (m : ℝ) ^ ((α₀ - 2 * δ) * (k m : ℝ)) := by
      have hexp_nn : 0 ≤ ((α₀ - 2 * δ) / (1 + δ)) * (k m : ℝ) := by
        have : 0 < α₀ - 2 * δ := by linarith
        positivity
      calc ((k m * m : ℕ) : ℝ) ^ (((α₀ - 2 * δ) / (1 + δ)) * (k m : ℝ))
          ≤ ((m : ℝ) ^ (1 + δ)) ^ (((α₀ - 2 * δ) / (1 + δ)) * (k m : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hn_le hexp_nn
        _ = (m : ℝ) ^ ((α₀ - 2 * δ) * (k m : ℝ)) := by
            rw [← Real.rpow_mul hm_pos.le]
            congr 1
            have h1δ : (1 : ℝ) + δ ≠ 0 := by linarith
            field_simp
    exact (hn_rpow.trans hmid).trans_lt hr

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Explicit monotone unbounded degree schedule `k(m) = max 1 (⌊log₂ m⌋ / 8)` satisfying the
hypotheses of Theorem 4.12 (`main_size_degree_tradeoff`) for all `m ≥ 16`. -/
@[expose] def exampleDegreeFn (m : ℕ) : ℕ :=
  max 1 (Nat.log 2 m / 8)

theorem exampleDegreeFn_monotone : Monotone exampleDegreeFn := fun _ _ h ↦
  max_le_max le_rfl (Nat.div_le_div_right (Nat.log_mono_right h))

theorem exampleDegreeFn_unbounded (c : ℕ) : ∃ m : ℕ, 16 ≤ m ∧ c ≤ exampleDegreeFn m := by
  let t := max 1 c
  refine ⟨2 ^ (8 * t), ?_, ?_⟩
  · calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (8 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · unfold exampleDegreeFn
    rw [Nat.log_pow (by norm_num : 1 < 2), Nat.mul_div_cancel_left t (by norm_num)]
    omega

theorem exampleDegreeFn_spec (m : ℕ) (hm : 16 ≤ m) :
    1 ≤ exampleDegreeFn m ∧ (exampleDegreeFn m : ℝ) ≤ (m : ℝ) / (4 * log2 (m : ℝ)) := by
  refine ⟨le_max_left _ _, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < log2 (m : ℝ) := by have := four_le_log2_of_ge_sixteen hm; linarith
  rw [le_div_iff₀ (by positivity)]
  by_cases hlt : Nat.log 2 m < 8
  · have heq : exampleDegreeFn m = 1 := by unfold exampleDegreeFn; omega
    rw [heq, Nat.cast_one, one_mul]
    have hcast : (m : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ m := by exact_mod_cast pow_four_le_two_pow hm
    rw [log2_eq_div, mul_div_assoc', div_le_iff₀ hlog2_pos]
    have hlog_le := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog_le
    push_cast at hlog_le ⊢
    linarith
  · push Not at hlt
    let n := Nat.log 2 m
    have heq : exampleDegreeFn m = n / 8 := by unfold exampleDegreeFn; dsimp only [n]; omega
    rw [heq]
    have h2n_le : 2 ^ n ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hm_lt : m < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hlog_le : log2 (m : ℝ) ≤ (n : ℝ) + 1 := by
      rw [log2_eq_div, div_le_iff₀ hlog2_pos]
      have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hm_lt.le
      have h1 := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow] at h1
      push_cast at h1 ⊢
      linarith
    have hnsq_le : n ^ 2 ≤ 2 ^ n := sq_le_two_pow (by omega : 4 ≤ n)
    have hdiv_r : ((n / 8 : ℕ) : ℝ) * 8 ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n 8
    have hnsq_m : (n : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hnsq_le.trans h2n_le
    have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
    calc ((n / 8 : ℕ) : ℝ) * (4 * log2 (m : ℝ))
        ≤ ((n / 8 : ℕ) : ℝ) * (4 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (n : ℝ) ^ 2 := by nlinarith
      _ ≤ (m : ℝ) := hnsq_m

/-- Unconditional non-degenerate witness instantiating `main_size_degree_tradeoff` on the
unbounded monotone schedule `exampleDegreeFn`. -/
theorem main_theorem_witness :
    ∃ (C_cl C_var C_res : ℕ) (α₀ : ℝ),
      1 ≤ C_cl ∧ 1 ≤ C_var ∧ 1 ≤ C_res ∧ 0 < α₀ ∧ α₀ < 1 ∧
      ∀ m : ℕ, 16 ≤ m →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : CNF V),
          (∀ c ∈ F, c.width ≤ 4) ∧
          F.length ≤ C_cl * exampleDegreeFn m * m ^ 2 ∧
          Fintype.card V ≤ C_var * exampleDegreeFn m * m ∧
          ResRefutableInSizeWidth F
            ((C_res * exampleDegreeFn m) ^ (exampleDegreeFn m) * m ^ (exampleDegreeFn m))
            (2 * exampleDegreeFn m + 1) ∧
          (∀ r : SosRefutation ∅ (cnfIneqPolys F),
            (m : ℝ) ^ (α₀ * (exampleDegreeFn m : ℝ)) /
              (4 * (exampleDegreeFn m : ℝ) * log2 (m : ℝ)) ^ (exampleDegreeFn m) <
                (r.size : ℝ)) := by
  obtain ⟨C_cl, C_var, C_res, α₀, h1, h2, h3, h4, h5, hmain⟩ := main_size_degree_tradeoff
  exact ⟨C_cl, C_var, C_res, α₀, h1, h2, h3, h4, h5, hmain exampleDegreeFn exampleDegreeFn_spec⟩

end Papers.arxiv_1504_01656
