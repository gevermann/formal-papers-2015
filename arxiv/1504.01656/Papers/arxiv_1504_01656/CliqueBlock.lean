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

public import Papers.arxiv_1504_01656.CliqueFormula
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Domain-Degree Reduction from `Clique(k, G)` to `Block(k, G)`

This module formalizes Proposition 3.4 (`stm:indexdegreeblock`) from Section 3 of Massimo Lauria
and Jakob Nordström, *Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`),
reducing domain-degree-`d` SOS refutations of `cliqueFormula k N G` to domain-degree-`d` SOS
refutations of `Block(k, G)` for any `k`-partite graph `G`.

## Main results

* `Papers.arxiv_1504_01656.not_clique_sos_domDegree_zero`: no `cliqueFormula k N G` admits a
  domain-degree `0` SOS refutation.
* `Papers.arxiv_1504_01656.clique_to_block_domDegree`: exact `d ↦ d` domain-degree reduction
  from `cliqueFormula k N G` to `Block(k, G)` (Proposition 3.4, `stm:indexdegreeblock`).
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

private theorem list_map_toList_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (Multiset.ofList (s.toList.map f)).sum = (s.val.map f).sum
  rw [← Multiset.map_coe, Finset.coe_toList]

private theorem list_sum_mul {R : Type*} [NonUnitalNonAssocSemiring R] (L : List R) (a : R) :
    L.sum * a = (L.map (· * a)).sum := by
  induction L with
  | nil => simp
  | cons x l ih => simp [add_mul, ih]

private theorem list_mul_sum {R : Type*} [NonUnitalNonAssocSemiring R] (a : R) (L : List R) :
    a * L.sum = (L.map (a * ·)).sum := by
  induction L with
  | nil => simp
  | cons x l ih => simp [mul_add, ih]

private theorem list_smul_sum {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : R) (L : List M) : c • L.sum = (L.map (c • ·)).sum := by
  induction L with
  | nil => simp
  | cons x l ih => simp [smul_add, ih]

/-! ### Proposition 3.4: Domain-Degree Reduction from `Clique(k, G)` to `Block(k, G)` -/

section CliqueToBlock

variable {k N : ℕ} (part : Fin N → Fin k)

/-- Linear substitution of `Clique(k, G)` variables into `Block(k, G)` variables:
`x_{i, v} ↦ xᵥ` if `v ∈ Vᵢ` else `0`; `z_{i, j} ↦ ∑_{t ≥ j, t ∈ Vᵢ} xₜ`. -/
private noncomputable def cliqueSubstVar : CliqueVar k N → MultilinPoly (Fin N)
  | .x i v => if part v = i then var v else 0
  | .z i j => ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ part t = i), var t

/-- Linear extension of `cliqueSubstVar` to multilinear polynomials. -/
private noncomputable def cliqueSubstLin :
    MultilinPoly (CliqueVar k N) →ₗ[ℝ] MultilinPoly (Fin N) :=
  liftLin fun s ↦ ∏ v ∈ s, cliqueSubstVar part v

private theorem cliqueSubstLin_monomial (s : Finset (CliqueVar k N)) (c : ℝ) :
    cliqueSubstLin part (monomial s c) = c • ∏ v ∈ s, cliqueSubstVar part v :=
  liftLin_monomial _ s c

private theorem cliqueSubstLin_one : cliqueSubstLin part 1 = 1 := by
  rw [one_eq_monomial, cliqueSubstLin_monomial]; simp

private theorem cliqueSubstLin_var (v : CliqueVar k N) :
    cliqueSubstLin part (var v) = cliqueSubstVar part v := by
  rw [var_eq_monomial, cliqueSubstLin_monomial]; simp

private theorem cliqueSubstLin_litPoly (v : CliqueVar k N) (b : Bool) :
    cliqueSubstLin part (litPoly v b) =
      if b then cliqueSubstVar part v else 1 - cliqueSubstVar part v := by
  cases b with
  | true => simp [cliqueSubstLin_var]
  | false => rw [litPoly_false, map_sub, cliqueSubstLin_one, cliqueSubstLin_var]; simp

private theorem support_cliqueSubstVar_subset (v : CliqueVar k N) :
    ∀ m ∈ (cliqueSubstVar part v).coeff.support,
      domIndices (blockDom part) m.sets ⊆ (cliqueDom v).toFinset := by
  intro m hm
  cases v with
  | x i u =>
    simp only [cliqueSubstVar] at hm
    split_ifs at hm with h
    · rw [var_eq_monomial] at hm
      have heq := eq_of_mem_support_monomial hm
      subst heq
      rw [domIndices_singleton]
      simp [blockDom_eq_some, h]
    · simp at hm
  | z i j =>
    simp only [cliqueSubstVar] at hm
    obtain ⟨t, ht, hmt⟩ := support_sum_exists _ _ hm
    rw [var_eq_monomial] at hmt
    have heq := eq_of_mem_support_monomial hmt
    subst heq
    have hpt : part t = i := (Finset.mem_filter.1 ht).2.2
    rw [domIndices_singleton]
    simp [blockDom_eq_some, hpt]

private theorem support_prod_cliqueSubstVar_subset (s : Finset (CliqueVar k N)) :
    ∀ m ∈ (∏ v ∈ s, cliqueSubstVar part v).coeff.support,
      domIndices (blockDom part) m.sets ⊆ domIndices cliqueDom s := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, one_eq_monomial] at hm
    simp [eq_of_mem_support_monomial hm]
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := support_mul_exists hm
    rw [hm_eq, domIndices_union, Finset.insert_eq, domIndices_union, domIndices_singleton]
    exact Finset.union_subset_union (support_cliqueSubstVar_subset part a m₁ hm₁) (ih m₂ hm₂)

private theorem domDegree_cliqueSubstLin_le (p : MultilinPoly (CliqueVar k N)) :
    domDegree (blockDom part) (cliqueSubstLin part p) ≤ domDegree cliqueDom p := by
  conv_lhs => rw [as_sum p, map_sum]
  refine domDegree_sum_le (blockDom part) _ _ fun m hm ↦ ?_
  rw [cliqueSubstLin_monomial]
  refine (domDegree_smul_le _ _ _).trans ?_
  rw [domDegree_le_iff]
  intro m' hm'
  exact (Finset.card_le_card (support_prod_cliqueSubstVar_subset part m.sets m' hm')).trans
    (le_domDegree_of_mem_support cliqueDom hm)

/-- Predicate: every monomial in `p` contains two distinct vertices from the same block. -/
private def HasSameBlock (p : MultilinPoly (Fin N)) : Prop :=
  ∀ m ∈ p.coeff.support, ∃ u ∈ m.sets, ∃ v ∈ m.sets, u ≠ v ∧ part u = part v

private theorem hasSameBlock_zero : HasSameBlock part 0 := by
  intro m hm; simp at hm

private theorem hasSameBlock_add {p q : MultilinPoly (Fin N)}
    (hp : HasSameBlock part p) (hq : HasSameBlock part q) : HasSameBlock part (p + q) := by
  intro m hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private theorem hasSameBlock_neg {p : MultilinPoly (Fin N)}
    (hp : HasSameBlock part p) : HasSameBlock part (-p) := by
  intro m hm
  change m ∈ (-p.coeff).support at hm
  rw [Finsupp.support_neg] at hm
  exact hp m hm

private theorem hasSameBlock_sub {p q : MultilinPoly (Fin N)}
    (hp : HasSameBlock part p) (hq : HasSameBlock part q) : HasSameBlock part (p - q) := by
  rw [sub_eq_add_neg]
  exact hasSameBlock_add part hp (hasSameBlock_neg part hq)

private theorem hasSameBlock_smul (c : ℝ) {p : MultilinPoly (Fin N)}
    (hp : HasSameBlock part p) : HasSameBlock part (c • p) := fun m hm ↦
  hp m (Finsupp.support_smul hm)

private theorem hasSameBlock_sum {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly (Fin N))
    (hf : ∀ i ∈ s, HasSameBlock part (f i)) : HasSameBlock part (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSameBlock_zero part
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasSameBlock_add part (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasSameBlock_mul_left {p : MultilinPoly (Fin N)}
    (hp : HasSameBlock part p) (q : MultilinPoly (Fin N)) : HasSameBlock part (p * q) := by
  intro m hm
  obtain ⟨m₁, hm₁, m₂, _, hm_eq⟩ := support_mul_exists hm
  rw [hm_eq]
  obtain ⟨u, hu, v, hv, hne, hpeq⟩ := hp m₁ hm₁
  exact ⟨u, Finset.mem_union_left _ hu, v, Finset.mem_union_left _ hv, hne, hpeq⟩

private theorem hasSameBlock_mul_right (p : MultilinPoly (Fin N)) {q : MultilinPoly (Fin N)}
    (hq : HasSameBlock part q) : HasSameBlock part (p * q) := by
  rw [mul_comm]
  exact hasSameBlock_mul_left part hq p

private theorem hasSameBlock_cliqueSubstVar_sq_sub (v : CliqueVar k N) :
    HasSameBlock part (cliqueSubstVar part v - cliqueSubstVar part v * cliqueSubstVar part v) := by
  cases v with
  | x i u =>
    simp only [cliqueSubstVar]
    split_ifs
    · rw [var_mul_var, sub_self]; exact hasSameBlock_zero part
    · simp [hasSameBlock_zero]
  | z i j =>
    let S := Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ part t = i)
    have hsq : (∑ t ∈ S, var t) - (∑ t ∈ S, var t) * (∑ t ∈ S, var t) =
        - ∑ t ∈ S, ∑ t' ∈ S, if t = t' then (0 : MultilinPoly (Fin N)) else var t * var t' := by
      rw [Finset.sum_mul]
      have h1 : ∑ t ∈ S, var t * ∑ t' ∈ S, var t' =
          ∑ t ∈ S, var t +
            ∑ t ∈ S, ∑ t' ∈ S, if t = t' then (0 : MultilinPoly (Fin N)) else var t * var t' := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase S _ ht, var_mul_var]
        congr 1
        rw [← Finset.add_sum_erase S _ ht]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun t' ht' ↦ ?_
        have hne : t ≠ t' := (Finset.mem_erase.1 ht').1.symm
        simp [hne]
      rw [h1]
      abel
    change HasSameBlock part ((∑ t ∈ S, var t) - (∑ t ∈ S, var t) * (∑ t ∈ S, var t))
    rw [hsq]
    refine hasSameBlock_neg part (hasSameBlock_sum part S _ fun t ht ↦
      hasSameBlock_sum part S _ fun t' ht' ↦ ?_)
    split_ifs with hEq
    · exact hasSameBlock_zero part
    · intro m hm
      rw [var_eq_monomial, var_eq_monomial, monomial_mul_monomial, one_mul] at hm
      have heq := eq_of_mem_support_monomial hm
      subst heq
      exact ⟨t, by simp, t', by simp, hEq,
        (Finset.mem_filter.1 ht).2.2.trans (Finset.mem_filter.1 ht').2.2.symm⟩

private theorem hasSameBlock_prod_sub_prod_sq (u : Finset (CliqueVar k N)) :
    HasSameBlock part
      ((∏ v ∈ u, cliqueSubstVar part v) -
        ∏ v ∈ u, (cliqueSubstVar part v * cliqueSubstVar part v)) := by
  induction u using Finset.induction_on with
  | empty => simp [hasSameBlock_zero]
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : cliqueSubstVar part a * (∏ v ∈ u, cliqueSubstVar part v) -
        (cliqueSubstVar part a * cliqueSubstVar part a) *
          (∏ v ∈ u, cliqueSubstVar part v * cliqueSubstVar part v) =
        (cliqueSubstVar part a - cliqueSubstVar part a * cliqueSubstVar part a) *
          (∏ v ∈ u, cliqueSubstVar part v) +
        (cliqueSubstVar part a * cliqueSubstVar part a) *
          ((∏ v ∈ u, cliqueSubstVar part v) -
            ∏ v ∈ u, cliqueSubstVar part v * cliqueSubstVar part v) := by ring
    rw [hsplit]
    exact hasSameBlock_add part
      (hasSameBlock_mul_left part (hasSameBlock_cliqueSubstVar_sq_sub part a) _)
      (hasSameBlock_mul_right part _ ih)

private theorem hasSameBlock_cliqueSubstLin_mul_sub (a b : MultilinPoly (CliqueVar k N)) :
    HasSameBlock part
      (cliqueSubstLin part (a * b) - cliqueSubstLin part a * cliqueSubstLin part b) := by
  have hmon : ∀ s t : Finset (CliqueVar k N),
      HasSameBlock part
        (cliqueSubstLin part (monomial s 1 * monomial t 1) -
          cliqueSubstLin part (monomial s 1) * cliqueSubstLin part (monomial t 1)) := fun s t ↦ by
    rw [monomial_mul_monomial, one_mul, cliqueSubstLin_monomial, cliqueSubstLin_monomial,
      cliqueSubstLin_monomial, one_smul, one_smul, one_smul]
    have hst_union : s ∪ t = (s \ t) ∪ (t \ s) ∪ (s ∩ t) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hd1 : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.2 fun x h1 h2 ↦
      (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
    have hd2 : Disjoint ((s \ t) ∪ (t \ s)) (s ∩ t) := Finset.disjoint_left.2 fun x h1 h2 ↦ by
      have ⟨hs, ht⟩ := Finset.mem_inter.1 h2
      rcases Finset.mem_union.1 h1 with h | h
      · exact (Finset.mem_sdiff.1 h).2 ht
      · exact (Finset.mem_sdiff.1 h).2 hs
    have hs_eq : s = (s \ t) ∪ (s ∩ t) := (Finset.sdiff_union_inter s t).symm
    have ht_eq : t = (t \ s) ∪ (s ∩ t) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter t s).symm
    have hds : Disjoint (s \ t) (s ∩ t) := Finset.disjoint_sdiff_inter s t
    have hdt : Disjoint (t \ s) (s ∩ t) := by
      rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter t s
    have hprod_u : (∏ v ∈ s ∪ t, cliqueSubstVar part v) =
        (∏ v ∈ s \ t, cliqueSubstVar part v) * (∏ v ∈ t \ s, cliqueSubstVar part v) *
          (∏ v ∈ s ∩ t, cliqueSubstVar part v) := by
      rw [hst_union, Finset.prod_union hd2, Finset.prod_union hd1]
    have hprod_s : (∏ v ∈ s, cliqueSubstVar part v) =
        (∏ v ∈ s \ t, cliqueSubstVar part v) * (∏ v ∈ s ∩ t, cliqueSubstVar part v) := by
      conv_lhs => rw [hs_eq]
      exact Finset.prod_union hds
    have hprod_t : (∏ v ∈ t, cliqueSubstVar part v) =
        (∏ v ∈ t \ s, cliqueSubstVar part v) * (∏ v ∈ s ∩ t, cliqueSubstVar part v) := by
      conv_lhs => rw [ht_eq]
      exact Finset.prod_union hdt
    have hprod_st : (∏ v ∈ s, cliqueSubstVar part v) * (∏ v ∈ t, cliqueSubstVar part v) =
        (∏ v ∈ s \ t, cliqueSubstVar part v) * (∏ v ∈ t \ s, cliqueSubstVar part v) *
          (∏ v ∈ s ∩ t, cliqueSubstVar part v * cliqueSubstVar part v) := by
      rw [hprod_s, hprod_t, Finset.prod_mul_distrib]
      ring
    rw [hprod_u, hprod_st, ← mul_sub]
    exact hasSameBlock_mul_right part _ (hasSameBlock_prod_sub_prod_sq part (s ∩ t))
  have hrewrite : cliqueSubstLin part (a * b) - cliqueSubstLin part a * cliqueSubstLin part b =
      ∑ m₁ ∈ a.coeff.support, ∑ m₂ ∈ b.coeff.support,
        (a.coeff m₁ * b.coeff m₂) •
          (cliqueSubstLin part (monomial m₁.sets 1 * monomial m₂.sets 1) -
            cliqueSubstLin part (monomial m₁.sets 1) *
              cliqueSubstLin part (monomial m₂.sets 1)) := by
    conv_lhs => rw [as_sum a, as_sum b]
    rw [Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hm1 : monomial m₁.sets (a.coeff m₁) = a.coeff m₁ • monomial m₁.sets 1 := by
      rw [smul_monomial, mul_one]
    have hm2 : monomial m₂.sets (b.coeff m₂) = b.coeff m₂ • monomial m₂.sets 1 := by
      rw [smul_monomial, mul_one]
    rw [hm1, hm2, smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm, smul_sub]
  rw [hrewrite]
  exact hasSameBlock_sum part _ _ fun m₁ _ ↦ hasSameBlock_sum part _ _ fun m₂ _ ↦
    hasSameBlock_smul part _ (hmon m₁.sets m₂.sets)

private theorem hasSameBlock_cliqueSubstLin_indicator_sub (s : Finset (CliqueVar k N))
    (β : CliqueVar k N → Bool) :
    HasSameBlock part
      (cliqueSubstLin part (indicator s β) -
        ∏ v ∈ s, cliqueSubstLin part (litPoly v (β v))) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [indicator_empty, Finset.prod_empty, cliqueSubstLin_one, sub_self]
    exact hasSameBlock_zero part
  | insert a s ha ih =>
    rw [indicator_insert ha, Finset.prod_insert ha]
    have hsplit : cliqueSubstLin part (litPoly a (β a) * indicator s β) -
        cliqueSubstLin part (litPoly a (β a)) * ∏ v ∈ s, cliqueSubstLin part (litPoly v (β v)) =
        (cliqueSubstLin part (litPoly a (β a) * indicator s β) -
          cliqueSubstLin part (litPoly a (β a)) * cliqueSubstLin part (indicator s β)) +
        cliqueSubstLin part (litPoly a (β a)) *
          (cliqueSubstLin part (indicator s β) -
            ∏ v ∈ s, cliqueSubstLin part (litPoly v (β v))) := by ring
    rw [hsplit]
    exact hasSameBlock_add part
      (hasSameBlock_cliqueSubstLin_mul_sub part _ _)
      (hasSameBlock_mul_right part _ ih)

/-- Key elimination identity: any polynomial `p` whose every monomial contains two distinct
vertices in the same block admits an SOS derivation from `blockEqs part` (with arbitrary `I`) of
the exact same domain-degree `≤ d`. -/
private theorem sosDerivation_of_hasSameBlock (I : Set (MultilinPoly (Fin N)))
    {p : MultilinPoly (Fin N)} (hp : HasSameBlock part p) {d : ℕ}
    (hd : domDegree (blockDom part) p ≤ d) :
    ∃ r : SosDerivation (blockEqs part) I p, r.domDegree (blockDom part) ≤ d := by
  rw [as_sum p]
  refine SosDerivation.exists_finset_sum_domDegree (blockDom part) _ _ d fun m hm ↦ ?_
  have hmd : (domIndices (blockDom part) m.sets).card ≤ d :=
    (domDegree_le_iff.1 hd) m hm
  by_cases hc : 0 ≤ p.coeff m
  · let s : SosSummand (Fin N) := ⟨p.coeff m, 1, m.sets, fun _ ↦ true, none⟩
    have hto : s.toPoly = monomial m.sets (p.coeff m) := by
      simp only [s, SosSummand.toPoly_mk, one_pow, one_mul, Option.getD_none, mul_one,
        indicator_true, smul_monomial]
    have hsd : s.domDegree (blockDom part) ≤ d := by
      simpa [s, SosSummand.domDegree_mk] using hmd
    refine ⟨(SosDerivation.ofSummand s hc (by simp [s])).cast hto, ?_⟩
    rw [SosDerivation.domDegree_cast]
    exact SosDerivation.domDegree_ofSummand_le (blockDom part) s hc (by simp [s]) hsd
  · push Not at hc
    obtain ⟨u, hu, v, hv, huv, hpeq⟩ := hp m hm
    let i : Fin k := part u
    let s' : Finset (Fin N) := m.sets.erase v
    let Vi : Finset (Fin N) := Finset.univ.filter fun w ↦ part w = i
    have hus' : u ∈ s' := Finset.mem_erase.2 ⟨huv, hu⟩
    have hins_v : insert v s' = m.sets := Finset.insert_erase hv
    have hui : u ∈ Vi := Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩
    have hvi : v ∈ Vi := Finset.mem_filter.2 ⟨Finset.mem_univ v, hpeq.symm⟩
    have hv_eu : v ∈ Vi.erase u := Finset.mem_erase.2 ⟨huv.symm, hvi⟩
    have hdom_ins : ∀ w ∈ Vi, domIndices (blockDom part) (insert w s') =
        domIndices (blockDom part) m.sets := fun w hw ↦ by
      have hpw : part w = i := (Finset.mem_filter.1 hw).2
      ext x
      simp only [mem_domIndices, blockDom_eq_some, Finset.mem_insert, Option.some.injEq]
      constructor
      · rintro ⟨a, rfl | ha, rfl⟩
        · exact ⟨u, hu, hpw.symm⟩
        · exact ⟨a, Finset.mem_of_mem_erase ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        by_cases hav : a = v
        · subst hav; exact ⟨u, Or.inr hus', hpeq⟩
        · exact ⟨a, Or.inr (Finset.mem_erase.2 ⟨hav, ha⟩), rfl⟩
    have hident : monomial s' 1 * blockEqPoly part i =
        monomial m.sets 1 + ∑ w ∈ (Vi.erase u).erase v, monomial (insert w s') 1 := by
      change monomial s' 1 * ((∑ w ∈ Vi, var w) - 1) = _
      rw [mul_sub, mul_one, Finset.mul_sum, ← Finset.add_sum_erase Vi _ hui]
      have hu_eq : monomial s' 1 * var u = monomial s' 1 := by
        rw [var_eq_monomial, monomial_mul_monomial, mul_one,
          Finset.union_singleton, Finset.insert_eq_of_mem hus']
      rw [hu_eq, add_sub_cancel_left, ← Finset.add_sum_erase (Vi.erase u) _ hv_eu]
      congr 1
      · rw [var_eq_monomial, monomial_mul_monomial, mul_one, Finset.union_singleton, hins_v]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [var_eq_monomial, monomial_mul_monomial, mul_one, Finset.union_singleton]
    have htarget : monomial m.sets (p.coeff m) =
        monomial s' (p.coeff m) * blockEqPoly part i +
          ∑ w ∈ (Vi.erase u).erase v, monomial (insert w s') (- p.coeff m) := by
      have hsmul : monomial s' (p.coeff m) * blockEqPoly part i =
          monomial m.sets (p.coeff m) +
            ∑ w ∈ (Vi.erase u).erase v, monomial (insert w s') (p.coeff m) := by
        have h := congrArg (fun x ↦ p.coeff m • x) hident
        rw [← smul_mul_assoc, smul_add, smul_monomial, smul_monomial, mul_one,
          Finset.smul_sum] at h
        simpa only [smul_monomial, mul_one] using h
      have hneg : ∑ w ∈ (Vi.erase u).erase v, monomial (insert w s') (- p.coeff m) =
          - ∑ w ∈ (Vi.erase u).erase v, monomial (insert w s') (p.coeff m) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← neg_one_mul (p.coeff m), ← smul_monomial, neg_one_smul]
      rw [hneg, hsmul]
      abel
    rw [htarget]
    have hdeg_eq :
        domDegree (blockDom part) (monomial s' (p.coeff m) * blockEqPoly part i) ≤ d := by
      rw [← mul_one (p.coeff m), ← smul_monomial, smul_mul_assoc, hident]
      refine (domDegree_smul_le _ _ _).trans ((domDegree_add_le _ _ _).trans (max_le ?_ ?_))
      · exact (domDegree_monomial_le _ _ _).trans hmd
      · refine domDegree_sum_le _ _ _ fun w hw ↦ ?_
        have hwV : w ∈ Vi := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
        exact (domDegree_monomial_le _ _ _).trans (by rw [hdom_ins w hwV]; exact hmd)
    have hmemEq : blockEqPoly part i ∈ blockEqs part := ⟨i, rfl⟩
    let r1 : SosDerivation (blockEqs part) I (monomial s' (p.coeff m) * blockEqPoly part i) :=
      SosDerivation.ofEqTerm (monomial s' (p.coeff m)) (blockEqPoly part i) hmemEq
    have hr1 : r1.domDegree (blockDom part) ≤ d :=
      SosDerivation.domDegree_ofEqTerm_le (blockDom part) _ _ hmemEq hdeg_eq
    obtain ⟨r2, hr2⟩ := SosDerivation.exists_finset_sum_domDegree (E := blockEqs part) (I := I)
      (blockDom part) ((Vi.erase u).erase v) (fun w ↦ monomial (insert w s') (- p.coeff m)) d
      fun w hw ↦ by
        have hwV : w ∈ Vi := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
        let sw : SosSummand (Fin N) := ⟨- p.coeff m, 1, insert w s', fun _ ↦ true, none⟩
        have hto : sw.toPoly = monomial (insert w s') (- p.coeff m) := by
          simp only [sw, SosSummand.toPoly_mk, one_pow, one_mul, Option.getD_none, mul_one,
            indicator_true, smul_monomial]
        have hsd : sw.domDegree (blockDom part) ≤ d := by
          simpa [sw, SosSummand.domDegree_mk, hdom_ins w hwV] using hmd
        refine ⟨(SosDerivation.ofSummand sw (by linarith) (by simp [sw])).cast hto, ?_⟩
        rw [SosDerivation.domDegree_cast]
        exact SosDerivation.domDegree_ofSummand_le (blockDom part) sw (by linarith)
          (by simp [sw]) hsd
    exact ⟨r1.add r2, SosDerivation.domDegree_add_le (blockDom part) r1 r2 hr1 hr2⟩

/-- Decomposition of a single substituted literal `ψ(litPoly v b)` into `blockEqs` terms and
box-indicators whose domain indices stay inside `(cliqueDom v).toFinset`. -/
private theorem decomp_cliqueSubstLin_litPoly (v : CliqueVar k N) (b : Bool) :
    ∃ (eqs : List (MultilinPoly (Fin N) × MultilinPoly (Fin N)))
      (boxes : List (Finset (Fin N) × (Fin N → Bool))),
      (∀ t ∈ eqs, t.2 ∈ blockEqs part ∧
        ∀ m ∈ (t.1 * t.2).coeff.support,
          domIndices (blockDom part) m.sets ⊆ (cliqueDom v).toFinset) ∧
      (∀ bx ∈ boxes, domIndices (blockDom part) bx.1 ⊆ (cliqueDom v).toFinset) ∧
      cliqueSubstLin part (litPoly v b) =
        (eqs.map fun t ↦ t.1 * t.2).sum + (boxes.map fun bx ↦ indicator bx.1 bx.2).sum := by
  rw [cliqueSubstLin_litPoly]
  cases v with
  | x i u =>
    cases b with
    | true =>
      simp only [↓reduceIte, cliqueSubstVar]
      by_cases h : part u = i
      · refine ⟨[], [({u}, fun _ ↦ true)], by simp, ?_, ?_⟩
        · intro bx hbx
          simp only [List.mem_singleton] at hbx; subst hbx
          rw [domIndices_singleton]; simp [blockDom_eq_some, h]
        · simp [h, indicator_singleton]
      · refine ⟨[], [], by simp, by simp, ?_⟩
        simp [h]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, cliqueSubstVar]
      by_cases h : part u = i
      · refine ⟨[], [({u}, fun _ ↦ false)], by simp, ?_, ?_⟩
        · intro bx hbx
          simp only [List.mem_singleton] at hbx; subst hbx
          rw [domIndices_singleton]; simp [blockDom_eq_some, h]
        · simp [h, indicator_singleton]
      · refine ⟨[], [(∅, fun _ ↦ false)], by simp, by simp, ?_⟩
        simp [h]
  | z i j =>
    let S := Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ part t = i)
    let T := Finset.univ.filter (fun t : Fin N ↦ t.1 < j.1 ∧ part t = i)
    cases b with
    | true =>
      refine ⟨[], S.toList.map fun t ↦ ({t}, fun _ ↦ true), by simp, ?_, ?_⟩
      · intro bx hbx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hbx
        have hpt : part t = i := (Finset.mem_filter.1 (Finset.mem_toList.1 ht)).2.2
        rw [domIndices_singleton]; simp [blockDom_eq_some, hpt]
      · simp only [↓reduceIte, cliqueSubstVar, List.map_nil, List.sum_nil, zero_add,
          List.map_map, Function.comp_def, indicator_singleton, litPoly_true]
        exact (list_map_toList_sum S var).symm
    | false =>
      refine ⟨[(-1, blockEqPoly part i)], T.toList.map fun t ↦ ({t}, fun _ ↦ true), ?_, ?_, ?_⟩
      · intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        refine ⟨⟨i, rfl⟩, fun m hm ↦ ?_⟩
        rw [neg_one_mul] at hm
        change m ∈ (-(blockEqPoly part i).coeff).support at hm
        rw [Finsupp.support_neg, blockEqPoly_eq_sub] at hm
        rcases Finset.mem_union.1 (Finsupp.support_sub hm) with h1 | h2
        · obtain ⟨w, hw, hmw⟩ := support_sum_exists _ _ h1
          rw [var_eq_monomial] at hmw
          have heq := eq_of_mem_support_monomial hmw
          subst heq
          rw [domIndices_singleton]
          simp [blockDom_eq_some, (Finset.mem_filter.1 hw).2]
        · rw [one_eq_monomial] at h2
          simp [eq_of_mem_support_monomial h2]
      · intro bx hbx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hbx
        have hpt : part t = i := (Finset.mem_filter.1 (Finset.mem_toList.1 ht)).2.2
        rw [domIndices_singleton]; simp [blockDom_eq_some, hpt]
      · simp only [Bool.false_eq_true, ↓reduceIte, cliqueSubstVar, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, neg_one_mul, List.map_map, Function.comp_def,
          indicator_singleton, litPoly_true]
        rw [list_map_toList_sum T var, blockEqPoly_eq_sub]
        have hpartVi : Finset.univ.filter (fun t : Fin N ↦ part t = i) = S ∪ T := by
          ext t
          simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hdisj : Disjoint S T := Finset.disjoint_left.2 fun t h1 h2 ↦ by
          have := (Finset.mem_filter.1 h1).2.1
          have := (Finset.mem_filter.1 h2).2.1
          omega
        rw [hpartVi, Finset.sum_union hdisj]
        abel

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).sum = (L.map fun x ↦ (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Inductive decomposition of `∏ v ∈ s, ψ(litPoly v (β v))` into `blockEqs` terms and
box-indicators whose domain indices stay inside `domIndices cliqueDom s`. -/
private theorem decomp_prod_cliqueSubstLin_litPoly (s : Finset (CliqueVar k N))
    (β : CliqueVar k N → Bool) :
    ∃ (eqs : List (MultilinPoly (Fin N) × MultilinPoly (Fin N)))
      (boxes : List (Finset (Fin N) × (Fin N → Bool))),
      (∀ t ∈ eqs, t.2 ∈ blockEqs part ∧
        ∀ m ∈ (t.1 * t.2).coeff.support,
          domIndices (blockDom part) m.sets ⊆ domIndices cliqueDom s) ∧
      (∀ bx ∈ boxes, domIndices (blockDom part) bx.1 ⊆ domIndices cliqueDom s) ∧
      (∏ v ∈ s, cliqueSubstLin part (litPoly v (β v))) =
        (eqs.map fun t ↦ t.1 * t.2).sum + (boxes.map fun bx ↦ indicator bx.1 bx.2).sum := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], [(∅, fun _ ↦ false)], by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨eqs₁, boxes₁, he₁, hb₁, hsum₁⟩ := decomp_cliqueSubstLin_litPoly part a (β a)
    obtain ⟨eqs₂, boxes₂, he₂, hb₂, hsum₂⟩ := ih
    let P₂ : MultilinPoly (Fin N) := ∏ v ∈ s, cliqueSubstLin part (litPoly v (β v))
    have hP₂_sup : ∀ m ∈ P₂.coeff.support,
        domIndices (blockDom part) m.sets ⊆ domIndices cliqueDom s := by
      intro m hm
      dsimp only [P₂] at hm
      rw [hsum₂] at hm
      have hlist : ∀ {α : Type} (L : List α) (f : α → MultilinPoly (Fin N)),
          m ∈ (L.map f).sum.coeff.support → ∃ x ∈ L, m ∈ (f x).coeff.support := fun L f h ↦ by
        induction L with
        | nil => simp at h
        | cons x l ihl =>
          rw [List.map_cons, List.sum_cons] at h
          rcases Finset.mem_union.1 (Finsupp.support_add h) with h1 | h2
          · exact ⟨x, List.mem_cons_self, h1⟩
          · obtain ⟨y, hy, hmy⟩ := ihl h2
            exact ⟨y, List.mem_cons_of_mem x hy, hmy⟩
      rcases Finset.mem_union.1 (Finsupp.support_add hm) with h1 | h2
      · obtain ⟨t, ht, hmt⟩ := hlist eqs₂ (fun t ↦ t.1 * t.2) h1
        exact (he₂ t ht).2 m hmt
      · obtain ⟨bx, hbx, hmbx⟩ := hlist boxes₂ (fun bx ↦ indicator bx.1 bx.2) h2
        exact (domIndices_subset_of_subset (blockDom part)
          (support_indicator_subset bx.1 bx.2 m hmbx)).trans (hb₂ bx hbx)
    let eqsA := eqs₁.map fun t ↦ (t.1 * P₂, t.2)
    let eqsB := boxes₁.flatMap fun bx₁ ↦ eqs₂.map fun t ↦ (indicator bx₁.1 bx₁.2 * t.1, t.2)
    let boxesC : List (Finset (Fin N) × (Fin N → Bool)) :=
      boxes₁.flatMap fun bx₁ ↦ boxes₂.flatMap fun bx₂ ↦
        if ∀ v ∈ bx₁.1, v ∈ bx₂.1 → bx₁.2 v = bx₂.2 v then
          [(bx₁.1 ∪ bx₂.1, fun v ↦ if v ∈ bx₁.1 then bx₁.2 v else bx₂.2 v)]
        else []
    have hmul_sup : ∀ (p q : MultilinPoly (Fin N)) (S T : Finset (Fin k)),
        (∀ m ∈ p.coeff.support, domIndices (blockDom part) m.sets ⊆ S) →
        (∀ m ∈ q.coeff.support, domIndices (blockDom part) m.sets ⊆ T) →
        ∀ m ∈ (p * q).coeff.support, domIndices (blockDom part) m.sets ⊆ S ∪ T := by
      intro p q S T hp hq m hm
      obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := support_mul_exists hm
      rw [hm_eq, domIndices_union]
      exact Finset.union_subset_union (hp m₁ hm₁) (hq m₂ hm₂)
    have hdom_ins : (cliqueDom a).toFinset ∪ domIndices cliqueDom s =
        domIndices cliqueDom (insert a s) := by
      rw [Finset.insert_eq, domIndices_union, domIndices_singleton]
    have hind_sup : ∀ (bx : Finset (Fin N) × (Fin N → Bool)) (S : Finset (Fin k)),
        domIndices (blockDom part) bx.1 ⊆ S →
        ∀ m ∈ (indicator bx.1 bx.2).coeff.support, domIndices (blockDom part) m.sets ⊆ S :=
      fun bx S hS m hm ↦
        (domIndices_subset_of_subset (blockDom part)
          (support_indicator_subset bx.1 bx.2 m hm)).trans hS
    refine ⟨eqsA ++ eqsB, boxesC, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with hA | hB
      · obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.1 hA
        refine ⟨(he₁ t₁ ht₁).1, fun m hm ↦ ?_⟩
        have heq : (t₁.1 * P₂) * t₁.2 = (t₁.1 * t₁.2) * P₂ := by ring
        rw [heq] at hm
        exact (hmul_sup _ _ _ _ (he₁ t₁ ht₁).2 hP₂_sup m hm).trans hdom_ins.le
      · obtain ⟨bx₁, hbx₁, hB'⟩ := List.mem_flatMap.1 hB
        obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 hB'
        refine ⟨(he₂ t₂ ht₂).1, fun m hm ↦ ?_⟩
        rw [mul_assoc] at hm
        exact (hmul_sup _ _ _ _ (hind_sup bx₁ _ (hb₁ bx₁ hbx₁)) (he₂ t₂ ht₂).2 m hm).trans
          hdom_ins.le
    · intro bx hbx
      obtain ⟨bx₁, hbx₁, h1⟩ := List.mem_flatMap.1 hbx
      obtain ⟨bx₂, hbx₂, h2⟩ := List.mem_flatMap.1 h1
      split_ifs at h2 with hcompat
      · obtain rfl := List.mem_singleton.1 h2
        rw [domIndices_union]
        exact (Finset.union_subset_union (hb₁ bx₁ hbx₁) (hb₂ bx₂ hbx₂)).trans hdom_ins.le
      · simp at h2
    · rw [Finset.prod_insert ha]
      change cliqueSubstLin part (litPoly a (β a)) * P₂ = _
      rw [hsum₁, add_mul]
      have hA_eq : (eqs₁.map fun t ↦ t.1 * t.2).sum * P₂ =
          (eqsA.map fun t ↦ t.1 * t.2).sum := by
        rw [list_sum_mul, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply]; ring
      have hBC_eq : (boxes₁.map fun bx ↦ indicator bx.1 bx.2).sum * P₂ =
          (eqsB.map fun t ↦ t.1 * t.2).sum +
            (boxesC.map fun bx ↦ indicator bx.1 bx.2).sum := by
        dsimp only [P₂]
        rw [hsum₂, mul_add]
        congr 1
        · rw [list_sum_mul, List.map_map, List.map_flatMap, list_sum_flatMap]
          congr 1
          refine List.map_congr_left fun bx₁ _ ↦ ?_
          simp only [Function.comp_apply]
          rw [list_mul_sum, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun t₂ _ ↦ ?_
          simp only [Function.comp_apply]; ring
        · rw [list_sum_mul, List.map_map, List.map_flatMap, list_sum_flatMap]
          congr 1
          refine List.map_congr_left fun bx₁ _ ↦ ?_
          simp only [Function.comp_apply]
          rw [list_mul_sum, List.map_map, List.map_flatMap, list_sum_flatMap]
          congr 1
          refine List.map_congr_left fun bx₂ _ ↦ ?_
          simp only [Function.comp_apply]
          by_cases hcompat : ∀ v ∈ bx₁.1, v ∈ bx₂.1 → bx₁.2 v = bx₂.2 v
          · rw [indicator_union_of_agree hcompat]
            split_ifs
            simp
          · simp only [hcompat, ↓reduceIte, List.map_nil, List.sum_nil]
            push Not at hcompat
            obtain ⟨v, hv1, hv2, hne⟩ := hcompat
            exact indicator_mul_indicator_of_disagree hv1 hv2 hne
      rw [List.map_append, List.sum_append, hA_eq, hBC_eq]
      abel

/-- Lower bound `1 ≤ domDegree cliqueDom (1 - var v₁ - var v₂)` for distinct variables `v₁ ≠ v₂`. -/
private theorem one_le_domDegree_one_sub_var_sub_var {v₁ v₂ : CliqueVar k N} (hne : v₁ ≠ v₂) :
    1 ≤ domDegree cliqueDom (1 - var v₁ - var v₂) := by
  have hmem : (⟨{v₁}⟩ : UnionMonoid (CliqueVar k N)) ∈
      (1 - var v₁ - var v₂ : MultilinPoly (CliqueVar k N)).coeff.support := by
    rw [Finsupp.mem_support_iff]
    change (1 : MultilinPoly (CliqueVar k N)).coeff ⟨{v₁}⟩ -
      (var v₁).coeff ⟨{v₁}⟩ - (var v₂).coeff ⟨{v₁}⟩ ≠ 0
    have h1 : (1 : MultilinPoly (CliqueVar k N)).coeff ⟨{v₁}⟩ = 0 := by
      rw [one_eq_monomial, coeff_monomial]; simp
    have h2 : (var v₁).coeff ⟨{v₁}⟩ = 1 := by rw [var_eq_monomial, coeff_monomial]; simp
    have h3 : (var v₂).coeff ⟨{v₁}⟩ = 0 := by
      rw [var_eq_monomial, coeff_monomial]
      have : ({v₂} : Finset (CliqueVar k N)) ≠ {v₁} := by
        intro heq; exact hne (Finset.singleton_injective heq).symm
      simp [this]
    rw [h1, h2, h3]; norm_num
  have hcard : 1 ≤ (domIndices cliqueDom {v₁}).card := by
    rw [domIndices_singleton]; cases v₁ <;> simp
  exact hcard.trans (le_domDegree_of_mem_support cliqueDom hmem)

/-- Decomposition of every substituted `cliqueFormula` inequality axiom `ψ(h)` into `blockEqs`
terms and box-indicators multiplied by `1` or a `blockIneqs` axiom, preserving `domDegree`. -/
private theorem decomp_cliqueSubstLin_ineq (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ineq : Option (MultilinPoly (CliqueVar k N)))
    (hineq : ∀ h, ineq = some h → h ∈ cnfIneqPolys (cliqueFormula k N G)) :
    let dh := (ineq.map (domDegree cliqueDom)).getD 0
    ∃ (eqs : List (MultilinPoly (Fin N) × MultilinPoly (Fin N)))
      (terms : List (Finset (Fin N) × (Fin N → Bool) × Option (MultilinPoly (Fin N)))),
      (∀ t ∈ eqs, t.2 ∈ blockEqs part ∧ domDegree (blockDom part) (t.1 * t.2) ≤ dh) ∧
      (∀ u ∈ terms,
        (∀ h', u.2.2 = some h' → h' ∈ blockIneqs part G) ∧
        (domIndices (blockDom part) u.1).card +
          (u.2.2.map (domDegree (blockDom part))).getD 0 ≤ dh) ∧
      cliqueSubstLin part (ineq.getD 1) =
        (eqs.map fun t ↦ t.1 * t.2).sum +
          (terms.map fun u ↦ indicator u.1 u.2.1 * u.2.2.getD 1).sum := by
  intro dh
  cases ineq with
  | none =>
    refine ⟨[], [(∅, fun _ ↦ false, none)], by simp, by simp [dh], ?_⟩
    simp [cliqueSubstLin_one]
  | some h =>
    obtain ⟨c, hc, rfl⟩ := hineq h rfl
    have hdd_eq : ∀ i : Fin k, domDegree (blockDom part) (blockEqPoly part i) ≤ 1 := fun i ↦ by
      rw [blockEqPoly_eq_sub]
      refine (domDegree_sub_le _ _ _).trans (max_le ?_ (by simp))
      exact domDegree_sum_le _ _ _ fun v _ ↦ domDegree_var_le _ v
    have hdd_ind1 : ∀ u : Fin N, (domIndices (blockDom part) {u}).card ≤ 1 := fun u ↦ by
      rw [domIndices_singleton]; simp [blockDom_eq_some]
    have hdd_neg1 : ∀ u v : Fin N,
        domDegree (blockDom part) (1 - var u - var v) ≤ 1 := fun u v ↦
      (domDegree_sub_le _ _ _).trans (max_le
        ((domDegree_sub_le _ _ _).trans (max_le (by simp) (domDegree_var_le _ u)))
        (domDegree_var_le _ v))
    rw [mem_cliqueFormula_iff] at hc
    rcases hc with h1 | h2 | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
    · -- (3.1a) non-edge clause `¬x_{i,u} ∨ ¬x_{i',v}` (`i ≠ i'`, `¬ G.Adj u v`)
      obtain ⟨i, i', u, v, hii', hadj, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
      have hne : CliqueVar.x i u ≠ CliqueVar.x i' v := fun heq ↦ hii' (by cases heq; rfl)
      have hpoly : clauseIneqPoly [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)] =
          1 - var (CliqueVar.x i u) - var (CliqueVar.x i' v) := by
        rw [clauseIneqPoly_eq, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil,
          Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), Finset.sum_empty,
          add_zero]
        simp only [litPoly_false]
        abel
      have hdh : 1 ≤ dh := by
        simpa [dh, hpoly] using one_le_domDegree_one_sub_var_sub_var hne
      have hψ : cliqueSubstLin part (clauseIneqPoly [(CliqueVar.x i u, false),
          (CliqueVar.x i' v, false)]) =
          1 - cliqueSubstVar part (.x i u) - cliqueSubstVar part (.x i' v) := by
        rw [hpoly, map_sub, map_sub, cliqueSubstLin_one, cliqueSubstLin_var, cliqueSubstLin_var]
      rw [Option.getD_some, hψ]
      simp only [cliqueSubstVar]
      by_cases hu : part u = i
      · by_cases hv : part v = i'
        · have hpne : part u ≠ part v := by rw [hu, hv]; exact hii'
          refine ⟨[], [(∅, fun _ ↦ false, some (1 - var u - var v))], by simp, ?_, ?_⟩
          · intro w hw
            simp only [List.mem_singleton] at hw
            subst hw
            exact ⟨fun h' hh' ↦ by cases hh'; exact ⟨u, v, hpne, hadj, rfl⟩,
              by simpa using (hdd_neg1 u v).trans hdh⟩
          · simp [hu, hv]
        · refine ⟨[], [({u}, fun _ ↦ false, none)], by simp, ?_, ?_⟩
          · intro w hw
            simp only [List.mem_singleton] at hw
            subst hw
            exact ⟨by simp, by simpa using (hdd_ind1 u).trans hdh⟩
          · simp [hu, hv, indicator_singleton]
      · by_cases hv : part v = i'
        · refine ⟨[], [({v}, fun _ ↦ false, none)], by simp, ?_, ?_⟩
          · intro w hw
            simp only [List.mem_singleton] at hw
            subst hw
            exact ⟨by simp, by simpa using (hdd_ind1 v).trans hdh⟩
          · simp [hu, hv, indicator_singleton]
        · refine ⟨[], [(∅, fun _ ↦ false, none)], by simp, by simp, ?_⟩
          simp [hu, hv]
    · -- (3.1b) functional clause `¬x_{i,u} ∨ ¬x_{i,v}` (`u ≠ v`)
      obtain ⟨i, u, v, huv, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
      have hne : CliqueVar.x i u ≠ CliqueVar.x i v := fun heq ↦ huv (by cases heq; rfl)
      have hpoly : clauseIneqPoly [(CliqueVar.x i u, false), (CliqueVar.x i v, false)] =
          1 - var (CliqueVar.x i u) - var (CliqueVar.x i v) := by
        rw [clauseIneqPoly_eq, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil,
          Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), Finset.sum_empty,
          add_zero]
        simp only [litPoly_false]
        abel
      have hdh : 1 ≤ dh := by
        simpa [dh, hpoly] using one_le_domDegree_one_sub_var_sub_var hne
      have hψ : cliqueSubstLin part (clauseIneqPoly [(CliqueVar.x i u, false),
          (CliqueVar.x i v, false)]) =
          1 - cliqueSubstVar part (.x i u) - cliqueSubstVar part (.x i v) := by
        rw [hpoly, map_sub, map_sub, cliqueSubstLin_one, cliqueSubstLin_var, cliqueSubstLin_var]
      rw [Option.getD_some, hψ]
      simp only [cliqueSubstVar]
      by_cases hu : part u = i
      · by_cases hv : part v = i
        · let Vi := Finset.univ.filter fun w : Fin N ↦ part w = i
          let W := (Vi.erase u).erase v
          refine ⟨[(-1, blockEqPoly part i)],
            W.toList.map fun w ↦ ({w}, fun _ ↦ true, none), ?_, ?_, ?_⟩
          · intro t ht
            simp only [List.mem_singleton] at ht; subst ht
            exact ⟨⟨i, rfl⟩, by rw [neg_one_mul, domDegree_neg]; exact (hdd_eq i).trans hdh⟩
          · intro w hw
            obtain ⟨w₀, _, rfl⟩ := List.mem_map.1 hw
            exact ⟨by simp, by simpa using (hdd_ind1 w₀).trans hdh⟩
          · simp only [hu, hv, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, neg_one_mul, List.map_map, Function.comp_def,
              Option.getD_none, mul_one, indicator_singleton, litPoly_true]
            rw [list_map_toList_sum W var, blockEqPoly_eq_sub]
            have hui : u ∈ Vi := Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩
            have hvi : v ∈ Vi.erase u :=
              Finset.mem_erase.2 ⟨huv.symm, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
            have hsplit : ∑ w ∈ Vi, var w = var u + (var v + ∑ w ∈ W, var w) := by
              rw [← Finset.add_sum_erase Vi _ hui, ← Finset.add_sum_erase (Vi.erase u) _ hvi]
            change 1 - var u - var v = -((∑ w ∈ Vi, var w) - 1) + ∑ w ∈ W, var w
            rw [hsplit]; abel
        · refine ⟨[], [({u}, fun _ ↦ false, none)], by simp, ?_, ?_⟩
          · intro w hw
            simp only [List.mem_singleton] at hw; subst hw
            exact ⟨by simp, by simpa using (hdd_ind1 u).trans hdh⟩
          · simp [hu, hv, indicator_singleton]
      · by_cases hv : part v = i
        · refine ⟨[], [({v}, fun _ ↦ false, none)], by simp, ?_, ?_⟩
          · intro w hw
            simp only [List.mem_singleton] at hw; subst hw
            exact ⟨by simp, by simpa using (hdd_ind1 v).trans hdh⟩
          · simp [hu, hv, indicator_singleton]
        · refine ⟨[], [(∅, fun _ ↦ false, none)], by simp, by simp, ?_⟩
          simp [hu, hv]
    · -- (3.1c) `z_{i, 0}`
      have hpoly : clauseIneqPoly [(CliqueVar.z i (0 : Fin (N + 1)), true)] =
          var (CliqueVar.z i (0 : Fin (N + 1))) - 1 := by
        rw [clauseIneqPoly_eq]; simp
      have hdh : 1 ≤ dh := by
        have hmem : (⟨{CliqueVar.z i 0}⟩ : UnionMonoid (CliqueVar k N)) ∈
            (var (CliqueVar.z i 0) - 1 : MultilinPoly (CliqueVar k N)).coeff.support := by
          rw [Finsupp.mem_support_iff]
          change (var (CliqueVar.z i 0)).coeff ⟨{CliqueVar.z i 0}⟩ -
            (1 : MultilinPoly (CliqueVar k N)).coeff ⟨{CliqueVar.z i 0}⟩ ≠ 0
          have h1 : (var (CliqueVar.z i (0 : Fin (N + 1)))).coeff
              ⟨{CliqueVar.z i (0 : Fin (N + 1))}⟩ = 1 := by
            rw [var_eq_monomial, coeff_monomial]; simp
          have h2 : (1 : MultilinPoly (CliqueVar k N)).coeff
              ⟨{CliqueVar.z i (0 : Fin (N + 1))}⟩ = 0 := by
            rw [one_eq_monomial, coeff_monomial]; simp
          rw [h1, h2]; norm_num
        have hcard : 1 ≤ (domIndices cliqueDom {CliqueVar.z i (0 : Fin (N + 1))}).card := by
          rw [domIndices_singleton]; simp
        simpa [dh, hpoly] using hcard.trans (le_domDegree_of_mem_support cliqueDom hmem)
      refine ⟨[(1, blockEqPoly part i)], [], ?_, by simp, ?_⟩
      · intro t ht
        simp only [List.mem_singleton] at ht; subst ht
        exact ⟨⟨i, rfl⟩, by rw [one_mul]; exact (hdd_eq i).trans hdh⟩
      · rw [Option.getD_some, hpoly, map_sub, cliqueSubstLin_var, cliqueSubstLin_one]
        simp only [cliqueSubstVar, Fin.val_zero, zero_le, true_and, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, one_mul, blockEqPoly_eq_sub]
    · -- (3.1d) `¬z_{i, j} ∨ x_{i, j} ∨ z_{i, j + 1}` maps to `0`
      have hne1 : (CliqueVar.z i j.castSucc, false) ≠ (CliqueVar.x i j, true) := by simp
      have hne2 : (CliqueVar.z i j.castSucc, false) ≠ (CliqueVar.z i j.succ, true) := by simp
      have hne3 : (CliqueVar.x i j, true) ≠ (CliqueVar.z i j.succ, true) := by simp
      have hpoly : clauseIneqPoly [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
          (CliqueVar.z i j.succ, true)] =
          var (CliqueVar.x i j) + var (CliqueVar.z i j.succ) - var (CliqueVar.z i j.castSucc) := by
        rw [clauseIneqPoly_eq, List.toFinset_cons, List.toFinset_cons, List.toFinset_cons,
          List.toFinset_nil, Finset.sum_insert (by simp [hne1, hne2]),
          Finset.sum_insert (by simp [hne3]), Finset.sum_insert (by simp), Finset.sum_empty,
          add_zero]
        simp only [litPoly_false, litPoly_true]
        abel
      refine ⟨[], [], by simp, by simp, ?_⟩
      rw [Option.getD_some, hpoly, map_sub, map_add, cliqueSubstLin_var, cliqueSubstLin_var,
        cliqueSubstLin_var]
      simp only [List.map_nil, List.sum_nil, add_zero, cliqueSubstVar, Fin.val_castSucc,
        Fin.val_succ]
      let S₁ := Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ part t = i)
      let S₂ := Finset.univ.filter (fun t : Fin N ↦ j.1 + 1 ≤ t.1 ∧ part t = i)
      change (if part j = i then var j else 0) + ∑ t ∈ S₂, var t - ∑ t ∈ S₁, var t = 0
      by_cases hpj : part j = i
      · have hS₁ : S₁ = insert j S₂ := by
          ext t
          simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hle, hpt⟩
            by_cases htj : t = j
            · exact Or.inl htj
            · exact Or.inr ⟨by have : t.1 ≠ j.1 := fun h ↦ htj (Fin.ext h); omega, hpt⟩
          · rintro (rfl | ⟨hle, hpt⟩)
            · exact ⟨le_rfl, hpj⟩
            · exact ⟨by omega, hpt⟩
        have hjS₂ : j ∉ S₂ := by simp [S₂]
        rw [hS₁, Finset.sum_insert hjS₂]
        simp only [hpj, ↓reduceIte]; abel
      · have hS₁ : S₁ = S₂ := by
          ext t
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hle, hpt⟩
            have htj : t ≠ j := fun h ↦ hpj (h ▸ hpt)
            have : t.1 ≠ j.1 := fun h ↦ htj (Fin.ext h)
            exact ⟨by omega, hpt⟩
          · intro ⟨hle, hpt⟩; exact ⟨by omega, hpt⟩
        rw [hS₁]; simp only [hpj, ↓reduceIte]; abel
    · -- (3.1e) `¬z_{i, N}` maps to `0`
      have hpoly : clauseIneqPoly [(CliqueVar.z i (Fin.last N), false)] =
          - var (CliqueVar.z i (Fin.last N)) := by
        rw [clauseIneqPoly_eq]; simp
      refine ⟨[], [], by simp, by simp, ?_⟩
      rw [Option.getD_some, hpoly, map_neg, cliqueSubstLin_var]
      have hemp : Finset.univ.filter (fun t : Fin N ↦ N ≤ t.1 ∧ part t = i) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]; intro h; omega
      simp [cliqueSubstVar, hemp]

end CliqueToBlock

/-- Every clause inequality of `cliqueFormula k N G` has domain-degree at least `1`. -/
theorem one_le_domDegree_cliqueFormula_clause {k N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {c : Clause (CliqueVar k N)} (hc : c ∈ cliqueFormula k N G) :
    1 ≤ domDegree cliqueDom (clauseIneqPoly c) := by
  rw [mem_cliqueFormula_iff] at hc
  rcases hc with h1 | h2 | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i, i', u, v, hii', _, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    have hne : CliqueVar.x i u ≠ CliqueVar.x i' v := fun h ↦ hii' (by cases h; rfl)
    have hpoly : clauseIneqPoly [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)] =
        1 - var (CliqueVar.x i u) - var (CliqueVar.x i' v) := by
      rw [clauseIneqPoly_eq, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil,
        Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), Finset.sum_empty, add_zero]
      simp only [litPoly_false]; abel
    rw [hpoly]
    exact one_le_domDegree_one_sub_var_sub_var hne
  · obtain ⟨i, u, v, huv, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    have hne : CliqueVar.x i u ≠ CliqueVar.x i v := fun h ↦ huv (by cases h; rfl)
    have hpoly : clauseIneqPoly [(CliqueVar.x i u, false), (CliqueVar.x i v, false)] =
        1 - var (CliqueVar.x i u) - var (CliqueVar.x i v) := by
      rw [clauseIneqPoly_eq, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil,
        Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), Finset.sum_empty, add_zero]
      simp only [litPoly_false]; abel
    rw [hpoly]
    exact one_le_domDegree_one_sub_var_sub_var hne
  · have hpoly : clauseIneqPoly [(CliqueVar.z i (0 : Fin (N + 1)), true)] =
        var (CliqueVar.z i (0 : Fin (N + 1))) - 1 := by
      rw [clauseIneqPoly_eq]; simp
    rw [hpoly]
    have hmem : (⟨{CliqueVar.z i 0}⟩ : UnionMonoid (CliqueVar k N)) ∈
        (var (CliqueVar.z i 0) - 1 : MultilinPoly (CliqueVar k N)).coeff.support := by
      rw [Finsupp.mem_support_iff]
      change (var (CliqueVar.z i 0)).coeff ⟨{CliqueVar.z i 0}⟩ -
        (1 : MultilinPoly (CliqueVar k N)).coeff ⟨{CliqueVar.z i 0}⟩ ≠ 0
      rw [var_eq_monomial, one_eq_monomial, coeff_monomial, coeff_monomial]; simp
    have hcard : 1 ≤ (domIndices cliqueDom {CliqueVar.z i (0 : Fin (N + 1))}).card := by
      rw [domIndices_singleton]; simp
    exact hcard.trans (le_domDegree_of_mem_support cliqueDom hmem)
  · have hne1 : (CliqueVar.z i j.castSucc, false) ≠ (CliqueVar.x i j, true) := by simp
    have hne2 : (CliqueVar.z i j.castSucc, false) ≠ (CliqueVar.z i j.succ, true) := by simp
    have hne3 : (CliqueVar.x i j, true) ≠ (CliqueVar.z i j.succ, true) := by simp
    have hpoly : clauseIneqPoly [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
        (CliqueVar.z i j.succ, true)] =
        var (CliqueVar.x i j) + var (CliqueVar.z i j.succ) - var (CliqueVar.z i j.castSucc) := by
      rw [clauseIneqPoly_eq, List.toFinset_cons, List.toFinset_cons, List.toFinset_cons,
        List.toFinset_nil, Finset.sum_insert (by simp [hne1, hne2]),
        Finset.sum_insert (by simp [hne3]), Finset.sum_insert (by simp), Finset.sum_empty,
        add_zero]
      simp only [litPoly_false, litPoly_true]; abel
    rw [hpoly]
    have hmem : (⟨{CliqueVar.x i j}⟩ : UnionMonoid (CliqueVar k N)) ∈
        (var (CliqueVar.x i j) + var (CliqueVar.z i j.succ) -
          var (CliqueVar.z i j.castSucc) : MultilinPoly (CliqueVar k N)).coeff.support := by
      rw [Finsupp.mem_support_iff]
      change (var (CliqueVar.x i j)).coeff ⟨{CliqueVar.x i j}⟩ +
        (var (CliqueVar.z i j.succ)).coeff ⟨{CliqueVar.x i j}⟩ -
        (var (CliqueVar.z i j.castSucc)).coeff ⟨{CliqueVar.x i j}⟩ ≠ 0
      rw [var_eq_monomial, var_eq_monomial, var_eq_monomial, coeff_monomial, coeff_monomial,
        coeff_monomial]
      have h1 : ({CliqueVar.z i j.succ} : Finset (CliqueVar k N)) ≠ {CliqueVar.x i j} := by
        intro h; have := Finset.singleton_injective h; cases this
      have h2 : ({CliqueVar.z i j.castSucc} : Finset (CliqueVar k N)) ≠ {CliqueVar.x i j} := by
        intro h; have := Finset.singleton_injective h; cases this
      simp [h1, h2]
    have hcard : 1 ≤ (domIndices cliqueDom {CliqueVar.x i j}).card := by
      rw [domIndices_singleton]; simp
    exact hcard.trans (le_domDegree_of_mem_support cliqueDom hmem)
  · have hpoly : clauseIneqPoly [(CliqueVar.z i (Fin.last N), false)] =
        - var (CliqueVar.z i (Fin.last N)) := by
      rw [clauseIneqPoly_eq]; simp
    rw [hpoly, domDegree_neg]
    have hmem : (⟨{CliqueVar.z i (Fin.last N)}⟩ : UnionMonoid (CliqueVar k N)) ∈
        (var (CliqueVar.z i (Fin.last N)) : MultilinPoly (CliqueVar k N)).coeff.support := by
      rw [Finsupp.mem_support_iff, var_eq_monomial, coeff_monomial]; simp
    have hcard : 1 ≤ (domIndices cliqueDom {CliqueVar.z i (Fin.last N)}).card := by
      rw [domIndices_singleton]; simp
    exact hcard.trans (le_domDegree_of_mem_support cliqueDom hmem)

/-- No `cliqueFormula k N G` admits a domain-degree `0` SOS refutation. -/
theorem not_clique_sos_domDegree_zero {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ¬ SosRefutableInDomDegree cliqueDom ∅ (cnfIneqPolys (cliqueFormula k N G)) 0 := by
  rintro ⟨r, hr_deg⟩
  rw [SosDerivation.domDegree_le_iff] at hr_deg
  have heq0 : r.eqTerms = [] := by
    cases he : r.eqTerms with
    | nil => rfl
    | cons t _ => exact False.elim (r.eqTerm_mem t (by simp [he]))
  have heval := congrArg (eval (fun _ : CliqueVar k N ↦ false)) r.eq
  rw [heq0, List.map_nil, List.sum_nil, zero_add, map_list_sum, List.map_map, map_neg,
    map_one] at heval
  have hnonneg : 0 ≤ (r.summands.map (⇑(eval fun _ : CliqueVar k N ↦ false) ∘
      SosSummand.toPoly)).sum := by
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have hsd : s.domDegree cliqueDom ≤ 0 := hr_deg.2 s hs
    have hineq : s.ineq = none := by
      cases h : s.ineq with
      | none => rfl
      | some f =>
        obtain ⟨c, hc, rfl⟩ := r.ineq_mem s hs f h
        have h1 := one_le_domDegree_cliqueFormula_clause G hc
        rw [SosSummand.domDegree_some cliqueDom h] at hsd
        omega
    exact s.eval_toPoly_nonneg (r.weight_nonneg s hs) _ fun h' hh' ↦ by
      rw [hineq] at hh'; cases hh'
  linarith

/-- **Proposition 3.4 (`stm:indexdegreeblock`)**: If `G : SimpleGraph (Fin N)` is `k`-partite
with vertex partition `part : Fin N → Fin k` and `cliqueFormula k N G` has an SOS refutation of
domain-degree `≤ d`, then `Block(k, G)` has an SOS refutation of domain-degree `≤ d`. -/
theorem clique_to_block_domDegree {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (part : Fin N → Fin k) (_hpart : ∀ u v, G.Adj u v → part u ≠ part v) (d : ℕ)
    (h : SosRefutableInDomDegree cliqueDom ∅ (cnfIneqPolys (cliqueFormula k N G)) d) :
    SosRefutableInDomDegree (blockDom part) (blockEqs part) (blockIneqs part G) d := by
  obtain ⟨r, hr_deg⟩ := h
  rw [SosDerivation.domDegree_le_iff] at hr_deg
  have hsum_eq : (r.summands.map fun s ↦ cliqueSubstLin part s.toPoly).sum = -1 := by
    have heq := congrArg (cliqueSubstLin part) r.eq
    have heq0 : r.eqTerms = [] := by
      cases he : r.eqTerms with
      | nil => rfl
      | cons t _ => exact False.elim (r.eqTerm_mem t (by simp [he]))
    rw [heq0, List.map_nil, List.sum_nil, zero_add, map_list_sum, List.map_map,
      map_neg, cliqueSubstLin_one] at heq
    exact heq
  rw [sosRefutableInDomDegree_iff]
  change ∃ r' : SosDerivation (blockEqs part) (blockIneqs part G) (-1),
    r'.domDegree (blockDom part) ≤ d
  rw [← hsum_eq]
  refine SosDerivation.exists_list_sum_domDegree (blockDom part) r.summands
    (fun s ↦ cliqueSubstLin part s.toPoly) d fun s hs ↦ ?_
  have hw : 0 ≤ s.weight := r.weight_nonneg s hs
  have hsd : s.domDegree cliqueDom ≤ d := hr_deg.2 s hs
  let q' : MultilinPoly (Fin N) := cliqueSubstLin part s.q
  let B' : MultilinPoly (Fin N) := ∏ v ∈ s.boxDom, cliqueSubstLin part (litPoly v (s.boxAssign v))
  let h₀ : MultilinPoly (CliqueVar k N) := s.ineq.getD 1
  let h' : MultilinPoly (Fin N) := cliqueSubstLin part h₀
  let dh : ℕ := (s.ineq.map (domDegree cliqueDom)).getD 0
  have hq'_deg : domDegree (blockDom part) q' ≤ domDegree cliqueDom s.q :=
    domDegree_cliqueSubstLin_le part s.q
  have hh₀_deg : domDegree cliqueDom h₀ ≤ dh := by
    cases hineq : s.ineq with
    | none => simp [h₀, dh, hineq]
    | some hh => simp [h₀, dh, hineq]
  have hh'_deg : domDegree (blockDom part) h' ≤ dh :=
    (domDegree_cliqueSubstLin_le part h₀).trans hh₀_deg
  obtain ⟨eqsB, boxesB, heqB, hbxB, hB'_eq⟩ :=
    decomp_prod_cliqueSubstLin_litPoly part s.boxDom s.boxAssign
  obtain ⟨eqsH, termsH, heqH, htmH, hh'_eq⟩ :=
    decomp_cliqueSubstLin_ineq part G s.ineq (r.ineq_mem s hs)
  have hB'_deg : domDegree (blockDom part) B' ≤ (domIndices cliqueDom s.boxDom).card := by
    dsimp only [B']
    rw [hB'_eq]
    refine (domDegree_add_le _ _ _).trans (max_le ?_ ?_)
    · have hlist : ∀ (L : List (MultilinPoly (Fin N) × MultilinPoly (Fin N))),
          (∀ t ∈ L, ∀ m ∈ (t.1 * t.2).coeff.support,
            domIndices (blockDom part) m.sets ⊆ domIndices cliqueDom s.boxDom) →
          domDegree (blockDom part) (L.map fun t ↦ t.1 * t.2).sum ≤
            (domIndices cliqueDom s.boxDom).card := fun L hL ↦ by
        induction L with
        | nil => simp
        | cons t l ihl =>
          rw [List.map_cons, List.sum_cons]
          refine (domDegree_add_le _ _ _).trans (max_le ?_
            (ihl fun x hx ↦ hL x (List.mem_cons_of_mem t hx)))
          rw [domDegree_le_iff]
          intro m hm
          exact Finset.card_le_card (hL t List.mem_cons_self m hm)
      exact hlist eqsB fun t ht ↦ (heqB t ht).2
    · have hlist : ∀ (L : List (Finset (Fin N) × (Fin N → Bool))),
          (∀ bx ∈ L, domIndices (blockDom part) bx.1 ⊆ domIndices cliqueDom s.boxDom) →
          domDegree (blockDom part) (L.map fun bx ↦ indicator bx.1 bx.2).sum ≤
            (domIndices cliqueDom s.boxDom).card := fun L hL ↦ by
        induction L with
        | nil => simp
        | cons bx l ihl =>
          rw [List.map_cons, List.sum_cons]
          refine (domDegree_add_le _ _ _).trans (max_le ?_
            (ihl fun x hx ↦ hL x (List.mem_cons_of_mem bx hx)))
          exact (domDegree_indicator_le (blockDom part) bx.1 bx.2).trans
            (Finset.card_le_card (hL bx List.mem_cons_self))
      exact hlist boxesB hbxB
  -- Part 1: the difference `ψ(s.toPoly) - w • (q'^2 * B' * h')` lies in the same-block ideal
  let mainTerm : MultilinPoly (Fin N) := s.weight • (q' ^ 2 * B' * h')
  have hdiff_sb : HasSameBlock part (cliqueSubstLin part s.toPoly - mainTerm) := by
    rw [SosSummand.toPoly_eq, map_smul, ← smul_sub]
    refine hasSameBlock_smul part s.weight ?_
    have hsplit : cliqueSubstLin part (s.q ^ 2 * indicator s.boxDom s.boxAssign * h₀) -
        q' ^ 2 * B' * h' =
        (cliqueSubstLin part (s.q ^ 2 * indicator s.boxDom s.boxAssign * h₀) -
          cliqueSubstLin part (s.q ^ 2 * indicator s.boxDom s.boxAssign) * h') +
        (cliqueSubstLin part (s.q ^ 2 * indicator s.boxDom s.boxAssign) -
          cliqueSubstLin part (s.q ^ 2) * cliqueSubstLin part (indicator s.boxDom s.boxAssign)) *
          h' +
        (cliqueSubstLin part (s.q * s.q) - q' * q') *
          (cliqueSubstLin part (indicator s.boxDom s.boxAssign) * h') +
        q' ^ 2 * (cliqueSubstLin part (indicator s.boxDom s.boxAssign) - B') * h' := by
      rw [sq, sq]; ring
    rw [hsplit]
    exact hasSameBlock_add part
      (hasSameBlock_add part
        (hasSameBlock_add part
          (hasSameBlock_cliqueSubstLin_mul_sub part _ _)
          (hasSameBlock_mul_left part (hasSameBlock_cliqueSubstLin_mul_sub part _ _) _))
        (hasSameBlock_mul_left part (hasSameBlock_cliqueSubstLin_mul_sub part s.q s.q) _))
      (hasSameBlock_mul_left part
        (hasSameBlock_mul_right part _
          (hasSameBlock_cliqueSubstLin_indicator_sub part s.boxDom s.boxAssign)) _)
  have hdiff_deg : domDegree (blockDom part) (cliqueSubstLin part s.toPoly - mainTerm) ≤ d := by
    have hq2 : domDegree cliqueDom (s.q ^ 2) ≤ 2 * domDegree cliqueDom s.q := by
      rw [sq]; exact (domDegree_mul_le _ _ _).trans (by omega)
    have hq'2 : domDegree (blockDom part) (q' ^ 2) ≤ 2 * domDegree cliqueDom s.q := by
      rw [sq]; exact (domDegree_mul_le _ _ _).trans (by omega)
    refine (domDegree_sub_le _ _ _).trans (max_le ?_ ?_)
    · refine (domDegree_cliqueSubstLin_le part _).trans ?_
      rw [SosSummand.toPoly_eq]
      refine (domDegree_smul_le _ _ _).trans ((domDegree_mul_le _ _ _).trans ?_)
      have h1 : domDegree cliqueDom (s.q ^ 2 * indicator s.boxDom s.boxAssign) ≤
          2 * domDegree cliqueDom s.q + (domIndices cliqueDom s.boxDom).card :=
        (domDegree_mul_le _ _ _).trans (Nat.add_le_add hq2 (domDegree_indicator_le cliqueDom _ _))
      exact (Nat.add_le_add h1 hh₀_deg).trans hsd
    · refine (domDegree_smul_le _ _ _).trans ((domDegree_mul_le _ _ _).trans ?_)
      have h1 : domDegree (blockDom part) (q' ^ 2 * B') ≤
          2 * domDegree cliqueDom s.q + (domIndices cliqueDom s.boxDom).card :=
        (domDegree_mul_le _ _ _).trans (Nat.add_le_add hq'2 hB'_deg)
      exact (Nat.add_le_add h1 hh'_deg).trans hsd
  obtain ⟨rDiff, hrDiff⟩ :=
    sosDerivation_of_hasSameBlock part (blockIneqs part G) hdiff_sb hdiff_deg
  -- Part 2: SOS derivation of `mainTerm = w • (q'^2 * B' * h')`
  have hmain_eq : mainTerm =
      (eqsB.map fun t ↦ (s.weight • (q' ^ 2 * t.1 * h')) * t.2).sum +
      (boxesB.flatMap fun bx ↦ eqsH.map fun t ↦
        (s.weight • (q' ^ 2 * indicator bx.1 bx.2 * t.1)) * t.2).sum +
      (boxesB.flatMap fun bx ↦ termsH.map fun u ↦
        s.weight • (q' ^ 2 * (indicator bx.1 bx.2 * indicator u.1 u.2.1) * u.2.2.getD 1)).sum := by
    have hq2B : mainTerm = s.weight • (q' ^ 2 * (eqsB.map fun t ↦ t.1 * t.2).sum * h') +
        s.weight • (q' ^ 2 * (boxesB.map fun bx ↦ indicator bx.1 bx.2).sum *
          (eqsH.map fun t ↦ t.1 * t.2).sum) +
        s.weight • (q' ^ 2 * (boxesB.map fun bx ↦ indicator bx.1 bx.2).sum *
          (termsH.map fun u ↦ indicator u.1 u.2.1 * u.2.2.getD 1).sum) := by
      dsimp only [mainTerm, B']
      rw [hB'_eq, mul_add, add_mul, smul_add, add_assoc]
      congr 1
      dsimp only [h']
      rw [hh'_eq, mul_add, smul_add]
    rw [hq2B]
    congr 1
    · congr 1
      · rw [list_mul_sum, list_sum_mul, list_smul_sum, List.map_map, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, smul_mul_assoc]; congr 1; ring
      · rw [mul_assoc, list_sum_mul, list_mul_sum, list_smul_sum, List.map_map, List.map_map,
          List.map_map, list_sum_flatMap]
        congr 1
        refine List.map_congr_left fun bx _ ↦ ?_
        simp only [Function.comp_apply]
        rw [list_mul_sum, list_mul_sum, list_smul_sum, List.map_map, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, smul_mul_assoc]; congr 1; ring
    · rw [mul_assoc, list_sum_mul, list_mul_sum, list_smul_sum, List.map_map, List.map_map,
        List.map_map, list_sum_flatMap]
      congr 1
      refine List.map_congr_left fun bx _ ↦ ?_
      simp only [Function.comp_apply]
      rw [list_mul_sum, list_mul_sum, list_smul_sum, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun u _ ↦ ?_
      simp only [Function.comp_apply]; congr 1; ring
  have hq2_deg : domDegree (blockDom part) (q' ^ 2) ≤ 2 * domDegree cliqueDom s.q := by
    rw [sq]
    exact (domDegree_mul_le _ _ _).trans (by omega)
  obtain ⟨rA, hrA⟩ := SosDerivation.exists_list_sum_domDegree (E := blockEqs part)
    (I := blockIneqs part G) (blockDom part) eqsB
    (fun t ↦ (s.weight • (q' ^ 2 * t.1 * h')) * t.2) d fun t ht ↦ by
      have htf_deg : domDegree (blockDom part) (t.1 * t.2) ≤
          (domIndices cliqueDom s.boxDom).card := by
        rw [domDegree_le_iff]
        exact fun m hm ↦ Finset.card_le_card ((heqB t ht).2 m hm)
      refine ⟨SosDerivation.ofEqTerm _ t.2 (heqB t ht).1,
        SosDerivation.domDegree_ofEqTerm_le (blockDom part) _ t.2 (heqB t ht).1 ?_⟩
      have heq : (s.weight • (q' ^ 2 * t.1 * h')) * t.2 =
          s.weight • (q' ^ 2 * (t.1 * t.2) * h') := by rw [smul_mul_assoc]; congr 1; ring
      rw [heq]
      refine (domDegree_smul_le _ _ _).trans ((domDegree_mul_le _ _ _).trans ?_)
      refine (Nat.add_le_add ((domDegree_mul_le _ _ _).trans ?_) hh'_deg).trans hsd
      exact Nat.add_le_add hq2_deg htf_deg
  obtain ⟨rB, hrB⟩ := SosDerivation.exists_list_sum_domDegree (E := blockEqs part)
    (I := blockIneqs part G) (blockDom part)
    (boxesB.flatMap fun bx ↦ eqsH.map fun t ↦ (bx, t))
    (fun p ↦ (s.weight • (q' ^ 2 * indicator p.1.1 p.1.2 * p.2.1)) * p.2.2) d fun p hp ↦ by
      obtain ⟨bx, hbx, hp'⟩ := List.mem_flatMap.1 hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp'
      refine ⟨SosDerivation.ofEqTerm _ t.2 (heqH t ht).1,
        SosDerivation.domDegree_ofEqTerm_le (blockDom part) _ t.2 (heqH t ht).1 ?_⟩
      have heq : (s.weight • (q' ^ 2 * indicator bx.1 bx.2 * t.1)) * t.2 =
          s.weight • (q' ^ 2 * indicator bx.1 bx.2 * (t.1 * t.2)) := by
        rw [smul_mul_assoc]; congr 1; ring
      rw [heq]
      refine (domDegree_smul_le _ _ _).trans ((domDegree_mul_le _ _ _).trans ?_)
      refine (Nat.add_le_add ((domDegree_mul_le _ _ _).trans ?_) (heqH t ht).2).trans hsd
      exact Nat.add_le_add hq2_deg ((domDegree_indicator_le _ _ _).trans
        (Finset.card_le_card (hbxB bx hbx)))
  obtain ⟨rC, hrC⟩ := SosDerivation.exists_list_sum_domDegree (E := blockEqs part)
    (I := blockIneqs part G) (blockDom part)
    (boxesB.flatMap fun bx ↦ termsH.map fun u ↦ (bx, u))
    (fun p ↦ s.weight • (q' ^ 2 * (indicator p.1.1 p.1.2 * indicator p.2.1 p.2.2.1) *
      p.2.2.2.getD 1)) d fun p hp ↦ by
      obtain ⟨bx, hbx, hp'⟩ := List.mem_flatMap.1 hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp'
      by_cases hcompat : ∀ v ∈ bx.1, v ∈ u.1 → bx.2 v = u.2.1 v
      · let sw : SosSummand (Fin N) :=
          ⟨s.weight, q', bx.1 ∪ u.1, fun v ↦ if v ∈ bx.1 then bx.2 v else u.2.1 v, u.2.2⟩
        have hto : sw.toPoly = s.weight •
            (q' ^ 2 * (indicator bx.1 bx.2 * indicator u.1 u.2.1) * u.2.2.getD 1) := by
          simp [sw, SosSummand.toPoly_mk, indicator_union_of_agree hcompat]
        have hsw_d : sw.domDegree (blockDom part) ≤ d := by
          rw [SosSummand.domDegree_mk, domIndices_union]
          have hcard := Finset.card_union_le (domIndices (blockDom part) bx.1)
            (domIndices (blockDom part) u.1)
          have hbx_c := Finset.card_le_card (hbxB bx hbx)
          have hu_c := (htmH u hu).2
          have hsd' : 2 * domDegree cliqueDom s.q + (domIndices cliqueDom s.boxDom).card + dh ≤ d :=
            hsd
          omega
        refine ⟨(SosDerivation.ofSummand sw hw (htmH u hu).1).cast hto, ?_⟩
        rw [SosDerivation.domDegree_cast]
        exact SosDerivation.domDegree_ofSummand_le (blockDom part) sw hw (htmH u hu).1 hsw_d
      · push Not at hcompat
        obtain ⟨v, hv1, hv2, hne⟩ := hcompat
        have h0 : s.weight • (q' ^ 2 * (indicator bx.1 bx.2 * indicator u.1 u.2.1) *
            u.2.2.getD 1) = 0 := by
          rw [indicator_mul_indicator_of_disagree hv1 hv2 hne, mul_zero, zero_mul, smul_zero]
        rw [h0]
        exact ⟨SosDerivation.zero _ _, by rw [SosDerivation.domDegree_zero]; exact Nat.zero_le d⟩
  have hB_map : (boxesB.flatMap fun bx ↦ eqsH.map fun t ↦
      (s.weight • (q' ^ 2 * indicator bx.1 bx.2 * t.1)) * t.2) =
      (boxesB.flatMap fun bx ↦ eqsH.map fun t ↦ (bx, t)).map
        fun p ↦ (s.weight • (q' ^ 2 * indicator p.1.1 p.1.2 * p.2.1)) * p.2.2 := by
    rw [List.map_flatMap]
    congr 1; funext bx; rw [List.map_map]; rfl
  have hC_map : (boxesB.flatMap fun bx ↦ termsH.map fun u ↦
      s.weight • (q' ^ 2 * (indicator bx.1 bx.2 * indicator u.1 u.2.1) * u.2.2.getD 1)) =
      (boxesB.flatMap fun bx ↦ termsH.map fun u ↦ (bx, u)).map
        fun p ↦ s.weight • (q' ^ 2 * (indicator p.1.1 p.1.2 * indicator p.2.1 p.2.2.1) *
          p.2.2.2.getD 1) := by
    rw [List.map_flatMap]
    congr 1; funext bx; rw [List.map_map]; rfl
  have htotal : cliqueSubstLin part s.toPoly =
      (cliqueSubstLin part s.toPoly - mainTerm) +
        ((eqsB.map fun t ↦ (s.weight • (q' ^ 2 * t.1 * h')) * t.2).sum +
          ((boxesB.flatMap fun bx ↦ eqsH.map fun t ↦ (bx, t)).map
            fun p ↦ (s.weight • (q' ^ 2 * indicator p.1.1 p.1.2 * p.2.1)) * p.2.2).sum +
          ((boxesB.flatMap fun bx ↦ termsH.map fun u ↦ (bx, u)).map
            fun p ↦ s.weight • (q' ^ 2 * (indicator p.1.1 p.1.2 * indicator p.2.1 p.2.2.1) *
              p.2.2.2.getD 1)).sum) := by
    calc cliqueSubstLin part s.toPoly
        = (cliqueSubstLin part s.toPoly - mainTerm) + mainTerm := by abel
      _ = _ := by rw [hmain_eq, hB_map, hC_map]
  rw [htotal]
  exact ⟨rDiff.add ((rA.add rB).add rC),
    SosDerivation.domDegree_add_le (blockDom part) rDiff ((rA.add rB).add rC) hrDiff
      (SosDerivation.domDegree_add_le (blockDom part) (rA.add rB) rC
        (SosDerivation.domDegree_add_le (blockDom part) rA rB hrA hrB) hrC)⟩

end Papers.arxiv_1504_01656
