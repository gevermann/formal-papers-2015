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

public import Papers.arxiv_1504_01656.CliqueBlock
public import Papers.arxiv_1504_01656.RandomXor
public import Papers.arxiv_1504_01656.XorGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-to-XOR SOS Degree Reduction and Clique SOS Lower Bounds

This module formalizes Lemma 3.8 (`lmm:reduction`) and Theorem 3.9 (`thm:degreelowerbound`) from
Section 3 (`sec:degree-lower-bound`) of Massimo Lauria and Jakob Nordström, *Tight Size-Degree
Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`).

## Main results

* `Papers.arxiv_1504_01656.block_to_xor_degree`: exact `d ↦ 24 * d * n / k` SOS degree reduction
  from `Block(k, G_φ)` to `φ` on `xorGraph` (Lemma 3.8, `lmm:reduction`).
* `Papers.arxiv_1504_01656.block_to_xor_degree_filtered`: `(d + 1) * (24 * n / k)` SOS degree
  reduction on `xorGraphFiltered`.
* `Papers.arxiv_1504_01656.clique_sos_degree_lower_bound`: universal `N₀`, `C_ne`, `α₀ ∈ (0, 1)`
  producing for every `k ≥ 1` a graph `G_k` on `N ≤ k * N₀` vertices with `≤ C_ne * k` ordered
  non-adjacent pairs such that `Clique(k, G_k)` has width-`(k + 1)`, size-`O(N^k)` resolution
  refutations yet requires SOS domain-degree `> α₀ * k` (Theorem 3.9, `thm:degreelowerbound`).
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

private theorem indicator_eq_prod {V : Type*} [DecidableEq V] (s : Finset V) (β : V → Bool) :
    indicator s β = ∏ v ∈ s, litPoly v (β v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [indicator_insert ha, Finset.prod_insert ha, ih]

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).sum = (L.map fun x ↦ (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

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

/-! ### Lemma 3.8: SOS Degree Reduction from `Block(k, G_φ)` to `φ` -/

section BlockToXor

variable {n k : ℕ} (φ : ThreeXorFormula n (8 * n))

/-- Indicator polynomial `δ_u` over `Fin n` associated to vertex `u : XorGraphVertex φ k`. -/
private noncomputable def xorVertexInd (u : XorGraphVertex φ k) : MultilinPoly (Fin n) :=
  indicatorOn (xorBlockVars φ k u.1) u.2

private theorem xorVertexInd_eq_indicator (u : XorGraphVertex φ k) :
    xorVertexInd φ u = indicator (xorBlockVars φ k u.1)
      (fun x ↦ if hx : x ∈ xorBlockVars φ k u.1 then u.2 ⟨x, hx⟩ else false) := by
  rw [xorVertexInd, indicator_eq_indicatorOn]
  congr 1; funext ⟨x, hx⟩; simp [hx]

private theorem xorVertexInd_mul_self (u : XorGraphVertex φ k) :
    xorVertexInd φ u * xorVertexInd φ u = xorVertexInd φ u := by
  rw [xorVertexInd_eq_indicator, ← sq, indicator_sq]

private theorem xorVertexInd_mul_of_same_block_ne {u v : XorGraphVertex φ k}
    (hr : u.1 = v.1) (hne : u ≠ v) :
    xorVertexInd φ u * xorVertexInd φ v = 0 := by
  rcases u with ⟨r, f⟩
  rcases v with ⟨r', g⟩
  dsimp at hr; subst hr
  have hfg : f ≠ g := fun h ↦ hne (by subst h; rfl)
  have hex : ∃ x : ↥(xorBlockVars φ k r), f x ≠ g x := by
    by_contra h; push Not at h; exact hfg (funext h)
  obtain ⟨⟨x, hx⟩, hne_val⟩ := hex
  rw [xorVertexInd_eq_indicator, xorVertexInd_eq_indicator]
  exact indicator_mul_indicator_of_disagree hx hx (by simpa [hx] using hne_val)

private theorem degree_xorVertexInd_le (hdiv : k ∣ 8 * n) (u : XorGraphVertex φ k) :
    degree (xorVertexInd φ u) ≤ 24 * n / k := by
  rw [xorVertexInd_eq_indicator]
  exact (degree_indicator_le _ _).trans (card_xorBlockVars_le φ hdiv u.1)

/-- Algebra homomorphism `Φ : MultilinPoly W →ₐ[ℝ] MultilinPoly (Fin n)` sending `var u ↦ δ_u`
on any subtype `W := { u : XorGraphVertex φ k // P u }`. -/
private noncomputable def blockToXorHom (P : XorGraphVertex φ k → Prop) :
    MultilinPoly { u : XorGraphVertex φ k // P u } →ₐ[ℝ] MultilinPoly (Fin n) :=
  liftHom (fun u ↦ xorVertexInd φ u.1) (fun u ↦ xorVertexInd_mul_self φ u.1)

private theorem degree_blockToXorHom_le (P : XorGraphVertex φ k → Prop) (hdiv : k ∣ 8 * n)
    (p : MultilinPoly { u : XorGraphVertex φ k // P u }) :
    degree (blockToXorHom φ P p) ≤
      domDegree (blockDom (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1)) p *
        (24 * n / k) := by
  conv_lhs => rw [as_sum p, map_sum]
  refine degree_sum_le _ _ fun m hm ↦ ?_
  rw [blockToXorHom, liftHom_monomial]
  refine (degree_smul_le _ _).trans ?_
  by_cases hcoll : ∃ u ∈ m.sets, ∃ v ∈ m.sets, u ≠ v ∧ u.1.1 = v.1.1
  · obtain ⟨u, hu, v, hv, huv, hr⟩ := hcoll
    have hvu : v ∈ m.sets.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
    rw [← Finset.mul_prod_erase m.sets _ hu, ← Finset.mul_prod_erase (m.sets.erase u) _ hvu,
      ← mul_assoc, xorVertexInd_mul_of_same_block_ne φ hr (fun h ↦ huv (Subtype.ext h)), zero_mul]
    simp
  · push Not at hcoll
    have hinj : Set.InjOn (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1) (m.sets : Set _) :=
      fun u hu v hv hr ↦ by
        by_contra hne
        exact hcoll u hu v hv hne hr
    have hcard_eq : m.sets.card =
        (domIndices (blockDom (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1))
          m.sets).card := by
      have himg : domIndices (blockDom (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1))
          m.sets = m.sets.image (fun u ↦ u.1.1) :=
        domIndices_blockDom _ m.sets
      rw [himg, Finset.card_image_of_injOn hinj]
    calc degree (∏ u ∈ m.sets, xorVertexInd φ u.1)
        ≤ ∑ u ∈ m.sets, degree (xorVertexInd φ u.1) := degree_prod_le _ _
      _ ≤ ∑ _u ∈ m.sets, (24 * n / k) :=
          Finset.sum_le_sum fun u _ ↦ degree_xorVertexInd_le φ hdiv u.1
      _ = m.sets.card * (24 * n / k) := by simp
      _ = (domIndices (blockDom (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1))
            m.sets).card * (24 * n / k) := by rw [hcard_eq]
      _ ≤ domDegree (blockDom (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1)) p *
            (24 * n / k) :=
          Nat.mul_le_mul_right _ (le_domDegree_of_mem_support _ hm)

/-- Any `1 - indicator S β` expands as the sum of all other indicators `indicatorOn S γ` on `S`. -/
private theorem one_sub_indicator_eq_sum (S : Finset (Fin n)) (β : Fin n → Bool) :
    1 - indicator S β =
      ∑ γ ∈ Finset.univ.filter (fun γ : ↥S → Bool ↦ γ ≠ fun x ↦ β x.1), indicatorOn S γ := by
  have h1 := sum_indicatorOn_eq_one S
  have hmem : (fun x : ↥S ↦ β x.1) ∈ (Finset.univ : Finset (↥S → Bool)) := Finset.mem_univ _
  have herase : Finset.univ.filter (fun γ : ↥S → Bool ↦ γ ≠ fun x ↦ β x.1) =
      Finset.univ.erase (fun x : ↥S ↦ β x.1) := by
    ext γ; simp [Finset.mem_erase]
  rw [herase, ← h1, indicator_eq_indicatorOn, ← Finset.add_sum_erase Finset.univ _ hmem]
  abel

/-- Any invalid vertex indicator `δ_u` (violating constraint `i` with `(φ i).vars ⊆ S_u`) factors
as `g * f` with `f ∈ φ.eqSet` and `degree (g * f) ≤ 24 * n / k`. -/
private theorem invalid_xorVertexInd_eq_mul_eqSet (hdiv : k ∣ 8 * n) (u : XorGraphVertex φ k)
    (hinv : ¬ xorVertexValid φ u) :
    ∃ (g f : MultilinPoly (Fin n)), f ∈ φ.eqSet ∧ xorVertexInd φ u = g * f ∧
      degree (g * f) ≤ 24 * n / k := by
  rw [xorVertexValid_iff] at hinv
  push Not at hinv
  obtain ⟨i, hsub, hfalse⟩ := hinv
  let αu : Fin n → Bool := fun x ↦ if hx : x ∈ xorBlockVars φ k u.1 then u.2 ⟨x, hx⟩ else false
  let c := φ i
  let f : MultilinPoly (Fin n) :=
    litPoly c.v₁ (αu c.v₁) * litPoly c.v₂ (αu c.v₂) * litPoly c.v₃ (αu c.v₃)
  have hf_mem : f ∈ φ.eqSet := by
    refine ⟨i, List.mem_map.2 ⟨(αu c.v₁, αu c.v₂, αu c.v₃), ?_, rfl⟩⟩
    rw [ThreeXorConstraint.mem_badTriples_iff]
    have hev : c.eval αu = false := by simpa [c, αu] using hfalse
    rw [ThreeXorConstraint.eval_eq_decide, decide_eq_false_iff_not] at hev
    cases h1 : xor (xor (αu c.v₁) (αu c.v₂)) (αu c.v₃) <;> cases h2 : c.rhs <;> simp_all
  have hf_eq : f = indicator c.vars αu := by
    dsimp only [f]
    rw [ThreeXorConstraint.vars_eq_triple, indicator_eq_prod,
      Finset.prod_insert (by simp [c.h₁₂, c.h₁₃]), Finset.prod_insert (by simp [c.h₂₃]),
      Finset.prod_singleton, mul_assoc]
  let g : MultilinPoly (Fin n) := indicator (xorBlockVars φ k u.1 \ c.vars) αu
  have hfac : xorVertexInd φ u = g * f := by
    rw [xorVertexInd_eq_indicator, hf_eq]
    have hunion : (xorBlockVars φ k u.1 \ c.vars) ∪ c.vars = xorBlockVars φ k u.1 :=
      Finset.sdiff_union_of_subset hsub
    have hdisj : Disjoint (xorBlockVars φ k u.1 \ c.vars) c.vars := Finset.sdiff_disjoint
    dsimp only [g]
    rw [indicator_eq_prod, indicator_eq_prod, indicator_eq_prod, ← Finset.prod_union hdisj, hunion]
  refine ⟨g, f, hf_mem, hfac, ?_⟩
  rw [← hfac]
  exact degree_xorVertexInd_le φ hdiv u

/-- Expansion of `Φ(indicator boxDom boxAssign)` as a sum of box-indicators over `Fin n`, each
having cardinality at most `|dom(boxDom)| * (24 * n / k)`. -/
private theorem decomp_blockToXorHom_indicator (P : XorGraphVertex φ k → Prop) (hdiv : k ∣ 8 * n)
    (boxDom : Finset { u : XorGraphVertex φ k // P u })
    (boxAssign : { u : XorGraphVertex φ k // P u } → Bool) :
    ∃ boxes : List (Finset (Fin n) × (Fin n → Bool)),
      (∀ bx ∈ boxes, bx.1.card ≤
        (domIndices (blockDom (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1)) boxDom).card *
          (24 * n / k)) ∧
      blockToXorHom φ P (indicator boxDom boxAssign) =
        (boxes.map fun bx ↦ indicator bx.1 bx.2).sum := by
  classical
  let domF : { u : XorGraphVertex φ k // P u } → Option (Fin k) :=
    blockDom (fun u ↦ u.1.1)
  let D : Finset (Fin k) := domIndices domF boxDom
  let partOf (r : Fin k) : Finset { u : XorGraphVertex φ k // P u } :=
    boxDom.filter fun u ↦ u.1.1 = r
  have hprod_blocks : blockToXorHom φ P (indicator boxDom boxAssign) =
      ∏ r ∈ D, ∏ u ∈ partOf r, blockToXorHom φ P (litPoly u (boxAssign u)) := by
    rw [indicator_eq_prod, map_prod]
    have hpart : boxDom = D.biUnion partOf := by
      ext u
      simp only [Finset.mem_biUnion, D, mem_domIndices, domF, blockDom_eq_some, partOf,
        Finset.mem_filter, Option.some.injEq]
      constructor
      · intro hu; exact ⟨u.1.1, ⟨u, hu, rfl⟩, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    have hdisj : (D : Set (Fin k)).PairwiseDisjoint partOf := fun r₁ _ r₂ _ hne ↦
      Finset.disjoint_left.2 fun u h1 h2 ↦
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    conv_lhs => rw [hpart, Finset.prod_biUnion hdisj]
  have hblock_factor : ∀ r : Fin k,
      (∏ u ∈ partOf r, blockToXorHom φ P (litPoly u (boxAssign u))) =
        ∑ β ∈ Finset.univ.filter (fun β : ↥(xorBlockVars φ k r) → Bool ↦
          ∀ u ∈ partOf r, ∀ hu : u.1.1 = r,
            ((∀ x : ↥(xorBlockVars φ k r), β x = u.1.2 ⟨x.1, hu ▸ x.2⟩) ↔
              boxAssign u = true)),
          indicatorOn (xorBlockVars φ k r) β := by
    intro r
    refine ext_eval fun α ↦ ?_
    let β₀ : ↥(xorBlockVars φ k r) → Bool := fun x ↦ α x.1
    rw [map_prod, map_sum]
    have hrhs : ∑ β ∈ Finset.univ.filter (fun β : ↥(xorBlockVars φ k r) → Bool ↦
          ∀ u ∈ partOf r, ∀ hu : u.1.1 = r,
            ((∀ x : ↥(xorBlockVars φ k r), β x = u.1.2 ⟨x.1, hu ▸ x.2⟩) ↔
              boxAssign u = true)),
          eval α (indicatorOn (xorBlockVars φ k r) β) =
        if ∀ u ∈ partOf r, ∀ hu : u.1.1 = r,
            ((∀ x : ↥(xorBlockVars φ k r), β₀ x = u.1.2 ⟨x.1, hu ▸ x.2⟩) ↔
              boxAssign u = true) then 1 else 0 := by
      have hterm : ∀ β : ↥(xorBlockVars φ k r) → Bool,
          eval α (indicatorOn (xorBlockVars φ k r) β) = if β = β₀ then 1 else 0 := fun β ↦ by
        rw [eval_indicatorOn]
        by_cases h : β = β₀
        · subst h; simp [β₀]
        · have hne : ¬ ∀ x : ↥(xorBlockVars φ k r), α x.1 = β x := fun hall ↦
            h (funext fun x ↦ (hall x).symm)
          simp only [h, ↓reduceIte, hne]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrhs]
    have hfactor : ∀ u (hu_mem : u ∈ partOf r),
        eval α (blockToXorHom φ P (litPoly u (boxAssign u))) =
          if ((∀ x : ↥(xorBlockVars φ k r),
              β₀ x = u.1.2 ⟨x.1, (Finset.mem_filter.1 hu_mem).2 ▸ x.2⟩) ↔
            boxAssign u = true) then 1 else 0 := by
      intro u hu_mem
      have hu : u.1.1 = r := (Finset.mem_filter.1 hu_mem).2
      have hev_u : eval α (xorVertexInd φ u.1) =
          if ∀ x : ↥(xorBlockVars φ k r), β₀ x = u.1.2 ⟨x.1, hu ▸ x.2⟩ then 1 else 0 := by
        rw [xorVertexInd, eval_indicatorOn]
        congr 1; apply propext
        constructor
        · intro h x; exact h ⟨x.1, hu ▸ x.2⟩
        · intro h ⟨x, hx⟩; exact h ⟨x, hu ▸ hx⟩
      cases hb : boxAssign u with
      | true =>
        simp only [litPoly_true, blockToXorHom, liftHom_var, hev_u, iff_true]
      | false =>
        simp only [litPoly_false, map_sub, map_one, blockToXorHom, liftHom_var, hev_u,
          Bool.false_eq_true, iff_false]
        split_ifs <;> norm_num
    split_ifs with hall
    · refine Finset.prod_eq_one fun u hu_mem ↦ ?_
      have hu : u.1.1 = r := (Finset.mem_filter.1 hu_mem).2
      rw [hfactor u hu_mem]; simp only [hall u hu_mem hu, ↓reduceIte]
    · push Not at hall
      obtain ⟨u, hu_mem, hu, hbad⟩ := hall
      refine Finset.prod_eq_zero hu_mem ?_
      rw [hfactor u hu_mem]
      split_ifs with h'
      · rcases hbad with ⟨h1, h2⟩ | ⟨⟨x, hx⟩, h2⟩
        · exact False.elim (h2 (h'.1 h1))
        · exact False.elim (hx (h'.2 h2 x))
      · rfl
  have hprod_sum : ∀ (D' : Finset (Fin k))
      (F : (r : Fin k) → Finset (↥(xorBlockVars φ k r) → Bool)),
      ∃ boxes : List (Finset (Fin n) × (Fin n → Bool)),
        (∀ bx ∈ boxes, bx.1 ⊆ D'.biUnion (xorBlockVars φ k)) ∧
        (∏ r ∈ D', ∑ β ∈ F r, indicatorOn (xorBlockVars φ k r) β) =
          (boxes.map fun bx ↦ indicator bx.1 bx.2).sum := by
    intro D' F
    induction D' using Finset.induction_on with
    | empty =>
      exact ⟨[(∅, fun _ ↦ false)], by simp, by simp⟩
    | insert r s hr ih =>
      obtain ⟨boxes₂, hb₂, hsum₂⟩ := ih
      let boxes₁ : List (Finset (Fin n) × (Fin n → Bool)) :=
        (F r).toList.map fun β ↦
          (xorBlockVars φ k r, fun x ↦ if hx : x ∈ xorBlockVars φ k r then β ⟨x, hx⟩ else false)
      have hsum₁ : ∑ β ∈ F r, indicatorOn (xorBlockVars φ k r) β =
          (boxes₁.map fun bx ↦ indicator bx.1 bx.2).sum := by
        rw [← list_map_toList_sum (F r), List.map_map]
        congr 1
        refine List.map_congr_left fun β _ ↦ ?_
        simp only [Function.comp_apply, indicator_eq_indicatorOn]
        congr 1; funext ⟨x, hx⟩; simp [hx]
      let boxesC : List (Finset (Fin n) × (Fin n → Bool)) :=
        boxes₁.flatMap fun bx₁ ↦ boxes₂.flatMap fun bx₂ ↦
          if ∀ v ∈ bx₁.1, v ∈ bx₂.1 → bx₁.2 v = bx₂.2 v then
            [(bx₁.1 ∪ bx₂.1, fun v ↦ if v ∈ bx₁.1 then bx₁.2 v else bx₂.2 v)]
          else []
      refine ⟨boxesC, ?_, ?_⟩
      · intro bx hbx
        obtain ⟨bx₁, hbx₁, h1⟩ := List.mem_flatMap.1 hbx
        obtain ⟨bx₂, hbx₂, h2⟩ := List.mem_flatMap.1 h1
        split_ifs at h2 with hcompat
        · obtain rfl := List.mem_singleton.1 h2
          obtain ⟨β, _, hβ⟩ := List.mem_map.1 hbx₁
          have hbx1_eq : bx₁.1 = xorBlockVars φ k r := by rw [← hβ]
          rw [hbx1_eq, Finset.biUnion_insert]
          exact Finset.union_subset_union Finset.Subset.rfl (hb₂ bx₂ hbx₂)
        · simp at h2
      · rw [Finset.prod_insert hr, hsum₁, hsum₂, list_sum_mul, List.map_map, List.map_flatMap,
          list_sum_flatMap]
        congr 1
        refine List.map_congr_left fun bx₁ _ ↦ ?_
        simp only [Function.comp_apply]
        rw [list_mul_sum, List.map_map, List.map_flatMap, list_sum_flatMap]
        congr 1
        refine List.map_congr_left fun bx₂ _ ↦ ?_
        simp only [Function.comp_apply]
        by_cases hcompat : ∀ v ∈ bx₁.1, v ∈ bx₂.1 → bx₁.2 v = bx₂.2 v
        · rw [indicator_union_of_agree hcompat]
          split_ifs; simp
        · simp only [hcompat, ↓reduceIte, List.map_nil, List.sum_nil]
          push Not at hcompat
          obtain ⟨v, hv1, hv2, hne⟩ := hcompat
          exact indicator_mul_indicator_of_disagree hv1 hv2 hne
  obtain ⟨boxes, hbx_sub, hbx_eq⟩ := hprod_sum D (fun r ↦
    Finset.univ.filter fun β : ↥(xorBlockVars φ k r) → Bool ↦
      ∀ u ∈ partOf r, ∀ hu : u.1.1 = r,
        ((∀ x : ↥(xorBlockVars φ k r), β x = u.1.2 ⟨x.1, hu ▸ x.2⟩) ↔ boxAssign u = true))
  refine ⟨boxes, fun bx hbx ↦ ?_, ?_⟩
  · calc bx.1.card ≤ (D.biUnion (xorBlockVars φ k)).card := Finset.card_le_card (hbx_sub bx hbx)
      _ ≤ ∑ r ∈ D, (xorBlockVars φ k r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ D, (24 * n / k) := Finset.sum_le_sum fun r _ ↦ card_xorBlockVars_le φ hdiv r
      _ = D.card * (24 * n / k) := by simp
  · rw [hprod_blocks]
    exact (Finset.prod_congr rfl fun r _ ↦ hblock_factor r).trans hbx_eq

/-- Decomposition of `1 - δ_u - δ_v` for a non-edge `(u, v)` between distinct blocks into at most
one `φ.eqSet` equation term (of degree `≤ 3`) plus box-indicators of cardinality `≤ 24 * n / k`. -/
private theorem decomp_blockToXorHom_nonEdge (hdiv : k ∣ 8 * n) (hn : 1 ≤ n)
    {u v : XorGraphVertex φ k} (hpne : u.1 ≠ v.1) (hnot : ¬ (xorGraph φ k).Adj u v) :
    ∃ (eqs : List (MultilinPoly (Fin n) × MultilinPoly (Fin n)))
      (boxes : List (Finset (Fin n) × (Fin n → Bool))),
      (∀ t ∈ eqs, t.2 ∈ φ.eqSet ∧ degree (t.1 * t.2) ≤ 24 * n / k) ∧
      (∀ bx ∈ boxes, bx.1.card ≤ 24 * n / k) ∧
      1 - xorVertexInd φ u - xorVertexInd φ v =
        (eqs.map fun t ↦ t.1 * t.2).sum + (boxes.map fun bx ↦ indicator bx.1 bx.2).sum := by
  classical
  have hM3 : 3 ≤ 24 * n / k := by
    obtain ⟨q, hq⟩ := hdiv
    have hq1 : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · have h24 : 24 * n = k * (3 * q) := by linarith
      rw [h24, Nat.mul_div_cancel_left _ hkpos]
      omega
  have hne : u ≠ v := fun h ↦ hpne (congrArg Sigma.fst h)
  let Su := xorBlockVars φ k u.1
  let Sv := xorBlockVars φ k v.1
  let αu : Fin n → Bool := fun x ↦ if hx : x ∈ Su then u.2 ⟨x, hx⟩ else false
  let αv : Fin n → Bool := fun x ↦ if hx : x ∈ Sv then v.2 ⟨x, hx⟩ else false
  by_cases hcompat : xorVertexCompat u v
  · -- Compatible pair whose union violates some 3-XOR constraint `φ i`
    have hnv : ¬ xorVertexNoViol φ u v := fun h ↦ hnot ⟨hne, hcompat, h⟩
    rw [xorVertexNoViol_iff] at hnv
    push Not at hnv
    obtain ⟨i, hsub, hfalse⟩ := hnv
    let c := φ i
    let β := xorVertexUnion u v
    let f : MultilinPoly (Fin n) :=
      litPoly c.v₁ (β c.v₁) * litPoly c.v₂ (β c.v₂) * litPoly c.v₃ (β c.v₃)
    have hf_mem : f ∈ φ.eqSet := by
      refine ⟨i, List.mem_map.2 ⟨(β c.v₁, β c.v₂, β c.v₃), ?_, rfl⟩⟩
      rw [ThreeXorConstraint.mem_badTriples_iff]
      have hev : c.eval β = false := Bool.eq_false_iff.2 hfalse
      rw [ThreeXorConstraint.eval_eq_decide, decide_eq_false_iff_not] at hev
      cases h1 : xor (xor (β c.v₁) (β c.v₂)) (β c.v₃) <;> cases h2 : c.rhs <;> simp_all
    have hf_eq : f = indicator c.vars β := by
      dsimp only [f]
      rw [ThreeXorConstraint.vars_eq_triple, indicator_eq_prod,
        Finset.prod_insert (by simp [c.h₁₂, c.h₁₃]), Finset.prod_insert (by simp [c.h₂₃]),
        Finset.prod_singleton, mul_assoc]
    let A := c.vars ∩ Su
    let B := c.vars \ Su
    have hASu : A ⊆ Su := Finset.inter_subset_right
    have hBSv : B ⊆ Sv := fun x hx ↦ by
      have ⟨hxc, hxnu⟩ := Finset.mem_sdiff.1 hx
      exact (Finset.mem_union.1 (hsub hxc)).resolve_left hxnu
    have hAB_union : A ∪ B = c.vars := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hAB_disj : Disjoint A B := Finset.disjoint_left.2 fun x h1 h2 ↦
      (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    have hβu : ∀ x ∈ Su, β x = αu x := fun x hx ↦ by
      dsimp only [β, αu]; rw [xorVertexUnion_of_mem_left hx]; simp only [Su] at hx ⊢; simp [hx]
    have hβv : ∀ x ∈ Sv, β x = αv x := fun x hx ↦ by
      dsimp only [β, αv]; rw [xorVertexUnion_of_mem_right hcompat hx]
      simp only [Sv] at hx ⊢; simp [hx]
    let fu := indicator A β
    let fv := indicator B β
    let δu' := indicator (Su \ A) β
    let δv' := indicator (Sv \ B) β
    have hdu : xorVertexInd φ u = fu * δu' := by
      rw [xorVertexInd_eq_indicator]
      change indicator Su αu = fu * δu'
      rw [← Finset.union_sdiff_of_subset hASu]
      dsimp only [fu, δu']
      rw [indicator_eq_prod, indicator_eq_prod, indicator_eq_prod,
        Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [← hβu x (hASu hx)]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [← hβu x (Finset.sdiff_subset hx)]
    have hdv : xorVertexInd φ v = fv * δv' := by
      rw [xorVertexInd_eq_indicator]
      change indicator Sv αv = fv * δv'
      rw [← Finset.union_sdiff_of_subset hBSv]
      dsimp only [fv, δv']
      rw [indicator_eq_prod, indicator_eq_prod, indicator_eq_prod,
        Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [← hβv x (hBSv hx)]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [← hβv x (Finset.sdiff_subset hx)]
    have hf_fac : f = fu * fv := by
      rw [hf_eq, ← hAB_union]
      dsimp only [fu, fv]
      rw [indicator_eq_prod, indicator_eq_prod, indicator_eq_prod, Finset.prod_union hAB_disj]
    have hident : 1 - xorVertexInd φ u - xorVertexInd φ v =
        (-1) * f + (1 - fu) * (1 - fv) + fu * (1 - δu') + fv * (1 - δv') := by
      rw [hdu, hdv, hf_fac]; ring
    let GA := Finset.univ.filter fun γ : ↥A → Bool ↦ γ ≠ fun x ↦ β x.1
    let GB := Finset.univ.filter fun γ : ↥B → Bool ↦ γ ≠ fun x ↦ β x.1
    let GU := Finset.univ.filter fun γ : ↥(Su \ A) → Bool ↦ γ ≠ fun x ↦ β x.1
    let GV := Finset.univ.filter fun γ : ↥(Sv \ B) → Bool ↦ γ ≠ fun x ↦ β x.1
    let boxes1 : List (Finset (Fin n) × (Fin n → Bool)) :=
      GA.toList.flatMap fun γ₁ ↦ GB.toList.map fun γ₂ ↦
        (c.vars, fun x ↦ if hx : x ∈ A then γ₁ ⟨x, hx⟩
          else if hx' : x ∈ B then γ₂ ⟨x, hx'⟩ else false)
    let boxes2 : List (Finset (Fin n) × (Fin n → Bool)) :=
      GU.toList.map fun γ ↦
        (Su, fun x ↦ if hx : x ∈ A then β x else if hx' : x ∈ Su \ A then γ ⟨x, hx'⟩ else false)
    let boxes3 : List (Finset (Fin n) × (Fin n → Bool)) :=
      GV.toList.map fun γ ↦
        (Sv, fun x ↦ if hx : x ∈ B then β x else if hx' : x ∈ Sv \ B then γ ⟨x, hx'⟩ else false)
    have hboxes1 : (1 - fu) * (1 - fv) = (boxes1.map fun bx ↦ indicator bx.1 bx.2).sum := by
      rw [one_sub_indicator_eq_sum, one_sub_indicator_eq_sum, ← list_map_toList_sum GA,
        ← list_map_toList_sum GB, list_sum_mul, List.map_map, List.map_flatMap, list_sum_flatMap]
      congr 1
      refine List.map_congr_left fun γ₁ _ ↦ ?_
      simp only [Function.comp_apply]
      rw [list_mul_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun γ₂ _ ↦ ?_
      simp only [Function.comp_apply]
      have hγ₁ : indicatorOn A γ₁ =
          indicator A (fun x ↦ if hx : x ∈ A then γ₁ ⟨x, hx⟩ else false) := by
        rw [indicator_eq_indicatorOn]; congr 1; funext ⟨x, hx⟩; simp [hx]
      have hγ₂ : indicatorOn B γ₂ =
          indicator B (fun x ↦ if hx : x ∈ B then γ₂ ⟨x, hx⟩ else false) := by
        rw [indicator_eq_indicatorOn]; congr 1; funext ⟨x, hx⟩; simp [hx]
      rw [hγ₁, hγ₂, indicator_eq_prod, indicator_eq_prod, indicator_eq_prod]
      have hsplit : (∏ x ∈ c.vars, litPoly x (if hx : x ∈ A then γ₁ ⟨x, hx⟩
            else if hx' : x ∈ B then γ₂ ⟨x, hx'⟩ else false)) =
          (∏ x ∈ A, litPoly x (if hx : x ∈ A then γ₁ ⟨x, hx⟩
            else if hx' : x ∈ B then γ₂ ⟨x, hx'⟩ else false)) *
          (∏ x ∈ B, litPoly x (if hx : x ∈ A then γ₁ ⟨x, hx⟩
            else if hx' : x ∈ B then γ₂ ⟨x, hx'⟩ else false)) := by
        rw [← Finset.prod_union hAB_disj]
        exact Finset.prod_congr hAB_union.symm fun _ _ ↦ rfl
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        simp [hx]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxA : x ∉ A := Finset.disjoint_right.1 hAB_disj hx
        simp [hxA, hx]
    have hboxes2 : fu * (1 - δu') = (boxes2.map fun bx ↦ indicator bx.1 bx.2).sum := by
      rw [one_sub_indicator_eq_sum, ← list_map_toList_sum GU, list_mul_sum, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun γ _ ↦ ?_
      simp only [Function.comp_apply]
      dsimp only [fu]
      have hγ : indicatorOn (Su \ A) γ =
          indicator (Su \ A) (fun x ↦ if hx : x ∈ Su \ A then γ ⟨x, hx⟩ else false) := by
        rw [indicator_eq_indicatorOn]; congr 1; funext ⟨x, hx⟩; simp [hx]
      rw [hγ, indicator_eq_prod, indicator_eq_prod, indicator_eq_prod]
      have hsplit : (∏ x ∈ Su, litPoly x (if hx : x ∈ A then β x
            else if hx' : x ∈ Su \ A then γ ⟨x, hx'⟩ else false)) =
          (∏ x ∈ A, litPoly x (if hx : x ∈ A then β x
            else if hx' : x ∈ Su \ A then γ ⟨x, hx'⟩ else false)) *
          (∏ x ∈ Su \ A, litPoly x (if hx : x ∈ A then β x
            else if hx' : x ∈ Su \ A then γ ⟨x, hx'⟩ else false)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff]
        exact Finset.prod_congr (Finset.union_sdiff_of_subset hASu).symm fun _ _ ↦ rfl
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        simp [hx]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxA : x ∉ A := (Finset.mem_sdiff.1 hx).2
        simp [hxA, hx]
    have hboxes3 : fv * (1 - δv') = (boxes3.map fun bx ↦ indicator bx.1 bx.2).sum := by
      rw [one_sub_indicator_eq_sum, ← list_map_toList_sum GV, list_mul_sum, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun γ _ ↦ ?_
      simp only [Function.comp_apply]
      dsimp only [fv]
      have hγ : indicatorOn (Sv \ B) γ =
          indicator (Sv \ B) (fun x ↦ if hx : x ∈ Sv \ B then γ ⟨x, hx⟩ else false) := by
        rw [indicator_eq_indicatorOn]; congr 1; funext ⟨x, hx⟩; simp [hx]
      rw [hγ, indicator_eq_prod, indicator_eq_prod, indicator_eq_prod]
      have hsplit : (∏ x ∈ Sv, litPoly x (if hx : x ∈ B then β x
            else if hx' : x ∈ Sv \ B then γ ⟨x, hx'⟩ else false)) =
          (∏ x ∈ B, litPoly x (if hx : x ∈ B then β x
            else if hx' : x ∈ Sv \ B then γ ⟨x, hx'⟩ else false)) *
          (∏ x ∈ Sv \ B, litPoly x (if hx : x ∈ B then β x
            else if hx' : x ∈ Sv \ B then γ ⟨x, hx'⟩ else false)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff]
        exact Finset.prod_congr (Finset.union_sdiff_of_subset hBSv).symm fun _ _ ↦ rfl
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        simp [hx]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        simp [hxB, hx]
    refine ⟨[(-1, f)], boxes1 ++ boxes2 ++ boxes3, ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht; subst ht
      refine ⟨hf_mem, ?_⟩
      rw [neg_one_mul, degree_neg, hf_eq]
      exact (degree_indicator_le c.vars β).trans (by rw [c.card_vars]; exact hM3)
    · intro bx hbx
      simp only [List.mem_append] at hbx
      rcases hbx with (h1 | h2) | h3
      · obtain ⟨_, _, h1'⟩ := List.mem_flatMap.1 h1
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1'
        rw [c.card_vars]; exact hM3
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2
        exact card_xorBlockVars_le φ hdiv u.1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h3
        exact card_xorBlockVars_le φ hdiv v.1
    · rw [hident, hboxes1, hboxes2, hboxes3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_append, List.sum_append]
      abel
  · -- Incompatible pair: disagree on some shared variable `x ∈ Su ∩ Sv`
    rw [xorVertexCompat_iff] at hcompat
    push Not at hcompat
    obtain ⟨x, hxu, hxv, hne_val⟩ := hcompat
    let b := u.2 ⟨x, hxu⟩
    have hvb : v.2 ⟨x, hxv⟩ = !b := by
      cases h1 : u.2 ⟨x, hxu⟩ <;> cases h2 : v.2 ⟨x, hxv⟩ <;> simp_all [b]
    let δu' := indicator (Su.erase x) αu
    let δv' := indicator (Sv.erase x) αv
    have hident : 1 - xorVertexInd φ u - xorVertexInd φ v =
        litPoly x b * (1 - δu') + litPoly x (!b) * (1 - δv') := by
      have hu_fac : xorVertexInd φ u = litPoly x b * δu' := by
        rw [xorVertexInd_eq_indicator]
        change indicator Su αu = litPoly x b * indicator (Su.erase x) αu
        rw [indicator_eq_prod, indicator_eq_prod, ← Finset.mul_prod_erase Su _ hxu]
        have hxα : αu x = b := by dsimp only [αu, b]; simp only [Su]; simp [hxu]
        rw [hxα]
      have hv_fac : xorVertexInd φ v = litPoly x (!b) * δv' := by
        rw [xorVertexInd_eq_indicator]
        change indicator Sv αv = litPoly x (!b) * indicator (Sv.erase x) αv
        rw [indicator_eq_prod, indicator_eq_prod, ← Finset.mul_prod_erase Sv _ hxv]
        have hxα : αv x = !b := by dsimp only [αv]; simp only [Sv]; simp [hxv, hvb]
        rw [hxα]
      have hsum1 : litPoly x b + litPoly x (!b) = 1 := by
        cases b
        · exact litPoly_add_neg x
        · exact (add_comm _ _).trans (litPoly_add_neg x)
      rw [hu_fac, hv_fac]
      calc 1 - litPoly x b * δu' - litPoly x (!b) * δv'
          = (litPoly x b + litPoly x (!b)) - litPoly x b * δu' - litPoly x (!b) * δv' := by
              rw [hsum1]
        _ = litPoly x b * (1 - δu') + litPoly x (!b) * (1 - δv') := by ring
    let GU := Finset.univ.filter fun γ : ↥(Su.erase x) → Bool ↦ γ ≠ fun y ↦ αu y.1
    let GV := Finset.univ.filter fun γ : ↥(Sv.erase x) → Bool ↦ γ ≠ fun y ↦ αv y.1
    let boxes1 : List (Finset (Fin n) × (Fin n → Bool)) :=
      GU.toList.map fun γ ↦
        (Su, fun y ↦ if y = x then b else if hy : y ∈ Su.erase x then γ ⟨y, hy⟩ else false)
    let boxes2 : List (Finset (Fin n) × (Fin n → Bool)) :=
      GV.toList.map fun γ ↦
        (Sv, fun y ↦ if y = x then !b else if hy : y ∈ Sv.erase x then γ ⟨y, hy⟩ else false)
    have hboxes1 : litPoly x b * (1 - δu') = (boxes1.map fun bx ↦ indicator bx.1 bx.2).sum := by
      rw [one_sub_indicator_eq_sum, ← list_map_toList_sum GU, list_mul_sum, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun γ _ ↦ ?_
      simp only [Function.comp_apply]
      have hγ : indicatorOn (Su.erase x) γ =
          indicator (Su.erase x) (fun y ↦ if hy : y ∈ Su.erase x then γ ⟨y, hy⟩ else false) := by
        rw [indicator_eq_indicatorOn]; congr 1; funext ⟨y, hy⟩; simp [hy]
      rw [hγ, indicator_eq_prod, indicator_eq_prod, ← Finset.mul_prod_erase Su _ hxu]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun y hy ↦ ?_
        have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
        simp [hyx, hy]
    have hboxes2 : litPoly x (!b) * (1 - δv') =
        (boxes2.map fun bx ↦ indicator bx.1 bx.2).sum := by
      rw [one_sub_indicator_eq_sum, ← list_map_toList_sum GV, list_mul_sum, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun γ _ ↦ ?_
      simp only [Function.comp_apply]
      have hγ : indicatorOn (Sv.erase x) γ =
          indicator (Sv.erase x) (fun y ↦ if hy : y ∈ Sv.erase x then γ ⟨y, hy⟩ else false) := by
        rw [indicator_eq_indicatorOn]; congr 1; funext ⟨y, hy⟩; simp [hy]
      rw [hγ, indicator_eq_prod, indicator_eq_prod, ← Finset.mul_prod_erase Sv _ hxv]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun y hy ↦ ?_
        have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
        simp [hyx, hy]
    refine ⟨[], boxes1 ++ boxes2, by simp, ?_, ?_⟩
    · intro bx hbx
      rcases List.mem_append.1 hbx with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
        exact card_xorBlockVars_le φ hdiv u.1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2
        exact card_xorBlockVars_le φ hdiv v.1
    · rw [hident, hboxes1, hboxes2]
      simp [List.map_append, List.sum_append]

/-- Shared degree-translation core for summands of `Block(k, G_φ)` under `blockToXorHom`. -/
private theorem blockToXor_summand (P : XorGraphVertex φ k → Prop)
    (hdiv : k ∣ 8 * n) (hn : 1 ≤ n) (d : ℕ)
    (s : SosSummand { u : XorGraphVertex φ k // P u }) (hw : 0 ≤ s.weight)
    (hineq : ∀ h, s.ineq = some h →
      h ∈ blockIneqs (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1)
        ((xorGraph φ k).comap Subtype.val))
    (hsd : s.domDegree (blockDom (fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1)) ≤ d) :
    ∃ r : SosDerivation φ.eqSet ∅ (blockToXorHom φ P s.toPoly),
      r.degree ≤ d * (24 * n / k) := by
  let partP : { u : XorGraphVertex φ k // P u } → Fin k := fun u ↦ u.1.1
  let M : ℕ := 24 * n / k
  let q' : MultilinPoly (Fin n) := blockToXorHom φ P s.q
  have hq'_deg : degree q' ≤ domDegree (blockDom partP) s.q * M :=
    degree_blockToXorHom_le φ P hdiv s.q
  obtain ⟨boxesB, hbxB_card, hbxB_eq⟩ :=
    decomp_blockToXorHom_indicator φ P hdiv s.boxDom s.boxAssign
  cases hopt : s.ineq with
  | none =>
    have hto : blockToXorHom φ P s.toPoly =
        (boxesB.map fun bx ↦ s.weight • (q' ^ 2 * indicator bx.1 bx.2)).sum := by
      rw [SosSummand.toPoly_none hopt, map_smul, map_mul, map_pow,
        hbxB_eq, list_mul_sum, list_smul_sum, List.map_map, List.map_map]
      rfl
    rw [hto]
    refine SosDerivation.exists_list_sum_degree boxesB _ (d * M) fun bx hbx ↦ ?_
    let sw : SosSummand (Fin n) := ⟨s.weight, q', bx.1, bx.2, none⟩
    have hsw_to : sw.toPoly = s.weight • (q' ^ 2 * indicator bx.1 bx.2) := by
      simp [sw]
    have hsw_deg : sw.degree ≤ d * M := by
      rw [SosSummand.degree_none (by simp [sw])]
      have hb := hbxB_card bx hbx
      rw [SosSummand.domDegree_none _ hopt] at hsd
      dsimp only [partP, M, sw] at hq'_deg ⊢
      calc 2 * degree q' + bx.1.card
          ≤ 2 * (domDegree (blockDom fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1) s.q *
                (24 * n / k)) +
              (domIndices (blockDom fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1)
                s.boxDom).card * (24 * n / k) := by omega
        _ = (2 * domDegree (blockDom fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1) s.q +
              (domIndices (blockDom fun u : { u : XorGraphVertex φ k // P u } ↦ u.1.1)
                s.boxDom).card) * (24 * n / k) := by ring
        _ ≤ d * (24 * n / k) := Nat.mul_le_mul_right _ (by omega)
    refine ⟨(SosDerivation.ofSummand sw hw (by simp [sw])).cast hsw_to, ?_⟩
    rw [SosDerivation.degree_cast]
    exact SosDerivation.degree_ofSummand_le sw hw (by simp [sw]) hsw_deg
  | some h =>
    obtain ⟨u, v, hpne, hnot, rfl⟩ := hineq h hopt
    have hunev : u ≠ v := fun heq ↦ hpne (by subst heq; rfl)
    have h1_le_dh : 1 ≤ domDegree (blockDom partP) (1 - var u - var v) := by
      have hmem : (⟨{u}⟩ : UnionMonoid { u : XorGraphVertex φ k // P u }) ∈
          (1 - var u - var v : MultilinPoly _).coeff.support := by
        rw [Finsupp.mem_support_iff]
        change (1 : MultilinPoly _).coeff ⟨{u}⟩ - (var u).coeff ⟨{u}⟩ - (var v).coeff ⟨{u}⟩ ≠ 0
        rw [one_eq_monomial, var_eq_monomial, var_eq_monomial, coeff_monomial, coeff_monomial,
          coeff_monomial]
        have hvu : ({v} : Finset _) ≠ {u} := fun heq ↦ hunev (Finset.singleton_injective heq).symm
        simp [hvu]
      have hcard : 1 ≤ (domIndices (blockDom partP) {u}).card := by
        rw [domIndices_singleton]; simp [blockDom_eq_some]
      exact hcard.trans (le_domDegree_of_mem_support (blockDom partP) hmem)
    have hsd' : 2 * domDegree (blockDom partP) s.q +
        (domIndices (blockDom partP) s.boxDom).card + 1 ≤ d := by
      rw [SosSummand.domDegree_some _ hopt] at hsd
      dsimp only [partP] at h1_le_dh ⊢
      omega
    obtain ⟨eqsH, boxesH, heqH, hbxH, hh_eq⟩ :=
      decomp_blockToXorHom_nonEdge φ hdiv hn hpne hnot
    have hΦh : blockToXorHom φ P (1 - var u - var v) =
        1 - xorVertexInd φ u.1 - xorVertexInd φ v.1 := by
      simp [blockToXorHom]
    have hto : blockToXorHom φ P s.toPoly =
        ((boxesB.flatMap fun bx ↦ eqsH.map fun t ↦ (bx, t)).map
          fun p ↦ (s.weight • (q' ^ 2 * indicator p.1.1 p.1.2 * p.2.1)) * p.2.2).sum +
        ((boxesB.flatMap fun bx ↦ boxesH.map fun bx' ↦ (bx, bx')).map
          fun p ↦ s.weight • (q' ^ 2 *
            (indicator p.1.1 p.1.2 * indicator p.2.1 p.2.2))).sum := by
      rw [SosSummand.toPoly_some hopt, map_smul, map_mul, map_mul, map_pow,
        hbxB_eq, hΦh, hh_eq, mul_add, smul_add]
      congr 1
      · rw [mul_assoc, list_sum_mul, list_mul_sum, list_smul_sum, List.map_map, List.map_map,
          List.map_map, List.map_flatMap, list_sum_flatMap]
        congr 1
        refine List.map_congr_left fun bx _ ↦ ?_
        simp only [Function.comp_apply]
        rw [list_mul_sum, list_mul_sum, list_smul_sum, List.map_map, List.map_map, List.map_map,
          List.map_map]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, smul_mul_assoc]; congr 1; ring
      · rw [mul_assoc, list_sum_mul, list_mul_sum, list_smul_sum, List.map_map, List.map_map,
          List.map_map, List.map_flatMap, list_sum_flatMap]
        congr 1
        refine List.map_congr_left fun bx _ ↦ ?_
        simp only [Function.comp_apply]
        rw [list_mul_sum, list_mul_sum, list_smul_sum, List.map_map, List.map_map, List.map_map,
          List.map_map]
        rfl
    rw [hto]
    have hq2_deg : degree (q' ^ 2) ≤ 2 * domDegree (blockDom partP) s.q * M := by
      rw [sq]
      exact (degree_mul_le _ _).trans (by nlinarith)
    obtain ⟨r1, hr1⟩ := SosDerivation.exists_list_sum_degree (E := φ.eqSet) (I := ∅)
      (boxesB.flatMap fun bx ↦ eqsH.map fun t ↦ (bx, t))
      (fun p ↦ (s.weight • (q' ^ 2 * indicator p.1.1 p.1.2 * p.2.1)) * p.2.2) (d * M)
      fun p hp ↦ by
        obtain ⟨bx, hbx, hp'⟩ := List.mem_flatMap.1 hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp'
        refine ⟨SosDerivation.ofEqTerm _ t.2 (heqH t ht).1,
          SosDerivation.degree_ofEqTerm_le _ t.2 (heqH t ht).1 ?_⟩
        have heq : (s.weight • (q' ^ 2 * indicator bx.1 bx.2 * t.1)) * t.2 =
            s.weight • (q' ^ 2 * indicator bx.1 bx.2 * (t.1 * t.2)) := by
          rw [smul_mul_assoc]; congr 1; ring
        rw [heq]
        refine (degree_smul_le _ _).trans ((degree_mul_le _ _).trans ?_)
        refine ((Nat.add_le_add ((degree_mul_le _ _).trans (Nat.add_le_add hq2_deg
          ((degree_indicator_le bx.1 bx.2).trans (hbxB_card bx hbx)))) (heqH t ht).2)).trans ?_
        have hmul : (2 * domDegree (blockDom partP) s.q +
            (domIndices (blockDom partP) s.boxDom).card + 1) * M ≤ d * M :=
          Nat.mul_le_mul_right M hsd'
        dsimp only [partP, M] at hq2_deg hmul ⊢
        nlinarith
    obtain ⟨r2, hr2⟩ := SosDerivation.exists_list_sum_degree (E := φ.eqSet) (I := ∅)
      (boxesB.flatMap fun bx ↦ boxesH.map fun bx' ↦ (bx, bx'))
      (fun p ↦ s.weight • (q' ^ 2 * (indicator p.1.1 p.1.2 * indicator p.2.1 p.2.2))) (d * M)
      fun p hp ↦ by
        obtain ⟨bx, hbx, hp'⟩ := List.mem_flatMap.1 hp
        obtain ⟨bx', hbx', rfl⟩ := List.mem_map.1 hp'
        by_cases hcompat : ∀ x ∈ bx.1, x ∈ bx'.1 → bx.2 x = bx'.2 x
        · let sw : SosSummand (Fin n) :=
            ⟨s.weight, q', bx.1 ∪ bx'.1, fun x ↦ if x ∈ bx.1 then bx.2 x else bx'.2 x, none⟩
          have hsw_to : sw.toPoly =
              s.weight • (q' ^ 2 * (indicator bx.1 bx.2 * indicator bx'.1 bx'.2)) := by
            simp [sw, indicator_union_of_agree hcompat]
          have hsw_deg : sw.degree ≤ d * M := by
            rw [SosSummand.degree_none (by simp [sw])]
            have h1 := Finset.card_union_le bx.1 bx'.1
            have h2 := hbxB_card bx hbx
            have h3 := hbxH bx' hbx'
            have hmul : (2 * domDegree (blockDom partP) s.q +
                (domIndices (blockDom partP) s.boxDom).card + 1) * M ≤ d * M :=
              Nat.mul_le_mul_right M hsd'
            dsimp only [partP, M, sw] at hq'_deg hmul ⊢
            nlinarith
          refine ⟨(SosDerivation.ofSummand sw hw (by simp [sw])).cast hsw_to, ?_⟩
          rw [SosDerivation.degree_cast]
          exact SosDerivation.degree_ofSummand_le sw hw (by simp [sw]) hsw_deg
        · push Not at hcompat
          obtain ⟨x, hx1, hx2, hne⟩ := hcompat
          have h0 : s.weight • (q' ^ 2 * (indicator bx.1 bx.2 * indicator bx'.1 bx'.2)) = 0 := by
            rw [indicator_mul_indicator_of_disagree hx1 hx2 hne, mul_zero, smul_zero]
          rw [h0]
          exact ⟨SosDerivation.zero _ _, by rw [SosDerivation.degree_zero]; exact Nat.zero_le _⟩
    exact ⟨r1.add r2, SosDerivation.degree_add_le r1 r2 hr1 hr2⟩

end BlockToXor

/-- **Lemma 3.8 (`lmm:reduction`, exact bound on literal `xorGraph`)**: If `Block(k, G_φ)` on the
unfiltered 3-XOR graph `xorGraph φ k` has an SOS refutation of domain-degree `≤ d`, then `φ` has
an SOS refutation of degree `≤ 24 * d * n / k`. -/
theorem block_to_xor_degree {n k : ℕ} (φ : ThreeXorFormula n (8 * n))
    (hdiv : k ∣ 8 * n) (hn : 1 ≤ n) (d : ℕ)
    (h : SosRefutableInDomDegree (blockDom (Sigma.fst : XorGraphVertex φ k → Fin k))
      (blockEqs (Sigma.fst : XorGraphVertex φ k → Fin k))
      (blockIneqs (Sigma.fst : XorGraphVertex φ k → Fin k) (xorGraph φ k)) d) :
    SosRefutableInDegree φ.eqSet ∅ (24 * d * n / k) := by
  let e : XorGraphVertex φ k ≃ { u : XorGraphVertex φ k // True } :=
    { toFun := fun u ↦ ⟨u, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hr' : SosRefutableInDomDegree
      (blockDom (fun u : { u : XorGraphVertex φ k // True } ↦ u.1.1))
      (blockEqs (fun u : { u : XorGraphVertex φ k // True } ↦ u.1.1))
      (blockIneqs (fun u : { u : XorGraphVertex φ k // True } ↦ u.1.1)
        ((xorGraph φ k).comap Subtype.val)) d := by
    refine SosDerivation.relabel_equiv_domDegree e _ _ (fun _ ↦ rfl) ?_ ?_ h
    · rintro f ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [blockEqPoly_eq_sub, blockEqPoly_eq_sub, map_sub, map_one, map_sum]
      congr 1
      symm
      refine Finset.sum_nbij e ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩
      · exact fun a _ b _ hab ↦ e.injective hab
      · intro w hw
        exact ⟨w.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩, rfl⟩
      · intro u _; simp
    · rintro f ⟨u, v, hpne, hnot, rfl⟩
      exact ⟨e u, e v, hpne, hnot, by simp⟩
  obtain ⟨r, hr_deg⟩ := hr'
  rw [SosDerivation.domDegree_le_iff] at hr_deg
  have hM_eq : d * (24 * n / k) = 24 * d * n / k := by
    obtain ⟨q, hq⟩ := hdiv
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have h24 : 24 * n = k * (3 * q) := by linarith
      have h24d : 24 * d * n = k * (d * (3 * q)) := by nlinarith
      rw [h24, h24d, Nat.mul_div_cancel_left _ hkpos, Nat.mul_div_cancel_left _ hkpos]
  rw [← hM_eq]
  have hΦeq : ((r.eqTerms.map fun t ↦ blockToXorHom φ (fun _ ↦ True) (t.1 * t.2)).sum +
      (r.summands.map fun s ↦ blockToXorHom φ (fun _ ↦ True) s.toPoly).sum) = -1 := by
    have h1 := congrArg (blockToXorHom φ (fun _ ↦ True)) r.eq
    rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg, map_one] at h1
    exact h1
  have heq0 : (r.eqTerms.map fun t ↦ blockToXorHom φ (fun _ ↦ True) (t.1 * t.2)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r₀, hr₀⟩ := r.eqTerm_mem t ht
    rw [map_mul, ← hr₀]
    have hE0 : blockToXorHom φ (fun _ ↦ True) (blockEqPoly (fun u ↦ u.1.1) r₀) = 0 := by
      rw [blockEqPoly_eq_sub, map_sub, map_one, map_sum]
      have hsum1 : ∑ v ∈ Finset.univ.filter (fun v : { u : XorGraphVertex φ k // True } ↦
            v.1.1 = r₀), blockToXorHom φ (fun _ ↦ True) (var v) = 1 := by
        rw [← sum_indicatorOn_eq_one (xorBlockVars φ k r₀)]
        refine Finset.sum_bij (fun v hv ↦ (Finset.mem_filter.1 hv).2 ▸ v.1.2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' : a.1.1 = r₀ := (Finset.mem_filter.1 ha).2
          have hb' : b.1.1 = r₀ := (Finset.mem_filter.1 hb).2
          rcases a with ⟨⟨ra, fa⟩, _⟩
          rcases b with ⟨⟨rb, fb⟩, _⟩
          dsimp at ha' hb'; subst ha'; subst hb'
          have hfg : fa = fb := hab
          subst hfg; rfl
        · intro β _
          exact ⟨⟨⟨r₀, β⟩, trivial⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro a ha
          have ha' : a.1.1 = r₀ := (Finset.mem_filter.1 ha).2
          rcases a with ⟨⟨ra, fa⟩, _⟩
          dsimp at ha'; subst ha'
          simp [blockToXorHom, xorVertexInd]
      rw [hsum1, sub_self]
    rw [hE0, mul_zero]
  rw [heq0, zero_add] at hΦeq
  rw [sosRefutableInDegree_iff]
  change ∃ r' : SosDerivation φ.eqSet ∅ (-1), r'.degree ≤ d * (24 * n / k)
  rw [← hΦeq]
  exact SosDerivation.exists_list_sum_degree r.summands
    (fun s ↦ blockToXorHom φ (fun _ ↦ True) s.toPoly) (d * (24 * n / k)) fun s hs ↦
      blockToXor_summand φ (fun _ ↦ True) hdiv hn d s (r.weight_nonneg s hs)
        (r.ineq_mem s hs) (hr_deg.2 s hs)

/-- **Lemma 3.8 (`lmm:reduction`, filtered `xorGraphFiltered` version)**: If
`Block(k, xorGraphFiltered φ k)` has an SOS refutation of domain-degree `≤ d`, then `φ` has an
SOS refutation of degree `≤ 24 * (d + 1) * n / k`. -/
theorem block_to_xor_degree_filtered {n k : ℕ} (φ : ThreeXorFormula n (8 * n))
    (hdiv : k ∣ 8 * n) (hn : 1 ≤ n) (d : ℕ)
    (h : SosRefutableInDomDegree
      (blockDom (fun u : XorGraphFilteredVertex φ k ↦ u.1.1))
      (blockEqs (fun u : XorGraphFilteredVertex φ k ↦ u.1.1))
      (blockIneqs (fun u : XorGraphFilteredVertex φ k ↦ u.1.1) (xorGraphFiltered φ k)) d) :
    SosRefutableInDegree φ.eqSet ∅ (24 * (d + 1) * n / k) := by
  classical
  obtain ⟨r, hr_deg⟩ := h
  rw [SosDerivation.domDegree_le_iff] at hr_deg
  let M : ℕ := 24 * n / k
  have hM_eq : (d + 1) * M = 24 * (d + 1) * n / k := by
    obtain ⟨q, hq⟩ := hdiv
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [M]
    · have h24 : 24 * n = k * (3 * q) := by linarith
      have h24d : 24 * (d + 1) * n = k * ((d + 1) * (3 * q)) := by nlinarith
      dsimp only [M]
      rw [h24, h24d, Nat.mul_div_cancel_left _ hkpos, Nat.mul_div_cancel_left _ hkpos]
  rw [← hM_eq]
  have hΦeq : ((r.eqTerms.map fun t ↦ blockToXorHom φ (xorVertexValid φ) (t.1 * t.2)).sum +
      (r.summands.map fun s ↦ blockToXorHom φ (xorVertexValid φ) s.toPoly).sum) = -1 := by
    have h1 := congrArg (blockToXorHom φ (xorVertexValid φ)) r.eq
    rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg, map_one] at h1
    exact h1
  rw [sosRefutableInDegree_iff]
  change ∃ r' : SosDerivation φ.eqSet ∅ (-1), r'.degree ≤ (d + 1) * M
  rw [← hΦeq]
  obtain ⟨rEq, hrEq⟩ := SosDerivation.exists_list_sum_degree (E := φ.eqSet) (I := ∅) r.eqTerms
    (fun t ↦ blockToXorHom φ (xorVertexValid φ) (t.1 * t.2)) ((d + 1) * M) fun t ht ↦ by
      obtain ⟨r₀, hr₀⟩ := r.eqTerm_mem t ht
      let H : MultilinPoly (Fin n) := blockToXorHom φ (xorVertexValid φ) (t.1 * t.2)
      have hH_deg : degree H ≤ d * M :=
        (degree_blockToXorHom_le φ (xorVertexValid φ) hdiv (t.1 * t.2)).trans
          (Nat.mul_le_mul_right M (hr_deg.1 t ht))
      let Invalid : Finset (↥(xorBlockVars φ k r₀) → Bool) :=
        Finset.univ.filter fun β ↦ ¬ xorVertexValid φ ⟨r₀, β⟩
      have hH_split : H = ∑ β ∈ Invalid, H * indicatorOn (xorBlockVars φ k r₀) β := by
        refine ext_eval fun α ↦ ?_
        rw [map_sum]
        simp_rw [map_mul]
        rw [← Finset.mul_sum]
        have hE_eval : eval α (blockToXorHom φ (xorVertexValid φ)
            (blockEqPoly (fun u : XorGraphFilteredVertex φ k ↦ u.1.1) r₀)) =
            if xorVertexValid φ ⟨r₀, fun x ↦ α x.1⟩ then 0 else -1 := by
          rw [blockEqPoly_eq_sub, map_sub, map_one, map_sum, map_sub, map_one, map_sum]
          have hsum_val : ∑ v ∈ Finset.univ.filter (fun v : XorGraphFilteredVertex φ k ↦
              v.1.1 = r₀), eval α (blockToXorHom φ (xorVertexValid φ) (var v)) =
              if xorVertexValid φ ⟨r₀, fun x ↦ α x.1⟩ then 1 else 0 := by
            by_cases hval : xorVertexValid φ ⟨r₀, fun x ↦ α x.1⟩
            · simp only [hval, ↓reduceIte]
              let v₀ : XorGraphFilteredVertex φ k := ⟨⟨r₀, fun x ↦ α x.1⟩, hval⟩
              rw [Finset.sum_eq_single v₀]
              · simp [v₀, blockToXorHom, xorVertexInd, eval_indicatorOn]
              · intro v hv hne
                have hvr : v.1.1 = r₀ := (Finset.mem_filter.1 hv).2
                rcases v with ⟨⟨rv, fv⟩, hvv⟩
                dsimp at hvr; subst rv
                have hfne : fv ≠ fun x ↦ α x.1 := fun h ↦
                  hne (Subtype.ext (by simp [v₀, h]))
                have hex : ∃ x : ↥(xorBlockVars φ k r₀), α x.1 ≠ fv x := by
                  by_contra hall; push Not at hall
                  exact hfne (funext fun x ↦ (hall x).symm)
                obtain ⟨x, hx⟩ := hex
                have hnot : ¬ ∀ y : ↥(xorBlockVars φ k r₀), α y.1 = fv y := fun h ↦ hx (h x)
                rw [blockToXorHom, liftHom_var, xorVertexInd, eval_indicatorOn]
                simp only [hnot, ↓reduceIte]
              · intro hnot
                exfalso; apply hnot
                simp [v₀]
            · simp only [hval, ↓reduceIte]
              refine Finset.sum_eq_zero fun v hv ↦ ?_
              have hvr : v.1.1 = r₀ := (Finset.mem_filter.1 hv).2
              rcases v with ⟨⟨rv, fv⟩, hvv⟩
              dsimp at hvr; subst rv
              have hnot : ¬ ∀ y : ↥(xorBlockVars φ k r₀), α y.1 = fv y := by
                intro hall
                have heq : fv = fun y ↦ α y.1 := funext fun y ↦ (hall y).symm
                rw [heq] at hvv
                exact hval hvv
              rw [blockToXorHom, liftHom_var, xorVertexInd, eval_indicatorOn]
              simp only [hnot, ↓reduceIte]
          rw [hsum_val]
          split_ifs <;> norm_num
        have hsum_inv : ∑ β ∈ Invalid, eval α (indicatorOn (xorBlockVars φ k r₀) β) =
            if xorVertexValid φ ⟨r₀, fun x ↦ α x.1⟩ then 0 else 1 := by
          have hterm : ∀ β : ↥(xorBlockVars φ k r₀) → Bool,
              eval α (indicatorOn (xorBlockVars φ k r₀) β) =
                if β = fun x ↦ α x.1 then 1 else 0 := fun β ↦ by
            rw [eval_indicatorOn]
            by_cases h : β = fun x ↦ α x.1
            · subst h; simp
            · have hne : ¬ ∀ x : ↥(xorBlockVars φ k r₀), α x.1 = β x := fun hall ↦
                h (funext fun x ↦ (hall x).symm)
              simp only [h, ↓reduceIte, hne]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp only [Invalid, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hsum_inv]
        by_cases hval : xorVertexValid φ ⟨r₀, fun x ↦ α x.1⟩
        · have hH0 : eval α H = 0 := by
            dsimp only [H]
            rw [← hr₀, map_mul, map_mul, hE_eval]
            simp only [hval, ↓reduceIte, mul_zero]
          simp [hval, hH0]
        · simp [hval]
      change ∃ r' : SosDerivation φ.eqSet ∅ H, r'.degree ≤ (d + 1) * M
      rw [hH_split]
      refine SosDerivation.exists_finset_sum_degree Invalid _ ((d + 1) * M) fun β hβ ↦ ?_
      have hinv : ¬ xorVertexValid φ ⟨r₀, β⟩ := (Finset.mem_filter.1 hβ).2
      obtain ⟨g, f, hf_mem, hfac, hgf_deg⟩ :=
        invalid_xorVertexInd_eq_mul_eqSet φ hdiv ⟨r₀, β⟩ hinv
      have hmul_eq : H * indicatorOn (xorBlockVars φ k r₀) β = (H * g) * f := by
        change H * xorVertexInd φ ⟨r₀, β⟩ = (H * g) * f
        rw [hfac, mul_assoc]
      rw [hmul_eq]
      refine ⟨SosDerivation.ofEqTerm (H * g) f hf_mem,
        SosDerivation.degree_ofEqTerm_le (H * g) f hf_mem ?_⟩
      rw [mul_assoc]
      exact (degree_mul_le H (g * f)).trans (by dsimp only [M] at hH_deg ⊢; nlinarith)
  obtain ⟨rSum, hrSum⟩ := SosDerivation.exists_list_sum_degree (E := φ.eqSet) (I := ∅) r.summands
    (fun s ↦ blockToXorHom φ (xorVertexValid φ) s.toPoly) ((d + 1) * M) fun s hs ↦ by
      obtain ⟨r', hr'⟩ := blockToXor_summand φ (xorVertexValid φ) hdiv hn d s
        (r.weight_nonneg s hs) (r.ineq_mem s hs) (hr_deg.2 s hs)
      exact ⟨r', hr'.trans (Nat.mul_le_mul_right M (Nat.le_succ d))⟩
  exact ⟨rEq.add rSum, SosDerivation.degree_add_le rEq rSum hrEq hrSum⟩

/-! ### Theorem 3.9: Clique SOS Domain-Degree Lower Bound -/

/-- **Theorem 3.9 (`thm:degreelowerbound`)**: There exist universal constants `N₀ ≥ 1`, `C_ne ≥ 1`,
and `α₀ ∈ (0, 1)` such that for every `k ≥ 1`, there exists a graph `G_k` on `N ≤ k * N₀` vertices
with at most `C_ne * k` ordered non-adjacent vertex pairs whose 3-CNF `k`-clique formula
`cliqueFormula k N G_k` satisfies:
1. Resolution can refute `cliqueFormula k N G_k` in size `≤ 16 * N ^ k + 11` and width `k + 1`.
2. Any multilinear SOS refutation of `cliqueFormula k N G_k` requires domain-degree `> α₀ * k`. -/
theorem clique_sos_degree_lower_bound :
    ∃ (N₀ C_ne : ℕ) (α₀ : ℝ), 1 ≤ N₀ ∧ 1 ≤ C_ne ∧ 0 < α₀ ∧ α₀ < 1 ∧
      ∀ k ≥ 1, ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        N ≤ k * N₀ ∧
        nonAdjPairCount G ≤ C_ne * k ∧
        G.CliqueFree k ∧
        ResRefutableInSizeWidth (cliqueFormula k N G) (16 * N ^ k + 11) (k + 1) ∧
        ∀ d : ℕ, (d : ℝ) ≤ α₀ * (k : ℝ) →
          ¬ SosRefutableInDomDegree cliqueDom ∅ (cnfIneqPolys (cliqueFormula k N G)) d := by
  classical
  obtain ⟨n₀, hn₀3, hhard⟩ := exists_hard_three_xor
  let N₀ : ℕ := 2 ^ (24 * n₀)
  let C_ne : ℕ := N₀ ^ 2 * (1 + 3 * 62304 * n₀)
  let α₀ : ℝ := xorDegreeConst / 48
  have hN₀ : 1 ≤ N₀ := Nat.one_le_pow _ _ (by norm_num)
  have hCne : 1 ≤ C_ne := by
    have hsq : 1 ≤ N₀ ^ 2 := Nat.one_le_pow _ _ hN₀
    have h2 : 1 ≤ 1 + 3 * 62304 * n₀ := by omega
    exact Nat.mul_le_mul hsq h2
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; linarith [xorDegreeConst_pos]
  have hα₀_lt1 : α₀ < 1 := by dsimp only [α₀]; linarith [xorDegreeConst_lt_one]
  refine ⟨N₀, C_ne, α₀, hN₀, hCne, hα₀_pos, hα₀_lt1, fun k hk ↦ ?_⟩
  let n : ℕ := k * n₀
  have hn_ge : n₀ ≤ n := by
    calc n₀ = 1 * n₀ := (one_mul n₀).symm
      _ ≤ k * n₀ := Nat.mul_le_mul_right n₀ hk
  have hn1 : 1 ≤ n := by omega
  have hdiv : k ∣ 8 * n := ⟨8 * n₀, by dsimp only [n]; ring⟩
  have h24div : 24 * n / k = 24 * n₀ := by
    have h24 : 24 * n = k * (24 * n₀) := by dsimp only [n]; ring
    rw [h24, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  obtain ⟨φ, hsat, hsos, hcube⟩ := hhard n hn_ge
  let N : ℕ := Fintype.card (XorGraphFilteredVertex φ k)
  let e : Fin N ≃ XorGraphFilteredVertex φ k := (Fintype.equivFin _).symm
  let G : SimpleGraph (Fin N) := (xorGraphFiltered φ k).comap e
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  have hN_le : N ≤ k * N₀ := by
    have h1 := card_xorGraphFilteredVertex_le φ hdiv
    rwa [h24div] at h1
  have hnonAdj_le : nonAdjPairCount G ≤ C_ne * k := by
    have hbij : nonAdjPairCount G =
        (Finset.univ.filter fun p : XorGraphFilteredVertex φ k × XorGraphFilteredVertex φ k ↦
          ¬ (xorGraphFiltered φ k).Adj p.1 p.2).card := by
      rw [nonAdjPairCount_eq_card]
      refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hab).2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        exact Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq))
      · intro ⟨u, v⟩ huv
        exact ⟨(e.symm u, e.symm v),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simpa [G] using (Finset.mem_filter.1 huv).2⟩,
          Prod.ext (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
    rw [hbij]
    have h1 := card_nonAdj_xorGraphFiltered_le φ hdiv
    rw [h24div] at h1
    refine h1.trans ?_
    calc N₀ ^ 2 * (k + 3 * ∑ v : Fin n, (φ.varDegree v) ^ 3)
        ≤ N₀ ^ 2 * (k + 3 * (62304 * n)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hcube) k)
      _ = C_ne * k := by dsimp only [C_ne, n]; ring
  have hunsat : ∀ α : Fin n → Bool, ∃ i : Fin (8 * n), (φ i).eval α = false := by
    intro α
    by_contra hall
    push Not at hall
    have hall_t : ∀ i : Fin (8 * n), (φ i).eval α = true := fun i ↦ by
      cases h : (φ i).eval α
      · exact absurd h (hall i)
      · rfl
    have hsc : φ.satCount α = 8 * n := by
      rw [ThreeXorFormula.satCount_eq_card]
      have hfilt : (Finset.univ.filter fun i : Fin (8 * n) ↦ (φ i).eval α = true) =
          Finset.univ := by
        ext i; simp [hall_t i]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    have hle := hsat α
    omega
  have hcf_filt : (xorGraphFiltered φ k).CliqueFree k :=
    xorGraphFiltered_cliqueFree φ hdiv hunsat
  have hcf : G.CliqueFree k := by
    rw [cliqueFree_iff_forall_tuple]
    intro t
    by_contra hall
    push Not at hall
    have hinj : Function.Injective t := by
      intro i j hij
      by_contra hne
      have hadj := hall i j hne
      rw [hij] at hadj
      exact G.loopless.irrefl (t j) hadj
    let s : Finset (XorGraphFilteredVertex φ k) := Finset.univ.image (fun i ↦ e (t i))
    have hscard : s.card = k := by
      dsimp only [s]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hinj (e.injective h)), Finset.card_univ,
        Fintype.card_fin]
    refine hcf_filt s ⟨?_, hscard⟩
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
    exact hall i j (fun hij ↦ huv (hij ▸ rfl))
  refine ⟨N, G, inferInstance, hN_le, hnonAdj_le, hcf,
    clique_resolution_upper_bound hk G hcf, fun d hd href ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · exact not_clique_sos_domDegree_zero G href
  · let part : Fin N → Fin k := fun v ↦ (e v).1.1
    have hpart : ∀ u v : Fin N, G.Adj u v → part u ≠ part v := fun u v hadj ↦
      xorGraphFiltered_adj_part_ne hadj
    have hblock_fin := clique_to_block_domDegree G part hpart d href
    have hblock_filt : SosRefutableInDomDegree
        (blockDom (fun u : XorGraphFilteredVertex φ k ↦ u.1.1))
        (blockEqs (fun u : XorGraphFilteredVertex φ k ↦ u.1.1))
        (blockIneqs (fun u : XorGraphFilteredVertex φ k ↦ u.1.1) (xorGraphFiltered φ k)) d := by
      refine SosDerivation.relabel_equiv_domDegree e _ _ (fun _ ↦ rfl) ?_ ?_ hblock_fin
      · rintro f ⟨r, rfl⟩
        refine ⟨r, ?_⟩
        rw [blockEqPoly_eq_sub, blockEqPoly_eq_sub, map_sub, map_one, map_sum]
        congr 1
        symm
        refine Finset.sum_nbij e ?_ ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩
        · exact fun a _ b _ hab ↦ e.injective hab
        · intro w hw
          exact ⟨e.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simpa [part] using (Finset.mem_filter.1 hw).2⟩, e.apply_symm_apply w⟩
        · intro u _; simp
      · rintro f ⟨u, v, hpne, hnot, rfl⟩
        exact ⟨e u, e v, hpne, hnot, by simp⟩
    have hxor := block_to_xor_degree_filtered φ hdiv hn1 d hblock_filt
    have hdeg_le : ((24 * (d + 1) * n / k : ℕ) : ℝ) ≤ xorDegreeConst * (n : ℝ) := by
      have hdiv_eq : 24 * (d + 1) * n / k = 24 * (d + 1) * n₀ := by
        have h1 : 24 * (d + 1) * n = k * (24 * (d + 1) * n₀) := by dsimp only [n]; ring
        rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
      rw [hdiv_eq]
      push_cast
      have hd1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
        linarith
      have hn₀_nn : (0 : ℝ) ≤ (n₀ : ℝ) := by positivity
      calc (24 : ℝ) * ((d : ℝ) + 1) * (n₀ : ℝ)
          ≤ 24 * (2 * (d : ℝ)) * (n₀ : ℝ) := by nlinarith
        _ = 48 * (d : ℝ) * (n₀ : ℝ) := by ring
        _ ≤ 48 * (α₀ * (k : ℝ)) * (n₀ : ℝ) := by nlinarith
        _ = xorDegreeConst * ((k : ℝ) * (n₀ : ℝ)) := by unfold α₀; ring
        _ = xorDegreeConst * (n : ℝ) := by dsimp only [n]; push_cast; ring
    exact hsos (24 * (d + 1) * n / k) hdeg_le hxor

end Papers.arxiv_1504_01656
