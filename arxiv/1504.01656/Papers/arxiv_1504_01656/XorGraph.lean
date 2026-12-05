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
public import Papers.arxiv_1504_01656.XorParityBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-XOR to `k`-Partite Graph Reduction

This module formalizes the 3-XOR-to-`k`-partite-graph construction (`def:reduction`) from
Section 3 of Massimo Lauria and Jakob Nordström, *Tight Size-Degree Bounds for Sums-of-Squares
Proofs* (`arXiv:1504.01656`), covering both the literal unfiltered graph `xorGraph` and the
locally consistent filtered graph `xorGraphFiltered`.

## Main definitions

* `Papers.arxiv_1504_01656.XorGraphVertex`, `xorGraph`: literal unfiltered 3-XOR graph
  (Definition 3.7, `def:reduction`).
* `Papers.arxiv_1504_01656.XorGraphFilteredVertex`, `xorGraphFiltered`: locally consistent
  filtered 3-XOR graph giving `CliqueFree k` for all `k ≥ 1` and `O(k)` non-edges.

## Main results

* `Papers.arxiv_1504_01656.unfiltered_xorGraph_has_one_clique`: Formalization Note witness that
  the unfiltered `xorGraph` always contains a 1-clique at `k = 1` even when `φ` is unsatisfiable.
* `Papers.arxiv_1504_01656.xorGraphFiltered_cliqueFree`: unsatisfiable `φ` produces a
  `k`-clique-free filtered graph for all `k ≥ 1`.
* `Papers.arxiv_1504_01656.card_nonAdj_xorGraphFiltered_le`: cubic variable-degree bound on
  ordered non-adjacent vertex pairs.
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

/-! ### Definition 3.7: The 3-XOR Graph `G_φ` (Unfiltered and Filtered) -/

/-- The `r`-th block of `8n / k` constraint indices in `Fin (8 * n)`. -/
@[expose] def xorBlockConstraints (k n : ℕ) (r : Fin k) : Finset (Fin (8 * n)) :=
  Finset.univ.filter fun i ↦ r.1 * (8 * n / k) ≤ i.1 ∧ i.1 < (r.1 + 1) * (8 * n / k)

/-- The set of variables appearing in the `r`-th constraint block `φ_r`. -/
@[expose] def xorBlockVars {n : ℕ} (φ : ThreeXorFormula n (8 * n)) (k : ℕ) (r : Fin k) :
    Finset (Fin n) :=
  φ.varsOf (xorBlockConstraints k n r)

theorem card_xorBlockConstraints {k n : ℕ} (hdiv : k ∣ 8 * n) (r : Fin k) :
    (xorBlockConstraints k n r).card = 8 * n / k := by
  let q := 8 * n / k
  have hkq : k * q = 8 * n := Nat.mul_div_cancel' hdiv
  let f : Fin q ↪ Fin (8 * n) :=
    ⟨fun j ↦ ⟨r.1 * q + j.1, by
      have hr1 : r.1 + 1 ≤ k := r.2
      have h1 : (r.1 + 1) * q ≤ k * q := Nat.mul_le_mul_right q hr1
      have h2 : r.1 * q + j.1 < (r.1 + 1) * q := by rw [Nat.succ_mul]; omega
      omega⟩,
      fun a b h ↦ Fin.ext (by
        have hval : r.1 * q + a.1 = r.1 * q + b.1 := congrArg Fin.val h
        omega)⟩
  have heq : xorBlockConstraints k n r = Finset.univ.map f := by
    ext i
    simp only [xorBlockConstraints, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, f]
    constructor
    · intro ⟨hlo, hhi⟩
      have hhi' : i.1 < r.1 * q + q := by
        have : (r.1 + 1) * q = r.1 * q + q := Nat.succ_mul r.1 q
        dsimp only [q] at this ⊢; omega
      have hlo' : r.1 * q ≤ i.1 := hlo
      refine ⟨⟨i.1 - r.1 * q, by omega⟩, Fin.ext (by change r.1 * q + (i.1 - r.1 * q) = i.1; omega)⟩
    · rintro ⟨j, rfl⟩
      have hsucc : (r.1 + 1) * q = r.1 * q + q := Nat.succ_mul r.1 q
      change r.1 * q ≤ r.1 * q + j.1 ∧ r.1 * q + j.1 < (r.1 + 1) * q
      omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mem_xorBlockConstraints_unique {k n : ℕ} (hdiv : k ∣ 8 * n)
    (i : Fin (8 * n)) :
    ∃ r : Fin k, i ∈ xorBlockConstraints k n r := by
  let q := 8 * n / k
  have hkq : k * q = 8 * n := Nat.mul_div_cancel' hdiv
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
    rw [hq0, mul_zero] at hkq
    have := i.2; omega
  have hrlt : i.1 / q < k := by
    rw [Nat.div_lt_iff_lt_mul hqpos]
    have hi := i.2; nlinarith
  refine ⟨⟨i.1 / q, hrlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_, ?_⟩⟩
  · change i.1 / q * q ≤ i.1
    rw [mul_comm]
    exact Nat.mul_div_le i.1 q
  · change i.1 < (i.1 / q + 1) * q
    have hmod := Nat.div_add_mod i.1 q
    have hlt := Nat.mod_lt i.1 hqpos
    have hsucc : (i.1 / q + 1) * q = i.1 / q * q + q := Nat.succ_mul _ _
    nlinarith

theorem disjoint_xorBlockConstraints {k n : ℕ} {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) :
    Disjoint (xorBlockConstraints k n r₁) (xorBlockConstraints k n r₂) := by
  refine Finset.disjoint_left.2 fun i h1 h2 ↦ ?_
  have ⟨a1, b1⟩ := (Finset.mem_filter.1 h1).2
  have ⟨a2, b2⟩ := (Finset.mem_filter.1 h2).2
  have hval : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have : (r₁.1 + 1) * (8 * n / k) ≤ r₂.1 * (8 * n / k) := Nat.mul_le_mul_right _ hlt
    omega
  · have : (r₂.1 + 1) * (8 * n / k) ≤ r₁.1 * (8 * n / k) := Nat.mul_le_mul_right _ hgt
    omega

theorem card_xorBlockVars_le {n : ℕ} (φ : ThreeXorFormula n (8 * n)) {k : ℕ}
    (hdiv : k ∣ 8 * n) (r : Fin k) :
    (xorBlockVars φ k r).card ≤ 24 * n / k := by
  rw [xorBlockVars, ThreeXorFormula.varsOf_eq_biUnion]
  calc ((xorBlockConstraints k n r).biUnion fun i ↦ (φ i).vars).card
      ≤ ∑ i ∈ xorBlockConstraints k n r, (φ i).vars.card := Finset.card_biUnion_le
    _ = ∑ _i ∈ xorBlockConstraints k n r, 3 :=
        Finset.sum_congr rfl fun i _ ↦ (φ i).card_vars
    _ = (xorBlockConstraints k n r).card * 3 := by simp
    _ = (8 * n / k) * 3 := by rw [card_xorBlockConstraints hdiv r]
    _ = 24 * n / k := by
        obtain ⟨q, hq⟩ := hdiv
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · have h24 : 24 * n = k * (3 * q) := by linarith
          rw [hq, h24, Nat.mul_div_cancel_left _ hkpos, Nat.mul_div_cancel_left _ hkpos]
          ring

/-- Vertices of the literal (unfiltered) 3-XOR graph `G_φ` (Definition 3.7, `def:reduction`):
a block index `r ∈ Fin k` together with a Boolean assignment to `xorBlockVars φ k r`. -/
abbrev XorGraphVertex {n : ℕ} (φ : ThreeXorFormula n (8 * n)) (k : ℕ) : Type :=
  (r : Fin k) × (↥(xorBlockVars φ k r) → Bool)

/-- Compatibility of two partial assignments in `XorGraphVertex φ k`. -/
@[expose] def xorVertexCompat {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    (u v : XorGraphVertex φ k) : Prop :=
  ∀ x (hu : x ∈ xorBlockVars φ k u.1) (hv : x ∈ xorBlockVars φ k v.1),
    u.2 ⟨x, hu⟩ = v.2 ⟨x, hv⟩

theorem xorVertexCompat_iff {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    (u v : XorGraphVertex φ k) :
    xorVertexCompat u v ↔
      ∀ x (hu : x ∈ xorBlockVars φ k u.1) (hv : x ∈ xorBlockVars φ k v.1),
        u.2 ⟨x, hu⟩ = v.2 ⟨x, hv⟩ :=
  Iff.rfl

/-- Union assignment of two vertices in `XorGraphVertex φ k`, extended by `false` outside
`xorBlockVars φ k u.1 ∪ xorBlockVars φ k v.1`. -/
@[expose] def xorVertexUnion {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    (u v : XorGraphVertex φ k) (x : Fin n) : Bool :=
  if hu : x ∈ xorBlockVars φ k u.1 then u.2 ⟨x, hu⟩
  else if hv : x ∈ xorBlockVars φ k v.1 then v.2 ⟨x, hv⟩
  else false

theorem xorVertexUnion_of_mem_left {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    {u v : XorGraphVertex φ k} {x : Fin n} (hu : x ∈ xorBlockVars φ k u.1) :
    xorVertexUnion u v x = u.2 ⟨x, hu⟩ := by
  simp [xorVertexUnion, hu]

theorem xorVertexUnion_of_mem_right {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    {u v : XorGraphVertex φ k} (hcompat : xorVertexCompat u v) {x : Fin n}
    (hv : x ∈ xorBlockVars φ k v.1) :
    xorVertexUnion u v x = v.2 ⟨x, hv⟩ := by
  unfold xorVertexUnion
  by_cases hu : x ∈ xorBlockVars φ k u.1
  · simp only [hu, ↓reduceDIte]
    exact hcompat x hu hv
  · simp [hu, hv]

/-- The union of `u` and `v` violates no 3-XOR constraint whose variables lie in `S_u ∪ S_v`. -/
@[expose] def xorVertexNoViol {n k : ℕ} (φ : ThreeXorFormula n (8 * n))
    (u v : XorGraphVertex φ k) : Prop :=
  ∀ i : Fin (8 * n), (φ i).vars ⊆ xorBlockVars φ k u.1 ∪ xorBlockVars φ k v.1 →
    (φ i).eval (xorVertexUnion u v) = true

theorem xorVertexNoViol_iff {n k : ℕ} (φ : ThreeXorFormula n (8 * n))
    (u v : XorGraphVertex φ k) :
    xorVertexNoViol φ u v ↔
      ∀ i : Fin (8 * n), (φ i).vars ⊆ xorBlockVars φ k u.1 ∪ xorBlockVars φ k v.1 →
        (φ i).eval (xorVertexUnion u v) = true :=
  Iff.rfl

private theorem xorVertexUnion_comm_of_compat {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    {u v : XorGraphVertex φ k} (hc : xorVertexCompat u v) (x : Fin n) :
    xorVertexUnion v u x = xorVertexUnion u v x := by
  unfold xorVertexUnion
  by_cases hu : x ∈ xorBlockVars φ k u.1
  · by_cases hv : x ∈ xorBlockVars φ k v.1
    · simp only [hu, hv, ↓reduceDIte]
      exact (hc x hu hv).symm
    · simp [hu, hv]
  · by_cases hv : x ∈ xorBlockVars φ k v.1 <;> simp [hu, hv]

private theorem eval_congr_vars {n : ℕ} (c : ThreeXorConstraint n) {α β : Fin n → Bool}
    (h : ∀ x ∈ c.vars, α x = β x) : c.eval α = c.eval β := by
  rw [ThreeXorConstraint.eval_eq_decide, ThreeXorConstraint.eval_eq_decide]
  have h1 : α c.v₁ = β c.v₁ := h c.v₁ c.v₁_mem_vars
  have h2 : α c.v₂ = β c.v₂ := h c.v₂ c.v₂_mem_vars
  have h3 : α c.v₃ = β c.v₃ := h c.v₃ c.v₃_mem_vars
  rw [h1, h2, h3]

/-- **Definition 3.7 (`def:reduction`, literal unfiltered version)**: The `k`-partite 3-XOR graph
`G_φ` on all assignments to each block's variables. -/
@[expose] def xorGraph {n : ℕ} (φ : ThreeXorFormula n (8 * n)) (k : ℕ) :
    SimpleGraph (XorGraphVertex φ k) where
  Adj u v := u ≠ v ∧ xorVertexCompat u v ∧ xorVertexNoViol φ u v
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, fun x hv hu ↦ (h.2.1 x hu hv).symm, fun i hi ↦ ?_⟩
    have hi' : (φ i).vars ⊆ xorBlockVars φ k u.1 ∪ xorBlockVars φ k v.1 := by
      rw [Finset.union_comm]; exact hi
    rw [eval_congr_vars (φ i) (fun x _ ↦ xorVertexUnion_comm_of_compat h.2.1 x)]
    exact h.2.2 i hi'⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance {n k : ℕ} (φ : ThreeXorFormula n (8 * n)) :
    DecidableRel (xorGraph φ k).Adj := fun u v ↦ by
  change Decidable (u ≠ v ∧ xorVertexCompat u v ∧ xorVertexNoViol φ u v)
  unfold xorVertexCompat xorVertexNoViol
  infer_instance

theorem xorGraph_adj_part_ne {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    {u v : XorGraphVertex φ k} (h : (xorGraph φ k).Adj u v) : u.1 ≠ v.1 := by
  intro heq
  apply h.1
  rcases u with ⟨r, f⟩
  rcases v with ⟨r', g⟩
  dsimp at heq
  subst heq
  congr 1
  funext ⟨x, hx⟩
  exact h.2.1 x hx hx

/-- Formalization Note witness for Definition 3.7: at `k = 1`, the unfiltered `xorGraph φ 1`
always has a 1-clique (any vertex) even when `φ` is unsatisfiable. -/
theorem unfiltered_xorGraph_has_one_clique {n : ℕ} (φ : ThreeXorFormula n (8 * n)) :
    ¬ (xorGraph φ 1).CliqueFree 1 := by
  intro hcf
  let v : XorGraphVertex φ 1 := ⟨0, fun _ ↦ false⟩
  exact hcf {v} ⟨by simp, by simp⟩

/-- Local validity predicate for a vertex `u` of `G_φ`: `u` violates no constraint of `φ` whose
variables are contained in `xorBlockVars φ k u.1`. -/
@[expose] def xorVertexValid {n k : ℕ} (φ : ThreeXorFormula n (8 * n))
    (u : XorGraphVertex φ k) : Prop :=
  ∀ i : Fin (8 * n), (φ i).vars ⊆ xorBlockVars φ k u.1 →
    (φ i).eval (fun x ↦ if hx : x ∈ xorBlockVars φ k u.1 then u.2 ⟨x, hx⟩ else false) = true

theorem xorVertexValid_iff {n k : ℕ} (φ : ThreeXorFormula n (8 * n))
    (u : XorGraphVertex φ k) :
    xorVertexValid φ u ↔
      ∀ i : Fin (8 * n), (φ i).vars ⊆ xorBlockVars φ k u.1 →
        (φ i).eval (fun x ↦ if hx : x ∈ xorBlockVars φ k u.1 then u.2 ⟨x, hx⟩ else false) =
          true :=
  Iff.rfl

instance {n k : ℕ} (φ : ThreeXorFormula n (8 * n)) :
    DecidablePred (xorVertexValid φ (k := k)) := fun u ↦ by
  unfold xorVertexValid
  infer_instance

/-- Filtered vertex type for `G_φ`: partial assignments to block `r` satisfying all constraints
of `φ` supported inside `xorBlockVars φ k r`. -/
abbrev XorGraphFilteredVertex {n : ℕ} (φ : ThreeXorFormula n (8 * n)) (k : ℕ) : Type :=
  { u : XorGraphVertex φ k // xorVertexValid φ u }

/-- **Definition 3.7 (`def:reduction`, filtered version)**: Induced subgraph of `xorGraph φ k` on
locally valid vertices `XorGraphFilteredVertex φ k`. -/
@[expose] def xorGraphFiltered {n : ℕ} (φ : ThreeXorFormula n (8 * n)) (k : ℕ) :
    SimpleGraph (XorGraphFilteredVertex φ k) :=
  (xorGraph φ k).comap Subtype.val

instance {n k : ℕ} (φ : ThreeXorFormula n (8 * n)) :
    DecidableRel (xorGraphFiltered φ k).Adj := fun u v ↦
  inferInstanceAs (Decidable ((xorGraph φ k).Adj u.1 v.1))

theorem xorGraphFiltered_adj_part_ne {n k : ℕ} {φ : ThreeXorFormula n (8 * n)}
    {u v : XorGraphFilteredVertex φ k} (h : (xorGraphFiltered φ k).Adj u v) : u.1.1 ≠ v.1.1 :=
  xorGraph_adj_part_ne h

theorem card_xorGraphFilteredVertex_le {n : ℕ} (φ : ThreeXorFormula n (8 * n)) {k : ℕ}
    (hdiv : k ∣ 8 * n) :
    Fintype.card (XorGraphFilteredVertex φ k) ≤ k * 2 ^ (24 * n / k) := by
  calc Fintype.card (XorGraphFilteredVertex φ k)
      ≤ Fintype.card (XorGraphVertex φ k) := Fintype.card_subtype_le _
    _ = ∑ r : Fin k, Fintype.card (↥(xorBlockVars φ k r) → Bool) := Fintype.card_sigma
    _ = ∑ r : Fin k, 2 ^ (xorBlockVars φ k r).card := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ ≤ ∑ _r : Fin k, 2 ^ (24 * n / k) :=
        Finset.sum_le_sum fun r _ ↦
          Nat.pow_le_pow_right (by norm_num) (card_xorBlockVars_le φ hdiv r)
    _ = k * 2 ^ (24 * n / k) := by simp

/-- If `φ` is unsatisfiable and `k ∣ 8 * n` (`k ≥ 1`), then `xorGraphFiltered φ k` has no
`k`-clique (for all `k ≥ 1`, including `k = 1`). -/
theorem xorGraphFiltered_cliqueFree {n : ℕ} (φ : ThreeXorFormula n (8 * n)) {k : ℕ}
    (hdiv : k ∣ 8 * n)
    (hunsat : ∀ α : Fin n → Bool, ∃ i : Fin (8 * n), (φ i).eval α = false) :
    (xorGraphFiltered φ k).CliqueFree k := by
  intro s ⟨hclique, hcard⟩
  let e : Fin k ≃ ↥s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let p : Fin k → Fin k := fun j ↦ (e j).1.1.1
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ hpeq
    by_contra hne
    have hene : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
    exact xorGraphFiltered_adj_part_ne (hclique (e j₁).2 (e j₂).2 hene) hpeq
  have hp_surj : Function.Surjective p := Finite.injective_iff_surjective.1 hp_inj
  choose idx hidx using hp_surj
  have hidx' : ∀ r : Fin k, (e (idx r)).1.1.1 = r := fun r ↦ hidx r
  -- Global assignment stitched from the unique chosen vertex in each block
  classical
  let α : Fin n → Bool := fun x ↦
    if h : ∃ r : Fin k, x ∈ xorBlockVars φ k r then
      let r₀ := Classical.choose h
      (e (idx r₀)).1.1.2 ⟨x, by rw [hidx' r₀]; exact Classical.choose_spec h⟩
    else false
  have hα_agree : ∀ (r : Fin k) (x : Fin n) (hx : x ∈ xorBlockVars φ k r),
      α x = (e (idx r)).1.1.2 ⟨x, by rw [hidx' r]; exact hx⟩ := by
    intro r x hx
    have hex : ∃ r' : Fin k, x ∈ xorBlockVars φ k r' := ⟨r, hx⟩
    simp only [α, hex, ↓reduceDIte]
    let r' := Classical.choose hex
    have hxr' : x ∈ xorBlockVars φ k r' := Classical.choose_spec hex
    by_cases hrr' : r' = r
    · subst hrr'; rfl
    · have hne : (e (idx r')).1 ≠ (e (idx r)).1 := by
        intro heq
        have hp' : (e (idx r')).1.1.1 = (e (idx r)).1.1.1 := congrArg (fun w ↦ w.1.1) heq
        exact hrr' (by simpa [hidx'] using hp')
      have hadj := hclique (e (idx r')).2 (e (idx r)).2 hne
      exact hadj.2.1 x (by rw [hidx' r']; exact hxr') (by rw [hidx' r]; exact hx)
  obtain ⟨i, hi_false⟩ := hunsat α
  obtain ⟨r, hr⟩ := mem_xorBlockConstraints_unique hdiv i
  have hvars_sub : (φ i).vars ⊆ xorBlockVars φ k (e (idx r)).1.1.1 := by
    rw [hidx' r]
    exact Finset.subset_biUnion_of_mem (u := fun j ↦ (φ j).vars) hr
  have hval := (e (idx r)).1.2 i hvars_sub
  have heq_eval : (φ i).eval α =
      (φ i).eval (fun x ↦ if hx : x ∈ xorBlockVars φ k (e (idx r)).1.1.1 then
        (e (idx r)).1.1.2 ⟨x, hx⟩ else false) := by
    refine eval_congr_vars (φ i) fun x hx ↦ ?_
    have hx' : x ∈ xorBlockVars φ k (e (idx r)).1.1.1 := hvars_sub hx
    have hxr : x ∈ xorBlockVars φ k r := by rwa [hidx' r] at hx'
    simp only [hx', ↓reduceDIte]
    exact hα_agree r x hxr
  rw [heq_eval, hval] at hi_false
  cases hi_false

/-- **Linear non-edge bound on `xorGraphFiltered`**: when `k ∣ 8 * n`, the number of ordered
non-adjacent vertex pairs in `xorGraphFiltered φ k` is at most
`(2 ^ (24 * n / k)) ^ 2 * (k + 3 * ∑ v, (φ.varDegree v) ^ 3)`. -/
theorem card_nonAdj_xorGraphFiltered_le {n : ℕ} (φ : ThreeXorFormula n (8 * n)) {k : ℕ}
    (hdiv : k ∣ 8 * n) :
    (Finset.univ.filter fun p : XorGraphFilteredVertex φ k × XorGraphFilteredVertex φ k ↦
      ¬ (xorGraphFiltered φ k).Adj p.1 p.2).card ≤
      (2 ^ (24 * n / k)) ^ 2 * (k + 3 * ∑ v : Fin n, (φ.varDegree v) ^ 3) := by
  classical
  let B : ℕ := 2 ^ (24 * n / k)
  let Vblock : Fin k → Finset (XorGraphFilteredVertex φ k) := fun r ↦
    Finset.univ.filter fun u ↦ u.1.1 = r
  have hVblock_card : ∀ r : Fin k, (Vblock r).card ≤ B := fun r ↦ by
    let f : ↥(Vblock r) → (↥(xorBlockVars φ k r) → Bool) := fun u ↦
      (Finset.mem_filter.1 u.2).2 ▸ u.1.1.2
    have hfinj : Function.Injective f := by
      intro ⟨⟨⟨r₁, g₁⟩, hv₁⟩, h1⟩ ⟨⟨⟨r₂, g₂⟩, hv₂⟩, h2⟩ heq
      have hr1 : r₁ = r := (Finset.mem_filter.1 h1).2
      have hr2 : r₂ = r := (Finset.mem_filter.1 h2).2
      subst hr1; subst hr2
      have hg : g₁ = g₂ := heq
      subst hg; rfl
    calc (Vblock r).card = Fintype.card ↥(Vblock r) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (↥(xorBlockVars φ k r) → Bool) := Fintype.card_le_of_injective f hfinj
      _ = 2 ^ (xorBlockVars φ k r).card := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      _ ≤ B := Nat.pow_le_pow_right (by norm_num) (card_xorBlockVars_le φ hdiv r)
  let badBlocks : Finset (Fin k × Fin k) :=
    (Finset.univ.image fun r : Fin k ↦ (r, r)) ∪
    (Finset.univ : Finset (Fin (8 * n))).biUnion fun i ↦
      let Si := Finset.univ.filter fun r : Fin k ↦ ((φ i).vars ∩ xorBlockVars φ k r).Nonempty
      Si ×ˢ Si
  have hsub : (Finset.univ.filter fun p : XorGraphFilteredVertex φ k × XorGraphFilteredVertex φ k ↦
      ¬ (xorGraphFiltered φ k).Adj p.1 p.2) ⊆
      badBlocks.biUnion fun rr ↦ Vblock rr.1 ×ˢ Vblock rr.2 := by
    intro ⟨u, v⟩ hp
    have hnot : ¬ (xorGraphFiltered φ k).Adj u v := (Finset.mem_filter.1 hp).2
    refine Finset.mem_biUnion.2 ⟨(u.1.1, v.1.1), ?_,
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩⟩⟩
    by_cases hrr : u.1.1 = v.1.1
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨u.1.1, Finset.mem_univ _, ?_⟩)
      exact Prod.ext rfl hrr
    · refine Finset.mem_union_right _ ?_
      have hne : u.1 ≠ v.1 := fun h ↦ hrr (congrArg Sigma.fst h)
      have hbad : ¬ xorVertexCompat u.1 v.1 ∨ ¬ xorVertexNoViol φ u.1 v.1 := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hne, hall.1, hall.2⟩
      rcases hbad with hnc | hnv
      · unfold xorVertexCompat at hnc
        push Not at hnc
        obtain ⟨x, hxu, hxv, _⟩ := hnc
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hxu
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_product.2 ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨hxi, hxu⟩⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨hxi, hxv⟩⟩
      · unfold xorVertexNoViol at hnv
        push Not at hnv
        obtain ⟨i, hsub_uv, hfalse⟩ := hnv
        have hnot_u : ¬ (φ i).vars ⊆ xorBlockVars φ k u.1.1 := by
          intro hsu
          have heq_e : (φ i).eval (xorVertexUnion u.1 v.1) =
              (φ i).eval (fun x ↦ if hx : x ∈ xorBlockVars φ k u.1.1 then u.1.2 ⟨x, hx⟩
                else false) := eval_congr_vars (φ i) fun x hx ↦ by
            simp [xorVertexUnion, hsu hx]
          rw [heq_e, u.2 i hsu] at hfalse
          exact hfalse rfl
        by_cases hcompat : xorVertexCompat u.1 v.1
        · have hnot_v' : ¬ (φ i).vars ⊆ xorBlockVars φ k v.1.1 := by
            intro hsv
            have heq_e : (φ i).eval (xorVertexUnion u.1 v.1) =
                (φ i).eval (fun x ↦ if hx : x ∈ xorBlockVars φ k v.1.1 then v.1.2 ⟨x, hx⟩
                  else false) := eval_congr_vars (φ i) fun x hx ↦ by
              rw [← xorVertexUnion_comm_of_compat hcompat x]
              simp [xorVertexUnion, hsv hx]
            rw [heq_e, v.2 i hsv] at hfalse
            exact hfalse rfl
          obtain ⟨x₁, hx₁, hx₁_nv⟩ := Finset.not_subset.1 hnot_v'
          obtain ⟨x₂, hx₂, hx₂_nu⟩ := Finset.not_subset.1 hnot_u
          have hx₁_u : x₁ ∈ xorBlockVars φ k u.1.1 :=
            (Finset.mem_union.1 (hsub_uv hx₁)).resolve_right hx₁_nv
          have hx₂_v : x₂ ∈ xorBlockVars φ k v.1.1 :=
            (Finset.mem_union.1 (hsub_uv hx₂)).resolve_left hx₂_nu
          refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_product.2 ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x₁, Finset.mem_inter.2 ⟨hx₁, hx₁_u⟩⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x₂, Finset.mem_inter.2 ⟨hx₂, hx₂_v⟩⟩
        · unfold xorVertexCompat at hcompat
          push Not at hcompat
          obtain ⟨x, hxu, hxv, _⟩ := hcompat
          obtain ⟨i', hi', hxi'⟩ := Finset.mem_biUnion.1 hxu
          refine Finset.mem_biUnion.2 ⟨i', Finset.mem_univ i', Finset.mem_product.2 ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨hxi', hxu⟩⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨hxi', hxv⟩⟩
  -- Bound `badBlocks.card ≤ k + 3 * ∑ v, (φ.varDegree v)^3`
  have hvar_blocks : ∀ x : Fin n,
      (Finset.univ.filter fun r : Fin k ↦ x ∈ xorBlockVars φ k r).card ≤ φ.varDegree x := fun x ↦ by
    let Rx := Finset.univ.filter fun r : Fin k ↦ x ∈ xorBlockVars φ k r
    have hpick : ∀ r ∈ Rx, ∃ i ∈ xorBlockConstraints k n r, x ∈ (φ i).vars := fun r hr ↦
      Finset.mem_biUnion.1 (Finset.mem_filter.1 hr).2
    let f : ↥Rx → Fin (8 * n) := fun r ↦ Classical.choose (hpick r.1 r.2)
    have hf_mem : ∀ r : ↥Rx, f r ∈ Finset.univ.filter (fun i : Fin (8 * n) ↦ x ∈ (φ i).vars) :=
      fun r ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Classical.choose_spec (hpick r.1 r.2)).2⟩
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      by_contra hne
      have hrne : r₁.1 ≠ r₂.1 := fun h ↦ hne (Subtype.ext h)
      have h1 : f r₁ ∈ xorBlockConstraints k n r₁.1 := (Classical.choose_spec (hpick r₁.1 r₁.2)).1
      have h2 : f r₁ ∈ xorBlockConstraints k n r₂.1 :=
        heq ▸ (Classical.choose_spec (hpick r₂.1 r₂.2)).1
      exact Finset.disjoint_left.1 (disjoint_xorBlockConstraints hrne) h1 h2
    calc Rx.card = Fintype.card ↥Rx := (Fintype.card_coe Rx).symm
      _ ≤ Fintype.card ↥(Finset.univ.filter fun i : Fin (8 * n) ↦ x ∈ (φ i).vars) :=
          Fintype.card_le_of_injective (fun r ↦ ⟨f r, hf_mem r⟩)
            (fun a b h ↦ hf_inj (congrArg Subtype.val h))
      _ = φ.varDegree x := by rw [Fintype.card_coe]; rfl
  have hSi_card : ∀ i : Fin (8 * n),
      (Finset.univ.filter fun r : Fin k ↦ ((φ i).vars ∩ xorBlockVars φ k r).Nonempty).card ≤
        φ.varDegree (φ i).v₁ + φ.varDegree (φ i).v₂ + φ.varDegree (φ i).v₃ := fun i ↦ by
    have hcov : (Finset.univ.filter fun r : Fin k ↦ ((φ i).vars ∩ xorBlockVars φ k r).Nonempty) ⊆
        (φ i).vars.biUnion fun x ↦ Finset.univ.filter fun r : Fin k ↦ x ∈ xorBlockVars φ k r := by
      intro r hr
      obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hr).2
      exact Finset.mem_biUnion.2 ⟨x, (Finset.mem_inter.1 hx).1,
        Finset.mem_filter.2 ⟨Finset.mem_univ r, (Finset.mem_inter.1 hx).2⟩⟩
    calc (Finset.univ.filter fun r : Fin k ↦ ((φ i).vars ∩ xorBlockVars φ k r).Nonempty).card
        ≤ ∑ x ∈ (φ i).vars, (Finset.univ.filter fun r : Fin k ↦ x ∈ xorBlockVars φ k r).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ x ∈ (φ i).vars, φ.varDegree x := Finset.sum_le_sum fun x _ ↦ hvar_blocks x
      _ = φ.varDegree (φ i).v₁ + φ.varDegree (φ i).v₂ + φ.varDegree (φ i).v₃ := by
          rw [ThreeXorConstraint.vars_eq_triple]
          rw [Finset.sum_insert (by simp [(φ i).h₁₂, (φ i).h₁₃]),
            Finset.sum_insert (by simp [(φ i).h₂₃]), Finset.sum_singleton]
          omega
  have hsum_sq : ∑ i : Fin (8 * n),
      ((Finset.univ.filter fun r : Fin k ↦ ((φ i).vars ∩ xorBlockVars φ k r).Nonempty).card) ^ 2 ≤
      3 * ∑ v : Fin n, (φ.varDegree v) ^ 3 := by
    have hcs : ∀ a b c : ℕ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      zify; nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - c), sq_nonneg ((b : ℤ) - c)]
    calc ∑ i : Fin (8 * n),
          ((Finset.univ.filter fun r : Fin k ↦ ((φ i).vars ∩ xorBlockVars φ k r).Nonempty).card) ^ 2
        ≤ ∑ i : Fin (8 * n),
            (φ.varDegree (φ i).v₁ + φ.varDegree (φ i).v₂ + φ.varDegree (φ i).v₃) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hSi_card i) 2
      _ ≤ ∑ i : Fin (8 * n),
            3 * ((φ.varDegree (φ i).v₁) ^ 2 + (φ.varDegree (φ i).v₂) ^ 2 +
              (φ.varDegree (φ i).v₃) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcs _ _ _
      _ = 3 * ∑ i : Fin (8 * n), ∑ v ∈ (φ i).vars, (φ.varDegree v) ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ThreeXorConstraint.vars_eq_triple]
          rw [Finset.sum_insert (by simp [(φ i).h₁₂, (φ i).h₁₃]),
            Finset.sum_insert (by simp [(φ i).h₂₃]), Finset.sum_singleton]
          omega
      _ = 3 * ∑ v : Fin n, (φ.varDegree v) ^ 3 := by
          congr 1
          have hswap : ∑ i : Fin (8 * n), ∑ v ∈ (φ i).vars, (φ.varDegree v) ^ 2 =
              ∑ i : Fin (8 * n), ∑ v : Fin n,
                if v ∈ (φ i).vars then (φ.varDegree v) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            congr 1; ext v; simp
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          change φ.varDegree v * (φ.varDegree v) ^ 2 = (φ.varDegree v) ^ 3
          ring
  have hbadBlocks_card : badBlocks.card ≤ k + 3 * ∑ v : Fin n, (φ.varDegree v) ^ 3 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · refine Finset.card_biUnion_le.trans ?_
      simp_rw [Finset.card_product, ← sq]
      exact hsum_sq
  calc (Finset.univ.filter fun p : XorGraphFilteredVertex φ k × XorGraphFilteredVertex φ k ↦
          ¬ (xorGraphFiltered φ k).Adj p.1 p.2).card
      ≤ ∑ rr ∈ badBlocks, (Vblock rr.1 ×ˢ Vblock rr.2).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _rr ∈ badBlocks, B ^ 2 := by
        refine Finset.sum_le_sum fun rr _ ↦ ?_
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul (hVblock_card rr.1) (hVblock_card rr.2)
    _ = badBlocks.card * B ^ 2 := by simp
    _ = B ^ 2 * badBlocks.card := mul_comm _ _
    _ ≤ B ^ 2 * (k + 3 * ∑ v : Fin n, (φ.varDegree v) ^ 3) :=
        Nat.mul_le_mul_left _ hbadBlocks_card


end Papers.arxiv_1504_01656
