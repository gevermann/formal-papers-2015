module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insu Han, Dmitry Malioutov, Jinwoo Shin,
   "Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions",
   arXiv:1503.06394 (v1), https://arxiv.org/abs/1503.06394. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_1503_06394.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Grounded Laplacian Spectrum, Matrix-Tree Bridge, and Spanning-Tree Bounds

Formalizes Section 3.3 and Appendix C (Corollary 5) of Han, Malioutov, and Shin
(`arXiv:1503.06394v1`), together with compiling counterexample witnesses for two discrepancies in
the preprint (see `README.md`, `## Formalization Notes`):
1. **Grounded Laplacian spectrum** (`groundedLapMatrix_one_posDef`,
   `eigenvalues_groundedLapMatrix_one_mem_Icc`): `L_* = groundedLapMatrix G' 1 1` is positive
   definite with eigenvalues in `[1, 2 Δ_max - 1]` when every vertex has degree `≤ Δ_max - 1`.
2. **Kirchhoff Matrix-Tree identity** (`det_groundedLapMatrix_one_eq_card_spanningTree`):
   `det L_* = Fintype.card (SimpleGraph.coneGraph G').SpanningTree` (Section 3.3).
3. **Spanning-tree lower bounds**
   (`two_pow_edgeFinset_card_le_card_spanningTree_coneGraph_of_isAcyclic`,
   `two_pow_edgeFinset_card_div_le_card_spanningTree_coneGraph`): `2 ^ |E'|` for acyclic `G'` and
   `2 ^ (|E'| / Δ'_max)` for arbitrary `G'` with maximum degree `≤ Δ'_max`.
4. **Counterexample witnesses** (`erratum_cor_tree_cone_K_2_20_counterexample`,
   `erratum_alg1_unscaled_counterexample`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_1503_06394

/-! ### 1. Quadratic Form and Spectrum of the Grounded Laplacian (Section 3.3) -/

private lemma sum_adj_sq_eq_two_mul_edgeFinsetClassical {d : ℕ}
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj] (x : Fin d → ℝ) :
    (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then (x u - x v) ^ 2 else 0) =
      2 * ∑ e ∈ G'.edgeFinsetClassical, (x e.out.1 - x e.out.2) ^ 2 := by
  let S : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ G'.Adj p.1 p.2
  have h1 : (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then (x u - x v) ^ 2 else 0) =
      ∑ p ∈ S, (x p.1 - x p.2) ^ 2 := by rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ G'.edgeFinsetClassical := fun p hp ↦
    (SimpleGraph.mem_edgeFinsetClassical G' _).mpr ((Finset.mem_filter.mp hp).2)
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hadj : G'.Adj e.out.1 e.out.2 := by
    have hm : e ∈ G'.edgeSet := (SimpleGraph.mem_edgeFinsetClassical G' e).mp he
    rwa [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]
  have hfib : S.filter (fun p ↦ s(p.1, p.2) = e) = {(e.out.1, e.out.2), (e.out.2, e.out.1)} := by
    ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hpe⟩; rw [← Sym2.mk_fst_out_snd_out e, Sym2.eq_iff] at hpe
      exact hpe.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Prod.ext h1 h2))
        (fun ⟨h1, h2⟩ ↦ Or.inr (Prod.ext h1 h2))
    · rintro (rfl | rfl)
      · exact ⟨hadj, Sym2.mk_fst_out_snd_out e⟩
      · exact ⟨hadj.symm, Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out e)⟩
  rw [hfib, Finset.sum_pair (fun h ↦ hadj.ne (congrArg Prod.fst h))]; ring

private lemma dotProduct_weightedLapMatrix_one_eq_sum_edges {d : ℕ}
    (G' : SimpleGraph (Fin d)) (x : Fin d → ℝ) :
    dotProduct x (SimpleGraph.weightedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) *ᵥ x) =
      ∑ e ∈ G'.edgeFinsetClassical, (x e.out.1 - x e.out.2) ^ 2 := by
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hrow : ∀ u : Fin d,
      (SimpleGraph.weightedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) *ᵥ x) u =
        ∑ v : Fin d, if G'.Adj u v then (x u - x v) else 0 := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), SimpleGraph.weightedLapMatrix_apply_same]
    have hoff : (∑ v ∈ Finset.univ.erase u,
        SimpleGraph.weightedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) u v * x v) =
        ∑ v ∈ Finset.univ.erase u, if G'.Adj u v then (-x v) else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [SimpleGraph.weightedLapMatrix_apply_of_ne G' _ (Finset.ne_of_mem_erase hv).symm]
        split_ifs <;> ring
    have hdiag : (∑ k : Fin d, if G'.Adj k u then (1 : ℝ) else 0) * x u =
        ∑ v ∈ Finset.univ.erase u, if G'.Adj u v then x u else 0 := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        show (if G'.Adj u u then (1 : ℝ) else 0) * x u = 0 by simp, zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : G'.Adj u v
      · simp [huv, huv.symm]
      · have hvu : ¬G'.Adj v u := fun h ↦ huv h.symm
        simp [huv, hvu]
    rw [hoff, hdiag, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      show (if G'.Adj u u then x u - x u else 0) = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring
  have h1 : dotProduct x (SimpleGraph.weightedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) *ᵥ x) =
      ∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then x u * (x u - x v) else 0 := by
    simp only [dotProduct]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hrow u, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring
  have h2 : dotProduct x (SimpleGraph.weightedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) *ᵥ x) =
      ∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then x v * (x v - x u) else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huv : G'.Adj u v
    · simp [huv, huv.symm]
    · have hvu : ¬G'.Adj v u := fun h ↦ huv h.symm
      simp [huv, hvu]
  have hsum : (2 : ℝ) * dotProduct x (SimpleGraph.weightedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) *ᵥ x) =
      ∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then (x u - x v) ^ 2 else 0 := by
    rw [two_mul]; conv_lhs => lhs; rw [h1]
    conv_lhs => rhs; rw [h2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring
  rw [sum_adj_sq_eq_two_mul_edgeFinsetClassical] at hsum; linarith

private lemma dotProduct_groundedLapMatrix_one_eq {d : ℕ}
    (G' : SimpleGraph (Fin d)) (x : Fin d → ℝ) :
    dotProduct x (SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) *ᵥ x) =
      (∑ e ∈ G'.edgeFinsetClassical, (x e.out.1 - x e.out.2) ^ 2) + ∑ u : Fin d, x u ^ 2 := by
  rw [SimpleGraph.groundedLapMatrix_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_weightedLapMatrix_one_eq_sum_edges]; congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]

private lemma dotProduct_weightedLapMatrix_one_le {d : ℕ}
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj] (x : Fin d → ℝ) :
    dotProduct x (SimpleGraph.weightedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) *ᵥ x) ≤
      2 * ∑ u : Fin d, (G'.degree u : ℝ) * x u ^ 2 := by
  rw [dotProduct_weightedLapMatrix_one_eq_sum_edges]
  have h1 : (2 : ℝ) * ∑ e ∈ G'.edgeFinsetClassical, (x e.out.1 - x e.out.2) ^ 2 =
      ∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then (x u - x v) ^ 2 else 0 :=
    (sum_adj_sq_eq_two_mul_edgeFinsetClassical G' x).symm
  have h2 : (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then (x u - x v) ^ 2 else 0) ≤
      ∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then 2 * (x u ^ 2 + x v ^ 2) else 0 :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
      split_ifs; · nlinarith [sq_nonneg (x u + x v)]
      · exact le_rfl
  have hdeg : ∀ u : Fin d,
      (∑ v : Fin d, if G'.Adj u v then (1 : ℝ) else 0) = (G'.degree u : ℝ) := fun u ↦ by
    have hcard : (Finset.univ.filter fun v : Fin d ↦ G'.Adj u v).card = G'.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext v; simp
    rw [← hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs <;> simp
  have h3 : (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then 2 * (x u ^ 2 + x v ^ 2) else 0) =
      4 * ∑ u : Fin d, (G'.degree u : ℝ) * x u ^ 2 := by
    have hsplit : (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then 2 * (x u ^ 2 + x v ^ 2) else 0) =
        2 * (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then x u ^ 2 else 0) +
        2 * (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then x v ^ 2 else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring
    have ha : (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then x u ^ 2 else 0) =
        ∑ u : Fin d, (G'.degree u : ℝ) * x u ^ 2 := Finset.sum_congr rfl fun u _ ↦ by
      rw [show (∑ v : Fin d, if G'.Adj u v then x u ^ 2 else 0) =
          (∑ v : Fin d, if G'.Adj u v then (1 : ℝ) else 0) * x u ^ 2 by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring, hdeg u]
    have hb : (∑ u : Fin d, ∑ v : Fin d, if G'.Adj u v then x v ^ 2 else 0) =
        ∑ u : Fin d, (G'.degree u : ℝ) * x u ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show (∑ u : Fin d, if G'.Adj u v then x v ^ 2 else 0) =
          (∑ u : Fin d, if G'.Adj v u then (1 : ℝ) else 0) * x v ^ 2 by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huv : G'.Adj u v
        · simp [huv, huv.symm]
        · have hvu : ¬G'.Adj v u := fun h ↦ huv h.symm
          simp [huv, hvu], hdeg v]
    rw [hsplit, ha, hb]; ring
  linarith

/-- The unit-weight grounded Laplacian
`L_* = SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ 1) (fun _ ↦ 1)` is positive definite for
every simple graph `G' : SimpleGraph (Fin d)`. -/
theorem groundedLapMatrix_one_posDef {d : ℕ} (G' : SimpleGraph (Fin d)) :
    (SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      SimpleGraph.groundedLapMatrix_def, Matrix.transpose_add, Matrix.diagonal_transpose,
      (SimpleGraph.isSymm_weightedLapMatrix G' (fun _ _ ↦ rfl)).eq]
  · rw [star_trivial, dotProduct_groundedLapMatrix_one_eq]
    have hx_pos : 0 < ∑ u : Fin d, x u ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    linarith [Finset.sum_nonneg (s := G'.edgeFinsetClassical) fun e _ ↦
      sq_nonneg (x e.out.1 - x e.out.2)]

/-- All eigenvalues of `L_* = SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ 1) (fun _ ↦ 1)` lie in
`[1, 2 Δ_max - 1]` whenever every vertex of `G'` has degree `≤ Δ_max - 1` (`1 ≤ Δ_max`). -/
theorem eigenvalues_groundedLapMatrix_one_mem_Icc {d Δ_max : ℕ}
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj]
    (hdeg : ∀ u : Fin d, G'.degree u ≤ Δ_max - 1) (hΔ : 1 ≤ Δ_max) (i : Fin d) :
    (groundedLapMatrix_one_posDef G').1.eigenvalues i ∈
      Set.Icc (1 : ℝ) (2 * (Δ_max : ℝ) - 1) := by
  let hL := groundedLapMatrix_one_posDef G'
  let x : Fin d → ℝ := ⇑(hL.1.eigenvectorBasis i)
  have heig : hL.1.eigenvalues i = dotProduct x
      (SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) *ᵥ x) := by
    simpa [x] using hL.1.eigenvalues_eq i
  have hnorm : ∑ u : Fin d, x u ^ 2 = 1 := by
    have hsq : ‖hL.1.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hL.1.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [x, Real.norm_eq_abs, sq_abs] using hsq
  rw [heig, dotProduct_groundedLapMatrix_one_eq, hnorm]
  refine ⟨?_, ?_⟩
  · linarith [Finset.sum_nonneg (s := G'.edgeFinsetClassical) fun e _ ↦
      sq_nonneg (x e.out.1 - x e.out.2)]
  · have hquad : (∑ e ∈ G'.edgeFinsetClassical, (x e.out.1 - x e.out.2) ^ 2) ≤
        2 * ∑ u : Fin d, (G'.degree u : ℝ) * x u ^ 2 := by
      rw [← dotProduct_weightedLapMatrix_one_eq_sum_edges]
      exact dotProduct_weightedLapMatrix_one_le G' x
    have hdeg_real : ∀ u : Fin d, (G'.degree u : ℝ) ≤ (Δ_max : ℝ) - 1 := fun u ↦ by
      have hcast : ((G'.degree u : ℕ) : ℝ) ≤ ((Δ_max - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hdeg u)
      rwa [Nat.cast_sub hΔ, Nat.cast_one] at hcast
    have hub : (∑ u : Fin d, (G'.degree u : ℝ) * x u ^ 2) ≤
        ((Δ_max : ℝ) - 1) * ∑ u : Fin d, x u ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hdeg_real u) (sq_nonneg _)
    rw [hnorm, mul_one] at hub; linarith

/-! ### 2. Kirchhoff Matrix-Tree Bridge for `coneGraph G'` (Section 3.3) -/

/-- **Kirchhoff's Matrix-Tree identity for cone graphs** (Section 3.3): the determinant of
`L_* = SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ 1) (fun _ ↦ 1)` equals the number of spanning
trees of `SimpleGraph.coneGraph G'`. -/
theorem det_groundedLapMatrix_one_eq_card_spanningTree {d : ℕ} (G' : SimpleGraph (Fin d)) :
    (SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))).det =
      (Fintype.card (SimpleGraph.coneGraph G').SpanningTree : ℝ) := by
  rw [SimpleGraph.det_groundedLapMatrix_eq_sum_spanningTree G' (fun _ _ ↦ rfl) (fun _ ↦ (1 : ℝ))]
  have hw : ∀ e : Sym2 (Fin d), SimpleGraph.sym2Weight (fun _ _ ↦ (1 : ℝ)) e = 1 := fun e ↦ by
    induction e using Sym2.ind; rfl
  simp [hw]

/-! ### 3. Spanning-Tree Lower Bounds for `coneGraph G'` (Appendix C, Corollary 5) -/

private def componentRootSpanningGraph {V : Type*} (H : SimpleGraph V) :
    SimpleGraph (Option V) where
  Adj u v := match u, v with
    | none, none => False
    | none, some y => ∃ c : H.ConnectedComponent, c.out = y
    | some x, none => ∃ c : H.ConnectedComponent, c.out = x
    | some x, some y => H.Adj x y
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u ↦ by cases u with | none => exact id | some a => exact H.loopless.irrefl a⟩

private lemma componentRootSpanningGraph_le_coneGraph {V : Type*} {H G : SimpleGraph V}
    (hHG : H ≤ G) : componentRootSpanningGraph H ≤ SimpleGraph.coneGraph G := by
  intro u v h; cases u <;> cases v <;> first | exact h | exact trivial | exact hHG h

private lemma componentRootSpanningGraph_comap_some {V : Type*} (H : SimpleGraph V) :
    (componentRootSpanningGraph H).comap Option.some = H := by ext a b; rfl

private lemma connected_componentRootSpanningGraph {V : Type*} (H : SimpleGraph V) :
    (componentRootSpanningGraph H).Connected := by
  have : Nonempty (Option V) := ⟨none⟩; refine ⟨fun u v ↦ ?_⟩
  have hfrom : ∀ w : Option V, (componentRootSpanningGraph H).Reachable none w := fun w ↦ by
    cases w with
    | none => exact SimpleGraph.Reachable.rfl
    | some x =>
      let c : H.ConnectedComponent := H.connectedComponentMk x
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (Quot.out_eq c)
      have hadj : (componentRootSpanningGraph H).Adj none (some c.out) := ⟨c, rfl⟩
      exact hadj.reachable.trans
        ⟨p.map { toFun := Option.some, map_rel' := fun h ↦ h }⟩
  exact (hfrom u).symm.trans (hfrom v)

private lemma liftWalk_of_notMem_none {V : Type*} {K : SimpleGraph (Option V)}
    {u v : Option V} (p : K.Walk u v) (hp : none ∉ p.support) :
    ∀ {a b : V}, u = some a → v = some b →
      ∃ q : (K.comap Option.some).Walk a b,
        q.support.map Option.some = p.support ∧ q.length = p.length ∧
        q.edges.map (Sym2.map Option.some) = p.edges := by
  induction p with
  | nil =>
    intro a b ha hb; cases Option.some.inj (ha.symm.trans hb)
    exact ⟨.nil, by simp [ha], rfl, rfl⟩
  | @cons x y z h w ih =>
    intro a b hx hz; subst hx
    cases y with
    | none => exact absurd (SimpleGraph.Walk.support_cons .. ▸ List.mem_cons_of_mem _
        w.start_mem_support) hp
    | some c =>
      obtain ⟨q, hsupp, hlen, hedges⟩ := ih (fun hm ↦ hp (by simp [hm])) rfl hz
      let q' : (K.comap Option.some).Walk a b := SimpleGraph.Walk.cons h q
      refine ⟨q', ?_, ?_, ?_⟩
      · change (a :: q.support).map Option.some = some a :: w.support
        rw [List.map_cons, hsupp]
      · change q.length + 1 = w.length + 1
        rw [hlen]
      · change s(some a, some c) :: q.edges.map (Sym2.map Option.some) =
          s(some a, some c) :: w.edges
        rw [hedges]

private lemma isAcyclic_componentRootSpanningGraph {V : Type*} {H : SimpleGraph V}
    (hH : H.IsAcyclic) : (componentRootSpanningGraph H).IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]; intro u w hw
  by_cases hmem : none ∈ w.support
  · let w' := w.rotate none hmem
    have hw' : w'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hmem).mpr hw
    cases hw'_eq : w' with
    | nil => exact hw'.ne_nil hw'_eq
    | @cons _ y _ h₁ p₁ =>
      rw [hw'_eq] at hw'
      cases y with
      | none => exact h₁
      | some r₁ =>
        cases hp₁_eq : p₁ with
        | @cons _ z _ h₂ p₂ =>
          rw [hp₁_eq] at hw'
          have hpen : (componentRootSpanningGraph H).Adj
              (SimpleGraph.Walk.cons h₂ p₂).penultimate none :=
            SimpleGraph.Walk.adj_penultimate (by simp : ¬(SimpleGraph.Walk.cons h₂ p₂).Nil)
          cases hpen_eq : (SimpleGraph.Walk.cons h₂ p₂).penultimate with
          | none => rw [hpen_eq] at hpen; exact hpen
          | some r₂ =>
            rw [hpen_eq] at hpen
            obtain ⟨c₁, rfl⟩ := h₁; obtain ⟨c₂, rfl⟩ := hpen
            have hne : c₁.out ≠ c₂.out := fun heq ↦
              hw'.snd_ne_penultimate ((congrArg Option.some heq).trans hpen_eq.symm)
            let pmid : (componentRootSpanningGraph H).Walk (some c₁.out) (some c₂.out) :=
              (SimpleGraph.Walk.cons h₂ p₂).dropLast.copy rfl hpen_eq
            have hmid_none : none ∉ pmid.support := fun hnone ↦ by
              have hnd : (SimpleGraph.Walk.cons h₂ p₂).support.Nodup :=
                hw'.isPath_tail.support_nodup
              rw [← SimpleGraph.Walk.support_dropLast_concat (by simp), List.nodup_append] at hnd
              exact hnd.2.2 none (by simpa [pmid] using hnone) none (List.mem_singleton.mpr rfl) rfl
            obtain ⟨q, _⟩ := liftWalk_of_notMem_none pmid hmid_none rfl rfl
            exact hne (congrArg Quot.out (by
              rw [← Quot.out_eq c₁, ← Quot.out_eq c₂]
              exact SimpleGraph.ConnectedComponent.sound ⟨q⟩))
  · cases u with
    | none => exact hmem w.start_mem_support
    | some a =>
      have hwalk := liftWalk_of_notMem_none w hmem rfl rfl
      rw [componentRootSpanningGraph_comap_some H] at hwalk
      obtain ⟨q, hsupp, hlen, hedges⟩ := hwalk
      refine hH q
        { edges_nodup := List.Nodup.of_map (Sym2.map Option.some) (hedges.symm ▸ hw.edges_nodup)
          ne_nil := fun hnil ↦ by
            cases w with | nil => exact hw.ne_nil rfl | cons _ _ =>
              rw [hnil, SimpleGraph.Walk.length_nil] at hlen; simp at hlen
          support_nodup := List.Nodup.of_map Option.some
            ((by rw [List.map_tail, hsupp] : q.support.tail.map Option.some = w.support.tail).symm
              ▸ hw.support_nodup) }

/-- **Acyclic spanning-tree lower bound** (Appendix C, Corollary 5 in the forest case): if
`G' : SimpleGraph (Fin d)` is acyclic, then `coneGraph G'` has at least
`2 ^ G'.edgeFinsetClassical.card` spanning trees. -/
theorem two_pow_edgeFinset_card_le_card_spanningTree_coneGraph_of_isAcyclic {d : ℕ}
    {G' : SimpleGraph (Fin d)} (hacyc : G'.IsAcyclic) :
    2 ^ G'.edgeFinsetClassical.card ≤ Fintype.card (SimpleGraph.coneGraph G').SpanningTree := by
  let subGraph : Finset (Sym2 (Fin d)) → SimpleGraph (Fin d) :=
    fun S ↦ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin d)))
  have hsub_le : ∀ S ⊆ G'.edgeFinsetClassical, subGraph S ≤ G' := fun S hS u v huv ↦
    G'.mem_edgeSet.mp ((SimpleGraph.mem_edgeFinsetClassical G' _).mp (hS huv.1))
  have hsub_edges : ∀ S ⊆ G'.edgeFinsetClassical, (subGraph S).edgeFinsetClassical = S :=
    fun S hS ↦ by
      rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinsetClassical, SimpleGraph.edgeSet_fromEdgeSet]
      ext e; simp only [Set.mem_sdiff, Finset.mem_coe]
      exact ⟨And.left, fun he ↦
        ⟨he, G'.not_isDiag_of_mem_edgeSet ((SimpleGraph.mem_edgeFinsetClassical G' e).mp (hS he))⟩⟩
  let φ : G'.edgeFinsetClassical.powerset → (SimpleGraph.coneGraph G').SpanningTree := fun S ↦
    { toSimpleGraph := componentRootSpanningGraph (subGraph S.1)
      le := componentRootSpanningGraph_le_coneGraph (hsub_le S.1 (Finset.mem_powerset.mp S.2))
      isTree := ⟨connected_componentRootSpanningGraph (subGraph S.1),
        isAcyclic_componentRootSpanningGraph
          (hacyc.anti (hsub_le S.1 (Finset.mem_powerset.mp S.2)))⟩ }
  have hinj : Function.Injective φ := fun S₁ S₂ heq ↦ Subtype.ext <| by
    have hcomap := congrArg (fun T : (SimpleGraph.coneGraph G').SpanningTree ↦
      T.toSimpleGraph.comap Option.some) heq
    rw [componentRootSpanningGraph_comap_some, componentRootSpanningGraph_comap_some] at hcomap
    have h1 := congrArg SimpleGraph.edgeFinsetClassical hcomap
    rwa [hsub_edges S₁.1 (Finset.mem_powerset.mp S₁.2),
      hsub_edges S₂.1 (Finset.mem_powerset.mp S₂.2)] at h1
  calc 2 ^ G'.edgeFinsetClassical.card = Fintype.card G'.edgeFinsetClassical.powerset := by
        rw [Fintype.card_coe, Finset.card_powerset]
    _ ≤ Fintype.card (SimpleGraph.coneGraph G').SpanningTree := Fintype.card_le_of_injective φ hinj

/-- **General spanning-tree lower bound** (unconditional repair for Corollary 5): any simple graph
`G' : SimpleGraph (Fin d)` of maximum degree `≤ Δ'_max` (`1 ≤ Δ'_max`) admits an acyclic subgraph
`F ≤ G'` with `G'.edgeFinsetClassical.card ≤ Δ'_max * F.edgeFinsetClassical.card`, and therefore
`coneGraph G'` has at least `2 ^ (G'.edgeFinsetClassical.card / Δ'_max)` spanning trees. -/
theorem two_pow_edgeFinset_card_div_le_card_spanningTree_coneGraph {d Δ'_max : ℕ}
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj]
    (hdeg : ∀ u : Fin d, G'.degree u ≤ Δ'_max) (hΔ : 1 ≤ Δ'_max) :
    (∃ F : SimpleGraph (Fin d), F ≤ G' ∧ F.IsAcyclic ∧
      G'.edgeFinsetClassical.card ≤ Δ'_max * F.edgeFinsetClassical.card) ∧
    2 ^ (G'.edgeFinsetClassical.card / Δ'_max) ≤
      Fintype.card (SimpleGraph.coneGraph G').SpanningTree := by
  classical
  obtain ⟨F, hFG, hFacyc, hFreach⟩ := G'.exists_isAcyclic_reachable_eq_le
  let _ : DecidableRel F.Adj := Classical.decRel F.Adj
  let S : Finset (Fin d) := Finset.univ.filter fun u : Fin d ↦ 0 < F.degree u
  have hF_hand : ∑ u : Fin d, F.degree u = 2 * F.edgeFinsetClassical.card := by
    rw [SimpleGraph.edgeFinsetClassical_eq_edgeFinset, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hG_hand : ∑ u : Fin d, G'.degree u = 2 * G'.edgeFinsetClassical.card := by
    rw [SimpleGraph.edgeFinsetClassical_eq_edgeFinset, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hS_le_F : S.card ≤ 2 * F.edgeFinsetClassical.card := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ u ∈ S, F.degree u := Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u : Fin d, F.degree u := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = 2 * F.edgeFinsetClassical.card := hF_hand
  have hG_zero : ∀ u : Fin d, u ∉ S → G'.degree u = 0 := fun u hu ↦ by
    rw [Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hu
    have hFu := hu (Finset.mem_univ u)
    rw [SimpleGraph.degree_eq_zero_iff_notMem_support] at hFu ⊢; rintro ⟨v, hadj⟩
    obtain ⟨p⟩ := (congrFun (congrFun hFreach u) v).mpr hadj.reachable
    cases p with | nil => exact hadj.ne rfl | @cons _ w _ hFw _ => exact hFu ⟨w, hFw⟩
  have hG_le_S : 2 * G'.edgeFinsetClassical.card ≤ S.card * Δ'_max := by
    calc 2 * G'.edgeFinsetClassical.card = ∑ u : Fin d, G'.degree u := hG_hand.symm
      _ = ∑ u ∈ S, G'.degree u :=
          (Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ hG_zero u hu).symm
      _ ≤ ∑ _ ∈ S, Δ'_max := Finset.sum_le_sum fun u _ ↦ hdeg u
      _ = S.card * Δ'_max := by simp
  have hedge_bound : G'.edgeFinsetClassical.card ≤ Δ'_max * F.edgeFinsetClassical.card := by
    have hmul : 2 * G'.edgeFinsetClassical.card ≤ 2 * (Δ'_max * F.edgeFinsetClassical.card) :=
      hG_le_S.trans ((Nat.mul_le_mul_right Δ'_max hS_le_F).trans_eq (by ring))
    omega
  refine ⟨⟨F, hFG, hFacyc, hedge_bound⟩, ?_⟩
  let emb : (SimpleGraph.coneGraph F).SpanningTree → (SimpleGraph.coneGraph G').SpanningTree :=
    fun T ↦ ⟨T.toSimpleGraph, T.le.trans (SimpleGraph.coneGraph_mono hFG), T.isTree⟩
  have hdiv : G'.edgeFinsetClassical.card / Δ'_max ≤ F.edgeFinsetClassical.card :=
    (Nat.div_le_div_right hedge_bound).trans_eq (Nat.mul_div_cancel_left _ hΔ)
  calc 2 ^ (G'.edgeFinsetClassical.card / Δ'_max) ≤ 2 ^ F.edgeFinsetClassical.card :=
        Nat.pow_le_pow_right (by omega) hdiv
    _ ≤ Fintype.card (SimpleGraph.coneGraph F).SpanningTree :=
        two_pow_edgeFinset_card_le_card_spanningTree_coneGraph_of_isAcyclic hFacyc
    _ ≤ Fintype.card (SimpleGraph.coneGraph G').SpanningTree := Fintype.card_le_of_injective emb
        fun T₁ T₂ h ↦ by
          have h' : (emb T₁).toSimpleGraph = (emb T₂).toSimpleGraph :=
            congrArg SimpleGraph.SpanningTree.toSimpleGraph h
          exact SimpleGraph.SpanningTree.ext h'

/-! ### 4. Compiling Genuine-Carrier Counterexample Witnesses (`README.md`) -/

/-- Explicit complete bipartite graph `K_{2, 20}` on `Fin 22` (`{0, 1}` vs `{2, ..., 21}`). -/
@[expose] def kTwoTwentyGraph : SimpleGraph (Fin 22) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩
  loopless := ⟨fun u h ↦ by omega⟩

instance : DecidableRel kTwoTwentyGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

private def kTwoTwentyEigenvecMat : Matrix (Fin 22) (Fin 22) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then 1
    else if j.val = 1 then if i.val < 2 then 10 else -1
    else if j.val = 2 then if i.val = 0 then 1 else if i.val = 1 then -1 else 0
    else if i.val = 2 then 1 else if i = j then -1 else 0

private def kTwoTwentyEigenval : Fin 22 → ℝ := fun j ↦
  if j.val = 0 then 1 else if j.val = 1 then 23 else if j.val = 2 then 21 else 3

private lemma kTwoTwenty_lap_mulVec (v : Fin 22 → ℝ) (i : Fin 22) :
    (SimpleGraph.groundedLapMatrix kTwoTwentyGraph (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) *ᵥ v) i =
      if i.val < 2 then 21 * v i - ∑ j ∈ Finset.univ.filter (fun j : Fin 22 ↦ 2 ≤ j.val), v j
      else 3 * v i - (v 0 + v 1) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), SimpleGraph.groundedLapMatrix_apply_same]
  have hoff : (∑ j ∈ Finset.univ.erase i,
      SimpleGraph.groundedLapMatrix kTwoTwentyGraph
        (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) i j * v j) =
      ∑ j ∈ Finset.univ.erase i, if kTwoTwentyGraph.Adj i j then (-v j) else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [SimpleGraph.groundedLapMatrix_apply_of_ne kTwoTwentyGraph
          (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (Finset.ne_of_mem_erase hj).symm,
        SimpleGraph.weightedLapMatrix_apply_of_ne kTwoTwentyGraph
          (fun _ _ ↦ (1 : ℝ)) (Finset.ne_of_mem_erase hj).symm]
      split_ifs <;> ring
  rw [hoff]; split_ifs with hi
  · have hdeg : (∑ k : Fin 22, if kTwoTwentyGraph.Adj k i then (1 : ℝ) else 0) + 1 = 21 := by
      exact_mod_cast (show (∑ k : Fin 22, if kTwoTwentyGraph.Adj k i then 1 else 0) + 1 = 21 by
        fin_cases i <;> simp at hi <;> decide)
    have hsum : (∑ j ∈ Finset.univ.erase i, if kTwoTwentyGraph.Adj i j then (-v j) else 0) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin 22 ↦ 2 ≤ j.val), v j) := by
      rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      fin_cases i <;> simp at hi <;> decide
    rw [hdeg, hsum]; ring
  · have hdeg : (∑ k : Fin 22, if kTwoTwentyGraph.Adj k i then (1 : ℝ) else 0) + 1 = 3 := by
      exact_mod_cast (show (∑ k : Fin 22, if kTwoTwentyGraph.Adj k i then 1 else 0) + 1 = 3 by
        fin_cases i <;> simp at hi <;> decide)
    have hsum : (∑ j ∈ Finset.univ.erase i, if kTwoTwentyGraph.Adj i j then (-v j) else 0) =
        -(v 0 + v 1) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.erase i).filter (fun j : Fin 22 ↦ kTwoTwentyGraph.Adj i j) =
          {0, 1} := by fin_cases i <;> simp at hi <;> decide
      rw [hfilt, Finset.sum_pair (by decide)]; ring
    rw [hdeg, hsum]; ring

private lemma kTwoTwentyEigenvecMat_col0 (j : Fin 22) (hj : j.val = 0) (i : Fin 22) :
    kTwoTwentyEigenvecMat i j = 1 := by
  simp only [kTwoTwentyEigenvecMat, Matrix.of_apply, hj, ↓reduceIte]

private lemma kTwoTwentyEigenvecMat_col1 (j : Fin 22) (hj : j.val = 1) (i : Fin 22) :
    kTwoTwentyEigenvecMat i j = if i.val < 2 then 10 else -1 := by
  simp only [kTwoTwentyEigenvecMat, Matrix.of_apply, hj, one_ne_zero, ↓reduceIte]

private lemma kTwoTwentyEigenvecMat_col2 (j : Fin 22) (hj : j.val = 2) (i : Fin 22) :
    kTwoTwentyEigenvecMat i j = if i.val = 0 then 1 else if i.val = 1 then -1 else 0 := by
  simp only [kTwoTwentyEigenvecMat, Matrix.of_apply, hj, ↓reduceIte]; norm_num

private lemma kTwoTwentyEigenvecMat_col3 {j : Fin 22} (hj : 3 ≤ j.val) (i : Fin 22) :
    kTwoTwentyEigenvecMat i j = if i.val = 2 then 1 else if i = j then -1 else 0 := by
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  have hj2 : j.val ≠ 2 := by omega
  simp only [kTwoTwentyEigenvecMat, Matrix.of_apply, hj0, hj1, hj2, ↓reduceIte]

private lemma sum_ge_two_kTwoTwentyEigenvecMat (j : Fin 22) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin 22 ↦ 2 ≤ k.val), kTwoTwentyEigenvecMat k j) =
      if j.val = 0 then 20 else if j.val = 1 then -20 else 0 := by
  have hcard20 : ((Finset.univ.filter fun k : Fin 22 ↦ 2 ≤ k.val).card : ℝ) = 20 := by
    exact_mod_cast (by decide : (Finset.univ.filter fun k : Fin 22 ↦ 2 ≤ k.val).card = 20)
  by_cases hj0 : j.val = 0
  · rw [Finset.sum_congr rfl (fun k _ ↦ kTwoTwentyEigenvecMat_col0 j hj0 k),
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard20]; simp only [hj0, ↓reduceIte]
  · by_cases hj1 : j.val = 1
    · have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin 22 ↦ 2 ≤ k.val),
          kTwoTwentyEigenvecMat k j = -1 := fun k hk ↦ by
        rw [kTwoTwentyEigenvecMat_col1 j hj1,
          ite_eq_right_iff.mpr (by have := (Finset.mem_filter.mp hk).2; omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcard20]
      simp only [hj1, ↓reduceIte]; norm_num
    · simp only [hj0, hj1, ↓reduceIte]
      by_cases hj2 : j.val = 2
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk2 : 2 ≤ k.val := (Finset.mem_filter.mp hk).2
        rw [kTwoTwentyEigenvecMat_col2 j hj2,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      · have hj3 : 3 ≤ j.val := by omega
        rw [← Finset.add_sum_erase _ _ (by decide : (2 : Fin 22) ∈ Finset.univ.filter (2 ≤ ·.val)),
          ← Finset.add_sum_erase _ _ (show j ∈ (Finset.univ.filter (2 ≤ ·.val)).erase 2 by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ]
            exact ⟨fun h ↦ hj2 (congrArg Fin.val h), trivial, by omega⟩),
          kTwoTwentyEigenvecMat_col3 hj3 2, kTwoTwentyEigenvecMat_col3 hj3 j,
          show (∑ k ∈ ((Finset.univ.filter (2 ≤ ·.val)).erase 2).erase j,
            kTwoTwentyEigenvecMat k j) = 0 from Finset.sum_eq_zero fun k hk ↦ by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hk2 : k ≠ (2 : Fin 22) := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [kTwoTwentyEigenvecMat_col3 hj3 k,
              ite_eq_right_iff.mpr fun h ↦ False.elim (hk2 (Fin.ext (h.trans Fin.val_two.symm))),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hkj h)]]
        simp only [Fin.val_two, hj2, ↓reduceIte]; ring

private lemma kTwoTwenty_lap_mul_eigenvec :
    SimpleGraph.groundedLapMatrix kTwoTwentyGraph (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) *
      kTwoTwentyEigenvecMat =
    kTwoTwentyEigenvecMat * Matrix.diagonal kTwoTwentyEigenval := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  change (SimpleGraph.groundedLapMatrix kTwoTwentyGraph (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) *ᵥ
      fun k ↦ kTwoTwentyEigenvecMat k j) i = kTwoTwentyEigenvecMat i j * kTwoTwentyEigenval j
  rw [kTwoTwenty_lap_mulVec, sum_ge_two_kTwoTwentyEigenvecMat]
  by_cases hj0 : j.val = 0
  · simp only [kTwoTwentyEigenvecMat_col0 j hj0, kTwoTwentyEigenval, hj0, ↓reduceIte]
    split_ifs <;> norm_num
  · by_cases hj1 : j.val = 1
    · simp only [kTwoTwentyEigenvecMat_col1 j hj1, kTwoTwentyEigenval, hj1, ↓reduceIte]
      split_ifs <;> simp_all <;> norm_num
    · by_cases hj2 : j.val = 2
      · simp only [kTwoTwentyEigenvecMat_col2 j hj2, kTwoTwentyEigenval, hj2, ↓reduceIte]
        split_ifs <;> simp_all
      · rcases j with ⟨_ | _ | _ | j', hjlt⟩
        · simp at hj0
        · simp at hj1
        · simp at hj2
        · have hj3 : 3 ≤ (⟨j' + 3, hjlt⟩ : Fin 22).val := by simp
          have hj0' : (0 : Fin 22) ≠ ⟨j' + 3, hjlt⟩ := by intro h; injection h with h'; omega
          have hj1' : (1 : Fin 22) ≠ ⟨j' + 3, hjlt⟩ := by intro h; injection h with h'; omega
          simp only [kTwoTwentyEigenvecMat_col3 hj3 i, kTwoTwentyEigenvecMat_col3 hj3 0,
            kTwoTwentyEigenvecMat_col3 hj3 1, kTwoTwentyEigenval, hj0, hj1, hj2,
            Fin.val_zero, Fin.val_one, hj0', hj1', ↓reduceIte]
          split_ifs <;> simp_all

private lemma kTwoTwentyEigenvecMat_det_ne_zero : kTwoTwentyEigenvecMat.det ≠ 0 := by
  intro hdet; obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow : ∀ i : Fin 22, kTwoTwentyEigenvecMat i 0 * v 0 + kTwoTwentyEigenvecMat i 1 * v 1 +
      kTwoTwentyEigenvecMat i 2 * v 2 +
      ∑ k : Fin 19, kTwoTwentyEigenvecMat i k.succ.succ.succ * v k.succ.succ.succ = 0 := fun i ↦ by
    have h0 := congrFun hv i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0; linarith
  have h01_tail : ∀ r : Fin 22, r.val < 2 →
      (∑ k : Fin 19, kTwoTwentyEigenvecMat r k.succ.succ.succ * v k.succ.succ.succ) = 0 :=
    fun r hr ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [kTwoTwentyEigenvecMat_col3 (by simp)]; split_ifs with h1 h2
      · omega
      · exact absurd (congrArg Fin.val h2) (by simp; omega)
      · ring
  have h2_tail : (∑ k : Fin 19, kTwoTwentyEigenvecMat 2 k.succ.succ.succ * v k.succ.succ.succ) =
      ∑ k : Fin 19, v k.succ.succ.succ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [kTwoTwentyEigenvecMat_col3 (by simp)]; simp
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
  simp only [kTwoTwentyEigenvecMat_col0 0 rfl, kTwoTwentyEigenvecMat_col1 1 rfl,
    kTwoTwentyEigenvecMat_col2 2 rfl, h01_tail 0 (by simp), h01_tail 1 (by simp),
    h2_tail] at h0 h1 h2; norm_num at h0 h1 h2
  have hk_eq : ∀ k : Fin 19, v k.succ.succ.succ = v 0 - v 1 := fun k ↦ by
    have hk := hrow k.succ.succ.succ
    have htail : (∑ m : Fin 19, kTwoTwentyEigenvecMat k.succ.succ.succ m.succ.succ.succ *
        v m.succ.succ.succ) = -v k.succ.succ.succ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp [kTwoTwentyEigenvecMat_col3]
    simp only [kTwoTwentyEigenvecMat_col0 0 rfl, kTwoTwentyEigenvecMat_col1 1 rfl,
      kTwoTwentyEigenvecMat_col2 2 rfl, htail] at hk
    have hk_ge : 3 ≤ k.succ.succ.succ.val := by simp [Fin.val_succ]
    split_ifs at hk <;> first | omega | linarith
  have hsum19 : (∑ k : Fin 19, v k.succ.succ.succ) = 19 * (v 0 - v 1) := by simp [hk_eq]; ring
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  exact hv_ne (funext fun i ↦ Fin.cases hv0 (fun i₁ ↦ Fin.cases hv1 (fun i₂ ↦
    Fin.cases hv2 (fun k ↦ by rw [hk_eq k, hv0, hv1, sub_self]; rfl) i₂) i₁) i)

/-- **Counterexample witness for Corollary 5** (see `README.md`, `## Formalization Notes`): for
`G' = K_{2, 20}` on `22` vertices (`G = coneGraph K_{2, 20}` on `|V| = 23` vertices), `G'` has `40`
edges, maximum degree `Δ_max = 21` in `V \ {i*}`, average degree `Δ_avg = 51 / 11 > 1` with
`(|V| - 1)(Δ_avg - 1)/2 = 40`, yet
`τ(coneGraph K_{2, 20}) = 23 · 21 · 3^19 = 561,372,288,561 < 2^40`, refuting the general lower
bound `τ(G) > 2^{(|V|-1)(Δ_avg - 1)/2}` in Appendix C. -/
theorem erratum_cor_tree_cone_K_2_20_counterexample :
    kTwoTwentyGraph.edgeFinsetClassical.card = 40 ∧
    (∀ u : Fin 22, kTwoTwentyGraph.degree u ≤ 21 - 1) ∧
    (∃ u : Fin 22, kTwoTwentyGraph.degree u = 21 - 1) ∧
    (let Δ_avg : ℝ := (∑ u : Fin 22, ((kTwoTwentyGraph.degree u : ℝ) + 1)) / 22
     Δ_avg = 51 / 11 ∧ 1 < Δ_avg ∧ ((23 : ℝ) - 1) * (Δ_avg - 1) / 2 = 40) ∧
    Fintype.card (SimpleGraph.coneGraph kTwoTwentyGraph).SpanningTree = 561372288561 ∧
    Fintype.card (SimpleGraph.coneGraph kTwoTwentyGraph).SpanningTree < 2 ^ 40 := by
  have havg : (let Δ_avg : ℝ := (∑ u : Fin 22, ((kTwoTwentyGraph.degree u : ℝ) + 1)) / 22
      Δ_avg = 51 / 11 ∧ 1 < Δ_avg ∧ ((23 : ℝ) - 1) * (Δ_avg - 1) / 2 = 40) := by
    dsimp only; rw [show (∑ u : Fin 22, ((kTwoTwentyGraph.degree u : ℝ) + 1)) = 102 by
      exact_mod_cast (by decide : (∑ u : Fin 22, (kTwoTwentyGraph.degree u + 1)) = 102)]
    norm_num
  have hdet_mul :
      (SimpleGraph.groundedLapMatrix kTwoTwentyGraph
        (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))).det * kTwoTwentyEigenvecMat.det =
      kTwoTwentyEigenvecMat.det * (Matrix.diagonal kTwoTwentyEigenval).det := by
    rw [← Matrix.det_mul, kTwoTwenty_lap_mul_eigenvec, Matrix.det_mul]
  rw [Matrix.det_diagonal] at hdet_mul
  simp only [kTwoTwentyEigenval, Fin.prod_univ_succ] at hdet_mul; norm_num at hdet_mul
  have hdet_L :=
    mul_right_cancel₀ kTwoTwentyEigenvecMat_det_ne_zero (hdet_mul.trans (mul_comm _ _))
  have hcard :
      Fintype.card (SimpleGraph.coneGraph kTwoTwentyGraph).SpanningTree = 561372288561 := by
    exact_mod_cast (by rw [← det_groundedLapMatrix_one_eq_card_spanningTree, hdet_L] :
      (Fintype.card (SimpleGraph.coneGraph kTwoTwentyGraph).SpanningTree : ℝ) = 561372288561)
  refine ⟨by rw [SimpleGraph.edgeFinsetClassical_eq_edgeFinset]; decide,
    by decide, ⟨0, by decide⟩, havg, hcard, by rw [hcard]; norm_num⟩

private lemma aeval_fin_one (P : Polynomial ℝ) (a : ℝ) :
    (Polynomial.aeval (!![a]) P) 0 0 = P.eval a := by
  have hpow : ∀ k : ℕ, (!![a] ^ k) 0 0 = a ^ k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, ih, pow_succ]; simp
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, hpow, Polynomial.eval_monomial]

/-- **Counterexample witness for Algorithm 1** (see `README.md`, `## Formalization Notes`): in
Algorithm 1 (Section 3.1), applying the three-term Chebyshev recurrence directly to `A = I - B`
rather than the affine-rescaled matrix `g⁻¹(I - B) = (-(1 - 2δ)⁻¹) I + (2(1 - 2δ)⁻¹)(I - B)`
evaluates `p_n` at `1 - B` instead of `g⁻¹(1 - B)`. On `d = 1`, `B = !![(1 / 2 : ℝ)]` (whose
spectrum `{1 / 2}` lies inside `[δ, 1 - δ] = [1 / 4, 3 / 4]`), `δ = 1 / 4`, `m = 1`, `n = 1`, and
`v = fun _ _ ↦ 1`, the unscaled recurrence output differs from `alg1Estimate B (1 / 4) 1 1 v`. -/
theorem erratum_alg1_unscaled_counterexample :
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
    let v : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    B.PosDef ∧ (1 / 2 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4) ∧
    (1 : ℝ)⁻¹ * ∑ q : Fin 1,
      dotProduct (v q) (chebyshevPolyVecMul (logOneSubChebyshevCoeff (1 / 4) 1) 1 (1 - B) (v q)) ≠
    alg1Estimate B (1 / 4) 1 1 v := by
  dsimp only; let B : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  have hB : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp [B], fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hpos := mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_ne_zero hx0)
    rwa [show star x ⬝ᵥ (B *ᵥ x) = (1 / 2 : ℝ) * (x 0) ^ 2 by
      simp [B, dotProduct, Matrix.mulVec]; ring]
  refine ⟨hB, ⟨by norm_num, by norm_num⟩, ?_⟩
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - affineToInterval (1 / 4) x)
  have h1B : (1 : Matrix (Fin 1) (Fin 1) ℝ) - B = !![(1 / 2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [B]; norm_num
  have hunscaled : (1 : ℝ)⁻¹ * ∑ q : Fin 1,
      dotProduct (fun _ : Fin 1 ↦ (1 : ℝ))
        (chebyshevPolyVecMul (logOneSubChebyshevCoeff (1 / 4) 1) 1 (1 - B) (fun _ ↦ 1)) =
      (chebyshevApproxPoly f 1).eval (1 / 2) := by
    rw [chebyshevPolyVecMul_eq_aeval_mulVec, h1B]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, inv_one, one_mul,
      dotProduct, Matrix.mulVec, mul_one, Finset.sum_const, nsmul_eq_mul]
    simpa [f, logOneSubChebyshevCoeff_def, chebyshevApproxPoly_def] using
      aeval_fin_one (chebyshevApproxPoly f 1) (1 / 2)
  have hscaled : alg1Estimate B (1 / 4) 1 1 (fun _ _ ↦ 1) = (chebyshevApproxPoly f 1).eval 0 := by
    rw [alg1Estimate_eq_hutchinsonSampleEst, ProbabilityTheory.hutchinsonSampleEst_def,
      ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def, h1B]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_mul, mul_one]
    rw [aeval_fin_one, eval_logOneSubChebyshevPoly,
      show intervalToAffine (1 / 4) (1 / 2) = 0 by rw [intervalToAffine_def]; norm_num]
  have hpoly : ∀ x : ℝ, (chebyshevApproxPoly f 1).eval x =
      chebyshevApproxCoeff f 1 0 + x * chebyshevApproxCoeff f 1 1 := fun x ↦ by
    rw [chebyshevApproxPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]; simp [Polynomial.eval_add, Polynomial.eval_smul]; ring
  rw [hunscaled, hscaled, hpoly, hpoly]; intro heq
  have hc1 : chebyshevApproxCoeff f 1 1 = 0 := by linarith
  rw [chebyshevApproxCoeff_succ, Fin.sum_univ_two] at hc1
  have hx0 : Polynomial.Chebyshev.chebyshevZeroNode 1 0 = Real.sqrt 2 / 2 := by
    rw [Polynomial.Chebyshev.chebyshevZeroNode_def,
      show ((2 * ((0 : Fin 2) : ℝ) + 1) * Real.pi) / (2 * ((1 : ℕ) + 1 : ℝ)) = Real.pi / 4 by
        simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one]; ring, Real.cos_pi_div_four]
  have hx1 : Polynomial.Chebyshev.chebyshevZeroNode 1 1 = -(Real.sqrt 2 / 2) := by
    rw [Polynomial.Chebyshev.chebyshevZeroNode_def,
      show ((2 * ((1 : Fin 2) : ℝ) + 1) * Real.pi) / (2 * ((1 : ℕ) + 1 : ℝ)) =
        Real.pi - Real.pi / 4 by simp only [Fin.val_one, Nat.cast_one]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  simp only [Nat.cast_one, show Polynomial.Chebyshev.T ℝ ((0 : ℕ) + 1 : ℤ) = Polynomial.X by simp,
    Polynomial.eval_X, hx0, hx1] at hc1
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hpos : 0 < 1 - affineToInterval (1 / 4) (Real.sqrt 2 / 2) := by
    rw [affineToInterval_def]; linarith
  have hlt : 1 - affineToInterval (1 / 4) (Real.sqrt 2 / 2) <
      1 - affineToInterval (1 / 4) (-(Real.sqrt 2 / 2)) := by
    rw [affineToInterval_def, affineToInterval_def]; linarith
  rcases mul_eq_zero.mp hc1 with h0 | hsum
  · exact absurd h0 (by norm_num)
  · dsimp only [f] at hsum; exact (Real.log_lt_log hpos hlt).ne (by nlinarith)

end Papers.arxiv_1503_06394

end
