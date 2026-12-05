module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Ramezani, "On the signed graphs with two
   distinct eigenvalues", arXiv:1511.03511 (v5), https://arxiv.org/abs/1511.03511v5. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_03511.RamanujanGraphs

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signed Two-Lifts, Characteristic Polynomial Factorization, and Ramanujan Lifts

This module formalizes under standard Lean axioms the second half of Section 4
(*Some Ramanujan graphs*, lines 531–574) of F. Ramezani, *On the signed graphs with two distinct
eigenvalues* (`arXiv:1511.03511v5`), building on `Papers.arxiv_1511_03511.RamanujanGraphs`:

1. **Signed `2`-lift construction and structural properties** (`TwoLiftConstruction`):
   - Fiber involution `fiberFlip : Fin 2 → Fin 2` and the signed `2`-lift graph
     `twoLift G s : SimpleGraph (V × Fin 2)` of a signed simple graph `(G, s)`.
   - Exact fiber-degree preservation `degree_twoLift` and `d`-regularity preservation
     `isRegularOfDegree_twoLift`.
   - Bipartiteness preservation `isBipartiteWith_twoLift`, `isBipartite_twoLift`, and canonical
     sum-fiber redistribution `twoLiftBipartiteEquiv` / `twoLiftBipartiteIso`.
   - Switching invariance up to graph isomorphism `twoLiftSwitchIso` and
     `nonempty_iso_twoLift_of_isSwitchingEquiv`.
2. **Characteristic polynomial and spectrum of a signed `2`-lift** (`TwoLiftSpectrum`):
   - `charpoly_adjMatrix_twoLift`:
     `((twoLift G s).adjMatrix ℝ).charpoly =
       (G.adjMatrix ℝ).charpoly * (signedAdjMatrix G s ℝ).charpoly`.
   - `roots_charpoly_twoLift` and `spectrum_adjMatrix_twoLift`: the eigenvalue multiset (and
     spectrum) of `twoLift G s` is the multiset sum (and union) of those of `A(G)` and `A^s`.
3. **Ramanujan `2`-lift theorem** (`RamanujanTwoLifts`):
   - `adjEigenvalues_twoLift_zero_eq` and the second-eigenvalue upper bound
     `adjEigenvalues_twoLift_one_le_max`:
     `λ₂(twoLift G s) ≤ max (λ₂(G)) (λ₁(A^s))`.
   - `isRamanujanGraph_twoLift` and `isRamanujan_twoLift`: for any `d`-regular Ramanujan graph `G`
     and good signature `s`, `twoLift G s` is a `d`-regular Ramanujan graph.
4. **Explicit `4`-cycle to `8`-cycle lift witness** (`FigureOneExample`):
   - `figureOneGraph` and `figureOneSignature` on `Fin 2 ⊕ Fin 2` (`C_4 = K_{2,2}` signed by
     `hadamardTwo` with three `+1` edges and one `-1` edge), verifying parallel vs. crossed
     fiber edges (`figureOne_parallel_and_crossed_fibers`), connectedness
     (`connected_twoLift_figureOne`), Ramanujan property (`isRamanujanGraph_twoLift_figureOne`),
     and exact characteristic roots (`roots_charpoly_twoLift_figureOne`).

## Main declarations

* `Papers.arxiv_1511_03511.fiberFlip`, `Papers.arxiv_1511_03511.twoLift`,
  `Papers.arxiv_1511_03511.degree_twoLift`,
  `Papers.arxiv_1511_03511.isRegularOfDegree_twoLift`,
  `Papers.arxiv_1511_03511.isBipartiteWith_twoLift`,
  `Papers.arxiv_1511_03511.isBipartite_twoLift`,
  `Papers.arxiv_1511_03511.twoLiftBipartiteEquiv`,
  `Papers.arxiv_1511_03511.twoLiftSwitchIso`
* `Papers.arxiv_1511_03511.finTwoSumEquiv`,
  `Papers.arxiv_1511_03511.charpoly_adjMatrix_twoLift`,
  `Papers.arxiv_1511_03511.roots_charpoly_twoLift`,
  `Papers.arxiv_1511_03511.spectrum_adjMatrix_twoLift`
* `Papers.arxiv_1511_03511.adjEigenvalues_twoLift_zero_eq`,
  `Papers.arxiv_1511_03511.adjEigenvalues_twoLift_one_le_max`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_twoLift`,
  `Papers.arxiv_1511_03511.isRamanujan_twoLift`
* `Papers.arxiv_1511_03511.figureOneGraph`, `Papers.arxiv_1511_03511.figureOneSignature`,
  `Papers.arxiv_1511_03511.figureOne_parallel_and_crossed_fibers`,
  `Papers.arxiv_1511_03511.connected_twoLift_figureOne`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_twoLift_figureOne`,
  `Papers.arxiv_1511_03511.roots_charpoly_twoLift_figureOne`

## Source correspondence

* Section 4 (`main.tex` lines 531–546): `fiberFlip`, `twoLift`, `degree_twoLift`,
  `isRegularOfDegree_twoLift`, `isBipartiteWith_twoLift`, `isBipartite_twoLift`,
  `twoLiftBipartiteEquiv`, `twoLiftSwitchIso`.
* Section 4, Figure 1 (`main.tex` lines 541–559): `figureOneGraph`, `figureOneSignature`,
  `figureOne_parallel_and_crossed_fibers`, `connected_twoLift_figureOne`,
  `isRamanujanGraph_twoLift_figureOne`, `roots_charpoly_twoLift_figureOne`.
* Section 4, Lemma 10 (`\label{eig1}`, `main.tex` lines 568–570): `charpoly_adjMatrix_twoLift`,
  `roots_charpoly_twoLift`, `spectrum_adjMatrix_twoLift`.
* Section 4 (`main.tex` lines 572–574): `adjEigenvalues_twoLift_one_le_max`,
  `isRamanujanGraph_twoLift`, `isRamanujan_twoLift`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### 1. Signed `2`-Lift Definition and Structural Properties -/

section TwoLiftConstruction

/-- The fixed-point-free involution `i ↦ 1 - i` on the two-point fiber `Fin 2`. -/
def fiberFlip : Fin 2 → Fin 2 := fun i ↦ 1 - i

/-- Definitional expansion of `fiberFlip`. -/
theorem fiberFlip_def : fiberFlip = fun i ↦ 1 - i := by rfl

@[simp, grind =] theorem fiberFlip_zero : fiberFlip 0 = 1 := by rfl

@[simp, grind =] theorem fiberFlip_one : fiberFlip 1 = 0 := by rfl

@[simp] theorem fiberFlip_involutive (i : Fin 2) : fiberFlip (fiberFlip i) = i := by
  fin_cases i <;> rfl

/-- `fiberFlip` has no fixed points on `Fin 2`. -/
@[simp] theorem fiberFlip_ne_self (i : Fin 2) : fiberFlip i ≠ i := by fin_cases i <;> decide

@[simp] theorem ne_fiberFlip_self (i : Fin 2) : i ≠ fiberFlip i := (fiberFlip_ne_self i).symm

/-- Every pair of elements in `Fin 2` is either equal or related by `fiberFlip`. -/
theorem eq_or_eq_fiberFlip (i j : Fin 2) : i = j ∨ i = fiberFlip j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fiberFlip_eq_iff (i j : Fin 2) : fiberFlip i = j ↔ i = fiberFlip j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The signed `2`-lift $\tilde{G}_s$ of a simple graph `G` with edge signature
`s : G.EdgeLabeling ℤˣ` on vertex set `V × Fin 2`: `(u, i)` and `(v, j)` are adjacent iff
`G.Adj u v` and either `s(u, v) = 1` with `i = j` (parallel fiber edge) or `s(u, v) = -1` with
`i = fiberFlip j` (crossed fiber edge). -/
def twoLift {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    SimpleGraph (V × Fin 2) where
  Adj p q := ∃ h : G.Adj p.1 q.1,
    (s.get p.1 q.1 h = 1 ∧ p.2 = q.2) ∨ (s.get p.1 q.1 h = -1 ∧ p.2 = fiberFlip q.2)
  symm := ⟨fun p q ⟨h, hsign⟩ ↦ ⟨h.symm, by
    rw [SimpleGraph.EdgeLabeling.get_comm]
    exact hsign.imp (fun ⟨h1, hij⟩ ↦ ⟨h1, hij.symm⟩)
      fun ⟨hneg, hij⟩ ↦ ⟨hneg, (fiberFlip_eq_iff q.2 p.2).mp hij.symm⟩⟩⟩
  loopless := ⟨fun p ⟨h, _⟩ ↦ G.loopless.irrefl p.1 h⟩

/-- Definitional expansion of `twoLift`. -/
theorem twoLift_def {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    twoLift G s =
      { Adj := fun p q ↦ ∃ h : G.Adj p.1 q.1,
          (s.get p.1 q.1 h = 1 ∧ p.2 = q.2) ∨ (s.get p.1 q.1 h = -1 ∧ p.2 = fiberFlip q.2)
        symm := ⟨fun p q ⟨h, hsign⟩ ↦ ⟨h.symm, by
          rw [SimpleGraph.EdgeLabeling.get_comm]
          exact hsign.imp (fun ⟨h1, hij⟩ ↦ ⟨h1, hij.symm⟩)
            fun ⟨hneg, hij⟩ ↦ ⟨hneg, (fiberFlip_eq_iff q.2 p.2).mp hij.symm⟩⟩⟩
        loopless := ⟨fun p ⟨h, _⟩ ↦ G.loopless.irrefl p.1 h⟩ } := by rfl

@[simp, grind =] theorem twoLift_adj {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (u v : V) (i j : Fin 2) :
    (twoLift G s).Adj (u, i) (v, j) ↔ ∃ h : G.Adj u v,
      (s.get u v h = 1 ∧ i = j) ∨ (s.get u v h = -1 ∧ i = fiberFlip j) := by rfl

/-- Same-fiber adjacency in `twoLift G s` corresponds to positive (`+1`) edges of `(G, s)`. -/
@[grind =] theorem twoLift_adj_same_fiber {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (u v : V) (i : Fin 2) :
    (twoLift G s).Adj (u, i) (v, i) ↔ ∃ h : G.Adj u v, s.get u v h = 1 := by simp

/-- Opposite-fiber adjacency in `twoLift G s` corresponds to negative (`-1`) edges of `(G, s)`. -/
@[grind =] theorem twoLift_adj_fiberFlip {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (u v : V) (i : Fin 2) :
    (twoLift G s).Adj (u, i) (v, fiberFlip i) ↔ ∃ h : G.Adj u v, s.get u v h = -1 := by simp

/-- Two vertices in the same fiber `{u} × Fin 2` of `twoLift G s` are never adjacent. -/
theorem not_twoLift_adj_self_fiber {V : Type*} (G : SimpleGraph V)
    (s : G.EdgeLabeling ℤˣ) (u : V) (i j : Fin 2) : ¬(twoLift G s).Adj (u, i) (u, j) := by simp

/-- Decidable adjacency on `twoLift G s` inherited from `[DecidableRel G.Adj]`. -/
instance instDecidableRelTwoLiftAdj {V : Type*} {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ}
    [DecidableRel G.Adj] : DecidableRel (twoLift G s).Adj := fun p q ↦
  decidable_of_iff
    (∃ h : G.Adj p.1 q.1,
      (s.get p.1 q.1 h = 1 ∧ p.2 = q.2) ∨ (s.get p.1 q.1 h = -1 ∧ p.2 = fiberFlip q.2))
    (twoLift_adj G s p.1 q.1 p.2 q.2).symm

/-- Every vertex `(u, i)` in `twoLift G s` has the same degree as its base vertex `u` in `G`. -/
@[simp] theorem degree_twoLift {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    [G.LocallyFinite] [(twoLift G s).LocallyFinite] (u : V) (i : Fin 2) :
    (twoLift G s).degree (u, i) = G.degree u := by
  rw [← (twoLift G s).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun v hv ↦ (v, if s.get u v ((G.mem_neighborFinset u v).mp hv) = 1 then i else fiberFlip i))
    ?_ ?_ ?_
  · intro v hv
    have h : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    rw [SimpleGraph.mem_neighborFinset, twoLift_adj]
    rcases Int.units_eq_one_or (s.get u v h) with hs | hs
    · exact ⟨h, Or.inl ⟨hs, by simp [hs]⟩⟩
    · have hne1 : s.get u v h ≠ 1 := by rw [hs]; decide
      exact ⟨h, Or.inr ⟨hs, by simp [hne1]⟩⟩
  · exact fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1
  · rintro ⟨v, j⟩ hvj
    rw [SimpleGraph.mem_neighborFinset, twoLift_adj] at hvj
    obtain ⟨h, ⟨hs, hij⟩ | ⟨hs, hij⟩⟩ := hvj
    · exact ⟨v, (G.mem_neighborFinset u v).mpr h, by simp [hs, hij]⟩
    · have hne1 : s.get u v h ≠ 1 := by rw [hs]; decide
      exact ⟨v, (G.mem_neighborFinset u v).mpr h, by simp [hne1, hij]⟩

/-- If `G` is `d`-regular, then `twoLift G s` is `d`-regular for every signature `s`. -/
theorem isRegularOfDegree_twoLift {V : Type*} {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ}
    [G.LocallyFinite] [(twoLift G s).LocallyFinite] {d : ℕ} (hReg : G.IsRegularOfDegree d) :
    (twoLift G s).IsRegularOfDegree d := fun ⟨u, i⟩ ↦ (degree_twoLift G s u i).trans (hReg u)

/-- A bipartition `(X, Y)` of `G` lifts to the bipartition `(Prod.fst ⁻¹' X, Prod.fst ⁻¹' Y)` of
`twoLift G s`. -/
theorem isBipartiteWith_twoLift {V : Type*} {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ)
    {X Y : Set V} (hBip : G.IsBipartiteWith X Y) :
    (twoLift G s).IsBipartiteWith (Prod.fst ⁻¹' X) (Prod.fst ⁻¹' Y) :=
  ⟨hBip.1.preimage Prod.fst, fun _ _ ⟨hadj, _⟩ ↦ hBip.2 hadj⟩

/-- Any `2`-lift of a bipartite graph is bipartite. -/
theorem isBipartite_twoLift {V : Type*} {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ)
    (hBip : G.IsBipartite) : (twoLift G s).IsBipartite := by
  obtain ⟨f⟩ := hBip
  exact ⟨{ toFun := fun p ↦ f p.1, map_rel' := fun ⟨hadj, _⟩ ↦ f.map_rel hadj }⟩

/-- Canonical equivalence `(X ⊕ Y) × Fin 2 ≃ (X × Fin 2) ⊕ (Y × Fin 2)` distributing the `Fin 2`
fiber across a disjoint-sum bipartition. -/
def twoLiftBipartiteEquiv (X Y : Type*) : (X ⊕ Y) × Fin 2 ≃ (X × Fin 2) ⊕ (Y × Fin 2) :=
  Equiv.sumProdDistrib X Y (Fin 2)

/-- Definitional expansion of `twoLiftBipartiteEquiv`. -/
theorem twoLiftBipartiteEquiv_def (X Y : Type*) :
    twoLiftBipartiteEquiv X Y = Equiv.sumProdDistrib X Y (Fin 2) := by rfl

@[simp, grind =] theorem twoLiftBipartiteEquiv_inl {X Y : Type*} (x : X) (i : Fin 2) :
    twoLiftBipartiteEquiv X Y (Sum.inl x, i) = Sum.inl (x, i) := by rfl

@[simp, grind =] theorem twoLiftBipartiteEquiv_inr {X Y : Type*} (y : Y) (i : Fin 2) :
    twoLiftBipartiteEquiv X Y (Sum.inr y, i) = Sum.inr (y, i) := by rfl

@[simp, grind =] theorem twoLiftBipartiteEquiv_symm_inl {X Y : Type*} (p : X × Fin 2) :
    (twoLiftBipartiteEquiv X Y).symm (Sum.inl p) = (Sum.inl p.1, p.2) := by rfl

@[simp, grind =] theorem twoLiftBipartiteEquiv_symm_inr {X Y : Type*} (q : Y × Fin 2) :
    (twoLiftBipartiteEquiv X Y).symm (Sum.inr q) = (Sum.inr q.1, q.2) := by rfl

/-- Graph isomorphism transporting `twoLift G s` on `(X ⊕ Y) × Fin 2` along
`twoLiftBipartiteEquiv X Y` to `(X × Fin 2) ⊕ (Y × Fin 2)`. -/
def twoLiftBipartiteIso {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (s : G.EdgeLabeling ℤˣ) :
    twoLift G s ≃g SimpleGraph.comap (twoLiftBipartiteEquiv X Y).symm (twoLift G s) where
  toEquiv := twoLiftBipartiteEquiv X Y
  map_rel_iff' := by rintro ⟨x₁ | y₁, i₁⟩ ⟨x₂ | y₂, i₂⟩ <;> simp

/-- When `G` on `X ⊕ Y` is bipartite across `range Sum.inl` and `range Sum.inr`, transporting
`twoLift G s` along `twoLiftBipartiteEquiv X Y` yields a graph bipartite across `range Sum.inl`
and `range Sum.inr`. -/
theorem isBipartiteWith_comap_twoLiftBipartiteEquiv {X Y : Type*} {G : SimpleGraph (X ⊕ Y)}
    (s : G.EdgeLabeling ℤˣ)
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (SimpleGraph.comap (twoLiftBipartiteEquiv X Y).symm (twoLift G s)).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨by simp [Set.disjoint_iff_forall_ne], ?_⟩
  rintro (p₁ | q₁) (p₂ | q₂) ⟨hadj, _⟩
  · rcases hBip.2 hadj with ⟨_, ⟨y, hy⟩⟩ | ⟨⟨y, hy⟩, _⟩ <;>
      exact False.elim (Sum.inl_ne_inr hy.symm)
  · exact Or.inl ⟨⟨p₁, rfl⟩, ⟨q₂, rfl⟩⟩
  · exact Or.inr ⟨⟨q₁, rfl⟩, ⟨p₂, rfl⟩⟩
  · rcases hBip.2 hadj with ⟨⟨x, hx⟩, _⟩ | ⟨_, ⟨x, hx⟩⟩ <;>
      exact False.elim (Sum.inl_ne_inr hx)

/-- **Switching invariance of `2`-lifts**: switching a signature `s` on `S : Finset V` yields an
isomorphic `2`-lift via `(u, i) ↦ (u, if u ∈ S then fiberFlip i else i)`. -/
noncomputable def twoLiftSwitchIso {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (S : Finset V) : twoLift G (SimpleGraph.switchSet s S) ≃g twoLift G s := by
  classical
  refine
    { toEquiv :=
        { toFun := fun p ↦ (p.1, if p.1 ∈ S then fiberFlip p.2 else p.2)
          invFun := fun p ↦ (p.1, if p.1 ∈ S then fiberFlip p.2 else p.2)
          left_inv := fun ⟨u, i⟩ ↦ by by_cases hu : u ∈ S <;> simp [hu]
          right_inv := fun ⟨u, i⟩ ↦ by by_cases hu : u ∈ S <;> simp [hu] }
      map_rel_iff' := ?_ }
  rintro ⟨u, i⟩ ⟨v, j⟩
  simp only [Equiv.coe_fn_mk, twoLift_adj]
  refine exists_congr fun h ↦ ?_
  rw [SimpleGraph.switchSet_get]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    rcases Int.units_eq_one_or (s.get u v h) with hs | hs <;>
    fin_cases i <;> fin_cases j <;> simp [hu, hv, hs]

@[grind =] theorem twoLiftSwitchIso_apply {V : Type*} (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (S : Finset V) (u : V) (i : Fin 2) [Decidable (u ∈ S)] :
    twoLiftSwitchIso G s S (u, i) = (u, if u ∈ S then fiberFlip i else i) := by
  unfold twoLiftSwitchIso; change (u, _) = _; split_ifs <;> rfl

/-- Switching-equivalent signatures produce isomorphic `2`-lifts. -/
theorem nonempty_iso_twoLift_of_isSwitchingEquiv {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s s' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv s s') :
    Nonempty (twoLift G s ≃g twoLift G s') := by
  obtain ⟨S, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  exact ⟨(twoLiftSwitchIso G s S).symm⟩

end TwoLiftConstruction

/-! ### 2. Characteristic Polynomial and Spectrum of a `2`-Lift (Lemma 10) -/

section TwoLiftSpectrum

/-- Canonical equivalence `V × Fin 2 ≃ V ⊕ V` identifying fiber `0` with `Sum.inl` and fiber `1`
with `Sum.inr`. -/
def finTwoSumEquiv (V : Type*) : V × Fin 2 ≃ V ⊕ V where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun | Sum.inl u => (u, 0) | Sum.inr u => (u, 1)
  left_inv := fun ⟨_, i⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ by cases x <;> rfl

/-- Definitional expansion of `finTwoSumEquiv`. -/
theorem finTwoSumEquiv_def (V : Type*) :
    finTwoSumEquiv V =
      { toFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        invFun := fun x ↦ match x with | Sum.inl u => (u, 0) | Sum.inr u => (u, 1)
        left_inv := fun ⟨_, i⟩ ↦ by fin_cases i <;> rfl
        right_inv := fun x ↦ by cases x <;> rfl } := by rfl

@[simp, grind =] theorem finTwoSumEquiv_zero {V : Type*} (u : V) :
    finTwoSumEquiv V (u, 0) = Sum.inl u := by rfl

@[simp, grind =] theorem finTwoSumEquiv_one {V : Type*} (u : V) :
    finTwoSumEquiv V (u, 1) = Sum.inr u := by rfl

@[simp, grind =] theorem finTwoSumEquiv_symm_inl {V : Type*} (u : V) :
    (finTwoSumEquiv V).symm (Sum.inl u) = (u, 0) := by rfl

@[simp, grind =] theorem finTwoSumEquiv_symm_inr {V : Type*} (u : V) :
    (finTwoSumEquiv V).symm (Sum.inr u) = (u, 1) := by rfl

private lemma charpoly_fromBlocks_symm_real {W : Type*} [Fintype W] [DecidableEq W]
    (A B : Matrix W W ℝ) :
    (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
  let M : Matrix (W ⊕ W) (W ⊕ W) ℝ := Matrix.fromBlocks A B B A
  let P : Matrix (W ⊕ W) (W ⊕ W) ℝ := Matrix.fromBlocks 1 1 1 (-1)
  let h : Matrix W W ℝ := (1 / 2 : ℝ) • (1 : Matrix W W ℝ)
  let Q : Matrix (W ⊕ W) (W ⊕ W) ℝ := Matrix.fromBlocks h h h (-h)
  have hh_add : h + h = (1 : Matrix W W ℝ) := by dsimp only [h]; rw [← add_smul]; norm_num
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.neg_mul, neg_neg, hh_add, add_neg_cancel,
      Matrix.fromBlocks_one]
  have hQMP : Q * (M * P) = Matrix.fromBlocks (A + B) 0 0 (A - B) := by
    dsimp only [Q, M, P]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg]
    have h11 : h * (A + B) + h * (B + A) = A + B := by
      dsimp only [h]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, add_comm B A,
        ← add_smul]; norm_num
    have h12 : h * (A - B) + h * (B - A) = 0 := by
      dsimp only [h]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, ← smul_add]
      rw [show A - B + (B - A) = 0 by abel, smul_zero]
    have h21 : h * (A + B) + -h * (B + A) = 0 := by
      rw [Matrix.neg_mul, add_comm B A, add_neg_cancel]
    have h22 : h * (A - B) + -h * (B - A) = A - B := by
      rw [show -h * (B - A) = h * (A - B) by rw [Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]]
      dsimp only [h]; rw [Matrix.smul_mul, Matrix.one_mul, ← add_smul]; norm_num
    rw [h11, h12, h21, h22]
  have hchar : (Q * (M * P)).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  rw [← hchar, hQMP, Matrix.charpoly_fromBlocks_zero₁₂]

/-- **Characteristic polynomial of a signed `2`-lift** (Liu–Peyerimhoff–Vdovina): the real
characteristic polynomial of `twoLift G s` factors as the product of the characteristic
polynomials of `G.adjMatrix ℝ` and `signedAdjMatrix G s ℝ`. -/
theorem charpoly_adjMatrix_twoLift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.EdgeLabeling ℤˣ) :
    ((twoLift G s).adjMatrix ℝ).charpoly =
      (G.adjMatrix ℝ).charpoly * (signedAdjMatrix G s ℝ).charpoly := by
  let Apos : Matrix V V ℝ :=
    Matrix.of fun u v ↦ if h : G.Adj u v then (if s.get u v h = 1 then 1 else 0) else 0
  let Aneg : Matrix V V ℝ :=
    Matrix.of fun u v ↦ if h : G.Adj u v then (if s.get u v h = -1 then 1 else 0) else 0
  have hreind : Matrix.reindex (finTwoSumEquiv V) (finTwoSumEquiv V) ((twoLift G s).adjMatrix ℝ) =
      Matrix.fromBlocks Apos Aneg Aneg Apos := by
    ext (u | u) (v | v) <;>
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finTwoSumEquiv_symm_inl,
          finTwoSumEquiv_symm_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, SimpleGraph.adjMatrix_apply,
          twoLift_adj, Apos, Aneg, Matrix.of_apply]
        by_cases h : G.Adj u v <;> simp [h]
  have hadd : Apos + Aneg = G.adjMatrix ℝ := by
    ext u v
    simp only [Matrix.add_apply, Apos, Aneg, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
    by_cases h : G.Adj u v
    · rcases Int.units_eq_one_or (s.get u v h) with hs | hs <;> simp [h, hs]
    · simp [h]
  have hsub : Apos - Aneg = signedAdjMatrix G s ℝ := by
    ext u v; simp only [Matrix.sub_apply, Apos, Aneg, Matrix.of_apply]
    by_cases h : G.Adj u v
    · rw [signedAdjMatrix_apply_of_adj s ℝ h]
      rcases Int.units_eq_one_or (s.get u v h) with hs | hs <;> norm_num [h, hs]
    · rw [signedAdjMatrix_apply_of_not_adj s ℝ h]; simp [h]
  rw [← Matrix.charpoly_reindex (finTwoSumEquiv V) ((twoLift G s).adjMatrix ℝ), hreind,
    charpoly_fromBlocks_symm_real, hadd, hsub]

/-- **Eigenvalue multiset of a signed `2`-lift**: the multiset of characteristic roots of
`twoLift G s` is the multiset sum of the characteristic roots of `G.adjMatrix ℝ` and
`signedAdjMatrix G s ℝ`. -/
theorem roots_charpoly_twoLift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.EdgeLabeling ℤˣ) :
    ((twoLift G s).adjMatrix ℝ).charpoly.roots =
      (G.adjMatrix ℝ).charpoly.roots + (signedAdjMatrix G s ℝ).charpoly.roots := by
  rw [charpoly_adjMatrix_twoLift, Polynomial.roots_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]

/-- **Spectrum of a signed `2`-lift**: the real spectrum of `(twoLift G s).adjMatrix ℝ` is the
union of the spectra of `G.adjMatrix ℝ` and `signedAdjMatrix G s ℝ`. -/
theorem spectrum_adjMatrix_twoLift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.EdgeLabeling ℤˣ) :
    spectrum ℝ ((twoLift G s).adjMatrix ℝ) =
      spectrum ℝ (G.adjMatrix ℝ) ∪ spectrum ℝ (signedAdjMatrix G s ℝ) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_mem_roots_charpoly, roots_charpoly_twoLift, Multiset.mem_add,
    Set.mem_union]

end TwoLiftSpectrum

/-! ### 3. Ramanujan `2`-Lift Theorem -/

section RamanujanTwoLifts

/-- If `G` is `d`-regular on a nonempty finite vertex set `V`, the top adjacency eigenvalue of
`twoLift G s` equals `d`. -/
theorem adjEigenvalues_twoLift_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (s : G.EdgeLabeling ℤˣ) {d : ℕ}
    (hReg : G.IsRegularOfDegree d) (hne : 0 < Fintype.card V) :
    (twoLift G s).adjEigenvalues ⟨0, by simp [Fintype.card_prod]; omega⟩ = (d : ℝ) :=
  adjEigenvalues_zero_eq_of_isRegularOfDegree (isRegularOfDegree_twoLift hReg) _

/-- **Second-eigenvalue bound for a signed `2`-lift**: on any finite graph `G` with `|V| ≥ 2`,
the second largest adjacency eigenvalue of `twoLift G s` is at most
`max (G.adjEigenvalues 1) (signedEigenvalues G s 0)`. -/
theorem adjEigenvalues_twoLift_one_le_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.EdgeLabeling ℤˣ)
    (hcard : 2 ≤ Fintype.card V) :
    (twoLift G s).adjEigenvalues ⟨1, by simp [Fintype.card_prod]; omega⟩ ≤
      max (G.adjEigenvalues ⟨1, hcard⟩) (signedEigenvalues G s ⟨0, by omega⟩) := by
  classical
  let B : ℝ := max (G.adjEigenvalues ⟨1, hcard⟩) (signedEigenvalues G s ⟨0, by omega⟩)
  change (twoLift G s).adjEigenvalues ⟨1, _⟩ ≤ B
  by_contra! hgt
  have hcardL : 2 ≤ Fintype.card (V × Fin 2) := by simp [Fintype.card_prod]; omega
  let i₀ : Fin (Fintype.card (V × Fin 2)) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card (V × Fin 2)) := ⟨1, by omega⟩
  have hge2 : 2 ≤ Multiset.countP (fun x ↦ B < x) ((twoLift G s).adjMatrix ℝ).charpoly.roots := by
    rw [(twoLift G s).roots_charpoly_adjMatrix_real, Multiset.countP_map]
    change 2 ≤ (Finset.univ.filter fun i ↦ B < (twoLift G s).adjEigenvalues i).val.card
    rw [← Finset.card_def]
    have hsub : ({i₀, i₁} : Finset (Fin (Fintype.card (V × Fin 2)))) ⊆
        Finset.univ.filter fun i ↦ B < (twoLift G s).adjEigenvalues i := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi1
      · exact hgt.trans_le ((twoLift G s).adjEigenvalues_antitone
          (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
      · rw [Finset.mem_singleton.mp hi1]; exact hgt
    have hpair : ({i₀, i₁} : Finset (Fin (Fintype.card (V × Fin 2)))).card = 2 :=
      Finset.card_pair (Fin.ne_of_val_ne (by simp [i₀, i₁]))
    exact hpair.symm.trans_le (Finset.card_le_card hsub)
  have hle1 : Multiset.countP (fun x ↦ B < x) (G.adjMatrix ℝ).charpoly.roots ≤ 1 := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.countP_map]
    change (Finset.univ.filter fun i ↦ B < G.adjEigenvalues i).val.card ≤ 1
    rw [← Finset.card_def]
    have hsub : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ B < G.adjEigenvalues i) ⊆
        {⟨0, by omega⟩} := by
      intro i hi
      rw [Finset.mem_singleton]
      by_contra hne0
      have h1le : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ i :=
        Fin.le_iff_val_le_val.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0))
      have hi_le : G.adjEigenvalues i ≤ B :=
        (G.adjEigenvalues_antitone h1le).trans (le_max_left _ _)
      linarith [(Finset.mem_filter.mp hi).2]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  have heq0 : Multiset.countP (fun x ↦ B < x) (signedAdjMatrix G s ℝ).charpoly.roots = 0 := by
    rw [Multiset.countP_eq_zero]
    intro x hx
    rw [roots_charpoly_signedAdjMatrix_real, Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have h0le : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ i :=
      Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    have hi_le : signedEigenvalues G s i ≤ B :=
      (signedEigenvalues_antitone G s h0le).trans (le_max_right _ _)
    exact not_lt.mpr hi_le
  rw [roots_charpoly_twoLift, Multiset.countP_add, heq0, add_zero] at hge2
  omega

/-- **Ramanujan `2`-lift theorem** (Bilu–Linial; Marcus–Spielman–Srivastava): if `G` is a
`d`-regular Ramanujan graph and `s` is a good signature of `G` for degree `d`, then `twoLift G s`
is a `d`-regular Ramanujan graph. -/
theorem isRamanujanGraph_twoLift {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : G.EdgeLabeling ℤˣ} {d : ℕ} (hRam : IsRamanujanGraph G d)
    (hGood : IsGoodSignature G d s) : IsRamanujanGraph (twoLift G s) d := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨hcard, hd1, hReg, hlam1⟩ := isRamanujanGraph_iff.mp hRam
  obtain ⟨_, _, hsig0⟩ := isGoodSignature_iff.mp hGood
  refine isRamanujanGraph_iff.mpr
    ⟨by simp [Fintype.card_prod]; omega, hd1, isRegularOfDegree_twoLift hReg, ?_⟩
  exact (adjEigenvalues_twoLift_one_le_max G s hcard).trans (max_le hlam1 hsig0)

/-- Forgetful `IsRamanujan` corollary of `isRamanujanGraph_twoLift`. -/
theorem isRamanujan_twoLift {V : Type*} [Fintype V] {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ}
    {d : ℕ} (hRam : IsRamanujanGraph G d) (hGood : IsGoodSignature G d s) :
    IsRamanujan (twoLift G s) :=
  (isRamanujanGraph_twoLift hRam hGood).isRamanujan

end RamanujanTwoLifts

/-! ### 4. Figure 1 Faithful Formalization (`C_4` to `C_8` Signed `2`-Lift) -/

section FigureOneExample

/-- The `4`-vertex complete bipartite cycle graph `K_{2,2} = C_4` on `Fin 2 ⊕ Fin 2` induced by
`hadamardTwo`. -/
@[expose]
def figureOneGraph : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  bipartiteSignedGraphOfMatrix hadamardTwo

/-- Definitional expansion of `figureOneGraph`. -/
theorem figureOneGraph_def : figureOneGraph = bipartiteSignedGraphOfMatrix hadamardTwo := by rfl

/-- The canonical edge signature on `figureOneGraph` induced by `hadamardTwo`, with three `+1`
edges `(.inl 0, .inr 0)`, `(.inl 0, .inr 1)`, `(.inl 1, .inr 0)` and one `-1` edge
`(.inl 1, .inr 1)`. -/
@[expose]
noncomputable def figureOneSignature : figureOneGraph.EdgeLabeling ℤˣ :=
  bipartiteSignatureOfMatrix hadamardTwo

/-- Definitional expansion of `figureOneSignature`. -/
theorem figureOneSignature_def : figureOneSignature = bipartiteSignatureOfMatrix hadamardTwo := by
  rfl

/-- Constructive decidability of adjacency on `figureOneGraph`. -/
instance instDecidableRelFigureOneGraphAdj : DecidableRel figureOneGraph.Adj := fun u v ↦
  match u, v with
  | .inl i₁, .inl i₂ => isFalse (bipartiteSignedGraphOfMatrix_adj_inl_inl hadamardTwo i₁ i₂)
  | .inl i, .inr j => isTrue (by
      rw [figureOneGraph_def, bipartiteSignedGraphOfMatrix_adj_inl_inr]
      fin_cases i <;> fin_cases j <;> simp [hadamardTwo_apply])
  | .inr j, .inl i => isTrue (by
      rw [figureOneGraph_def, bipartiteSignedGraphOfMatrix_adj_inr_inl]
      fin_cases i <;> fin_cases j <;> simp [hadamardTwo_apply])
  | .inr j₁, .inr j₂ => isFalse (bipartiteSignedGraphOfMatrix_adj_inr_inr hadamardTwo j₁ j₂)

private lemma figureOne_adj_inl_inr (i j : Fin 2) :
    figureOneGraph.Adj (Sum.inl i) (Sum.inr j) := by
  rw [figureOneGraph_def, bipartiteSignedGraphOfMatrix_adj_inl_inr]
  fin_cases i <;> fin_cases j <;> simp [hadamardTwo_apply]

private lemma figureOneSignature_get_inl_inr (i j : Fin 2)
    (h : figureOneGraph.Adj (Sum.inl i) (Sum.inr j)) :
    figureOneSignature.get (Sum.inl i) (Sum.inr j) h =
      if i = 1 ∧ j = 1 then -1 else 1 := by
  classical
  refine (bipartiteSignatureOfMatrix_get_inl_inr hadamardTwo i j h).trans ?_
  fin_cases i <;> fin_cases j <;> norm_num [hadamardTwo_apply]

/-- Explicit fiber-edge verification on `twoLift figureOneGraph figureOneSignature`: the three
positive edges `(.inl 0, .inr 0)`, `(.inl 0, .inr 1)`, `(.inl 1, .inr 0)` lift to parallel fiber
pairs, while the unique negative edge `(.inl 1, .inr 1)` lifts to crossed fiber pairs. -/
theorem figureOne_parallel_and_crossed_fibers :
    let L := twoLift figureOneGraph figureOneSignature
    (L.Adj (.inl 0, 0) (.inr 0, 0) ∧ L.Adj (.inl 0, 1) (.inr 0, 1) ∧
      ¬L.Adj (.inl 0, 0) (.inr 0, 1) ∧ ¬L.Adj (.inl 0, 1) (.inr 0, 0)) ∧
    (L.Adj (.inl 0, 0) (.inr 1, 0) ∧ L.Adj (.inl 0, 1) (.inr 1, 1) ∧
      ¬L.Adj (.inl 0, 0) (.inr 1, 1) ∧ ¬L.Adj (.inl 0, 1) (.inr 1, 0)) ∧
    (L.Adj (.inl 1, 0) (.inr 0, 0) ∧ L.Adj (.inl 1, 1) (.inr 0, 1) ∧
      ¬L.Adj (.inl 1, 0) (.inr 0, 1) ∧ ¬L.Adj (.inl 1, 1) (.inr 0, 0)) ∧
    (L.Adj (.inl 1, 0) (.inr 1, 1) ∧ L.Adj (.inl 1, 1) (.inr 1, 0) ∧
      ¬L.Adj (.inl 1, 0) (.inr 1, 0) ∧ ¬L.Adj (.inl 1, 1) (.inr 1, 1)) := by
  have hadj := figureOne_adj_inl_inr
  simp only [twoLift_adj, figureOneSignature_get_inl_inr]
  refine ⟨⟨⟨hadj 0 0, by decide⟩, ⟨hadj 0 0, by decide⟩, by rintro ⟨_, h⟩; revert h; decide,
      by rintro ⟨_, h⟩; revert h; decide⟩,
    ⟨⟨hadj 0 1, by decide⟩, ⟨hadj 0 1, by decide⟩, by rintro ⟨_, h⟩; revert h; decide,
      by rintro ⟨_, h⟩; revert h; decide⟩,
    ⟨⟨hadj 1 0, by decide⟩, ⟨hadj 1 0, by decide⟩, by rintro ⟨_, h⟩; revert h; decide,
      by rintro ⟨_, h⟩; revert h; decide⟩,
    ⟨⟨hadj 1 1, by decide⟩, ⟨hadj 1 1, by decide⟩, by rintro ⟨_, h⟩; revert h; decide,
      by rintro ⟨_, h⟩; revert h; decide⟩⟩

/-- The `8`-vertex signed `2`-lift `twoLift figureOneGraph figureOneSignature` (isomorphic to the
`8`-cycle `C_8`) is connected. -/
theorem connected_twoLift_figureOne : (twoLift figureOneGraph figureOneSignature).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨⟨he00_0, he00_1, _, _⟩, ⟨he01_0, he01_1, _, _⟩, ⟨he10_0, he10_1, _, _⟩,
    ⟨he11_01, _, _, _⟩⟩ := figureOne_parallel_and_crossed_fibers
  refine ⟨(.inl 0, 0), ?_⟩
  have hr_l0_0 : (twoLift figureOneGraph figureOneSignature).Reachable (.inl 0, 0) (.inl 0, 0) :=
    SimpleGraph.Reachable.refl _
  have hr_r0_0 := he00_0.reachable
  have hr_r1_0 := he01_0.reachable
  have hr_l1_0 := hr_r0_0.trans he10_0.symm.reachable
  have hr_r1_1 := hr_l1_0.trans he11_01.reachable
  have hr_l0_1 := hr_r1_1.trans he01_1.symm.reachable
  have hr_r0_1 := hr_l0_1.trans he00_1.reachable
  have hr_l1_1 := hr_r0_1.trans he10_1.symm.reachable
  rintro ⟨i | j, k⟩ <;> [fin_cases i; fin_cases j] <;> fin_cases k
  · exact hr_l0_0
  · exact hr_l0_1
  · exact hr_l1_0
  · exact hr_l1_1
  · exact hr_r0_0
  · exact hr_r0_1
  · exact hr_r1_0
  · exact hr_r1_1

/-- `twoLift figureOneGraph figureOneSignature` is a `2`-regular Ramanujan graph on `8`
vertices. -/
theorem isRamanujanGraph_twoLift_figureOne :
    IsRamanujanGraph (twoLift figureOneGraph figureOneSignature) 2 := by
  let hSymm := isZeroDiagSignedSymm_bipartiteBlockMatrix
    isOrthogonalSignedWith_hadamardTwo.entry_dichotomy
  have hG_eq : figureOneGraph = groundGraphOfMatrix (bipartiteBlockMatrix hadamardTwo) hSymm := by
    ext (i₁ | j₁) (i₂ | j₂) <;>
      simp [figureOneGraph_def, groundGraphOfMatrix_adj]
  have hRamG : IsRamanujanGraph figureOneGraph 2 :=
    hG_eq ▸ isRamanujanGraph_and_isGoodSignature_bipartiteBlockMatrix_hadamardTwo.1
  have hOrthGs : IsOrthogonalSignedWith 2
      (signedAdjMatrix figureOneGraph figureOneSignature ℝ) := by
    change IsOrthogonalSignedWith 2
      (signedAdjMatrix (bipartiteSignedGraphOfMatrix hadamardTwo)
        (bipartiteSignatureOfMatrix hadamardTwo) ℝ)
    rw [signedAdjMatrix_bipartiteSignedGraphOfMatrix
      isOrthogonalSignedWith_hadamardTwo.entry_dichotomy]
    exact isOrthogonalSignedWith_hadamardTwo.isOrthogonalSignedWith_bipartiteBlockMatrix
  have hGood : IsGoodSignature figureOneGraph 2 figureOneSignature := by
    refine isGoodSignature_iff.mpr ⟨by decide, by decide, ?_⟩
    rw [hOrthGs.signedEigenvalues_zero_eq_sqrt]
    exact sqrt_le_two_mul_sqrt_sub_one (by decide)
  exact isRamanujanGraph_twoLift hRamG hGood

/-- Exact characteristic-root multiset of `twoLift figureOneGraph figureOneSignature`:
`{2, -2} + 2 • {√2} + 2 • {-√2} + 2 • {0}` (the spectrum of the `8`-cycle `C_8`). -/
theorem roots_charpoly_twoLift_figureOne :
    ((twoLift figureOneGraph figureOneSignature).adjMatrix ℝ).charpoly.roots =
      ({2, -2} : Multiset ℝ) + 2 • {Real.sqrt 2} + 2 • {-Real.sqrt 2} + 2 • {0} := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hadj_block : figureOneGraph.adjMatrix ℝ = Matrix.fromBlocks 0 J J 0 := by
    ext (i₁ | j₁) (i₂ | j₂)
    · simp [SimpleGraph.adjMatrix_apply, figureOneGraph_def]
    · simp [SimpleGraph.adjMatrix_apply, figureOne_adj_inl_inr i₁ j₂, J]
    · simp [SimpleGraph.adjMatrix_apply, (figureOne_adj_inl_inr i₂ j₁).symm, J]
    · simp [SimpleGraph.adjMatrix_apply, figureOneGraph_def]
  have hcharJ : J.charpoly = (Polynomial.X - Polynomial.C 2) * Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.zero_eq_one_iff,
      Nat.succ_ne_self, not_false_eq_true, one_ne_zero, J, Matrix.of_apply, map_one, map_ofNat]
    ring
  have hcharNegJ : (-J).charpoly = (Polynomial.X - Polynomial.C (-2)) * Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.zero_eq_one_iff,
      Nat.succ_ne_self, not_false_eq_true, one_ne_zero, Matrix.neg_apply, J, Matrix.of_apply,
      map_neg, map_one, map_ofNat]
    ring
  have hrootsG : (figureOneGraph.adjMatrix ℝ).charpoly.roots =
      ({2, -2} : Multiset ℝ) + 2 • {0} := by
    rw [hadj_block, charpoly_fromBlocks_symm_real, zero_add, zero_sub, hcharJ, hcharNegJ]
    have hfac : (Polynomial.X - Polynomial.C (2 : ℝ)) * Polynomial.X *
        ((Polynomial.X - Polynomial.C (-2 : ℝ)) * Polynomial.X) =
        (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ)) *
          Polynomial.X ^ 2 := by ring
    rw [hfac, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (pow_ne_zero 2 Polynomial.X_ne_zero)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
      Polynomial.roots_X]
    rfl
  have hrootsS : (signedAdjMatrix figureOneGraph figureOneSignature ℝ).charpoly.roots =
      2 • {Real.sqrt 2} + 2 • {-Real.sqrt 2} := by
    change (signedAdjMatrix (bipartiteSignedGraphOfMatrix hadamardTwo)
      (bipartiteSignatureOfMatrix hadamardTwo) ℝ).charpoly.roots = _
    rw [signedAdjMatrix_bipartiteSignedGraphOfMatrix
        isOrthogonalSignedWith_hadamardTwo.entry_dichotomy,
      isOrthogonalSignedWith_hadamardTwo.roots_charpoly_bipartiteBlockMatrix,
      Fintype.card_fin, Nat.cast_ofNat, ← Multiset.nsmul_singleton, ← Multiset.nsmul_singleton]
  rw [roots_charpoly_twoLift, hrootsG, hrootsS]
  abel

end FigureOneExample

end Papers.arxiv_1511_03511
