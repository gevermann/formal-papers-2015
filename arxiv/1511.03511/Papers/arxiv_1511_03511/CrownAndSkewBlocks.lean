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

public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Papers.arxiv_1511_03511.BipartiteComplRamanujan
public import Papers.arxiv_1511_03511.OrthogonalConstructions

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Sylvester–Hadamard Towers, Crown Graph Spectra, and Skew Conference Blocks

This module formalizes under standard Lean axioms the infinite Hadamard family, complete bipartite
and crown-graph adjacency spectra, skew conference block matrices on `(k C_4)_b^c`, and the
non-bipartite Paley conference witness supporting Section 1 and Section 4 of F. Ramezani,
*On the signed graphs with two distinct eigenvalues* (`arXiv:1511.03511v5`):

1. **Complete bipartite spectra and the Sylvester–Hadamard tower**:
   - `bipartiteSignedGraphOfMatrix_of_isHadamard`, `roots_charpoly_completeBipartiteGraph`, and
     `isRamanujanGraph_completeBipartiteGraph`.
   - `sylvesterHadamard`, `isHadamard_sylvesterHadamard`, and
     `isOrthogonalSignedWith_sylvesterHadamard`.
2. **Crown graphs `crownGraph n` ($K_{n,n} \setminus M$) and conference-matrix ground graphs**:
   - `crownGraph`, `crownGraphFinIso` (bridging to `SimpleGraph.crownGraph p` on `Fin 2 × Fin p`),
     `bipartiteSignedGraphOfMatrix_of_isConferenceMatrix`, `isRegularOfDegree_crownGraph`,
     `roots_charpoly_crownGraph`, `isRamanujanGraph_crownGraph`,
     `isRamanujanGraph_simpleGraphCrownGraph`, `connected_crownGraph`, and the `n = 2` boundary
     sharpness `not_isRamanujan_crownGraph_fin_two`.
3. **Skew conference block matrices on `(k C_4)_b^c` and the order-`6` Paley witness**:
   - `conferenceSkewBlock` and `IsConferenceMatrix.isOrthogonalSignedWith_conferenceSkewBlock`
     (valid for every conference matrix `Co`, without symmetry or antisymmetry assumptions).
   - `finProdTwoEquivSum`, `disjointFourCyclesComplIso`, `rowThreeSignature`,
     `roots_charpoly_signedAdjMatrix_rowThreeSignature`, and `isGoodSignature_rowThreeSignature`.
   - `isZeroDiagSignedSymm_paleyConferenceSix`, `groundGraphOfMatrix_paleyConferenceSix`, and
     `isRamanujanGraph_and_isGoodSignature_paleyConferenceSix`.

## Main declarations

* `Papers.arxiv_1511_03511.bipartiteSignedGraphOfMatrix_of_isHadamard`,
  `Papers.arxiv_1511_03511.roots_charpoly_completeBipartiteGraph`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_completeBipartiteGraph`,
  `Papers.arxiv_1511_03511.sylvesterHadamard`,
  `Papers.arxiv_1511_03511.isHadamard_sylvesterHadamard`,
  `Papers.arxiv_1511_03511.isOrthogonalSignedWith_sylvesterHadamard`
* `Papers.arxiv_1511_03511.crownGraph`,
  `Papers.arxiv_1511_03511.crownGraphFinIso`,
  `Papers.arxiv_1511_03511.bipartiteSignedGraphOfMatrix_of_isConferenceMatrix`,
  `Papers.arxiv_1511_03511.isRegularOfDegree_crownGraph`,
  `Papers.arxiv_1511_03511.roots_charpoly_crownGraph`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_crownGraph`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_simpleGraphCrownGraph`,
  `Papers.arxiv_1511_03511.connected_crownGraph`,
  `Papers.arxiv_1511_03511.not_isRamanujan_crownGraph_fin_two`
* `Papers.arxiv_1511_03511.conferenceSkewBlock`,
  `Papers.arxiv_1511_03511.IsConferenceMatrix.isOrthogonalSignedWith_conferenceSkewBlock`,
  `Papers.arxiv_1511_03511.finProdTwoEquivSum`,
  `Papers.arxiv_1511_03511.disjointFourCyclesComplIso`,
  `Papers.arxiv_1511_03511.rowThreeSignature`,
  `Papers.arxiv_1511_03511.roots_charpoly_signedAdjMatrix_rowThreeSignature`,
  `Papers.arxiv_1511_03511.isGoodSignature_rowThreeSignature`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_and_isGoodSignature_paleyConferenceSix`

## Source correspondence

* Section 1 (`main.tex` lines 152–153) & Section 4 Summary Table Row 1 (`main.tex` lines 575–582):
  `bipartiteSignedGraphOfMatrix_of_isHadamard`, `roots_charpoly_completeBipartiteGraph`,
  `isRamanujanGraph_completeBipartiteGraph`, `sylvesterHadamard`,
  `isHadamard_sylvesterHadamard`, `isOrthogonalSignedWith_sylvesterHadamard`.
* Section 4, Proposition 4 (`main.tex` lines 474–485):
  `isZeroDiagSignedSymm_paleyConferenceSix`, `groundGraphOfMatrix_paleyConferenceSix`,
  `isRamanujanGraph_and_isGoodSignature_paleyConferenceSix`.
* Section 4 Summary Table Row 2 (`main.tex` lines 575–583):
  `crownGraph`, `bipartiteSignedGraphOfMatrix_of_isConferenceMatrix`,
  `isRegularOfDegree_crownGraph`, `roots_charpoly_crownGraph`, `isRamanujanGraph_crownGraph`,
  `connected_crownGraph`, `not_isRamanujan_crownGraph_fin_two`.
* Section 4 Summary Table Row 3 (`main.tex` lines 575–588):
  `conferenceSkewBlock`, `IsConferenceMatrix.isOrthogonalSignedWith_conferenceSkewBlock`,
  `finProdTwoEquivSum`, `disjointFourCyclesComplIso`, `rowThreeSignature`,
  `roots_charpoly_signedAdjMatrix_rowThreeSignature`, `isGoodSignature_rowThreeSignature`.
-/

public section

open scoped Kronecker Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### 1. Complete Bipartite Spectra and the Sylvester–Hadamard Tower -/

section CompleteBipartiteAndSylvester

private lemma adjMatrix_eq_of_eq {V : Type*} {G H : SimpleGraph V} (h : G = H)
    (R : Type*) [Zero R] [One R] [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj] :
    G.adjMatrix R = H.adjMatrix R := by
  subst h
  have hd : dG = dH := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd; rfl

private lemma isRegularOfDegree_iff_of_eq {V : Type*} {G H : SimpleGraph V} (h : G = H)
    [lG : G.LocallyFinite] [lH : H.LocallyFinite] (d : ℕ) :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  subst h
  have hl : lG = lH := funext fun _ ↦ Subsingleton.elim _ _
  subst hl; rfl

/-- Every real Hadamard matrix `H : Matrix n n ℝ` has underlying bipartite graph
`completeBipartiteGraph n n`. -/
theorem bipartiteSignedGraphOfMatrix_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    bipartiteSignedGraphOfMatrix H = completeBipartiteGraph n n :=
  bipartiteSignedGraphOfMatrix_eq_completeBipartiteGraph_of_isHadamard hH

private lemma bipartiteCompl_bot_eq_completeBipartiteGraph (n : Type*) :
    bipartiteCompl (⊥ : SimpleGraph (n ⊕ n)) = completeBipartiteGraph n n := by
  ext (a | b) (a' | b') <;> simp

private lemma isRegularOfDegree_completeBipartiteGraph {n : Type*} [Fintype n]
    [(completeBipartiteGraph n n).LocallyFinite] :
    (completeBipartiteGraph n n).IsRegularOfDegree (Fintype.card n) := by
  classical
  have hBip_bot : (⊥ : SimpleGraph (n ⊕ n)).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := ⟨by simp [Set.disjoint_iff_forall_ne], by simp⟩
  have hReg_bot : (⊥ : SimpleGraph (n ⊕ n)).IsRegularOfDegree 0 := fun _ ↦ by simp
  have hReg := isRegularOfDegree_bipartiteCompl hBip_bot hReg_bot
  rw [Nat.sub_zero] at hReg
  exact (isRegularOfDegree_iff_of_eq (bipartiteCompl_bot_eq_completeBipartiteGraph n) _).mp hReg

/-- Exact characteristic-root multiset of `completeBipartiteGraph n n` for `1 ≤ Fintype.card n`:
`{|n|, -|n|}` together with `0` of multiplicity `2 * |n| - 2`. -/
theorem roots_charpoly_completeBipartiteGraph {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 1 ≤ Fintype.card n) [DecidableRel (completeBipartiteGraph n n).Adj] :
    ((completeBipartiteGraph n n).adjMatrix ℝ).charpoly.roots =
      {(Fintype.card n : ℝ), -(Fintype.card n : ℝ)} +
        Multiset.replicate (2 * Fintype.card n - 2) 0 := by
  classical
  have hBip_bot : (⊥ : SimpleGraph (n ⊕ n)).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := ⟨by simp [Set.disjoint_iff_forall_ne], by simp⟩
  have hReg_bot : (⊥ : SimpleGraph (n ⊕ n)).IsRegularOfDegree 0 := fun _ ↦ by simp
  have hr := roots_charpoly_bipartiteCompl hBip_bot hReg_bot hn
  rw [adjMatrix_eq_of_eq (bipartiteCompl_bot_eq_completeBipartiteGraph n) ℝ,
    SimpleGraph.adjMatrix_bot, Matrix.charpoly_zero, Fintype.card_sum, ← two_mul,
    Polynomial.roots_X_pow, Nat.sub_zero] at hr
  ext z
  have hz := congrArg (Multiset.count z) hr
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_replicate, Multiset.count_cons, Multiset.count_singleton,
    Nat.cast_zero, neg_zero] at hz ⊢
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte, mul_one] at hz ⊢
    omega
  · simp only [hz0, Ne.symm hz0, ↓reduceIte, mul_zero, zero_add, add_zero] at hz ⊢
    exact hz

/-- For `1 ≤ Fintype.card n`, `completeBipartiteGraph n n` is a `(Fintype.card n)`-regular
Ramanujan graph. -/
theorem isRamanujanGraph_completeBipartiteGraph {n : Type*} [Fintype n]
    (hn : 1 ≤ Fintype.card n) :
    IsRamanujanGraph (completeBipartiteGraph n n) (Fintype.card n) := by
  classical
  set m : ℕ := Fintype.card n
  have hcard : 2 ≤ Fintype.card (n ⊕ n) := by rw [Fintype.card_sum]; omega
  refine isRamanujanGraph_iff.mpr ⟨hcard, hn, isRegularOfDegree_completeBipartiteGraph, ?_⟩
  let L : List ℝ := (m : ℝ) :: (List.replicate (2 * m - 2) 0 ++ [-(m : ℝ)])
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpair : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩⟩
    · rcases List.mem_append.mp hx with hx0 | hxm
      · rw [List.eq_of_mem_replicate hx0]; exact hm_nn
      · rw [List.mem_singleton.mp hxm]; linarith
    · rw [List.eq_of_mem_replicate hx, List.mem_singleton.mp hy]; linarith
  have hlist : List.ofFn (completeBipartiteGraph n n).adjEigenvalues = L := by
    rw [SimpleGraph.adjEigenvalues_def]
    refine list_ofFn_eigenvalues₀_eq_of_roots
      (completeBipartiteGraph n n).isHermitian_adjMatrix_real L hpair ?_
    rw [roots_charpoly_completeBipartiteGraph hn]
    dsimp only [L, m]
    rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_singleton,
      Multiset.insert_eq_cons, Multiset.cons_add, add_comm]
  have hget := congrArg (fun l : List ℝ ↦ l[1]?) hlist
  have h1_lt : 1 < Fintype.card (n ⊕ n) := by omega
  simp only [List.getElem?_ofFn, h1_lt, ↓reduceDIte, L, List.getElem?_cons_succ] at hget
  rcases eq_or_lt_of_le hn with hm1 | hm2
  · have hm1' : m = 1 := hm1.symm
    simp only [hm1', Nat.mul_one, Nat.sub_self, List.replicate_zero, List.nil_append,
      Nat.cast_one, List.getElem?_cons_zero, Option.some.injEq] at hget
    rw [hget, ← hm1]; norm_num
  · have hpos : 0 < 2 * m - 2 := by omega
    rw [List.getElem?_append_left (by simp [hpos]), List.getElem?_replicate] at hget
    simp only [hpos, ↓reduceIte, Option.some.injEq] at hget
    rw [hget]; positivity

/-- The Sylvester–Hadamard tower `H_{2^k}` on `Fin (2 ^ k)`, defined inductively by `H_1 = [1]`
and `H_{2^{k+1}} = H_{2^k} ⊗ H_2` reindexed along `Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1))`. -/
def sylvesterHadamard : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0 => 1
  | k + 1 =>
    (Matrix.kroneckerMap (· * ·) (sylvesterHadamard k) hadamardTwo).reindex
      (finProdFinEquiv.trans (finCongr (Nat.pow_succ 2 k).symm))
      (finProdFinEquiv.trans (finCongr (Nat.pow_succ 2 k).symm))

@[simp, grind =]
theorem sylvesterHadamard_zero : sylvesterHadamard 0 = 1 := by rfl

@[simp, grind =]
theorem sylvesterHadamard_succ (k : ℕ) :
    sylvesterHadamard (k + 1) =
      (Matrix.kroneckerMap (· * ·) (sylvesterHadamard k) hadamardTwo).reindex
        (finProdFinEquiv.trans (finCongr (Nat.pow_succ 2 k).symm))
        (finProdFinEquiv.trans (finCongr (Nat.pow_succ 2 k).symm)) := by rfl

/-- `sylvesterHadamard k` is symmetric for every `k : ℕ`. -/
theorem isSymm_sylvesterHadamard (k : ℕ) : (sylvesterHadamard k).IsSymm := by
  induction k with
  | zero => exact Matrix.isSymm_one
  | succ k ih => exact (isSymm_kronecker ih isSymm_hadamardTwo).reindex _

/-- Every matrix `sylvesterHadamard k` in the Sylvester–Hadamard tower is a real Hadamard matrix
of order `2 ^ k`. -/
theorem isHadamard_sylvesterHadamard (k : ℕ) : (sylvesterHadamard k).IsHadamard := by
  induction k with
  | zero => exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp, by simp, by simp⟩
  | succ k ih => exact (ih.kronecker isHadamard_hadamardTwo).reindex _ _

/-- Every matrix `sylvesterHadamard k` satisfies `IsOrthogonalSignedWith (2 ^ k)`. -/
theorem isOrthogonalSignedWith_sylvesterHadamard (k : ℕ) :
    IsOrthogonalSignedWith (2 ^ k) (sylvesterHadamard k) := by
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  simpa using isOrthogonalSignedWith_of_isHadamard_real (isHadamard_sylvesterHadamard k)

end CompleteBipartiteAndSylvester

/-! ### 2. Crown Graph `crownGraph n` and Conference-Matrix Ground Graphs -/

section CrownGraph

/-- The *crown graph* $K_{n,n} \setminus M$ on `n ⊕ n`, where `Sum.inl i` and `Sum.inr j` are
adjacent iff `i ≠ j`, with no edges inside either part. -/
def crownGraph (n : Type*) : SimpleGraph (n ⊕ n) where
  Adj
    | .inl i, .inr j => i ≠ j
    | .inr j, .inl i => i ≠ j
    | _, _ => False
  symm := ⟨by rintro (i₁ | j₁) (i₂ | j₂) h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- Definitional expansion of `crownGraph`. -/
theorem crownGraph_def (n : Type*) :
    crownGraph n =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr j => i ≠ j
          | .inr j, .inl i => i ≠ j
          | _, _ => False
        symm := ⟨by rintro (i₁ | j₁) (i₂ | j₂) h <;> exact h⟩
        loopless := ⟨by rintro (i | j) h <;> exact h⟩ } := by rfl

@[simp]
theorem crownGraph_adj_inl_inl {n : Type*} (i₁ i₂ : n) :
    ¬(crownGraph n).Adj (Sum.inl i₁) (Sum.inl i₂) := by exact id

@[simp, grind =]
theorem crownGraph_adj_inl_inr {n : Type*} (i j : n) :
    (crownGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i ≠ j := by rfl

@[simp, grind =]
theorem crownGraph_adj_inr_inl {n : Type*} (j i : n) :
    (crownGraph n).Adj (Sum.inr j) (Sum.inl i) ↔ i ≠ j := by rfl

@[simp]
theorem crownGraph_adj_inr_inr {n : Type*} (j₁ j₂ : n) :
    ¬(crownGraph n).Adj (Sum.inr j₁) (Sum.inr j₂) := by exact id

/-- Decidable adjacency on `crownGraph n` when `DecidableEq n`. -/
instance instDecidableRelCrownGraphAdj {n : Type*} [DecidableEq n] :
    DecidableRel (crownGraph n).Adj := fun u v ↦ by
  cases u <;> cases v <;> simp only [crownGraph_adj_inl_inl, crownGraph_adj_inl_inr,
    crownGraph_adj_inr_inl, crownGraph_adj_inr_inr] <;> infer_instance

/-- `crownGraph n` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_crownGraph (n : Type*) :
    (crownGraph n).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨by simp [Set.disjoint_iff_forall_ne], ?_⟩
  rintro (i₁ | j₁) (i₂ | j₂) h <;>
    [exact False.elim h; exact Or.inl ⟨⟨i₁, rfl⟩, ⟨j₂, rfl⟩⟩;
      exact Or.inr ⟨⟨j₁, rfl⟩, ⟨i₂, rfl⟩⟩; exact False.elim h]

/-- `crownGraph n` is bipartite. -/
theorem isBipartite_crownGraph (n : Type*) : (crownGraph n).IsBipartite :=
  (isBipartiteWith_crownGraph n).isBipartite

/-- Every real conference matrix `Co : Matrix n n ℝ` induces `crownGraph n` via
`bipartiteSignedGraphOfMatrix Co`. -/
theorem bipartiteSignedGraphOfMatrix_of_isConferenceMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Co : Matrix n n ℝ} (hCo : IsConferenceMatrix Co) :
    bipartiteSignedGraphOfMatrix Co = crownGraph n := by
  ext (i₁ | j₁) (i₂ | j₂)
  · simp
  · simp only [bipartiteSignedGraphOfMatrix_adj_inl_inr, crownGraph_adj_inl_inr]
    exact ⟨fun hne h ↦ hne (h ▸ hCo.diag_eq_zero i₁),
      fun hij ↦ by rcases hCo.ne_diag_dichotomy hij with h | h <;> simp [h]⟩
  · simp only [bipartiteSignedGraphOfMatrix_adj_inr_inl, crownGraph_adj_inr_inl]
    exact ⟨fun hne h ↦ hne (h ▸ hCo.diag_eq_zero i₂),
      fun hij ↦ by rcases hCo.ne_diag_dichotomy hij with h | h <;> simp [h]⟩
  · simp

/-- `crownGraph n` is the bipartite complement of the matching graph
`bipartiteSignedGraphOfMatrix (1 : Matrix n n ℝ)`. -/
theorem bipartiteCompl_bipartiteSignedGraphOfMatrix_one (n : Type*) [DecidableEq n] :
    bipartiteCompl (bipartiteSignedGraphOfMatrix (1 : Matrix n n ℝ)) = crownGraph n := by
  ext (i₁ | j₁) (i₂ | j₂) <;> simp [Matrix.one_apply]

/-- `crownGraph n` is `(Fintype.card n - 1)`-regular. -/
theorem isRegularOfDegree_crownGraph {n : Type*} [Fintype n] [(crownGraph n).LocallyFinite] :
    (crownGraph n).IsRegularOfDegree (Fintype.card n - 1) := by
  classical
  have hReg₁ : (bipartiteSignedGraphOfMatrix (1 : Matrix n n ℝ)).IsRegularOfDegree 1 :=
    isOrthogonalSignedWith_one.isRegularOfDegree_bipartiteSignedGraphOfMatrix
  have hRegc := isRegularOfDegree_bipartiteCompl
    (isBipartiteWith_bipartiteSignedGraphOfMatrix (1 : Matrix n n ℝ)) hReg₁
  exact (isRegularOfDegree_iff_of_eq
    (bipartiteCompl_bipartiteSignedGraphOfMatrix_one n) _).mp hRegc

/-- Exact characteristic-root multiset of `crownGraph n` for `2 ≤ Fintype.card n`:
`{|n| - 1, -(|n| - 1)}` together with `1` of multiplicity `|n| - 1` and `-1` of multiplicity
`|n| - 1`. -/
theorem roots_charpoly_crownGraph {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) :
    ((crownGraph n).adjMatrix ℝ).charpoly.roots =
      {((Fintype.card n - 1 : ℕ) : ℝ), -((Fintype.card n - 1 : ℕ) : ℝ)} +
        Multiset.replicate (Fintype.card n - 1) 1 +
          Multiset.replicate (Fintype.card n - 1) (-1) := by
  classical
  let M₁ : SimpleGraph (n ⊕ n) := bipartiteSignedGraphOfMatrix (1 : Matrix n n ℝ)
  have hM₁_adj : M₁.adjMatrix ℝ = bipartiteBlockMatrix (1 : Matrix n n ℝ) := by
    ext (i₁ | j₁) (i₂ | j₂)
    · simp [M₁, SimpleGraph.adjMatrix_apply]
    · by_cases hij : i₁ = j₂ <;> simp [M₁, SimpleGraph.adjMatrix_apply, hij]
    · by_cases hij : i₂ = j₁ <;> simp [M₁, SimpleGraph.adjMatrix_apply, hij, eq_comm]
    · simp [M₁, SimpleGraph.adjMatrix_apply]
  have hM₁_roots : (M₁.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (Fintype.card n) 1 + Multiset.replicate (Fintype.card n) (-1) := by
    rw [hM₁_adj]
    simpa using isOrthogonalSignedWith_one.roots_charpoly_bipartiteBlockMatrix
  have hrel := roots_charpoly_bipartiteCompl (isBipartiteWith_bipartiteSignedGraphOfMatrix 1)
    isOrthogonalSignedWith_one.isRegularOfDegree_bipartiteSignedGraphOfMatrix
    (show 1 ≤ Fintype.card n by omega)
  rw [adjMatrix_eq_of_eq (bipartiteCompl_bipartiteSignedGraphOfMatrix_one n) ℝ, hM₁_roots] at hrel
  have hrep : ∀ x : ℝ, Multiset.replicate (Fintype.card n) x =
      x ::ₘ Multiset.replicate (Fintype.card n - 1) x := fun x ↦ by
    conv_lhs =>
      rw [show Fintype.card n = (Fintype.card n - 1) + 1 by omega, Multiset.replicate_succ]
  rw [hrep 1, hrep (-1)] at hrel
  ext z
  have hz := congrArg (Multiset.count z) hrel
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
    Multiset.count_singleton, Nat.cast_one] at hz ⊢
  omega

/-- For `3 ≤ Fintype.card n`, `crownGraph n` is a `(Fintype.card n - 1)`-regular Ramanujan
graph. -/
theorem isRamanujanGraph_crownGraph {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n) :
    IsRamanujanGraph (crownGraph n) (Fintype.card n - 1) := by
  classical
  set d : ℕ := Fintype.card n - 1
  have hd2 : 2 ≤ d := by omega
  have hcard : 2 ≤ Fintype.card (n ⊕ n) := by rw [Fintype.card_sum]; omega
  refine isRamanujanGraph_iff.mpr ⟨hcard, by omega, isRegularOfDegree_crownGraph, ?_⟩
  let L : List ℝ := (d : ℝ) :: (List.replicate d 1 ++ (List.replicate d (-1) ++ [-(d : ℝ)]))
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2
  have hpair : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_,
      List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
        List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
          List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩, fun x hx y hy ↦ ?_⟩⟩
    · rcases List.mem_append.mp hx with hx1 | hxrest
      · rw [List.eq_of_mem_replicate hx1]; linarith
      · rcases List.mem_append.mp hxrest with hxn1 | hxnd
        · rw [List.eq_of_mem_replicate hxn1]; linarith
        · rw [List.mem_singleton.mp hxnd]; linarith
    · rw [List.eq_of_mem_replicate hx, List.mem_singleton.mp hy]; linarith
    · rw [List.eq_of_mem_replicate hx]
      rcases List.mem_append.mp hy with hyn1 | hynd
      · rw [List.eq_of_mem_replicate hyn1]; norm_num
      · rw [List.mem_singleton.mp hynd]; linarith
  have hlist : List.ofFn (crownGraph n).adjEigenvalues = L := by
    rw [SimpleGraph.adjEigenvalues_def]
    refine list_ofFn_eigenvalues₀_eq_of_roots (crownGraph n).isHermitian_adjMatrix_real L hpair ?_
    rw [adjMatrix_eq_of_eq (rfl : crownGraph n = crownGraph n) ℝ
        (dH := instDecidableRelCrownGraphAdj),
      roots_charpoly_crownGraph (by omega)]
    dsimp only [L, d]
    rw [← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate,
      Multiset.coe_replicate, Multiset.coe_singleton, Multiset.insert_eq_cons, Multiset.cons_add,
      Multiset.cons_add, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl
  have hget := congrArg (fun l : List ℝ ↦ l[1]?) hlist
  have h1_lt : 1 < Fintype.card (n ⊕ n) := by omega
  have hd_pos : 0 < d := by omega
  simp only [List.getElem?_ofFn, h1_lt, ↓reduceDIte, L, List.getElem?_cons_succ] at hget
  rw [List.getElem?_append_left (by simp [hd_pos]), List.getElem?_replicate] at hget
  simp only [hd_pos, ↓reduceIte, Option.some.injEq] at hget
  rw [hget]
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) - 1) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  linarith

/-- For `3 ≤ Fintype.card n`, `crownGraph n` is connected. -/
theorem connected_crownGraph {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n) :
    (crownGraph n).Connected := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let i₀ : n := e ⟨0, by omega⟩
  let i₁ : n := e ⟨1, by omega⟩
  let i₂ : n := e ⟨2, by omega⟩
  have h₀₁ : i₀ ≠ i₁ := e.injective.ne (by simp [Fin.ext_iff])
  have h₀₂ : i₀ ≠ i₂ := e.injective.ne (by simp [Fin.ext_iff])
  have h₁₂ : i₁ ≠ i₂ := e.injective.ne (by simp [Fin.ext_iff])
  let v₀ : n ⊕ n := Sum.inl i₀
  have : Nonempty (n ⊕ n) := ⟨v₀⟩
  have hr_inr : ∀ j : n, j ≠ i₀ → (crownGraph n).Reachable v₀ (Sum.inr j) :=
    fun j hj ↦ SimpleGraph.Adj.reachable (by simp [v₀, hj.symm])
  have hr_inl : ∀ i : n, (crownGraph n).Reachable v₀ (Sum.inl i) := fun i ↦ by
    by_cases hi1 : i = i₁
    · subst hi1
      exact (hr_inr i₂ h₀₂.symm).trans (SimpleGraph.Adj.reachable (by simp [h₁₂]))
    · exact (hr_inr i₁ h₀₁.symm).trans (SimpleGraph.Adj.reachable (by simp [hi1]))
  have hreach : ∀ v : n ⊕ n, (crownGraph n).Reachable v₀ v := by
    rintro (i | j)
    · exact hr_inl i
    · by_cases hj0 : j = i₀
      · subst hj0
        exact (hr_inl i₁).trans (SimpleGraph.Adj.reachable (by simp [h₀₁.symm]))
      · exact hr_inr j hj0
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

/-- Boundary sharpness at `n = 2`: `crownGraph (Fin 2)` is `1`-regular on `4` vertices and is not
Ramanujan. -/
theorem not_isRamanujan_crownGraph_fin_two : ¬IsRamanujan (crownGraph (Fin 2)) :=
  not_isRamanujan_of_isRegularOfDegree_one (by decide)
    (by simpa using isRegularOfDegree_crownGraph (n := Fin 2))

/-- Graph isomorphism identifying `crownGraph (Fin p)` on `Fin p ⊕ Fin p` with the shared carrier
`SimpleGraph.crownGraph p` on `Fin 2 × Fin p`. -/
def crownGraphFinIso (p : ℕ) : crownGraph (Fin p) ≃g SimpleGraph.crownGraph p where
  toEquiv :=
    { toFun := fun s ↦ match s with | .inl i => (0, i) | .inr j => (1, j)
      invFun := fun q ↦ if q.1 = 0 then Sum.inl q.2 else Sum.inr q.2
      left_inv := by rintro (i | j) <;> rfl
      right_inv := fun ⟨b, i⟩ ↦ by fin_cases b <;> rfl }
  map_rel_iff' := by
    intro u v
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · simp
    · simp
    · simp [ne_comm]
    · simp

@[simp, grind =]
theorem crownGraphFinIso_inl (p : ℕ) (i : Fin p) :
    crownGraphFinIso p (Sum.inl i) = (0, i) := by rfl

@[simp, grind =]
theorem crownGraphFinIso_inr (p : ℕ) (j : Fin p) :
    crownGraphFinIso p (Sum.inr j) = (1, j) := by rfl

@[simp, grind =]
theorem crownGraphFinIso_symm_zero (p : ℕ) (i : Fin p) :
    (crownGraphFinIso p).symm (0, i) = Sum.inl i := by rfl

@[simp, grind =]
theorem crownGraphFinIso_symm_one (p : ℕ) (j : Fin p) :
    (crownGraphFinIso p).symm (1, j) = Sum.inr j := by rfl

/-- For `3 ≤ p`, `SimpleGraph.crownGraph p` on `Fin 2 × Fin p` is a `(p - 1)`-regular Ramanujan
graph. -/
theorem isRamanujanGraph_simpleGraphCrownGraph {p : ℕ} (hp : 3 ≤ p) :
    IsRamanujanGraph (SimpleGraph.crownGraph p) (p - 1) := by
  have hRam : IsRamanujanGraph (crownGraph (Fin p)) (p - 1) := by
    simpa [Fintype.card_fin] using isRamanujanGraph_crownGraph (n := Fin p) (by simpa)
  exact (Iso.isRamanujanGraph_iff (crownGraphFinIso p)).mp hRam

end CrownGraph

/-! ### 3. Skew Conference Block Matrices on `(k C_4)_b^c` and the Order-`6` Paley Witness -/

section SkewConferenceAndPaleyWitness

/-- The `2 × 2` skew block matrix `[[Co, Co], [-Co, Co]]` on `n ⊕ n` built from a square matrix
`Co : Matrix n n R`. -/
def conferenceSkewBlock {n R : Type*} [Neg R] (Co : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks Co Co (-Co) Co

/-- Definitional expansion of `conferenceSkewBlock`. -/
theorem conferenceSkewBlock_def {n R : Type*} [Neg R] (Co : Matrix n n R) :
    conferenceSkewBlock Co = Matrix.fromBlocks Co Co (-Co) Co := by rfl

@[simp, grind =]
theorem conferenceSkewBlock_inl_inl {n R : Type*} [Neg R] (Co : Matrix n n R) (i j : n) :
    conferenceSkewBlock Co (Sum.inl i) (Sum.inl j) = Co i j := by rfl

@[simp, grind =]
theorem conferenceSkewBlock_inl_inr {n R : Type*} [Neg R] (Co : Matrix n n R) (i j : n) :
    conferenceSkewBlock Co (Sum.inl i) (Sum.inr j) = Co i j := by rfl

@[simp, grind =]
theorem conferenceSkewBlock_inr_inl {n R : Type*} [Neg R] (Co : Matrix n n R) (i j : n) :
    conferenceSkewBlock Co (Sum.inr i) (Sum.inl j) = -Co i j := by rfl

@[simp, grind =]
theorem conferenceSkewBlock_inr_inr {n R : Type*} [Neg R] (Co : Matrix n n R) (i j : n) :
    conferenceSkewBlock Co (Sum.inr i) (Sum.inr j) = Co i j := by rfl

/-- For every real conference matrix `Co : Matrix n n ℝ` with `2 ≤ Fintype.card n` (symmetric,
antisymmetric, or general), `conferenceSkewBlock Co` satisfies
`IsOrthogonalSignedWith (2 * Fintype.card n - 2)`. -/
theorem IsConferenceMatrix.isOrthogonalSignedWith_conferenceSkewBlock {n : Type*} [Fintype n]
    [DecidableEq n] {Co : Matrix n n ℝ} (hCo : IsConferenceMatrix Co)
    (hn : 2 ≤ Fintype.card n) :
    IsOrthogonalSignedWith (2 * Fintype.card n - 2) (conferenceSkewBlock Co) := by
  refine isOrthogonalSignedWith_of_mul_transpose (by omega) ?_ ?_
  · rintro (i | i) (j | j)
    · exact hCo.entry_dichotomy i j
    · exact hCo.entry_dichotomy i j
    · simp only [conferenceSkewBlock_inr_inl]
      rcases hCo.entry_dichotomy i j with h0 | h1 | hm1
      · exact Or.inl (by simp [h0])
      · exact Or.inr (Or.inr (by simp [h1]))
      · exact Or.inr (Or.inl (by simp [hm1]))
    · exact hCo.entry_dichotomy i j
  · rw [conferenceSkewBlock_def, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
      Matrix.fromBlocks_multiply]
    have h12 : Co * -Coᵀ + Co * Coᵀ = (0 : Matrix n n ℝ) := by rw [mul_neg, neg_add_cancel]
    have h21 : -Co * Coᵀ + Co * Coᵀ = (0 : Matrix n n ℝ) := by rw [neg_mul, neg_add_cancel]
    have h22 : -Co * -Coᵀ + Co * Coᵀ = Co * Coᵀ + Co * Coᵀ := by rw [neg_mul_neg]
    have hdiag : Co * Coᵀ + Co * Coᵀ =
        ((2 * Fintype.card n - 2 : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
      rw [hCo.mul_transpose, ← add_smul,
        show 2 * Fintype.card n - 2 = (Fintype.card n - 1) + (Fintype.card n - 1) by omega,
        Nat.cast_add]
    rw [h12, h21, h22, hdiag, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp

/-- Canonical equivalence `Fin k × Fin 2 ≃ Fin k ⊕ Fin k` sending `(i, 0) ↦ Sum.inl i` and
`(i, 1) ↦ Sum.inr i`. -/
def finProdTwoEquivSum (k : ℕ) : Fin k × Fin 2 ≃ Fin k ⊕ Fin k where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun
    | .inl i => (i, 0)
    | .inr i => (i, 1)
  left_inv := fun ⟨i, b⟩ ↦ by fin_cases b <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- Definitional expansion of `finProdTwoEquivSum`. -/
theorem finProdTwoEquivSum_def (k : ℕ) :
    finProdTwoEquivSum k =
      { toFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        invFun := fun s ↦ match s with | .inl i => (i, 0) | .inr i => (i, 1)
        left_inv := fun ⟨i, b⟩ ↦ by fin_cases b <;> rfl
        right_inv := by rintro (i | i) <;> rfl } := by rfl

@[simp, grind =]
theorem finProdTwoEquivSum_zero (k : ℕ) (i : Fin k) :
    finProdTwoEquivSum k (i, 0) = Sum.inl i := by rfl

@[simp, grind =]
theorem finProdTwoEquivSum_one (k : ℕ) (i : Fin k) :
    finProdTwoEquivSum k (i, 1) = Sum.inr i := by rfl

@[simp, grind =]
theorem finProdTwoEquivSum_symm_inl (k : ℕ) (i : Fin k) :
    (finProdTwoEquivSum k).symm (Sum.inl i) = (i, 0) := by rfl

@[simp, grind =]
theorem finProdTwoEquivSum_symm_inr (k : ℕ) (i : Fin k) :
    (finProdTwoEquivSum k).symm (Sum.inr i) = (i, 1) := by rfl

private lemma conferenceSkewBlock_ne_zero_iff {k : ℕ} {Co : Matrix (Fin k) (Fin k) ℝ}
    (hCo : IsConferenceMatrix Co) (p q : Fin k × Fin 2) :
    conferenceSkewBlock Co (finProdTwoEquivSum k p) (finProdTwoEquivSum k q) ≠ 0 ↔ p.1 ≠ q.1 := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  have hCo_iff : Co i j ≠ 0 ↔ i ≠ j :=
    ⟨fun hne h ↦ hne (h ▸ hCo.diag_eq_zero i),
      fun hij ↦ by rcases hCo.ne_diag_dichotomy hij with h | h <;> simp [h]⟩
  fin_cases a <;> fin_cases b <;> simp [hCo_iff]

/-- Graph isomorphism between `bipartiteCompl (disjointFourCycles k)` and
`bipartiteSignedGraphOfMatrix (conferenceSkewBlock Co)` for any conference matrix
`Co : Matrix (Fin k) (Fin k) ℝ`, acting via
`Sum.map (finProdTwoEquivSum k) (finProdTwoEquivSum k)`. -/
def disjointFourCyclesComplIso {k : ℕ} {Co : Matrix (Fin k) (Fin k) ℝ}
    (hCo : IsConferenceMatrix Co) :
    bipartiteCompl (disjointFourCycles k) ≃g
      bipartiteSignedGraphOfMatrix (conferenceSkewBlock Co) where
  toEquiv := Equiv.sumCongr (finProdTwoEquivSum k) (finProdTwoEquivSum k)
  map_rel_iff' := by
    intro u v
    rcases u with p₁ | q₁ <;> rcases v with p₂ | q₂
    · simp
    · simp [conferenceSkewBlock_ne_zero_iff hCo]
    · simp [conferenceSkewBlock_ne_zero_iff hCo, ne_comm]
    · simp

/-- Definitional expansion of `disjointFourCyclesComplIso`. -/
theorem disjointFourCyclesComplIso_def {k : ℕ} {Co : Matrix (Fin k) (Fin k) ℝ}
    (hCo : IsConferenceMatrix Co) :
    (disjointFourCyclesComplIso hCo).toEquiv =
      Equiv.sumCongr (finProdTwoEquivSum k) (finProdTwoEquivSum k) := by rfl

@[simp, grind =]
theorem disjointFourCyclesComplIso_apply {k : ℕ} {Co : Matrix (Fin k) (Fin k) ℝ}
    (hCo : IsConferenceMatrix Co) (u : (Fin k × Fin 2) ⊕ (Fin k × Fin 2)) :
    disjointFourCyclesComplIso hCo u = Sum.map (finProdTwoEquivSum k) (finProdTwoEquivSum k) u :=
  by rfl

@[simp, grind =]
theorem disjointFourCyclesComplIso_symm_apply {k : ℕ} {Co : Matrix (Fin k) (Fin k) ℝ}
    (hCo : IsConferenceMatrix Co) (w : (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k)) :
    (disjointFourCyclesComplIso hCo).symm w =
      Sum.map (finProdTwoEquivSum k).symm (finProdTwoEquivSum k).symm w := by rfl

/-- The edge signature on `bipartiteCompl (disjointFourCycles k)` pulled back from
`bipartiteSignatureOfMatrix (conferenceSkewBlock Co)` along `disjointFourCyclesComplIso hCo`. -/
noncomputable def rowThreeSignature {k : ℕ} (Co : Matrix (Fin k) (Fin k) ℝ)
    (hCo : IsConferenceMatrix Co) :
    (bipartiteCompl (disjointFourCycles k)).EdgeLabeling ℤˣ :=
  (bipartiteSignatureOfMatrix (conferenceSkewBlock Co)).pullback
    (disjointFourCyclesComplIso hCo).toHom

/-- Definitional expansion of `rowThreeSignature`. -/
theorem rowThreeSignature_def {k : ℕ} (Co : Matrix (Fin k) (Fin k) ℝ)
    (hCo : IsConferenceMatrix Co) :
    rowThreeSignature Co hCo =
      (bipartiteSignatureOfMatrix (conferenceSkewBlock Co)).pullback
        (disjointFourCyclesComplIso hCo).toHom := by rfl

/-- For `2 ≤ k` and `hCo : IsConferenceMatrix Co`, the signed adjacency matrix of
`(bipartiteCompl (disjointFourCycles k), rowThreeSignature Co hCo)` has characteristic roots
`√(2k - 2)` of multiplicity `2k` and `-√(2k - 2)` of multiplicity `2k`. -/
theorem roots_charpoly_signedAdjMatrix_rowThreeSignature {k : ℕ} (hk : 2 ≤ k)
    {Co : Matrix (Fin k) (Fin k) ℝ} (hCo : IsConferenceMatrix Co) :
    (signedAdjMatrix (bipartiteCompl (disjointFourCycles k))
        (rowThreeSignature Co hCo) ℝ).charpoly.roots =
      Multiset.replicate (2 * k) (Real.sqrt ((2 * k - 2 : ℕ) : ℝ)) +
        Multiset.replicate (2 * k) (-Real.sqrt ((2 * k - 2 : ℕ) : ℝ)) := by
  have hOrth : IsOrthogonalSignedWith (2 * k - 2) (conferenceSkewBlock Co) := by
    simpa [Fintype.card_fin] using
      hCo.isOrthogonalSignedWith_conferenceSkewBlock (by rw [Fintype.card_fin]; exact hk)
  have hchar := charpoly_signedAdjMatrix_iso (disjointFourCyclesComplIso hCo).symm
    (bipartiteSignatureOfMatrix (conferenceSkewBlock Co)) ℝ
  rw [show (disjointFourCyclesComplIso hCo).symm.symm = disjointFourCyclesComplIso hCo from rfl,
    ← rowThreeSignature_def] at hchar
  rw [hchar, signedAdjMatrix_bipartiteSignedGraphOfMatrix hOrth.entry_dichotomy,
    hOrth.roots_charpoly_bipartiteBlockMatrix]
  simp [two_mul]

/-- For `2 ≤ k` and `hCo : IsConferenceMatrix Co`, `rowThreeSignature Co hCo` is a good signature
on `bipartiteCompl (disjointFourCycles k)` for regularity degree `2 * k - 2`. -/
theorem isGoodSignature_rowThreeSignature {k : ℕ} (hk : 2 ≤ k)
    {Co : Matrix (Fin k) (Fin k) ℝ} (hCo : IsConferenceMatrix Co) :
    IsGoodSignature (bipartiteCompl (disjointFourCycles k)) (2 * k - 2)
      (rowThreeSignature Co hCo) := by
  have hOrth : IsOrthogonalSignedWith (2 * k - 2) (conferenceSkewBlock Co) := by
    simpa [Fintype.card_fin] using
      hCo.isOrthogonalSignedWith_conferenceSkewBlock (by rw [Fintype.card_fin]; exact hk)
  have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hGood := hOrth.isGoodSignature_bipartiteSignedGraphOfMatrix (by omega)
  exact (Iso.isGoodSignature_iff (disjointFourCyclesComplIso hCo).symm
    (bipartiteSignatureOfMatrix (conferenceSkewBlock Co))).mpr hGood

/-- `paleyConferenceSix` is a zero-diagonal symmetric `(0, ±1)` real matrix. -/
theorem isZeroDiagSignedSymm_paleyConferenceSix :
    IsZeroDiagSignedSymm paleyConferenceSix :=
  isZeroDiagSignedSymm_iff.mpr ⟨isSymm_paleyConferenceSix, diag_paleyConferenceSix,
    isConferenceMatrix_paleyConferenceSix.entry_dichotomy⟩

/-- The ground graph of `paleyConferenceSix` on `Fin 6` is the complete graph `⊤` ($K_6$). -/
@[simp]
theorem groundGraphOfMatrix_paleyConferenceSix :
    groundGraphOfMatrix paleyConferenceSix isZeroDiagSignedSymm_paleyConferenceSix = ⊤ := by
  ext u v
  simp only [groundGraphOfMatrix_adj, SimpleGraph.top_adj]
  exact ⟨fun hne h ↦ hne (h ▸ diag_paleyConferenceSix u), fun huv ↦ by
    rcases isConferenceMatrix_paleyConferenceSix.ne_diag_dichotomy huv with h | h <;> simp [h]⟩

/-- Non-bipartite witness on `Fin 6` (`α = 5, k = 0`): the ground graph of `paleyConferenceSix`
is `K_6`, satisfies `IsRamanujanGraph _ 5` and `IsGoodSignature _ 5 _`, and is not bipartite. -/
theorem isRamanujanGraph_and_isGoodSignature_paleyConferenceSix :
    IsRamanujanGraph
        (groundGraphOfMatrix paleyConferenceSix isZeroDiagSignedSymm_paleyConferenceSix) 5 ∧
      IsGoodSignature
        (groundGraphOfMatrix paleyConferenceSix isZeroDiagSignedSymm_paleyConferenceSix) 5
        (signatureOfMatrix paleyConferenceSix isZeroDiagSignedSymm_paleyConferenceSix) ∧
      ¬(groundGraphOfMatrix paleyConferenceSix
          isZeroDiagSignedSymm_paleyConferenceSix).IsBipartite := by
  have hRG := isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix
    isZeroDiagSignedSymm_paleyConferenceSix isOrthogonalSignedWith_paleyConferenceSix
    (by decide) (by norm_num [Fintype.card_fin])
  refine ⟨hRG.1, hRG.2, ?_⟩
  rw [groundGraphOfMatrix_paleyConferenceSix]
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 1)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 2)
  have h02 : c 0 ≠ c 2 := c.valid (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 2)
  revert h01 h12 h02
  generalize c 0 = a, c 1 = b, c 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases d <;> tauto

end SkewConferenceAndPaleyWitness

end Papers.arxiv_1511_03511
