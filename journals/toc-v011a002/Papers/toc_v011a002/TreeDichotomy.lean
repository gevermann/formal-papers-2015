module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Faben and Mark Jerrum, "The Complexity
   of Parity Graph Homomorphism: An Initial Investigation", toc-v011a002, DOI:
   https://doi.org/10.4086/toc.2015.v011a002. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction.TruthTable
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import Papers.toc_v011a002.Defs
public import Papers.toc_v011a002.ParityIndSet
public import Papers.toc_v011a002.PinningReduction
public import Papers.toc_v011a002.ReductionSystem
public import Papers.toc_v011a002.TreeStructure
public import Papers.toc_v011a002.TrivialGraphs
public import Papers.toc_v011a002.WalkParityAndStretch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.ZMod.Basic

/-!
# Dichotomy for Parity Homomorphisms into Trees (Theorems 5.6 and 3.8)

This module proves the main complexity-theoretic dichotomy for parity graph homomorphisms into
finite trees (Faben–Jerrum 2015, Sections 3 and 5):

## Main results

* `involutionFree_tree_parityHColoring_complete` (**Theorem 5.6**): if `H` is an involution-free
  finite tree with more than one vertex, then `⊕H-Colouring` is `⊕P`-complete under polynomial-time
  Turing reductions (and `⊕SAT` / `⊕IndSet` reduce to `⊕H-Colouring` via polynomial-time
  truth-table reductions).
* `involutionFree_tree_sharpModHColoring_complete` (**Theorem 5.6**, `#_2 P` view): for the same
  trees `H`, `#_2 H-Colouring` is `#_2 P`-complete under polynomial-time Turing reductions.
* `tree_parityHColoring_dichotomy`, `tree_sharpModHColoring_dichotomy`,
  `tree_parityHColoring_dichotomy_exists` (**Theorem 3.8**): for any finite tree `H` with
  involution-free reduced form `H*`, `⊕H-Colouring ∈ P` if `|V(H*)| ≤ 1` (equivalently `H*` is in
  List 5.1) and `⊕P`-complete (`#_2 P`-complete) if `|V(H*)| > 1`.
* `spiderTree7`: unconditional non-degenerate joint-hypothesis witness (the smallest nontrivial
  involution-free tree, on `7` vertices) witnessing non-vacuity of Theorems 5.6 and 3.8.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM LoopedGraph

universe u

/-! ### Composing a polynomial-time many-one reduction with a truth-table reduction -/

/-- Composing a polynomial-time many-one reduction `A ≤_m^p B` with a polynomial-time
truth-table reduction `B ≤_tt^p C` yields a polynomial-time truth-table reduction `A ≤_tt^p C`. -/
theorem polyTimeTruthTableReducible_comp_manyOne {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {A : Set α} {B : Set β} {C : Set γ}
    (hAB : PolyTimeReducible encA encB A B)
    (hBC : PolyTimeTruthTableReducible encB encC B C) :
    PolyTimeTruthTableReducible encA encC A C := by
  classical
  obtain ⟨f, hf, hfAB⟩ := hAB
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hspec⟩ := hBC
  refine ⟨fun a => r (f a), fun p => q (f p.1, p.2), fun p => d (f p.1, p.2),
    ⟨hr.comp hf, hq.comp ((hf.comp (.fst encA encUnary)).prod (.snd encA encUnary)),
     hd.comp ((hf.comp (.fst encA encBits)).prod (.snd encA encBits))⟩, fun a => ?_⟩
  rw [hfAB a, hspec (f a), truthTableAnswers_eq_map_range, truthTableAnswers_eq_map_range]
  rfl

/-! ### Theorem 5.6: `⊕P`-completeness for nontrivial involution-free trees -/

/-- Extracting the canonical odd-internal path of Theorem 5.6 inside a nontrivial involution-free
finite tree: a path `p : e₀ → e_k` of length `≥ 1` where `e₀` has degree `2` adjacent to a leaf,
`e_k` has even degree, and every strictly internal vertex of `p` has odd degree. -/
theorem exists_stretch_path_of_involutionFree_tree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsTree) (hcard : 1 < Fintype.card W) (hfree : IsInvolutionFree (ofSimpleGraph H)) :
    ∃ (e₀ e_k l : W) (p : H.Walk e₀ e_k),
      p.IsPath ∧ 1 ≤ p.length ∧
      H.degree e₀ = 2 ∧ H.Adj e₀ l ∧ H.degree l = 1 ∧
      Even (H.degree e_k) ∧
      ∀ i : ℕ, 0 < i → i < p.length → Odd (H.degree (p.getVert i)) := by
  classical
  obtain ⟨a, b, hab, hdeg_a, ⟨la, hla_adj, hla_deg⟩, hdeg_b, _⟩ :=
    exists_two_deg_two_adj_leaf hH hcard hfree
  let q := (hH.existsUnique_path a b).choose
  have hq : q.IsPath := (hH.existsUnique_path a b).choose_spec.1
  have hq_pos : 1 ≤ q.length := Nat.pos_of_ne_zero fun h0 =>
    hab (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  have hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ q.length ∧ Even (H.degree (q.getVert i)) :=
    ⟨q.length, hq_pos, le_rfl, by rw [q.getVert_length, hdeg_b]; exact ⟨1, rfl⟩⟩
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ k ≤ q.length ∧ Even (H.degree (q.getVert k)) := Nat.find_spec hex
  let e_k := q.getVert k
  have hek_mem : e_k ∈ q.support := q.getVert_mem_support k
  let p : H.Walk a e_k := q.takeUntil e_k hek_mem
  have hp : p.IsPath := hq.takeUntil hek_mem
  have hspec := SimpleGraph.Walk.take_spec q hek_mem
  have hp_le : p.length ≤ q.length := by
    have := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append] at this
    dsimp only [p]
    omega
  have hp_getVert : ∀ i ≤ p.length, p.getVert i = q.getVert i := by
    intro i hi
    have := congrArg (fun w => w.getVert i) hspec
    rw [SimpleGraph.Walk.getVert_append', ite_eq_left_of_eq_true _ _ (eq_true hi)] at this
    exact this
  have hp_len : p.length = k := by
    have heq_v : q.getVert p.length = q.getVert k := by
      rw [← hp_getVert p.length le_rfl, p.getVert_length]
    have h1 : q.getVert p.length = q.support[p.length]'(by rw [q.length_support]; omega) :=
      q.getVert_eq_support_getElem hp_le
    have h2 : q.getVert k = q.support[k]'(by rw [q.length_support]; omega) :=
      q.getVert_eq_support_getElem hk_spec.2.1
    rw [h1, h2] at heq_v
    exact (List.Nodup.getElem_inj_iff hq.support_nodup).mp heq_v
  refine ⟨a, e_k, la, p, hp, by omega, hdeg_a, hla_adj, hla_deg, hk_spec.2.2, fun i hi0 hilt => ?_⟩
  rw [hp_getVert i hilt.le]
  have hik : i < k := by omega
  have hnot := Nat.find_min hex hik
  have hneven : ¬ Even (H.degree (q.getVert i)) := fun hev =>
    hnot ⟨by omega, by omega, hev⟩
  exact Nat.not_even_iff_odd.mp hneven

/-- **Theorem 5.6 (truth-table reduction from `⊕IndSet`)**: for any involution-free finite tree `H`
with more than one vertex, `⊕IndSet` is polynomial-time truth-table reducible to `⊕H-Colouring`. -/
theorem involutionFree_tree_polyTimeTruthTableReducible_from_ParityIndSet
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsTree) (hcard : 1 < Nat.card W) (hfree : IsInvolutionFree (ofSimpleGraph H)) :
    PolyTimeTruthTableReducible encGraph encGraph ParityIndSet
      (ParityHColoring (ofSimpleGraph H)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hcardF : 1 < Fintype.card W := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨e₀, e_k, l, p, hp, hk, he0_deg, hl_adj, hl_deg, hek_even, hint_odd⟩ :=
    exists_stretch_path_of_involutionFree_tree hH hcardF hfree
  have horb_eq (w : W) : MulAction.orbit (Aut (ofSimpleGraph H)) w = {w} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      rw [aut_eq_one_of_involutionFree_tree hH hfree σ]
      rfl
    · rintro rfl
      exact ⟨1, rfl⟩
  have hred_m :
      PolyTimeReducible encGraph (encPair (encPair encGraph encNat) encNat)
        ParityIndSet
        (ParityDoublePinnedHColoring (ofSimpleGraph H)
          (MulAction.orbit (Aut (ofSimpleGraph H)) e₀)
          (MulAction.orbit (Aut (ofSimpleGraph H)) e_k)) := by
    refine ⟨fun G => ((stretchPinGraph p.length G, 0), 1), ?_, fun G => ?_⟩
    · exact ((computableInPolyTime_stretchPinGraph p.length).prod (.const 0)).prod (.const 1)
    · rw [mem_parityIndSet_iff, mem_parityDoublePinnedHColoring_iff,
        horb_eq e₀, horb_eq e_k]
      have h0 : 0 ∈ (stretchPinGraph p.length G).vertices := zero_mem_stretchPinGraph p.length G
      have h1 : 1 ∈ (stretchPinGraph p.length G).vertices := one_mem_stretchPinGraph p.length G
      have hmod := stretchPinGraph_homCount_mod_two hH p hp hk he0_deg hl_adj hl_deg
        hek_even hint_odd G
      have hodd_zmod (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
        rw [Nat.odd_iff]
        constructor
        · intro hm
          have h2z : (2 : ZMod 2) = 0 := rfl
          rw [← Nat.mod_add_div m 2, hm]
          push_cast; rw [h2z, zero_mul, add_zero]
        · intro hm
          have := congrArg ZMod.val hm
          simpa only [ZMod.val_natCast, ZMod.val_one] using this
      constructor
      · intro hodd
        refine ⟨h0, h1, ?_⟩
        simp only [Set.mem_singleton_iff]
        rw [hodd_zmod, hmod, ← hodd_zmod]
        exact hodd
      · rintro ⟨_, _, hodd⟩
        simp only [Set.mem_singleton_iff] at hodd
        rw [hodd_zmod, ← hmod, ← hodd_zmod]
        exact hodd
  exact polyTimeTruthTableReducible_comp_manyOne hred_m
    (parityDoublePinnedHColoring_polyTimeTruthTableReducible (ofSimpleGraph H) hfree e₀ e_k)

/-- **Theorem 5.6 (truth-table reduction from `⊕SAT`)**: for any involution-free finite tree `H`
with more than one vertex, `⊕SAT` is polynomial-time truth-table reducible to `⊕H-Colouring`. -/
theorem involutionFree_tree_polyTimeTruthTableReducible_from_ParitySAT
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsTree) (hcard : 1 < Nat.card W) (hfree : IsInvolutionFree (ofSimpleGraph H)) :
    PolyTimeTruthTableReducible encCNF encGraph ParitySAT (ParityHColoring (ofSimpleGraph H)) :=
  polyTimeTruthTableReducible_comp_manyOne polyTimeReducible_ParitySAT_ParityIndSet
    (involutionFree_tree_polyTimeTruthTableReducible_from_ParityIndSet hH hcard hfree)

/-- **Theorem 5.6**: if `H` is an involution-free finite tree with more than one vertex, then
`⊕H-Colouring` is `⊕P`-complete under polynomial-time Turing reductions. -/
theorem involutionFree_tree_parityHColoring_complete
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsTree) (hcard : 1 < Nat.card W) (hfree : IsInvolutionFree (ofSimpleGraph H)) :
    ParityPTuringComplete encGraph (ParityHColoring (ofSimpleGraph H)) :=
  ⟨ParityHColoring_mem_ParityP (ofSimpleGraph H),
    polyTimeTuringHard_trans_of_decoder encGraphDecoder ParityIndSet_parityPTuringComplete.2
      (involutionFree_tree_polyTimeTruthTableReducible_from_ParityIndSet hH hcard
        hfree).polyTimeTuringReducible⟩

/-- **Theorem 5.6 (`#_2 P` view)**: if `H` is an involution-free finite tree with more than one
vertex, then `#_2 H-Colouring` is `#_2 P`-complete under polynomial-time Turing reductions. -/
theorem involutionFree_tree_sharpModHColoring_complete
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsTree) (hcard : 1 < Nat.card W) (hfree : IsInvolutionFree (ofSimpleGraph H)) :
    SharpModPComplete 2 encGraph (SharpModHColoring 2 (ofSimpleGraph H)) := by
  rw [sharpModPComplete_iff]
  refine ⟨SharpModHColoring_mem_SharpModP 2 (ofSimpleGraph H), ?_⟩
  have h01 : ∀ G, SharpModHColoring 2 (ofSimpleGraph H) G ≤ 1 := fun G => by
    rw [sharpModHColoring_eq]; omega
  have hset : {G | SharpModHColoring 2 (ofSimpleGraph H) G = 1} =
      ParityHColoring (ofSimpleGraph H) := by
    ext G
    rw [Set.mem_ofPred_eq, sharpModHColoring_eq, mem_parityHColoring_iff, Nat.odd_iff]
  exact sharpModPHard_two_of_truthTable_from_ParitySAT h01
    (hset ▸ involutionFree_tree_polyTimeTruthTableReducible_from_ParitySAT hH hcard hfree)

/-! ### Theorem 3.8: Dichotomy for all finite trees -/

/-- A loopless finite graph with at most one vertex is isomorphic to `nullGraph` or
`singleLoopless`, hence belongs to List 5.1 (`IsTrivialInvolutionFree`). -/
theorem isTrivialInvolutionFree_of_isLoopless_card_le_one {W : Type*} [Finite W]
    (H : LoopedGraph W) (hL : H.IsLoopless) (hcard : Nat.card W ≤ 1) :
    H.IsTrivialInvolutionFree := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hcard
  rw [isTrivialInvolutionFree_iff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · left
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp h0
    exact ⟨⟨Equiv.equivOfIsEmpty W Empty, fun {u _} => isEmptyElim u⟩⟩
  · right; left
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp h1.le
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    refine ⟨⟨{ toFun := fun _ => ()
               invFun := fun _ => w₀
               left_inv := fun _ => Subsingleton.elim _ _
               right_inv := fun _ => rfl }, fun {u v} => ?_⟩⟩
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp only [singleLoopless, false_iff]
    exact (isLoopless_iff H).mp hL u

/-- Any finite loopless graph in List 5.1 has at most one vertex. -/
theorem card_le_one_of_isLoopless_trivial {W : Type*}
    (H : LoopedGraph W) (hL : H.IsLoopless) (htriv : H.IsTrivialInvolutionFree) :
    Nat.card W ≤ 1 := by
  rw [isTrivialInvolutionFree_iff] at htriv
  rcases htriv with h | h | h | h
  · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv]; simp
  · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv]; simp
  · obtain ⟨e⟩ := h
    exfalso
    have hadj : H.Adj (e.symm ()) (e.symm ()) := e.symm.map_adj_iff.mpr trivial
    exact (isLoopless_iff H).mp hL (e.symm ()) hadj
  · obtain ⟨e⟩ := h
    exfalso
    have hadj : H.Adj (e.symm true) (e.symm true) := e.symm.map_adj_iff.mpr ⟨rfl, rfl⟩
    exact (isLoopless_iff H).mp hL (e.symm true) hadj

/-- Transfer `ParityHColoring` equality along an involution reduction `H →_2^* H₀`. -/
theorem parityHColoring_eq_of_reducesStar {V W : Type u} [Finite V] [Finite W]
    {H : LoopedGraph V} {H₀ : LoopedGraph W} (hred : ReducesStar 2 H H₀) :
    ParityHColoring H = ParityHColoring H₀ := by
  ext G
  have hmod := homCount_modeq_of_reducesStar Nat.prime_two hred (toLoopedGraph G)
  rw [Nat.ModEq] at hmod
  rw [mem_parityHColoring_iff, mem_parityHColoring_iff, sharpHColoring_eq, sharpHColoring_eq,
    Nat.odd_iff, Nat.odd_iff]
  exact ⟨fun h => hmod.symm.trans h, fun h => hmod.trans h⟩

/-- Transfer `SharpModHColoring 2` equality along an involution reduction `H →_2^* H₀`. -/
theorem sharpModHColoring_two_eq_of_reducesStar {V W : Type u} [Finite V] [Finite W]
    {H : LoopedGraph V} {H₀ : LoopedGraph W} (hred : ReducesStar 2 H H₀) :
    SharpModHColoring 2 H = SharpModHColoring 2 H₀ := by
  funext G
  have hmod := homCount_modeq_of_reducesStar Nat.prime_two hred (toLoopedGraph G)
  rw [sharpModHColoring_eq, sharpModHColoring_eq, sharpHColoring_eq, sharpHColoring_eq]
  exact hmod

/-- **Theorem 3.8**: let `H` be a finite tree and `H*` be its involution-free reduced form
(`H →_2^* H*`).
* If `|V(H*)| ≤ 1` (equivalently `H*` is in List 5.1), then `⊕H-Colouring ∈ P`.
* If `|V(H*)| > 1`, then `⊕H-Colouring` is `⊕P`-complete under polynomial-time Turing reductions. -/
theorem tree_parityHColoring_dichotomy {V W : Type u} [Finite V] [Finite W]
    {H : SimpleGraph V} (hH : H.IsTree)
    {H₀ : LoopedGraph W} (hred : ReducesStar 2 (ofSimpleGraph H) H₀)
    (hfree : IsInvolutionFree H₀) :
    (Nat.card W ≤ 1 → ParityHColoring (ofSimpleGraph H) ∈ P encGraph) ∧
    (1 < Nat.card W → ParityPTuringComplete encGraph (ParityHColoring (ofSimpleGraph H))) := by
  obtain ⟨hL, hA, hP⟩ := isLoopless_acyclic_preconnected_of_reducesStar_tree
    (isLoopless_ofSimpleGraph H) hH.isAcyclic hH.connected.preconnected hred
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · exact parityHColoring_mem_P_of_reducesStar_trivial (ofSimpleGraph H) H₀ hred
      (isTrivialInvolutionFree_of_isLoopless_card_le_one H₀ hL hle)
  · have hne : Nonempty W := Nat.card_pos_iff.mp (by omega) |>.1
    have hTree₀ : (H₀.toSimpleGraph hL).IsTree := ⟨⟨hP⟩, hA⟩
    have hof : ofSimpleGraph (H₀.toSimpleGraph hL) = H₀ := by
      ext u v; rfl
    rw [parityHColoring_eq_of_reducesStar hred, ← hof]
    exact involutionFree_tree_parityHColoring_complete hTree₀ hgt (by rw [hof]; exact hfree)

/-- **Theorem 3.8 (`#_2 P` view)**: for any finite tree `H` and involution-free reduced form `H*`,
`#_2 H-Colouring` is computable in polynomial time if `|V(H*)| ≤ 1`, and `#_2 P`-complete under
polynomial-time Turing reductions if `|V(H*)| > 1`. -/
theorem tree_sharpModHColoring_dichotomy {V W : Type u} [Finite V] [Finite W]
    {H : SimpleGraph V} (hH : H.IsTree)
    {H₀ : LoopedGraph W} (hred : ReducesStar 2 (ofSimpleGraph H) H₀)
    (hfree : IsInvolutionFree H₀) :
    (Nat.card W ≤ 1 →
      ComputableInPolyTime (SharpModHColoring 2 (ofSimpleGraph H)) encGraph encNat) ∧
    (1 < Nat.card W → SharpModPComplete 2 encGraph (SharpModHColoring 2 (ofSimpleGraph H))) := by
  obtain ⟨hL, hA, hP⟩ := isLoopless_acyclic_preconnected_of_reducesStar_tree
    (isLoopless_ofSimpleGraph H) hH.isAcyclic hH.connected.preconnected hred
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · have hPmem : ParityHColoring (ofSimpleGraph H) ∈ P encGraph :=
      (tree_parityHColoring_dichotomy hH hred hfree).1 hle
    obtain ⟨f, hf, hfspec⟩ := hPmem
    have heq : SharpModHColoring 2 (ofSimpleGraph H) = fun G => (f G).toNat := by
      funext G
      have hG := hfspec G
      rw [mem_parityHColoring_iff, Nat.odd_iff] at hG
      rw [sharpModHColoring_eq]
      cases hfg : f G <;> simp only [hfg, Bool.false_eq_true, iff_false, iff_true] at hG <;>
        simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [heq]
    exact (ComputableInPolyTime.of_finite Bool.toNat).comp hf
  · have hne : Nonempty W := Nat.card_pos_iff.mp (by omega) |>.1
    have hTree₀ : (H₀.toSimpleGraph hL).IsTree := ⟨⟨hP⟩, hA⟩
    have hof : ofSimpleGraph (H₀.toSimpleGraph hL) = H₀ := by
      ext u v; rfl
    rw [sharpModHColoring_two_eq_of_reducesStar hred, ← hof]
    exact involutionFree_tree_sharpModHColoring_complete hTree₀ hgt (by rw [hof]; exact hfree)

/-- **Theorem 3.8 (existential dichotomy)**: for every finite tree `H`, either
`⊕H-Colouring ∈ P` or `⊕H-Colouring` is `⊕P`-complete. -/
theorem tree_parityHColoring_dichotomy_exists {V : Type u} [Finite V]
    {H : SimpleGraph V} (hH : H.IsTree) :
    ParityHColoring (ofSimpleGraph H) ∈ P encGraph ∨
      ParityPTuringComplete encGraph (ParityHColoring (ofSimpleGraph H)) := by
  obtain ⟨W, _, H₀, hred, hredForm⟩ := exists_reducedForm (ofSimpleGraph H) (k := 2) (by omega)
  have hfree : IsInvolutionFree H₀ :=
    (isInvolutionFree_iff_isReducedForm_two H₀).mpr hredForm
  have hdich := tree_parityHColoring_dichotomy hH hred hfree
  by_cases hle : Nat.card W ≤ 1
  · exact Or.inl (hdich.1 hle)
  · exact Or.inr (hdich.2 (by omega))

/-! ### Unconditional non-degenerate joint-hypothesis witness (7-vertex asymmetric tree) -/

/-- The unique smallest nontrivial involution-free (asymmetric) tree on `7` vertices:
a spider with center `0` and legs of lengths `1` (`0-1`), `2` (`0-2-3`), and `3` (`0-4-5-6`). -/
@[expose]
def spiderTree7 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide⟩
  loopless := ⟨fun x => by fin_cases x <;> decide⟩

instance : DecidableRel spiderTree7.Adj := fun u v => by
  unfold spiderTree7; infer_instance

/-- `spiderTree7` is a tree. -/
theorem spiderTree7_isTree : spiderTree7.IsTree := by
  have hconn : spiderTree7.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach0 : ∀ w : Fin 7, spiderTree7.Reachable 0 w := fun w => by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (v := (2 : Fin 7)) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (v := (4 : Fin 7)) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact ((SimpleGraph.Adj.reachable (v := (4 : Fin 7)) (by decide)).trans
          (SimpleGraph.Adj.reachable (v := (5 : Fin 7)) (by decide))).trans
          (SimpleGraph.Adj.reachable (by decide))
    exact (hreach0 u).symm.trans (hreach0 v)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcardE : Nat.card spiderTree7.edgeSet = 6 := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    decide
  rw [hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every automorphism of `spiderTree7` is the identity. -/
theorem spiderTree7_aut_eq_one (σ : Aut (ofSimpleGraph spiderTree7)) : σ = 1 := by
  have hadj : ∀ u v : Fin 7, spiderTree7.Adj u v ↔ spiderTree7.Adj (σ u) (σ v) := fun u v =>
    (σ.map_adj_iff (u := u) (v := v)).symm
  have hdeg : ∀ u : Fin 7, spiderTree7.degree (σ u) = spiderTree7.degree u := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => σ.symm w) (fun w hw => ?_)
      (fun _ _ _ _ h => σ.symm.injective h)
      (fun w hw => ⟨σ w, ?_, σ.symm_apply_apply w⟩)
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      have := (hadj u (σ.symm w)).mpr (by simpa only [σ.apply_symm_apply] using hw)
      exact this
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact (hadj u w).mp hw
  have h0 : σ 0 = 0 := by
    have hd := hdeg 0
    revert hd; generalize σ 0 = x; fin_cases x <;> decide
  have h1 : σ 1 = 1 := by
    have hd := hdeg 1
    have ha : spiderTree7.Adj 0 (σ 1) := h0 ▸ (hadj 0 1).mp (by decide)
    revert hd ha; generalize σ 1 = x; fin_cases x <;> decide
  have h2 : σ 2 = 2 := by
    have hd := hdeg 2
    have ha : spiderTree7.Adj 0 (σ 2) := h0 ▸ (hadj 0 2).mp (by decide)
    have h24 : σ 2 = 2 ∨ σ 2 = 4 := by
      revert hd ha; generalize σ 2 = x; fin_cases x <;> decide
    rcases h24 with h2' | h4'
    · exact h2'
    · exfalso
      have ha3 : spiderTree7.Adj 4 (σ 3) := h4' ▸ (hadj 2 3).mp (by decide)
      have hd3 := hdeg 3
      revert ha3 hd3; generalize σ 3 = x; fin_cases x <;> decide
  have h3 : σ 3 = 3 := by
    have ha : spiderTree7.Adj 2 (σ 3) := h2 ▸ (hadj 2 3).mp (by decide)
    have hne : σ 3 ≠ 0 := fun h => by
      have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
    revert ha hne; generalize σ 3 = x; fin_cases x <;> decide
  have h4 : σ 4 = 4 := by
    have ha : spiderTree7.Adj 0 (σ 4) := h0 ▸ (hadj 0 4).mp (by decide)
    have hne1 : σ 4 ≠ 1 := fun h => by
      have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
    have hne2 : σ 4 ≠ 2 := fun h => by
      have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
    revert ha hne1 hne2; generalize σ 4 = x; fin_cases x <;> decide
  have h5 : σ 5 = 5 := by
    have ha : spiderTree7.Adj 4 (σ 5) := h4 ▸ (hadj 4 5).mp (by decide)
    have hne0 : σ 5 ≠ 0 := fun h => by
      have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
    revert ha hne0; generalize σ 5 = x; fin_cases x <;> decide
  have h6 : σ 6 = 6 := by
    have ha : spiderTree7.Adj 5 (σ 6) := h5 ▸ (hadj 5 6).mp (by decide)
    have hne4 : σ 6 ≠ 4 := fun h => by
      have := σ.injective (h.trans h4.symm); exact absurd this (by decide)
    revert ha hne4; generalize σ 6 = x; fin_cases x <;> decide
  apply Iso.ext
  intro x
  fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6]

/-- `spiderTree7` is involution-free. -/
theorem spiderTree7_isInvolutionFree : IsInvolutionFree (ofSimpleGraph spiderTree7) := by
  rw [isInvolutionFree_iff]
  intro σ hσ
  exact ((isInvolution_iff σ).mp hσ).1 (spiderTree7_aut_eq_one σ)

/-- Joint non-vacuity witness for Theorems 5.6 and 3.8: `⊕(spiderTree7)-Colouring` is
`⊕P`-complete. -/
theorem spiderTree7_parityHColoring_complete :
    ParityPTuringComplete encGraph (ParityHColoring (ofSimpleGraph spiderTree7)) :=
  involutionFree_tree_parityHColoring_complete spiderTree7_isTree
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    spiderTree7_isInvolutionFree

end Papers.toc_v011a002
