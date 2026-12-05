module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Zhiwei Guo, Hong-Jian Lai, and
   Haixing Zhao, "On the Equitable Vertex Arboricity of Graphs", arXiv:1506.00132 (v1),
   https://arxiv.org/abs/1506.00132. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_1506_00132.Characterization

/-!
# Nordhaus–Gaddum-Type Results for Strong Equitable Vertex Arboricity (`arXiv:1506.00132`)

Formalizes Section 4 (*Nordhaus-Gaddum-type results*, lines 784–906) of Yaping Mao, Zhiwei Guo,
Hong-Jian Lai, and Haixing Zhao, *On the Equitable Vertex Arboricity of Graphs*
(`arXiv:1506.00132` v1, `main.tex`).

## Main declarations (in `Papers.arxiv_1506_00132`)

- **General Nordhaus–Gaddum bounds (Proposition 4.1)**:
  `strongEquitableVertexArboricity_add_compl_bounds`,
  `strongEquitableVertexArboricity_mul_compl_bounds`, sharpness witnesses
  `strongEquitableVertexArboricity_add_compl_sharp_even_two`,
  `strongEquitableVertexArboricity_add_compl_sharp_pathGraph_four_one`,
  `strongEquitableVertexArboricity_add_compl_sharp_lower`, even `n ≥ 6, k ≥ 2` gap
  `strongEquitableVertexArboricity_add_compl_lt_of_even_six_le`, and `k = 0` counterexamples
  `not_add_compl_le_two_mul_ceil_half_zero`, `not_mul_compl_le_ceil_half_sq_zero`.
- **Odd-order improvement (Proposition 4.2)**:
  `strongEquitableVertexArboricity_add_compl_bounds_of_odd`,
  `strongEquitableVertexArboricity_mul_compl_bounds_of_odd`, and `k = 0` counterexample
  `not_add_and_mul_compl_odd_zero`.
- **Self-complementary sharpness (Example 1)**:
  `strongEquitableVertexArboricity_pathGraph_four_one`,
  `pathGraph_four_isContained_compl_and_strongEquitableVertexArboricity_one`,
  `strongEquitableVertexArboricity_cycleGraph_five`, and
  `strongEquitableVertexArboricity_add_compl_sharp_cycleGraph_five` (reusing
  `SimpleGraph.cycleGraphFiveIsoCompl`).
- **Lower-bound characterization (Proposition 4.3)**:
  `strongEquitableVertexArboricity_nordhausGaddum_lower_iff`,
  `strongEquitableVertexArboricity_nordhausGaddum_lower_iff_of_connected`, and the four
  connectivity disproofs `not_connected_compl_pathGraph_three`,
  `not_connected_pathGraph_two_sum_bot`, `not_connected_compl_pathGraph_two`,
  `not_connected_bot_fin_two`.

## Source correspondence

- `main.tex`, Section 4 (lines 784–906):
  - Proposition 4.1 (lines 788–816).
  - Proposition 4.2 (lines 818–863).
  - Example 1 (lines 868–879).
  - Proposition 4.3 (lines 883–906).

## Formalization Notes

- **Omitted `1 ≤ k` in Proposition 4.1 and Proposition 4.2**: At `k = 0`, `⊤ : SimpleGraph (Fin 4)`
  violates the sum bound (`5 > 4`), `(⊤ : SimpleGraph (Fin 4)) ⊕g (⊥ : SimpleGraph (Fin 2))`
  violates the product bound (`≥ 16 > 9`), and `⊤ : SimpleGraph (Fin 5)` violates both odd-order
  bounds (`6 > 4` and `5 > 4`).
- **Connectivity hypothesis in Proposition 4.3**: The source assumes both `G` and `Gᶜ` are
  connected, yet four of the five right-hand graphs (`P₃`, `P₂ ∪ K₁`, `P₂`, `2K₁`) fail
  `G.Connected ∧ Gᶜ.Connected`; only `P₄` satisfies both. Both the unrestricted characterization
  (with `2 ≤ Fintype.card V`) and the literal connected specialization are formalized.
-/

public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_1506_00132

open SimpleGraph

/-! ### 1. General Nordhaus–Gaddum Bounds (Proposition 4.1) -/

section GeneralBounds

variable {V : Type*}

/-- Nordhaus–Gaddum sum bounds: for every finite graph `G` of order `n ≥ 2` and every
`1 ≤ k : ℕ∞`, `2 ≤ va_k^≡(G) + va_k^≡(Gᶜ) ≤ 2 * ⌈n / 2⌉`. -/
theorem strongEquitableVertexArboricity_add_compl_bounds [Fintype V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) {k : ℕ∞} (hk : 1 ≤ k) :
    2 ≤ strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k ∧
      strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k ≤
        2 * ((Fintype.card V + 1) / 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := strongEquitableVertexArboricity_bounds G hk
  have h2 := strongEquitableVertexArboricity_bounds Gᶜ hk
  omega

/-- Nordhaus–Gaddum product bounds: for every finite graph `G` of order `n ≥ 2` and every
`1 ≤ k : ℕ∞`, `1 ≤ va_k^≡(G) * va_k^≡(Gᶜ) ≤ ⌈n / 2⌉ ^ 2`. -/
theorem strongEquitableVertexArboricity_mul_compl_bounds [Fintype V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) {k : ℕ∞} (hk : 1 ≤ k) :
    1 ≤ strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k ∧
      strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k ≤
        ((Fintype.card V + 1) / 2) ^ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := strongEquitableVertexArboricity_bounds G hk
  have h2 := strongEquitableVertexArboricity_bounds Gᶜ hk
  exact ⟨Nat.succ_le_of_lt (Nat.mul_pos h1.1 h2.1),
    sq ((Fintype.card V + 1) / 2) ▸ Nat.mul_le_mul h1.2 h2.2⟩

/-- Helper unifying `strongEquitableVertexArboricity G k = 1` over `k : ℕ∞`. -/
private lemma strongEquitableVertexArboricity_eq_one_iff_enat [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ∞) :
    strongEquitableVertexArboricity G k = 1 ↔ G.IsAcyclic ∧ (G.maxDegree : ℕ∞) ≤ k := by
  cases k with
  | top => simp [strongEquitableVertexArboricity_eq_one_iff_top]
  | coe m => simp [strongEquitableVertexArboricity_eq_one_iff]

/-- On `pathGraph 4`, `${va_1}^\equiv(P_4) = 2`. -/
theorem strongEquitableVertexArboricity_pathGraph_four_one :
    strongEquitableVertexArboricity (pathGraph 4) 1 = 2 := by
  have hbounds := strongEquitableVertexArboricity_bounds (pathGraph 4) (k := 1) le_rfl
  have hne1 : strongEquitableVertexArboricity (pathGraph 4) 1 ≠ 1 := by
    intro h1
    rw [strongEquitableVertexArboricity_eq_one_iff_enat] at h1
    obtain ⟨-, hmax⟩ := h1
    have hdeg2 : (pathGraph 4).degree 1 = 2 := by
      rw [← (pathGraph 4).card_neighborFinset_eq_degree]
      have hnbr : (pathGraph 4).neighborFinset 1 = {0, 2} := by
        ext v; fin_cases v <;> decide
      rw [hnbr]; decide
    have hle := hdeg2.symm.le.trans ((pathGraph 4).degree_le_maxDegree 1)
    have hle' : (2 : ℕ∞) ≤ 1 := (Nat.cast_le.mpr hle).trans hmax
    norm_num at hle'
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  omega

/-- Witness on `4` vertices at `k = 1` showing `2 ≤ k` is needed in the `n = 4`
`P₄`-containment characterization: `P₄` satisfies `P₄ ⊑ P₄ᶜ` while
`${va_1}^\equiv(P_4) = 2 = ⌈4 / 2⌉`. -/
theorem pathGraph_four_isContained_compl_and_strongEquitableVertexArboricity_one :
    (pathGraph 4 ⊑ (pathGraph 4)ᶜ) ∧
      strongEquitableVertexArboricity (pathGraph 4) 1 = (Fintype.card (Fin 4) + 1) / 2 :=
  ⟨pathGraphFourComplIso.isContained, by
    simpa [Fintype.card_fin] using strongEquitableVertexArboricity_pathGraph_four_one⟩

/-- Sharpness of the Nordhaus–Gaddum sum and product bounds at `n = 2` for all `1 ≤ k`:
`⊥ : SimpleGraph (Fin 2)` attains sum `2 = 2 * ⌈2 / 2⌉` and product `1 = ⌈2 / 2⌉^2`. -/
theorem strongEquitableVertexArboricity_add_compl_sharp_even_two {k : ℕ∞} (hk : 1 ≤ k) :
    let G : SimpleGraph (Fin 2) := ⊥
    strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k =
      2 * ((Fintype.card (Fin 2) + 1) / 2) ∧
    strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k =
      ((Fintype.card (Fin 2) + 1) / 2) ^ 2 := by
  intro G
  have h1 := strongEquitableVertexArboricity_bounds G hk
  have h2 := strongEquitableVertexArboricity_bounds Gᶜ hk
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have ha : strongEquitableVertexArboricity G k = 1 := by omega
  have hb : strongEquitableVertexArboricity Gᶜ k = 1 := by omega
  simp [ha, hb, hcard]

/-- Upper-bound sharpness of the Nordhaus–Gaddum bounds at `n = 4, k = 1`: `pathGraph 4`
attains sum `4 = 2 * ⌈4 / 2⌉` and product `4 = ⌈4 / 2⌉^2`. -/
theorem strongEquitableVertexArboricity_add_compl_sharp_pathGraph_four_one :
    strongEquitableVertexArboricity (pathGraph 4) 1 +
      strongEquitableVertexArboricity (pathGraph 4)ᶜ 1 =
        2 * ((Fintype.card (Fin 4) + 1) / 2) ∧
    strongEquitableVertexArboricity (pathGraph 4) 1 *
      strongEquitableVertexArboricity (pathGraph 4)ᶜ 1 =
        ((Fintype.card (Fin 4) + 1) / 2) ^ 2 := by
  have hc : strongEquitableVertexArboricity (pathGraph 4)ᶜ 1 = 2 := by
    rw [← iso_strongEquitableVertexArboricity_eq pathGraphFourComplIso 1]
    exact strongEquitableVertexArboricity_pathGraph_four_one
  rw [strongEquitableVertexArboricity_pathGraph_four_one, hc, Fintype.card_fin]
  decide

/-- Lower-bound sharpness of the Nordhaus–Gaddum bounds at `n = 4, 2 ≤ k`: `pathGraph 4`
attains sum `2` and product `1`. -/
theorem strongEquitableVertexArboricity_add_compl_sharp_lower {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity (pathGraph 4) k +
      strongEquitableVertexArboricity (pathGraph 4)ᶜ k = 2 ∧
    strongEquitableVertexArboricity (pathGraph 4) k *
      strongEquitableVertexArboricity (pathGraph 4)ᶜ k = 1 := by
  have hdeg : (pathGraph 4).maxDegree ≤ 2 := by decide
  have hp4 : strongEquitableVertexArboricity (pathGraph 4) k = 1 :=
    (strongEquitableVertexArboricity_eq_one_iff_enat (pathGraph 4) k).mpr
      ⟨isAcyclic_pathGraph 4, (Nat.cast_le.mpr hdeg).trans hk⟩
  have hp4c : strongEquitableVertexArboricity (pathGraph 4)ᶜ k = 1 := by
    rw [← iso_strongEquitableVertexArboricity_eq pathGraphFourComplIso k]
    exact hp4
  simp [hp4, hp4c]

/-- For even `n ≥ 6` and `2 ≤ k`, `va_k^≡(G) + va_k^≡(Gᶜ) ≤ 2 * (n / 2) - 1`: `G` and `Gᶜ` cannot
simultaneously satisfy `ν(Gᶜ) ≤ 1` and `ν(G) ≤ 1`. -/
theorem strongEquitableVertexArboricity_add_compl_lt_of_even_six_le [Fintype V]
    (G : SimpleGraph V) (heven : Even (Fintype.card V)) (hn6 : 6 ≤ Fintype.card V)
    {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k ≤
      2 * (Fintype.card V / 2) - 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := strongEquitableVertexArboricity_bounds G (le_trans one_le_two hk)
  have h2 := strongEquitableVertexArboricity_bounds Gᶜ (le_trans one_le_two hk)
  obtain ⟨l, hl⟩ := heven
  have hceil : (Fintype.card V + 1) / 2 = Fintype.card V / 2 := by omega
  by_contra! hgt
  have heqG : strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2 := by omega
  have heqGc : strongEquitableVertexArboricity Gᶜ k = (Fintype.card V + 1) / 2 := by omega
  have hmGc : Gᶜ.maxMatchingSize ≤ 1 :=
    (strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one
      ⟨l, hl⟩ hn6 hk).mp heqG
  have hmG : G.maxMatchingSize ≤ 1 := by
    have hmGcc :=
      (strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one
        (G := Gᶜ) ⟨l, hl⟩ hn6 hk).mp heqGc
    simpa [compl_compl] using hmGcc
  have hpair : ∀ {a b c d : V}, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ¬ G.Adj a b → ¬ G.Adj c d → False := fun {a b c d} hab hcd hac had hbc hbd hn1 hn2 ↦ by
    have hmatch : Gᶜ.IsMatchingSet ({s(a, b), s(c, d)} : Set (Sym2 V)) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rcases he with rfl | rfl <;> simp [compl_adj, *]
      · rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact (hne rfl).elim
        · simp [Set.disjoint_left, *]
        · simp [Set.disjoint_left, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]
        · exact (hne rfl).elim
    have hne_e : s(a, b) ≠ s(c, d) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    have h2 : 2 ≤ Gᶜ.maxMatchingSize := le_maxMatchingSize_of_hasMatchingOfSize
      ⟨{s(a, b), s(c, d)}, by simpa using hmatch, Finset.card_pair hne_e⟩
    omega
  by_cases hbot : G = ⊥
  · let eqv : Fin (Fintype.card V) ≃ V := (Fintype.equivFinOfCardEq rfl).symm
    have hinj : ∀ (i j : ℕ) (hi : i < Fintype.card V) (hj : j < Fintype.card V), i ≠ j →
        eqv ⟨i, hi⟩ ≠ eqv ⟨j, hj⟩ := fun i j hi hj hij h ↦
      hij (congrArg Fin.val (eqv.injective h))
    refine hpair
      (hinj 0 1 (by omega) (by omega) (by decide))
      (hinj 2 3 (by omega) (by omega) (by decide))
      (hinj 0 2 (by omega) (by omega) (by decide))
      (hinj 0 3 (by omega) (by omega) (by decide))
      (hinj 1 2 (by omega) (by omega) (by decide))
      (hinj 1 3 (by omega) (by omega) (by decide)) ?_ ?_ <;> simp [hbot]
  · obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hbot
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    let S : Finset V := (Finset.univ.erase u).erase v
    have hS : 4 ≤ S.card := by
      have h1' : (Finset.univ.erase u).card = Fintype.card V - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ u)
      by_cases hv : v ∈ Finset.univ.erase u
      · rw [Finset.card_erase_of_mem hv, h1']; omega
      · dsimp only [S]; rw [Finset.erase_eq_of_notMem hv, h1']; omega
    let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let a := (eqv ⟨0, by omega⟩).1; let b := (eqv ⟨1, by omega⟩).1
    let c := (eqv ⟨2, by omega⟩).1; let d := (eqv ⟨3, by omega⟩).1
    have hno_edge : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy hxy ↦ by
      have hx_uv : x ≠ u ∧ x ≠ v := by
        simpa [S, Finset.mem_erase, and_comm] using hx
      have hy_uv : y ≠ u ∧ y ≠ v := by
        simpa [S, Finset.mem_erase, and_comm] using hy
      have hmatch : G.IsMatchingSet ({s(u, v), s(x, y)} : Set (Sym2 V)) := by
        refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
        · rcases he with rfl | rfl <;> assumption
        · rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
          · exact (hne rfl).elim
          · simp [Set.disjoint_left, Ne.symm hx_uv.1, Ne.symm hy_uv.1,
              Ne.symm hx_uv.2, Ne.symm hy_uv.2]
          · simp [Set.disjoint_left, hx_uv.1, hx_uv.2, hy_uv.1, hy_uv.2]
          · exact (hne rfl).elim
      have hne_e : s(u, v) ≠ s(x, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hx_uv, hy_uv] at *
      have h2m : 2 ≤ G.maxMatchingSize := le_maxMatchingSize_of_hasMatchingOfSize
        ⟨{s(u, v), s(x, y)}, by simpa using hmatch, Finset.card_pair hne_e⟩
      omega
    have hinj : ∀ (i j : ℕ) (hi : i < S.card) (hj : j < S.card), i ≠ j →
        (eqv ⟨i, hi⟩).1 ≠ (eqv ⟨j, hj⟩).1 := fun i j hi hj hij h ↦
      hij (congrArg Fin.val (eqv.injective (Subtype.ext h)))
    exact hpair
      (hinj 0 1 (by omega) (by omega) (by decide))
      (hinj 2 3 (by omega) (by omega) (by decide))
      (hinj 0 2 (by omega) (by omega) (by decide))
      (hinj 0 3 (by omega) (by omega) (by decide))
      (hinj 1 2 (by omega) (by omega) (by decide))
      (hinj 1 3 (by omega) (by omega) (by decide))
      (hno_edge a (eqv _).2 b (eqv _).2) (hno_edge c (eqv _).2 d (eqv _).2)

/-- Counterexample at `k = 0` to the general Nordhaus–Gaddum sum upper bound:
`K₄ = ⊤ : SimpleGraph (Fin 4)` satisfies `va_0^≡(K₄) + va_0^≡(K₄ᶜ) = 5 > 2 * ⌈4 / 2⌉ = 4`. -/
theorem not_add_compl_le_two_mul_ceil_half_zero :
    let G : SimpleGraph (Fin 4) := ⊤
    ¬ (strongEquitableVertexArboricity G 0 + strongEquitableVertexArboricity Gᶜ 0 ≤
      2 * ((Fintype.card (Fin 4) + 1) / 2)) := by
  intro G hle
  have hge4 : 4 ≤ strongEquitableVertexArboricity G 0 := by
    refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G ?_
    rintro ⟨c, -, htree⟩
    rw [isTreeColoring_zero_iff] at htree
    have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (htree (u := 0) (v := 1) (by decide))
    have h02 : (c 0).val ≠ (c 2).val := Fin.val_ne_of_ne (htree (u := 0) (v := 2) (by decide))
    have h03 : (c 0).val ≠ (c 3).val := Fin.val_ne_of_ne (htree (u := 0) (v := 3) (by decide))
    have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (htree (u := 1) (v := 2) (by decide))
    have h13 : (c 1).val ≠ (c 3).val := Fin.val_ne_of_ne (htree (u := 1) (v := 3) (by decide))
    have h23 : (c 2).val ≠ (c 3).val := Fin.val_ne_of_ne (htree (u := 2) (v := 3) (by decide))
    have hlt0 := (c 0).isLt; have hlt1 := (c 1).isLt
    have hlt2 := (c 2).isLt; have hlt3 := (c 3).isLt
    omega
  have hge1 := one_le_strongEquitableVertexArboricity Gᶜ 0
  rw [Fintype.card_fin] at hle
  omega

/-- Counterexample at `k = 0` to the general Nordhaus–Gaddum product upper bound: for
`G = (⊤ : SimpleGraph (Fin 4)) ⊕g (⊥ : SimpleGraph (Fin 2))` of even order `6`,
`va_0^≡(G) ≥ 4` and `va_0^≡(Gᶜ) ≥ 4`, giving product `≥ 16 > 9 = ⌈6 / 2⌉^2`. -/
theorem not_mul_compl_le_ceil_half_sq_zero :
    let G : SimpleGraph (Fin 4 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 4)) ⊕g (⊥ : SimpleGraph (Fin 2))
    ¬ (strongEquitableVertexArboricity G 0 * strongEquitableVertexArboricity Gᶜ 0 ≤
      ((Fintype.card (Fin 4 ⊕ Fin 2) + 1) / 2) ^ 2) := by
  intro G hle
  have hG4 : 4 ≤ strongEquitableVertexArboricity G 0 := by
    refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G ?_
    rintro ⟨c, -, htree⟩
    rw [isTreeColoring_zero_iff] at htree
    have h01 : (c (Sum.inl 0)).val ≠ (c (Sum.inl 1)).val :=
      Fin.val_ne_of_ne (htree (u := Sum.inl 0) (v := Sum.inl 1) (by simp [G]))
    have h02 : (c (Sum.inl 0)).val ≠ (c (Sum.inl 2)).val :=
      Fin.val_ne_of_ne (htree (u := Sum.inl 0) (v := Sum.inl 2) (by simp [G]))
    have h03 : (c (Sum.inl 0)).val ≠ (c (Sum.inl 3)).val :=
      Fin.val_ne_of_ne (htree (u := Sum.inl 0) (v := Sum.inl 3) (by simp [G]))
    have h12 : (c (Sum.inl 1)).val ≠ (c (Sum.inl 2)).val :=
      Fin.val_ne_of_ne (htree (u := Sum.inl 1) (v := Sum.inl 2) (by simp [G]))
    have h13 : (c (Sum.inl 1)).val ≠ (c (Sum.inl 3)).val :=
      Fin.val_ne_of_ne (htree (u := Sum.inl 1) (v := Sum.inl 3) (by simp [G]))
    have h23 : (c (Sum.inl 2)).val ≠ (c (Sum.inl 3)).val :=
      Fin.val_ne_of_ne (htree (u := Sum.inl 2) (v := Sum.inl 3) (by simp [G]))
    have hlt0 := (c (Sum.inl 0)).isLt; have hlt1 := (c (Sum.inl 1)).isLt
    have hlt2 := (c (Sum.inl 2)).isLt; have hlt3 := (c (Sum.inl 3)).isLt
    omega
  have hGc4 : 4 ≤ strongEquitableVertexArboricity Gᶜ 0 := by
    refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable Gᶜ ?_
    rintro ⟨c, heq, htree⟩
    rw [isTreeColoring_zero_iff] at htree
    have hiso : ∀ v : Fin 4 ⊕ Fin 2, c v = c (Sum.inr 0) → v = Sum.inr 0 := by
      intro v hv
      by_contra hne
      have hadj : Gᶜ.Adj (Sum.inr 0) v := by
        rw [compl_adj]
        refine ⟨Ne.symm hne, ?_⟩
        rcases v with a | b <;> simp [G]
      exact htree hadj hv.symm
    have hsub : (Finset.univ.filter fun v : Fin 4 ⊕ Fin 2 ↦ c v = c (Sum.inr 0)) =
        ({Sum.inr 0} : Finset _) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hiso v, fun h ↦ h ▸ rfl⟩
    have hcard_ge := card_div_le_card_filter_of_isEquitableColoring heq (c (Sum.inr 0))
    have hcard_eq : #{v : Fin 4 ⊕ Fin 2 | c v = c (Sum.inr 0)} = 1 := by
      rw [hsub, Finset.card_singleton]
    have htot : Fintype.card (Fin 4 ⊕ Fin 2) = 6 := by decide
    simp only [htot, Fintype.card_fin] at hcard_ge
    omega
  have hprod : 4 * 4 ≤ strongEquitableVertexArboricity G 0 * strongEquitableVertexArboricity Gᶜ 0 :=
    Nat.mul_le_mul hG4 hGc4
  have hcard6 : Fintype.card (Fin 4 ⊕ Fin 2) = 6 := by decide
  rw [hcard6] at hle
  omega

end GeneralBounds

/-! ### 2. Odd-Order Improvement (Proposition 4.2) -/

section OddBounds

variable {V : Type*}

/-- Any simple graph in which every vertex has extended degree at most `1` is acyclic, because a
cycle vertex has two distinct neighbors along the cycle. -/
private lemma isAcyclic_of_neighborSet_encard_le_one {H : SimpleGraph V}
    (hdeg : ∀ v : V, (H.neighborSet v).encard ≤ 1) : H.IsAcyclic := by
  intro v p hp
  have hlen := hp.three_le_length
  let u₁ := p.getVert 1
  let u₂ := p.getVert (p.length - 1)
  have hadj1 : H.Adj v u₁ := p.getVert_zero ▸ p.adj_getVert_succ (i := 0) (by omega)
  have hadj2 : H.Adj v u₂ := by
    have hlast := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hlast
    exact hlast.symm
  have hne : u₁ ≠ u₂ := by
    have hnodup := hp.support_nodup
    have hlen_tail : p.support.tail.length = p.length := by
      rw [List.length_tail, p.length_support]; omega
    have hget1 : p.support.tail[0]'(by omega) = u₁ := by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    have hget2 : p.support.tail[p.length - 2]'(by omega) = u₂ := by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
      change p.getVert (p.length - 2 + 1) = p.getVert (p.length - 1)
      congr 1; omega
    intro heq
    have hidx := List.Nodup.getElem_inj_iff hnodup |>.mp (hget1.trans (heq.trans hget2.symm))
    omega
  have hsub : ({u₁, u₂} : Set V) ⊆ H.neighborSet v := by
    rintro x (rfl | rfl) <;> assumption
  have h2 : ({u₁, u₂} : Set V).encard = 2 := Set.encard_pair hne
  have hcontra := (h2 ▸ Set.encard_mono hsub).trans (hdeg v)
  norm_num at hcontra

/-- If odd `n ≥ 5`, `1 ≤ k`, and `va_k^≡(G) = (n + 1) / 2`, then every vertex of `Gᶜ` has degree at
most `1` (two non-neighbors of `v` yield an acyclic max-degree-`≤ 1` triple `{v, w₁, w₂}` in `G`,
giving an equitable `((n - 1) / 2, k)`-tree-coloring). -/
private lemma compl_neighborSet_encard_le_one_of_eq_ceil_half_of_odd [Fintype V]
    {G : SimpleGraph V} (hn5 : 5 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    {k : ℕ∞} (hk : 1 ≤ k)
    (heq : strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2) :
    ∀ v : V, (Gᶜ.neighborSet v).encard ≤ 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, hl⟩ := hodd
  have hl2 : 2 ≤ l := by omega
  intro v
  by_contra! hgt
  have h2 : 2 ≤ (Gᶜ.neighborFinset v).card := by
    have hnc : (Gᶜ.neighborSet v).encard = ((Gᶜ.neighborFinset v).card : ℕ∞) := by
      rw [← Set.toFinite _ |>.cast_ncard_eq, ← Set.ncard_coe_finset]
      congr 2; ext w; simp
    rw [hnc] at hgt
    exact_mod_cast Order.add_one_le_of_lt hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨w₁, w₂, hw₁₂, hS_eq⟩ := Finset.card_eq_two.mp hScard
  have hadj1 : Gᶜ.Adj v w₁ := by
    have := hSsub (hS_eq ▸ Finset.mem_insert_self w₁ {w₂})
    simpa using this
  have hadj2 : Gᶜ.Adj v w₂ := by
    have := hSsub (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
    simpa using this
  rw [compl_adj] at hadj1 hadj2
  let T : Finset V := {v, w₁, w₂}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hadj1.1, hadj2.1]), Finset.card_pair hw₁₂]
  let U : Finset V := Tᶜ
  have hU_card : U.card = 2 * (l - 1) := by
    rw [Finset.card_compl, hT_card]; omega
  let eU : Fin (2 * (l - 1)) ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
  have heU_not_T : ∀ m : Fin (2 * (l - 1)), (eU m).1 ∉ T := fun m ↦ Finset.mem_compl.mp (eU m).2
  let B : Fin l → Finset V := fun i ↦
    if hi : i.val = 0 then T
    else {(eU ⟨2 * (i.val - 1), by have := i.isLt; omega⟩).1,
          (eU ⟨2 * (i.val - 1) + 1, by have := i.isLt; omega⟩).1}
  have hB_card : ∀ i : Fin l, (B i).card = if i.val = 0 then 3 else 2 := fun i ↦ by
    have hi_lt := i.isLt
    by_cases hi : i.val = 0
    · simp [B, hi, hT_card]
    · simp only [B, hi, ↓reduceDIte, ↓reduceIte]
      refine Finset.card_pair fun h ↦ ?_
      have := congrArg Fin.val (eU.injective (Subtype.ext h)); dsimp at this; omega
  have hB_disj : (Set.univ : Set (Fin l)).PairwiseDisjoint B := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact hij (Fin.ext (by omega))
    · simp only [B, hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxj
      simp only [B, hi, ↓reduceDIte] at hxi
      rcases hxj with rfl | rfl <;> exact heU_not_T _ hxi
    · simp only [B, hi, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxi
      simp only [B, hj, ↓reduceDIte] at hxj
      rcases hxi with rfl | rfl <;> exact heU_not_T _ hxj
    · simp only [B, hi, hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h | h <;>
        (have := Fin.ext_iff.mp (eU.injective (Subtype.ext h)); dsimp at this;
          exact hij (Fin.ext (by omega)))
  have hB_sum : (∑ i : Fin l, (B i).card) = Fintype.card V := by
    have hsplit : (∑ i : Fin l, (B i).card) =
        ∑ i : Fin l, (2 + if i.val = 0 then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hB_card i]; split_ifs <;> omega
    have hcnt : #{i : Fin l | i.val = 0} = 1 := by
      have heq0 : Finset.univ.filter (fun i : Fin l ↦ i.val = 0) = {(⟨0, by omega⟩ : Fin l)} := by
        ext i; simp [Fin.ext_iff]
      rw [heq0, Finset.card_singleton]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, hcnt, hl]
    simp; omega
  have hB_univ : Finset.univ.biUnion B = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hB_disj (Set.mem_univ i) (Set.mem_univ j) hij)]
    exact hB_sum
  have hex : ∀ x : V, ∃ i : Fin l, x ∈ B i := fun x ↦ by
    simpa using (hB_univ ▸ Finset.mem_univ x : x ∈ Finset.univ.biUnion B)
  let c : V → Fin l := fun x ↦ Classical.choose (hex x)
  have hfib : ∀ i : Fin l, ({x : V | c x = i} : Finset V) = B i := fun i ↦ by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
    refine ⟨fun h ↦ h ▸ Classical.choose_spec (hex x), fun hx ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hB_disj (Set.mem_univ _) (Set.mem_univ i) hne)
      (Classical.choose_spec (hex x)) hx
  have heq_col : IsEquitableColoring c := by
    rw [isEquitableColoring_iff_card_filter]
    intro i j; rw [hfib i, hfib j, hB_card i, hB_card j]; split_ifs <;> omega
  have htree_col : IsTreeColoring G k c := by
    intro i
    by_cases hi : i.val = 0
    · have hset : {x : V | c x = i} = (T : Set V) := by
        ext x
        have hx : x ∈ ({x : V | c x = i} : Finset V) ↔ x ∈ T := by rw [hfib i]; simp [B, hi]
        simpa using hx
      have hdeg1 : ∀ z : {x : V | c x = i},
          ((G.induce {x : V | c x = i}).neighborSet z).encard ≤ 1 := by
        intro ⟨z, hz⟩
        have hzT : z ∈ T := by rw [hset] at hz; exact hz
        have hnbr_sub : ((G.induce {x : V | c x = i}).neighborSet ⟨z, hz⟩ ⊆
            if z = v then ∅ else if z = w₁ then {⟨w₂, hset ▸ by simp [T]⟩}
            else {⟨w₁, hset ▸ by simp [T]⟩}) := by
          rintro ⟨y, hy⟩ hy_adj
          have hyT : y ∈ T := by rw [hset] at hy; exact hy
          change G.Adj z y at hy_adj
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT hyT
          rcases hzT with rfl | rfl | rfl
          · rcases hyT with rfl | rfl | rfl
            · exact absurd hy_adj (G.loopless.irrefl _)
            · exact absurd hy_adj hadj1.2
            · exact absurd hy_adj hadj2.2
          · simp only [hadj1.1.symm, ↓reduceIte, Set.mem_singleton_iff]
            rcases hyT with rfl | rfl | rfl
            · exact absurd hy_adj.symm hadj1.2
            · exact absurd hy_adj (G.loopless.irrefl _)
            · rfl
          · simp only [hadj2.1.symm, hw₁₂.symm, ↓reduceIte, Set.mem_singleton_iff]
            rcases hyT with rfl | rfl | rfl
            · exact absurd hy_adj.symm hadj2.2
            · rfl
            · exact absurd hy_adj (G.loopless.irrefl _)
        refine (Set.encard_mono hnbr_sub).trans ?_
        split_ifs <;> simp
      exact ⟨isAcyclic_of_neighborSet_encard_le_one hdeg1, fun z ↦ (hdeg1 z).trans hk⟩
    · have hset_eq : ({x : V | c x = i} : Set V) = (B i : Set V) := by
        rw [← hfib i]; ext x; simp
      have h2enc : ({x : V | c x = i} : Set V).encard = 2 := by
        rw [hset_eq, ← (Set.toFinite _).cast_ncard_eq, Set.ncard_coe_finset, hB_card i]
        simp [hi]
      have hdeg1 : ∀ z : {x : V | c x = i},
          ((G.induce {x : V | c x = i}).neighborSet z).encard ≤ 1 := fun z ↦ by
        have hsub : Subtype.val '' ((G.induce {x : V | c x = i}).neighborSet z) ⊆
            ({x : V | c x = i} \ {z.1}) := by
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨w.2, fun h ↦ hw.ne h.symm⟩
        have hdisj_z : Disjoint ({z.1} : Set V) ({x : V | c x = i} \ {z.1}) :=
          Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
        have hmem_z : z.1 ∈ {x : V | c x = i} := z.2
        have henc_sub : ({x : V | c x = i} \ {z.1}).encard + 1 =
            ({x : V | c x = i} : Set V).encard := by
          rw [← Set.encard_singleton z.1, add_comm, ← Set.encard_union_eq hdisj_z,
            Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmem_z]
        have h1_le : ({x : V | c x = i} \ {z.1}).encard ≤ 1 := by
          have := henc_sub.trans h2enc
          have hfin : ({x : V | c x = i} \ {z.1} : Set V).Finite := Set.toFinite _
          rw [← hfin.cast_ncard_eq] at this ⊢
          norm_cast at this ⊢; omega
        exact (Subtype.val_injective.encard_image _).symm.trans_le
          ((Set.encard_mono hsub).trans h1_le)
      exact ⟨isAcyclic_of_neighborSet_encard_le_one hdeg1, fun z ↦ (hdeg1 z).trans hk⟩
  have hcol : EquitablyTreeColorable G l k := ⟨c, heq_col, htree_col⟩
  have hle_l : strongEquitableVertexArboricity G k ≤ l :=
    (strongEquitableVertexArboricity_le_iff G k (by omega)).mpr fun t' ht' ↦ by
      rcases eq_or_lt_of_le ht' with rfl | hgt_t
      · exact hcol
      · exact equitablyTreeColorable_of_ceil_half_le G hk (by omega)
  omega

/-- Consequence of `compl_neighborSet_encard_le_one_of_eq_ceil_half_of_odd`: when `n ≥ 5` is odd,
`1 ≤ k`, and `va_k^≡(G) = (n + 1) / 2`, we have `va_k^≡(Gᶜ) = 1`. -/
private lemma strongEquitableVertexArboricity_eq_one_of_compl_eq_ceil_half_of_odd [Fintype V]
    {G : SimpleGraph V} (hn5 : 5 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    {k : ℕ∞} (hk : 1 ≤ k)
    (heq : strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2) :
    strongEquitableVertexArboricity Gᶜ k = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg := compl_neighborSet_encard_le_one_of_eq_ceil_half_of_odd hn5 hodd hk heq
  have hacyc : Gᶜ.IsAcyclic := isAcyclic_of_neighborSet_encard_le_one hdeg
  refine le_antisymm ?_ (one_le_strongEquitableVertexArboricity Gᶜ k)
  refine (strongEquitableVertexArboricity_le_iff Gᶜ k le_rfl).mpr fun t' ht' ↦ ?_
  obtain ⟨c, heq_c⟩ := exists_isEquitableColoring (V := V) ht'
  refine ⟨c, heq_c, fun i ↦ ⟨hacyc.induce _, fun v ↦ ?_⟩⟩
  have hsub : Subtype.val '' ((Gᶜ.induce {x : V | c x = i}).neighborSet v) ⊆
      Gᶜ.neighborSet v.1 := by rintro _ ⟨w, hw, rfl⟩; exact hw
  exact ((Subtype.val_injective.encard_image _).symm.trans_le
    ((Set.encard_mono hsub).trans (hdeg v.1))).trans hk

/-- Improved odd-order Nordhaus–Gaddum sum bounds: for any odd-order graph `G` of order
`n ≥ 5` and every `1 ≤ k : ℕ∞`, `2 ≤ va_k^≡(G) + va_k^≡(Gᶜ) ≤ 2 * ⌈n / 2⌉ - 2`. -/
theorem strongEquitableVertexArboricity_add_compl_bounds_of_odd [Fintype V] (G : SimpleGraph V)
    (hn5 : 5 ≤ Fintype.card V) (hodd : Odd (Fintype.card V)) {k : ℕ∞} (hk : 1 ≤ k) :
    2 ≤ strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k ∧
      strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k ≤
        2 * ((Fintype.card V + 1) / 2) - 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := strongEquitableVertexArboricity_bounds G hk
  have h2 := strongEquitableVertexArboricity_bounds Gᶜ hk
  obtain ⟨l, hl⟩ := hodd
  have hl2 : 2 ≤ l := by omega
  have hceil : (Fintype.card V + 1) / 2 = l + 1 := by omega
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_eq_of_le (hceil ▸ h1.2) with hlt1 | heq1
  · rcases Nat.lt_or_eq_of_le (hceil ▸ h2.2) with hlt2 | heq2
    · omega
    · have hG1 : strongEquitableVertexArboricity G k = 1 := by
        simpa [compl_compl] using
          strongEquitableVertexArboricity_eq_one_of_compl_eq_ceil_half_of_odd
            (G := Gᶜ) hn5 ⟨l, hl⟩ hk (hceil ▸ heq2)
      omega
  · have hGc1 : strongEquitableVertexArboricity Gᶜ k = 1 :=
      strongEquitableVertexArboricity_eq_one_of_compl_eq_ceil_half_of_odd
        hn5 ⟨l, hl⟩ hk (hceil ▸ heq1)
    omega

/-- Improved odd-order Nordhaus–Gaddum product bounds: for any odd-order graph `G` of order
`n ≥ 5` and every `1 ≤ k : ℕ∞`, `1 ≤ va_k^≡(G) * va_k^≡(Gᶜ) ≤ (⌈n / 2⌉ - 1) ^ 2`. -/
theorem strongEquitableVertexArboricity_mul_compl_bounds_of_odd [Fintype V] (G : SimpleGraph V)
    (hn5 : 5 ≤ Fintype.card V) (hodd : Odd (Fintype.card V)) {k : ℕ∞} (hk : 1 ≤ k) :
    1 ≤ strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k ∧
      strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k ≤
        ((Fintype.card V + 1) / 2 - 1) ^ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := strongEquitableVertexArboricity_bounds G hk
  have h2 := strongEquitableVertexArboricity_bounds Gᶜ hk
  obtain ⟨l, hl⟩ := hodd
  have hl2 : 2 ≤ l := by omega
  have hceil : (Fintype.card V + 1) / 2 = l + 1 := by omega
  refine ⟨Nat.succ_le_of_lt (Nat.mul_pos h1.1 h2.1), ?_⟩
  rw [hceil, Nat.add_sub_cancel, sq]
  rcases Nat.lt_or_eq_of_le (hceil ▸ h1.2) with hlt1 | heq1
  · rcases Nat.lt_or_eq_of_le (hceil ▸ h2.2) with hlt2 | heq2
    · exact Nat.mul_le_mul (by omega) (by omega)
    · have hG1 : strongEquitableVertexArboricity G k = 1 := by
        simpa [compl_compl] using
          strongEquitableVertexArboricity_eq_one_of_compl_eq_ceil_half_of_odd
            (G := Gᶜ) hn5 ⟨l, hl⟩ hk (hceil ▸ heq2)
      rw [hG1, heq2, one_mul]
      have : l + 1 ≤ l * l := by
        have h2l : 2 * l ≤ l * l := Nat.mul_le_mul_right l hl2
        omega
      exact this
  · have hGc1 : strongEquitableVertexArboricity Gᶜ k = 1 :=
      strongEquitableVertexArboricity_eq_one_of_compl_eq_ceil_half_of_odd
        hn5 ⟨l, hl⟩ hk (hceil ▸ heq1)
    rw [heq1, hGc1, mul_one]
    have : l + 1 ≤ l * l := by
      have h2l : 2 * l ≤ l * l := Nat.mul_le_mul_right l hl2
      omega
    exact this

/-- Counterexample at `k = 0` to the odd-order Nordhaus–Gaddum upper bounds:
`K₅ = ⊤ : SimpleGraph (Fin 5)` has `va_0^≡(K₅) = 5` and `va_0^≡(K₅ᶜ) = 1`, violating both the
sum (`6 > 4`) and product (`5 > 4`) bounds. -/
theorem not_add_and_mul_compl_odd_zero :
    let G : SimpleGraph (Fin 5) := ⊤
    ¬ (strongEquitableVertexArboricity G 0 + strongEquitableVertexArboricity Gᶜ 0 ≤
        2 * ((Fintype.card (Fin 5) + 1) / 2) - 2) ∧
    ¬ (strongEquitableVertexArboricity G 0 * strongEquitableVertexArboricity Gᶜ 0 ≤
        ((Fintype.card (Fin 5) + 1) / 2 - 1) ^ 2) := by
  intro G
  have hge5 : 5 ≤ strongEquitableVertexArboricity G 0 := by
    refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G ?_
    rintro ⟨c, -, htree⟩
    rw [isTreeColoring_zero_iff] at htree
    have hinj : Function.Injective c := fun x y hxy ↦ by
      by_contra hne
      exact htree (by simp [G, hne]) hxy
    have hle := Fintype.card_le_of_injective c hinj
    simp at hle
  have hge1 := one_le_strongEquitableVertexArboricity Gᶜ 0
  have hc5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  exact ⟨fun h ↦ by rw [hc5] at h; omega, fun h ↦ by
    rw [hc5] at h
    have hmul :
        5 * 1 ≤ strongEquitableVertexArboricity G 0 * strongEquitableVertexArboricity Gᶜ 0 :=
      Nat.mul_le_mul hge5 hge1
    omega⟩

end OddBounds

/-! ### 3. Self-Complementary Sharpness (Example 1) -/

section ExampleOne

/-- For every `1 ≤ k : ℕ∞`, `${va_k}^\equiv(C_5) = 2`. -/
theorem strongEquitableVertexArboricity_cycleGraph_five {k : ℕ∞} (hk : 1 ≤ k) :
    strongEquitableVertexArboricity (cycleGraph 5) k = 2 := by
  have hge2 : 2 ≤ strongEquitableVertexArboricity (cycleGraph 5) k := by
    refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable (cycleGraph 5) ?_
    rintro ⟨c, -, htree⟩
    let emb : cycleGraph 5 →g (cycleGraph 5).induce {v : Fin 5 | c v = 0} :=
      ⟨fun v ↦ ⟨v, Fin.eq_zero (c v)⟩, fun hadj ↦ hadj⟩
    have hacyc : (cycleGraph 5).IsAcyclic :=
      (htree 0).1.comap emb (fun _ _ h ↦ congrArg Subtype.val h)
    let w : (cycleGraph 5).Walk 0 0 :=
      Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
        (Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide)
          (Walk.cons (v := 0) (by decide) Walk.nil))))
    have hw : w.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩ <;> decide
    exact hacyc w hw
  have hle2_1 : strongEquitableVertexArboricity (cycleGraph 5) 1 ≤ 2 := by
    refine (strongEquitableVertexArboricity_le_iff (cycleGraph 5) 1 (by decide)).mpr fun t' ht' ↦ ?_
    rcases eq_or_lt_of_le ht' with rfl | hgt
    · let c : Fin 5 → Fin 2 := fun v ↦ if v = 2 ∨ v = 4 then 1 else 0
      refine ⟨c, isEquitableColoring_iff_card_filter.mpr (by decide), fun i ↦ ?_⟩
      have hdeg1 : ∀ z : {x : Fin 5 | c x = i},
          (((cycleGraph 5).induce {x : Fin 5 | c x = i}).neighborSet z).encard ≤ 1 := by
        rintro ⟨v, hv⟩
        refine Set.encard_le_one_iff.mpr ?_
        rintro ⟨a, ha⟩ ⟨b, hb⟩ ha_adj hb_adj
        change (cycleGraph 5).Adj v a at ha_adj
        change (cycleGraph 5).Adj v b at hb_adj
        have heq_ab : a = b := by
          fin_cases i <;> fin_cases v <;> simp [c] at hv <;>
            fin_cases a <;> simp [c] at ha <;>
            fin_cases b <;> simp [c] at hb <;>
            first | rfl | exact absurd ha_adj (by decide) | exact absurd hb_adj (by decide)
        exact Subtype.ext heq_ab
      exact ⟨isAcyclic_of_neighborSet_encard_le_one hdeg1, hdeg1⟩
    · exact equitablyTreeColorable_of_ceil_half_le (cycleGraph 5) le_rfl (by simp; omega)
  exact le_antisymm ((strongEquitableVertexArboricity_anti_k (cycleGraph 5) hk).trans hle2_1) hge2

/-- Upper-bound sharpness of the odd-order Nordhaus–Gaddum bounds at `n = 5` for all
`1 ≤ k : ℕ∞`: `cycleGraph 5` attains sum `4 = 2 * ⌈5 / 2⌉ - 2` and product
`4 = (⌈5 / 2⌉ - 1)^2`. -/
theorem strongEquitableVertexArboricity_add_compl_sharp_cycleGraph_five {k : ℕ∞} (hk : 1 ≤ k) :
    strongEquitableVertexArboricity (cycleGraph 5) k +
      strongEquitableVertexArboricity (cycleGraph 5)ᶜ k =
        2 * ((Fintype.card (Fin 5) + 1) / 2) - 2 ∧
    strongEquitableVertexArboricity (cycleGraph 5) k *
      strongEquitableVertexArboricity (cycleGraph 5)ᶜ k =
        ((Fintype.card (Fin 5) + 1) / 2 - 1) ^ 2 := by
  have hc : strongEquitableVertexArboricity (cycleGraph 5)ᶜ k = 2 := by
    rw [← iso_strongEquitableVertexArboricity_eq cycleGraphFiveIsoCompl k]
    exact strongEquitableVertexArboricity_cycleGraph_five hk
  rw [strongEquitableVertexArboricity_cycleGraph_five hk, hc, Fintype.card_fin]
  decide

end ExampleOne

/-! ### 4. Lower-Bound Characterization (Proposition 4.3) -/

section LowerCharacterization

variable {V : Type*}

/-- Lift a graph isomorphism `G ≃g H` to complements `Gᶜ ≃g Hᶜ` without unfolding `sum`. -/
private def isoCompl {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {_ _} ↦ by
    simp only [compl_adj, RelIso.coe_fn_toEquiv, e.injective.ne_iff, e.map_rel_iff]

/-- Double-complement involution isomorphism `Hᶜᶜ ≃g H`. -/
private def complInvol (H : SimpleGraph V) : Hᶜᶜ ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := fun {_ _} ↦ by simp

/-- Sum of edge counts of `G` and `Gᶜ` equals `choose (Fintype.card V) 2`. -/
private lemma card_edgeFinset_add_compl [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  rw [← card_edgeFinset_top_eq_card_choose_two (V := V)]
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := Finset.disjoint_left.mpr fun e he hec ↦ by
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he hec
    exact hec.2 he
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
    by_cases huv : u = v <;> simp [huv, em]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Any `3`-vertex graph `H` with `#H.edgeFinset = 1` satisfies `H ≃g pathGraph 2 ⊕g ⊥` and
`Hᶜ ≃g pathGraph 3`. -/
private lemma iso_of_card_three_of_card_edgeFinset_eq_one [Fintype V]
    (hcard : Fintype.card V = 3) (H : SimpleGraph V) [DecidableRel H.Adj]
    (he : #H.edgeFinset = 1) :
    Nonempty (H ≃g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1)))) ∧
      Nonempty (Hᶜ ≃g pathGraph 3) := by
  classical
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp he
  induction e using Sym2.ind with | _ a c =>
  have hac_adj : H.Adj a c :=
    H.mem_edgeSet.mp (H.mem_edgeFinset.mp (he_eq ▸ Finset.mem_singleton_self _))
  have hac : a ≠ c := hac_adj.ne
  have hrest_card : ((Finset.univ.erase a).erase c).card = 1 := by
    have ha := Finset.card_erase_of_mem (Finset.mem_univ a)
    have hc := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩)
    rw [Finset.card_univ, hcard] at ha
    omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrest_card
  have hb_mem : b ∈ (Finset.univ.erase a).erase c := hb_eq ▸ Finset.mem_singleton_self b
  have hbc : b ≠ c := (Finset.mem_erase.mp hb_mem).1
  have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
  have hadj_iff : ∀ u v : V, H.Adj u v ↔ s(u, v) = s(a, c) := fun u v ↦ by
    rw [← H.mem_edgeSet, ← H.mem_edgeFinset, he_eq, Finset.mem_singleton]
  have hmem : ∀ v : V, v = a ∨ v = b ∨ v = c := fun v ↦ by
    by_cases hva : v = a
    · exact Or.inl hva
    · by_cases hvc : v = c
      · exact Or.inr (Or.inr hvc)
      · have hv_mem : v ∈ (Finset.univ.erase a).erase c :=
          Finset.mem_erase.mpr ⟨hvc, Finset.mem_erase.mpr ⟨hva, Finset.mem_univ v⟩⟩
        rw [hb_eq, Finset.mem_singleton] at hv_mem
        exact Or.inr (Or.inl hv_mem)
  let eqvSum : V ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun v ↦ if v = a then Sum.inl 0 else if v = c then Sum.inl 1 else Sum.inr 0
      invFun
        | Sum.inl ⟨0, _⟩ => a
        | Sum.inl ⟨1, _⟩ => c
        | Sum.inr _ => b
      left_inv := fun v ↦ by
        rcases hmem v with rfl | rfl | rfl <;> simp [hba, hbc, hac.symm]
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i <;> simp [hac.symm]
        · rw [Fin.eq_zero j]; simp [hba, hbc] }
  have hIsoSum : H ≃g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))) :=
    { toEquiv := eqvSum
      map_rel_iff' := fun {u v} ↦ by
        rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl <;>
          simp [eqvSum, hadj_iff, hac, hac.symm, hba, hbc, pathGraph_adj] }
  let eqvP3 : V ≃ Fin 3 :=
    { toFun := fun v ↦ if v = a then 0 else if v = b then 1 else 2
      invFun
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => c
      left_inv := fun v ↦ by
        rcases hmem v with rfl | rfl | rfl <;> simp [hba, hac.symm, hbc.symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [hba, hac.symm, hbc.symm] }
  have hIsoP3 : Hᶜ ≃g pathGraph 3 :=
    { toEquiv := eqvP3
      map_rel_iff' := fun {u v} ↦ by
        rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl <;>
          simp [eqvP3, compl_adj, hadj_iff, hac, hac.symm, hba, hba.symm, hbc, hbc.symm,
            pathGraph_adj] }
  exact ⟨⟨hIsoSum⟩, ⟨hIsoP3⟩⟩

/-- Any `4`-vertex graph `G` with `G.IsAcyclic` and `Gᶜ.IsAcyclic` is isomorphic to
`pathGraph 4`. -/
private lemma iso_pathGraph_four_of_isAcyclic_compl [Fintype V]
    (hcard : Fintype.card V = 4) {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hGc : Gᶜ.IsAcyclic) : Nonempty (G ≃g pathGraph 4) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnc_G : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  have hnc_Gc : Gᶜ.edgeSet.ncard = #Gᶜ.edgeFinset := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  have heG := hG.ncard_edgeSet_add_one_le_card
  have heGc := hGc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, hcard, hnc_G] at heG
  rw [Nat.card_eq_fintype_card, hcard, hnc_Gc] at heGc
  have hsum := card_edgeFinset_add_compl G
  rw [hcard] at hsum
  have hE : #G.edgeFinset = 3 := by
    have : Nat.choose 4 2 = 6 := by decide
    omega
  have hEc : #Gᶜ.edgeFinset = 3 := by
    have : Nat.choose 4 2 = 6 := by decide
    omega
  have hmax2 : G.maxDegree ≤ 2 := by
    by_contra! hgt
    have hlt4 := G.maxDegree_lt_card_verts
    rw [hcard] at hlt4
    have hdeg3 : G.maxDegree = 3 := by omega
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hdeg3] at hv
    have hsum_deg := G.sum_degrees_eq_twice_card_edges
    rw [hE] at hsum_deg
    have hv_nbr : G.neighborFinset v = Finset.univ.erase v := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ Finset.mem_erase.mpr
        ⟨(G.mem_neighborFinset v w).mp hw |>.ne', Finset.mem_univ w⟩) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard,
        G.card_neighborFinset_eq_degree, ← hv]
    have hadj_all : ∀ w : V, w ≠ v → G.Adj v w := fun w hw ↦
      (G.mem_neighborFinset v w).mp (hv_nbr ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
    have hdeg_ge1 : ∀ w ∈ Finset.univ.erase v, 1 ≤ G.degree w := fun w hw ↦ by
      have hadj : G.Adj w v := (hadj_all w (Finset.mem_erase.mp hw).1).symm
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset w v).mpr hadj⟩
    have hsum_rest : ∑ w ∈ Finset.univ.erase v, G.degree w = 3 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun w ↦ G.degree w) (Finset.mem_univ v)
      rw [← hv] at hadd; omega
    have hdeg1_all : ∀ w ∈ Finset.univ.erase v, G.degree w = 1 := fun w hw ↦ by
      by_contra hne
      have hge2 : 2 ≤ G.degree w := by have := hdeg_ge1 w hw; omega
      have hrest := Finset.add_sum_erase (Finset.univ.erase v) (fun z ↦ G.degree z) hw
      have hsub_sum : ((Finset.univ.erase v).erase w).card ≤
          ∑ z ∈ (Finset.univ.erase v).erase w, G.degree z := by
        simpa [smul_eq_mul] using Finset.card_nsmul_le_sum ((Finset.univ.erase v).erase w)
          (fun z ↦ G.degree z) 1 fun z hz ↦ hdeg_ge1 z (Finset.mem_erase.mp hz).2
      have hcard_er : ((Finset.univ.erase v).erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hcard]
      omega
    have hno_edge : ∀ x ∈ Finset.univ.erase v, ∀ y ∈ Finset.univ.erase v, ¬ G.Adj x y :=
      fun x hx y hy hxy ↦ by
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hvy : y ≠ v := (Finset.mem_erase.mp hy).1
        have hmem_v : v ∈ G.neighborFinset x :=
          (G.mem_neighborFinset x v).mpr (hadj_all x hxv).symm
        have hmem_y : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
        have h2 : 2 ≤ G.degree x := by
          rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hvy.symm]
          exact Finset.card_le_card fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hmem_v
            · rw [Finset.mem_singleton.mp hz']; exact hmem_y
        have := hdeg1_all x hx
        omega
    obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] :
        (Finset.univ.erase v).card = 3)
    have ha_er : a ∈ Finset.univ.erase v := hset ▸ by simp
    have hb_er : b ∈ Finset.univ.erase v := hset ▸ by simp
    have hc_er : c ∈ Finset.univ.erase v := hset ▸ by simp
    have hc_ab : Gᶜ.Adj a b := ⟨hab, hno_edge a ha_er b hb_er⟩
    have hc_bc : Gᶜ.Adj b c := ⟨hbc, hno_edge b hb_er c hc_er⟩
    have hc_ca : Gᶜ.Adj c a := ⟨hac.symm, hno_edge c hc_er a ha_er⟩
    let w : Gᶜ.Walk a a := Walk.cons hc_ab (Walk.cons hc_bc (Walk.cons hc_ca Walk.nil))
    have hw : w.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
      · simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, Sym2.eq_iff, and_true]
        refine ⟨⟨⟨fun h ↦ hab h.1, hac⟩, ⟨fun h ↦ hac h.1, fun h ↦ hbc h.2⟩⟩,
          ⟨⟨fun h ↦ hbc h.1, hab.symm⟩, not_false⟩⟩
      · simp [w, hbc, hab.symm, hac.symm]
    exact hGc w hw
  obtain ⟨f⟩ := (isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl hcard).mp
    ⟨hG, hmax2⟩
  let eqv : Fin 4 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hcard]⟩)
  have hle : (pathGraph 4).map eqv.toEmbedding ≤ Gᶜ := by
    intro u v huv
    rw [map_adj] at huv
    obtain ⟨i, j, hij, rfl, rfl⟩ := huv
    exact f.toHom.map_rel hij
  have hcard_map : #((pathGraph 4).map eqv.toEmbedding).edgeFinset = 3 := by
    have hiso_map : pathGraph 4 ≃g (pathGraph 4).map eqv.toEmbedding := Iso.map eqv (pathGraph 4)
    have hfin_p4 : #(pathGraph 4).edgeFinset = 3 := by decide
    have hcard_eq : Fintype.card (pathGraph 4).edgeSet =
        Fintype.card ((pathGraph 4).map eqv.toEmbedding).edgeSet :=
      Fintype.card_congr hiso_map.mapEdgeSet
    rwa [edgeFinset_card, ← hcard_eq, ← edgeFinset_card]
  have hedge_eq : ((pathGraph 4).map eqv.toEmbedding).edgeFinset = Gᶜ.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono hle) (by rw [hcard_map, hEc])
  have hgraph_eq : (pathGraph 4).map eqv.toEmbedding = Gᶜ :=
    edgeFinset_inj.mp hedge_eq
  have hiso_Gc : pathGraph 4 ≃g Gᶜ := by
    rw [← hgraph_eq]
    exact Iso.map eqv (pathGraph 4)
  have hiso_compl : (pathGraph 4)ᶜ ≃g G := by
    simpa [compl_compl] using isoCompl hiso_Gc
  exact ⟨(pathGraphFourComplIso.trans hiso_compl).symm⟩

/-- For `(pathGraph 2) ⊕g (⊥ : SimpleGraph (Fin 1))`, its complement is isomorphic to
`pathGraph 3`. -/
private lemma compl_pathGraph_two_sum_bot_iso :
    Nonempty ((pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1)))ᶜ ≃g pathGraph 3) := by
  let eqv : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
    { toFun
        | Sum.inl ⟨0, _⟩ => 0
        | Sum.inl ⟨1, _⟩ => 2
        | Sum.inr _ => 1
      invFun
        | ⟨0, _⟩ => Sum.inl 0
        | ⟨1, _⟩ => Sum.inr 0
        | ⟨2, _⟩ => Sum.inl 1
      left_inv := fun x ↦ by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨{ toEquiv := eqv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  rcases a with i | j <;> rcases b with k | l
  · fin_cases i <;> fin_cases k <;> simp [eqv, compl_adj, pathGraph_adj]
  · fin_cases i <;> (fin_cases l; simp [eqv, pathGraph_adj])
  · fin_cases j; fin_cases k <;> simp [eqv, pathGraph_adj]
  · fin_cases j; fin_cases l; simp [eqv]

/-- Acyclicity of `pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))`. -/
private lemma isAcyclic_pathGraph_two_sum_bot :
    (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).IsAcyclic := by
  classical
  refine isAcyclic_of_neighborSet_encard_le_one fun v ↦ ?_
  rcases v with i | j
  · fin_cases i
    · have hsub : (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).neighborSet (Sum.inl 0) ⊆
          {Sum.inl 1} := fun x hx ↦ by
        rcases x with k | l
        · fin_cases k <;> simp_all [pathGraph_adj]
        · simp at hx
      exact (Set.encard_mono hsub).trans (by simp)
    · have hsub : (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).neighborSet (Sum.inl 1) ⊆
          {Sum.inl 0} := fun x hx ↦ by
        rcases x with k | l
        · fin_cases k <;> simp_all [pathGraph_adj]
        · simp at hx
      exact (Set.encard_mono hsub).trans (by simp)
  · fin_cases j
    have hsub : (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).neighborSet (Sum.inr 0) ⊆ ∅ :=
      fun x hx ↦ by
        rcases x with k | l <;> simp at hx
    exact (Set.encard_mono hsub).trans (by simp)

/-- Unrestricted characterization of Nordhaus–Gaddum lower-bound equality over `2 ≤ |V|`:
`va_k^≡(G) + va_k^≡(Gᶜ) = 2 ∨ va_k^≡(G) * va_k^≡(Gᶜ) = 1` if and only if `G` is one of `P₄`
(`2 ≤ k`), `P₃` (`2 ≤ k`), `P₂ ⊕ K₁` (`2 ≤ k`), `P₂` (`1 ≤ k`), or `2K₁` (`1 ≤ k`). -/
theorem strongEquitableVertexArboricity_nordhausGaddum_lower_iff [Fintype V]
    (G : SimpleGraph V) (hn2 : 2 ≤ Fintype.card V) (k : ℕ∞) :
    (strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k = 2 ∨
      strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k = 1) ↔
      (2 ≤ k ∧ Nonempty (G ≃g pathGraph 4)) ∨
      (2 ≤ k ∧ Nonempty (G ≃g pathGraph 3)) ∨
      (2 ≤ k ∧ Nonempty (G ≃g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))))) ∨
      (1 ≤ k ∧ Nonempty (G ≃g pathGraph 2)) ∨
      (1 ≤ k ∧ Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2)))) := by
  classical
  have h1G := one_le_strongEquitableVertexArboricity G k
  have h1Gc := one_le_strongEquitableVertexArboricity Gᶜ k
  have hlhs : (strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k = 2 ∨
      strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k = 1) ↔
      strongEquitableVertexArboricity G k = 1 ∧ strongEquitableVertexArboricity Gᶜ k = 1 := by
    constructor
    · rintro (hsum | hmul)
      · omega
      · have hleG : strongEquitableVertexArboricity G k ≤
            strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hleGc : strongEquitableVertexArboricity Gᶜ k ≤
            strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
    · rintro ⟨h1, h2⟩
      left; omega
  rw [hlhs, strongEquitableVertexArboricity_eq_one_iff_enat,
    strongEquitableVertexArboricity_eq_one_iff_enat]
  constructor
  · rintro ⟨⟨hG, hdegG⟩, ⟨hGc, hdegGc⟩⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hnc_G : G.edgeSet.ncard = #G.edgeFinset := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    have hnc_Gc : Gᶜ.edgeSet.ncard = #Gᶜ.edgeFinset := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    have heG := hG.ncard_edgeSet_add_one_le_card
    have heGc := hGc.ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card, hnc_G] at heG
    rw [Nat.card_eq_fintype_card, hnc_Gc] at heGc
    have hsum := card_edgeFinset_add_compl G
    have hn4 : Fintype.card V ≤ 4 := by
      by_contra! hn5
      have h5n : 5 * (Fintype.card V - 1) ≤ Fintype.card V * (Fintype.card V - 1) :=
        Nat.mul_le_mul_right _ hn5
      have hch : (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) / 2 :=
        Nat.choose_two_right _
      have hdiv : 2 * (Fintype.card V - 1) + 1 ≤ (Fintype.card V).choose 2 := by
        rw [hch]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
      omega
    rcases (by omega : Fintype.card V = 2 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4)
        with h2 | h3 | h4
    · let eqv : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
      have hiso : G ≃g G.map eqv.toEmbedding := Iso.map eqv G
      have hfin2 : ∀ H : SimpleGraph (Fin 2), H = ⊤ ∨ H = ⊥ := fun H ↦ by
        by_cases hadj : H.Adj 0 1
        · left; ext a b; fin_cases a <;> fin_cases b <;> simp [hadj, hadj.symm]
        · right; ext a b; fin_cases a <;> fin_cases b <;> simp [hadj, mt Adj.symm hadj]
      rcases hfin2 (G.map eqv.toEmbedding) with htop | hbot
      · have hiso_top : G ≃g (⊤ : SimpleGraph (Fin 2)) := htop ▸ hiso
        have h1k : 1 ≤ k := by
          have hd : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
          have heq_deg : G.maxDegree = 1 := hiso_top.maxDegree_eq ▸ hd
          exact le_trans (by norm_cast; omega) hdegG
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1k, ⟨pathGraph_two_eq_top ▸ hiso_top⟩⟩)))
      · have hiso_bot : G ≃g (⊥ : SimpleGraph (Fin 2)) := hbot ▸ hiso
        have h1k : 1 ≤ k := by
          have hd : (⊥ : SimpleGraph (Fin 2))ᶜ.maxDegree = 1 := by decide
          have hiso_c : Gᶜ ≃g (⊥ : SimpleGraph (Fin 2))ᶜ := isoCompl hiso_bot
          have heq_deg : Gᶜ.maxDegree = 1 := hiso_c.maxDegree_eq ▸ hd
          exact le_trans (by norm_cast; omega) hdegGc
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1k, ⟨hiso_bot⟩⟩)))
    · have hchoose : Nat.choose 3 2 = 3 := by decide
      rw [h3, hchoose] at hsum
      rcases (by omega : #G.edgeFinset = 1 ∨ #Gᶜ.edgeFinset = 1) with he1 | hec1
      · obtain ⟨hiso, hiso_c⟩ := iso_of_card_three_of_card_edgeFinset_eq_one h3 G he1
        obtain ⟨e⟩ := hiso_c
        have hmax2 : (pathGraph 3).maxDegree = 2 := by decide
        have hk2 : 2 ≤ k := by
          have : Gᶜ.maxDegree = 2 := e.maxDegree_eq.trans hmax2
          exact le_trans (by norm_cast; omega) hdegGc
        exact Or.inr (Or.inr (Or.inl ⟨hk2, hiso⟩))
      · obtain ⟨-, hiso_cc⟩ := iso_of_card_three_of_card_edgeFinset_eq_one h3 Gᶜ hec1
        obtain ⟨e⟩ := hiso_cc
        have he' : Nonempty (G ≃g pathGraph 3) := ⟨by simpa [compl_compl] using e⟩
        have hmax2 : (pathGraph 3).maxDegree = 2 := by decide
        have hk2 : 2 ≤ k := by
          have : G.maxDegree = 2 := he'.some.maxDegree_eq.trans hmax2
          exact le_trans (by norm_cast; omega) hdegG
        exact Or.inr (Or.inl ⟨hk2, he'⟩)
    · obtain ⟨e⟩ := iso_pathGraph_four_of_isAcyclic_compl h4 hG hGc
      have hmax2 : (pathGraph 4).maxDegree = 2 := by decide
      have hk2 : 2 ≤ k := by
        have : G.maxDegree = 2 := e.maxDegree_eq.trans hmax2
        exact le_trans (by norm_cast; omega) hdegG
      exact Or.inl ⟨hk2, ⟨e⟩⟩
  · rintro (⟨hk2, ⟨e⟩⟩ | ⟨hk2, ⟨e⟩⟩ | ⟨hk2, ⟨e⟩⟩ | ⟨hk1, ⟨e⟩⟩ | ⟨hk1, ⟨e⟩⟩)
    · have hiso_c : Gᶜ ≃g (pathGraph 4)ᶜ := isoCompl e
      have ec : Gᶜ ≃g pathGraph 4 := hiso_c.trans pathGraphFourComplIso.symm
      have hmax : (pathGraph 4).maxDegree ≤ 2 := by decide
      exact ⟨⟨Iso.isAcyclic_iff e |>.mpr (isAcyclic_pathGraph 4),
        (Nat.cast_le.mpr (e.maxDegree_eq ▸ hmax)).trans hk2⟩,
        ⟨Iso.isAcyclic_iff ec |>.mpr (isAcyclic_pathGraph 4),
        (Nat.cast_le.mpr (ec.maxDegree_eq ▸ hmax)).trans hk2⟩⟩
    · have hiso_c : Gᶜ ≃g (pathGraph 3)ᶜ := isoCompl e
      obtain ⟨e_sum⟩ := compl_pathGraph_two_sum_bot_iso
      have ec : Gᶜ ≃g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))) :=
        hiso_c.trans ((isoCompl e_sum).symm.trans (complInvol _))
      have hmax3 : (pathGraph 3).maxDegree ≤ 2 := by decide
      have hmax_s : (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).maxDegree ≤ 2 := by
        have hlt := (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).maxDegree_lt_card_verts
        simp at hlt; omega
      exact ⟨⟨Iso.isAcyclic_iff e |>.mpr (isAcyclic_pathGraph 3),
        (Nat.cast_le.mpr (e.maxDegree_eq ▸ hmax3)).trans hk2⟩,
        ⟨Iso.isAcyclic_iff ec |>.mpr isAcyclic_pathGraph_two_sum_bot,
        (Nat.cast_le.mpr (ec.maxDegree_eq ▸ hmax_s)).trans hk2⟩⟩
    · have hiso_c : Gᶜ ≃g (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1)))ᶜ := isoCompl e
      obtain ⟨e_p3⟩ := compl_pathGraph_two_sum_bot_iso
      have ec : Gᶜ ≃g pathGraph 3 := hiso_c.trans e_p3
      have hmax3 : (pathGraph 3).maxDegree ≤ 2 := by decide
      have hmax_s : (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).maxDegree ≤ 2 := by
        have hlt := (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).maxDegree_lt_card_verts
        simp at hlt; omega
      exact ⟨⟨Iso.isAcyclic_iff e |>.mpr isAcyclic_pathGraph_two_sum_bot,
        (Nat.cast_le.mpr (e.maxDegree_eq ▸ hmax_s)).trans hk2⟩,
        ⟨Iso.isAcyclic_iff ec |>.mpr (isAcyclic_pathGraph 3),
        (Nat.cast_le.mpr (ec.maxDegree_eq ▸ hmax3)).trans hk2⟩⟩
    · have hiso_c : Gᶜ ≃g (pathGraph 2)ᶜ := isoCompl e
      have hmax2 : (pathGraph 2).maxDegree ≤ 1 := by decide
      have hmax2c : (pathGraph 2)ᶜ.maxDegree ≤ 1 := by
        have hlt := (pathGraph 2)ᶜ.maxDegree_lt_card_verts
        simp at hlt; omega
      have hbot2c : (pathGraph 2)ᶜ = ⊥ := by rw [pathGraph_two_eq_top, compl_top]
      exact ⟨⟨Iso.isAcyclic_iff e |>.mpr (isAcyclic_pathGraph 2),
        (Nat.cast_le.mpr (e.maxDegree_eq ▸ hmax2)).trans hk1⟩,
        ⟨Iso.isAcyclic_iff hiso_c |>.mpr (hbot2c ▸ isAcyclic_bot),
        (Nat.cast_le.mpr (hiso_c.maxDegree_eq ▸ hmax2c)).trans hk1⟩⟩
    · have hiso_c : Gᶜ ≃g (⊥ : SimpleGraph (Fin 2))ᶜ := isoCompl e
      have hmax_b : (⊥ : SimpleGraph (Fin 2)).maxDegree ≤ 1 := by decide
      have hmax_bc : (⊥ : SimpleGraph (Fin 2))ᶜ.maxDegree ≤ 1 := by
        have hlt := (⊥ : SimpleGraph (Fin 2))ᶜ.maxDegree_lt_card_verts
        simp only [Fintype.card_fin] at hlt; omega
      have hbc : (⊥ : SimpleGraph (Fin 2))ᶜ = pathGraph 2 := by
        rw [compl_bot, pathGraph_two_eq_top]
      exact ⟨⟨Iso.isAcyclic_iff e |>.mpr isAcyclic_bot,
        (Nat.cast_le.mpr (e.maxDegree_eq ▸ hmax_b)).trans hk1⟩,
        ⟨Iso.isAcyclic_iff hiso_c |>.mpr (hbc ▸ isAcyclic_pathGraph 2),
        (Nat.cast_le.mpr (hiso_c.maxDegree_eq ▸ hmax_bc)).trans hk1⟩⟩

/-- `(pathGraph 3)ᶜ` is not connected (`0` and `2` form a `K₂` isolated from `1`). -/
theorem not_connected_compl_pathGraph_three : ¬ (pathGraph 3)ᶜ.Connected := by
  intro hc
  obtain ⟨w⟩ := hc.preconnected 1 0
  match w with
  | .cons (v := v₁) hadj _ =>
    fin_cases v₁ <;> revert hadj <;> decide

/-- `pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))` is not connected. -/
theorem not_connected_pathGraph_two_sum_bot :
    ¬ (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))).Connected :=
  not_connected_sum

/-- `(pathGraph 2)ᶜ` is not connected (`(pathGraph 2)ᶜ = ⊥`). -/
theorem not_connected_compl_pathGraph_two : ¬ (pathGraph 2)ᶜ.Connected := by
  intro hc
  obtain ⟨w⟩ := hc.preconnected 0 1
  match w with
  | .cons (v := v₁) hadj _ =>
    fin_cases v₁ <;> revert hadj <;> decide

/-- `⊥ : SimpleGraph (Fin 2)` is not connected. -/
theorem not_connected_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := by
  intro hc
  obtain ⟨w⟩ := hc.preconnected 0 1
  match w with
  | .cons hadj _ => simp at hadj

/-- Connected specialization of the Nordhaus–Gaddum lower-bound characterization: under
`G.Connected ∧ Gᶜ.Connected` and `2 ≤ Fintype.card V`, `va_k^≡(G) + va_k^≡(Gᶜ) = 2` or
`va_k^≡(G) * va_k^≡(Gᶜ) = 1` if and only if `2 ≤ k` and `G ≃g pathGraph 4` (since the other
four graphs fail `G.Connected ∧ Gᶜ.Connected`). -/
theorem strongEquitableVertexArboricity_nordhausGaddum_lower_iff_of_connected [Fintype V]
    (G : SimpleGraph V) (hn2 : 2 ≤ Fintype.card V) (hcG : G.Connected) (hcGc : Gᶜ.Connected)
    (k : ℕ∞) :
    (strongEquitableVertexArboricity G k + strongEquitableVertexArboricity Gᶜ k = 2 ∨
      strongEquitableVertexArboricity G k * strongEquitableVertexArboricity Gᶜ k = 1) ↔
      2 ≤ k ∧ Nonempty (G ≃g pathGraph 4) := by
  rw [strongEquitableVertexArboricity_nordhausGaddum_lower_iff G hn2 k]
  refine ⟨?_, Or.inl⟩
  rintro (h4 | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩)
  · exact h4
  · exact (not_connected_compl_pathGraph_three (((isoCompl e).connected_iff).mp hcGc)).elim
  · exact (not_connected_pathGraph_two_sum_bot (e.connected_iff.mp hcG)).elim
  · exact (not_connected_compl_pathGraph_two (((isoCompl e).connected_iff).mp hcGc)).elim
  · exact (not_connected_bot_fin_two (e.connected_iff.mp hcG)).elim

end LowerCharacterization

end Papers.arxiv_1506_00132
