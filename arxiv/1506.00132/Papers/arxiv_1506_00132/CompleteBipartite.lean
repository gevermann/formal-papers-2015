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

public import Papers.arxiv_1506_00132.Defs

/-!
# Complete Bipartite Graphs and Strong Equitable Vertex $2$-Arboricity (`arXiv:1506.00132`)

Formalizes Section 2.1 (*Results for complete bipartite graphs*) of Yaping Mao, Zhiwei Guo,
Hong-Jian Lai, and Haixing Zhao, *On the Equitable Vertex Arboricity of Graphs*
(`arXiv:1506.00132` v1, `main.tex`, lines 238–347).

For $1 \le \ell \le n$, we establish the sharp upper bound
$${va_2}^\equiv(K_{n, n + \ell}) \le 2 \left\lfloor \frac{n + \ell + 1}{3} \right\rfloor$$
by combining balanced colorings of size at most $3$ whenever $2n + \ell \le 3q$ with an explicit
equitable $(2m, 2)$-tree-coloring on $K_{3m, 3m + 1}$ at the boundary $q = 2m$ (placing four
right-hand vertices in one independent color class and partitioning the remaining $6m - 3$ vertices
into $2m - 1$ classes of size $3$). We then prove that in any $2$-tree-coloring of $K_{n, n + \ell}$
every color class of cardinality at least $4$ lies within a single partite set, deduce the exact
value ${va_2}^\equiv(K_{3t, 3t + 1}) = 2 \lfloor (3t + 2) / 3 \rfloor$ for $1 \le t \le 2$, and
conclude sharpness of the general upper bound.

## Main declarations

- `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeBipartiteGraph_le`:
  upper bound ${va_2}^\equiv(K_{n, n + \ell}) \le 2 \lfloor (n + \ell + 1) / 3 \rfloor$ for
  $1 \le \ell \le n$.
- `Papers.arxiv_1506_00132.mem_same_part_of_isTreeColoring_completeBipartiteGraph`:
  any color class of size at least $4$ in a $2$-tree-coloring of $K_{n, n + \ell}$ is contained in
  a single partite set.
- `Papers.arxiv_1506_00132.mem_same_part_of_isEquitableTreeColoring_completeBipartiteGraph`:
  equitable $2$-tree-coloring specialization of the single-partite-set property for color classes
  of size at least $4$.
- `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeBipartiteGraph_three_mul`:
  exact evaluation ${va_2}^\equiv(K_{3t, 3t + 1}) = 2 \lfloor (3t + 2) / 3 \rfloor$ for
  $1 \le t \le 2$.
- `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeBipartiteGraph_of_three_mul`:
  statement of the exact evaluation for $K_{n, n + 1}$ under $n = 3t$ with $1 \le t \le 2$.
- `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeBipartiteGraph_sharp`:
  existence of $1 \le \ell \le n$ attaining equality in the complete-bipartite upper bound.

## Source correspondence

- `main.tex`, Section 2.1 (lines 238–347):
  - Theorem 2.1 (lines 245–306):
    `strongEquitableVertexArboricity_completeBipartiteGraph_le` and
    `strongEquitableVertexArboricity_completeBipartiteGraph_sharp`.
  - Lemma 2.1 (lines 309–322):
    `mem_same_part_of_isTreeColoring_completeBipartiteGraph` and
    `mem_same_part_of_isEquitableTreeColoring_completeBipartiteGraph`.
  - Proposition 2.1 (lines 323–347):
    `strongEquitableVertexArboricity_completeBipartiteGraph_three_mul` and
    `strongEquitableVertexArboricity_completeBipartiteGraph_of_three_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_1506_00132

open SimpleGraph

/-! ### 1. Upper Bound for Complete Bipartite Graphs -/

section UpperBound

private lemma isAcyclic_and_neighborSet_le_two_of_isBipartite_of_encard_le_three {V : Type*}
    {G : SimpleGraph V} (hG : G.IsBipartite) {S : Set V} (hS : S.encard ≤ 3) :
    (G.induce S).IsAcyclic ∧ ∀ v : S, ((G.induce S).neighborSet v).encard ≤ 2 := by
  classical
  let c' : V → Option V := fun v ↦ if v ∈ S then none else some v
  have hc' : ∀ o : Option V, {v : V | c' v = o}.encard ≤ 3 := by
    rintro (_ | w)
    · have heq : {v : V | c' v = none} = S := by
        ext v
        simp [c']
      simpa [heq] using hS
    · have hsub : {v : V | c' v = some w} ⊆ ({w} : Set V) := by
        intro v hv
        simp only [Set.mem_ofPred_eq, c'] at hv
        split_ifs at hv with hvS
        exact Set.mem_singleton_iff.mpr (Option.some.inj hv)
      exact (Set.encard_mono hsub).trans (by simp)
  have hnone :=
    isTreeColoring_of_isBipartite_of_encard_le_three hG (k := 2) le_rfl (c := c') hc' none
  have heq : {v : V | c' v = none} = S := by
    ext v
    simp [c']
  rwa [heq] at hnone

private lemma equitablyTreeColorable_bipartite_of_card_le_three_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {q : ℕ} (hq1 : 1 ≤ q)
    (hcard : Fintype.card V ≤ 3 * q) : EquitablyTreeColorable G q 2 := by
  obtain ⟨c, heq⟩ := exists_isEquitableColoring (V := V) hq1
  refine equitablyTreeColorable_iff.mpr ⟨c, isEquitableTreeColoring_iff.mpr ⟨heq, ?_⟩⟩
  refine isTreeColoring_of_isBipartite_of_encard_le_three hG le_rfl fun i ↦ ?_
  classical
  have hnc : ({v : V | c v = i} : Set V).ncard = #{v : V | c v = i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [← (Set.toFinite _).cast_ncard_eq, hnc]
  have hfin : #{v : V | c v = i} ≤ 3 := by
    by_cases h3q : Fintype.card V = 3 * q
    · have hdvd : q ∣ Fintype.card V := ⟨3, by omega⟩
      have h := card_filter_eq_div_of_isEquitableColoring_of_dvd heq
        (by simpa [Fintype.card_fin] using hdvd) i
      simp only [Fintype.card_fin, h3q] at h
      have hdiv : 3 * q / q = 3 := Nat.mul_div_left 3 hq1
      omega
    · have hlt : Fintype.card V < 3 * q := lt_of_le_of_ne hcard h3q
      have hdiv : Fintype.card V / q < 3 := (Nat.div_lt_iff_lt_mul hq1).mpr hlt
      have hle := card_filter_le_of_isEquitableColoring heq i
      simp only [Fintype.card_fin] at hle
      omega
  exact_mod_cast hfin

private lemma equitablyTreeColorable_completeBipartiteGraph_boundary {m : ℕ} (hm : 1 ≤ m) :
    EquitablyTreeColorable (completeBipartiteGraph (Fin (3 * m)) (Fin (3 * m + 1)))
      (2 * m) 2 := by
  let eV : (Fin (3 * m) ⊕ Fin (3 * m + 1)) ≃ Fin (6 * m + 1) :=
    { toFun := fun v ↦ match v with
        | Sum.inr b => ⟨b.val, by omega⟩
        | Sum.inl a => ⟨3 * m + 1 + a.val, by omega⟩
      invFun := fun x ↦
        if hx : x.val < 3 * m + 1 then Sum.inr ⟨x.val, hx⟩
        else Sum.inl ⟨x.val - (3 * m + 1), by omega⟩
      left_inv := fun v ↦ by
        cases v with
        | inr b => simp [b.isLt]
        | inl a =>
          have hnot : ¬ (3 * m + 1 + a.val < 3 * m + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun x ↦ by
        by_cases hx : x.val < 3 * m + 1
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          ext; dsimp; omega }
  let f : Fin (6 * m + 1) → Fin (2 * m) := fun x ↦
    if x.val < 4 then ⟨0, by omega⟩ else ⟨(x.val - 4) / 3 + 1, by omega⟩
  have hf_card : ∀ i : Fin (2 * m),
      #{x : Fin (6 * m + 1) | f x = i} = if i.val = 0 then 4 else 3 := by
    intro i
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      let g0 : Fin 4 ↪ Fin (6 * m + 1) :=
        ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hg0 : ∀ j : Fin 4, (g0 j).val = j.val := fun _ ↦ rfl
      have himg : Finset.univ.map g0 =
          Finset.univ.filter (fun x : Fin (6 * m + 1) ↦ f x = i) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          ext; simp only [f, hg0]; split_ifs <;> dsimp only <;> omega
        · intro hfx
          have hx4 : x.val < 4 := by
            have hv : (f x).val = i.val := congrArg Fin.val hfx
            simp only [f] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
          exact ⟨⟨x.val, hx4⟩, Fin.ext rfl⟩
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · simp only [hi0, ↓reduceIte]
      have hi_lt : i.val < 2 * m := i.isLt
      let gi : Fin 3 ↪ Fin (6 * m + 1) :=
        ⟨fun j ↦ ⟨3 * i.val + 1 + j.val, by omega⟩,
         fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hgi : ∀ j : Fin 3, (gi j).val = 3 * i.val + 1 + j.val := fun _ ↦ rfl
      have himg : Finset.univ.map gi =
          Finset.univ.filter (fun x : Fin (6 * m + 1) ↦ f x = i) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          ext; simp only [f, hgi]; split_ifs <;> dsimp only <;> omega
        · intro hfx
          have hbounds : 3 * i.val + 1 ≤ x.val ∧ x.val < 3 * i.val + 4 := by
            have hv : (f x).val = i.val := congrArg Fin.val hfx
            simp only [f] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
          exact ⟨⟨x.val - (3 * i.val + 1), by omega⟩, Fin.ext (by simp only [hgi]; omega)⟩
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hf_eq : IsEquitableColoring f := by
    rw [isEquitableColoring_iff_card_filter]
    intro i j
    rw [hf_card i, hf_card j]
    split_ifs <;> omega
  let c : Fin (3 * m) ⊕ Fin (3 * m + 1) → Fin (2 * m) := fun v ↦ f (eV v)
  have hc_eq : IsEquitableColoring c :=
    (isEquitableColoring_comp_equiv eV (Equiv.refl _)).mpr hf_eq
  refine equitablyTreeColorable_iff.mpr ⟨c, isEquitableTreeColoring_iff.mpr ⟨hc_eq, ?_⟩⟩
  rw [isTreeColoring_iff]
  intro i
  let G := completeBipartiteGraph (Fin (3 * m)) (Fin (3 * m + 1))
  have heV_inl : ∀ a : Fin (3 * m), (eV (Sum.inl a)).val = 3 * m + 1 + a.val := fun _ ↦ rfl
  by_cases hi0 : i.val = 0
  · have hbot : G.induce {v | c v = i} = ⊥ := by
      ext ⟨u, hu⟩ ⟨w, hw⟩
      simp only [induce_adj, bot_adj, iff_false]
      have hu_inr : ∃ b, u = Sum.inr b := by
        cases u with
        | inr b => exact ⟨b, rfl⟩
        | inl a =>
          have hv : (f (eV (Sum.inl a))).val = i.val := congrArg Fin.val hu
          simp only [f, heV_inl] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
      have hw_inr : ∃ b, w = Sum.inr b := by
        cases w with
        | inr b => exact ⟨b, rfl⟩
        | inl a =>
          have hv : (f (eV (Sum.inl a))).val = i.val := congrArg Fin.val hw
          simp only [f, heV_inl] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
      rcases hu_inr with ⟨b₁, rfl⟩
      rcases hw_inr with ⟨b₂, rfl⟩
      simp [G]
    refine ⟨hbot ▸ isAcyclic_bot, fun v ↦ ?_⟩
    rw [hbot]; simp
  · have henc : {v : Fin (3 * m) ⊕ Fin (3 * m + 1) | c v = i}.encard ≤ 3 := by
      have himg : eV '' {v | c v = i} = {x : Fin (6 * m + 1) | f x = i} := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, c]
        exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv,
          fun hx ↦ ⟨eV.symm x, by simpa using hx, eV.apply_symm_apply x⟩⟩
      have hnc : ({x : Fin (6 * m + 1) | f x = i} : Set (Fin (6 * m + 1))).ncard =
          #{x : Fin (6 * m + 1) | f x = i} := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
      rw [← eV.injective.encard_image, himg, ← (Set.toFinite _).cast_ncard_eq, hnc, hf_card i]
      simp [hi0]
    exact isAcyclic_and_neighborSet_le_two_of_isBipartite_of_encard_le_three
      (IsBipartite.completeBipartiteGraph _ _) henc

/-- For `1 ≤ l ≤ n`, the strong equitable vertex `2`-arboricity of the complete bipartite graph
`K_{n, n + l}` satisfies `${va_2}^\equiv(K_{n, n + l}) ≤ 2 * ((n + l + 1) / 3)`. -/
theorem strongEquitableVertexArboricity_completeBipartiteGraph_le {n l : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) :
    strongEquitableVertexArboricity (completeBipartiteGraph (Fin n) (Fin (n + l))) 2 ≤
      2 * ((n + l + 1) / 3) := by
  let m := (n + l + 1) / 3
  have hm : 1 ≤ m := by omega
  rw [strongEquitableVertexArboricity_le_iff _ 2 (by omega)]
  intro q hq
  have hcases : 2 * n + l ≤ 3 * q ∨ (l = 1 ∧ n = 3 * m ∧ q = 2 * m) := by omega
  rcases hcases with hle | ⟨hl1, hn_eq, hq_eq⟩
  · refine equitablyTreeColorable_bipartite_of_card_le_three_mul
      (IsBipartite.completeBipartiteGraph _ _) (by omega) ?_
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [hl1, hn_eq, hq_eq]
    exact equitablyTreeColorable_completeBipartiteGraph_boundary hm

end UpperBound

/-! ### 2. Structure of Color Classes of Size at Least `4` and Sharpness -/

section LowerBoundAndSharpness

private lemma not_isAcyclic_cycleGraph_four : ¬ (cycleGraph 4).IsAcyclic := by
  intro hacyc
  let w : (cycleGraph 4).Walk 0 0 :=
    Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
      (Walk.cons (v := 3) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil)))
  have hw : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩ <;> decide
  exact hacyc w hw

private lemma mem_same_part_of_isTreeColoring_completeBipartiteGraph_aux {V W α : Type*}
    {c : V ⊕ W → α} (hc : IsTreeColoring (completeBipartiteGraph V W) 2 c) {i : α}
    (hi : 4 ≤ {v : V ⊕ W | c v = i}.encard) :
    (∀ v, c v = i → ∃ a, v = Sum.inl a) ∨ (∀ v, c v = i → ∃ b, v = Sum.inr b) := by
  by_contra! h
  rcases h with ⟨⟨v₁, hv₁, hnot_inl⟩, ⟨v₂, hv₂, hnot_inr⟩⟩
  have hb₁_ex : ∃ b₁ : W, v₁ = Sum.inr b₁ := by
    cases v₁ with
    | inl a => exact (hnot_inl a rfl).elim
    | inr b => exact ⟨b, rfl⟩
  have ha₁_ex : ∃ a₁ : V, v₂ = Sum.inl a₁ := by
    cases v₂ with
    | inl a => exact ⟨a, rfl⟩
    | inr b => exact (hnot_inr b rfl).elim
  rcases hb₁_ex with ⟨b₁, rfl⟩
  rcases ha₁_ex with ⟨a₁, rfl⟩
  let G := completeBipartiteGraph V W
  let S : Set (V ⊕ W) := {v | c v = i}
  let A : Set V := {a | c (Sum.inl a) = i}
  let B : Set W := {b | c (Sum.inr b) = i}
  have hS_union : S = (Sum.inl '' A) ∪ (Sum.inr '' B) := by
    ext v
    cases v <;> simp [S, A, B]
  have hdisj : Disjoint (Sum.inl '' A) (Sum.inr '' B) := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨a, _, rfl⟩, ⟨b, _, hab⟩⟩
    nomatch hab
  have hS_enc : S.encard = A.encard + B.encard := by
    rw [hS_union, Set.encard_union_eq hdisj, Sum.inl_injective.encard_image,
      Sum.inr_injective.encard_image]
  have ⟨hacyc, hdeg⟩ := isTreeColoring_iff.mp hc i
  by_cases ha₂_ex : ∃ a₂ ∈ A, a₂ ≠ a₁
  · by_cases hb₂_ex : ∃ b₂ ∈ B, b₂ ≠ b₁
    · rcases ha₂_ex with ⟨a₂, ha₂, ha₂_ne⟩
      rcases hb₂_ex with ⟨b₂, hb₂, hb₂_ne⟩
      let u₀ : S := ⟨Sum.inl a₁, hv₂⟩
      let u₁ : S := ⟨Sum.inr b₁, hv₁⟩
      let u₂ : S := ⟨Sum.inl a₂, ha₂⟩
      let u₃ : S := ⟨Sum.inr b₂, hb₂⟩
      let g : Fin 4 → S := ![u₀, u₁, u₂, u₃]
      have hg_adj : ∀ {x y : Fin 4}, (cycleGraph 4).Adj x y → (G.induce S).Adj (g x) (g y) := by
        intro x y hxy
        have h4 : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
            (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) := by
          revert x y hxy; decide
        rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [g, u₀, u₁, u₂, u₃, G]
      have hg_inj : Function.Injective g := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;>
          simp_all [g, u₀, u₁, u₂, u₃, Subtype.ext_iff]
      exact not_isAcyclic_cycleGraph_four (hacyc.comap ⟨g, fun h ↦ hg_adj h⟩ hg_inj)
    · push Not at hb₂_ex
      have hB_le : B.encard ≤ 1 := by
        have hsub : B ⊆ ({b₁} : Set W) := fun b hb ↦ Set.mem_singleton_iff.mpr (hb₂_ex b hb)
        exact (Set.encard_mono hsub).trans (by simp)
      let u₁ : S := ⟨Sum.inr b₁, hv₁⟩
      have hsub_nbr : Sum.inl '' A ⊆ Subtype.val '' ((G.induce S).neighborSet u₁) := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨⟨Sum.inl a, ha⟩, by simp [G, u₁], rfl⟩
      have hA_le : A.encard ≤ 2 := by
        calc
          A.encard = (Sum.inl '' A).encard := Sum.inl_injective.encard_image A |>.symm
          _ ≤ (Subtype.val '' ((G.induce S).neighborSet u₁)).encard := Set.encard_mono hsub_nbr
          _ = ((G.induce S).neighborSet u₁).encard := Subtype.val_injective.encard_image _
          _ ≤ 2 := hdeg u₁
      have hS_le : S.encard ≤ 3 := by
        rw [hS_enc]
        exact le_trans (add_le_add hA_le hB_le) (by norm_num)
      exact not_le_of_gt (lt_of_le_of_lt hS_le (by norm_num : (3 : ℕ∞) < 4)) hi
  · push Not at ha₂_ex
    have hA_le : A.encard ≤ 1 := by
      have hsub : A ⊆ ({a₁} : Set V) := fun a ha ↦ Set.mem_singleton_iff.mpr (ha₂_ex a ha)
      exact (Set.encard_mono hsub).trans (by simp)
    let u₀ : S := ⟨Sum.inl a₁, hv₂⟩
    have hsub_nbr : Sum.inr '' B ⊆ Subtype.val '' ((G.induce S).neighborSet u₀) := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨⟨Sum.inr b, hb⟩, by simp [G, u₀], rfl⟩
    have hB_le : B.encard ≤ 2 := by
      calc
        B.encard = (Sum.inr '' B).encard := Sum.inr_injective.encard_image B |>.symm
        _ ≤ (Subtype.val '' ((G.induce S).neighborSet u₀)).encard := Set.encard_mono hsub_nbr
        _ = ((G.induce S).neighborSet u₀).encard := Subtype.val_injective.encard_image _
        _ ≤ 2 := hdeg u₀
    have hS_le : S.encard ≤ 3 := by
      rw [hS_enc]
      exact le_trans (add_le_add hA_le hB_le) (by norm_num)
    exact not_le_of_gt (lt_of_le_of_lt hS_le (by norm_num : (3 : ℕ∞) < 4)) hi

/-- In any `2`-tree-coloring of `K_{n, n + l}`, every color class of cardinality at least `4` is
contained entirely in the left partite set or entirely in the right partite set. -/
theorem mem_same_part_of_isTreeColoring_completeBipartiteGraph {n l : ℕ} {α : Type*}
    {c : Fin n ⊕ Fin (n + l) → α}
    (hc : IsTreeColoring (completeBipartiteGraph (Fin n) (Fin (n + l))) 2 c) {i : α}
    (hi : 4 ≤ {v : Fin n ⊕ Fin (n + l) | c v = i}.encard) :
    (∀ v, c v = i → ∃ a, v = Sum.inl a) ∨ (∀ v, c v = i → ∃ b, v = Sum.inr b) :=
  mem_same_part_of_isTreeColoring_completeBipartiteGraph_aux hc hi

/-- In any equitable `2`-tree-coloring of `K_{n, n + l}`, every color class of cardinality at least
`4` lies entirely within one partite set. -/
theorem mem_same_part_of_isEquitableTreeColoring_completeBipartiteGraph {n l : ℕ} {α : Type*}
    {c : Fin n ⊕ Fin (n + l) → α}
    (hc : IsEquitableTreeColoring (completeBipartiteGraph (Fin n) (Fin (n + l))) 2 c) (i : α)
    (hi : 4 ≤ {v : Fin n ⊕ Fin (n + l) | c v = i}.encard) :
    (∀ v, c v = i → ∃ a, v = Sum.inl a) ∨ (∀ v, c v = i → ∃ b, v = Sum.inr b) :=
  mem_same_part_of_isTreeColoring_completeBipartiteGraph
    (isEquitableTreeColoring_iff.mp hc).2 hi

private lemma not_equitablyTreeColorable_completeBipartiteGraph_three_mul {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    ¬ EquitablyTreeColorable (completeBipartiteGraph (Fin (3 * t)) (Fin (3 * t + 1)))
      (2 * t - 1) 2 := by
  classical
  set q := 2 * t - 1
  rintro ⟨c, hc⟩
  obtain ⟨heq, htree⟩ := isEquitableTreeColoring_iff.mp hc
  let d := (6 * t + 1) / q
  have hd_le : ∀ i : Fin q, d ≤ #{v : Fin (3 * t) ⊕ Fin (3 * t + 1) | c v = i} := by
    intro i
    have h := card_div_le_card_filter_of_isEquitableColoring heq i
    have hcard : Fintype.card (Fin (3 * t) ⊕ Fin (3 * t + 1)) = 6 * t + 1 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    simpa only [hcard, Fintype.card_fin] using h
  have hd4 : 4 ≤ d := by
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> decide
  have hpart : ∀ i : Fin q,
      (∀ v, c v = i → ∃ a, v = Sum.inl a) ∨ (∀ v, c v = i → ∃ b, v = Sum.inr b) := by
    intro i
    refine mem_same_part_of_isTreeColoring_completeBipartiteGraph (n := 3 * t) (l := 1) htree ?_
    have hnc : ({v : Fin (3 * t) ⊕ Fin (3 * t + 1) | c v = i} : Set _).ncard =
        #{v : Fin (3 * t) ⊕ Fin (3 * t + 1) | c v = i} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [← (Set.toFinite _).cast_ncard_eq, hnc]
    exact_mod_cast hd4.trans (hd_le i)
  let p : Fin q → Prop := fun i ↦ ∀ v, c v = i → ∃ a, v = Sum.inl a
  let L : Finset (Fin q) := Finset.univ.filter p
  let R : Finset (Fin q) := Finset.univ.filter (fun i ↦ ¬ p i)
  have hLR_card : #L + #R = q := by
    simpa [L, R] using Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  have hdisj_fib : (Set.univ : Set (Fin q)).PairwiseDisjoint
      (fun i : Fin q ↦ ({v : Fin (3 * t) ⊕ Fin (3 * t + 1) | c v = i} : Finset _)) := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  have hL_bound : d * #L ≤ 3 * t := by
    let inlSet : Finset (Fin (3 * t) ⊕ Fin (3 * t + 1)) :=
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hsub : L.biUnion (fun i ↦ {v | c v = i}) ⊆ inlSet := by
      intro v hv
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, L] at hv
      rcases hv with ⟨i, hiL, hvi⟩
      rcases hiL v hvi with ⟨a, rfl⟩
      simp [inlSet]
    calc
      d * #L = ∑ _i ∈ L, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ L, #{v | c v = i} := Finset.sum_le_sum fun i _ ↦ hd_le i
      _ = #(L.biUnion fun i ↦ {v | c v = i}) :=
        (Finset.card_biUnion (hdisj_fib.subset (Set.subset_univ _))).symm
      _ ≤ #inlSet := Finset.card_le_card hsub
      _ = 3 * t := by simp [inlSet]
  have hR_bound : d * #R ≤ 3 * t + 1 := by
    let inrSet : Finset (Fin (3 * t) ⊕ Fin (3 * t + 1)) :=
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hsub : R.biUnion (fun i ↦ {v | c v = i}) ⊆ inrSet := by
      intro v hv
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, R] at hv
      rcases hv with ⟨i, hiR, hvi⟩
      have hinr := (hpart i).resolve_left hiR
      rcases hinr v hvi with ⟨b, rfl⟩
      simp [inrSet]
    calc
      d * #R = ∑ _i ∈ R, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ R, #{v | c v = i} := Finset.sum_le_sum fun i _ ↦ hd_le i
      _ = #(R.biUnion fun i ↦ {v | c v = i}) :=
        (Finset.card_biUnion (hdisj_fib.subset (Set.subset_univ _))).symm
      _ ≤ #inrSet := Finset.card_le_card hsub
      _ = 3 * t + 1 := by simp [inrSet]
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
  · have hd7 : d = 7 := by decide
    have hq1 : q = 1 := by decide
    rw [hd7] at hL_bound hR_bound
    omega
  · have hd4_eq : d = 4 := by decide
    have hq3 : q = 3 := by decide
    rw [hd4_eq] at hL_bound hR_bound
    omega

/-- For `1 ≤ t ≤ 2`, the complete bipartite graph `K_{3t, 3t + 1}` has strong equitable vertex
`2`-arboricity `2 * ((3 * t + 2) / 3)`. -/
theorem strongEquitableVertexArboricity_completeBipartiteGraph_three_mul {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    strongEquitableVertexArboricity (completeBipartiteGraph (Fin (3 * t)) (Fin (3 * t + 1))) 2 =
      2 * ((3 * t + 2) / 3) := by
  refine le_antisymm ?_ ?_
  · simpa [Nat.add_assoc] using
      strongEquitableVertexArboricity_completeBipartiteGraph_le (n := 3 * t) (l := 1)
        le_rfl (by omega)
  · have hle := le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
      (completeBipartiteGraph (Fin (3 * t)) (Fin (3 * t + 1))) (k := 2) (q := 2 * t - 1)
      (not_equitablyTreeColorable_completeBipartiteGraph_three_mul ht1 ht2)
    omega

/-- For `n = 3 * t` with `1 ≤ t ≤ 2`, the complete bipartite graph `K_{n, n + 1}` satisfies
`${va_2}^\equiv(K_{n, n + 1}) = 2 * ((n + 2) / 3)`. -/
theorem strongEquitableVertexArboricity_completeBipartiteGraph_of_three_mul {n t : ℕ}
    (hn : n = 3 * t) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    strongEquitableVertexArboricity (completeBipartiteGraph (Fin n) (Fin (n + 1))) 2 =
      2 * ((n + 2) / 3) := by
  subst hn
  exact strongEquitableVertexArboricity_completeBipartiteGraph_three_mul ht1 ht2

/-- Sharpness of the complete-bipartite upper bound: there exist `n` and `l` with `1 ≤ l ≤ n`
attaining `${va_2}^\equiv(K_{n, n + l}) = 2 * ((n + l + 1) / 3)`. -/
theorem strongEquitableVertexArboricity_completeBipartiteGraph_sharp :
    ∃ n l : ℕ, 1 ≤ l ∧ l ≤ n ∧
      strongEquitableVertexArboricity (completeBipartiteGraph (Fin n) (Fin (n + l))) 2 =
        2 * ((n + l + 1) / 3) :=
  ⟨3, 1, le_rfl, by decide,
    strongEquitableVertexArboricity_completeBipartiteGraph_three_mul (t := 1) le_rfl (by decide)⟩

end LowerBoundAndSharpness

end Papers.arxiv_1506_00132
