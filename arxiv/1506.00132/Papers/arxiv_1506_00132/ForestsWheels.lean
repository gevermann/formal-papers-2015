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

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_1506_00132.Defs

/-!
# Strong Equitable Vertex Arboricity of Forests, Stars, and Wheels (`arXiv:1506.00132`)

Formalizes Section 2.2 ("Results for forests", lines 348–413) of Yaping Mao, Zhiwei Guo,
Hong-Jian Lai, and Haixing Zhao, *On the Equitable Vertex Arboricity of Graphs*
(`arXiv:1506.00132v1`, `main.tex`), covering proper induced
subgraphs of cycles, wheel graphs, general forests of bounded maximum degree, and star graphs.

Note on wheel-graph indexing: `SimpleGraph.wheelGraph m : SimpleGraph (Option (Fin m))` has hub
`none` and rim `cycleGraph m`, hence order `m + 1`. Accordingly, a wheel $W_n$ of order $n \ge 4$
is represented by `wheelGraph (n - 1)`.

## Main declarations

- **Proper induced subgraphs of cycles**:
  `Papers.arxiv_1506_00132.isAcyclic_induce_cycleGraph_of_notMem` (complementing
  `SimpleGraph.isAcyclic_pathGraph` from `Mathlib.Combinatorics.SimpleGraph.Acyclic`).
- **Wheel graphs**:
  `Papers.arxiv_1506_00132.two_le_strongEquitableVertexArboricity_wheelGraph`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_wheelGraph_le`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_wheelGraph_of_le`,
  `Papers.arxiv_1506_00132.not_strongEquitableVertexArboricity_wheelGraph_le_ceil_of_le`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_wheelGraph_sharp`.
- **General forests**:
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_one_of_isAcyclic`.
- **Star graphs**:
  `Papers.arxiv_1506_00132.starGraphZeroIsoCompleteBipartite`,
  `Papers.arxiv_1506_00132.starGraphZeroIsoCompleteBipartite_apply`,
  `Papers.arxiv_1506_00132.starGraphZeroIsoCompleteBipartite_symm_apply_inl`,
  `Papers.arxiv_1506_00132.starGraphZeroIsoCompleteBipartite_symm_apply_inr`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_star`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_starGraph`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_star_sharp`.

## Source correspondence

- `main.tex`, Section 2.2 (lines 348–413):
  - Lemma 2.2 (lines 352–370):
    `two_le_strongEquitableVertexArboricity_wheelGraph`,
    `strongEquitableVertexArboricity_wheelGraph_le`,
    `strongEquitableVertexArboricity_wheelGraph_of_le`,
    `not_strongEquitableVertexArboricity_wheelGraph_le_ceil_of_le`, and
    `strongEquitableVertexArboricity_wheelGraph_sharp`.
  - Proposition 2.2 (lines 373–400):
    `starGraphZeroIsoCompleteBipartite`, `strongEquitableVertexArboricity_star`,
    `strongEquitableVertexArboricity_starGraph`, and
    `strongEquitableVertexArboricity_star_sharp`.
  - Proposition 2.3 (lines 402–412):
    `strongEquitableVertexArboricity_eq_one_of_isAcyclic`.

## Formalization Notes

- **Statement discrepancy in Lemma 2.2 (`1 ≤ k ≤ n - 1` range)**: For a wheel $W_n$ of
  order $n \ge 4$ (`wheelGraph (n - 1)`), the inequality
  ${va_k}^\equiv(W_n) \le \lceil n / k \rceil$ requires $1 \le k \le n - 1$. When $k = 0$, $n / k$
  is undefined; when $k \ge n$, $\lceil n / k \rceil = 1$, whereas every wheel of order $n \ge 4$
  contains a triangle (`none`, `some 0`, `some 1`) and therefore satisfies
  ${va_k}^\equiv(W_n) \ge 2$ (`two_le_strongEquitableVertexArboricity_wheelGraph`,
  `not_strongEquitableVertexArboricity_wheelGraph_le_ceil_of_le`). We prove
  ${va_k}^\equiv(W_n) \le \lceil n / k \rceil$ for $1 \le k \le n - 1$
  (`strongEquitableVertexArboricity_wheelGraph_le`) and ${va_k}^\equiv(W_n) = 2$ for $k \ge n$
  (`strongEquitableVertexArboricity_wheelGraph_of_le`).
- **Formalization note on Proposition 2.2**: For a star $K_{1, n - 1}$ of order $n \ge 2$ and
  $k \ge 1$, the upper bound ${va_k}^\equiv(K_{1, n - 1}) \le \lceil n / k \rceil$ holds across all
  $k \ge 1$ and $n \ge 2$ by combining `strongEquitableVertexArboricity_wheelGraph_le` (when
  $n \ge 4$ and $k \le n - 2$), `strongEquitableVertexArboricity_eq_one_of_isAcyclic` (when
  $k \ge n - 1$), and `equitablyTreeColorable_of_ceil_half_le` (when $n = 3$ and $k = 1$). Note
  also that for $1 \le n \le k + 1$, the real ceiling $\lceil (n - k - 1) / (k + 2) \rceil$ equals
  $0$ since $-(k + 2) < n - k - 1 \le 0$, matching `(n - k - 1 + (k + 2) - 1) / (k + 2)` in `ℕ`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_1506_00132

open SimpleGraph

/-! ### 1. Acyclicity of Proper Induced Subgraphs of Cycle Graphs -/

section CycleProperSubgraph

/-- Any induced subgraph of `cycleGraph m` (`3 ≤ m`) omitting at least one vertex `x₀ ∉ S` is
acyclic, since rotating `x₀` to `0` embeds `(cycleGraph m).induce S` injectively into
`pathGraph (m - 1)`. -/
theorem isAcyclic_induce_cycleGraph_of_notMem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    {x₀ : Fin m} (hx₀ : x₀ ∉ S) : ((cycleGraph m).induce S).IsAcyclic := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  have hpos : ∀ x : S, 1 ≤ (x.1 - x₀).val := fun x ↦ by
    have hne : x.1 - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ x.2)
    have hval_ne : (x.1 - x₀).val ≠ 0 := fun h ↦ hne (Fin.ext h)
    omega
  have hstep : ∀ {a b : Fin (m' + 3)}, 1 ≤ a.val → 1 ≤ b.val → (a - b).val = 1 →
      (b.val - 1) + 1 = a.val - 1 := fun {a b} ha hb hab ↦ by
    rcases le_or_gt b.val a.val with hle | hlt
    · have hsub : (a - b).val = a.val - b.val := Fin.sub_val_of_le hle
      omega
    · have hlt_m : m' + 3 - b.val + a.val < m' + 3 := by omega
      have hsub : (a - b).val = m' + 3 - b.val + a.val := by
        change (m' + 3 - b.val + a.val) % (m' + 3) = m' + 3 - b.val + a.val
        exact Nat.mod_eq_of_lt hlt_m
      omega
  let f : (cycleGraph (m' + 3)).induce S →g pathGraph (m' + 2) :=
    { toFun := fun x ↦ ⟨(x.1 - x₀).val - 1, by have := (x.1 - x₀).isLt; omega⟩
      map_rel' := fun {x y} hadj ↦ by
        rw [pathGraph_adj]
        have hxy : x.1 - y.1 = (x.1 - x₀) - (y.1 - x₀) :=
          (sub_sub_sub_cancel_right x.1 y.1 x₀).symm
        have hyx : y.1 - x.1 = (y.1 - x₀) - (x.1 - x₀) :=
          (sub_sub_sub_cancel_right y.1 x.1 x₀).symm
        rcases cycleGraph_adj'.mp (induce_adj.mp hadj) with h1 | h1
        · rw [hxy] at h1
          exact Or.inr (hstep (hpos x) (hpos y) h1)
        · rw [hyx] at h1
          exact Or.inl (hstep (hpos y) (hpos x) h1) }
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hval : (x.1 - x₀).val - 1 = (y.1 - x₀).val - 1 := by
      simpa [f] using congrArg Fin.val hxy
    have hx := hpos x
    have hy := hpos y
    have hxy_sub : x.1 - x₀ = y.1 - x₀ := Fin.ext (by omega)
    exact Subtype.ext (sub_left_inj.mp hxy_sub)
  exact (isAcyclic_pathGraph (m' + 2)).comap f hf_inj

end CycleProperSubgraph

/-! ### 2. Wheel Graphs -/

section WheelGraphs

/-- Every wheel graph `wheelGraph (n - 1)` of order `n ≥ 4` has strong equitable vertex
`k`-arboricity at least `2` for all `k : ℕ∞`, since `{none, some 0, some 1}` induces a triangle. -/
theorem two_le_strongEquitableVertexArboricity_wheelGraph {n : ℕ} (hn : 4 ≤ n) (k : ℕ∞) :
    2 ≤ strongEquitableVertexArboricity (wheelGraph (n - 1)) k := by
  refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (wheelGraph (n - 1)) ?_
  rintro ⟨c, -, htree⟩
  let emb : wheelGraph (n - 1) →g
      (wheelGraph (n - 1)).induce {x : Option (Fin (n - 1)) | c x = 0} :=
    ⟨fun x ↦ ⟨x, Fin.eq_zero (c x)⟩, fun hadj ↦ hadj⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ congrArg Subtype.val h
  have hacyc : (wheelGraph (n - 1)).IsAcyclic := ((htree 0).1).comap emb hinj
  let j₀ : Fin (n - 1) := ⟨0, by omega⟩
  let j₁ : Fin (n - 1) := ⟨1, by omega⟩
  have hadj01 : (wheelGraph (n - 1)).Adj (some j₀) (some j₁) := by
    rw [wheelGraph_adj_some_some, cycleGraph_adj']
    right
    have hsub : (j₁ - j₀).val = j₁.val - j₀.val := Fin.sub_val_of_le (by simp [j₀, j₁])
    simp [hsub, j₀, j₁]
  exact hacyc.cliqueFree_three {none, some j₀, some j₁}
    (is3Clique_triple_iff.mpr
      ⟨wheelGraph_adj_none_some _ j₀, wheelGraph_adj_none_some _ j₁, hadj01⟩)

/-- Bijection `Option (Fin (n - 1)) ≃ Fin n` (`1 ≤ n`) sending the hub `none` to `0` and each rim
vertex `some j` to `j + 1`. -/
private def wheelVertEquivFin (n : ℕ) (hn : 1 ≤ n) : Option (Fin (n - 1)) ≃ Fin n where
  toFun
    | none => ⟨0, hn⟩
    | some j => ⟨j.val + 1, by omega⟩
  invFun i := if hi : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
  left_inv x := by
    cases x with
    | none => simp
    | some j => simp
  right_inv i := by
    dsimp only
    split_ifs with hi
    · exact Fin.ext hi.symm
    · exact Fin.ext (by dsimp; omega)

/-- Fiber cardinality of the residue coloring `m ↦ m % q` on `Fin n` (`1 ≤ q`). -/
private lemma card_filter_mod_fin {n q : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    #{m : Fin n | (⟨m.val % q, Nat.mod_lt m.val hq⟩ : Fin q) = i} =
      if i.val < n % q then n / q + 1 else n / q := by
  let cnt : ℕ := if i.val < n % q then n / q + 1 else n / q
  have hlt_n : ∀ d : Fin cnt, q * d.val + i.val < n := fun d ↦ by
    have hd := d.isLt
    have hdiv := (Nat.div_add_mod n q).symm
    have hi := i.isLt
    dsimp [cnt] at hd
    split_ifs at hd with hir
    · have hle : d.val ≤ n / q := by omega
      have hmul : q * d.val ≤ q * (n / q) := Nat.mul_le_mul_left q hle
      omega
    · have hle : d.val + 1 ≤ n / q := by omega
      have hmul : q * (d.val + 1) ≤ q * (n / q) := Nat.mul_le_mul_left q hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  let emb : Fin cnt → Fin n := fun d ↦ ⟨q * d.val + i.val, hlt_n d⟩
  have hemb_inj : Function.Injective emb := fun d₁ d₂ h ↦ by
    have hval : q * d₁.val + i.val = q * d₂.val + i.val := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
  have himg : Finset.univ.image emb =
      Finset.univ.filter (fun m : Fin n ↦ (⟨m.val % q, Nat.mod_lt m.val hq⟩ : Fin q) = i) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff, emb]
    constructor
    · rintro ⟨d, hd⟩
      rw [← hd, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    · intro hm
      have hdiv_m : q * (m.val / q) + i.val = m.val := by
        rw [← hm]; exact Nat.div_add_mod m.val q
      have hd_lt : m.val / q < cnt := by
        have hm_lt : q * (m.val / q) + i.val < q * (n / q) + n % q := by
          rw [hdiv_m, Nat.div_add_mod]
          exact m.isLt
        have hr : n % q < q := Nat.mod_lt n hq
        have hi_lt := i.isLt
        dsimp [cnt]
        split_ifs with hir
        · by_contra! hge
          have hmul : q * (n / q + 1) ≤ q * (m.val / q) := Nat.mul_le_mul_left q hge
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · by_contra! hge
          have hmul : q * (n / q) ≤ q * (m.val / q) := Nat.mul_le_mul_left q hge
          omega
      exact ⟨⟨m.val / q, hd_lt⟩, hdiv_m⟩
  rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

/-- Every vertex of `cycleGraph m` (`2 ≤ m`) has at most `2` neighbors. -/
private lemma encard_neighborSet_cycleGraph_le_two {m : ℕ} (hm : 2 ≤ m) (x : Fin m) :
    ((cycleGraph m).neighborSet x).encard ≤ 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rw [cycleGraph_neighborSet]
  exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl)

/-- No two rim vertices of `wheelGraph (n - 1)` (`5 ≤ n`) whose shifted indices `(j + 1) % q` are
`0` (`2 ≤ q`) can be adjacent on `cycleGraph (n - 1)`. -/
private lemma not_cycleGraph_adj_of_succ_mod_eq_zero {n q : ℕ} (hn : 5 ≤ n) (hq : 2 ≤ q)
    {j₁ j₂ : Fin (n - 1)} (hj₁ : (j₁.val + 1) % q = 0) (hj₂ : (j₂.val + 1) % q = 0) :
    ¬ (cycleGraph (n - 1)).Adj j₁ j₂ := by
  have step : ∀ {a b : Fin (n - 1)}, (a.val + 1) % q = 0 → (b.val + 1) % q = 0 →
      (a - b).val ≠ 1 := fun {a b} ha hb hab ↦ by
    rcases le_or_gt b.val a.val with hle | hlt
    · have hsub : (a - b).val = a.val - b.val := Fin.sub_val_of_le hle
      have hab1 : a.val + 1 = q * ((b.val + 1) / q) + 1 := by
        have hdiv := Nat.div_add_mod (b.val + 1) q
        omega
      rw [hab1, Nat.mul_add_mod, Nat.mod_eq_of_lt hq] at ha
      omega
    · have hlt_m : n - 1 - b.val + a.val < n - 1 := by omega
      have hsub : (a - b).val = n - 1 - b.val + a.val := by
        change (n - 1 - b.val + a.val) % (n - 1) = n - 1 - b.val + a.val
        exact Nat.mod_eq_of_lt hlt_m
      have ha0 : a.val = 0 := by
        have := b.isLt
        omega
      rw [ha0, zero_add, Nat.mod_eq_of_lt hq] at ha
      omega
  rw [cycleGraph_adj']
  rintro (h1 | h1)
  · exact step hj₁ hj₂ h1
  · exact step hj₂ hj₁ h1

/-- Induced subgraph isomorphism between a non-hub color class of `wheelGraph (n - 1)` and the
corresponding induced subgraph of `cycleGraph (n - 1)`. -/
private def wheelGraphInduceSomeIso {m : ℕ} {P : Option (Fin m) → Prop} (hnone : ¬ P none) :
    (cycleGraph m).induce {j : Fin m | P (some j)} ≃g (wheelGraph m).induce {x | P x} where
  toFun j := ⟨some j.1, j.2⟩
  invFun x :=
    match x with
    | ⟨none, hx⟩ => (hnone hx).elim
    | ⟨some j, hx⟩ => ⟨j, hx⟩
  left_inv j := rfl
  right_inv x := by rcases x with ⟨_ | j, hx⟩; exacts [(hnone hx).elim, rfl]
  map_rel_iff' := Iff.rfl

/-- Upper bound for the strong equitable vertex `k`-arboricity of a wheel graph `wheelGraph (n - 1)`
of order `n ≥ 4` when `1 ≤ k ≤ n - 1`: `${va_k}^\equiv(W_n) ≤ ⌈n / k⌉ = (n + k - 1) / k`. -/
theorem strongEquitableVertexArboricity_wheelGraph_le {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    strongEquitableVertexArboricity (wheelGraph (n - 1)) (k : ℕ∞) ≤ (n + k - 1) / k := by
  have ht2 : 2 ≤ (n + k - 1) / k :=
    (Nat.le_div_iff_mul_le hk1).mpr (by omega)
  refine (strongEquitableVertexArboricity_le_iff (wheelGraph (n - 1)) (k : ℕ∞)
    (by omega)).mpr fun q hq ↦ ?_
  have hcard_wheel : Fintype.card (Option (Fin (n - 1))) = n := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  rcases le_or_gt ((n + 1) / 2) q with hq_big | hq_small
  · exact equitablyTreeColorable_of_ceil_half_le (wheelGraph (n - 1))
      (Nat.one_le_cast.mpr hk1) (by omega)
  · have hq2 : 2 ≤ q := le_trans ht2 hq
    have hn5 : 5 ≤ n := by omega
    have hnk_mul : n ≤ q * k := by
      by_contra! hlt
      have hle_div : q + 1 ≤ (n + k - 1) / k := by
        refine (Nat.le_div_iff_mul_le hk1).mpr ?_
        rw [Nat.add_mul, Nat.one_mul]
        omega
      omega
    have hk2 : 2 ≤ k := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp only [Nat.add_sub_cancel, Nat.div_one] at hq
        omega
      · exact hk2
    let e := wheelVertEquivFin n (by omega)
    let c₀ : Fin n → Fin q := fun m ↦ ⟨m.val % q, Nat.mod_lt m.val (by omega)⟩
    let c : Option (Fin (n - 1)) → Fin q := fun x ↦ c₀ (e x)
    have hc₀_eq : IsEquitableColoring c₀ := by
      rw [isEquitableColoring_iff_card_filter]
      intro i₁ i₂
      rw [card_filter_mod_fin (by omega) i₁, card_filter_mod_fin (by omega) i₂]
      split_ifs <;> omega
    have hc_eq : IsEquitableColoring c :=
      (isEquitableColoring_comp_equiv e (Equiv.refl (Fin q))).mpr hc₀_eq
    have hcard_c : ∀ i : Fin q,
        #{x : Option (Fin (n - 1)) | c x = i} =
          if i.val < n % q then n / q + 1 else n / q := fun i ↦ by
      rw [← card_filter_mod_fin (by omega) i]
      refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        fun m hm ↦ ⟨e.symm m, ?_, e.apply_symm_apply m⟩
      · simpa [c] using hx
      · simpa [c] using hm
    refine ⟨c, hc_eq, fun i ↦ ?_⟩
    let z₀ : Fin q := ⟨0, by omega⟩
    by_cases hi : i = z₀
    · subst hi
      have hc_none : c none = z₀ := by
        ext; simp [c, c₀, e, wheelVertEquivFin, z₀]
      let r₀ : {x : Option (Fin (n - 1)) | c x = z₀} := ⟨none, hc_none⟩
      have hle_star : (wheelGraph (n - 1)).induce {x | c x = z₀} ≤ starGraph r₀ := by
        intro u v hadj
        rw [starGraph_adj]
        refine ⟨(wheelGraph (n - 1)).induce _ |>.ne_of_adj hadj, ?_⟩
        rcases u with ⟨_ | j₁, hu⟩
        · exact Or.inl rfl
        · rcases v with ⟨_ | j₂, hv⟩
          · exact Or.inr rfl
          · exfalso
            have hj₁ : (j₁.val + 1) % q = 0 := by
              simpa [c, c₀, e, wheelVertEquivFin, z₀, Fin.ext_iff] using hu
            have hj₂ : (j₂.val + 1) % q = 0 := by
              simpa [c, c₀, e, wheelVertEquivFin, z₀, Fin.ext_iff] using hv
            exact not_cycleGraph_adj_of_succ_mod_eq_zero hn5 hq2 hj₁ hj₂ hadj
      have hcnt_le_k : #{x : Option (Fin (n - 1)) | c x = z₀} ≤ k := by
        rw [hcard_c z₀]
        simp only [z₀]
        split_ifs with hmod
        · have hne_mul : n ≠ q * k := fun h ↦ by
            rw [h, Nat.mul_mod_right] at hmod; omega
          have hlt_mul : n < k * q := by rw [Nat.mul_comm]; exact lt_of_le_of_ne hnk_mul hne_mul
          have hdiv_lt : n / q < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_mul
          omega
        · exact Nat.div_le_of_le_mul (Nat.mul_comm q k ▸ hnk_mul)
      refine ⟨(isAcyclic_starGraph r₀).anti hle_star, fun v ↦ ?_⟩
      have hsub : Subtype.val '' ((wheelGraph (n - 1)).induce {x | c x = z₀}).neighborSet v ⊆
          {x : Option (Fin (n - 1)) | c x = z₀ ∧ x ≠ v.1} := by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨w.2, ((wheelGraph (n - 1)).ne_of_adj hw).symm⟩
      have hssub : (Finset.univ.filter fun x : Option (Fin (n - 1)) ↦ c x = z₀ ∧ x ≠ v.1) ⊂
          (Finset.univ.filter fun x : Option (Fin (n - 1)) ↦ c x = z₀) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.1
        · have hv_mem : v.1 ∈ Finset.univ.filter (fun x ↦ c x = z₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
          rw [← heq] at hv_mem
          exact (Finset.mem_filter.mp hv_mem).2.2 rfl
      have hcard_lt := Finset.card_lt_card hssub
      have hnc : ({x : Option (Fin (n - 1)) | c x = z₀ ∧ x ≠ v.1} : Set _).ncard ≤ k - 1 := by
        rw [show ({x : Option (Fin (n - 1)) | c x = z₀ ∧ x ≠ v.1} : Set _) =
          ↑(Finset.univ.filter fun x : Option (Fin (n - 1)) ↦ c x = z₀ ∧ x ≠ v.1) by ext; simp,
          Set.ncard_coe_finset]
        omega
      calc
        (((wheelGraph (n - 1)).induce {x | c x = z₀}).neighborSet v).encard
            = (Subtype.val '' ((wheelGraph (n - 1)).induce {x | c x = z₀}).neighborSet v).encard :=
              (Subtype.val_injective.encard_image _).symm
        _ ≤ ({x : Option (Fin (n - 1)) | c x = z₀ ∧ x ≠ v.1} : Set _).encard :=
              Set.encard_mono hsub
        _ = ((({x : Option (Fin (n - 1)) | c x = z₀ ∧ x ≠ v.1} : Set _).ncard : ℕ) : ℕ∞) :=
              (Set.toFinite _).cast_ncard_eq.symm
        _ ≤ (k : ℕ∞) := Nat.cast_le.mpr (by omega)
    · have hc_none_ne : c none ≠ i := by
        intro h
        apply hi
        rw [← h]
        ext; simp [c, c₀, e, wheelVertEquivFin, z₀]
      let iso := wheelGraphInduceSomeIso (P := fun x ↦ c x = i) hc_none_ne
      have hcard_lt : #{j : Fin (n - 1) | c (some j) = i} < n - 1 := by
        have hle_opt : #{j : Fin (n - 1) | c (some j) = i} ≤
            #{x : Option (Fin (n - 1)) | c x = i} := by
          refine Finset.card_le_card_of_injOn some (fun j hj ↦ ?_)
            fun _ _ _ _ h ↦ Option.some.inj h
          simpa using hj
        have hdiv_le : n / q ≤ n / 2 := by
          refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
          calc
            n / q * 2 ≤ n / q * q := Nat.mul_le_mul_left (n / q) hq2
            _ ≤ n := Nat.div_mul_le_self n q
        have hcnt_lt : (if i.val < n % q then n / q + 1 else n / q) < n - 1 := by
          split_ifs <;> omega
        rw [hcard_c i] at hle_opt
        exact lt_of_le_of_lt hle_opt hcnt_lt
      have hex_notMem : ∃ x₀ : Fin (n - 1), x₀ ∉ ({j : Fin (n - 1) | c (some j) = i} : Set _) := by
        by_contra! hall
        have heq_univ :
            (Finset.univ.filter fun j : Fin (n - 1) ↦ c (some j) = i) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hall j
        rw [heq_univ, Finset.card_univ, Fintype.card_fin] at hcard_lt
        exact lt_irrefl _ hcard_lt
      obtain ⟨x₀, hx₀⟩ := hex_notMem
      have hacyc_rim : ((cycleGraph (n - 1)).induce {j | c (some j) = i}).IsAcyclic :=
        isAcyclic_induce_cycleGraph_of_notMem (by omega) hx₀
      refine ⟨iso.isAcyclic_iff.mp hacyc_rim, fun u ↦ ?_⟩
      let w := iso.symm u
      have himg_iso : iso.symm '' ((wheelGraph (n - 1)).induce {x | c x = i}).neighborSet u ⊆
          ((cycleGraph (n - 1)).induce {j | c (some j) = i}).neighborSet w := by
        rintro _ ⟨v, hv, rfl⟩
        exact iso.symm.map_adj_iff.mpr hv
      have himg_val : Subtype.val ''
          ((cycleGraph (n - 1)).induce {j | c (some j) = i}).neighborSet w ⊆
          (cycleGraph (n - 1)).neighborSet w.1 := by
        rintro _ ⟨v, hv, rfl⟩
        exact hv
      have hrim_two : ((cycleGraph (n - 1)).neighborSet w.1).encard ≤ 2 :=
        encard_neighborSet_cycleGraph_le_two (by omega) w.1
      calc
        (((wheelGraph (n - 1)).induce {x | c x = i}).neighborSet u).encard
            = (iso.symm '' ((wheelGraph (n - 1)).induce {x | c x = i}).neighborSet u).encard :=
              (iso.symm.injective.encard_image _).symm
        _ ≤ (((cycleGraph (n - 1)).induce {j | c (some j) = i}).neighborSet w).encard :=
              Set.encard_mono himg_iso
        _ = (Subtype.val ''
              ((cycleGraph (n - 1)).induce {j | c (some j) = i}).neighborSet w).encard :=
              (Subtype.val_injective.encard_image _).symm
        _ ≤ ((cycleGraph (n - 1)).neighborSet w.1).encard := Set.encard_mono himg_val
        _ ≤ 2 := hrim_two
        _ ≤ (k : ℕ∞) := by exact_mod_cast hk2

/-- For `k ≥ n` and `n ≥ 4`, the strong equitable vertex `k`-arboricity of the wheel graph
`wheelGraph (n - 1)` of order `n` equals `2` (reflecting that `wheelGraph (n - 1)` is not acyclic,
while `2` color classes suffice already at `k = n - 1`). -/
theorem strongEquitableVertexArboricity_wheelGraph_of_le {n k : ℕ} (hn : 4 ≤ n) (hnk : n ≤ k) :
    strongEquitableVertexArboricity (wheelGraph (n - 1)) (k : ℕ∞) = 2 := by
  refine le_antisymm ?_ (two_le_strongEquitableVertexArboricity_wheelGraph hn (k : ℕ∞))
  have hanti : strongEquitableVertexArboricity (wheelGraph (n - 1)) (k : ℕ∞) ≤
      strongEquitableVertexArboricity (wheelGraph (n - 1)) ((n - 1 : ℕ) : ℕ∞) :=
    strongEquitableVertexArboricity_anti_k (wheelGraph (n - 1))
      (Nat.cast_le.mpr (by omega))
  have hle := strongEquitableVertexArboricity_wheelGraph_le hn (by omega : 1 ≤ n - 1) le_rfl
  have hdiv : (n + (n - 1) - 1) / (n - 1) = 2 := by
    rw [show n + (n - 1) - 1 = 2 * (n - 1) by omega]
    exact Nat.mul_div_left 2 (by omega)
  exact hanti.trans (hle.trans_eq hdiv)

/-- Counterexample to the unguarded `k ≥ n` range of the `⌈n / k⌉` upper bound on wheels: for
every `n ≥ 4` and `k ≥ n`, `(n + k - 1) / k = 1`, whereas
`strongEquitableVertexArboricity (wheelGraph (n - 1)) (k : ℕ∞) = 2`. -/
theorem not_strongEquitableVertexArboricity_wheelGraph_le_ceil_of_le {n k : ℕ} (hn : 4 ≤ n)
    (hnk : n ≤ k) :
    ¬ strongEquitableVertexArboricity (wheelGraph (n - 1)) (k : ℕ∞) ≤ (n + k - 1) / k := by
  rw [strongEquitableVertexArboricity_wheelGraph_of_le hn hnk]
  have hceil : (n + k - 1) / k = 1 := by
    refine le_antisymm ?_ (Nat.div_pos (by omega) (by omega))
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  omega

/-- Sharpness witness for `strongEquitableVertexArboricity_wheelGraph_le`: at `n = 4` and `k = 2`,
`${va_2}^\equiv(W_4) = 2 = (4 + 2 - 1) / 2`. -/
theorem strongEquitableVertexArboricity_wheelGraph_sharp :
    ∃ n k : ℕ, 4 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 1 ∧
      strongEquitableVertexArboricity (wheelGraph (n - 1)) (k : ℕ∞) = (n + k - 1) / k := by
  refine ⟨4, 2, by decide, by decide, by decide, le_antisymm ?_ ?_⟩
  · exact strongEquitableVertexArboricity_wheelGraph_le (by decide) (by decide) (by decide)
  · simpa using two_le_strongEquitableVertexArboricity_wheelGraph (n := 4) (by decide) (2 : ℕ∞)

end WheelGraphs

/-! ### 3. Forests of Bounded Maximum Degree -/

section Forests

/-- Every finite acyclic graph (forest) `G` with `(G.maxDegree : ℕ∞) ≤ k` satisfies
`${va_k}^\equiv(G) = 1`. -/
theorem strongEquitableVertexArboricity_eq_one_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) {k : ℕ∞}
    (hk : (G.maxDegree : ℕ∞) ≤ k) :
    strongEquitableVertexArboricity G k = 1 := by
  refine le_antisymm ?_ (one_le_strongEquitableVertexArboricity G k)
  refine (strongEquitableVertexArboricity_le_iff G k le_rfl).mpr fun t' ht' ↦ ?_
  obtain ⟨c, heq⟩ := exists_isEquitableColoring (V := V) ht'
  refine ⟨c, heq, fun i ↦ ⟨hG.induce _, fun v ↦ ?_⟩⟩
  have hsub : Subtype.val '' (G.induce {u : V | c u = i}).neighborSet v ⊆ G.neighborSet v.1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  calc
    ((G.induce {u : V | c u = i}).neighborSet v).encard
        = (Subtype.val '' (G.induce {u : V | c u = i}).neighborSet v).encard :=
          (Subtype.val_injective.encard_image _).symm
    _ ≤ (G.neighborSet v.1).encard := Set.encard_mono hsub
    _ = ((G.degree v.1 : ℕ) : ℕ∞) := by
          rw [← ncard_neighborSet, (Set.toFinite _).cast_ncard_eq]
    _ ≤ (G.maxDegree : ℕ∞) := Nat.cast_le.mpr (G.degree_le_maxDegree v.1)
    _ ≤ k := hk

end Forests

/-! ### 4. Star Graphs -/

section StarGraphs

/-- Graph isomorphism between the star graph `starGraph ⟨0, hn⟩` on `Fin n` (`1 ≤ n`) and the
complete bipartite graph `completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
def starGraphZeroIsoCompleteBipartite (n : ℕ) (hn : 1 ≤ n) :
    starGraph (⟨0, hn⟩ : Fin n) ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) where
  toFun i := if hi : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
  invFun
    | Sum.inl _ => ⟨0, hn⟩
    | Sum.inr j => ⟨j.val + 1, by omega⟩
  left_inv i := by
    dsimp only
    split_ifs with hi
    · exact Fin.ext hi.symm
    · exact Fin.ext (by dsimp; omega)
  right_inv x := by
    rcases x with a | j
    · simp [Fin.eq_zero a]
    · simp
  map_rel_iff' {i₁ i₂} := by
    rw [completeBipartiteGraph_adj, starGraph_adj]
    simp only [Equiv.coe_fn_mk]
    split_ifs with h₁ h₂ h₂
    · simp [h₁, h₂, Fin.ext_iff]
    · simp [h₁, h₂, Ne.symm h₂, Fin.ext_iff]
    · simp [h₁, h₂, Fin.ext_iff]
    · simp [h₁, h₂, Fin.ext_iff]

@[simp]
lemma starGraphZeroIsoCompleteBipartite_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    starGraphZeroIsoCompleteBipartite n hn i =
      if hi : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩ := rfl

@[simp]
lemma starGraphZeroIsoCompleteBipartite_symm_apply_inl (n : ℕ) (hn : 1 ≤ n) (a : Fin 1) :
    (starGraphZeroIsoCompleteBipartite n hn).symm (Sum.inl a) = ⟨0, hn⟩ := rfl

@[simp]
lemma starGraphZeroIsoCompleteBipartite_symm_apply_inr (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    (starGraphZeroIsoCompleteBipartite n hn).symm (Sum.inr j) = ⟨j.val + 1, by omega⟩ := rfl

/-- Isomorphism between `completeBipartiteGraph (Fin 1) (Fin m)` and `starGraph none` on
`Option (Fin m)`, used to embed `K_{1, n-1}` as a spanning subgraph of `wheelGraph (n - 1)`. -/
private def completeBipartiteFinOneIsoStarOption (m : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin m) ≃g starGraph (none : Option (Fin m)) where
  toFun
    | Sum.inl _ => none
    | Sum.inr j => some j
  invFun
    | none => Sum.inl 0
    | some j => Sum.inr j
  left_inv x := by
    rcases x with a | j
    · simp [Fin.eq_zero a]
    · rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with a | j₁ <;> rcases y with b | j₂ <;> simp

/-- Lower and upper bounds on the strong equitable vertex `k`-arboricity of the star
`K_{1, n-1}` (`completeBipartiteGraph (Fin 1) (Fin (n - 1))`) of order `n ≥ 2` for `k ≥ 1`:
`1 + ⌈(n - k - 1) / (k + 2)⌉ ≤ {va_k}^≡(K_{1, n-1}) ≤ ⌈n / k⌉`. -/
theorem strongEquitableVertexArboricity_star {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    1 + (n - k - 1 + (k + 2) - 1) / (k + 2) ≤
      strongEquitableVertexArboricity (completeBipartiteGraph (Fin 1) (Fin (n - 1))) (k : ℕ∞) ∧
    strongEquitableVertexArboricity (completeBipartiteGraph (Fin 1) (Fin (n - 1))) (k : ℕ∞) ≤
      (n + k - 1) / k := by
  let G := completeBipartiteGraph (Fin 1) (Fin (n - 1))
  have hcard_G : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  constructor
  · set q := (n - k - 1 + (k + 2) - 1) / (k + 2)
    rcases eq_or_ne q 0 with hq0 | hq_ne
    · rw [hq0, add_zero]
      exact one_le_strongEquitableVertexArboricity G (k : ℕ∞)
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_ne
      have hnk2 : k + 2 ≤ n := by
        by_contra! hlt
        have hzero : n - k - 1 = 0 := by omega
        have hq_eq : q = (k + 1) / (k + 2) := by
          dsimp [q]; rw [hzero]; congr 1; omega
        rw [Nat.div_eq_of_lt (by omega)] at hq_eq
        omega
      have hnum : n - k - 1 + (k + 2) - 1 = n := by omega
      have hq_eq_div : q = n / (k + 2) := by
        change (n - k - 1 + (k + 2) - 1) / (k + 2) = n / (k + 2)
        rw [hnum]
      have hk2_le_div : k + 2 ≤ n / q := by
        refine (Nat.le_div_iff_mul_le hq1).mpr ?_
        rw [hq_eq_div, Nat.mul_comm]
        exact Nat.div_mul_le_self n (k + 2)
      rw [Nat.add_comm 1 q]
      refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G ?_
      rintro ⟨c, heq, htree⟩
      let v₀ : Fin 1 ⊕ Fin (n - 1) := Sum.inl 0
      let i₀ : Fin q := c v₀
      have hfiber_ge : k + 2 ≤ #{v : Fin 1 ⊕ Fin (n - 1) | c v = i₀} := by
        have hdiv := card_div_le_card_filter_of_isEquitableColoring heq i₀
        simp only [hcard_G, Fintype.card_fin] at hdiv
        exact le_trans hk2_le_div hdiv
      let center : {v : Fin 1 ⊕ Fin (n - 1) | c v = i₀} := ⟨v₀, rfl⟩
      have hnbr : (G.induce {v | c v = i₀}).neighborSet center = ({center} : Set _)ᶜ := by
        ext ⟨w, hw_mem⟩
        simp only [mem_neighborSet, induce_adj, Set.mem_compl_iff, Set.mem_singleton_iff]
        constructor
        · exact fun hadj h ↦ (G.ne_of_adj hadj) (congrArg Subtype.val h.symm)
        · intro hne
          rcases w with a | j
          · exfalso
            apply hne
            ext
            simp [v₀, center, Fin.eq_zero a]
          · simp [G, v₀, center]
      have huniv_eq : (Set.univ : Set {v : Fin 1 ⊕ Fin (n - 1) | c v = i₀}) =
          (G.induce {v | c v = i₀}).neighborSet center ∪ {center} := by
        rw [hnbr, Set.compl_union_self]
      have hdisj : Disjoint ((G.induce {v | c v = i₀}).neighborSet center) {center} := by
        rw [hnbr]; exact disjoint_compl_left
      have hencard_univ : (Set.univ : Set {v : Fin 1 ⊕ Fin (n - 1) | c v = i₀}).encard =
          (({v : Fin 1 ⊕ Fin (n - 1) | c v = i₀} : Set _).encard) := by
        rw [← Subtype.val_injective.encard_image, Set.image_univ, Subtype.range_coe_subtype]
        rfl
      have hfin_eq : ({v : Fin 1 ⊕ Fin (n - 1) | c v = i₀} : Set _).encard =
          ((#{v : Fin 1 ⊕ Fin (n - 1) | c v = i₀} : ℕ) : ℕ∞) := by
        rw [← (Set.toFinite _).cast_ncard_eq, ← Set.ncard_coe_finset]
        congr 2; ext v; simp
      have hdeg := (htree i₀).2 center
      have hsum_enc : (((k + 2 : ℕ) : ℕ∞)) ≤ (k : ℕ∞) + 1 := by
        calc
          ((k + 2 : ℕ) : ℕ∞)
              ≤ ((#{v : Fin 1 ⊕ Fin (n - 1) | c v = i₀} : ℕ) : ℕ∞) :=
                Nat.cast_le.mpr hfiber_ge
          _ = (Set.univ : Set {v : Fin 1 ⊕ Fin (n - 1) | c v = i₀}).encard := by
                rw [hencard_univ, hfin_eq]
          _ = ((G.induce {v | c v = i₀}).neighborSet center).encard + 1 := by
                rw [huniv_eq, Set.encard_union_eq hdisj, Set.encard_singleton]
          _ ≤ (k : ℕ∞) + 1 := add_le_add_left hdeg 1
      have hcontra : k + 2 ≤ k + 1 := Nat.cast_le.mp hsum_enc
      omega
  · rcases le_or_gt (n - 1) k with hnk | hkn
    · have hiso := (starGraphZeroIsoCompleteBipartite n (by omega)).symm
      rw [iso_strongEquitableVertexArboricity_eq hiso]
      let r₀ : Fin n := ⟨0, by omega⟩
      have hmax : (starGraph r₀).maxDegree ≤ k := by
        refine maxDegree_le_of_forall_degree_le _ k fun v ↦ ?_
        by_cases hv : v = r₀
        · subst hv
          rw [degree_starGraph_center, Fintype.card_fin]
          exact hnk
        · rw [degree_starGraph_of_ne_center hv]
          exact hk
      rw [strongEquitableVertexArboricity_eq_one_of_isAcyclic (isAcyclic_starGraph r₀)
        (Nat.cast_le.mpr hmax)]
      exact Nat.div_pos (by omega) hk
    · rcases le_or_gt n 3 with hn3 | hn4
      · have hn_eq : n = 3 := by omega
        have hk_eq : k = 1 := by omega
        subst hn_eq hk_eq
        refine (strongEquitableVertexArboricity_le_iff G 1 (by decide)).mpr fun q hq ↦ ?_
        exact equitablyTreeColorable_of_ceil_half_le G le_rfl (by omega)
      · have hiso := completeBipartiteFinOneIsoStarOption (n - 1)
        rw [iso_strongEquitableVertexArboricity_eq hiso]
        have hle_wheel : starGraph (none : Option (Fin (n - 1))) ≤ wheelGraph (n - 1) :=
          starGraph_le_iff.mpr fun x hx ↦ by
            cases x with
            | none => exact (hx rfl).elim
            | some j => exact wheelGraph_adj_none_some (n - 1) j
        exact (strongEquitableVertexArboricity_mono hle_wheel (k : ℕ∞)).trans
          (strongEquitableVertexArboricity_wheelGraph_le hn4 hk (by omega))

/-- `starGraph` formulation of the lower and upper bounds on strong equitable vertex
`k`-arboricity for a star of order `n ≥ 2` (`k ≥ 1`). -/
theorem strongEquitableVertexArboricity_starGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    1 + (n - k - 1 + (k + 2) - 1) / (k + 2) ≤
      strongEquitableVertexArboricity (starGraph (⟨0, by omega⟩ : Fin n)) (k : ℕ∞) ∧
    strongEquitableVertexArboricity (starGraph (⟨0, by omega⟩ : Fin n)) (k : ℕ∞) ≤
      (n + k - 1) / k := by
  rw [iso_strongEquitableVertexArboricity_eq (starGraphZeroIsoCompleteBipartite n (by omega))]
  exact strongEquitableVertexArboricity_star hn hk

/-- Sharpness witness for `strongEquitableVertexArboricity_star`: at `n = 4` and `k = 2` (the
claw `K_{1, 3}`), both bounds equal `2`, giving `${va_2}^\equiv(K_{1, 3}) = 2`. -/
theorem strongEquitableVertexArboricity_star_sharp :
    ∃ n k : ℕ, 2 ≤ n ∧ 1 ≤ k ∧
      strongEquitableVertexArboricity (completeBipartiteGraph (Fin 1) (Fin (n - 1))) (k : ℕ∞) =
        1 + (n - k - 1 + (k + 2) - 1) / (k + 2) ∧
      strongEquitableVertexArboricity (completeBipartiteGraph (Fin 1) (Fin (n - 1))) (k : ℕ∞) =
        (n + k - 1) / k := by
  obtain ⟨hlo, hhi⟩ := strongEquitableVertexArboricity_star (n := 4) (k := 2)
    (by decide) (by decide)
  have hval :
      strongEquitableVertexArboricity (completeBipartiteGraph (Fin 1) (Fin 3)) (2 : ℕ∞) = 2 :=
    le_antisymm hhi hlo
  exact ⟨4, 2, by decide, by decide, hval, hval⟩

end StarGraphs

end Papers.arxiv_1506_00132
