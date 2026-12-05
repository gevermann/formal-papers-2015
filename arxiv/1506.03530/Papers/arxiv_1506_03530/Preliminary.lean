module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Haixing Zhao, and Yaping Mao,
   "On the equitable vertex arboricity of complete tripartite graphs", arXiv:1506.03530 (v1,
   2015-06-10), https://arxiv.org/abs/1506.03530v1. Original paper copyright (c) 2015 the authors,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.VertexArboricity.CompleteEquipartite

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Preliminary Bounds and Tripartite Tree-Coloring Engine (`arXiv:1506.03530v1`)

This module formalizes the introductory observations (Section 1), preliminary constructions and
general upper bound (Section 2), and the $n \equiv 3 \pmod{4}$ main theorem and $K_{3, 3, 3}$
sharpness witness (Section 3.1) of Zhiwei Guo, Haixing Zhao, and Yaping Mao, *On the equitable
vertex arboricity of complete tripartite graphs* (`arXiv:1506.03530v1`), together with the
combinatorial assembly and obstruction engine for $K_{n, n, n}$
(`SimpleGraph.completeEquipartiteGraph 3 n`):

1. **Tripartite `(t, 3)`-tree-coloring assembly and obstruction engine**:
   pure three-part equitable splitting (`equitablyColorable_three_of_part_split`,
   `equitablyTreeColorable_three_of_part_split`), mixed size-$4$ ($\overline{K}_4$ or $K_{3, 1}$)
   and pure size-$5$ construction (`equitablyTreeColorable_three_of_four_and_five`), part-purity of
   color classes of size at least $5$ (`exists_part_of_isTreeColoring_three_of_five_le_card`),
   per-part quotient–remainder decomposition when $5 t \le 3 n$
   (`exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le`), and the modular
   obstruction for a single size-$4$ color class
   (`not_equitablyTreeColorable_three_of_single_four_class`).
2. **Introductory identities, equipartite multiples, and the $\lfloor(n+1)/4\rfloor$ bound**:
   $K_{2m+1, 2m+1}$ separation witnesses, $k = 0$ arboricity specializations, $(\ell h, k)$-tree
   colorability of $K_{n, \ldots, n}$, the general upper bound
   $\mathrm{va}_3^\equiv(K_{n, n, n}) \le 3 \lfloor (n + 1) / 4 \rfloor$ for $n \ge 3$, its
   $n \equiv 3 \pmod{4}$ specialization, and $\mathrm{va}_3^\equiv(K_{3, 3, 3}) = 3$.

## Main declarations

* **Assembly and obstruction engine**:
  `equitablyColorable_three_of_part_split`, `equitablyTreeColorable_three_of_part_split`,
  `equitablyTreeColorable_three_of_four_and_five`,
  `exists_part_of_isTreeColoring_three_of_five_le_card`,
  `exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le`,
  `not_equitablyTreeColorable_three_of_single_four_class`.
* **Sections 1, 2, and 3.1**:
  `equitableChromaticNumber_bipartite_odd`, `not_equitablyColorable_bipartite_odd`,
  `equitableChromaticNumber_lt_threshold_bipartite_odd`,
  `equitableVertexArboricity_zero_eq_equitableChromaticNumber`,
  `strongEquitableVertexArboricity_zero_eq_equitableChromaticThreshold`,
  `equitablyTreeColorable_completeEquipartiteGraph_of_eq_mul`,
  `strongEquitableVertexArboricity_three_le_three_mul_div`,
  `strongEquitableVertexArboricity_three_le_of_mod_four_eq_three`,
  `strongEquitableVertexArboricity_three_three`.

## Source correspondence

Corresponds to Sections 1, 2, and 3.1 of `main.tex` (`arXiv:1506.03530v1`):

* Section 1 ($K_{2m+1, 2m+1}$ example and $k = 0$ specialization):
  `equitableChromaticNumber_bipartite_odd`, `not_equitablyColorable_bipartite_odd`,
  `equitableChromaticNumber_lt_threshold_bipartite_odd`,
  `equitableVertexArboricity_zero_eq_equitableChromaticNumber`,
  `strongEquitableVertexArboricity_zero_eq_equitableChromaticThreshold`.
* Proposition 1 (Section 2):
  `equitablyTreeColorable_completeEquipartiteGraph_of_eq_mul`.
* Theorem 5 (Section 2):
  `strongEquitableVertexArboricity_three_le_three_mul_div`.
* Theorem 1 (Section 1 & Section 3.1) and the Section 3.1 $K_{3, 3, 3}$ remark:
  `strongEquitableVertexArboricity_three_le_of_mod_four_eq_three`,
  `strongEquitableVertexArboricity_three_three`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_1506_03530

open SimpleGraph

/-! ### 1. Pure Three-Part Equitable Split -/

private def fin3Vec (x₀ x₁ x₂ : ℕ) (p : Fin 3) : ℕ :=
  match p.1 with | 0 => x₀ | 1 => x₁ | _ => x₂

private def sigmaFinThreeEquiv {x₀ x₁ x₂ tot : ℕ} (htot : x₀ + x₁ + x₂ = tot) :
    (Σ p : Fin 3, Fin (fin3Vec x₀ x₁ x₂ p)) ≃ Fin tot :=
  ({ toFun := fun s ↦ match s with
       | ⟨⟨0, _⟩, x⟩ => Sum.inl (Sum.inl x)
       | ⟨⟨1, _⟩, x⟩ => Sum.inl (Sum.inr x)
       | ⟨⟨2, _⟩, x⟩ => Sum.inr x
       | ⟨⟨_ + 3, hn⟩, _⟩ => (by omega : False).elim
     invFun := fun s ↦ match s with
       | Sum.inl (Sum.inl x) => ⟨0, x⟩
       | Sum.inl (Sum.inr x) => ⟨1, x⟩
       | Sum.inr x => ⟨2, x⟩
     left_inv := fun ⟨⟨p, hp⟩, x⟩ ↦ match p, hp, x with
       | 0, _, _ => rfl | 1, _, _ => rfl | 2, _, _ => rfl | _ + 3, hp, _ => (by omega : False).elim
     right_inv := by rintro ((x | x) | x) <;> rfl } :
    (Σ p : Fin 3, Fin (fin3Vec x₀ x₁ x₂ p)) ≃ (Fin x₀ ⊕ Fin x₁) ⊕ Fin x₂).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr htot)))

private lemma exists_equitable_fin_ncard_eq_or_add_one {n a s : ℕ} (ha : 1 ≤ a)
    (hlo : s * a ≤ n) (hhi : n ≤ (s + 1) * a) :
    ∃ f : Fin n → Fin a, ∀ i : Fin a, (f ⁻¹' {i}).ncard = s ∨ (f ⁻¹' {i}).ncard = s + 1 := by
  obtain ⟨f, hf⟩ := Function.exists_isEquitableMap_fin n (by omega : 0 < a)
  refine ⟨f, fun i ↦ ?_⟩
  have hnc : (f ⁻¹' {i}).ncard = #{v : Fin n | f v = i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [hnc]
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · have hdvd : Fintype.card (Fin a) ∣ Fintype.card (Fin ((s + 1) * a)) :=
      ⟨s + 1, by simp [mul_comm]⟩
    have h := Function.card_filter_eq_div_of_isEquitableMap_of_dvd hf hdvd i
    simp only [Fintype.card_fin, Nat.mul_div_left _ (by omega : 0 < a)] at h
    exact Or.inr h
  · have hdiv : n / a = s :=
      Nat.div_eq_of_lt_le (by linarith [mul_comm s a]) (by linarith [mul_comm (s + 1) a])
    simpa [hdiv] using Function.card_filter_eq_or_eq_add_one_of_isEquitableMap hf i

/-- If `t = t₀ + t₁ + t₂` with `1 ≤ t₀, t₁, t₂` and `n` lies in `[s * t_p, (s + 1) * t_p]` for
each part `p ∈ {0, 1, 2}`, then `completeEquipartiteGraph 3 n` is properly equitably
`t`-colorable by partitioning the three parts independently into `t₀`, `t₁`, and `t₂` fibers of
sizes in `{s, s + 1}`. -/
theorem equitablyColorable_three_of_part_split {n t t₀ t₁ t₂ s : ℕ}
    (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (ht : t₀ + t₁ + t₂ = t)
    (h₀ : s * t₀ ≤ n ∧ n ≤ (s + 1) * t₀) (h₁ : s * t₁ ≤ n ∧ n ≤ (s + 1) * t₁)
    (h₂ : s * t₂ ≤ n ∧ n ≤ (s + 1) * t₂) :
    (completeEquipartiteGraph 3 n).EquitablyColorable t := by
  obtain ⟨f₀, hf₀⟩ := exists_equitable_fin_ncard_eq_or_add_one ht₀ h₀.1 h₀.2
  obtain ⟨f₁, hf₁⟩ := exists_equitable_fin_ncard_eq_or_add_one ht₁ h₁.1 h₁.2
  obtain ⟨f₂, hf₂⟩ := exists_equitable_fin_ncard_eq_or_add_one ht₂ h₂.1 h₂.2
  let C : Fin 3 → Type := fun p ↦ Fin (fin3Vec t₀ t₁ t₂ p)
  let fam : ∀ p : Fin 3, Fin n → C p := fun p ↦ match p with
    | ⟨0, _⟩ => f₀ | ⟨1, _⟩ => f₁ | ⟨2, _⟩ => f₂ | ⟨_ + 3, hn⟩ => (by omega : False).elim
  have hfam_eq : Function.IsEquitableMap (Sigma.map id fam) := by
    refine Function.isEquitableMap_sigmaMap_of_ncard (s := s) fun p ↦ ?_
    rcases p with ⟨_ | _ | _ | _, hp⟩
    · exact hf₀
    · exact hf₁
    · exact hf₂
    · omega
  let eV : Fin 3 × Fin n ≃ Σ _ : Fin 3, Fin n := (Equiv.sigmaEquivProd (Fin 3) (Fin n)).symm
  let eC : (Σ p : Fin 3, C p) ≃ Fin t := sigmaFinThreeEquiv ht
  rw [equitablyColorable_iff_exists_isEquitableMap]
  refine ⟨eC ∘ Sigma.map id fam ∘ eV,
    fun u v hadj heq ↦ (completeEquipartiteGraph_adj.mp hadj)
      (congrArg Sigma.fst (eC.injective heq)),
    (Function.isEquitableMap_comp_equiv_iff eV eC).mpr hfam_eq⟩

/-- Under the hypotheses of `equitablyColorable_three_of_part_split`,
`completeEquipartiteGraph 3 n` admits an equitable `(t, k)`-tree-coloring for every `k : ℕ`. -/
theorem equitablyTreeColorable_three_of_part_split {n t t₀ t₁ t₂ s : ℕ} (k : ℕ)
    (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (ht : t₀ + t₁ + t₂ = t)
    (h₀ : s * t₀ ≤ n ∧ n ≤ (s + 1) * t₀) (h₁ : s * t₁ ≤ n ∧ n ≤ (s + 1) * t₁)
    (h₂ : s * t₂ ≤ n ∧ n ≤ (s + 1) * t₂) :
    (completeEquipartiteGraph 3 n).EquitablyTreeColorable t k :=
  (equitablyTreeColorable_zero_iff.mpr
    (equitablyColorable_three_of_part_split ht₀ ht₁ ht₂ ht h₀ h₁ h₂)).mono_degree (Nat.zero_le k)

/-! ### 2. Star-or-Pure Criterion and Mixed Size-`4` / Size-`5` Construction -/

private lemma subsingleton_of_ncard_le_one {α : Type*} [Finite α] {S : Set α}
    (h : S.ncard ≤ 1) : S.Subsingleton := by
  intro x hx y hy; by_contra hne
  have hsub : ({x, y} : Set α) ⊆ S := fun z hz ↦
    hz.elim (fun hzx ↦ hzx ▸ hx) (fun hzy ↦ hzy ▸ hy)
  have hle := (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite S))
  omega

private lemma ncard_range_fin_le {α : Type*} {k : ℕ} (f : Fin k → α) :
    (Set.range f).ncard ≤ k := by
  classical
  have heq : Set.range f = ((Finset.univ.image f : Finset α) : Set α) := by ext; simp
  rw [heq, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans_eq (by simp)

private lemma isAcyclic_induce_of_subsingleton_outside {n : ℕ} {S : Set (Fin 3 × Fin n)}
    (p : Fin 3) (hout : {v : Fin 3 × Fin n | v ∈ S ∧ v.1 ≠ p}.Subsingleton) :
    ((completeEquipartiteGraph 3 n).induce S).IsAcyclic := by
  let H := (completeEquipartiteGraph 3 n).induce S
  have hbipart : ∀ {x y : S}, H.Adj x y → (x.1.1 = p ↔ y.1.1 ≠ p) := by
    intro x y hadj
    have hne_part : x.1.1 ≠ y.1.1 := completeEquipartiteGraph_adj.mp hadj
    refine ⟨fun hx ↦ hx ▸ hne_part.symm, fun hy ↦ ?_⟩
    by_contra hx
    exact hadj.ne (Subtype.ext (hout ⟨x.2, hx⟩ ⟨y.2, hy⟩))
  have haux : ∀ (x₀ v : S) (c : H.Walk x₀ v),
      x₀ = v → 3 ≤ c.length → c.support.tail.Nodup → False := by
    intro x₀ v c hxv hlen hnodup
    rcases c with _ | ⟨hadj₁, c₁⟩
    · simp at hlen
    · rcases c₁ with _ | ⟨hadj₂, c₂⟩
      · simp at hlen
      · rcases c₂ with _ | ⟨hadj₃, rest⟩
        · simp at hlen
        · rename_i u w z
          subst hxv
          simp only [Walk.support_cons, List.tail_cons] at hnodup
          by_cases hu : u.1.1 = p
          · have hv : x₀.1.1 ≠ p := (hbipart hadj₁.symm).mp hu
            have hw : w.1.1 ≠ p := (hbipart hadj₂).mp hu
            have hne : ∀ {y : S}, y ∈ rest.support → y ≠ w :=
              fun hy heq ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (heq ▸ hy)
            exact hne rest.end_mem_support (Subtype.ext (hout ⟨x₀.2, hv⟩ ⟨w.2, hw⟩))
          · have hw : w.1.1 = p := by by_contra hw; exact hu ((hbipart hadj₂).mpr hw)
            have hz : z.1.1 ≠ p := (hbipart hadj₃).mp hw
            have hne : ∀ {y : S}, y ∈ w :: rest.support → y ≠ u :=
              fun hy heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ hy)
            exact hne (List.mem_cons_of_mem w rest.start_mem_support)
              (Subtype.ext (hout ⟨z.2, hz⟩ ⟨u.2, hu⟩))
  exact fun v c hc ↦ haux v v c rfl hc.three_le_length hc.support_nodup

private lemma isTreeColoring_three_of_star_or_pure {n : ℕ} {C : Type*} {f : Fin 3 × Fin n → C}
    (hfib : ∀ i : C, ∃ p : Fin 3,
      {v : Fin 3 × Fin n | f v = i ∧ v.1 ≠ p}.ncard ≤ 1 ∧
      ((∃ v : Fin 3 × Fin n, f v = i ∧ v.1 ≠ p) →
        {v : Fin 3 × Fin n | f v = i ∧ v.1 = p}.ncard ≤ 3)) :
    (completeEquipartiteGraph 3 n).IsTreeColoring 3 f := by
  let G := completeEquipartiteGraph 3 n
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring, isImproperColoring_iff_ncard_le]
  refine ⟨fun i ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨p, hout, _⟩ := hfib i
    exact isAcyclic_induce_of_subsingleton_outside p (subsingleton_of_ncard_le_one hout)
  · obtain ⟨p, hout, hin⟩ := hfib (f v)
    have hsing := subsingleton_of_ncard_le_one hout
    by_cases hvp : v.1 = p
    · have hsub : G.monoNeighborSet f v ⊆ {w : Fin 3 × Fin n | f w = f v ∧ w.1 ≠ p} :=
        fun w ⟨hadj, hfw⟩ ↦ ⟨hfw, hvp ▸ (completeEquipartiteGraph_adj.mp hadj).symm⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hout.trans (by omega))
    · have hsub : G.monoNeighborSet f v ⊆ {w : Fin 3 × Fin n | f w = f v ∧ w.1 = p} :=
        fun w ⟨hadj, hfw⟩ ↦ ⟨hfw, by by_contra hwp; exact hadj.ne (hsing ⟨rfl, hvp⟩ ⟨hfw, hwp⟩)⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hin ⟨v, rfl, hvp⟩)

private def threeBlockDistEquiv (A B E : Fin 3 → ℕ) (sA sB : ℕ) :
    (((Σ p : Fin 3, Fin (A p)) × Fin sA) ⊕ ((Σ p : Fin 3, Fin (B p)) × Fin sB)) ⊕
      (Σ p : Fin 3, Fin (E p)) ≃
    Σ p : Fin 3, ((Fin (A p) × Fin sA) ⊕ (Fin (B p) × Fin sB)) ⊕ Fin (E p) where
  toFun s := match s with
    | Sum.inl (Sum.inl (⟨p, x⟩, r)) => ⟨p, Sum.inl (Sum.inl (x, r))⟩
    | Sum.inl (Sum.inr (⟨p, y⟩, r)) => ⟨p, Sum.inl (Sum.inr (y, r))⟩
    | Sum.inr ⟨p, z⟩ => ⟨p, Sum.inr z⟩
  invFun s := match s with
    | ⟨p, Sum.inl (Sum.inl (x, r))⟩ => Sum.inl (Sum.inl (⟨p, x⟩, r))
    | ⟨p, Sum.inl (Sum.inr (y, r))⟩ => Sum.inl (Sum.inr (⟨p, y⟩, r))
    | ⟨p, Sum.inr z⟩ => Sum.inr ⟨p, z⟩
  left_inv := by rintro ((⟨⟨p, x⟩, r⟩ | ⟨⟨p, y⟩, r⟩) | ⟨p, z⟩) <;> rfl
  right_inv := by rintro ⟨p, ((⟨x, r⟩ | ⟨y, r⟩) | z)⟩ <;> rfl

private def singlePartBlockEquiv {a b e n sA sB : ℕ} (h : sA * a + sB * b + e = n) :
    ((Fin a × Fin sA) ⊕ (Fin b × Fin sB)) ⊕ Fin e ≃ Fin n :=
  ((Equiv.sumCongr (Equiv.sumCongr finProdFinEquiv finProdFinEquiv) (Equiv.refl _)).trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).trans
    (finSumFinEquiv.trans (finCongr (by linarith [mul_comm a sA, mul_comm b sB])))

private def threePartBlockEquiv {a₀ a₁ a₂ b₀ b₁ b₂ e₀ e₁ e₂ totA totB totE sA sB n : ℕ}
    (hA : a₀ + a₁ + a₂ = totA) (hB : b₀ + b₁ + b₂ = totB) (hE : e₀ + e₁ + e₂ = totE)
    (h₀ : sA * a₀ + sB * b₀ + e₀ = n) (h₁ : sA * a₁ + sB * b₁ + e₁ = n)
    (h₂ : sA * a₂ + sB * b₂ + e₂ = n) :
    (((Fin totA × Fin sA) ⊕ (Fin totB × Fin sB)) ⊕ Fin totE) ≃ Fin 3 × Fin n :=
  let A := fin3Vec a₀ a₁ a₂; let B := fin3Vec b₀ b₁ b₂; let E := fin3Vec e₀ e₁ e₂
  let eA := (sigmaFinThreeEquiv hA).symm
  let eB := (sigmaFinThreeEquiv hB).symm
  let eE := (sigmaFinThreeEquiv hE).symm
  have hpart : ∀ p : Fin 3, sA * A p + sB * B p + E p = n := fun ⟨p, hp⟩ ↦
    match p, hp with | 0, _ => h₀ | 1, _ => h₁ | 2, _ => h₂ | _ + 3, hp => (by omega : False).elim
  ((Equiv.sumCongr
      (Equiv.sumCongr (Equiv.prodCongrLeft fun _ ↦ eA) (Equiv.prodCongrLeft fun _ ↦ eB)) eE).trans
    (threeBlockDistEquiv A B E sA sB)).trans
    ((Equiv.sigmaCongrRight fun p ↦ singlePartBlockEquiv (hpart p)).trans
      (Equiv.sigmaEquivProd (Fin 3) (Fin n)))

private lemma isEquitableTreeColoring_of_equiv {W C D : Type*} [Fintype W] [DecidableEq C]
    {n s : ℕ} (Ψ : W ≃ Fin 3 × Fin n) (ψ : C ≃ D) {g : W → C}
    (hg_fib : ∀ c : C, #{w : W | g w = c} = s ∨ #{w : W | g w = c} = s + 1)
    (hg_star : ∀ c : C, ∃ p : Fin 3,
      {w : W | g w = c ∧ (Ψ w).1 ≠ p}.ncard ≤ 1 ∧
      ((∃ w : W, g w = c ∧ (Ψ w).1 ≠ p) → {w : W | g w = c ∧ (Ψ w).1 = p}.ncard ≤ 3)) :
    (completeEquipartiteGraph 3 n).IsEquitableTreeColoring 3 (ψ ∘ g ∘ Ψ.symm) := by
  have hg_eq : Function.IsEquitableMap g := by
    rw [Function.isEquitableMap_iff_card_filter]
    intro c₁ c₂; rcases hg_fib c₁ with h₁ | h₁ <;> rcases hg_fib c₂ with h₂ | h₂ <;> omega
  have htree₀ : (completeEquipartiteGraph 3 n).IsTreeColoring 3 (g ∘ Ψ.symm) := by
    refine isTreeColoring_three_of_star_or_pure fun c ↦ ?_
    obtain ⟨p, hout, hin⟩ := hg_star c
    have himg_ne : {v : Fin 3 × Fin n | (g ∘ Ψ.symm) v = c ∧ v.1 ≠ p} =
        Ψ '' {w : W | g w = c ∧ (Ψ w).1 ≠ p} := by
      ext v; simp only [Function.comp_apply, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨hgv, hvp⟩ ↦ ⟨Ψ.symm v, ⟨hgv, by simpa using hvp⟩, Ψ.apply_symm_apply v⟩,
        fun ⟨w, ⟨hgw, hwp⟩, hwv⟩ ↦ hwv ▸ ⟨by simpa using hgw, hwp⟩⟩
    have himg_eq : {v : Fin 3 × Fin n | (g ∘ Ψ.symm) v = c ∧ v.1 = p} =
        Ψ '' {w : W | g w = c ∧ (Ψ w).1 = p} := by
      ext v; simp only [Function.comp_apply, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨hgv, hvp⟩ ↦ ⟨Ψ.symm v, ⟨hgv, by simpa using hvp⟩, Ψ.apply_symm_apply v⟩,
        fun ⟨w, ⟨hgw, hwp⟩, hwv⟩ ↦ hwv ▸ ⟨by simpa using hgw, hwp⟩⟩
    refine ⟨p, ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [himg_ne, Set.ncard_image_of_injective _ Ψ.injective]; exact hout
    · rw [himg_eq, Set.ncard_image_of_injective _ Ψ.injective]
      exact hin ⟨Ψ.symm v, hv.1, by simpa using hv.2⟩
  refine ⟨(Function.isEquitableMap_comp_equiv_iff Ψ.symm ψ).mpr hg_eq, ?_⟩
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring] at htree₀ ⊢
  refine ⟨fun d ↦ ?_, htree₀.2.comp_of_injective ψ.injective⟩
  have hpre : (ψ ∘ g ∘ Ψ.symm) ⁻¹' {d} = (g ∘ Ψ.symm) ⁻¹' {ψ.symm d} := by
    ext v; simp [ψ.eq_symm_apply]
  rw [hpre]; exact htree₀.1 (ψ.symm d)

private lemma star_cond_of_maj_and_min {W C : Type*} [Finite W] {n m : ℕ}
    (Ψ : W ≃ Fin 3 × Fin n) {g : W → C} {c : C} {p : Fin 3} (hm : m ≤ 3)
    (maj : Fin m → W) (w_min : W) (hmaj_part : ∀ r : Fin m, (Ψ (maj r)).1 = p)
    (hfib : ∀ w : W, g w = c → (∃ r : Fin m, w = maj r) ∨ w = w_min) :
    {w : W | g w = c ∧ (Ψ w).1 ≠ p}.ncard ≤ 1 ∧
      ((∃ w : W, g w = c ∧ (Ψ w).1 ≠ p) → {w : W | g w = c ∧ (Ψ w).1 = p}.ncard ≤ 3) := by
  have hout : {w : W | g w = c ∧ (Ψ w).1 ≠ p} ⊆ {w_min} := fun w ⟨hgw, hwp⟩ ↦
    (hfib w hgw).elim (fun ⟨r, hr⟩ ↦ (hwp (hr ▸ hmaj_part r)).elim) id
  refine ⟨(Set.ncard_le_ncard hout (Set.toFinite _)).trans (by simp), fun ⟨w₀, hw₀⟩ ↦ ?_⟩
  have hmin_ne : (Ψ w_min).1 ≠ p := (Set.mem_singleton_iff.mp (hout hw₀)) ▸ hw₀.2
  have hin : {w : W | g w = c ∧ (Ψ w).1 = p} ⊆ Set.range maj := fun w ⟨hgw, hwp⟩ ↦
    (hfib w hgw).elim (fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩) fun hw ↦ (hmin_ne (hw ▸ hwp)).elim
  exact (Set.ncard_le_ncard hin (Set.toFinite _)).trans ((ncard_range_fin_le maj).trans hm)

/-- Mixed size-`4` and pure size-`5` construction on `completeEquipartiteGraph 3 n`: if
`c₄ + c₅ = t`, `4 * c₄ + 5 * c₅ = 3 * n`, `l₀ + l₁ + l₂ = c₅` with `5 * l_p ≤ n` in each part,
and the remaining vertices in the three parts admit at least `c₄` disjoint triples
(`c₄ ≤ (n - 5 * l₀) / 3 + (n - 5 * l₁) / 3 + (n - 5 * l₂) / 3`), then
`completeEquipartiteGraph 3 n` admits an equitable `(t, 3)`-tree-coloring. -/
theorem equitablyTreeColorable_three_of_four_and_five {n t c₄ c₅ l₀ l₁ l₂ : ℕ}
    (ht : c₄ + c₅ = t) (hn : 4 * c₄ + 5 * c₅ = 3 * n) (hl : l₀ + l₁ + l₂ = c₅)
    (hl₀ : 5 * l₀ ≤ n) (hl₁ : 5 * l₁ ≤ n) (hl₂ : 5 * l₂ ≤ n)
    (hmaj : c₄ ≤ (n - 5 * l₀) / 3 + (n - 5 * l₁) / 3 + (n - 5 * l₂) / 3) :
    (completeEquipartiteGraph 3 n).EquitablyTreeColorable t 3 := by
  set r₀ := n - 5 * l₀; set r₁ := n - 5 * l₁; set r₂ := n - 5 * l₂
  set m₀ := min c₄ (r₀ / 3); set m₁ := min (c₄ - m₀) (r₁ / 3); set m₂ := c₄ - m₀ - m₁
  set e₀ := r₀ - 3 * m₀; set e₁ := r₁ - 3 * m₁; set e₂ := r₂ - 3 * m₂
  have hm_sum : m₀ + m₁ + m₂ = c₄ := by omega
  have he_sum : e₀ + e₁ + e₂ = c₄ := by omega
  let Ψ := threePartBlockEquiv (sA := 3) (sB := 5) (n := n) hm_sum hl he_sum
    (by omega) (by omega) (by omega)
  let W := ((Fin c₄ × Fin 3) ⊕ (Fin c₅ × Fin 5)) ⊕ Fin c₄
  let g : W → Fin c₄ ⊕ Fin c₅ := fun w ↦ match w with
    | Sum.inl (Sum.inl (i, _)) => Sum.inl i
    | Sum.inl (Sum.inr (j, _)) => Sum.inr j
    | Sum.inr i => Sum.inl i
  let ψ : Fin c₄ ⊕ Fin c₅ ≃ Fin t := finSumFinEquiv.trans (finCongr ht)
  refine ⟨ψ ∘ g ∘ Ψ.symm, isEquitableTreeColoring_of_equiv (s := 4) Ψ ψ ?_ ?_⟩
  · rintro (i | j)
    · left
      have hbij : {w : W // g w = Sum.inl i} ≃ Fin 3 ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | Sum.inl (Sum.inl (_, r)), _ => Sum.inl r | Sum.inr _, _ => Sum.inr ()
          invFun := fun x ↦ match x with
            | Sum.inl r => ⟨Sum.inl (Sum.inl (i, r)), rfl⟩ | Sum.inr () => ⟨Sum.inr i, rfl⟩
          left_inv := by rintro ⟨(⟨_, _⟩ | ⟨_, _⟩) | _, hw⟩ <;> cases hw <;> rfl
          right_inv := by rintro (_ | ⟨⟩) <;> rfl }
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr (Equiv.subtypeEquivRight (by simp) |>.trans hbij)).trans (by simp)
    · right
      have hbij : {w : W // g w = Sum.inr j} ≃ Fin 5 :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with | Sum.inl (Sum.inr (_, r)), _ => r
          invFun := fun r ↦ ⟨Sum.inl (Sum.inr (j, r)), rfl⟩
          left_inv := by rintro ⟨(⟨_, _⟩ | ⟨_, _⟩) | _, hw⟩ <;> cases hw; rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr (Equiv.subtypeEquivRight (by simp) |>.trans hbij)).trans (by simp)
  · rintro (i | j)
    · refine ⟨((sigmaFinThreeEquiv hm_sum).symm i).1,
        star_cond_of_maj_and_min Ψ le_rfl (fun r : Fin 3 ↦ Sum.inl (Sum.inl (i, r)))
          (Sum.inr i) (fun _ ↦ rfl) ?_⟩
      rintro ((⟨_, r⟩ | ⟨_, _⟩) | _) hgw <;> cases hgw
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr rfl
    · let p := ((sigmaFinThreeEquiv hl).symm j).1
      have hemp : {w : W | g w = Sum.inr j ∧ (Ψ w).1 ≠ p} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro hgw hne; rcases w with ((⟨_, _⟩ | ⟨_, _⟩) | _) <;> cases hgw; exact hne rfl
      refine ⟨p, by rw [hemp, Set.ncard_empty]; exact Nat.zero_le 1, fun ⟨w₀, hw₀⟩ ↦ ?_⟩
      have hmem : w₀ ∈ ({w : W | g w = Sum.inr j ∧ (Ψ w).1 ≠ p}) := hw₀
      rw [hemp] at hmem; exact hmem.elim

/-! ### 3. Part-Purity of Color Classes of Size `≥ 5` and Obstructions -/

private lemma card_part_split_three {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (π : α → Fin 3) :
    #{x : α | P x ∧ π x = 0} + #{x : α | P x ∧ π x = 1} + #{x : α | P x ∧ π x = 2} =
      #{x : α | P x} := by
  classical
  let s : Fin 3 → Finset α := fun p ↦ Finset.univ.filter fun x ↦ P x ∧ π x = p
  have hu : (s 0 ∪ s 1) ∪ s 2 = Finset.univ.filter P := by
    ext x; simp only [s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact match π x with
      | ⟨0, _⟩ => by simp | ⟨1, _⟩ => by simp | ⟨2, _⟩ => by simp | ⟨_ + 3, hp⟩ => by omega
  have hd₁ : Disjoint (s 0) (s 1) :=
    Finset.disjoint_filter.mpr fun _ _ h₀ h₁ ↦ absurd (h₀.2.symm.trans h₁.2) (by decide)
  have hd₂ : Disjoint (s 0 ∪ s 1) (s 2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h₀ h₂ ↦ absurd (h₀.2.symm.trans h₂.2) (by decide),
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ absurd (h₁.2.symm.trans h₂.2) (by decide)⟩
  change #(s 0) + #(s 1) + #(s 2) = #(Finset.univ.filter P)
  rw [← hu, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁]

private lemma not_isAcyclic_of_all_three_parts {n : ℕ} {C : Type*} {f : Fin 3 × Fin n → C}
    {i : C} (hacyc : ((completeEquipartiteGraph 3 n).induce (f ⁻¹' {i})).IsAcyclic)
    {v₀ v₁ v₂ : Fin 3 × Fin n} (hf₀ : f v₀ = i) (hf₁ : f v₁ = i) (hf₂ : f v₂ = i)
    (hp₀ : v₀.1 = 0) (hp₁ : v₁.1 = 1) (hp₂ : v₂.1 = 2) : False := by
  let u₀ : f ⁻¹' {i} := ⟨v₀, hf₀⟩
  let u₁ : f ⁻¹' {i} := ⟨v₁, hf₁⟩
  let u₂ : f ⁻¹' {i} := ⟨v₂, hf₂⟩
  have hadj : ∀ {x y : f ⁻¹' {i}}, x.1.1 ≠ y.1.1 →
      ((completeEquipartiteGraph 3 n).induce (f ⁻¹' {i})).Adj x y :=
    fun h ↦ completeEquipartiteGraph_adj.mpr h
  have hclq : ((completeEquipartiteGraph 3 n).induce (f ⁻¹' {i})).IsClique
      ({u₀, u₁, u₂} : Finset _) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hadj (by change v₀.1 ≠ v₁.1; rw [hp₀, hp₁]; decide)
    · exact hadj (by change v₀.1 ≠ v₂.1; rw [hp₀, hp₂]; decide)
    · exact hadj (by change v₁.1 ≠ v₀.1; rw [hp₁, hp₀]; decide)
    · exact (hxy rfl).elim
    · exact hadj (by change v₁.1 ≠ v₂.1; rw [hp₁, hp₂]; decide)
    · exact hadj (by change v₂.1 ≠ v₀.1; rw [hp₂, hp₀]; decide)
    · exact hadj (by change v₂.1 ≠ v₁.1; rw [hp₂, hp₁]; decide)
    · exact (hxy rfl).elim
  have hcard3 : #({u₀, u₁, u₂} : Finset (f ⁻¹' {i})) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := congrArg (fun z : f ⁻¹' {i} ↦ z.1.1) h
      dsimp only [u₁, u₂] at this; rw [hp₁, hp₂] at this; exact absurd this (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg (fun z : f ⁻¹' {i} ↦ z.1.1) h
        dsimp only [u₀, u₁] at this; rw [hp₀, hp₁] at this; exact absurd this (by decide)
      · have := congrArg (fun z : f ⁻¹' {i} ↦ z.1.1) h
        dsimp only [u₀, u₂] at this; rw [hp₀, hp₂] at this; exact absurd this (by decide)
  exact hacyc.cliqueFree_three _ ⟨hclq, hcard3⟩

private lemma not_isAcyclic_of_two_pairs_in_parts {n : ℕ} {C : Type*} {f : Fin 3 × Fin n → C}
    {i : C} (hacyc : ((completeEquipartiteGraph 3 n).induce (f ⁻¹' {i})).IsAcyclic)
    {p q : Fin 3} (hpq : p ≠ q) {u₁ u₂ w₁ w₂ : Fin 3 × Fin n}
    (hu₁ : f u₁ = i ∧ u₁.1 = p) (hu₂ : f u₂ = i ∧ u₂.1 = p) (hu_ne : u₁ ≠ u₂)
    (hw₁ : f w₁ = i ∧ w₁.1 = q) (hw₂ : f w₂ = i ∧ w₂.1 = q) (hw_ne : w₁ ≠ w₂) : False := by
  let H := (completeEquipartiteGraph 3 n).induce (f ⁻¹' {i})
  let x₁ : f ⁻¹' {i} := ⟨u₁, hu₁.1⟩; let x₂ : f ⁻¹' {i} := ⟨u₂, hu₂.1⟩
  let y₁ : f ⁻¹' {i} := ⟨w₁, hw₁.1⟩; let y₂ : f ⁻¹' {i} := ⟨w₂, hw₂.1⟩
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hu_ne (congrArg Subtype.val h)
  have hy_ne : y₁ ≠ y₂ := fun h ↦ hw_ne (congrArg Subtype.val h)
  have hxy_ne : ∀ x y : f ⁻¹' {i}, x.1.1 = p → y.1.1 = q → x ≠ y := fun x y hx hy h ↦
    hpq (hx ▸ hy ▸ congrArg (fun z : f ⁻¹' {i} ↦ z.1.1) h)
  have h11_ne := hxy_ne x₁ y₁ hu₁.2 hw₁.2; have h12_ne := hxy_ne x₁ y₂ hu₁.2 hw₂.2
  have h21_ne := hxy_ne x₂ y₁ hu₂.2 hw₁.2; have h22_ne := hxy_ne x₂ y₂ hu₂.2 hw₂.2
  have h₁₁ : H.Adj x₁ y₁ := completeEquipartiteGraph_adj.mpr (hu₁.2.trans_ne (hw₁.2 ▸ hpq))
  have h₂₁ : H.Adj x₂ y₁ := completeEquipartiteGraph_adj.mpr (hu₂.2.trans_ne (hw₁.2 ▸ hpq))
  have h₂₂ : H.Adj x₂ y₂ := completeEquipartiteGraph_adj.mpr (hu₂.2.trans_ne (hw₂.2 ▸ hpq))
  have h₁₂ : H.Adj x₁ y₂ := completeEquipartiteGraph_adj.mpr (hu₁.2.trans_ne (hw₂.2 ▸ hpq))
  let cyc : H.Walk x₁ x₁ := .cons h₁₁ (.cons h₂₁.symm (.cons h₂₂ (.cons h₁₂.symm .nil)))
  have hcyc : cyc.IsCycle :=
    { ne_nil := by simp [cyc]
      support_nodup := by
        simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, List.nodup_nil]
        grind
      edges_nodup := by
        simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, Sym2.eq_iff, List.nodup_nil]
        grind }
  exact hacyc cyc hcyc

/-- Every color class of cardinality at least `5` in a `3`-tree-coloring of
`completeEquipartiteGraph 3 n` is contained inside a single part `p : Fin 3`. -/
theorem exists_part_of_isTreeColoring_three_of_five_le_card {n : ℕ} {C : Type*} [DecidableEq C]
    {f : Fin 3 × Fin n → C} (hf : (completeEquipartiteGraph 3 n).IsTreeColoring 3 f) {i : C}
    (hcard : 5 ≤ #{v : Fin 3 × Fin n | f v = i}) :
    ∃ p : Fin 3, ∀ v : Fin 3 × Fin n, f v = i → v.1 = p := by
  let G := completeEquipartiteGraph 3 n
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring, isImproperColoring_iff_ncard_le]
    at hf
  obtain ⟨hacyc, hdeg⟩ := hf
  let sp : Fin 3 → Finset (Fin 3 × Fin n) :=
    fun p ↦ Finset.univ.filter fun v ↦ f v = i ∧ v.1 = p
  have hsum : #(sp 0) + #(sp 1) + #(sp 2) = #{v : Fin 3 × Fin n | f v = i} :=
    card_part_split_three (fun v : Fin 3 × Fin n ↦ f v = i) Prod.fst
  have hno3 : ¬ (1 ≤ #(sp 0) ∧ 1 ≤ #(sp 1) ∧ 1 ≤ #(sp 2)) := by
    rintro ⟨h₀, h₁, h₂⟩
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp h₀
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp h₁
    obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp h₂
    exact not_isAcyclic_of_all_three_parts (hacyc i)
      (Finset.mem_filter.mp hv₀).2.1 (Finset.mem_filter.mp hv₁).2.1 (Finset.mem_filter.mp hv₂).2.1
      (Finset.mem_filter.mp hv₀).2.2 (Finset.mem_filter.mp hv₁).2.2 (Finset.mem_filter.mp hv₂).2.2
  have hno22 : ∀ p q : Fin 3, p ≠ q → ¬ (2 ≤ #(sp p) ∧ 2 ≤ #(sp q)) := by
    intro p q hpq ⟨hp, hq⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := Finset.one_lt_card.mp (by omega : 1 < #(sp p))
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp (by omega : 1 < #(sp q))
    exact not_isAcyclic_of_two_pairs_in_parts (hacyc i) hpq
      (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2 hune
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 hwne
  have hno41 : ∀ p q : Fin 3, p ≠ q → ¬ (4 ≤ #(sp p) ∧ 1 ≤ #(sp q)) := by
    intro p q hpq ⟨hp, hq⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hq
    obtain ⟨hfw, hwp⟩ := (Finset.mem_filter.mp hw).2
    have hsub : (sp p : Set (Fin 3 × Fin n)) ⊆ G.monoNeighborSet f w := fun u hu ↦
      ⟨completeEquipartiteGraph_adj.mpr (hwp.trans_ne ((Finset.mem_filter.mp hu).2.2 ▸ hpq.symm)),
        (Finset.mem_filter.mp hu).2.1.trans hfw.symm⟩
    have hle := (Set.ncard_coe_finset (sp p)).symm.trans_le
      ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hdeg w))
    omega
  have h22_01 := hno22 0 1 (by decide); have h22_02 := hno22 0 2 (by decide)
  have h22_12 := hno22 1 2 (by decide)
  have h41_01 := hno41 0 1 (by decide); have h41_10 := hno41 1 0 (by decide)
  have h41_02 := hno41 0 2 (by decide); have h41_20 := hno41 2 0 (by decide)
  have h41_12 := hno41 1 2 (by decide); have h41_21 := hno41 2 1 (by decide)
  have hcases : (#(sp 1) = 0 ∧ #(sp 2) = 0) ∨ (#(sp 0) = 0 ∧ #(sp 2) = 0) ∨
      (#(sp 0) = 0 ∧ #(sp 1) = 0) := by omega
  have hmem_zero : ∀ p : Fin 3, #(sp p) = 0 → ∀ v : Fin 3 × Fin n, f v = i → v.1 ≠ p :=
    fun p hp0 v hfv hvp ↦ by
      have hmem : v ∈ sp p := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv, hvp⟩
      rw [Finset.card_eq_zero.mp hp0] at hmem; exact Finset.notMem_empty v hmem
  rcases hcases with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
  · refine ⟨0, fun v hfv ↦ ?_⟩
    have := hmem_zero 1 h1 v hfv; have := hmem_zero 2 h2 v hfv; omega
  · refine ⟨1, fun v hfv ↦ ?_⟩
    have := hmem_zero 0 h0 v hfv; have := hmem_zero 2 h2 v hfv; omega
  · refine ⟨2, fun v hfv ↦ ?_⟩
    have := hmem_zero 0 h0 v hfv; have := hmem_zero 1 h1 v hfv; omega

/-- If `1 ≤ t`, `5 * t ≤ 3 * n`, and `completeEquipartiteGraph 3 n` is equitably
`(t, 3)`-tree-colorable, then there exist per-part color-class counts `a b : Fin 3 → ℕ` of
sizes `⌊3n / t⌋` and `⌊3n / t⌋ + 1` summing to `n` vertices inside each part and to
`t - 3 * n % t` and `3 * n % t` color classes overall. -/
theorem exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le {n t : ℕ}
    (ht : 1 ≤ t) (h5 : 5 * t ≤ 3 * n)
    (hcol : (completeEquipartiteGraph 3 n).EquitablyTreeColorable t 3) :
    ∃ a b : Fin 3 → ℕ,
      (∀ p : Fin 3, (3 * n / t) * a p + (3 * n / t + 1) * b p = n) ∧
      a 0 + a 1 + a 2 = t - 3 * n % t ∧
      b 0 + b 1 + b 2 = 3 * n % t := by
  obtain ⟨f, heq, htree⟩ := hcol
  set q := 3 * n / t
  have hcardV : Fintype.card (Fin 3 × Fin n) = 3 * n := by simp
  have hcardC : Fintype.card (Fin t) = t := Fintype.card_fin t
  have hq5 : 5 ≤ q := (Nat.le_div_iff_mul_le ht).mpr (by linarith)
  have hfib5 : ∀ i : Fin t, 5 ≤ #{v : Fin 3 × Fin n | f v = i} := fun i ↦ by
    have hle := Function.card_div_le_card_filter_of_isEquitableMap heq i
    rw [hcardV, hcardC] at hle; exact hq5.trans hle
  choose π hπ using fun i : Fin t ↦
    exists_part_of_isTreeColoring_three_of_five_le_card htree (hfib5 i)
  have hv_part : ∀ v : Fin 3 × Fin n, v.1 = π (f v) := fun v ↦ hπ (f v) v rfl
  obtain ⟨hS₁_card, hS₀_card⟩ :=
    (Function.isEquitableMap_iff_card_filter_quot_rem (f := f) (by rw [hcardC]; omega)).mp heq
  rw [hcardV, hcardC] at hS₁_card hS₀_card
  let S₀ : Finset (Fin t) := Finset.univ.filter fun i ↦ #{v : Fin 3 × Fin n | f v = i} = q
  let S₁ : Finset (Fin t) := Finset.univ.filter fun i ↦ #{v : Fin 3 × Fin n | f v = i} = q + 1
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext i; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have hor := Function.card_filter_eq_or_eq_add_one_of_isEquitableMap heq i
    rwa [hcardV, hcardC] at hor
  let a : Fin 3 → ℕ := fun p ↦ #{i : Fin t | (#{v : Fin 3 × Fin n | f v = i} = q) ∧ π i = p}
  let b : Fin 3 → ℕ := fun p ↦ #{i : Fin t | (#{v : Fin 3 × Fin n | f v = i} = q + 1) ∧ π i = p}
  refine ⟨a, b, fun p ↦ ?_,
    (card_part_split_three (fun i : Fin t ↦ #{v : Fin 3 × Fin n | f v = i} = q) π).trans hS₀_card,
    (card_part_split_three (fun i : Fin t ↦ #{v : Fin 3 × Fin n | f v = i} = q + 1) π).trans
      hS₁_card⟩
  let Cp : Finset (Fin t) := Finset.univ.filter fun i ↦ π i = p
  let A_p : Finset (Fin t) :=
    Finset.univ.filter fun i ↦ (#{v : Fin 3 × Fin n | f v = i} = q) ∧ π i = p
  let B_p : Finset (Fin t) :=
    Finset.univ.filter fun i ↦ (#{v : Fin 3 × Fin n | f v = i} = q + 1) ∧ π i = p
  have hCp : Cp = A_p ∪ B_p := by
    ext i; have hi : i ∈ S₀ ∪ S₁ := hunion ▸ Finset.mem_univ i
    simp only [Cp, A_p, B_p, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    tauto
  have hCp_disj : Disjoint A_p B_p := Finset.disjoint_filter.mpr fun _ _ h₀ h₁ ↦ by omega
  have hvp_eq : Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = p) =
      Cp.biUnion (fun i ↦ Finset.univ.filter fun v : Fin 3 × Fin n ↦ f v = i) := by
    ext v; simp [Cp, hv_part v]
  have hvp_card : #{v : Fin 3 × Fin n | v.1 = p} = n := by
    have heq_prod : Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = p) =
        ({p} : Finset _) ×ˢ Finset.univ := by ext ⟨p', x⟩; simp [eq_comm]
    rw [heq_prod, Finset.card_product]; simp
  have hfib_disj : (Cp : Set (Fin t)).PairwiseDisjoint
      (fun i ↦ Finset.univ.filter fun v : Fin 3 × Fin n ↦ f v = i) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hsumA : ∑ i ∈ A_p, #{v : Fin 3 × Fin n | f v = i} = q * a p := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2.1, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hsumB : ∑ i ∈ B_p, #{v : Fin 3 × Fin n | f v = i} = (q + 1) * b p := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2.1, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hbi := congrArg Finset.card hvp_eq
  rw [hvp_card, Finset.card_biUnion hfib_disj, hCp, Finset.sum_union hCp_disj, hsumA, hsumB] at hbi
  exact hbi.symm

/-- Modular obstruction for a single color class of size `4`: when `1 ≤ t`, `5 * t = 3 * n + 1`,
and `2 ≤ n % 5`, `completeEquipartiteGraph 3 n` admits no equitable `(t, 3)`-tree-coloring. -/
theorem not_equitablyTreeColorable_three_of_single_four_class {n t : ℕ}
    (ht : 1 ≤ t) (heq : 5 * t = 3 * n + 1) (hmod : 2 ≤ n % 5) :
    ¬ (completeEquipartiteGraph 3 n).EquitablyTreeColorable t 3 := by
  rintro ⟨f, hf_eq, htree⟩
  have hdiv : 3 * n / t = 4 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hrem : 3 * n % t = t - 1 := by
    have := Nat.div_add_mod (3 * n) t; rw [hdiv] at this; omega
  have hcardV : Fintype.card (Fin 3 × Fin n) = 3 * n := by simp
  have hcardC : Fintype.card (Fin t) = t := Fintype.card_fin t
  obtain ⟨_, hS₀_card⟩ :=
    (Function.isEquitableMap_iff_card_filter_quot_rem (f := f) (by rw [hcardC]; omega)).mp hf_eq
  rw [hcardV, hcardC, hdiv, hrem, show t - (t - 1) = 1 from by omega] at hS₀_card
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hS₀_card
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin t ↦ #{v : Fin 3 × Fin n | f v = i} = 4) :=
    hi₀_eq ▸ Finset.mem_singleton_self i₀
  have hi₀_card : #{v : Fin 3 × Fin n | f v = i₀} = 4 := (Finset.mem_filter.mp hi₀_mem).2
  have hother5 : ∀ i ∈ Finset.univ.erase i₀, #{v : Fin 3 × Fin n | f v = i} = 5 := by
    intro i hi
    have hor := Function.card_filter_eq_or_eq_add_one_of_isEquitableMap hf_eq i
    rw [hcardV, hcardC, hdiv] at hor
    exact hor.resolve_left fun h4 ↦ (Finset.mem_erase.mp hi).1
      (Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h4⟩))
  have hpart_ge2 : ∀ p : Fin 3, 2 ≤ #{v : Fin 3 × Fin n | f v = i₀ ∧ v.1 = p} := by
    intro p
    have hdvd_other : ∀ i ∈ Finset.univ.erase i₀,
        5 ∣ #{v : Fin 3 × Fin n | f v = i ∧ v.1 = p} := by
      intro i hi
      obtain ⟨q, hq⟩ := exists_part_of_isTreeColoring_three_of_five_le_card htree
        (by rw [hother5 i hi])
      by_cases hqp : q = p
      · subst hqp
        have hsame : Finset.univ.filter (fun v : Fin 3 × Fin n ↦ f v = i ∧ v.1 = q) =
            Finset.univ.filter (fun v : Fin 3 × Fin n ↦ f v = i) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.left, fun hfv ↦ ⟨hfv, hq v hfv⟩⟩
        rw [hsame, hother5 i hi]
      · have hemp : Finset.univ.filter (fun v : Fin 3 × Fin n ↦ f v = i ∧ v.1 = p) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          exact fun hfv hvp ↦ hqp ((hq v hfv).symm.trans hvp)
        rw [hemp, Finset.card_empty]; exact dvd_zero 5
    have hpart_tot : ∑ i : Fin t, #{v : Fin 3 × Fin n | f v = i ∧ v.1 = p} = n := by
      have hbi : Finset.univ.biUnion
          (fun i : Fin t ↦ Finset.univ.filter fun v : Fin 3 × Fin n ↦ f v = i ∧ v.1 = p) =
          ({p} : Finset _) ×ˢ Finset.univ := by ext ⟨p', x⟩; simp [eq_comm]
      have hdisj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
          (fun i : Fin t ↦ Finset.univ.filter fun v : Fin 3 × Fin n ↦ f v = i ∧ v.1 = p) :=
        fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
      have hc := congrArg Finset.card hbi
      rwa [Finset.card_biUnion hdisj, Finset.card_product, Finset.card_singleton, Finset.card_univ,
        Fintype.card_fin, one_mul] at hc
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hpart_tot
    obtain ⟨m, hm⟩ := Finset.dvd_sum hdvd_other
    rw [hm] at hpart_tot; omega
  have hsum4 : #{v : Fin 3 × Fin n | f v = i₀ ∧ v.1 = 0} +
      #{v : Fin 3 × Fin n | f v = i₀ ∧ v.1 = 1} +
      #{v : Fin 3 × Fin n | f v = i₀ ∧ v.1 = 2} = 4 :=
    (card_part_split_three (fun v : Fin 3 × Fin n ↦ f v = i₀) Prod.fst).trans hi₀_card
  have := hpart_ge2 0; have := hpart_ge2 1; have := hpart_ge2 2; omega

/-! ### 4. Introductory Identities and General Equipartite Multiples -/

/-- For every `m : ℕ`, the balanced odd complete bipartite graph
`completeEquipartiteGraph 2 (2 * m + 1)` ($K_{2m+1, 2m+1}$) has equitable chromatic number `2`. -/
theorem equitableChromaticNumber_bipartite_odd (m : ℕ) :
    (completeEquipartiteGraph 2 (2 * m + 1)).equitableChromaticNumber = 2 :=
  equitableChromaticNumber_completeEquipartiteGraph_two_odd m

/-- For every `m : ℕ`, `completeEquipartiteGraph 2 (2 * m + 1)` ($K_{2m+1, 2m+1}$) admits no
proper equitable `(2 * m + 1)`-coloring. -/
theorem not_equitablyColorable_bipartite_odd (m : ℕ) :
    ¬ (completeEquipartiteGraph 2 (2 * m + 1)).EquitablyColorable (2 * m + 1) :=
  not_equitablyColorable_completeEquipartiteGraph_two_odd m

/-- For every `1 ≤ m`, `completeEquipartiteGraph 2 (2 * m + 1)` ($K_{2m+1, 2m+1}$) strictly
separates its equitable chromatic number from its equitable chromatic threshold. -/
theorem equitableChromaticNumber_lt_threshold_bipartite_odd {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 2 (2 * m + 1)).equitableChromaticNumber <
      (completeEquipartiteGraph 2 (2 * m + 1)).equitableChromaticThreshold :=
  equitableChromaticNumber_lt_threshold_completeEquipartiteGraph_two_odd hm

/-- At degree bound `k = 0`, the equitable vertex `0`-arboricity of any finite simple graph `G`
equals its equitable chromatic number $\chi^=(G)$. -/
theorem equitableVertexArboricity_zero_eq_equitableChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) : (G.equitableVertexArboricity 0 : ℕ∞) = G.equitableChromaticNumber :=
  G.coe_equitableVertexArboricity_zero

/-- At degree bound `k = 0`, the strong equitable vertex `0`-arboricity of any finite simple graph
`G` equals its equitable chromatic threshold $\chi^\equiv(G)$. -/
theorem strongEquitableVertexArboricity_zero_eq_equitableChromaticThreshold {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.strongEquitableVertexArboricity 0 = G.equitableChromaticThreshold :=
  G.strongEquitableVertexArboricity_zero

/-- For all `ℓ n t k h : ℕ` with `1 ≤ h` and `t = ℓ * h`, the complete `ℓ`-partite equipartite
graph `completeEquipartiteGraph ℓ n` admits an equitable `(t, k)`-tree-coloring. -/
theorem equitablyTreeColorable_completeEquipartiteGraph_of_eq_mul (ℓ n t k h : ℕ)
    (hh : 1 ≤ h) (ht : t = ℓ * h) :
    (completeEquipartiteGraph ℓ n).EquitablyTreeColorable t k :=
  ht ▸ equitablyTreeColorable_completeEquipartiteGraph_mul ℓ n k hh

/-! ### 5. General Upper Bound $\mathrm{va}_3^\equiv(K_{n,n,n}) \le 3 \lfloor(n+1)/4\rfloor$ and
$n \equiv 3 \pmod{4}$ -/

private lemma equitablyTreeColorable_three_of_star_blocks
    {n q c₀ c₁ s a₀ a₁ a₂ b₀ b₁ b₂ e₀ e₁ e₂ : ℕ}
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hc : c₀ + c₁ = q)
    (hA : a₀ + a₁ + a₂ = c₀) (hB : b₀ + b₁ + b₂ = c₁) (hE : e₀ + e₁ + e₂ = q)
    (h₀ : (s - 1) * a₀ + s * b₀ + e₀ = n) (h₁ : (s - 1) * a₁ + s * b₁ + e₁ = n)
    (h₂ : (s - 1) * a₂ + s * b₂ + e₂ = n) :
    (completeEquipartiteGraph 3 n).EquitablyTreeColorable q 3 := by
  let Ψ₀ := threePartBlockEquiv (sA := s - 1) (sB := s) (n := n) hA hB hE h₀ h₁ h₂
  let W := ((Fin c₀ × Fin (s - 1)) ⊕ (Fin c₁ × Fin s)) ⊕ (Fin c₀ ⊕ Fin c₁)
  let ψ : Fin c₀ ⊕ Fin c₁ ≃ Fin q := finSumFinEquiv.trans (finCongr hc)
  let Ψ : W ≃ Fin 3 × Fin n := (Equiv.sumCongr (Equiv.refl _) ψ).trans Ψ₀
  let g : W → Fin c₀ ⊕ Fin c₁ := fun w ↦ match w with
    | Sum.inl (Sum.inl (i, _)) => Sum.inl i
    | Sum.inl (Sum.inr (j, _)) => Sum.inr j
    | Sum.inr x => x
  refine ⟨ψ ∘ g ∘ Ψ.symm, isEquitableTreeColoring_of_equiv (s := s) Ψ ψ ?_ ?_⟩
  · rintro (i | j)
    · left
      have hbij : {w : W // g w = Sum.inl i} ≃ Fin (s - 1) ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | Sum.inl (Sum.inl (_, r)), _ => Sum.inl r | Sum.inr (Sum.inl _), _ => Sum.inr ()
          invFun := fun x ↦ match x with
            | Sum.inl r => ⟨Sum.inl (Sum.inl (i, r)), rfl⟩
            | Sum.inr () => ⟨Sum.inr (Sum.inl i), rfl⟩
          left_inv := by rintro ⟨(⟨_, _⟩ | ⟨_, _⟩) | (_ | _), hw⟩ <;> cases hw <;> rfl
          right_inv := by rintro (_ | ⟨⟩) <;> rfl }
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr (Equiv.subtypeEquivRight (by simp) |>.trans hbij)).trans
        (by simp; omega)
    · right
      have hbij : {w : W // g w = Sum.inr j} ≃ Fin s ⊕ Unit :=
        { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | Sum.inl (Sum.inr (_, r)), _ => Sum.inl r | Sum.inr (Sum.inr _), _ => Sum.inr ()
          invFun := fun x ↦ match x with
            | Sum.inl r => ⟨Sum.inl (Sum.inr (j, r)), rfl⟩
            | Sum.inr () => ⟨Sum.inr (Sum.inr j), rfl⟩
          left_inv := by rintro ⟨(⟨_, _⟩ | ⟨_, _⟩) | (_ | _), hw⟩ <;> cases hw <;> rfl
          right_inv := by rintro (_ | ⟨⟩) <;> rfl }
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr (Equiv.subtypeEquivRight (by simp) |>.trans hbij)).trans (by simp)
  · rintro (i | j)
    · refine ⟨((sigmaFinThreeEquiv hA).symm i).1,
        star_cond_of_maj_and_min Ψ (by omega) (fun r : Fin (s - 1) ↦ Sum.inl (Sum.inl (i, r)))
          (Sum.inr (Sum.inl i)) (fun _ ↦ rfl) ?_⟩
      rintro ((⟨_, r⟩ | ⟨_, _⟩) | (_ | _)) hgw <;> cases hgw
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr rfl
    · refine ⟨((sigmaFinThreeEquiv hB).symm j).1,
        star_cond_of_maj_and_min Ψ hs3 (fun r : Fin s ↦ Sum.inl (Sum.inr (j, r)))
          (Sum.inr (Sum.inr j)) (fun _ ↦ rfl) ?_⟩
      rintro ((⟨_, _⟩ | ⟨_, r⟩) | (_ | _)) hgw <;> cases hgw
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr rfl

private lemma equitablyTreeColorable_three_of_lt_four_mul {n q : ℕ} (hn : 3 ≤ n)
    (hq_pos : 1 ≤ q) (hq_lt : q < 3 * n) (h4 : 3 * n < 4 * q) :
    (completeEquipartiteGraph 3 n).EquitablyTreeColorable q 3 := by
  set s := 3 * n / q; set r := 3 * n % q
  have hdiv : q * s + r = 3 * n := Nat.div_add_mod (3 * n) q
  have hr_lt : r < q := Nat.mod_lt (3 * n) hq_pos
  have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
  have hs3 : s ≤ 3 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq_pos).mpr (by omega))
  set c₀ := q - r
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with hs_eq | hs_eq | hs_eq
  · rw [hs_eq, mul_one] at hdiv
    set b₀ := min r n; set b₁ := min (r - b₀) n; set b₂ := r - b₀ - b₁
    exact equitablyTreeColorable_three_of_star_blocks (n := n) (q := q) (c₀ := c₀) (c₁ := r)
      (s := 1) le_rfl (by omega) (by omega) (a₀ := c₀) (a₁ := 0) (a₂ := 0) (by omega)
      (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) (by omega)
      (e₀ := n - b₀) (e₁ := n - b₁) (e₂ := n - b₂) (by omega) (by omega) (by omega) (by omega)
  · rw [hs_eq] at hdiv
    have hr_fit : r ≤ 3 * (n / 2) := by omega
    set b₀ := min r (n / 2); set b₁ := min (r - b₀) (n / 2); set b₂ := r - b₀ - b₁
    set rem₀ := n - 2 * b₀; set rem₁ := n - 2 * b₁; set rem₂ := n - 2 * b₂
    set a₀ := min c₀ rem₀; set a₁ := min (c₀ - a₀) rem₁; set a₂ := c₀ - a₀ - a₁
    exact equitablyTreeColorable_three_of_star_blocks (n := n) (q := q) (c₀ := c₀) (c₁ := r)
      (s := 2) (by omega) (by omega) (by omega) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (by omega)
      (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) (by omega)
      (e₀ := rem₀ - a₀) (e₁ := rem₁ - a₁) (e₂ := rem₂ - a₂) (by omega)
      (by omega) (by omega) (by omega)
  · rw [hs_eq] at hdiv
    set u := n - q; set rem := n - 3 * u
    have hr_eq : r = 3 * u := by omega
    have hc₀_fit : c₀ ≤ 3 * (rem / 2) := by omega
    set a₀ := min c₀ (rem / 2); set a₁ := min (c₀ - a₀) (rem / 2); set a₂ := c₀ - a₀ - a₁
    exact equitablyTreeColorable_three_of_star_blocks (n := n) (q := q) (c₀ := c₀) (c₁ := r)
      (s := 3) (by omega) le_rfl (by omega) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (by omega)
      (b₀ := u) (b₁ := u) (b₂ := u) (by omega)
      (e₀ := rem - 2 * a₀) (e₁ := rem - 2 * a₁) (e₂ := rem - 2 * a₂) (by omega)
      (by omega) (by omega) (by omega)

/-- For every `n ≥ 3`, the complete tripartite graph `completeEquipartiteGraph 3 n` ($K_{n, n, n}$)
satisfies `(completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * ((n + 1) / 4)`. -/
theorem strongEquitableVertexArboricity_three_le_three_mul_div (n : ℕ) (hn : 3 ≤ n) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * ((n + 1) / 4) := by
  refine (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul_iff
    (by omega : 1 ≤ (n + 1) / 4)).mpr fun q hq_gt hq_lt _ ↦ ?_
  by_cases h4 : 3 * n < 4 * q
  · exact equitablyTreeColorable_three_of_lt_four_mul hn (by omega) hq_lt h4
  · set m := (n - 6) / 4
    have hn_eq : n = 4 * m + 6 := by omega
    have hq_eq : q = 3 * m + 4 := by omega
    rw [hn_eq, hq_eq]
    have hdiv₀ : m + 2 ≤ (4 * m + 6 - 5 * 0) / 3 := by omega
    have hdiv₁ : m ≤ (4 * m + 6 - 5 * 1) / 3 := by omega
    exact equitablyTreeColorable_three_of_four_and_five
      (n := 4 * m + 6) (t := 3 * m + 4) (c₄ := 3 * m + 2) (c₅ := 2)
      (l₀ := 0) (l₁ := 1) (l₂ := 1)
      (by omega) (by omega) rfl (by omega) (by omega) (by omega) (by omega)

/-- For every `n : ℕ` satisfying `n % 4 = 3`,
`(completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * ((n + 1) / 4)`. -/
theorem strongEquitableVertexArboricity_three_le_of_mod_four_eq_three (n : ℕ) (hn : n % 4 = 3) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * ((n + 1) / 4) :=
  strongEquitableVertexArboricity_three_le_three_mul_div n (by omega)

/-- Exact evaluation on $K_{3, 3, 3}$:
`(completeEquipartiteGraph 3 3).strongEquitableVertexArboricity 3 = 3`. -/
theorem strongEquitableVertexArboricity_three_three :
    (completeEquipartiteGraph 3 3).strongEquitableVertexArboricity 3 = 3 := by
  refine le_antisymm ?_
    (lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable fun ⟨f, heq, htree⟩ ↦ ?_)
  · simpa using strongEquitableVertexArboricity_three_le_of_mod_four_eq_three 3 rfl
  · obtain ⟨h5_card, _⟩ :=
      (Function.isEquitableMap_iff_card_filter_quot_rem (f := f) (by decide)).mp heq
    have hpos : 0 < #{i : Fin 2 | #{v : Fin 3 × Fin 3 | f v = i} = 5} := by
      simpa using h5_card.symm.le
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨p, hp⟩ := exists_part_of_isTreeColoring_three_of_five_le_card htree
      (by rw [(Finset.mem_filter.mp hi).2])
    have hsub : Finset.univ.filter (fun v : Fin 3 × Fin 3 ↦ f v = i) ⊆
        ({p} : Finset _) ×ˢ Finset.univ :=
      fun v hv ↦ Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr
        (hp v (Finset.mem_filter.mp hv).2), Finset.mem_univ v.2⟩
    have hle := Finset.card_le_card hsub
    rw [(Finset.mem_filter.mp hi).2, Finset.card_product, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin] at hle
    omega

end Papers.arxiv_1506_03530
