module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan and Hayk H. Tepanyan,
"Interval edge-colorings of composition of graphs",
arXiv:1508.00158v1, https://arxiv.org/abs/1508.00158v1.
Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteBipartite
import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteEven

/-!
# Interval Edge-Colorings of Composition (Lexicographic Product) of Graphs

Formalization of Sections 2 and 3 of Petrosyan and Tepanyan, *"Interval edge-colorings of
composition of graphs"* (`arXiv:1508.00158v1`): spectral-edge examples, the core
lexicographic-product interval edge-coloring construction, the main theorem (Theorem 5) on interval
colorability and extremal palette spans of `G.lexProd H` when `H` admits an interval edge coloring
with continuous upper spectral edge, and its corollaries when `H` is regular (Corollary 6) or
edgeless (Corollary 7).

## Main declarations

- `Papers.arxiv_1508_00158.exists_isNormalizedIntervalEdgeColoring_lexProd`: given a `1`-normalized
  interval `tG`-coloring of `G` (`0 < tG`) and a `1`-normalized interval `tH`-coloring of `H`
  (allowing `tH = 0`) whose global upper spectral edge is continuous, `G.lexProd H` admits a
  `1`-normalized interval `(tG * Fintype.card W + tH)`-coloring.
- `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_isNormalized`: Theorem 5 for a
  `1`-normalized interval `tH`-coloring `αH` (`0 < tH`) with continuous upper spectral edge, giving
  `(G.lexProd H).IsIntervalColorable`,
  `(G.lexProd H).minIntervalColors ≤ G.minIntervalColors * |W| + L.seqMax`, and
  `G.maxIntervalColors * |W| + L.seqMax ≤ (G.lexProd H).maxIntervalColors`.
- `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_no_isolated`: shift-invariant
  formulation of Theorem 5 for arbitrary interval `tH`-colorings `αH` (`0 < tH`) on graphs `H`
  without isolated vertices, with span bounds `G.minIntervalColors * |W| + tH` and
  `G.maxIntervalColors * |W| + tH`.
- `Papers.arxiv_1508_00158.not_bounds_seqMax_of_shifted_palette`: concrete counterexamples on
  `G = H = completeGraph (Fin 2)` (`G[H] = K₄`, `w(K₄) = 3`, `W(K₄) = 4`) showing that the literal
  unnormalized `L.seqMax` bounds fail when `αH` uses a shifted palette (`{5}` or `{0}`).
- `Papers.arxiv_1508_00158.lexProd_regular_intervalColorable_and_bounds`: Corollary 6 for
  interval-colorable `r`-regular second factors `H`.
- `Papers.arxiv_1508_00158.lexProd_compl_completeGraph_intervalColorable_and_bounds`: Corollary 7
  for edgeless second factors `(completeGraph W)ᶜ` (`\overline{K_n}`).
- `Papers.arxiv_1508_00158.figOneGraph`, `Papers.arxiv_1508_00158.figOneColoring`,
  `Papers.arxiv_1508_00158.lowerSpectralEdge_figOneColoring`,
  `Papers.arxiv_1508_00158.upperSpectralEdge_figOneColoring`,
  `Papers.arxiv_1508_00158.exists_figTwoColoring_completeBipartiteGraph_fin_five`,
  `Papers.arxiv_1508_00158.exists_isNormalizedIntervalEdgeColoring_pathThree_lexProd_figOne`:
  concrete realizations of Figures 1, 2, and 3 (`LSE = [1, 1, 2, 2, 4]`, `USE = [2, 2, 3, 4, 4]`,
  `K_{5,5}`, and `P₃[H]` with `14` colors).

## Source correspondence

Corresponds to `Article.tex` (`arXiv:1508.00158v1`), Sections 2 and 3:
- Figure 1 (`Article.tex:319–334`): `Papers.arxiv_1508_00158.figOneGraph`,
  `Papers.arxiv_1508_00158.figOneColoring`,
  `Papers.arxiv_1508_00158.lowerSpectralEdge_figOneColoring`,
  `Papers.arxiv_1508_00158.upperSpectralEdge_figOneColoring`,
  `Papers.arxiv_1508_00158.not_isContinuousSeq_lowerSpectralEdge_figOneColoring`,
  `Papers.arxiv_1508_00158.isContinuousSeq_upperSpectralEdge_figOneColoring`.
- Figure 2 (`Article.tex:345–352`):
  `Papers.arxiv_1508_00158.exists_figTwoColoring_completeBipartiteGraph_fin_five`.
- Theorem 5 (`Article.tex:450–551`):
  `Papers.arxiv_1508_00158.exists_isNormalizedIntervalEdgeColoring_lexProd`,
  `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_isNormalized`,
  `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_no_isolated`.
- Corollary 6 (`Article.tex:553–571`):
  `Papers.arxiv_1508_00158.lexProd_regular_intervalColorable_and_bounds`.
- Corollary 7 (`Article.tex:573–586`):
  `Papers.arxiv_1508_00158.lexProd_compl_completeGraph_intervalColorable_and_bounds`.
- Figure 3 (`Article.tex:588–598`):
  `Papers.arxiv_1508_00158.exists_isNormalizedIntervalEdgeColoring_pathThree_lexProd_figOne`.

## Formalization notes

In Theorem 5 (`Article.tex:450–459`), an interval `t`-coloring is defined at `Article.tex:252–256`
on an arbitrary consecutive integer palette `{c₁, …, c₁ + t - 1}`, whereas the proof
(`Article.tex:494–548`) implicitly normalizes `αH` to `{1, …, tH}` (`c₁ = 1`), under which
`\overline{L} = tH`. For shifted palettes (`c₁ ≠ 1`), `\overline{L} = c₁ + tH - 1` varies with `c₁`
while `w(G[H])` and `W(G[H])` are shift-invariant (`not_bounds_seqMax_of_shifted_palette`). Both
sharp formulations are proved: `lexProd_intervalColorable_and_bounds_of_isNormalized` (with
`\overline{L}` under `1`-normalization) and `lexProd_intervalColorable_and_bounds_of_no_isolated`
(with span `tH` for arbitrary interval colorings when `H` has no isolated vertices).
-/

public section

namespace Papers.arxiv_1508_00158

open SimpleGraph

/-! ### Auxiliary multiset bijection and lexicographic degree lemmas -/

section Helpers

private lemma exists_subtype_equiv_of_multiset_map_eq {α β γ : Type*}
    {f : α → γ} {g : β → γ} :
    ∀ (s : Finset α) (t : Finset β), s.val.map f = t.val.map g →
      ∃ e : {x // x ∈ s} ≃ {y // y ∈ t}, ∀ x, f x.1 = g (e x).1 := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro t ht
    have hcard : t.card = 0 := by
      have hc := congrArg Multiset.card ht
      simpa using hc.symm
    have ht_empty : t = ∅ := Finset.card_eq_zero.mp hcard
    subst ht_empty
    exact ⟨{ toFun := fun x ↦ False.elim (Finset.notMem_empty _ x.2)
             invFun := fun y ↦ False.elim (Finset.notMem_empty _ y.2)
             left_inv := fun x ↦ False.elim (Finset.notMem_empty _ x.2)
             right_inv := fun y ↦ False.elim (Finset.notMem_empty _ y.2) },
           fun x ↦ False.elim (Finset.notMem_empty _ x.2)⟩
  | @insert a s ha ih =>
    intro t ht
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at ht
    have hmem : f a ∈ t.val.map g := ht ▸ Multiset.mem_cons_self _ _
    obtain ⟨b, hb_mem, hgb⟩ := Multiset.mem_map.mp hmem
    have hb_ins : insert b (t.erase b) = t := Finset.insert_erase hb_mem
    have ht_split : t.val.map g = f a ::ₘ (t.erase b).val.map g := by
      conv_lhs => rw [← hb_ins, Finset.insert_val_of_notMem (Finset.notMem_erase b t)]
      rw [Multiset.map_cons, hgb]
    have hrest : s.val.map f = (t.erase b).val.map g :=
      Multiset.cons_inj_right (f a) |>.mp (ht.trans ht_split)
    obtain ⟨e₀, he₀⟩ := ih (t.erase b) hrest
    let eLeft : {x // x ∈ insert a s} ≃ Option {x // x ∈ s} :=
      { toFun := fun x ↦ if h : x.1 = a then none else some ⟨x.1,
          (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun o ↦ match o with
          | none => ⟨a, Finset.mem_insert_self a s⟩
          | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        left_inv := fun x ↦ by
          by_cases h : x.1 = a
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some x =>
            have hne : x.1 ≠ a := fun h ↦ ha (h ▸ x.2)
            simp [hne] }
    let eRight : Option {y // y ∈ t.erase b} ≃ {y // y ∈ t} :=
      { toFun := fun o ↦ match o with
          | none => ⟨b, hb_mem⟩
          | some y => ⟨y.1, Finset.mem_of_mem_erase y.2⟩
        invFun := fun y ↦ if h : y.1 = b then none else some ⟨y.1,
          Finset.mem_erase.mpr ⟨h, y.2⟩⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some y =>
            have hne : y.1 ≠ b := (Finset.mem_erase.mp y.2).1
            simp [hne]
        right_inv := fun y ↦ by
          by_cases h : y.1 = b
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp [h] }
    refine ⟨eLeft.trans ((Equiv.optionCongr e₀).trans eRight), fun x ↦ ?_⟩
    change f x.1 = g (eRight (Option.map e₀ (if h : x.1 = a then none else some ⟨x.1,
      (Finset.mem_insert.mp x.2).resolve_left h⟩))).1
    by_cases hx : x.1 = a
    · simp [hx, eRight, hgb]
    · simp only [hx, ↓reduceDIte, Option.map_some, eRight]
      exact he₀ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

private lemma exists_equiv_of_sort_univ_map_eq {W : Type*} [Fintype W] {f g : W → ℕ}
    (hsort : (Finset.univ.val.map f).sort (· ≤ ·) = (Finset.univ.val.map g).sort (· ≤ ·)) :
    ∃ σ : W ≃ W, ∀ w : W, f (σ w) = g w := by
  have hmset : Finset.univ.val.map f = Finset.univ.val.map g := by
    rw [← Multiset.sort_eq (Finset.univ.val.map f) (· ≤ ·), hsort, Multiset.sort_eq]
  obtain ⟨e, he⟩ := exists_subtype_equiv_of_multiset_map_eq Finset.univ Finset.univ hmset
  let uEquiv : W ≃ {w : W // w ∈ (Finset.univ : Finset W)} :=
    { toFun := fun w ↦ ⟨w, Finset.mem_univ w⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨(uEquiv.trans (e.symm.trans uEquiv.symm)), fun w ↦ ?_⟩
  simpa [uEquiv] using (he (e.symm ⟨w, Finset.mem_univ w⟩))

private lemma ncard_neighborSet_eq_degree {α : Type*} (K : SimpleGraph α) [K.LocallyFinite]
    (x : α) : (K.neighborSet x).ncard = K.degree x := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, K.card_neighborSet_eq_degree x]

private lemma degree_lexProd {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    [(G.lexProd H).LocallyFinite] (u : V) (w : W) :
    (G.lexProd H).degree (u, w) = G.degree u * Fintype.card W + H.degree w := by
  rw [← ncard_neighborSet_eq_degree (G.lexProd H) (u, w), G.neighborSet_lexProd H (u, w)]
  have hdisj : Disjoint (G.neighborSet u ×ˢ (Set.univ : Set W)) ({u} ×ˢ H.neighborSet w) := by
    rw [Set.disjoint_left]
    rintro ⟨u', w'⟩ ⟨hu', _⟩ ⟨hu_eq, _⟩
    rw [Set.mem_singleton_iff] at hu_eq
    exact G.loopless.irrefl u (hu_eq ▸ hu')
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_prod, Set.ncard_prod, ncard_neighborSet_eq_degree G u,
    ncard_neighborSet_eq_degree H w,
    Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton, one_mul]

private lemma degree_eq_zero_of_isIsolated {α : Type*} {K : SimpleGraph α} [K.LocallyFinite]
    {x : α} (hx : K.IsIsolated x) : K.degree x = 0 := by
  rw [← K.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  exact hx y ((K.mem_neighborFinset x y).mp hy)

private lemma eq_replicate_of_forall_eq {L : List ℕ} {c : ℕ} (h : ∀ x ∈ L, x = c) :
    L = List.replicate L.length c :=
  List.eq_replicate_iff.mpr ⟨rfl, h⟩

end Helpers

/-! ### Core lexicographic-product interval coloring construction -/

section CoreConstruction

private lemma exists_bridge_matrix {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} {tH : ℕ} {αH : H.EdgeLabeling ℕ}
    (hαH : H.IsNormalizedIntervalEdgeColoring tH αH)
    (hcont : (αH.upperSpectralEdge Finset.univ).IsContinuousSeq) :
    let n := Fintype.card W
    let L := αH.upperSpectralEdge Finset.univ
    L.seqMax = tH ∧
    ∃ gβ : W → W → ℕ,
      (∀ w₁ : W, Set.range (fun w₂ ↦ gβ w₁ w₂) =
        Set.Ico (αH.maxIncidentColor w₁ + 1) (αH.maxIncidentColor w₁ + 1 + n)) ∧
      (∀ w₂ : W, Set.range (fun w₁ ↦ gβ w₁ w₂) =
        Set.Ico (αH.maxIncidentColor w₂ + 1) (αH.maxIncidentColor w₂ + 1 + n)) ∧
      {c : ℕ | ∃ w₁ w₂ : W, gβ w₁ w₂ = c} = Set.Ico (L.seqMin + 1) (tH + 1 + n) := by
  classical
  intro n L
  have hn : 0 < n := Fintype.card_pos
  have hL_len : L.length = n := by simp [L, n]
  have hL_max : L.seqMax = tH := by
    rcases Nat.eq_zero_or_pos tH with rfl | htH
    · have hiso : ∀ w : W, H.IsIsolated w := fun w w' hw' ↦ by
        have hmem : αH ⟨s(w, w'), hw'⟩ ∈ Set.range αH := Set.mem_range_self _
        rw [hαH.range_eq_Icc] at hmem
        simp at hmem
      have hall : ∀ x ∈ L, x = 0 := by
        intro x hx
        obtain ⟨w, _, rfl⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp hx
        exact αH.maxIncidentColor_eq_zero_of_isIsolated (hiso w)
      exact hall L.seqMax (List.seqMax_mem hcont.ne_nil)
    · exact EdgeLabeling.seqMax_upperSpectralEdge_univ_eq htH hαH
  refine ⟨hL_max, ?_⟩
  let L' := L.seqShift 1
  have hL'_len : L'.length = n := by simp [L', hL_len]
  have hL'_cont : L'.IsContinuousSeq := hcont.seqShift 1
  have hL'_min : L'.seqMin = L.seqMin + 1 := List.seqMin_seqShift 1 hcont.ne_nil
  have hL'_max : L'.seqMax = tH + 1 := by
    rw [List.seqMax_seqShift 1 hcont.ne_nil, hL_max]
  obtain ⟨β, hβ, hlse_l, hlse_r⟩ :=
    exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq
      (U := W) (V := W) hL'_len.symm hL'_len.symm hL'_cont
  have hβ_range : Set.range β = Set.Ico (L.seqMin + 1) (tH + 1 + n) := by
    have hr := hβ.range_eq_Ico_of_lowerSpectralEdge_inl_eq hL'_cont.ne_nil hlse_l
    rwa [hL'_min, hL'_max, hL'_len] at hr
  have hmset_L' :
      (L' : Multiset ℕ) = Finset.univ.val.map (fun w : W ↦ αH.maxIncidentColor w + 1) := by
    dsimp only [L', L]
    rw [List.seqShift_def, ← Multiset.map_coe, EdgeLabeling.upperSpectralEdge_def,
      Multiset.sort_eq, Multiset.map_map]
    rfl
  have hsort_eq : ∀ (emb : W ↪ W ⊕ W),
      β.lowerSpectralEdge (Finset.univ.map emb) = L' →
      (Finset.univ.val.map (fun w : W ↦ β.minIncidentColor (emb w))).sort (· ≤ ·) =
        (Finset.univ.val.map (fun w : W ↦ αH.maxIncidentColor w + 1)).sort (· ≤ ·) := by
    intro emb heq
    have hm1 :
        Finset.univ.val.map (fun w : W ↦ β.minIncidentColor (emb w)) = (L' : Multiset ℕ) := by
      rw [← heq, EdgeLabeling.lowerSpectralEdge_def, Multiset.sort_eq, Finset.map_val,
        Multiset.map_map]
      rfl
    rw [hm1, hmset_L']
  obtain ⟨σ₁, hσ₁⟩ := exists_equiv_of_sort_univ_map_eq (hsort_eq Function.Embedding.inl hlse_l)
  obtain ⟨σ₂, hσ₂⟩ := exists_equiv_of_sort_univ_map_eq (hsort_eq Function.Embedding.inr hlse_r)
  let gβ : W → W → ℕ := fun w₁ w₂ ↦ β.get (Sum.inl (σ₁ w₁)) (Sum.inr (σ₂ w₂)) (by simp)
  have hdeg_inl : ∀ w : W, (completeBipartiteGraph W W).degree (Sum.inl w) = n := by
    intro w
    have heq : (completeBipartiteGraph W W).neighborFinset (Sum.inl w) =
        Finset.univ.map Function.Embedding.inr := by ext x; cases x <;> simp
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ]
  have hdeg_inr : ∀ w : W, (completeBipartiteGraph W W).degree (Sum.inr w) = n := by
    intro w
    have heq : (completeBipartiteGraph W W).neighborFinset (Sum.inr w) =
        Finset.univ.map Function.Embedding.inl := by ext x; cases x <;> simp
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ]
  refine ⟨gβ, fun w₁ ↦ ?_, fun w₂ ↦ ?_, ?_⟩
  · have hiso := not_isIsolated_completeBipartiteGraph_inl (V := W) (σ₁ w₁)
    have hsp : β.maxIncidentColor (Sum.inl (σ₁ w₁)) + 1 =
        β.minIncidentColor (Sum.inl (σ₁ w₁)) + n := by
      rw [hβ.maxIncidentColor_add_one_eq hiso, hdeg_inl]
    have hinc : Set.range (fun w₂ ↦ gβ w₁ w₂) = β.incidentColorSet (Sum.inl (σ₁ w₁)) := by
      ext c; simp only [Set.mem_range, EdgeLabeling.mem_incidentColorSet_iff, gβ]
      refine ⟨fun ⟨w₂, hw₂⟩ ↦ ⟨Sum.inr (σ₂ w₂), by simp, hw₂⟩, ?_⟩
      rintro ⟨x, hx, hget⟩; cases x with
      | inl _ => simp at hx
      | inr w' => exact ⟨σ₂.symm w', by simpa using hget⟩
    have hmin_w₁ : β.minIncidentColor (Sum.inl (σ₁ w₁)) = αH.maxIncidentColor w₁ + 1 := hσ₁ w₁
    rw [hinc, hβ.incidentColorSet_eq_Icc hiso, hmin_w₁]
    ext c; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  · have hiso := not_isIsolated_completeBipartiteGraph_inr (U := W) (σ₂ w₂)
    have hsp : β.maxIncidentColor (Sum.inr (σ₂ w₂)) + 1 =
        β.minIncidentColor (Sum.inr (σ₂ w₂)) + n := by
      rw [hβ.maxIncidentColor_add_one_eq hiso, hdeg_inr]
    have hinc : Set.range (fun w₁ ↦ gβ w₁ w₂) = β.incidentColorSet (Sum.inr (σ₂ w₂)) := by
      ext c; simp only [Set.mem_range, EdgeLabeling.mem_incidentColorSet_iff, gβ]
      refine ⟨fun ⟨w₁, hw₁⟩ ↦ ⟨Sum.inl (σ₁ w₁), by simp,
          by rw [EdgeLabeling.get_comm]; exact hw₁⟩, ?_⟩
      rintro ⟨x, hx, hget⟩; cases x with
      | inr _ => simp at hx
      | inl w' =>
        refine ⟨σ₁.symm w', ?_⟩
        simp only [Equiv.apply_symm_apply]
        rw [EdgeLabeling.get_comm]
        exact hget
    have hmin_w₂ : β.minIncidentColor (Sum.inr (σ₂ w₂)) = αH.maxIncidentColor w₂ + 1 := hσ₂ w₂
    rw [hinc, hβ.incidentColorSet_eq_Icc hiso, hmin_w₂]
    ext c; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  · rw [← hβ_range]
    ext c; simp only [Set.mem_ofPred_eq, gβ]
    constructor
    · rintro ⟨w₁, w₂, rfl⟩
      exact Set.mem_range_self
        (⟨s(Sum.inl (σ₁ w₁), Sum.inr (σ₂ w₂)), by simp⟩ : (completeBipartiteGraph W W).edgeSet)
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ x y =>
      cases x with
      | inl u' => cases y with
        | inl _ => simp at he
        | inr v' => exact ⟨σ₁.symm u', σ₂.symm v', by simp [EdgeLabeling.get_eq]⟩
      | inr v' => cases y with
        | inl u' =>
          refine ⟨σ₁.symm u', σ₂.symm v', ?_⟩
          simp only [Equiv.apply_symm_apply]
          rw [EdgeLabeling.get_comm, EdgeLabeling.get_eq]
        | inr _ => simp at he

private noncomputable def mkLexProdLabeling {V W : Type*} [Fintype W] {k : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (αG : G.EdgeLabeling ℕ) (αH : H.EdgeLabeling ℕ)
    (eV : V ≃ Fin k) (gβ : W → W → ℕ) : (G.lexProd H).EdgeLabeling ℕ := by
  classical
  refine EdgeLabeling.mk
    (fun p q hpq ↦
      if hu : p.1 = q.1 then
        have hw : H.Adj p.2 q.2 := (lexProd_adj.mp hpq).resolve_left (by simp [hu]) |>.2
        (max (αG.minIncidentColor p.1) 1 - 1) * Fintype.card W + αH.get p.2 q.2 hw
      else
        have hg : G.Adj p.1 q.1 := (lexProd_adj_of_ne_fst hu).mp hpq
        if (eV p.1).val < (eV q.1).val then
          (αG.get p.1 q.1 hg - 1) * Fintype.card W + gβ p.2 q.2
        else
          (αG.get p.1 q.1 hg - 1) * Fintype.card W + gβ q.2 p.2) ?_
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ hpq
  by_cases hu : u₁ = u₂
  · subst hu; simp only [↓reduceDIte]; rw [EdgeLabeling.get_comm]
  · have hu' : u₂ ≠ u₁ := Ne.symm hu
    simp only [hu, hu', ↓reduceDIte]
    have hne_fin : (eV u₁).val ≠ (eV u₂).val := fun h ↦ hu (eV.injective (Fin.ext h))
    have hcomm : αG.get u₂ u₁ ((lexProd_adj_of_ne_fst hu').mp hpq.symm) =
        αG.get u₁ u₂ ((lexProd_adj_of_ne_fst hu).mp hpq) := EdgeLabeling.get_comm _ _ _
    rw [hcomm]
    by_cases hlt : (eV u₁).val < (eV u₂).val
    · have hnot : ¬ (eV u₂).val < (eV u₁).val := by omega
      simp only [hlt, hnot, ↓reduceIte]
    · have hlt' : (eV u₂).val < (eV u₁).val := by omega
      simp only [hlt, hlt', ↓reduceIte]

private lemma mkLexProdLabeling_get_same {V W : Type*} [Fintype W] {k : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (αG : G.EdgeLabeling ℕ) (αH : H.EdgeLabeling ℕ) (eV : V ≃ Fin k) (gβ : W → W → ℕ)
    (u : V) {w₁ w₂ : W} (hadj : (G.lexProd H).Adj (u, w₁) (u, w₂)) :
    (mkLexProdLabeling αG αH eV gβ).get (u, w₁) (u, w₂) hadj =
      (max (αG.minIncidentColor u) 1 - 1) * Fintype.card W +
        αH.get w₁ w₂ (lexProd_adj_same_fst.mp hadj) := by
  classical
  change (if hu : u = u then _ else _) = _
  simp only [↓reduceDIte]

private lemma mkLexProdLabeling_get_ne {V W : Type*} [Fintype W] {k : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (αG : G.EdgeLabeling ℕ) (αH : H.EdgeLabeling ℕ) (eV : V ≃ Fin k) (gβ : W → W → ℕ)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (w₁ w₂ : W) (hadj : (G.lexProd H).Adj (u₁, w₁) (u₂, w₂)) :
    (mkLexProdLabeling αG αH eV gβ).get (u₁, w₁) (u₂, w₂) hadj =
      (αG.get u₁ u₂ ((lexProd_adj_of_ne_fst hne).mp hadj) - 1) * Fintype.card W +
        if (eV u₁).val < (eV u₂).val then gβ w₁ w₂ else gβ w₂ w₁ := by
  classical
  change (if hu : u₁ = u₂ then _ else _) = _
  simp only [hne, ↓reduceDIte]
  split_ifs <;> rfl

private lemma mkLexProdLabeling_cross_range {V W : Type*} [Fintype W] {k : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} {tG : ℕ}
    {αG : G.EdgeLabeling ℕ} (hαG : G.IsNormalizedIntervalEdgeColoring tG αG)
    (αH : H.EdgeLabeling ℕ) (eV : V ≃ Fin k) {gβ : W → W → ℕ}
    (hgβ_l : ∀ w₁ : W, Set.range (fun w₂ ↦ gβ w₁ w₂) =
      Set.Ico (αH.maxIncidentColor w₁ + 1) (αH.maxIncidentColor w₁ + 1 + Fintype.card W))
    (hgβ_r : ∀ w₂ : W, Set.range (fun w₁ ↦ gβ w₁ w₂) =
      Set.Ico (αH.maxIncidentColor w₂ + 1) (αH.maxIncidentColor w₂ + 1 + Fintype.card W))
    {u u' : V} (hu : G.Adj u u') (w : W) :
    Set.range (fun w' : W ↦ (mkLexProdLabeling αG αH eV gβ).get (u, w) (u', w') (Or.inl hu)) =
      Set.Ico ((αG.get u u' hu - 1) * Fintype.card W + αH.maxIncidentColor w + 1)
        (αG.get u u' hu * Fintype.card W + αH.maxIncidentColor w + 1) := by
  set n := Fintype.card W
  have hne : u ≠ u' := G.ne_of_adj hu
  have h1 : 1 ≤ αG.get u u' hu := hαG.one_le_apply ⟨s(u, u'), hu⟩
  have heq_fn : (fun w' : W ↦ (mkLexProdLabeling αG αH eV gβ).get (u, w) (u', w') (Or.inl hu)) =
      fun w' : W ↦ (αG.get u u' hu - 1) * n +
        if (eV u).val < (eV u').val then gβ w w' else gβ w' w := by
    ext w'; exact mkLexProdLabeling_get_ne αG αH eV gβ hne w w' (Or.inl hu)
  rw [heq_fn]
  have hbase : Set.range (fun w' : W ↦ if (eV u).val < (eV u').val then gβ w w' else gβ w' w) =
      Set.Ico (αH.maxIncidentColor w + 1) (αH.maxIncidentColor w + 1 + n) := by
    by_cases hlt : (eV u).val < (eV u').val
    · simpa [hlt] using hgβ_l w
    · simpa [hlt] using hgβ_r w
  ext d; simp only [Set.mem_range, Set.mem_Ico]
  have hmul : (αG.get u u' hu - 1) * n + n = αG.get u u' hu * n := by
    calc (αG.get u u' hu - 1) * n + n = (αG.get u u' hu - 1 + 1) * n := (add_one_mul _ n).symm
      _ = αG.get u u' hu * n := by rw [Nat.sub_add_cancel h1]
  constructor
  · rintro ⟨w', rfl⟩
    have hmem : (if (eV u).val < (eV u').val then gβ w w' else gβ w' w) ∈
        Set.Ico (αH.maxIncidentColor w + 1) (αH.maxIncidentColor w + 1 + n) :=
      hbase ▸ ⟨w', rfl⟩
    rw [Set.mem_Ico] at hmem; omega
  · rintro ⟨hd1, hd2⟩
    obtain ⟨w', hw'⟩ : d - (αG.get u u' hu - 1) * n ∈
        Set.range (fun w' : W ↦ if (eV u).val < (eV u').val then gβ w w' else gβ w' w) := by
      rw [hbase, Set.mem_Ico]; omega
    dsimp only at hw'
    exact ⟨w', by rw [hw']; omega⟩

private lemma mkLexProdLabeling_incidentColorSet {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    [(G.lexProd H).LocallyFinite] {tG tH : ℕ}
    {αG : G.EdgeLabeling ℕ} {αH : H.EdgeLabeling ℕ}
    (hαG : G.IsNormalizedIntervalEdgeColoring tG αG)
    (hαH : H.IsNormalizedIntervalEdgeColoring tH αH)
    (eV : V ≃ Fin (Fintype.card V)) {gβ : W → W → ℕ}
    (hgβ_l : ∀ w₁ : W, Set.range (fun w₂ ↦ gβ w₁ w₂) =
      Set.Ico (αH.maxIncidentColor w₁ + 1) (αH.maxIncidentColor w₁ + 1 + Fintype.card W))
    (hgβ_r : ∀ w₂ : W, Set.range (fun w₁ ↦ gβ w₁ w₂) =
      Set.Ico (αH.maxIncidentColor w₂ + 1) (αH.maxIncidentColor w₂ + 1 + Fintype.card W))
    (p : V × W) (hp_not_iso : ¬ (G.lexProd H).IsIsolated p) :
    ∃ a₀ : ℕ, (mkLexProdLabeling αG αH eV gβ).incidentColorSet p =
      Set.Ico a₀ (a₀ + (G.lexProd H).degree p) := by
  classical
  set n := Fintype.card W
  have hn : 0 < n := Fintype.card_pos
  let fiberMin : W → ℕ := fun w ↦
    if H.IsIsolated w then αH.maxIncidentColor w + 1 else αH.minIncidentColor w
  have hfiber_span : ∀ w : W, αH.maxIncidentColor w + 1 = fiberMin w + H.degree w := fun w ↦ by
    dsimp only [fiberMin]; split_ifs with hw
    · rw [degree_eq_zero_of_isIsolated hw, add_zero]
    · exact hαH.isIntervalEdgeColoring.maxIncidentColor_add_one_eq hw
  have hfiber_inc : ∀ (m : ℕ) (w : W), (fun c ↦ m * n + c) '' αH.incidentColorSet w =
      Set.Ico (m * n + fiberMin w) (m * n + αH.maxIncidentColor w + 1) := by
    intro m w
    by_cases hw : H.IsIsolated w
    · rw [(αH.incidentColorSet_eq_empty_iff w).mpr hw, Set.image_empty]
      have hfw : fiberMin w = αH.maxIncidentColor w + 1 := by simp [fiberMin, hw]
      rw [hfw]; ext d; simp only [Set.mem_empty_iff_false, Set.mem_Ico, false_iff, not_and]; omega
    · rw [hαH.isIntervalEdgeColoring.incidentColorSet_eq_Icc hw]
      have hfw : fiberMin w = αH.minIncidentColor w := by simp [fiberMin, hw]
      rw [hfw]; ext d; simp only [Set.mem_image, Set.mem_Icc, Set.mem_Ico]
      refine ⟨?_, fun ⟨hd1, hd2⟩ ↦ ⟨d - m * n, ⟨by omega, by omega⟩,
        show m * n + (d - m * n) = d by omega⟩⟩
      rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩; omega
  rcases p with ⟨u, w⟩
  by_cases hu : G.IsIsolated u
  · have hw : ¬ H.IsIsolated w := fun hw ↦ hp_not_iso (isIsolated_lexProd_iff.mpr ⟨hu, hw⟩)
    refine ⟨αH.minIncidentColor w, ?_⟩
    rw [degree_lexProd u w, degree_eq_zero_of_isIsolated hu, zero_mul, zero_add]
    have hset :
        (mkLexProdLabeling αG αH eV gβ).incidentColorSet (u, w) = αH.incidentColorSet w := by
      have hmin0 : αG.minIncidentColor u = 0 := αG.minIncidentColor_eq_zero_of_isIsolated hu
      ext d; simp only [EdgeLabeling.mem_incidentColorSet_iff]
      constructor
      · rintro ⟨⟨u', w'⟩, hadj, rfl⟩
        rcases lexProd_adj.mp hadj with hg | ⟨rfl : u = u', hh⟩
        · exact False.elim (hu u' hg)
        · refine ⟨w', hh, ?_⟩
          rw [mkLexProdLabeling_get_same, hmin0]; simp
      · rintro ⟨w', hh, rfl⟩
        have hadj : (G.lexProd H).Adj (u, w) (u, w') := lexProd_adj.mpr (Or.inr ⟨rfl, hh⟩)
        refine ⟨(u, w'), hadj, ?_⟩
        rw [mkLexProdLabeling_get_same, hmin0]; simp
    rw [hset, hαH.isIntervalEdgeColoring.incidentColorSet_eq_Icc hw]
    have hsp := hαH.isIntervalEdgeColoring.maxIncidentColor_add_one_eq hw
    ext d; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  · set au := αG.minIncidentColor u
    have hau1 : 1 ≤ au := hαG.one_le_minIncidentColor hu
    have hu_span : αG.maxIncidentColor u + 1 = au + G.degree u :=
      hαG.isIntervalEdgeColoring.maxIncidentColor_add_one_eq hu
    have hu_inc : αG.incidentColorSet u = Set.Ico au (au + G.degree u) := by
      rw [hαG.isIntervalEdgeColoring.incidentColorSet_eq_Icc hu]
      ext c; simp only [Set.mem_Icc, Set.mem_Ico]; omega
    refine ⟨(au - 1) * n + fiberMin w, ?_⟩
    rw [degree_lexProd u w]
    have hend : (au - 1) * n + fiberMin w + (G.degree u * n + H.degree w) =
        (au - 1 + G.degree u) * n + αH.maxIncidentColor w + 1 := by
      have := add_mul (au - 1) (G.degree u) n; have := hfiber_span w; omega
    rw [hend]; ext d; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Ico]
    constructor
    · rintro ⟨⟨u', w'⟩, hadj, rfl⟩
      by_cases heq_u : u = u'
      · subst heq_u
        have hh : H.Adj w w' := lexProd_adj_same_fst.mp hadj
        have hmem : (au - 1) * n + αH.get w w' hh ∈
            (fun c ↦ (au - 1) * n + c) '' αH.incidentColorSet w :=
          ⟨αH.get w w' hh, αH.mem_incidentColorSet_of_adj hh, rfl⟩
        rw [hfiber_inc (au - 1) w, Set.mem_Ico] at hmem
        have hval : (mkLexProdLabeling αG αH eV gβ).get (u, w) (u, w') hadj =
            (au - 1) * n + αH.get w w' hh := by
          rw [mkLexProdLabeling_get_same, max_eq_left hau1]
        have := Nat.mul_le_mul_right n (Nat.le_add_right (au - 1) (G.degree u))
        rw [hval]; omega
      · have hg : G.Adj u u' := (lexProd_adj_of_ne_fst heq_u).mp hadj
        have hc_mem : αG.get u u' hg ∈ Set.Ico au (au + G.degree u) :=
          hu_inc ▸ αG.mem_incidentColorSet_of_adj hg
        rw [Set.mem_Ico] at hc_mem
        have hd_mem : (mkLexProdLabeling αG αH eV gβ).get (u, w) (u', w') hadj ∈
            Set.Ico ((αG.get u u' hg - 1) * n + αH.maxIncidentColor w + 1)
              (αG.get u u' hg * n + αH.maxIncidentColor w + 1) :=
          mkLexProdLabeling_cross_range hαG αH eV hgβ_l hgβ_r hg w ▸ ⟨w', rfl⟩
        rw [Set.mem_Ico] at hd_mem
        have hlo : (au - 1) * n ≤ (αG.get u u' hg - 1) * n := Nat.mul_le_mul_right n (by omega)
        have hhi : αG.get u u' hg * n ≤ (au - 1 + G.degree u) * n :=
          Nat.mul_le_mul_right n (by omega)
        have := hfiber_span w; exact ⟨by omega, by omega⟩
    · rintro ⟨hd1, hd2⟩
      by_cases hd_fib : d < (au - 1) * n + αH.maxIncidentColor w + 1
      · obtain ⟨c, hc, rfl⟩ : d ∈ (fun c ↦ (au - 1) * n + c) '' αH.incidentColorSet w := by
          rw [hfiber_inc (au - 1) w, Set.mem_Ico]; exact ⟨hd1, hd_fib⟩
        obtain ⟨w', hh, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
        have hadj : (G.lexProd H).Adj (u, w) (u, w') := lexProd_adj.mpr (Or.inr ⟨rfl, hh⟩)
        refine ⟨(u, w'), hadj, ?_⟩
        rw [mkLexProdLabeling_get_same, max_eq_left hau1]
      · let off := d - ((au - 1) * n + αH.maxIncidentColor w + 1)
        have hoff_lt : off < G.degree u * n := by
          have := add_mul (au - 1) (G.degree u) n; dsimp only [off]; omega
        let k := off / n
        have hk_lt : k < G.degree u := (Nat.div_lt_iff_lt_mul hn).mpr hoff_lt
        have hdiv : n * k + off % n = off := Nat.div_add_mod off n
        have hmod : off % n < n := Nat.mod_lt off hn
        have hc_mem : au + k ∈ αG.incidentColorSet u := by
          rw [hu_inc]; exact ⟨Nat.le_add_right au k, Nat.add_lt_add_left hk_lt au⟩
        obtain ⟨u', hg, hc_eq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc_mem
        have hd_cross : d ∈ Set.range
            (fun w' : W ↦ (mkLexProdLabeling αG αH eV gβ).get (u, w) (u', w') (Or.inl hg)) := by
          rw [mkLexProdLabeling_cross_range hαG αH eV hgβ_l hgβ_r hg w, hc_eq]
          change d ∈ Set.Ico ((au + k - 1) * n + αH.maxIncidentColor w + 1)
            ((au + k) * n + αH.maxIncidentColor w + 1)
          rw [Set.mem_Ico]
          have h1 : (au + k - 1) * n = (au - 1) * n + n * k := by
            calc (au + k - 1) * n = (au - 1 + 1 + k - 1) * n := by rw [Nat.sub_add_cancel hau1]
              _ = (au - 1 + k + 1 - 1) * n := by rw [add_right_comm (au - 1) 1 k]
              _ = (au - 1 + k) * n := by rw [Nat.add_sub_cancel]
              _ = (au - 1) * n + n * k := by rw [add_mul, mul_comm k n]
          have h2 : (au + k) * n = (au - 1) * n + n * k + n := by
            calc (au + k) * n = (au - 1 + 1 + k) * n := by rw [Nat.sub_add_cancel hau1]
              _ = ((au - 1) + k + 1) * n := by ring
              _ = (au - 1) * n + n * k + n := by rw [add_one_mul, add_mul, mul_comm k n]
          have hoff_eq : (au - 1) * n + αH.maxIncidentColor w + 1 + off = d :=
            Nat.add_sub_of_le (not_lt.mp hd_fib)
          omega
        obtain ⟨w', hw'⟩ := hd_cross
        exact ⟨(u', w'), Or.inl hg, hw'⟩

private lemma mkLexProdLabeling_range {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {tG tH lmin : ℕ}
    {αG : G.EdgeLabeling ℕ} {αH : H.EdgeLabeling ℕ}
    (htG : 0 < tG) (hlmin : lmin ≤ tH)
    (hαG : G.IsNormalizedIntervalEdgeColoring tG αG)
    (hαH : H.IsNormalizedIntervalEdgeColoring tH αH)
    (eV : V ≃ Fin (Fintype.card V)) {gβ : W → W → ℕ}
    (hgβ_all :
      {c : ℕ | ∃ w₁ w₂ : W, gβ w₁ w₂ = c} = Set.Ico (lmin + 1) (tH + 1 + Fintype.card W)) :
    Set.range (mkLexProdLabeling αG αH eV gβ) = Set.Ico 1 (1 + (tG * Fintype.card W + tH)) := by
  set n := Fintype.card W
  have hn : 0 < n := Fintype.card_pos
  have htG1 : 1 ≤ tG := htG
  have htot : (tG - 1) * n + n = tG * n := by rw [← add_one_mul, Nat.sub_add_cancel htG1]
  ext d; constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with | _ p q =>
    rcases p with ⟨u₁, w₁⟩; rcases q with ⟨u₂, w₂⟩
    have hadj : (G.lexProd H).Adj (u₁, w₁) (u₂, w₂) := he
    rw [← (mkLexProdLabeling αG αH eV gβ).get_eq (u₁, w₁) (u₂, w₂) hadj, Set.mem_Ico]
    by_cases hu : u₁ = u₂
    · subst hu
      rw [mkLexProdLabeling_get_same]
      have hw : H.Adj w₁ w₂ := lexProd_adj_same_fst.mp he
      have hcH1 : 1 ≤ αH.get w₁ w₂ hw := hαH.one_le_apply ⟨s(w₁, w₂), hw⟩
      have hcH2 : αH.get w₁ w₂ hw ≤ tH := hαH.apply_le ⟨s(w₁, w₂), hw⟩
      have hmin_le : αG.minIncidentColor u₁ ≤ tG :=
        (αG.minIncidentColor_le_maxIncidentColor
          (hαG.isIntervalEdgeColoring.finite_incidentColorSet _)).trans
          (hαG.maxIncidentColor_le _)
      have hmul_le : (max (αG.minIncidentColor u₁) 1 - 1) * n ≤ (tG - 1) * n :=
        Nat.mul_le_mul_right n (by omega)
      change 1 ≤ (max (αG.minIncidentColor u₁) 1 - 1) * n + αH.get w₁ w₂ hw ∧
        (max (αG.minIncidentColor u₁) 1 - 1) * n + αH.get w₁ w₂ hw < 1 + (tG * n + tH)
      omega
    · rw [mkLexProdLabeling_get_ne αG αH eV gβ hu]
      have hg : G.Adj u₁ u₂ := (lexProd_adj_of_ne_fst hu).mp he
      have hcG1 : 1 ≤ αG.get u₁ u₂ hg := hαG.one_le_apply ⟨s(u₁, u₂), hg⟩
      have hcG2 : αG.get u₁ u₂ hg ≤ tG := hαG.apply_le ⟨s(u₁, u₂), hg⟩
      have hmul_le : (αG.get u₁ u₂ hg - 1) * n ≤ (tG - 1) * n :=
        Nat.mul_le_mul_right n (by omega)
      change 1 ≤ (αG.get u₁ u₂ hg - 1) * n +
          (if (eV u₁).val < (eV u₂).val then gβ w₁ w₂ else gβ w₂ w₁) ∧
        (αG.get u₁ u₂ hg - 1) * n +
          (if (eV u₁).val < (eV u₂).val then gβ w₁ w₂ else gβ w₂ w₁) < 1 + (tG * n + tH)
      split_ifs
      · have hb : gβ w₁ w₂ ∈ Set.Ico (lmin + 1) (tH + 1 + n) := hgβ_all ▸ ⟨w₁, w₂, rfl⟩
        rw [Set.mem_Ico] at hb; omega
      · have hb : gβ w₂ w₁ ∈ Set.Ico (lmin + 1) (tH + 1 + n) := hgβ_all ▸ ⟨w₂, w₁, rfl⟩
        rw [Set.mem_Ico] at hb; omega
  · rintro ⟨hd1, hd2⟩
    by_cases hd_low : d ≤ lmin
    · have hd_tH : d ∈ Set.range αH := by
        rw [hαH.range_eq_Icc]; exact ⟨hd1, hd_low.trans hlmin⟩
      obtain ⟨⟨eh, heh⟩, hdh⟩ := hd_tH
      induction eh using Sym2.ind with | _ w₁ w₂ =>
      have hh : H.Adj w₁ w₂ := heh
      have h1_tG : 1 ∈ Set.range αG := by rw [hαG.range_eq_Icc]; exact ⟨le_rfl, htG⟩
      obtain ⟨⟨eg, heg⟩, h1g⟩ := h1_tG
      induction eg using Sym2.ind with | _ u₀ u₁ =>
      have hmin_u₀ : αG.minIncidentColor u₀ = 1 :=
        le_antisymm (h1g ▸ αG.minIncidentColor_le_of_adj heg)
          (hαG.one_le_minIncidentColor (fun h ↦ h u₁ heg))
      have hadj : (G.lexProd H).Adj (u₀, w₁) (u₀, w₂) := lexProd_adj.mpr (Or.inr ⟨rfl, hh⟩)
      refine ⟨⟨s((u₀, w₁), (u₀, w₂)), hadj⟩, ?_⟩
      rw [← (mkLexProdLabeling αG αH eV gβ).get_eq (u₀, w₁) (u₀, w₂) hadj,
        mkLexProdLabeling_get_same]
      simp [hmin_u₀, EdgeLabeling.get_eq, hdh]
    · set k := min ((d - (lmin + 1)) / n) (tG - 1)
      have hk_le : k ≤ tG - 1 := min_le_right _ _
      have hkd_lo : k * n + lmin + 1 ≤ d := by
        have h1 : k * n ≤ ((d - (lmin + 1)) / n) * n := Nat.mul_le_mul_right n (min_le_left _ _)
        have h2 : ((d - (lmin + 1)) / n) * n ≤ d - (lmin + 1) := by
          rw [mul_comm]; exact Nat.mul_div_le _ n
        omega
      have hkd_hi : d - k * n < tH + 1 + n := by
        by_cases hcase : (d - (lmin + 1)) / n ≤ tG - 1
        · rw [show k = (d - (lmin + 1)) / n from min_eq_left hcase]
          have := Nat.div_add_mod (d - (lmin + 1)) n
          have := Nat.mod_lt (d - (lmin + 1)) hn
          have : ((d - (lmin + 1)) / n) * n = n * ((d - (lmin + 1)) / n) := mul_comm _ _
          omega
        · rw [show k = tG - 1 from min_eq_right (by omega)]; omega
      obtain ⟨w₁, w₂, hw_eq⟩ : d - k * n ∈ {c : ℕ | ∃ w₁ w₂ : W, gβ w₁ w₂ = c} := by
        rw [hgβ_all, Set.mem_Ico]; exact ⟨by omega, hkd_hi⟩
      have hk_mem : k + 1 ∈ Set.range αG := by
        rw [hαG.range_eq_Icc, Set.mem_Icc]; exact ⟨Nat.le_add_left 1 k, by omega⟩
      obtain ⟨⟨eg, heg⟩, hkg⟩ := hk_mem
      induction eg using Sym2.ind with | _ u₁ u₂ =>
      have hg : G.Adj u₁ u₂ := heg
      have hne_u : u₁ ≠ u₂ := G.ne_of_adj hg
      by_cases hlt : (eV u₁).val < (eV u₂).val
      · have hadj : (G.lexProd H).Adj (u₁, w₁) (u₂, w₂) := lexProd_adj.mpr (Or.inl hg)
        refine ⟨⟨s((u₁, w₁), (u₂, w₂)), hadj⟩, ?_⟩
        rw [← (mkLexProdLabeling αG αH eV gβ).get_eq (u₁, w₁) (u₂, w₂) hadj,
          mkLexProdLabeling_get_ne αG αH eV gβ hne_u]
        simp only [hlt, ↓reduceIte, EdgeLabeling.get_eq, hkg, hw_eq, Nat.add_sub_cancel]
        change k * n + (d - k * n) = d; omega
      · have hlt' : (eV u₂).val < (eV u₁).val := by
          have hne_fin : (eV u₁).val ≠ (eV u₂).val := fun h ↦ hne_u (eV.injective (Fin.ext h))
          omega
        have hadj : (G.lexProd H).Adj (u₂, w₁) (u₁, w₂) := lexProd_adj.mpr (Or.inl hg.symm)
        refine ⟨⟨s((u₂, w₁), (u₁, w₂)), hadj⟩, ?_⟩
        rw [← (mkLexProdLabeling αG αH eV gβ).get_eq (u₂, w₁) (u₁, w₂) hadj,
          mkLexProdLabeling_get_ne αG αH eV gβ (Ne.symm hne_u)]
        have hkg' : αG.get u₂ u₁ hg.symm = k + 1 := by rw [EdgeLabeling.get_comm]; exact hkg
        simp only [hlt', ↓reduceIte, hkg', hw_eq, Nat.add_sub_cancel]
        change k * n + (d - k * n) = d; omega

/-- **Core lexicographic-product interval coloring theorem.** Given a `1`-normalized interval
`tG`-coloring `αG` of `G` (`0 < tG`) and a `1`-normalized interval `tH`-coloring `αH` of `H`
(allowing `tH = 0`) whose global upper spectral edge `αH.upperSpectralEdge Finset.univ` is
continuous, `G.lexProd H` admits a `1`-normalized interval `(tG * Fintype.card W + tH)`-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_lexProd
    {V W : Type*} [Finite V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {tG tH : ℕ}
    {αG : G.EdgeLabeling ℕ} {αH : H.EdgeLabeling ℕ}
    (htG : 0 < tG)
    (hαG : G.IsNormalizedIntervalEdgeColoring tG αG)
    (hαH : H.IsNormalizedIntervalEdgeColoring tH αH)
    (hcont : (αH.upperSpectralEdge Finset.univ).IsContinuousSeq) :
    ∃ α : (G.lexProd H).EdgeLabeling ℕ,
      (G.lexProd H).IsNormalizedIntervalEdgeColoring (tG * Fintype.card W + tH) α := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hL_max, gβ, hgβ_l, hgβ_r, hgβ_all⟩ := exists_bridge_matrix hαH hcont
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let α := mkLexProdLabeling αG αH eV gβ
  have hinc_vertex : ∀ p : V × W, ¬ (G.lexProd H).IsIsolated p →
      ∃ a₀ : ℕ, α.incidentColorSet p = Set.Ico a₀ (a₀ + (G.lexProd H).degree p) :=
    mkLexProdLabeling_incidentColorSet hαG hαH eV hgβ_l hgβ_r
  have hproper : (G.lexProd H).IsProperEdgeColoring α := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro p q₁ q₂ h₁ h₂ hcol
    obtain ⟨a₀, ha₀⟩ := hinc_vertex p (fun h ↦ h q₁ h₁)
    let g : {q // q ∈ (G.lexProd H).neighborFinset p} → ℕ :=
      fun q ↦ α.get p q.1 (((G.lexProd H).mem_neighborFinset p q.1).mp q.2)
    have himg : (((G.lexProd H).neighborFinset p).attach.image g : Set ℕ) =
        α.incidentColorSet p := by
      ext c; simp [EdgeLabeling.mem_incidentColorSet_iff, g, mem_neighborFinset]
    have hcard : (((G.lexProd H).neighborFinset p).attach.image g).card =
        ((G.lexProd H).neighborFinset p).attach.card := by
      rw [← Set.ncard_coe_finset, himg, ha₀, ← Finset.coe_Ico, Set.ncard_coe_finset,
        Nat.card_Ico, Finset.card_attach, card_neighborFinset_eq_degree]
      omega
    exact congrArg Subtype.val (Finset.injOn_of_card_image_eq hcard
      (Finset.mem_attach _ ⟨q₁, ((G.lexProd H).mem_neighborFinset p q₁).mpr h₁⟩)
      (Finset.mem_attach _ ⟨q₂, ((G.lexProd H).mem_neighborFinset p q₂).mpr h₂⟩) hcol)
  have hrange : Set.range α = Set.Ico 1 (1 + (tG * Fintype.card W + tH)) :=
    mkLexProdLabeling_range htG (hL_max ▸ List.seqMin_le_seqMax _) hαG hαH eV hgβ_all
  refine ⟨α, hproper, hrange, fun p ↦ ?_⟩
  by_cases hp : (G.lexProd H).IsIsolated p
  · rw [(α.incidentColorSet_eq_empty_iff p).mpr hp]; exact Set.ordConnected_empty
  · obtain ⟨a₀, ha₀⟩ := hinc_vertex p hp; rw [ha₀]; exact Set.ordConnected_Ico

end CoreConstruction

/-! ### Main composition theorem and palette-shift counterexample -/

section MainTheorem

/-- **Lexicographic-product interval colorability and extremal span bounds (`1`-normalized form).**
If `G` is interval colorable and `H` admits a `1`-normalized interval `tH`-coloring `αH` (`0 < tH`)
whose global upper spectral edge `L = αH.upperSpectralEdge Finset.univ` is continuous, then
`G.lexProd H` is interval colorable with
`(G.lexProd H).minIntervalColors ≤ G.minIntervalColors * Fintype.card W + L.seqMax` and
`G.maxIntervalColors * Fintype.card W + L.seqMax ≤ (G.lexProd H).maxIntervalColors`. -/
theorem lexProd_intervalColorable_and_bounds_of_isNormalized
    {V W : Type*} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {tH : ℕ} {αH : H.EdgeLabeling ℕ}
    (hG : G.IsIntervalColorable) (htH : 0 < tH)
    (hαH : H.IsNormalizedIntervalEdgeColoring tH αH)
    (hcont : (αH.upperSpectralEdge Finset.univ).IsContinuousSeq) :
    (G.lexProd H).IsIntervalColorable ∧
      (G.lexProd H).minIntervalColors ≤
        G.minIntervalColors * Fintype.card W +
          (αH.upperSpectralEdge Finset.univ).seqMax ∧
      G.maxIntervalColors * Fintype.card W +
          (αH.upperSpectralEdge Finset.univ).seqMax ≤
        (G.lexProd H).maxIntervalColors := by
  have hH_col : H.IsIntervalColorable := ⟨tH, htH, αH, hαH.isIntervalEdgeColoring⟩
  have : Nonempty W := hH_col.nontrivial.to_nonempty
  have hseqMax : (αH.upperSpectralEdge Finset.univ).seqMax = tH :=
    EdgeLabeling.seqMax_upperSpectralEdge_univ_eq htH hαH
  rw [hseqMax]
  obtain ⟨αG_min, hαG_min⟩ := hG.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
  obtain ⟨αG_max, hαG_max⟩ := hG.exists_isNormalizedIntervalEdgeColoring_maxIntervalColors
  obtain ⟨α_min, hα_min⟩ := exists_isNormalizedIntervalEdgeColoring_lexProd
    hG.minIntervalColors_pos hαG_min hαH hcont
  obtain ⟨α_max, hα_max⟩ := exists_isNormalizedIntervalEdgeColoring_lexProd
    hG.maxIntervalColors_pos hαG_max hαH hcont
  refine ⟨⟨G.minIntervalColors * Fintype.card W + tH, by omega, α_min,
      hα_min.isIntervalEdgeColoring⟩,
    IsIntervalColorable.minIntervalColors_le (by omega) hα_min.isIntervalEdgeColoring,
    IsIntervalColorable.le_maxIntervalColors (by omega) hα_max.isIntervalEdgeColoring⟩

/-- **Lexicographic-product interval colorability and extremal span bounds (shift-invariant form
without isolated vertices).** If `G` is interval colorable and `H` has no isolated vertices and
admits an arbitrary (not necessarily `1`-normalized) interval `tH`-coloring `αH` (`0 < tH`) whose
global upper spectral edge is continuous, then `G.lexProd H` is interval colorable with
`(G.lexProd H).minIntervalColors ≤ G.minIntervalColors * Fintype.card W + tH` and
`G.maxIntervalColors * Fintype.card W + tH ≤ (G.lexProd H).maxIntervalColors`. -/
theorem lexProd_intervalColorable_and_bounds_of_no_isolated
    {V W : Type*} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {tH : ℕ} {αH : H.EdgeLabeling ℕ}
    (hG : G.IsIntervalColorable) (htH : 0 < tH)
    (hαH : H.IsIntervalEdgeColoring tH αH)
    (hiso : ∀ w : W, ¬ H.IsIsolated w)
    (hcont : (αH.upperSpectralEdge Finset.univ).IsContinuousSeq) :
    (G.lexProd H).IsIntervalColorable ∧
      (G.lexProd H).minIntervalColors ≤ G.minIntervalColors * Fintype.card W + tH ∧
      G.maxIntervalColors * Fintype.card W + tH ≤ (G.lexProd H).maxIntervalColors := by
  let c₀ : ℕ := sInf (Set.range αH)
  obtain ⟨c₁, hc₁⟩ := hαH.exists_range_eq_Ico
  have hc₀_eq : c₀ = c₁ := by
    dsimp only [c₀]; rw [hc₁]
    exact le_antisymm (Nat.sInf_le ⟨le_rfl, Nat.lt_add_of_pos_right htH⟩)
      (le_csInf ⟨c₁, le_rfl, Nat.lt_add_of_pos_right htH⟩ fun _ hx ↦ hx.1)
  have hrange : Set.range αH = Set.Ico c₀ (c₀ + tH) := hc₀_eq ▸ hc₁
  let αH' : H.EdgeLabeling ℕ := αH.compRight fun c ↦ c - c₀ + 1
  have hαH'_norm : H.IsNormalizedIntervalEdgeColoring tH αH' := by
    refine ⟨?_, ?_, ?_⟩
    · intro e₁ e₂ hadj heq
      have h1 : c₀ ≤ αH e₁ := (hrange ▸ Set.mem_range_self e₁).1
      have h2 : c₀ ≤ αH e₂ := (hrange ▸ Set.mem_range_self e₂).1
      change αH e₁ - c₀ + 1 = αH e₂ - c₀ + 1 at heq
      exact hαH.isProperEdgeColoring hadj (by omega)
    · ext y; constructor
      · rintro ⟨e, rfl⟩
        have he : αH e ∈ Set.Ico c₀ (c₀ + tH) := hrange ▸ Set.mem_range_self e
        rw [Set.mem_Ico] at he ⊢
        change 1 ≤ αH e - c₀ + 1 ∧ αH e - c₀ + 1 < 1 + tH; omega
      · rintro ⟨hy1, hy2⟩
        obtain ⟨e, he⟩ : c₀ + y - 1 ∈ Set.range αH := by rw [hrange, Set.mem_Ico]; omega
        refine ⟨e, ?_⟩
        change αH e - c₀ + 1 = y; rw [he]; omega
    · intro w
      rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
      obtain ⟨w₁, hw₁, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ha
      obtain ⟨w₂, hw₂, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hb
      have ha₀ : c₀ ≤ αH.get w w₁ hw₁ :=
        (hrange ▸ Set.mem_range_self (⟨s(w, w₁), hw₁⟩ : H.edgeSet)).1
      have hb₀ : c₀ ≤ αH.get w w₂ hw₂ :=
        (hrange ▸ Set.mem_range_self (⟨s(w, w₂), hw₂⟩ : H.edgeSet)).1
      change αH.get w w₁ hw₁ - c₀ + 1 ≤ z at hza
      change z ≤ αH.get w w₂ hw₂ - c₀ + 1 at hzb
      exact ⟨z + c₀ - 1,
        (hαH.ordConnected_incidentColorSet w).out
          (αH.mem_incidentColorSet_of_adj hw₁) (αH.mem_incidentColorSet_of_adj hw₂)
          ⟨by omega, by omega⟩,
        show (z + c₀ - 1) - c₀ + 1 = z by omega⟩
  have hcomp_eq : αH'.compRight (· + c₀) = αH.compRight (· + 1) := by
    funext e
    have he : c₀ ≤ αH e := (hrange ▸ Set.mem_range_self e).1
    change (αH e - c₀ + 1) + c₀ = αH e + 1; omega
  have hmax_shift : ∀ w : W, αH'.maxIncidentColor w + c₀ = αH.maxIncidentColor w + 1 := fun w ↦ by
    rw [← αH'.maxIncidentColor_compRight_add c₀ (hiso w)
          (hαH'_norm.isIntervalEdgeColoring.finite_incidentColorSet w),
        hcomp_eq,
        αH.maxIncidentColor_compRight_add 1 (hiso w) (hαH.finite_incidentColorSet w)]
  have hsort_shift : ∀ (C : H.EdgeLabeling ℕ) (p : ℕ),
      (C.upperSpectralEdge Finset.univ).seqShift p =
        (Finset.univ.val.map (fun w : W ↦ C.maxIncidentColor w + p)).sort (· ≤ ·) := by
    intro C p
    have hm : ((C.upperSpectralEdge Finset.univ).seqShift p : Multiset ℕ) =
        Finset.univ.val.map (fun w : W ↦ C.maxIncidentColor w + p) := by
      rw [List.seqShift_def, ← Multiset.map_coe, EdgeLabeling.upperSpectralEdge_def,
        Multiset.sort_eq, Multiset.map_map]
      rfl
    have hp1 : ((C.upperSpectralEdge Finset.univ).seqShift p).Pairwise (· ≤ ·) := by
      rw [List.seqShift_def, List.pairwise_map]
      exact (C.pairwise_le_upperSpectralEdge Finset.univ).imp fun h ↦ Nat.add_le_add_right h p
    exact (Multiset.coe_eq_coe.mp (hm.trans (Multiset.sort_eq _ _).symm)).eq_of_pairwise'
      hp1 (Multiset.pairwise_sort _ _)
  have hshift_eq : (αH'.upperSpectralEdge Finset.univ).seqShift c₀ =
      (αH.upperSpectralEdge Finset.univ).seqShift 1 := by
    rw [hsort_shift αH' c₀, hsort_shift αH 1]
    simp_rw [hmax_shift]
  have hcont_shifted : ((αH'.upperSpectralEdge Finset.univ).seqShift c₀).IsContinuousSeq := by
    rw [hshift_eq]; exact hcont.seqShift 1
  have hcont' : (αH'.upperSpectralEdge Finset.univ).IsContinuousSeq := by
    set L' := αH'.upperSpectralEdge Finset.univ
    have hne' : L' ≠ [] := by
      intro h; exact hcont_shifted.ne_nil (by simp [L', h, List.seqShift_def])
    refine ⟨hne', αH'.pairwise_le_upperSpectralEdge Finset.univ, fun x hx1 hx2 ↦ ?_⟩
    have hmem : x + c₀ ∈ L'.seqShift c₀ := hcont_shifted.2.2 (x + c₀)
      (by rw [List.seqMin_seqShift c₀ hne']; omega)
      (by rw [List.seqMax_seqShift c₀ hne']; omega)
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have : y = x := by omega
    exact this ▸ hy
  have hres := lexProd_intervalColorable_and_bounds_of_isNormalized hG htH hαH'_norm hcont'
  rwa [EdgeLabeling.seqMax_upperSpectralEdge_univ_eq htH hαH'_norm] at hres

/-- **Counterexamples to literal unnormalized `seqMax` bounds.** On `G = H = completeGraph (Fin 2)`
(`G` and `H` interval colorable without isolated vertices,
`G.lexProd H = completeGraph (Fin 2 × Fin 2)`), assigning color `5` to the single edge of `H` gives
a valid interval `1`-coloring with continuous upper spectral edge `[5, 5]` (`seqMax = 5`) violating
`G.maxIntervalColors * 2 + seqMax ≤ (G.lexProd H).maxIntervalColors` (`7 ≤ 4`), while assigning
color `0` gives a valid interval `1`-coloring with continuous upper spectral edge `[0, 0]`
(`seqMax = 0`) violating `(G.lexProd H).minIntervalColors ≤ G.minIntervalColors * 2 + seqMax`
(`3 ≤ 2`). -/
theorem not_bounds_seqMax_of_shifted_palette :
    let G := completeGraph (Fin 2)
    let H := completeGraph (Fin 2)
    G.IsIntervalColorable ∧ (∀ w : Fin 2, ¬ H.IsIsolated w) ∧
    (∃ αH : H.EdgeLabeling ℕ, H.IsIntervalEdgeColoring 1 αH ∧
      (αH.upperSpectralEdge Finset.univ).IsContinuousSeq ∧
      ¬ (G.maxIntervalColors * Fintype.card (Fin 2) +
          (αH.upperSpectralEdge Finset.univ).seqMax ≤ (G.lexProd H).maxIntervalColors)) ∧
    (∃ αH : H.EdgeLabeling ℕ, H.IsIntervalEdgeColoring 1 αH ∧
      (αH.upperSpectralEdge Finset.univ).IsContinuousSeq ∧
      ¬ ((G.lexProd H).minIntervalColors ≤
          G.minIntervalColors * Fintype.card (Fin 2) +
            (αH.upperSpectralEdge Finset.univ).seqMax)) := by
  intro G H
  have hG : G.IsIntervalColorable := isIntervalColorable_top_fin_two
  have hiso : ∀ w : Fin 2, ¬ H.IsIsolated w := fun w hw ↦ by
    fin_cases w
    · exact hw 1 (by decide)
    · exact hw 0 (by decide)
  have hconst_iec : ∀ c : ℕ,
      let αc : H.EdgeLabeling ℕ := fun _ ↦ c
      H.IsIntervalEdgeColoring 1 αc ∧
      (αc.upperSpectralEdge Finset.univ).IsContinuousSeq ∧
      (αc.upperSpectralEdge Finset.univ).seqMax = c := by
    intro c αc
    have hinc : ∀ w : Fin 2, αc.incidentColorSet w = {c} := fun w ↦ by
      ext x; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hc : αc.get w u hu = c := rfl
        exact h.symm.trans hc
      · subst hx
        fin_cases w
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
    have hprop : H.IsProperEdgeColoring αc := by
      rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ _
      have hv1 : v ≠ w₁ := h₁
      have hv2 : v ≠ w₂ := h₂
      fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> first
        | rfl
        | exact False.elim (hv1 rfl)
        | exact False.elim (hv2 rfl)
    have hrange : Set.range αc = Set.Ico c (c + 1) := by
      ext x; constructor
      · rintro ⟨_, rfl⟩; change c ∈ Set.Ico c (c + 1); rw [Set.mem_Ico]; omega
      · intro hx; rw [Set.mem_Ico] at hx
        exact ⟨⟨s(0, 1), by decide⟩, show c = x by omega⟩
    have hmax_w : ∀ w : Fin 2, αc.maxIncidentColor w = c := fun w ↦ by
      rw [EdgeLabeling.maxIncidentColor_def, hinc w, csSup_singleton]
    have huse : αc.upperSpectralEdge Finset.univ = List.replicate 2 c := by
      calc αc.upperSpectralEdge Finset.univ
          = List.replicate (αc.upperSpectralEdge Finset.univ).length c := by
              refine eq_replicate_of_forall_eq fun x hx ↦ ?_
              obtain ⟨w, _, rfl⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp hx
              exact hmax_w w
        _ = List.replicate 2 c := by simp
    refine ⟨⟨hprop, ⟨c, hrange⟩, fun w ↦ by rw [hinc w]; exact Set.ordConnected_singleton⟩,
      by rw [huse]; exact List.isContinuousSeq_replicate (by decide) c,
      by rw [huse]; simp [List.seqMax_def]⟩
  have hlex_eq : G.lexProd H = completeGraph (Fin 2 × Fin 2) :=
    completeGraph_lexProd_completeGraph (Fin 2) (Fin 2)
  have hW_lex : (G.lexProd H).maxIntervalColors = 4 := by
    rw [hlex_eq]; exact maxIntervalColors_completeGraph_card_four (by simp)
  have hw_lex : (G.lexProd H).minIntervalColors = 3 := by
    rw [hlex_eq]; exact minIntervalColors_completeGraph_even (n := 2) Nat.two_pos (by simp)
  have hW_G : G.maxIntervalColors = 1 := maxIntervalColors_top_fin_two
  have hw_G : G.minIntervalColors = 1 := minIntervalColors_top_fin_two
  refine ⟨hG, hiso, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hconst_iec 5
    exact ⟨fun _ ↦ 5, h1, h2, by rw [h3, hW_G, hW_lex]; simp⟩
  · obtain ⟨h1, h2, h3⟩ := hconst_iec 0
    exact ⟨fun _ ↦ 0, h1, h2, by rw [h3, hw_G, hw_lex]; simp⟩

end MainTheorem

/-! ### Corollaries for regular and edgeless second factors -/

section Corollaries

/-- **Regular second-factor composition corollary.** If `G` and `H` are finite interval-colorable
graphs and `H` is `r`-regular, then `G.lexProd H` is interval colorable with
`(G.lexProd H).minIntervalColors ≤ G.minIntervalColors * Fintype.card W + r` and
`G.maxIntervalColors * Fintype.card W + r ≤ (G.lexProd H).maxIntervalColors`. -/
theorem lexProd_regular_intervalColorable_and_bounds
    {V W : Type*} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [instLF : H.LocallyFinite] {r : ℕ}
    (hG : G.IsIntervalColorable) (hH : H.IsIntervalColorable)
    (hreg : H.IsRegularOfDegree r) :
    (G.lexProd H).IsIntervalColorable ∧
      (G.lexProd H).minIntervalColors ≤ G.minIntervalColors * Fintype.card W + r ∧
      G.maxIntervalColors * Fintype.card W + r ≤ (G.lexProd H).maxIntervalColors := by
  classical
  have : Nonempty W := hH.nontrivial.to_nonempty
  obtain ⟨e, he⟩ := hH.edgeSet_nonempty
  induction e using Sym2.ind with | _ w₁ w₂ =>
  have hr : 0 < r := by
    rw [← hreg w₁, ← @ncard_neighborSet_eq_degree W H instLF w₁]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w₂, he⟩
  let instSub : H.LocallyFinite := fun v ↦ Subtype.fintype _
  have hreg' : @IsRegularOfDegree W H instSub r := fun w ↦ by
    rw [← @ncard_neighborSet_eq_degree W H instSub w,
      @ncard_neighborSet_eq_degree W H instLF w, hreg w]
  have hχ : H.lineGraph.chromaticNumber ≤ (r : ℕ) := by
    rw [hH.chromaticNumber_lineGraph_eq_maxDegree,
      IsRegularOfDegree.maxDegree_eq (G := H) hreg']
  obtain ⟨C₀, hC₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    ((chromaticNumber_le_iff_colorable (n := r)).mp hχ)
  let αH : H.EdgeLabeling ℕ := C₀.compRight fun a ↦ a.val + 1
  have hprop : H.IsProperEdgeColoring αH :=
    hC₀.compRight_of_injective fun a b h ↦ Fin.ext (Nat.add_right_cancel h)
  have hinc : ∀ w : W, αH.incidentColorSet w = Set.Ico 1 (1 + r) := fun w ↦ by
    have hsub : αH.incidentColorSet w ⊆ (Finset.Ico 1 (1 + r) : Set ℕ) := by
      rintro _ ⟨w', hw', rfl⟩
      simp only [Finset.coe_Ico, Set.mem_Ico, αH, EdgeLabeling.compRight_get]
      exact ⟨by omega, by omega⟩
    have hcard : ((Finset.Ico 1 (1 + r) : Finset ℕ) : Set ℕ).ncard ≤
        (αH.incidentColorSet w).ncard := by
      rw [Set.ncard_coe_finset, Nat.card_Ico,
        @IsProperEdgeColoring.ncard_incidentColorSet_eq_degree W _ H instSub αH hprop w, hreg' w]
      omega
    simpa only [Finset.coe_Ico] using
      Set.eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _)
  have hrange : Set.range αH = Set.Ico 1 (1 + r) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨edge, rfl⟩
      simp only [Set.mem_Ico, αH, EdgeLabeling.compRight_apply]
      exact ⟨by omega, by omega⟩
    · rw [← hinc w₁]
      rintro _ ⟨w', hw', rfl⟩
      exact ⟨⟨s(w₁, w'), hw'⟩, rfl⟩
  have hαH : H.IsNormalizedIntervalEdgeColoring r αH :=
    ⟨hprop, hrange, fun w ↦ by rw [hinc w]; exact Set.ordConnected_Ico⟩
  have hmax_w : ∀ w : W, αH.maxIncidentColor w = r := fun w ↦ by
    rw [EdgeLabeling.maxIncidentColor_def, hinc w]
    refine le_antisymm (csSup_le ⟨1, le_rfl, by omega⟩ fun x hx ↦ by rw [Set.mem_Ico] at hx; omega)
      (le_csSup (Set.finite_Ico _ _).bddAbove (by rw [Set.mem_Ico]; omega))
  have huse : αH.upperSpectralEdge Finset.univ = List.replicate (Fintype.card W) r := by
    calc αH.upperSpectralEdge Finset.univ
        = List.replicate (αH.upperSpectralEdge Finset.univ).length r := by
            refine eq_replicate_of_forall_eq fun x hx ↦ ?_
            obtain ⟨w, _, rfl⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp hx
            exact hmax_w w
      _ = List.replicate (Fintype.card W) r := by simp
  have hcont : (αH.upperSpectralEdge Finset.univ).IsContinuousSeq := by
    rw [huse]; exact List.isContinuousSeq_replicate Fintype.card_pos r
  have hres := lexProd_intervalColorable_and_bounds_of_isNormalized hG hr hαH hcont
  rwa [EdgeLabeling.seqMax_upperSpectralEdge_univ_eq hr hαH] at hres

/-- **Edgeless second-factor composition corollary.** If `G` is interval colorable and `W` is a
finite nonempty vertex type, then `G.lexProd (completeGraph W)ᶜ` (`G[\overline{K_n}]`) is interval
colorable with
`(G.lexProd (completeGraph W)ᶜ).minIntervalColors ≤ G.minIntervalColors * Fintype.card W` and
`G.maxIntervalColors * Fintype.card W ≤ (G.lexProd (completeGraph W)ᶜ).maxIntervalColors`. -/
theorem lexProd_compl_completeGraph_intervalColorable_and_bounds
    {V W : Type*} [Finite V] [Fintype W] [Nonempty W] {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) :
    (G.lexProd (completeGraph W)ᶜ).IsIntervalColorable ∧
      (G.lexProd (completeGraph W)ᶜ).minIntervalColors ≤
        G.minIntervalColors * Fintype.card W ∧
      G.maxIntervalColors * Fintype.card W ≤
        (G.lexProd (completeGraph W)ᶜ).maxIntervalColors := by
  let H : SimpleGraph W := (completeGraph W)ᶜ
  have hH_bot : H = ⊥ := compl_top
  let α₀ : H.EdgeLabeling ℕ := fun _ ↦ 0
  have hiso : ∀ w : W, H.IsIsolated w := fun w u hu ↦ by simp [H] at hu
  have hα₀ : H.IsNormalizedIntervalEdgeColoring 0 α₀ := by
    refine ⟨?_, ?_, fun w ↦ ?_⟩
    · rw [isProperEdgeColoring_iff_forall_adj]
      intro v _ _ h₁ _ _; exact False.elim (hiso v _ h₁)
    · ext c; simp only [Set.Ico_self, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨e, he⟩, _⟩; rw [hH_bot] at he; simp at he
    · rw [(α₀.incidentColorSet_eq_empty_iff w).mpr (hiso w)]
      exact Set.ordConnected_empty
  have huse : α₀.upperSpectralEdge Finset.univ = List.replicate (Fintype.card W) 0 := by
    calc α₀.upperSpectralEdge Finset.univ
        = List.replicate (α₀.upperSpectralEdge Finset.univ).length 0 := by
            refine eq_replicate_of_forall_eq fun x hx ↦ ?_
            obtain ⟨w, _, rfl⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp hx
            exact α₀.maxIncidentColor_eq_zero_of_isIsolated (hiso w)
      _ = List.replicate (Fintype.card W) 0 := by simp
  have hcont : (α₀.upperSpectralEdge Finset.univ).IsContinuousSeq := by
    rw [huse]; exact List.isContinuousSeq_replicate Fintype.card_pos 0
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨αG_min, hαG_min⟩ := hG.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
  obtain ⟨αG_max, hαG_max⟩ := hG.exists_isNormalizedIntervalEdgeColoring_maxIntervalColors
  obtain ⟨α_min, hα_min⟩ := exists_isNormalizedIntervalEdgeColoring_lexProd
    hG.minIntervalColors_pos hαG_min hα₀ hcont
  obtain ⟨α_max, hα_max⟩ := exists_isNormalizedIntervalEdgeColoring_lexProd
    hG.maxIntervalColors_pos hαG_max hα₀ hcont
  rw [add_zero] at hα_min hα_max
  have hpos_min : 0 < G.minIntervalColors * Fintype.card W :=
    Nat.mul_pos hG.minIntervalColors_pos Fintype.card_pos
  have hpos_max : 0 < G.maxIntervalColors * Fintype.card W :=
    Nat.mul_pos hG.maxIntervalColors_pos Fintype.card_pos
  exact ⟨⟨G.minIntervalColors * Fintype.card W, hpos_min, α_min, hα_min.isIntervalEdgeColoring⟩,
    IsIntervalColorable.minIntervalColors_le hpos_min hα_min.isIntervalEdgeColoring,
    IsIntervalColorable.le_maxIntervalColors hpos_max hα_max.isIntervalEdgeColoring⟩

end Corollaries

/-! ### Concrete witnesses realizing Figures 1, 2, and 3 -/

section ConcreteFigures

/-- Edge color lookup table on `Fin 5` realizing the `5`-vertex example of Figure 1. -/
@[expose] def figOneEdgeColor : Fin 5 → Fin 5 → ℕ
  | 0, 1 | 1, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 2
  | 2, 3 | 3, 2 => 3
  | 3, 4 | 4, 3 => 4
  | _, _ => 0

/-- The `5`-vertex graph `G` (also denoted `H` in the composition example) on `Fin 5` with edges
`{0, 1}`, `{0, 3}`, `{1, 2}`, `{2, 3}`, and `{3, 4}`. -/
@[expose] def figOneGraph : SimpleGraph (Fin 5) where
  Adj u v := figOneEdgeColor u v ≠ 0
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [figOneEdgeColor]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [figOneEdgeColor] at h⟩

/-- Decidable adjacency instance for `figOneGraph`. -/
scoped instance instDecidableRelFigOneGraphAdj : DecidableRel figOneGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (figOneEdgeColor u v ≠ 0))

/-- The `4`-color interval edge coloring of `figOneGraph` assigning `{0, 1} ↦ 1`, `{0, 3} ↦ 2`,
`{1, 2} ↦ 2`, `{2, 3} ↦ 3`, and `{3, 4} ↦ 4`. -/
@[expose] def figOneColoring : figOneGraph.EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ figOneEdgeColor u v)
    (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> rfl)

private def figOneIncFinset (i : Fin 5) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin 5 ↦ figOneEdgeColor i j ≠ 0).image (figOneEdgeColor i)

private lemma incidentColorSet_figOneColoring_eq_coe (i : Fin 5) :
    figOneColoring.incidentColorSet i = (figOneIncFinset i : Set ℕ) := by
  ext x
  simp only [EdgeLabeling.mem_incidentColorSet_iff, figOneIncFinset, Finset.mem_coe,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx⟩⟩

private lemma incidentColorSet_figOneColoring :
    figOneColoring.incidentColorSet 0 = Set.Icc 1 2 ∧
    figOneColoring.incidentColorSet 1 = Set.Icc 1 2 ∧
    figOneColoring.incidentColorSet 2 = Set.Icc 2 3 ∧
    figOneColoring.incidentColorSet 3 = Set.Icc 2 4 ∧
    figOneColoring.incidentColorSet 4 = Set.Icc 4 4 := by
  have h0 : figOneIncFinset 0 = Finset.Icc 1 2 := by decide
  have h1 : figOneIncFinset 1 = Finset.Icc 1 2 := by decide
  have h2 : figOneIncFinset 2 = Finset.Icc 2 3 := by decide
  have h3 : figOneIncFinset 3 = Finset.Icc 2 4 := by decide
  have h4 : figOneIncFinset 4 = Finset.Icc 4 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [incidentColorSet_figOneColoring_eq_coe, h0, Finset.coe_Icc]
  · rw [incidentColorSet_figOneColoring_eq_coe, h1, Finset.coe_Icc]
  · rw [incidentColorSet_figOneColoring_eq_coe, h2, Finset.coe_Icc]
  · rw [incidentColorSet_figOneColoring_eq_coe, h3, Finset.coe_Icc]
  · rw [incidentColorSet_figOneColoring_eq_coe, h4, Finset.coe_Icc]

/-- `figOneColoring` is a `1`-normalized interval `4`-coloring of `figOneGraph`. -/
theorem isNormalizedIntervalEdgeColoring_figOneColoring :
    figOneGraph.IsNormalizedIntervalEdgeColoring 4 figOneColoring := by
  have hprop_dec : ∀ v w₁ w₂ : Fin 5,
      figOneEdgeColor v w₁ ≠ 0 → figOneEdgeColor v w₂ ≠ 0 →
      figOneEdgeColor v w₁ = figOneEdgeColor v w₂ → w₁ = w₂ := by decide
  have hrng_dec : ∀ u v : Fin 5,
      figOneEdgeColor u v ≠ 0 → 1 ≤ figOneEdgeColor u v ∧ figOneEdgeColor u v < 5 := by decide
  obtain ⟨h0, h1, h2, h3, h4⟩ := incidentColorSet_figOneColoring
  refine ⟨?_, ?_, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ hv₁ hv₂ hcol
    have hc1 : figOneColoring ⟨s(v, w₁), hv₁⟩ = figOneEdgeColor v w₁ :=
      (figOneColoring.get_eq v w₁ hv₁).symm
    have hc2 : figOneColoring ⟨s(v, w₂), hv₂⟩ = figOneEdgeColor v w₂ :=
      (figOneColoring.get_eq v w₂ hv₂).symm
    rw [hc1, hc2] at hcol
    exact hprop_dec v w₁ w₂ hv₁ hv₂ hcol
  · ext c; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      have hadj : figOneGraph.Adj u v := he
      have hc : figOneColoring ⟨s(u, v), he⟩ = figOneEdgeColor u v :=
        (figOneColoring.get_eq u v hadj).symm
      rw [hc, Set.mem_Ico]
      exact hrng_dec u v hadj
    · intro hc; rw [Set.mem_Ico] at hc
      have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨⟨s(0, 1), by decide⟩, rfl⟩
      · exact ⟨⟨s(0, 3), by decide⟩, rfl⟩
      · exact ⟨⟨s(2, 3), by decide⟩, rfl⟩
      · exact ⟨⟨s(3, 4), by decide⟩, rfl⟩
  · intro v
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4] <;>
      exact Set.ordConnected_Icc

/-- The lower spectral edge of `figOneColoring` on `Fin 5` is `[1, 1, 2, 2, 4]`. -/
theorem lowerSpectralEdge_figOneColoring :
    figOneColoring.lowerSpectralEdge Finset.univ = [1, 1, 2, 2, 4] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := incidentColorSet_figOneColoring
  have hsInf : ∀ {a b : ℕ}, a ≤ b → sInf (Set.Icc a b) = a := fun {a b} hab ↦
    le_antisymm (Nat.sInf_le ⟨le_rfl, hab⟩) (le_csInf ⟨a, le_rfl, hab⟩ fun _ hx ↦ hx.1)
  have hm0 : figOneColoring.minIncidentColor 0 = 1 := by
    rw [EdgeLabeling.minIncidentColor_def, h0, hsInf (by decide)]
  have hm1 : figOneColoring.minIncidentColor 1 = 1 := by
    rw [EdgeLabeling.minIncidentColor_def, h1, hsInf (by decide)]
  have hm2 : figOneColoring.minIncidentColor 2 = 2 := by
    rw [EdgeLabeling.minIncidentColor_def, h2, hsInf (by decide)]
  have hm3 : figOneColoring.minIncidentColor 3 = 2 := by
    rw [EdgeLabeling.minIncidentColor_def, h3, hsInf (by decide)]
  have hm4 : figOneColoring.minIncidentColor 4 = 4 := by
    rw [EdgeLabeling.minIncidentColor_def, h4, hsInf (by decide)]
  have huniv : (Finset.univ : Finset (Fin 5)).val = ↑([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
  refine (Multiset.coe_eq_coe.mp ?_).eq_of_pairwise'
    (figOneColoring.pairwise_le_lowerSpectralEdge Finset.univ) (by decide)
  rw [EdgeLabeling.lowerSpectralEdge_def, Multiset.sort_eq, huniv, Multiset.map_coe]
  simp [hm0, hm1, hm2, hm3, hm4]

/-- The upper spectral edge of `figOneColoring` on `Fin 5` is `[2, 2, 3, 4, 4]`. -/
theorem upperSpectralEdge_figOneColoring :
    figOneColoring.upperSpectralEdge Finset.univ = [2, 2, 3, 4, 4] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := incidentColorSet_figOneColoring
  have hsSup : ∀ {a b : ℕ}, a ≤ b → sSup (Set.Icc a b) = b := fun {a b} hab ↦
    le_antisymm (csSup_le ⟨a, le_rfl, hab⟩ fun _ hx ↦ hx.2)
      (le_csSup (Set.finite_Icc a b).bddAbove ⟨hab, le_rfl⟩)
  have hm0 : figOneColoring.maxIncidentColor 0 = 2 := by
    rw [EdgeLabeling.maxIncidentColor_def, h0, hsSup (by decide)]
  have hm1 : figOneColoring.maxIncidentColor 1 = 2 := by
    rw [EdgeLabeling.maxIncidentColor_def, h1, hsSup (by decide)]
  have hm2 : figOneColoring.maxIncidentColor 2 = 3 := by
    rw [EdgeLabeling.maxIncidentColor_def, h2, hsSup (by decide)]
  have hm3 : figOneColoring.maxIncidentColor 3 = 4 := by
    rw [EdgeLabeling.maxIncidentColor_def, h3, hsSup (by decide)]
  have hm4 : figOneColoring.maxIncidentColor 4 = 4 := by
    rw [EdgeLabeling.maxIncidentColor_def, h4, hsSup (by decide)]
  have huniv : (Finset.univ : Finset (Fin 5)).val = ↑([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
  refine (Multiset.coe_eq_coe.mp ?_).eq_of_pairwise'
    (figOneColoring.pairwise_le_upperSpectralEdge Finset.univ) (by decide)
  rw [EdgeLabeling.upperSpectralEdge_def, Multiset.sort_eq, huniv, Multiset.map_coe]
  simp [hm0, hm1, hm2, hm3, hm4]

/-- The lower spectral edge of `figOneColoring` is not continuous (`3` is missing). -/
theorem not_isContinuousSeq_lowerSpectralEdge_figOneColoring :
    ¬ (figOneColoring.lowerSpectralEdge Finset.univ).IsContinuousSeq := by
  rw [lowerSpectralEdge_figOneColoring]
  exact List.not_isContinuousSeq_one_one_two_two_four

/-- The upper spectral edge of `figOneColoring` is continuous. -/
theorem isContinuousSeq_upperSpectralEdge_figOneColoring :
    (figOneColoring.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  rw [upperSpectralEdge_figOneColoring]
  exact List.isContinuousSeq_two_two_three_four_four

/-- Realization of the `K_{5,5}` interval `7`-coloring with both partwise lower spectral edges
equal to `[2, 2, 3, 4, 4]`. -/
theorem exists_figTwoColoring_completeBipartiteGraph_fin_five :
    ∃ γ : (completeBipartiteGraph (Fin 5) (Fin 5)).EdgeLabeling ℕ,
      (completeBipartiteGraph (Fin 5) (Fin 5)).IsIntervalEdgeColoring 7 γ ∧
      Set.range γ = Set.Ico 2 9 ∧
      γ.lowerSpectralEdge (Finset.univ.map Function.Embedding.inl) = [2, 2, 3, 4, 4] ∧
      γ.lowerSpectralEdge (Finset.univ.map Function.Embedding.inr) = [2, 2, 3, 4, 4] := by
  obtain ⟨γ, hγ, hl, hr⟩ := exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq
    (U := Fin 5) (V := Fin 5) (L := [2, 2, 3, 4, 4]) (by decide) (by decide)
    List.isContinuousSeq_two_two_three_four_four
  have hspan : ([2, 2, 3, 4, 4] : List ℕ).seqMax - ([2, 2, 3, 4, 4] : List ℕ).seqMin +
      ([2, 2, 3, 4, 4] : List ℕ).length = 7 := by decide
  have hrange := hγ.range_eq_Ico_of_lowerSpectralEdge_inl_eq (by decide) hl
  have hmin : ([2, 2, 3, 4, 4] : List ℕ).seqMin = 2 := by decide
  have htop : ([2, 2, 3, 4, 4] : List ℕ).seqMax + ([2, 2, 3, 4, 4] : List ℕ).length = 9 := by
    decide
  rw [hspan] at hγ
  rw [hmin, htop] at hrange
  exact ⟨γ, hγ, hrange, hl, hr⟩

/-- Realization of the `14`-color `1`-normalized interval coloring of `P₃[H]`
(`(completeBipartiteGraph (Fin 1) (Fin 2)).lexProd figOneGraph`, `2 * 5 + 4 = 14`). -/
theorem exists_isNormalizedIntervalEdgeColoring_pathThree_lexProd_figOne :
    ∃ α : ((completeBipartiteGraph (Fin 1) (Fin 2)).lexProd figOneGraph).EdgeLabeling ℕ,
      ((completeBipartiteGraph (Fin 1) (Fin 2)).lexProd figOneGraph
        ).IsNormalizedIntervalEdgeColoring 14 α := by
  have hP3 : (completeBipartiteGraph (Fin 1) (Fin 2)).IsNormalizedIntervalEdgeColoring 2
      (completeBipartiteMaxColoring (Fin 1) (Fin 2)) := by
    simpa using isNormalizedIntervalEdgeColoring_completeBipartiteMaxColoring
      (U := Fin 1) (V := Fin 2)
  simpa using exists_isNormalizedIntervalEdgeColoring_lexProd (by decide : 0 < 2) hP3
    isNormalizedIntervalEdgeColoring_figOneColoring isContinuousSeq_upperSpectralEdge_figOneColoring

end ConcreteFigures

end Papers.arxiv_1508_00158
