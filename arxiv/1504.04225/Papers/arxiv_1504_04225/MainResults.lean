module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifang Liu, Jie Xue, and Litao Guo,
   "On the second largest distance eigenvalue of a graph", arXiv:1504.04225v1,
   https://arxiv.org/abs/1504.04225v1. Original paper copyright (c) 2015 Ruifang Liu, Jie Xue,
   and Litao Guo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1504_04225.Classification
public import Papers.arxiv_1504_04225.ConeCliquesSpectrum
public import Papers.arxiv_1504_04225.CliquePendantSpectrum

/-!
# Main Spectral Determination Results (Theorems 3.6–3.7)

Formalizes Section 3 of Ruifang Liu, Jie Xue, and Litao Guo,
*On the second largest distance eigenvalue of a graph* (`arXiv:1504.04225v1`):

- **Cross-family non-cospectrality (Theorem 3.6)**:
  no graph in $\mathbb{K}_s^t$ (`Papers.arxiv_1504_04225.InCliquePendantFamily`) is
  distance-cospectral to any graph in $\mathbb{K}_n^{n_1,\ldots,n_k}$
  (`Papers.arxiv_1504_04225.InConeCliquesFamily`).
- **Main spectral determination theorem (Theorem 3.7)**:
  every connected finite simple graph `G` with `2 ≤ |V|` and
  $\lambda_2(D(G)) \le \frac{17 - \sqrt{329}}{2}$ is determined by its distance spectrum
  (`Papers.arxiv_1504_04225.IsDeterminedByDistSpectrum`), together with concrete non-vacuity checks
  on genuine non-complete graphs in $\mathbb{K}_s^t$ and $\mathbb{K}_n^{n_1,\ldots,n_k}$ (`P_3`).

## Main declarations

- **Cross-family non-cospectrality**:
  `not_areDistCospectral_cliquePendantGraph_coneCliquesGraph`,
  `not_areDistCospectral_of_inCliquePendantFamily_of_inConeCliquesFamily`.
- **Main theorem**:
  `Connected.isDeterminedByDistSpectrum_of_second_distEigenvalue_le`.

## Source correspondence

Corresponds to `arXiv:1504.04225v1`, Section 3:
- Theorem 3.6: `not_areDistCospectral_cliquePendantGraph_coneCliquesGraph`,
  `not_areDistCospectral_of_inCliquePendantFamily_of_inConeCliquesFamily`.
- Theorem 3.7: `Connected.isDeterminedByDistSpectrum_of_second_distEigenvalue_le`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_1504_04225

open SimpleGraph

section CrossFamilyNonCospectrality

private lemma sum_sq_dist_cliquePendantGraph {s t : ℕ} (ht : t ≤ s) :
    (∑ u : Fin s ⊕ Fin t, ∑ v : Fin s ⊕ Fin t,
        ((cliquePendantGraph s t ht).dist u v : ℝ) ^ 2) =
      4 * ((s + t : ℝ) * ((s + t : ℝ) - 1)) -
        6 * ((cliquePendantGraph s t ht).edgeFinset.card : ℝ) +
        5 * ((t : ℝ) * ((t : ℝ) - 1)) := by
  let G := cliquePendantGraph s t ht
  have hsq : ∀ (u v : Fin s ⊕ Fin t),
      (G.dist u v : ℝ) ^ 2 =
        4 - 3 * (if G.Adj u v then (1 : ℝ) else 0) - 4 * (if u = v then (1 : ℝ) else 0) +
          5 * (if ∃ j₁ j₂ : Fin t, j₁ ≠ j₂ ∧ u = .inr j₁ ∧ v = .inr j₂ then (1 : ℝ) else 0) := by
    rintro (i₁ | j₁) (i₂ | j₂)
    · rw [dist_cliquePendantGraph_inl_inl]
      by_cases h : i₁ = i₂
      · subst h; simp [G]
      · simp [G, h]; norm_num
    · rw [dist_cliquePendantGraph_inl_inr]
      by_cases h : i₁ = Fin.castLE ht j₂
      · simp [G, h]; norm_num
      · simp [G, h]; norm_num
    · rw [dist_cliquePendantGraph_inr_inl]
      by_cases h : i₂ = Fin.castLE ht j₁
      · simp [G, h]; norm_num
      · simp [G, h]; norm_num
    · rw [dist_cliquePendantGraph_inr_inr]
      by_cases h : j₁ = j₂
      · subst h; simp [G]
      · have hex : ∃ a b : Fin t, a ≠ b ∧ j₁ = a ∧ j₂ = b := ⟨j₁, j₂, h, rfl, rfl⟩
        simp only [G, h, ↓reduceIte, cliquePendantGraph_adj_inr_inr, Sum.inr.injEq]
        rw [ite_eq_left_iff.mpr fun h0 ↦ (h0 hex).elim]
        norm_num
  change (∑ u : Fin s ⊕ Fin t, ∑ v : Fin s ⊕ Fin t, (G.dist u v : ℝ) ^ 2) =
    4 * ((s + t : ℝ) * ((s + t : ℝ) - 1)) - 6 * (G.edgeFinset.card : ℝ) +
      5 * ((t : ℝ) * ((t : ℝ) - 1))
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  have hconst : (∑ _u : Fin s ⊕ Fin t, (∑ _v : Fin s ⊕ Fin t, (4 : ℝ))) =
      4 * ((s + t : ℝ) * (s + t : ℝ)) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hadj : (∑ u : Fin s ⊕ Fin t, ∑ v : Fin s ⊕ Fin t,
      if G.Adj u v then (1 : ℝ) else 0) = 2 * (G.edgeFinset.card : ℝ) := by
    classical
    have hdeg (u : Fin s ⊕ Fin t) :
        (∑ v : Fin s ⊕ Fin t, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree,
        show G.neighborFinset u = Finset.univ.filter (G.Adj u) from by
          ext v; simp [mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    simp_rw [hdeg, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hdiag : (∑ u : Fin s ⊕ Fin t, ∑ v : Fin s ⊕ Fin t,
      if u = v then (1 : ℝ) else 0) = (s + t : ℝ) := by
    simp
  have hdist3 :
      (∑ u : Fin s ⊕ Fin t, ∑ v : Fin s ⊕ Fin t,
        if ∃ j₁ j₂ : Fin t, j₁ ≠ j₂ ∧ u = .inr j₁ ∧ v = .inr j₂ then (1 : ℝ) else 0) =
        (t : ℝ) * ((t : ℝ) - 1) := by
    rw [Fintype.sum_sum_type]
    have hinl : (∑ i : Fin s, ∑ v : Fin s ⊕ Fin t,
        if ∃ j₁ j₂ : Fin t, j₁ ≠ j₂ ∧ (Sum.inl i : Fin s ⊕ Fin t) = .inr j₁ ∧ v = .inr j₂
        then (1 : ℝ) else 0) = 0 := by
      simp
    have hinr : (∑ j₁ : Fin t, ∑ v : Fin s ⊕ Fin t,
        if ∃ a b : Fin t, a ≠ b ∧ (Sum.inr j₁ : Fin s ⊕ Fin t) = .inr a ∧ v = .inr b
        then (1 : ℝ) else 0) = (t : ℝ) * ((t : ℝ) - 1) := by
      have hrow (j₁ : Fin t) :
          (∑ v : Fin s ⊕ Fin t,
            if ∃ a b : Fin t, a ≠ b ∧ (Sum.inr j₁ : Fin s ⊕ Fin t) = .inr a ∧ v = .inr b
            then (1 : ℝ) else 0) = (t : ℝ) - 1 := by
        rw [Fintype.sum_sum_type]
        have h0 : (∑ _i : Fin s,
            if ∃ a b : Fin t, a ≠ b ∧ (Sum.inr j₁ : Fin s ⊕ Fin t) = .inr a ∧
              (Sum.inl _i : Fin s ⊕ Fin t) = .inr b then (1 : ℝ) else 0) = 0 := by simp
        have h1 : (∑ j₂ : Fin t,
            if ∃ a b : Fin t, a ≠ b ∧ (Sum.inr j₁ : Fin s ⊕ Fin t) = .inr a ∧
              (Sum.inr j₂ : Fin s ⊕ Fin t) = .inr b then (1 : ℝ) else 0) =
              ∑ j₂ : Fin t, if j₁ ≠ j₂ then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          simp only [Sum.inr.injEq]
          by_cases hne : j₁ = j₂
          · subst hne; simp
          · simp [hne]
        have hsum_nat : (∑ j₂ : Fin t, if j₁ ≠ j₂ then (1 : ℕ) else 0) = t - 1 := by
          rw [← Finset.card_filter,
            show Finset.univ.filter (fun j₂ : Fin t ↦ j₁ ≠ j₂) = Finset.univ.erase j₁ from by
              ext x; simp [ne_comm],
            Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
        have hcast : (∑ j₂ : Fin t, if j₁ ≠ j₂ then (1 : ℝ) else 0) = ((t - 1 : ℕ) : ℝ) := by
          rw [← hsum_nat, Nat.cast_sum]
          exact Finset.sum_congr rfl fun j₂ _ ↦ by split_ifs <;> simp
        rw [h0, zero_add, h1, hcast]
        rcases t with _ | t'
        · exact j₁.elim0
        · simp [Nat.cast_add]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hinl, zero_add, hinr]
  rw [hconst, hadj, hdiag, hdist3]
  ring

private lemma sum_sq_dist_coneCliquesGraph {k : ℕ} (ns : Fin k → ℕ) :
    (∑ u : Option (Σ i : Fin k, Fin (ns i)),
      ∑ v : Option (Σ i : Fin k, Fin (ns i)),
        ((coneCliquesGraph ns).dist u v : ℝ) ^ 2) =
      4 * (((1 + ∑ i : Fin k, ns i : ℕ) : ℝ) *
          (((1 + ∑ i : Fin k, ns i : ℕ) : ℝ) - 1)) -
        6 * ((coneCliquesGraph ns).edgeFinset.card : ℝ) := by
  let H := coneCliquesGraph ns
  have hsq : ∀ (u v : Option (Σ i : Fin k, Fin (ns i))),
      (H.dist u v : ℝ) ^ 2 =
        4 - 3 * (if H.Adj u v then (1 : ℝ) else 0) - 4 * (if u = v then (1 : ℝ) else 0) := by
    rintro (_ | p) (_ | q)
    · rw [dist_coneCliquesGraph_none_none]; simp [H]
    · rw [dist_coneCliquesGraph_none_some]; simp [H]; norm_num
    · rw [dist_coneCliquesGraph_some_none]; simp [H]; norm_num
    · rw [dist_coneCliquesGraph_some_some]
      by_cases hpq : p = q
      · subst hpq; simp [H]
      · by_cases hp1 : p.1 = q.1
        · simp [H, hpq, hp1]; norm_num
        · simp [H, hpq, hp1]; norm_num
  change (∑ u : Option (Σ i : Fin k, Fin (ns i)),
      ∑ v : Option (Σ i : Fin k, Fin (ns i)), (H.dist u v : ℝ) ^ 2) =
    4 * (((1 + ∑ i : Fin k, ns i : ℕ) : ℝ) *
        (((1 + ∑ i : Fin k, ns i : ℕ) : ℝ) - 1)) -
      6 * (H.edgeFinset.card : ℝ)
  simp_rw [hsq, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  have hconst : (∑ _u : Option (Σ i : Fin k, Fin (ns i)),
      ∑ _v : Option (Σ i : Fin k, Fin (ns i)), (4 : ℝ)) =
      4 * (((1 + ∑ i : Fin k, ns i : ℕ) : ℝ) * ((1 + ∑ i : Fin k, ns i : ℕ) : ℝ)) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hadj : (∑ u : Option (Σ i : Fin k, Fin (ns i)),
      ∑ v : Option (Σ i : Fin k, Fin (ns i)), if H.Adj u v then (1 : ℝ) else 0) =
      2 * (H.edgeFinset.card : ℝ) := by
    classical
    have hdeg (u : Option (Σ i : Fin k, Fin (ns i))) :
        (∑ v : Option (Σ i : Fin k, Fin (ns i)), if H.Adj u v then (1 : ℝ) else 0) =
          (H.degree u : ℝ) := by
      rw [← H.card_neighborFinset_eq_degree,
        show H.neighborFinset u = Finset.univ.filter (H.Adj u) from by
          ext v; simp [mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    simp_rw [hdeg, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hdiag : (∑ u : Option (Σ i : Fin k, Fin (ns i)),
      ∑ v : Option (Σ i : Fin k, Fin (ns i)), if u = v then (1 : ℝ) else 0) =
      ((1 + ∑ i : Fin k, ns i : ℕ) : ℝ) := by
    simp [Nat.add_comm]
  rw [hconst, hadj, hdiag]
  push_cast
  ring

/-- Canonical `starGraph (0 : Fin 7) ↪g coneCliquesGraph ns` whenever `6 ≤ k` and
`∀ i, 1 ≤ ns i`. -/
private def coneCliques_star_embedding {k : ℕ} (ns : Fin k → ℕ) (hk6 : 6 ≤ k)
    (hns : ∀ i, 1 ≤ ns i) : starGraph (0 : Fin 7) ↪g coneCliquesGraph ns where
  toFun
  | ⟨0, _⟩ => none
  | ⟨i + 1, hi⟩ => some ⟨⟨i, by omega⟩, ⟨0, hns ⟨i, by omega⟩⟩⟩
  inj' a b hab := by
    rcases a with ⟨_ | i, hi⟩ <;> rcases b with ⟨_ | j, hj⟩
    · rfl
    · simp at hab
    · simp at hab
    · simp only [Option.some.injEq, Sigma.mk.inj_iff] at hab
      ext
      have hi' : (⟨i, by omega⟩ : Fin k).1 = (⟨j, by omega⟩ : Fin k).1 := congrArg Fin.val hab.1
      simpa using hi'
  map_rel_iff' {a b} := by
    rcases a with ⟨_ | i, hi⟩ <;> rcases b with ⟨_ | j, hj⟩
    · simp
    · constructor
      · intro _
        rw [starGraph_adj]
        exact ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
      · intro _
        exact coneCliquesGraph_adj_none_some ns _
    · constructor
      · intro _
        rw [starGraph_adj]
        exact ⟨by simp [Fin.ext_iff], Or.inr rfl⟩
      · intro _
        exact coneCliquesGraph_adj_some_none ns _
    · constructor
      · intro h
        change (coneCliquesGraph ns).Adj (some _) (some _) at h
        rw [coneCliquesGraph_adj_some_some] at h
        exfalso
        apply h.1
        have heq : (⟨i, by omega⟩ : Fin k) = ⟨j, by omega⟩ := h.2
        have hij : i = j := congrArg Fin.val heq
        subst hij
        rfl
      · intro h
        rw [starGraph_adj] at h
        rcases h.2 with h0 | h0 <;> simp [Fin.ext_iff] at h0

/-- For `2 ≤ t ≤ s`, `2 ≤ k`, and `∀ i, 1 ≤ ns i`, `cliquePendantGraph s t ht` and
`coneCliquesGraph ns` are never distance-cospectral. -/
theorem not_areDistCospectral_cliquePendantGraph_coneCliquesGraph {s t k : ℕ}
    (ht : t ≤ s) (ht2 : 2 ≤ t) (hk2 : 2 ≤ k) (ns : Fin k → ℕ) (hns : ∀ i, 1 ≤ ns i) :
    ¬ AreDistCospectral (cliquePendantGraph s t ht) (coneCliquesGraph ns) := by
  intro hcos
  have hcard : s + t = 1 + ∑ i : Fin k, ns i := by
    have hc := hcos.card_eq
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma] at hc
    omega
  have hsum_sq :
      (∑ u : Fin s ⊕ Fin t, ∑ v : Fin s ⊕ Fin t,
          ((cliquePendantGraph s t ht).dist u v : ℝ) ^ 2) =
        ∑ u : Option (Σ i : Fin k, Fin (ns i)),
          ∑ v : Option (Σ i : Fin k, Fin (ns i)),
            ((coneCliquesGraph ns).dist u v : ℝ) ^ 2 := by
    rw [← sum_sq_distEigenvalues_eq_sum_sq_dist, ← sum_sq_distEigenvalues_eq_sum_sq_dist]
    exact Fintype.sum_equiv (finCongr hcos.card_eq) _ _ fun i ↦ by
      rw [hcos.distEigenvalues_eq i]; rfl
  rw [sum_sq_dist_cliquePendantGraph ht, sum_sq_dist_coneCliquesGraph ns] at hsum_sq
  have hcardR : (s : ℝ) + t = ((1 + ∑ i : Fin k, ns i : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [hcardR] at hsum_sq
  have h6Z :
      6 * (((cliquePendantGraph s t ht).edgeFinset.card : ℤ) -
        ((coneCliquesGraph ns).edgeFinset.card : ℤ)) = 5 * (t : ℤ) * ((t : ℤ) - 1) := by
    have h6R :
        6 * (((cliquePendantGraph s t ht).edgeFinset.card : ℝ) -
          ((coneCliquesGraph ns).edgeFinset.card : ℝ)) = 5 * (t : ℝ) * ((t : ℝ) - 1) := by
      linarith
    exact_mod_cast h6R
  have hdiv6 : 6 ∣ t * (t - 1) := by
    have h5Z : 6 ∣ 5 * ((t : ℤ) * ((t : ℤ) - 1)) :=
      ⟨((cliquePendantGraph s t ht).edgeFinset.card : ℤ) -
        ((coneCliquesGraph ns).edgeFinset.card : ℤ), by linarith⟩
    have hZ6 : 6 ∣ (t : ℤ) * ((t : ℤ) - 1) :=
      (by decide : IsCoprime (6 : ℤ) 5).dvd_of_dvd_mul_left h5Z
    have hnat_eq : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    rw [← hnat_eq] at hZ6
    exact Int.ofNat_dvd.mp hZ6
  have hchar : distCharpoly (cliquePendantGraph s t ht) ℝ = distCharpoly (coneCliquesGraph ns) ℝ :=
    (areDistCospectral_iff_distCharpoly_eq _ _).mp hcos
  have hmult := congrArg (Polynomial.rootMultiplicity (-1 : ℝ)) hchar
  rw [rootMultiplicity_neg_one_cliquePendantGraph ht ht2,
    rootMultiplicity_neg_one_distCharpoly_coneCliquesGraph hk2 hns ℝ] at hmult
  have hsum_ge : k ≤ ∑ i : Fin k, ns i := by
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, ns i := Finset.sum_le_sum fun i _ ↦ hns i
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hsub_zero : (∑ i : Fin k, ns i) - k = 0 := by omega
    have hsum_eq_k : ∑ i : Fin k, ns i = k := by omega
    have hall_one : ∀ i : Fin k, ns i = 1 := by
      intro i
      by_contra hi
      have hgt : 2 ≤ ns i := Nat.succ_le_of_lt (lt_of_le_of_ne (hns i) (Ne.symm hi))
      have hsum_gt : k < ∑ j : Fin k, ns j := by
        have hk_sum : k = 1 + ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by
          calc
            k = ∑ _j : Fin k, (1 : ℕ) := by simp
            _ = 1 + ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) :=
              (Finset.add_sum_erase Finset.univ (fun _ ↦ (1 : ℕ)) (Finset.mem_univ i)).symm
        have hle_tail : ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) ≤ ∑ j ∈ Finset.univ.erase i, ns j :=
          Finset.sum_le_sum fun j _ ↦ hns j
        have hlt_sum : 1 + ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) <
            ns i + ∑ j ∈ Finset.univ.erase i, ns j := by omega
        calc
          k = 1 + ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := hk_sum
          _ < ns i + ∑ j ∈ Finset.univ.erase i, ns j := hlt_sum
          _ = ∑ j : Fin k, ns j :=
            Finset.add_sum_erase Finset.univ ns (Finset.mem_univ i)
      omega
    have hq_m2 : (coneCliquesQuotientPoly ns ℝ).eval (-2 : ℝ) = 0 := by
      rw [eval_coneCliquesQuotientPoly]
      have hprod : (∏ i : Fin k, ((-2 : ℝ) + (ns i : ℝ) + 1)) = 0 := by
        let i0 : Fin k := ⟨0, by omega⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        rw [hall_one i0]; norm_num
      have hsum :
          (∑ i : Fin k, (ns i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, ((-2 : ℝ) + (ns j : ℝ) + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        let i' : Fin k := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hne : i' ≠ i := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [i'] at hv
          split_ifs at hv with h0 <;> omega
        have hprod0 : ∏ j ∈ Finset.univ.erase i, ((-2 : ℝ) + (ns j : ℝ) + 1) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i'⟩) ?_
          rw [hall_one i']; norm_num
        rw [hprod0, mul_zero]
      rw [hprod, hsum]; ring
    have hchar_m2 := congrArg (Polynomial.eval (-2 : ℝ)) hchar
    rw [distCharpoly_cliquePendantGraph_eq t (by omega) ℝ,
      distCharpoly_coneCliquesGraph hns ℝ, hsub_zero, pow_zero, one_mul, Polynomial.eval_mul,
      hq_m2] at hchar_m2
    have hq1 : ((Polynomial.X ^ 2 + 4 * Polynomial.X + 2 : ℝ[X]) ^ (t - 1)).eval (-2) ≠ 0 := by
      rw [Polynomial.eval_pow]
      exact pow_ne_zero _ (by norm_num)
    have hquad0 : (cliquePendantQuadPoly t ℝ).eval (-2) = 0 :=
      (mul_eq_zero.mp hchar_m2).resolve_left hq1
    rw [cliquePendantQuadPoly_eval] at hquad0
    have htZ : ((t : ℤ) - 3) ^ 2 = 7 := by
      have htR : ((t : ℝ) - 3) ^ 2 = 7 := by linarith
      exact_mod_cast htR
    rcases le_or_gt ((t : ℤ) - 3) 2 with hle2 | hgt2
    · rcases hle2.eq_or_lt with h2 | hlt2
      · rw [h2] at htZ; norm_num at htZ
      · have hgt3 : -3 ≤ (t : ℤ) - 3 := by
          have : (0 : ℤ) ≤ t := Nat.cast_nonneg t
          linarith
        interval_cases h : (t : ℤ) - 3 <;> norm_num at htZ
    · have hge3 : 3 ≤ (t : ℤ) - 3 := by
        linarith
      nlinarith
  · have hk_eq : k = 2 * t := by omega
    by_cases hk6 : 6 ≤ k
    · have hsec_cp :
          distEigenvalues (cliquePendantGraph s t hlt.le) ⟨1, by simp; omega⟩ = Real.sqrt 2 - 2 :=
        second_distEigenvalue_cliquePendantGraph hlt.le ht2
      have hsec_cc :
          distEigenvalues (coneCliquesGraph ns) ⟨1, by simp; omega⟩ = Real.sqrt 2 - 2 := by
        have heq := hcos.distEigenvalues_eq ⟨1, by simp; omega⟩
        rw [hsec_cp] at heq
        have hidx : (⟨1, by simp; omega⟩ :
            Fin (Fintype.card (Option (Σ i : Fin k, Fin (ns i))))) =
            Fin.cast hcos.card_eq ⟨1, by simp; omega⟩ := Fin.ext rfl
        rw [hidx, ← heq]
      have hdiam : (starGraph (0 : Fin 7)).diam ≤ 2 := by
        obtain ⟨u, v, huv⟩ := (starGraph (0 : Fin 7)).exists_dist_eq_diam
        rw [← huv, dist_starGraph_fin_seven]
        split_ifs <;> omega
      have hle_star := second_distEigenvalue_le_of_embedding_diam_le_two
        (connected_starGraph 0) hdiam (by simp) (coneCliques_star_embedding ns hk6 hns)
      have hgt_star := second_distEigenvalue_starGraph_fin_seven_gt
      linarith
    · have ht_eq : t = 2 := by omega
      subst ht_eq
      norm_num at hdiv6

/-- No graph in $\mathbb{K}_s^t$ (`Papers.arxiv_1504_04225.InCliquePendantFamily`) is
distance-cospectral to any graph in $\mathbb{K}_n^{n_1,\ldots,n_k}$
(`Papers.arxiv_1504_04225.InConeCliquesFamily`). -/
theorem not_areDistCospectral_of_inCliquePendantFamily_of_inConeCliquesFamily {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : InCliquePendantFamily G) (hH : InConeCliquesFamily H) :
    ¬ AreDistCospectral G H := by
  intro hcos
  rcases hG with ⟨s, t, ht, ht2, ⟨isoG⟩⟩
  rcases hH with ⟨k, ns, hk2, hns, ⟨isoH⟩⟩
  have hcos' : AreDistCospectral (cliquePendantGraph s t ht) (coneCliquesGraph ns) :=
    (Iso.areDistCospectral isoG.symm).trans (hcos.trans (Iso.areDistCospectral isoH))
  exact not_areDistCospectral_cliquePendantGraph_coneCliquesGraph ht ht2 hk2 ns hns hcos'

end CrossFamilyNonCospectrality

section MainTheorem

/-- Every connected finite simple graph `G` on `2 ≤ |V|` vertices with
$\lambda_2(D(G)) \le \frac{17 - \sqrt{329}}{2}$ is determined by its distance spectrum. -/
theorem Connected.isDeterminedByDistSpectrum_of_second_distEigenvalue_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold) :
    IsDeterminedByDistSpectrum G := by
  rcases Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le hG hV hle
    with
    rfl | hcp | hcc
  · exact isDeterminedByDistSpectrum_top
  · intro W _ _ H hH hcos
    have hW : 2 ≤ Fintype.card W := hcos.card_eq ▸ hV
    have hleH : distEigenvalues H ⟨1, hW⟩ ≤ secondDistThreshold := by
      have heq := hcos.distEigenvalues_eq ⟨1, hV⟩
      rw [← show ((⟨1, hV⟩ : Fin (Fintype.card V)).cast hcos.card_eq) = ⟨1, hW⟩ from rfl, ← heq]
      exact hle
    rcases Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le hH hW
      hleH with
      rfl | hHcp | hHcc
    · obtain ⟨e⟩ := isDeterminedByDistSpectrum_top.iso_of_areDistCospectral hG hcos.symm
      rcases hcp with ⟨s, t, ht, ht2, ⟨isoG⟩⟩
      let iso : cliquePendantGraph s t ht ≃g (⊤ : SimpleGraph W) := isoG.symm.trans e.symm
      have heig := congrFun (Iso.distEigenvalues_eq iso) ⟨1, by simp; omega⟩
      have heigW : distEigenvalues (⊤ : SimpleGraph W)
          (finCongr (Fintype.card_congr iso.toEquiv) ⟨1, by simp; omega⟩) = -1 :=
        second_distEigenvalue_top hW
      rw [second_distEigenvalue_cliquePendantGraph ht ht2, Function.comp_apply, heigW] at heig
      have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    · by_contra hni
      exact not_areDistCospectral_of_not_iso_inCliquePendantFamily hcp hHcp hni hcos
    · exact False.elim (not_areDistCospectral_of_inCliquePendantFamily_of_inConeCliquesFamily
        hcp hHcc hcos)
  · intro W _ _ H hH hcos
    have hW : 2 ≤ Fintype.card W := hcos.card_eq ▸ hV
    have hleH : distEigenvalues H ⟨1, hW⟩ ≤ secondDistThreshold := by
      have heq := hcos.distEigenvalues_eq ⟨1, hV⟩
      rw [← show ((⟨1, hV⟩ : Fin (Fintype.card V)).cast hcos.card_eq) = ⟨1, hW⟩ from rfl, ← heq]
      exact hle
    rcases Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le hH hW
      hleH with
      rfl | hHcp | hHcc
    · obtain ⟨e⟩ := isDeterminedByDistSpectrum_top.iso_of_areDistCospectral hG hcos.symm
      rcases hcc with ⟨k, ns, hk2, hns, ⟨isoG⟩⟩
      let c : coneCliquesGraph ns ≃g (⊤ : SimpleGraph W) := isoG.symm.trans e.symm
      let x : Option (Σ i : Fin k, Fin (ns i)) := some ⟨⟨0, by omega⟩, ⟨0, hns ⟨0, by omega⟩⟩⟩
      let y : Option (Σ i : Fin k, Fin (ns i)) := some ⟨⟨1, by omega⟩, ⟨0, hns ⟨1, by omega⟩⟩⟩
      have hnadj : ¬ (⊤ : SimpleGraph W).Adj (c x) (c y) := by
        rw [c.map_rel_iff]
        exact coneCliquesGraph_adj_some_mk_of_ne ns (by simp [Fin.ext_iff]) _ _
      have hadj : (⊤ : SimpleGraph W).Adj (c x) (c y) := by
        rw [top_adj]
        exact c.injective.ne (by simp [x, y, Fin.ext_iff])
      exact False.elim (hnadj hadj)
    · exact False.elim (not_areDistCospectral_of_inCliquePendantFamily_of_inConeCliquesFamily
        hHcp hcc hcos.symm)
    · by_contra hni
      exact not_areDistCospectral_of_not_iso_inConeCliquesFamily hcc hHcc hni hcos

end MainTheorem

section IntendedDomainNonVacuity

private example :
    (cliquePendantGraph 2 2 le_rfl).Connected ∧
      InCliquePendantFamily (cliquePendantGraph 2 2 le_rfl) ∧
      distEigenvalues (cliquePendantGraph 2 2 le_rfl) ⟨1, by simp⟩ ≤ secondDistThreshold ∧
      IsDeterminedByDistSpectrum (cliquePendantGraph 2 2 le_rfl) := by
  have hconn := connected_cliquePendantGraph (s := 2) (t := 2) le_rfl (by decide)
  have hmem : InCliquePendantFamily (cliquePendantGraph 2 2 le_rfl) :=
    ⟨2, 2, le_rfl, le_rfl, ⟨.refl⟩⟩
  have hle :
      distEigenvalues (cliquePendantGraph 2 2 le_rfl) ⟨1, by simp⟩ ≤ secondDistThreshold := by
    rw [second_distEigenvalue_cliquePendantGraph le_rfl le_rfl]
    exact sqrt_two_sub_two_lt_secondDistThreshold.le
  exact ⟨hconn, hmem, hle, Connected.isDeterminedByDistSpectrum_of_second_distEigenvalue_le hconn _
    hle⟩

private example :
    (cliquePendantGraph 3 2 (by decide)).Connected ∧
      InCliquePendantFamily (cliquePendantGraph 3 2 (by decide)) ∧
      distEigenvalues (cliquePendantGraph 3 2 (by decide)) ⟨1, by simp⟩ ≤ secondDistThreshold ∧
      IsDeterminedByDistSpectrum (cliquePendantGraph 3 2 (by decide)) := by
  have hconn := connected_cliquePendantGraph (s := 3) (t := 2) (by decide) (by decide)
  have hmem : InCliquePendantFamily (cliquePendantGraph 3 2 (by decide)) :=
    ⟨3, 2, by decide, le_rfl, ⟨.refl⟩⟩
  have hle :
      distEigenvalues (cliquePendantGraph 3 2 (by decide)) ⟨1, by simp⟩ ≤ secondDistThreshold := by
    rw [second_distEigenvalue_cliquePendantGraph (by decide) le_rfl]
    exact sqrt_two_sub_two_lt_secondDistThreshold.le
  exact ⟨hconn, hmem, hle, Connected.isDeterminedByDistSpectrum_of_second_distEigenvalue_le hconn _
    hle⟩

private example :
    (coneCliquesGraph ![1, 1]).Connected ∧
      InConeCliquesFamily (coneCliquesGraph ![1, 1]) ∧
      distEigenvalues (coneCliquesGraph ![1, 1]) ⟨1, by decide⟩ ≤ secondDistThreshold ∧
      IsDeterminedByDistSpectrum (coneCliquesGraph ![1, 1]) := by
  have hconn := connected_coneCliquesGraph ![1, 1]
  have hmem : InConeCliquesFamily (coneCliquesGraph ![1, 1]) :=
    ⟨2, ![1, 1], le_rfl, fun i ↦ by fin_cases i <;> simp, ⟨.refl⟩⟩
  have hle : distEigenvalues (coneCliquesGraph ![1, 1]) ⟨1, by decide⟩ ≤ secondDistThreshold := by
    let e : pathGraph 3 ≃g coneCliquesGraph ![1, 1] :=
      { toFun := fun
          | 0 => some ⟨0, ⟨0, by decide⟩⟩
          | 1 => none
          | 2 => some ⟨1, ⟨0, by decide⟩⟩
        invFun := fun
          | none => 1
          | some ⟨0, _⟩ => 0
          | some ⟨1, _⟩ => 2
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun
          | none => rfl
          | some ⟨i, a⟩ => by fin_cases i <;> fin_cases a <;> rfl
        map_rel_iff' := fun {a b} ↦ by
          fin_cases a <;> fin_cases b <;> decide }
    have heig := congrFun (Iso.distEigenvalues_eq e) ⟨1, by simp⟩
    have heq : distEigenvalues (coneCliquesGraph ![1, 1]) ⟨1, by decide⟩ = 1 - Real.sqrt 3 := by
      have := second_distEigenvalue_pathGraph_three
      simpa using heig.symm.trans this
    rw [heq]
    have hsq3 : 1.73 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith [lt_secondDistThreshold]
  exact ⟨hconn, hmem, hle, Connected.isDeterminedByDistSpectrum_of_second_distEigenvalue_le hconn _
    hle⟩

private example :
    (coneCliquesGraph ![2, 1]).Connected ∧ InConeCliquesFamily (coneCliquesGraph ![2, 1]) :=
  ⟨connected_coneCliquesGraph ![2, 1],
    ⟨2, ![2, 1], le_rfl, fun i ↦ by fin_cases i <;> simp, ⟨.refl⟩⟩⟩

end IntendedDomainNonVacuity

end Papers.arxiv_1504_04225
