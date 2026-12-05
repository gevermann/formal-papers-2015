module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco A. Servedio, Li-Yang Tan, and John
   Wright, "Adaptivity Helps for Testing Juntas", lipics-ccc-2015-264, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.264. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_264.Concentration
public import Papers.lipics_ccc_2015_264.Distributions
public import Papers.lipics_ccc_2015_264.Isoperimetry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem (Theorem 1.1) for "Adaptivity Helps for Testing Juntas"

Combines Yao's minimax reduction (`Distributions.yao_minimax_junta`), directional saturation
isoperimetry (`Isoperimetry.unsaturated_card_ge`), the good vertex ordering
(`Isoperimetry.prop_2_13`), the mixture bound (`Distributions.lem_2_7`), and concentration of
`Ã(y)` (`Concentration.prop_2_8_eta`) to prove Theorem 1.1 (`theorem_1_1_concrete`, `theorem_1_1`),
together with an unconditional non-vacuity witness (`nonvacuity_testsJuntas`) and a Case-1
counterexample at `c < 0` (`theorem_1_1_c_neg_pole`).
-/

public section
noncomputable section

open Finset
open scoped BigOperators unitInterval

namespace Papers.lipics_ccc_2015_264

private lemma pmfTVDist_queryResponsePMF_comp_equiv {m q : ℕ}
    (μ ν : PMF ((Fin m → Bool) → Bool)) (v : Fin q → (Fin m → Bool)) (e : Fin q ≃ Fin q) :
    InformationTheory.pmfTVDist (queryResponsePMF μ (v ∘ e)) (queryResponsePMF ν (v ∘ e)) =
      InformationTheory.pmfTVDist (queryResponsePMF μ v) (queryResponsePMF ν v) := by
  classical
  rw [InformationTheory.pmfTVDist_def, InformationTheory.pmfTVDist_def]
  congr 1
  let φ : (Fin q → Bool) ≃ (Fin q → Bool) :=
    { toFun := fun y j ↦ y (e.symm j)
      invFun := fun z j ↦ z (e j)
      left_inv := fun y ↦ by ext j; simp
      right_inv := fun z ↦ by ext j; simp }
  refine Fintype.sum_equiv φ _ _ fun y ↦ ?_
  have hmem : ∀ (ρ : PMF ((Fin m → Bool) → Bool)),
      (queryResponsePMF ρ (v ∘ e) y).toReal = (queryResponsePMF ρ v (φ y)).toReal := fun ρ ↦ by
    rw [queryResponsePMF_apply_toReal, queryResponsePMF_apply_toReal]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have heq : (y = fun j ↦ f ((v ∘ e) j)) ↔ (φ y = fun j ↦ f (v j)) := by
      constructor
      · intro h; ext j; have hj := congrFun h (e.symm j); simpa [φ] using hj
      · intro h; ext j; have hj := congrFun h (e j); simpa [φ] using hj
    by_cases h1 : (y = fun j ↦ f ((v ∘ e) j))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (heq.mp h1) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd (heq.mpr h) h1]
  rw [hmem μ, hmem ν]

private lemma pmfTVDist_dYesMixture_dNo_le_of_concentration {k q : ℕ} (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (U : Finset (Fin (k + 1))) (hU : U.Nonempty)
    (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hconc : 1 - η ≤ ∑ y : Fin q → Bool,
      if tildeA k p U hU v y ∈ Set.Icc (1 - η) (1 + η) then
        (productCoinPMF (fun _ ↦ p) y).toReal else 0) :
    InformationTheory.pmfTVDist
        (queryResponsePMF (dYesMixture k p U hU) v) (queryResponsePMF (dNo k p) v) ≤
      1 - (1 - η) ^ 2 := by
  classical
  let A : (Fin q → Bool) → ℝ := fun y ↦ (queryResponsePMF (dYesMixture k p U hU) v y).toReal
  let W : (Fin q → Bool) → ℝ := fun y ↦ (queryResponsePMF (dNo k p) v y).toReal
  have hW_eq : ∀ y, W y = (productCoinPMF (fun _ ↦ p) y).toReal := fun y ↦ by
    dsimp only [W]
    rw [dNo_queryResponsePMF_eq_wtEps k q p v hv y, productCoinPMF_const_toReal]
  have hW_pos : ∀ y, 0 < W y := fun y ↦ by
    dsimp only [W]
    rw [dNo_queryResponsePMF_eq_wtEps k q p v hv y, wtEps_eq_prod]
    exact Finset.prod_pos fun j _ ↦ by split_ifs <;> linarith
  have hA_sum : ∑ y : Fin q → Bool, A y = 1 := Cslib.Probability.PMF.sum_toReal _
  have hW_sum : ∑ y : Fin q → Bool, W y = 1 := Cslib.Probability.PMF.sum_toReal _
  have htv_min : InformationTheory.pmfTVDist
      (queryResponsePMF (dYesMixture k p U hU) v) (queryResponsePMF (dNo k p) v) =
      1 - ∑ y : Fin q → Bool, min (A y) (W y) := by
    rw [InformationTheory.pmfTVDist_def]
    have hterm : ∀ y : Fin q → Bool, |A y - W y| = A y + W y - 2 * min (A y) (W y) := fun y ↦ by
      rcases le_total (A y) (W y) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
    calc 1 / 2 * ∑ y : Fin q → Bool, |A y - W y|
        = 1 / 2 * ∑ y : Fin q → Bool, (A y + W y - 2 * min (A y) (W y)) :=
          congrArg _ (Finset.sum_congr rfl fun y _ ↦ hterm y)
      _ = 1 / 2 * ((∑ y, A y + ∑ y, W y) - 2 * ∑ y, min (A y) (W y)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 - ∑ y, min (A y) (W y) := by rw [hA_sum, hW_sum]; ring
  have hmin_ge : (1 - η) ^ 2 ≤ ∑ y : Fin q → Bool, min (A y) (W y) := by
    let G : Finset (Fin q → Bool) :=
      Finset.univ.filter fun y ↦ tildeA k p U hU v y ∈ Set.Icc (1 - η) (1 + η)
    have hsub : ∑ y ∈ G, (1 - η) * W y ≤ ∑ y : Fin q → Bool, min (A y) (W y) := by
      refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun y ↦
          le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have hy' : tildeA k p U hU v y ∈ Set.Icc (1 - η) (1 + η) := (Finset.mem_filter.mp hy).2
      have hW_wt : W y = wtEps p y := by
        dsimp only [W]; exact dNo_queryResponsePMF_eq_wtEps k q p v hv y
      have hA_eq : A y = tildeA k p U hU v y * W y := by
        dsimp only [A]
        rw [tildeA_eq_div, hW_wt, div_mul_cancel₀ _ (by rw [← hW_wt]; exact (hW_pos y).ne')]
      have hA_ge : (1 - η) * W y ≤ A y := by
        rw [hA_eq]; exact mul_le_mul_of_nonneg_right hy'.1 (hW_pos y).le
      have hW_ge : (1 - η) * W y ≤ W y :=
        mul_le_of_le_one_left (hW_pos y).le (by linarith)
      exact le_min hA_ge hW_ge
    have hG_ge : (1 - η) ^ 2 ≤ ∑ y ∈ G, (1 - η) * W y := by
      rw [← Finset.mul_sum]
      have hsumG : 1 - η ≤ ∑ y ∈ G, W y := by
        calc 1 - η ≤ ∑ y : Fin q → Bool,
              if tildeA k p U hU v y ∈ Set.Icc (1 - η) (1 + η) then
                (productCoinPMF (fun _ ↦ p) y).toReal else 0 := hconc
          _ = ∑ y : Fin q → Bool, if y ∈ G then W y else 0 := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp [G, hW_eq]
          _ = ∑ y ∈ G, W y := by simp
      calc (1 - η) ^ 2 = (1 - η) * (1 - η) := sq (1 - η)
        _ ≤ (1 - η) * ∑ y ∈ G, W y := mul_le_mul_of_nonneg_left hsumG (by linarith)
    exact hG_ge.trans hsub
  rw [htv_min]; linarith

private lemma exists_nat_exp_ge_six_mul_sq :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 6 * (k : ℝ) ^ 2 < (2 : ℝ) ^ k := by
  refine ⟨10, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast hm
    have hstep : 6 * ((m : ℝ) + 1) ^ 2 ≤ 2 * (6 * (m : ℝ) ^ 2) := by nlinarith
    calc 6 * ((m + 1 : ℕ) : ℝ) ^ 2 = 6 * ((m : ℝ) + 1) ^ 2 := by push_cast; ring
      _ ≤ 2 * (6 * (m : ℝ) ^ 2) := hstep
      _ < 2 * (2 : ℝ) ^ m := by linarith
      _ = (2 : ℝ) ^ (m + 1) := by rw [pow_succ']

private lemma div_sub_le_of_sub_le {u k : ℕ} (hu : u ≤ k + 1)
    (h : ((k + 1 - u : ℕ) : ℝ) ≤ 0.05 * (k : ℝ)) :
    1 - (u : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 0.05 := by
  have h1 : 1 - (u : ℝ) / ((k + 1 : ℕ) : ℝ) =
      ((k + 1 - u : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hu]; field_simp
  rw [h1, div_le_iff₀ (by positivity)]
  calc ((k + 1 - u : ℕ) : ℝ) ≤ 0.05 * (k : ℝ) := h
    _ ≤ 0.05 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith

private lemma logb_sq_le_rpow {k : ℕ} {c : ℝ} (hc1 : c < 1) (hk1 : 1 ≤ (k : ℝ))
    (hK3 : Real.exp ((1 / ((1 - c) / 80)) * Real.log (1 / (((1 - c) / 80) * Real.log 2))) ≤
      (k : ℝ)) :
    (Real.logb 2 (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ ((1 - c) / 20) := by
  let a' : ℝ := (1 - c) / 80
  have ha'_pos : 0 < a' := div_pos (sub_pos.mpr hc1) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos : (0 : ℝ) < k := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos a')
  rw [Real.log_rpow hk_pos] at h1
  have hlog_le : Real.logb 2 (k : ℝ) ≤ (k : ℝ) ^ a' / (a' * Real.log 2) := by
    rw [Real.logb, div_le_div_iff₀ hlog2_pos (mul_pos ha'_pos hlog2_pos)]
    calc Real.log (k : ℝ) * (a' * Real.log 2) = (a' * Real.log (k : ℝ)) * Real.log 2 := by ring
      _ ≤ ((k : ℝ) ^ a' - 1) * Real.log 2 := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
      _ ≤ (k : ℝ) ^ a' * Real.log 2 := by linarith
  have hka' : 1 / (a' * Real.log 2) ≤ (k : ℝ) ^ a' := by
    have h1_nn : (0 : ℝ) < 1 / (a' * Real.log 2) := by positivity
    calc 1 / (a' * Real.log 2)
        = Real.exp (Real.log (1 / (a' * Real.log 2))) := (Real.exp_log h1_nn).symm
      _ = (Real.exp ((1 / a') * Real.log (1 / (a' * Real.log 2)))) ^ a' := by
            rw [← Real.exp_mul]; congr 1; field_simp [ha'_pos.ne']
      _ ≤ (k : ℝ) ^ a' := Real.rpow_le_rpow (Real.exp_pos _).le hK3 ha'_pos.le
  have hlog_nn : 0 ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg (by norm_num) hk1
  have hmul : Real.logb 2 (k : ℝ) ≤ (k : ℝ) ^ a' * (k : ℝ) ^ a' := by
    calc Real.logb 2 (k : ℝ) ≤ (k : ℝ) ^ a' * (1 / (a' * Real.log 2)) := by
          simpa [div_eq_mul_inv] using hlog_le
      _ ≤ (k : ℝ) ^ a' * (k : ℝ) ^ a' := mul_le_mul_of_nonneg_left hka' (by positivity)
  have hsq := pow_le_pow_left₀ hlog_nn hmul 2
  calc (Real.logb 2 (k : ℝ)) ^ 2
      ≤ ((k : ℝ) ^ a' * (k : ℝ) ^ a') ^ 2 := hsq
    _ = ((k : ℝ) ^ (a' + a')) ^ 2 := by rw [← Real.rpow_add hk_pos]
    _ = (k : ℝ) ^ ((1 - c) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
        congr 1; dsimp only [a']; push_cast; ring

private lemma prec_dirs_lt_two_logb {k q' : ℕ} (hk1 : 1 < k)
    (hlogk20 : 20 ≤ Real.logb 2 (k : ℝ)) {c : ℝ} (hc0 : 0 ≤ c)
    (Q : Finset (Fin (k + 1) → Bool)) (hQ_card : Q.card = q')
    (hq_bound : (q' : ℝ) * (2 * Real.logb 2 (k : ℝ)) ≤ (k : ℝ) ^ ((7 - c) / 6))
    (U : Finset (Fin (k + 1))) (eQ : Fin Q.card ≃ Q)
    (heQ : ∀ j : Fin Q.card, (Finset.univ.filter fun j' : Fin Q.card ↦
      j' < j ∧ (SimpleGraph.hypercubeGraph (k + 1)).Adj (eQ j').1 (eQ j).1).card ≤
      Nat.floor (Real.logb 2 (Q.card : ℝ))) :
    ∀ j : Fin q', ((precedingDirs U
      (fun j ↦ (eQ ((Fin.castOrderIso hQ_card.symm) j)).1) j).card : ℝ) <
      2 * Real.logb 2 (k : ℝ) := by
  classical
  let eq_perm : Fin q' ≃ Q := (Fin.castOrderIso hQ_card.symm).toEquiv.trans eQ
  let v : Fin q' → (Fin (k + 1) → Bool) := fun j ↦ (eq_perm j).1
  intro j
  let jQ : Fin Q.card := (Fin.castOrderIso hQ_card.symm) j
  let nbrs : Finset (Fin Q.card) := Finset.univ.filter fun j' : Fin Q.card ↦
    j' < jQ ∧ (SimpleGraph.hypercubeGraph (k + 1)).Adj (eQ j').1 (eQ jQ).1
  have hcard_le : (precedingDirs U v j).card ≤ nbrs.card := by
    have hmap : ∀ i ∈ precedingDirs U v j, ∃ j' : Fin Q.card,
        j' ∈ nbrs ∧ (eQ j').1 = flipCoord (v j) i := by
      intro i hi
      obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := (Finset.mem_filter.mp hi).2
      let j' : Fin Q.card := (Fin.castOrderIso hQ_card.symm) j₀
      have hj'_lt : j' < jQ := by exact_mod_cast hj₀_lt
      have heq : (eQ j').1 = flipCoord (v j) i := by simpa [v, eq_perm, j'] using hj₀_eq
      have hadj : (SimpleGraph.hypercubeGraph (k + 1)).Adj (eQ j').1 (eQ jQ).1 := by
        have hvj : (eQ jQ).1 = v j := by simp [v, eq_perm, jQ]
        rw [heq, hvj]
        exact (SimpleGraph.adj_hypercubeGraph_update (v j) i (Bool.not_ne_self _)).symm
      exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_lt, hadj⟩, heq⟩
    let g : Fin (k + 1) → Fin Q.card := fun i ↦
      if hi : i ∈ precedingDirs U v j then (hmap i hi).choose else jQ
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro i hi
      dsimp only [g]
      split_ifs with h'
      · exact (hmap i hi).choose_spec.1
      · exact False.elim (h' hi)
    · intro i₁ hi₁ i₂ hi₂ hEq
      dsimp only [g] at hEq
      split_ifs at hEq with h1' h2'
      · have h1 := (hmap i₁ hi₁).choose_spec.2
        have h2 := (hmap i₂ hi₂).choose_spec.2
        rw [hEq] at h1
        have hfl : flipCoord (v j) i₁ = flipCoord (v j) i₂ := h1.symm.trans h2
        by_contra hne
        have hval := congrFun hfl i₁
        rw [flipCoord_apply_same, flipCoord_apply_ne _ hne] at hval
        exact Bool.not_ne_self _ hval
      · exact False.elim (h2' hi₂)
      · exact False.elim (h1' hi₁)
      · exact False.elim (h1' hi₁)
  have hfl_le : (nbrs.card : ℝ) ≤ Real.logb 2 (Q.card : ℝ) := by
    have hnat : nbrs.card ≤ Nat.floor (Real.logb 2 (Q.card : ℝ)) := heQ jQ
    rcases Nat.eq_zero_or_pos Q.card with h0 | hpos
    · exfalso; have := jQ.isLt; omega
    · have h1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hpos
      have hnn : 0 ≤ Real.logb 2 (Q.card : ℝ) := Real.logb_nonneg (by norm_num) h1
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnn)
  have hQ_lt_k2 : (Q.card : ℝ) < (k : ℝ) ^ 2 := by
    have h1 : (Q.card : ℝ) * (2 * Real.logb 2 (k : ℝ)) ≤ (k : ℝ) ^ ((7 - c) / 6) := by
      rwa [hQ_card]
    have h2 : (Q.card : ℝ) ≤ (k : ℝ) ^ ((7 - c) / 6) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)).trans h1
    have h3 : (k : ℝ) ^ ((7 - c) / 6) < (k : ℝ) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hk1) (by norm_num; linarith)
    rw [Real.rpow_natCast] at h3
    exact h2.trans_lt h3
  rcases Nat.eq_zero_or_pos Q.card with h0 | hpos
  · exfalso; have := jQ.isLt; omega
  · have hQ_pos : (0 : ℝ) < Q.card := by exact_mod_cast hpos
    have hlogQ_lt : Real.logb 2 (Q.card : ℝ) < 2 * Real.logb 2 (k : ℝ) := by
      calc Real.logb 2 (Q.card : ℝ) < Real.logb 2 ((k : ℝ) ^ 2) :=
            Real.logb_lt_logb (by norm_num) hQ_pos hQ_lt_k2
        _ = 2 * Real.logb 2 (k : ℝ) := by rw [Real.logb_pow]; norm_num
    exact (Nat.cast_le.mpr hcard_le).trans_lt (hfl_le.trans_lt hlogQ_lt)

private lemma tv_contradiction_of_unsaturated {k q' : ℕ} (p : I) (hp0 : 0 < (p : ℝ))
    (hp_half : (p : ℝ) ≤ 1 / 2) (U : Finset (Fin (k + 1))) (hU_ne : U.Nonempty)
    (hUc_le : ((k + 1 - U.card : ℕ) : ℝ) ≤ 0.05 * (k : ℝ))
    (v v₀ : Fin q' → (Fin (k + 1) → Bool)) (hv_inj : Function.Injective v)
    (hbij : ∀ j : Fin q', ∃ j₀ : Fin q', v₀ j₀ = v j)
    (hconc : 1 - 5e-2 ≤ ∑ y : Fin q' → Bool,
      if tildeA k p U hU_ne v y ∈ Set.Icc (1 - 5e-2) (1 + 5e-2) then
        (productCoinPMF (fun _ ↦ p) y).toReal else 0)
    (htv_ge : 5 / 18 ≤ InformationTheory.pmfTVDist (queryResponsePMF (dYes k p) v₀)
      (queryResponsePMF (dNo k p) v₀)) :
    False := by
  have htv_mix := pmfTVDist_dYesMixture_dNo_le_of_concentration p hp0
    (by linarith) U hU_ne v hv_inj (by norm_num) (by norm_num) hconc
  have htv_27 := lem_2_7 p U hU_ne v
  have hδ_le : 1 - (U.card : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 0.05 :=
    div_sub_le_of_sub_le ((Finset.card_le_univ U).trans_eq (Fintype.card_fin (k + 1))) hUc_le
  have htv_eq : InformationTheory.pmfTVDist (queryResponsePMF (dYes k p) v)
        (queryResponsePMF (dNo k p) v) =
      InformationTheory.pmfTVDist (queryResponsePMF (dYes k p) v₀)
        (queryResponsePMF (dNo k p) v₀) := by
    let σFun : Fin q' → Fin q' := fun j ↦ (hbij j).choose
    have hσ_eq : ∀ j, v₀ (σFun j) = v j := fun j ↦ (hbij j).choose_spec
    have hσ_inj : Function.Injective σFun := fun j₁ j₂ h ↦ by
      apply hv_inj; rw [← hσ_eq j₁, ← hσ_eq j₂, h]
    let e : Fin q' ≃ Fin q' := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    have hv_comp : v = v₀ ∘ e := funext fun j ↦ (hσ_eq j).symm
    rw [hv_comp]
    exact pmfTVDist_queryResponsePMF_comp_equiv (dYes k p) (dNo k p) v₀ e
  rw [← htv_eq] at htv_ge
  linarith

/-- **Theorem 1.1 (non-asymptotic concrete form, repaired for `0 ≤ c < 1`)**:
For any `c ∈ [0, 1)`, there exist explicit thresholds `K₀ ≥ 16`, `ε₀ ∈ (0, 1/12]`, `δ > 0` such that
every non-adaptive `(k, ε)`-junta tester on `n ≥ k + 1` variables with `k ≥ K₀` and
`k^{-δ} ≤ ε ≤ ε₀` must make at least
`q ≥ (1 / 240) * k * log₂ k / (ε^c * log₂(log₂ k / ε^c))` queries. -/
theorem theorem_1_1_concrete {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ (K₀ : ℕ) (ε₀ δ : ℝ), 16 ≤ K₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 12 ∧ 0 < δ ∧
      ∀ {n k q : ℕ} {ε : ℝ}
        (A : PaperLib.QueryComplexity.NonAdaptiveTester (Fin n → Bool) Bool q),
        K₀ ≤ k → k + 1 ≤ n → (k : ℝ) ^ (-δ) ≤ ε → ε ≤ ε₀ →
        TestsJuntas n k q ε A →
        (1 / 240 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
          (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c)) ≤ (q : ℝ) := by
  obtain ⟨K₁, p₀, δ₁, hp₀_pos, hp₀_half, hδ₁_pos, hconc_main⟩ :=
    prop_2_8_eta hc0 hc1 (by norm_num : (0 : ℝ) < 0.05)
  let δ : ℝ := min δ₁ (min ((1 - c) / 20) (1 / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (div_pos (sub_pos.mpr hc1) (by norm_num))
    (by norm_num))
  obtain ⟨K₂, hK₂⟩ := exists_nat_exp_ge_six_mul_sq
  let a' : ℝ := (1 - c) / 80
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K₃ : ℕ := Nat.ceil (max 2 (Real.exp ((1 / a') * Real.log (1 / (a' * Real.log 2)))))
  let K₄ : ℕ := Nat.ceil (Real.exp (20 * Real.log 2))
  let K₀ : ℕ := max 16 (max K₁ (max K₂ (max K₃ K₄)))
  let ε₀ : ℝ := p₀ / 6
  refine ⟨K₀, ε₀, δ, le_max_left _ _, by positivity,
    show ε₀ ≤ 1 / 12 by dsimp only [ε₀]; linarith, hδ_pos, ?_⟩
  intro n k q ε A hk_K₀ hkn hk_lo hε_hi hA
  have hk16 : 16 ≤ k := (le_max_left _ _).trans hk_K₀
  have hk_K₁ : K₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk_K₀)
  have hk_K₂ : K₂ ≤ k :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk_K₀))
  have hk_K₃ : K₃ ≤ k :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk_K₀)))
  have hk_K₄ : K₄ ≤ k :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk_K₀)))
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk3 : 3 ≤ k := by omega
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hk_pos _) hk_lo
  have hp_val_pos : 0 < 6 * ε := by positivity
  have hp_val_le_p₀ : 6 * ε ≤ p₀ := by dsimp only [ε₀] at hε_hi; linarith
  have hp_val_le_half : 6 * ε ≤ 1 / 2 := hp_val_le_p₀.trans hp₀_half
  have hp_val_le_one : 6 * ε ≤ 1 := hp_val_le_half.trans (by norm_num)
  let p : I := ⟨6 * ε, hp_val_pos.le, hp_val_le_one⟩
  have hp_lo_δ₁ : (k : ℝ) ^ (-δ₁) ≤ (p : ℝ) := by
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    have hk_δ : (k : ℝ) ^ (-δ₁) ≤ (k : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg hδ_le)
    calc (k : ℝ) ^ (-δ₁) ≤ (k : ℝ) ^ (-δ) := hk_δ
      _ ≤ ε := hk_lo
      _ ≤ 6 * ε := by linarith
  have h6k_lt : 6 * (k : ℝ) / (2 : ℝ) ^ k < (p : ℝ) := by
    have h2k := hK₂ k hk_K₂
    have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (k : ℝ) ^ (-δ) ≥ (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg hδ_half)
    have h2 : 6 * (k : ℝ) < (2 : ℝ) ^ k * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hmul : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      have hk_sq : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa using this
      calc 6 * (k : ℝ)
          = (6 * (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [mul_assoc, mul_comm ((k : ℝ) ^ (1 / 2 : ℝ)), hmul, mul_one]
        _ ≤ (6 * (k : ℝ) ^ 2) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              nlinarith [hk_sq]
        _ < (2 : ℝ) ^ k * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_lt_mul_of_pos_right h2k (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    calc 6 * (k : ℝ) < (2 : ℝ) ^ k * (k : ℝ) ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ (2 : ℝ) ^ k * (k : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (2 : ℝ) ^ k * ε := mul_le_mul_of_nonneg_left hk_lo (by positivity)
      _ ≤ (2 : ℝ) ^ k * (6 * ε) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (p : ℝ) * (2 : ℝ) ^ k := by dsimp only [p]; ring
  by_contra! hq_lt
  have hlogk_ge4 : 4 ≤ Real.logb 2 (k : ℝ) := by
    have : (16 : ℝ) ≤ k := by exact_mod_cast hk16
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (k : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)
  have hp_c_le1 : (p : ℝ) ^ c ≤ 1 := Real.rpow_le_one hp_val_pos.le hp_val_le_one hc0
  have h6c_le6 : (6 : ℝ) ^ c ≤ 6 := by
    calc (6 : ℝ) ^ c ≤ (6 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1.le
      _ = 6 := Real.rpow_one 6
  have hpc_le : (p : ℝ) ^ c ≤ 6 * ε ^ c := by
    change (6 * ε) ^ c ≤ 6 * ε ^ c
    rw [Real.mul_rpow (by norm_num) hε_pos.le]
    exact mul_le_mul_of_nonneg_right h6c_le6 (by positivity)
  have hlog_p_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) := by
    have h4 : (4 : ℝ) ≤ Real.logb 2 (k : ℝ) / (p : ℝ) ^ c :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [hp_c_le1, hlogk_ge4])
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)
  have hlog_p_pos : 0 < Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) := by linarith
  have hlog_p_le_ε : Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) ≤
      Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
    change ε ^ c ≤ (6 * ε) ^ c
    exact Real.rpow_le_rpow hε_pos.le (by linarith) hc0
  have hlog_ε_pos : 0 < Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c) :=
    lt_of_lt_of_le hlog_p_pos hlog_p_le_ε
  have hq_lt_p : (q : ℝ) < (1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
      ((p : ℝ) ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c)) := by
    have hden : (p : ℝ) ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) ≤
        6 * (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c)) := by
      calc (p : ℝ) ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c)
          ≤ (6 * ε ^ c) * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c) :=
            mul_le_mul hpc_le hlog_p_le_ε hlog_p_pos.le (by positivity)
        _ = 6 * (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c)) := by ring
    have hrhs : (1 / 240 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
          (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c)) ≤
        (1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
          ((p : ℝ) ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c)) := by
      rw [div_le_div_iff₀ (mul_pos (by positivity) hlog_ε_pos) (mul_pos (by positivity) hlog_p_pos)]
      calc (1 / 240 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) *
            ((p : ℝ) ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c))
          ≤ (1 / 240 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) *
              (6 * (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c))) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) *
              (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c)) := by ring
    exact lt_of_lt_of_le hq_lt hrhs
  have hA' : TestsJuntas n k q ((p : ℝ) / 6) A := by
    have : (p : ℝ) / 6 = ε := by dsimp only [p]; ring
    rwa [this]
  have hNo := dNo_far_from_junta_prob hk3 p h6k_lt hp_val_le_half
  obtain ⟨q', hq'q, v₀, hv₀_inj, htv_ge⟩ := yao_minimax_junta hkn p (p : ℝ) A hA' hNo
  let Q : Finset (Fin (k + 1) → Bool) := Finset.univ.image v₀
  have hQ_card : Q.card = q' := by
    rw [Finset.card_image_of_injective _ hv₀_inj, Finset.card_fin]
  have hQ_ub : (Q.card : ℝ) ≤ (1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
      ((p : ℝ) ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c)) := by
    have h1 : (Q.card : ℝ) ≤ (q : ℝ) := by rw [hQ_card]; exact_mod_cast hq'q
    exact h1.trans hq_lt_p.le
  obtain ⟨hUc_le, hU_card, hU_ne⟩ :=
    unsaturated_card_ge hk16 hc0 hp_val_pos hp_val_le_half Q hQ_ub
  let U : Finset (Fin (k + 1)) :=
    by classical exact Finset.univ.filter fun i : Fin (k + 1) ↦
      ¬ MSaturates Q (Real.logb 2 (k : ℝ) / (6 * ε) ^ c) i
  obtain ⟨eQ, heQ⟩ := prop_2_13 Q
  let eq_perm : Fin q' ≃ Q := (Fin.castOrderIso hQ_card.symm).toEquiv.trans eQ
  let v : Fin q' → (Fin (k + 1) → Bool) := fun j ↦ (eq_perm j).1
  have hv_inj : Function.Injective v := Subtype.coe_injective.comp eq_perm.injective
  have hv_img : Finset.univ.image v = Q := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eq_perm j).2,
      fun hx ↦ ⟨eq_perm.symm ⟨x, hx⟩, by simp [v]⟩⟩
  have hE : ∀ i ∈ U, ((iEdges v i).card : ℝ) ≤ Real.logb 2 (k : ℝ) / (p : ℝ) ^ c := fun i hi ↦ by
    classical
    rw [card_iEdges_eq_card_dirEdgeFinset v hv_inj i, hv_img]
    have hnot : ¬ MSaturates Q (Real.logb 2 (k : ℝ) / (6 * ε) ^ c) i :=
      (Finset.mem_filter.mp hi).2
    change ¬ MSaturates Q (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) i at hnot
    rw [mSaturates_iff, not_le] at hnot
    exact hnot.le
  have hlogk_ge20 : 20 ≤ Real.logb 2 (k : ℝ) := by
    have hexp : Real.exp (20 * Real.log 2) ≤ (k : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast hk_K₄)
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    calc 20 * Real.log 2 = Real.log (Real.exp (20 * Real.log 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hlog_sq_le : (Real.logb 2 (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ ((1 - c) / 20) :=
    logb_sq_le_rpow hc1 hk1
      (((le_max_right (2 : ℝ) _).trans (Nat.le_ceil _)).trans (by exact_mod_cast hk_K₃))
  have hq_bound : (q' : ℝ) * (2 * Real.logb 2 (k : ℝ)) ≤ (k : ℝ) ^ ((7 - c) / 6) := by
    have hq'_le : (q' : ℝ) ≤ (1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (p : ℝ) ^ c := by
      have := (show (q' : ℝ) ≤ (q : ℝ) by exact_mod_cast hq'q).trans hq_lt_p.le
      refine this.trans ?_
      rw [div_le_div_iff₀ (mul_pos (by positivity) hlog_p_pos) (by positivity)]
      have h2 : 1 ≤ Real.logb 2 (Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) := by linarith
      nlinarith [h2, show (0 : ℝ) ≤ (1 / 40 : ℝ) * k * Real.logb 2 k * (p : ℝ) ^ c by positivity]
    have hpc_inv : ((p : ℝ) ^ c)⁻¹ ≤ (k : ℝ) ^ ((1 - c) / 20) := by
      have hδ_le : δ ≤ (1 - c) / 20 := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : (k : ℝ) ^ (-((1 - c) / 20)) ≤ (p : ℝ) := by
        calc (k : ℝ) ^ (-((1 - c) / 20)) ≤ (k : ℝ) ^ (-δ) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg hδ_le)
          _ ≤ ε := hk_lo
          _ ≤ (p : ℝ) := by change ε ≤ 6 * ε; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 hc0
      have h3 := inv_anti₀ (by positivity) h2
      rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_neg hk_pos.le, neg_mul, neg_neg] at h3
      exact h3.trans (Real.rpow_le_rpow_of_exponent_le hk1 (by nlinarith [hc0, hc1]))
    calc (q' : ℝ) * (2 * Real.logb 2 (k : ℝ))
        ≤ ((1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (p : ℝ) ^ c) *
            (2 * Real.logb 2 (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hq'_le (by positivity)
      _ = (1 / 20 : ℝ) * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 * ((p : ℝ) ^ c)⁻¹ := by ring
      _ ≤ 1 * (k : ℝ) * (k : ℝ) ^ ((1 - c) / 20) * (k : ℝ) ^ ((1 - c) / 20) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hk_pos.le)
            hlog_sq_le (by positivity) (by positivity)) hpc_inv (by positivity) (by positivity)
      _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 - c) / 20) * (k : ℝ) ^ ((1 - c) / 20) := by
          rw [Real.rpow_one, one_mul]
      _ = (k : ℝ) ^ (1 + (1 - c) / 20 + (1 - c) / 20) := by
          rw [Real.rpow_add hk_pos, Real.rpow_add hk_pos]
      _ ≤ (k : ℝ) ^ ((7 - c) / 6) := by
          refine Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hprec : ∀ j : Fin q', ((precedingDirs U v j).card : ℝ) < 2 * Real.logb 2 (k : ℝ) :=
    prec_dirs_lt_two_logb (by omega : 1 < k) hlogk_ge20 hc0 Q hQ_card hq_bound U eQ heQ
  have hU_card' : 0.9 * (k : ℝ) ≤ (U.card : ℝ) := by linarith
  have hf_eq : ∀ y, tildeA k p U hU_ne v y = tildeAModel p U v y := fun y ↦ by
    rw [lem_2_10 hp_val_pos (by linarith : (p : ℝ) < 1) U hU_ne hv_inj y, tildeAModel_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (monoBiasSummand_eq p v i y).symm
  have hconc := hconc_main hk_K₁ hp_lo_δ₁ hp_val_le_p₀ U hU_ne hU_card' v hv_inj hE hprec hq_bound
    (fun y ↦ tildeA k p U hU_ne v y) hf_eq
  exact tv_contradiction_of_unsaturated p hp_val_pos hp_val_le_half U hU_ne hUc_le v v₀ hv_inj
    (fun j ↦ let ⟨j₀, _, h⟩ := Finset.mem_image.mp (eq_perm j).2; ⟨j₀, h⟩) hconc htv_ge

/-- **Theorem 1.1 (asymptotic statement, repaired for `0 ≤ c < 1`)**:
There exists an absolute constant `C > 0` such that for any `c ∈ [0, 1)` and any functions
`η₁, η₂ → 0` characterizing `k^{-o_k(1)} ≤ ε ≤ o_k(1)`, for all sufficiently large `k` and
`n ≥ k + 1`, every non-adaptive `(k, ε)`-junta tester makes at least
`C * k * log₂ k / (ε^c * log₂(log₂ k / ε^c))` queries. -/
theorem theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : ℝ), 0 ≤ c → c < 1 →
      ∀ (η₁ η₂ : ℕ → ℝ),
        Filter.Tendsto η₁ Filter.atTop (nhds 0) →
        Filter.Tendsto η₂ Filter.atTop (nhds 0) →
        ∀ᶠ k : ℕ in Filter.atTop,
          ∀ (n q : ℕ) (ε : ℝ)
            (A : PaperLib.QueryComplexity.NonAdaptiveTester (Fin n → Bool) Bool q),
            k + 1 ≤ n →
            (k : ℝ) ^ (-η₁ k) ≤ ε →
            ε ≤ η₂ k →
            TestsJuntas n k q ε A →
            C * (k : ℝ) * Real.logb 2 (k : ℝ) /
              (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c)) ≤ (q : ℝ) := by
  refine ⟨1 / 240, by norm_num, fun c hc0 hc1 η₁ η₂ hη₁ hη₂ ↦ ?_⟩
  obtain ⟨K₀, ε₀, δ, hK₀16, hε₀_pos, _, hδ_pos, hmain⟩ := theorem_1_1_concrete hc0 hc1
  have h1 : ∀ᶠ k : ℕ in Filter.atTop, η₁ k ≤ δ :=
    hη₁.eventually (Iic_mem_nhds hδ_pos)
  have h2 : ∀ᶠ k : ℕ in Filter.atTop, η₂ k ≤ ε₀ :=
    hη₂.eventually (Iic_mem_nhds hε₀_pos)
  have h3 : ∀ᶠ k : ℕ in Filter.atTop, K₀ ≤ k := Filter.eventually_ge_atTop K₀
  filter_upwards [h1, h2, h3] with k hη1k hη2k hkK₀
  intro n q ε A hkn hlo hhi hA
  have hk16 : 16 ≤ k := le_trans hK₀16 hkK₀
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlo' : (k : ℝ) ^ (-δ) ≤ ε :=
    (Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg hη1k)).trans hlo
  exact hmain A hkK₀ hkn hlo' (hhi.trans hη2k) hA

/-- Unconditional non-vacuity witness for `TestsJuntas`: on `n = 4, k = 3, ε = 1 / 4`, a
deterministic `16`-query tester reading the entire truth table satisfies
`TestsJuntas 4 3 16 (1/4)`. -/
theorem nonvacuity_testsJuntas :
    ∃ (n k q : ℕ) (ε : ℝ)
      (A : PaperLib.QueryComplexity.NonAdaptiveTester (Fin n → Bool) Bool q),
      k + 1 ≤ n ∧ 0 < ε ∧ TestsJuntas n k q ε A := by
  classical
  let e : Fin 16 ≃ (Fin 4 → Bool) :=
    (Fintype.equivFinOfCardEq (by norm_num : Fintype.card (Fin 4 → Bool) = 16)).symm
  let R : PaperLib.QueryComplexity.QueryRule (Fin 4 → Bool) Bool 16 :=
    { queries := e
      decideView := fun v ↦ decide (PaperLib.Coding.IsJunta 3 fun x ↦ v (e.symm x)) }
  let A : PaperLib.QueryComplexity.NonAdaptiveTester (Fin 4 → Bool) Bool 16 := ⟨PMF.pure R⟩
  refine ⟨4, 3, 16, 1 / 4, A, by omega, by norm_num, ?_, ?_⟩
  · intro f hf
    rw [PaperLib.QueryComplexity.NonAdaptiveTester.acceptProb_pure]
    have hacc : R.accepts f = true := by
      dsimp only [R]
      rw [PaperLib.QueryComplexity.QueryRule.accepts_mk]
      simp only [Function.comp_def, Equiv.apply_symm_apply, decide_eq_true_eq]
      exact hf
    rw [hacc]; norm_num
  · intro f hf
    rw [PaperLib.QueryComplexity.NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb,
      PaperLib.QueryComplexity.NonAdaptiveTester.acceptProb_pure]
    have hnot : ¬ PaperLib.Coding.IsJunta 3 f := by
      intro hfJ
      have h0 := (isFarFromJunta_iff 3 (1 / 4) f).mp hf f hfJ
      norm_num at h0
    have hacc : R.accepts f = false := by
      dsimp only [R]
      rw [PaperLib.QueryComplexity.QueryRule.accepts_mk]
      simp only [Function.comp_def, Equiv.apply_symm_apply, decide_eq_false_iff_not]
      exact hnot
    rw [hacc]; norm_num

/-- **Case-1 pole counterexample for `c < 0` in Theorem 1.1**:
If `c < 0` (e.g. `c = -1`), then for every `k ≥ 4`, the choice `ε = (log₂ k)^{1/c} ∈ (0, 1)`
causes the denominator factor `log₂(log₂ k / ε^c)` in equation `(1)` of Theorem 1.1 to vanish
(`log₂ 1 = 0`), illustrating why `0 ≤ c < 1` is required. -/
theorem theorem_1_1_c_neg_pole {c : ℝ} (hc : c < 0) {k : ℕ} (hk : 4 ≤ k) :
    let ε := (Real.logb 2 (k : ℝ)) ^ (1 / c)
    0 < ε ∧ ε < 1 ∧ Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c) = 0 := by
  intro ε
  have hlog2 : (2 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (k : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact_mod_cast hk)
  have hlog_pos : 0 < Real.logb 2 (k : ℝ) := by linarith
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hlog_pos _
  have hε_lt1 : ε < 1 := by
    have hneg : 1 / c < 0 := one_div_neg.mpr hc
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hneg
  have hεc : ε ^ c = Real.logb 2 (k : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hlog_pos.le, one_div_mul_cancel hc.ne, Real.rpow_one]
  refine ⟨hε_pos, hε_lt1, ?_⟩
  rw [hεc, div_self hlog_pos.ne', Real.logb_one]

end Papers.lipics_ccc_2015_264
