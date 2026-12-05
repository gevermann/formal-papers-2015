module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.SetCoverBranchHelpers
import Mathlib.Tactic.Linarith

/-!
# Set Cover Branching Correctness and Measure-and-Conquer Recurrence

This module proves the main Measure-and-Conquer branching specification (`scBranchStep_spec`)
for bounded-4 Set Cover (`IsSCReduced S`, `pickMaxSet S = some S₀`), combining the base measure
drops from `SetCoverBranchHelpers` with the exact Case 1 (`elemFreq S u ≥ 3`) and Case 2
(`elemFreq S u = 2` for all outside elements of size-2 partners, using SC-R4 and SC-R5)
recurrence inequalities `scBase⁻¹ ^ (μ(S) - μ(T₁)) + scBase⁻¹ ^ (μ(S) - μ(T₂)) < 1`.

## Main results

* `Papers.arxiv_1503_02920.scBranchStep_spec`: exact optimality, normalization, ground/set/max
  bounds, strict measure decrease, and Measure-and-Conquer branching recurrence for `scBranchStep`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity

/-! ### Factored helper lemmas for `pickCleanElem`, `remU`, and Case 2 subcases -/

private theorem twoPartner_filter_not_S0 {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hS₀ : S₀ ∈ S.sets) {A : List ℕ} (hA : A ∈ twoPartners S S₀) :
    A.filter (fun e => decide (e ∉ S₀)) = [outElem S₀ A] := by
  obtain ⟨hlen2, hin1, _, _, _⟩ := (sc_partition_S0 hR hS₀).2.2.2.2.2.2 A hA
  have hlen_split := sc_length_filter_add_not A (fun e => decide (e ∈ S₀))
  have hnot : A.filter (fun e => !decide (e ∈ S₀)) = A.filter (fun e => decide (e ∉ S₀)) := by
    apply List.filter_congr; intro e _; by_cases h : e ∈ S₀ <;> simp [h]
  rw [hnot] at hlen_split
  have hout1 : (A.filter (fun e => decide (e ∉ S₀))).length = 1 := by omega
  cases hfl : A.filter (fun e => decide (e ∉ S₀)) with
  | nil => rw [hfl] at hout1; simp at hout1
  | cons x xr =>
    cases xr with
    | cons _ _ => rw [hfl] at hout1; simp at hout1
    | nil => rw [outElem_eq_headD, hfl]; rfl

private theorem twoPartner_filter_eq_singleton {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hS₀ : S₀ ∈ S.sets) {A : List ℕ} (hA : A ∈ twoPartners S S₀) {u : ℕ}
    (hu_notS0 : u ∉ S₀) (huA : u ∈ A) :
    A.filter (fun e => decide (e ∉ S₀)) = [u] := by
  have hfl := twoPartner_filter_not_S0 hR hS₀ hA
  have hmem : u ∈ A.filter (fun e => decide (e ∉ S₀)) :=
    List.mem_filter.mpr ⟨huA, decide_eq_true hu_notS0⟩
  rw [hfl, List.mem_singleton] at hmem
  rw [hfl, hmem]

private theorem scBranch_remU_and_T1_bounds {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hS₀ : S₀ ∈ S.sets) {u : ℕ} (hu_notS0 : u ∉ S₀) :
    let ps := partnerSets S S₀
    let twos := twoPartners S S₀
    let bigs := bigPartners S S₀
    let c := twos.countP (fun A => decide (u ∈ A))
    let remU := ((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).filter
      (fun B => decide (u ∈ B))
    let T1 : SetSystem := ⟨(scTakeSet S S₀).ground, (scTakeSet S S₀).sets.filter (· ≠ [u])⟩
    c ≤ elemFreq S u ∧
    elemFreq S u - c - bigs.length ≤ remU.length ∧
    elemFreq T1 u ≤ elemFreq S u - c := by
  have hndS : S.sets.Nodup := isSCReduced_nodup_sets hR
  have hps_nd : (partnerSets S S₀).Nodup := (sc_partition_S0 hR hS₀).1
  have htwos_nd : (twoPartners S S₀).Nodup := hps_nd.filter _
  intro ps twos bigs c remU T1
  have hfreq_e : elemFreq S u = (S.sets.erase S₀).countP (fun B => decide (u ∈ B)) := by
    have hp := List.perm_cons_erase hS₀
    rw [elemFreq_eq_countP, hp.countP_eq, List.countP_cons, decide_eq_false hu_notS0]; simp
  have hperm_t : ((S.sets.erase S₀).filter (fun B => decide (B ∈ twos))).Perm twos := by
    rw [List.perm_ext_iff_of_nodup ((hndS.erase S₀).filter _) htwos_nd]
    intro B; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_of_mem_filter (List.mem_of_mem_filter h), h⟩⟩
  have hc_le_f : c ≤ elemFreq S u := by
    rw [hfreq_e]
    have hsub : twos.countP (fun A => decide (u ∈ A)) ≤
        (S.sets.erase S₀).countP (fun A => decide (u ∈ A)) := by
      rw [← hperm_t.countP_eq]; exact List.Sublist.countP_le List.filter_sublist
    exact hsub
  have hremU_lb : elemFreq S u - c - bigs.length ≤ remU.length := by
    have hcnt_split : ∀ l : List (List ℕ),
        l.countP (fun B => decide (u ∈ B)) =
        (l.filter (fun B => decide (B ∈ ps))).countP (fun B => decide (u ∈ B)) +
        (l.filter (fun B => decide (B ∉ ps))).countP (fun B => decide (u ∈ B)) := fun l => by
      induction l with
      | nil => simp
      | cons B r ih =>
        simp only [List.countP_cons, List.filter_cons]
        by_cases hBp : B ∈ ps <;> by_cases huB : u ∈ B <;> simp [hBp, huB, ih] <;> omega
    have hcs := hcnt_split (S.sets.erase S₀)
    have hperm_ps : ((S.sets.erase S₀).filter (fun B => decide (B ∈ ps))).Perm ps := by
      rw [List.perm_ext_iff_of_nodup ((hndS.erase S₀).filter _) hps_nd]
      intro B; simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_of_mem_filter h, h⟩⟩
    have hps_cnt : ps.countP (fun B => decide (u ∈ B)) ≤ c + bigs.length := by
      have hsplit2 : ∀ l : List (List ℕ),
          l.countP (fun B => decide (u ∈ B)) =
          (l.filter (fun B => decide (B.length = 2))).countP (fun B => decide (u ∈ B)) +
          (l.filter (fun B => !decide (B.length = 2))).countP (fun B => decide (u ∈ B)) := by
        intro l
        induction l with
        | nil => simp
        | cons B r ih =>
          simp only [List.countP_cons, List.filter_cons]
          by_cases h2 : B.length = 2 <;> by_cases huB : u ∈ B <;> simp [h2, huB, ih] <;> omega
      have h2s := hsplit2 ps
      have hbig_eq : ps.filter (fun A => !decide (A.length = 2)) = bigs := by
        apply List.filter_congr; intro A hA
        have hge2 := isSCReduced_set_length_ge_two hR
          (List.mem_of_mem_erase (List.mem_of_mem_filter hA))
        by_cases h2 : A.length = 2
        · simp [h2]
        · have hge3 : 3 ≤ A.length := by omega
          simp [h2, hge3]
      rw [hbig_eq] at h2s
      have hble : bigs.countP (fun B => decide (u ∈ B)) ≤ bigs.length := List.countP_le_length
      change _ = c + _ at h2s
      omega
    have hrem_eq : remU.length =
        ((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).countP (fun B => decide (u ∈ B)) :=
      List.countP_eq_length_filter.symm
    rw [hperm_ps.countP_eq] at hcs
    omega
  have hT1_freq_le : elemFreq T1 u ≤ elemFreq S u - c := by
    have hcnt_map : ∀ l : List (List ℕ),
        ((l.map (fun B => B.filter (fun e => decide (e ∉ S₀)))).filter (· ≠ [u])).countP
          (fun X => decide (u ∈ X)) ≤
        l.countP (fun B => decide (u ∈ B)) -
          l.countP (fun B => decide (B ∈ twos) && decide (u ∈ B)) := fun l => by
      induction l with
      | nil => simp
      | cons B r ih =>
        simp only [List.map_cons, List.filter_cons, List.countP_cons]
        have hsub_le : r.countP (fun X => decide (X ∈ twos) && decide (u ∈ X)) ≤
            r.countP (fun X => decide (u ∈ X)) :=
          List.countP_mono_left fun X _ h => by
            simp only [Bool.and_eq_true] at h; exact h.2
        have hne_self : decide ([u] ≠ [u]) = false := decide_eq_false (not_not.mpr rfl)
        by_cases hBt : B ∈ twos ∧ u ∈ B
        · have hfilt_u := twoPartner_filter_eq_singleton hR hS₀ hBt.1 hu_notS0 hBt.2
          simp only [hfilt_u, hne_self, Bool.false_eq_true, ↓reduceIte, hBt.1, hBt.2, decide_true,
            Bool.and_self]
          omega
        · by_cases huB : u ∈ B
          · have hBnt : B ∉ twos := fun ht => hBt ⟨ht, huB⟩
            by_cases hne : B.filter (fun e => decide (e ∉ S₀)) = [u]
            · simp only [hne, hne_self, Bool.false_eq_true, ↓reduceIte, huB, decide_true, hBnt,
                decide_false, Bool.false_and, Nat.add_zero]
              omega
            · have hdec : decide (B.filter (fun e => decide (e ∉ S₀)) ≠ [u]) = true :=
                decide_eq_true hne
              have hu_f : u ∈ B.filter (fun e => decide (e ∉ S₀)) :=
                List.mem_filter.mpr ⟨huB, decide_eq_true hu_notS0⟩
              simp only [hdec, ↓reduceIte, List.countP_cons, hu_f, decide_true, huB, hBnt,
                decide_false, Bool.false_and, Bool.false_eq_true, Nat.add_zero]
              omega
          · have hu_nf : u ∉ B.filter (fun e => decide (e ∉ S₀)) := fun h =>
              huB (List.mem_of_mem_filter h)
            by_cases hne : B.filter (fun e => decide (e ∉ S₀)) = [u]
            · simp only [hne, hne_self, Bool.false_eq_true, ↓reduceIte, huB, decide_false,
                Bool.and_false, Nat.add_zero]
              exact ih
            · have hdec : decide (B.filter (fun e => decide (e ∉ S₀)) ≠ [u]) = true :=
                decide_eq_true hne
              simp only [hdec, ↓reduceIte, List.countP_cons, hu_nf, decide_false,
                Bool.false_eq_true, Nat.add_zero, huB, Bool.and_false]
              exact ih
    have h1 := hcnt_map (S.sets.erase S₀)
    have hc_eq : (S.sets.erase S₀).countP (fun B => decide (B ∈ twos) && decide (u ∈ B)) = c := by
      rw [List.countP_eq_length_filter]
      have hff : (S.sets.erase S₀).filter (fun B => decide (B ∈ twos) && decide (u ∈ B)) =
          ((S.sets.erase S₀).filter (fun B => decide (B ∈ twos))).filter
            (fun B => decide (u ∈ B)) := by
        rw [List.filter_filter]
        apply List.filter_congr; intro B _; exact Bool.and_comm _ _
      rw [hff, ← List.countP_eq_length_filter, hperm_t.countP_eq]
    rw [hc_eq, ← hfreq_e] at h1
    exact h1
  exact ⟨hc_le_f, hremU_lb, hT1_freq_le⟩

private theorem scBranch_case2_exists_B {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hS₀ : S₀ ∈ S.sets) (hall_u_freq2 : ∀ v ∈ (twoPartners S S₀).map (outElem S₀), elemFreq S v = 2)
    {v : ℕ} (hv : v ∈ (twoPartners S S₀).map (outElem S₀)) :
    ∃ B ∈ S.sets.erase S₀, v ∈ B ∧ 3 ≤ B.length ∧ B ∉ twoPartners S S₀ ∧
      ∀ X ∈ S.sets, v ∈ X → X ∉ twoPartners S S₀ → X = B := by
  have htwos_prop := (sc_partition_S0 hR hS₀).2.2.2.2.2.2
  obtain ⟨Av, hAv_twos, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hAv_len, _, hv_notS0, hv_Av, hv_G⟩ := htwos_prop Av hAv_twos
  have hvf2 : elemFreq S (outElem S₀ Av) = 2 := hall_u_freq2 _ hv
  obtain ⟨B, hBS, hvB, hBge3⟩ := hR.2.2.2.2.2.1 (outElem S₀ Av) hv_G hvf2
  have hBneS0 : B ≠ S₀ := fun h => hv_notS0 (h ▸ hvB)
  have hBe : B ∈ S.sets.erase S₀ := (List.mem_erase_of_ne hBneS0).mpr hBS
  have hBnt : B ∉ twoPartners S S₀ := fun ht => by
    have := (htwos_prop B ht).1; omega
  have hAvS : Av ∈ S.sets :=
    List.mem_of_mem_erase (List.mem_of_mem_filter (List.mem_of_mem_filter hAv_twos))
  have hBneAv : B ≠ Av := fun h => by rw [h] at hBge3; omega
  refine ⟨B, hBe, hvB, hBge3, hBnt, fun X hXS hvX hXnt => ?_⟩
  by_contra hne
  have hXneAv : X ≠ Av := fun h => hXnt (h ▸ hAv_twos)
  have hp1 := List.perm_cons_erase hAvS
  have hBe1 : B ∈ S.sets.erase Av := (List.mem_erase_of_ne hBneAv).mpr hBS
  have hp2 := hp1.trans ((List.perm_cons_erase hBe1).cons Av)
  have hXe2 : X ∈ (S.sets.erase Av).erase B :=
    (List.mem_erase_of_ne hne).mpr ((List.mem_erase_of_ne hXneAv).mpr hXS)
  have hc : elemFreq S (outElem S₀ Av) = 1 + (1 +
      ((S.sets.erase Av).erase B).countP (fun Y => decide (outElem S₀ Av ∈ Y))) := by
    rw [elemFreq_eq_countP, hp2.countP_eq, List.countP_cons, List.countP_cons,
      decide_eq_true hv_Av, decide_eq_true hvB]; simp only [↓reduceIte]; omega
  have hpos : 0 < ((S.sets.erase Av).erase B).countP
      (fun Y => decide (outElem S₀ Av ∈ Y)) :=
    List.countP_pos_iff.mpr ⟨X, hXe2, decide_eq_true hvX⟩
  omega

/-- Subcase 2b helper: when `r_ge3 = 0` and `r2_big = 1`, SC-R5 guarantees at least one outside
element `v` of `twoPartners S S₀` has its non-size-2 partner `B_v` outside `bigPartners S S₀`. -/
private theorem scBranch_case2b_exists_good_v {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hpick : pickMaxSet S = some S₀)
    (hall_u_freq2 : ∀ v ∈ (twoPartners S S₀).map (outElem S₀), elemFreq S v = 2)
    (hall_S0_freq2 : ∀ e ∈ S₀, elemFreq S e = 2)
    (hbig1 : (bigPartners S S₀).length = 1)
    (hsum2 : (twoPartners S S₀).length + (bigPartners S S₀).length = S₀.length) :
    ∃ v ∈ (twoPartners S S₀).map (outElem S₀),
      (S.sets.filter (fun B => decide (v ∈ B) && decide (B ∉ twoPartners S S₀))).all
        (fun B => decide (B ∉ bigPartners S S₀)) = true := by
  obtain ⟨hS₀, hs34, hS₀_max⟩ := pickMaxSet_some_spec hR.1 hpick
  have hS := hR.1
  obtain ⟨hps_nd, hforced, _, htwobig, _, _, htwos_prop⟩ := sc_partition_S0 hR hS₀
  have htwos_nd : (twoPartners S S₀).Nodup := hps_nd.filter _
  have hdisj_of_not_ps : ∀ B ∈ S.sets.erase S₀, B ∉ partnerSets S S₀ → ∀ e ∈ S₀, e ∉ B :=
    fun B hBe hBnp e he heB =>
      hBnp (List.mem_filter.mpr ⟨hBe, List.any_eq_true.mpr
        ⟨e, he, Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (hall_S0_freq2 e he), decide_eq_true heB⟩⟩⟩)
  by_contra hnone
  push Not at hnone
  have hall_in_bigs : ∀ v ∈ (twoPartners S S₀).map (outElem S₀),
      ∀ B ∈ S.sets, v ∈ B → B ∉ twoPartners S S₀ → B ∈ bigPartners S S₀ := by
    intro v hv B hBS hvB hBnt
    obtain ⟨Bv, _, _, _, _, hBv_uniq⟩ := scBranch_case2_exists_B hR hS₀ hall_u_freq2 hv
    have hBeq : B = Bv := hBv_uniq B hBS hvB hBnt
    subst hBeq
    have hfl := Bool.eq_false_iff.mpr (hnone v hv)
    rw [List.all_eq_false] at hfl
    obtain ⟨X, hXf, hXnb⟩ := hfl
    have hXf' := List.mem_filter.mp hXf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hXf'
    have hXeq : X = B := hBv_uniq X hXf'.1 hXf'.2.1 hXf'.2.2
    subst hXeq
    simpa using hXnb
  cases hbigs_eq : bigPartners S S₀ with
  | nil => rw [hbigs_eq] at hbig1; simp at hbig1
  | cons P rP =>
    cases rP with
    | cons _ _ => rw [hbigs_eq] at hbig1; simp at hbig1
    | nil =>
      have hP_big : P ∈ bigPartners S S₀ := by rw [hbigs_eq]; exact List.mem_cons_self
      have hP_ps : P ∈ partnerSets S S₀ := List.mem_of_mem_filter hP_big
      have hP_S : P ∈ S.sets := List.mem_of_mem_erase (List.mem_of_mem_filter hP_ps)
      have hall_v_in_P : ∀ A ∈ twoPartners S S₀, outElem S₀ A ∈ P := fun A hA => by
        have hv : outElem S₀ A ∈ (twoPartners S S₀).map (outElem S₀) :=
          List.mem_map.mpr ⟨A, hA, rfl⟩
        obtain ⟨Bv, hBve, hvBv, _, hBvnt, _⟩ := scBranch_case2_exists_B hR hS₀ hall_u_freq2 hv
        have hBv_big := hall_in_bigs _ hv Bv (List.mem_of_mem_erase hBve) hvBv hBvnt
        rw [hbigs_eq, List.mem_singleton] at hBv_big
        exact hBv_big ▸ hvBv
      have hout_inj : Set.InjOn (outElem S₀) (twoPartners S S₀).toFinset := by
        intro A₁ h1 A₂ h2 heq
        by_contra hne
        have hA1 := List.mem_toFinset.mp h1
        have hA2 := List.mem_toFinset.mp h2
        have hv1 : outElem S₀ A₁ ∈ (twoPartners S S₀).map (outElem S₀) :=
          List.mem_map.mpr ⟨A₁, hA1, rfl⟩
        obtain ⟨Bv, hBve, hvBv, _, hBvnt, _⟩ := scBranch_case2_exists_B hR hS₀ hall_u_freq2 hv1
        have hA1S : A₁ ∈ S.sets :=
          List.mem_of_mem_erase (List.mem_of_mem_filter (List.mem_of_mem_filter hA1))
        have hA2S : A₂ ∈ S.sets :=
          List.mem_of_mem_erase (List.mem_of_mem_filter (List.mem_of_mem_filter hA2))
        have hBvS : Bv ∈ S.sets := List.mem_of_mem_erase hBve
        have hBvne1 : Bv ≠ A₁ := fun h => hBvnt (h ▸ hA1)
        have hBvne2 : Bv ≠ A₂ := fun h => hBvnt (h ▸ hA2)
        have hp1 := List.perm_cons_erase hA1S
        have hA2e : A₂ ∈ S.sets.erase A₁ := (List.mem_erase_of_ne (Ne.symm hne)).mpr hA2S
        have hp2 := hp1.trans ((List.perm_cons_erase hA2e).cons A₁)
        have hBve2 : Bv ∈ (S.sets.erase A₁).erase A₂ :=
          (List.mem_erase_of_ne hBvne2).mpr ((List.mem_erase_of_ne hBvne1).mpr hBvS)
        have hv_in1 := (htwos_prop A₁ hA1).2.2.2.1
        have hv_in2 : outElem S₀ A₁ ∈ A₂ := heq ▸ (htwos_prop A₂ hA2).2.2.2.1
        have hvf2 := hall_u_freq2 _ hv1
        have hc : elemFreq S (outElem S₀ A₁) = 1 + (1 +
            ((S.sets.erase A₁).erase A₂).countP (fun X => decide (outElem S₀ A₁ ∈ X))) := by
          rw [elemFreq_eq_countP, hp2.countP_eq, List.countP_cons, List.countP_cons,
            decide_eq_true hv_in1, decide_eq_true hv_in2]; simp only [↓reduceIte]; omega
        have hpos : 0 < ((S.sets.erase A₁).erase A₂).countP
            (fun X => decide (outElem S₀ A₁ ∈ X)) :=
          List.countP_pos_iff.mpr ⟨Bv, hBve2, decide_eq_true hvBv⟩
        omega
      obtain ⟨eP, hePS0, _, hePP, _⟩ := hforced P hP_ps
      have hP_elems : ∀ x ∈ P, x = eP ∨ x ∈ (twoPartners S S₀).map (outElem S₀) := by
        let subF : Finset ℕ := insert eP ((twoPartners S S₀).toFinset.image (outElem S₀))
        have hsubF : subF ⊆ P.toFinset := fun x hx => by
          simp only [subF, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hx ⊢
          rcases hx with rfl | ⟨A, hA, rfl⟩
          · exact hePP
          · exact hall_v_in_P A hA
        have heP_not : eP ∉ (twoPartners S S₀).toFinset.image (outElem S₀) := fun hm => by
          obtain ⟨A, hA, heq⟩ := Finset.mem_image.mp hm
          exact (htwos_prop A (List.mem_toFinset.mp hA)).2.2.1 (heq ▸ hePS0)
        have hcard_sub : subF.card = S₀.length := by
          rw [Finset.card_insert_of_notMem heP_not, Finset.card_image_of_injOn hout_inj,
            List.toFinset_card_of_nodup htwos_nd]
          omega
        have hcard_P : P.toFinset.card ≤ S₀.length := by
          rw [List.toFinset_card_of_nodup (hS.2 P hP_S).1]
          exact hS₀_max P hP_S
        have heqF : subF = P.toFinset := Finset.eq_of_subset_of_card_le hsubF (by omega)
        intro x hx
        have hx' : x ∈ subF := heqF.symm ▸ List.mem_toFinset.mpr hx
        simp only [subF, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hx'
        rcases hx' with rfl | ⟨A, hA, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (List.mem_map.mpr ⟨A, hA, rfl⟩)
      let comp := S₀ :: partnerSets S S₀
      have hcomp_closed : isClosedComp S comp = true := by
        rw [isClosedComp_eq_all]
        rw [List.all_eq_true]; intro B hBS
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hBc : B ∈ comp
        · exact Or.inr hBc
        · left
          by_contra ht
          have ht' : comp.any (fun X => setsShareElem X B) = true := by
            cases h : comp.any (fun X => setsShareElem X B)
            · exact absurd h ht
            · rfl
          obtain ⟨X, hXc, hsh⟩ := List.any_eq_true.mp ht'
          obtain ⟨x, hxX, hxB⟩ := (setsShareElem_eq_true_iff X B).mp hsh
          have hBneS0 : B ≠ S₀ := fun h => hBc (h ▸ List.mem_cons_self)
          have hBe : B ∈ S.sets.erase S₀ := (List.mem_erase_of_ne hBneS0).mpr hBS
          have hBnp : B ∉ partnerSets S S₀ := fun h => hBc (List.mem_cons_of_mem _ h)
          have hBnt : B ∉ twoPartners S S₀ := fun h => hBnp (List.mem_of_mem_filter h)
          rcases List.mem_cons.mp hXc with rfl | hXps
          · exact hdisj_of_not_ps B hBe hBnp x hxX hxB
          · by_cases hX2 : X.length = 2
            · have hXt : X ∈ twoPartners S S₀ := List.mem_filter.mpr ⟨hXps, decide_eq_true hX2⟩
              by_cases hxS0 : x ∈ S₀
              · exact hdisj_of_not_ps B hBe hBnp x hxS0 hxB
              · have hx_out : x = outElem S₀ X := by
                  have hfl := twoPartner_filter_not_S0 hR hS₀ hXt
                  have hx_f : x ∈ X.filter (fun e => decide (e ∉ S₀)) :=
                    List.mem_filter.mpr ⟨hxX, decide_eq_true hxS0⟩
                  rw [hfl, List.mem_singleton] at hx_f
                  exact hx_f
                have hBbig := hall_in_bigs (outElem S₀ X)
                  (List.mem_map.mpr ⟨X, hXt, rfl⟩) B hBS (hx_out ▸ hxB) hBnt
                exact hBnp (List.mem_of_mem_filter hBbig)
            · have hXge3 : 3 ≤ X.length := by
                have := isSCReduced_set_length_ge_two hR
                  (List.mem_of_mem_erase (List.mem_of_mem_filter hXps))
                omega
              have hXbig : X ∈ bigPartners S S₀ :=
                List.mem_filter.mpr ⟨hXps, decide_eq_true hXge3⟩
              rw [hbigs_eq, List.mem_singleton] at hXbig
              subst hXbig
              rcases hP_elems x hxX with rfl | hx_us
              · exact hdisj_of_not_ps B hBe hBnp x hePS0 hxB
              · have hBbig := hall_in_bigs x hx_us B hBS hxB hBnt
                exact hBnp (List.mem_of_mem_filter hBbig)
      have hge6 := hR.2.2.2.2.2.2 S₀ hS₀ comp List.mem_cons_self
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hp
          · exact hS₀
          · exact List.mem_of_mem_erase (List.mem_of_mem_filter hp))
        hcomp_closed
      simp only [comp, List.length_cons] at hge6
      omega

/-- Subcase 2c helper: telescoping set-weight drop when `Bstar ∈ bigPartners S S₀` and all elements
of `S₀` have frequency 2. -/
private theorem scBranch_case2c_big_C_plus {S : SetSystem} (hR : IsSCReduced S) {S₀ Bstar : List ℕ}
    (hpick : pickMaxSet S = some S₀)
    (hall_S0_freq2 : ∀ e ∈ S₀, elemFreq S e = 2)
    (hBbig : Bstar ∈ bigPartners S S₀)
    (hbig2 : 2 ≤ (bigPartners S S₀).length) :
    let dwm := if S₀.length = 3 then 37 else 16
    (bigPartners S S₀).length * dwm + (twoPartners S S₀).length * 37 + (74 - dwm) ≤
      ((S.sets.erase S₀).map (fun B => setWeight B.length -
        setWeight (B.filter (fun e => decide (e ∉ S₀))).length)).sum +
      setWeight (Bstar.filter (fun e => decide (e ∉ S₀))).length ∧
    2 ≤ (Bstar.filter (fun e => decide (e ∉ S₀))).length := by
  obtain ⟨hS₀, hs34, hS₀_max⟩ := pickMaxSet_some_spec hR.1 hpick
  have hS := hR.1
  have hndS : S.sets.Nodup := isSCReduced_nodup_sets hR
  obtain ⟨hps_nd, hforced, huniq_e, _, _, _, htwos_prop⟩ := sc_partition_S0 hR hS₀
  have htwos_nd : (twoPartners S S₀).Nodup := hps_nd.filter _
  intro dwm
  have hBps : Bstar ∈ partnerSets S S₀ := List.mem_of_mem_filter hBbig
  have hBge3 : 3 ≤ Bstar.length := decide_eq_true_eq.mp (List.mem_filter.mp hBbig).2
  have hBstar_S : Bstar ∈ S.sets := List.mem_of_mem_erase (List.mem_of_mem_filter hBps)
  obtain ⟨eB, heBS0, _, heBB, _⟩ := hforced Bstar hBps
  have hB_inter1 : (Bstar.filter (fun e => decide (e ∈ S₀))).length = 1 := by
    have hfilt_eq : Bstar.filter (fun e => decide (e ∈ S₀)) = [eB] := by
      have hndB : (Bstar.filter (fun e => decide (e ∈ S₀))).Nodup :=
        (hS.2 Bstar hBstar_S).1.filter _
      have hmem : ∀ e, e ∈ Bstar.filter (fun e => decide (e ∈ S₀)) ↔ e = eB := fun e => by
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨heB', heS0'⟩
          exact huniq_e Bstar hBps e heS0' eB heBS0
            (hall_S0_freq2 e heS0') (hall_S0_freq2 eB heBS0) heB' heBB
        · rintro rfl; exact ⟨heBB, heBS0⟩
      cases hfl : Bstar.filter (fun e => decide (e ∈ S₀)) with
      | nil => exact absurd ((hmem eB).mpr rfl) (by simp [hfl])
      | cons x xr =>
        have hx : x = eB := (hmem x).mp (by rw [hfl]; exact List.mem_cons_self)
        subst hx
        cases xr with
        | nil => rfl
        | cons y yr =>
          have hy : y = x := (hmem y).mp (by rw [hfl]; simp)
          rw [hfl, hy, List.nodup_cons] at hndB
          exact absurd List.mem_cons_self hndB.1
    rw [hfilt_eq]; rfl
  have hB'_len : (Bstar.filter (fun e => decide (e ∉ S₀))).length = Bstar.length - 1 := by
    have hs' := sc_length_filter_add_not Bstar (fun e => decide (e ∈ S₀))
    have hnot : Bstar.filter (fun e => !decide (e ∈ S₀)) =
        Bstar.filter (fun e => decide (e ∉ S₀)) := by
      apply List.filter_congr; intro e _; by_cases h : e ∈ S₀ <;> simp [h]
    rw [hnot] at hs'; omega
  have hB'_ge2 : 2 ≤ (Bstar.filter (fun e => decide (e ∉ S₀))).length := by omega
  have hB_telesc : setWeight Bstar.length -
      setWeight (Bstar.filter (fun e => decide (e ∉ S₀))).length +
      setWeight (Bstar.filter (fun e => decide (e ∉ S₀))).length = setWeight Bstar.length :=
    Nat.sub_add_cancel (setWeight_mono (by omega))
  have hBw : 74 ≤ setWeight Bstar.length := setWeight_mono hBge3
  have hperm_all : (S.sets.erase S₀).Perm
      (twoPartners S S₀ ++ Bstar :: (bigPartners S S₀).erase Bstar ++
        ((S.sets.erase S₀).filter (fun B => decide (B ∉ partnerSets S S₀)))) := by
    have hps_perm : (partnerSets S S₀).Perm (twoPartners S S₀ ++ bigPartners S S₀) := by
      have hnd_tb : (twoPartners S S₀ ++ bigPartners S S₀).Nodup := by
        rw [List.nodup_append]
        refine ⟨htwos_nd, hps_nd.filter _, fun A h1 B h2 heq => ?_⟩
        subst heq
        have h2a := (htwos_prop A h1).1
        have h3a : 3 ≤ A.length := decide_eq_true_eq.mp (List.mem_filter.mp h2).2
        omega
      rw [List.perm_ext_iff_of_nodup hps_nd hnd_tb]
      intro A
      simp only [List.mem_append, twoPartners_eq_filter, bigPartners_eq_filter, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · intro hA
        have hge2 := isSCReduced_set_length_ge_two hR
          (List.mem_of_mem_erase (List.mem_of_mem_filter hA))
        by_cases h2 : A.length = 2
        · exact Or.inl ⟨hA, h2⟩
        · exact Or.inr ⟨hA, by omega⟩
      · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
    have hpB := List.perm_cons_erase hBbig
    have hps_perm2 : (partnerSets S S₀).Perm
        (twoPartners S S₀ ++ Bstar :: (bigPartners S S₀).erase Bstar) :=
      hps_perm.trans (hpB.append_left (twoPartners S S₀))
    have hnd_all : (partnerSets S S₀ ++
        (S.sets.erase S₀).filter (fun B => decide (B ∉ partnerSets S S₀))).Nodup := by
      rw [List.nodup_append]
      refine ⟨hps_nd, (hndS.erase S₀).filter _, fun A h1 B h2 heq => ?_⟩
      subst heq
      exact (decide_eq_true_eq.mp (List.mem_filter.mp h2).2) h1
    have he_perm : (S.sets.erase S₀).Perm (partnerSets S S₀ ++
        (S.sets.erase S₀).filter (fun B => decide (B ∉ partnerSets S S₀))) := by
      rw [List.perm_ext_iff_of_nodup (hndS.erase S₀) hnd_all]
      intro A; simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      by_cases hAp : A ∈ partnerSets S S₀
      · simp [hAp, List.mem_of_mem_filter hAp]
      · simp [hAp]
    exact he_perm.trans (hps_perm2.append_right _)
  let fdrop (B : List ℕ) : ℕ :=
    setWeight B.length - setWeight (B.filter (fun e => decide (e ∉ S₀))).length
  have htwos_s : (twoPartners S S₀).length * 37 ≤ ((twoPartners S S₀).map fdrop).sum := by
    have haux : ∀ l : List (List ℕ), (∀ A ∈ l, 37 ≤ fdrop A) →
        l.length * 37 ≤ (l.map fdrop).sum := fun l => by
      induction l with
      | nil => intro _; simp
      | cons A r ih =>
        intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := h A List.mem_cons_self
        have := ih fun X hX => h X (List.mem_cons_of_mem _ hX); omega
    exact haux (twoPartners S S₀) fun A hA => by
      obtain ⟨hlen2, _, _, _, _⟩ := htwos_prop A hA
      have hfl := twoPartner_filter_not_S0 hR hS₀ hA
      simp only [fdrop, hlen2, hfl, List.length_singleton]; decide
  have hobigs_s : ((bigPartners S S₀).length - 1) * dwm ≤
      (((bigPartners S S₀).erase Bstar).map fdrop).sum := by
    have hlen_er : ((bigPartners S S₀).erase Bstar).length = (bigPartners S S₀).length - 1 :=
      List.length_erase_of_mem hBbig
    rw [← hlen_er]
    have haux : ∀ l : List (List ℕ), (∀ A ∈ l, dwm ≤ fdrop A) →
        l.length * dwm ≤ (l.map fdrop).sum := fun l => by
      induction l with
      | nil => intro _; simp
      | cons A r ih =>
        intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := h A List.mem_cons_self
        have := ih fun X hX => h X (List.mem_cons_of_mem _ hX)
        have : (r.length + 1) * dwm = dwm + r.length * dwm := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
    exact haux ((bigPartners S S₀).erase Bstar) fun A hA => by
      have hA_ps : A ∈ partnerSets S S₀ := List.mem_of_mem_filter (List.mem_of_mem_erase hA)
      have hAS : A ∈ S.sets := List.mem_of_mem_erase (List.mem_of_mem_filter hA_ps)
      obtain ⟨eA, heAS0, _, heAA, _⟩ := hforced A hA_ps
      have hlt : (A.filter (fun e => decide (e ∉ S₀))).length < A.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨eA, heAA, by simp [heAS0]⟩
      exact setWeight_drop_one_ge_dwm hs34 (isSCReduced_set_length_ge_two hR hAS)
        (hS₀_max A hAS) hlt
  have hmul_sub : (bigPartners S S₀).length * dwm =
      ((bigPartners S S₀).length - 1) * dwm + dwm := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hbig2
    rw [hk]; simp [Nat.add_mul]; omega
  have hdwm_le74 : dwm ≤ 74 := by rcases hs34 with h | h <;> simp [dwm, h]
  have hfB : fdrop Bstar + setWeight (Bstar.filter (fun e => decide (e ∉ S₀))).length =
      setWeight Bstar.length := hB_telesc
  have hsum_perm : ((S.sets.erase S₀).map fdrop).sum =
      ((twoPartners S S₀).map fdrop).sum + (fdrop Bstar +
        (((bigPartners S S₀).erase Bstar).map fdrop).sum) +
      (((S.sets.erase S₀).filter (fun B => decide (B ∉ partnerSets S S₀))).map fdrop).sum := by
    rw [(hperm_all.map fdrop).sum_eq]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  exact ⟨by change _ ≤ ((S.sets.erase S₀).map fdrop).sum + _; omega, hB'_ge2⟩

/-! ### Main Measure-and-Conquer Branching Theorem (`scBranchStep_spec`) -/

/-- Full correctness, size/max-element preservation, strict measure decrease, and
Measure-and-Conquer recurrence bound `scBase⁻¹ ^ Δ₁ + scBase⁻¹ ^ Δ₂ < 1` for `scBranchStep`. -/
theorem scBranchStep_spec {S : SetSystem} (hR : IsSCReduced S) {S₀ : List ℕ}
    (hpick : pickMaxSet S = some S₀) :
    let ((T1, c1), (T2, c2)) := scBranchStep S S₀
    NormalizedSC T1 ∧ NormalizedSC T2 ∧
    scOpt S = optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2)) ∧
    T1.ground.length ≤ S.ground.length ∧ T1.sets.length ≤ S.sets.length ∧
    scMaxElem T1 + T1.ground.length ≤ scMaxElem S + S.ground.length ∧
    T2.ground.length ≤ S.ground.length ∧ T2.sets.length ≤ S.sets.length ∧
    scMaxElem T2 + T2.ground.length ≤ scMaxElem S + S.ground.length ∧
    scMeasure T1 < scMeasure S ∧ scMeasure T2 < scMeasure S ∧
    scBase⁻¹ ^ (scMeasure S - scMeasure T1) + scBase⁻¹ ^ (scMeasure S - scMeasure T2) < 1 := by
  obtain ⟨hS₀, hs34, hS₀_max⟩ := pickMaxSet_some_spec hR.1 hpick
  have hS := hR.1
  have hS0sub : ∀ e ∈ S₀, e ∈ S.ground := (hS.2 S₀ hS₀).2.2
  let s := S₀.length
  let ps := partnerSets S S₀
  let twos := twoPartners S S₀
  let bigs := bigPartners S S₀
  let r2_two := twos.length
  let r2_big := bigs.length
  let r3 := S₀.countP (fun e => decide (elemFreq S e = 3))
  let r4 := S₀.countP (fun e => decide (elemFreq S e = 4))
  let r5 := S₀.countP (fun e => decide (elemFreq S e = 5))
  let r6 := S₀.countP (fun e => decide (6 ≤ elemFreq S e))
  let dwm := if s = 3 then 37 else 16
  let covered (e : ℕ) : Bool := ps.any (fun A => decide (e ∈ A))
  obtain ⟨hps_nd, hforced, _, _, _, hsum_s, htwos_prop⟩ := sc_partition_S0 hR hS₀
  obtain ⟨hS0_U_sum, hT1a_baseD1, hT2_drop_full⟩ := scBranch_base_drops hR hpick
  let T1a := scTakeSet S S₀
  let Sdrop := scDropSet S S₀
  let T2 := scTakeMany Sdrop ps
  have hT1a_norm : NormalizedSC T1a := scTakeSet_normalized hS S₀
  have hSdrop_norm : NormalizedSC Sdrop := scDropSet_normalized hS S₀
  have hT2_norm : NormalizedSC T2 := scTakeMany_normalized hSdrop_norm ps
  have hT2_opt : scOpt Sdrop = (scOpt T2).map (· + ps.length) := by
    apply scTakeMany_opt (S := Sdrop) hps_nd
      (fun A hA => List.mem_of_mem_filter (show A ∈ (S.sets.erase S₀).filter _ from hA))
    intro A hA
    obtain ⟨e, heS0, _, heA, huniq⟩ := hforced A hA
    exact ⟨e, hS0sub e heS0, heA, huniq⟩
  have hT1a_m := scTakeSet_measure hS₀
  have hT1a_baseD1' : scMeasure T1a + scBaseD1 s r2_two r2_big r3 r4 r5 r6 ≤ scMeasure S :=
    hT1a_baseD1
  have hT2_drop_full' : scMeasure T2 + scBaseD2 s r2_two r2_big r3 r4 r5 +
      ((S.ground.filter (fun e => decide (e ∉ S₀) && covered e)).map
        (fun e => elemWeight (elemFreq S e))).sum +
      (((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).map (fun B =>
        setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)).sum ≤
      scMeasure S := hT2_drop_full
  have hT2_baseD2 : scMeasure T2 + scBaseD2 s r2_two r2_big r3 r4 r5 ≤ scMeasure S := by omega
  have hT2_bounds : T2.ground.length ≤ S.ground.length ∧ T2.sets.length ≤ S.sets.length ∧
      scMaxElem T2 + T2.ground.length ≤ scMaxElem S + S.ground.length := by
    have hg : T2.ground.length ≤ S.ground.length := List.length_filter_le _ _
    have hs' : T2.sets.length ≤ S.sets.length := by
      simp only [T2, scTakeMany_sets, Sdrop, scDropSet_sets, List.length_map]
      exact (List.length_filter_le _ _).trans List.length_erase_le
    have hmax : scMaxElem T2 ≤ scMaxElem S := scMaxElem_filter_le_general S _
    exact ⟨hg, hs', by omega⟩
  have hS0_wt_pos : 0 < setWeight s := by
    rcases hs34 with h | h <;> simp [s, h, setWeight_three, setWeight_of_ge_four]
  have hinv_le1 : scBase⁻¹ ≤ 1 := scBase_inv_le_one
  have hinv_nn : (0 : ℝ) ≤ scBase⁻¹ := scBase_inv_nonneg
  rw [scBranchStep_eq]
  dsimp only
  cases hpickU : pickCleanElem S S₀ with
  | none =>
    have hr2_two_zero : r2_two = 0 := pickCleanElem_none_iff hpickU
    have hopt : scOpt S = optionMin ((scOpt T1a).map (· + 1)) ((scOpt T2).map (· + ps.length)) := by
      have hgen := scBranch_opt_general hS₀
      rw [hT2_opt] at hgen
      simpa only [Nat.add_zero, Option.map_id'] using hgen
    have h1_lt : scMeasure T1a < scMeasure S := by
      rw [scBaseD1_eq] at hT1a_baseD1'; dsimp only at hT1a_baseD1'; omega
    have h2_lt : scMeasure T2 < scMeasure S := by
      rw [scBaseD2_eq] at hT2_baseD2; dsimp only at hT2_baseD2; omega
    have hrec : scBase⁻¹ ^ (scMeasure S - scMeasure T1a) +
        scBase⁻¹ ^ (scMeasure S - scMeasure T2) < 1 := by
      have hno2 := sc_branch_no_two (s := s) (r2_big := r2_big) (r3 := r3) (r4 := r4)
        (r5 := r5) (r6 := r6) hs34
        (by change r2_two + r2_big + r3 + r4 + r5 + r6 = s at hsum_s; omega)
      have hle1 : scBaseD1 s 0 r2_big r3 r4 r5 r6 ≤ scMeasure S - scMeasure T1a := by
        rw [← hr2_two_zero]; omega
      have hle2 : scBaseD2 s 0 r2_big r3 r4 r5 ≤ scMeasure S - scMeasure T2 := by
        rw [← hr2_two_zero]; omega
      have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
      have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
      linarith
    have hT1a_max : scMaxElem T1a + T1a.ground.length ≤ scMaxElem S + S.ground.length := by
      have hm : scMaxElem T1a ≤ scMaxElem S := scMaxElem_takeSet_le S S₀
      have hg : T1a.ground.length ≤ S.ground.length := List.length_filter_le _ _
      omega
    exact ⟨hT1a_norm, hT2_norm, hopt, List.length_filter_le _ _,
      by simp only [scTakeSet_sets, List.length_map]; exact List.length_erase_le,
      hT1a_max, hT2_bounds.1, hT2_bounds.2.1, hT2_bounds.2.2, h1_lt, h2_lt, hrec⟩
  | some u =>
    have hu_in_us : u ∈ twos.map (outElem S₀) := pickCleanElem_some_mem hpickU
    obtain ⟨Astar, hAstar_twos, hu_eq⟩ := List.mem_map.mp hu_in_us
    have hr2_two_pos : 0 < r2_two := List.length_pos_of_mem hAstar_twos
    obtain ⟨_, _, hu_notS0, hu_inAstar, hu_ground⟩ := htwos_prop Astar hAstar_twos
    rw [hu_eq] at hu_notS0 hu_inAstar hu_ground
    have hu_T1a : u ∈ T1a.ground := List.mem_filter.mpr ⟨hu_ground, decide_eq_true hu_notS0⟩
    have hunit_T1a : [u] ∈ T1a.sets := by
      have hAstar_e : Astar ∈ S.sets.erase S₀ :=
        List.mem_of_mem_filter (List.mem_of_mem_filter hAstar_twos)
      have hfl := twoPartner_filter_not_S0 hR hS₀ hAstar_twos
      rw [hu_eq] at hfl
      exact List.mem_map.mpr ⟨Astar, hAstar_e, hfl⟩
    have hclean := cleanUnitElem_spec hT1a_norm hu_T1a hunit_T1a
    rcases hcl : cleanUnitElem T1a u with ⟨T1b, c1_extra⟩
    rw [hcl] at hclean
    dsimp only at hclean
    obtain ⟨hT1b_norm, hT1b_opt, hT1b_g, hT1b_s, hT1b_max, hT1b_m1, hT1b_m2⟩ := hclean
    have hopt : scOpt S = optionMin ((scOpt T1b).map (· + (1 + c1_extra)))
        ((scOpt T2).map (· + ps.length)) := by
      have hgen := scBranch_opt_general hS₀
      rw [hT1b_opt, hT2_opt, Option.map_map] at hgen
      have hfn : ((· + 1) ∘ (· + c1_extra)) = (· + (1 + c1_extra)) := by
        funext x; dsimp only [Function.comp_def]; omega
      rw [hfn] at hgen
      simpa only [Nat.add_zero, Option.map_id'] using hgen
    have hT1b_m_le : scMeasure T1b ≤ scMeasure T1a := by omega
    have h1_lt : scMeasure T1b < scMeasure S := by
      rw [scBaseD1_eq] at hT1a_baseD1'; dsimp only at hT1a_baseD1'; omega
    have h2_lt : scMeasure T2 < scMeasure S := by
      rw [scBaseD2_eq] at hT2_baseD2; dsimp only at hT2_baseD2; omega
    have hT1b_bounds : T1b.ground.length ≤ S.ground.length ∧ T1b.sets.length ≤ S.sets.length ∧
        scMaxElem T1b + T1b.ground.length ≤ scMaxElem S + S.ground.length := by
      have hg1 : T1a.ground.length ≤ S.ground.length := List.length_filter_le _ _
      have hs1 : T1a.sets.length ≤ S.sets.length := by
        simp only [T1a, scTakeSet_sets, List.length_map]; exact List.length_erase_le
      have hm1 : scMaxElem T1a ≤ scMaxElem S := scMaxElem_takeSet_le S S₀
      exact ⟨hT1b_g.trans hg1, hT1b_s.trans hs1, by omega⟩
    have hu_freq_T1a : elemFreq T1a u = elemFreq S u := by
      have hp := List.perm_cons_erase hS₀
      simp only [elemFreq_eq_countP, T1a, scTakeSet_sets]
      rw [List.countP_map, hp.countP_eq, List.countP_cons, decide_eq_false hu_notS0]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      congr 1; funext B
      exact decide_eq_decide.mpr ⟨fun h => (List.mem_filter.mp h).1,
        fun h => List.mem_filter.mpr ⟨h, decide_eq_true hu_notS0⟩⟩
    have hu_cov : covered u = true :=
      List.any_eq_true.mpr ⟨Astar, List.mem_of_mem_filter hAstar_twos, decide_eq_true hu_inAstar⟩
    have hu_out_ew : elemWeight (elemFreq S u) ≤
        ((S.ground.filter (fun e => decide (e ∉ S₀) && covered e)).map
          (fun e => elemWeight (elemFreq S e))).sum := by
      have hmem : u ∈ S.ground.filter (fun e => decide (e ∉ S₀) && covered e) :=
        List.mem_filter.mpr ⟨hu_ground, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hu_notS0, hu_cov⟩⟩
      have hp := List.perm_cons_erase hmem
      rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons]; omega
    let remU := ((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).filter
      (fun B => decide (u ∈ B))
    have hremU_drop : remU.length * dwm ≤
        (((S.sets.erase S₀).filter (fun B => decide (B ∉ ps))).map (fun B =>
          setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)).sum := by
      have hsplit := sc_list_sum_filter_split ((S.sets.erase S₀).filter (fun B => decide (B ∉ ps)))
        (fun B => decide (u ∈ B))
        (fun B => setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)
      have heach : ∀ B ∈ remU,
          dwm ≤ setWeight B.length - setWeight (B.filter (fun e => !covered e)).length := by
        intro B hB
        have hBf := List.mem_filter.mp hB
        have huB : u ∈ B := decide_eq_true_eq.mp hBf.2
        have hBS : B ∈ S.sets := List.mem_of_mem_erase (List.mem_of_mem_filter hBf.1)
        have hlt : (B.filter (fun e => !covered e)).length < B.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨u, huB, by simp [hu_cov]⟩
        exact setWeight_drop_one_ge_dwm hs34 (isSCReduced_set_length_ge_two hR hBS)
          (hS₀_max B hBS) hlt
      have haux : ∀ l : List (List ℕ), (∀ B ∈ l, dwm ≤
          setWeight B.length - setWeight (B.filter (fun e => !covered e)).length) →
          l.length * dwm ≤ (l.map (fun B =>
            setWeight B.length - setWeight (B.filter (fun e => !covered e)).length)).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons B r ih =>
          intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := h B List.mem_cons_self
          have := ih fun X hX => h X (List.mem_cons_of_mem _ hX)
          have : (r.length + 1) * dwm = dwm + r.length * dwm := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
      have hrem_le := haux remU heach
      change (remU.map _).sum + _ = _ at hsplit
      omega
    let c := twos.countP (fun A => decide (u ∈ A))
    let T1 : SetSystem := ⟨T1a.ground, T1a.sets.filter (· ≠ [u])⟩
    have hc1 : 1 ≤ c := List.countP_pos_iff.mpr ⟨Astar, hAstar_twos, decide_eq_true hu_inAstar⟩
    have hc2 : c ≤ r2_two := List.countP_le_length
    obtain ⟨hc_le_f, hremU_lb, hT1_freq_le⟩ := scBranch_remU_and_T1_bounds hR hS₀ hu_notS0
    change c ≤ elemFreq S u at hc_le_f
    change elemFreq S u - c - r2_big ≤ remU.length at hremU_lb
    change elemFreq T1 u ≤ elemFreq S u - c at hT1_freq_le
    change r2_two + r2_big + r3 + r4 + r5 + r6 = s at hsum_s
    have hrec : scBase⁻¹ ^ (scMeasure S - scMeasure T1b) +
        scBase⁻¹ ^ (scMeasure S - scMeasure T2) < 1 := by
      by_cases hcase1 : 3 ≤ elemFreq S u
      · -- Case 1: `elemFreq S u ≥ 3`
        by_cases hf6 : 6 ≤ elemFreq S u
        · have hew6 : elemWeight (elemFreq S u) = 60 := by
            rw [elemWeight_of_ge_five (by omega)]
          have hmul_le : (6 - c - r2_big) * dwm ≤ remU.length * dwm :=
            Nat.mul_le_mul_right dwm (by omega)
          have hle1 : scBaseD1 s r2_two r2_big r3 r4 r5 r6 ≤ scMeasure S - scMeasure T1b := by
            omega
          have hle2 : scBaseD2 s r2_two r2_big r3 r4 r5 + 60 + (6 - c - r2_big) * dwm ≤
              scMeasure S - scMeasure T2 := by omega
          have hlt := sc_branch_case1_ge6 (s := s) (r2_two := r2_two) (r2_big := r2_big)
            (r3 := r3) (r4 := r4) (r5 := r5) (r6 := r6) (c := c) hs34 hsum_s hr2_two_pos hc1 hc2
          have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
          have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
          linarith
        · have hf345 : elemFreq S u = 3 ∨ elemFreq S u = 4 ∨ elemFreq S u = 5 := by omega
          have hew_mono := elemWeight_mono hT1_freq_le
          have hmul_le : (elemFreq S u - c - r2_big) * dwm ≤ remU.length * dwm :=
            Nat.mul_le_mul_right dwm hremU_lb
          have hle1 : scBaseD1 s r2_two r2_big r3 r4 r5 r6 +
              (elemWeight (elemFreq S u) - elemWeight (elemFreq S u - c)) ≤
              scMeasure S - scMeasure T1b := by
            change scMeasure T1b + (elemWeight (elemFreq T1a u) - elemWeight (elemFreq T1 u)) ≤
              scMeasure T1a at hT1b_m1
            rw [hu_freq_T1a] at hT1b_m1; omega
          have hle2 : scBaseD2 s r2_two r2_big r3 r4 r5 +
              (elemWeight (elemFreq S u) + (elemFreq S u - c - r2_big) * dwm) ≤
              scMeasure S - scMeasure T2 := by omega
          have hlt := sc_branch_case1_le5 (s := s) (r2_two := r2_two) (r2_big := r2_big)
            (r3 := r3) (r4 := r4) (r5 := r5) (r6 := r6) (c := c) (f := elemFreq S u)
            hs34 hsum_s hr2_two_pos hc1 hc2 hf345 hc_le_f
          have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
          have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
          linarith
      · -- Case 2: EVERY `v ∈ twos.map (outElem S₀)` has `elemFreq S v = 2`
        have hall_u_freq2 := pickCleanElem_all_freq2 hR hS₀ hpickU hcase1
        have hu_freq2 : elemFreq S u = 2 := hall_u_freq2 u hu_in_us
        have hu_ew : elemWeight (elemFreq S u) = 17 := by rw [hu_freq2]; rfl
        obtain ⟨Bstar, hBstar_e, hu_Bstar, hBstar_ge3, hBstar_nt, _⟩ :=
          scBranch_case2_exists_B hR hS₀ hall_u_freq2 hu_in_us
        have hBstar_S : Bstar ∈ S.sets := List.mem_of_mem_erase hBstar_e
        by_cases hrge3 : 0 < r3 + r4 + r5 + r6
        · -- Subcase 2d: `r_ge3 > 0`
          have hpos_lemma := sc_branch_case2_rge3_pos (s := s) (r2_two := r2_two) (r2_big := r2_big)
            (r3 := r3) (r4 := r4) (r5 := r5) (r6 := r6) hs34 hsum_s hr2_two_pos hrge3
          by_cases hbig1 : 1 ≤ r2_big
          · have hle1 : scBaseD1 s r2_two r2_big r3 r4 r5 r6 ≤ scMeasure S - scMeasure T1b := by
              omega
            have hle2 : scBaseD2 s r2_two r2_big r3 r4 r5 + 17 ≤ scMeasure S - scMeasure T2 := by
              omega
            have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
            have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
            have hlt := hpos_lemma.2 hbig1
            linarith
          · have hBstar_np : Bstar ∉ ps := fun hp => by
              have hBbig : Bstar ∈ bigs := List.mem_filter.mpr ⟨hp, decide_eq_true hBstar_ge3⟩
              have : 0 < r2_big := List.length_pos_of_mem hBbig
              omega
            have hBstar_remU : Bstar ∈ remU :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hBstar_e, decide_eq_true hBstar_np⟩,
                decide_eq_true hu_Bstar⟩
            have hrem_pos : 1 ≤ remU.length := List.length_pos_of_mem hBstar_remU
            have hdwm_le : dwm ≤ remU.length * dwm := by
              have := Nat.mul_le_mul_right dwm hrem_pos; simpa using this
            have hle1 : scBaseD1 s r2_two r2_big r3 r4 r5 r6 ≤ scMeasure S - scMeasure T1b := by
              omega
            have hle2 : scBaseD2 s r2_two r2_big r3 r4 r5 + 17 + dwm ≤
                scMeasure S - scMeasure T2 := by omega
            have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
            have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
            have hlt := hpos_lemma.1
            linarith
        · -- Subcase 2a/2b/2c: `r3 = r4 = r5 = r6 = 0`
          have hr3_0 : r3 = 0 := by omega
          have hr4_0 : r4 = 0 := by omega
          have hr5_0 : r5 = 0 := by omega
          have hr6_0 : r6 = 0 := by omega
          have hall_S0_freq2 : ∀ e ∈ S₀, elemFreq S e = 2 := fun e he => by
            have hge2 := hR.2.2.2.1 e (hS0sub e he)
            by_contra hne2
            by_cases h3 : elemFreq S e = 3
            · have : 0 < r3 := List.countP_pos_iff.mpr ⟨e, he, by simp [h3]⟩; omega
            · by_cases h4 : elemFreq S e = 4
              · have : 0 < r4 := List.countP_pos_iff.mpr ⟨e, he, by simp [h4]⟩; omega
              · by_cases h5 : elemFreq S e = 5
                · have : 0 < r5 := List.countP_pos_iff.mpr ⟨e, he, by simp [h5]⟩; omega
                · have : 0 < r6 := List.countP_pos_iff.mpr ⟨e, he, decide_eq_true (by omega)⟩
                  omega
          have hdisj_of_not_ps : ∀ B ∈ S.sets.erase S₀, B ∉ ps → ∀ e ∈ S₀, e ∉ B :=
            fun B hBe hBnp e he heB =>
              hBnp (List.mem_filter.mpr ⟨hBe, List.any_eq_true.mpr
                ⟨e, he, Bool.and_eq_true_iff.mpr
                  ⟨decide_eq_true (hall_S0_freq2 e he), decide_eq_true heB⟩⟩⟩)
          have hgood_disj : Bstar ∉ bigs →
              scBaseD1 s r2_two r2_big 0 0 0 0 + 74 ≤ scMeasure S - scMeasure T1b ∧
              scBaseD2 s r2_two r2_big 0 0 0 + 17 + dwm ≤ scMeasure S - scMeasure T2 := by
            intro hBnb
            have hBnp : Bstar ∉ ps := fun hp =>
              hBnb (List.mem_filter.mpr ⟨hp, decide_eq_true hBstar_ge3⟩)
            have hBdisj : ∀ e ∈ S₀, e ∉ Bstar := hdisj_of_not_ps Bstar hBstar_e hBnp
            have hBfilt : Bstar.filter (fun e => decide (e ∉ S₀)) = Bstar :=
              List.filter_eq_self.mpr fun e he => decide_eq_true fun h => hBdisj e h he
            have hB_T1a : Bstar ∈ T1a.sets := List.mem_map.mpr ⟨Bstar, hBstar_e, hBfilt⟩
            have hT1_f1 : elemFreq T1 u = 1 := by
              have hle1 : elemFreq T1 u ≤ 1 := by omega
              have hB_ne_u : Bstar ≠ [u] := fun h => by rw [h] at hBstar_ge3; simp at hBstar_ge3
              have hB_T1 : Bstar ∈ T1.sets := List.mem_filter.mpr ⟨hB_T1a, decide_eq_true hB_ne_u⟩
              have hpos : 0 < elemFreq T1 u :=
                List.countP_pos_iff.mpr ⟨Bstar, hB_T1, decide_eq_true hu_Bstar⟩
              omega
            have hm2 := hT1b_m2 Bstar hB_T1a hu_Bstar (by omega) hT1_f1
            have hBw : 74 ≤ setWeight Bstar.length := setWeight_mono hBstar_ge3
            have hBremU : Bstar ∈ remU :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hBstar_e, decide_eq_true hBnp⟩,
                decide_eq_true hu_Bstar⟩
            have hrem_pos : 1 ≤ remU.length := List.length_pos_of_mem hBremU
            have hdwm_le : dwm ≤ remU.length * dwm := by
              have := Nat.mul_le_mul_right dwm hrem_pos; simpa using this
            refine ⟨?_, ?_⟩
            · rw [hr3_0, hr4_0, hr5_0, hr6_0] at hT1a_baseD1'; omega
            · rw [hr3_0, hr4_0, hr5_0] at hT2_drop_full'; omega
          by_cases hbig0 : r2_big = 0
          · -- Subcase 2a: `r2_big = 0`, `r2_two = s`
            have hBnb : Bstar ∉ bigs := fun h => by
              have := List.length_pos_of_mem h; omega
            obtain ⟨hle1, hle2⟩ := hgood_disj hBnb
            have hlt := sc_branch_case2_rge3_zero_big0 (s := s) (r2_two := r2_two) hs34 (by omega)
            rw [hbig0, Nat.add_comm _ 74] at hle1; rw [hbig0] at hle2
            have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
            have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
            linarith
          · by_cases hbig1 : r2_big = 1
            · -- Subcase 2b: `r2_big = 1`, `r2_two = s - 1`
              have hex_good_v := scBranch_case2b_exists_good_v hR hpick hall_u_freq2
                hall_S0_freq2 hbig1 (by change r2_two + r2_big = s; omega)
              have hBnb : Bstar ∉ bigs :=
                pickCleanElem_second_tier hpickU hcase1 hex_good_v Bstar hBstar_S hu_Bstar hBstar_nt
              obtain ⟨hle1, hle2⟩ := hgood_disj hBnb
              have hlt := sc_branch_case2_rge3_zero_big1 (s := s) (r2_two := r2_two) hs34 (by omega)
              rw [hbig1, Nat.add_comm _ 74] at hle1; rw [hbig1] at hle2
              have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
              have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
              linarith
            · -- Subcase 2c: `r2_big ≥ 2`, `r_ge3 = 0`
              have hbig2 : 2 ≤ r2_big := by omega
              have hle2 : scBaseD2 s r2_two r2_big 0 0 0 + 17 ≤ scMeasure S - scMeasure T2 := by
                rw [hr3_0, hr4_0, hr5_0] at hT2_drop_full'; omega
              have hle1 : scBaseD1 s r2_two r2_big 0 0 0 0 + (74 - dwm) ≤
                  scMeasure S - scMeasure T1b := by
                by_cases hBnb : Bstar ∉ bigs
                · have := (hgood_disj hBnb).1; omega
                · have hBbig : Bstar ∈ bigs := by tauto
                  obtain ⟨hC_plus, hB'_ge2⟩ :=
                    scBranch_case2c_big_C_plus hR hpick hall_S0_freq2 hBbig hbig2
                  let Bstar' := Bstar.filter (fun e => decide (e ∉ S₀))
                  change 2 ≤ Bstar'.length at hB'_ge2
                  have hB'_T1a : Bstar' ∈ T1a.sets := List.mem_map.mpr ⟨Bstar, hBstar_e, rfl⟩
                  have hu_B' : u ∈ Bstar' :=
                    List.mem_filter.mpr ⟨hu_Bstar, decide_eq_true hu_notS0⟩
                  have hT1_f1 : elemFreq T1 u = 1 := by
                    have hle1' : elemFreq T1 u ≤ 1 := by omega
                    have hB'_ne : Bstar' ≠ [u] := fun h => by
                      rw [h] at hB'_ge2; simp at hB'_ge2
                    have hB'_T1 : Bstar' ∈ T1.sets :=
                      List.mem_filter.mpr ⟨hB'_T1a, decide_eq_true hB'_ne⟩
                    have hpos : 0 < elemFreq T1 u :=
                      List.countP_pos_iff.mpr ⟨Bstar', hB'_T1, decide_eq_true hu_B'⟩
                    omega
                  have hm2 := hT1b_m2 Bstar' hB'_T1a hu_B' hB'_ge2 hT1_f1
                  have hBase0 : scBaseD1 s r2_two r2_big 0 0 0 0 =
                      setWeight s + (r2_two + r2_big) * 17 + r2_big * dwm + r2_two * 37 := by
                    rw [scBaseD1_eq]; simp [dwm]
                  change ((S.ground.filter (fun e => decide (e ∈ S₀))).map
                      (fun e => elemWeight (elemFreq S e))).sum =
                      (r2_two + r2_big) * 17 + r3 * 46 + r4 * 57 + (r5 + r6) * 60 at hS0_U_sum
                  change r2_big * dwm + r2_two * 37 + (74 - dwm) ≤ _ + setWeight Bstar'.length
                    at hC_plus
                  change scMeasure T1a + setWeight s + _ + _ ≤ scMeasure S at hT1a_m
                  rw [hr3_0, hr4_0, hr5_0, hr6_0] at hS0_U_sum
                  omega
              have hlt := sc_branch_case2_rge3_zero_big2 (s := s) (r2_two := r2_two)
                (r2_big := r2_big) hs34 (by omega) hr2_two_pos hbig2
              have hp1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle1
              have hp2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle2
              linarith
    dsimp only
    rw [hcl]
    exact ⟨hT1b_norm, hT2_norm, hopt, hT1b_bounds.1, hT1b_bounds.2.1, hT1b_bounds.2.2,
      hT2_bounds.1, hT2_bounds.2.1, hT2_bounds.2.2, h1_lt, h2_lt, hrec⟩

end Papers.arxiv_1503_02920
