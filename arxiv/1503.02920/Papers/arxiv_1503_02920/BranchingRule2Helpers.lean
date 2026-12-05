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

public import Papers.arxiv_1503_02920.BranchingLow
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Helper Lemmas and Executable Step for B-Rule 2 (3-Variables)

This module provides the helper lemmas, shared clausewise-permutation invariance, and executable
definition of **B-Rule 2** (Lemma `br2`, originally due to Bliznets and Golovnev, IPEC 2012) for
Section 4 of Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT
Algorithm* (`arXiv:1503.02920`).

Given any `IsR1to6Irreducible` formula `F` with `NoBRule1 F` containing a 3-variable, `bRule2Step`
constructs an executable branching with vector `vec ∈ {[1], [6, 1], [4, 2], [3, 3], [5, 6, 3]}`,
which is not inferior to `[6, 1]` (hence not inferior to `[3, 2]`) and satisfies
`charSum vec (ρ(3, 2)) ≤ charSum [6, 1] (ρ(3, 2))` as required by B-Rule 13.

## Main definitions

* `Papers.arxiv_1503_02920.bRule2OnLit`, `bRule2Step`: executable 3-variable branching.

## Main results

* `Papers.arxiv_1503_02920.bRule2Step_sound`, `bRule2Step_none_spec`: soundness, vector family,
  `charSum` dominance, and `NoBRule2` characterization.
* `Papers.arxiv_1503_02920.lemma_br2`: Lemma `br2` (B-Rule 2).
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.BranchingVector

private theorem ne_negate_self' (l : Literal ℕ) : l ≠ l.negate := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]

private theorem negate_inj {a b : Literal ℕ} (h : a.negate = b.negate) : a = b := by
  have h' := congrArg Std.Sat.Literal.negate h
  rwa [negate_negate, negate_negate] at h'

/-! ### Helper lemmas for Subcase 3b(iii) (three singletons in `c₁ = c₂`) -/

/-- Helper for B-Rule 2 Subcase 3b(iii)-A: three distinct singletons `y₁, y₂, y₃ ∈ c₁ ∩ c₂` with
`litOcc F y₁ ≥ 3`, `litOcc F y₂ = 3`, `litOcc F y₃ = 3`. Setting `y₁ = 1` triggers three R-Rule 2
propagations (`z.negate`, `y₂.negate`, `y₃.negate`), yielding a `[6, 1]` branching. -/
theorem bRule2_three_singletons_A {F rest : CNF ℕ} {z y₁ y₂ y₃ : Literal ℕ}
    {c₁ c₂ c₃ : Clause ℕ} (hF : IsR1to6Irreducible F)
    (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁ : z ∉ c₁ ∧ z.negate ∉ c₁) (hc₃ : z ∉ c₃ ∧ z.negate ∉ c₃)
    (hnd_y : [y₁, y₂, y₃].Nodup)
    (hy1_c1 : y₁ ∈ c₁) (hy1_c2 : y₁ ∈ c₂) (hy2_c1 : y₂ ∈ c₁) (hy2_c2 : y₂ ∈ c₂)
    (hy3_c1 : y₃ ∈ c₁) (hy3_c2 : y₃ ∈ c₂)
    (hy1_ge3 : 3 ≤ litOcc F y₁) (hy2_eq3 : litOcc F y₂ = 3) (hy3_eq3 : litOcc F y₃ = 3)
    (hy1_neg : litOcc F y₁.negate = 1)
    (hu2 : [y₂.negate] ∈ rest) (hu3 : [y₃.negate] ∈ rest) (k : ℕ) :
    6 ≤ satByLits F [y₁, z.negate, y₂.negate, y₃.negate] ∧
    (YesInstance F k ↔
      YesInstance (assignLits F [y₁, z.negate, y₂.negate, y₃.negate])
        (k - satByLits F [y₁, z.negate, y₂.negate, y₃.negate]) ∨
      YesInstance (assignLit F y₁.negate) (k - 1)) := by
  have hz_pos : 0 < litOcc F z := by
    rw [litOcc_perm hperm, litOcc_cons]; simp
  have hz_neg1 : litOcc F z.negate = 1 := by
    rw [litOcc_perm hperm, litOcc_cons, litOcc_cons, litOcc_cons, hrest_zn]
    have h1 : z.negate ∉ z :: c₁ := by simp [(ne_negate_self' z).symm, hc₁.2]
    have h2 : z.negate ∉ z :: c₂ := by
      have hc2F : z :: c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      exact hF.no_taut_pair hc2F List.mem_cons_self
    simp [h1, h2]
  have hc3F : z.negate :: c₃ ∈ F :=
    hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have not_in_c3 {y : Literal ℕ} (hy_neg : litOcc F y.negate = 1) : y ∉ c₃ := fun hy3 => by
    have hy_ne_zn : y ≠ z.negate := fun e => hc₃.2 (e ▸ hy3)
    have := hF.noR6 z hz_pos hz_neg1 (z.negate :: c₃) hc3F List.mem_cons_self y
      (List.mem_cons_of_mem _ hy3) hy_ne_zn
    omega
  have hy1_not3 : y₁ ∉ z.negate :: c₃ := by
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => hc₁.2 (e ▸ hy1_c1), not_in_c3 hy1_neg⟩
  have h12 : y₁ ≠ y₂ := by simp only [List.nodup_cons, List.mem_cons] at hnd_y; tauto
  have h13 : y₁ ≠ y₃ := by simp only [List.nodup_cons, List.mem_cons] at hnd_y; tauto
  have h23 : y₂ ≠ y₃ := by simp only [List.nodup_cons, List.mem_cons] at hnd_y; tauto
  have hcomp_c1 : ∀ a ∈ c₁, ∀ b ∈ c₁, a ≠ b.negate := fun a ha b hb e =>
    hF.no_taut_pair (hperm.symm.subset List.mem_cons_self) (List.mem_cons_of_mem z hb)
      (List.mem_cons_of_mem z (e ▸ ha))
  have hcons : ConsistentLits [y₁, z.negate, y₂.negate, y₃.negate] := by
    intro l hl hln
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hln with h | h | h | h
    · exact (ne_negate_self' _).symm h
    · exact hc₁.1 (negate_inj h ▸ hy1_c1)
    · exact h12 (negate_inj h)
    · exact h13 (negate_inj h)
    · rw [negate_negate] at h; exact hc₁.1 (h.symm ▸ hy1_c1)
    · exact (ne_negate_self' _).symm h
    · rw [negate_negate] at h; exact hc₁.2 (by rw [h, negate_negate]; exact hy2_c1)
    · rw [negate_negate] at h; exact hc₁.2 (by rw [h, negate_negate]; exact hy3_c1)
    · rw [negate_negate] at h; exact h12 h.symm
    · rw [negate_negate] at h; exact hc₁.2 (h.symm ▸ hy2_c1)
    · exact (ne_negate_self' _).symm h
    · rw [negate_negate] at h; exact hcomp_c1 y₂ hy2_c1 y₃ hy3_c1 h
    · rw [negate_negate] at h; exact h13 h.symm
    · rw [negate_negate] at h; exact hc₁.2 (h.symm ▸ hy3_c1)
    · rw [negate_negate] at h; exact hcomp_c1 y₃ hy3_c1 y₂ hy2_c1 h
    · exact (ne_negate_self' _).symm h
  set F₁ := assignLit F y₁
  set F₂ := assignLit F₁ z.negate
  set F₃ := assignLit F₂ y₂.negate
  have hF1_z0 : litOcc F₁ z = 0 := by
    rw [litOcc_eq_zero_iff]
    intro c hc hzc
    obtain ⟨_, c₀, hc₀F, hy1n, rfl⟩ := mem_assignLit_iff.mp hc
    have hzc0 : z ∈ c₀ := List.mem_of_mem_filter hzc
    have hcm := hperm.subset hc₀F
    simp only [List.mem_cons] at hcm
    rcases hcm with rfl | rfl | rfl | hr
    · exact hy1n (List.mem_cons_of_mem z hy1_c1)
    · exact hy1n (List.mem_cons_of_mem z hy1_c2)
    · simp only [List.mem_cons] at hzc0
      rcases hzc0 with h | h
      · exact ne_negate_self' z h
      · exact hc₃.1 h
    · exact (litOcc_eq_zero_iff rest z).mp hrest_z c₀ hr hzc0
  have hF1_zn_pos : 0 < litOcc F₁ z.negate := by
    rw [litOcc_pos_iff]
    have hne : z.negate ≠ y₁.negate := fun e => hc₁.1 (negate_inj e ▸ hy1_c1)
    have hmem : z.negate ∈ (z.negate :: c₃).filter (· ≠ y₁.negate) :=
      List.mem_filter.mpr ⟨List.mem_cons_self, by simp [hne]⟩
    exact ⟨_, mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hmem, _, hc3F, hy1_not3, rfl⟩, hmem⟩
  -- Helper: a unit clause [w] ∈ rest with w ≠ a and w ≠ a.negate survives assignLit unchanged
  have unit_surv {G : CNF ℕ} {w a : Literal ℕ} (hw : [w] ∈ G) (h1 : w ≠ a) (h2 : w ≠ a.negate) :
      [w] ∈ assignLit G a := by
    refine mem_assignLit_iff.mpr ⟨by simp, [w], hw, by simp [h1.symm], ?_⟩
    simp [h2]
  have hu2_F : [y₂.negate] ∈ F :=
    hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu2)))
  have hu3_F : [y₃.negate] ∈ F :=
    hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu3)))
  have hu2_F2 : [y₂.negate] ∈ F₂ := by
    have hu2_F1 : [y₂.negate] ∈ F₁ :=
      unit_surv hu2_F (fun e => hcomp_c1 y₁ hy1_c1 y₂ hy2_c1 e.symm)
        (fun e => h12 (negate_inj e).symm)
    exact unit_surv hu2_F1 (fun e => hc₁.1 (negate_inj e.symm ▸ hy2_c1))
      (fun e => hc₁.2 (by rw [negate_negate] at e; rw [← e, negate_negate]; exact hy2_c1))
  have hu3_F3 : [y₃.negate] ∈ F₃ := by
    have hu3_F1 : [y₃.negate] ∈ F₁ :=
      unit_surv hu3_F (fun e => hcomp_c1 y₁ hy1_c1 y₃ hy3_c1 e.symm)
        (fun e => h13 (negate_inj e).symm)
    have hu3_F2 : [y₃.negate] ∈ F₂ := unit_surv hu3_F1
      (fun e => hc₁.1 (negate_inj e.symm ▸ hy3_c1))
      (fun e => hc₁.2 (by rw [negate_negate] at e; rw [← e, negate_negate]; exact hy3_c1))
    exact unit_surv hu3_F2 (fun e => h23 (negate_inj e).symm)
      (fun e => hcomp_c1 y₂ hy2_c1 y₃ hy3_c1 (by rw [negate_negate] at e; exact e.symm))
  have hunit_occ_pos : ∀ {G : CNF ℕ} {w : Literal ℕ}, [w] ∈ G → 1 ≤ unitOcc G w :=
    fun {G w} h => by
      have : 0 < unitOcc G w := by
        simp only [unitOcc_eq_countP, List.countP_pos_iff, decide_eq_true_eq]
        exact ⟨_, h, rfl⟩
      omega
  have hlit_pos_of_unit : ∀ {G : CNF ℕ} {w : Literal ℕ}, [w] ∈ G → 1 ≤ litOcc G w :=
    fun {G w} h => by
      have : 0 < litOcc G w := (litOcc_pos_iff G w).mpr ⟨_, h, List.mem_cons_self⟩
      omega
  have hF1_y_le1 : ∀ {y : Literal ℕ}, y ∈ c₁ → y ∈ c₂ → litOcc F y = 3 → litOcc F₁ y ≤ 1 := by
    intro y hyc1 hyc2 hy3
    have hperm1 : F₁.Perm (assignLit ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) y₁) := by
      dsimp only [F₁]; rw [assignLit_eq_filter_map]
      exact ((hperm.filter _).map _).filter _
    rw [litOcc_perm hperm1, assignLit_cons, assignLit_cons]
    simp only [List.mem_cons_of_mem z hy1_c1, List.mem_cons_of_mem z hy1_c2, ↓reduceIte]
    have hle := litOcc_assignLit_le ((z.negate :: c₃) :: rest) y₁ y
    have hocc := litOcc_perm hperm y
    rw [litOcc_cons, litOcc_cons] at hocc
    simp only [List.mem_cons_of_mem z hyc1, List.mem_cons_of_mem z hyc2, ↓reduceIte] at hocc
    omega
  have hF2_y2_le : litOcc F₂ y₂.negate.negate ≤ unitOcc F₂ y₂.negate := by
    rw [negate_negate]
    have h1 : litOcc F₂ y₂ ≤ 1 := (litOcc_assignLit_le F₁ z.negate y₂).trans
      (hF1_y_le1 hy2_c1 hy2_c2 hy2_eq3)
    have h2 := hunit_occ_pos hu2_F2
    omega
  have hF3_y3_le : litOcc F₃ y₃.negate.negate ≤ unitOcc F₃ y₃.negate := by
    rw [negate_negate]
    have h1 : litOcc F₃ y₃ ≤ 1 := (litOcc_assignLit_le F₂ y₂.negate y₃).trans
      ((litOcc_assignLit_le F₁ z.negate y₃).trans (hF1_y_le1 hy3_c1 hy3_c2 hy3_eq3))
    have h2 := hunit_occ_pos hu3_F3
    omega
  have hsat_eq : satByLits F [y₁, z.negate, y₂.negate, y₃.negate] =
      litOcc F y₁ + litOcc F₁ z.negate + litOcc F₂ y₂.negate + litOcc F₃ y₃.negate := by
    have hn1 : y₁.negate ∉ [z.negate, y₂.negate, y₃.negate] := fun hm =>
      hcons y₁ List.mem_cons_self (List.mem_cons_of_mem _ hm)
    have hn2 : z.negate.negate ∉ [y₂.negate, y₃.negate] := fun hm =>
      hcons z.negate (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hn3 : y₂.negate.negate ∉ [y₃.negate] := fun hm =>
      hcons y₂.negate (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    rw [satByLits_cons_of_notMem hn1, satByLits_cons_of_notMem hn2,
      satByLits_cons_of_notMem hn3, satByLits_cons_of_notMem (by simp), satByLits_nil]
    dsimp only [F₁, F₂, F₃]
    omega
  have hsat_ge6 : 6 ≤ satByLits F [y₁, z.negate, y₂.negate, y₃.negate] := by
    have h2 := hlit_pos_of_unit hu2_F2
    have h3 := hlit_pos_of_unit hu3_F3
    omega
  have hbr := yesInstance_branchOnLit_iff F k y₁
  simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, hy1_neg] at hbr
  have hchain : YesInstance F₁ (k - litOcc F y₁) ↔
      YesInstance (assignLits F [y₁, z.negate, y₂.negate, y₃.negate])
        (k - satByLits F [y₁, z.negate, y₂.negate, y₃.negate]) := by
    have hs1 := yesInstance_assignLit_pure (F := F₁) (w := z.negate)
      (by rw [negate_negate]; exact hF1_z0) (k - litOcc F y₁)
    have hs2 := rRule2_safe hF2_y2_le (k - litOcc F y₁ - litOcc F₁ z.negate)
    have hs3 := rRule2_safe hF3_y3_le (k - litOcc F y₁ - litOcc F₁ z.negate - litOcc F₂ y₂.negate)
    have hsub : k - litOcc F y₁ - litOcc F₁ z.negate - litOcc F₂ y₂.negate - litOcc F₃ y₃.negate =
        k - satByLits F [y₁, z.negate, y₂.negate, y₃.negate] := by rw [hsat_eq]; omega
    rw [hs1, hs2, hs3, hsub]
    rfl
  exact ⟨hsat_ge6, by rw [hbr, hchain]⟩

/-- Helper for B-Rule 2 Subcase 3b(iii)-B: three distinct singletons `y₁, y₂, y₃ ∈ c₁ ∩ c₂` with
`c₁.length = 3`, `litOcc F y₁ = 4`, `litOcc F y₂ = 4`. Gives the 3-way `[5, 6, 3]` branching. -/
theorem bRule2_three_singletons_B {F rest : CNF ℕ} {z y₁ y₂ : Literal ℕ}
    {c₁ c₂ c₃ : Clause ℕ} (hF : IsR1to6Irreducible F)
    (hperm : F.Perm ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁ : z ∉ c₁ ∧ z.negate ∉ c₁) (hc₂ : z ∉ c₂ ∧ z.negate ∉ c₂)
    (hc₃ : z ∉ c₃ ∧ z.negate ∉ c₃)
    (hlen1 : c₁.length = 3) (h12 : y₁ ≠ y₂)
    (hy1_c1 : y₁ ∈ c₁) (hy1_c2 : y₁ ∈ c₂) (hy2_c1 : y₂ ∈ c₁) (hy2_c2 : y₂ ∈ c₂)
    (hy1_eq4 : litOcc F y₁ = 4) (hy2_eq4 : litOcc F y₂ = 4)
    (hy1_neg : litOcc F y₁.negate = 1) (hy2_neg : litOcc F y₂.negate = 1)
    (hu1 : [y₁.negate] ∈ rest) (hu2 : [y₂.negate] ∈ rest) (k : ℕ) :
    let b1 := (assignLits F [y₁, z.negate], k - satByLits F [y₁, z.negate])
    let b2 := (assignLits F [y₁.negate, y₂, z.negate], k - satByLits F [y₁.negate, y₂, z.negate])
    let b3 := reduceOnce (assignLits F [y₁.negate, y₂.negate]) (k - 2)
    ValidBranching F k [b1, b2, b3] [5, 6, 3] := by
  have hc1F : z :: c₁ ∈ F := hperm.symm.subset List.mem_cons_self
  have hc3F : z.negate :: c₃ ∈ F :=
    hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hz_pos : 0 < litOcc F z := by rw [litOcc_perm hperm, litOcc_cons]; simp
  have hz_neg1 : litOcc F z.negate = 1 := by
    rw [litOcc_perm hperm, litOcc_cons, litOcc_cons, litOcc_cons, hrest_zn]
    have h1 : z.negate ∉ z :: c₁ := by simp [(ne_negate_self' z).symm, hc₁.2]
    have h2 : z.negate ∉ z :: c₂ := by simp [(ne_negate_self' z).symm, hc₂.2]
    simp [h1, h2]
  have not_in_c3 {y : Literal ℕ} (hy_neg : litOcc F y.negate = 1) : y ∉ c₃ := fun hy3 => by
    have hy_ne_zn : y ≠ z.negate := fun e => hc₃.2 (e ▸ hy3)
    have := hF.noR6 z hz_pos hz_neg1 (z.negate :: c₃) hc3F List.mem_cons_self y
      (List.mem_cons_of_mem _ hy3) hy_ne_zn
    omega
  have hy1_not3 : y₁ ∉ z.negate :: c₃ := by
    simp only [List.mem_cons, not_or]; exact ⟨fun e => hc₁.2 (e ▸ hy1_c1), not_in_c3 hy1_neg⟩
  have hy2_not3 : y₂ ∉ z.negate :: c₃ := by
    simp only [List.mem_cons, not_or]; exact ⟨fun e => hc₁.2 (e ▸ hy2_c1), not_in_c3 hy2_neg⟩
  have hcomp_12 : y₁ ≠ y₂.negate := fun e =>
    hF.no_taut_pair hc1F (List.mem_cons_of_mem z hy2_c1) (List.mem_cons_of_mem z (e ▸ hy1_c1))
  have hy1n_not_z : ∀ c ∈ [(z :: c₁), (z :: c₂), (z.negate :: c₃)], y₁.negate ∉ c := by
    have hrest_y1n : 1 ≤ litOcc rest y₁.negate := by
      have : 0 < litOcc rest y₁.negate := (litOcc_pos_iff rest y₁.negate).mpr ⟨_, hu1, by simp⟩
      omega
    have hocc := litOcc_perm hperm y₁.negate
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hocc
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> intro hm <;> simp only [hm, ↓reduceIte] at hocc <;> omega
  have hy2n_not_z : ∀ c ∈ [(z :: c₁), (z :: c₂), (z.negate :: c₃)], y₂.negate ∉ c := by
    have hrest_y2n : 1 ≤ litOcc rest y₂.negate := by
      have : 0 < litOcc rest y₂.negate := (litOcc_pos_iff rest y₂.negate).mpr ⟨_, hu2, by simp⟩
      omega
    have hocc := litOcc_perm hperm y₂.negate
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hocc
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> intro hm <;> simp only [hm, ↓reduceIte] at hocc <;> omega
  -- Branch 1: y₁ = 1 then pure z.negate (4 + 1 = 5)
  have hF1_z0 : litOcc (assignLit F y₁) z = 0 := by
    rw [litOcc_eq_zero_iff]
    intro c hc hzc
    obtain ⟨_, c₀, hc₀F, hy1n, rfl⟩ := mem_assignLit_iff.mp hc
    have hzc0 : z ∈ c₀ := List.mem_of_mem_filter hzc
    have hcm := hperm.subset hc₀F
    simp only [List.mem_cons] at hcm
    rcases hcm with rfl | rfl | rfl | hr
    · exact hy1n (List.mem_cons_of_mem z hy1_c1)
    · exact hy1n (List.mem_cons_of_mem z hy1_c2)
    · simp only [List.mem_cons] at hzc0
      rcases hzc0 with h | h
      · exact ne_negate_self' z h
      · exact hc₃.1 h
    · exact (litOcc_eq_zero_iff rest z).mp hrest_z c₀ hr hzc0
  have hF1_zn_pos : 1 ≤ litOcc (assignLit F y₁) z.negate := by
    have hne : z.negate ≠ y₁.negate := fun e => hc₁.1 (negate_inj e ▸ hy1_c1)
    have hmem : z.negate ∈ (z.negate :: c₃).filter (· ≠ y₁.negate) :=
      List.mem_filter.mpr ⟨List.mem_cons_self, by simp [hne]⟩
    have : 0 < litOcc (assignLit F y₁) z.negate :=
      (litOcc_pos_iff _ _).mpr ⟨_, mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hmem, _, hc3F,
        hy1_not3, rfl⟩, hmem⟩
    omega
  have hsat1 : 5 ≤ satByLits F [y₁, z.negate] := by
    have hn : y₁.negate ∉ [z.negate] := by
      simp only [List.mem_singleton]
      exact fun e => hc₁.1 (negate_inj e.symm ▸ hy1_c1)
    rw [satByLits_cons_of_notMem hn, satByLits_cons_of_notMem (by simp), satByLits_nil]
    omega
  have hb1_iff : YesInstance (assignLit F y₁) (k - 4) ↔
      YesInstance (assignLits F [y₁, z.negate]) (k - satByLits F [y₁, z.negate]) := by
    have hn : y₁.negate ∉ [z.negate] := by
      simp only [List.mem_singleton]
      exact fun e => hc₁.1 (negate_inj e.symm ▸ hy1_c1)
    have hs := yesInstance_assignLit_pure (F := assignLit F y₁) (w := z.negate)
      (by rw [negate_negate]; exact hF1_z0) (k - 4)
    have hsub : k - 4 - litOcc (assignLit F y₁) z.negate = k - satByLits F [y₁, z.negate] := by
      rw [satByLits_cons_of_notMem hn, satByLits_cons_of_notMem (by simp), satByLits_nil, hy1_eq4]
      omega
    rw [hs, hsub]; rfl
  -- Analyze F' := assignLit F y₁.negate
  set F' := assignLit F y₁.negate
  have hF'_perm : F'.Perm
      ((z :: c₁.filter (· ≠ y₁)) :: (z :: c₂.filter (· ≠ y₁)) ::
        (z.negate :: c₃.filter (· ≠ y₁)) :: assignLit rest y₁.negate) := by
    have hp0 : F'.Perm
        (assignLit ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: rest) y₁.negate) := by
      dsimp only [F']; rw [assignLit_eq_filter_map]
      exact ((hperm.filter _).map _).filter _
    have hfilt_eq : ∀ c : Clause ℕ, c.filter (· ≠ y₁.negate.negate) = c.filter (· ≠ y₁) :=
      fun c => by congr 1; funext x; rw [negate_negate]
    have hz_ne_y1 : z ≠ y₁ := fun e => hc₁.1 (e ▸ hy1_c1)
    have hzn_ne_y1 : z.negate ≠ y₁ := fun e => hc₁.2 (e ▸ hy1_c1)
    have he1 : ((z :: c₁).filter (· ≠ y₁.negate.negate)) = z :: c₁.filter (· ≠ y₁) := by
      rw [hfilt_eq, List.filter_cons]; simp [hz_ne_y1]
    have he2 : ((z :: c₂).filter (· ≠ y₁.negate.negate)) = z :: c₂.filter (· ≠ y₁) := by
      rw [hfilt_eq, List.filter_cons]; simp [hz_ne_y1]
    have he3 :
        ((z.negate :: c₃).filter (· ≠ y₁.negate.negate)) = z.negate :: c₃.filter (· ≠ y₁) := by
      rw [hfilt_eq, List.filter_cons]; simp [hzn_ne_y1]
    rw [assignLit_cons, assignLit_cons, assignLit_cons] at hp0
    have hn1 := hy1n_not_z (z :: c₁) (by simp)
    have hn2 := hy1n_not_z (z :: c₂) (by simp)
    have hn3 := hy1n_not_z (z.negate :: c₃) (by simp)
    simp only [hn1, hn2, hn3, he1, he2, he3, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte] at hp0
    exact hp0
  -- In F', litOcc F' y₂ = 4 and litOcc F' y₂.negate = 1!
  have hF'_y2_eq4 : litOcc F' y₂ = 4 := by
    -- Only [y₁.negate] is deleted from F by assignLit F y₁.negate, and y₂ ∉ [y₁.negate] and y₂ ≠ y₁
    have hle : litOcc F' y₂ ≤ 4 := (litOcc_assignLit_le F y₁.negate y₂).trans hy2_eq4.le
    -- Conversely, every clause of F containing y₂ does NOT contain y₁.negate (since [y₁.negate]
    -- is the only clause containing y₁.negate, and y₂ ≠ y₁.negate), so it survives with y₂!
    have hge : litOcc F y₂ ≤ litOcc F' y₂ := by
      have hy1_only : ∀ c ∈ F, y₁.negate ∈ c → c = [y₁.negate] := by
        obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hu1
        have hp' :
            F.Perm ([y₁.negate] :: (z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: (l₁ ++ l₂)) := by
          have hm := List.perm_middle
            (l₁ := (z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: l₁) (l₂ := l₂) (a := [y₁.negate])
          simp only [List.cons_append] at hm
          exact (hperm.trans (by rw [hsplit])).trans hm
        have htail0 : litOcc ((z :: c₁) :: (z :: c₂) :: (z.negate :: c₃) :: (l₁ ++ l₂)) y₁.negate =
            0 := by
          have := litOcc_perm hp' y₁.negate
          rw [litOcc_cons] at this
          simp only [List.mem_singleton, ↓reduceIte] at this; omega
        intro c hcF hmem
        have hcm := hp'.subset hcF
        simp only [List.mem_cons] at hcm
        rcases hcm with rfl | hrest
        · rfl
        · exact absurd hmem ((litOcc_eq_zero_iff _ _).mp htail0 c (by
            simp only [List.mem_cons]; exact hrest))
      -- Count clauses containing y₂ directly by induction on F
      have hcount : ∀ G : CNF ℕ, (∀ c ∈ G, y₁.negate ∈ c → y₂ ∉ c) →
          litOcc G y₂ ≤ litOcc (assignLit G y₁.negate) y₂ := by
        intro G hG
        induction G with
        | nil => simp [assignLit_nil, litOcc_nil]
        | cons c G ih =>
          rw [assignLit_cons, litOcc_cons]
          have ih' := ih fun d hd => hG d (List.mem_cons_of_mem _ hd)
          by_cases h1 : y₁.negate ∈ c
          · have h2 : y₂ ∉ c := hG c List.mem_cons_self h1
            simp only [h1, h2, ↓reduceIte]; omega
          · by_cases h2 : y₂ ∈ c
            · have hf : y₂ ∈ c.filter (· ≠ y₁.negate.negate) :=
                List.mem_filter.mpr ⟨h2, by rw [negate_negate]; simp [h12.symm]⟩
              have hne : (c.filter (· ≠ y₁.negate.negate)).isEmpty = false :=
                List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hf)
              simp only [h1, h2, hne, Bool.false_eq_true, ↓reduceIte, litOcc_cons, hf]
              omega
            · simp only [h1, h2, ↓reduceIte]
              cases (c.filter (· ≠ y₁.negate.negate)).isEmpty
              · simp only [Bool.false_eq_true, ↓reduceIte, litOcc_cons]; omega
              · simp only [↓reduceIte]; omega
      refine hcount F fun c hcF h1 h2 => ?_
      have heq := hy1_only c hcF h1
      rw [heq, List.mem_singleton] at h2
      exact hcomp_12 (by
        have := congrArg Std.Sat.Literal.negate h2; simpa [negate_negate] using this.symm)
    omega
  have hF'_y2n_eq1 : litOcc F' y₂.negate = 1 := by
    have hle : litOcc F' y₂.negate ≤ 1 :=
      (litOcc_assignLit_le F y₁.negate y₂.negate).trans hy2_neg.le
    have hu2F : [y₂.negate] ∈ F := hperm.symm.subset
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu2)))
    have hu2F' : [y₂.negate] ∈ F' := mem_assignLit_iff.mpr ⟨by simp, [y₂.negate], hu2F,
      by simp only [List.mem_singleton]; intro e
         exact h12 (by have := congrArg Std.Sat.Literal.negate e; simpa [negate_negate] using this),
      by rw [negate_negate]; simp [hcomp_12.symm]⟩
    have hpos : 0 < litOcc F' y₂.negate := (litOcc_pos_iff _ _).mpr ⟨_, hu2F', by simp⟩
    omega
  -- Branch 2: y₁ = 0, y₂ = 1 then pure z.negate (1 + 4 + 1 = 6)
  have hF'2_z0 : litOcc (assignLit F' y₂) z = 0 := by
    rw [litOcc_eq_zero_iff]
    intro c hc hzc
    obtain ⟨_, c₀, hc₀F', hy2n, rfl⟩ := mem_assignLit_iff.mp hc
    have hzc0 : z ∈ c₀ := List.mem_of_mem_filter hzc
    have hcm := hF'_perm.subset hc₀F'
    simp only [List.mem_cons] at hcm
    rcases hcm with rfl | rfl | rfl | hr
    · exact hy2n (List.mem_cons_of_mem z (List.mem_filter.mpr ⟨hy2_c1, by simp [h12.symm]⟩))
    · exact hy2n (List.mem_cons_of_mem z (List.mem_filter.mpr ⟨hy2_c2, by simp [h12.symm]⟩))
    · simp only [List.mem_cons] at hzc0
      rcases hzc0 with h | h
      · exact ne_negate_self' z h
      · exact hc₃.1 (List.mem_of_mem_filter h)
    · exact (litOcc_eq_zero_iff _ z).mp
        (Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest y₁.negate z).trans hrest_z.le))
        c₀ hr hzc0
  have hF'2_zn_pos : 1 ≤ litOcc (assignLit F' y₂) z.negate := by
    have hc3F' : z.negate :: c₃.filter (· ≠ y₁) ∈ F' :=
      hF'_perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hy2_not3' : y₂ ∉ z.negate :: c₃.filter (· ≠ y₁) := fun hm => by
      simp only [List.mem_cons] at hm
      rcases hm with h | h
      · exact hc₁.2 (h ▸ hy2_c1)
      · exact hy2_not3 (List.mem_cons_of_mem _ (List.mem_of_mem_filter h))
    have hne : z.negate ≠ y₂.negate := fun e => hc₁.1 (negate_inj e ▸ hy2_c1)
    have hmem : z.negate ∈ (z.negate :: c₃.filter (· ≠ y₁)).filter (· ≠ y₂.negate) :=
      List.mem_filter.mpr ⟨List.mem_cons_self, by simp [hne]⟩
    have : 0 < litOcc (assignLit F' y₂) z.negate :=
      (litOcc_pos_iff _ _).mpr ⟨_, mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hmem, _, hc3F',
        hy2_not3', rfl⟩, hmem⟩
    omega
  have hsat2_eq : satByLits F [y₁.negate, y₂, z.negate] =
      1 + 4 + litOcc (assignLit F' y₂) z.negate := by
    have hn1 : y₁.negate.negate ∉ [y₂, z.negate] := by
      rw [negate_negate]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h12, fun e => hc₁.2 (e.symm ▸ hy1_c1)⟩
    have hn2 : y₂.negate ∉ [z.negate] := by
      simp only [List.mem_singleton]
      exact fun e => hc₁.1 (negate_inj e.symm ▸ hy2_c1)
    rw [satByLits_cons_of_notMem hn1, satByLits_cons_of_notMem hn2,
      satByLits_cons_of_notMem (by simp), satByLits_nil, hy1_neg]
    dsimp only [F'] at hF'_y2_eq4 ⊢
    rw [hF'_y2_eq4]
    omega
  have hb2_iff : YesInstance (assignLit F' y₂) (k - 1 - 4) ↔
      YesInstance (assignLits F [y₁.negate, y₂, z.negate])
        (k - satByLits F [y₁.negate, y₂, z.negate]) := by
    have hs := yesInstance_assignLit_pure (F := assignLit F' y₂) (w := z.negate)
      (by rw [negate_negate]; exact hF'2_z0) (k - 1 - 4)
    have hsub : k - 1 - 4 - litOcc (assignLit F' y₂) z.negate =
        k - satByLits F [y₁.negate, y₂, z.negate] := by rw [hsat2_eq]; omega
    rw [hs, hsub]; rfl
  -- Branch 3: y₁ = 0, y₂ = 0 then reduceOnce (R-Rule 4 fires on z!)
  have hF'_not_irred : ¬ IsR1to6Irreducible (assignLit F' y₂.negate) := by
    have hnd_c1 : c₁.Nodup := (List.nodup_cons.mp (hF.wf _ hc1F).1).2
    have hnd1' : (z :: c₁.filter (· ≠ y₁)).Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun hm => hc₁.1 (List.mem_of_mem_filter hm), hnd_c1.filter _⟩
    have hlen1' : (c₁.filter (· ≠ y₁)).length = 2 := by
      have hp := clause_perm_cons_filter hnd_c1 hy1_c1
      have hl := hp.length_eq; simp only [List.length_cons] at hl; omega
    exact not_irred_assignLit_r4 hnd1' hF'_perm
      (Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest y₁.negate z).trans hrest_z.le))
      (Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest y₁.negate z.negate).trans hrest_zn.le))
      ⟨fun hm => hc₁.1 (List.mem_of_mem_filter hm), fun hm => hc₁.2 (List.mem_of_mem_filter hm)⟩
      ⟨fun hm => hc₂.1 (List.mem_of_mem_filter hm), fun hm => hc₂.2 (List.mem_of_mem_filter hm)⟩
      ⟨fun hm => hc₃.1 (List.mem_of_mem_filter hm), fun hm => hc₃.2 (List.mem_of_mem_filter hm)⟩
      (List.mem_filter.mpr ⟨hy2_c1, by simp [h12.symm]⟩) hlen1'
      (fun hm => hy2n_not_z (z :: c₁) (by simp)
        (List.mem_cons_of_mem _ (List.mem_of_mem_filter hm)))
      (fun hm => hy2n_not_z (z :: c₂) (by simp)
        (List.mem_cons_of_mem _ (List.mem_of_mem_filter hm)))
      (fun hm => hy2n_not_z (z.negate :: c₃) (by simp)
        (List.mem_cons_of_mem _ (List.mem_of_mem_filter hm)))
  have hwf3 : WellFormedCNF (assignLits F [y₁.negate, y₂.negate]) :=
    wellFormedCNF_assignLits hF.wf _
  have hb3_drop : (reduceOnce (assignLits F [y₁.negate, y₂.negate]) (k - 2)).2 ≤ k - 3 := by
    have h := reduceOnce_drop_of_not_irred (k := k - 2) hwf3 hF'_not_irred
    omega
  have hb3_iff : YesInstance (assignLit F' y₂.negate) (k - 1 - 1) ↔
      YesInstance (reduceOnce (assignLits F [y₁.negate, y₂.negate]) (k - 2)).1
        (reduceOnce (assignLits F [y₁.negate, y₂.negate]) (k - 2)).2 := by
    have heq : k - 1 - 1 = k - 2 := by omega
    rw [heq]
    exact (reduceOnce_sound hwf3).2.1
  -- Assemble the 3-way ValidBranching
  refine ⟨validBranchVec_five_six_three, ?_, ?_⟩
  · have hbr1 := yesInstance_branchOnLit_iff F k y₁
    have hbr2 := yesInstance_branchOnLit_iff F' (k - 1) y₂
    simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, hy1_eq4, hy1_neg, hF'_y2_eq4, hF'_y2n_eq1] at hbr1 hbr2
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [hbr1, hb1_iff, hbr2, hb2_iff, hb3_iff]
  · refine .cons ?_ (.cons ?_ (.cons hb3_drop .nil))
    · dsimp only; omega
    · dsimp only; omega

/-! ### Executable B-Rule 2 step and soundness -/

/-- Executable Case 3a of B-Rule 2 (a `(2, 2)`-literal `y₁` appears in `pool`). -/
@[expose] def bRule2Case3a (F rest : CNF ℕ) (k : ℕ) (z y₁ : Literal ℕ)
    (c₁' c₂' pool : Clause ℕ) : List (CNF ℕ × ℕ) :=
  -- Subcase 3a(i): some pair (a, b) with a a (2,2)-lit and N(b) ⊆ N(a)
  match pool.find? (fun a =>
      decide (litOcc F a = 2 ∧ litOcc F a.negate = 2) &&
      pool.any (fun b => decide (b ≠ a) &&
        rest.all (fun c => !decide (b.negate ∈ c) || decide (a.negate ∈ c)))) with
  | some a =>
    [reduceOnce (assignLit F a) (k - 2),
     reduceOnce (assignLit F a.negate) (k - 2)]
  | none =>
    -- Subcase 3a(ii)-A: a (2,2)-literal in a length-2 stripped clause
    match c₁'.find? (fun u =>
        decide (c₁'.length = 2 ∧ litOcc F u = 2 ∧ litOcc F u.negate = 2)) with
    | some u =>
      [reduceOnce (assignLit F u) (k - 2),
       reduceOnce (assignLit F u.negate) (k - 2)]
    | none =>
      match c₂'.find? (fun u =>
          decide (c₂'.length = 2 ∧ litOcc F u = 2 ∧ litOcc F u.negate = 2)) with
      | some u =>
        [reduceOnce (assignLit F u) (k - 2),
         reduceOnce (assignLit F u.negate) (k - 2)]
      | none =>
        -- Subcase 3a(ii)-B: c₁' and c₂' are the same 3 (2,2)-literals {w₁, w₂, w₃}
        let others := c₁'.filter (· ≠ y₁)
        let w₂ := others.headD y₁
        let w₃ := (others.filter (· ≠ w₂)).headD y₁
        let lits := [y₁, z.negate, w₂.negate, w₃.negate]
        [(assignLits F lits, k - satByLits F lits),
         (assignLit F y₁.negate, k - 2)]

/-! ### Helper combinatorics for B-Rule 2 soundness -/

theorem perm_split_three {α : Type*} {l : List α} {p : α → Bool}
    (hlen : l.length = 3) (hcnt : l.countP p = 2) :
    ∃ a b c : α, l.Perm [a, b, c] ∧ p a = true ∧ p b = true ∧ p c = false := by
  rcases l with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.countP_cons, List.countP_nil] at hcnt
    cases h1 : p x₁ <;> cases h2 : p x₂ <;> cases h3 : p x₃ <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hcnt
    all_goals try omega
    · exact ⟨x₂, x₃, x₁, by
        exact (List.Perm.swap x₂ x₁ [x₃]).trans ((List.Perm.swap x₃ x₁ []).cons x₂), h2, h3, h1⟩
    · exact ⟨x₁, x₃, x₂, (List.Perm.swap x₃ x₂ []).cons x₁, h1, h3, h2⟩
    · exact ⟨x₁, x₂, x₃, List.Perm.refl _, h1, h2, h3⟩
  · simp at hlen

theorem length_le_of_nodup_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  have h1 : l₁.toFinset.card = l₁.length := List.toFinset_card_of_nodup hnd
  have h2 : l₂.toFinset.card ≤ l₂.length := List.toFinset_card_le l₂
  have hs : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hs
  omega

theorem mem_of_nodup_subset_eq_len {α : Type*} {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (hlen : l₁.length = l₂.length)
    {x : α} (hx : x ∈ l₂) : x ∈ l₁ := by
  classical
  have hs : l₁.toFinset ⊆ l₂.toFinset := fun y hy =>
    List.mem_toFinset.mpr (hsub y (List.mem_toFinset.mp hy))
  have hc : l₁.toFinset.card = l₂.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd₁, List.toFinset_card_of_nodup hnd₂, hlen]
  have heq : l₁.toFinset = l₂.toFinset := Finset.eq_of_subset_of_card_le hs hc.ge
  have : x ∈ l₁.toFinset := by rw [heq]; exact List.mem_toFinset.mpr hx
  exact List.mem_toFinset.mp this

theorem exists_common_of_length_two_pool_three {α : Type*}
    {a b pool : List α} (hnda : a.Nodup) (hndb : b.Nodup)
    (ha : 2 ≤ a.length) (hb : 2 ≤ b.length) (hpool : pool.length ≤ 3)
    (hsa : ∀ x ∈ a, x ∈ pool) (hsb : ∀ x ∈ b, x ∈ pool) :
    ∃ x ∈ a, x ∈ b := by
  by_contra hdisj
  push Not at hdisj
  have hnd_ab : (a ++ b).Nodup := List.nodup_append.mpr ⟨hnda, hndb, fun x hxa y hyb he =>
    hdisj x hxa (he ▸ hyb)⟩
  have hle := length_le_of_nodup_subset hnd_ab fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hsa x h
    · exact hsb x h
  simp only [List.length_append] at hle
  omega

theorem extract_three_twoOne {F : CNF ℕ} {z : Literal ℕ}
    (hF : IsR1to6Irreducible F) (hz : IsIJLiteral F z 2 1) :
    ∃ c₁ rest1 c₂ rest2 c₃ rest,
      extractClause (fun c => decide (z ∈ c)) F = some (c₁, rest1) ∧
      extractClause (fun c => decide (z ∈ c)) rest1 = some (c₂, rest2) ∧
      extractClause (fun c => decide (z.negate ∈ c)) rest2 = some (c₃, rest) := by
  have hex1 : ∃ c ∈ F, decide (z ∈ c) = true := by
    obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff F z).mp (by rw [hz.1]; omega)
    exact ⟨c, hc, decide_eq_true hzc⟩
  cases h1 : extractClause (fun c => decide (z ∈ c)) F with
  | none =>
    obtain ⟨c, hc, hpc⟩ := hex1
    have := (extractClause_eq_none_iff.mp h1) c hc
    rw [hpc] at this; cases this
  | some p1 =>
    rcases p1 with ⟨c₁, rest1⟩
    obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff h1
    simp only [decide_eq_true_eq] at hz1
    have hzn1 : z.negate ∉ c₁ := hF.no_taut_pair (hp1.symm.subset List.mem_cons_self) hz1
    have hr1_z : litOcc rest1 z = 1 := by
      have := litOcc_perm hp1 z; rw [litOcc_cons] at this; simp [hz1] at this; have := hz.1; omega
    have hr1_zn : litOcc rest1 z.negate = 1 := by
      have := litOcc_perm hp1 z.negate; rw [litOcc_cons] at this
      simp [hzn1] at this; have := hz.2; omega
    have hex2 : ∃ c ∈ rest1, decide (z ∈ c) = true := by
      obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff rest1 z).mp (by omega)
      exact ⟨c, hc, decide_eq_true hzc⟩
    cases h2 : extractClause (fun c => decide (z ∈ c)) rest1 with
    | none =>
      obtain ⟨c, hc, hpc⟩ := hex2
      have := (extractClause_eq_none_iff.mp h2) c hc
      rw [hpc] at this; cases this
    | some p2 =>
      rcases p2 with ⟨c₂, rest2⟩
      obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff h2
      simp only [decide_eq_true_eq] at hz2
      have hzn2 : z.negate ∉ c₂ := hF.no_taut_pair
        (hp1.symm.subset (List.mem_cons_of_mem _ (hp2.symm.subset List.mem_cons_self))) hz2
      have hr2_zn : litOcc rest2 z.negate = 1 := by
        have := litOcc_perm hp2 z.negate; rw [litOcc_cons] at this
        simp [hzn2] at this; omega
      have hex3 : ∃ c ∈ rest2, decide (z.negate ∈ c) = true := by
        obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff rest2 z.negate).mp (by omega)
        exact ⟨c, hc, decide_eq_true hzc⟩
      cases h3 : extractClause (fun c => decide (z.negate ∈ c)) rest2 with
      | none =>
        obtain ⟨c, hc, hpc⟩ := hex3
        have := (extractClause_eq_none_iff.mp h3) c hc
        rw [hpc] at this; cases this
      | some p3 =>
        rcases p3 with ⟨c₃, rest⟩
        exact ⟨c₁, rest1, c₂, rest2, c₃, rest, rfl, h2, h3⟩


/-! ### Shared clausewise-permutation invariance of `IsR1to6Irreducible` and `assignLit` -/

theorem forall₂_perm_assignLit (w : Literal ℕ) {A B : CNF ℕ}
    (h : List.Forall₂ List.Perm A B) :
    List.Forall₂ List.Perm (assignLit A w) (assignLit B w) := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ hp _ ih =>
    rw [assignLit_cons, assignLit_cons]
    by_cases hwm : w ∈ b
    · have hwa : w ∈ a := hp.mem_iff.mpr hwm
      simp only [hwm, hwa, ↓reduceIte]; exact ih
    · have hwa : w ∉ a := fun hm => hwm (hp.mem_iff.mp hm)
      simp only [hwm, hwa, ↓reduceIte]
      have hfp : (a.filter (· ≠ w.negate)).Perm (b.filter (· ≠ w.negate)) := hp.filter _
      have hemp : (a.filter (· ≠ w.negate)).isEmpty = (b.filter (· ≠ w.negate)).isEmpty := by
        rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
        exact ⟨fun ha => List.perm_nil.mp (hfp.symm.trans (ha ▸ .rfl)),
          fun hb => List.perm_nil.mp (hfp.trans (hb ▸ .rfl))⟩
      rw [hemp]
      cases (b.filter (· ≠ w.negate)).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact .cons hfp ih
      · simp only [↓reduceIte]; exact ih

theorem perm_assignLit {A B : CNF ℕ} (h : A.Perm B) (w : Literal ℕ) :
    (assignLit A w).Perm (assignLit B w) := by
  rw [assignLit_eq_filter_map]
  exact ((h.filter _).map _).filter _

theorem isR1to6Irreducible_of_perm_forall₂ {F G H : CNF ℕ}
    (hp : F.Perm G) (hcf : List.Forall₂ List.Perm G H) (hF : IsR1to6Irreducible F) :
    IsR1to6Irreducible H := by
  have hlit : ∀ l, litOcc H l = litOcc F l := fun l =>
    (litOcc_congr_clauses hcf l).symm.trans (litOcc_perm hp l).symm
  have hunit : ∀ l, unitOcc H l = unitOcc F l := fun l => by
    rw [unitOcc_perm hp]
    have hstep : ∀ {A B : CNF ℕ}, List.Forall₂ List.Perm A B → unitOcc B l = unitOcc A l := by
      intro A B h
      induction h with
      | nil => rfl
      | @cons a b _ _ h1 _ ih =>
        simp only [unitOcc_eq_countP, List.countP_cons] at ih ⊢
        have heq : decide (b = [l]) = decide (a = [l]) := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun hb => List.perm_singleton.mp (h1.trans (hb ▸ .rfl)),
            fun ha => List.perm_singleton.mp (h1.symm.trans (ha ▸ .rfl))⟩
        rw [heq, ih]
    exact hstep hcf
  have hmap : ∀ c ∈ H, ∃ c₀ ∈ F, c₀.Perm c := by
    intro c hc
    have hmem : ∀ {A B : CNF ℕ}, List.Forall₂ List.Perm A B → ∀ d ∈ B,
        ∃ d₀ ∈ A, d₀.Perm d := by
      intro A B h
      induction h with
      | nil => intro _ hd; cases hd
      | @cons a b _ _ h1 _ ih =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨a, List.mem_cons_self, h1⟩
        · obtain ⟨d₀, hd₀, hp₀⟩ := ih d hd'
          exact ⟨d₀, List.mem_cons_of_mem _ hd₀, hp₀⟩
    obtain ⟨c₀, hc₀, h1⟩ := hmem hcf c hc
    exact ⟨c₀, hp.symm.subset hc₀, h1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, h1⟩ := hmap c hc
    refine ⟨h1.nodup_iff.mp (hF.wf c₀ hc₀).1, fun hnil => ?_⟩
    exact (hF.wf c₀ hc₀).2 (List.perm_nil.mp (h1.trans (hnil ▸ .rfl)))
  · intro c hc
    obtain ⟨c₀, hc₀, h1⟩ := hmap c hc
    rw [CNF.isTautClause, List.any_eq_false]
    intro l hl; simp only [decide_eq_true_eq]
    exact fun hln => hF.no_taut_pair hc₀ (h1.symm.subset hl) (h1.symm.subset hln)
  · intro u hu hun
    obtain ⟨c₁₀, hc₁₀, hp₁⟩ := hmap [u] hu
    obtain ⟨c₂₀, hc₂₀, hp₂⟩ := hmap [u.negate] hun
    rw [List.perm_singleton.mp hp₁] at hc₁₀
    rw [List.perm_singleton.mp hp₂] at hc₂₀
    exact hF.noCompUnit u hc₁₀ hc₂₀
  · intro u hu; simp only [hunit, hlit] at hu ⊢; exact hF.noR2 u hu
  · intro u ⟨h1, h2⟩; simp only [hlit] at h1 h2; exact hF.noR3 u ⟨h1, h2⟩
  · intro u ⟨h1, h2⟩ c hc huc
    simp only [hlit] at h1 h2
    obtain ⟨c₀, hc₀, h1p⟩ := hmap c hc
    rw [← h1p.length_eq]; exact hF.noR4 u ⟨h1, h2⟩ c₀ hc₀ (h1p.symm.subset huc)
  · intro u ⟨h1, h2⟩ d₁ hd₁ d₂ hd₂ hu1 hu2 y hy1 hyu hyun hy2
    simp only [hlit] at h1 h2
    obtain ⟨d₁₀, hd₁₀, hp₁⟩ := hmap d₁ hd₁
    obtain ⟨d₂₀, hd₂₀, hp₂⟩ := hmap d₂ hd₂
    exact hF.noR5 u ⟨h1, h2⟩ d₁₀ hd₁₀ d₂₀ hd₂₀
      (hu1.elim (fun h => Or.inl (hp₁.symm.subset h)) (fun h => Or.inr (hp₁.symm.subset h)))
      (hu2.elim (fun h => Or.inl (hp₂.symm.subset h)) (fun h => Or.inr (hp₂.symm.subset h)))
      y (hp₁.symm.subset hy1) hyu hyun (hp₂.symm.subset hy2)
  · intro u hu hun c hc huc y hyc hy_ne
    simp only [hlit] at hu hun ⊢
    obtain ⟨c₀, hc₀, h1p⟩ := hmap c hc
    exact hF.noR6 u hu hun c₀ hc₀ (h1p.symm.subset huc) y (h1p.symm.subset hyc) hy_ne

/-! ### Modular soundness of B-Rule 2 Case 3a -/

/-- Soundness of `bRule2Case3a` when a `(2, 2)`-literal `y₁` appears in
`pool = (c₁' ++ c₂').eraseDups`. -/
theorem bRule2Case3a_sound {F rest : CNF ℕ} {k : ℕ} {z y₁ : Literal ℕ}
    {c₁' c₂' c₃' : Clause ℕ}
    (hF : IsR1to6Irreducible F)
    (hF'_irred : IsR1to6Irreducible ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest))
    (hF_iff_F' : ∀ m, YesInstance F m ↔
      YesInstance ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) m)
    (hF_litOcc_F' : ∀ l, litOcc F l =
      litOcc ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) l)
    (hF_satBy_F' : ∀ ls, satByLits F ls =
      satByLits ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) ls)
    (hF_assignLit_iff : ∀ l m, YesInstance (assignLit F l) (m - litOcc F l) ↔
      YesInstance (assignLit ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) l)
        (m - litOcc ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) l))
    (hF_assignLits_iff : ∀ {ls}, ConsistentLits ls → ∀ m,
      YesInstance (assignLits F ls) (m - satByLits F ls) ↔
      YesInstance (assignLits ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) ls)
        (m - satByLits ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) ls))
    (not_irred_F_of_F' : ∀ w,
      ¬ IsR1to6Irreducible (assignLit ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) w) →
      ¬ IsR1to6Irreducible (assignLit F w))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁'_z : z ∉ c₁' ∧ z.negate ∉ c₁') (hc₂'_z : z ∉ c₂' ∧ z.negate ∉ c₂')
    (hc₃'_z : z ∉ c₃' ∧ z.negate ∉ c₃')
    (hlen1_ge2 : 2 ≤ c₁'.length) (hlen2_ge2 : 2 ≤ c₂'.length)
    (hnd1' : c₁'.Nodup) (hnd2' : c₂'.Nodup)
    (hpool_deg : ∀ y ∈ (c₁' ++ c₂').eraseDups,
      (litOcc F y = 2 ∧ litOcc F y.negate = 2) ∨
      (2 ≤ litOcc F y ∧ litOcc F y ≤ 4 ∧ litOcc F y.negate = 1))
    (hpool_neg_not_z : ∀ y ∈ (c₁' ++ c₂').eraseDups,
      y.negate ∉ c₁' ∧ y.negate ∉ c₂' ∧ y.negate ∉ c₃' ∧
      y.negate ∉ z :: c₁' ∧ y.negate ∉ z :: c₂' ∧ y.negate ∉ z.negate :: c₃')
    (hpool_litOcc_rest : ∀ y ∈ (c₁' ++ c₂').eraseDups, litOcc rest y.negate = litOcc F y.negate)
    (hpool_litOcc_S : ∀ y ∈ (c₁' ++ c₂').eraseDups,
      litOcc (rest.filter (fun c => ((c₁' ++ c₂' ++ c₃').eraseDups).any
        (fun w => decide (w.negate ∈ c)))) y.negate = litOcc F y.negate)
    (hS_le3 : (rest.filter (fun c => ((c₁' ++ c₂' ++ c₃').eraseDups).any
      (fun w => decide (w.negate ∈ c)))).length ≤ 3)
    (hall_sing_if_one : ∀ y ∈ (c₁' ++ c₂').eraseDups, litOcc F y.negate = 1 → [y.negate] ∈ F)
    (unit_in_rest : ∀ y ∈ (c₁' ++ c₂').eraseDups, [y.negate] ∈ F → [y.negate] ∈ rest)
    (hy1_pool : y₁ ∈ (c₁' ++ c₂').eraseDups) (hy1_ij : IsIJLiteral F y₁ 2 2) :
    ChildrenBounded F (bRule2Case3a F rest k z y₁ c₁' c₂' (c₁' ++ c₂').eraseDups) ∧
    ∃ vec, (vec = [1] ∨ vec = [6, 1] ∨ vec = [4, 2] ∨ vec = [3, 3] ∨ vec = [5, 6, 3]) ∧
      ValidBranching F k (bRule2Case3a F rest k z y₁ c₁' c₂' (c₁' ++ c₂').eraseDups) vec := by
  set F' : CNF ℕ := (z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest
  set L := (c₁' ++ c₂' ++ c₃').eraseDups
  set S := rest.filter (fun c => L.any (fun w => decide (w.negate ∈ c)))
  set pool := (c₁' ++ c₂').eraseDups
  have hnd_pool : pool.Nodup := List.nodup_eraseDups _
  have hmem_pool : ∀ y, y ∈ pool ↔ y ∈ c₁' ∨ y ∈ c₂' := fun y => by
    simp [pool, List.mem_eraseDups, List.mem_append]
  have cb_reduceOnce_lit : ∀ l m,
      WellFormedCNF (reduceOnce (assignLit F l) m).1 ∧
      (reduceOnce (assignLit F l) m).1.length ≤ F.length ∧
      ∀ v ∈ (reduceOnce (assignLit F l) m).1.vars, v ∈ F.vars := fun l m => by
    have hr := reduceOnce_sound (k := m) (wellFormedCNF_assignLit hF.wf l)
    exact ⟨hr.1, hr.2.2.2.1.trans (Nat.le_of_add_right_le (length_assignLit_le F l)),
      fun v hv => mem_vars_assignLit_subset (hr.2.2.2.2 v hv)⟩
  have cb_assignLits : ∀ ls,
      WellFormedCNF (assignLits F ls) ∧
      (assignLits F ls).length ≤ F.length ∧
      ∀ v ∈ (assignLits F ls).vars, v ∈ F.vars := fun ls =>
    ⟨wellFormedCNF_assignLits hF.wf ls, length_assignLits_le F ls,
      fun _ hv => mem_vars_assignLits_subset hv⟩
  unfold bRule2Case3a
  -- Subcase 3a(i): some pair (a, b) with a (2,2) and N(b) ⊆ N(a)
  cases hsub3ai : pool.find? (fun a =>
      decide (litOcc F a = 2 ∧ litOcc F a.negate = 2) &&
      pool.any (fun b => decide (b ≠ a) &&
        rest.all (fun c => !decide (b.negate ∈ c) || decide (a.negate ∈ c)))) with
  | some a =>
    dsimp only
    have ha_pool : a ∈ pool := List.mem_of_find?_eq_some hsub3ai
    have ha_prop := List.find?_some hsub3ai
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ha_prop
    obtain ⟨⟨ha1, ha2⟩, b, hb_pool, hba, hsub⟩ := ha_prop
    have hn1' := not_irred_assignLit_of_two_occ (List.Perm.refl F') hrest_z hrest_zn
      hc₁'_z hc₂'_z hc₃'_z ((hmem_pool a).mp ha_pool) (by rw [← hF_litOcc_F', ha1])
    have hn2' := not_irred_assignLit_pure_partner (List.Perm.refl F') hba.symm
      ((hmem_pool b).mp hb_pool)
      (hpool_neg_not_z a ha_pool).2.2.2.1 (hpool_neg_not_z a ha_pool).2.2.2.2.1
      (hpool_neg_not_z b hb_pool).2.2.2.1 (hpool_neg_not_z b hb_pool).2.2.2.2.1
      (hpool_neg_not_z b hb_pool).2.2.2.2.2
      (fun c hc hbn => (hsub c hc).resolve_left (not_not.mpr hbn))
    have hd1 := reduceOnce_drop_of_not_irred (k := k - 2)
      (wellFormedCNF_assignLit hF.wf a) (not_irred_F_of_F' a hn1')
    have hd2 := reduceOnce_drop_of_not_irred (k := k - 2)
      (wellFormedCNF_assignLit hF.wf a.negate) (not_irred_F_of_F' a.negate hn2')
    have hcb : ChildrenBounded F
        [reduceOnce (assignLit F a) (k - 2), reduceOnce (assignLit F a.negate) (k - 2)] := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact cb_reduceOnce_lit a (k - 2)
      · exact cb_reduceOnce_lit a.negate (k - 2)
    refine ⟨hcb, [3, 3], Or.inr (Or.inr (Or.inr (Or.inl rfl))), validBranchVec_three_three,
      ?_, .cons (by omega) (.cons (by omega) .nil)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    have hbr := yesInstance_branchOnLit_iff F k a
    simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, ha1, ha2] at hbr
    rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf a)).2.1,
      (reduceOnce_sound (wellFormedCNF_assignLit hF.wf a.negate)).2.1]
  | none =>
    dsimp only
    have hno_sub : ∀ a ∈ pool, IsIJLiteral F a 2 2 → ∀ b ∈ pool, b ≠ a →
        ∃ c ∈ rest, b.negate ∈ c ∧ a.negate ∉ c := by
      intro a ha haij b hb hba
      have hf := List.find?_eq_none.mp hsub3ai a ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and,
        List.any_eq_true, not_exists] at hf
      have hnot_all := hf haij b hb
      simp only [List.all_eq_true, not_forall] at hnot_all
      obtain ⟨c, hc, hbad⟩ := hnot_all hba
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        not_or, not_not] at hbad
      exact ⟨c, hc, hbad.1, hbad.2⟩
    -- Subcase 3a(ii)-A (on c₁' or c₂')
    cases hsubA1 : c₁'.find? (fun u =>
        decide (c₁'.length = 2 ∧ litOcc F u = 2 ∧ litOcc F u.negate = 2)) with
    | some u =>
      dsimp only
      have hu_c1 : u ∈ c₁' := List.mem_of_find?_eq_some hsubA1
      have hu_prop := List.find?_some hsubA1
      simp only [decide_eq_true_eq] at hu_prop
      have hu_pool : u ∈ pool := (hmem_pool u).mpr (Or.inl hu_c1)
      have hn1' := not_irred_assignLit_of_two_occ (List.Perm.refl F') hrest_z hrest_zn
        hc₁'_z hc₂'_z hc₃'_z (Or.inl hu_c1) (by rw [← hF_litOcc_F', hu_prop.2.1])
      have hn2' := not_irred_assignLit_r4 (hF'_irred.wf _ List.mem_cons_self).1
        (List.Perm.refl F') hrest_z hrest_zn hc₁'_z hc₂'_z hc₃'_z hu_c1 hu_prop.1
        (hpool_neg_not_z u hu_pool).1 (hpool_neg_not_z u hu_pool).2.1
        (hpool_neg_not_z u hu_pool).2.2.1
      have hd1 := reduceOnce_drop_of_not_irred (k := k - 2)
        (wellFormedCNF_assignLit hF.wf u) (not_irred_F_of_F' u hn1')
      have hd2 := reduceOnce_drop_of_not_irred (k := k - 2)
        (wellFormedCNF_assignLit hF.wf u.negate) (not_irred_F_of_F' u.negate hn2')
      have hcb : ChildrenBounded F
          [reduceOnce (assignLit F u) (k - 2), reduceOnce (assignLit F u.negate) (k - 2)] := by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact cb_reduceOnce_lit u (k - 2)
        · exact cb_reduceOnce_lit u.negate (k - 2)
      refine ⟨hcb, [3, 3], Or.inr (Or.inr (Or.inr (Or.inl rfl))), validBranchVec_three_three,
        ?_, .cons (by omega) (.cons (by omega) .nil)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      have hbr := yesInstance_branchOnLit_iff F k u
      simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, hu_prop.2.1, hu_prop.2.2] at hbr
      rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf u)).2.1,
        (reduceOnce_sound (wellFormedCNF_assignLit hF.wf u.negate)).2.1]
    | none =>
      dsimp only
      cases hsubA2 : c₂'.find? (fun u =>
          decide (c₂'.length = 2 ∧ litOcc F u = 2 ∧ litOcc F u.negate = 2)) with
      | some u =>
        dsimp only
        have hu_c2 : u ∈ c₂' := List.mem_of_find?_eq_some hsubA2
        have hu_prop := List.find?_some hsubA2
        simp only [decide_eq_true_eq] at hu_prop
        have hu_pool : u ∈ pool := (hmem_pool u).mpr (Or.inr hu_c2)
        have hn1' := not_irred_assignLit_of_two_occ (List.Perm.refl F') hrest_z hrest_zn
          hc₁'_z hc₂'_z hc₃'_z (Or.inr hu_c2) (by rw [← hF_litOcc_F', hu_prop.2.1])
        have hperm_swap : F'.Perm ((z :: c₂') :: (z :: c₁') :: (z.negate :: c₃') :: rest) :=
          List.Perm.swap _ _ _
        have hn2' := not_irred_assignLit_r4
          (hF'_irred.wf _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
          hperm_swap hrest_z hrest_zn hc₂'_z hc₁'_z hc₃'_z hu_c2 hu_prop.1
          (hpool_neg_not_z u hu_pool).2.1 (hpool_neg_not_z u hu_pool).1
          (hpool_neg_not_z u hu_pool).2.2.1
        have hd1 := reduceOnce_drop_of_not_irred (k := k - 2)
          (wellFormedCNF_assignLit hF.wf u) (not_irred_F_of_F' u hn1')
        have hd2 := reduceOnce_drop_of_not_irred (k := k - 2)
          (wellFormedCNF_assignLit hF.wf u.negate) (not_irred_F_of_F' u.negate hn2')
        have hcb : ChildrenBounded F
            [reduceOnce (assignLit F u) (k - 2),
             reduceOnce (assignLit F u.negate) (k - 2)] := by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact cb_reduceOnce_lit u (k - 2)
          · exact cb_reduceOnce_lit u.negate (k - 2)
        refine ⟨hcb, [3, 3], Or.inr (Or.inr (Or.inr (Or.inl rfl))), validBranchVec_three_three,
          ?_, .cons (by omega) (.cons (by omega) .nil)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        have hbr := yesInstance_branchOnLit_iff F k u
        simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, hu_prop.2.1, hu_prop.2.2] at hbr
        rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf u)).2.1,
          (reduceOnce_sound (wellFormedCNF_assignLit hF.wf u.negate)).2.1]
      | none =>
        dsimp only
        -- Subcase 3a(ii)-B: pigeonhole on S! First show S.length = 3.
        have hS_eq3 : S.length = 3 := by
          have hS_y1 : litOcc S y₁.negate = 2 :=
            (hpool_litOcc_S y₁ hy1_pool).trans hy1_ij.2
          have hS_ge2 : 2 ≤ S.length := by
            have hle : litOcc S y₁.negate ≤ S.length := List.countP_le_length
            omega
          have hne2 : S.length ≠ 2 := by
            intro h2
            have hall_y1 : ∀ c ∈ S, y₁.negate ∈ c := by
              have hcnt : S.countP (fun c => decide (y₁.negate ∈ c)) = S.length := by
                rw [litOcc_eq_countP] at hS_y1; omega
              intro c hc
              simpa using (List.countP_eq_length.mp hcnt) c hc
            have hex_b : ∃ b ∈ pool, b ≠ y₁ := by
              by_contra hnot
              push Not at hnot
              have hle := length_le_of_nodup_subset hnd1' fun x hx =>
                List.mem_singleton.mpr (hnot x ((hmem_pool x).mpr (Or.inl hx)))
              simp at hle; omega
            obtain ⟨b, hb_pool, hby1⟩ := hex_b
            obtain ⟨c, hc_rest, hbn, hy1n⟩ := hno_sub y₁ hy1_pool hy1_ij b hb_pool hby1
            have hcS : c ∈ S := List.mem_filter.mpr ⟨hc_rest, List.any_eq_true.mpr
              ⟨b, by simp only [L, List.mem_eraseDups, List.mem_append]
                     rcases (hmem_pool b).mp hb_pool with h | h <;> tauto,
               decide_eq_true hbn⟩⟩
            exact hy1n (hall_y1 c hcS)
          omega
        obtain ⟨A, B, C, hSperm, hA_y1, hB_y1, hC_y1⟩ := perm_split_three hS_eq3 (by
          have := hpool_litOcc_S y₁ hy1_pool
          rw [litOcc_eq_countP] at this
          exact this.trans hy1_ij.2)
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hA_y1 hB_y1 hC_y1
        have hall_in_C : ∀ b ∈ pool, b ≠ y₁ → b.negate ∈ C := by
          intro b hb hby1
          obtain ⟨c, hc_rest, hbn, hy1n⟩ := hno_sub y₁ hy1_pool hy1_ij b hb hby1
          have hcS : c ∈ S := List.mem_filter.mpr ⟨hc_rest, List.any_eq_true.mpr
            ⟨b, by simp only [L, List.mem_eraseDups, List.mem_append]
                   rcases (hmem_pool b).mp hb with h | h <;> tauto,
             decide_eq_true hbn⟩⟩
          have hcABC := hSperm.subset hcS
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcABC
          rcases hcABC with rfl | rfl | rfl
          · exact absurd hA_y1 hy1n
          · exact absurd hB_y1 hy1n
          · exact hbn
        have hlen_ge3 : ∀ (cs : Clause ℕ), cs.Nodup → 2 ≤ cs.length →
            (∀ x ∈ cs, x ∈ pool) →
            (∀ u ∈ cs, ¬ (cs.length = 2 ∧ litOcc F u = 2 ∧ litOcc F u.negate = 2)) →
            3 ≤ cs.length := by
          intro cs hndcs hge2 hsub_cs hno_u
          by_contra hlt
          have hlen2 : cs.length = 2 := by omega
          by_cases hy1_in : y₁ ∈ cs
          · exact hno_u y₁ hy1_in ⟨hlen2, hy1_ij.1, hy1_ij.2⟩
          · rcases cs with _ | ⟨u₁, _ | ⟨u₂, _ | _⟩⟩
            · simp at hlen2
            · simp at hlen2
            · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil] at hndcs
              have hu1_p := hsub_cs u₁ List.mem_cons_self
              have hu2_p := hsub_cs u₂ (List.mem_cons_of_mem _ List.mem_cons_self)
              have hu1_C : u₁.negate ∈ C :=
                hall_in_C u₁ hu1_p (fun e => hy1_in (e ▸ List.mem_cons_self))
              have hu2_C : u₂.negate ∈ C :=
                hall_in_C u₂ hu2_p
                  (fun e => hy1_in (e ▸ List.mem_cons_of_mem _ List.mem_cons_self))
              have hC_ne_unit : C ≠ [u₁.negate] := fun heq => by
                rw [heq, List.mem_singleton] at hu2_C
                exact hndcs.1 (negate_inj hu2_C).symm
              rcases hpool_deg u₁ hu1_p with hu1_22 | ⟨_, _, hu1_1⟩
              · exact hno_u u₁ List.mem_cons_self ⟨hlen2, hu1_22.1, hu1_22.2⟩
              · have hu1_unit := unit_in_rest u₁ hu1_p (hall_sing_if_one u₁ hu1_p hu1_1)
                have hC_rest : C ∈ rest := List.mem_of_mem_filter (hSperm.symm.subset (by simp))
                have hrest_u1 : litOcc rest u₁.negate = 1 :=
                  (hpool_litOcc_rest u₁ hu1_p).trans hu1_1
                obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hu1_unit
                rw [hsp] at hrest_u1 hC_rest
                rw [litOcc_append, litOcc_cons] at hrest_u1
                simp only [List.mem_singleton, ↓reduceIte] at hrest_u1
                simp only [List.mem_append, List.mem_cons] at hC_rest
                rcases hC_rest with h | rfl | h
                · exact absurd hu1_C ((litOcc_eq_zero_iff l₁ _).mp (by omega) C h)
                · exact hC_ne_unit rfl
                · exact absurd hu1_C ((litOcc_eq_zero_iff l₂ _).mp (by omega) C h)
            · simp at hlen2
        have hc1_ge3 : 3 ≤ c₁'.length := hlen_ge3 c₁' hnd1' hlen1_ge2
          (fun x hx => (hmem_pool x).mpr (Or.inl hx))
          (fun u hu h => by have := List.find?_eq_none.mp hsubA1 u hu; simp [h] at this)
        have hc2_ge3 : 3 ≤ c₂'.length := hlen_ge3 c₂' hnd2' hlen2_ge2
          (fun x hx => (hmem_pool x).mpr (Or.inr hx))
          (fun u hu h => by have := List.find?_eq_none.mp hsubA2 u hu; simp [h] at this)
        have hall_22 : ∀ b ∈ pool, IsIJLiteral F b 2 2 := by
          intro b hb
          rcases hpool_deg b hb with h22 | ⟨_, _, hb1⟩
          · exact h22
          · exfalso
            have hb_ne_y1 : b ≠ y₁ := fun e => by have := hy1_ij.2; rw [e] at hb1; omega
            have hb_C : b.negate ∈ C := hall_in_C b hb hb_ne_y1
            have hb_unit := unit_in_rest b hb (hall_sing_if_one b hb hb1)
            have hC_rest : C ∈ rest := List.mem_of_mem_filter (hSperm.symm.subset (by simp))
            have hrest_b : litOcc rest b.negate = 1 := (hpool_litOcc_rest b hb).trans hb1
            have hC_eq : C = [b.negate] := by
              obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hb_unit
              rw [hsp] at hrest_b hC_rest
              rw [litOcc_append, litOcc_cons] at hrest_b
              simp only [List.mem_singleton, ↓reduceIte] at hrest_b
              simp only [List.mem_append, List.mem_cons] at hC_rest
              rcases hC_rest with h | rfl | h
              · exact absurd hb_C ((litOcc_eq_zero_iff l₁ _).mp (by omega) C h)
              · rfl
              · exact absurd hb_C ((litOcc_eq_zero_iff l₂ _).mp (by omega) C h)
            have hle := length_le_of_nodup_subset hnd1' (l₂ := [y₁, b]) fun x hx => by
              by_cases hxy1 : x = y₁
              · simp [hxy1]
              · have hxC := hall_in_C x ((hmem_pool x).mpr (Or.inl hx)) hxy1
                rw [hC_eq, List.mem_singleton] at hxC
                simp [negate_inj hxC]
            simp at hle; omega
        have hAB_excl : ∀ b ∈ pool, b ≠ y₁ →
            (b.negate ∈ A ∧ b.negate ∉ B) ∨ (b.negate ∈ B ∧ b.negate ∉ A) := by
          intro b hb hby1
          have hbC := hall_in_C b hb hby1
          have hcnt : litOcc [A, B, C] b.negate = 2 := by
            rw [← litOcc_perm hSperm, hpool_litOcc_S b hb, (hall_22 b hb).2]
          rw [litOcc_cons, litOcc_cons, litOcc_cons, litOcc_nil] at hcnt
          simp only [hbC, ↓reduceIte] at hcnt
          by_cases hA : b.negate ∈ A <;> by_cases hB : b.negate ∈ B <;>
            simp only [hA, hB, ↓reduceIte] at hcnt <;> try omega
          · exact Or.inl ⟨hA, hB⟩
          · exact Or.inr ⟨hB, hA⟩
        have huniq_A : ∀ u ∈ pool, ∀ v ∈ pool, u ≠ y₁ → v ≠ y₁ →
            u.negate ∈ A → u.negate ∉ B → v.negate ∈ A → v.negate ∉ B → u = v := by
          intro u hu v hv huy1 hvy1 huA huB hvA hvB
          by_contra huv
          obtain ⟨c, hc_rest, hvn, hun⟩ := hno_sub u hu (hall_22 u hu) v hv (Ne.symm huv)
          have hcS : c ∈ S := List.mem_filter.mpr ⟨hc_rest, List.any_eq_true.mpr
            ⟨v, by simp only [L, List.mem_eraseDups, List.mem_append]
                   rcases (hmem_pool v).mp hv with h | h <;> tauto,
             decide_eq_true hvn⟩⟩
          have hcABC := hSperm.subset hcS
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcABC
          rcases hcABC with rfl | rfl | rfl
          · exact hun huA
          · exact hvB hvn
          · exact hun (hall_in_C u hu huy1)
        have huniq_B : ∀ u ∈ pool, ∀ v ∈ pool, u ≠ y₁ → v ≠ y₁ →
            u.negate ∈ B → u.negate ∉ A → v.negate ∈ B → v.negate ∉ A → u = v := by
          intro u hu v hv huy1 hvy1 huB huA hvB hvA
          by_contra huv
          obtain ⟨c, hc_rest, hvn, hun⟩ := hno_sub u hu (hall_22 u hu) v hv (Ne.symm huv)
          have hcS : c ∈ S := List.mem_filter.mpr ⟨hc_rest, List.any_eq_true.mpr
            ⟨v, by simp only [L, List.mem_eraseDups, List.mem_append]
                   rcases (hmem_pool v).mp hv with h | h <;> tauto,
             decide_eq_true hvn⟩⟩
          have hcABC := hSperm.subset hcS
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcABC
          rcases hcABC with rfl | rfl | rfl
          · exact hvA hvn
          · exact hun huB
          · exact hun (hall_in_C u hu huy1)
        have hpool_le3 : pool.length ≤ 3 := by
          by_cases hexA : ∃ uA ∈ pool, uA ≠ y₁ ∧ uA.negate ∈ A ∧ uA.negate ∉ B
          · obtain ⟨uA, huA_p, huA_ne, huA_A, huA_B⟩ := hexA
            by_cases hexB : ∃ uB ∈ pool, uB ≠ y₁ ∧ uB.negate ∈ B ∧ uB.negate ∉ A
            · obtain ⟨uB, huB_p, huB_ne, huB_B, huB_A⟩ := hexB
              exact (length_le_of_nodup_subset hnd_pool (l₂ := [y₁, uA, uB]) fun x hx => by
                by_cases h1 : x = y₁
                · simp [h1]
                · rcases hAB_excl x hx h1 with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
                  · simp [huniq_A x hx uA huA_p h1 huA_ne hxA hxB huA_A huA_B]
                  · simp [huniq_B x hx uB huB_p h1 huB_ne hxB hxA huB_B huB_A]).trans (by simp)
            · push Not at hexB
              exact (length_le_of_nodup_subset hnd_pool (l₂ := [y₁, uA]) fun x hx => by
                by_cases h1 : x = y₁
                · simp [h1]
                · rcases hAB_excl x hx h1 with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
                  · simp [huniq_A x hx uA huA_p h1 huA_ne hxA hxB huA_A huA_B]
                  · exact absurd (hexB x hx h1 hxB) hxA).trans (by simp)
          · push Not at hexA
            by_cases hexB : ∃ uB ∈ pool, uB ≠ y₁ ∧ uB.negate ∈ B ∧ uB.negate ∉ A
            · obtain ⟨uB, huB_p, huB_ne, huB_B, huB_A⟩ := hexB
              exact (length_le_of_nodup_subset hnd_pool (l₂ := [y₁, uB]) fun x hx => by
                by_cases h1 : x = y₁
                · simp [h1]
                · rcases hAB_excl x hx h1 with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
                  · exact absurd (hexA x hx h1 hxA) hxB
                  · simp [huniq_B x hx uB huB_p h1 huB_ne hxB hxA huB_B huB_A]).trans (by simp)
            · push Not at hexB
              exact (length_le_of_nodup_subset hnd_pool (l₂ := [y₁]) fun x hx => by
                by_cases h1 : x = y₁
                · simp [h1]
                · rcases hAB_excl x hx h1 with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
                  · exact absurd (hexA x hx h1 hxA) hxB
                  · exact absurd (hexB x hx h1 hxB) hxA).trans (by simp)
        have hc1_le_pool := length_le_of_nodup_subset hnd1'
          fun x hx => (hmem_pool x).mpr (Or.inl hx)
        have hc2_le_pool := length_le_of_nodup_subset hnd2'
          fun x hx => (hmem_pool x).mpr (Or.inr hx)
        have hpool_eq3 : pool.length = 3 := by omega
        have hc1_eq3 : c₁'.length = 3 := by omega
        have hc2_eq3 : c₂'.length = 3 := by omega
        have hpool_to_c1 : ∀ x ∈ pool, x ∈ c₁' := fun x hx =>
          mem_of_nodup_subset_eq_len hnd1' hnd_pool (fun y hy => (hmem_pool y).mpr (Or.inl hy))
            (by omega) hx
        have hpool_to_c2 : ∀ x ∈ pool, x ∈ c₂' := fun x hx =>
          mem_of_nodup_subset_eq_len hnd2' hnd_pool (fun y hy => (hmem_pool y).mpr (Or.inr hy))
            (by omega) hx
        have hy1_c1 : y₁ ∈ c₁' := hpool_to_c1 y₁ hy1_pool
        have hy1_c2 : y₁ ∈ c₂' := hpool_to_c2 y₁ hy1_pool
        set others := c₁'.filter (· ≠ y₁)
        have hothers_nd : others.Nodup := hnd1'.filter _
        have hothers_len : others.length = 2 := by
          have hp := clause_perm_cons_filter hnd1' hy1_c1
          have hl := hp.length_eq; simp only [List.length_cons] at hl
          dsimp only [others]; omega
        obtain ⟨w₂', w₃', hothers_eq⟩ : ∃ a b, others = [a, b] := by
          rcases h : others with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rw [h] at hothers_len <;>
            simp at hothers_len
          exact ⟨a, b, rfl⟩
        have hw2_def : others.headD y₁ = w₂' := by rw [hothers_eq]; rfl
        have hw2_ne_w3 : w₂' ≠ w₃' := by
          rw [hothers_eq, List.nodup_cons, List.mem_singleton] at hothers_nd; exact hothers_nd.1
        have hw3_def : (others.filter (· ≠ w₂')).headD y₁ = w₃' := by
          rw [hothers_eq]; simp [hw2_ne_w3.symm]
        have hw2_in : w₂' ∈ others := by rw [hothers_eq]; simp
        have hw3_in : w₃' ∈ others := by rw [hothers_eq]; simp
        have hw2_c1 : w₂' ∈ c₁' := List.mem_of_mem_filter hw2_in
        have hw3_c1 : w₃' ∈ c₁' := List.mem_of_mem_filter hw3_in
        have hw2_ne_y1 : w₂' ≠ y₁ := by simpa using (List.mem_filter.mp hw2_in).2
        have hw3_ne_y1 : w₃' ≠ y₁ := by simpa using (List.mem_filter.mp hw3_in).2
        have hw2_pool : w₂' ∈ pool := (hmem_pool w₂').mpr (Or.inl hw2_c1)
        have hw3_pool : w₃' ∈ pool := (hmem_pool w₃').mpr (Or.inl hw3_c1)
        have hw2_c2 : w₂' ∈ c₂' := hpool_to_c2 w₂' hw2_pool
        have hw3_c2 : w₃' ∈ c₂' := hpool_to_c2 w₃' hw3_pool
        have hnd_w : [y₁, w₂', w₃'].Nodup := by
          simp [hw2_ne_y1.symm, hw3_ne_y1.symm, hw2_ne_w3]
        have hS3 :
            3 ≤ (rest.filter (fun c => decide (w₂'.negate ∈ c ∨ w₃'.negate ∈ c))).length := by
          have hw2_C := hall_in_C w₂' hw2_pool hw2_ne_y1
          have hboth :
              (w₂'.negate ∈ A ∧ w₃'.negate ∈ B) ∨ (w₂'.negate ∈ B ∧ w₃'.negate ∈ A) := by
            rcases hAB_excl w₂' hw2_pool hw2_ne_y1 with ⟨h2A, h2B⟩ | ⟨h2B, h2A⟩ <;>
              rcases hAB_excl w₃' hw3_pool hw3_ne_y1 with ⟨h3A, h3B⟩ | ⟨h3B, h3A⟩
            · exact absurd
                (huniq_A w₂' hw2_pool w₃' hw3_pool hw2_ne_y1 hw3_ne_y1 h2A h2B h3A h3B) hw2_ne_w3
            · exact Or.inl ⟨h2A, h3B⟩
            · exact Or.inr ⟨h2B, h3A⟩
            · exact absurd
                (huniq_B w₂' hw2_pool w₃' hw3_pool hw2_ne_y1 hw3_ne_y1 h2B h2A h3B h3A) hw2_ne_w3
          have hS_sub : ∀ c ∈ S, w₂'.negate ∈ c ∨ w₃'.negate ∈ c := by
            intro c hc
            have hcABC := hSperm.subset hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcABC
            rcases hcABC with rfl | rfl | rfl
            · rcases hboth with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
            · rcases hboth with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact Or.inr h; exact Or.inl h]
            · exact Or.inl hw2_C
          have hle : S.length ≤
              (rest.filter (fun c => decide (w₂'.negate ∈ c ∨ w₃'.negate ∈ c))).length := by
            dsimp only [S]
            rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
            apply List.countP_mono_left
            intro c hc hL
            exact decide_eq_true (hS_sub c (List.mem_filter.mpr ⟨hc, hL⟩))
          omega
        have hF'_22 : ∀ w ∈ pool, IsIJLiteral F' w 2 2 := fun w hw => by
          have h := hall_22 w hw
          exact ⟨(hF_litOcc_F' w).symm.trans h.1, (hF_litOcc_F' w.negate).symm.trans h.2⟩
        obtain ⟨hsat6, hiff_F'⟩ := bRule2_three_twoTwo_branch hF'_irred (List.Perm.refl F')
          hrest_z hrest_zn hc₁'_z hc₂'_z hc₃'_z hnd_w hy1_c1 hy1_c2 hw2_c1 hw2_c2 hw3_c1 hw3_c2
          (hF'_22 y₁ hy1_pool) (hF'_22 w₂' hw2_pool) (hF'_22 w₃' hw3_pool) hS3 k
        set lits := [y₁, z.negate, w₂'.negate, w₃'.negate]
        have hcons_lits : ConsistentLits lits := by
          have hcomp_c1 : ∀ a ∈ c₁', ∀ b ∈ c₁', a ≠ b.negate := fun a ha b hb e =>
            hF'_irred.no_taut_pair List.mem_cons_self (List.mem_cons_of_mem z hb)
              (List.mem_cons_of_mem z (e ▸ ha))
          intro l hl hln
          simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl hln
          rcases hl with rfl | rfl | rfl | rfl <;> rcases hln with h | h | h | h
          · exact (ne_negate_self' _).symm h
          · exact hc₁'_z.1 (negate_inj h ▸ hy1_c1)
          · exact hw2_ne_y1.symm (negate_inj h)
          · exact hw3_ne_y1.symm (negate_inj h)
          · rw [negate_negate] at h; exact hc₁'_z.1 (h.symm ▸ hy1_c1)
          · exact (ne_negate_self' _).symm h
          · rw [negate_negate] at h; exact hc₁'_z.2 (by rw [h, negate_negate]; exact hw2_c1)
          · rw [negate_negate] at h; exact hc₁'_z.2 (by rw [h, negate_negate]; exact hw3_c1)
          · rw [negate_negate] at h; exact hw2_ne_y1 h
          · rw [negate_negate] at h; exact hc₁'_z.2 (h.symm ▸ hw2_c1)
          · exact (ne_negate_self' _).symm h
          · rw [negate_negate] at h; exact hcomp_c1 w₂' hw2_c1 w₃' hw3_c1 h
          · rw [negate_negate] at h; exact hw3_ne_y1 h
          · rw [negate_negate] at h; exact hc₁'_z.2 (h.symm ▸ hw3_c1)
          · rw [negate_negate] at h; exact hcomp_c1 w₃' hw3_c1 w₂' hw2_c1 h
          · exact (ne_negate_self' _).symm h
        rw [hw2_def, hw3_def]
        have hcb : ChildrenBounded F
            [(assignLits F lits, k - satByLits F lits), (assignLit F y₁.negate, k - 2)] := by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact cb_assignLits lits
          · exact ⟨wellFormedCNF_assignLit hF.wf y₁.negate,
              Nat.le_of_add_right_le (length_assignLit_le F y₁.negate),
              fun _ hv => mem_vars_assignLit_subset hv⟩
        refine ⟨hcb, [4, 2], Or.inr (Or.inr (Or.inl rfl)), validBranchVec_four_two, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left]
          rw [hF_iff_F' k, hiff_F', ← hF_assignLits_iff hcons_lits k]
          have h2eq : YesInstance (assignLit F' y₁.negate) (k - 2) ↔
              YesInstance (assignLit F y₁.negate) (k - 2) := by
            have h2F : litOcc F y₁.negate = 2 := hy1_ij.2
            have h2F' : litOcc F' y₁.negate = 2 := (hF_litOcc_F' y₁.negate).symm.trans h2F
            simpa [h2F, h2F'] using (hF_assignLit_iff y₁.negate k).symm
          rw [h2eq]
        · refine .cons ?_ (.cons le_rfl .nil)
          dsimp only; rw [hF_satBy_F']; dsimp only [lits] at hsat6; omega


theorem bRule2Case3a_length_le (F rest : CNF ℕ) (k : ℕ) (z y₁ : Literal ℕ)
    (c₁' c₂' pool : Clause ℕ) : (bRule2Case3a F rest k z y₁ c₁' c₂' pool).length ≤ 3 := by
  unfold bRule2Case3a
  split
  · simp
  · split
    · simp
    · split <;> simp

end Papers.arxiv_1503_02920
