module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofei Zhou, "Some New Methods for
   Constructing 4-critical Planar Graphs", arXiv:1508.07526, https://arxiv.org/abs/1508.07526.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
public import PaperLib.Topology.JordanCurve.PlanarGraph.DiscDrawing
public import Papers.arxiv_1508_07526.ColoringUtils
public import Papers.arxiv_1508_07526.Defs
public import Papers.arxiv_1508_07526.JoinIsos
public import Papers.arxiv_1508_07526.JoinQuotients
public import Papers.arxiv_1508_07526.PlanarityUtils

import Mathlib.Tactic.FinCases

/-!
# Ring-Join Constructions and 4-Critical Planarity

Formalizes the cyclic ring-join 4-criticality and planarity theorems from Zhou (2015) under
standard Lean axioms:

1. **Odd-cycle ring join (`ringJoinCycle`)**: for odd `n = 2 * k + 1` (`1 ≤ k`), joining
   components `G i` along boundary length-2 paths `p₁ i ~ p₂ i ~ p₃ i` yields a non-3-colorable
   graph (`ringJoinCycle_not_colorable3`), a 4-critical graph
   (`ringJoinCycle_isEdgeChromaticCritical`), and a 4-critical planar graph when each component
   has a boundary disc drawing (`ringJoinCycle_isEdgeChromaticCritical_and_planar`).
2. **Three-graph ring join (`ringJoin3`)**: specialization to `n = 3` via
   `ringJoin3IsoRingJoinCycle3`, proving `ringJoin3_not_colorable3`,
   `ringJoin3_isEdgeChromaticCritical`, and `ringJoin3_isEdgeChromaticCritical_and_planar`.

## Main declarations

- `ringJoinCycle_not_colorable3`
- `ringJoinCycle_isEdgeChromaticCritical`
- `ringJoinCycle_isEdgeChromaticCritical_and_planar`
- `ringJoin3_not_colorable3`
- `ringJoin3_isEdgeChromaticCritical`
- `ringJoin3_isEdgeChromaticCritical_and_planar`

## Source correspondence

- Theorem 2.1 (lines 203--240): `ringJoin3_not_colorable3`,
  `ringJoin3_isEdgeChromaticCritical`, `ringJoin3_isEdgeChromaticCritical_and_planar`.
- Theorem 2.2 (lines 253--302): `ringJoinCycle_not_colorable3`,
  `ringJoinCycle_isEdgeChromaticCritical`, `ringJoinCycle_isEdgeChromaticCritical_and_planar`.
- Construction 1 uses the cyclic identification `v₃ = w₁` matching Figure 1 and `Defs.lean`.
-/

public section

namespace Papers.arxiv_1508_07526

open SimpleGraph

private lemma ne_third_of_hasBoundaryDiscDrawing {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hdraw : G.HasBoundaryDiscDrawing [a, b, c]) : a ≠ c := fun heq ↦ by
  have hnodup := hdraw.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  exact hnodup.1.2 heq

/-! ### 1. Odd-Cycle Ring Join (`ringJoinCycle`) -/

section RingJoinCycleCritical

private lemma apply_ne_of_sym2_eq {α β : Type*} (C : α → β) {u v x y : α}
    (h : s(u, v) = s(x, y)) (hne : C u ≠ C v) : C x ≠ C y := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · exact hne.symm

private lemma fin_one_val_odd (k : ℕ) (hk : 1 ≤ k) :
    ((1 : Fin (2 * k + 1)) : ℕ) = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_ne_self_odd {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    i + 1 ≠ i := by
  intro h
  have h1 := fin_one_val_odd k hk
  have hv := congrArg Fin.val h
  rw [Fin.val_add, h1] at hv
  have hi := i.isLt
  by_cases hlt : (i : ℕ) + 1 < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : (i : ℕ) + 1 = 2 * k + 1 := by omega
    rw [heq, Nat.mod_self] at hv; omega

private lemma fin_val_sub_pos_of_ne {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    1 ≤ (i - j).val := by
  by_contra hlt
  have h0 : (i - j).val = 0 := by omega
  exact hij (sub_eq_zero.mp (Fin.ext h0))

private lemma fin_val_add_one_sub_self {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k + 1)) :
    (j + 1 - j).val = 1 := by
  rw [add_sub_cancel_left]
  exact fin_one_val_odd k hk

private lemma fin_val_sub_eq_two_mul_of_add_one_eq {k : ℕ} (hk : 1 ≤ k)
    {i j : Fin (2 * k + 1)} (h : i + 1 = j) :
    (i - j).val = 2 * k := by
  have h1 := fin_one_val_odd k hk
  have hsum : i - j + 1 = 0 := by
    rw [sub_add_eq_add_sub, h, sub_self]
  have hv := congrArg Fin.val hsum
  rw [Fin.val_add, h1, Fin.val_zero] at hv
  have hd := (i - j).isLt
  by_cases hlt : (i - j).val + 1 < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · omega

private lemma fin_val_add_one_sub_eq {k : ℕ} (hk : 1 ≤ k)
    {i j : Fin (2 * k + 1)} (hne : i + 1 ≠ j) :
    (i - j).val < 2 * k ∧ (i + 1 - j).val = (i - j).val + 1 := by
  have h1 := fin_one_val_odd k hk
  have hlt : (i - j).val < 2 * k := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (i - j).isLt) fun heq ↦ hne ?_
    have hzero : i - j + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, h1, heq, Nat.mod_self, Fin.val_zero]
    rw [sub_add_eq_add_sub] at hzero
    exact sub_eq_zero.mp hzero
  refine ⟨hlt, ?_⟩
  rw [← sub_add_eq_add_sub, Fin.val_add, h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Odd-cycle ring joins `G₀ ∘ G₁ ∘ ⋯ ∘ G_{2k}` of non-3-colorable graphs along length-2 paths
are not 3-colorable. -/
theorem ringJoinCycle_not_colorable3 {k : ℕ} (hk : 1 ≤ k) {V : Fin (2 * k + 1) → Type*}
    (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hnot : ∀ i, ¬ (G i).Colorable 3)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (h13 : ∀ i, p₁ i ≠ p₃ i) :
    ¬ (ringJoinCycle G p₁ p₂ p₃).Colorable 3 := by
  rintro ⟨C⟩
  have hn2 : 2 ≤ 2 * k + 1 := by omega
  let center := ringJoinCycleCenter p₁ p₃
  let f : Fin (2 * k + 1) → Fin 3 := fun i ↦ C (ringJoinCycleIn p₁ p₃ i (p₂ i))
  have hne_z : ∀ i, f i ≠ C center := fun i ↦ by
    have hadj : (ringJoinCycle G p₁ p₂ p₃).Adj (ringJoinCycleIn p₁ p₃ i (p₂ i)) center := by
      refine (ringJoinCycle_adj_iff G p₁ p₂ p₃).mpr ⟨?_, Or.inr ⟨i, Sym2.eq_swap⟩⟩
      exact (ringJoinCycleCenter_ne_in hn2 h13 i (p₂ i)).symm
    exact C.valid hadj
  have hne_next : ∀ i, f i ≠ f (i + 1) := fun i ↦ by
    let Cᵢ : ((G i).deleteEdges {s(p₂ i, p₃ i)}).Coloring (Fin 3) :=
      Coloring.mk (fun x ↦ C (ringJoinCycleIn p₁ p₃ i x)) fun {a b} hab ↦ by
        have hne_ab : a ≠ b := (deleteEdges_adj.mp hab).1.ne
        have hadj : (ringJoinCycle G p₁ p₂ p₃).Adj
            (ringJoinCycleIn p₁ p₃ i a) (ringJoinCycleIn p₁ p₃ i b) :=
          (ringJoinCycle_adj_iff G p₁ p₂ p₃).mpr
            ⟨(ringJoinCycleIn_injective hn2 h13 i).ne hne_ab, Or.inl ⟨i, a, b, hab, rfl⟩⟩
        exact C.valid hadj
    have heq₂₃ : f i = C (ringJoinCycleIn p₁ p₃ i (p₃ i)) :=
      eq_of_coloring_deleteEdges_of_not_colorable (hnot i) (h23 i) Cᵢ
    have hlink : C (ringJoinCycleIn p₁ p₃ i (p₃ i)) =
        C (ringJoinCycleIn p₁ p₃ (i + 1) (p₁ (i + 1))) :=
      congrArg C (ringJoinCycleIn_end_eq p₁ p₃ i)
    have hdel₁₂ : ((G (i + 1)).deleteEdges {s(p₂ (i + 1), p₃ (i + 1))}).Adj
        (p₁ (i + 1)) (p₂ (i + 1)) := by
      refine deleteEdges_adj.mpr ⟨h12 (i + 1), fun h ↦ ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (h12 (i + 1)).ne h1
      · exact h13 (i + 1) h1
    have hadj_next : (ringJoinCycle G p₁ p₂ p₃).Adj
        (ringJoinCycleIn p₁ p₃ (i + 1) (p₁ (i + 1)))
        (ringJoinCycleIn p₁ p₃ (i + 1) (p₂ (i + 1))) :=
      (ringJoinCycle_adj_iff G p₁ p₂ p₃).mpr
        ⟨(ringJoinCycleIn_injective hn2 h13 (i + 1)).ne (h12 (i + 1)).ne,
         Or.inl ⟨i + 1, p₁ (i + 1), p₂ (i + 1), hdel₁₂, rfl⟩⟩
    have hne_col : C (ringJoinCycleIn p₁ p₃ (i + 1) (p₁ (i + 1))) ≠ f (i + 1) :=
      C.valid hadj_next
    exact heq₂₃.trans hlink ▸ hne_col
  exact false_of_odd_cycle_fin3_avoiding hne_z hne_next

private lemma ringJoinCycle_delete_colorable_of_pattern {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (2 * k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hcrit : ∀ i, (G i).IsEdgeChromaticCritical 4)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (h13 : ∀ i, p₁ i ≠ p₃ i)
    (j : Fin (2 * k + 1)) (e : Sym2 (RingJoinCycleVertex p₁ p₃)) (fz : Fin 3)
    (C₀ : V j → Fin 3)
    (hC₀_edge : ∀ a b, ((G j).deleteEdges {s(p₂ j, p₃ j)}).Adj a b →
      s(ringJoinCycleIn p₁ p₃ j a, ringJoinCycleIn p₁ p₃ j b) ≠ e → C₀ a ≠ C₀ b)
    (hC₀_spoke : s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ j (p₂ j)) ≠ e →
      C₀ (p₂ j) ≠ fz)
    (c₁ c₂₃ : ℕ → Fin 3)
    (hne : ∀ m, 1 ≤ m → m < 2 * k + 1 → c₁ m ≠ c₂₃ m)
    (hstart : C₀ (p₃ j) = c₁ 1)
    (hend : c₂₃ (2 * k) = C₀ (p₁ j))
    (hstep : ∀ m, 1 ≤ m → m < 2 * k → c₂₃ m = c₁ (m + 1))
    (hspoke_tail : ∀ m, 1 ≤ m → m < 2 * k + 1 → c₂₃ m ≠ fz) :
    ((ringJoinCycle G p₁ p₂ p₃).deleteEdges {e}).Colorable 3 := by
  classical
  have hcomp : ∀ i : Fin (2 * k + 1),
      ∃ fi : V i → Fin 3,
        (∀ a b, ((G i).deleteEdges {s(p₂ i, p₃ i)}).Adj a b →
          s(ringJoinCycleIn p₁ p₃ i a, ringJoinCycleIn p₁ p₃ i b) ≠ e → fi a ≠ fi b) ∧
        (s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ i (p₂ i)) ≠ e → fi (p₂ i) ≠ fz) ∧
        fi (p₁ i) = (if i = j then C₀ (p₁ j) else c₁ (i - j).val) ∧
        fi (p₃ i) = (if i = j then C₀ (p₃ j) else c₂₃ (i - j).val) := by
    intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨C₀, hC₀_edge, hC₀_spoke, by simp, by simp⟩
    · have hm1 : 1 ≤ (i - j).val := fin_val_sub_pos_of_ne hij
      have hm2 : (i - j).val < 2 * k + 1 := (i - j).isLt
      obtain ⟨Cᵢ, hC₁, hC₂, hC₃⟩ :=
        exists_coloring_delete_snd (hcrit i) (h12 i) (h23 i) (h13 i) (hne _ hm1 hm2)
      refine ⟨Cᵢ, fun a b hab _ ↦ Cᵢ.valid hab, fun _ ↦ ?_, ?_, ?_⟩
      · rw [hC₂]; exact hspoke_tail _ hm1 hm2
      · simp [hij, hC₁]
      · simp [hij, hC₃]
  choose f hf_edge hf_spoke hf_p₁ hf_p₃ using hcomp
  have hcompat : ∀ i : Fin (2 * k + 1), f i (p₃ i) = f (i + 1) (p₁ (i + 1)) := by
    intro i
    rw [hf_p₃ i, hf_p₁ (i + 1)]
    by_cases hi : i = j
    · subst hi
      have hne1 : i + 1 ≠ i := fin_add_one_ne_self_odd hk i
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), fin_val_add_one_sub_self hk i, hstart]
    · by_cases hi1 : i + 1 = j
      · simp [hi, hi1, fin_val_sub_eq_two_mul_of_add_one_eq hk hi1, hend]
      · have hm1 : 1 ≤ (i - j).val := fin_val_sub_pos_of_ne hi
        obtain ⟨hm2, hval⟩ := fin_val_add_one_sub_eq hk hi1
        simp [hi, hi1, hval, hstep _ hm1 hm2]
  let C := ringJoinCycleLift f fz hcompat
  refine ⟨Coloring.mk C fun {x y} hxy ↦ ?_⟩
  obtain ⟨hadj, hne_e⟩ := deleteEdges_adj.mp hxy
  rcases (ringJoinCycle_adj_iff G p₁ p₂ p₃).mp hadj with ⟨_, ⟨i, a, b, hab, heq⟩ | ⟨i, heq⟩⟩
  · have hne' : s(ringJoinCycleIn p₁ p₃ i a, ringJoinCycleIn p₁ p₃ i b) ≠ e := by rwa [heq]
    exact apply_ne_of_sym2_eq C heq (by simpa [C] using hf_edge i a b hab hne')
  · have hne' : s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ i (p₂ i)) ≠ e := by
      rwa [heq]
    exact apply_ne_of_sym2_eq C heq (by simpa [C] using (hf_spoke i hne').symm)

private lemma ringJoinCycle_delete_alt_colorable {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (2 * k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hcrit : ∀ i, (G i).IsEdgeChromaticCritical 4)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (h13 : ∀ i, p₁ i ≠ p₃ i)
    (j : Fin (2 * k + 1)) (e : Sym2 (RingJoinCycleVertex p₁ p₃)) (a₁ b₀ b₁ fz : Fin 3)
    (C₀ : V j → Fin 3)
    (hC₀_edge : ∀ a b, ((G j).deleteEdges {s(p₂ j, p₃ j)}).Adj a b →
      s(ringJoinCycleIn p₁ p₃ j a, ringJoinCycleIn p₁ p₃ j b) ≠ e → C₀ a ≠ C₀ b)
    (hC₀_spoke : s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ j (p₂ j)) ≠ e →
      C₀ (p₂ j) ≠ fz)
    (ha₁b₀ : a₁ ≠ b₀) (hb₀b₁ : b₀ ≠ b₁) (hb₀z : b₀ ≠ fz) (hb₁z : b₁ ≠ fz)
    (hp₁ : C₀ (p₁ j) = b₁) (hp₃ : C₀ (p₃ j) = a₁) :
    ((ringJoinCycle G p₁ p₂ p₃).deleteEdges {e}).Colorable 3 := by
  classical
  let c₁ : ℕ → Fin 3 := fun m ↦ if m = 1 then a₁ else if Even m then b₀ else b₁
  let c₂₃ : ℕ → Fin 3 := fun m ↦ if m = 1 then b₀ else if Even m then b₁ else b₀
  refine ringJoinCycle_delete_colorable_of_pattern hk G p₁ p₂ p₃ hcrit h12 h23 h13 j
    e fz C₀ hC₀_edge hC₀_spoke c₁ c₂₃ ?_ ?_ ?_ ?_ ?_
  · intro m _ _
    by_cases hm : m = 1
    · simp [c₁, c₂₃, hm, ha₁b₀]
    · by_cases hev : Even m <;> simp [c₁, c₂₃, hm, hev, hb₀b₁, hb₀b₁.symm]
  · simp [c₁, hp₃]
  · have hne1 : 2 * k ≠ 1 := by omega
    have hev : Even (2 * k) := ⟨k, by omega⟩
    simp [c₂₃, hne1, hev, hp₁]
  · intro m hm1 _
    by_cases hm : m = 1
    · subst hm
      have hev2 : Even 2 := ⟨1, rfl⟩
      simp [c₁, c₂₃, hev2]
    · have hm0 : m ≠ 0 := by omega
      by_cases hev : Even m
      · have hodd : ¬ Even (m + 1) := fun h ↦ (Nat.even_add_one.mp h) hev
        simp [c₁, c₂₃, hm, hm0, hev, hodd]
      · have hev' : Even (m + 1) := Nat.even_add_one.mpr hev
        simp [c₁, c₂₃, hm, hm0, hev, hev']
  · intro m _ _
    by_cases hm : m = 1 <;> by_cases hev : Even m <;> simp [c₂₃, hm, hev, hb₀z, hb₁z]

private lemma ringJoinCycle_delete_spoke_colorable {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (2 * k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hcrit : ∀ i, (G i).IsEdgeChromaticCritical 4)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (h13 : ∀ i, p₁ i ≠ p₃ i)
    (j : Fin (2 * k + 1)) :
    ((ringJoinCycle G p₁ p₂ p₃).deleteEdges
      {s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ j (p₂ j))}).Colorable 3 := by
  obtain ⟨C₀, h01, _, h03⟩ :=
    exists_coloring_delete_snd (hcrit j) (h12 j) (h23 j) (h13 j) (by decide : (2 : Fin 3) ≠ 0)
  exact ringJoinCycle_delete_alt_colorable hk G p₁ p₂ p₃ hcrit h12 h23 h13 j
    s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ j (p₂ j)) 0 1 2 0 C₀
    (fun a b hab _ ↦ C₀.valid hab) (fun hne ↦ absurd rfl hne)
    (by decide) (by decide) (by decide) (by decide) h01 h03

private lemma ringJoinCycle_delete_fst_colorable {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (2 * k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hcrit : ∀ i, (G i).IsEdgeChromaticCritical 4)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (h13 : ∀ i, p₁ i ≠ p₃ i)
    (j : Fin (2 * k + 1)) :
    ((ringJoinCycle G p₁ p₂ p₃).deleteEdges
      {s(ringJoinCycleIn p₁ p₃ j (p₁ j), ringJoinCycleIn p₁ p₃ j (p₂ j))}).Colorable 3 := by
  obtain ⟨C₀, h01, h02, h03⟩ :=
    exists_coloring_delete_fst (hcrit j) (h12 j) (h23 j) (h13 j) (by decide : (0 : Fin 3) ≠ 2)
  refine ringJoinCycle_delete_alt_colorable hk G p₁ p₂ p₃ hcrit h12 h23 h13 j
    s(ringJoinCycleIn p₁ p₃ j (p₁ j), ringJoinCycleIn p₁ p₃ j (p₂ j)) 2 1 0 2 C₀
    ?_ (fun _ ↦ by simp [h02])
    (by decide) (by decide) (by decide) (by decide) h01 h03
  intro a b hab hne
  refine C₀.valid (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hab).1, fun heq ↦ hne ?_⟩)
  exact congrArg (Sym2.map (ringJoinCycleIn p₁ p₃ j)) heq

private lemma ringJoinCycle_delete_other_colorable {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (2 * k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hcrit : ∀ i, (G i).IsEdgeChromaticCritical 4)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (h13 : ∀ i, p₁ i ≠ p₃ i)
    (j : Fin (2 * k + 1)) {a₀ b₀ : V j}
    (hab₀ : ((G j).deleteEdges {s(p₂ j, p₃ j)}).Adj a₀ b₀)
    (hne12 : s(a₀, b₀) ≠ s(p₁ j, p₂ j)) :
    ((ringJoinCycle G p₁ p₂ p₃).deleteEdges
      {s(ringJoinCycleIn p₁ p₃ j a₀, ringJoinCycleIn p₁ p₃ j b₀)}).Colorable 3 := by
  obtain ⟨hadj₀, hne23⟩ := deleteEdges_adj.mp hab₀
  obtain ⟨C₀, h01, h02, h03⟩ :=
    exists_coloring_delete_other (hcrit j) (h12 j) (h23 j)
      ((G j).mem_edgeSet.mpr hadj₀) hne12 hne23 (by decide : (1 : Fin 3) ≠ 0)
  refine ringJoinCycle_delete_alt_colorable hk G p₁ p₂ p₃ hcrit h12 h23 h13 j
    s(ringJoinCycleIn p₁ p₃ j a₀, ringJoinCycleIn p₁ p₃ j b₀) (C₀ (p₃ j)) 0 1 2 C₀
    ?_ (fun _ ↦ by simp [h02])
    h03 (by decide) (by decide) (by decide) h01 rfl
  intro a b hab hne
  refine C₀.valid (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hab).1, fun heq ↦ hne ?_⟩)
  exact congrArg (Sym2.map (ringJoinCycleIn p₁ p₃ j)) heq

/-- Odd-cycle ring joins `G₀ ∘ G₁ ∘ ⋯ ∘ G_{2k}` of 4-critical graphs along length-2 paths are
4-edge-chromatic-critical. -/
theorem ringJoinCycle_isEdgeChromaticCritical {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (2 * k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hcrit : ∀ i, (G i).IsEdgeChromaticCritical 4)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (h13 : ∀ i, p₁ i ≠ p₃ i) :
    (ringJoinCycle G p₁ p₂ p₃).IsEdgeChromaticCritical 4 := by
  rw [isEdgeChromaticCritical_four_iff]
  refine ⟨ringJoinCycle_not_colorable3 hk G p₁ p₂ p₃
    (fun i ↦ (isEdgeChromaticCritical_four_iff.mp (hcrit i)).1) h12 h23 h13, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ x y =>
  have hadj : (ringJoinCycle G p₁ p₂ p₃).Adj x y := (mem_edgeSet _).mp he
  rcases (ringJoinCycle_adj_iff G p₁ p₂ p₃).mp hadj with ⟨_, ⟨j, a₀, b₀, hab₀, heq⟩ | ⟨j, heq⟩⟩
  · rw [← heq]
    by_cases h12_eq : s(a₀, b₀) = s(p₁ j, p₂ j)
    · rw [show s(ringJoinCycleIn p₁ p₃ j a₀, ringJoinCycleIn p₁ p₃ j b₀) =
          s(ringJoinCycleIn p₁ p₃ j (p₁ j), ringJoinCycleIn p₁ p₃ j (p₂ j)) from
        congrArg (Sym2.map (ringJoinCycleIn p₁ p₃ j)) h12_eq]
      exact ringJoinCycle_delete_fst_colorable hk G p₁ p₂ p₃ hcrit h12 h23 h13 j
    · exact ringJoinCycle_delete_other_colorable hk G p₁ p₂ p₃ hcrit h12 h23 h13 j hab₀ h12_eq
  · rw [← heq]
    exact ringJoinCycle_delete_spoke_colorable hk G p₁ p₂ p₃ hcrit h12 h23 h13 j

/-- Full odd-cycle ring-join theorem: if each `G i` (`0 ≤ i < 2 * k + 1`, `1 ≤ k`) is
4-edge-chromatic-critical and admits a closed-disc planar drawing with `[p₁ i, p₂ i, p₃ i]` in
cyclic boundary order along the path `p₁ i ~ p₂ i ~ p₃ i`, then `ringJoinCycle G p₁ p₂ p₃` is
both 4-edge-chromatic-critical and topologically planar. -/
theorem ringJoinCycle_isEdgeChromaticCritical_and_planar {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (2 * k + 1) → Type*} (G : ∀ i, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i, V i)
    (hcrit : ∀ i, (G i).IsEdgeChromaticCritical 4)
    (h12 : ∀ i, (G i).Adj (p₁ i) (p₂ i))
    (h23 : ∀ i, (G i).Adj (p₂ i) (p₃ i))
    (hdraw : ∀ i, (G i).HasBoundaryDiscDrawing [p₁ i, p₂ i, p₃ i]) :
    (ringJoinCycle G p₁ p₂ p₃).IsEdgeChromaticCritical 4 ∧
      (ringJoinCycle G p₁ p₂ p₃).IsTopologicallyPlanar := by
  have h13 : ∀ i, p₁ i ≠ p₃ i := fun i ↦ ne_third_of_hasBoundaryDiscDrawing (hdraw i)
  exact ⟨ringJoinCycle_isEdgeChromaticCritical hk G p₁ p₂ p₃ hcrit h12 h23 h13,
    ringJoinCycle_isTopologicallyPlanar (n := 2 * k + 1) (by omega) G p₁ p₂ p₃ hdraw⟩

end RingJoinCycleCritical

/-! ### 2. Three-Graph Ring Join (`ringJoin3`) -/

section RingJoin3Critical

private def uliftIso.{u, v} {V : Type u} (G : SimpleGraph V) :
    G ≃g SimpleGraph.comap (ULift.down : ULift.{v, u} V → V) G where
  toEquiv := Equiv.ulift.symm
  map_rel_iff' := Iff.rfl

private lemma not_colorable_ulift.{u, v} {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (hnot : ¬ G.Colorable k) :
    ¬ (SimpleGraph.comap (ULift.down : ULift.{v, u} V → V) G).Colorable k := by
  rintro ⟨C⟩
  exact hnot ⟨Coloring.mk (fun x ↦ C (ULift.up x)) fun hab ↦ C.valid hab⟩

/-- The three-graph ring join `G₁ ∘ G₂ ∘ G₃` of non-3-colorable graphs along length-2 paths
is not 3-colorable. -/
theorem ringJoin3_not_colorable3 {V₁ V₂ V₃ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (w₁ w₂ w₃ : V₃)
    (hnot₁ : ¬ G₁.Colorable 3) (hnot₂ : ¬ G₂.Colorable 3) (hnot₃ : ¬ G₃.Colorable 3)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃)
    (hw12 : G₃.Adj w₁ w₂) (hw23 : G₃.Adj w₂ w₃) (hw13 : w₁ ≠ w₃) :
    ¬ (ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃).Colorable 3 := by
  rintro ⟨C⟩
  let e := ringJoin3IsoRingJoinCycle3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃
  have hcol : (ringJoinCycle (ringJoin3GraphFam G₁ G₂ G₃)
      (ringJoin3PointFam u₁ v₁ w₁) (ringJoin3PointFam u₂ v₂ w₂)
      (ringJoin3PointFam u₃ v₃ w₃)).Colorable 3 :=
    ⟨C.comp e.symm.toHom⟩
  refine ringJoinCycle_not_colorable3 (k := 1) le_rfl (ringJoin3GraphFam G₁ G₂ G₃)
    (ringJoin3PointFam u₁ v₁ w₁) (ringJoin3PointFam u₂ v₂ w₂)
    (ringJoin3PointFam u₃ v₃ w₃) ?_ ?_ ?_ ?_ hcol
  · intro i
    fin_cases i
    · exact not_colorable_ulift hnot₁
    · exact not_colorable_ulift hnot₂
    · exact not_colorable_ulift hnot₃
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    · simpa using hu13
    · simpa using hv13
    · simpa using hw13

/-- The three-graph ring join `G₁ ∘ G₂ ∘ G₃` of 4-critical graphs along length-2 paths is
4-edge-chromatic-critical. -/
theorem ringJoin3_isEdgeChromaticCritical {V₁ V₂ V₃ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (w₁ w₂ w₃ : V₃)
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4)
    (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hcrit₃ : G₃.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃) (hu13 : u₁ ≠ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃) (hv13 : v₁ ≠ v₃)
    (hw12 : G₃.Adj w₁ w₂) (hw23 : G₃.Adj w₂ w₃) (hw13 : w₁ ≠ w₃) :
    (ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃).IsEdgeChromaticCritical 4 := by
  let e := ringJoin3IsoRingJoinCycle3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃
  rw [Iso.isEdgeChromaticCritical_iff e]
  refine ringJoinCycle_isEdgeChromaticCritical (k := 1) le_rfl (ringJoin3GraphFam G₁ G₂ G₃)
    (ringJoin3PointFam u₁ v₁ w₁) (ringJoin3PointFam u₂ v₂ w₂)
    (ringJoin3PointFam u₃ v₃ w₃) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact (Iso.isEdgeChromaticCritical_iff (uliftIso G₁)).mp hcrit₁
    · exact (Iso.isEdgeChromaticCritical_iff (uliftIso G₂)).mp hcrit₂
    · exact (Iso.isEdgeChromaticCritical_iff (uliftIso G₃)).mp hcrit₃
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    · simpa using hu13
    · simpa using hv13
    · simpa using hw13

/-- **Planarity of Construction 1 (`ringJoin3`)**: if `G₁`, `G₂`, `G₃` admit closed-disc planar
drawings with boundary triples `[u₁, u₂, u₃]`, `[v₁, v₂, v₃]`, `[w₁, w₂, w₃]`, then
`ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃` is topologically planar. -/
theorem ringJoin3_isTopologicallyPlanar {V₁ V₂ V₃ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (w₁ w₂ w₃ : V₃)
    (hdraw₁ : G₁.HasBoundaryDiscDrawing [u₁, u₂, u₃])
    (hdraw₂ : G₂.HasBoundaryDiscDrawing [v₁, v₂, v₃])
    (hdraw₃ : G₃.HasBoundaryDiscDrawing [w₁, w₂, w₃]) :
    (ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃).IsTopologicallyPlanar := by
  let p₁ := ringJoin3PointFam u₁ v₁ w₁
  let p₂ := ringJoin3PointFam u₂ v₂ w₂
  let p₃ := ringJoin3PointFam u₃ v₃ w₃
  let e := ringJoin3IsoRingJoinCycle3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃
  rw [Iso.isTopologicallyPlanar_iff e]
  refine ringJoinCycle_isTopologicallyPlanar (n := 3) (by decide)
    (ringJoin3GraphFam G₁ G₂ G₃) p₁ p₂ p₃ fun i ↦ ?_
  fin_cases i
  · let iso0 : G₁ ≃g ringJoin3GraphFam G₁ G₂ G₃ 0 :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := Iff.rfl }
    change (ringJoin3GraphFam G₁ G₂ G₃ 0).HasBoundaryDiscDrawing [p₁ 0, p₂ 0, p₃ 0]
    have hlist : ([u₁, u₂, u₃].map iso0) = [p₁ 0, p₂ 0, p₃ 0] := rfl
    rw [← hlist]
    exact (PaperLib.SimpleGraph.Iso.hasBoundaryDiscDrawing_iff iso0).mp hdraw₁
  · let iso1 : G₂ ≃g ringJoin3GraphFam G₁ G₂ G₃ 1 :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := Iff.rfl }
    change (ringJoin3GraphFam G₁ G₂ G₃ 1).HasBoundaryDiscDrawing [p₁ 1, p₂ 1, p₃ 1]
    have hlist : ([v₁, v₂, v₃].map iso1) = [p₁ 1, p₂ 1, p₃ 1] := rfl
    rw [← hlist]
    exact (PaperLib.SimpleGraph.Iso.hasBoundaryDiscDrawing_iff iso1).mp hdraw₂
  · let iso2 : G₃ ≃g ringJoin3GraphFam G₁ G₂ G₃ 2 :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := Iff.rfl }
    change (ringJoin3GraphFam G₁ G₂ G₃ 2).HasBoundaryDiscDrawing [p₁ 2, p₂ 2, p₃ 2]
    have hlist : ([w₁, w₂, w₃].map iso2) = [p₁ 2, p₂ 2, p₃ 2] := rfl
    rw [← hlist]
    exact (PaperLib.SimpleGraph.Iso.hasBoundaryDiscDrawing_iff iso2).mp hdraw₃

/-- Full three-graph ring-join theorem: if `G₁`, `G₂`, `G₃` are 4-edge-chromatic-critical and
admit closed-disc planar drawings with `[u₁, u₂, u₃]`, `[v₁, v₂, v₃]`, `[w₁, w₂, w₃]` in cyclic
boundary order along the length-2 paths `u₁ ~ u₂ ~ u₃`, `v₁ ~ v₂ ~ v₃`, `w₁ ~ w₂ ~ w₃`, then
`ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃` is 4-edge-chromatic-critical and topologically
planar. -/
theorem ringJoin3_isEdgeChromaticCritical_and_planar {V₁ V₂ V₃ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (w₁ w₂ w₃ : V₃)
    (hcrit₁ : G₁.IsEdgeChromaticCritical 4)
    (hcrit₂ : G₂.IsEdgeChromaticCritical 4)
    (hcrit₃ : G₃.IsEdgeChromaticCritical 4)
    (hu12 : G₁.Adj u₁ u₂) (hu23 : G₁.Adj u₂ u₃)
    (hv12 : G₂.Adj v₁ v₂) (hv23 : G₂.Adj v₂ v₃)
    (hw12 : G₃.Adj w₁ w₂) (hw23 : G₃.Adj w₂ w₃)
    (hdraw₁ : G₁.HasBoundaryDiscDrawing [u₁, u₂, u₃])
    (hdraw₂ : G₂.HasBoundaryDiscDrawing [v₁, v₂, v₃])
    (hdraw₃ : G₃.HasBoundaryDiscDrawing [w₁, w₂, w₃]) :
    (ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃).IsEdgeChromaticCritical 4 ∧
      (ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃).IsTopologicallyPlanar := by
  exact ⟨ringJoin3_isEdgeChromaticCritical G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃
      hcrit₁ hcrit₂ hcrit₃ hu12 hu23 (ne_third_of_hasBoundaryDiscDrawing hdraw₁)
      hv12 hv23 (ne_third_of_hasBoundaryDiscDrawing hdraw₂)
      hw12 hw23 (ne_third_of_hasBoundaryDiscDrawing hdraw₃),
    ringJoin3_isTopologicallyPlanar G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ hdraw₁ hdraw₂ hdraw₃⟩

end RingJoin3Critical

end Papers.arxiv_1508_07526

end
