module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Chlebík, "On the Erdős
   similarity problem", arXiv:1512.05607v1, https://arxiv.org/abs/1512.05607. Original paper
   copyright (c) 2015 Miroslav Chlebík, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_05607.RelativelySeparated

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Probabilistic Line-Bush Covering for Relatively Separated Tuples

This module proves the probabilistic covering lemma used in Theorem 15 (`\label{fifteen}`) of
Miroslav Chlebík, *On the Erdős similarity problem* (`arXiv:1512.05607v1`), constructing a small
open subset $H \subseteq \mathbb{R}$ whose line-bush $B_Y(H)$ covers a rectangle
$[A, B] \times [1, 2]$ whenever $Y$ is a sufficiently large relatively separated finite tuple.

## Main declarations

* `Papers.arxiv_1512_05607.exists_open_lineBush_cover_rect_of_tuple`: probabilistic existence
  of an open set $H \subseteq \mathbb{R}$ with $\mathcal{L}^1(H) < 2\varepsilon$ whose line-bush
  for a strictly decreasing tuple $y_0 > \cdots > y_{n-1} = 0$ covers $[A, B] \times [1, 2]$.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 5, proof of Theorem 15 `\label{fifteen}`,
lines 846–892).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise BigOperators MeasureTheory

namespace Papers.arxiv_1512_05607

/-! ### Finite Bernoulli product expectations -/

private noncomputable def bernWeight {N : ℕ} (q : ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ j : Fin N, if ω j then q else 1 - q

private lemma bernWeight_nonneg {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ω : Fin N → Bool) : 0 ≤ bernWeight q ω := by
  dsimp only [bernWeight]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs <;> linarith

private lemma sum_bernWeight {N : ℕ} (q : ℝ) :
    ∑ ω : Fin N → Bool, bernWeight q ω = 1 := by
  dsimp only [bernWeight]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ if b then q else 1 - q)]
  simp

private lemma sum_bernWeight_mul_indicator {N : ℕ} (q : ℝ) (j₀ : Fin N) :
    ∑ ω : Fin N → Bool, bernWeight q ω * (if ω j₀ then (1 : ℝ) else 0) = q := by
  have hterm : ∀ ω : Fin N → Bool,
      bernWeight q ω * (if ω j₀ then (1 : ℝ) else 0) =
        ∏ j : Fin N, if j = j₀ then (if ω j then q else 0) else (if ω j then q else 1 - q) := by
    intro ω
    dsimp only [bernWeight]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte]
    have hrest :
        ∏ j ∈ Finset.univ.erase j₀,
          (if j = j₀ then (if ω j then q else 0) else (if ω j then q else 1 - q)) =
        ∏ j ∈ Finset.univ.erase j₀, (if ω j then q else 1 - q) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
    rw [hrest]
    by_cases hω : ω j₀ <;> simp [hω]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin N) (b : Bool) ↦
      if j = j₀ then (if b then q else 0) else (if b then q else 1 - q)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
  have hrest2 :
      ∏ j ∈ Finset.univ.erase j₀,
        ((if j = j₀ then q else q) + if j = j₀ then 0 else 1 - q) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [hrest2, mul_one]

private lemma sum_bernWeight_card_true {N : ℕ} (q : ℝ) :
    ∑ ω : Fin N → Bool,
      bernWeight q ω * ((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ) =
    (N : ℝ) * q := by
  have hcard : ∀ ω : Fin N → Bool,
      ((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ) =
        ∑ j : Fin N, if ω j then (1 : ℝ) else 0 := by
    intro ω
    simp [Finset.sum_boole]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_bernWeight_mul_indicator]
  simp

private lemma sum_bernWeight_all_false {N : ℕ} (q : ℝ) (J : Finset (Fin N)) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool ↦ ∀ j ∈ J, ω j = false),
      bernWeight q ω =
    (1 - q) ^ J.card := by
  have hsum :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool ↦ ∀ j ∈ J, ω j = false), bernWeight q ω =
      ∑ ω : Fin N → Bool,
        ∏ j : Fin N, if j ∈ J then (if ω j then (0 : ℝ) else 1 - q)
          else (if ω j then q else 1 - q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with hω
    · dsimp only [bernWeight]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ J
      · simp [hj, hω j hj]
      · simp [hj]
    · push Not at hω
      rcases hω with ⟨j₀, hj₀J, hj₀_ne⟩
      have hj₀_true : ω j₀ = true := by revert hj₀_ne; cases ω j₀ <;> simp
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [hj₀J, hj₀_true]
  rw [hsum, ← Fintype.prod_sum (fun (j : Fin N) (b : Bool) ↦
    if j ∈ J then (if b then (0 : ℝ) else 1 - q) else (if b then q else 1 - q))]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  have hfactor : ∀ j : Fin N,
      (if j ∈ J then (0 : ℝ) else q) + (if j ∈ J then 1 - q else 1 - q) =
        if j ∈ J then 1 - q else 1 := by
    intro j
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun j _ ↦ hfactor j,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp

/-! ### Finite right-open interval unions and boundary grid -/

private lemma exists_boundary_of_not_mem_biUnion_Ico {ι : Type*} (S : Finset ι)
    (p q : ι → ℝ) (h1 : (1 : ℝ) ∈ ⋃ i ∈ S, Set.Ico (p i) (q i))
    (hnot : ∃ b ∈ Set.Icc (1 : ℝ) 2, b ∉ ⋃ i ∈ S, Set.Ico (p i) (q i)) :
    ∃ b ∈ Set.Icc (1 : ℝ) 2,
      b ∉ (⋃ i ∈ S, Set.Ico (p i) (q i)) ∧ ∃ i ∈ S, b = q i := by
  let U : Set ℝ := ⋃ i ∈ S, Set.Ico (p i) (q i)
  let E : Set ℝ := Set.Icc (1 : ℝ) 2 \ U
  have hE_ne : E.Nonempty := by
    rcases hnot with ⟨b, hb12, hbU⟩
    exact ⟨b, hb12, hbU⟩
  have hE_bdd : BddBelow E := ⟨1, fun _ hx ↦ hx.1.1⟩
  let b_star : ℝ := sInf E
  have hb_ge1 : 1 ≤ b_star := le_csInf hE_ne fun _ hx ↦ hx.1.1
  have hb_le2 : b_star ≤ 2 := by
    rcases hE_ne with ⟨b, hb⟩
    exact (csInf_le hE_bdd hb).trans hb.1.2
  have hb_not_U : b_star ∉ U := by
    intro hbU
    rcases Set.mem_iUnion₂.mp hbU with ⟨i, hiS, hbp, hbq⟩
    by_cases hb2 : b_star = 2
    · rcases hnot with ⟨b, hb12, hbU'⟩
      have hb_le : b ≤ 2 := hb12.2
      have hb_ge : 2 ≤ b := hb2 ▸ csInf_le hE_bdd ⟨hb12, hbU'⟩
      have hb_eq2 : b = 2 := le_antisymm hb_le hb_ge
      rw [hb2] at hbU
      rw [hb_eq2] at hbU'
      exact hbU' hbU
    · have hb_lt2 : b_star < 2 := lt_of_le_of_ne hb_le2 hb2
      let b' : ℝ := min ((b_star + q i) / 2) ((b_star + 2) / 2)
      have hb_lt_b' : b_star < b' := lt_min (by linarith) (by linarith)
      have hb'_lt_qi : b' < q i := (min_le_left _ _).trans_lt (by linarith)
      have hsub : ∀ x ∈ E, b' ≤ x := by
        intro x hx
        by_contra hlt
        push Not at hlt
        have hxU : x ∈ U :=
          Set.mem_iUnion₂.mpr
            ⟨i, hiS, hbp.trans (csInf_le hE_bdd hx), lt_trans hlt hb'_lt_qi⟩
        exact hx.2 hxU
      have : b' ≤ b_star := le_csInf hE_ne hsub
      linarith
  have hb_gt1 : 1 < b_star := by
    refine lt_of_le_of_ne hb_ge1 ?_
    rintro h1eq
    exact hb_not_U (h1eq ▸ h1)
  have hfreq : ∀ n : ℕ, ∃ i ∈ S, ∃ x ∈ Set.Icc (1 : ℝ) 2,
      b_star - 1 / ((n : ℝ) + 1) < x ∧ x < b_star ∧ x ∈ Set.Ico (p i) (q i) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    let x : ℝ := max 1 (b_star - 1 / (2 * ((n : ℝ) + 1)))
    have hx_gt : b_star - 1 / ((n : ℝ) + 1) < x := by
      have hhalf : b_star - 1 / ((n : ℝ) + 1) < b_star - 1 / (2 * ((n : ℝ) + 1)) := by
        have : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      exact hhalf.trans_le (le_max_right _ _)
    have hx_lt : x < b_star := by
      have hsub_lt : b_star - 1 / (2 * ((n : ℝ) + 1)) < b_star :=
        sub_lt_self b_star (by positivity)
      exact max_lt hb_gt1 hsub_lt
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hx_le2 : x ≤ 2 := hx_lt.le.trans hb_le2
    have hx_not_E : x ∉ E := fun hxE ↦ not_lt_of_ge (csInf_le hE_bdd hxE) hx_lt
    have hxU : x ∈ U := by
      by_contra hxU'
      exact hx_not_E ⟨⟨hx_ge1, hx_le2⟩, hxU'⟩
    rcases Set.mem_iUnion₂.mp hxU with ⟨i, hiS, hxp, hxq⟩
    exact ⟨i, hiS, x, ⟨hx_ge1, hx_le2⟩, hx_gt, hx_lt, hxp, hxq⟩
  have hex_i : ∃ i ∈ S, ∀ N : ℕ, ∃ n ≥ N, ∃ x : ℝ,
      b_star - 1 / ((n : ℝ) + 1) < x ∧ x < b_star ∧ x ∈ Set.Ico (p i) (q i) := by
    by_contra hall
    push Not at hall
    choose N_of hN_of using hall
    let M : ℕ := S.attach.sup fun r ↦ N_of r.1 r.2
    obtain ⟨i, hiS, x, _, hgt, hlt, hxmem⟩ := hfreq M
    exact hN_of i hiS M (Finset.le_sup (f := fun r : {x // x ∈ S} ↦ N_of r.1 r.2)
      (Finset.mem_attach S ⟨i, hiS⟩)) x hgt hlt hxmem
  rcases hex_i with ⟨i, hiS, hseq⟩
  refine ⟨b_star, ⟨hb_ge1, hb_le2⟩, hb_not_U, i, hiS, ?_⟩
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    let K : ℕ := Nat.ceil (1 / (b_star - q i)) + 1
    obtain ⟨n, hnK, x, hgt_x, _, _, hxq⟩ := hseq K
    have h1 : 1 / ((n : ℝ) + 1) < b_star - q i := by
      have hpos_inv : 0 < 1 / (b_star - q i) := one_div_pos.mpr (sub_pos.mpr hgt)
      have hle : 1 / (b_star - q i) < (n : ℝ) + 1 := by
        have h1' : (Nat.ceil (1 / (b_star - q i)) : ℝ) + 1 ≤ n := by exact_mod_cast hnK
        linarith [Nat.le_ceil (1 / (b_star - q i))]
      calc
        1 / ((n : ℝ) + 1) < 1 / (1 / (b_star - q i)) :=
          one_div_lt_one_div_of_lt hpos_inv hle
        _ = b_star - q i := one_div_one_div _
    linarith [hxq]
  · by_contra hlt
    push Not at hlt
    obtain ⟨_, _, x, _, hlt_b, hxp, _⟩ := hseq 0
    exact hb_not_U (Set.mem_iUnion₂.mpr ⟨i, hiS, hxp.trans hlt_b.le, hlt⟩)

/-! ### Probabilistic rectangle cover for a translated relatively separated tuple -/

private noncomputable def randSet (m : ℤ) (τ : ℝ) {N : ℕ} (ω : Fin N → Bool) : Set ℝ :=
  ⋃ (j : Fin N) (_ : ω j = true),
    Set.Ico (((m + (j.1 : ℤ)) : ℝ) * τ) (((m + (j.1 : ℤ) + 1) : ℝ) * τ)

private lemma mem_lineBush_range_iff {n : ℕ} (y : Fin n → ℝ) (G : Set ℝ) (a b : ℝ) :
    (a, b) ∈ lineBush (Set.range y) G ↔ ∃ i : Fin n, a + b * y i ∈ G := by
  rw [mem_lineBush_iff]
  simp only [Set.Nonempty, Set.mem_inter_iff, Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hz⟩ ↦ ⟨i, hz⟩,
    fun ⟨i, hz⟩ ↦ ⟨a + b * y i, ⟨y i, ⟨i, rfl⟩, rfl⟩, hz⟩⟩

/-- Probabilistic covering lemma for Theorem 15: given a strictly decreasing `n`-tuple (`n ≥ 3`)
with `y_{n-1} = 0`, minimal adjacent gap `τ`, relative separation `δ = τ / y_0`, and parameters
`1 ≤ B - A`, `0 < ε < 1` satisfying the Bernoulli-decay bound, there exists an open set `H ⊆ ℝ`
with `volume H < ENNReal.ofReal (2 * ε)` whose line-bush covers `[A, B] × [1, 2]`. -/
theorem exists_open_lineBush_cover_rect_of_tuple {n : ℕ} (hn : 3 ≤ n) {y : Fin n → ℝ}
    (hy_anti : StrictAnti y) (hy_last : y ⟨n - 1, by omega⟩ = 0)
    {A B ε : ℝ} (hBA : 1 ≤ B - A) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlarge :
      let τ : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin (n - 1) ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
      let y₀ : ℝ := y ⟨0, by omega⟩
      let δ : ℝ := τ / y₀
      let D : ℝ := B - A + 2 * y₀ + 3 * τ
      let q : ℝ := ε / (3 * D)
      (B - A) * (4 * (n : ℝ) / δ) * (1 - q) ^ n ≤ ε / 3) :
    ∃ H : Set ℝ, IsOpen H ∧ volume H < ENNReal.ofReal (2 * ε) ∧
      Set.Icc A B ×ˢ Set.Icc (1 : ℝ) 2 ⊆ lineBush (Set.range y) H := by
  classical
  have hAB : A < B := by linarith
  let τ : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i : Fin (n - 1) ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
  have hτ_pos : 0 < τ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin (n - 1) ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
    change 0 < Finset.univ.inf' _ _
    rw [hi₀]
    exact sub_pos.mpr (hy_anti (Fin.mk_lt_mk.mpr (by omega)))
  have hτ_le : ∀ i : Fin (n - 1), τ ≤ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ := fun i ↦
    Finset.inf'_le _ (Finset.mem_univ i)
  let y₀ : ℝ := y ⟨0, by omega⟩
  have hy_nonneg : ∀ i : Fin n, 0 ≤ y i := by
    intro i
    by_cases hi : i.1 = n - 1
    · have : i = ⟨n - 1, by omega⟩ := Fin.ext hi
      rw [this, hy_last]
    · have hlt : i < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
      rw [← hy_last]
      exact (hy_anti hlt).le
  have hy₀_pos : 0 < y₀ := by
    rw [← hy_last]
    exact hy_anti (Fin.mk_lt_mk.mpr (by omega))
  have hτ_le_y₀ : τ ≤ y₀ := by
    have h0 := hτ_le ⟨0, by omega⟩
    have h1 := hy_nonneg ⟨1, by omega⟩
    dsimp only [y₀]
    linarith
  let δ : ℝ := τ / y₀
  have hδ_pos : 0 < δ := div_pos hτ_pos hy₀_pos
  let D : ℝ := B - A + 2 * y₀ + 3 * τ
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  let q : ℝ := ε / (3 * D)
  have hq_pos : 0 < q := by positivity
  have hq_lt_half : q < 1 / 2 := by
    dsimp only [q]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hD_gt : (1 : ℝ) < 3 * D := by dsimp only [D]; linarith
    linarith
  have hq_lt1 : q < 1 := by linarith
  let m : ℤ := Int.floor (A / τ)
  let M : ℤ := Int.ceil ((B + 2 * y₀) / τ) + 1
  have hmτ_le : (m : ℝ) * τ ≤ A := (le_div_iff₀ hτ_pos).mp (Int.floor_le (A / τ))
  have hA_lt_mτ : A - τ < (m : ℝ) * τ := by
    have h1 : (A - τ) / τ < (m : ℝ) := by
      rw [sub_div, div_self hτ_pos.ne']
      linarith [Int.lt_floor_add_one (A / τ)]
    exact (div_lt_iff₀ hτ_pos).mp h1
  have hB_lt_Mτ : B + 2 * y₀ < (M : ℝ) * τ := by
    have h1 : (B + 2 * y₀) / τ < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Int.le_ceil ((B + 2 * y₀) / τ)]
    exact (div_lt_iff₀ hτ_pos).mp h1
  have hMτ_le : (M : ℝ) * τ ≤ B + 2 * y₀ + 2 * τ := by
    have h1 : (M : ℝ) - 2 < (B + 2 * y₀) / τ := by
      dsimp only [M]; push_cast; linarith [Int.ceil_lt_add_one ((B + 2 * y₀) / τ)]
    have h2 := (lt_div_iff₀ hτ_pos).mp h1
    linarith [show ((M : ℝ) - 2) * τ = (M : ℝ) * τ - 2 * τ by ring]
  have hm_lt_M : m < M := by
    have hmul : (m : ℝ) * τ < (M : ℝ) * τ := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right hmul hτ_pos.le
  let N : ℕ := (M - m).toNat
  have hN_cast : (N : ℤ) = M - m := Int.toNat_of_nonneg (by omega)
  have hN_pos : 0 < N := by omega
  have hNτ_le_D : (N : ℝ) * τ ≤ D := by
    have hN_real : (N : ℝ) = (M : ℝ) - (m : ℝ) := by exact_mod_cast hN_cast
    rw [hN_real, sub_mul]
    dsimp only [D]
    linarith
  have hprob_point : ∀ (a b : ℝ), a ∈ Set.Icc A B → b ∈ Set.Icc (1 : ℝ) 2 →
      ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin N → Bool ↦ (a, b) ∉ lineBush (Set.range y) (randSet m τ ω)),
        bernWeight q ω =
      (1 - q) ^ n := by
    intro a b ha hb
    let idx : Fin n → Fin N := fun i ↦
      ⟨(Int.floor ((a + b * y i) / τ) - m).toNat, by
        have hlo : A ≤ a + b * y i := by
          have : 0 ≤ b * y i := mul_nonneg (by linarith [hb.1]) (hy_nonneg i)
          linarith [ha.1]
        have hhi : a + b * y i ≤ B + 2 * y₀ := by
          have hyi_le : y i ≤ y₀ := by
            by_cases hi0 : i.1 = 0
            · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]
            · exact (hy_anti (Fin.mk_lt_mk.mpr (by omega))).le
          have : b * y i ≤ 2 * y₀ :=
            mul_le_mul hb.2 hyi_le (hy_nonneg i) (by norm_num)
          linarith [ha.2]
        have hfl_ge : m ≤ Int.floor ((a + b * y i) / τ) :=
          Int.le_floor.mpr ((le_div_iff₀ hτ_pos).mpr (hmτ_le.trans hlo))
        have hfl_lt : Int.floor ((a + b * y i) / τ) < M := by
          have h1 : ((Int.floor ((a + b * y i) / τ) : ℤ) : ℝ) ≤ (a + b * y i) / τ :=
            Int.floor_le _
          have h2 : ((Int.floor ((a + b * y i) / τ) : ℤ) : ℝ) * τ ≤ a + b * y i :=
            (le_div_iff₀ hτ_pos).mp h1
          have h3 : ((Int.floor ((a + b * y i) / τ) : ℤ) : ℝ) * τ < (M : ℝ) * τ := by
            linarith
          exact_mod_cast lt_of_mul_lt_mul_right h3 hτ_pos.le
        omega⟩
    have hidx_inj : Function.Injective idx := by
      have h_of_lt : ∀ {i₁ i₂ : Fin n}, i₁ < i₂ → idx i₁ = idx i₂ → False := by
        intro i₁ i₂ hlt heq
        have hlt_val : i₁.1 < i₂.1 := hlt
        have hgap : τ ≤ (a + b * y i₁) - (a + b * y i₂) := by
          have hy_gap : τ ≤ y i₁ - y i₂ := by
            have hstep : y i₂ ≤ y ⟨i₁.1 + 1, by omega⟩ := by
              by_cases hsucc : i₁.1 + 1 = i₂.1
              · have : (⟨i₁.1 + 1, by omega⟩ : Fin n) = i₂ := Fin.ext hsucc; rw [this]
              · have hlt2 : i₁.1 + 1 < i₂.1 := by omega
                exact (hy_anti (show (⟨i₁.1 + 1, by omega⟩ : Fin n) < i₂ from
                  Fin.mk_lt_mk.mpr hlt2)).le
            have h1 := hτ_le ⟨i₁.1, by omega⟩
            change τ ≤ y i₁ - y ⟨i₁.1 + 1, by omega⟩ at h1
            linarith
          calc
            τ = 1 * τ := (one_mul τ).symm
            _ ≤ b * (y i₁ - y i₂) := mul_le_mul hb.1 hy_gap hτ_pos.le (by linarith [hb.1])
            _ = (a + b * y i₁) - (a + b * y i₂) := by ring
        have hfl_eq : Int.floor ((a + b * y i₁) / τ) = Int.floor ((a + b * y i₂) / τ) := by
          have hval := congrArg Fin.val heq
          dsimp only [idx] at hval
          have hb0 : 0 ≤ b := by linarith [hb.1]
          have hlo1 : m ≤ Int.floor ((a + b * y i₁) / τ) :=
            Int.le_floor.mpr ((le_div_iff₀ hτ_pos).mpr
              (hmτ_le.trans (by linarith [ha.1, mul_nonneg hb0 (hy_nonneg i₁)])))
          have hlo2 : m ≤ Int.floor ((a + b * y i₂) / τ) :=
            Int.le_floor.mpr ((le_div_iff₀ hτ_pos).mpr
              (hmτ_le.trans (by linarith [ha.1, mul_nonneg hb0 (hy_nonneg i₂)])))
          have h1 : ((Int.floor ((a + b * y i₁) / τ) - m).toNat : ℤ) =
              Int.floor ((a + b * y i₁) / τ) - m := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hlo1)
          have h2 : ((Int.floor ((a + b * y i₂) / τ) - m).toNat : ℤ) =
              Int.floor ((a + b * y i₂) / τ) - m := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hlo2)
          omega
        have h1 := Int.floor_le ((a + b * y i₂) / τ)
        have h2 := Int.lt_floor_add_one ((a + b * y i₁) / τ)
        rw [hfl_eq] at h2
        have hdiff_div : ((a + b * y i₁) - (a + b * y i₂)) / τ < 1 := by
          rw [sub_div]; linarith
        have := (div_lt_one hτ_pos).mp hdiff_div
        linarith
      intro i₁ i₂ heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact False.elim (h_of_lt hlt heq)
      · rfl
      · exact False.elim (h_of_lt hgt heq.symm)
    have hmem_iff : ∀ ω : Fin N → Bool,
        ((a, b) ∉ lineBush (Set.range y) (randSet m τ ω)) ↔
          ∀ j ∈ Finset.univ.image idx, ω j = false := by
      intro ω
      rw [mem_lineBush_range_iff, not_exists]
      constructor
      · intro hnot j hj
        rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        apply hnot i
        dsimp only [randSet]
        have hb0 : 0 ≤ b := by linarith [hb.1]
        have hlo : m ≤ Int.floor ((a + b * y i) / τ) :=
          Int.le_floor.mpr ((le_div_iff₀ hτ_pos).mpr
            (hmτ_le.trans (by linarith [ha.1, mul_nonneg hb0 (hy_nonneg i)])))
        refine Set.mem_iUnion₂.mpr ⟨idx i, htrue, ?_, ?_⟩
        · have hfl_le := (le_div_iff₀ hτ_pos).mp (Int.floor_le ((a + b * y i) / τ))
          have hcast : (m : ℝ) + (((idx i).1 : ℕ) : ℝ) =
              ((Int.floor ((a + b * y i) / τ) : ℤ) : ℝ) := by
            dsimp only [idx]
            exact_mod_cast (show m + (Int.floor ((a + b * y i) / τ) - m).toNat =
              Int.floor ((a + b * y i) / τ) by omega)
          push_cast
          rw [hcast]
          exact hfl_le
        · have hlt_fl := (div_lt_iff₀ hτ_pos).mp (Int.lt_floor_add_one ((a + b * y i) / τ))
          have hcast : (m : ℝ) + (((idx i).1 : ℕ) : ℝ) + 1 =
              ((Int.floor ((a + b * y i) / τ) : ℤ) : ℝ) + 1 := by
            dsimp only [idx]
            exact_mod_cast (show m + (Int.floor ((a + b * y i) / τ) - m).toNat + 1 =
              Int.floor ((a + b * y i) / τ) + 1 by omega)
          push_cast
          rw [hcast]
          linarith
      · intro hfalse i hmem
        dsimp only [randSet] at hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨j, hj_true, hge, hlt⟩
        push_cast at hge hlt
        have hfl_eq : Int.floor ((a + b * y i) / τ) = m + (j.1 : ℤ) := by
          apply Int.floor_eq_iff.mpr
          push_cast
          exact ⟨(le_div_iff₀ hτ_pos).mpr hge, (div_lt_iff₀ hτ_pos).mpr hlt⟩
        have hj_eq : j = idx i := by
          ext
          dsimp only [idx]
          omega
        subst hj_eq
        have := hfalse (idx i) (Finset.mem_image_of_mem idx (Finset.mem_univ i))
        rw [hj_true] at this
        contradiction
    have hfilter_eq :
        Finset.univ.filter
          (fun ω : Fin N → Bool ↦ (a, b) ∉ lineBush (Set.range y) (randSet m τ ω)) =
        Finset.univ.filter
          (fun ω : Fin N → Bool ↦ ∀ j ∈ Finset.univ.image idx, ω j = false) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem_iff ω
    rw [hfilter_eq, sum_bernWeight_all_false, Finset.card_image_of_injective _ hidx_inj,
      Finset.card_fin]
  -- Boundary grid `S a` on `[1, 2]`
  let S : ℝ → Finset ℝ := fun a ↦
    {1} ∪ (Finset.univ.biUnion fun i : Fin (n - 1) ↦
      (Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
        (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).image fun j : ℤ ↦
          ((j : ℝ) * τ - a) / y ⟨i.1, by omega⟩)
  have hS_card : ∀ a : ℝ, ((S a).card : ℝ) ≤ 4 * (n : ℝ) / δ := by
    intro a
    dsimp only [S]
    have hle1 : ((({1} ∪ (Finset.univ.biUnion fun i : Fin (n - 1) ↦
        (Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
          (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).image fun j : ℤ ↦
            ((j : ℝ) * τ - a) / y ⟨i.1, by omega⟩)).card : ℕ) : ℝ) ≤
        1 + ∑ i : Fin (n - 1),
          ((Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
            (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).card : ℝ) := by
      have hc1 : ({1} ∪ (Finset.univ.biUnion fun i : Fin (n - 1) ↦
          (Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
            (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).image fun j : ℤ ↦
              ((j : ℝ) * τ - a) / y ⟨i.1, by omega⟩)).card ≤
          1 + ∑ i : Fin (n - 1),
            (Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
              (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).card := by
        calc
          _ ≤ ({1} : Finset ℝ).card + (Finset.univ.biUnion fun i : Fin (n - 1) ↦
              (Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
                (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).image fun j : ℤ ↦
                  ((j : ℝ) * τ - a) / y ⟨i.1, by omega⟩).card := Finset.card_union_le _ _
          _ ≤ 1 + ∑ i : Fin (n - 1),
              ((Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
                (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).image fun j : ℤ ↦
                  ((j : ℝ) * τ - a) / y ⟨i.1, by omega⟩).card := by
                rw [Finset.card_singleton]
                exact Nat.add_le_add_left Finset.card_biUnion_le 1
          _ ≤ 1 + ∑ i : Fin (n - 1),
              (Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
                (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).card := by
                gcongr with i
                exact Finset.card_image_le
      exact_mod_cast hc1
    have hterm : ∀ i : Fin (n - 1),
        ((Finset.Icc (Int.floor ((a + y ⟨i.1, by omega⟩) / τ))
          (Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ))).card : ℝ) ≤ 4 / δ := by
      intro i
      rw [Int.card_Icc]
      set lo : ℤ := Int.floor ((a + y ⟨i.1, by omega⟩) / τ)
      set hi : ℤ := Int.ceil ((a + 2 * y ⟨i.1, by omega⟩) / τ)
      have hcast : ((hi + 1 - lo).toNat : ℝ) ≤ max 0 ((hi : ℝ) + 1 - (lo : ℝ)) := by
        by_cases hle : hi + 1 - lo ≤ 0
        · rw [Int.toNat_of_nonpos hle, Nat.cast_zero]
          exact le_max_left 0 _
        · push Not at hle
          have h1 : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hle.le
          have h2 : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast h1
          rw [h2]
          exact le_max_right 0 _
      have hyi_le : y ⟨i.1, by omega⟩ ≤ y₀ := by
        by_cases hi0 : i.1 = 0
        · have : (⟨i.1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]
        · exact (hy_anti (Fin.mk_lt_mk.mpr (by omega))).le
      have hdiff : (hi : ℝ) + 1 - (lo : ℝ) ≤ 4 / δ := by
        have hhi_lt : (hi : ℝ) < (a + 2 * y ⟨i.1, by omega⟩) / τ + 1 :=
          Int.ceil_lt_add_one _
        have hlo_gt : (a + y ⟨i.1, by omega⟩) / τ - 1 < (lo : ℝ) :=
          Int.sub_one_lt_floor _
        have hsub : (hi : ℝ) + 1 - (lo : ℝ) < y ⟨i.1, by omega⟩ / τ + 3 := by
          have : (a + 2 * y ⟨i.1, by omega⟩) / τ - (a + y ⟨i.1, by omega⟩) / τ =
              y ⟨i.1, by omega⟩ / τ := by ring
          linarith
        have h1_le_inv : 1 ≤ 1 / δ := by
          rw [one_le_div hδ_pos]
          dsimp only [δ]
          exact (div_le_one hy₀_pos).mpr hτ_le_y₀
        have hyτ : y ⟨i.1, by omega⟩ / τ ≤ 1 / δ := by
          have : y ⟨i.1, by omega⟩ / τ ≤ y₀ / τ := div_le_div_of_nonneg_right hyi_le hτ_pos.le
          have hinv : y₀ / τ = 1 / δ := by dsimp only [δ]; rw [one_div_div]
          linarith
        have h4 : 1 / δ + 3 ≤ 4 / δ := by
          have : 4 / δ = 1 / δ + 3 * (1 / δ) := by ring
          linarith
        linarith
      exact hcast.trans (max_le (by positivity) hdiff)
    calc
      _ ≤ 1 + ∑ _i : Fin (n - 1), (4 / δ) := hle1.trans (by gcongr with i; exact hterm i)
      _ = 1 + ((n - 1 : ℕ) : ℝ) * (4 / δ) := by simp
      _ ≤ 4 * (n : ℝ) / δ := by
          have h1_le : 1 ≤ 4 / δ := by
            have h1_le_inv : 1 ≤ 1 / δ := by
              rw [one_le_div hδ_pos]
              dsimp only [δ]
              exact (div_le_one hy₀_pos).mpr hτ_le_y₀
            have : 4 / δ = 4 * (1 / δ) := by ring
            linarith
          have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hn1_cast]
          have : 4 * (n : ℝ) / δ = (n : ℝ) * (4 / δ) := by ring
          linarith
  have hgrid_suff : ∀ (ω : Fin N → Bool) (a : ℝ),
      (∃ b ∈ Set.Icc (1 : ℝ) 2, (a, b) ∉ lineBush (Set.range y) (randSet m τ ω)) →
      ∃ b ∈ S a, b ∈ Set.Icc (1 : ℝ) 2 ∧
        (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) := by
    intro ω a hex
    by_cases h1 : (a, (1 : ℝ)) ∉ lineBush (Set.range y) (randSet m τ ω)
    · exact ⟨1, Finset.mem_union_left _ (Finset.mem_singleton_self 1), ⟨le_rfl, by norm_num⟩, h1⟩
    · push Not at h1
      let idxSet : Finset (Fin (n - 1) × Fin N) :=
        Finset.univ.filter fun p ↦ ω p.2 = true
      let p_fn : Fin (n - 1) × Fin N → ℝ := fun p ↦
        (((m + (p.2.1 : ℤ)) : ℝ) * τ - a) / y ⟨p.1.1, by omega⟩
      let q_fn : Fin (n - 1) × Fin N → ℝ := fun p ↦
        (((m + (p.2.1 : ℤ) + 1) : ℝ) * τ - a) / y ⟨p.1.1, by omega⟩
      have hy_pos_lt : ∀ i : Fin (n - 1), 0 < y ⟨i.1, by omega⟩ := by
        intro i
        rw [← hy_last]
        exact hy_anti (Fin.mk_lt_mk.mpr (by omega))
      by_cases ha_in : a ∈ randSet m τ ω
      · exfalso
        rcases hex with ⟨b, _, hb_not⟩
        apply hb_not
        rw [mem_lineBush_range_iff]
        refine ⟨⟨n - 1, by omega⟩, ?_⟩
        rw [hy_last, mul_zero, add_zero]
        exact ha_in
      · have h_iff_union : ∀ b : ℝ,
            ((a, b) ∈ lineBush (Set.range y) (randSet m τ ω)) ↔
              b ∈ ⋃ p ∈ idxSet, Set.Ico (p_fn p) (q_fn p) := by
          intro b
          rw [mem_lineBush_range_iff, Set.mem_iUnion₂]
          constructor
          · rintro ⟨i, hmem⟩
            by_cases hi_last : i.1 = n - 1
            · exfalso
              have : i = ⟨n - 1, by omega⟩ := Fin.ext hi_last
              rw [this, hy_last, mul_zero, add_zero] at hmem
              exact ha_in hmem
            · dsimp only [randSet] at hmem
              rcases Set.mem_iUnion₂.mp hmem with ⟨j, hj_true, hge, hlt⟩
              let i' : Fin (n - 1) := ⟨i.1, by omega⟩
              refine ⟨(i', j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_true⟩, ?_, ?_⟩
              · dsimp only [p_fn, i']
                exact (div_le_iff₀ (hy_pos_lt i')).mpr (by linarith)
              · dsimp only [q_fn, i']
                exact (lt_div_iff₀ (hy_pos_lt i')).mpr (by linarith)
          · rintro ⟨⟨i', j⟩, hp_mem, hge, hlt⟩
            rw [Finset.mem_filter] at hp_mem
            refine ⟨⟨i'.1, by omega⟩, Set.mem_iUnion₂.mpr ⟨j, hp_mem.2, ?_, ?_⟩⟩
            · dsimp only [p_fn] at hge
              linarith [(div_le_iff₀ (hy_pos_lt i')).mp hge]
            · dsimp only [q_fn] at hlt
              linarith [(lt_div_iff₀ (hy_pos_lt i')).mp hlt]
        have h1_u : (1 : ℝ) ∈ ⋃ p ∈ idxSet, Set.Ico (p_fn p) (q_fn p) :=
          (h_iff_union 1).mp h1
        have hnot_u : ∃ b ∈ Set.Icc (1 : ℝ) 2,
            b ∉ ⋃ p ∈ idxSet, Set.Ico (p_fn p) (q_fn p) := by
          rcases hex with ⟨b, hb12, hb_not⟩
          exact ⟨b, hb12, fun hbu ↦ hb_not ((h_iff_union b).mpr hbu)⟩
        obtain ⟨b_star, hb12, hb_not_u, ⟨i', j⟩, hp_mem, hb_eq⟩ :=
          exists_boundary_of_not_mem_biUnion_Ico idxSet p_fn q_fn h1_u hnot_u
        let k : ℤ := m + (j.1 : ℤ) + 1
        have hk_eq : a + b_star * y ⟨i'.1, by omega⟩ = (k : ℝ) * τ := by
          rw [hb_eq]
          dsimp only [q_fn, k]
          push_cast
          rw [div_mul_cancel₀ _ (hy_pos_lt i').ne']
          ring
        have hk_mem : k ∈ Finset.Icc (Int.floor ((a + y ⟨i'.1, by omega⟩) / τ))
            (Int.ceil ((a + 2 * y ⟨i'.1, by omega⟩) / τ)) := by
          rw [Finset.mem_Icc]
          refine ⟨?_, ?_⟩
          · apply Int.floor_le_iff.mpr
            rw [div_lt_iff₀ hτ_pos]
            have h1 : 1 * y ⟨i'.1, by omega⟩ ≤ b_star * y ⟨i'.1, by omega⟩ :=
              mul_le_mul_of_nonneg_right hb12.1 (hy_pos_lt i').le
            have h2 : ((k : ℝ) + 1) * τ = (k : ℝ) * τ + τ := by ring
            linarith
          · apply Int.le_ceil_iff.mpr
            have hlt_k : (k : ℝ) - 1 < (a + 2 * y ⟨i'.1, by omega⟩) / τ := by
              rw [lt_div_iff₀ hτ_pos]
              have hmul : b_star * y ⟨i'.1, by omega⟩ ≤ 2 * y ⟨i'.1, by omega⟩ :=
                mul_le_mul_of_nonneg_right hb12.2 (hy_pos_lt i').le
              linarith
            exact hlt_k
        refine ⟨b_star, Finset.mem_union_right _ ?_, hb12,
          fun hmem ↦ hb_not_u ((h_iff_union b_star).mp hmem)⟩
        rw [Finset.mem_biUnion]
        refine ⟨i', Finset.mem_univ _, Finset.mem_image.mpr ⟨k, hk_mem, ?_⟩⟩
        rw [← hk_eq, add_sub_cancel_left]
        exact mul_div_cancel_right₀ b_star (hy_pos_lt i').ne'
  -- Expected measure + expected exceptional set length ≤ 2ε / 3 < ε
  let excSet : (Fin N → Bool) → Set ℝ := fun ω ↦
    {a ∈ Set.Icc A B | ∃ b ∈ Set.Icc (1 : ℝ) 2,
      (a, b) ∉ lineBush (Set.range y) (randSet m τ ω)}
  have hrand_meas : ∀ ω : Fin N → Bool, MeasurableSet (randSet m τ ω) := by
    intro ω
    dsimp only [randSet]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  have hline_meas : ∀ ω : Fin N → Bool,
      MeasurableSet (lineBush (Set.range y) (randSet m τ ω)) := by
    intro ω
    have heq : lineBush (Set.range y) (randSet m τ ω) =
        ⋃ i : Fin n, {p : ℝ × ℝ | p.1 + p.2 * y i ∈ randSet m τ ω} := by
      ext ⟨a, b⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_lineBush_range_iff]
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ ?_
    exact (hrand_meas ω).preimage (by fun_prop)
  have hexc_meas : ∀ ω : Fin N → Bool, MeasurableSet (excSet ω) := by
    intro ω
    let K_lo : Fin (n - 1) → ℤ := fun i ↦ Int.floor ((A + y ⟨i.1, by omega⟩) / τ)
    let K_hi : Fin (n - 1) → ℤ := fun i ↦ Int.ceil ((B + 2 * y ⟨i.1, by omega⟩) / τ)
    have heq : excSet ω =
        Set.Icc A B ∩
          (({a : ℝ | (a, (1 : ℝ)) ∉ lineBush (Set.range y) (randSet m τ ω)}) ∪
            ⋃ (i : Fin (n - 1)) (k ∈ Finset.Icc (K_lo i) (K_hi i)),
              {a : ℝ |
                let b := ((k : ℝ) * τ - a) / y ⟨i.1, by omega⟩
                b ∈ Set.Icc (1 : ℝ) 2 ∧
                  (a, b) ∉ lineBush (Set.range y) (randSet m τ ω)}) := by
      ext a
      simp only [excSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion,
        exists_prop]
      refine ⟨fun ⟨haAB, hex⟩ ↦ ⟨haAB, ?_⟩, fun ⟨haAB, hor⟩ ↦ ⟨haAB, ?_⟩⟩
      · obtain ⟨b, hbS, hb12, hb_not⟩ := hgrid_suff ω a hex
        dsimp only [S] at hbS
        rcases Finset.mem_union.mp hbS with hb1 | hb_bi
        · rw [Finset.mem_singleton] at hb1
          subst hb1
          exact Or.inl hb_not
        · rw [Finset.mem_biUnion] at hb_bi
          rcases hb_bi with ⟨i, _, hk_img⟩
          rw [Finset.mem_image] at hk_img
          rcases hk_img with ⟨k, hk_mem, rfl⟩
          rw [Finset.mem_Icc] at hk_mem
          refine Or.inr ⟨i, k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hb12, hb_not⟩
          · exact (Int.floor_mono
              ((div_le_div_iff_of_pos_right hτ_pos).mpr (by linarith [haAB.1]))).trans hk_mem.1
          · exact hk_mem.2.trans (Int.ceil_mono
              ((div_le_div_iff_of_pos_right hτ_pos).mpr (by linarith [haAB.2])))
      · rcases hor with h1 | ⟨i, k, _, hb12, hb_not⟩
        · exact ⟨1, ⟨le_rfl, by norm_num⟩, h1⟩
        · exact ⟨((k : ℝ) * τ - a) / y ⟨i.1, by omega⟩, hb12, hb_not⟩
    rw [heq]
    refine measurableSet_Icc.inter (MeasurableSet.union ?_ ?_)
    · exact (hline_meas ω).compl.preimage (by fun_prop)
    · refine MeasurableSet.iUnion fun i ↦ Finset.measurableSet_biUnion _ fun k _ ↦ ?_
      have hcont : Continuous (fun a : ℝ ↦ ((k : ℝ) * τ - a) / y ⟨i.1, by omega⟩) := by fun_prop
      have hm1 : MeasurableSet
          {a : ℝ | ((k : ℝ) * τ - a) / y ⟨i.1, by omega⟩ ∈ Set.Icc (1 : ℝ) 2} :=
        measurableSet_Icc.preimage hcont.measurable
      have hm2 : MeasurableSet
          {a : ℝ | (a, ((k : ℝ) * τ - a) / y ⟨i.1, by omega⟩) ∉
            lineBush (Set.range y) (randSet m τ ω)} :=
        (hline_meas ω).compl.preimage (Measurable.prodMk measurable_id hcont.measurable)
      exact hm1.inter hm2
  have hpoint_exp : ∀ a ∈ Set.Icc A B,
      ∑ ω : Fin N → Bool,
        bernWeight q ω * (excSet ω).indicator (fun _ ↦ (1 : ℝ)) a ≤
      (4 * (n : ℝ) / δ) * (1 - q) ^ n := by
    intro a haAB
    have hind_le : ∀ ω : Fin N → Bool,
        (excSet ω).indicator (fun _ ↦ (1 : ℝ)) a ≤
          ∑ b ∈ S a,
            if b ∈ Set.Icc (1 : ℝ) 2 ∧
                (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0 := by
      intro ω
      by_cases ha_exc : a ∈ excSet ω
      · rw [Set.indicator_of_mem ha_exc]
        obtain ⟨b₀, hb₀S, hb₀12, hb₀_not⟩ := hgrid_suff ω a ha_exc.2
        have hpos_sum : (1 : ℝ) ≤ ∑ b ∈ S a,
            if b ∈ Set.Icc (1 : ℝ) 2 ∧
                (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0 := by
          calc
            (1 : ℝ) = if b₀ ∈ Set.Icc (1 : ℝ) 2 ∧
                (a, b₀) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0 := by
              split_ifs with hcond
              · rfl
              · exact False.elim (hcond ⟨hb₀12, hb₀_not⟩)
            _ ≤ ∑ b ∈ S a,
                if b ∈ Set.Icc (1 : ℝ) 2 ∧
                    (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun b ↦
                  if b ∈ Set.Icc (1 : ℝ) 2 ∧
                      (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0)
                (fun b _ ↦ by split_ifs <;> norm_num) hb₀S
        exact hpos_sum
      · rw [Set.indicator_of_notMem ha_exc]
        exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> norm_num
    calc
      ∑ ω : Fin N → Bool, bernWeight q ω * (excSet ω).indicator (fun _ ↦ (1 : ℝ)) a
          ≤ ∑ ω : Fin N → Bool, bernWeight q ω *
              ∑ b ∈ S a,
                if b ∈ Set.Icc (1 : ℝ) 2 ∧
                    (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun ω _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hind_le ω) (bernWeight_nonneg hq_pos.le hq_lt1.le ω)
      _ = ∑ b ∈ S a, ∑ ω : Fin N → Bool,
            bernWeight q ω *
              (if b ∈ Set.Icc (1 : ℝ) 2 ∧
                  (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
      _ ≤ ∑ _b ∈ S a, (1 - q) ^ n := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            by_cases hb12 : b ∈ Set.Icc (1 : ℝ) 2
            · have hrew :
                  ∑ ω : Fin N → Bool,
                    bernWeight q ω *
                      (if b ∈ Set.Icc (1 : ℝ) 2 ∧
                          (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then (1 : ℝ) else 0) =
                  ∑ ω ∈ Finset.univ.filter
                    (fun ω : Fin N → Bool ↦ (a, b) ∉ lineBush (Set.range y) (randSet m τ ω)),
                    bernWeight q ω := by
                simp_rw [hb12, true_and, mul_ite, mul_one, mul_zero]
                rw [← Finset.sum_filter]
              rw [hrew, hprob_point a b haAB hb12]
            · have hzero :
                  ∑ ω : Fin N → Bool,
                    bernWeight q ω *
                      (if b ∈ Set.Icc (1 : ℝ) 2 ∧
                          (a, b) ∉ lineBush (Set.range y) (randSet m τ ω) then
                        (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun ω _ ↦ ?_
                simp [hb12]
              rw [hzero]
              exact pow_nonneg (by linarith) n
      _ = ((S a).card : ℝ) * (1 - q) ^ n := by simp
      _ ≤ (4 * (n : ℝ) / δ) * (1 - q) ^ n :=
            mul_le_mul_of_nonneg_right (hS_card a) (pow_nonneg (by linarith) n)
  have hexp_exc :
      ∑ ω : Fin N → Bool, bernWeight q ω * volume.real (excSet ω) ≤ ε / 3 := by
    have hint_eq : ∀ ω : Fin N → Bool,
        volume.real (excSet ω) =
          ∫ a in Set.Icc A B, (excSet ω).indicator (fun _ ↦ (1 : ℝ)) a := by
      intro ω
      have hcompl : ∀ a ∉ Set.Icc A B, (excSet ω).indicator (fun _ ↦ (1 : ℝ)) a = 0 :=
        fun _ ha ↦ Set.indicator_of_notMem (fun h ↦ ha (Set.mem_ofPred_eq.mp h).1) _
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        MeasureTheory.integral_indicator_const (1 : ℝ) (hexc_meas ω), smul_eq_mul, mul_one]
    have hint_le :
        (∫ a in Set.Icc A B,
          ∑ ω : Fin N → Bool,
            bernWeight q ω * (excSet ω).indicator (fun _ ↦ (1 : ℝ)) a) ≤
        ∫ _a in Set.Icc A B, (4 * (n : ℝ) / δ) * (1 - q) ^ n := by
      refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Icc hpoint_exp
      · refine MeasureTheory.integrable_finsetSum _ fun ω _ ↦ ?_
        exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator
          (hexc_meas ω)).const_mul _
      · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hsum_int :
        (∫ a in Set.Icc A B,
          ∑ ω : Fin N → Bool,
            bernWeight q ω * (excSet ω).indicator (fun _ ↦ (1 : ℝ)) a) =
        ∑ ω : Fin N → Bool, bernWeight q ω * volume.real (excSet ω) := by
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [MeasureTheory.integral_const_mul, hint_eq ω]
      · intro ω _
        exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator
          (hexc_meas ω)).const_mul _
    rw [← hsum_int]
    refine hint_le.trans ?_
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hAB.le, smul_eq_mul,
      ← mul_assoc]
    exact hlarge
  have hexp_len :
      ∑ ω : Fin N → Bool,
        bernWeight q ω *
          (((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ) * τ) ≤ ε / 3 := by
    have h1 :
        ∑ ω : Fin N → Bool,
          bernWeight q ω *
            (((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ) * τ) =
        ((N : ℝ) * τ) * q := by
      have hrew : ∀ ω : Fin N → Bool,
          bernWeight q ω *
            (((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ) * τ) =
          (bernWeight q ω *
            ((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ)) * τ := fun _ ↦ by ring
      simp_rw [hrew, ← Finset.sum_mul, sum_bernWeight_card_true]
      ring
    rw [h1]
    calc
      ((N : ℝ) * τ) * q ≤ D * q := mul_le_mul_of_nonneg_right hNτ_le_D hq_pos.le
      _ = ε / 3 := by dsimp only [q]; field_simp [hD_pos.ne']
  have htot_lt :
      ∑ ω : Fin N → Bool,
        bernWeight q ω *
          (((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ) * τ +
            volume.real (excSet ω)) <
      ∑ ω : Fin N → Bool, bernWeight q ω * ε := by
    have hadd :
        ∑ ω : Fin N → Bool,
          bernWeight q ω *
            (((Finset.univ.filter (fun j : Fin N ↦ ω j = true)).card : ℝ) * τ +
              volume.real (excSet ω)) ≤ 2 * ε / 3 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hrhs : ∑ ω : Fin N → Bool, bernWeight q ω * ε = ε := by
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
    linarith
  obtain ⟨ω₀, _, hω₀_lt⟩ := Finset.exists_lt_of_sum_lt htot_lt
  have hω₀_wpos : 0 < bernWeight q ω₀ := by
    by_contra hle
    have hw0 : bernWeight q ω₀ = 0 :=
      le_antisymm (not_lt.mp hle) (bernWeight_nonneg hq_pos.le hq_lt1.le ω₀)
    rw [hw0, zero_mul, zero_mul] at hω₀_lt
    exact lt_irrefl 0 hω₀_lt
  have hω₀_sum_lt :
      ((Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true)).card : ℝ) * τ +
        volume.real (excSet ω₀) < ε :=
    lt_of_mul_lt_mul_left hω₀_lt hω₀_wpos.le
  have hlen_lt :
      ((Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true)).card : ℝ) * τ < ε := by
    linarith [MeasureTheory.measureReal_nonneg (μ := volume) (s := excSet ω₀)]
  have hexc_lt : volume.real (excSet ω₀) < ε := by
    have hnonneg : 0 ≤ ((Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true)).card : ℝ) * τ :=
      by positivity
    linarith
  -- Thicken `randSet m τ ω₀` slightly to an open set `G_open` of measure `< ε`
  let η : ℝ := (ε - ((Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true)).card : ℝ) * τ) /
    (2 * (N : ℝ) + 2)
  have hη_pos : 0 < η := by positivity
  let G_open : Set ℝ :=
    ⋃ (j : Fin N) (_ : ω₀ j = true),
      Set.Ioo (((m + (j.1 : ℤ)) : ℝ) * τ - η) (((m + (j.1 : ℤ) + 1) : ℝ) * τ + η)
  have hG_open : IsOpen G_open :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hrand_sub_G : randSet m τ ω₀ ⊆ G_open := by
    intro z hz
    dsimp only [randSet] at hz
    rcases Set.mem_iUnion₂.mp hz with ⟨j, hj, hge, hlt⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hj, by linarith, by linarith⟩
  have hG_vol : volume G_open < ENNReal.ofReal ε := by
    dsimp only [G_open]
    have heq_bi :
        (⋃ (j : Fin N) (_ : ω₀ j = true),
          Set.Ioo (((m + (j.1 : ℤ)) : ℝ) * τ - η) (((m + (j.1 : ℤ) + 1) : ℝ) * τ + η)) =
        (⋃ j ∈ Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true),
          Set.Ioo (((m + (j.1 : ℤ)) : ℝ) * τ - η) (((m + (j.1 : ℤ) + 1) : ℝ) * τ + η)) := by
      ext z; simp
    rw [heq_bi]
    have hsub_add :
        volume (⋃ j ∈ Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true),
          Set.Ioo (((m + (j.1 : ℤ)) : ℝ) * τ - η) (((m + (j.1 : ℤ) + 1) : ℝ) * τ + η)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true),
          volume (Set.Ioo (((m + (j.1 : ℤ)) : ℝ) * τ - η)
            (((m + (j.1 : ℤ) + 1) : ℝ) * τ + η)) :=
      MeasureTheory.measure_biUnion_finset_le _ _
    have hvol_ioo : ∀ j : Fin N,
        volume (Set.Ioo (((m + (j.1 : ℤ)) : ℝ) * τ - η)
          (((m + (j.1 : ℤ) + 1) : ℝ) * τ + η)) =
        ENNReal.ofReal (τ + 2 * η) := by
      intro j
      rw [Real.volume_Ioo]
      congr 1
      push_cast
      ring
    simp_rw [hvol_ioo, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsub_add
    refine lt_of_le_of_lt hsub_add ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr ?_)
    set k_true : ℕ := (Finset.univ.filter (fun j : Fin N ↦ ω₀ j = true)).card
    have hk_le : (k_true : ℝ) ≤ N := by
      have hcard : k_true ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_fin] at hcard
      exact_mod_cast hcard
    calc
      (k_true : ℝ) * (τ + 2 * η) = (k_true : ℝ) * τ + (k_true : ℝ) * (2 * η) := by ring
      _ ≤ (k_true : ℝ) * τ + (N : ℝ) * (2 * η) := by gcongr
      _ < (k_true : ℝ) * τ + (2 * (N : ℝ) + 2) * η := by
          have : (N : ℝ) * (2 * η) < (2 * (N : ℝ) + 2) * η := by nlinarith
          linarith
      _ = ε := by
          dsimp only [η]
          have hden : 2 * (N : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hden]
          ring
  -- Outer regularity on `excSet ω₀`
  have hexc_vol_lt : volume (excSet ω₀) < ENNReal.ofReal ε := by
    have hfin : volume (excSet ω₀) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h ↦ h.1)
    rw [MeasureTheory.measureReal_def] at hexc_lt
    calc
      volume (excSet ω₀) = ENNReal.ofReal (volume (excSet ω₀)).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε0).mpr hexc_lt
  obtain ⟨G_exc, hexc_sub_G, hG_exc_open, hG_exc_vol⟩ :=
    (excSet ω₀).exists_isOpen_lt_of_lt _ hexc_vol_lt
  refine ⟨G_open ∪ G_exc, hG_open.union hG_exc_open, ?_, ?_⟩
  · calc
      volume (G_open ∪ G_exc) ≤ volume G_open + volume G_exc := measure_union_le _ _
      _ < ENNReal.ofReal ε + ENNReal.ofReal ε := ENNReal.add_lt_add hG_vol hG_exc_vol
      _ = ENNReal.ofReal (2 * ε) := by
          rw [← ENNReal.ofReal_add hε0.le hε0.le, two_mul]
  · rintro ⟨a, b⟩ ⟨haAB, hb12⟩
    by_cases ha_exc : a ∈ excSet ω₀
    · rw [mem_lineBush_range_iff]
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      rw [hy_last, mul_zero, add_zero]
      exact Set.mem_union_right _ (hexc_sub_G ha_exc)
    · have hcov : (a, b) ∈ lineBush (Set.range y) (randSet m τ ω₀) := by
        by_contra hnot
        exact ha_exc ⟨haAB, b, hb12, hnot⟩
      exact lineBush_mono_right _ (hrand_sub_G.trans Set.subset_union_left) hcov

end Papers.arxiv_1512_05607
