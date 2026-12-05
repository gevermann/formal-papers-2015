module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03819.SyncDynGraphHelpers
public import Papers.arxiv_1507_03819.ColeParametricSearch
public import Papers.arxiv_1507_03819.RadicalBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Synchronous Dynamic Critical Values and Interval Invariance (`sec:paramDyn`)

This module extracts the `O(P³ T)` base critical values (`syncDynBaseVals`), the `O(P Q T)`
`t`-edge `RadicalBranch`es (`syncDynTBranches`), and the exact obstacle-reachability invariance
theorem (`obsRelTrans_const_on_interval`) used by `SyncDynParametric` (`thm:fdID`).

## Main definitions

* `syncDynBaseVals`: `O(P³ T)` list of vertex, `t`-edge minimum, boundary, strip (types (a)–(c),
  (e)), and local `3×3×3` corner-connectivity critical values.
* `syncDynTBranches`: `O(P Q T)` list of `t`-edge sublevel endpoint `RadicalBranch`es (type (d)).

## Main results

* `syncDynBaseVals_length_le`, `syncDynTBranches_length_le`, `mem_syncDynBaseVals_vertex`.
* `obsRelTrans_const_on_interval`: constancy of `obsRelTrans (gridObstacleCover A B ε).all d u`
  on any critical-value-free, branch-order-constant open interval `(lo₂, hi₂) ⊆ (lo₁, hi₁)`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 4.3 (`sec:paramDyn`), Theorem 6 (`thm:fdID`).
-/

public section

namespace Papers.arxiv_1507_03819

section SyncDynCritical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## General helper lemmas: antitone thresholds, windows, and `t`-edge segments -/

/-- Transition threshold `inf {ε ≥ 0 | ¬P ε}` for an antitone predicate `P : ℝ → Prop`. -/
private noncomputable def antiThreshold (P : ℝ → Prop) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ¬P ε}

/-- On any open interval `(lo, hi)` with `0 ≤ lo` that does not contain `antiThreshold P`, an
antitone predicate `P` is constant. -/
private theorem antiThreshold_const_on {P : ℝ → Prop} (hanti : ∀ {a b}, a ≤ b → P b → P a)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hno : ¬(lo < antiThreshold P ∧ antiThreshold P < hi))
    {ε₁ ε₂ : ℝ} (h1 : lo < ε₁ ∧ ε₁ < hi) (h2 : lo < ε₂ ∧ ε₂ < hi) :
    P ε₁ ↔ P ε₂ := by
  set S : Set ℝ := {ε : ℝ | 0 ≤ ε ∧ ¬P ε}
  by_cases hSne : S.Nonempty
  · have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1⟩
    have hcases : hi ≤ antiThreshold P ∨ antiThreshold P ≤ lo := by
      by_contra h; push Not at h; exact hno ⟨h.2, h.1⟩
    rcases hcases with hge | hle
    · have hp : ∀ ε, lo < ε → ε < hi → P ε := fun ε hε1 hε2 => by
        by_contra hnot
        have hmem : ε ∈ S := ⟨by linarith, hnot⟩
        have hinf_le : antiThreshold P ≤ ε := csInf_le hbdd hmem
        linarith
      exact ⟨fun _ => hp ε₂ h2.1 h2.2, fun _ => hp ε₁ h1.1 h1.2⟩
    · have hnp : ∀ ε, lo < ε → ε < hi → ¬P ε := fun ε hε1 _ => by
        have hlt : antiThreshold P < ε := lt_of_le_of_lt hle hε1
        obtain ⟨ε', hε'S, hε'_lt⟩ := (csInf_lt_iff hbdd hSne).mp hlt
        exact fun hPε => hε'S.2 (hanti hε'_lt.le hPε)
      exact ⟨fun h => absurd h (hnp ε₁ h1.1 h1.2), fun h => absurd h (hnp ε₂ h2.1 h2.2)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    have hp : ∀ ε, 0 ≤ ε → P ε := fun ε hε => by
      by_contra hnot
      have : ε ∈ S := ⟨hε, hnot⟩
      rw [hSne] at this; exact this
    exact ⟨fun _ => hp ε₂ (by linarith), fun _ => hp ε₁ (by linarith)⟩

private def win5 (N c : ℕ) : List (Fin (N + 1)) :=
  let lo := c - 2
  let hi := min N (c + 2)
  (List.range (hi + 1 - lo)).filterMap fun d =>
    if h : lo + d < N + 1 then some ⟨lo + d, h⟩ else none

private theorem win5_length_le (N c : ℕ) : (win5 N c).length ≤ 5 := by
  unfold win5; dsimp only
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_range]; omega)

private theorem mem_win5_iff {N c : ℕ} (x : Fin (N + 1)) :
    x ∈ win5 N c ↔ c - 2 ≤ x.1 ∧ x.1 ≤ c + 2 := by
  unfold win5; dsimp only
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hsome⟩
    rw [List.mem_range] at hd
    split_ifs at hsome with hlt
    · cases hsome; dsimp only; omega
  · intro ⟨h1, h2⟩
    refine ⟨x.1 - (c - 2), ?_, ?_⟩
    · rw [List.mem_range]; omega
    · have hlt : c - 2 + (x.1 - (c - 2)) < N + 1 := by omega
      rw [dite_eq_left hlt]; congr 1; apply Fin.ext; dsimp only; omega

private def win3 (N c : ℕ) : List (Fin (N + 1)) :=
  let lo := c - 1
  let hi := min N (c + 1)
  (List.range (hi + 1 - lo)).filterMap fun d =>
    if h : lo + d < N + 1 then some ⟨lo + d, h⟩ else none

private theorem win3_length_le (N c : ℕ) : (win3 N c).length ≤ 3 := by
  unfold win3; dsimp only
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_range]; omega)

private theorem mem_win3_iff {N c : ℕ} (x : Fin (N + 1)) :
    x ∈ win3 N c ↔ c - 1 ≤ x.1 ∧ x.1 ≤ c + 1 := by
  unfold win3; dsimp only
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hsome⟩
    rw [List.mem_range] at hd
    split_ifs at hsome with hlt
    · cases hsome; dsimp only; omega
  · intro ⟨h1, h2⟩
    refine ⟨x.1 - (c - 1), ?_, ?_⟩
    · rw [List.mem_range]; omega
    · have hlt : c - 1 + (x.1 - (c - 1)) < N + 1 := by omega
      rw [dite_eq_left hlt]; congr 1; apply Fin.ext; dsimp only; omega

private theorem list_flatMap_length_le'' {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ L, (f x).length ≤ k) : (L.flatMap f).length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hk a List.mem_cons_self
    have h2 := ih fun x hx => hk x (List.mem_cons_of_mem a hx)
    nlinarith


/-- Affine evaluation along a `t`-edge `{(i, j, t) | t ∈ [k, k+1]}` written as
`p₀ + (t - k) • v - 0`. -/
private theorem eval_t_seg {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin T) {t : ℝ}
    (ht : t ∈ Set.Icc (k.1 : ℝ) ((k.1 : ℝ) + 1)) :
    A.eval (i : ℝ) t - B.eval (j : ℝ) t =
      (A.vertex i k.castSucc - B.vertex j k.castSucc) +
        (t - (k.1 : ℝ)) •
          ((A.vertex i k.succ - B.vertex j k.succ) -
            (A.vertex i k.castSucc - B.vertex j k.castSucc)) - 0 := by
  have hA := A.eval_affine_t k.2 (i : ℝ) (t₁ := (k.1 : ℝ)) (t₂ := (k.1 : ℝ) + 1)
    le_rfl (by linarith) (by linarith) le_rfl (a := 1 - (t - (k.1 : ℝ))) (b := t - (k.1 : ℝ))
    (by linarith [ht.2]) (by linarith [ht.1]) (by ring)
  have hB := B.eval_affine_t k.2 (j : ℝ) (t₁ := (k.1 : ℝ)) (t₂ := (k.1 : ℝ) + 1)
    le_rfl (by linarith) (by linarith) le_rfl (a := 1 - (t - (k.1 : ℝ))) (b := t - (k.1 : ℝ))
    (by linarith [ht.2]) (by linarith [ht.1]) (by ring)
  have hlin : (1 - (t - (k.1 : ℝ))) * (k.1 : ℝ) + (t - (k.1 : ℝ)) * ((k.1 : ℝ) + 1) = t := by ring
  have hk0 : (k.1 : ℝ) = (k.castSucc : ℝ) := rfl
  have hk1 : (k.1 : ℝ) + 1 = (k.succ : ℝ) := by
    change (k.1 : ℝ) + 1 = ((k.1 + 1 : ℕ) : ℝ); push_cast; rfl
  rw [hlin, hk1, hk0, A.eval_grid, A.eval_grid] at hA
  rw [hlin, hk1, hk0, B.eval_grid, B.eval_grid] at hB
  rw [hA, hB, ← hk0]
  simp only [sub_smul, one_smul, smul_sub, sub_zero]
  abel


/-! ## `O(P³ T)` base critical values and `O(P Q T)` `t`-edge `RadicalBranch`es -/

/-- Helper: starting vector and direction vector of a `t`-edge `(i, j, k)`. -/
private def tEdgeP0 {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin T) : E :=
  A.vertex i k.castSucc - B.vertex j k.castSucc

private def tEdgeV {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin T) : E :=
  (A.vertex i k.succ - B.vertex j k.succ) - tEdgeP0 A B i j k

/-- The `O(P³ T)` list of critical values for binary search: vertex distances, `t`-edge minima,
boundary `obsRel` thresholds, `window5` strip `obsRel` thresholds (types (a)–(c), (e)), and
local `3×3×3` corner-connectivity thresholds. -/
noncomputable def syncDynBaseVals {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) : List ℝ :=
  let vtx := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).map fun k => ‖A.vertex i k - B.vertex j k‖
  let tMin := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange T).map fun k => segMin (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E)
  let bndD := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).map fun k =>
        antiThreshold (fun ε => obsRel (obsD P Q) (gridObstacle A B ε i j k))
  let bndU := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).map fun k =>
        antiThreshold (fun ε => obsRel (gridObstacle A B ε i j k) (obsU P Q))
  let locConn := (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange (T + 1)).flatMap fun k =>
        (win3 P i.1).flatMap fun (i' : Fin (P + 1)) =>
          (win3 Q j.1).flatMap fun (j' : Fin (Q + 1)) =>
            (win3 T k.1).map fun (k' : Fin (T + 1)) =>
              antiThreshold (fun ε =>
                ((i'.1 : ℝ), (j'.1 : ℝ), (k'.1 : ℝ)) ∈ gridObstacle A B ε i j k)
  let stripX := (List.finRange (P + 1)).flatMap fun i₁ =>
    (List.finRange (Q + 1)).flatMap fun j₁ =>
      (List.finRange (T + 1)).flatMap fun k₁ =>
        (win5 T k₁.1).flatMap fun k₂ =>
          (win5 P i₁.1).flatMap fun i₂ =>
            (List.finRange (Q + 1)).map fun j₂ =>
              antiThreshold (fun ε =>
                obsRel (gridObstacle A B ε i₁ j₁ k₁) (gridObstacle A B ε i₂ j₂ k₂))
  let stripY := (List.finRange (P + 1)).flatMap fun i₁ =>
    (List.finRange (Q + 1)).flatMap fun j₁ =>
      (List.finRange (T + 1)).flatMap fun k₁ =>
        (win5 T k₁.1).flatMap fun k₂ =>
          (win5 Q j₁.1).flatMap fun j₂ =>
            (List.finRange (P + 1)).map fun i₂ =>
              antiThreshold (fun ε =>
                obsRel (gridObstacle A B ε i₁ j₁ k₁) (gridObstacle A B ε i₂ j₂ k₂))
  vtx ++ tMin ++ bndD ++ bndU ++ locConn ++ stripX ++ stripY

theorem syncDynBaseVals_length_le {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    (syncDynBaseVals A B).length ≤
      (P + 1) * (Q + 1) * (T + 1) * (31 + 25 * (P + 1) + 25 * (Q + 1)) := by
  set N := (P + 1) * (Q + 1) * (T + 1)
  have htriple : ∀ (f : Fin (P + 1) → Fin (Q + 1) → Fin (T + 1) → List ℝ) (c : ℕ),
      (∀ i j k, (f i j k).length ≤ c) →
      ((List.finRange (P + 1)).flatMap fun i =>
        (List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).flatMap fun k => f i j k).length ≤ N * c := by
    intro f c hc
    have h1 : ∀ i ∈ List.finRange (P + 1),
        ((List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).flatMap fun k => f i j k).length ≤ (Q + 1) * ((T + 1) * c) :=
      fun i _ =>
        (list_flatMap_length_le'' (List.finRange (Q + 1)) _ ((T + 1) * c) fun j _ =>
          (list_flatMap_length_le'' (List.finRange (T + 1)) _ c fun k _ => hc i j k).trans
            (by rw [List.length_finRange])).trans (by rw [List.length_finRange])
    have h2 := list_flatMap_length_le'' (List.finRange (P + 1)) _ ((Q + 1) * ((T + 1) * c)) h1
    rw [List.length_finRange] at h2
    have heq : (P + 1) * ((Q + 1) * ((T + 1) * c)) = N * c := by dsimp only [N]; ring
    omega
  have hmap3 : ∀ (f : Fin (P + 1) → Fin (Q + 1) → Fin (T + 1) → ℝ),
      ((List.finRange (P + 1)).flatMap fun i =>
        (List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).map fun k => f i j k).length ≤ N := by
    intro f
    have h1 : ∀ i ∈ List.finRange (P + 1),
        ((List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).map fun k => f i j k).length ≤ (Q + 1) * (T + 1) := fun i _ =>
      (list_flatMap_length_le'' (List.finRange (Q + 1)) _ (T + 1) fun j _ => by
        rw [List.length_map, List.length_finRange]).trans (by rw [List.length_finRange])
    have h2 := list_flatMap_length_le'' (List.finRange (P + 1)) _ ((Q + 1) * (T + 1)) h1
    rw [List.length_finRange] at h2
    have heq : (P + 1) * ((Q + 1) * (T + 1)) = N := by dsimp only [N]; ring
    omega
  have htMin : ((List.finRange (P + 1)).flatMap fun i =>
      (List.finRange (Q + 1)).flatMap fun j =>
        (List.finRange T).map fun k => segMin (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E)).length
      ≤ N := by
    have h1 : ∀ i ∈ List.finRange (P + 1),
        ((List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange T).map fun k =>
            segMin (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E)).length ≤ (Q + 1) * (T + 1) :=
      fun i _ =>
        (list_flatMap_length_le'' (List.finRange (Q + 1)) _ (T + 1) fun j _ => by
          rw [List.length_map, List.length_finRange]; omega).trans (by rw [List.length_finRange])
    have h2 := list_flatMap_length_le'' (List.finRange (P + 1)) _ ((Q + 1) * (T + 1)) h1
    rw [List.length_finRange] at h2
    have heq : (P + 1) * ((Q + 1) * (T + 1)) = N := by dsimp only [N]; ring
    omega
  have hloc : ((List.finRange (P + 1)).flatMap fun i =>
      (List.finRange (Q + 1)).flatMap fun j =>
        (List.finRange (T + 1)).flatMap fun k =>
          (win3 P i.1).flatMap fun (i' : Fin (P + 1)) =>
            (win3 Q j.1).flatMap fun (j' : Fin (Q + 1)) =>
              (win3 T k.1).map fun (k' : Fin (T + 1)) =>
                antiThreshold (fun ε => ((i'.1 : ℝ), (j'.1 : ℝ), (k'.1 : ℝ)) ∈
                  gridObstacle A B ε i j k)).length ≤ N * 27 := by
    refine htriple _ 27 fun i j k => ?_
    have h1 : ∀ i' ∈ win3 P i.1,
        ((win3 Q j.1).flatMap fun (j' : Fin (Q + 1)) =>
          (win3 T k.1).map fun (k' : Fin (T + 1)) =>
            antiThreshold (fun ε => ((i'.1 : ℝ), (j'.1 : ℝ), (k'.1 : ℝ)) ∈
              gridObstacle A B ε i j k)).length ≤ 9 := fun i' _ =>
      (list_flatMap_length_le'' (win3 Q j.1) _ 3 fun j' _ => by
        rw [List.length_map]; exact win3_length_le T k.1).trans
        ((Nat.mul_le_mul_right 3 (win3_length_le Q j.1)).trans (show 3 * 3 ≤ 9 by norm_num))
    exact (list_flatMap_length_le'' (win3 P i.1) _ 9 h1).trans
      ((Nat.mul_le_mul_right 9 (win3_length_le P i.1)).trans (show 3 * 9 ≤ 27 by norm_num))
  have hsX : ((List.finRange (P + 1)).flatMap fun i₁ =>
      (List.finRange (Q + 1)).flatMap fun j₁ =>
        (List.finRange (T + 1)).flatMap fun k₁ =>
          (win5 T k₁.1).flatMap fun k₂ =>
            (win5 P i₁.1).flatMap fun i₂ =>
              (List.finRange (Q + 1)).map fun j₂ =>
                antiThreshold (fun ε =>
                  obsRel (gridObstacle A B ε i₁ j₁ k₁)
                    (gridObstacle A B ε i₂ j₂ k₂))).length ≤ N * (25 * (Q + 1)) := by
    refine htriple _ (25 * (Q + 1)) fun i₁ j₁ k₁ => ?_
    have h1 : ∀ k₂ ∈ win5 T k₁.1,
        ((win5 P i₁.1).flatMap fun i₂ => (List.finRange (Q + 1)).map fun j₂ =>
          antiThreshold (fun ε =>
            obsRel (gridObstacle A B ε i₁ j₁ k₁) (gridObstacle A B ε i₂ j₂ k₂))).length ≤
          5 * (Q + 1) := fun k₂ _ =>
      (list_flatMap_length_le'' (win5 P i₁.1) _ (Q + 1) fun i₂ _ => by
        rw [List.length_map, List.length_finRange]).trans
        (Nat.mul_le_mul_right _ (win5_length_le P i₁.1))
    exact (list_flatMap_length_le'' (win5 T k₁.1) _ (5 * (Q + 1)) h1).trans
      ((Nat.mul_le_mul_right _ (win5_length_le T k₁.1)).trans (by omega))
  have hsY : ((List.finRange (P + 1)).flatMap fun i₁ =>
      (List.finRange (Q + 1)).flatMap fun j₁ =>
        (List.finRange (T + 1)).flatMap fun k₁ =>
          (win5 T k₁.1).flatMap fun k₂ =>
            (win5 Q j₁.1).flatMap fun j₂ =>
              (List.finRange (P + 1)).map fun i₂ =>
                antiThreshold (fun ε =>
                  obsRel (gridObstacle A B ε i₁ j₁ k₁)
                    (gridObstacle A B ε i₂ j₂ k₂))).length ≤ N * (25 * (P + 1)) := by
    refine htriple _ (25 * (P + 1)) fun i₁ j₁ k₁ => ?_
    have h1 : ∀ k₂ ∈ win5 T k₁.1,
        ((win5 Q j₁.1).flatMap fun j₂ => (List.finRange (P + 1)).map fun i₂ =>
          antiThreshold (fun ε =>
            obsRel (gridObstacle A B ε i₁ j₁ k₁) (gridObstacle A B ε i₂ j₂ k₂))).length ≤
          5 * (P + 1) := fun k₂ _ =>
      (list_flatMap_length_le'' (win5 Q j₁.1) _ (P + 1) fun j₂ _ => by
        rw [List.length_map, List.length_finRange]).trans
        (Nat.mul_le_mul_right _ (win5_length_le Q j₁.1))
    exact (list_flatMap_length_le'' (win5 T k₁.1) _ (5 * (P + 1)) h1).trans
      ((Nat.mul_le_mul_right _ (win5_length_le T k₁.1)).trans (by omega))
  unfold syncDynBaseVals; dsimp only
  simp only [List.length_append]
  have hv := hmap3 (fun i j k => ‖A.vertex i k - B.vertex j k‖)
  have hd := hmap3 (fun i j k =>
    antiThreshold (fun ε => obsRel (obsD P Q) (gridObstacle A B ε i j k)))
  have hu := hmap3 (fun i j k =>
    antiThreshold (fun ε => obsRel (gridObstacle A B ε i j k) (obsU P Q)))
  have hsum : N + N + N + N + N * 27 + N * (25 * (Q + 1)) + N * (25 * (P + 1)) =
      N * (31 + 25 * (P + 1) + 25 * (Q + 1)) := by ring
  omega

/-- The `O(P Q T)` list of `t`-edge sublevel endpoint `RadicalBranch`es on `(lo₁, hi₁)`. -/
noncomputable def syncDynTBranches {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (lo₁ : ℝ) : List RadicalBranch :=
  (List.finRange (P + 1)).flatMap fun i =>
    (List.finRange (Q + 1)).flatMap fun j =>
      (List.finRange T).flatMap fun k =>
        let p₀ := tEdgeP0 A B i j k
        let v := tEdgeV A B i j k
        [segLeftBranch (k.1 : ℝ) p₀ v (0 : E) lo₁, segRightBranch (k.1 : ℝ) p₀ v (0 : E) lo₁]

theorem syncDynTBranches_length_le {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (lo₁ : ℝ) :
    (syncDynTBranches A B lo₁).length ≤ 2 * ((P + 1) * (Q + 1) * (T + 1)) := by
  unfold syncDynTBranches; dsimp only
  have h1 : ∀ i ∈ List.finRange (P + 1),
      ((List.finRange (Q + 1)).flatMap fun j => (List.finRange T).flatMap fun k =>
        [segLeftBranch (k.1 : ℝ) (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E) lo₁,
         segRightBranch (k.1 : ℝ) (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E) lo₁]).length ≤
        (Q + 1) * ((T + 1) * 2) := fun i _ =>
    (list_flatMap_length_le'' (List.finRange (Q + 1)) _ ((T + 1) * 2) fun j _ =>
      (list_flatMap_length_le'' (List.finRange T) _ 2 fun _ _ => le_rfl).trans
        (by rw [List.length_finRange]; exact Nat.mul_le_mul_right 2 (Nat.le_succ T))).trans
      (by rw [List.length_finRange])
  have h2 := list_flatMap_length_le'' (List.finRange (P + 1)) _ ((Q + 1) * ((T + 1) * 2)) h1
  rw [List.length_finRange] at h2
  have heq : (P + 1) * ((Q + 1) * ((T + 1) * 2)) = 2 * ((P + 1) * (Q + 1) * (T + 1)) := by ring
  omega


/-- Every pairwise vertex distance `‖A(i, k) - B(j, k)‖` lies in `syncDynBaseVals A B`. -/
theorem mem_syncDynBaseVals_vertex {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    ‖A.vertex i k - B.vertex j k‖ ∈ syncDynBaseVals A B := by
  unfold syncDynBaseVals; dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))))
  rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
  rw [List.mem_map]; exact ⟨k, List.mem_finRange k, rfl⟩



private theorem mem_syncDynBaseVals_tMin {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin T) :
    segMin (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E) ∈ syncDynBaseVals A B := by
  unfold syncDynBaseVals; dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
  rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
  rw [List.mem_map]; exact ⟨k, List.mem_finRange k, rfl⟩

private theorem mem_syncDynBaseVals_bndD {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    antiThreshold (fun ε => obsRel (obsD P Q) (gridObstacle A B ε i j k)) ∈
      syncDynBaseVals A B := by
  unfold syncDynBaseVals; dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ?_))))
  rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
  rw [List.mem_map]; exact ⟨k, List.mem_finRange k, rfl⟩

private theorem mem_syncDynBaseVals_bndU {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    antiThreshold (fun ε => obsRel (gridObstacle A B ε i j k) (obsU P Q)) ∈
      syncDynBaseVals A B := by
  unfold syncDynBaseVals; dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ ?_)))
  rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
  rw [List.mem_map]; exact ⟨k, List.mem_finRange k, rfl⟩

private theorem mem_syncDynBaseVals_loc {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i i' : Fin (P + 1)) (j j' : Fin (Q + 1)) (k k' : Fin (T + 1))
    (hi1 : i.1 - 1 ≤ i'.1) (hi2 : i'.1 ≤ i.1 + 1)
    (hj1 : j.1 - 1 ≤ j'.1) (hj2 : j'.1 ≤ j.1 + 1)
    (hk1 : k.1 - 1 ≤ k'.1) (hk2 : k'.1 ≤ k.1 + 1) :
    antiThreshold (fun ε => ((i'.1 : ℝ), (j'.1 : ℝ), (k'.1 : ℝ)) ∈ gridObstacle A B ε i j k) ∈
      syncDynBaseVals A B := by
  unfold syncDynBaseVals; dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
  rw [List.mem_flatMap]; refine ⟨k, List.mem_finRange k, ?_⟩
  rw [List.mem_flatMap]; refine ⟨i', (mem_win3_iff i').mpr ⟨hi1, hi2⟩, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j', (mem_win3_iff j').mpr ⟨hj1, hj2⟩, ?_⟩
  rw [List.mem_map]; exact ⟨k', (mem_win3_iff k').mpr ⟨hk1, hk2⟩, rfl⟩

private theorem mem_syncDynBaseVals_sX {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i₁ i₂ : Fin (P + 1)) (j₁ j₂ : Fin (Q + 1)) (k₁ k₂ : Fin (T + 1))
    (hk1 : k₁.1 - 2 ≤ k₂.1) (hk2 : k₂.1 ≤ k₁.1 + 2)
    (hi1 : i₁.1 - 2 ≤ i₂.1) (hi2 : i₂.1 ≤ i₁.1 + 2) :
    antiThreshold (fun ε => obsRel (gridObstacle A B ε i₁ j₁ k₁) (gridObstacle A B ε i₂ j₂ k₂)) ∈
      syncDynBaseVals A B := by
  unfold syncDynBaseVals; dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [List.mem_flatMap]; refine ⟨i₁, List.mem_finRange i₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j₁, List.mem_finRange j₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨k₁, List.mem_finRange k₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨k₂, (mem_win5_iff k₂).mpr ⟨hk1, hk2⟩, ?_⟩
  rw [List.mem_flatMap]; refine ⟨i₂, (mem_win5_iff i₂).mpr ⟨hi1, hi2⟩, ?_⟩
  rw [List.mem_map]; exact ⟨j₂, List.mem_finRange j₂, rfl⟩

private theorem mem_syncDynBaseVals_sY {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i₁ i₂ : Fin (P + 1)) (j₁ j₂ : Fin (Q + 1)) (k₁ k₂ : Fin (T + 1))
    (hk1 : k₁.1 - 2 ≤ k₂.1) (hk2 : k₂.1 ≤ k₁.1 + 2)
    (hj1 : j₁.1 - 2 ≤ j₂.1) (hj2 : j₂.1 ≤ j₁.1 + 2) :
    antiThreshold (fun ε => obsRel (gridObstacle A B ε i₁ j₁ k₁) (gridObstacle A B ε i₂ j₂ k₂)) ∈
      syncDynBaseVals A B := by
  unfold syncDynBaseVals; dsimp only
  refine List.mem_append_right _ ?_
  rw [List.mem_flatMap]; refine ⟨i₁, List.mem_finRange i₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j₁, List.mem_finRange j₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨k₁, List.mem_finRange k₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨k₂, (mem_win5_iff k₂).mpr ⟨hk1, hk2⟩, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j₂, (mem_win5_iff j₂).mpr ⟨hj1, hj2⟩, ?_⟩
  rw [List.mem_map]; exact ⟨i₂, List.mem_finRange i₂, rfl⟩

private theorem mem_syncDynTBranches {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (lo₁ : ℝ) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin T) :
    segLeftBranch (k.1 : ℝ) (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E) lo₁ ∈
      syncDynTBranches A B lo₁ ∧
    segRightBranch (k.1 : ℝ) (tEdgeP0 A B i j k) (tEdgeV A B i j k) (0 : E) lo₁ ∈
      syncDynTBranches A B lo₁ := by
  unfold syncDynTBranches; dsimp only
  constructor <;>
  · rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
    rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
    rw [List.mem_flatMap]; refine ⟨k, List.mem_finRange k, by simp⟩

private theorem vtx_free_const {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    {lo₁ hi₁ : ℝ} (hbase : ∀ x ∈ syncDynBaseVals A B, ¬(lo₁ < x ∧ x < hi₁))
    (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) {a b : ℝ}
    (ha : lo₁ < a ∧ a < hi₁) (hb : lo₁ < b ∧ b < hi₁) :
    ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ freeSpace3D A B a ↔
    ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ freeSpace3D A B b := by
  simp only [mem_freeSpace3D_iff, A.eval_grid, B.eval_grid]
  have hno := hbase _ (mem_syncDynBaseVals_vertex A B i j k)
  have hcases : hi₁ ≤ ‖A.vertex i k - B.vertex j k‖ ∨ ‖A.vertex i k - B.vertex j k‖ ≤ lo₁ := by
    by_contra h; push Not at h; exact hno ⟨h.2, h.1⟩
  rcases hcases with hge | hle
  · exact ⟨fun h => absurd h.2.2.2 (by linarith), fun h => absurd h.2.2.2 (by linarith)⟩
  · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun _ => by linarith, fun _ => by linarith⟩

private theorem loc_obs_const {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    {lo₁ hi₁ : ℝ} (hlo1 : 0 ≤ lo₁) (hbase : ∀ x ∈ syncDynBaseVals A B, ¬(lo₁ < x ∧ x < hi₁))
    (i i' : Fin (P + 1)) (j j' : Fin (Q + 1)) (k k' : Fin (T + 1))
    (hi1 : i.1 - 1 ≤ i'.1) (hi2 : i'.1 ≤ i.1 + 1)
    (hj1 : j.1 - 1 ≤ j'.1) (hj2 : j'.1 ≤ j.1 + 1)
    (hk1 : k.1 - 1 ≤ k'.1) (hk2 : k'.1 ≤ k.1 + 1)
    {a b : ℝ} (ha : lo₁ < a ∧ a < hi₁) (hb : lo₁ < b ∧ b < hi₁) :
    ((i' : ℝ), (j' : ℝ), (k' : ℝ)) ∈ gridObstacle A B a i j k ↔
    ((i' : ℝ), (j' : ℝ), (k' : ℝ)) ∈ gridObstacle A B b i j k :=
  antiThreshold_const_on (fun hle hm => gridObstacle_anti A B hle i j k hm)
    hlo1 (hbase _ (mem_syncDynBaseVals_loc A B i i' j j' k k' hi1 hi2 hj1 hj2 hk1 hk2)) ha hb

private theorem tEdge_side_classify {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    {lo₁ hi₁ a b t : ℝ} (hlo1 : 0 ≤ lo₁)
    (hbase : ∀ x ∈ syncDynBaseVals A B, ¬(lo₁ < x ∧ x < hi₁))
    (ha1 : lo₁ < a ∧ a < hi₁) (hb1 : lo₁ < b ∧ b < hi₁)
    {m : ℕ} (hmT : m < T) (htm0 : (m : ℝ) ≤ t) (htm1 : t ≤ (m : ℝ) + 1)
    (i i' : Fin (P + 1)) (j j' : Fin (Q + 1)) (k : Fin (T + 1))
    (hiL : i.1 - 1 ≤ i'.1) (hiR : i'.1 ≤ i.1 + 1)
    (hjL : j.1 - 1 ≤ j'.1) (hjR : j'.1 ≤ j.1 + 1)
    (hk0L : k.1 - 1 ≤ (⟨m, hmT⟩ : Fin T).castSucc.1)
    (hk0R : (⟨m, hmT⟩ : Fin T).castSucc.1 ≤ k.1 + 1)
    (hk1L : k.1 - 1 ≤ (⟨m, hmT⟩ : Fin T).succ.1)
    (hk1R : (⟨m, hmT⟩ : Fin T).succ.1 ≤ k.1 + 1)
    (hmem_a : ((i' : ℝ), (j' : ℝ), t) ∈ gridObstacle A B a i j k) :
    let ke : Fin T := ⟨m, hmT⟩
    (∀ z ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1),
      ((i' : ℝ), (j' : ℝ), z) ∈ gridObstacle A B b i j k) ∨
    (let bL := segLeftBranch (m : ℝ) (tEdgeP0 A B i' j' ke) (tEdgeV A B i' j' ke) (0 : E) lo₁
     t < bL.evalAt lo₁ a ∧ (m : ℝ) < bL.evalAt lo₁ b ∧
     ∀ z, (m : ℝ) < z → z < bL.evalAt lo₁ b → z < (m : ℝ) + 1 →
       ((i' : ℝ), (j' : ℝ), z) ∈ gridObstacle A B b i j k) ∨
    (let bR := segRightBranch (m : ℝ) (tEdgeP0 A B i' j' ke) (tEdgeV A B i' j' ke) (0 : E) lo₁
     bR.evalAt lo₁ a < t ∧ bR.evalAt lo₁ b < (m : ℝ) + 1 ∧
     ∀ z, (m : ℝ) < z → bR.evalAt lo₁ b < z → z < (m : ℝ) + 1 →
       ((i' : ℝ), (j' : ℝ), z) ∈ gridObstacle A B b i j k) := by
  let ke : Fin T := ⟨m, hmT⟩
  have hmem_tMin := mem_syncDynBaseVals_tMin A B
  have hmem_vtx := mem_syncDynBaseVals_vertex A B
  have hloc_const := loc_obs_const A B hlo1 hbase
  have hi'P : (i' : ℝ) ∈ Set.Icc (0 : ℝ) P :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ i'.2⟩
  have hj'Q : (j' : ℝ) ∈ Set.Icc (0 : ℝ) Q :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ j'.2⟩
  have hi'i : (i' : ℝ) ∈ Set.Icc ((i : ℝ) - 1) ((i : ℝ) + 1) := by
    have h1 : (i : ℝ) - 1 ≤ (i' : ℝ) := by
      by_cases h : 1 ≤ i.1
      · have : ((i.1 - 1 : ℕ) : ℝ) ≤ (i'.1 : ℝ) := Nat.cast_le.mpr hiL
        rw [Nat.cast_sub h, Nat.cast_one] at this; exact this
      · have hi0 : (i : ℝ) = 0 := by exact_mod_cast (show i.1 = 0 by omega)
        linarith [Nat.cast_nonneg (α := ℝ) i'.1]
    exact ⟨h1, by
      have h2 : (i'.1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hiR
      push_cast at h2; exact h2⟩
  have hj'j : (j' : ℝ) ∈ Set.Icc ((j : ℝ) - 1) ((j : ℝ) + 1) := by
    have h1 : (j : ℝ) - 1 ≤ (j' : ℝ) := by
      by_cases h : 1 ≤ j.1
      · have : ((j.1 - 1 : ℕ) : ℝ) ≤ (j'.1 : ℝ) := Nat.cast_le.mpr hjL
        rw [Nat.cast_sub h, Nat.cast_one] at this; exact this
      · have hj0 : (j : ℝ) = 0 := by exact_mod_cast (show j.1 = 0 by omega)
        linarith [Nat.cast_nonneg (α := ℝ) j'.1]
    exact ⟨h1, by
      have h2 : (j'.1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hjR
      push_cast at h2; exact h2⟩
  have hcell_nbhd : ∀ z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      ((i' : ℝ), (j' : ℝ), z) ∈ gridObstacleNbhd P Q T i j k := fun z hz => by
    rw [mem_gridObstacleNbhd_iff]
    have hm1T : (m : ℝ) + 1 ≤ (T : ℝ) := by
      exact_mod_cast (show m + 1 ≤ T by omega)
    have hmk_lo : (k : ℝ) - 1 ≤ (m : ℝ) := by
      by_cases h : 1 ≤ k.1
      · have : ((k.1 - 1 : ℕ) : ℝ) ≤ (ke.castSucc.1 : ℝ) := Nat.cast_le.mpr hk0L
        rw [Nat.cast_sub h, Nat.cast_one] at this; exact this
      · have hk0 : (k : ℝ) = 0 := by exact_mod_cast (show k.1 = 0 by omega)
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmk_hi : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (ke.succ.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk1R
      dsimp only [ke, Fin.val_succ] at this; push_cast at this; exact this
    exact ⟨⟨hi'P, hj'Q, ⟨by change (0 : ℝ) ≤ z; linarith [Nat.cast_nonneg (α := ℝ) m, hz.1],
        by change z ≤ (T : ℝ); linarith [hz.2]⟩⟩,
      ⟨hi'i, hj'j, ⟨by change (k : ℝ) - 1 ≤ z; linarith [hz.1],
        by change z ≤ (k : ℝ) + 1; linarith [hz.2]⟩⟩⟩
  set p₀ := tEdgeP0 A B i' j' ke
  set v := tEdgeV A B i' j' ke
  have hm_no := hbase _ (hmem_tMin i' j' ke)
  have hm_cases : hi₁ ≤ segMin p₀ v (0 : E) ∨ segMin p₀ v (0 : E) ≤ lo₁ := by
    by_contra h; push Not at h; exact hm_no ⟨h.2, h.1⟩
  rcases hm_cases with hm_ge | hm_le
  · -- Entire `t`-edge is non-free for all `ε ∈ (lo₁, hi₁)`
    left
    have hnonfree_all : ∀ ε, ε < hi₁ → ∀ z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
        ((i' : ℝ), (j' : ℝ), z) ∉ freeSpace3D A B ε := by
      intro ε hε z hz hF
      rw [mem_freeSpace3D_iff, eval_t_seg A B i' j' ke hz] at hF
      have hge : segMin p₀ v (0 : E) ≤ ‖p₀ + (z - (m : ℝ)) • v - 0‖ := by
        rw [← segMin_eq_sInf (m : ℝ)]
        exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz, rfl⟩
      have hFn : ‖p₀ + (z - (m : ℝ)) • v - 0‖ ≤ ε := hF.2.2.2
      linarith
    have hconn_seg : ∀ ε, ε < hi₁ →
        ((fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.Icc (m : ℝ) ((m : ℝ) + 1)) ⊆
          gridObstacleNbhd P Q T i j k \ freeSpace3D A B ε := by
      rintro ε hε _ ⟨z, hz, rfl⟩
      exact ⟨hcell_nbhd z hz, hnonfree_all ε hε z hz⟩
    have hIcc_conn : IsPreconnected
        ((fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.Icc (m : ℝ) ((m : ℝ) + 1)) :=
      isPreconnected_Icc.image _
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    have h0_a : ((i' : ℝ), (j' : ℝ), (ke.castSucc : ℝ)) ∈ gridObstacle A B a i j k :=
      gridObstacle_mem_of_preconnected A B a i j k hIcc_conn (hconn_seg a ha1.2)
        hmem_a ⟨t, ⟨htm0, htm1⟩, rfl⟩ ⟨(m : ℝ), ⟨le_rfl, by linarith⟩, rfl⟩
    have h0_b : ((i' : ℝ), (j' : ℝ), (ke.castSucc : ℝ)) ∈ gridObstacle A B b i j k :=
      (hloc_const i i' j j' k ke.castSucc hiL hiR hjL hjR hk0L hk0R ha1 hb1).mp h0_a
    intro z hz
    exact gridObstacle_mem_of_preconnected A B b i j k hIcc_conn (hconn_seg b hb1.2)
      h0_b ⟨(m : ℝ), ⟨le_rfl, by linarith⟩, rfl⟩ ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
  · -- `segMin ≤ lo₁`: free set on `[m, m+1]` is `[L(ε), R(ε)]`
    right
    set bL := segLeftBranch (m : ℝ) p₀ v (0 : E) lo₁
    set bR := segRightBranch (m : ℝ) p₀ v (0 : E) lo₁
    have hL_eq : ∀ ε, lo₁ < ε → ε < hi₁ →
        sInf {z : ℝ | z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧
          ‖p₀ + (z - (m : ℝ)) • v - 0‖ ≤ ε} = bL.evalAt lo₁ ε := fun ε h1 h2 => by
      refine segLeftBranch_eval_eq (m : ℝ) p₀ v (0 : E) hlo1 hm_le h1 fun ⟨hv1, hv2⟩ => ?_
      rw [sub_zero] at hv1 hv2
      exact hbase _ (hmem_vtx i' j' ke.castSucc) ⟨hv1, lt_of_le_of_lt hv2 h2⟩
    have hR_eq : ∀ ε, lo₁ < ε → ε < hi₁ →
        sSup {z : ℝ | z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧
          ‖p₀ + (z - (m : ℝ)) • v - 0‖ ≤ ε} = bR.evalAt lo₁ ε := fun ε h1 h2 => by
      refine segRightBranch_eval_eq (m : ℝ) p₀ v (0 : E) hlo1 hm_le h1 fun ⟨hv1, hv2⟩ => ?_
      have hsimp : p₀ + v - (0 : E) = A.vertex i' ke.succ - B.vertex j' ke.succ := by
        dsimp only [p₀, v, tEdgeP0, tEdgeV]; abel
      rw [hsimp] at hv1 hv2
      exact hbase _ (hmem_vtx i' j' ke.succ) ⟨hv1, lt_of_le_of_lt hv2 h2⟩
    have hS_ne : ∀ ε, lo₁ < ε →
        {z : ℝ | z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧
          ‖p₀ + (z - (m : ℝ)) • v - 0‖ ≤ ε}.Nonempty := fun ε h1 => by
      have hcont : Continuous (fun z : ℝ => ‖p₀ + (z - (m : ℝ)) • v - 0‖) :=
        ((continuous_const.add ((continuous_id.sub continuous_const).smul
          continuous_const)).sub continuous_const).norm
      obtain ⟨x₀, hx₀, hminx⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)) hcont.continuousOn
      refine ⟨x₀, hx₀, ?_⟩
      have hle : ‖p₀ + (x₀ - (m : ℝ)) • v - 0‖ ≤ segMin p₀ v (0 : E) := by
        rw [← segMin_eq_sInf (m : ℝ)]
        exact le_csInf ⟨_, (m : ℝ), ⟨le_rfl, by linarith⟩, rfl⟩
          (by rintro _ ⟨x, hx, rfl⟩; exact hminx hx)
      linarith
    have hS_conv : ∀ ε, Convex ℝ {z : ℝ | z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧
        ‖p₀ + (z - (m : ℝ)) • v - 0‖ ≤ ε} := by
      intro ε x hx y hy α β hα hβ hαβ
      simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
      refine ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩, ?_⟩
      have hlin : p₀ + (α * x + β * y - (m : ℝ)) • v - 0 =
          α • (p₀ + (x - (m : ℝ)) • v - 0) + β • (p₀ + (y - (m : ℝ)) • v - 0) := by
        have h1 : α * x + β * y - (m : ℝ) = α * (x - (m : ℝ)) + β * (y - (m : ℝ)) := by
          nlinarith
        have hp0 : p₀ = α • p₀ + β • p₀ := by rw [← add_smul, hαβ, one_smul]
        rw [sub_zero, sub_zero, sub_zero, h1, add_smul, mul_smul, mul_smul,
          smul_add, smul_add]
        conv_lhs => rw [hp0]
        abel
      rw [hlin]
      calc ‖_‖ ≤ ‖α • (p₀ + (x - (m : ℝ)) • v - 0)‖ +
              ‖β • (p₀ + (y - (m : ℝ)) • v - 0)‖ := norm_add_le _ _
        _ = α * ‖p₀ + (x - (m : ℝ)) • v - 0‖ + β * ‖p₀ + (y - (m : ℝ)) • v - 0‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * ε + β * ε := add_le_add (mul_le_mul_of_nonneg_left hx.2 hα)
            (mul_le_mul_of_nonneg_left hy.2 hβ)
        _ = ε := by linear_combination ε * hαβ
    have hS_closed : ∀ ε, IsClosed {z : ℝ | z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧
        ‖p₀ + (z - (m : ℝ)) • v - 0‖ ≤ ε} := fun ε => by
      have hcont : Continuous (fun z : ℝ => ‖p₀ + (z - (m : ℝ)) • v - 0‖) :=
        ((continuous_const.add ((continuous_id.sub continuous_const).smul
          continuous_const)).sub continuous_const).norm
      exact isClosed_Icc.inter (isClosed_Iic.preimage hcont)
    have hnotS_iff : ∀ ε, lo₁ < ε → ε < hi₁ → ∀ z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
        (((i' : ℝ), (j' : ℝ), z) ∉ freeSpace3D A B ε ↔
          z < bL.evalAt lo₁ ε ∨ bR.evalAt lo₁ ε < z) := by
      intro ε h1 h2 z hz
      set S := {w : ℝ | w ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧
        ‖p₀ + (w - (m : ℝ)) • v - 0‖ ≤ ε}
      have hbddL : BddBelow S := ⟨(m : ℝ), fun _ hw => hw.1.1⟩
      have hbddU : BddAbove S := ⟨(m : ℝ) + 1, fun _ hw => hw.1.2⟩
      have hinf_mem : sInf S ∈ S := (hS_closed ε).csInf_mem (hS_ne ε h1) hbddL
      have hsup_mem : sSup S ∈ S := (hS_closed ε).csSup_mem (hS_ne ε h1) hbddU
      have hmemF : ((i' : ℝ), (j' : ℝ), z) ∈ freeSpace3D A B ε ↔ z ∈ S := by
        rw [mem_freeSpace3D_iff, eval_t_seg A B i' j' ke hz]
        have hm1T : (m : ℝ) + 1 ≤ (T : ℝ) := by
          exact_mod_cast (show m + 1 ≤ T by omega)
        exact ⟨fun hF => ⟨hz, hF.2.2.2⟩,
          fun hS => ⟨hi'P, hj'Q,
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) m, hz.1], by linarith [hz.2]⟩, hS.2⟩⟩
      rw [hmemF, ← hL_eq ε h1 h2, ← hR_eq ε h1 h2]
      constructor
      · intro hnot
        by_contra hmid; push Not at hmid
        exact hnot ((hS_conv ε).ordConnected.out hinf_mem hsup_mem hmid)
      · rintro (hlt | hgt) hzS
        · linarith [csInf_le hbddL hzS]
        · linarith [le_csSup hbddU hzS]
    have ht_notF : ((i' : ℝ), (j' : ℝ), t) ∉ freeSpace3D A B a :=
      (gridObstacle_subset_nbhd A B a i j k hmem_a).2
    rcases (hnotS_iff a ha1.1 ha1.2 t ⟨htm0, htm1⟩).mp ht_notF with htL | htR
    · -- Left half-edge `[m, L(ε))`
      left
      have hseg_a : ((fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.Icc (m : ℝ) t) ⊆
          gridObstacleNbhd P Q T i j k \ freeSpace3D A B a := by
        rintro _ ⟨z, hz, rfl⟩
        have hzIcc : z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨hz.1, hz.2.trans htm1⟩
        exact ⟨hcell_nbhd z hzIcc,
          (hnotS_iff a ha1.1 ha1.2 z hzIcc).mpr (Or.inl (lt_of_le_of_lt hz.2 htL))⟩
      have h0_a : ((i' : ℝ), (j' : ℝ), (ke.castSucc : ℝ)) ∈ gridObstacle A B a i j k :=
        gridObstacle_mem_of_preconnected A B a i j k
          (isPreconnected_Icc.image _
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
          hseg_a hmem_a ⟨t, ⟨htm0, le_rfl⟩, rfl⟩ ⟨(m : ℝ), ⟨le_rfl, htm0⟩, rfl⟩
      have h0_b : ((i' : ℝ), (j' : ℝ), (ke.castSucc : ℝ)) ∈ gridObstacle A B b i j k :=
        (hloc_const i i' j j' k ke.castSucc hiL hiR hjL hjR hk0L hk0R ha1 hb1).mp h0_a
      have h0_notFb : ((i' : ℝ), (j' : ℝ), (m : ℝ)) ∉ freeSpace3D A B b :=
        (gridObstacle_subset_nbhd A B b i j k h0_b).2
      have hm_lt_Lb : (m : ℝ) < bL.evalAt lo₁ b := by
        rcases (hnotS_iff b hb1.1 hb1.2 (m : ℝ) ⟨le_rfl, by linarith⟩).mp h0_notFb
          with h1 | h2
        · exact h1
        · exfalso
          have hsup_ge : (m : ℝ) ≤ bR.evalAt lo₁ b := by
            rw [← hR_eq b hb1.1 hb1.2]
            obtain ⟨w, hw⟩ := hS_ne b hb1.1
            exact hw.1.1.trans (le_csSup ⟨(m : ℝ) + 1, fun _ h => h.1.2⟩ hw)
          linarith
      refine ⟨htL, hm_lt_Lb, fun z hzm hzLb hzm1 => ?_⟩
      have hseg_b : ((fun w => ((i' : ℝ), (j' : ℝ), w)) '' Set.Icc (m : ℝ) z) ⊆
          gridObstacleNbhd P Q T i j k \ freeSpace3D A B b := by
        rintro _ ⟨w, hw, rfl⟩
        have hwIcc : w ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
          ⟨hw.1, hw.2.trans hzm1.le⟩
        exact ⟨hcell_nbhd w hwIcc,
          (hnotS_iff b hb1.1 hb1.2 w hwIcc).mpr (Or.inl (lt_of_le_of_lt hw.2 hzLb))⟩
      exact gridObstacle_mem_of_preconnected A B b i j k
        (isPreconnected_Icc.image _
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
        hseg_b h0_b ⟨(m : ℝ), ⟨le_rfl, hzm.le⟩, rfl⟩ ⟨z, ⟨hzm.le, le_rfl⟩, rfl⟩
    · -- Right half-edge `(R(ε), m + 1]`
      right
      have hseg_a : ((fun z => ((i' : ℝ), (j' : ℝ), z)) '' Set.Icc t ((m : ℝ) + 1)) ⊆
          gridObstacleNbhd P Q T i j k \ freeSpace3D A B a := by
        rintro _ ⟨z, hz, rfl⟩
        have hzIcc : z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨htm0.trans hz.1, hz.2⟩
        exact ⟨hcell_nbhd z hzIcc,
          (hnotS_iff a ha1.1 ha1.2 z hzIcc).mpr (Or.inr (lt_of_lt_of_le htR hz.1))⟩
      have hm1_cast : ((ke.succ : Fin (T + 1)) : ℝ) = (m : ℝ) + 1 := by
        change ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1; push_cast; rfl
      have h1_a : ((i' : ℝ), (j' : ℝ), (ke.succ : ℝ)) ∈ gridObstacle A B a i j k := by
        rw [hm1_cast]
        exact gridObstacle_mem_of_preconnected A B a i j k
          (isPreconnected_Icc.image _
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
          hseg_a hmem_a ⟨t, ⟨le_rfl, htm1⟩, rfl⟩ ⟨(m : ℝ) + 1, ⟨htm1, le_rfl⟩, rfl⟩
      have h1_b : ((i' : ℝ), (j' : ℝ), (ke.succ : ℝ)) ∈ gridObstacle A B b i j k :=
        (hloc_const i i' j j' k ke.succ hiL hiR hjL hjR hk1L hk1R ha1 hb1).mp h1_a
      have h1_notFb : ((i' : ℝ), (j' : ℝ), (m : ℝ) + 1) ∉ freeSpace3D A B b := by
        rw [← hm1_cast]; exact (gridObstacle_subset_nbhd A B b i j k h1_b).2
      have hRb_lt : bR.evalAt lo₁ b < (m : ℝ) + 1 := by
        rcases (hnotS_iff b hb1.1 hb1.2 ((m : ℝ) + 1) ⟨by linarith, le_rfl⟩).mp h1_notFb
          with h1 | h2
        · exfalso
          have hinf_le : bL.evalAt lo₁ b ≤ (m : ℝ) + 1 := by
            rw [← hL_eq b hb1.1 hb1.2]
            obtain ⟨w, hw⟩ := hS_ne b hb1.1
            have hbddL : BddBelow {z : ℝ | z ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧
                ‖p₀ + (z - (m : ℝ)) • v - 0‖ ≤ b} := ⟨(m : ℝ), fun _ h => h.1.1⟩
            exact (csInf_le hbddL hw).trans hw.1.2
          linarith
        · exact h2
      refine ⟨htR, hRb_lt, fun z hzm hRb_z hzm1 => ?_⟩
      have hseg_b : ((fun w => ((i' : ℝ), (j' : ℝ), w)) '' Set.Icc z ((m : ℝ) + 1)) ⊆
          gridObstacleNbhd P Q T i j k \ freeSpace3D A B b := by
        rintro _ ⟨w, hw, rfl⟩
        have hwIcc : w ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨hzm.le.trans hw.1, hw.2⟩
        exact ⟨hcell_nbhd w hwIcc,
          (hnotS_iff b hb1.1 hb1.2 w hwIcc).mpr (Or.inr (lt_of_lt_of_le hRb_z hw.1))⟩
      rw [hm1_cast] at h1_b
      exact gridObstacle_mem_of_preconnected A B b i j k
        (isPreconnected_Icc.image _
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
        hseg_b h1_b ⟨(m : ℝ) + 1, ⟨hzm1.le, le_rfl⟩, rfl⟩ ⟨z, ⟨le_rfl, hzm1.le⟩, rfl⟩

private theorem gridObstacle_obsRel_imp {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (hlo1 : 0 ≤ lo₁) (hlo12 : lo₁ ≤ lo₂) (hhi21 : hi₂ ≤ hi₁)
    (hbase : ∀ x ∈ syncDynBaseVals A B, ¬(lo₁ < x ∧ x < hi₁))
    (hord : ∀ b₁ ∈ syncDynTBranches A B lo₁, ∀ b₂ ∈ syncDynTBranches A B lo₁,
      OrderConstantOn (RadicalBranch.evalAt lo₁) b₁ b₂ lo₂ hi₂)
    {a b : ℝ} (ha : lo₂ < a ∧ a < hi₂) (hb : lo₂ < b ∧ b < hi₂)
    (i₁ i₂ : Fin (P + 1)) (j₁ j₂ : Fin (Q + 1)) (k₁ k₂ : Fin (T + 1))
    (hr : obsRel (gridObstacle A B a i₁ j₁ k₁) (gridObstacle A B a i₂ j₂ k₂)) :
    obsRel (gridObstacle A B b i₁ j₁ k₁) (gridObstacle A B b i₂ j₂ k₂) := by
  have hmem_sX := mem_syncDynBaseVals_sX A B
  have hmem_sY := mem_syncDynBaseVals_sY A B
  have hvtx_const := vtx_free_const A B hbase
  have hloc_const := loc_obs_const A B hlo1 hbase
  have hbranch_mem := mem_syncDynTBranches A B lo₁
  have ha1 : lo₁ < a ∧ a < hi₁ := ⟨lt_of_le_of_lt hlo12 ha.1, lt_of_lt_of_le ha.2 hhi21⟩
  have hb1 : lo₁ < b ∧ b < hi₁ := ⟨lt_of_le_of_lt hlo12 hb.1, lt_of_lt_of_le hb.2 hhi21⟩
  have hnb : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) {p : ℝ × ℝ × ℝ} {ε : ℝ},
      p ∈ gridObstacle A B ε i j k →
      (p.1 ∈ Set.Icc (0 : ℝ) P ∧ p.2.1 ∈ Set.Icc (0 : ℝ) Q ∧ p.2.2 ∈ Set.Icc (0 : ℝ) T) ∧
      (p.1 ∈ Set.Icc ((i : ℝ) - 1) ((i : ℝ) + 1) ∧
        p.2.1 ∈ Set.Icc ((j : ℝ) - 1) ((j : ℝ) + 1) ∧
        p.2.2 ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) := fun i j k _ _ hp =>
    mem_gridObstacleNbhd_iff.mp (gridObstacle_subset_nbhd A B _ i j k hp).1
  -- Derive `|k₁ - k₂| ≤ 2`, `i₁ - 2 ≤ i₂`, `j₂ ≤ j₁ + 2` from `hr`
  have hbounds : k₁.1 - 2 ≤ k₂.1 ∧ k₂.1 ≤ k₁.1 + 2 ∧ i₁.1 - 2 ≤ i₂.1 ∧ j₂.1 ≤ j₁.1 + 2 := by
    have hsep : ∀ (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) (c : ℝ),
        (∀ p ∈ gridObstacle A B a i₁ j₁ k₁, f p ≤ c) →
        (∀ q ∈ gridObstacle A B a i₂ j₂ k₂, c + 1 ≤ f q) →
        ∀ (_ : (gridObstacle A B a i₁ j₁ k₁).Nonempty)
          (_ : (gridObstacle A B a i₂ j₂ k₂).Nonempty),
        ¬IsPreconnected (gridObstacle A B a i₁ j₁ k₁ ∪ gridObstacle A B a i₂ j₂ k₂) := by
      intro f hf c h1 h2 ⟨p₀, hp₀⟩ ⟨q₀, hq₀⟩ hconn
      have hsub : gridObstacle A B a i₁ j₁ k₁ ∪ gridObstacle A B a i₂ j₂ k₂ ⊆
          {p | f p < c + 1 / 2} ∪ {p | c + 1 / 2 < f p} := by
        rintro p (hp | hq)
        · left; change f p < _; linarith [h1 p hp]
        · right; change _ < f p; linarith [h2 p hq]
      obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ (isOpen_Iio.preimage hf) (isOpen_Ioi.preimage hf)
        hsub ⟨p₀, Or.inl hp₀, by change f p₀ < _; linarith [h1 p₀ hp₀]⟩
        ⟨q₀, Or.inr hq₀, by change _ < f q₀; linarith [h2 q₀ hq₀]⟩
      exact lt_asymm (show f z < c + 1 / 2 from hz1) (show c + 1 / 2 < f z from hz2)
    have hkt : |(k₁.1 : ℝ) - (k₂.1 : ℝ)| ≤ 2 := by
      rcases obsRel_iff.mp hr with ⟨hA, hB, hconn⟩ | ⟨p, hp, q, hq, _, _, hpq⟩
      · rw [abs_le]; constructor <;> by_contra hlt <;> push Not at hlt
        · exact hsep (fun p => p.2.2) (continuous_snd.comp continuous_snd) ((k₁.1 : ℝ) + 1)
            (fun p hp => (hnb i₁ j₁ k₁ hp).2.2.2.2)
            (fun q hq => by
              have h1 := (hnb i₂ j₂ k₂ hq).2.2.2.1
              have hnat : k₁.1 + 3 ≤ k₂.1 := by
                have : (k₁.1 : ℝ) + 2 < (k₂.1 : ℝ) := by linarith
                exact_mod_cast (show (k₁.1 + 2 : ℕ) < k₂.1 by exact_mod_cast this)
              have : (k₁.1 : ℝ) + 3 ≤ (k₂.1 : ℝ) := by exact_mod_cast hnat
              linarith) hA hB hconn
        · have hnat : k₂.1 + 3 ≤ k₁.1 := by
            have : (k₂.1 : ℝ) + 2 < (k₁.1 : ℝ) := by linarith
            exact_mod_cast (show (k₂.1 + 2 : ℕ) < k₁.1 by exact_mod_cast this)
          have hk3 : (k₂.1 : ℝ) + 3 ≤ (k₁.1 : ℝ) := by exact_mod_cast hnat
          exact hsep (fun p => -p.2.2) (continuous_snd.comp continuous_snd).neg
            (-((k₁.1 : ℝ) - 1))
            (fun p hp => by linarith [(hnb i₁ j₁ k₁ hp).2.2.2.1])
            (fun q hq => by linarith [(hnb i₂ j₂ k₂ hq).2.2.2.2]) hA hB hconn
      · have hp1 := (hnb i₁ j₁ k₁ hp).2.2.2
        have hq1 := (hnb i₂ j₂ k₂ hq).2.2.2
        exact abs_le.mpr ⟨by linarith [hp1.2, hq1.1, hpq], by linarith [hp1.1, hq1.2, hpq]⟩
    have hix : (i₁.1 : ℝ) - 2 ≤ (i₂.1 : ℝ) := by
      rcases obsRel_iff.mp hr with ⟨hA, hB, hconn⟩ | ⟨p, hp, q, hq, hpx, _, _⟩
      · by_contra hlt; push Not at hlt
        have hnat : i₂.1 + 3 ≤ i₁.1 := by
          have : (i₂.1 : ℝ) + 2 < (i₁.1 : ℝ) := by linarith
          exact_mod_cast (show (i₂.1 + 2 : ℕ) < i₁.1 by exact_mod_cast this)
        have hi3 : (i₂.1 : ℝ) + 3 ≤ (i₁.1 : ℝ) := by exact_mod_cast hnat
        exact hsep (fun p => -p.1) continuous_fst.neg (-((i₁.1 : ℝ) - 1))
          (fun p hp => by linarith [(hnb i₁ j₁ k₁ hp).2.1.1])
          (fun q hq => by linarith [(hnb i₂ j₂ k₂ hq).2.1.2]) hA hB hconn
      · linarith [(hnb i₁ j₁ k₁ hp).2.1.1, (hnb i₂ j₂ k₂ hq).2.1.2]
    have hjy : (j₂.1 : ℝ) ≤ (j₁.1 : ℝ) + 2 := by
      rcases obsRel_iff.mp hr with ⟨hA, hB, hconn⟩ | ⟨p, hp, q, hq, _, hpy, _⟩
      · by_contra hlt; push Not at hlt
        have hnat : j₁.1 + 3 ≤ j₂.1 := by
          have : (j₁.1 : ℝ) + 2 < (j₂.1 : ℝ) := by linarith
          exact_mod_cast (show (j₁.1 + 2 : ℕ) < j₂.1 by exact_mod_cast this)
        have hj3 : (j₁.1 : ℝ) + 3 ≤ (j₂.1 : ℝ) := by exact_mod_cast hnat
        exact hsep (fun p => p.2.1) (continuous_fst.comp continuous_snd) ((j₁.1 : ℝ) + 1)
          (fun p hp => (hnb i₁ j₁ k₁ hp).2.2.1.2)
          (fun q hq => by linarith [(hnb i₂ j₂ k₂ hq).2.2.1.1]) hA hB hconn
      · linarith [(hnb i₁ j₁ k₁ hp).2.2.1.2, (hnb i₂ j₂ k₂ hq).2.2.1.1]
    have hk1 : (k₁.1 : ℝ) - 2 ≤ (k₂.1 : ℝ) := by linarith [(abs_le.mp hkt).2]
    have hk2 : (k₂.1 : ℝ) ≤ (k₁.1 : ℝ) + 2 := by linarith [(abs_le.mp hkt).1]
    have hk1n : k₁.1 - 2 ≤ k₂.1 := by
      by_cases h : 2 ≤ k₁.1
      · have : ((k₁.1 - 2 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by
          rw [Nat.cast_sub h, Nat.cast_ofNat]; exact hk1
        exact_mod_cast this
      · omega
    have hk2n : k₂.1 ≤ k₁.1 + 2 := by
      exact_mod_cast (show (k₂.1 : ℝ) ≤ ((k₁.1 + 2 : ℕ) : ℝ) by push_cast; exact hk2)
    have hixn : i₁.1 - 2 ≤ i₂.1 := by
      by_cases h : 2 ≤ i₁.1
      · have : ((i₁.1 - 2 : ℕ) : ℝ) ≤ (i₂.1 : ℝ) := by
          rw [Nat.cast_sub h, Nat.cast_ofNat]; exact hix
        exact_mod_cast this
      · omega
    have hjyn : j₂.1 ≤ j₁.1 + 2 := by
      exact_mod_cast (show (j₂.1 : ℝ) ≤ ((j₁.1 + 2 : ℕ) : ℝ) by push_cast; exact hjy)
    exact ⟨hk1n, hk2n, hixn, hjyn⟩
  -- Group I (strips): directly constant via `antiThreshold`
  by_cases hstripX : i₂.1 ≤ i₁.1 + 2
  · exact (antiThreshold_const_on
      (fun hle h => obsRel_mono (gridObstacle_anti A B hle i₁ j₁ k₁)
        (gridObstacle_anti A B hle i₂ j₂ k₂)
        (isPreconnected_gridObstacle A B _ i₁ j₁ k₁)
        (isPreconnected_gridObstacle A B _ i₂ j₂ k₂) h)
      hlo1 (hbase _ (hmem_sX i₁ i₂ j₁ j₂ k₁ k₂ hbounds.1 hbounds.2.1 hbounds.2.2.1 hstripX))
      ha1 hb1).mp hr
  · by_cases hstripY : j₁.1 - 2 ≤ j₂.1
    · exact (antiThreshold_const_on
        (fun hle h => obsRel_mono (gridObstacle_anti A B hle i₁ j₁ k₁)
          (gridObstacle_anti A B hle i₂ j₂ k₂)
          (isPreconnected_gridObstacle A B _ i₁ j₁ k₁)
          (isPreconnected_gridObstacle A B _ i₂ j₂ k₂) h)
        hlo1 (hbase _ (hmem_sY i₁ i₂ j₁ j₂ k₁ k₂ hbounds.1 hbounds.2.1 hstripY hbounds.2.2.2))
        ha1 hb1).mp hr
    · -- Group II: `i₁ + 3 ≤ i₂` and `j₂ + 3 ≤ j₁`
      have hi3 : i₁.1 + 3 ≤ i₂.1 := by omega
      have hj3 : j₂.1 + 3 ≤ j₁.1 := by omega
      by_cases hk0 : k₁ = k₂
      · subst hk0
        obtain ⟨hne1, hne2⟩ := obsRel_nonempty hr
        have hnf1 : ((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)) ∉ freeSpace3D A B b := fun hF =>
          (gridObstacle_nonempty_iff A B a i₁ j₁ k₁).mp hne1
            ((hvtx_const i₁ j₁ k₁ ha1 hb1).mpr hF)
        have hnf2 : ((i₂ : ℝ), (j₂ : ℝ), (k₁ : ℝ)) ∉ freeSpace3D A B b := fun hF =>
          (gridObstacle_nonempty_iff A B a i₂ j₂ k₁).mp hne2
            ((hvtx_const i₂ j₂ k₁ ha1 hb1).mpr hF)
        exact obsRel_iff.mpr (Or.inr ⟨((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)),
          mem_gridObstacle_self A B b i₁ j₁ k₁ hnf1,
          ((i₂ : ℝ), (j₂ : ℝ), (k₁ : ℝ)), mem_gridObstacle_self A B b i₂ j₂ k₁ hnf2,
          Nat.cast_le.mpr (by omega), Nat.cast_le.mpr (by omega), rfl⟩)
      · -- `k₁ ≠ k₂`, so `0 < T` and `obsRel` is pure `t`-overlap
        have hTpos : 0 < T := by
          by_contra h0; push Not at h0
          have hT0 : T = 0 := by omega
          subst hT0; exact hk0 (Fin.ext (by omega))
        have hov_a : ∃ p ∈ gridObstacle A B a i₁ j₁ k₁,
            ∃ q ∈ gridObstacle A B a i₂ j₂ k₂, p.2.2 = q.2.2 := by
          rcases obsRel_iff.mp hr with ⟨hA, hB, hconn⟩ | ⟨p, hp, q, hq, _, _, hpq⟩
          · exfalso
            have hixR : (i₁.1 : ℝ) + 3 ≤ (i₂.1 : ℝ) := by exact_mod_cast hi3
            have hsub : gridObstacle A B a i₁ j₁ k₁ ∪ gridObstacle A B a i₂ j₂ k₂ ⊆
                {p | p.1 < (i₁.1 : ℝ) + 3 / 2} ∪ {p | (i₁.1 : ℝ) + 3 / 2 < p.1} := by
              rintro p (hp | hq)
              · left; change p.1 < _; linarith [(hnb i₁ j₁ k₁ hp).2.1.2]
              · right; change _ < p.1; linarith [(hnb i₂ j₂ k₂ hq).2.1.1]
            obtain ⟨p₀, hp₀⟩ := hA; obtain ⟨q₀, hq₀⟩ := hB
            obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ (isOpen_Iio.preimage continuous_fst)
              (isOpen_Ioi.preimage continuous_fst) hsub
              ⟨p₀, Or.inl hp₀, by change p₀.1 < _; linarith [(hnb i₁ j₁ k₁ hp₀).2.1.2]⟩
              ⟨q₀, Or.inr hq₀, by change _ < q₀.1; linarith [(hnb i₂ j₂ k₂ hq₀).2.1.1]⟩
            exact lt_asymm (show z.1 < (i₁.1 : ℝ) + 3 / 2 from hz1)
              (show (i₁.1 : ℝ) + 3 / 2 < z.1 from hz2)
          · exact ⟨p, hp, q, hq, hpq⟩
        obtain ⟨⟨x₁, y₁, t⟩, hp1, ⟨x₂, y₂, t'⟩, hp2, htt⟩ := hov_a
        dsimp only at htt; subst htt
        -- Snap both points to `t`-edges at the shared timestamp `t`
        obtain ⟨i₁', j₁', hi1'_bd, hj1'_bd, hsnap1⟩ :=
          gridObstacle_snap_xy A B a i₁ j₁ k₁ hp1
        obtain ⟨i₂', j₂', hi2'_bd, hj2'_bd, hsnap2⟩ :=
          gridObstacle_snap_xy A B a i₂ j₂ k₂ hp2
        have hnb1 := hnb i₁ j₁ k₁ hsnap1
        have hnb2 := hnb i₂ j₂ k₂ hsnap2
        have hi1_w3 : i₁.1 - 1 ≤ i₁'.1 ∧ i₁'.1 ≤ i₁.1 + 1 := by
          have habs := abs_le.mp hi1'_bd
          refine ⟨?_, ?_⟩
          · by_cases h : 1 ≤ i₁.1
            · have : ((i₁.1 - 1 : ℕ) : ℝ) ≤ (i₁'.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_one]; linarith
              exact_mod_cast this
            · omega
          · exact_mod_cast (show (i₁'.1 : ℝ) ≤ ((i₁.1 + 1 : ℕ) : ℝ) by push_cast; linarith)
        have hj1_w3 : j₁.1 - 1 ≤ j₁'.1 ∧ j₁'.1 ≤ j₁.1 + 1 := by
          have habs := abs_le.mp hj1'_bd
          refine ⟨?_, ?_⟩
          · by_cases h : 1 ≤ j₁.1
            · have : ((j₁.1 - 1 : ℕ) : ℝ) ≤ (j₁'.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_one]; linarith
              exact_mod_cast this
            · omega
          · exact_mod_cast (show (j₁'.1 : ℝ) ≤ ((j₁.1 + 1 : ℕ) : ℝ) by push_cast; linarith)
        have hi2_w3 : i₂.1 - 1 ≤ i₂'.1 ∧ i₂'.1 ≤ i₂.1 + 1 := by
          have habs := abs_le.mp hi2'_bd
          refine ⟨?_, ?_⟩
          · by_cases h : 1 ≤ i₂.1
            · have : ((i₂.1 - 1 : ℕ) : ℝ) ≤ (i₂'.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_one]; linarith
              exact_mod_cast this
            · omega
          · exact_mod_cast (show (i₂'.1 : ℝ) ≤ ((i₂.1 + 1 : ℕ) : ℝ) by push_cast; linarith)
        have hj2_w3 : j₂.1 - 1 ≤ j₂'.1 ∧ j₂'.1 ≤ j₂.1 + 1 := by
          have habs := abs_le.mp hj2'_bd
          refine ⟨?_, ?_⟩
          · by_cases h : 1 ≤ j₂.1
            · have : ((j₂.1 - 1 : ℕ) : ℝ) ≤ (j₂'.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_one]; linarith
              exact_mod_cast this
            · omega
          · exact_mod_cast (show (j₂'.1 : ℝ) ≤ ((j₂.1 + 1 : ℕ) : ℝ) by push_cast; linarith)
        have hi_le : (i₁' : ℝ) ≤ (i₂' : ℝ) := Nat.cast_le.mpr (by omega)
        have hj_le : (j₂' : ℝ) ≤ (j₁' : ℝ) := Nat.cast_le.mpr (by omega)
        obtain ⟨m, hmT, htm0, htm1⟩ := exists_unit_cell hTpos hnb1.1.2.2
        by_cases hstrict : (m : ℝ) < t ∧ t < (m : ℝ) + 1
        · -- Non-integer `t ∈ (m, m+1)`: unique cell `ke = ⟨m, hmT⟩` lies in BOTH neighborhoods
          let ke : Fin T := ⟨m, hmT⟩
          have hke_w3 : ∀ (k : Fin (T + 1)), t ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1) →
              (k.1 - 1 ≤ ke.castSucc.1 ∧ ke.castSucc.1 ≤ k.1 + 1) ∧
              (k.1 - 1 ≤ ke.succ.1 ∧ ke.succ.1 ≤ k.1 + 1) := by
            intro k htk
            have h1 : (k.1 : ℝ) - 1 < (m : ℝ) + 1 := by linarith [htk.1, hstrict.2]
            have h2 : (m : ℝ) < (k.1 : ℝ) + 1 := by linarith [htk.2, hstrict.1]
            have hn1 : k.1 < m + 2 := by
              exact_mod_cast (show (k.1 : ℝ) < ((m + 2 : ℕ) : ℝ) by push_cast; linarith)
            have hn2 : m < k.1 + 1 := by
              exact_mod_cast (show (m : ℝ) < ((k.1 + 1 : ℕ) : ℝ) by push_cast; linarith)
            exact ⟨⟨by dsimp only [ke, Fin.val_castSucc]; omega,
                by dsimp only [ke, Fin.val_castSucc]; omega⟩,
              ⟨by dsimp only [ke, Fin.val_succ]; omega,
                by dsimp only [ke, Fin.val_succ]; omega⟩⟩
          have hke1 := hke_w3 k₁ hnb1.2.2.2
          have hke2 := hke_w3 k₂ hnb2.2.2.2
          -- Classify a side `(i, j, k, i', j')` on cell `ke` into full / left / right
          -- Combine side 1 and side 2 to produce a shared `z ∈ (m, m+1)` at `b`
          have hs1 := tEdge_side_classify A B hlo1 hbase ha1 hb1 hmT htm0 htm1
            i₁ i₁' j₁ j₁' k₁ hi1_w3.1 hi1_w3.2 hj1_w3.1 hj1_w3.2
            hke1.1.1 hke1.1.2 hke1.2.1 hke1.2.2 hsnap1
          have hs2 := tEdge_side_classify A B hlo1 hbase ha1 hb1 hmT htm0 htm1
            i₂ i₂' j₂ j₂' k₂ hi2_w3.1 hi2_w3.2 hj2_w3.1 hj2_w3.2
            hke2.1.1 hke2.1.2 hke2.2.1 hke2.2.2 hsnap2
          have hmk : ∀ z : ℝ, ((i₁' : ℝ), (j₁' : ℝ), z) ∈ gridObstacle A B b i₁ j₁ k₁ →
              ((i₂' : ℝ), (j₂' : ℝ), z) ∈ gridObstacle A B b i₂ j₂ k₂ →
              obsRel (gridObstacle A B b i₁ j₁ k₁) (gridObstacle A B b i₂ j₂ k₂) := fun z h1 h2 =>
            obsRel_iff.mpr (Or.inr ⟨((i₁' : ℝ), (j₁' : ℝ), z), h1,
              ((i₂' : ℝ), (j₂' : ℝ), z), h2, hi_le, hj_le, rfl⟩)
          rcases hs1 with hF1 | ⟨htL1, hmL1, hL1⟩ | ⟨htR1, hR1m, hR1⟩
          · rcases hs2 with hF2 | ⟨_, hmL2, hL2⟩ | ⟨_, hR2m, hR2⟩
            · exact hmk ((m : ℝ) + 1 / 2) (hF1 _ ⟨by linarith, by linarith⟩)
                (hF2 _ ⟨by linarith, by linarith⟩)
            · set hiM := min ((m : ℝ) + 1)
                ((segLeftBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b)
              have hlt : (m : ℝ) < hiM := lt_min (by linarith) hmL2
              set z := ((m : ℝ) + hiM) / 2
              have hz1 : (m : ℝ) < z := by dsimp only [z]; linarith
              have hzM : z < hiM := by dsimp only [z]; linarith
              exact hmk z (hF1 z ⟨hz1, lt_of_lt_of_le hzM (min_le_left _ _)⟩)
                (hL2 z hz1 (lt_of_lt_of_le hzM (min_le_right _ _))
                  (lt_of_lt_of_le hzM (min_le_left _ _)))
            · set loM := max (m : ℝ) ((segRightBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b)
              have hlt : loM < (m : ℝ) + 1 := max_lt (by linarith) hR2m
              set z := (loM + ((m : ℝ) + 1)) / 2
              have hzM : loM < z := by dsimp only [z]; linarith
              have hz2 : z < (m : ℝ) + 1 := by dsimp only [z]; linarith
              exact hmk z (hF1 z ⟨lt_of_le_of_lt (le_max_left _ _) hzM, hz2⟩)
                (hR2 z (lt_of_le_of_lt (le_max_left _ _) hzM)
                  (lt_of_le_of_lt (le_max_right _ _) hzM) hz2)
          · rcases hs2 with hF2 | ⟨_, hmL2, hL2⟩ | ⟨htR2, hR2m, hR2⟩
            · set hiM := min ((m : ℝ) + 1)
                ((segLeftBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b)
              have hlt : (m : ℝ) < hiM := lt_min (by linarith) hmL1
              set z := ((m : ℝ) + hiM) / 2
              have hz1 : (m : ℝ) < z := by dsimp only [z]; linarith
              have hzM : z < hiM := by dsimp only [z]; linarith
              exact hmk z
                (hL1 z hz1 (lt_of_lt_of_le hzM (min_le_right _ _))
                  (lt_of_lt_of_le hzM (min_le_left _ _)))
                (hF2 z ⟨hz1, lt_of_lt_of_le hzM (min_le_left _ _)⟩)
            · set hiM := min ((m : ℝ) + 1) (min
                ((segLeftBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b)
                ((segLeftBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b))
              have hm_lt : (m : ℝ) < hiM := lt_min (by linarith) (lt_min hmL1 hmL2)
              set z := ((m : ℝ) + hiM) / 2
              have hz1 : (m : ℝ) < z := by dsimp only [z]; linarith
              have hz2 : z < hiM := by dsimp only [z]; linarith
              exact hmk z
                (hL1 z hz1 (lt_of_lt_of_le hz2 ((min_le_right _ _).trans (min_le_left _ _)))
                  (lt_of_lt_of_le hz2 (min_le_left _ _)))
                (hL2 z hz1 (lt_of_lt_of_le hz2 ((min_le_right _ _).trans (min_le_right _ _)))
                  (lt_of_lt_of_le hz2 (min_le_left _ _)))
            · -- Cross comparison `R₂(a) < t < L₁(a) → R₂(b) < L₁(b)` via `hord`!
              have hlt_a : (segRightBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ a <
                  (segLeftBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                    (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ a := lt_trans htR2 htL1
              have hord12 := hord _ (hbranch_mem i₂' j₂' ke).2 _ (hbranch_mem i₁' j₁' ke).1
              rw [orderConstantOn_iff] at hord12
              have hlt_b : (segRightBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b <
                  (segLeftBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                    (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b := by
                rcases hord12 with h | h | h
                · exact h b hb.1 hb.2
                · exact absurd (h a ha.1 ha.2) (not_lt.mpr hlt_a.le)
                · exact absurd (h a ha.1 ha.2) hlt_a.ne
              set loM := max (m : ℝ) ((segRightBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b)
              set hiM := min ((m : ℝ) + 1) ((segLeftBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b)
              have hgap : loM < hiM :=
                max_lt (lt_min (by linarith) hmL1) (lt_min hR2m hlt_b)
              set z := (loM + hiM) / 2
              have hlo_z : loM < z := by dsimp only [z]; linarith
              have hz_hi : z < hiM := by dsimp only [z]; linarith
              exact hmk z
                (hL1 z (lt_of_le_of_lt (le_max_left _ _) hlo_z)
                  (lt_of_lt_of_le hz_hi (min_le_right _ _))
                  (lt_of_lt_of_le hz_hi (min_le_left _ _)))
                (hR2 z (lt_of_le_of_lt (le_max_left _ _) hlo_z)
                  (lt_of_le_of_lt (le_max_right _ _) hlo_z)
                  (lt_of_lt_of_le hz_hi (min_le_left _ _)))
          · rcases hs2 with hF2 | ⟨htL2, hmL2, hL2⟩ | ⟨_, hR2m, hR2⟩
            · set loM := max (m : ℝ) ((segRightBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b)
              have hlt : loM < (m : ℝ) + 1 := max_lt (by linarith) hR1m
              set z := (loM + ((m : ℝ) + 1)) / 2
              have hzM : loM < z := by dsimp only [z]; linarith
              have hz2 : z < (m : ℝ) + 1 := by dsimp only [z]; linarith
              exact hmk z
                (hR1 z (lt_of_le_of_lt (le_max_left _ _) hzM)
                  (lt_of_le_of_lt (le_max_right _ _) hzM) hz2)
                (hF2 z ⟨lt_of_le_of_lt (le_max_left _ _) hzM, hz2⟩)
            · -- Cross comparison `R₁(a) < t < L₂(a) → R₁(b) < L₂(b)` via `hord`!
              have hlt_a : (segRightBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ a <
                  (segLeftBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                    (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ a := lt_trans htR1 htL2
              have hord12 := hord _ (hbranch_mem i₁' j₁' ke).2 _ (hbranch_mem i₂' j₂' ke).1
              rw [orderConstantOn_iff] at hord12
              have hlt_b : (segRightBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b <
                  (segLeftBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                    (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b := by
                rcases hord12 with h | h | h
                · exact h b hb.1 hb.2
                · exact absurd (h a ha.1 ha.2) (not_lt.mpr hlt_a.le)
                · exact absurd (h a ha.1 ha.2) hlt_a.ne
              set loM := max (m : ℝ) ((segRightBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b)
              set hiM := min ((m : ℝ) + 1) ((segLeftBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b)
              have hgap : loM < hiM :=
                max_lt (lt_min (by linarith) hmL2) (lt_min hR1m hlt_b)
              set z := (loM + hiM) / 2
              have hlo_z : loM < z := by dsimp only [z]; linarith
              have hz_hi : z < hiM := by dsimp only [z]; linarith
              exact hmk z
                (hR1 z (lt_of_le_of_lt (le_max_left _ _) hlo_z)
                  (lt_of_le_of_lt (le_max_right _ _) hlo_z)
                  (lt_of_lt_of_le hz_hi (min_le_left _ _)))
                (hL2 z (lt_of_le_of_lt (le_max_left _ _) hlo_z)
                  (lt_of_lt_of_le hz_hi (min_le_right _ _))
                  (lt_of_lt_of_le hz_hi (min_le_left _ _)))
            · set loM := max (m : ℝ) (max
                ((segRightBranch (m : ℝ) (tEdgeP0 A B i₁' j₁' ke)
                  (tEdgeV A B i₁' j₁' ke) (0 : E) lo₁).evalAt lo₁ b)
                ((segRightBranch (m : ℝ) (tEdgeP0 A B i₂' j₂' ke)
                  (tEdgeV A B i₂' j₂' ke) (0 : E) lo₁).evalAt lo₁ b))
              have hlo_lt : loM < (m : ℝ) + 1 :=
                max_lt (by linarith) (max_lt hR1m hR2m)
              set z := (loM + ((m : ℝ) + 1)) / 2
              have hz1 : loM < z := by dsimp only [z]; linarith
              have hz2 : z < (m : ℝ) + 1 := by dsimp only [z]; linarith
              exact hmk z
                (hR1 z (lt_of_le_of_lt (le_max_left _ _) hz1)
                  (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz1) hz2)
                (hR2 z (lt_of_le_of_lt (le_max_left _ _) hz1)
                  (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz1) hz2)
        · -- Integer timestamp `t = kt`: directly invariant via `hloc_const`!
          have hint : ∃ kt : Fin (T + 1), t = (kt.1 : ℝ) := by
            rcases eq_or_lt_of_le htm0 with rfl | h1
            · exact ⟨⟨m, Nat.lt_succ_of_lt hmT⟩, rfl⟩
            · have h2 : t = (m : ℝ) + 1 := by
                by_contra hne; exact hstrict ⟨h1, lt_of_le_of_ne htm1 hne⟩
              exact ⟨⟨m + 1, Nat.succ_lt_succ hmT⟩, by dsimp only; push_cast; exact h2⟩
          obtain ⟨kt, rfl⟩ := hint
          have hkt1_lo : k₁.1 - 1 ≤ kt.1 := by
            by_cases h : 1 ≤ k₁.1
            · have : ((k₁.1 - 1 : ℕ) : ℝ) ≤ (kt.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_one]; exact hnb1.2.2.2.1
              exact_mod_cast this
            · omega
          have hkt1_hi : kt.1 ≤ k₁.1 + 1 := by
            exact_mod_cast (show (kt.1 : ℝ) ≤ ((k₁.1 + 1 : ℕ) : ℝ) by
              push_cast; exact hnb1.2.2.2.2)
          have hkt2_lo : k₂.1 - 1 ≤ kt.1 := by
            by_cases h : 1 ≤ k₂.1
            · have : ((k₂.1 - 1 : ℕ) : ℝ) ≤ (kt.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_one]; exact hnb2.2.2.2.1
              exact_mod_cast this
            · omega
          have hkt2_hi : kt.1 ≤ k₂.1 + 1 := by
            exact_mod_cast (show (kt.1 : ℝ) ≤ ((k₂.1 + 1 : ℕ) : ℝ) by
              push_cast; exact hnb2.2.2.2.2)
          have h1b := (hloc_const i₁ i₁' j₁ j₁' k₁ kt hi1_w3.1 hi1_w3.2 hj1_w3.1 hj1_w3.2
            hkt1_lo hkt1_hi ha1 hb1).mp hsnap1
          have h2b := (hloc_const i₂ i₂' j₂ j₂' k₂ kt hi2_w3.1 hi2_w3.2 hj2_w3.1 hj2_w3.2
            hkt2_lo hkt2_hi ha1 hb1).mp hsnap2
          exact obsRel_iff.mpr (Or.inr ⟨((i₁' : ℝ), (j₁' : ℝ), (kt : ℝ)), h1b,
            ((i₂' : ℝ), (j₂' : ℝ), (kt : ℝ)), h2b, hi_le, hj_le, rfl⟩)


/-- Key invariance lemma: on any open interval `(lo₂, hi₂) ⊆ (lo₁, hi₁)` (`0 ≤ lo₁`) disjoint from
`syncDynBaseVals A B` on which all `syncDynTBranches A B lo₁` are `OrderConstantOn`,
`obsRelTrans (gridObstacleCover A B ε).all d u` is constant. -/
theorem obsRelTrans_const_on_interval {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (hlo1 : 0 ≤ lo₁) (hlo12 : lo₁ ≤ lo₂) (hhi21 : hi₂ ≤ hi₁)
    (hbase : ∀ x ∈ syncDynBaseVals A B, ¬(lo₁ < x ∧ x < hi₁))
    (hord : ∀ b₁ ∈ syncDynTBranches A B lo₁, ∀ b₂ ∈ syncDynTBranches A B lo₁,
      OrderConstantOn (RadicalBranch.evalAt lo₁) b₁ b₂ lo₂ hi₂)
    {ε₁ ε₂ : ℝ} (hε1 : lo₂ < ε₁ ∧ ε₁ < hi₂) (hε2 : lo₂ < ε₂ ∧ ε₂ < hi₂) :
    obsRelTrans (gridObstacleCover A B ε₁).all (obsD P Q) (obsU P Q) ↔
    obsRelTrans (gridObstacleCover A B ε₂).all (obsD P Q) (obsU P Q) := by
  have hbndD_const : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) {a b : ℝ},
      lo₁ < a ∧ a < hi₁ → lo₁ < b ∧ b < hi₁ →
      (obsRel (obsD P Q) (gridObstacle A B a i j k) ↔
        obsRel (obsD P Q) (gridObstacle A B b i j k)) := fun i j k a b ha hb =>
    antiThreshold_const_on
      (fun hle hr => obsRel_mono le_rfl (gridObstacle_anti A B hle i j k)
        (obsD_preconnected P Q) (isPreconnected_gridObstacle A B _ i j k) hr)
      hlo1 (hbase _ (mem_syncDynBaseVals_bndD A B i j k)) ha hb
  have hbndU_const : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) {a b : ℝ},
      lo₁ < a ∧ a < hi₁ → lo₁ < b ∧ b < hi₁ →
      (obsRel (gridObstacle A B a i j k) (obsU P Q) ↔
        obsRel (gridObstacle A B b i j k) (obsU P Q)) := fun i j k a b ha hb =>
    antiThreshold_const_on
      (fun hle hr => obsRel_mono (gridObstacle_anti A B hle i j k) le_rfl
        (isPreconnected_gridObstacle A B _ i j k) (obsU_preconnected P Q) hr)
      hlo1 (hbase _ (mem_syncDynBaseVals_bndU A B i j k)) ha hb
  have hgrid_imp := @gridObstacle_obsRel_imp E _ _ P Q T A B lo₁ hi₁ lo₂ hi₂
    hlo1 hlo12 hhi21 hbase hord
  -- Lift single-step invariance to `obsRelTrans C.all d u` in both directions
  have htrans_imp : ∀ {a b : ℝ}, lo₂ < a ∧ a < hi₂ → lo₂ < b ∧ b < hi₂ →
      obsRelTrans (gridObstacleCover A B a).all (obsD P Q) (obsU P Q) →
      obsRelTrans (gridObstacleCover A B b).all (obsD P Q) (obsU P Q) := by
    intro a b ha hb htr
    have ha1 : lo₁ < a ∧ a < hi₁ := ⟨lt_of_le_of_lt hlo12 ha.1, lt_of_lt_of_le ha.2 hhi21⟩
    have hb1 : lo₁ < b ∧ b < hi₁ := ⟨lt_of_le_of_lt hlo12 hb.1, lt_of_lt_of_le hb.2 hhi21⟩
    have hind : (obsU P Q = obsD P Q) ∨
        (∃ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)),
          obsU P Q = gridObstacle A B a i j k ∧
          obsRelTrans (gridObstacleCover A B b).all (obsD P Q) (gridObstacle A B b i j k)) ∨
        obsRelTrans (gridObstacleCover A B b).all (obsD P Q) (obsU P Q) := by
      refine obsRelTrans_tail_induction_on
        (P := fun s => (s = obsD P Q) ∨
          (∃ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)),
            s = gridObstacle A B a i j k ∧
            obsRelTrans (gridObstacleCover A B b).all (obsD P Q) (gridObstacle A B b i j k)) ∨
          obsRelTrans (gridObstacleCover A B b).all (obsD P Q) (obsU P Q)) htr ?_ ?_
      · intro y h1
        rcases obsRelOn_iff.mp h1 with ⟨_, hy_all, hrel⟩
        rw [(gridObstacleCover A B a).mem_all_iff, gridObstacleCover_inner_eq] at hy_all
        rcases hy_all with rfl | rfl | ⟨⟨i, j, k⟩, rfl⟩
        · exact absurd hrel (not_obsRel_obsD_obsU P Q)
        · exact Or.inl rfl
        · right; left
          refine ⟨i, j, k, rfl, obsRelTrans_single (obsRelOn_iff.mpr
            ⟨by simpa only [ObsNode.toSet_nodeD] using ObsNode.toSet_mem_all A B b .nodeD,
              by simpa only [ObsNode.toSet_grid] using ObsNode.toSet_mem_all A B b (.grid i j k),
              (hbndD_const i j k ha1 hb1).mp hrel⟩)⟩
      · intro y z _ hyz ih
        rcases obsRelOn_iff.mp hyz with ⟨_, hz_all, hrel⟩
        rw [(gridObstacleCover A B a).mem_all_iff, gridObstacleCover_inner_eq] at hz_all
        rcases ih with rfl | ⟨i₁, j₁, k₁, rfl, htr1⟩ | hU
        · rcases hz_all with rfl | rfl | ⟨⟨i, j, k⟩, rfl⟩
          · exact absurd hrel (not_obsRel_obsD_obsU P Q)
          · exact Or.inl rfl
          · right; left
            refine ⟨i, j, k, rfl, obsRelTrans_single (obsRelOn_iff.mpr
              ⟨by simpa only [ObsNode.toSet_nodeD] using ObsNode.toSet_mem_all A B b .nodeD,
                by simpa only [ObsNode.toSet_grid] using ObsNode.toSet_mem_all A B b (.grid i j k),
                (hbndD_const i j k ha1 hb1).mp hrel⟩)⟩
        · rcases hz_all with rfl | rfl | ⟨⟨i₂, j₂, k₂⟩, rfl⟩
          · right; right
            exact obsRelTrans_tail htr1 (obsRelOn_iff.mpr
              ⟨by simpa only [ObsNode.toSet_grid] using
                  ObsNode.toSet_mem_all A B b (.grid i₁ j₁ k₁),
                by simpa only [ObsNode.toSet_nodeU] using ObsNode.toSet_mem_all A B b .nodeU,
                (hbndU_const i₁ j₁ k₁ ha1 hb1).mp hrel⟩)
          · exact Or.inl rfl
          · right; left
            refine ⟨i₂, j₂, k₂, rfl, obsRelTrans_tail htr1 (obsRelOn_iff.mpr
              ⟨by simpa only [ObsNode.toSet_grid] using
                  ObsNode.toSet_mem_all A B b (.grid i₁ j₁ k₁),
                by simpa only [ObsNode.toSet_grid] using
                  ObsNode.toSet_mem_all A B b (.grid i₂ j₂ k₂),
                hgrid_imp ha hb i₁ i₂ j₁ j₂ k₁ k₂ hrel⟩)⟩
        · exact Or.inr (Or.inr hU)
    rcases hind with h1 | ⟨i, j, k, h2, _⟩ | hU
    · exact absurd h1.symm (obsD_ne_obsU P Q)
    · exfalso
      have hmem : ((-1 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ obsU P Q :=
        mem_obsU_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
      rw [h2] at hmem
      have hnb0 := mem_gridObstacleNbhd_iff.mp (gridObstacle_subset_nbhd A B a i j k hmem).1
      linarith [hnb0.1.1.1]
    · exact hU
  exact ⟨htrans_imp hε1 hε2, htrans_imp hε2 hε1⟩


end SyncDynCritical

end Papers.arxiv_1507_03819
