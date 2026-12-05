module

public import Papers.arxiv_1508_00403.Basic

/-!
# Undirected Binary De Bruijn Graphs: $1$-Identifiability (`arXiv:1508.00403v1`, Section 3)

Formalizes Section 3 of Victoria Horan's preprint
*"On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs"* (`arXiv:1508.00403v1`),
establishing that the undirected binary de Bruijn graph `deBruijnGraph (Fin 2) n` (and hence
`deBruijnGraph α n` for any finite two-letter alphabet `α`) is $1$-identifiable for every `n ≥ 3`,
alongside the explicit minimum $1$-identifying code of cardinality `4` on `deBruijnGraph (Fin 2) 3`
and the `n = 2` twin witness showing sharpness of `3 ≤ n`.

## Main declarations

* `Papers.arxiv_1508_00403.binaryThreeIdentCode`,
  `Papers.arxiv_1508_00403.binaryThreeIdentCode_def`,
  `Papers.arxiv_1508_00403.binaryThreeIdentCode_card`:
  the explicit code `{001, 010, 011, 101}` of cardinality `4` in `DeBruijnVertex (Fin 2) 3`.
* `Papers.arxiv_1508_00403.isBallIdentifyingCode_binaryThreeIdentCode`,
  `Papers.arxiv_1508_00403.isBallIdentifiable_binary_three_one`,
  `Papers.arxiv_1508_00403.ballIdentCodeNum_binary_three_one`:
  proof that `binaryThreeIdentCode` is a $1$-identifying code in `deBruijnGraph (Fin 2) 3`,
  establishing $1$-identifiability and the exact identifying code number `4`.
* `Papers.arxiv_1508_00403.hasTTwins_binary_two_one`,
  `Papers.arxiv_1508_00403.not_isBallIdentifiable_binary_two_one`:
  sharpness witness at `n = 2` via the $1$-twins `[0, 1]` and `[1, 0]` in
  `deBruijnGraph (Fin 2) 2`.
* `Papers.arxiv_1508_00403.deBruijnGraph_two_isBallIdentifiable_one`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_one_of_card_two`:
  Theorem 3.1 proving `(deBruijnGraph (Fin 2) n).IsBallIdentifiable 1` for all `3 ≤ n`,
  and its transport to arbitrary finite two-letter alphabets.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:1508.00403v1`):
* Minimum $1$-identifying code $\{001, 010, 011, 101\}$ on $\mathcal{B}(2, 3)$:
  `binaryThreeIdentCode`, `binaryThreeIdentCode_card`, `isBallIdentifyingCode_binaryThreeIdentCode`,
  `isBallIdentifiable_binary_three_one`, `ballIdentCodeNum_binary_three_one`.
* Sharpness at $n = 2$: `hasTTwins_binary_two_one`, `not_isBallIdentifiable_binary_two_one`.
* Theorem 3.1 ("For $n \geq 3$, the graph $\mathcal{B}(2, n)$ is identifiable"):
  `deBruijnGraph_two_isBallIdentifiable_one`, `deBruijnGraph_isBallIdentifiable_one_of_card_two`.

## Formalization notes

None for Theorem 3.1 or the $n = 3$ minimum identifying code $\{001, 010, 011, 101\}$.
The preprint's $n \ge 4$ case split contains minor boundary slips at $n = 4$ in Case 1(a) and
Case 2(a), avoided by the direct proof formalized here; see `README.md` (`## Formalization Notes`)
and `Papers/arxiv_1508_00403/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1508_00403

section BinaryThreeCode

/-- Explicit minimum `1`-identifying code `{001, 010, 011, 101}` in `deBruijnGraph (Fin 2) 3`. -/
def binaryThreeIdentCode : Finset (DeBruijnVertex (Fin 2) 3) :=
  { DeBruijnVertex.mk ([0, 0, 1] : List (Fin 2)) rfl,
    DeBruijnVertex.mk ([0, 1, 0] : List (Fin 2)) rfl,
    DeBruijnVertex.mk ([0, 1, 1] : List (Fin 2)) rfl,
    DeBruijnVertex.mk ([1, 0, 1] : List (Fin 2)) rfl }

/-- Definitional expansion of `binaryThreeIdentCode`. -/
lemma binaryThreeIdentCode_def :
    binaryThreeIdentCode =
      { DeBruijnVertex.mk ([0, 0, 1] : List (Fin 2)) rfl,
        DeBruijnVertex.mk ([0, 1, 0] : List (Fin 2)) rfl,
        DeBruijnVertex.mk ([0, 1, 1] : List (Fin 2)) rfl,
        DeBruijnVertex.mk ([1, 0, 1] : List (Fin 2)) rfl } :=
  rfl

/-- The explicit `1`-identifying code `binaryThreeIdentCode` has cardinality `4`. -/
theorem binaryThreeIdentCode_card : binaryThreeIdentCode.card = 4 := by
  decide

private def binaryThreeBallInter (x : DeBruijnVertex (Fin 2) 3) :
    Finset (DeBruijnVertex (Fin 2) 3) :=
  binaryThreeIdentCode.filter fun v ↦ v = x ∨ DeBruijnAdj x v ∨ DeBruijnAdj v x

private lemma coe_binaryThreeBallInter (x : DeBruijnVertex (Fin 2) 3) :
    (binaryThreeBallInter x : Set (DeBruijnVertex (Fin 2) 3)) =
      (deBruijnGraph (Fin 2) 3).metricBall x 1 ∩
        (binaryThreeIdentCode : Set (DeBruijnVertex (Fin 2) 3)) := by
  ext v
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_inter_iff,
    binaryThreeBallInter, mem_metricBall_one_deBruijnGraph_iff, and_comm]

/-- `binaryThreeIdentCode` is a `1`-identifying code of `deBruijnGraph (Fin 2) 3`. -/
theorem isBallIdentifyingCode_binaryThreeIdentCode :
    (deBruijnGraph (Fin 2) 3).IsBallIdentifyingCode 1
      (binaryThreeIdentCode : Set (DeBruijnVertex (Fin 2) 3)) := by
  have hne : ∀ x : DeBruijnVertex (Fin 2) 3, (binaryThreeBallInter x).Nonempty := by decide
  have hinj : ∀ x y : DeBruijnVertex (Fin 2) 3,
      x ≠ y → binaryThreeBallInter x ≠ binaryThreeBallInter y := by decide
  rw [SimpleGraph.isBallIdentifyingCode_iff]
  refine ⟨fun x ↦ ?_, fun x y hxy heq ↦ ?_⟩
  · rw [← coe_binaryThreeBallInter x]
    exact Finset.coe_nonempty.mpr (hne x)
  · apply hinj x y hxy
    rw [← Finset.coe_inj, coe_binaryThreeBallInter x, coe_binaryThreeBallInter y, heq]

/-- `deBruijnGraph (Fin 2) 3` is `1`-identifiable. -/
theorem isBallIdentifiable_binary_three_one : (deBruijnGraph (Fin 2) 3).IsBallIdentifiable 1 :=
  ⟨binaryThreeIdentCode, isBallIdentifyingCode_binaryThreeIdentCode⟩

/-- The `1`-identifying code number of `deBruijnGraph (Fin 2) 3` is `4`. -/
theorem ballIdentCodeNum_binary_three_one : (deBruijnGraph (Fin 2) 3).ballIdentCodeNum 1 = 4 := by
  refine le_antisymm ?_ ?_
  · exact ((deBruijnGraph (Fin 2) 3).ballIdentCodeNum_le_of_isBallIdentifyingCode
      isBallIdentifyingCode_binaryThreeIdentCode).trans_eq binaryThreeIdentCode_card
  · have hpow := (deBruijnGraph (Fin 2) 3).card_add_one_le_two_pow_ballIdentCodeNum
      isBallIdentifiable_binary_three_one
    rw [DeBruijnVertex.card, Fintype.card_fin] at hpow
    by_contra hlt
    have hle : (deBruijnGraph (Fin 2) 3).ballIdentCodeNum 1 ≤ 3 := by omega
    have h2 : 2 ^ (deBruijnGraph (Fin 2) 3).ballIdentCodeNum 1 ≤ 2 ^ 3 :=
      Nat.pow_le_pow_right (by omega) hle
    omega

end BinaryThreeCode

section BinaryTwoSharpness

/-- `[0, 1]` and `[1, 0]` are `1`-twins in `deBruijnGraph (Fin 2) 2`. -/
theorem hasTTwins_binary_two_one : (deBruijnGraph (Fin 2) 2).HasTTwins 1 := by
  rw [SimpleGraph.hasTTwins_iff]
  refine ⟨DeBruijnVertex.mk ([0, 1] : List (Fin 2)) rfl,
    DeBruijnVertex.mk ([1, 0] : List (Fin 2)) rfl, by decide, ?_⟩
  have hball : ∀ z : DeBruijnVertex (Fin 2) 2,
      (z = DeBruijnVertex.mk ([0, 1] : List (Fin 2)) rfl ∨
        DeBruijnAdj (DeBruijnVertex.mk ([0, 1] : List (Fin 2)) rfl) z ∨
        DeBruijnAdj z (DeBruijnVertex.mk ([0, 1] : List (Fin 2)) rfl)) ↔
      (z = DeBruijnVertex.mk ([1, 0] : List (Fin 2)) rfl ∨
        DeBruijnAdj (DeBruijnVertex.mk ([1, 0] : List (Fin 2)) rfl) z ∨
        DeBruijnAdj z (DeBruijnVertex.mk ([1, 0] : List (Fin 2)) rfl)) := by
    decide
  ext z
  simpa only [mem_metricBall_one_deBruijnGraph_iff] using hball z

/-- Sharpness at `n = 2`: `deBruijnGraph (Fin 2) 2` is not `1`-identifiable. -/
theorem not_isBallIdentifiable_binary_two_one :
    ¬ (deBruijnGraph (Fin 2) 2).IsBallIdentifiable 1 := by
  rw [deBruijnGraph_isBallIdentifiable_iff_not_hasTTwins, not_not]
  exact hasTTwins_binary_two_one

end BinaryTwoSharpness

section BinaryMainTheorem

private lemma one_sub_ne_self_fin_two (a : Fin 2) : 1 - a ≠ a := by
  revert a
  decide

private lemma getElem_succ_eq_of_deBruijnAdj {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {u v : DeBruijnVertex α n} (h : DeBruijnAdj u v) {i : ℕ} (hi : i < n - 1) :
    u.val[i + 1]'(by rw [u.length_val]; omega) = v.val[i]'(by rw [v.length_val]; omega) := by
  have hshift := (deBruijnAdj_iff_drop_eq_take hn).mp h
  have hu_len : i < (u.val.drop 1).length := by rw [List.length_drop, u.length_val]; omega
  have hv_len : i < (v.val.take (n - 1)).length := by
    rw [List.length_take, v.length_val]
    omega
  have hidx : (u.val.drop 1)[i]? = (v.val.take (n - 1))[i]? :=
    congrArg (fun l : List α ↦ l[i]?) hshift
  rw [List.getElem?_eq_getElem hu_len, List.getElem?_eq_getElem hv_len, Option.some.injEq,
    List.getElem_drop, List.getElem_take] at hidx
  have h1 : i + 1 = 1 + i := Nat.add_comm i 1
  calc u.val[i + 1]'(by rw [u.length_val]; omega)
      = u.val[1 + i]'(by rw [u.length_val]; omega) := by congr 1
    _ = v.val[i]'(by rw [v.length_val]; omega) := hidx

private lemma getElem_eq_zero_of_step {α : Type*} {l : List α} {m : ℕ} (hm : m < l.length)
    (hstep : ∀ i (hi : i < m), l[i + 1]'(by omega) = l[i]'(by omega)) :
    ∀ i (hi : i ≤ m), l[i]'(by omega) = l[0]'(by omega) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => exact (hstep i (by omega)).trans (ih (by omega))

private lemma false_of_deBruijnAdj_of_metricBall_one_eq {n : ℕ} (hn : 4 ≤ n)
    {x y : DeBruijnVertex (Fin 2) n} (hne : x ≠ y) (hadj : DeBruijnAdj x y)
    (heq : (deBruijnGraph (Fin 2) n).metricBall x 1 = (deBruijnGraph (Fin 2) n).metricBall y 1) :
    False := by
  let c : Fin 2 := 1 - y.val[n - 1]'(by rw [y.length_val]; omega)
  have hc_ne : c ≠ y.val[n - 1]'(by rw [y.length_val]; omega) :=
    one_sub_ne_self_fin_two _
  let w : DeBruijnVertex (Fin 2) n :=
    DeBruijnVertex.mk (y.val.take (n - 1) ++ [c]) (by simp; omega)
  have hwtake_len : (y.val.take (n - 1)).length = n - 1 := by
    rw [List.length_take, y.length_val]
    omega
  have hw_last : w.val[n - 1]'(by rw [w.length_val]; omega) = c := by
    simp only [w, DeBruijnVertex.val_mk]
    rw [List.getElem_append_right (by omega)]
    simp [hwtake_len]
  have hw_prefix : ∀ i (hi : i < n - 1),
      w.val[i]'(by rw [w.length_val]; omega) = y.val[i]'(by rw [y.length_val]; omega) := by
    intro i hi
    simp only [w, DeBruijnVertex.val_mk]
    rw [List.getElem_append_left (by omega), List.getElem_take]
  have hadj_xw : DeBruijnAdj x w := by
    rw [deBruijnAdj_iff_drop_eq_take (by omega)]
    have hxy := (deBruijnAdj_iff_drop_eq_take (by omega)).mp hadj
    simp only [w, DeBruijnVertex.val_mk]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hxy]
  have hw_ball_y : w ∈ (deBruijnGraph (Fin 2) n).metricBall y 1 := by
    rw [← heq, mem_metricBall_one_deBruijnGraph_iff]
    exact Or.inr (Or.inl hadj_xw)
  have hw_ne_y : w ≠ y := by
    intro hwy
    apply hc_ne
    rw [← hw_last, hwy]
  rcases (mem_metricBall_one_deBruijnGraph_iff.mp hw_ball_y) with hwy_eq | hyw | hwy
  · exact hw_ne_y hwy_eq
  · let a : Fin 2 := y.val[0]'(by rw [y.length_val]; omega)
    have hy_step : ∀ i (hi : i < n - 1),
        y.val[i + 1]'(by rw [y.length_val]; omega) = y.val[i]'(by rw [y.length_val]; omega) := by
      intro i hi
      have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hyw hi
      exact h1.trans (hw_prefix i hi)
    have hy_const_le := getElem_eq_zero_of_step (by rw [y.length_val]; omega) hy_step
    have hy_const : ∀ i (hi : i < n),
        y.val[i]'(by rw [y.length_val]; omega) = a := fun i hi ↦ hy_const_le i (by omega)
    have hx_tail : ∀ i (hi1 : 1 ≤ i) (hi2 : i < n),
        x.val[i]'(by rw [x.length_val]; omega) = a := by
      intro i hi1 hi2
      have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hadj (by omega : i - 1 < n - 1)
      have hidx : (i - 1) + 1 = i := by omega
      have h1' : x.val[i]'(by rw [x.length_val]; omega) =
          y.val[i - 1]'(by rw [y.length_val]; omega) := by
        simpa [hidx] using h1
      exact h1'.trans (hy_const (i - 1) (by omega))
    have hx0_ne : x.val[0]'(by rw [x.length_val]; omega) ≠ a := by
      intro hx0
      apply hne
      ext1
      refine List.ext_getElem (by rw [x.length_val, y.length_val]) fun i hi _ ↦ ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact hx0.trans (hy_const 0 (by omega)).symm
      · rw [x.length_val] at hi
        exact (hx_tail i hi_pos hi).trans (hy_const i hi).symm
    let z : DeBruijnVertex (Fin 2) n :=
      DeBruijnVertex.mk (a :: x.val.take (n - 1)) (by simp; omega)
    have hz_ball_y : z ∈ (deBruijnGraph (Fin 2) n).metricBall y 1 := by
      rw [← heq, mem_metricBall_one_deBruijnGraph_iff]
      exact Or.inr (Or.inr (deBruijnAdj_prepend_take (by omega) x a))
    have hz_val : z.val[1]'(by rw [z.length_val]; omega) =
        x.val[0]'(by rw [x.length_val]; omega) := by
      simp only [z, DeBruijnVertex.val_mk, List.getElem_cons_succ, List.getElem_take]
    have hy_ball_val : ∀ u ∈ (deBruijnGraph (Fin 2) n).metricBall y 1,
        u.val[1]'(by rw [u.length_val]; omega) = a := by
      intro u hu
      rcases mem_metricBall_one_deBruijnGraph_iff.mp hu with rfl | hyu | huy
      · exact hy_const 1 (by omega)
      · have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hyu (by omega : 1 < n - 1)
        exact h1.symm.trans (hy_const 2 (by omega))
      · have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) huy (by omega : 0 < n - 1)
        exact h1.trans (hy_const 0 (by omega))
    exact hx0_ne (hz_val.symm.trans (hy_ball_val z hz_ball_y))
  · have hy_step : ∀ i (hi : i < n - 2),
        y.val[i + 1]'(by rw [y.length_val]; omega) = y.val[i]'(by rw [y.length_val]; omega) := by
      intro i hi
      have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hwy (by omega : i < n - 1)
      rwa [hw_prefix (i + 1) (by omega)] at h1
    have hy_const_le := getElem_eq_zero_of_step (by rw [y.length_val]; omega) hy_step
    have hc_eq_yn2 : c = y.val[n - 2]'(by rw [y.length_val]; omega) := by
      have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hwy (by omega : n - 2 < n - 1)
      have hidx : (n - 2) + 1 = n - 1 := by omega
      simpa [hidx, hw_last] using h1
    have hy_const : ∀ i (hi : i < n - 1),
        y.val[i]'(by rw [y.length_val]; omega) = c := by
      intro i hi
      calc y.val[i]'(by rw [y.length_val]; omega)
          = y.val[0]'(by rw [y.length_val]; omega) := hy_const_le i (by omega)
        _ = y.val[n - 2]'(by rw [y.length_val]; omega) := (hy_const_le (n - 2) le_rfl).symm
        _ = c := hc_eq_yn2.symm
    have hx_const : ∀ i (hi1 : 1 ≤ i) (hi2 : i < n),
        x.val[i]'(by rw [x.length_val]; omega) = c := by
      intro i hi1 hi2
      have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hadj (by omega : i - 1 < n - 1)
      have hidx : (i - 1) + 1 = i := by omega
      have h1' : x.val[i]'(by rw [x.length_val]; omega) =
          y.val[i - 1]'(by rw [y.length_val]; omega) := by
        simpa [hidx] using h1
      exact h1'.trans (hy_const (i - 1) (by omega))
    let z : DeBruijnVertex (Fin 2) n :=
      DeBruijnVertex.mk (y.val.drop 1 ++ [c]) (by simp; omega)
    have hz_ball_x : z ∈ (deBruijnGraph (Fin 2) n).metricBall x 1 := by
      rw [heq, mem_metricBall_one_deBruijnGraph_iff]
      exact Or.inr (Or.inl (deBruijnAdj_drop_append (by omega) y c))
    have hz_val : z.val[n - 2]'(by rw [z.length_val]; omega) =
        y.val[n - 1]'(by rw [y.length_val]; omega) := by
      have hdrop_len : (y.val.drop 1).length = n - 1 := by simp [y.length_val]
      simp only [z, DeBruijnVertex.val_mk]
      rw [List.getElem_append_left (by omega), List.getElem_drop]
      congr 1
      omega
    have hx_ball_val : ∀ u ∈ (deBruijnGraph (Fin 2) n).metricBall x 1,
        u.val[n - 2]'(by rw [u.length_val]; omega) = c := by
      intro u hu
      rcases mem_metricBall_one_deBruijnGraph_iff.mp hu with rfl | hxu | hux
      · exact hx_const (n - 2) (by omega) (by omega)
      · have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hxu (by omega : n - 2 < n - 1)
        have hidx : (n - 2) + 1 = n - 1 := by omega
        have h1' : x.val[n - 1]'(by rw [x.length_val]; omega) =
            u.val[n - 2]'(by rw [u.length_val]; omega) := by
          simpa [hidx] using h1
        exact h1'.symm.trans (hx_const (n - 1) (by omega) (by omega))
      · have h1 := getElem_succ_eq_of_deBruijnAdj (by omega) hux (by omega : n - 3 < n - 1)
        have hidx : (n - 3) + 1 = n - 2 := by omega
        have h1' : u.val[n - 2]'(by rw [u.length_val]; omega) =
            x.val[n - 3]'(by rw [x.length_val]; omega) := by
          simpa [hidx] using h1
        exact h1'.trans (hx_const (n - 3) (by omega) (by omega))
    exact hc_ne (hz_val.symm.trans (hx_ball_val z hz_ball_x)).symm

/-- Theorem 3.1: for every `n ≥ 3`, the undirected binary de Bruijn graph
`deBruijnGraph (Fin 2) n` is `1`-identifiable. -/
theorem deBruijnGraph_two_isBallIdentifiable_one {n : ℕ} (hn : 3 ≤ n) :
    (deBruijnGraph (Fin 2) n).IsBallIdentifiable 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn4
  · exact isBallIdentifiable_binary_three_one
  · rw [deBruijnGraph_isBallIdentifiable_iff_forall_ball_ne]
    intro x y hne heq
    have hx_mem : x ∈ (deBruijnGraph (Fin 2) n).metricBall y 1 :=
      heq ▸ (deBruijnGraph (Fin 2) n).self_mem_metricBall x 1
    rcases mem_metricBall_one_deBruijnGraph_iff.mp hx_mem with rfl | hyx | hxy
    · exact hne rfl
    · have hrev_eq :
          (deBruijnGraph (Fin 2) n).metricBall x.rev 1 =
            (deBruijnGraph (Fin 2) n).metricBall y.rev 1 := by
        rw [← DeBruijnVertex.revIso_metricBall, ← DeBruijnVertex.revIso_metricBall, heq]
      exact false_of_deBruijnAdj_of_metricBall_one_eq hn4
        ((DeBruijnVertex.rev_injective (Fin 2) n).ne hne)
        (DeBruijnVertex.deBruijnAdj_rev_iff.mpr hyx) hrev_eq
    · exact false_of_deBruijnAdj_of_metricBall_one_eq hn4 hne hxy heq

/-- Alphabet-generalized Theorem 3.1: for any finite two-letter alphabet `α` and `n ≥ 3`,
`deBruijnGraph α n` is `1`-identifiable. -/
theorem deBruijnGraph_isBallIdentifiable_one_of_card_two {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 2) {n : ℕ} (hn : 3 ≤ n) :
    (deBruijnGraph α n).IsBallIdentifiable 1 :=
  (deBruijnGraph_isBallIdentifiable_iff_of_card_eq hcard).mpr
    (deBruijnGraph_two_isBallIdentifiable_one hn)

end BinaryMainTheorem

end Papers.arxiv_1508_00403
