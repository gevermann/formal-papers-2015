module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Ramezani, "On the signed graphs with two
   distinct eigenvalues", arXiv:1511.03511 (v5), https://arxiv.org/abs/1511.03511v5. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_03511.CrownAndSkewBlocks
public import Papers.arxiv_1511_03511.TwoLifts

/-!
# Ramanujan Two-Lift Families and Summary Table Constructions

This module formalizes under standard Lean axioms the three signed `2`-lift families of bipartite
Ramanujan graphs in the concluding summary table of Section 4 (`main.tex` lines 575–588) and the
infinite Sylvester–Hadamard and Paley families of Section 1 (`main.tex` lines 152–153) and
Section 4 of F. Ramezani, *On the signed graphs with two distinct eigenvalues*
(`arXiv:1511.03511v5`), together with concrete boundary and eigenvalue-multiset counterexamples:

1. **Complete bipartite graphs $K_{n,n}$ signed by Hadamard matrices $H_n^*$**:
   - `hadamardCompleteBipartiteSignature`, `signedAdjMatrix_hadamardCompleteBipartiteSignature`,
     `roots_charpoly_twoLift_hadamard`, and `tableRowOne_hadamard` (`2 ≤ Fintype.card n`).
   - `infiniteFamily_bipartite_ramanujan_sylvesterHadamard` constructing `2^k`-regular bipartite
     Ramanujan graphs on `4 · 2^k` vertices for every `1 ≤ k`, and the `n = 1` boundary
     counterexample `tableRowOne_counterexample_fin_one`.
2. **Crown graphs $K_{n,n} \setminus M$ signed by conference matrices $Co_n^*$**:
   - `conferenceCrownSignature`, `signedAdjMatrix_conferenceCrownSignature`,
     `roots_charpoly_twoLift_conference`, and `tableRowTwo_conference` (`3 ≤ Fintype.card n`).
   - Concrete instantiation `tableRowTwo_conferenceFour`, the infinite Paley prime-power family
     `infiniteFamily_bipartite_ramanujan_paley_rowTwo` (`p^k ≡ 1 (mod 4)`), and the `n = 2`
     boundary counterexample `tableRowTwo_counterexample_conferenceTwo`.
3. **Bipartite complements $(k C_4)_b^c$ signed by skew conference block matrices**:
   - `instDecidableRelBipartiteComplAdj`, `roots_charpoly_twoLift_rowThree`, and
     `tableRowThree_conference` (`2 ≤ k`).
   - Concrete instantiation `tableRowThree_conferenceFour`, the infinite Paley prime-power family
     `infiniteFamily_bipartite_ramanujan_paley_rowThree`, the multiset/spectrum discrepancy
     witness `tableRowThree_spectrum_discrepancy_conferenceFour`, and the `k = 1` boundary
     counterexample `tableRowThree_counterexample_fin_one`.

## Main declarations

* `Papers.arxiv_1511_03511.hadamardCompleteBipartiteSignature`,
  `Papers.arxiv_1511_03511.roots_charpoly_twoLift_hadamard`,
  `Papers.arxiv_1511_03511.tableRowOne_hadamard`,
  `Papers.arxiv_1511_03511.infiniteFamily_bipartite_ramanujan_sylvesterHadamard`,
  `Papers.arxiv_1511_03511.tableRowOne_counterexample_fin_one`
* `Papers.arxiv_1511_03511.conferenceCrownSignature`,
  `Papers.arxiv_1511_03511.roots_charpoly_twoLift_conference`,
  `Papers.arxiv_1511_03511.tableRowTwo_conference`,
  `Papers.arxiv_1511_03511.tableRowTwo_conferenceFour`,
  `Papers.arxiv_1511_03511.infiniteFamily_bipartite_ramanujan_paley_rowTwo`,
  `Papers.arxiv_1511_03511.tableRowTwo_counterexample_conferenceTwo`
* `Papers.arxiv_1511_03511.roots_charpoly_twoLift_rowThree`,
  `Papers.arxiv_1511_03511.tableRowThree_conference`,
  `Papers.arxiv_1511_03511.tableRowThree_conferenceFour`,
  `Papers.arxiv_1511_03511.infiniteFamily_bipartite_ramanujan_paley_rowThree`,
  `Papers.arxiv_1511_03511.tableRowThree_spectrum_discrepancy_conferenceFour`,
  `Papers.arxiv_1511_03511.tableRowThree_counterexample_fin_one`

## Source correspondence

* Section 1 (`main.tex` lines 152–153) & Section 4 Summary Table Row 1 (`main.tex` lines 575–582):
  `hadamardCompleteBipartiteSignature`, `roots_charpoly_twoLift_hadamard`, `tableRowOne_hadamard`,
  `infiniteFamily_bipartite_ramanujan_sylvesterHadamard`, `tableRowOne_counterexample_fin_one`.
* Section 4 Summary Table Row 2 (`main.tex` lines 575–583):
  `conferenceCrownSignature`, `roots_charpoly_twoLift_conference`, `tableRowTwo_conference`,
  `tableRowTwo_conferenceFour`, `infiniteFamily_bipartite_ramanujan_paley_rowTwo`,
  `tableRowTwo_counterexample_conferenceTwo`.
* Section 4 Summary Table Row 3 (`main.tex` lines 575–588):
  `roots_charpoly_twoLift_rowThree`, `tableRowThree_conference`, `tableRowThree_conferenceFour`,
  `infiniteFamily_bipartite_ramanujan_paley_rowThree`,
  `tableRowThree_spectrum_discrepancy_conferenceFour`, `tableRowThree_counterexample_fin_one`.

## Formalization notes

* **Small-`n` boundary conditions in the Section 4 Summary Table (`main.tex` lines 582–587,
  `arXiv:1511.03511v5`)**:
  - Row 1 ($K_{n,n}$ with $H_n^*$) requires $n \ge 2$: for $n = 1$ and $H_1 = [1]$, $H_1^*$ has
    top signed eigenvalue $1 > 0 = 2\sqrt{1 - 1}$ and $\widetilde{K_{1,1}}$ is $1$-regular on $4$
    vertices with eigenvalues $\{1, 1, -1, -1\}$, so neither `IsGoodSignature` nor `IsRamanujan`
    on the `2`-lift holds (`tableRowOne_counterexample_fin_one`).
  - Row 2 ($K_{n,n} \setminus M$ with $Co_n^*$) requires $n \ge 3$: for $n = 2$ and
    $Co_2 = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$, the crown graph is
    $1$-regular on $4$ vertices and neither the base graph, the signature, nor the `2`-lift
    satisfies the Ramanujan / good-signature bound (`tableRowTwo_counterexample_conferenceTwo`).
  - Row 3 ($(n C_4)_b^c$ with skew conference block signature) requires $n \ge 2$: for $n = 1$ and
    $Co_1 = [0]$, $(1 C_4)_b^c$ is `0`-regular (`⊥`) and the skew block matrix is identically zero
    (`tableRowThree_counterexample_fin_one`).
* **Eigenvalue multiset column in Row 3 (`main.tex` lines 584–587, `arXiv:1511.03511v5`)**:
  The third column lists $\pm(2n - 2), (\pm 2)^{n - 1}, 0^{2n}$ ($4n$ eigenvalues), which is only
  the ordinary adjacency spectrum of the base graph $(n C_4)_b^c$ (`main.tex` line 523) and omits
  the $4n$ signed eigenvalues $(\pm\sqrt{2n - 2})^{2n}$ of the skew conference block signature
  required by Lemma 10. The full $8n$-eigenvalue multiset is proved in
  `roots_charpoly_twoLift_rowThree`, and the concrete $n = 4$ discrepancy on `conferenceFour` is
  demonstrated in `tableRowThree_spectrum_discrepancy_conferenceFour`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### 1. Complete Bipartite Graphs Signed by Hadamard Matrices and Sylvester–Hadamard Lifts -/

section HadamardCompleteBipartiteLifts

/-- The edge signature on `completeBipartiteGraph n n` induced by a real Hadamard matrix
`H : Matrix n n ℝ`, pulled back from `bipartiteSignatureOfMatrix H`. -/
noncomputable def hadamardCompleteBipartiteSignature {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (hH : H.IsHadamard) :
    (completeBipartiteGraph n n).EdgeLabeling ℤˣ :=
  (bipartiteSignatureOfMatrix H).pullback
    ⟨id, fun hadj ↦ by rwa [bipartiteSignedGraphOfMatrix_of_isHadamard hH]⟩

/-- Definitional expansion of `hadamardCompleteBipartiteSignature`. -/
theorem hadamardCompleteBipartiteSignature_def {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (hH : H.IsHadamard) :
    hadamardCompleteBipartiteSignature H hH =
      (bipartiteSignatureOfMatrix H).pullback
        ⟨id, fun hadj ↦ by rwa [bipartiteSignedGraphOfMatrix_of_isHadamard hH]⟩ := by rfl

/-- The real signed adjacency matrix of `(completeBipartiteGraph n n,
hadamardCompleteBipartiteSignature H hH)` equals `bipartiteBlockMatrix H`. -/
@[simp, grind =]
theorem signedAdjMatrix_hadamardCompleteBipartiteSignature {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (hH : H.IsHadamard) :
    signedAdjMatrix (completeBipartiteGraph n n) (hadamardCompleteBipartiteSignature H hH) ℝ =
      bipartiteBlockMatrix H := by
  let f : completeBipartiteGraph n n ↪g bipartiteSignedGraphOfMatrix H :=
    ⟨Function.Embedding.refl _, by simp [bipartiteSignedGraphOfMatrix_of_isHadamard hH]⟩
  have hpull : hadamardCompleteBipartiteSignature H hH =
      (bipartiteSignatureOfMatrix H).pullback f.toHom := rfl
  have hentry : ∀ i j : n, H i j = 0 ∨ H i j = 1 ∨ H i j = -1 := fun i j ↦
    Or.inr (Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j))
  rw [hpull, ← submatrix_signedAdjMatrix_embedding f (bipartiteSignatureOfMatrix H) ℝ,
    signedAdjMatrix_bipartiteSignedGraphOfMatrix hentry]
  rfl

/-- Exact characteristic-root multiset of the signed `2`-lift of `completeBipartiteGraph n n` by a
real Hadamard matrix `H : Matrix n n ℝ` (`1 ≤ Fintype.card n`):
`±|n|`, `(±√|n|)^{|n|}`, and `0^{2|n| - 2}`. -/
theorem roots_charpoly_twoLift_hadamard {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 1 ≤ Fintype.card n) [DecidableRel (completeBipartiteGraph n n).Adj]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    ((twoLift (completeBipartiteGraph n n)
        (hadamardCompleteBipartiteSignature H hH)).adjMatrix ℝ).charpoly.roots =
      {(Fintype.card n : ℝ), -(Fintype.card n : ℝ)} +
        Multiset.replicate (Fintype.card n) (Real.sqrt (Fintype.card n)) +
        Multiset.replicate (Fintype.card n) (-Real.sqrt (Fintype.card n)) +
        Multiset.replicate (2 * Fintype.card n - 2) 0 := by
  have : Nonempty n := Fintype.card_pos_iff.mp hn
  have hOrth := isOrthogonalSignedWith_of_isHadamard_real hH
  rw [roots_charpoly_twoLift, roots_charpoly_completeBipartiteGraph hn,
    signedAdjMatrix_hadamardCompleteBipartiteSignature, hOrth.roots_charpoly_bipartiteBlockMatrix]
  ac_rfl

/-- For `2 ≤ Fintype.card n`, `hadamardCompleteBipartiteSignature H hH` is a good signature on
`completeBipartiteGraph n n` for regularity degree `Fintype.card n`. -/
theorem isGoodSignature_hadamardCompleteBipartiteSignature {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    IsGoodSignature (completeBipartiteGraph n n) (Fintype.card n)
      (hadamardCompleteBipartiteSignature H hH) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hOrth := isOrthogonalSignedWith_of_isHadamard_real hH
  have hOrthGs : IsOrthogonalSignedWith (Fintype.card n)
      (signedAdjMatrix (completeBipartiteGraph n n)
        (hadamardCompleteBipartiteSignature H hH) ℝ) := by
    rw [signedAdjMatrix_hadamardCompleteBipartiteSignature]
    exact hOrth.isOrthogonalSignedWith_bipartiteBlockMatrix
  refine isGoodSignature_iff.mpr ⟨Fintype.card_pos, by omega, ?_⟩
  rw [hOrthGs.signedEigenvalues_zero_eq_sqrt]
  exact sqrt_le_two_mul_sqrt_sub_one hn

/-- Complete Hadamard `2`-lift package on `completeBipartiteGraph n n` for `2 ≤ Fintype.card n`:
`completeBipartiteGraph n n` is `|n|`-regular Ramanujan, `hadamardCompleteBipartiteSignature H hH`
is a good signature, and the resulting `2`-lift is a bipartite `|n|`-regular Ramanujan graph with
characteristic roots `{|n|, -|n|} + (√|n|)^{|n|} + (-√|n|)^{|n|} + 0^{2|n| - 2}`. -/
theorem tableRowOne_hadamard {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) [DecidableRel (completeBipartiteGraph n n).Adj]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    IsRamanujanGraph (completeBipartiteGraph n n) (Fintype.card n) ∧
      IsGoodSignature (completeBipartiteGraph n n) (Fintype.card n)
        (hadamardCompleteBipartiteSignature H hH) ∧
      IsRamanujanGraph
        (twoLift (completeBipartiteGraph n n) (hadamardCompleteBipartiteSignature H hH))
        (Fintype.card n) ∧
      (twoLift (completeBipartiteGraph n n) (hadamardCompleteBipartiteSignature H hH)).IsBipartite ∧
      ((twoLift (completeBipartiteGraph n n)
          (hadamardCompleteBipartiteSignature H hH)).adjMatrix ℝ).charpoly.roots =
        {(Fintype.card n : ℝ), -(Fintype.card n : ℝ)} +
          Multiset.replicate (Fintype.card n) (Real.sqrt (Fintype.card n)) +
          Multiset.replicate (Fintype.card n) (-Real.sqrt (Fintype.card n)) +
          Multiset.replicate (2 * Fintype.card n - 2) 0 := by
  have hRam := isRamanujanGraph_completeBipartiteGraph (n := n) (by omega)
  have hGood := isGoodSignature_hadamardCompleteBipartiteSignature hn hH
  exact ⟨hRam, hGood, isRamanujanGraph_twoLift hRam hGood,
    isBipartite_twoLift _ (SimpleGraph.IsBipartite.completeBipartiteGraph n n),
    roots_charpoly_twoLift_hadamard (by omega) hH⟩

/-- Infinite Sylvester–Hadamard bipartite Ramanujan `2`-lift family: for every `1 ≤ k`, lifting
`completeBipartiteGraph (Fin (2 ^ k)) (Fin (2 ^ k))` by `sylvesterHadamard k` produces a bipartite
`(2 ^ k)`-regular Ramanujan graph on `4 * 2 ^ k` vertices. -/
theorem infiniteFamily_bipartite_ramanujan_sylvesterHadamard {k : ℕ} (hk : 1 ≤ k) :
    let G := twoLift (completeBipartiteGraph (Fin (2 ^ k)) (Fin (2 ^ k)))
      (hadamardCompleteBipartiteSignature (sylvesterHadamard k) (isHadamard_sylvesterHadamard k))
    Fintype.card ((Fin (2 ^ k) ⊕ Fin (2 ^ k)) × Fin 2) = 4 * 2 ^ k ∧
      G.IsBipartite ∧ IsRamanujanGraph G (2 ^ k) := by
  classical
  dsimp only
  have h2k : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hcard : 2 ≤ Fintype.card (Fin (2 ^ k)) := by rwa [Fintype.card_fin]
  obtain ⟨_, _, hRamLift, hBipLift, _⟩ :=
    tableRowOne_hadamard hcard (isHadamard_sylvesterHadamard k)
  rw [Fintype.card_fin] at hRamLift
  refine ⟨?_, hBipLift, hRamLift⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Boundary counterexample at `n = 1` for Hadamard `2`-lifts on `K_{1,1}`: `H = 1` on `Fin 1` is a
real Hadamard matrix and `completeBipartiteGraph (Fin 1) (Fin 1)` is `1`-regular Ramanujan, yet
`hadamardCompleteBipartiteSignature` is not a good signature and the `4`-vertex `2`-lift is not
Ramanujan. -/
theorem tableRowOne_counterexample_fin_one :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hH : H.IsHadamard := by simpa [H] using isHadamard_sylvesterHadamard 0
    H.IsHadamard ∧
      IsRamanujanGraph (completeBipartiteGraph (Fin 1) (Fin 1)) 1 ∧
      ¬IsGoodSignature (completeBipartiteGraph (Fin 1) (Fin 1)) 1
        (hadamardCompleteBipartiteSignature H hH) ∧
      ¬IsRamanujan (twoLift (completeBipartiteGraph (Fin 1) (Fin 1))
        (hadamardCompleteBipartiteSignature H hH)) := by
  classical
  dsimp only
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let hH : H.IsHadamard := by simpa [H] using isHadamard_sylvesterHadamard 0
  have hRam : IsRamanujanGraph (completeBipartiteGraph (Fin 1) (Fin 1)) 1 := by
    simpa using isRamanujanGraph_completeBipartiteGraph (n := Fin 1) (by decide)
  have hOrthGs : IsOrthogonalSignedWith 1
      (signedAdjMatrix (completeBipartiteGraph (Fin 1) (Fin 1))
        (hadamardCompleteBipartiteSignature H hH) ℝ) := by
    rw [signedAdjMatrix_hadamardCompleteBipartiteSignature]
    exact isOrthogonalSignedWith_one.isOrthogonalSignedWith_bipartiteBlockMatrix
  have hnotGood : ¬IsGoodSignature (completeBipartiteGraph (Fin 1) (Fin 1)) 1
      (hadamardCompleteBipartiteSignature H hH) := fun hGood ↦ by
    have hle := hGood.signedEigenvalues_zero_le
    rw [hOrthGs.signedEigenvalues_zero_eq_sqrt] at hle
    norm_num at hle
  have hnotRamLift : ¬IsRamanujan (twoLift (completeBipartiteGraph (Fin 1) (Fin 1))
      (hadamardCompleteBipartiteSignature H hH)) :=
    not_isRamanujan_of_isRegularOfDegree_one (by decide)
      (isRegularOfDegree_twoLift hRam.isRegularOfDegree)
  exact ⟨hH, hRam, hnotGood, hnotRamLift⟩

end HadamardCompleteBipartiteLifts

/-! ### 2. Crown Graphs Signed by Conference Matrices and Paley Conference Lifts -/

section ConferenceCrownLifts

/-- The edge signature on `crownGraph n` induced by a real conference matrix `Co : Matrix n n ℝ`,
pulled back from `bipartiteSignatureOfMatrix Co`. -/
noncomputable def conferenceCrownSignature {n : Type*} [Fintype n] [DecidableEq n]
    (Co : Matrix n n ℝ) (hCo : IsConferenceMatrix Co) :
    (crownGraph n).EdgeLabeling ℤˣ :=
  (bipartiteSignatureOfMatrix Co).pullback
    ⟨id, fun hadj ↦ by rwa [bipartiteSignedGraphOfMatrix_of_isConferenceMatrix hCo]⟩

/-- Definitional expansion of `conferenceCrownSignature`. -/
theorem conferenceCrownSignature_def {n : Type*} [Fintype n] [DecidableEq n]
    (Co : Matrix n n ℝ) (hCo : IsConferenceMatrix Co) :
    conferenceCrownSignature Co hCo =
      (bipartiteSignatureOfMatrix Co).pullback
        ⟨id, fun hadj ↦ by rwa [bipartiteSignedGraphOfMatrix_of_isConferenceMatrix hCo]⟩ := by rfl

/-- The real signed adjacency matrix of `(crownGraph n, conferenceCrownSignature Co hCo)` equals
`bipartiteBlockMatrix Co`. -/
@[simp, grind =]
theorem signedAdjMatrix_conferenceCrownSignature {n : Type*} [Fintype n] [DecidableEq n]
    (Co : Matrix n n ℝ) (hCo : IsConferenceMatrix Co) :
    signedAdjMatrix (crownGraph n) (conferenceCrownSignature Co hCo) ℝ =
      bipartiteBlockMatrix Co := by
  let f : crownGraph n ↪g bipartiteSignedGraphOfMatrix Co :=
    ⟨Function.Embedding.refl _, by simp [bipartiteSignedGraphOfMatrix_of_isConferenceMatrix hCo]⟩
  have hpull : conferenceCrownSignature Co hCo =
      (bipartiteSignatureOfMatrix Co).pullback f.toHom := rfl
  rw [hpull, ← submatrix_signedAdjMatrix_embedding f (bipartiteSignatureOfMatrix Co) ℝ,
    signedAdjMatrix_bipartiteSignedGraphOfMatrix hCo.entry_dichotomy]
  rfl

/-- Exact characteristic-root multiset of the signed `2`-lift of `crownGraph n` by a real conference
matrix `Co : Matrix n n ℝ` (`2 ≤ Fintype.card n`):
`±(|n| - 1)`, `(±√(|n| - 1))^{|n|}`, and `(±1)^{|n| - 1}`. -/
theorem roots_charpoly_twoLift_conference {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {Co : Matrix n n ℝ} (hCo : IsConferenceMatrix Co) :
    ((twoLift (crownGraph n) (conferenceCrownSignature Co hCo)).adjMatrix ℝ).charpoly.roots =
      {((Fintype.card n - 1 : ℕ) : ℝ), -((Fintype.card n - 1 : ℕ) : ℝ)} +
        Multiset.replicate (Fintype.card n) (Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ)) +
        Multiset.replicate (Fintype.card n) (-Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ)) +
        Multiset.replicate (Fintype.card n - 1) 1 +
        Multiset.replicate (Fintype.card n - 1) (-1) := by
  rw [roots_charpoly_twoLift, roots_charpoly_crownGraph hn,
    signedAdjMatrix_conferenceCrownSignature,
    (hCo.isOrthogonalSignedWith hn).roots_charpoly_bipartiteBlockMatrix]
  ac_rfl

/-- For `3 ≤ Fintype.card n`, `conferenceCrownSignature Co hCo` is a good signature on
`crownGraph n` for regularity degree `Fintype.card n - 1`. -/
theorem isGoodSignature_conferenceCrownSignature {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n) {Co : Matrix n n ℝ} (hCo : IsConferenceMatrix Co) :
    IsGoodSignature (crownGraph n) (Fintype.card n - 1) (conferenceCrownSignature Co hCo) := by
  have hOrthGs : IsOrthogonalSignedWith (Fintype.card n - 1)
      (signedAdjMatrix (crownGraph n) (conferenceCrownSignature Co hCo) ℝ) := by
    rw [signedAdjMatrix_conferenceCrownSignature]
    exact (hCo.isOrthogonalSignedWith (by omega)).isOrthogonalSignedWith_bipartiteBlockMatrix
  have hne : 0 < Fintype.card (n ⊕ n) := by rw [Fintype.card_sum]; omega
  have : Nonempty (n ⊕ n) := Fintype.card_pos_iff.mp hne
  refine isGoodSignature_iff.mpr ⟨hne, by omega, ?_⟩
  rw [hOrthGs.signedEigenvalues_zero_eq_sqrt]
  exact sqrt_le_two_mul_sqrt_sub_one (by omega)

/-- Complete conference-matrix `2`-lift package on `crownGraph n` for `3 ≤ Fintype.card n`:
`crownGraph n` is `(|n| - 1)`-regular Ramanujan, `conferenceCrownSignature Co hCo` is a good
signature, and the resulting `2`-lift is a bipartite `(|n| - 1)`-regular Ramanujan graph with
characteristic roots `{|n| - 1, -(|n| - 1)} + (±√(|n| - 1))^{|n|} + (±1)^{|n| - 1}`. -/
theorem tableRowTwo_conference {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n) {Co : Matrix n n ℝ} (hCo : IsConferenceMatrix Co) :
    IsRamanujanGraph (crownGraph n) (Fintype.card n - 1) ∧
      IsGoodSignature (crownGraph n) (Fintype.card n - 1) (conferenceCrownSignature Co hCo) ∧
      IsRamanujanGraph (twoLift (crownGraph n) (conferenceCrownSignature Co hCo))
        (Fintype.card n - 1) ∧
      (twoLift (crownGraph n) (conferenceCrownSignature Co hCo)).IsBipartite ∧
      ((twoLift (crownGraph n) (conferenceCrownSignature Co hCo)).adjMatrix ℝ).charpoly.roots =
        {((Fintype.card n - 1 : ℕ) : ℝ), -((Fintype.card n - 1 : ℕ) : ℝ)} +
          Multiset.replicate (Fintype.card n) (Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ)) +
          Multiset.replicate (Fintype.card n) (-Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ)) +
          Multiset.replicate (Fintype.card n - 1) 1 +
          Multiset.replicate (Fintype.card n - 1) (-1) := by
  have hRam := isRamanujanGraph_crownGraph hn
  have hGood := isGoodSignature_conferenceCrownSignature hn hCo
  exact ⟨hRam, hGood, isRamanujanGraph_twoLift hRam hGood,
    isBipartite_twoLift _ (isBipartite_crownGraph n),
    roots_charpoly_twoLift_conference (by omega) hCo⟩

/-- Concrete instantiation of `tableRowTwo_conference` on `conferenceFour` (`n = Fin 4`, producing
a `16`-vertex bipartite `3`-regular Ramanujan graph). -/
theorem tableRowTwo_conferenceFour :
    let s := conferenceCrownSignature conferenceFour isConferenceMatrix_conferenceFour
    IsRamanujanGraph (crownGraph (Fin 4)) 3 ∧
      IsGoodSignature (crownGraph (Fin 4)) 3 s ∧
      IsRamanujanGraph (twoLift (crownGraph (Fin 4)) s) 3 ∧
      (twoLift (crownGraph (Fin 4)) s).IsBipartite ∧
      ((twoLift (crownGraph (Fin 4)) s).adjMatrix ℝ).charpoly.roots =
        {(3 : ℝ), -3} + Multiset.replicate 4 (Real.sqrt 3) +
          Multiset.replicate 4 (-Real.sqrt 3) + Multiset.replicate 3 1 +
          Multiset.replicate 3 (-1) := by
  simpa [Fintype.card_fin] using
    tableRowTwo_conference (n := Fin 4) (by decide) isConferenceMatrix_conferenceFour

private lemma five_le_prime_pow_of_mod_four_eq_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hmod : (p ^ k) % 4 = 1) : 5 ≤ p ^ k := by
  by_contra! hlt
  have hp_le : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have hp_lt : p < 5 := lt_of_le_of_lt hp_le hlt
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hk_le : k ≤ 2 := by
    by_contra! hk3
    have h8 : 8 ≤ p ^ k :=
      calc
        8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
        _ ≤ p ^ k := Nat.pow_le_pow_left hp_ge2 k
    omega
  interval_cases p <;> interval_cases k <;> simp_all

/-- Infinite Paley conference crown-lift family: for every prime power `p ^ k ≡ 1 (mod 4)`
(`1 ≤ k`), there exists a symmetric real conference matrix `Co` on `Fin (p ^ k + 1)` whose
crown-graph `2`-lift is a bipartite `(p ^ k)`-regular Ramanujan graph on `4 * (p ^ k + 1)`
vertices. -/
theorem infiniteFamily_bipartite_ramanujan_paley_rowTwo {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hmod : (p ^ k) % 4 = 1) :
    ∃ (Co : Matrix (Fin (p ^ k + 1)) (Fin (p ^ k + 1)) ℝ) (hCo : IsConferenceMatrix Co),
      Co.IsSymm ∧
        Fintype.card ((Fin (p ^ k + 1) ⊕ Fin (p ^ k + 1)) × Fin 2) = 4 * (p ^ k + 1) ∧
        (twoLift (crownGraph (Fin (p ^ k + 1))) (conferenceCrownSignature Co hCo)).IsBipartite ∧
        IsRamanujanGraph
          (twoLift (crownGraph (Fin (p ^ k + 1))) (conferenceCrownSignature Co hCo)) (p ^ k) := by
  obtain ⟨Co, hSymm, hCo, _⟩ := exists_symm_isConferenceMatrix_prime_pow hp hk hmod
  have h5 : 5 ≤ p ^ k := five_le_prime_pow_of_mod_four_eq_one hp hk hmod
  have hcard : 3 ≤ Fintype.card (Fin (p ^ k + 1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨_, _, hRamLift, hBipLift, _⟩ := tableRowTwo_conference hcard hCo
  rw [Fintype.card_fin, Nat.add_sub_cancel] at hRamLift
  refine ⟨Co, hCo, hSymm, ?_, hBipLift, hRamLift⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Boundary counterexample at `n = 2` on `conferenceTwo`: `conferenceTwo` is a valid `2 × 2`
conference matrix, yet `crownGraph (Fin 2)` is not Ramanujan, `conferenceCrownSignature` is not a
good signature for degree `1`, and the `8`-vertex `2`-lift is not Ramanujan. -/
theorem tableRowTwo_counterexample_conferenceTwo :
    IsConferenceMatrix conferenceTwo ∧
      ¬IsRamanujan (crownGraph (Fin 2)) ∧
      ¬IsGoodSignature (crownGraph (Fin 2)) 1
        (conferenceCrownSignature conferenceTwo isConferenceMatrix_conferenceTwo) ∧
      ¬IsRamanujan (twoLift (crownGraph (Fin 2))
        (conferenceCrownSignature conferenceTwo isConferenceMatrix_conferenceTwo)) := by
  have hOrthGs : IsOrthogonalSignedWith 1
      (signedAdjMatrix (crownGraph (Fin 2))
        (conferenceCrownSignature conferenceTwo isConferenceMatrix_conferenceTwo) ℝ) := by
    rw [signedAdjMatrix_conferenceCrownSignature]
    exact isOrthogonalSignedWith_conferenceTwo.isOrthogonalSignedWith_bipartiteBlockMatrix
  have hnotGood : ¬IsGoodSignature (crownGraph (Fin 2)) 1
      (conferenceCrownSignature conferenceTwo isConferenceMatrix_conferenceTwo) := fun hGood ↦ by
    have hle := hGood.signedEigenvalues_zero_le
    rw [hOrthGs.signedEigenvalues_zero_eq_sqrt] at hle
    norm_num at hle
  have hRegCrown : (crownGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using isRegularOfDegree_crownGraph (n := Fin 2)
  have hnotRamLift : ¬IsRamanujan (twoLift (crownGraph (Fin 2))
      (conferenceCrownSignature conferenceTwo isConferenceMatrix_conferenceTwo)) :=
    not_isRamanujan_of_isRegularOfDegree_one (by decide) (isRegularOfDegree_twoLift hRegCrown)
  exact ⟨isConferenceMatrix_conferenceTwo, not_isRamanujan_crownGraph_fin_two, hnotGood,
    hnotRamLift⟩

end ConferenceCrownLifts

/-! ### 3. Skew Conference Block Lifts on `(k C_4)_b^c` and Discrepancy Counterexamples -/

section SkewConferenceFourCycleLifts

/-- Constructive decidability of adjacency on `bipartiteCompl G` inherited from
`[DecidableRel G.Adj]`. -/
instance instDecidableRelBipartiteComplAdj {X Y : Type*} {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] : DecidableRel (bipartiteCompl G).Adj := fun u v ↦ by
  cases u <;> cases v <;> simp only [bipartiteCompl_adj_inl_inl, bipartiteCompl_adj_inl_inr,
    bipartiteCompl_adj_inr_inl, bipartiteCompl_adj_inr_inr] <;> infer_instance

/-- Exact `8k`-element characteristic-root multiset of the signed `2`-lift of
`bipartiteCompl (disjointFourCycles k)` by `rowThreeSignature Co hCo` (`2 ≤ k`):
`±(2k - 2)`, `(±√(2k - 2))^{2k}`, `(±2)^{k - 1}`, and `0^{2k}`. -/
theorem roots_charpoly_twoLift_rowThree {k : ℕ} (hk : 2 ≤ k)
    {Co : Matrix (Fin k) (Fin k) ℝ} (hCo : IsConferenceMatrix Co) :
    ((twoLift (bipartiteCompl (disjointFourCycles k))
        (rowThreeSignature Co hCo)).adjMatrix ℝ).charpoly.roots =
      {((2 * k - 2 : ℕ) : ℝ), -((2 * k - 2 : ℕ) : ℝ)} +
        Multiset.replicate (2 * k) (Real.sqrt ((2 * k - 2 : ℕ) : ℝ)) +
        Multiset.replicate (2 * k) (-Real.sqrt ((2 * k - 2 : ℕ) : ℝ)) +
        Multiset.replicate (k - 1) 2 +
        Multiset.replicate (k - 1) (-2) +
        Multiset.replicate (2 * k) 0 := by
  rw [roots_charpoly_twoLift, roots_charpoly_bipartiteCompl_disjointFourCycles hk,
    roots_charpoly_signedAdjMatrix_rowThreeSignature hk hCo]
  ac_rfl

/-- Complete skew-conference `2`-lift package on `bipartiteCompl (disjointFourCycles k)` (`2 ≤ k`):
`(k C_4)_b^c` is `(2k - 2)`-regular Ramanujan, `rowThreeSignature Co hCo` is a good signature, and
the `2`-lift is a bipartite `(2k - 2)`-regular Ramanujan graph on `8k` vertices with characteristic
roots `{2k - 2, -(2k - 2)} + (±√(2k - 2))^{2k} + (±2)^{k - 1} + 0^{2k}`. -/
theorem tableRowThree_conference {k : ℕ} (hk : 2 ≤ k)
    {Co : Matrix (Fin k) (Fin k) ℝ} (hCo : IsConferenceMatrix Co) :
    IsRamanujanGraph (bipartiteCompl (disjointFourCycles k)) (2 * k - 2) ∧
      IsGoodSignature (bipartiteCompl (disjointFourCycles k)) (2 * k - 2)
        (rowThreeSignature Co hCo) ∧
      IsRamanujanGraph
        (twoLift (bipartiteCompl (disjointFourCycles k)) (rowThreeSignature Co hCo))
        (2 * k - 2) ∧
      (twoLift (bipartiteCompl (disjointFourCycles k)) (rowThreeSignature Co hCo)).IsBipartite ∧
      ((twoLift (bipartiteCompl (disjointFourCycles k))
          (rowThreeSignature Co hCo)).adjMatrix ℝ).charpoly.roots =
        {((2 * k - 2 : ℕ) : ℝ), -((2 * k - 2 : ℕ) : ℝ)} +
          Multiset.replicate (2 * k) (Real.sqrt ((2 * k - 2 : ℕ) : ℝ)) +
          Multiset.replicate (2 * k) (-Real.sqrt ((2 * k - 2 : ℕ) : ℝ)) +
          Multiset.replicate (k - 1) 2 +
          Multiset.replicate (k - 1) (-2) +
          Multiset.replicate (2 * k) 0 := by
  have hRam := isRamanujanGraph_bipartiteCompl_disjointFourCycles hk
  have hGood := isGoodSignature_rowThreeSignature hk hCo
  exact ⟨hRam, hGood, isRamanujanGraph_twoLift hRam hGood,
    isBipartite_twoLift _ (isBipartite_bipartiteCompl (disjointFourCycles k)),
    roots_charpoly_twoLift_rowThree hk hCo⟩

/-- Concrete instantiation of `tableRowThree_conference` on `conferenceFour` (`k = 4`, producing a
`32`-vertex bipartite `6`-regular Ramanujan graph). -/
theorem tableRowThree_conferenceFour :
    let s := rowThreeSignature conferenceFour isConferenceMatrix_conferenceFour
    IsRamanujanGraph (bipartiteCompl (disjointFourCycles 4)) 6 ∧
      IsGoodSignature (bipartiteCompl (disjointFourCycles 4)) 6 s ∧
      IsRamanujanGraph (twoLift (bipartiteCompl (disjointFourCycles 4)) s) 6 ∧
      (twoLift (bipartiteCompl (disjointFourCycles 4)) s).IsBipartite ∧
      ((twoLift (bipartiteCompl (disjointFourCycles 4)) s).adjMatrix ℝ).charpoly.roots =
        {(6 : ℝ), -6} + Multiset.replicate 8 (Real.sqrt 6) +
          Multiset.replicate 8 (-Real.sqrt 6) + Multiset.replicate 3 2 +
          Multiset.replicate 3 (-2) + Multiset.replicate 8 0 := by
  simpa using tableRowThree_conference (by decide : 2 ≤ 4) isConferenceMatrix_conferenceFour

/-- Infinite Paley skew-conference `2`-lift family: for every prime power `p ^ m ≡ 1 (mod 4)`
(`1 ≤ m`), there exists a symmetric real conference matrix `Co` on `Fin (p ^ m + 1)` whose induced
`2`-lift on `bipartiteCompl (disjointFourCycles (p ^ m + 1))` is a bipartite `(2 * p ^ m)`-regular
Ramanujan graph on `8 * (p ^ m + 1)` vertices. -/
theorem infiniteFamily_bipartite_ramanujan_paley_rowThree {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hmod : (p ^ m) % 4 = 1) :
    ∃ (Co : Matrix (Fin (p ^ m + 1)) (Fin (p ^ m + 1)) ℝ) (hCo : IsConferenceMatrix Co),
      Co.IsSymm ∧
        Fintype.card (((Fin (p ^ m + 1) × Fin 2) ⊕ (Fin (p ^ m + 1) × Fin 2)) × Fin 2) =
          8 * (p ^ m + 1) ∧
        (twoLift (bipartiteCompl (disjointFourCycles (p ^ m + 1)))
          (rowThreeSignature Co hCo)).IsBipartite ∧
        IsRamanujanGraph
          (twoLift (bipartiteCompl (disjointFourCycles (p ^ m + 1)))
            (rowThreeSignature Co hCo))
          (2 * p ^ m) := by
  obtain ⟨Co, hSymm, hCo, _⟩ := exists_symm_isConferenceMatrix_prime_pow hp hm hmod
  have h5 : 5 ≤ p ^ m := five_le_prime_pow_of_mod_four_eq_one hp hm hmod
  obtain ⟨_, _, hRamLift, hBipLift, _⟩ := tableRowThree_conference (by omega : 2 ≤ p ^ m + 1) hCo
  rw [show 2 * (p ^ m + 1) - 2 = 2 * p ^ m by omega] at hRamLift
  refine ⟨Co, hCo, hSymm, ?_, hBipLift, hRamLift⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Concrete eigenvalue-multiset discrepancy on `conferenceFour` (`k = 4`): the `2`-lift of
`(4 C_4)_b^c` by `rowThreeSignature conferenceFour isConferenceMatrix_conferenceFour` does not have
characteristic-root multiset `{6, -6} + 2^3 + (-2)^3 + 0^8`, and `√6` lies in the real spectrum of
the `2`-lift while `√6 ∉ {6, -6, 2, -2, 0}`. -/
theorem tableRowThree_spectrum_discrepancy_conferenceFour :
    IsConferenceMatrix conferenceFour ∧
      ((twoLift (bipartiteCompl (disjointFourCycles 4))
          (rowThreeSignature conferenceFour
            isConferenceMatrix_conferenceFour)).adjMatrix ℝ).charpoly.roots ≠
        {(6 : ℝ), -6} + Multiset.replicate 3 2 + Multiset.replicate 3 (-2) +
          Multiset.replicate 8 0 ∧
      Real.sqrt 6 ∈ spectrum ℝ
        ((twoLift (bipartiteCompl (disjointFourCycles 4))
            (rowThreeSignature conferenceFour
              isConferenceMatrix_conferenceFour)).adjMatrix ℝ) ∧
      Real.sqrt 6 ∉ ({(6 : ℝ), -6, 2, -2, 0} : Set ℝ) := by
  have hroots := roots_charpoly_twoLift_rowThree (by decide : 2 ≤ 4)
    isConferenceMatrix_conferenceFour
  have hne_multiset :
      ((twoLift (bipartiteCompl (disjointFourCycles 4))
          (rowThreeSignature conferenceFour
            isConferenceMatrix_conferenceFour)).adjMatrix ℝ).charpoly.roots ≠
        {(6 : ℝ), -6} + Multiset.replicate 3 2 + Multiset.replicate 3 (-2) +
          Multiset.replicate 8 0 := fun hbad ↦ by
    have hcard := congrArg Multiset.card (hroots.symm.trans hbad)
    simp at hcard
  have hmem_spec : Real.sqrt 6 ∈ spectrum ℝ
      ((twoLift (bipartiteCompl (disjointFourCycles 4))
          (rowThreeSignature conferenceFour
            isConferenceMatrix_conferenceFour)).adjMatrix ℝ) := by
    rw [Matrix.mem_spectrum_iff_mem_roots_charpoly, hroots]
    norm_num
  have hnot_mem : Real.sqrt 6 ∉ ({(6 : ℝ), -6, 2, -2, 0} : Set ℝ) := by
    intro hmem
    have hsq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq
  exact ⟨isConferenceMatrix_conferenceFour, hne_multiset, hmem_spec, hnot_mem⟩

/-- Boundary counterexample at `k = 1`: `Co = (0 : Matrix (Fin 1) (Fin 1) ℝ)` satisfies
`IsConferenceMatrix Co`, while `bipartiteCompl (disjointFourCycles 1)` is `⊥` (hence not Ramanujan)
and `conferenceSkewBlock Co` is not an orthogonal signed matrix. -/
theorem tableRowThree_counterexample_fin_one :
    let Co : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsConferenceMatrix Co ∧
      ¬IsRamanujan (bipartiteCompl (disjointFourCycles 1)) ∧
      ¬IsOrthogonalSigned (conferenceSkewBlock Co) := by
  dsimp only
  let Co : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hCo : IsConferenceMatrix Co :=
    isConferenceMatrix_iff.mpr
      ⟨fun _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp [Co]⟩
  have hbot : bipartiteCompl (disjointFourCycles 1) = ⊥ := by
    ext (⟨c₁, a₁⟩ | ⟨c₁, b₁⟩) (⟨c₂, a₂⟩ | ⟨c₂, b₂⟩) <;>
      simp [Subsingleton.elim c₁ c₂]
  have hnotRam : ¬IsRamanujan (bipartiteCompl (disjointFourCycles 1)) := by
    rw [hbot]; exact not_isRamanujan_bot
  have hnotOrth : ¬IsOrthogonalSigned (conferenceSkewBlock Co) := by
    intro hOrth
    obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hOrth
    have hpos : 0 < α := hα.pos
    have hzero : conferenceSkewBlock Co = 0 := by ext (i | i) (j | j) <;> simp [Co]
    have hmul := hα.mul_transpose
    rw [hzero, zero_mul] at hmul
    have h00 := congr_fun (congr_fun hmul (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    have hα0 : α = 0 := Nat.cast_eq_zero.mp h00.symm
    omega
  exact ⟨hCo, hnotRam, hnotOrth⟩

end SkewConferenceFourCycleLifts

end Papers.arxiv_1511_03511
